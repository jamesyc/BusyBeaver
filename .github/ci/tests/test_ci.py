"""Regression checks for publication routing (run from the repository root)."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json
import re
import tempfile
import unittest
from unittest.mock import patch

import publication as ci
from check_consumers import CASES, expected_modules
from library_graph import graph


class PublicationRouting(unittest.TestCase):
    def check_route(self, paths, machines=(), *, public=False, bridge=False):
        result = ci.route({Path(p) for p in paths})
        self.assertEqual({m["name"] for m in result["machines"]}, set(machines))
        self.assertEqual((result["public"], result["bridge"]), (public, bridge))
        return result

    def test_documentation_and_audit_baseline(self):
        self.check_route(["README.md", "ZF171/paper/zf171.tex", "I3-276/docs/reproduction.md"])
        self.check_route(["ZF171/docs/axioms.txt"], ["ZF171"])

    def test_both_sides_of_machine_rename(self):
        self.check_route(["ZF171/formalization/Old.lean", "I3-276/formalization/New.lean"],
                         ["ZF171", "I3-276"])

    def test_standalone_machine(self):
        self.check_route(["I3-380/vendor/Foundation/lakefile.toml"], ["I3-380"])

    def test_shared_dependencies_follow_manifests(self):
        projects = ci.route(None)["machines"]
        for source, dependency, public in [
            ("Vendor/Foundation/Proof.lean", ci.VENDOR, True),
            ("Vendor/CryptidsPort/lean436.patch", ci.PORT, False),
        ]:
            consumers = [m["name"] for m in projects
                         if dependency in ci.dependencies(Path(m["project"]))]
            self.assertIn("ZF171", consumers)
            if dependency == ci.VENDOR:
                self.assertIn("B279", consumers)
            else:
                self.assertNotIn("B279", consumers)
            self.check_route([source], consumers, public=public, bridge=True)

    def test_fixtures(self):
        fixture = ".github/tests/RegisterMachine/Register.lean"
        self.assertEqual(self.check_route([fixture], public=True)["fixtures"], [fixture])
        self.check_route([".github/tests/Bridge/CryptidsRegister.lean"], bridge=True)
        self.assertTrue(self.check_route([".github/audit/tests/OwnershipFixtures/Foreign.lean"],
                                         public=True)["ownership"])

    def test_targeted_jobs(self):
        audit = self.check_route([".github/audit/contract_report.py"], public=True)
        self.assertTrue(audit["contracts"])
        self.assertFalse(audit["fixtures"] or audit["ownership"] or audit["consumers"])
        example = self.check_route([".github/tests/Machine/PartialRun.lean"], public=True)
        self.assertEqual(example["consumers"], ["run"])
        self.assertFalse(example["contracts"])
        benchmark = ".github/benchmarks/Replay.lean"
        self.assertEqual(self.check_route([benchmark], public=True)["fixtures"], [benchmark])
        self.check_route([".github/tests/Machine/Removed.lean", ".github/ci/tests/test_ci.py"])
        self.check_route([".github/ci/check_consumers.py"], bridge=True)
        self.assertEqual(set(ci.route(None)["consumers"]),
                         {name for group in ("minimal", "library") for name, _ in CASES[group]})

    def test_palomar_pins_and_project_choices(self):
        workflows = ci.ROOT / ".github/workflows"
        preflight = (workflows / "palomar-preflight.yml").read_text()
        check = (workflows / "check.yml").read_text()
        pin = re.search(r"submission\.yml@([0-9a-f]{40})", preflight)[1]
        self.assertIn("pipeline_commit: " + pin, preflight)
        self.assertIn("ref: " + pin, check)
        choices = re.search(r"options: \[([^\]]+)\]", preflight)[1]
        self.assertEqual({p.strip() for p in choices.split(",")}, set(ci.machine_projects()))

    def test_consumer_paths_follow_fixture_routing(self):
        public = set(ci.route(None)["fixtures"])
        names = [name for cases in CASES.values() for name, _ in cases]
        self.assertEqual(len(names), len(set(names)))
        for group, cases in CASES.items():
            for name, fixture in cases:
                with self.subTest(group=group, case=name):
                    path = ci.TESTS / fixture
                    self.assertTrue((ci.ROOT / path).is_file(), path)
                    self.assertEqual(path.is_relative_to(ci.BRIDGE_TESTS), group == "bridge")
                    self.assertEqual(str(path) in public, group != "bridge")

    def test_minimal_consumers_use_only_the_lean_distribution(self):
        edges = graph(ci.ROOT)
        for name, fixture in CASES["minimal"]:
            with self.subTest(case=name):
                self.assertTrue(expected_modules(edges, ci.ROOT / ci.TESTS / fixture, minimal=True))

    def test_cache_writers_and_readers_agree(self):
        def keys(project, role="build"):
            with patch.object(ci, "git", return_value=b""), redirect_stdout(StringIO()) as output:
                ci.cache_keys(Path(project), role)
            return dict(re.findall(r"^(\w+)_key=(.+)$", output.getvalue(), re.MULTILINE))

        core = keys(".")["owned"]
        self.assertEqual(keys(".", "reader"), {"core": core})
        self.assertEqual(keys(".", "consumer"), {})
        bridge = keys(ci.BRIDGE)
        self.assertEqual(bridge["core"], core)
        self.assertTrue(bridge["owned"].startswith("bridge-"))
        machine = keys("ZF171/formalization")
        self.assertEqual(machine["core"], core)
        self.assertEqual(machine["bridge"], bridge["owned"])
        self.assertTrue(machine["owned"].startswith("ZF171-"))
        self.assertEqual(set(keys("B279/formalization")), {"core", "owned"})
        self.assertEqual(set(keys("I3-380")), {"owned"})

    def test_split_matrices_cover_all_machines_once(self):
        with redirect_stdout(StringIO()) as output:
            ci.plan("")
        plan = {key: json.loads(value) for key, value in
                (line.split("=", 1) for line in output.getvalue().splitlines())}
        names = []
        for matrix in ("machines", "bridge_machines"):
            for machine in plan[matrix]:
                needs_bridge = ci.dependencies(Path(machine["project"])) & {ci.PORT, ci.BRIDGE}
                self.assertEqual(bool(needs_bridge), matrix == "bridge_machines")
                names.append(machine["name"])
        self.assertCountEqual(names, ci.machine_projects().keys())

    def test_unknown_input_and_dispatch(self):
        result = ci.route(None)
        self.assertEqual(ci.route({Path(".github/workflows/check.yml")}), result)
        machines = {s.parent.parent.name for s in ci.ROOT.glob("*/scripts/check.sh")}
        self.assertEqual({m["name"] for m in result["machines"]}, machines)


class ImportAffectedRouting(unittest.TestCase):
    """Small source repositories make the dependency decisions observable."""

    def setUp(self):
        workspace = tempfile.TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        self.root = Path(workspace.name).resolve()
        root_patch = patch.object(ci, "ROOT", self.root)
        root_patch.start()
        self.addCleanup(root_patch.stop)
        self.write("Turing/Base.lean", "module\nimport Std\n")
        self.write("Turing/Derived.lean", "module\npublic import Turing.Base\n")
        self.write("Turing/Unrelated.lean", "module\nimport Std\n")
        self.write("Turing/Unused.lean", "module\nimport Std\n")
        self.write("Vendor/CryptidsPort/Bridge/TuringCryptids/Adapter.lean",
                   "module\npublic import Turing.Derived\n")
        self.write(".github/tests/Logic/Interface.lean", "module\nimport Turing.Base\n")
        self.write(".github/tests/Bridge/CryptidsRegister.lean", "module\nimport TuringCryptids.Adapter\n")
        self.machine("Direct", "Turing.Derived")
        self.machine("ViaBridge", "TuringCryptids.Adapter", bridge=True)
        self.machine("Separate", "Turing.Unrelated")
        self.machine("Independent", "Std", core=False)

    def write(self, name, contents):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents)

    def machine(self, name, imported, *, core=True, bridge=False):
        self.write(f"{name}/scripts/check.sh", "#!/bin/sh\n")
        self.write(f"{name}/formalization/comparator.json", "{}")
        self.write(f"{name}/formalization/lakefile.toml", f'name = "{name}"\n[[lean_lib]]\nname = "Consumer"\n')
        packages = []
        if core:
            packages += [{"type": "path", "dir": "../.."}, {"type": "path", "dir": "../../Vendor"}]
        if bridge:
            packages += [{"type": "path", "dir": "../../Vendor/CryptidsPort"},
                         {"type": "path", "dir": "../../Vendor/CryptidsPort/Bridge"}]
        self.write(f"{name}/formalization/lake-manifest.json", json.dumps({"packages": packages}))
        self.write(f"{name}/formalization/Consumer.lean", f"module\nimport {imported}\n")

    def check_change(self, *paths, machines=(), bridge=False):
        result = ci.route({Path(path) for path in paths})
        self.assertEqual({machine["name"] for machine in result["machines"]}, set(machines))
        self.assertTrue(result["public"])
        self.assertTrue(result["ownership"])
        self.assertEqual(result["bridge"], bridge)
        self.assertEqual(result["fixtures"], [".github/tests/Logic/Interface.lean"])
        return result

    def test_indirect_machine_and_optional_bridge_imports(self):
        self.check_change("Turing/Base.lean", machines={"Direct", "ViaBridge"}, bridge=True)
        self.check_change("Turing/Unrelated.lean", machines={"Separate"})

    def test_missing_script_or_comparator_cannot_drop_a_machine(self):
        (self.root / "Direct/scripts/check.sh").unlink()
        with self.assertRaisesRegex(ValueError, "Missing scripts/check.sh.*Direct"):
            ci.route(None)
        self.write("Direct/scripts/check.sh", "")
        (self.root / "Direct/formalization/comparator.json").unlink()
        with self.assertRaisesRegex(ValueError, "missing comparator.json.*Direct"):
            ci.route(None)

    def test_same_line_import_and_minimal_closure(self):
        path = "Direct/formalization/Consumer.lean"
        self.write(path, "module import Std import Turing.Unused\n")
        self.check_change("Turing/Unused.lean", machines={"Direct"})
        edges = {"Turing.Unused": {"Mathlib.Data.Nat.Basic"}}
        with self.assertRaisesRegex(ValueError, "Mathlib"):
            expected_modules(edges, self.root / path, minimal=True)
        edges["Turing.Unused"] = {"Std"}
        self.assertEqual(expected_modules(edges, self.root / path, minimal=True), {"Turing.Unused"})

    def test_escaped_import_keeps_affected_machine(self):
        self.write("Separate/formalization/Consumer.lean", "module\nimport «Turing».«Base»\n")
        self.check_change("Turing/Base.lean", machines={"Direct", "ViaBridge", "Separate"}, bridge=True)

    def test_direct_local_package_change_reaches_its_consumers(self):
        manifest = self.root / "Separate/formalization/lake-manifest.json"
        data = json.loads(manifest.read_text())
        data["packages"].append({"type": "path", "dir": "../../Direct/formalization"})
        manifest.write_text(json.dumps(data))
        result = ci.route({Path("Direct/formalization/Consumer.lean")})
        self.assertEqual({m["name"] for m in result["machines"]}, {"Direct", "Separate"})
        self.assertFalse(result["public"])
        inputs, outputs = ci.layers(Path("Separate/formalization"))["machine"]
        dependency = Path("Direct/formalization")
        self.assertIn(dependency, inputs)
        self.assertIn(dependency, outputs)

    def test_unused_component_still_runs_full_public_checks(self):
        self.check_change("Turing/Unused.lean")

    def test_reverse_import_cycles_and_comments(self):
        self.write("Turing/Base.lean", "module\nimport Turing.Derived\n")
        self.write("Separate/formalization/Consumer.lean",
                   'module\nimport Turing.Unrelated\n/- import Turing.Base -/\ndef note := "import Turing.Derived"\n')
        self.check_change("Turing/Base.lean", machines={"Direct", "ViaBridge"}, bridge=True)

    def test_deleted_unknown_and_build_input_fallbacks(self):
        consumers = {"Direct", "ViaBridge", "Separate"}
        for changed in ("Turing/Deleted.lean", "Turing/settings.json", "lakefile.toml", "lean-toolchain"):
            self.check_change(changed, machines=consumers, bridge=True)
        # Cached bytecode cannot make a removed source module safe to narrow.
        self.write(".lake/build/lib/lean/Turing/Deleted.olean", "stale")
        self.check_change("Turing/Deleted.lean", machines=consumers, bridge=True)

    def test_both_sides_of_component_rename_trigger_fallback(self):
        self.check_change("Turing/OldName.lean", "Turing/Derived.lean",
                          machines={"Direct", "ViaBridge", "Separate"}, bridge=True)

    def test_declared_source_directory_outside_project(self):
        self.write("Separate/formalization/lakefile.toml",
                   'name = "Separate"\n[[lean_lib]]\nname = "Extra"\nsrcDir = "../source"\n')
        self.write("Separate/source/Extra.lean", "module\nimport Turing.Base\n")
        self.check_change("Turing/Base.lean", machines={"Direct", "ViaBridge", "Separate"}, bridge=True)

    def test_transitive_local_package_imports(self):
        manifest = self.root / "Separate/formalization/lake-manifest.json"
        data = json.loads(manifest.read_text())
        data["packages"].append({"type": "path", "dir": "../../LocalSupport"})
        manifest.write_text(json.dumps(data))
        self.write("LocalSupport/lakefile.toml", 'name = "LocalSupport"\n[[lean_lib]]\nname = "Support"\n')
        self.write("LocalSupport/Support.lean", "module\nimport Turing.Base\n")
        self.check_change("Turing/Base.lean", machines={"Direct", "ViaBridge", "Separate"}, bridge=True)

    def test_dynamic_or_unreadable_layout_keeps_its_consumer(self):
        self.write("Separate/formalization/lakefile.lean", "import Lake\n")
        self.check_change("Turing/Unused.lean", machines={"Separate"})
        (self.root / "Separate/formalization/lakefile.lean").unlink()
        self.write("Separate/formalization/Consumer.lean", "/- unfinished import")
        self.check_change("Turing/Unused.lean", machines={"Separate"})

    def test_unreadable_shared_graph_falls_back(self):
        self.write("Turing/Derived.lean", "/- unfinished import")
        self.check_change("Turing/Base.lean", machines={"Direct", "ViaBridge", "Separate"}, bridge=True)

    def test_changed_machine_is_kept_when_shared_component_is_unrelated(self):
        self.check_change("Turing/Unused.lean", "Direct/formalization/Consumer.lean", machines={"Direct"})


if __name__ == "__main__":
    unittest.main()

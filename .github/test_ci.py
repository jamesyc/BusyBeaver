"""Regression checks for publication routing (run from the repository root)."""
from pathlib import Path
import unittest

import ci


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
        fixture = ".github/checks/Imports/Register.lean"
        self.assertEqual(self.check_route([fixture], public=True)["fixtures"], [fixture])
        self.check_route([".github/checks/CryptidsRegister.lean"], bridge=True)
        self.assertTrue(self.check_route([".github/checks/OwnershipFixtures/Foreign.lean"],
                                         public=True)["ownership"])

    def test_unknown_input_and_dispatch(self):
        result = ci.route(None)
        self.assertEqual(ci.route({Path(".github/workflows/check.yml")}), result)
        machines = {s.parent.parent.name for s in ci.ROOT.glob("*/scripts/check.sh")}
        self.assertEqual({m["name"] for m in result["machines"]}, machines)


if __name__ == "__main__":
    unittest.main()

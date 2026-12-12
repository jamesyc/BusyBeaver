"""Check the source scanner on syntax that changes dependency classification."""
from pathlib import Path
import tempfile
import unittest

from check_consumers import lake_jobs
from check_library import caller_import_errors
from library_graph import build_times, component_report, closure, graph, import_entries, imports


class ImportScanner(unittest.TestCase):
    def test_job_count_includes_cached_work_without_calling_it_a_build(self):
        self.assertEqual(lake_jobs(["✔ [2/5] Built Turing.A (3s)", "⚠ [3/5] Replayed Turing.B",
                                    "✔ [4/5] Built Consumer (1s)", "Build completed successfully (5 jobs)."]),
                         (5, 2, 1))
        self.assertEqual(lake_jobs(["Build completed successfully (5 jobs)."]), (5, 0, 0))

    def test_component_timings_exclude_cache_and_count_shared_imports_once(self):
        times = build_times(["✔ [1/4] Built Turing.A (900ms)", "✔ [2/4] Built Turing.B (2.1s)",
                             "⚠ [3/4] Replayed Turing.C (3s)", "✔ [4/4] Built Foundation.F (5s)"])
        self.assertEqual(times, {"Turing.A": .9, "Turing.B": 2.1})
        edges = {"Turing.A": {"Foundation.F"}, "Turing.B": {"Turing.A"},
                 "Turing.C": {"Turing.B", "Turing.A"}, "Turing.D": {"Turing.C"}}
        report = component_report(edges, times, ["Turing.C"])
        self.assertIn("`Turing.C` | 3 | 1 | Foundation | 2 | 3.00s", report)
        self.assertIn("| 0 | —", component_report(edges, {}, ["Turing.A"]))

    def test_imports_share_lines_and_stop_at_the_first_declaration(self):
        self.assertEqual(imports("module import Std import Lean\n"), ["Std", "Lean"])
        self.assertEqual(imports("module\nimport Std /- notes -/ public meta import Lean"), ["Std", "Lean"])
        self.assertEqual(imports("prelude import Init\ndef x := 1\nimport Fake"), ["Init"])
        with self.assertRaises(ValueError):
            imports("module import Turing.«unsupported.path»")

    def test_comments_modifiers_whitespace_and_strings(self):
        text = '''module
  public /- outer /- import False.Nested -/ -/ import Turing.Real
meta import all\n  Lean.Elab.Command
-- import False.Line
/-!\nimport False.Documentation\n-/
def text := "import False.String"
def raw := r##"\nimport False.Raw\n"##
'''
        self.assertEqual(import_entries(text), [("Turing.Real", False), ("Lean.Elab.Command", True)])
        self.assertEqual(import_entries('module import Std /- import all Hidden -/'), [("Std", False)])

    def test_escaped_and_same_line_header_imports(self):
        self.assertEqual(imports("module public meta import «Turing».«Base» import Std"),
                         ["Turing.Base", "Std"])
        self.assertEqual(imports("module import Std\ndef guillemet := '«'"), ["Std"])
        with self.assertRaises(ValueError):
            imports("module import Turing.???")

    def test_unclosed_comment_is_an_error(self):
        with self.assertRaises(ValueError):
            imports("/- unfinished import Turing.Fake")

    def test_closure_respects_external_boundaries(self):
        edges = {"Turing.A": {"Std"}, "Turing.B": {"Turing.A"},
                 "Turing.C": {"Turing.B", "Mathlib.Data.Nat.Basic"}}
        self.assertEqual(closure(edges, ["Turing.B"]), {"Turing.A", "Turing.B", "Std"})
        self.assertEqual(closure(edges, ["Turing.C"]),
                         {"Turing.A", "Turing.B", "Turing.C", "Std", "Mathlib.Data.Nat.Basic"})

    def test_graph_reads_each_module(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "Turing").mkdir()
            (root / "Turing/A.lean").write_text("module\n  import Std\n")
            self.assertEqual(graph(root), {"Turing.A": {"Std"}})

    def test_stale_artifact_cannot_hide_a_deleted_caller_import(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "Turing").mkdir()
            (root / "Turing/A.lean").write_text("module\nimport Std\n")
            (root / "Consumer.lean").write_text(
                "module\nimport Turing.A\nimport «Turing».«Deleted»\n")
            cache = root / ".lake/build/lib/lean/Turing"
            cache.mkdir(parents=True)
            (cache / "Deleted.olean").write_bytes(b"stale compiled artifact")
            (cache / "Ignored.lean").write_text("module\nimport Turing.CacheOnly\n")
            self.assertEqual(caller_import_errors(root, graph(root)),
                             ["Consumer.lean: missing component Turing.Deleted"])

    def test_standalone_machine_cannot_use_a_globally_present_module(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "Turing").mkdir()
            (root / "Turing/A.lean").write_text("module\nimport Std\n")
            machine = root / "Machine"
            project = machine / "formalization"
            project.mkdir(parents=True)
            manifest = project / "lake-manifest.json"
            manifest.write_text('{"packages": []}')
            (project / "Solution.lean").write_text("module\nimport «Turing».A\n")
            scripts = machine / "scripts"
            scripts.mkdir()
            (scripts / "Printer.lean").write_text("module\nimport Turing.A\n")
            self.assertEqual(sorted(caller_import_errors(root, graph(root))), [
                "Machine/formalization/Solution.lean: Turing is absent from Machine/formalization/lake-manifest.json",
                "Machine/scripts/Printer.lean: Turing is absent from Machine/formalization/lake-manifest.json",
            ])
            manifest.write_text('{"packages": [{"name": "Turing", "type": "path", "dir": "../.."}]}')
            self.assertEqual(caller_import_errors(root, graph(root)), [])

    def test_nested_package_cannot_fall_back_to_outer_manifest(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "Turing").mkdir()
            (root / "Turing/A.lean").write_text("module\nimport Std\n")
            machine = root / "Machine"
            nested = machine / "nested"
            nested.mkdir(parents=True)
            (machine / "lake-manifest.json").write_text('{"packages": [{"name": "Turing"}]}')
            (nested / "lakefile.toml").write_text('name = "Nested"\n')
            (nested / "Consumer.lean").write_text("module\nimport Turing.A\n")
            manifest = nested / "lake-manifest.json"
            diagnostic = ["Machine/nested/Consumer.lean: missing or malformed Lake manifest "
                          "Machine/nested/lake-manifest.json"]
            self.assertEqual(caller_import_errors(root, graph(root)), diagnostic)
            manifest.write_text('{"packages": [null]}')
            self.assertEqual(caller_import_errors(root, graph(root)), diagnostic)


if __name__ == "__main__":
    unittest.main()

"""Check the source scanner on syntax that changes dependency classification."""
from pathlib import Path
import importlib.util
import tempfile
import unittest

from library_graph import closure, graph, imports, source_code, std_modules

_checker_spec = importlib.util.spec_from_file_location(
    "check_library", Path(__file__).with_name("check-library.py"))
_checker = importlib.util.module_from_spec(_checker_spec)
_checker_spec.loader.exec_module(_checker)


class ImportScanner(unittest.TestCase):
    def test_comments_modifiers_whitespace_and_strings(self):
        text = '''module
  public /- outer /- import False.Nested -/ -/ import Turing.Real
meta import all\n  Lean.Elab.Command
-- import False.Line
/-!\nimport False.Documentation\n-/
def text := "import False.String"
def raw := r##"\nimport False.Raw\n"##
'''
        self.assertEqual(imports(text), ["Turing.Real", "Lean.Elab.Command"])
        self.assertEqual(text.count("\n"), source_code(text).count("\n"))

    def test_unclosed_comment_is_an_error(self):
        with self.assertRaises(ValueError):
            imports("/- unfinished import Turing.Fake")

    def test_closure_respects_external_boundaries(self):
        edges = {"Turing.A": {"Std"}, "Turing.B": {"Turing.A"},
                 "Turing.C": {"Turing.B", "Mathlib.Data.Nat.Basic"}}
        self.assertEqual(std_modules(edges), ["Turing.A", "Turing.B"])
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
                "module\nimport Turing.A\nimport Turing.Deleted\n")
            cache = root / ".lake/build/lib/lean/Turing"
            cache.mkdir(parents=True)
            (cache / "Deleted.olean").write_bytes(b"stale compiled artifact")
            (cache / "Ignored.lean").write_text("module\nimport Turing.CacheOnly\n")
            self.assertEqual(_checker.caller_import_errors(root, graph(root)),
                             ["Consumer.lean: missing component Turing.Deleted"])


if __name__ == "__main__":
    unittest.main()

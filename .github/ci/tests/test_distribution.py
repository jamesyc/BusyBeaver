"""Regression checks for export failure and consumer artifact validation."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import check_consumers as consumers

ROOT = consumers.ROOT


class DistributionTests(unittest.TestCase):
    def setUp(self):
        temp_root = Path(tempfile.gettempdir()).resolve()
        if temp_root.is_relative_to(ROOT):
            temp_root = ROOT.parent
        workspace = tempfile.TemporaryDirectory(prefix="turing-distribution-", dir=temp_root)
        self.addCleanup(workspace.cleanup)
        self.work = Path(workspace.name)

    def test_failed_bridge_export_can_retry_and_repairs_changed_provider(self):
        export = self.work / "export"
        command = ["bash", str(ROOT / "Turing/export.sh"), "--bridge", str(export)]
        env = os.environ.copy()
        env["CRYPTIDS_UPSTREAM"] = str(self.work / "missing")
        result = subprocess.run(command, env=env, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(export.exists())
        self.assertEqual(list(self.work.iterdir()), [])

        del env["CRYPTIDS_UPSTREAM"]
        subprocess.run(command, env=env, capture_output=True, text=True, check=True)
        provider = export / "Vendor/CryptidsPort"
        prepared = provider / ".lake/config/prepared/Cryptids"
        source = next(prepared.rglob("*.lean"))
        original = source.read_bytes()
        source.write_bytes(original + b"\n-- modified generated copy\n")
        extra = prepared / "Added.lean"
        extra.write_text("module\n")
        ready = ["python3", str(provider / "prepare.py")]
        result = subprocess.run(ready, env=env, capture_output=True, text=True, check=True)
        self.assertIn("provider prepared", result.stdout)
        self.assertEqual(source.read_bytes(), original)
        self.assertFalse(extra.exists())
        result = subprocess.run(ready, env=env, capture_output=True, text=True, check=True)
        self.assertIn("provider ready", result.stdout)

    def test_bridge_cannot_pass_with_missing_source_or_build_roots(self):
        directories = {}
        for package in ("Consumer", "Turing", "TuringCryptids"):
            root = self.work / package
            root.mkdir()
            build = root / "build"
            build.mkdir()
            directories[package] = (str(root), str(build))
        packages = json.dumps([[pkg, *paths] for pkg, paths in directories.items()])
        source = self.work / "Consumer/Consumer.lean"
        source.write_text("module\nimport TuringCryptids.CGB2\n")
        (self.work / "Consumer/build/Consumer.olean").touch()
        with mock.patch.object(consumers.subprocess, "check_output", return_value=packages):
            with self.assertRaisesRegex(RuntimeError, "no Turing source modules"):
                consumers.check_artifacts(self.work, source, "bridge", "bridge", {})
            (self.work / "Turing/build").rmdir()
            with self.assertRaisesRegex(RuntimeError, "missing source or build root"):
                consumers.check_artifacts(self.work, source, "bridge", "bridge", {})


if __name__ == "__main__":
    unittest.main()

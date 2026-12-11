"""Exercise the public-axiom audit with accepted and rejected temporary modules."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
(ROOT / ".lake").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix="contract-audit-", dir=ROOT / ".lake") as temporary:
    work = Path(temporary)
    (work / "ContractFixtures").mkdir()
    fixtures = {
        "Good": "public theorem Turing.ContractTest.reflexive (n : Nat) : n = n := rfl\n",
        "Bad": "public axiom Turing.ContractTest.untrusted : False\n",
    }
    for name, declaration in fixtures.items():
        source = work / "ContractFixtures" / (name + ".lean")
        source.write_text("module\nimport Std\n" + declaration)
        subprocess.run(["lean", "-R", str(work), "-o", str(source.with_suffix(".olean")), str(source)], check=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(work) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
    for name, accepted in [("Good", True), ("Bad", False)]:
        result = subprocess.run(["lean", "--run", ".github/checks/ModuleContracts.lean", "ContractFixtures." + name],
                                cwd=ROOT, env=env, text=True, capture_output=True)
        if (result.returncode == 0) != accepted:
            raise SystemExit(f"Unexpected {name} audit outcome:\n{result.stdout}\n{result.stderr}")
        if accepted:
            report = json.loads(result.stdout)
            if not report["declarations"] or report["declarations"][0]["axioms"]:
                raise SystemExit("Accepted fixture did not produce its actual axiom-free declaration")
        elif "forbidden axioms" not in result.stdout + result.stderr:
            raise SystemExit("Negative fixture failed for a reason other than its forbidden axiom")
print("Public contract audit accepts an ordinary proof and rejects an added axiom.")

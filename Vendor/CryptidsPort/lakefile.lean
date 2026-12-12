import Lake
open Lake DSL

-- Lake compiles this configuration before looking up any Cryptids source module.
run_cmd do
  let preparePath := (__dir__ : System.FilePath) / "prepare.py"
  let recipe := "d7d17e7354446cc0569c1a446099bdb2b4baa71267455cc23555ea14eb872309"
  let result ← IO.Process.output {
    cmd := "python3", args := #[preparePath.toString, "--expected-recipe", recipe] }
  unless result.exitCode == 0 do
    throwError "Cryptids preparation failed:\n{result.stdout}{result.stderr}"

package Cryptids where
  weakLeanArgs := #["-j1", "-M4096"]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @
  "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib Cryptids where
  srcDir := ".lake/config/prepared"
  globs := #[.submodules `Cryptids]

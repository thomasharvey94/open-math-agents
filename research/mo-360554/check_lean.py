"""Recheck this package using an existing checkout of the pinned Mathlib project."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="built Lake project with the pinned Mathlib")
    args = parser.parse_args()
    project = args.project.resolve()
    source = Path(__file__).resolve().parent
    env = os.environ.copy()
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=project, text=True).strip()
    with tempfile.TemporaryDirectory() as scratch:
        build = Path(scratch)
        env["LEAN_PATH"] = str(build) + os.pathsep + lean_path

        def check(root, file, output=None):
            print("Checking", file.name, flush=True)
            cmd = ["lean", "--root=" + str(root), "-j", "1"]
            if output:
                cmd += ["-o", str(output)]
            subprocess.run(cmd + [str(file)], cwd=project, env=env, check=True)

        formal = source / "formal"
        check(formal, formal / "Scan.lean", build / "Scan.olean")
        for directory, module in [("grid", "Grid"), ("formal", "PhaseWords"),
                                  ("certification", "PoissonTruncation")]:
            check(source / directory, source / directory / (module + ".lean"), build / (module + ".olean"))
        continuous = source / "continuous"
        for module in ("CellLaw", "PhaseLaw", "WordCount", "IntegerScan", "ScaleLaw",
                       "ScanProbability", "ScaleProbability", "ExecutableProbability",
                       "TwoStripWords", "TwoStripDP", "Twelve", "DPTable", "QueueExample",
                       "ScanEnclosure", "WidthContinuity", "ArbitraryWidth", "BandLaw",
                       "WidthError", "RateWidthError", "QueueRate"):
            check(continuous, continuous / (module + ".lean"), build / (module + ".olean"))
        statements = build / "OMAStatements"
        statements.mkdir()
        dependency = statements / "S_mo_360554.lean"
        shutil.copyfile(formal / "statements" / "mo-360554.lean", dependency)
        check(build, dependency, dependency.with_suffix(".olean"))
        audit = build / "Audit.lean"
        # Build the project-format proof as an importable module for the axiom audit.
        primary = build / "PoissonWindowSolution.lean"
        shutil.copyfile(formal / "proofs" / "mo-360554.lean", primary)
        check(build, primary, primary.with_suffix(".olean"))
        audit.write_text("import PoissonWindowSolution\n#print axioms OMA.solution\n", encoding="utf-8")
        check(build, audit)


if __name__ == "__main__":
    main()

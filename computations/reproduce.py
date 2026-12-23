"""Replay manuscript computations from the adjacent files. See README.md."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

# Keys identify transcripts. Two entries invoke an alternative mode.
CHECKS = """verify85 cross85 original85 upper89 support90 band88 low88 profile88
verify84 lift84 join84 caps84 sharp82 witness81 moderate85 noisecheck85
amplitude86 classify86 islands86 repeat86 intervals87 zero89 mid89
orbitcoeff89 price90 rank90 tie91""".split()
EXAMPLES = "coupled81 replay81 replay82 scale82 fold83 trajectory88 tiecheck91".split()
MODES = {"cross85": ["verify85.py", "cross"], "original85": ["verify85.py", "original"]}


def replay(name):
    env = os.environ.copy()
    for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
        env[var] = "1"
    env.pop("PYTHONOPTIMIZE", None)
    env["PYTHONUTF8"] = "1"
    command = [sys.executable, "-B"]
    if name in CHECKS:
        command.append("-S")
    command += MODES.get(name, [name + ".py"])
    run = subprocess.run(command, cwd=ROOT, env=env, text=True, encoding="utf-8",
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if run.stderr:
        print(name, run.stderr, file=sys.stderr, flush=True)
    if run.returncode:
        raise RuntimeError(f"{name} exited with code {run.returncode}\n{run.stdout}")
    expected = (ROOT / (name + ".log")).read_text(encoding="utf-8-sig").splitlines()
    actual = run.stdout.splitlines()
    if not expected or not actual:
        raise RuntimeError(f"{name} has an empty transcript")
    if actual != expected:
        print(f"Transcript differs for {name}. Actual output follows.\n{run.stdout}", flush=True)
        return False
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", choices=["checks", "examples", "all"], default="checks")
    parser.add_argument("-j", type=int, default=1, help="concurrent jobs, default one")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions")
    if args.j < 1:
        parser.error("choose at least one job")
    names = {"checks": CHECKS, "examples": EXAMPLES, "all": CHECKS + EXAMPLES}[args.group]
    failed = []
    with ThreadPoolExecutor(args.j) as pool:
        runs = {pool.submit(replay, name): name for name in names}
        for future in as_completed(runs):
            name = runs[future]
            try:
                if future.result():
                    print("MATCH", name, flush=True)
                    continue
            except Exception as exc:
                print(name, exc, file=sys.stderr)
            failed.append(name)
    if failed:
        raise SystemExit("Review these runs: " + ", ".join(sorted(failed)))
    print(f"All {len(names)} transcripts matched.")


if __name__ == "__main__":
    main()

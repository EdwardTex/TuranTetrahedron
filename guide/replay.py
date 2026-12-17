"""Elaborate historical Lean snapshots in isolated directories with the pinned Mathlib."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
HISTORY = HERE / "history"
FORMAL = ROOT / "fusion/formal"


def replay(directory):
    files = {p.stem: p for p in directory.glob("*.lean")}
    with tempfile.TemporaryDirectory(prefix="turan-lean-") as temp:
        env = os.environ.copy()
        env["LEAN_PATH"] = temp + os.pathsep + mathlib
        done = set()
        while len(done) < len(files):
            for name, src in files.items():
                if name in done:
                    continue
                imports = re.findall(r"^import\s+(\S+)", src.read_text(), re.M)
                if any(s in files and s not in done for s in imports):
                    continue
                run = subprocess.run(["lean", "-j2", "-R", str(directory),
                                      "-o", str(Path(temp) / (name + ".olean")), str(src)],
                                     cwd=FORMAL, env=env, text=True, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT)
                if run.returncode or "sorryAx" in run.stdout or "uses 'sorry'" in run.stdout:
                    print(f"FAIL {directory.name}/{src.name}\n{run.stdout[:1600]}", flush=True)
                    return False
                done.add(name)
                break
            else:
                raise RuntimeError("Cyclic imports in " + str(directory))
    print(f"PASS {directory.name} ({len(done)})", flush=True)
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("topics", nargs="*", help="folder names under guide/history")
    parser.add_argument("--jobs", default=2, type=int)
    args = parser.parse_args()
    groups = sorted({p.parent for p in HISTORY.glob("*/*.lean")})
    if args.topics:
        wanted = set(args.topics)
        if wanted - {p.name for p in groups}:
            parser.error("Unknown topic")
        groups = [p for p in groups if p.name in wanted]
    if not groups:
        parser.error("No topics found")
    mathlib = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                     cwd=FORMAL, text=True).strip()
    subprocess.run(["lean", "--version"], cwd=FORMAL, check=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        status = list(pool.map(replay, groups))
    raise SystemExit(0 if all(status) else 1)

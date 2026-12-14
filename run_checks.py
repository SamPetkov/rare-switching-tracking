"""Run the companion's checks from a fresh interpreter for each file."""

from pathlib import Path
import subprocess
import sys


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the exact assertions are checked.")
    root = Path(__file__).resolve().parent
    jobs = [
        ["checks/check_bsc_gain.py"],
        ["checks/check_counter.py"],
        ["checks/check_memory_barrier.py"],
        ["checks/check_memory_discount.py"],
        ["checks/check_memory_passage.py"],
        ["checks/check_thresholds.py"],
    ]
    for job in jobs:
        result = subprocess.run(
            [sys.executable, "-B", *job], cwd=root,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode:
            sys.stdout.buffer.write(result.stdout)
            raise SystemExit(result.returncode)
        print("PASS", " ".join(job), flush=True)


if __name__ == "__main__":
    main()

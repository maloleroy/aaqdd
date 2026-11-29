"""Compare two C++ prompt builds on identical shared additive diagrams."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import time


def measure(old: Path, new: Path, repeats: int) -> dict:
    rows = []
    for n in (8, 10, 12):
        gates = [f"h q[{i}];" for i in range(n) for _ in range(2)]
        source = "\n".join([f"qubit[{n}] q;", *gates, "@intervals;", ""])
        expected = None
        trials = []
        for i in range(repeats):
            trial = {}
            order = [("before", old), ("after", new)]
            for label, binary in order if i % 2 == 0 else reversed(order):
                start = time.perf_counter()
                output = subprocess.check_output([binary, "-"], input=source, text=True, timeout=60)
                trial[label] = time.perf_counter() - start
                endpoints = [line for line in output.splitlines() if line.startswith("~ interval ")]
                if len(endpoints) != 2**n:
                    raise ValueError("incomplete amplitude table")
                digest = hashlib.sha256("\n".join(endpoints).encode()).hexdigest()
                if expected is not None and expected != digest:
                    raise ValueError("different amplitude tables")
                expected = digest
            trials.append(trial)
        rows.append(dict(qubits=n, gates=len(gates), table_sha256=expected, seconds=trials))
    return dict(
        before_sha256=hashlib.sha256(old.read_bytes()).hexdigest(),
        after_sha256=hashlib.sha256(new.read_bytes()).hexdigest(),
        platform=platform.platform(),
        rows=rows,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("a positive repeat count is required")
    args.output.write_text(
        json.dumps(measure(args.before, args.after, args.repeats), indent=2) + "\n"
    )

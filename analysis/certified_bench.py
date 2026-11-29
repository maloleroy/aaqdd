"""Measure the native proved kernel with exact, pruned, and interfering circuits."""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import platform
import random
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def cases():
    for n in (64, 1024, 4096):
        ghz = ["h 0", *(f"cx {i - 1} {i}" for i in range(1, n))]
        yield "ghz", n, 2, ghz, "1" * n
        if n == 4096:
            yield "ghz_marginal", n, 2, ghz, "1" + "?" * (n - 2) + "1"
    # Near recurrence of the HT rotation leaves a small |1> component.
    gates = ["h 0", "t 0"] * 407 + ["cx 0 1"]
    for budget in (1, 2):
        yield "near_recurrence", 2, budget, gates, "11"
    rng = random.Random(1729)
    n = 8
    gates = []
    for layer in range(6):
        gates.extend(f"{rng.choice(('h', 's', 't', 'h'))} {i}" for i in range(n))
        gates.extend(f"cx {i} {i + 1}" for i in range(layer % 2, n - 1, 2))
    for budget in (1, 4, 16):
        yield "layered", n, budget, gates, "0" * n


def measure(repeats: int) -> dict:
    rows = []
    binary = ROOT / ".lake/build/bin/aaqdd-cert"
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "circuit.aaqdd"
        rss = Path(tmp) / "rss"
        for name, n, budget, gates, query in cases():
            source.write_text("\n".join(gates) + "\n")
            runs = []
            for _ in range(repeats):
                command = [str(binary), str(n), str(budget), str(source), query]
                start = time.perf_counter()
                text = subprocess.check_output(
                    ["/usr/bin/time", "-f", "%M", "-o", str(rss), *command],
                    text=True,
                    timeout=60,
                )
                runs.append(
                    {"seconds": time.perf_counter() - start, "rss_kib": int(rss.read_text())}
                )
                result = dict(line.split(" ", 1) for line in text.splitlines())
                if int(result["terms"]) > budget:
                    raise ValueError("width violation")
                if name.startswith("ghz") and (result["radius"], result["probability"]) != (
                    "0",
                    "1/2 1/2",
                ):
                    raise ValueError("unexpected GHZ result")
                if (
                    name == "near_recurrence"
                    and budget == 1
                    and not (0 < Fraction(result["radius"]) < Fraction(21, 10000))
                ):
                    raise ValueError("lost small-tail certificate")
            rows.append(
                dict(
                    case=name,
                    qubits=n,
                    gates=len(gates),
                    budget=budget,
                    query=query,
                    result=result,
                    runs=runs,
                )
            )
    return dict(
        commit=subprocess.check_output(["git", "-C", ROOT, "rev-parse", "HEAD"], text=True).strip(),
        lean=subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip(),
        cpu=next(
            line.split(":", 1)[1].strip()
            for line in Path("/proc/cpuinfo").read_text().splitlines()
            if line.startswith("model name")
        ),
        platform=platform.platform(),
        repeats=repeats,
        rows=rows,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--output", type=Path, required=True)
    options = parser.parse_args()
    if options.repeats < 1:
        parser.error("a positive repeat count is required")
    options.output.write_text(json.dumps(measure(options.repeats), indent=2) + "\n")

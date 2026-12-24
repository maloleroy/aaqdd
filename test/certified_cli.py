"""Check the native CLI against an independent dense complex state evolution."""

import cmath
import math
from pathlib import Path
import subprocess
import tempfile
import unittest

BINARY = Path(__file__).resolve().parents[1] / ".lake/build/bin/aaqdd-cert"


def parse_number(value: str) -> float:
    """Read an integer or a ratio printed by the Lean CLI."""
    numerator, _, denominator = value.partition("/")
    return float(numerator) / float(denominator or "1")


def dense(n, gates):
    vector = [1 + 0j] + [0j] * (2**n - 1)
    for instruction in gates:
        name, *indices = instruction.split()
        target = 1 << (n - 1 - int(indices[-1]))
        control = 1 << (n - 1 - int(indices[0])) if len(indices) == 2 else 0
        for j in range(len(vector)):
            if j & target or (j & control) != control:
                continue
            a, b = vector[j], vector[j + target]
            match name.removeprefix("c"):
                case "x":
                    a, b = b, a
                case "h":
                    a, b = (a + b) / math.sqrt(2), (a - b) / math.sqrt(2)
                case "s":
                    b *= 1j
                case "t":
                    b *= cmath.exp(1j * math.pi / 4)
                case _:
                    raise ValueError(name)
            vector[j], vector[j + target] = a, b
    return vector


class CertifiedCLI(unittest.TestCase):
    def test_coherent_controls_and_truncation(self):
        gates = ["h 2", "h 1", "cx 2 0", "cs 1 2", "ch 0 1", "t 2", "ct 1 0",
                 "h 0", "s 1", "x 2", "cx 1 2"]
        reference = dense(3, gates)
        with tempfile.TemporaryDirectory() as tmp:
            circuit = Path(tmp, "circuit")
            circuit.write_text("\n".join(gates))
            for budget in (1, 3, 64):
                squared_error = 0
                for j, exact in enumerate(reference):
                    words = subprocess.check_output(
                        [BINARY, "3", str(budget), circuit, f"{j:03b}"], text=True
                    ).splitlines()
                    rows = dict(line.split(" ", 1) for line in words)
                    self.assertLessEqual(int(rows["terms"]), budget)

                    def component(key: str) -> float:
                        a, b = map(parse_number, rows[key].split())
                        return a + b * math.sqrt(2)

                    center = complex(component("real"), component("imag"))
                    radius = parse_number(rows["radius"])
                    lo, hi = map(parse_number, rows["probability"].split())
                    self.assertLessEqual(lo - 1e-14, abs(exact)**2)
                    self.assertLessEqual(abs(exact)**2, hi + 1e-14)
                    squared_error += abs(center - exact)**2
                self.assertLessEqual(math.sqrt(squared_error), radius + 1e-14)
                if budget == 64:
                    self.assertEqual(radius, 0)
                else:
                    self.assertGreater(radius, 0)

    def test_partial_measurements(self):
        gates = ["h 2", "cx 2 0", "cx 2 0", "h 2", "t 2", "h 1", "cs 1 2"]
        vector = dense(3, gates)
        with tempfile.TemporaryDirectory() as tmp:
            circuit = Path(tmp, "entangle-uncompute")
            circuit.write_text("\n".join(gates))
            for budget in (1, 8):
                for mask in ("???", "?0?", "?11", "0?1", "1??"):
                    rows = dict(line.split(" ", 1) for line in subprocess.check_output(
                        [BINARY, "3", str(budget), circuit, mask], text=True
                    ).splitlines())
                    lo, hi = map(parse_number, rows["probability"].split())
                    mass = sum(abs(z)**2 for j, z in enumerate(vector)
                               if all(b == "?" or b == v for b, v in zip(mask, f"{j:03b}")))
                    self.assertLessEqual(lo - 1e-14, mass)
                    self.assertLessEqual(mass, hi + 1e-14)
                    if budget == 8 or mask == "???":
                        self.assertEqual(lo, hi)
                    self.assertNotIn("real", rows)

    def test_reject_bad_circuits_and_queries(self):
        with tempfile.TemporaryDirectory() as tmp:
            circuit = Path(tmp, "bad")
            for gates, budget, query in [
                ("cx 0 0", "1", "00"), ("h 2", "1", "00"), ("rx 0", "1", "00"),
                ("h 0", "0", "00"), ("h 0", "1", "2"), ("h 0", "1", "0x"),
            ]:
                circuit.write_text(gates)
                result = subprocess.run([BINARY, "2", budget, circuit, query], capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse(result.stdout)


if __name__ == "__main__":
    unittest.main()

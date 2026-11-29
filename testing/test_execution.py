#!/usr/bin/env python3
"""Differential execution of the same component with Wasmtime and Rocq."""

import os
import random
import re
import shutil
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent


def main():
    source = ROOT / "examples/caller-provider/component.wat"
    parser = os.environ.get("WC_TOOLS")
    if parser is None:
        local = ROOT / "src/wc-tools"
        parser = str(local) if local.exists() else shutil.which("wc-tools")
    if not parser:
        raise SystemExit("Build src/wc-tools first, or set WC_TOOLS.")
    with tempfile.TemporaryDirectory() as tmp:
        component = Path(tmp) / "component.wasm"
        subprocess.run(
            ["wasm-tools", "parse", str(source), "-o", str(component)],
            check=True,
        )
        # The theorem must concern the artifact assembled from this source,
        # not an independently hand-written approximation of its wiring.
        stripped = Path(tmp) / "proof.wasm"
        subprocess.run(
            ["wasm-tools", "strip", str(component), "-o", str(stripped)],
            check=True,
        )
        proof = (ROOT / "theories/examples/caller_provider_binary.v").read_text()
        literal = proof.split("Z.of_N n)) [", 1)[1].split("].", 1)[0]
        proof_bytes = bytes(int(n) for n in re.findall(r"\d+", literal))
        if stripped.read_bytes() != proof_bytes:
            raise SystemExit("Proof fixture drift: regenerate caller_provider_binary.v.")
        subprocess.run(
            ["wasm-tools", "validate", "--features=-multi-memory", str(component)],
            check=True,
        )
        # Subtraction detects argument reversal; wraparound distinguishes
        # canonical u32 behavior from unbounded integer arithmetic.
        cases = [
            (10, 3, 7),
            (3, 10, 4294967289),
            (0, 1, 4294967295),
            (4294967295, 4294967295, 0),
        ]
        rng = random.Random(0)
        cases += [(a, b, (a - b) % 2**32) for a, b in
                  ((rng.randrange(2**32), rng.randrange(2**32)) for _ in range(32))]
        for a, b, expected in cases:
            result = subprocess.run(
                ["wasmtime", "run", "--invoke", f"run({a}, {b})", str(component)],
                capture_output=True, text=True, check=True,
            )
            actual = result.stdout.strip()
            if actual != str(expected):
                raise SystemExit(
                    f"run({a}, {b}): expected {expected}, got {actual!r}"
                )
            rocq = subprocess.run(
                [parser, "--run-component", str(component), "run", str(a), str(b)],
                capture_output=True, text=True, check=True,
            )
            if rocq.stdout.strip() != actual:
                raise SystemExit(
                    f"run({a}, {b}): Wasmtime={actual!r}, Rocq={rocq.stdout!r}"
                )
        # Fail closed on bad API calls and unsupported input, not silently
        # truncate out-of-range integers or accept an unknown export.
        for export, args in [
            ("missing", ["1", "2"]), ("run", ["1"]),
            ("run", ["4294967296", "1"]), ("run", ["-1", "1"]),
        ]:
            rejected = subprocess.run(
                [parser, "--run-component", str(component), export, *args],
                capture_output=True, text=True,
            )
            if rejected.returncode != 1:
                raise SystemExit(f"Accepted invalid call: {export}{args}")
        # Change the actual code, not just inputs: this catches a hard-coded
        # subtraction implementation or lost argument/call wiring.
        original = source.read_text()
        variants = [
            ("add", original.replace("i32.sub", "i32.add"), lambda a, b: (a + b) % 2**32),
            ("reverse", original.replace(
                "local.get 0\n        local.get 1\n        call $subtract",
                "local.get 1\n        local.get 0\n        call $subtract",
            ), lambda a, b: (b - a) % 2**32),
        ]
        for label, text, expected_fn in variants:
            if text == original:
                raise SystemExit(f"Variant {label} did not change the source")
            wat = Path(tmp) / f"{label}.wat"
            binary = wat.with_suffix(".wasm")
            wat.write_text(text)
            subprocess.run(["wasm-tools", "parse", str(wat), "-o", str(binary)], check=True)
            subprocess.run(["wasm-tools", "validate", "--features=-multi-memory",
                            str(binary)], check=True)
            for a, b, _ in cases[:4]:
                reference = subprocess.run(
                    ["wasmtime", "run", "--invoke", f"run({a}, {b})", str(binary)],
                    capture_output=True, text=True, check=True,
                )
                actual = subprocess.run(
                    [parser, "--run-component", str(binary), "run", str(a), str(b)],
                    capture_output=True, text=True, check=True,
                )
                if actual.stdout.strip() != reference.stdout.strip() or \
                        actual.stdout.strip() != str(expected_fn(a, b)):
                    raise SystemExit(f"Variant {label}({a}, {b}) disagrees")
        # These are valid components outside the executor's core instruction /
        # memory profile. In particular SIMD must never reach WasmCert's
        # deliberately unimplemented extraction stubs.
        for label, text in [
            ("memory", original.replace("(core module $arithmetic",
                                        "(core module $arithmetic (memory 1)")),
            ("simd", original.replace("i32.sub",
                                     "i32.sub\n         v128.const i32x4 0 0 0 0\n         drop")),
        ]:
            wat = Path(tmp) / f"{label}.wat"
            binary = wat.with_suffix(".wasm")
            wat.write_text(text)
            subprocess.run(["wasm-tools", "parse", str(wat), "-o", str(binary)], check=True)
            subprocess.run(["wasm-tools", "validate", str(binary)], check=True)
            rejected = subprocess.run(
                [parser, "--run-component", str(binary), "run", "10", "3"],
                capture_output=True, text=True,
            )
            if rejected.returncode != 1 or "SIMD unsupported" in rejected.stderr:
                raise SystemExit(f"{label} did not fail closed before interpretation")
        print(f"{len(cases) + 8} Wasmtime/Rocq comparisons, 6 rejections, proof bytes match")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Regenerate the concrete proof bytes; defaults to checking, not writing."""
import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / "theories/examples/caller_provider_binary.v"
HEADER = """(** Generated reference bytes: wasm-tools parse, then wasm-tools strip.
    testing/test_execution.py checks these bytes against component.wat.
    Do not hand-maintain an independent wiring model for the proof. *)
From Stdlib Require Import List NArith ZArith.
From compcert Require Import Integers.
From Wasm Require Import datatypes.
Import ListNotations.
Open Scope N_scope.
Definition caller_provider_bytes : list byte :=
  List.map (fun n => Byte.repr (Z.of_N n)) [
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "component.wasm"
        stripped = Path(tmp) / "stripped.wasm"
        subprocess.run(
            ["wasm-tools", "parse", str(ROOT / "examples/caller-provider/component.wat"),
             "-o", str(binary)], check=True,
        )
        subprocess.run(
            ["wasm-tools", "strip", str(binary), "-o", str(stripped)], check=True,
        )
        data = stripped.read_bytes()
    body = ";\n".join(";".join(map(str, data[i:i + 24]))
                     for i in range(0, len(data), 24))
    rendered = HEADER + body + "].\n"
    if args.update:
        TARGET.write_text(rendered)
        print(f"Updated {TARGET.relative_to(ROOT)}; rebuild proofs before testing.")
    elif TARGET.read_text() != rendered:
        raise SystemExit("Proof bytes differ; run testing/generate_fixture.py --update.")
    else:
        print("Proof byte fixture matches component.wat.")


if __name__ == "__main__":
    main()

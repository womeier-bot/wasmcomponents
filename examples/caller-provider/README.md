# Caller/provider composition baseline

`component.wat` defines a subtracting provider and a caller in separate
component instances, wired through explicit imports, exports, instantiation,
and canonical lift/lower operations. It assembles into one `component.wasm`.
There is no merging, rewriting, memory, multi-memory, WASI, or CertiRocq
dependency.

From the repository root:

```sh
nix develop .#test-shell --command python3 testing/test_execution.py
```

The test assembles and validates the component with multi-memory disabled,
then invokes the same artifact with Wasmtime and the extracted Rocq executor.
It checks asymmetric, wrapping, and seeded random cases, plus addition and
reversed-caller variants. It also checks rejected calls and unsupported memory /
SIMD modules. It builds in a temporary directory.

## Verification status

The concrete composition theorem is
[`caller_provider_correct`](../../theories/examples/caller_provider_example.v).
It connects the binary's real parsed/instantiated closures to WasmCert reductions
and canonical scalar conversions, proving `(a - b) mod 2^32` for every pair of
valid `u32` arguments. The test checks the proof's reference bytes against this
WAT to prevent an unrelated hand-written model from being proved instead.

There are no abstract imported-provider behavior hypotheses or new admitted
proofs. However, this is a theorem about a **restricted component executor and
WasmCert operational semantics**, not a full component-standard refinement
theorem. `caller_provider_executor_correct` and
`caller_provider_binary_executor_correct` additionally prove that the actual
component/binary executor returns that result at fuel 100 for all valid input
pairs. This does not verify extraction or CLI parsing. The inherited
WasmCert assumptions and remaining generalization work are listed in
[VERIFICATION.md](../../VERIFICATION.md).

Manual invocation after building `src/wc-tools`:

```sh
wasm-tools parse examples/caller-provider/component.wat -o component.wasm
src/wc-tools --run-component component.wasm run 3 10
# 4294967289
```

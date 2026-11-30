WIP formalisation of the Wasm component standard

Most of the code is written by LLMs and is experimental, it is not intended to be used by others.

## Component execution and verification

The first executable fixture is
[`examples/caller-provider`](examples/caller-provider): two component instances
wired with explicit instantiation and canonical lift/lower, without merging or
multi-memory.

```sh
# Test the conformance runners themselves (standard-library Python only).
make test-runners

# Compare the same binary in Wasmtime and the extracted Rocq executor.
nix develop .#test-shell --command python3 testing/test_execution.py

# Check the explicitly selected, pinned upstream component parser cases.
nix develop .#test-shell --command python3 testing/test_component_subset.py
```

The parser retains ordered declarations and real indices/arguments; unsupported
syntax is rejected rather than replaced with placeholders. The initial executor
handles an acyclic, memory-free synchronous `u32` subset, using WasmCert for core
instantiation and execution. It does not merge or rewrite the original modules.

The Rocq syntax and decoder follow the pinned [component binary grammar](https://github.com/WebAssembly/component-model/blob/9a183e56f5c6cc3217895adf54cc4f62de4fa5c9/design/mvp/Binary.md)
and the upstream readers for [component types](submodules/wasm-tools/crates/wasmparser/src/readers/component/types.rs),
[imports](submodules/wasm-tools/crates/wasmparser/src/readers/component/imports.rs),
[canonical operations](submodules/wasm-tools/crates/wasmparser/src/readers/component/canonicals.rs),
and [core interface types](submodules/wasm-tools/crates/wasmparser/src/readers/core/types.rs).
When an **embedded core module** fails to decode, `wc-tools --component` reports
its absolute byte offset and length. To get an independent feature diagnostic:

```sh
dd if=component.wasm of=embedded.wasm bs=1 skip=OFFSET count=LENGTH status=none
wasm-tools validate --features=wasm2,tail-call embedded.wasm
```

`caller_provider_correct` proves the concrete fixture's interaction returns
`(a - b) mod 2^32` for all valid `u32` inputs, through actual WasmCert core
reductions and canonical scalar conversions. This is **not a verification of the
whole component standard**. `caller_provider_executor_correct` and
`caller_provider_binary_executor_correct` also prove that the executable
component/binary entry points return that result at fuel 100 for all valid input
pairs. See [VERIFICATION.md](VERIFICATION.md) for the exact
theorem, inherited assumptions, executable subset, and remaining proof gaps.

[`examples/caller-provider-certirocq`](examples/caller-provider-certirocq) adds
the same caller/provider topology with a real CertiRocq provider and
`componentize-formal`-generated glue: `Uint63.int -> Uint63.int -> Uint63.int`
behind `u64`/core `i64` arguments and a `result<u64, error>` return. Its source
arithmetic is proved and its composition is runtime-tested; it is not yet
supported or proved by the restricted memory-free executor. See the example's
README for generation and test commands.

The upstream parser test runners use the pinned `wasm-tools` submodule:

```sh
git submodule update --init submodules/wasm-tools
nix develop .#test-shell --command python3 testing/test_parser.py
nix develop .#test-shell --command python3 testing/test_component_parser.py
```

Both runners fail on mismatches. These are parser checks, not execution,
full validation, or composition proofs. The full upstream corpus is not yet a
CI gate; `test_component_subset.py` gates an explicit initial parser profile.

To run the extracted component parser on the entire pinned `wasmparser`
benchmark corpus (requires Rust/Cargo):

```sh
git submodule update --init --recursive submodules/wasm-tools
make src/wc-tools
cargo run --locked --release --manifest-path testing/parser-bench/Cargo.toml
```

The runner uses upstream's `parse/tests` input selection and also runs the
standalone `benches/*.wasm` binaries. It reports rejected components and
unexpected process failures; either makes the command exit nonzero. Core
modules are expected to get a component-preamble rejection.

Run `testing/update-parser-results.sh` to compare against the [tracked counts](testing/parser-bench/results.md).
A difference exits nonzero. Pass `--overwrite` to accept changed counts after a
complete run. Matching results leave the snapshot untouched in either mode.

## Usage
```
# build package
nix build .#wasmcomponents

# enter dev shell
nix develop

# enter shell with package
nix develop .#test-shell
```

## Resources (see the repos in the submodules folder)
The [documentation](https://component-model.bytecodealliance.org/introduction.html) of the component model by the Bytecodealliance.

The [reference implementation](https://github.com/bytecodealliance/wasm-tools) of components in Rust,
in particular the folders `crates/wit-*`.

The [documentation](https://github.com/WebAssembly/component-model) of the Wasm component standard.

The official [documentation](https://github.com/WebAssembly/WASI) of WASI, see in particular `docs/Proposals.md` for an overview.

The [Rocq formalization](https://github.com/wasmCert/WasmCert-Coq/) of the core Wasm standard.
We want to reuse as many definitions as possible, for e.g. types etc.

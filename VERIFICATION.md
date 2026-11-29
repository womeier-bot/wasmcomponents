# Concrete component interaction: scope and evidence

## Implemented

- Ordered component declaration syntax, distinct from WasmCert runtime instances.
- Binary parsing of nested components, core modules, core/component instances,
  instantiation arguments, exports, aliases (including outer targets), synchronous
  primitive function signatures, import/export type indices, start declarations,
  and synchronous canonical operations/options. Other syntax fails explicitly.
- A restricted component executor with separate index spaces, named import/export
  resolution, shared-store core instantiation, and executable canonical `u32`
  lift/lower. Lowering allocates a separate WasmCert native trampoline.
- Execution of original parsed core modules by WasmCert's proof-carrying
  interpreter. No `wasm-merge`, core-module rewriting, or multi-memory.

The executor accepts only direct scalar signatures (at most 16 `u32` parameters
and one `u32` result), no canonical options, and function-only core modules.
Core bodies are currently restricted to `local.get`, `call`, `i32.const`, and
integer binary operations. Tables, memories, globals, starts, data, elements,
SIMD, and other instructions are rejected before instantiation.
Only imported component functions may be lowered: local lift/lower cycles that
need canonical instance reentry flags are outside this initial acyclic profile.

## What is proved

`theories/examples/caller_provider_example.v` parses a reference binary, computes
its actual component instantiation, and identifies the three allocated closures:
the original subtracting provider, the separate canonical lower trampoline, and
the original forwarding caller.

`caller_provider_correct` establishes, for all `0 <= a,b < 2^32`:

1. Successful instantiation of that concrete parsed component.
2. Resolution of its exported `run` function.
3. Checked canonical lowering of its arguments.
4. A concrete multi-step WasmCert core reduction through all three closures.
5. Canonical lifting of the result to `(a - b) mod 2^32`.

The proof uses reusable `native_call_composition`, context, forwarding, and
canonical roundtrip lemmas in `theories/component_execution_proofs.v`.
`core_steps_wasmcert` embeds its restricted reduction closure in WasmCert's
`reduce_trans`. There is no hypothesis assigning subtraction behavior to an
abstract imported function.

The proof fixture is assembled from `examples/caller-provider/component.wat`.
The differential test compares its stripped bytes with the committed Rocq byte
literal, so source/proof drift is a test failure.
`caller_provider_binary_correct` explicitly composes binary parsing with the
interaction theorem.
After intentionally changing the fixture, regenerate its bytes with
`python3 testing/generate_fixture.py --update`, then rebuild the proofs. The
generator checks for drift without writing when called without `--update`.

`caller_provider_executor_correct` additionally proves that the actual
`run_component_export` function returns that result at fuel **100**, for every
pair of valid `u32` arguments. `caller_provider_binary_executor_correct` proves
the same equality for `run_component_binary` on the reference bytes encoded as
its string input. These are universal-input equations, not sampled evaluations.

The core executor lemma keeps subtraction symbolic and steps the existing
WasmCert interpreter through the concrete closures. The reusable
`scalar_interpreter_unfold` lemma exposes its configuration reform independently
of opaque correctness certificates; it proves an equation for that interpreter,
not correctness of a separate replacement evaluator.

## Assumptions and gaps

No new `Axiom` or `Admitted` is introduced. `Print Assumptions
caller_provider_correct` nevertheless reports inherited WasmCert dependencies:
classical real decision principles, classical excluded middle, dependent
functional extensionality, and the five abstract SIMD operation constants
appearing in the full core reduction relation. This is not an axiom-free
formalization. The concrete derivation never uses SIMD rules; runtime SIMD
instructions are rejected, and extraction stubs fail rather than invent results.

The original `caller_provider_correct` theorem concerns operational reduction.
The additional executor theorems establish termination and the returned value
at fuel 100 for this concrete fixture. They do not establish a general
operational-to-executable completeness theorem for arbitrary components, nor
verify OCaml extraction, the CLI argument parser, or Wasmtime.

Also still missing:

- A general component-standard operational semantics/refinement theorem,
  including canonical instance flags, traps, reentry and arbitrary call graphs.
- Full component validation, name uniqueness, type identity/subtyping and
  indexed/aggregate/resource types.
- Parser soundness/completeness against the binary grammar. Parsing is not
  validation; syntactically well-formed invalid components may parse.
- General canonical ABI memory allocation, strings/lists, resources, post-return,
  async and effectful stores.
- A general proof that every accepted scalar component composition refines the
  standard (the present universal-input theorem is for the concrete fixture).
- A general interpreter completeness/fuel theorem beyond this fixture.
- Authentikate adapters and componentize-formal glue verification.

Multi-memory remains intentionally out of scope.

## Reproduction

```sh
make src/wc-tools
make test-runners
nix develop .#test-shell --command python3 testing/test_execution.py
nix develop .#test-shell --command python3 testing/test_component_subset.py
rocq check -silent -Q theories wasmcomponents wasmcomponents.examples.caller_provider_example
```

The first command compiles the proofs and extracts/builds the executor.
`test_execution.py` compares baseline, random-input and changed-code variants
against Wasmtime, rejects bad calls/unsupported modules, and checks proof-byte
drift. `test_component_subset.py` selects upstream commands by fixed source
locations in wasm-tools `cdc92a8f2eb1ef8ec9dbc78fd09f80b96dee282c`; it does not
silently select only tests the implementation happens to pass.
It also executes that checkout's applicable scalar `assert_return.wast`
assertion in both the extracted executor and Wasmtime.

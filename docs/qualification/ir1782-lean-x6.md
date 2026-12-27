# IR-1782 standalone Lean X6 controls

The test covers the Lean X6 controls from FSpec ADR-005 at `a40aadd025b6cd14fcf8d9b0776fa9d22f91a3fe`. It uses FSL's existing structural inspection and namespace runner with Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and its bundled `leanchecker`. These standalone fixtures exercise Lean artifact admission and replay. Their results apply to the concrete shapes and scopes below.

| Control | Shape and scope | Expected result |
| --- | --- | --- |
| Positive | Structural induction over both constructors of a recursive tree, a nested tree reduction, and exact natural and signed integer shifts by 65 | The handwritten theorem passes structural inspection and is replayed by `leanchecker`. |
| Negative | Concrete witness `5` under the `n < 8` domain and `n < 4` property | The theorem for the frozen witness passes and is replayed. |
| Segment | Exact finite prefix `[0, 1, 2]`, with every observed member less than `3` | A proof emitted by the test passes and is replayed. |
| Lasso | Boolean toggle with initial `false`, entry at `true`, loop `true → false → true`, and a bad position at `false` on the loop | The finite certificate for the repeatable bad loop passes and is replayed. |
| Artifact mutations | Missing theorem name, wrong named target, changed target seal, a different admissible bad witness, a wider segment, an additional axiom, and an additional `Std` import | Each mutation is refused before kernel replay. The target-seal comparison is an explicit test precondition on the two separately compiled targets. |
| Confinement | A harmless `Outside` module exists in a separate sibling workspace | The caller compiler refuses `import Outside`, and no caller `.olean` is produced. |
| Resource stops | A sleeping program under a one-second deadline and a benign array allocation under a 32 MiB sampled RSS limit | The existing runner reports `WallExceeded` and `MemoryExceeded`, respectively. |

Accepted proof sources explicitly import `Init` and the generated target module. The structural inspector reads the retained `.olean` as data and checks the declared theorem and axiom closure. The bundled checker then receives `FslArtifact` as the module argument, with only the retained artifact, sealed target and pinned standard library on its Lean search path. The test addresses the pinned ELF binaries through the canonical system loader already mounted by the sandbox on Titan. Only the checker scratch directory is writable during replay.

Each run requires an ix-build cgroup-v2 hard memory limit at or below 16,000,000,000 bytes with swap disabled and an outer wall limit at or below 300 seconds. The outer scope includes the test and its in-process structural inspection. Per-case `EvidenceBudget` applies a shared deadline and output cap across its subprocess phases and samples process-group RSS. The low-RSS case exercises that sampled stop. The outer cgroup supplies the hard cap and aggregate peak accounting.

Build the `fsl-export` library test binary using `cargo test --locked -p fsl-export --lib -j 4 --no-run` through ix-build. Run the binary through ix-build with the hard scope and a bounded `timeout`, passing `tools::x6_controls::ir1782_x6_pinned_standalone_lean_controls --ignored --exact --nocapture --test-threads=4`. Set `IR1782_LEAN_ROOT` to the exact toolchain root, `IR1782_ROUND` to `first` or `repeat`, and `IR1782_EVIDENCE_DIR` to a new absolute directory for each run. Fresh case directories prevent reuse of compiled proof or target artifacts between rounds.

The evidence directory contains `version/result.json` with the tool version and binary hashes, `summary.json` with elapsed time and the observed cgroup cap and peak, and a directory per control with `result.json`, available stdout and stderr, and retained Lean sources and compiler artifacts. Successful replay and applicable refusal records include the artifact and target SHA-256 seals. Capture the ix-build receipt and final peak with each run.

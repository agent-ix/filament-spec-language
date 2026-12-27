# IR-1782 standalone Lean X6 controls

The test covers the Lean X6 controls from FSpec ADR-005 at `a40aadd025b6cd14fcf8d9b0776fa9d22f91a3fe`. It uses FSL's existing structural inspection and namespace runner with Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and its bundled `leanchecker`. These standalone fixtures exercise Lean artifact admission and replay. Their results apply to the concrete shapes and scopes below.

| Control | Shape and scope | Expected result |
| --- | --- | --- |
| Positive | Structural induction over both constructors of a recursive tree, a nested tree reduction, and exact natural and signed integer shifts by 65 | The handwritten theorem passes structural inspection and is replayed by `leanchecker`. |
| Negative | Concrete witness `5` under the `n < 8` domain and `n < 4` property | The theorem for the frozen witness passes and is replayed. |
| Segment | Exact finite prefix `[0, 1, 2]`, with every observed member less than `3` | A proof emitted by the test passes and is replayed. |
| Lasso | Boolean toggle with initial `false`, entry at `true`, loop `true → false → true`, and a bad position at `false` on the loop | The finite certificate for the repeatable bad loop passes and is replayed. |
| Structural mutations | Missing theorem name, wrong named target, a different admissible bad witness, a wider segment, an additional axiom, and an additional `Std` import | The structural inspector refuses each mutation before kernel replay. |
| Altered target | The original proof for witness `5` is replayed against a separately compiled target with the same names and witness `3`, where the proposition is false | The pinned bundled checker refuses replay of `FslArtifact`. |
| Confinement | An identical caller source imports and uses a harmless `Outside` module. The calibrating copy is mounted. The sibling copy remains in the compiler's search path with its directory outside the namespace mounts. | The calibration compiles. The confined caller reports the missing module and emits no `.olean`. |
| Deadline | A sleeping program under a one-second deadline | The existing runner reports `WallExceeded`. |
| Hard memory | Two dedicated ix-build scopes, each capped at 512 MiB without swap. The same Lean program materializes 1,024 array values for calibration or 96 Mi pointer slots (about 768 MiB) for pressure. | Calibration succeeds without an OOM kill. Pressure is stopped by the enclosing cgroup. |

Accepted proof sources explicitly import `Init` and the generated target module. The structural inspector reads the retained `.olean` as data and checks the declared theorem and axiom closure. The bundled checker then receives `FslArtifact` as the module argument. Its workspace mount contains only the retained proof and target `.olean` files and its writable scratch directory. Its Lean search path includes those retained files and the pinned standard library. The test addresses the pinned ELF binaries through the canonical system loader already mounted by the sandbox on Titan.

Each run requires an ix-build cgroup-v2 hard memory limit at or below 16,000,000,000 bytes with swap disabled and an outer wall limit at or below 300 seconds. The outer scope includes the test and its in-process structural inspection. Per-case `EvidenceBudget` applies a shared deadline and output cap across its subprocess phases and samples process-group RSS. Each sequential case resets its own `memory.peak` file description in the cgroup at trial start and reads the aggregate high-water mark on that same description. This measures the scope's memory during the case, including memory already resident at trial start. The ix-build job receipt reports the whole-run peak separately.

Titan run `r45674` at `4c4bd2079` reached the deadline control after passing the genuine artifact, mutation, and confinement assertions. The original 32 MiB sampled-RSS control returned exit 0 after 5,579 ms. Its enclosing scope reported a trial peak of 1,417,891,840 bytes. The process-group observer did not account for all namespace descendants in this run. The dedicated hard-memory control measures the entire scope through the existing ix-build cgroup.

## Observed regular controls

The first execution, Titan `r45674`, recorded the regular controls before its legacy sampled-memory assertion failed. It did not write a whole-run summary. Titan `r45682` at `68da2e92` repeated the regular controls in fresh directories and passed in 147,391 ms. The harness recorded a 16,000,000,000-byte requested and effective hard cap and a 4,055,302,144-byte whole-scope peak at summary time. The source for the regular controls is identical at `664d3967`. Neither record establishes the separate hard-memory pressure result.

| Case | Observed result in both runs | First ms | First peak B | Repeat ms | Repeat peak B |
| --- | --- | ---: | ---: | ---: | ---: |
| Positive | Kernel accepted | 18,618 | 3,410,726,912 | 19,975 | 3,542,192,128 |
| Negative witness | Kernel accepted | 12,122 | 3,432,849,408 | 11,682 | 3,565,293,568 |
| Finite segment | Kernel accepted | 12,443 | 3,424,280,576 | 12,807 | 3,554,406,400 |
| Lasso | Kernel accepted | 12,112 | 2,251,149,312 | 11,780 | 2,287,316,992 |
| Wrong proof name | Structural refusal | 11,532 | 1,557,213,184 | 11,414 | 1,987,072,000 |
| Wrong named target | Structural refusal | 12,039 | 1,024,401,408 | 11,787 | 1,125,502,976 |
| Altered target bytes | Structural admission, then kernel type mismatch | 11,758 | 1,010,802,688 | 12,717 | 854,278,144 |
| Changed witness | Structural refusal | 11,092 | 1,020,923,904 | 12,369 | 986,365,952 |
| Changed segment | Structural refusal | 11,425 | 1,010,614,272 | 11,778 | 999,501,824 |
| Added axiom | Structural refusal | 10,995 | 1,003,651,072 | 13,255 | 995,475,456 |
| Added import | Structural refusal | 3,788 | 1,310,339,072 | 14,674 | 1,289,658,368 |
| Outside import | Calibration compiled, confined caller refused | 862 | 1,292,193,792 | 1,088 | 1,272,782,848 |
| Deadline | `WallExceeded` resource stop | 1,043 | 1,280,028,672 | 1,030 | 1,261,760,512 |

The [recorded case data](ir1782-lean-x6-evidence/recorded-cases.jsonl) preserves phase timings, exit codes, available diagnostics, source digests, proof and target `.olean` digests, and both pinned executable hashes. The outside-import diagnostic redacts the host evidence and toolchain directory prefixes. These first and repeat measurements used separate fixture directories without controlling the host page cache.

Both runs recorded original target SHA-256 `5117ab169c8a6515a00c595e069e720b58bb5ef6df1de775e7e98ade96574693`. The altered-target control replayed the genuine negative proof against target SHA-256 `e28d967a5dd84999c498811c452f0ccde26c9848fba906eb02c1b2c5823291c5`. The proof digest stayed `667eb2ff452cc68ceaf84c03c5a8183c9f2c6d3e21f045b424c87a32920b19d0`, which matches the accepted negative case across both runs. The [generated segment proof](ir1782-lean-x6-evidence/generated-segment.lean) is the exact captured source. Other source fixtures are in [lean-x6](../../fsl-export/tests/fixtures/lean-x6/).

## Observed hard-memory control

Both Titan runs used revision `664d3967`, the pinned Lean distribution above, and separate ix-build scopes with `memory.max=536870912` and `memory.swap.max=0` verified at launch. Both used `Memory.lean` SHA-256 `23b2f604eebb5fd53bc1b9828396725303e93183f9f26bf00cdee5fa89b9a56c`.

| Run | Observed result | Timing | Aggregate cgroup peak |
| --- | --- | --- | ---: |
| `r45694` calibration | Lean exited 0 and reported 1,024 materialized values. Local `max` went from 0 to 45; local `oom` and `oom_kill` stayed at 0. | 2.623 s in the test | 536,870,912 B, trial `memory.peak` |
| `r45697` pressure | ix-build reported `IB_OOM_KILLED`. The kernel journal recorded `CONSTRAINT_MEMCG` with `oom_memcg` matching the trial scope. The scope killed the test, leaving its phase-start record and the external OOM evidence. | About 4.656 s from persisted launch record to kernel event; 28.562 s active ix-build time including termination | 536,870,912 B, ix-build cgroup peak |

The pressure receipt's separate RSS sample was 457,220,096 B. The matching journal scope and cgroup peak establish the hard-memory stop. The [hard-memory records](ir1782-lean-x6-evidence/hard-memory.json) retain the scope suffixes for comparison and redact their host-specific parent paths. They include the calibration output, pressure start record, selected receipt fields, source and tool hashes, and the matching kernel event fields. The pressure result is a resource stop and carries no proof verdict.

## Reproduction

Build the `fsl-export` library test binary using `cargo test --locked -p fsl-export --lib -j 4 --no-run` through ix-build. Run the binary through ix-build with the hard scope and a bounded `timeout`, passing `tools::x6_controls::ir1782_x6_pinned_standalone_lean_controls --ignored --exact --nocapture --test-threads=4`. Set `IR1782_LEAN_ROOT` to the exact toolchain root, `IR1782_ROUND` to `first` or `repeat`, and `IR1782_EVIDENCE_DIR` to a new absolute directory for each run. Fresh case directories prevent reuse of compiled proof or target artifacts between rounds.

For the separate memory control, run the binary twice through ix-build with `--memory 536870912` and a bounded `timeout`, passing `tools::x6_controls::ir1782_x6_pinned_lean_hard_memory --ignored --exact --nocapture --test-threads=4`. Use the same `IR1782_LEAN_ROOT`, a new `IR1782_EVIDENCE_DIR` for each run, and `IR1782_MEMORY_MODE=calibration` or `IR1782_MEMORY_MODE=pressure`. Save `start.json` and the job receipt for both runs. The trial records its cgroup path, device and inode, hard cap, and starting `memory.events.local` counters (`max`, `oom`, `oom_kill`). Calibration requires both OOM counters to stay unchanged. A surviving pressure test requires a failed Lean run and increases in both local `oom` and `oom_kill`, recorded in `result.json`.

If the scope kills the test itself, match the ix-build OOM receipt or retained counters to the scope in `start.json`. Require corroboration of the requested cap, preferably the same scope's local limit events or a Linux journal `CONSTRAINT_MEMCG` event whose `oom_memcg` matches the recorded cgroup. A receipt that records the exact scope cap and a peak at or near that cap together with an OOM disposition can corroborate the cap when local counters could not be retained. Report the evidence used. If the cap is uncorroborated, record the pressure result as unconfirmed.

The evidence directory contains `version/result.json` with the tool version and binary hashes, `summary.json` with elapsed time and the observed cgroup cap and peak, and a directory per control with `result.json`, available stdout and stderr, and retained Lean sources and compiler artifacts. Each case records phase times, total elapsed time, its cgroup peak, and SHA-256 digests of its sources and applicable artifact inputs. Capture the ix-build receipt and final peak with each run.

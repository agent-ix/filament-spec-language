---
id: TC-721
title: "Every setting raises its limit through the library, the replay request and the CLI"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-644
    type: verifies
---
# TC-721: Every setting raises its limit through the library, the replay request and the CLI

## Description

Verify that each setting name raises its limit at each entry point, that
the settings operation refuses a malformed `--limit` operand before any
stage runs, and that an
unconfigured limit takes its default.

Scope: FR-255-AC-4, FR-255-AC-5, FR-255-AC-6, FR-255-AC-20, FR-255-AC-24, FR-255-AC-25 and FR-255-AC-71.
Step 12 verifies FR-255-AC-82.

## Test Procedure

1. For each stopping limit in FR-255's “Setting names” and “Engine limit
   setting names” tables, take TC-720 step 1's input at the row's default
   bound and run it again with the row's setting raised to fit it. Exercise
   the limits type's builder method, the replay request's `stage_limits`
   for each stage that replay runs, and the settings operation with
   `<name>=<value>`. Skip rows marked `TBD(measurement; draft-only)` in this
   default sweep; they have no published caller default and are not admitted
   until calibration, as specified by FR-1070.
2. Call the settings operation with `s9.nodes=1`, with `s3.nodes=ten`, with
   `s3.nodes=-1`, and with `s3.nodes=5` and `s3.nodes=6` together.
3. Compile a unit with no limit configured and read the checked package's
   effective limits.
4. Read a checked package with `i2.input_bytes` equal to its encoded size
   and one byte below it. Compare default and explicitly supplied bounds.
5. Supply each retired setting through the settings operation, CLI `--limit`,
   replay `stage_limits`, and source and checked-package plans. Inspect
   settings discovery. For each plan route compare omission and an empty
   `i2` object on the same request (FR-255-AC-80).

6. Set `emit.output_bytes` through the emit limits' builder, a replay
   request's `stage_limits` and the settings operation; read the outer
   configuration's default; set `0` and `u64::MAX` (FR-255-AC-20).
7. For each of `analyze`, `monitor` and `replay`, construct the command's
    caller-limit object from every exact setting in FR-255's “Lifecycle
    caller-limit coverage”. Verify each accepted name changes only its
    corresponding bound, and a recognized engine setting that the operation
    does not execute is refused before work. For monitor requests with
    `target`, supply `monitor.max_activations` and inspect the matching plan
    activation capacity; omit `target` and verify that
    `monitor.max_activations` is operation-unavailable before plan preparation. Verify `replay.input_bytes` reaches the
    replay-reader argument and is not accepted in request `stage_limits`.
    Run a replay request whose `stage_limits` holds `evaluation.deadline_ms` 0,
    then 600000: the first stops with cause `deadline`, the second completes.
8. For each setting FR-255-AC-49 names, set it on `analyze`'s caller limits
    and read the bound each resolved item that reads it carries; run the
    `model_check.max_states` 1 request through `analyze`; and repeat with an
    item that states the same bound, once over an untimed and once over a
    timed model, from a source program and from a package selection; set each
    `hybrid.*` bound to 0, 9007199254740991 and 9007199254740992; and find and
    replay a conformance counterexample under `model_check.max_live_instances`
    5.
9. Run `examples/protocol-recommendation/analyze.json` without a ceiling,
    then with `model_check.spill_memory_ceiling_bytes=1`. Its `Review` item
    requests `global-conformance` with `deadlock-freedom`. Repeat with TC-3245's
    `Bounded` temporal search before `Review`. Trace this step to TC-721 and
    FR-255-AC-71.
10. Exercise requested cancellation and deadline in the original-result
    producer and reader.
11. Exercise these controls with the owning route:
    - Call the same nullary `seven` function from source and from its strict
      checked-package bytes. Use the measured frame need and one occurrence
      below it, and compare omitted limits to settings discovery.
    - Run the `OWN_VALUE` replay with default reader limits and with
      `replay.input_bytes=1`.
    - Monitor `StaysLow` from the `Load` source containing `1 + 1 + 1`
      under default limits and `s3.nodes=4`. Repeat with the monitor's
      unsupported output override as a request-stage refusal control.
    - Settle the `CONTRACT` model seeded at 0 with default state limits and
      with `model_check.max_states=1`.
    - In the publication owner, hold four projected nodes under
      `output.projected_nodes=5`, then try to admit two more.
    - For outputs carrying the common Stop, write and read back through the
      strict FR-286 codec. Exercise the original cancellation cause in the
      reached preparation/native/result-copy, source/certificate and second
      fairness-phase cases in TC-778, TC-1165 and TC-531.

12. Resolve `analysis.packing_workspace_bytes` through the settings
    operation with omission, zero, a positive byte count and `u64::MAX`.
    Compare the other resolved allowances. Give the supported caller
    routes the same positive value and observe it at the typed FR-126
    and FR-142 product entries. Use TC-1417's native fallback controls
    for omission, zero and insufficient backing. Inspect the persisted
    result, evidence, and the diagnostic from a reached ordinary
    caller bound. Supply the packing setting in a replay request's
    `stage_limits`.
    Tag this step `#[trace("TC-721", "FR-255-AC-82")]`.

13. Give `s1.work_units=1` through the caller-limit entry points for
    `analyze`, `monitor`, `replay` and `compile`, and through a replay request's
    `stage_limits` member. Use source that exceeds the bound and verify each
    route applies it to S1 significant-token processing.

Tag the tests `#[trace("TC-721", "FR-255-AC-20")]`, `#[trace("TC-721", "FR-255-AC-4")]`, `#[trace("TC-721", "FR-255-AC-5")]`, `#[trace("TC-721", "FR-255-AC-6")]`, `#[trace("TC-721", "FR-255-AC-15")]`, `#[trace("TC-721", "FR-255-AC-16")]`, `#[trace("TC-721", "FR-255-AC-17")]`, `#[trace("TC-721", "FR-255-AC-18")]`, `#[trace("TC-721", "FR-255-AC-19")]`, `#[trace("TC-721", "FR-255-AC-24")]`, `#[trace("TC-721", "FR-255-AC-25")]`, `#[trace("TC-721", "FR-255-AC-51")]`, `#[trace("TC-721", "FR-644-AC-15")]`, `#[trace("TC-721", "FR-644-AC-16")]`, `#[trace("TC-721", "FR-644-AC-17")]`, `#[trace("TC-721", "FR-644-AC-18")]` and `#[trace("TC-721", "FR-644-AC-19")]`. Step 14 is tagged `#[trace("TC-721", "FR-255-AC-49")]`. Step 9 is tagged `#[trace("TC-721", "FR-255-AC-80")]`. Step 17 is tagged `#[trace("TC-721", "FR-255-AC-81")]`. Step 19 is tagged `#[trace("TC-721", "FR-255-AC-24")]`.

## Expected Results

- Step 1: every rerun passes the limit it reached at the default.
- Step 2: each returns a usage refusal naming the offending operand, and no
  stage runs.
- Step 3: each stage ran at FR-255's defaults, and the recorded effective
  limits equal them.
- Step 4: the exact encoded size admits the package. The smaller bound
  reports `i2.input_bytes` with the configured bound and the encoded size.
- Step 5: discovery omits both settings. CLI and settings operands name the
  refused setting. Replay refuses `unknown-member` naming exactly `i2.steps`
  or `i2.work_units` in `stage_limits`. Source and checked-package plans refuse
  `unknown-member` at `/request/synthesis/i2/steps` or
  `/request/synthesis/i2/work_units` before package intake and produce no plan
  document. Omitting `i2` and supplying `{}` give the same accepted outcome.
- Step 6: each entry point changes only the output-byte bound; the outer
  configuration's default is 67108864; zero and `u64::MAX` are accepted;
  `EmitLimits` has no `Default`.
- Step 7: each operation exposes exactly the names listed for it; accepted
  values change their matching bounds, unavailable names refuse before work,
  a monitor target
  requires `monitor.max_activations`, the value reaches only
  `MonitorTarget.max_activations` / `activation_capacity`, and the setting is
  unavailable without a target; `replay.input_bytes` reaches the reader only.
  Rows marked draft-only have no default and do not admit a caller route until
  calibration qualifies their values.
- Step 8: each item carries the caller's bound, the run stops naming the
  limit and setting, the twice-stated bound refuses naming item and setting,
  and the timed item's `max_states` does not conflict with
  `model_check.max_states`.
- Step 9: without the ceiling the protocol produces a replayable deadlock.
  With the ceiling each search stops as `incomplete`, exit 22. Each stop
  names `spill_memory_bytes`, `model_check.spill_memory_ceiling_bytes` and
  the caller's value 1.
- Step 10: the producer and reader preserve the original requested
  cancellation and deadline causes.
- Step 11: the exact live-occurrence bound admits both calls and one below
  stops with the same setting, configured bound and needed count. The same
  registered default reaches both call routes. The default `OWN_VALUE`
  reader reproduces the result and the one-byte reader refuses at `/package`
  with required 4140. The monitor completes at default limits. The four-node
  override refuses on S3 count 5 and the output override refuses at request.
  Settlement stops on the second distinct state with bound 1, `needed: null`,
  unavailable truth and no witness. The default state limit retains the
  ordinary settlement. The publication
  owner's first admission succeeds; the next reports the output diagnostic
  at attempted count 6 and bound 5. Common stops retain the exact setting,
  bound and nullable needed amount on strict read-back. The reached
  cancellation cases return the original cause.
- Step 12: the name maps to `Setting::AnalysisPackingWorkspaceBytes`.
  The resolver leaves the capacity unset on omission, preserves an
  explicit zero and preserves each positive byte count. Other allowances
  keep their prior values. The same configured capacity reaches each typed
  product. Omission, zero and insufficient backing use native retention.
  The latter adds no caller stop. Stop records, persisted results and
  evidence omit the packing setting and value. Replay refuses
  `invalid_runtime_input`/`unknown-member` naming the supplied
  `stage_limits` entry before replay work.
- Step 13: each source-parsing route reaches the S1 parser limit at the
  configured bound and reports `s1.work_units` with that bound. The replay
  request's `stage_limits` override does the same; an omitted caller value
  retains the published parser default.

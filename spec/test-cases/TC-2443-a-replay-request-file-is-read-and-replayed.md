---
id: TC-2443
title: "A replay request file is read and replayed, and a clocks member is refused"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-862
    type: verifies
---
# TC-2443: A replay request file is read and replayed, and a clocks member is refused

## Description

Verify that `command::run` reads a `native-replay/1` request in FSpec
FR-336's replay request encoding, refuses a `clocks` member, an unknown
member and a missing member at stage `request`, and replays a complete
request to FR-072's result. Verify document selection for function replay
and the outer outcome category for the typed false `Input` fixture.
This covers FR-862-AC-1 through FR-862-AC-4, FR-862-AC-9 and FR-862-AC-16.

## Test Procedure

1. Run a `native-replay/1` request carrying FR-640-AC-11's replay of `entry`, then the same request with an added `clocks` member, with an added `extra` member, and an empty `request` object.
2. Run the complete request with the package's `lib-ms` dependency clock selection removed.
3. Replay a result whose row at position 0 fails to encode.
4. On a 2 MiB stack, replay requests that hold an array nested 1,000, 16,000 and 100,000 levels at each position the mapping reads or copies, and under an unknown member of an otherwise empty `R`.
5. Replay function `Input` and `Witness` requests with matching four-label invocation references. Supply the invocation document under the selected `authority` and `identity`, with exactly those two labels in its `identity` object. Supply its `pre` snapshot under the selected observation. Repeat the witness request changing only the revision of `source.invocation`, then separately select an observation with no supplied row.
6. Through the command route, replay the `declaration` occurrence of a Boolean function whose body is `false`, with self-consistent invocation and pre-state documents. Check the encoded `Input` row and outer outcome JSON, the `render_outcome` text and the other settlements.
7. Exercise `OutcomeDocument::from_replay` and `OutcomeDocument::from_replay_with_row` for the typed false `Input` fixture. Check the category and exit matrix for all six `ReplayResult` arms and their other settlements.

## Expected Results

- Step 1: `reproduced-without-witness` with the in-process value, exit 0; then stage `request`, `invalid-request`, exit 20, naming `clocks` and `extra`, and for the empty `R` listing all fourteen members in `details.missing` in FR-862's order (FR-1047), none as an unknown format.
- Step 2: `missing-clock-selection` naming `lib-ms` and `test/plant`.
- Step 3: `internal-failure`, exit 30, `last_stage` `null`, one `output-failure` diagnostic naming position 0, and no `results` document.
- Step 4: `invalid-request`, exit 20, naming the position, or listing all fourteen members as missing; no stack overflow.
- Step 5 reaches function replay for both complete requests. The revision mismatch refuses at `/replay/invocation` and the missing observation row refuses at `/replay/observation`. Both refusals exit 20.
- Step 6: the typed false `Input` fixture has value `false` and its successfully encoded row settled `reproduced-without-witness` keeps category `violation` in the command and outcome JSON results, while the outer outcome is `success`, exit 0. `render_outcome` with `RenderForm::Text` writes header `replay: success (exit 0) at stage replay` and line `result 0: input reproduced-without-witness`.
- Step 7: both outcome document constructors produce category `success` and exit 0 for that fixture. Controls cover all six `ReplayResult` arms (`Witness`, `Input`, `ObservedTemporal`, `ModelGraph`, `ProtocolAnalysis` and `Hybrid`) and their other settlements. Only this settlement overrides the arm category. All other settlements use their arm category and FR-285 exit, including a `Witness` violation at exit 10.

Test: `fsl-command/tests/it/replay_request_file.rs`,
`fsl-replay-outcome/src/outcome/replay_settlement_tests.rs`. Step 4 uses
`fsl-command/tests/it/replay_depth.rs`.

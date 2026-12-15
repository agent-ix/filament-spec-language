---
id: TC-616
title: "A single-existential witness on a stopped run settles well-definedness unchecked"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-181
    type: verifies
---
# TC-616: A single-existential witness on a stopped run settles well-definedness unchecked

## Description

Verify that when a limit stops the product exploration after phase 0 found
a witness lasso for every initial state, the HP-5 item settles
`inconclusive`, `WellDefinednessUnchecked`, never `proved`, and that the
same run with sampling off settles as a stopped run. Verify that HP-5
retains the caller's cancellation once even when exploration and fairness
both observe it, and preserves the original stop if retention fails.

This case covers FR-181-AC-6 and FR-181-AC-16.

## Test Procedure

Fixture: ADR-023 §8's secure vault and
`exists trace b of V { eventually always holds(v.l @ b = 1) }`.

1. Run the item with the default `witness_samples` and `max_states` 2, and
   settle it.
2. Run the item with `witness_samples` 0 and `max_states` 2, and settle it.
3. With zero samples and the default state limit, cancel with `Requested`
   before constructing the product.
4. With the same limits, cancel with `Deadline` at the first frontier
   poll and let fairness observe the same cancellation.
5. With the same limits, cancel with `Requested` at the first fairness
   poll after exploration completes.
6. With zero samples and `max_states` 2, cancel with `Deadline` at the
   first fairness poll after exploration reaches the state limit.

Run steps 3–6 twice each with a fresh output owner that has already
admitted 17 bytes. Let `S` be the padded size of the two atomic reference
counts followed by the aligned `IncompleteCause`. Allow exactly
`17 + S` bytes in steps 3–5 and `17 + 2S` in step 6. Repeat each step
with one byte less.

Tag steps 1–2 with `#[trace("TC-616", "FR-181-AC-6")]` and steps 3–6
with `#[trace("TC-616", "FR-181-AC-16")]`.

## Expected Results

- Step 1: a `Sampled` witness lasso per initial state; `WitnessedUnchecked`
  with `end` `Stopped(ResourceExhausted, MaxStates)`; `inconclusive`,
  `unsettled`, `WellDefinednessUnchecked`, naming `max_states`; not
  `proved`.
- Step 2: `NoDecision`; `incomplete`, `LimitReached`, naming
  `max_states`.

With exact capacity, steps 3–6 each yield one `NoDecision` with a
`StoppedShared` cancellation, the specified source and no reached limit.

| Step | Product and open causes | Total retained bytes |
| --- | --- | --- |
| 3 | Zero states, no frontier or fairness poll, no open causes | `17 + S` |
| 4 | Two states, zero edges, `NotExpanded` open. Fairness reuses the frontier stop. | `17 + S` |
| 5 | Ten states and no open causes | `17 + S` |
| 6 | Two states and `NotExpanded` open. The earlier state limit and the cancellation each cost one stop. | `17 + 2S` |

With one byte less, each run returns `GraphStopRetention` with the
original inline `Stopped` cancellation, the specified source and no
reached limit. The `OutputBytes` refusal reports the reduced limit,
`S` requested and exactly 17 bytes consumed in steps 3–5 or `17 + S`
in step 6. The failed admission leaves consumption unchanged. In step 4
the run stops before the fairness poll.

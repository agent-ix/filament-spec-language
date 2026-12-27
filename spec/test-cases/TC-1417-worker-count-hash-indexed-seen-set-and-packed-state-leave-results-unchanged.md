---
id: TC-1417
title: "Worker count, a hash-indexed seen set and a packed state leave results unchanged"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-191
    type: verifies
---
# TC-1417: Worker count, a hash-indexed seen set and a packed state leave results unchanged

## Description

Verify that opt-in exploration, model checking and statistical sampling
return the same result for every admitted worker count, that budgets stop a run at the same
state whatever the count, that a hash-indexed seen set never coalesces two
states with different key bytes, and that a packed state layout is a
bijection with the canonical key bytes, which stay every output's identity.
Scope includes FR-101-AC-16 to FR-101-AC-22, FR-101-AC-24,
FR-101-AC-25, FR-126-AC-20, FR-191-AC-6 and FR-191-AC-7.

## Test Procedure

Integration tests in `fsl-eval/tests/it/` through the public entries
(`explore_request`, `explore_request_parallel`, `replay`, `check_model` and the
statistical run) and, for steps 5 to 7, the `SeenSetProbe` and `PackedLayout`
test seam of FR-101 under each explorer crate's `test-support` feature. The
statistical runs stay small (`max_samples` at most 1,000) so the case is cheap. Each
step runs the same request with `workers` 1, 2, 4 and 64 and compares the
results, except where it says otherwise.

1. Admit a closed subject with states 0 through 200. A guarded offset
   rule explores 0 through 200 from the sole initial state 0. Additional
   guarded rules produce findings and a branching frontier. Run the
   subject through the eager serial interpreter and the parallel entry.
   Use scheduler instrumentation to make a higher canonical position
   complete first, outside the checked operations.
2. Request `workers` 0. Use the same entry with `workers` 4 and
   `max_states` 5 on a wide subject. Record starts, merges, discards
   and the canonical key of the refused successor.
3. Run a wide subject with `max_states` and `max_transitions` stops,
   and a subject with two distinct declared stops whose later slot
   finishes first. Use a first stopping head whose rule enters a frame,
   dispatches, acquires four builder bytes, dispatches again, resizes
   the builder slot to seven bytes, releases it, then leaves the frame.
   Let `L` be caller builder storage already held at the start of the
   rule. Set the bound to `L + 6`. Use the eager interpreter that
   executes and checks each effect directly without staging or replay.
   Compare the public parallel stop detail to that result and to the
   hand-derived denial at zero-based effect 4, dispatch 2 in an
   otherwise fresh execution, one local frame and needed `L + 7`.
   Give a later slot a distinct charge and finding and force its
   provisional completion first. Repeat the lease check using the
   pending owner and verify that it reports the pending setting.
4. With four workers, cancel via the caller's poll at a known merge
   boundary with later slots outstanding. Compare the serial run at the
   same boundary. Exercise another evaluation using the original caller
   context after the poll-only cancellation. Separately run step 3 with
   an injected `StopAtStep` on the second dispatch. Compare that
   returned interruption detail with the eager serial run and verify
   the later resize is not reached.
5. Through the probe, on each explorer (`explore_request`, `explore_request_parallel` with a closed scalar subject, and the FR-126 and FR-142 product explorers): a constant hash, over 100 distinct states and over two initial states with equal hashes and different keys; then two other hash functions.
6. Pack and unpack every reachable state of a finite system and compare every pair
   of 200 states, including `float64` zero and negative zero and each end of
   a declared integer range; then a state with a value outside the layout.
7. Run the typed products of FR-126 and FR-142 with `Packing::Auto` and
   `Packing::Off`. Observe typed retention and restore on Auto and replay
   each run's trace against the other. Run an opaque serial subject
   and a closed scalar parallel subject in both modes to check that
   they use the ordinary representation.
8. `check_model` over the `Counter` subject with a violated claim, a holding
   claim with a certificate and a claim stopped by `max_states` 5; with
   `max_candidates` set so the one-worker run stops at its seventh expanded
   state, with a later state made to finish first; with a delayed cancel;
   and with `workers` 0.
9. `NoFault` with Okamoto at `max_samples` 1,000; `P95` with SPRT held undecided through 100 counted samples and at `max_samples` 100, using a sampler double that finishes higher trace indices first; a delayed cancel with `workers` 4; `workers` 0.
10. Use `CheckedParallelSubject::admit` to admit valid finite operation
    data. Run negative data cases for each invalid rule or initial
    condition. Check arithmetic overflow in the sizing verifier with
    counts above its representable envelope. Compile type controls
    that replace the valid subject with an arbitrary `Sync`
    `TransitionSystem`, a captured callback, a direct budget owner and
    a nested input carrying a budget owner. The positive compile control
    uses the same visible constructors, imports and modules. Run the
    budget-reading system through the existing serial entry.
11. Use `ParallelWorkspace::from_buffer` with a buffer of exactly one
    envelope and again with one byte less. Include a later head whose
    staging demand reaches the envelope, and verify the same
    reusable slot covers it. Observe peak reserved staging and exact
    caller charges. Under the smaller buffer also check an empty
    frontier and a no-expand horizon, which take no slot.

Tag each test `#[trace("TC-1417", "<AC id>")]` with its AC.

## Expected Results

- Step 1: equal `Exploration` values for the serial and parallel runs,
  including ordered output after an observed out-of-order completion.
- Step 2: `NotSimulated::Workers` with `invalid_runtime_input`/`invalid-value`
  and no subject work. The stopped run has `Stats.states` 5 and the
  serial frontier, with the refused successor last and no finding for
  the interrupted parent. At most four expansions are unsettled,
  none rerun, and at most three start beyond the interrupted parent's
  canonical position.
- Step 3: the same limit and value, stopped state, cause and frontier
  for every count. The returned denial detail matches the serial
  reference and the hand-derived charge and dispatch sequence. The
  successful temporary lease and frame are gone after the stop. The
  later slot contributes no charge, refusal, successor or finding.
- Step 4: `Cancelled` with the stats, findings and frontier of the
  serial run cancelled after `n` merges. Only the caller invoked
  the poll, no skipped-slot effect reached the caller, staging is
  reclaimed and the follow-up evaluation succeeds under the original
  handle with unchanged cause and tripped fields. The named dispatch
  interruption exposes effect 3 and dispatch 2 in the head's rule,
  with the local frame and no resize denial. No later slot commits.
- Step 5: `Stats.states` 100 and results equal to the default hash's;
  both initial states admitted.
- Step 6: `unpack(pack(s))` equals `s`, with equal canonical key bytes;
  equal packed forms exactly when key bytes are equal; zero and negative
  zero stay two states; the out-of-layout state coalesces by key bytes.
- Step 7: byte-equal results, no packed form in any output, replay succeeds
  both ways on both typed products. The opaque and scalar controls retain
  the ordinary representation under both probe modes.
- Step 8: equal verdict, counterexample, certificate bytes and stop for
  every count; the same `MaxCandidates` stop at the seventh state; `Stopped{Cancelled, None}`
  with counts and frontier of a one-worker prefix for the delayed cancel; the `workers` 0 refusal.
- Step 9: the Okamoto run is a preflight stop with required N 9,210,341 and zero samples/draws; byte-equal SPRT results and provenance; the `max_samples` 100 run counts no sample beyond trace index 99; the cancelled run equals the one-worker result at its trace index; the refusal.
- Step 10: invalid data produces the expected typed subject refusals,
  indexed to the offending input as applicable. Each compile failure
  identifies the parallel subject or closed input type, and the positive
  control compiles. The serial system still reads its original budget.
- Step 11: the one-slot run has the serial result and logical charges.
  Its live reservations never exceed the workspace, including the
  later head. At one byte short, `NotSimulated::ParallelWorkspace`
  reports `available = needed - 1` and the full envelope as `needed`
  with the expected catalog fields and code. No expansion starts or
  charges a caller budget. Empty and horizon results take precedence
  over the staging refusal.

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

1. Admit a closed finite subject with at least 200 reachable states and
   some findings. Run the subject through the serial interpretation and
   the parallel entry. Use scheduler instrumentation to make a higher
   canonical position complete first, outside the checked operations.
2. Request `workers` 0. Use the same entry with `workers` 4 and
   `max_states` 5 on a wide subject. Record starts, merges, discards
   and the canonical key of the refused successor.
3. Run a wide subject with `max_states` and `max_transitions` stops,
   and a subject with two provisional stops whose later slot finishes
   first. Set a caller allowance to admit the earlier slot's first
   recorded charge and deny its next charge. Record the serial and
   parallel denial site, dispatch, frames, setting, bound, requested
   amount and final charge totals. Give the later slot a distinct
   charge and finding to test discard.
4. With four workers, cancel via the caller's poll at a known merge
   boundary with later slots outstanding. Compare the serial run at the
   same boundary. Exercise another evaluation using the original caller
   context after the poll-only cancellation.
5. Through the probe, on each explorer (`explore_request`, `explore_request_parallel`, the FR-126 and FR-142 product explorers): a constant hash, over 100 distinct states and over two initial states with equal hashes and different keys; then two other hash functions.
6. Pack and unpack every reachable state of a finite system and compare every pair
   of 200 states, including `float64` zero and negative zero and each end of
   a declared integer range; then a state with a value outside the layout.
7. On each explorer that has a `PackedLayout` (FR-101-AC-22), `Packing::Auto` and `Packing::Off`, and replay of each run's trace against the other.
8. `check_model` over the `Counter` subject with a violated claim, a holding
   claim with a certificate and a claim stopped by `max_states` 5; with
   `max_candidates` set so the one-worker run stops at its seventh expanded
   state, with a later state made to finish first; with a delayed cancel;
   and with `workers` 0.
9. `NoFault` with Okamoto at `max_samples` 1,000; `P95` with SPRT held undecided through 100 counted samples and at `max_samples` 100, using a sampler double that finishes higher trace indices first; a delayed cancel with `workers` 4; `workers` 0.
10. Compile a negative control that passes an arbitrary `Sync`
    `TransitionSystem` to the parallel entry, plus one attempting to
    construct an admitted subject with a captured budget callback.
    Compile a positive control for checked finite operation data and
    run the budget-reading system through the serial entry.
11. Run a checked subject with staging sufficient for one complete slot
    but below the requested width, then with capacity below the
    first-slot minimum. Observe maximum simultaneous reserved staging
    bytes and compare caller logical charges to the serial reference.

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
  for every count. The logical denial, diagnostic and charge totals
  match the serial prefix. The later slot contributes no charge,
  refusal, successor or finding.
- Step 4: `Cancelled` with the stats, findings and frontier of the
  serial run cancelled after `n` merges. Only the caller invoked
  the poll, no skipped-slot effect reached the caller, staging is
  reclaimed and the follow-up evaluation still uses its original
  live cancellation handle.
- Step 5: `Stats.states` 100 and results equal to the default hash's;
  both initial states admitted.
- Step 6: `unpack(pack(s))` equals `s`, with equal canonical key bytes;
  equal packed forms exactly when key bytes are equal; zero and negative
  zero stay two states; the out-of-layout state coalesces by key bytes.
- Step 7: byte-equal results, no packed form in any output, replay succeeds
  both ways.
- Step 8: equal verdict, counterexample, certificate bytes and stop for
  every count; the same `MaxCandidates` stop at the seventh state; `Stopped{Cancelled, None}`
  with counts and frontier of a one-worker prefix for the delayed cancel; the `workers` 0 refusal.
- Step 9: the Okamoto run is a preflight stop with required N 9,210,341 and zero samples/draws; byte-equal SPRT results and provenance; the `max_samples` 100 run counts no sample beyond trace index 99; the cancelled run equals the one-worker result at its trace index; the refusal.
- Step 10: both negative controls fail on the parallel subject type
  boundary. The positive controls compile and the serial system still
  reads its original budget.
- Step 11: the one-slot run has the serial result and logical
  charges. Its live staging never exceeds the workspace. Below
  first-slot capacity no expansion starts and every positive
  worker count receives the same staging refusal.

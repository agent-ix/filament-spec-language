---
id: TC-1417
title: "Worker count, a hash-indexed seen set and a packed state leave results unchanged"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-142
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
7. Run the checked FR-126 temporal model product and FR-142 refinement
   product through their normal entries with `Packing::Auto` and
   `Packing::Off`. Include an anchored state and a successor with a
   native origin write. Supply `analysis.packing_workspace_bytes`
   through the shared limit resolver to back a typed layout, its
   payload and restoration. Observe the retained
   representation at insertion and at its actual use in expansion or
   reconstruction. After an observed typed restore in Auto, execute a
   native field update that takes the copy-on-write path for a shared
   population and object. Observe identity and strong counts through
   borrowed handles before retention and before the update. Compare
   identity within each run and sharing across modes. The test observer
   holds no additional strong references. Check provenance, origin
   indices, origin writes and key memo at restoration, and include a
   downstream evaluation that uses the original provenance.
   - In each product run a violating case with a witness, and a holding
     case with a certificate. Compare the witnesses and certificates
     byte for byte across the producer modes. Cross-replay the canonical
     trace or counterexample from each producer through the ordinary
     replay path with the other mode's model inputs. Check both
     producers' holding certificates with the ordinary checker.
   - Repeat Auto with the setting absent, with an explicit zero, with
     and a positive capacity one byte below a required backing
     reservation. Under sufficient capacity, inject a conversion refusal
     after actual backing is available and layout admission succeeds.
     An implementation with an optional allocator injects its allocation
     refusal. An inline implementation declines the prepared row before
     consuming the native directory.
     Observe the original state retained after that refusal and the
     abandoned reservation or inline row returned. Make a later eligible
     state use the same capacity and observe typed retention and
     restore for that state. Exercise an out-of-layout state and a
     mixed product branch with no admitted restoration.
   - Independently set an ordinary caller budget to the first denied
     operation in a fixture with admitted packing. Use a builder or
     pending denial after a restore and a deterministic retained-byte
     denial where the route charges it. Capture the ordered caller
     charges through the first refusal in both modes.
   - Trigger cancellation at the same named ordinary evaluation
     boundary in paired Auto and Off runs. Use an eligible state that
     Auto converts or restores before the boundary. Record the caller
     poll and observer sequences, stop record and ordered prefix.
   - Run the opaque serial and closed scalar parallel subjects in both
     modes and observe their retained representation.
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
    reusable slot covers it. Observe peak reserved staging, including
    job descriptors, and exact caller charges. With several backed slots,
    observe the active runtime worker count separately. Decline the first
    optional launch and compare the result and caller charges with the
    serial reference. Under the smaller buffer also check an empty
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
- Step 7: both typed products release a native directory, retain a typed
  record and restore it in Auto. Off uses native retention throughout.
  Auto preserves the original custody, key memo and shared handles.
  The next update takes the same copy-on-write path and gives the same
  downstream provenance result. Both modes give byte-equal witnesses,
  holding certificates and canonical key bytes. The ordinary replay
  path accepts both producers' evidence and the ordinary certificate
  checker accepts both certificates.
  Insufficient backing, optional conversion refusal, out-of-layout
  states and the mixed branch retain the native state without an
  additional stop. A later state reuses the capacity released by the
  failed conversion. Peak backing stays within the resolved capacity.
  The tight-limit runs agree on the ordered charges, first refusal,
  diagnostic and preceding ordered result. The paired cancellation runs
  give the same caller poll and observer sequences, stop and ordered
  prefix. The packing field, value and metadata stay out of stop records,
  evidence and wire results. The opaque and scalar controls retain the
  ordinary representation in both modes.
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
  later head and each job descriptor. Runtime workers remain within the
  active optional width. An optional launch refusal reduces that width
  without changing the result or caller charges. At one byte short,
  `NotSimulated::ParallelWorkspace`
  reports `available = needed - 1` and the full envelope as `needed`
  with the expected catalog fields and code. No expansion starts or
  charges a caller budget. Empty and horizon results take precedence
  over the staging refusal.

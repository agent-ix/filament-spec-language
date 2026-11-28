---
id: TC-631
title: "EN-5 builds the DTMC or MDP product with monitors, accumulators and intermediate states"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-196
    type: verifies
---
# TC-631: EN-5 builds the DTMC or MDP product with monitors, accumulators and intermediate states

## Description

Verify the product for §15.1, §15.2 and §15.4, intermediate states for residual nondeterminism, `NotMarkov`, and determinism.

Scope: FR-196-AC-1 to FR-196-AC-4, FR-196-AC-6 to FR-196-AC-12, FR-196-AC-14, FR-196-AC-20 and FR-196-AC-22.
Canonical-key procedures below are prospective, not execution evidence.

## Test Procedure

Fixtures: ADR-024 §7.1 and §7.2 models and claims; `Link` with `Deliver`; the two `Health` variants of FR-187-AC-3.

1. Build §15.1's product and check layering and probability sums.
2. Build `P95`'s product at `5 ms` and read the accumulator values and an edge probability.
3. Build `Deliver` over every scheduler and under `Even`.
4. Build the `Health` variants over every scheduler and under a workload; build one request twice.
5. For every FR-196 worked vector, derive its actual model/claim/node/unit
   context and compare exact JCS product-key octets and component bodies.
   Hold the model key fixed and vary monitor horizon/phase, activation,
   amount, each exact weighted sum and pending identity independently.
6. Accumulate steps/reward to threshold equality and two values above it;
   end an active measure without B at its horizon; compare unactivated
   zero, active zero and completed zero. For weighted sums (1,2) and
   (2,4), apply one true contribution of weight one.
7. Create a real SCH-2 residual choice with a drawn empty vector and with
   two random Boolean parameters; vary receiver/non-random arguments and
   reverse the random vector. Compare typed signed zeros/NaN payloads,
   option absence and reference universes in the actual draw domain.
   Verify no monitor/accumulator advance occurs at the intermediate.
8. Supply each FR-196 admission negative; compare Reach/ExpectedReward/
   LongRunFraction actual None with a fabricated zero accumulator, and
   compare digital timed states differing only in one clock/deadline.
   Derive Retx clock identities/caps/scale from the checked declarations;
   compare FR-196's complete digital arrays after delay, loss/reset and
   same-time steps. Test success exactly at D, success after D, until
   prefix failure, terminal idle closure and no admissible same-time
   success including current-clock idle stutters. Test the quiescent
   x>=1/D=1 tail with observations at time1 and time2, mandatory positive
   delay before each stutter, irreversible idle control and infinitely
   many observation letters on an admitted lasso. A real every-scheduler
   residual discrete draw follows already applied unit delays and resolves
   only its discrete update. Check workload multi-post-state race NotMarkov,
   every-scheduler delay-distribution refusal and drawn-timed unknown-tag
   refusal; none is a pending positive. Compare named Observe/IdleDelay
   choices at the same D=1 key and ordinary/enter-idle delays from running;
   replay each choice with exact clocks, phase, letter and elapsed reward.
   For expected elapsed x>=1 with cap2/no deadline, check admitted wait4
   at threshold3 and the exact 3/4-delay,1/4-observe chain (value5),
   actual almost-sure observation progress and supremum +infinity. Reject
   a claimed maximum3 from deterministic policies and a delay-only
   recurrent witness. Compare the early/late one-shot operation vector:
   equal running post-keys reached by pure delay and a goal observation
   have different objective continuation; reject a public-key goal alias. Refuse every timed
   shape/clock/deadline negative; stop at the actual identity-byte/product
   budget and inspect the outcome.

9. Build a claim `over` an object type of a population with two live objects; read `initial` and compare the keys of equal model and monitor states under the two bindings.
10. Build a `steps` measure whose `A` never holds, and a `steps` measure activated at a terminal model state; build a fraction whose predicate differs between a position and its successor.
11. Build an every-scheduler `accumulate` over a draw with several post-states and a nonzero reward on the drawn step; read the reward of the draw edge and of each resolution edge.
12. Build a timed product under a workload with a mixed race: given `A` with conditioned support 9 and 10 digital units, free `B` with window `[1, 2]`; list the `FreeDelays` actions and their canonical bodies, read the state's ProductKey, and decode each malformed `free-delays` body of FR-196-AC-14.
13. Over a timed subject where `copy` carries `us`'s element into `ts` and `work` is guarded by `forall(e in self.ts: e.x >= 5 ms)` (and `e.x > 4 ms`), settle `probability >= 0.5` and `probability <= 0.5` of `eventually[0 ms, 10 ms]` over both products and check the first certificate.

14. For a plain deadline claim on the region route (FR-196-AC-22), take a quiescent state for each of `eventually[0, D] B`, `until[0, D](A, B)` and `always[0, D] B`, each of maximum and minimum, with the deadline clock at most `D` and above `D`, and `B` true and false at the state: 24 hand rows. Compare the value of the tail-entry state with the table of "Idle tail of a plain deadline monitor" for each row, on the producer and on the checker, and check that no `"idle-ready"` or `"idle-delayed"` state is built.

Tag the tests `#[trace("TC-631", "FR-196-AC-n")]`.

## Expected Results

- Step 1: at most 1,001 undecided states plus two decided states; sums 1; every path decided within 1,001 positions.
- Step 2: values `0`, `1 ms` to `4 ms` and saturated `6 ms`; `343/5000`.
- Step 3: an MDP with two actions per live state; a DTMC with FR-187-AC-2's probabilities.
- Step 4: intermediate states the monitor does not read; `NotMarkov` under a workload and for the empty variant; equal builds.
- Step 5: exact full canonical product keys; every specified distinction
  survives values/ranking/policy/component-bias/rejection round-trip,
  while graph materialization order changes no bytes.
- Step 6: equality remains exact, both finite overflow values normalize
  to one tag, censoring is distinct, and weighted pairs remain distinct
  with subsequent exact terminal ratios 2/3 and 3/5.
- Step 7: actual pending empty vector differs from None; every varied
  identity/value/parameter position changes its key; the intermediate
  retains the source monitor/accumulator and resolution advances once.
- Step 8: malformed/context-inapplicable forms refuse; exact-only forms
  retain real None and timed model keys retain clocks. A resource stop
  gives no truncated/default key or fabricated pending tuple. Clock
  identity/order/scale/caps and optional deadline match the exact digital
  arrays. Delays advance elapsed time without adding predicate positions;
  discrete resets preserve deadline time, success at D accepts and success
  after D rejects. Idle stutters read their advanced clocks at chosen
  positive-delay instants; time1 accepts x>=1/D=1, time2 rejects. A
  delay-only tail without future observations is not admitted TS-5
  evidence. Ordinary pending resolves no extra elapsed delay; the two
  unsupported race cases remain refusals, and drawn-timed refuses.
  Tail actions have distinct complete names and replayable effects.
  The exact geometric elapsed witness has value5>3, reaches the first
  observation almost surely and retains a valid infinite observation
  continuation; waiting components give supremum +infinity without
  an inadmissible attaining witness or an invented progress bound.
  Early+delay and late share the same (f=true,x2) key; only late is a goal
  edge, with terminal elapsed contribution0 versus the unhit residual
  minimum1. Objective absorption supplies no fabricated key/default row.
- Step 9: one initial entry per binding; the same model and monitor state
  under the two bindings are two states whose keys differ in `binding`.
- Step 10: every path of the never-activated measure ends at the decided
  `unactivated` control with amount zero; the terminal-activated `steps`
  measure adds 1 per stutter step to its horizon; the fraction counts the
  position a step leaves.
- Step 11: the draw edge carries the draw's reward, each resolution edge
  carries every reward at 0, and the accumulator holds the draw's reward
  once.
- Step 12: four `FreeDelays` actions, rows given `[9]` then `[10]`; `pending`
  is null; equal post-key and elapsed outcomes are one merged edge; each
  malformed body refuses.
- Step 13: `>= 0.5` settles with value 1 and an accepted certificate; `<= 0.5` is refuted; on both products.

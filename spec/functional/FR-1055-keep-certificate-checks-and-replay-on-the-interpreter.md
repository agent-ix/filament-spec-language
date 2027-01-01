---
id: FR-1055
org: agent-ix
title: "Keep certificate checks and replay on the interpreter"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/ADR-018, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-024, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-029, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-1051, type: references }
  - { target: ix://agent-ix/filament-spec-language/FR-189, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-191, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-188, type: depends_on }
---
# FR-1055: Keep certificate checks and replay on the interpreter

## Description

Core certificate checkers and counterexample replay SHALL evaluate checked
terms only through the interpreter, whatever execution backend the producing
engine used. This narrows backend selection at the trust boundary; it does
not change the trusted-base and independence rules of FR-1051.

## Inputs

An engine result and its certificate or counterexample; for statistical EN-4,
FR-189's StatisticalRequest, including its phase-2 `audit_samples:
Option<u64>` request setting, run seed, test index, sample index and recorded
sample inputs. The setting name is `statistical.audit_samples`; it is an
audit sample count, not a StatisticalLimits budget or witness-retention count.

## Outputs

Existing certification, replay and statistical result types; `Fault` on a
statistical interpreter recheck difference.

## Behavior

- A core checker or replay operation SHALL construct its own interpreter
  evaluation path and SHALL NOT accept a caller-supplied non-interpreter
  prepared value as an evaluation oracle.
- A proof whose existing core certificate checker accepts SHALL retain
  `Certified`. A first-party proof for which no core checker exists SHALL
  retain `Uncertified`, subject to existing certified-proof request policy.
  A rejected certificate SHALL follow its existing rejection settlement;
  backend selection SHALL NOT certify it.
- Statistical EN-4 SHALL interpreter-recheck the caller-selected number of
  samples from every test evaluated on a non-interpreter backend before
  publishing its measurement. FR-189's existing StatisticalRequest SHALL
  carry `audit_samples: Option<u64>` for this phase-2 setting. A
  non-interpreter run SHALL require an explicit `Some(K)` with K positive;
  omission and zero SHALL produce a typed statistical request refusal,
  naming `statistical.audit_samples`, through the existing
  invalid_runtime_input/invalid-value request-refusal route before sampling.
  No numeric default applies. Interpreter-only runs MAY omit it and need no
  duplicate evaluation; they SHALL refuse an explicitly supplied zero too.
- For each audited test, let N be the number of logically merged sample evaluations
  in its canonical trace-index prefix, including an undefined event's
  evaluation and excluding speculative samples discarded by FR-191. A
  supplied K SHALL lie in 1 through N. Where the method fixes N before
  sampling, K above N SHALL refuse at preflight without draws. Otherwise a
  run otherwise ready to publish a measured result that discovers N below K
  SHALL return that typed request refusal, naming the requested K and
  available N. An earlier evaluation limit or cancellation SHALL retain its
  existing stop rather than become an audit-configuration refusal.
  The engine SHALL NOT clamp K or silently disable the audit.
- The subset SHALL contain exactly K distinct sample indices per test.
  Starting with eligible indices in ascending trace-index order, the
  selector SHALL repeatedly use FR-188 weighted_choice with equal unit
  weights over the remaining indices, choosing and removing one index.
  Selection ordinal j uses ChoicePoint { seed: request.seed,
  trace: test_index, step: j, choice: 0 }. Audit selection SHALL use its own
  calls and counters, never advance primary simulation choice indices or
  change primary sample counts. The resulting set SHALL be rechecked in
  ascending trace-index order. Seed, test index, N and K alone determine the
  selection, independently of worker completion order.
- Each selected sample SHALL replay the identical recorded scheduler and
  argument choices, admitted inputs and evaluation limits. It SHALL compare
  the event or measure evaluation and all FR-295 parity members, not draw a
  replacement sample or add another statistical observation.
- A recheck difference SHALL terminate EN-4 with `Fault`, carrying seed,
  test and sample indices and the differing evaluations, with no measured
  verdict. Cancellation or a recheck failure SHALL NOT publish an unchecked
  measurement. Interpreter-only EN-4 needs no duplicate evaluation.

The ordered sampling seam provides the primary evaluation record to the
interpreter recheck owner only after the sample's trace index and draw are
admitted for merge. It requests rechecks only for a run ready to publish its
measurement. For an audited route, qualification compares equal completed
workloads in `en4/sample` on the interpreter and selected backend up to
10^7 samples, accounting for replay of the requested audit subset.

The standalone experiment in [ADR-046](../decisions/ADR-046-accelerate-packed-finite-workloads-on-the-gpu.md)
uses independent long seeded walks. EN-4 qualification requires its own
timings. A future accelerator needs the same choice coordinates, admitted
transitions, ordered stops, and materialized outcome under
[FR-1072](FR-1072-execute-bounded-seeded-walks-in-gpu-batches.md) and
[NFR-148](../non-functional/NFR-148-qualify-sustained-gpu-walk-throughput.md).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1055-AC-1 | A non-interpreter producing backend whose calls are instrumented receives no calls from core certificate checking or counterexample replay; an accepted closure certificate retains Certified, a proof kind with no checker retains Uncertified, and a rejected certificate retains the existing rejection result. | Test |
| FR-1055-AC-2 | For a non-interpreter EN-4 test with N = 5 eligible evaluations, audit_samples Some(1) selects exactly one seeded index and Some(5) selects all five; equal seed, test index, N and K reproduce the same subset with one or four workers. None and Some(0) refuse before any draw; Some(6) refuses before draws when N is fixed in advance and otherwise after N becomes known, with no measured result. The refusal names statistical.audit_samples, requested count and available N where known. An interpreter-only run accepts omission and performs no duplicate evaluation. Audit selection and rechecks leave primary samples, counts, stopping index and choice coordinates unchanged. | Test |
| FR-1055-AC-3 | A backend differing only on a selected sample's value, typed cause or loss records causes Fault naming the seed and both indices, with no measured result. An agreeing backend preserves the ordinary statistical result. A cancelled recheck publishes no measured result. | Test |

## Dependencies

ADR-018 PC-1 and ADR-029 EB-3 own certification and interpreter replay.
ADR-024 ST-1 and SV-1 own statistical EN-4 and its measured vocabulary.
FR-189 owns StatisticalRequest and FR-191 owns request-setting and worker
semantics. FR-188 owns the existing deterministic weighted-choice operation.
This is a new phase-2 request member, not a claim that current source already
has it. No audit-count default is inferred from max_witnesses or from the
unrelated existential witness_samples setting.

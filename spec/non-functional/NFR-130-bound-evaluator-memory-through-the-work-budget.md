---
id: NFR-130
title: "Bound evaluator memory through the work budget and the live-occurrence limit"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-262, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-100, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-255, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/NFR-009, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-1040, type: constrains }
---
# NFR-130: Bound evaluator memory through the work budget and the live-occurrence limit

## Statement

While a checked-term evaluation runs, the evaluator SHALL keep the memory it
holds for live call frames, pending operands and partial results at no more
than 1 KiB per `work_units` unit charged so far and at no more than 1 KiB per
live occurrence counted by the `evaluation.live_occurrences` limit, plus the
size of the admitted inputs. The live-occurrence limit bounds the evaluation's
memory independently of its work budget, so a caller who raises
`work_units` keeps a memory bound. The evaluator SHALL have no limit on depth or
frame count alone, and no byte limit.

An ordinary native constructor's required reservation capability SHALL preserve
this no-byte-limit policy: the owning operation lends an explicit no-quota
policy that adds no counter, debit, allocation or cancellation poll. The
original constructor still performs its own fallible allocation and retains
its typed physical failure and requested size; that failure is not a
configured byte limit. The owning functional rows are
[FR-1040-AC-13](../functional/FR-1040-check-and-lower-clock-place-references-and-presence-in-population-forms.md)
for Clock construction through model candidates, expression evaluation and
observation admission, and
[FR-262-AC-14](../functional/FR-262-evaluate-values-and-calls-at-any-depth.md)
for native Integer construction/copy and preserved evaluation accounting. The
memory ratios above SHALL NOT be converted into a byte allowance or an extra
work charge. Admission/model limits keep their separate scope below.

**Live occurrences.** Before it binds the evaluated arguments of a checked
pure-function call (the `function.call` charge point, after that charge is
granted), the evaluator SHALL count the call's live occurrences: over every
call frame in progress, the new callee's frame included, one for the frame
plus `occ(v)` (`filament.value.accounting/v1`'s occurrence count) of each
argument value bound in it. When that count exceeds the
`evaluation.live_occurrences` setting (FR-255, default 1048576), the
evaluation SHALL stop `incomplete` with `stage_limit_exceeded` naming
`evaluation.live_occurrences`, its configured value and the count reached, at
that call, before the frame is pushed. A frame's occurrences leave the count
when its call returns. The count is one sum per application: the frames of
registered host bodies, of interpreted functions and of calls an evaluator
runs inside one step of a frame all add to it, so the limit stops a call at
the same count whether the application began at an interpreted function or
at a registered host body (FR-485). Both the std evaluator and the no-std evaluator
(FR-402) SHALL count and stop identically.

## Rationale

ADR-030 decides that nesting depth is never a limit, and FSpec FR-460 admits
occurrence counts among the resource limits that bound a stage. The work
budget alone bounds memory only through the work charged so far, which is
cumulative: a caller who raises `work_units` to let a long computation finish
also lifts every memory bound, and a 5,000,000-frame recursion then holds
gigabytes. Live occurrences are a resource measure, not a depth: they count
the frames and argument values the evaluation actually holds at one moment,
so they fall when calls return, and two calls holding the same live values
count the same whatever their nesting. A limit on depth or frame count alone
would make a result depend on depth alone, and a byte limit would make it depend on
the platform's allocator and data layout, so two machines could disagree on
whether one evaluation completes; the occurrence count is defined on values
and is the same everywhere. Reaching either limit is incomplete, never a
refusal or a false result, and each names the setting that raises it.

## Scope

One checked-term call, family evaluation or protocol-slot operation on the
`filament.value.accounting/v1` meter (NFR-009). Input documents, the checked
package and immutable environments are inputs, not evaluation memory.
Intake and model normalization keep their own limits (FR-056, FR-106).

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Peak evaluation memory per charged work unit over a recursion of depth 1,000,000 | at most 1 KiB | at most 1 KiB | test: growth of the peak resident set across the evaluation divided by the `work_units` consumed |
| Peak evaluation memory per live occurrence over the same recursion | at most 1 KiB | at most 1 KiB | test: the same growth divided by the largest live-occurrence count reached |
| Deep recursion outcome | completes, or `incomplete` at the work budget or the live-occurrence limit | no depth refusal, no native stack overflow | negative-abuse-testing |

## Verification

A Rust public-API test calls the recursive function of AC-1 through the
checked-package call entry on an unlimited meter and on a short one and
reads the outcome and the consumed `work_units`. A second test, run alone on
Linux, runs the AC-2 call and divides the growth of the process's peak
resident set (`VmHWM`) by the consumed `work_units` and by the live-occurrence
high-water count. A run-level test drives the same function through the
`run` operation with raised and default limits.

### Successor memory ownership

For `filament.value.accounting/v2`, keep the live-occurrence limit and
pre-bind denial after the call grant. Each live frame SHALL account for its
fixed header, its declared binding and operand slots including unused
capacity, and its admitted continuation footprint. Count inline slot and
operand storage using the shipped layouts on each supported target. A slot
covered by its frame's reservation is counted once. Include excess capacity
and transient growth overlap in the declared heap bound. Immutable admitted
inputs are outside the evaluation-owned envelope.

Each shipped interpreted task and host body SHALL declare and demonstrate
its worst-case continuation footprint per live frame, including its inline
state and all owned backing reachable across suspension on any branch.
Preflight under FR-262 SHALL refuse a missing, unverified or out-of-envelope
declaration before any plan selection or factory invocation. Qualification
SHALL check the inventory of shipped tasks and host bodies, including
generated bodies and the checked-package interpreter.

Attribute all evaluation-owned pending payloads and scratch to their
originating paid ordinary span or bulk capacity grant under the selected
policy. Per paid span, the canonical allowance is the maximum number of
entries times the policy's ordinary capacity per action. Include a physical
allowance of the maximum pending entries times the target's inline operand
size. Sum all live payloads and their backing. Binding or suspending may
transfer ownership of an admitted payload, and any new owned copy needs its
own applicable grant. Charge oversized capacity through the selected
policy before allocation, and account for its physical backing under the
bulk grant's envelope. Check paid span capacity, separately funded bulk
capacity and structural frame capacity independently. The v1
bytes-per-work-unit measure and original qualification remain specific to
v1.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-130-AC-1 | `function d using v(n: Int[0, 1000000]): Integer pure decreases(n) { if n > 0 then d(n - 1) else 0 }` called with `n = 200000` on a meter with unlimited `work_units` and the default `evaluation.live_occurrences` completes with `0` on the default thread stack; called on a meter whose `work_units` is below the work the call needs, it returns `Incomplete` naming the `work_units` limit, with no completed value; no outcome of either call names depth or frames. | Test (TC-1930) |
| NFR-130-AC-2 | For the call of AC-1 with `n = 1000000` on unlimited `work_units` and unlimited `evaluation.live_occurrences`, the growth of the process's peak resident set across the evaluation divided by the `work_units` it consumed is at most 1 KiB, and divided by the largest live-occurrence count reached is at most 1 KiB. | Test (TC-1931) |
| NFR-130-AC-3 | Through the `run` operation, `d` called with `n = 1000000` and `accounting.work_units` raised to `100000000000` under the default `evaluation.live_occurrences` (1048576; each frame holds two occurrences) stops with exit 22 and the outcome `{"kind": "incomplete", "limit": "evaluation.live_occurrences", "value": "1048576", "setting": "evaluation.live_occurrences"}`; with `call.evaluation.live_occurrences` 4000000 the same call completes with `0`. | Test (TC-2164) |
| NFR-130-AC-4 | Through the `run` operation under default limits, `d` called with `n = 1000` completes with `0`; with `call.evaluation.live_occurrences` 0 it stops incomplete at its first call, because zero is a real limit; a `call.evaluation` with `live_occurrences` `-1`, `1.5` or `"x"`, or with an unknown member, refuses `invalid-request` at stage `request`, exit 20, naming the member. | Test (TC-2165) |
| NFR-130-AC-5 | An application whose root frame holds 3 live occurrences calls a function whose frame holds 4, and that function calls one whose frame holds 4, under an `evaluation.live_occurrences` limit of 10. Whether the root is an interpreted function or a registered host body, the application stops `incomplete` at the third call with the limit 10 and the count 7 reached before it, and the two outcomes are equal; with the middle frame holding 3 both complete, reaching 10. | Test (TC-3124) |
| NFR-130-AC-6 | Under v2 with ample work, a call that would exceed the live-occurrence bound stops before binding and keeps the granted call unit in the prefix. Retrying with a fresh account and sufficient live allowance succeeds. | Test |
| NFR-130-AC-7 | For each shipped v2 task and host body, layout and suspension evidence accounts for the frame header, declared slots, and the bounded continuation. Pending payloads remain attributable to their paid spans or bulk capacity across suspension, resumption and return. A task declaring unaccounted backing beyond its envelope fails FR-262 preflight with zero spend. | Test and inspection |

## Dependencies

- ADR-030 D-1 (depth is never a limit), FSpec FR-460 (occurrence counts are a
  resource limit kind), FR-262 (evaluate values and calls at any depth),
  FR-255 (the accounting settings and `evaluation.live_occurrences`) and
  NFR-009 (bound checked-term evaluation work).

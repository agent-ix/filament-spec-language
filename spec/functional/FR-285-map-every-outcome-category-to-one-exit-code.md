---
id: FR-285
title: "Map every outcome category to one exit code through one total function"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: references
  - target: "ix://agent-ix/filament-specification/FR-301"
    type: depends_on
---
# FR-285: Map every outcome category to one exit code through one total function

## Description

FSL F `diagnostic`, which holds the ADR-013 O-16 category type, SHALL define
one total function from an O-16 category to an exit code (ADR-029 CB-4).

The category type is `Category`, in `fsl-foundation`'s `diagnostic` module.
It is the one O-16 category type: a stage or call outcome's category and a
terminal record's category (ADR-013 O-24) are both `Category`, and no proof
result has a category type of its own.
Every frontend takes its exit code from this function only: FSL's `command`
operation (FR-027, FR-100), the driver's `quire` binary and a qualified
binary.

| O-16 category | Exit code |
| --- | --- |
| success | 0 |
| violation | 10 |
| undefined | 10 |
| refusal | 20 |
| unsupported | 21 |
| incomplete (limit, cancellation, deadline, budget; a state-clause run whose snapshot object lacks a declared member) | 22 |
| inconclusive: a proof or `analyze` item | 22 |
| pending: a supplied-trace clause still pending when the trace ends | 0 |
| indeterminate: a finite-window clause (FR-501) whose window is closed and whose evidence stays unresolved | 11 |
| internal-failure (including tool failure) | 30 |

The category undefined belongs to non-proof evaluation items: an `execute`
or `run` outcome (FR-100, FR-279) and a clause run (FR-109). Such an item
exits 10 and keeps the label `undefined` in machine output, so it stays
distinct from a violation. A proof item (`prove`, `analyze`) never has the
category undefined: an undefined claim evaluation settles it `refuted` with
cause `UndefinedEvaluation{where, cause}`, category violation (FR-281). An
undefined clause evaluation over a supplied trace (FR-283) is likewise a
violation. Each of these exits 10.

The category indeterminate belongs to a supplied-trace clause under the
finite-window profile (FR-501) whose window is closed and whose evidence still
leaves the claim open (a missing or conflicting valuation, an incomplete input,
missing history, or a straddled bound). It is neither a violation nor a success:
the trace lacks the data to decide the claim. It exits 11, a code of its own, so
a script that tests for exit 10 does not read it as a violation and one that
tests for 0 does not read it as success. The code sits in the evaluation-result
decade beside 10 and ranks below it in severity, so an indeterminate item never
hides a violation in a multi-item outcome. FSpec FR-301 owns the exit-code
catalog; it must add 11 and the order below (see References).

FSpec FR-301 gives exit 22 to an incomplete result and exit 0 to a run
that completed without violation. An inconclusive proof or `analyze` item
did not settle its claim, so it is incomplete and exits 22. A supplied-trace
clause still pending when the trace ends (FR-283) observed no violation, so
it has the category pending, a category of its own that is not FSpec's
inconclusive, and exits 0. The machine-output record of a pending item SHALL
carry the status `pending` and the ids of the pending clauses, so that a
consumer can tell "no violation observed" from "all obligations discharged".

### The catalog owns the label and the exit

`Category` is the shared semantic catalog's type
(`filament_semantic_value::catalog::Category`), which holds exactly the ten values of
the table, `Pending` and `Indeterminate` included. FSL reads the label (`as_str`)
and the exit (`exit_code`) of every temporal and every other outcome from the
catalog's `Category` and keeps no local mapping from an outcome to a label or an
exit: a pending outcome has `Category::Pending` (label `pending`, exit 0) and not
`Category::Inconclusive`, and an indeterminate outcome has
`Category::Indeterminate` (label `indeterminate`, exit 11). The catalog's
`trace_exit_code` equals its `exit_code` for every one of the ten categories, so a
trace outcome and any other outcome of one category exit alike. The single-report
run path and the multi-item ranking both read the catalog and neither keeps a
table. The catalog's exits, in the order success, violation, undefined, refusal,
unsupported, incomplete, pending, indeterminate, inconclusive, internal-failure,
are 0, 10, 10, 20, 21, 22, 0, 11, 22, 30, and they equal the table above.

A multi-item outcome exits with the most severe code present, in the order
30, 20, 21, 22, 10, 11, 0 (FSpec FR-301's order with 11 added below 10).

A `StageFailure::Refused` or `StageFailure::Limit` that carries `protocol_results`
(FR-503) takes its category from its own cause alone: the first `Refused` result
in declaration order for `Refused`, and incomplete for `Limit`. The payload
changes no category and no exit, and each `Refused` result is an item of the
multi-item rule above.

`StageFailure` maps to a category as follows: `Refused` takes the category of
its cause, so a profile-gated construct is unsupported (21) and any other
refusal is refusal (20); `Limit` and `Cancelled` are incomplete (22); `Fault`
is internal-failure (30). `CallFailure::Input` is refusal, `Cancelled` is
incomplete and `Fault` is internal-failure; `CallFailure::Unsupported`
(FR-294, FR-296) is unsupported and `CallFailure::Limit` is incomplete.

## Inputs

An O-16 category (inconclusive for a proof or `analyze` item, pending for a
supplied-trace clause pending at the trace's end); or those inputs for each
item of a multi-item outcome.

## Outputs

One exit code.

## Behavior

- The exit function shall map each O-16 category to the code the table
  states.
- The exit function shall map the category indeterminate to 11.
- The FSL entry shall read the label and the exit of every outcome from the
  catalog's `Category` and shall keep no local mapping, and the run path and the
  multi-item ranking shall read the catalog and no other table.
- The exit of a category shall equal its trace exit for every category.
- The exit function shall map an inconclusive proof or `analyze` item to 22
  and the category pending to 0.
- The machine-output record of a pending item shall carry the status `pending`
  and the ids of the pending clauses.
- When an outcome holds several items, the frontend shall exit with the most
  severe item code under the order 30, 20, 21, 22, 10, 11, 0.
- Each `StageFailure` and `CallFailure` variant shall have the O-16 category
  the Description states.
- A non-proof evaluation item whose category is undefined shall keep the
  label `undefined` in its machine-output record.
- Each FSL frontend shall derive its exit code from this function only.
- Every FSL outcome and terminal record shall report its category as the
  one `fsl-foundation` `Category`.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-285-AC-1 | For each of the ten table rows, the exit function returns the code the table states, and the catalog's `trace_exit_code` equals its `exit_code` for each of the ten: an inconclusive `analyze` item with cause `CertificateRejected` exits 22, FR-283-AC-1's pending clause (category pending) exits 0, and FR-501-AC-4's `Indeterminate` clause exits 11. FR-281-AC-2's `refuted` terminal record reports its category as `Category::Violation`, which the same function maps to 10. | Test (TC-769) |
| FR-285-AC-2 | Multi-item outcomes with item codes {10, 22} exit 22; {0, 30, 20} exit 30; {21, 22} exit 21; {20, 21} exit 20; {0, 10} exit 10; {10, 11} exit 10; {11, 22} exit 22; {0, 11} exit 11; {0} exit 0. | Test (TC-769) |
| FR-285-AC-3 | `StageFailure::Refused` with a profile-gated cause exits 21 and with an `ill_typed` cause exits 20; `StageFailure::Limit` and `StageFailure::Cancelled` exit 22; `StageFailure::Fault` exits 30; `CallFailure::Input`, `Cancelled` and `Fault` exit 20, 22 and 30. | Test (TC-769) |
| FR-285-AC-4 | FR-100's outcome mapping renders FR-100-AC-10's `sum-out-of-domain` evaluation as `{"kind": "undefined", "reason": "sum-out-of-domain"}` and exits 10. | Test (TC-769) |
| FR-285-AC-5 | A `run` whose compile reaches a stage limit (the source byte limit set to 1, and `s3.nodes` set to 1) refuses with the `stage_limit_exceeded` code in category `incomplete`, exits 22 and not 20, and the refusal names the limits field and the configured bound. | Test (TC-769) |
| FR-285-AC-6 | `CallFailure::Unsupported` with cause `NotSupplied` and with cause `Untranslatable` each exit 21, and `CallFailure::Limit` naming `prepare.compile_work_units` exits 22. | Test (TC-769) |
| FR-285-AC-7 | A finite-window clause run (FR-330) whose result is FR-501's `Indeterminate` reports category `indeterminate`, keeps that label and the reason in its machine output, and exits 11; it does not exit 10 or 0. | Test (TC-769) |
| FR-285-AC-8 | A `StageFailure::Refused` carrying `protocol_results` [W `Emitted`, X `Refused` with an `ill_typed` cause] exits 20, one whose first `Refused` result has a profile-gated cause exits 21, and a `StageFailure::Limit` carrying [W `Emitted`, Z `Incomplete`] exits 22; removing the payload from each changes neither category nor exit. | Test (TC-769) |
| FR-285-AC-9 | A clause pending when its supplied trace ends has `Category::Pending`, exits 0 with the label `pending`, not `Category::Inconclusive`; its machine-output record carries the status `pending` and the ids of the pending clauses, and a run whose clauses are all discharged carries no pending status and no pending ids; a `monitor` OutcomeDocument whose only item is a pending clause (FR-286-AC-8) has category pending, exits 0 and names the clause. | Test (TC-769, TC-770) |
| FR-285-AC-10 | The label and exit that `run_clause` reports for a finite-window `Pending`, `Indeterminate`, `Completed(true)`, `Completed(false)` and `Incomplete` outcome equal the label and exit the multi-item ranking reads for the same outcome. | Test (TC-769) |
| FR-285-AC-11 | The label and exit of a finite-window `Pending` and `Indeterminate` outcome equal the catalog's `Category::Pending.as_str()` and `exit_code()` (`pending`, 0) and `Category::Indeterminate.as_str()` and `exit_code()` (`indeterminate`, 11), and FSL production source holds no local mapping: it contains no literal `("pending", 0)` or `("indeterminate", 11)` label and exit pair and no `match` over a temporal or trace outcome (`TemporalCategory`, `ClauseDisposition` or an equivalent) that yields a label or an exit code, every label and exit being obtained by calling the catalog's `as_str`, `exit_code` or `trace_exit_code` on a `Category` value. | Test (TC-769) |
| FR-285-AC-12 | A finite-window `Pending`, `Indeterminate`, `Completed(true)`, `Completed(false)` and `Incomplete` outcome has the label and exit `pending`/0, `indeterminate`/11, `success`/0, `violation`/10 and `incomplete`/22. | Test (TC-769) |
| FR-285-AC-13 | A `run` of a state clause over a snapshot whose selected object lacks declared members refuses `invalid_runtime_input`/`missing-member`; the item cause's `fields` name the population, the object key, the first missing member (`member`) and every missing member admission requires of the object (`missing`, comma-separated, in declaration order): each missing required member and each missing optional member the clause reads, and the text output prints them on an `at:` line (`at: population ix://t/b/changes, object c, missing last_push_at`); a `context` selection names the machine (`machine`) in place of the population and object (`at: machine ix://t/b/lifecycle, missing ready`), the run of a fence clause and of a checked package file naming the fact the same way. | Test |
| FR-285-AC-14 | A `run` of a state clause over a snapshot whose selected object lacks a declared member (one its `fields` do not carry; a member present with a malformed value is a refusal) is `incomplete` and exits 22, the same holds for a precondition over a `pre` snapshot and for a pre or post condition selected by an `invocation` document, read in the object its `self` names; on every such route the item's cause names the population, the object and the missing members, and a postcondition's snapshots may leave out an optional member the clause never reads (FR-285-AC-15); a `context` selection of a state machine is incomplete the same way when a machine context its admission reads lacks a declared field (the `pre` snapshot for side `pre`; the `pre` and then the `post` snapshot for side `post`, FR-106-AC-43), the cause and its locus naming the first snapshot that lacks it, and a temporal snapshot trace or monitor tape keeps its refusal; the same request naming a clause the program does not declare is a `refusal` (`missing_declaration`) and exits 20. The two exit codes differ, so a caller that maps them tells a fact the data lacks from a request that is wrong. | Test |
| FR-285-AC-15 | A `run` of a state clause over a snapshot object that lacks a declared optional member the clause never reads evaluates the clause and settles by its truth, the member being absent; a required member, or an optional one the clause reads, that the object lacks refuses `missing-member` naming it and the object. A clause whose body calls a function requires every declared member. | Test |

## Dependencies

- ADR-029 CB-4: the exit table, ruling RU-1.
- ADR-013 O-16, T-4: the categories and the failure types.
- ADR-011 §5: one total exit function.
- **Delivery:** FR-285-AC-11 and TC-769 step 10, and the category-and-exit half of FR-285-AC-9, are delivered by QSL-1574, which removes FSL's local temporal outcome-to-category mapping. The monitor half of FR-285-AC-9 (a `monitor` OutcomeDocument built from clause runs whose only item is a pending clause, exit 0) is delivered by QSL-1622 through FR-286-AC-8 and FR-286-AC-9.
- The shared semantic catalog (`filament-semantic-value`): the ten-value `Category`
  with `Pending` and `Indeterminate`, `exit_code` and `trace_exit_code`;
  FR-285-AC-11.
- [FR-027](FR-027-export-compiled-native-package.md), [FR-100](FR-100-run-a-named-function-through-the-spine.md): FSL `command`'s exit codes.
- FSpec FR-301: the six exit codes and the severity order, with undefined at
  10 as the FSpec half in References aligns it.

## References

- QSL-390 (ARCH-50): ruling RU-1, recorded on the ticket, and the
  team-leader decision ADR-029's References records, which reconciles RU-1
  with the QSL-366 ruling for proof items.
- FSpec FR-301-AC-2 (STD-141): the FSpec half. FSpec must add exit 11 for the
  category indeterminate and the order 30, 20, 21, 22, 10, 11, 0 to its exit
  table; the mirror is tracked on QSL-1500.

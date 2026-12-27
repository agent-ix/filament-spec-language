---
id: FR-1011
title: "Bound the plan search under the plan_search settings"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-specification/FR-801
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-805
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-461
    type: depends_on
---
# FR-1011: Bound the plan search under the plan_search settings

## Description

FSL SHALL give its plan search a `PlanSearchLimits` type in `fsl-analyze` whose members are FSpec FR-801's, each with its `plan_search.<member>` setting and a published default. These finite settings bound the plan search and determine its incomplete result when reached.

The request member that raises a limit is the plan request's `limits` (FSpec FR-805 "Request"), whose members are FR-801's bare member names (`max_states`, `max_certificate_entries`, `max_state_key_bytes`). In a `filament.plan-request/v1` document it is a top-level member; a `native-run/1` request carries the plan request's members under its `synthesis` member (FSpec FR-805's host request surface), so there the same `limits` member is `synthesis.limits`, with FR-805's meaning and refusals, and each refusal pointer is FR-805's plan-request pointer prefixed by `/request/synthesis`. The plan request has no other limits member.

## Behavior

- Each member SHALL be raisable through the library setter, the plan request's `limits` member (FSpec FR-805) and `--limit plan_search.<member>=<n>` (FSpec FR-461 Behavior 3).
- A `limits` member SHALL be named by its FR-801 member name.
- If a `limits` member has an unknown name, FSL SHALL refuse `invalid_runtime_input`/`unknown-member` at its pointer, as for any closed request object (FSpec FR-805); FSpec FR-461-AC-4's refusal applies only to an unknown setting name given to `--limit`.
- If a `limits` member has a zero, negative or non-integer value or a value above `u64::MAX`, then FSL SHALL refuse `invalid_runtime_input`/`invalid-value`, and for a value of another JSON kind `wrong-value-kind`, at its pointer before any search.
- Every limit pointer SHALL be FSpec FR-805's plan-request pointer under the `synthesis` member: `/request/synthesis/limits/<member>`.
- Reaching a `plan_search.*` bound SHALL stop the search `incomplete` with `limit-reached{limit, value, setting}` naming that bound.
- The `plan_search.*` settings SHALL be independent of the settlement bound `planner.max_steps` (FSpec FR-492).

Canonical source-policy state construction and admission SHALL enforce the
model-only `plan_search.max_state_key_bytes` and the existing automaton
identity-byte bound. Writer and reader scratch, output copies and retained
monitor vectors do not add kernel accounting requirements to the plan-search
contract.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1011-AC-1 | A plan request whose `limits` (FSpec FR-805) is `{"max_states": 1}` stops the plan search `incomplete` naming `plan_search.max_states`, exit `22`. | Test (TC-2861) |
| FR-1011-AC-2 | A plan request whose `limits` is `{"max_steps": 1}` refuses `invalid_runtime_input`/`unknown-member` at `/request/synthesis/limits/max_steps`, `{"max_work": 1}` refuses `unknown-member` at `/request/synthesis/limits/max_work`, and `{"max_states": 0}` refuses `invalid-value` at `/request/synthesis/limits/max_states`, each exit 20 with no search; a request with no `limits` reports every `plan_search.*` limit at its published default in the outcome's `limits`. | Test (TC-2861) |

## Dependencies

- FSpec FR-801 (the limits), FR-805 (the plan request and its `limits` member), FR-461 (setting names and refusals).

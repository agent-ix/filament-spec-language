---
id: FR-1073
org: agent-ix
title: "Commit accelerated statistical samples in order"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-189, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-191, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-192, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-1055, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-120, type: depends_on }
---
# FR-1073: Commit accelerated statistical samples in order

## Description

When a qualified sample kernel supplies observations, EN-4 SHALL commit them
in the existing test and trace-index order.

## Behavior

A proposed sample kernel evaluates an eligible finite trajectory or
sample event. Use FR-191's seed and sampler, test ordering and trace mapping
`i * m + j` for draw ordinal `i` of test `j` over `m` tests. Use the
existing scheduler and argument choice coordinates. Check ordinal arithmetic
before launch. An observation represents the same event, exact bounded value
or typed stopped/undefined result as the interpreter. Retain the occurrence,
sample location and replay coordinates needed by the existing owner.
A measure with no lossless bounded kernel representation is ineligible.

EN-4 owns method preflight, admission, the worker allowance and ordered
commitment. Implement the existing `BehaviourSampler` batch boundary.
Bound a batch by the caller's workers, the sampler's admitted width and the
remaining `max_draws`. Apply FR-120's per-expansion `max_trials`,
`max_candidates` and `max_clause_invocations` independently to each
expansion. Preserve ordered acknowledgements so a discarded sample cannot
consume cumulative model work. Validate device observation count,
indices, range and result discriminants before commit. A method decision,
stop, deadline or cancellation discards the uncommitted suffix. An invalid
or failed batch cannot produce a measurement.

The first committed undefined evaluation produces FR-189's Rejected result
with its typed locus. A quantile non-activation advances the draw index
without counting a sample. A predicate refusal takes the existing refusal
path. Keep fixed sample counts, Wald stopping decisions,
regenerative estimates, Bonferroni correction and exact arithmetic with
the existing CPU owner. Fixed-sample bounded events are the first candidate.
SPRT may later use the same sample kernel with ordered per-observation stops.
The proposal leaves dependent regenerative cycles on the existing route.
A phase-2 non-interpreter kernel qualifies under FR-1055's sample audit.
Sampling acceleration does not select a different settlement policy.

## Dependencies

- [FR-189](./FR-189-decide-a-probabilistic-claim-by-statistical-model-checking.md)
- [FR-191](./FR-191-bound-and-reproduce-a-statistical-run.md)
- [FR-192](./FR-192-settle-a-statistical-result-on-the-measured-axis.md)
- [FR-1055](./FR-1055-keep-certificate-checks-and-replay-on-the-interpreter.md)

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1073-AC-1 | On a two-test fixed-sample fixture, complete higher-index samples first and run with two admitted worker counts. Each committed event, count, exact estimate, interval and provenance equals the one-worker interpreter result. A separate fixture's earliest indexed undefined event produces the same early Rejected decision and locus, and a non-activation consumes one draw and zero counted samples. | Test |
| FR-1073-AC-2 | Set a fixed-method limit one below the required count and observe zero draws. Delay an expansion-bound stop while a later index completes. The earlier named FR-120 stop and its prefix match the interpreter, and the later observation contributes no cumulative model work. Speculative production stays within the admitted window. A deadline or cancellation returns the existing typed stop. | Test |
| FR-1073-AC-3 | A duplicate, absent or out-of-range sample index or mismatched audit recheck withholds measurement. An unsupported finite layout is ineligible before device work. An eligible exact fixed-width sample decodes to the same event or measure as the reference. | Test |

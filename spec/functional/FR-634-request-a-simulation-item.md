---
id: FR-634
title: "Request a simulation of finite nondeterministic behaviour through analyze"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-620
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
---
# FR-634: Request a simulation of finite nondeterministic behaviour through analyze

## Description

A `native-analyze/1` item with `kind` `simulation` SHALL enumerate or sample
the declared nondeterministic choices of a model subject within explicit
bounds (FSpec FR-181) through FR-120's simulator, and report the traces, the
coverage and the unexplored frontier.

### Decision: simulation is an analyze item that settles no claim

Simulation explores behaviours as model checking does but proves nothing. It
needs the same subject, documents and budgets. It is therefore an item of
the analyze request with its own kind `simulation` outside FSpec FR-290's
claim vocabulary. The in-process simulator owns settlement. An admitted
analyze operation may execute with an explicitly supplied FR-1072 walk
backend for sampled paths. Native settlement checks those paths and
supplies the same semantic item output; route-local resource outcomes may
differ. Ordinary execution uses
the native simulator.

### Decision: a violated invariant is a reported finding, not a settlement

A sampled or enumerated behaviour can reach a state at which a declared
invariant of the package is false. The simulation item SHALL report each
such violation as a finding in its result, naming the trace, the position on
it, the invariant and the object it was false for, so a reader sees the
violating run itself. It SHALL NOT turn the finding into a claim settlement
(`refuted`, a record or a counterexample): simulation visits a chosen part
of the behaviours, so a run that meets no violation proves nothing, and a
verdict on the invariant belongs to the invariant's own claim item (FR-951),
which explores every behaviour and certifies its answer. Reporting the
finding rather than dropping it keeps the evidence the simulator already
computes for every expanded state (FR-120 "Invariants") in front of the
reader; refusing to report it would hide a real violating run.

## Inputs

### Request item

- `kind`: `simulation`; no `claim`.
- `temporal.subject`: optional, the request's default subject otherwise.
- `simulation`: `{"mode": "enumerate" | "sample", "seed", "samples",
  "max_steps", "max_states", "max_state_key_bytes"}`: `seed` and `samples`
  only for `sample`; every bound a positive count with FSpec FR-181's
  published default.

## Outputs

- `category`: `success` when enumeration exhausted the bounded behaviours or
  sampling drew every requested sample; `incomplete` when a bound stopped it,
  with cause `LimitReached{limit}`, `state-key-limit-exceeded` or
  `cancelled`. An expansion that stops at a bound ends its trace or the
  enumeration and the item is `incomplete` with cause
  `{"kind": "limit-reached", "limit", "setting", "value"}`; for the candidate
  bound, `limit` `max_candidates` and `setting` `expansion.max_candidates`.
- `traces`: each trace's states in FSpec FR-181's typed canonical form and
  the choice taken at each step, a written transition (FR-120), as "Traces"
  below selects them.
- `coverage`: `{"states", "transitions", "choices"}`, each an ASCII decimal
  count over what the run visited, with one meaning in both modes:
  `states` the distinct state keys visited, `transitions` the distinct
  (pre-state, transition identity, post-state) edges traversed, and
  `choices` the distinct visited states at which more than one successor
  was enabled, the nondeterministic choice points the run met.
- `frontier`: the unexplored states by state key, or by position for a key
  beyond `max_state_key_bytes`.
- `seed`: echoed for `sample`.
- `findings`: the invariant findings on the reported traces, as "Invariant
  findings" below states; `[]` when there is none.
- No `record`, `certificate`, `counterexample` or `axes`: the item settles no
  claim.

## Behavior

- Enumeration is deterministic; two runs of one request give equal
  documents. Sampling with one seed gives equal documents.

### Traces

- **Enumerate.** Enumeration is FSpec FR-181's breadth-first expansion,
  which coalesces equal state keys, so the explored behaviours form a graph,
  not a tree, and listing every path through it would grow without bound on
  a cycle. Each explored state other than an initial one has a *discovery
  edge*, the edge by which the expansion first reached it, and the discovery
  edges form a tree rooted at the initial states. The item SHALL report one
  trace per leaf of that tree (a state no discovery edge leaves: a terminal
  state, a frontier state, or a state whose every successor was discovered
  earlier), running from its initial state along discovery edges to the
  leaf, in the leaves' discovery order. Every explored state lies on at
  least one reported trace and each leaf ends exactly one, so the traces
  cover the exploration with no more traces than states, and each is a real
  behaviour prefix that replays.
- **Sample.** The item SHALL report one trace per sample, `samples` traces
  in trace-index order `0` to `samples - 1`, each named by the echoed seed
  and its trace index and drawn by FSpec FR-181's sampler, ending at a
  terminal state or after `max_steps` steps.
- **Stopped expansion.** A trace ended by a stopped expansion is a prefix:
  its final state is not terminal. The traces, coverage and findings up to
  that state are kept, the invariants of that state included, `sample` goes
  on to draw its remaining samples, and `enumerate` reports the unexplored
  states in `frontier`. A sampled trace that already holds `max_steps` steps
  is complete.
- **Cancellation** returns `incomplete` with cause `cancelled` and the
  frontier at the time of cancellation.
- **Sampled expansion reuse.** When coverage needs an expansion already
  produced while drawing traces in the same sampled Analyze request, the
  request SHALL reuse that complete ordered expansion when it is retained.
  The memo is fresh for that request and bound to its subject and evaluation
  context. An entry is identified by the canonical state key, anchor and all
  expansion-relevant state payload. Only complete expansions with stable
  findings are retained; undefined findings, refusals and incomplete
  expansions use the native evaluator. The default retained-byte bound is
  64 MiB. Retention is measured with the native state retention estimator,
  including successor states and their origin custody. An entry that cannot
  be measured or admitted, or a full cache, falls back to native expansion;
  retained entries remain until the request ends. Cache reuse preserves
  ordered successor ordinals and semantic results. Cancellation during a
  reused expansion returns the route's typed cancellation outcome.
  Independent replay SHALL NOT use this memo.

### Invariant findings

- Every state on a reported trace is evaluated against every invariant
  clause of the package, as FR-120 "Invariants" evaluates an expanded state,
  the last state of a trace included. Each `InvariantViolated` and
  `InvariantUndetermined` result SHALL be reported as one entry of
  `findings`: `{"kind": "invariant-violated" | "invariant-undetermined",
  "invariant", "self", "trace", "position"}`, with `invariant` the clause's
  declared qualified name, `self` the object it was evaluated for (FSpec
  FR-181's typed canonical reference), `trace` the trace index and
  `position` the zero-based index of the state on that trace; an
  `invariant-undetermined` entry also carries `cause`, the evaluation's
  typed cause.
- **Enumerate.** A state may lie on several reported traces; its findings
  are reported once, at the first reported trace (in trace order) that
  passes through it, at its position on that trace. Entries are ordered by
  the state's discovery order, then in FR-120's finding order.
- **Sample.** A state visited by several sampled traces, or twice by one,
  gives one entry per visit. Entries are ordered by trace index, then
  position, then FR-120's finding order.
- A finding SHALL NOT change the item's `category`, cause or coverage, and
  SHALL NOT add a `record`, `certificate`, `counterexample` or `axes`; the
  run continues past a violating state (FR-120: an invariant finding keeps
  the state and its successors). Equal requests give equal `findings`, so a
  sampled violation is reproduced by its seed.
- **Refusals.** A subject that does not admit refuses the whole request
  (FR-624); `seed` with `enumerate` refuses `invalid-request` naming it.

## Shared runtime

A simulation SHALL consume the same enabled choices and effects in canonical order. Seeded selection must preserve duplicate occurrences and cannot substitute a different enabled choice on execution failure. See [FR-1097-AC-9](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-634-AC-1 | Enumerating the Counter subject gives `success`, `coverage.states` 4, `coverage.transitions` 3 and `coverage.choices` 0, exactly one trace, from `value = 0` to `value = 3`, and an empty frontier. | Test (TC-1594) |
| FR-634-AC-2 | `max_states` 2 gives `incomplete` `LimitReached{max_states}` with a non-empty frontier. | Test (TC-1594) |
| FR-634-AC-3 | Two `sample` runs with seed 5 and `samples` 3 give equal documents. | Test (TC-1594) |
| FR-634-AC-4 | Enumerating the staying Counter (FR-627's `setTo` self-loop at `value = 0`) gives `success`, `coverage.states` 4, `coverage.transitions` 4 and `coverage.choices` 1, and exactly one trace, `value` 0, 1, 2, 3, since the self-loop's edge reaches a state already discovered. | Test (TC-2293) |
| FR-634-AC-5 | A `sample` run with seed 5 and `samples` 3 over the staying Counter reports three traces with trace indices 0, 1 and 2 in that order, each starting at `value = 0`, the item's `seed` 5, `coverage.states` equal to the number of distinct states on the three reported traces, and `coverage.transitions` equal to the number of distinct (pre-state, transition, post-state) steps on them. | Test (TC-2293) |
| FR-634-AC-6 | Over the Counter subject with `invariant AtMostTwo using v on M::Counter at current { self.value <= 2 }`, enumeration gives `success`, exactly one trace, `value` 0 to 3, and `findings` exactly one entry, `kind` `invariant-violated`, `invariant` naming `AtMostTwo`, `self` counter `a`, `trace` 0 and `position` 3, with no `record` and no `counterexample`; a `sample` run with seed 5 and `samples` 2 gives `success` and two entries, at trace 0 and at trace 1, each at position 3, and a second run of the same request gives an equal document. | Test (TC-2976) |
| FR-634-AC-7 | Over the Counter subject with `invariant AtMostThree using v on M::Counter at current { self.value <= 3 }`, enumeration and a `sample` run with seed 5 each give `findings` `[]` and the same `category`, `traces` and `coverage` as the subject with no invariant; under `max_states` 2 over `AtMostTwo` the item is `incomplete` `LimitReached{max_states}` and `findings` holds no entry, since no reported trace reaches `value = 3`. | Test (TC-2976) |
| FR-634-AC-8 | A `sample` run over the Counter subject with `expansion.max_candidates` 1 is `incomplete` (exit 22) with cause `{"kind": "limit-reached", "limit": "max_candidates", "setting": "expansion.max_candidates", "value": 1}`, `coverage.states` 1 and `coverage.transitions` 0. | Test |
| FR-634-AC-9 | A `sample` run over the Counter subject with `expansion.max_candidates` 1 and an `enumerate` run over the same subject with `expansion.max_candidates` 1 each return `incomplete` with typed `LimitReached{max_candidates, 1, expansion.max_candidates}`; route-local frontier, coverage and stop position are not required to match. | Test |
| FR-634-AC-10 | Over a subject that demands a value exceeding `value.integer_bits` 1, both `sample` and `enumerate` return the typed value-size refusal naming `value.integer_bits` and bound 1. Route-local stop positions and diagnostics need not match. | Test |
| FR-634-AC-11 | Enabling sampled expansion reuse preserves trace order, successor ordinals, findings, coverage and semantic results for repeated-key, distinct-payload, undefined, cancellation and horizon-choice cases. Route-local resource outcomes may differ from uncached execution. Cancellation during a reused expansion returns the typed cancellation outcome. | Test |
| FR-634-AC-12 | A sampled request's cache is limited to 64 MiB by default, retains only complete stable expansions keyed by subject, canonical key, anchor and expansion-relevant payload, and never serves independent replay; oversized or refused admissions fall back to native expansion, and a full cache declines later admissions without eviction. | Analysis |

## Dependencies

- FR-120 owns the simulator; FSpec FR-181 the exploration contract.
- FR-951 settles a declared invariant as a claim; this item only reports
  what its runs meet.

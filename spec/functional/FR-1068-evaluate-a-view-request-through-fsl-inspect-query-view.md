---
id: FR-1068
title: "Evaluate a view-request/1 against a checked package through fsl_inspect::query_view"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-297
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-298
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-304
    type: depends_on
---
# FR-1068: Evaluate a view-request/1 against a checked package through fsl_inspect::query_view

## Description

This is FSL's half of FSpec FR-304. The `fsl-inspect` crate SHALL publish
`fsl_inspect::query::query_view`, which builds one typed view of a supplied
typed subject under a finite `bound`, renders it in the requested form and
profile, and returns a `view-result/1` value. The query is a library
operation; no `fsl` verb serves it (FR-297, "No CLI form for the views").

## Inputs

- A `QuerySubject`: a package, a node of a package, an outcome, a
  counterexample, a trace or a state graph, each carrying the producing
  operation's typed value as FR-297 requires. The view kind is the subject's
  variant, so an incompatible subject and view kind cannot be constructed.
- `ViewQueryOptions`: the selector (only the default traversal, filter and
  projection are admitted), a non-zero `bound` and the renderer form and
  profile.
- The `RenderSources`, `InspectLimits`, `RenderLimits` and `&Cancel` of
  FR-275.
- A `view-request/1` document is read by `ViewDocument::from_bytes` and bound
  to a checked package and its `Emission` by `ViewDocument::bind`. A document
  supplies a package or node subject only.

## Outputs

`Result<Staged<ViewResult>, StageFailure<QueryCause>>`. `ViewResult` holds
`complete`, the rendered bytes, `regions` keyed by `NodeKey`, and `omitted`,
the identities of the entries the bound left out.

## Behavior

- `bound` is a query parameter and `inspect.max_view_entries` and
  `render.output_bytes` are resource limits. Reaching the bound returns
  `complete: false` and the omitted frontier. Reaching a limit returns
  `StageFailure::Limit` and no view or bytes. The two stay distinct.
- `query_view` SHALL apply `bound` while the view is built: an entry past the
  bound is recorded as a frontier identity and is not materialized. The bound
  counts each kind's collection entries as FR-297 lists them, and an outcome
  view counts one per locus. Frontier entries are charged against
  `inspect.max_view_entries`.
- A document with an unknown view kind, an unknown subject or a bound that is
  not a positive integer refuses `invalid_view_request` with cause
  `unknown-view-kind`, `unknown-view-subject` or `invalid-bound`. A non-null
  traversal, filter or projection refuses `invalid-request` at its member.
- A well-formed document naming an outcome, counterexample, trace or
  state-graph view refuses `inspection_refused` with cause
  `incompatible-selection`, naming the view.
- A `dot` form for a view other than a trace refuses with the unsupported-form
  cause of FR-298. A refusal returns no rendered bytes.
- Two equal queries over equal inputs give equal `view-result/1` bytes.
- The subject root of a node query is the checked `NodeKey`'s canonical text
  as the package view exposes it in `exports[].key`.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1068-AC-1 | A complete query of a package, an outcome, a counterexample, a lasso trace and a retained state graph with a `bound` not below the entry total gives `complete: true` and no omitted entry; two equal queries give equal bytes. | Test |
| FR-1068-AC-2 | With `bound` one below the total, the view is `complete: false` and `omitted` names exactly the one left-out position, assignment, state or entry; a `bound` of 0 refuses `invalid-bound`. | Test |
| FR-1068-AC-3 | `max_view_entries` below the work the bound needs gives `StageFailure::Limit` and no view, not `complete: false`. | Test |
| FR-1068-AC-4 | A `view-request/1` naming `trace` refuses `inspection_refused`/`incompatible-selection` naming the view, with no rendered bytes; an unknown view kind, an unknown subject and a bound of 0 refuse with their `invalid_view_request` causes. | Test |
| FR-1068-AC-5 | Every `regions` key and `omitted` entry of a package or node query is a `NodeKey` or occurrence of the queried package; a `StateGraph(None)` subject refuses `unavailable-retained-content` and returns no view. | Test |

## Dependencies

- [FR-297](FR-297-inspect-packages-outcomes-and-traces-as-typed-views.md): the typed views and their limits.
- [FR-298](FR-298-render-outcomes-and-views-from-typed-values.md): rendering.
- FSpec FR-304: the query and its refusals.

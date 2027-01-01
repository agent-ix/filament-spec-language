---
id: FR-1074
org: agent-ix
title: "Guide model-based test coverage over prepared transitions"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-752, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-120, type: depends_on }
---
# FR-1074: Guide model-based test coverage over prepared transitions

## Description

The ordinary released finite state model-based test product SHALL use guided
coverage through its existing request and result route by default. An omitted
`guided` member or an empty `guided` object selects derived limits; a complete
`guided` object supplies all limits. Value and function model-based requests
retain their existing route when `guided` is omitted. An explicit `guided`
member on a request without a finite state subject is refused. The guided
tester SHALL use the request's existing seeded sampler and a request-local
prepared transition catalog. It SHALL not require another draw source, a
serialized catalog, or independent checking in the ordinary request.
Before candidate draws or effects, the route SHALL refuse a finite state
subject outside the supported explicit scalar snapshot profile with the typed
`unsupported-subject` request cause.
The source route qualifies only with its source package and no external
reference budget. The checked-package route qualifies only with its validated
original package owner and retained original reference budget; it SHALL use
that same prepared `ModelSystem` for guided selection and ordinary settlement.

## Behavior

The guided route uses the existing profile, FR-752 case index, invocation
coordinates, root-selection rule, transition arguments, and seeded draw
semantics. The request's candidate and step bounds remain in force. A compact
request-local catalog stores enabled transitions in canonical outgoing order,
with exact predecessor and successor identity, operation and arguments, origin
changes, required effects, and semantic read dependencies. Its lifetime is
limited to the prepared request and its source/context; it is not serialized
or reused across a different request or semantic context.

The tester uses the catalog to construct candidate walks and score each window
against the committed coverage snapshot by newly covered consecutive
transition pairs, then concrete transitions, then earliest ordinal. The
selected walk's actions execute directly through the ordinary native tester,
which remains responsible for required effects, findings, failures,
cancellation, and result writing. Only actions executed by the selected walk
contribute observed coverage. Independent validation or evidence production is
available only through an explicit checked request or qualification; it is not
compulsory work for each candidate in the ordinary guided campaign. The
existing CPU shrinker handles a selected failure under the current
admissibility and causality conditions as a separate acceptance gate outside
the timed campaign.

When the guided caller uses the shared runtime, the tester SHALL cache enabled facts from C3 only
under the owner and complete demanded context defined in FR-1097. The cache
preserves distinct occurrences even at equal endpoints. C2 retains the
admitted rows used by the walks. The selected occurrence supplies the actual
row, effects and findings. Selection does not require a second dispatch or
replay of a successful prepared choice. Independent checking remains
available on request.

The tester SHALL update observed edge and consecutive-pair coverage as the
selected walk commits steps, using the original transition identity, source,
target and occurrence. Unselected scoring walks and shrink trials do not add
observations. Each new walk starts at its selected admitted root with no
preceding edge. A checked reset action is itself an edge and can participate
in a pair on either side within that walk. Returning to a previously stored
row preserves the current walk's own preceding occurrence. A cancelled or
refused action supplies no completed edge. A selected fault retains the
applied prefix and the failure locus. Each shrink trial starts from its own
root and keeps the existing admissibility, causality and 1-minimality rules
for the same failure.

For a finite coverage suite, the tester derives its bounded denominator from
the enabled transition relation under the selected setup and closure bound. A
transition is a concrete enabled action with its typed identity and concrete
endpoints. A consecutive pair is feasible when the two transitions are
adjacent on one admitted walk. Candidate walks have their own sampling bound.
Sampling or bounded closure does not establish global unreachability; an
unfinished closure remains undetermined outside its explicitly closed bound.

The public JSON member is `model_based_test.guided`. An empty object selects
derived defaults; a nonempty object is closed and has exactly `window_cases`,
`walk_horizon`, and `coverage`. For a finite state model-based request with an
omitted member or an empty guided object, the route uses `window_cases = 8`,
`walk_horizon = min(max_trace_length, max_steps)`, and uses that same effective
trace bound for `coverage.horizon` and `coverage.max_path_steps`. Its other
defaults are `position_limit = model_based_test.position_limit`,
`max_contexts = model_based_test.exploration.max_states`,
`max_transition_visits = model_based_test.exploration.max_transitions`,
`max_suite_paths = model_based_test.max_cases`,
`max_suite_steps = model_based_test.max_steps`, and
`max_report_bytes = model_based_test.emit.output_bytes`. A finite state
request without `max_trace_length` refuses with the existing typed request
refusal; it does not infer an unbounded horizon. The explicit `guided` member
overrides these derived values as a whole. The enclosing
`model_based_test.seed` and existing sampler profile govern all draws, and
`model_based_test.max_cases` bounds candidate positions. `coverage` is a
closed object with exactly `horizon`, `max_path_steps`, `position_limit`,
`max_contexts`, `max_transition_visits`, `max_suite_paths`, `max_suite_steps`,
and `max_report_bytes`; each member is a nonnegative JSON integer within its
corresponding Rust bound. `window_cases` and `walk_horizon` are positive JSON
integers. Unknown members are refused.

The ordinary model-based result SHALL contain a `guided` object when the
request selects `guided` and the request type supports the guided route. The
closed object has exactly `status`, `cause`,
`selected_ordinals`, and `coverage`. `status` is one of `bounded`,
`incomplete`, or `stopped`. `cause` is `null` for `bounded`; otherwise it is
one of `closure-context-limit`, `closure-transition-limit`,
`report-byte-limit`, `suite-path-limit`, `suite-step-limit`, `walk-bound`,
`cancelled`, or `native-expansion-failure`. `selected_ordinals` is an array of
canonical unsigned 64-bit decimal strings, with no leading zero except `0`.
`coverage` is a closed object with exactly `horizon`, `feasible_edges`,
`observed_edges`, `feasible_pairs`, and `observed_pairs`; `horizon` is a
nonnegative JSON integer and each count is a canonical unsigned 64-bit decimal
string. `bounded` means the declared closure and suite finished within their
explicit finite bounds; it makes no global unreachability claim. `incomplete`
means a configured search or report bound left the bounded result unfinished.
`stopped` means cancellation or a native expansion failure ended the run. The
guided result is written by the existing ordinary result writer. The result
does not carry a draw-source protocol, catalog identity receipt, or
execution-accounting receipt.

When ordinary simulation, Possible/state-graph witness search and guided
selection share a prepared transition relation, the product SHALL route all
three consumers through the same internal prepared transition fact type. Each fact SHALL
retain exact predecessor and successor identity, transition identity and
argument order, outgoing choice order, origin changes, required effects, and
semantic read dependencies. The catalog is request-local and invalidated when
its source or semantic context changes. It SHALL not retain charge prefixes,
first-denial locations, mandatory poll records, physical page receipts, or a
serialized cross-request identity protocol. Search bounds and cancellation
remain effective through the consumer's ordinary limits.

When the user does not select an explicit checked mode, the ordinary guided
tester SHALL omit independent checking, evidence generation, and candidate
validation/replay from its timed campaign.

## Cutover qualification

Run the public guided command on the established mutex/reset fixture and its
planted-fault variant across the same 30 campaign seeds. Report the shared
route, seeds, reachable-edge denominator, steps to 95 percent edge coverage,
fault discovery and shrink time. Preserve misses and incomplete cases in the
results. Compare cold wall time with the 138 ms campaign target and record
peak RSS. Run the live GraphWalker and Quint controls on the same host.
Report shrinking separately from the timed campaign. Retain the ordinary
seeded simulation and statistical distribution controls in FR-1097.

## Dependencies

- [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md)
- [FR-752](./FR-752-generate-model-based-tests-and-shrink-counterexamples.md)
- FSpec FR-190 owns test generation and native shrinking semantics.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1074-AC-1 | Repeating a guided run for the same admitted model, profile, root, and seed produces the same candidate order and selected ordinals. | Test |
| FR-1074-AC-2 | On a closed finite model, the guided suite returns the window ranking computed from the exact bounded reachable edge and consecutive-pair sets, ordered by new pairs, new edges, then earliest ordinal. | Test |
| FR-1074-AC-3 | The selected walk's resulting trace and outcome match ordinary native execution, including required effects and its first finding or failure. | Test |
| FR-1074-AC-4 | A selected failing case shrinks with the existing CPU shrinker and satisfies its existing admissibility and causality conditions; shrinking is measured outside the timed campaign. | Test |
| FR-1074-AC-5 | A closure or selected walk stopped by its declared semantic search bound reports the actual bounded or incomplete disposition and makes no global unreachability claim. | Test |
| FR-1074-AC-6 | `fsl run` writes a valid guided result through the ordinary result writer when a finite state model-based request omits `guided`, supplies an empty `guided` object, or supplies complete guided limits, on source and checked-package routes; the checked-package route retains its original validated package owner and reference budget after source removal. An unknown or ill-typed member is refused, and a request with no finite state subject or a subject outside the supported explicit scalar snapshot profile is refused with `unsupported-subject` before candidate draws or effects. | Test: `guided_model_test_writes_its_result_through_the_ordinary_run_route`, `finite_model_test_uses_guided_defaults_through_the_ordinary_run_route`, `finite_model_test_defaults_to_guided_through_the_ordinary_run_route`, `matching_model_test_retains_the_source_record_without_source`, `failing_model_test_reproduces_the_shrunk_trace_and_evidence`, `explicit_guided_defaults_without_a_state_subject_are_refused`, `guided_model_test_refuses_optional_state_fields_before_candidate_execution` |
| FR-1074-AC-7 | Ordinary simulation, Possible/state-graph witness search and guided selection use the same prepared transition facts for a shared request-local relation. | Test: `finite_model_test_uses_guided_defaults_through_the_ordinary_run_route`; Possible/state-graph shared-consumer coverage remains pending its integration. |
| FR-1074-AC-8 | A prepared transition fact is not reused when its request source or semantic context changes. | Test: `guided_catalog_is_rebuilt_when_program_source_changes` |
| FR-1074-AC-9 | With a reset returning to a stored root, consecutive pairs belong to individual selected paths, including pairs across an actual reset action. Repeated paths add no distinct coverage. Separate paths, unselected candidates and shrink trials add no pair. | Test |
| FR-1074-AC-10 | The public 30-seed cutover qualification records coverage, fault discovery, shrinking, route and resource results for the frozen fixture and controls. | Demonstration |

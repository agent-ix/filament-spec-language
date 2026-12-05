---
id: FR-636
title: "Request protocol analysis items and replay supplied finite protocol traces through analyze"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-620
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-461
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-205
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-209
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-211
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-212
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-217
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-570
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-571
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-572
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-573
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-574
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-132
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-575
    type: depends_on
---
# FR-636: Request protocol analysis items and replay supplied finite protocol traces through analyze

## Description

A `native-analyze/1` item naming a protocol clause SHALL run on the protocol
analysis engine, deciding over the protocol system (FR-205): deadlock
freedom against declared terminal states (FR-211), liveness and bounded
lassos under scheduler fairness (FR-212), replicated roles and runtime role
instances (FR-209), identities, causal edges and delivery, per-instance
obligations, compensation and retry or commit identities, channel capacity
and overflow, and parallel joins. Local projection (FR-570) and
realizability (FR-571) are items of their own kinds. Results are keyed and
settled as FR-572 and FR-573 state and carry the separating witness record
on a decisive counterexample (FR-574).

### Decision: supplied finite protocol traces are accepted

A `finite-replay` item SHALL replay a finite protocol trace the caller
supplies, not only one this engine produced. Checking a recorded run of a
deployed system against its protocol is the use the feature exists for, and
the trace is replayed by the same re-execution that replays the engine's own
counterexamples (FR-217), so accepting it adds no second semantics. The
supplied trace uses the protocol counterexample's trace spelling (FSpec
FR-433), so one reader serves both. A recording of a deployed system that is
not in that spelling, or that holds steps the protocol does not enable, is
assessed in replay mode (FR-895), which reports each deviation as a violated
obligation rather than declining the input.

### Decision: the profile and the bounds are item members with no default

A `local-projection` or `realizability` item SHALL carry its profile and its
bounds as the members `temporal.profile`, `temporal.max_depth` and, for
`realizability`, `temporal.max_history`, beside each other in the item's
`temporal` group, where every other temporal item already carries its
horizon. They are members of the result's key (FR-572, ADR-036 PA-14), and a
key member has no default: two callers who wrote nothing would otherwise get
results keyed by a value neither chose, and a horizon picked by FSL would
make an `inconclusive` result read as the caller's own bound. FSL therefore
derives none of them from another bound or limit, and an item that needs one
and lacks it settles `invalid-request` naming the missing member rather than
running. A `local-projection` item has no `max_history` key member (FR-572),
so it carries no `temporal.max_history`; a member that bounds no work would
be accepted while changing nothing.

## Inputs

### Request items

- `claim`: the protocol clause's name. `kind`: `global-conformance` (FR-896:
  over every behaviour, or over a `recording` in replay mode), `local-projection`, `realizability`,
  `composition` or `monitorability`, or `finite-replay`; FR-620's
  `absent-kind` rule applies, since a protocol clause admits several kinds.
- `temporal.item_kind` `deadlock-freedom` with the protocol as `claim` requests the
  protocol deadlock item (FR-211).
- `assessed_root`: required for `local-projection` and `realizability`
  (FSpec FR-331); `options.role` names the role a `local-projection` item
  projects onto.
- `temporal.profile`: required for `local-projection` and `realizability`;
  a JSON string, one of FR-575's profile words `bounded` or `bounded-static`.
- `temporal.max_depth`: required for `local-projection` and `realizability`;
  the horizon in events along a path or play (FR-570, FR-571), a JSON
  integer from 1 to 2^53 - 1.
- `temporal.max_history`: required for `realizability` and refused on
  `local-projection`; the length of a role's local history (FR-571), a JSON
  integer from 1 to 2^53 - 1.
- `options.role_knowledge` and `options.environment`: required for
  `realizability`. Each value is a JSON **string** containing exactly one
  JSON value, either `null` or an array of distinct strings. JSON whitespace
  around that encoded value is admitted. Thus `"null"` states an unstated
  premise and `"[]"` declares an empty set. An outer JSON `null` or array is
  not a string option. These are kind-specific options in
  [FSpec FR-331](ix://agent-ix/filament-specification/FR-331)'s string map,
  as `options.role` selects a projection role; neither introduces an item
  member. V1 admits no nonempty premise set ([FR-571](./FR-571-decide-whether-local-strategies-realize-a-global-protocol.md)).
- `temporal.limits`: FR-625's limits plus `max_live_instances`,
  `max_messages` (FR-225: the live messages per RA location after garbage
  collection, and each channel's occupancy, counted per channel),
  `max_walk_steps`, and recording compensation limits
  `max_compensation_definitions`, `max_compensation_registrations`,
  `max_compensation_order_nodes`, `max_compensation_order_edges`,
  `max_compensation_attempts` and `max_compensation_identity_bytes`.
- `trace`: for `finite-replay`, the `{authority, identity}` of a provisioned
  document holding the trace in FSpec FR-433's spelling.
- `recording`: for `global-conformance` in replay mode, the `{authority, identity}`
  of a provisioned FSpec FR-737 recording document (FR-895).
- `population`: optional, only beside `recording`: the activated role
  instances of each replicated role per protocol instance, which enumerate
  the fan-out members whose closure the recording must show (FR-990
  "Fan-out members over a recording").

## Outputs

- `record`: FR-573's labels; a protocol deadlock counterexample ends in a
  non-terminal protocol state with no enabled step; a liveness refutation is
  a bounded lasso fair for the scheduler fairness FR-212 derives.
- `counterexample`: FSpec FR-433's protocol counterexample with FR-574's
  separating witness record, replayed by FR-217.
- For `finite-replay`: `proved` when the trace replays step by step and the
  clause holds on it; `refuted` with the trace as counterexample when it
  replays and the clause fails on it.

## Behavior

- **Budgets.** A run that reaches a limit settles `incomplete` naming it
  (FR-572 keys the result). A recording-mode compensation assessment uses the
  six `max_compensation_*` limits above, each a positive count with these
  defaults and scopes: definitions inspected for one established effect
  (10,000); registrations held by one registry (10,000); nodes in one
  authored causal order (40,000); edges in one authored causal order
  (100,000); attempt facts of one registration (10,000); bytes in any one
  offered protocol identity (65,536). An omitted member uses its default,
  which is the owner maximum. A supplied value above its default refuses the
  item `invalid-request` with `invalid_runtime_input`/`invalid-value` at
  `/temporal/limits/<member>` before assessment; no value is clamped. These
  settings only lower the limit, and the reported `setting` is
  `conformance.<member>`; the generic CLI `--limit` option does not accept
  these names. Crossing a limit during assessment settles `incomplete` with
  FR-331 `limit-reached{limit, value, setting}` and retains no registration
  from the refused observation.
- **Realizability premise presence.** When both premise options have valid
  encodings, the native adapter SHALL preserve each option's presence:
  decoded `null` becomes the present optional-valued member `Some(None)`;
  decoded `[]` becomes `Some(Some(empty set))`. In the result key these are
  respectively `None` and `Some(empty set)` under
  [FR-572](./FR-572-key-protocol-analysis-results-structurally.md).
  For an otherwise supported item, an unstated premise settles
  `inconclusive` with the typed `premise-not-stated` cause identifying
  `role_knowledge` or `environment`, as FR-571 and FR-573 require; it is neither a missing
  member nor an empty set. If both are unstated, `role_knowledge` is named
  first. Declared-empty premises permit analysis under FR-571; they do not
  by themselves guarantee a verdict.
- **Realizability premise refusals.** When a required option is omitted,
  the item SHALL settle `invalid-request` with
  `invalid_runtime_input`/`missing-member`. When a string option contains
  malformed JSON, trailing non-whitespace, a value other than `null` or an
  array of strings, or a repeated string, the item SHALL
  settle `invalid-request` with `invalid_runtime_input`/`invalid-value`.
  The refusal names `options.role_knowledge` or `options.environment` and
  the request locus `/items/N/options/role_knowledge` or
  `/items/N/options/environment`, with `N` the zero-based item
  index. When both options are invalid, `role_knowledge` is checked first.
  These refusals run no analysis for that item, retain other items'
  settlements and exit 20. A non-string outer option value instead refuses
  the whole request with FR-620's `invalid-request`, exit 20, naming the
  same locus before any item runs. A premise option supplied on a
  `local-projection` item settles `invalid-request` with
  `invalid_runtime_input`/`unknown-member` naming that option and locus.
  A well-formed nonempty string set instead retains FR-571's semantic
  refusal and FR-573's settlement: `declined` with cause `invalid-input`,
  diagnostic `invalid_runtime_input`/`invalid-value`, naming the option and
  its locus, no analysis result and exit 20. No string fact acquires new semantics.
- **Refusal observations.** The item-level `invalid-request` settlements
  above use FR-621's disposition record: category `refusal`,
  `record.diagnostic.code` `invalid_runtime_input`,
  `record.diagnostic.cause` the stated cause, and
  `record.diagnostic.detail.member` the dotted option name. They carry no
  `record.result` or `record.cause`. The request locus is relative to the
  `request` object: the item index and dotted member identify the pointer
  given above; no new record pointer member is introduced. A semantic
  nonempty-set refusal instead carries `record.result` `declined` and
  `record.cause.kind` `invalid-input`, with code `invalid_runtime_input`
  and the diagnostic cause `invalid-value`. Whole-request refusals use
  FR-624's empty `items` document and document diagnostic code
  `invalid-request`, identifying the affected request member. The
  native FR-621 `record.cause` remains the bare
  `{"kind":"premise-not-stated"}`. The separate FR-573 and FSpec FR-331
  protocol-analysis wire cause, at `analysis.settlement.cause` in
  `native-run-result/2`, remains the bare `{"type":"premise-not-stated"}`.
  The typed cause identifies the unstated member, and its structural key
  preserves that member's `None` value. Neither cause encoding adds a member payload.
- **Composition premise ownership.** A realizability item SHALL carry
  neither a `premises` member nor an `assumptions` member. FSpec FR-331
  reserves those members for composition arrays, so either member on a
  realizability item refuses the whole request `invalid-request`, exit 20,
  naming `/items/N/premises` or `/items/N/assumptions`
  before any item runs. Composition premise arrays and their assumption
  bindings retain FSpec FR-331's form and meaning.
- **Cancellation** is FR-625's.
- **Profile and bounds.** A `local-projection` or `realizability` item
  SHALL be analysed only when every member it requires above is present and
  in range. An absent `temporal.profile`, `temporal.max_depth` or (for
  `realizability`) `temporal.max_history` settles the item `invalid-request`
  with `invalid_runtime_input`/`missing-member` naming the member, as FR-572
  refuses a key with an absent member. A profile word other than `bounded`
  or `bounded-static` (FR-575), or a bound outside 1 to 2^53 - 1, settles the
  item `invalid-request` with `invalid_runtime_input`/`invalid-value` naming
  the member. A `local-projection` item carrying `temporal.max_history`
  settles `invalid-request` with `invalid_runtime_input`/`unknown-member`
  naming it. Each refusal runs no analysis for that item, the request's other
  items still run, and the request exits 20. A member of the wrong JSON type
  refuses the whole request as FR-620 states.
- **Supplied trace refusals.** A trace step that is stale or not enabled in
  the replayed protocol state settles `declined` `invalid-input`, diagnostic
  `invalid_runtime_input`/`invalid-value` naming the step's position; a
  clause with a fairness constraint settles `unsupported`
  `missing-fairness-premise` (FR-132, FR-627); a `trace` naming no
  provisioned document refuses the request `invalid-request` naming it.
- **Agreement.** A protocol deadlock found by `global-conformance` and the
  projection of the same protocol agree: a protocol whose every local
  projection is deadlock-free and realizable has no global deadlock.

## Acceptance Criteria

The order fixture: roles `Buyer` and `Seller`, channel `Order` from `Buyer`
to `Seller`, and a run `send Placed via Order`, `receive Got via Order of Placed`,
then a choice by `Seller` between `Ship` and `Cancel`.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-636-AC-1 | The order fixture's protocol deadlock item settles `proved`; the fixture with the `receive` removed settles `refuted` with a counterexample ending in the sent, never-received message, carrying the separating witness record, and replays. | Test (TC-1596) |
| FR-636-AC-2 | `local-projection` onto `Seller` (`temporal.profile` `bounded-static`, `temporal.max_depth` 16) and `realizability` (the same with `temporal.max_history` 16) of the order fixture settle `proved`, and the deadlock verdict of AC-1 agrees with the projection's for both fixtures. | Test (TC-1596) |
| FR-636-AC-3 | A `finite-replay` item over a supplied trace of `Placed` then `Got` then `Ship` settles `proved`; a supplied trace beginning with `Got` settles `declined` `invalid-input` naming step 0. | Test (TC-1596) |
| FR-636-AC-4 | A protocol run with a parallel join whose branches each send on `Order` with capacity 1 settles the overflow as FR-572 keys it, and `max_messages` 1 settles `incomplete` naming it. | Test (TC-1596) |
| FR-636-AC-5 | Over the order fixture, a `realizability` item with `temporal.profile` `bounded-static`, `temporal.max_depth` 16 and `temporal.max_history` 16, and a `local-projection` item onto `Seller` with the same profile and `max_depth` and no `max_history`, each settle `proved`; the same items with profile `bounded` settle `proved`; the request exits 0. | Test (TC-2988) |
| FR-636-AC-6 | Over the order fixture, a `realizability` item lacking `temporal.max_history`, one lacking `temporal.profile`, one lacking `temporal.max_depth`, and a `local-projection` item lacking `temporal.profile` each settle `invalid-request` with `invalid_runtime_input`/`missing-member` naming that member, with no verdict and no derived default; a complete `realizability` item in the same request still settles `proved`, and the request exits 20. | Test (TC-2988) |
| FR-636-AC-7 | Over the order fixture, a `realizability` item with `temporal.profile` `static`, one with `temporal.max_history` 0 and one with `temporal.max_depth` 0 each settle `invalid-request` with `invalid_runtime_input`/`invalid-value` naming that member, and a `local-projection` item carrying `temporal.max_history` 16 settles `invalid-request` with `invalid_runtime_input`/`unknown-member` naming it; the request exits 20. | Test (TC-2988) |
| FR-636-AC-8 | The admitted request below preserves the two `"[]"` options as present empty sets and settles item 0 `proved`. Items 1 and 2 preserve their `"null"` options as present unstated premises, settle `inconclusive` with typed `premise-not-stated` causes identifying `role_knowledge` and `environment` respectively, and carry keys unequal to item 0's key. Their native FR-621 `record.cause` values are bare `{"kind":"premise-not-stated"}`; their FR-573 protocol-analysis wire causes are bare `{"type":"premise-not-stated"}`. The request exits 22. | Test |
| FR-636-AC-9 | The adverse request below settles its invalid items `invalid-request`, runs no analysis for those items and exits 20. An omitted option names `missing-member`; malformed encoded JSON, encoded booleans, numbers, objects, strings, arrays with non-string elements, duplicate strings and trailing non-whitespace name `invalid-value`. A well-formed nonempty string set instead settles `declined`/`invalid-input` with `invalid_runtime_input`/`invalid-value` and no result, as FR-571 and FR-573 require. Each diagnostic names the affected option and its item locus; replacing one option leaves the other option's presence unchanged. A valid item still runs. | Test |
| FR-636-AC-10 | Supplying an outer JSON null, array, boolean, number or object for either premise option refuses the whole request `invalid-request`, exit 20, at that option's locus before any item runs. Supplying either option on a local-projection item settles that item `invalid-request`/`unknown-member`. | Test |
| FR-636-AC-11 | The admitted request's items use only FSpec FR-331's existing members and string-valued `options`. A realizability item with an item-level `premises` object, array or null, or any `assumptions` member, refuses the whole request at that member before any item runs. An otherwise valid composition item retains its array-valued `premises` and `assumptions` and round-trips without conversion to either realizability option. | Test |
| FR-636-AC-12 | Each recording compensation limit admits its default and exact effective ceiling, refuses a value above its default as `invalid-request`/`invalid-value` at `/temporal/limits/<member>`, and settles `incomplete` with `limit-reached{limit,value,setting}` when one candidate exceeds the effective ceiling; the refused observation adds no compensation entry. Each reported setting is `conformance.<member>`. | Test |

### FR-636-AC-8

These are normative input examples and expected observations, not captured
execution output. Save the following unit as `flow.native` at the repository
root. The domain package and snapshot references below select existing files;
the snapshot holds Counter `counter` at value 0. Both protocol roles bind to
that domain package. The assessed root uses a structural node key and effective
type identity, not a display name or a caller-selected protocol definition key.

```fsl
language "ix:native" edition "1-draft";
profile P = "filament.protocol.finite-global/v1";
model M = "test/counter";
record Ack { ok: Boolean; }
protocol Flow using P over (view: M::Counter) on origin {
  role Buyer on M::Counter;
  role Seller on M::Counter;
  channel Order from Buyer to Seller carries Ack
    ordering unordered delivery exactly-once-premise capacity 4 overflow reject;
  run sequence Main {
    send Placed via Order as (placed: Ack) { true };
    receive Got via Order of Placed as (got: Ack) { true };
  }
  finish Done as (done: Boolean) { true };
}
```

Save this complete request beside `flow.native`. The outer strings `"null"`
and `"[]"` are decoded only as the two premise options specify above.
Item 0's closed, finite send/receive protocol is realizable under empty
premises. Items 1 and 2 have no verdict because one premise is unstated.

```json
{
  "format": "native-analyze/1",
  "request": {
    "program": {"source": {"file": "flow.native", "authority": "example", "identity": "flow", "document": "Flow", "formal_revision": 1}},
    "models": [{"format": "semantic-ir/2.0.0", "source": {"file": "fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json", "authority": "example", "identity": "counter-model", "document": "Counter", "formal_revision": 1}}],
    "documents": [{"file": "examples/protocol-recommendation/start.json"}],
    "subject": {
      "initial_states": [{"authority": "example", "identity": "recommendation-start"}],
      "universes": [{"authority": "example", "identity": "recommendation-start"}],
      "protocol": {"protocol": "Flow", "over": {"reference": {"population": "ix://test/counter/counters", "key": "counter"}}, "roles": {"Buyer": {"type": "model-binding", "selection": "test/counter"}, "Seller": {"type": "model-binding", "selection": "test/counter"}}}
    },
    "items": [
      {
        "claim": "Flow", "kind": "realizability",
        "assessed_root": {"observation": {"authority": "example", "identity": "recommendation-start"}, "subject": {"tag": "object", "universe": "{\"package\":\"test/counter\",\"path\":[\"Counter\"],\"ordinal\":0}", "type": "[{\"package\":\"test/counter\",\"node\":\"ix://test/counter/Counter\"}]", "object_identity": "counter"}},
        "options": {"role_knowledge": "[]", "environment": "[]"},
        "temporal": {"profile": "bounded", "max_depth": 16, "max_history": 16}
      },
      {
        "claim": "Flow", "kind": "realizability",
        "assessed_root": {"observation": {"authority": "example", "identity": "recommendation-start"}, "subject": {"tag": "object", "universe": "{\"package\":\"test/counter\",\"path\":[\"Counter\"],\"ordinal\":0}", "type": "[{\"package\":\"test/counter\",\"node\":\"ix://test/counter/Counter\"}]", "object_identity": "counter"}},
        "options": {"role_knowledge": "null", "environment": "[]"},
        "temporal": {"profile": "bounded", "max_depth": 16, "max_history": 16}
      },
      {
        "claim": "Flow", "kind": "realizability",
        "assessed_root": {"observation": {"authority": "example", "identity": "recommendation-start"}, "subject": {"tag": "object", "universe": "{\"package\":\"test/counter\",\"path\":[\"Counter\"],\"ordinal\":0}", "type": "[{\"package\":\"test/counter\",\"node\":\"ix://test/counter/Counter\"}]", "object_identity": "counter"}},
        "options": {"role_knowledge": "[]", "environment": "null"},
        "temporal": {"profile": "bounded", "max_depth": 16, "max_history": 16}
      }
    ]
  }
}
```

### FR-636-AC-9

This complete adverse request uses the same `flow.native` and existing domain
and snapshot files. Item 0 omits `role_knowledge`: it settles
`invalid-request`, `invalid_runtime_input`/`missing-member`, at
`/items/0/options/role_knowledge`. Item 1 supplies malformed encoded
JSON: it settles `invalid-request`, `invalid_runtime_input`/`invalid-value`,
at `/items/1/options/environment`. Item 2 still settles `proved`.
The request exits 20. These expected observations derive from premise
presence and encoding independently of the analyzer's output.

```json
{
  "format": "native-analyze/1",
  "request": {
    "program": {"source": {"file": "flow.native", "authority": "example", "identity": "flow", "document": "Flow", "formal_revision": 1}},
    "models": [{"format": "semantic-ir/2.0.0", "source": {"file": "fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json", "authority": "example", "identity": "counter-model", "document": "Counter", "formal_revision": 1}}],
    "documents": [{"file": "examples/protocol-recommendation/start.json"}],
    "subject": {
      "initial_states": [{"authority": "example", "identity": "recommendation-start"}],
      "universes": [{"authority": "example", "identity": "recommendation-start"}],
      "protocol": {"protocol": "Flow", "over": {"reference": {"population": "ix://test/counter/counters", "key": "counter"}}, "roles": {"Buyer": {"type": "model-binding", "selection": "test/counter"}, "Seller": {"type": "model-binding", "selection": "test/counter"}}}
    },
    "items": [
      {
        "claim": "Flow", "kind": "realizability",
        "assessed_root": {"observation": {"authority": "example", "identity": "recommendation-start"}, "subject": {"tag": "object", "universe": "{\"package\":\"test/counter\",\"path\":[\"Counter\"],\"ordinal\":0}", "type": "[{\"package\":\"test/counter\",\"node\":\"ix://test/counter/Counter\"}]", "object_identity": "counter"}},
        "options": {"environment": "[]"},
        "temporal": {"profile": "bounded", "max_depth": 16, "max_history": 16}
      },
      {
        "claim": "Flow", "kind": "realizability",
        "assessed_root": {"observation": {"authority": "example", "identity": "recommendation-start"}, "subject": {"tag": "object", "universe": "{\"package\":\"test/counter\",\"path\":[\"Counter\"],\"ordinal\":0}", "type": "[{\"package\":\"test/counter\",\"node\":\"ix://test/counter/Counter\"}]", "object_identity": "counter"}},
        "options": {"role_knowledge": "[]", "environment": "["},
        "temporal": {"profile": "bounded", "max_depth": 16, "max_history": 16}
      },
      {
        "claim": "Flow", "kind": "realizability",
        "assessed_root": {"observation": {"authority": "example", "identity": "recommendation-start"}, "subject": {"tag": "object", "universe": "{\"package\":\"test/counter\",\"path\":[\"Counter\"],\"ordinal\":0}", "type": "[{\"package\":\"test/counter\",\"node\":\"ix://test/counter/Counter\"}]", "object_identity": "counter"}},
        "options": {"role_knowledge": "[]", "environment": "[]"},
        "temporal": {"profile": "bounded", "max_depth": 16, "max_history": 16}
      }
    ]
  }
}
```

## Dependencies

- FR-205 to FR-217 and FR-570 to FR-574 own the protocol system, its
  analysis, replay and result keys.
- [FSpec FR-331](ix://agent-ix/filament-specification/FR-331) owns the
  shared string-valued options and composition premise arrays.

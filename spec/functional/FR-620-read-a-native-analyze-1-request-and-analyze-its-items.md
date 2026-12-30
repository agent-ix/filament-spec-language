---
id: FR-620
title: "Read a native-analyze/1 request document and analyze its items"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-281
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-287
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-368
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-507
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-621
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-623
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-624
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-1047
    type: references
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-520
    type: depends_on
---
# FR-620: Read a native-analyze/1 request document and analyze its items

## Description

When a caller hands FSL's request-file owner a request document whose
`format` is `native-analyze/1`, FSL SHALL read the document, compile or admit
its program, resolve each requested analysis item against the checked
package, and run the items through `analyze` (FR-281). The document is the
file encoding of `analyze`, as `native-run/1` is the file encoding of
`execute` (FR-100).

### Decision: a separate analyze envelope whose items are FR-331 request items

The analyze request is its own document, `native-analyze/1`, inside FR-026's
shared envelope `{"format": ..., "request": {...}}`. It is not the clause-run
request of FR-312. A clause-run request binds one clause to observations a
caller supplies and evaluates that one trace; an analyze request decides
claims over every behaviour of a subject, carries many items, and gives each
item its own engine, fairness, reduction and budget settings. Folding both
into one envelope would give every clause-run request members it can never
use, and every analyze request a single-trace shape it does not have.

The items of the document reuse the request-item members of FSpec FR-331
(`kind`, `temporal` with its `item_kind`, `probabilistic`, `hybrid`, `check`,
`options`, `reductions`, `correspondence`, `premises`, `assessed_root`,
`backend`), with FR-331's spellings and closure rules. So `analyze`, `prove`
and an external provider share one item vocabulary, and the standard owns
it once (FSpec FR-520). The document differs from an FR-331 request in what
a person writes: a claim is named by its declared name, not by a node key;
the extent, the candidates and the request index are computed by FSL, never
written by the caller.

## Inputs

A `native-analyze/1` request document. FSpec FR-520 "Document members"
defines its request members and its analysis-item members, their
multiplicities and spellings: the program or package selection, `models`,
`libraries`, `refinement_internals`, `documents`, `memory`, `subject`,
`items`, `diagnostics`, `limits`, `deadline_ms` (0 to 2^53 - 1 milliseconds;
absent means FR-255's finite default deadline) and `integer_division`, the program's
integer-division law name, also admitted on each `libraries` entry
([FR-767](FR-767-supply-the-integer-division-law-from-a-command-option-or-request-member.md)) and `require_certified`, a boolean selecting FR-281's `CertificationPolicy` ([FR-1052](FR-1052-settle-a-proof-that-is-not-certified-inconclusive-when-the-request-requires-certified-proofs.md)); and per item `claim`, `kind` (an FSpec
FR-290 kind or `simulation`, FR-634), `backend`, `required`, the FSpec FR-331
members with `temporal.item_kind`, `trace` and `simulation`. This requirement
states how FSL reads them.

The request-wide evidence option in ADR-029 applies before item dispatch.
Omission selects ordinary execution. An explicit opt-in enables evidence
construction and independent checking where the selected route supports them.
An assurance profile and `require_certified` govern acceptance of the
resulting proof and grant no permission to construct or check evidence.

The `diagnostics.load_buffering` member reuses the exact grant and closed-member
rules of FSpec FR-331, as carried by FSpec FR-520. FSpec FR-520-AC-11 through
FR-520-AC-13 own its native request admission, request-wide scope and independence
from verdict settlement; FR-226 owns the load-buffering producer and completion
behavior. No native-request default or parallel grant encoding is introduced.

## Outputs

The `analyze` outcome of FR-621: one `filament-outcome/1` document with one
item per resolved analysis item, or a whole-request refusal (FR-624).

## Behavior

### Reading

- The reader SHALL apply FR-026's shared envelope rules unchanged: source
  labels, relative-path resolution, the selected-file ceiling and the
  `request_bytes` and `dependent_bytes` limits. Each supplied document counts
  toward `dependent_bytes`.
- The content of an item's `probabilistic` member is admitted by
  [FR-741](FR-741-request-and-report-probability-items-through-analyze.md),
  not by this closure rule. For exact checking, that rule admits a supplied
  `probabilistic.certificate` only when `options.exact_probability_check` is
  selected; the output receipt is `certificate_check` and is separate from
  the optional emitted `certificate` document.
- For an exact probabilistic item, FR-741 admits the independent
  `options.exact_probability_route`, `options.exact_probability_evidence`
  and `options.exact_probability_check` selectors. Each is optional; route
  defaults to `product/v1`, while omitted evidence and check selectors mean
  no evidence write and no independent check, respectively.
- The request object and every item SHALL be closed. An unknown member, a
  duplicate provisioned document identity, a `program` and `package` both
  absent, or a member of the wrong JSON type refuses the whole request at the
  request stage with `invalid-request`, exit 20, naming the member.
- An item that carries `request_index`, `extent` or `candidates`, or a
  `claim` written as a node key object, refuses the whole request the same
  way. FSL computes those members, so a caller can never forge an item's
  request identity.
- An item that carries `temporal.fairness` refuses the whole request the same
  way. The fairness set of a temporal item is the resolved fairness of its
  checked clause; the source is its one authority.
- The analyze reader reads only `native-analyze/1`, and the run and compile
  readers do not read it. A format a reader does not read, and missing
  request members, are refused as
  [FR-1047](FR-1047-name-every-request-defect-and-return-a-request-example.md)
  states.

### Subject, compilation and default items

- The program compiles through S1 to S4 with the request's models,
  libraries and refinement internals, exactly as FR-027 compiles it; a
  selected package is admitted by FR-027's reader with no fallback. A compile
  refusal refuses the whole request at its stage (FR-624).
- When the request has no `subject`, the default subject's initial states are
  every provisioned snapshot whose anchor kind is `initialization`, in
  ascending `{authority, identity}` order, its universes are the complete
  populations those snapshots declare, and its proof bounds are empty.
- A request's `subject.universes` is a list of `{authority, identity}`
  references, each naming one provisioned snapshot document. The subject's
  universe for a population is the set of object keys that population holds
  in the referenced snapshots, unioned in reference order. A reference that
  names no provisioned snapshot refuses the request `invalid-request`
  naming the entry; a population a referenced snapshot marks incomplete
  refuses `incomplete_population` naming it, because a universe is a
  complete population by definition (FSpec FR-331).
- When the request has no `items` member, the items are one item per checked
  claim of the program in source order across all declaration families (the
  program's units in request order, and in each unit its declarations by the
  start byte of their span), so a reader maps each default item to the source
  line it came from, one per kind its declaration
  family admits in FSpec FR-290's vocabulary order, each with the published
  default of every setting, followed by the derived items FR-368 derives for
  each model subject, in FR-368's position order. An empty `items` array is a
  request with no items, and its outcome is FR-621's empty `analyze`
  document.
- `invocation`, when present, is the caller-selected four-label FR-012
  `DocumentRef` for a function-target replay that this request may emit. The
  reader SHALL preserve it unchanged through the run and use it for both the
  replay request's product invocation and, for a `Witness` or `Input` source,
  the source-selected invocation (FSpec FR-323-AC-50, FR-207-AC-13). It SHALL
  not derive the reference from a package, source, request id, snapshot or
  transcript. When the selected items, including defaults, can emit a
  function-target replay, omission of `invocation` SHALL refuse the whole
  request at `/invocation` before any item runs. A supplied `null`, non-object,
  missing label, unknown label, or empty label SHALL likewise refuse at
  `/invocation`.
  Requests whose selected items cannot emit a function-target replay may
  omit the member. A valid member on such a request is retained as request
  input but does not add invocation members to non-function replay requests.

### Resolving items

- Each item's `claim` SHALL resolve, by name lookup in the checked package,
  to the occurrence key `ClaimItem::new` (FR-281) takes. A name that resolves
  to no checked declaration settles that item `invalid-request` with
  `invalid_capability`/`unknown-claim`, naming the name; the request's other
  items still run.
- A kind that does not apply to the claim's declaration family settles the
  item by FR-507's `inapplicable-kind`. An absent kind on a family that
  admits several kinds settles the item `invalid-request` with FSpec FR-290's
  `absent-kind`.
- The item's `request_index` is its zero-based position in `items`, and the
  derived items FR-368 adds follow the caller's items. Its `extent` is the
  checked package's classification of the claim (FSpec FR-331 "Items").
- The driver computes each item's candidates from its registry (FR-075,
  FR-635), settles each item with negotiation, and calls `analyze` with the
  negotiated items, exactly as FR-281 "Negotiated items" states. FSL's reader
  computes no candidate and performs no negotiation.

### Budgets, deadline and cancellation

- Each item's own limits are the FSpec FR-331 members of its form
  (`temporal.limits` and `temporal.max_depth`, `probabilistic.limits`,
  `hybrid.limits`, `check.limits.max_cases`). An absent limit takes the
  published default of the descriptor of the engine the item runs on (FSpec
  FR-461). No item inherits a limit from another item or from the request.
- The request-level `limits` set only what the whole run shares: the
  accounting limits of every evaluation and the observation and normalization
  limits the subject is admitted under (FR-281 `AnalyzeLimits`). The wire
  names of `limits.observation` and `limits.normalization` are the FR-255
  setting names of those limits without their stage prefix: `normalization`
  takes `declaration_records`, `derivation_facts`, `effective_declarations`,
  `dispatch_candidates`, `work_units`, `ancestor_steps` and `family_steps`
  (the `model.*` rows), and `observation` takes the `observation.*` rows'
  names, each a JSON integer from 0 to 2^53 - 1 with the setting's published
  default when omitted. An unknown member refuses `invalid-request` naming it.
- `hashed_bytes` is not a normalization limit and a `limits.normalization`
  member of that name SHALL refuse the whole request at the request stage
  with `invalid-request`, exit 20, naming `/limits/normalization/hashed_bytes`,
  as any unknown member does. No stage of FSL or of the standard hashes model
  data: a model declaration's identity is compared componentwise and never
  hashed (FSpec FR-150), and `ModelNormalizationLimitsV1` has exactly the
  seven counters above. A limit that bounds no work would be accepted and
  range-checked while changing nothing, so a caller who set it would believe
  a cost was bounded that does not exist; refusing it names the mistake.
- `deadline_ms` arms `AnalyzeLimits::deadline`; when omitted, the boundary
  supplies FR-255's finite default deadline (`TBD(measurement)`). A value of
  zero means the deadline is already reached, not that the deadline is
  disabled. Cancellation is not a document member: the driver's cancel
  handle (FR-287) is the `&Cancel` the run takes. A cancellation or deadline
  observed before the request is decoded stops the whole outcome as
  incomplete, with empty `items`, a run diagnostic naming its direct cause and
  exit 22. Once the request is decoded its items are open: a cancellation or
  deadline observed from then on, including before the first item runs,
  settles each open item `incomplete` with that cause, keeps every record
  already settled, and produces no proved, refuted or measured verdict for an
  open item, as FR-281 states. External replay and independent checking always
  retain a finite deadline; only an explicitly trusted local run may select
  `DeadlineSupply::Unbounded`.

### Engines

- `Engines::fsl()` SHALL hold every layer-A engine `fsl-analyze` builds, each
  under its own `BackendId`, including EN-7's closed-form schedulability
  engine under `en-7` (FR-246, FR-247) and EN-6's zone search, so that a
  schedulability item routed through the registry reaches EN-7.

### Library surface

- `fsl_command::command::prepare_analyze(path: &Path, limits: RunLimits)`
  SHALL return `Result<PreparedAnalyze, Box<RunError>>`, reusing FR-026's
  intake and FR-100's bounded request decoder. It performs no compiler,
  evaluator, engine or provider call. `PreparedAnalyze::into_input()`
  returns the owned source, package selection, domain packages, libraries,
  refinement internals, document provision, memory selections, default
  subject, item selections, `AnalyzeLimits` and deadline.
- `fsl_analyze::analyze::document::resolve_items` SHALL take the checked
  package, the default subject and the item selections, and return per item
  either a `ClaimItem` or the per-item disposition this requirement gives.
- `ClaimItem::request_item_wire` SHALL write the item's canonical FSpec
  FR-331 request item, with `request_index`, the `claim` occurrence key, the
  `extent`, the `candidates` and every limit made explicit. FR-621 echoes it
  in the outcome.

## Admitted execution boundary

The command library SHALL expose a scoped admitted analyze execution boundary after intake, package and item admission and provider selection, before engine execution. The existing command entry SHALL compose that boundary with its original settlement path. The boundary SHALL retain the invocation's original owners and spent budgets, expose the actual admitted registry and selected descriptors, and permit a caller to return a context-validated typed result without executing engines. Caller operational errors SHALL remain outside the FSL result contract.

## Shared runtime

When the request omits `evidence`, admission SHALL select `EvidenceMode::Off`. The only accepted explicit setting is `"evidence": "checked"`, which selects `EvidenceMode::Checked` and pairs evidence emission with independent checking where supported. Reject duplicate keys, explicit `"off"`, other values and unknown members, including `verification`, `independent_check` and `write_evidence`. Preserve explicit search limits through engine dispatch. See [FR-127-AC-22](./FR-127-settle-a-model-check-verdict-as-a-terminal-record.md).

## Acceptance Criteria

The Counter fixture: domain package `test/counter` (population `counters` of
`Counter`, field `value: Int[0, 3]`, operation `inc` with
`pre CanInc { self.value < 3 }` and `post Inc { self.value - pre(self.value) = 1 }`),
the unit selecting it as `M`, the clause
`temporal Bounded using t0 over (c: M::Counter) clock "model-steps" on origin { always holds(c.value <= 3) }`,
and one initialization snapshot `start` holding counter `a` at 0.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-620-AC-1 | A `native-analyze/1` document over the Counter fixture with the one item `{"claim": "Bounded"}` is read; its outcome has one item whose `request` member is the FSpec FR-331 request item with `request_index` 0, the clause's occurrence key, kind `temporal-satisfaction`, `item_kind` `formula`, a `bounded` or `unbounded` extent as the package classifies it, and every `temporal.limits` member at EN-1's published default. | Test (TC-1580) |
| FR-620-AC-2 | Rewriting that `request` member as a document item (removing `request_index`, `extent` and `candidates`, and writing the claim by its name) and reading it again gives an equal `request` member: the item round-trips. | Test (TC-1580) |
| FR-620-AC-3 | An item carrying `request_index`, `extent`, `candidates`, `temporal.fairness` or an unknown member, and a request carrying an unknown member, and a request whose `deadline_ms` is 9007199254740992 (2^53), each refuse the whole request at the request stage with `invalid-request`, exit 20, naming the member, and run no item. | Test (TC-1580) |
| FR-620-AC-4 | A document with the items `{"claim": "Bounded"}` and `{"claim": "Missing"}` settles the second item `invalid-request` with `invalid_capability`/`unknown-claim` naming `Missing`, settles the first `proved`, and exits 20. | Test (TC-1580) |
| FR-620-AC-5 | The Counter document without `items` gives one item per checked claim in declaration order followed by the subject's derived deadlock-freedom item. | Test (TC-1580) |
| FR-620-AC-6 | `deadline_ms` 0 stops every open item incomplete with the direct deadline cause and exits 22; no stopped item has a proved, refuted or measured verdict, and records already settled remain unchanged. Omitting `deadline_ms` uses FR-255's finite default deadline (`TBD(measurement)`) inherited at intake. External replay and independent checking always retain a finite deadline and cannot disable it. Only an explicitly trusted local run may select `DeadlineSupply::Unbounded` to disable its default deadline. | Test (TC-1580) |
| FR-620-AC-7 | Two items over `Bounded`, the second with `temporal.limits.max_states` 1, settle `proved` and `incomplete` `LimitReached{max_states}` respectively: the second item's limit does not reach the first. | Test (TC-1580) |
| FR-620-AC-8 | `Engines::fsl()`'s registrations include `en-7` advertising `schedulability`. | Test (TC-1580) |
| FR-620-AC-9 | A `native-analyze/1` document handed to the run reader, and a `native-run/1` document handed to the analyze reader, each refuse at the request stage with `invalid-request`, exit 20. | Test (TC-1580) |
| FR-620-AC-10 | A Counter request with no `items` whose unit declares `BelowThree` before `Bounded` gives default items in that order, then the derived deadlock-freedom item; a `subject.universes` entry naming a snapshot the request does not provision refuses `invalid-request`, exit 20, naming the entry; `limits.normalization` `{"work_units": 5000000}` is admitted and `{"bogus": 1}` refuses `invalid-request` naming `bogus`. | Test (TC-2185) |
| FR-620-AC-11 | A Counter request whose `limits.normalization` is `{"hashed_bytes": 1}` refuses the whole request at the request stage with `invalid-request`, exit 20, naming `hashed_bytes`, before any item runs; `{"hashed_bytes": 1, "work_units": 5000000}` refuses the same way; `{"work_units": 5000000}` is admitted. | Test (TC-2215) |
| FR-620-AC-12 | A `native-analyze/1` request carrying TC-3242's 1,000-nested-`not` source and its `Bounded` item, with `request_bytes` equal to the encoded request length, is admitted and settles that item `proved`. Appending one whitespace byte while keeping the same bound returns FR-624-AC-6's document-level `incomplete` outcome, empty `items`, `last_stage` `null`, `resource_exhausted` and exit 22; the item does not run. | Test (TC-3242) |
| FR-620-AC-13 | A `native-analyze/1` request carrying TC-3242's 10,000-term sum and `Bounded` item is admitted at its exact `request_bytes` length and settles the item `proved`; one extra request byte returns FR-624-AC-6's document-level `incomplete`/`resource_exhausted` outcome and exit 22. A reached analysis-engine limit is instead the affected item's `incomplete`/`LimitReached` result (FR-277-AC-1). | Test (TC-3242) |
| FR-620-AC-14 | A `native-analyze/1` request carrying TC-3242's 1,000 enum declarations and `Bounded` item is admitted at its exact `request_bytes` length and settles the item `proved`; one extra request byte returns the FR-624-AC-6 document-level `incomplete` outcome. Any engine limit after request admission is item-level `incomplete`/`LimitReached`, not a request refusal. | Test (TC-3242) |
| FR-620-AC-15 | For TC-3242's inheritance fixture, a `native-analyze/1` request carrying `Bounded` is admitted at exact `request_bytes` length and settles `Bounded` `proved`; one additional request byte returns FR-624-AC-6's document-level `incomplete` outcome. For the operation-redefinition fixture, exact `request_bytes` passes request intake, then the whole request returns `incomplete` with a typed `input-bytes-exceeded` diagnostic naming `i2.read_storage_bytes`, bound 1073741824 and actual first refused request bytes 1490974990. The two route outcomes remain distinct; a reached analysis-engine limit is item-level `incomplete`/`LimitReached`. | Test (TC-3242) |
| FR-620-AC-16 | A `native-analyze/1` request carrying TC-3242's ordered 100,000-value sequence and `Bounded` item asserting `size(values)=100000` is admitted at its exact `request_bytes` length and settles the item `proved`; one extra request byte returns FR-624-AC-6's `incomplete` document. Every value form of the snapshot counts one against `observation.values` (FR-106-AC-27): the fixture's scalar field (1), its sequence form (1) and its 100,000 elements make 100,002, so it admits at `observation.values=100002`; a bound of 100001 returns the typed `stage_limit_exceeded` result naming `observation.values`, the bound 100001 and the count reached, 100002. | Test (TC-3242) |
| FR-620-AC-17 | For a request whose default or selected items include a protocol-derived function-target replay (a channel, parallel or terminal protocol claim; a Counter, whose defaults replay through model and state-clause targets under FSL FR-071-AC-34, has none), a nonempty four-label `invocation` is required and is copied unchanged to both the top-level replay invocation and the `Witness`/`Input` source invocation. Omitting it, supplying `null`, a non-object, a missing label, an unknown label, or an empty label refuses the whole request at `/invocation` before any item runs. A request whose items need no function-target replay, such as the Counter defaults or only the non-function `Bounded` item, is admitted without `invocation` and its replay contains no invocation member. | Test (TC-1580) |
| FR-620-AC-18 | Source and checked-package analyze commands pass through the public admitted boundary and execute the existing settlement once when requested, preserving sources, mixed-provider item order, empty requests and exit semantics. | Test |
| FR-620-AC-22 | For a `native-analyze/1` request whose default or selected items can emit a function-target replay on either the program or package route, a nonempty two-label `source_observation` (`authority`, `identity`) is required alongside AC-17's `invocation`. It is retained unchanged through the request and copied to the replay request's `observation` member; it is independently supplied by the caller and is never inferred from `invocation`, the package, object environment or function target. Absence, `null`, a non-object, missing or unknown labels, or an empty label refuses the whole request at `/source_observation` before any item runs. Requests whose selected items cannot emit a function-target replay may omit it, and it adds no replay member to non-function requests. If the selected identity has no provisioned source metadata, the function replay refuses with FR-071-AC-33's `SourceUnavailable` disposition before recompilation or evaluation. | Test |
| FR-620-AC-19 | Before execution the boundary exposes selected admitted provider descriptors and canonical operation meaning bound to actual package/dependency content and logical identities; copying physical intake paths alone preserves that meaning, while content, logical identity, selection or effective option changes alter it. No second registry admission occurs. | Test |
| FR-620-AC-20 | A validated typed hit finishes through the same source owner without engine execution; a miss executes once. Identity admission refusals occur before the boundary. Caller faults remain typed outside the operation result. | Test |
| FR-620-AC-21 | Cancellation or deadline observed before admission, at boundary entry or before finishing a hit, with the request decoded, settles each open item `incomplete` with that cause and exit 22; intake, native preparation and output limits do not reset at the boundary. | Test |
| FR-620-AC-23 | For an exact item, `probabilistic.certificate` is admitted only when `options.exact_probability_check` is selected and is required in that case; it is counted against `request_bytes` and passed as the supplied checker input. Without that selector it is rejected at the item with `invalid-request` and no engine call. Check-only produces no emitted certificate document; write-only accepts no check receipt. | Test |
| FR-620-AC-25 | Paired requests on the same source and checked package select identical items in canonical order. With the evidence option omitted, the items decide without constructing, independently checking or writing proof evidence. With the evidence option explicitly enabled, the same fixture exercises evidence construction, checking and writing. An invalid option refuses before item dispatch. A certification policy alone grants no evidence work. | Test |

## Dependencies

- FR-281 owns the `analyze` operation, negotiation, settlement and the engine
  refusal table this reader feeds.
- FSpec FR-331 owns the request-item members; FSpec FR-520 owns the document
  wire shared with other tools.
- FR-026 and FR-027 own the shared envelope, source selections and the
  compile path.

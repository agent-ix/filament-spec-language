---
id: FR-621
title: "Write the analyze result as one filament-outcome/1 document per request"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-620
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-281
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-282
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-622
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-650
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-651
    type: references
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-361
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-352
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-520
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-310
    type: references
---
# FR-621: Write the analyze result as one filament-outcome/1 document per request

## Description

The result of a `native-analyze/1` or `native-analyze-closure/1` request SHALL be FR-286's
`filament-outcome/1` document with `operation` `analyze`: the document
`AnalyzeOutcome::document` already produces in process, extended with the
item members below. There is no separate analyze result format.

### Decision: reuse the outcome document and the standard's wire kinds

One outcome document per request keeps the library and the CLI byte-equal
(FR-286, FSpec FR-300-AC-3) and lets a consumer read `analyze`, `prove` and
`monitor` outcomes with one reader. The per-item terminal record, its
causes, its proof basis and its certification are FSpec FR-331's; every
category label and every temporal disposition kind an analyze item carries
is one FSpec FR-352 registers, so an analyze item never has a wire kind of
its own.

## Inputs

The `AnalyzeOutcome` of FR-281 for the items FR-620 resolved, with each
item's admitted request item and its declared claim name.

## Outputs

One `filament-outcome/1` document and its FR-285 exit code.

## Behavior

### Document members

The document carries FR-286's members (`format`, `operation`, `last_stage`,
`category`, `items`, `diagnostics`, `artifacts`, `result` `null`) and one
analyze member:

- `aggregate`: FR-281's aggregate over the required items,
  `{"status": "complete" | "incomplete", "gaps": [{"request_index", "reason", "result"?}]}`.
  `reason` is one of FR-281's `AggregateGap` spellings for an index the
  aggregate cannot account for (`duplicate-index`, `missing-index`,
  `unexpected-index`), or `not-proved` for a required item that settled
  other than `proved` or `measured`; a `not-proved` gap also carries
  `result`, the item's record `result` label (or `invalid-request` for a
  disposition record), so a reader sees why the aggregate is incomplete
  without opening the item. It is `complete` exactly when
  every required item settled `proved` or `measured`.
- `registry`: the backends the request negotiated against (FR-635).

A whole-request refusal, which settles no item, is still an `analyze`
document: it carries an empty `aggregate` (`status` `incomplete`, `gaps` `[]`: the
request settled nothing, so no item settled `proved` or `measured`) and an
empty `registry` (`[]`), so it validates against FR-286's published schema.
Its exit code 20 still comes from category `refusal`.

A `simulation` item carries FR-634's members in place of `record`,
`certificate`, `counterexample`, `replay` and `axes`.

### Last stage

An `analyze` document's `last_stage` is FR-286's greatest stage the request
entered, so a reader sees how far the request got without reading its items.
The program is compiled and linked through `S4` before any item is
admitted, and each item adds the stage that settled it:

| Outcome | `last_stage` |
| --- | --- |
| A request document refused before any source is read (malformed `native-analyze/1`, an unreadable file) | `null` |
| A source or compile refusal of the program | the refusing stage, `S1` to `S4` (`S3` for a checker refusal, FR-624-AC-2) |
| A request-level refusal after linking: a snapshot or binding that does not fit the linked package (FR-624-AC-3) | `S4` |
| The strict reader's refusal of the compiled package's read-back on the source route (FR-940 "A refused read of the compiled package") | `S4` |
| A document whose items are all settled by a disposition before any engine ran (an unknown claim, an unregistered backend) | `S4` |
| An item settled by a negotiated backend, or by its negotiation's `unsupported` disposition | `S6b` |
| An item settled by an FSL in-process engine (EN-1 to EN-7, the zone search, the native composition backend `fsl-composition`): `proved`, `measured`, `incomplete` at a budget, `inconclusive` (an unknown verdict or a rejected certificate) | `S6c` |
| An item whose counterexample is built as a typed witness and not replayed | `S7` |
| An item that actually enters counterexample replay/readmission, including one whose native accounting limit stops it without a `replay` member | `S8` |
| A cancelled request, and an internal failure (an engine or evaluator fault), category internal-failure | `null` (FR-286) |
| An item whose package, or a dependency it is analyzed over, has no available graph for an id it must hold | The greatest stage it entered, at least `S4`; it reports the emit limit or unavailable graph's typed cause and does not prevent another item from settling |

A document with several items takes the greatest of `S4` and its items'
stages. Every settled document therefore names a stage, `S4` or later, and
`null` appears only for request intake, cancellation and faults, as for
every other operation.

Replay entry is native execution provenance, independent of whether replay
finishes and retains evidence. A task readmission accounting stop therefore
contributes S8 while its indexed item is incomplete and carries no replay or
counterexample member. Aggregation uses actual entered stages across all
items; it does not infer entry from the result label or diagnostic text.
Stops before replay keep their earlier stage, and cancellation/fault rules
above still apply.

### Item members

Each item, in request order, carries:

| Member | Meaning |
| --- | --- |
| `request_index` | The item's zero-based position (FR-620). |
| `claim_name` | The declared name the document used, or for a default item the claim's declared name; a derived item's anchor name. |
| `request` | The admitted FSpec FR-331 request item that `ClaimItem::request_item_wire` writes, every default made explicit, so the item can be re-requested exactly. A `simulation` item carries its admitted `simulation` settings instead (FR-634). |
| `category` | The item's ADR-013 O-16 category (FR-285). |
| `record` | The FSpec FR-331 terminal record, in its wire spelling: the verdict in its `result` member (`proved`, `refuted`, `tested`, `measured`, `inconclusive`, `unsupported`, `declined`, `incomplete`, `failed`); an `invalid-request` disposition record carries no `result` (FSpec FR-331), its cause or proof basis, its `certification` for a proved record, `settled_by`, and `backend` when `settled_by` is `result` and, for a disposition, only when an engine that ran decided it ("The record's `backend` member"). A disposition record carries its FR-272 `diagnostic` and no `cause`, as FR-286 states. A source-use producer stop also carries `producer_stop: "source-use"`, a typed discriminator that identifies this envelope independently of diagnostic prose. |
| `instance` | A state-graph claim's selected `over` binding when its record is refuted or is the first non-proved record: the first refuted instance, otherwise the first instance whose record is not proved. It uses FSpec FR-393's `{type: "instance", parameter, key}` shape and is present even when the selected record has no evidence. It is absent for proved records, claims without an `over` parameter and items with no admitted instance. |
| `diagnostics` | An optional non-empty array of this item's FSL diagnostics, distinct from the terminal record and the document-level `diagnostics`. For an unusable provider counterexample it contains exactly one `{code, cause, reason}` object as FR-290 defines; the member is absent when the item has no such diagnostic. |
| `identity` | For a `measured` record whose claim one domain package owns: the obligation's FSpec FR-412 `CertificateIdentity` `{node_id, model, ordinal}`, written as a certificate identity is ("Node ids in an item"), so reruns of one obligation under another seed or method are matched by it (FR-191). Absent for every other record. |
| `certificate` | For a `proved` record whose engine returned a certificate: `{"identity", "checker", "accepted"}`. `identity` is FSpec FR-412's `CertificateIdentity` `{node_id, model, ordinal}` for every certificate kind, EN-1's closure and component certificates included: `node_id` the checked claim's node (a derived item's anchor node) as its structural id, never a document-held one ("Node ids in an item"), `model` the subject model's identity text and `ordinal` the obligation's FSpec FR-418-AC-9 ordinal, so one structural identity names the obligation whatever engine proved it. `checker` is the qualified-core checker that ran (FR-282) and `accepted` whether it accepted. A hybrid item's certificate (FSpec FR-652) is carried for every record whose provider entry carried one: a `proved` record, an `inconclusive` record of `insufficient-horizon` or of a trace, a `refuted` record and an `incomplete` record whose replay or witness check the work limit stopped. It also carries `form`, the FSpec FR-652 certificate exactly as the provider returned it, so a reader can re-check it. A certificate FR-751 checked carries `checker` and `accepted`; when it is rejected the member also carries `rule`, the spelling FSpec FR-652 "Rule names" gives the first failing rule (`box-shape`, `a` to `d`, `initial`, `picard`, `successor`, `jump`, `coverage`, `claim`, `witness-start`, `witness-picard`, `witness-unique`, `witness-guard`, `witness-violation` or `work-limit`), and `at`, the RFC 6901 pointer into the certificate, rooted at `/certificate`, at which it failed. A hybrid certificate the settlement does not rest on (FR-750 "Dispatch": a proof settled `insufficient-horizon`, or the witness of a trace exact replay decides, whose replay is refused or whose replay the work limit stops) is recorded unchecked: it carries `identity` and `form` and no `checker`, `accepted`, `rule` or `at`. Absent when the engine returns none. |
| `counterexample` | The FSpec FR-331 counterexample entry, present exactly for a `refuted` record. |
| `discharge` | Present exactly on an `assume-guarantee` composition item the native composition backend settles from its premise records, whatever its label (`proved`, `refuted` by a real counterexample, `inconclusive`, `unsupported` or `incomplete`), and absent on its cycle, scope and interface-mismatch answers (FR-1044 "Native assume-guarantee settlement"): the FSpec FR-489 premise discharge record in the FSpec FR-492 `discharge` shape. The FSpec FR-331 terminal record has no member for it, so it is carried beside `record`, never inside it. Absent on every other item. |
| `conditional_on` | Present exactly on a native composition item whose `discharge` lists at least one environment record: one `{name, digest}` per such record, in the `discharge.environment` order, `digest` the content digest of the record's canonical RFC 8785 bytes. It states beside the verdict that the verdict holds only under those environment records (FR-1044). |
| `replay` | Present with `counterexample`: `{"target", "reproduced"}`. `target` is the FSpec FR-323 replay target member object exactly as a replay request carries it: `{"state_clause": Q}` for a state clause, a temporal clause or a state-graph claim (`possible`, `always possible`, `unique path`), `Q` its declared qualified name (EN-1 counterexamples included; a state-graph refutation replays through FSpec FR-393's model-graph arm, whose obligation identity binds the claim, so naming the claim is enough to select it), `{"function": ...}` or `{"frame_operation": ...}` for those targets, and FR-071's `{"protocol_refinement": {package_id, node}}` for a protocol refinement; `reproduced` is `true`. A counterexample that replay did not reproduce never reaches the document: its item is `inconclusive` with `replay-parity` or `replay-refused` (FR-281) and carries neither member. |
| `accounting` | The item's FSpec FR-331 accounting record: the limits applied, the method and seed where they apply, the limits the run reached (`reached`), and `settled_by`. With `exploration` it is the item's budget use. |
| `exploration` | For an item whose engine explores states: `{"states", "transitions", "automaton_states"}`, the states stored, transitions expanded and claim-automaton states, each an ASCII decimal count. An item cut off by its deadline or by cancellation after its engine returned carries the counts the engine had reached. Absent for a closed-form or provider item. |
| `axes` | The four outcome axes of FR-622, for an item that has an activation scope. Every `monitor` item has one, the activation of the clause it monitors, so every `monitor` item carries `axes` as FR-622 and FR-286 state; a `simulation` item carries FR-634's members instead. |
| `notes` | The item's non-fatal notes: facts about how the item was written that change neither its settlement nor its category and that a reader would otherwise lose. Present exactly when the item has at least one note, a non-empty array of closed objects `{"code", "details"}`, ascending by `code` (byte order) and then by the `details` members in the order the table below lists them, a count compared by its numeric value (`"9"` before `"10"`) and `at` in byte order. Each `code` is one of the closed list below; `details` is that code's closed object. |
| `package` | Present exactly on an item analyzed over a direct dependency of the request's package (a composition's component-guarantee premise, FR-1044): the dependency's package identity text, the identity its `dependencies.json` entry carries. Absent on an item over the request's own package. It names the graph the item's node ids index ("Node ids in an item"). |

### Node ids in an item

An item holds every node id, except a certificate identity's `node_id`, as an
FSpec FR-322 document-held id: each operand of the id's path is the index
segment `{"node": i}` naming `semantic_graph.nodes[i]` of one package graph,
and no such path holds a node id object. That covers the `certificate` and its
`document`, the `request` claim locus, the `counterexample` and the `record`
and `accounting` members, on every item including a simulation item. The
`node_id` of a certificate identity is not a document-held id: it is the
structural id FSpec FR-412 names (`CertificateNodeId`), each path segment a
string or a nested node id and never an index segment, in the item's
`certificate.identity`, in the item's `identity` member and in every identity inside them. The graph is the
request's own admitted package, or for an item with a `package` member, the
dependency that member names, whose graph is the one its `dependencies.json`
entry carries. A node id's own `package` member names the node's owner and
never selects a graph (FSpec FR-322 "Scope"). An identity's `model` is the
owning model's identity text and is never null, in the item's
`certificate.identity` and in every identity inside it. A reader resolves a
held id back to its structural key with the same graph. A document with a node
id outside a certificate identity that is not held, a certificate identity
whose `node_id` holds an index segment, an index its package does not have, a
`package` member that names no dependency of the request, or a `package` member
on an item over the request's own package is not a result of this standard.

A `composition` item writes the node ids of a component slot in the graph of that component's package (FSpec FR-322 "Scope"): every node id in the `key` of each `component-guarantee` entry of `request.premises`, its `claim` node, its subject and fairness ids and the peer clause ids of the subject's `assumptions` included, and the `interface` of an `interface-mismatch` counterexample. The component package is the `package` of the `components` entry of the composition whose `name` is the `component` of the entry's guarantee, which is the package the key's subject identity carries; a peer clause id of a key's `assumptions` is written in the graph of the package of the `components` entry whose `name` is the `component` of the peer guarantee that assumption names, never by the id's own `package` member (a node id's `package` names its owner, not a graph). The index segments of these ids name nodes of those graphs and never of the request package's graph. Every other node id of the item is held in the request package's graph. A premise item of a component writes the same ids with the same graph, so a premise key and the premise item's `request.claim` are equal as written. A reader resolves a key by the graph of its slot's component package.

Graph availability SHALL be checked per item, only for ids that need the
graph. An item with no such id SHALL retain its settlement when its package
cannot emit. An unavailable graph SHALL settle only the item that needs it
as a disposition carrying the original typed code and cause, without a
certificate, counterexample or unheld request locus. Its request index and
authored claim name SHALL be retained. Other items SHALL keep their records,
accounting, locations and identities. The document's aggregate and exit code
SHALL include the affected item's disposition. A node absent from an
available canonical graph remains an internal invariant failure.
When holding stops an item after its engine ran, `last_stage` SHALL retain
the greatest stage the item entered; replacing its unwritable result with a
disposition SHALL NOT erase that execution stage.
A cause-less emission refusal retains its existing whole-request failure
representation; the writer SHALL NOT invent a catalog cause to fit an item
disposition. This does not apply to missing temporal clock selections or
emission limits, which carry their own typed catalog causes.

When a source package's complete canonical node graph has been written but
its temporal binding rows lack a selected clock configuration, the emitter
MAY retain that graph for result identity conversion. It SHALL retain the
original full node order, after all rekeying, and identify the unavailable
declaration with its original typed refusal. An item whose ids depend on
that declaration SHALL receive that refusal; an independent item's ids
SHALL use their original full graph indices. This retained graph authorizes
only identity conversion, the identity lookups and automatic source replay below: it SHALL NOT stand in for admitted package bytes
or an `AnalysisView`, and SHALL NOT supply an engine's missing facts. A
refusal before the complete graph is available, including its byte limit,
leaves the graph unavailable.

Construction of the retained declaration-identity indexes SHALL use the same
caller-owned emission metadata work/storage ledger and original Cancel as
the consuming-use producer (FR-531). Node and occurrence inspection,
construction-time index ordering and wrapper searches, retained entries and
copied role text SHALL be admitted before their work or allocation. Spend SHALL remain cumulative with the
preceding emission work, without a replacement allowance. A resource refusal
while constructing these indexes SHALL retain its own typed setting, bound,
attempted count and original locus; an earlier missing-clock refusal SHALL
NOT replace it, and no partial identity graph SHALL be published (FR-277).

This emission metadata ledger bounds production of the completed table. Its
subsequent borrowed exact-kind/occurrence query operates only on that finite,
immutable index, allocating or copying no row or key payload. The query does
not receive, resume or replace the completed emission ledger; it retains the
exact-match result contract below and admits no additional graph, package or
evaluation facts.

The same retained emission MAY supply a typed declaration-identity table for
source analysis and its certificate identity lookups: each temporal,
state-graph or hyper claim's actual declaration kind, claim occurrence and
`over` reference, read by the existing root parsers from the final emitted
nodes under their operand rows. A lookup SHALL select the exact kind and
occurrence, refuse an unavailable declaration, and preserve the ordinary
unresolved-root result for an unknown node, role or ordinal. It SHALL derive
no node key or parameter identity from a name. This table supplies no
predicate, model, binding or evaluation view; the immutable checked source
remains the source evaluator's authority. Certificate construction and
checking SHALL continue over the same subject, letters and identities.
Byte-package requests and actual strict-reader refusals retain strict
admission. Cancellation and emission limits retain their original causes.
A cancellation that stops retained-identity construction SHALL remain a
cancellation and SHALL NOT become a missing-clock-selection cause.

For an available untimed EN-1 temporal declaration, automatic witness replay
inside source analysis MAY reconstruct its ordinary bounded witness envelope
without a byte-package request, validate its exact retained declaration
identity, and independently re-execute it through FR-128's existing checked
source replay entry. The fresh model system SHALL use the same immutable
checked source, subject inputs, proof bounds, evaluation limits and selected
stutter-closure policy. Identity, fairness, trace, formula and witness checks
SHALL remain in force. This exception supplies no package bytes or admitted
evaluation view and changes no ordinary external replay or strict-reader
refusal. Other emission failures SHALL NOT select this exception.

The same rules apply to a run call's requirement items and each planner
step. Structural requirement selections need no graph conversion;
document-held selections SHALL use the graph of the exact package that
supplied their indices. A graph with removed declarations SHALL NOT be used
as though it were the original package graph.

Source analysis and executed verification steps SHALL collect the available
clock selections without refusing an absent configured selection before item
settlement. Present configurations retain FR-640's validation, including wrong
kinds and unused members. A run carrying `call.requirements` follows the same
rule: its checked-source call may run when only an unrelated temporal clock
selection prevents package emission. A call-time admission that needs the
emitted artifact, including relationship package-digest admission, SHALL retain
the original emission refusal. No unavailable artifact SHALL be synthesized.

### Item notes

Some facts about an item are worth reporting and are not failures: an
engine found more sampled witnesses than the request keeps, or it holds a
witness it cannot write in the FSpec wire form. The FSpec FR-331 record and
counterexample carry only what their schemas name, and the document-level
FR-286 `diagnostic` describes a refusal and has closed `details` with no item
index, so neither can hold such a fact without dropping it or turning it
into a failure. `notes`
is the one carrier for such facts on an item:

| `code` | `details` | Written when |
| --- | --- | --- |
| `witnesses-beyond-limit` | `{"kept", "found"}`, each an ASCII decimal count | A statistical item's engine found `found` sampled witnesses (FR-193) and the item's FSpec FR-410 verdict keeps the first `kept` of them in trace-index order, `kept` being the request's `max_witnesses`, with `found > kept`. |
| `witness-omitted` | `{"test", "trace", "at"}`: the witness's FR-410 `test` index and trace index as ASCII decimal counts, and `at` the RFC 6901 pointer, rooted at the witness object, of the first member that has no FSpec FR-410 spelling | A sampled witness the engine kept is not written to the verdict's `witnesses`, because one of its members has no wire spelling. One note per such witness, so the verdict's `witnesses` and the item's `witness-omitted` notes together account for every kept witness. |
| `smt-cross-check-disagreement` | `{"tool", "primary", "cross_check"}`: the SMT cross-check tool, the cvc5 proof claim `proved`, and the Z3 verdict `refuted` or `inconclusive` | FR-290-AC-16's supplied certificate is rejected and the cvc5 proof claim disagrees with the Z3 verdict. The item record keeps `certificate-rejected`; the note keeps the parity failure and both solver verdicts without adding FSpec FR-331's `cross_check` member to an `inconclusive` result. |

A note SHALL change nothing else: the item's record, category, settlement,
exit code contribution (FR-285), certificate and counterexample are what
they are without it, and no FSpec obligation, result or replay identity
reads `notes`. The writer SHALL write a note exactly when its condition
holds and SHALL NOT write a note for a fact a record member already carries.
An item with no notes has no `notes` member, and every note's bytes are a
function of the item, so equal requests give byte-identical documents
(FR-620).

The settlement of an item is its record's `settled_by` together with, for a
disposition record, the negotiation disposition and diagnostic the record
carries.

### A refuted schedulability item

A `schedulable` or `response` claim refuted by EN-7 (FR-247, FR-248) carries
its miss as the item's `counterexample`: the FSpec FR-331 counterexample
entry `{request_index, backend, counterexample}` whose `counterexample` is
FSpec FR-419's `schedulability-miss` object, written from the `Miss`
evidence `check_closed_form` agreed with. The document writer SHALL write it from the record's `MissEvidence` and
pass it to `OutcomeItem::from_analyze`: a `FixedPriority` miss as the
`response` miss (`task`, `job`, `iterates`, the response time of the last
iterate and the claim's bound, with `mode` `lo` for an AMC-rtb low-mode
miss), an `Edf` demand witness as the `demand` miss, and `Utilization(U)` as
the `utilization` miss, every value an exact rational in the task set's
checked unit. The item carries no `replay` member: the closed-form check
recomputed the miss from the recompiled task set, and FSpec FR-419 gives it
no replay target. Its `last_stage` contribution is `S7`, a typed witness not
replayed. A refuted EN-7 item SHALL NOT fail the document for a missing
counterexample.

### The record's `backend` member

FSpec FR-331 keeps two artifacts per item: the result entry, which carries
`backend`, the `BackendId` of the provider that produced it (FR-288), and the
accounting record, whose `settled_by` says whether the item was settled by
that result entry (`result`) or by a negotiation disposition with no result
entry (`disposition`). The item's `record` is the two merged in FSpec FR-331's
spellings, so it SHALL carry `backend`, copied from the result entry, when
`settled_by` is `result`. When `settled_by` is `disposition` it SHALL carry
`backend` only for a disposition an engine that ran decided: an `unsupported`
or `invalid-request` record that the engine refused after negotiation chose it
(FR-281 "Engine refusals") names that engine, so "an engine ran and refused" is
told from "no engine was chosen" by the member and not by the diagnostic text.
A disposition no engine decided (an unknown claim, an unregistered backend, a
negotiation `unsupported` that no candidate met) carries no `backend`, and
writing one would claim an engine decided what negotiation refused. No other
member names the backend, so a reader finds the deciding engine of every item
an engine decided in one place, whatever its verdict.

### Items over several claim instances

A claim whose `over` parameter binds an object type has one instance per
admitted key, and a hyper claim with object parameters one per tuple of
admitted keys, as FR-125 Instancing states (FSpec FR-361, FR-395), not one per
object of a universe. The item reports one record for all of them. The writer
SHALL order the instances in FR-125's canonical instance order, not by key
bytes, and SHALL report: the first `refuted` instance, when any instance is
refuted, with its counterexample and replay, an earlier instance that is not
`proved` notwithstanding; otherwise the first instance whose record is not
`proved`; otherwise a `proved` record, which stands only when every
instance's record is `proved` and every certificate an instance carries was
checked, and whose certification and basis "The proved record over several
instances" chooses. An item with
no instance reports FR-125's `NoInstance` or `NoInitialState`, never a fault.
An engine that returns one outcome over all of a hyper or temporal item's
instances SHALL select it by this rule; a temporal clause's run cancelled
before it refutes an instance returns the cancellation, as FR-126 "Bindings
and ranking" states, which also names the stops that end its run. A claim is
false when any instance is false, so a single refutation decides the item,
and a fixed order makes the reported instance the same on every run.
The counterexample names the instance it refutes (FSpec FR-364
`over_binding`; FSpec FR-393 `instance` for state-graph evidence).

An instance is `refuted` for this rule only when replay confirms its
refutation. A refutation whose replay disagrees leaves its instance
`inconclusive`, `replay-parity` (FR-127), and SHALL NOT replace or hide a
confirmed refutation of another instance, earlier or later in the order. The
item's record SHALL NOT be `replay-parity` when any instance's refutation is
confirmed. An engine that returns one outcome over all instances replays only
the refutation it returns, so when that replay disagrees the item has no
confirmed refutation and settles `replay-parity`.

### The proved record over several instances

When every instance is `proved`, the item's `certification` SHALL follow the
rule FSpec FR-492 states for `certification` (FR-354), each instance's proof
a deciding premise: `trusted` when any instance is `trusted`, else
`uncertified` when any is, else `certified`.

The item's proof basis, with its payload, its FR-243 basis and its
`certificate` member SHALL be those of one instance, chosen by these steps in
turn, each keeping some of the instances the step before it kept:

1. the instances whose certification is the item's;
2. if any has a depth-bounded proof basis, one stating a depth or horizon
   that bounds the behaviours it covers (`bounded-complete{depth}`, or a
   `bounded-solver` horizon), only those, so a depth-bounded basis is
   preferred over an `exhaustive` one;
3. of depth-bounded ones whose bounds are all in one unit (a step depth, or
   a horizon in one time unit), those with the smallest bound; where their
   units differ, this step keeps all of them;
4. if any is reduced or constrained (proof basis `reduced`, or a run under a
   state constraint, FR-160), only those;
5. the first in instance order.

An `inductive{depth}` basis is not depth-bounded: its depth is the induction
length, and the proof covers every behaviour. There is no general ranking of
proof bases (FSpec FR-243 ranks none); these steps only choose which
instance's basis the one item record carries. Each instance's own record and
evidence SHALL keep that instance's own certification and basis.

### Temporal dispositions, values and engine roles

- An item that reports a temporal disposition (a `monitor` item's
  evaluation of a temporal clause over one supplied trace, or a
  `finite-replay` item's evaluation of a protocol clause over its replayed
  trace) SHALL carry it as
  FSpec FR-352's `disposition.temporal` with one of its seventeen kinds
  (`inactive`, `holds`, `violated`, `undefined`, `insufficient-data`, `pending`,
  `pending-window`, `pending-next-event`, `indeterminate`,
  `missing-fairness-premise`, `incomplete`, `activation-incomplete`,
  `window-limit-reached`, `progress-limit-reached`, `progress-contradicted`,
  `condition-refused`, `trace-refused`) and exactly that row's `category`,
  `truth`, `basis` and `outcome`: the three pending kinds have category
  `pending` and basis `unsettled`; `indeterminate` has basis `unavailable`;
  `activation-incomplete` and `progress-limit-reached` have category
  `incomplete` and no outcome; `progress-contradicted` has category
  `refusal` with outcome `invalid_runtime_input`/`invalid-value`; `inactive`
  has category `success`, no truth and basis `closed-scope`. Any other
  kind is refused by the writer as below. The `axes.settlement` member of
  such an item equals the disposition's `basis`. A temporal clause is never
  evaluated over a supplied trace by a `finite-replay` item: that kind
  applies to the `protocol` family only, and such an item settles
  `inapplicable-kind` (FR-507, FR-627); the FR-641 clause run and the monitor
  evaluate a temporal clause over a supplied trace and write the same
  `disposition.temporal` rows (FR-267).
- A counterexample step, prefix, loop or probabilistic path alike, SHALL
  name its state by `key` alone, FSpec's closed `State`. The key is the
  unpadded base64url spelling of the state's canonical bytes, so a reader
  reads the state and its values by decoding it.
- Every value in a counterexample state, an assignment, a witness or a
  simulation trace SHALL use FSpec FR-181's typed canonical forms, such as
  `{"type": "integer", "value": "3"}`, because the analyze document is the
  standard's envelope (FSpec FR-520). An analyze document has no value
  spelling of its own. FSL's run documents keep the run value form FR-650
  defines; the two map one to one, so a value read from either is the same
  value.
- An item settled by the bounded Kani engine settles `refuted` or
  `incomplete` when it reaches its bound, never `proved`, following the
  standard's engine assignment.
- The `items` array follows the multi-item rules FR-651 gives a run's
  `items`: entries are ordered, each gives exactly one outcome item in that
  order, and one entry's refusal settles only that entry. An analyze item
  names a claim, and the claim quantifies over every admitted key of the
  subject (FR-125 Instancing), so an analyze item has no `each` population selector.

### Categories and exit

- The document's `category` is the most severe item category, and its exit
  code FR-285's multi-item code; a document with no items is `success`, exit
  0.
- A writer SHALL refuse to emit a category label or temporal disposition kind
  that FSpec FR-352 does not register: the outcome becomes
  `internal-failure`, exit 30, with a diagnostic naming the kind.

### Text rendering

In `--format text`, the driver prints one line per item,
`<request_index> <claim_name> <record label>` followed by the cause or proof
basis when present, then one line with the document category, and exits with
the same code as JSON mode.

### Native EN-1 closure sidecar

The FR-620 closure route SHALL use the ordinary `filament-outcome/1`
writer and terminal settlement. The separate proof file SHALL be canonical
JSON with the closed members `format` (`filament.en1-closure/v1`),
`meaning` (the lowercase `sha256:` identity of the complete original
resolved request meaning), and `states` (the ordered FR-338 product-state
rows). Each row SHALL carry exactly `model_state` and `automaton_state`
as the existing FR-331 canonical unpadded base64url encodings of the exact
octets. The row sequence SHALL preserve the native certificate order and
carried occurrences. The sidecar SHALL NOT carry a result, checker receipt,
producer execution state, or selection override. Its digest is an input
binding and gives no proof credit.

In `emit` mode the command's explicit artifact output owner SHALL reserve
and write a complete sidecar only for the original independently accepted
native closure. The regular outcome writer is a separate output owner.
Publication SHALL stage the sidecar and commit it to the selected output
path only after admission, complete writing, and terminal settlement permit
publication. The owner SHALL refuse an existing destination and SHALL NOT
overwrite any request input or leave a partial sidecar at the requested
path. The outcome SHALL NOT report a successfully supplied sidecar when
the write, reservation or final publication failed. The sidecar stays
outside the outcome's `artifacts` member. Existing `native-analyze/1`
requests SHALL keep the same outcome bytes and produce no sidecar.

In `check` mode the reader SHALL bound raw file bytes, retained proof
storage, carried row occurrences, canonical decoding work and checker
execution before admitting the corresponding work. Raw file bytes SHALL
count against the effective sidecar input ceiling and the existing
dependent intake allowance. Decoded exact octets, owned rows and scratch
SHALL be admitted to the existing request's certificate storage owner
before allocation. The checker SHALL count carried rows before membership
deduplication under the existing FR-338 state admission and apply its
resolved state and transition limits to independent traversal in their
existing order. Row admission, storage and successor execution remain
separate counters. Closing or reopening a stage SHALL NOT reset a
cumulative allowance. The emit writer SHALL similarly admit retained proof
ownership and bound its encoded bytes before publication.

The strict reader SHALL refuse unknown formats and closed-shape defects
before reading them as proof. A mismatched meaning digest SHALL refuse
before independent proof execution. File and shape faults retain their
typed input disposition and locus. Limit, deadline and cancellation
failures retain their original typed incomplete outcome, and an admitted
closure rejected by the checker retains its FR-338 rule and exact locus.
Only acceptance by the independently selected checker may authorize a
`proved`, `certified` recheck. The normal certificate receipt and admitted
accounting SHALL record the actual checker and executed route evidence.
They SHALL carry no producer execution attribution for supplied mode, and
SHALL derive no execution evidence from a caller marker, requested route,
sidecar bytes or digest agreement. Compact execution and fallback SHALL be
distinguishable before either can be qualified. Readback SHALL keep the
same strict outcome validation and certificate identity rules.

## Persisted analyze results

The command library SHALL read a persisted analyze document through the authoritative outcome and native child readers against the admitted invocation context before constructing its typed native result. Fresh analyze output SHALL use the same validation path. The reader SHALL retain typed terminal and time-bearing facts for downstream policy without deciding storage policy. The owner persistence carrier SHALL bind the complete canonical operation meaning beside the existing outcome document; the CLI outcome wire remains unchanged. The bounded writer and reader SHALL share one declared carrier and native validation path. A persisted form whose required proof or evidence cannot be reconstructed by the native reader SHALL return a typed unsupported-form refusal without rejecting the existing fresh command. Initial persisted coverage includes uncertified success, replay-checked value refutations, representable inconclusive records and deterministic resource-incomplete records; certified summary-only proofs and other unsupported evidence-bearing forms remain outside persisted coverage.

Fresh completion SHALL expose the original native terminal records, the owner's typed category and each record's admitted provider origin before persistence admission. A record without an admitted producer SHALL retain an absent origin. Unsupported persistence SHALL leave that fresh completion and its typed cancellation, time-limit, internal-failure and evidence facts available without executing again or reconstructing facts from diagnostic text.

For a `proved` result with a `bounded-complete` or `inductive` basis that is
already supported by the persisted reader, the reader SHALL retain the optional
FSpec FR-331 `cross_check` when the request selects an admitted first-party
linked SMT provider. It SHALL read the existing closed object with exactly
`tool` and `verdict`. The tool SHALL be `z3`, and the verdict SHALL be
`proved`, `refuted` or `inconclusive`. An `uncertified` proved result
can carry only an agreeing `proved` comparison. A `certified` result can
retain a disagreeing comparison once the reader accepts its independently
checked primary certificate. The comparison SHALL neither establish
certification nor replace any primary check or request binding. A comparison
on a result or provider outside this scope SHALL refuse through the same
reader.

The writer SHALL retain FR-950's admitted alternate tool in the result-settled
item's existing FSpec FR-331 `accounting.cross_check_tool`. This member uses
the closed `ToolRecord` object. The recorded name SHALL be `z3`, with the
actual checked version. The member SHALL remain on an eligible result when
the comparison disagrees, a solver stops or fails after launch, or a later
caller cancellation, caller deadline or backend expiry replaces the
terminal result after that execution. An item with no admitted alternate
query start or a disposition SHALL omit the member. Its presence neither
establishes a comparison verdict nor changes the primary tool, terminal
category, certification or evidence checks.

The strict reader SHALL retain a present `cross_check_tool` value after
admitting the existing accounting identity and the closed object with
`name: "z3"`. The persisted reader SHALL bind the original operation and
item to the freshly admitted selection of its first-party linked SMT
provider. It SHALL retain the typed tool as an optional historical
observation and SHALL perform the same independent primary checks,
including any required certificate verification, that apply without the
member. The observation SHALL confer neither historical query-start
authority nor proof authority. Readback SHALL use its existing context
without requiring an additional launch receipt or starting a solver. It
SHALL accept an otherwise supported older document that omits the member.
A null, array, malformed object, foreign provider or attribution on
disposition accounting SHALL refuse.

### Authored integer induction

A certified proof of the mathematical integer induction in FR-1064 SHALL
retain the existing value-validity basis `inductive` with depth zero and the
SMT proof certificate identity. Its `certificate.document` SHALL be the
closed object with exactly `format`, `encoding`, `scope`, `base`, and `step`.
`format` SHALL be the string `authored-induction-smt/1` and `encoding` SHALL
be the string `alethe`. Each of `base` and `step` SHALL be a closed object
with exactly `query` and `proof`, strings encoding the canonical SMT-LIB
query and the carried Alethe command bytes in canonical unpadded base64url.

The closed `scope` object SHALL contain these members.

| Member | Type and value |
| --- | --- |
| `input` | Closed object with nonempty string `name` and `sha256`, a 64-character lowercase hexadecimal string. On the source route, hash the exact v2 package bytes emitted from the checked program and admitted again for that request. On the package route, hash the exact admitted v2 package bytes of the request. `name` is the package name in those bytes. |
| `dependencies` | Array of the same closed `name` and `sha256` objects for the complete dependency closure in ascending lexical order of `name`, with each name occurring once. Use each dependency's request identity and hash the exact v2 bytes supplied to the provider for that identity. |
| `request_index` | The original zero-based FR-331 request index as a nonnegative JSON integer. |
| `induction` | The checked induction declaration's structural node ID. |
| `claim` | The structural node ID of the requested occurrence of the property's Boolean body. |
| `property`, `base`, `step`, `order` | The four role declarations' structural node IDs. |
| `role` | The selected body's FR-331 occurrence role string, exactly `claim` or `declaration` as in the selected request. |
| `ordinal` | The selected body's occurrence ordinal as a nonnegative JSON integer in the `u32` range. |

Each structural node ID SHALL use the existing document-held v2 `node_id`
representation, with operand positions indexing the exact admitted package's
`semantic_graph.nodes`. The outer certificate identity names the same
checked claim using its structural `CertificateNodeId` with nested operand
identities as specified in "Node ids in an item". Its `model` is the input
`name`, and its `ordinal` is the selected occurrence's ordinal.

On readback the opted-in induction route SHALL select the original item from
its checked input and compare the scope. Live settlement and readback SHALL
use the FR-1051 R-65 entry to reconstruct both expected queries from the
original admitted package and requested occurrence. The entry SHALL compare
each carried query byte for byte and check both Alethe proofs under the
caller's bounds before accepting certification.
The effective `certificate_check.max_certificate_bytes` and
`certificate_check.max_certificate_edges` SHALL apply cumulatively to the
two proof parts during live settlement and readback. Exceeding a limit SHALL
retain that original typed bound and give no proof credit.
Missing, extra, duplicate, swapped, rejected and other-item evidence SHALL
refuse. A recorded acceptance or tool label does not authorize the proof.
The same rule applies to fresh `prove` and persisted `analyze` readback.

### Authored exact numeric induction

An admitted FR-1064 Rational or exact Decimal induction SHALL use the same
authored-induction certificate and result route as integer induction. Its
`certificate.document.format` SHALL be `authored-induction-smt/2`. The
encoding, proof parts, original scope members, structural node IDs, outer
certificate identity and certified basis retain the spellings above. A
mathematical integer induction SHALL continue to use
`authored-induction-smt/1` with its existing closed scope and byte encoding.
The reader SHALL dispatch by format and check it against the original
selected induction domain. An unknown format or a format for another domain
SHALL refuse before proof credit.

The closed scope for `authored-induction-smt/2` SHALL also require
`identities` and `equality`. Each is a closed object with exactly `name`
and `sha256`, using the same lowercase SHA-256 representation as `input`.
The names SHALL be `identities.json` and `equality.json`, respectively.
Each digest SHALL cover the exact original file bytes retained through the
selected item's `HandoffSupply`. The source route SHALL use the sidecars
from the original checked emission admitted for that request. The package
route SHALL use the sidecars from the original admitted handoff. The
certificate carries the two identities. Its verification SHALL use the
original supplied bytes and compare both identities before reconstructing
either query. Missing, unjoinable, mismatched or swapped sidecars SHALL
refuse, including a byte change that preserves the parsed rows.

Live settlement and cold readback SHALL independently reconstruct both
canonical exact queries from the original checked occurrence and the
admitted sidecars. They SHALL compare both carried queries byte for byte
and accept certification only after both proofs verify under the existing
FR-314 rules. `Unverifiable` SHALL retain its typed refusal with no proof
credit. The caller's original intake, hashing and reconstruction
allowances SHALL apply to both sidecars and the checked selection. The
existing certificate byte and edge limits SHALL apply cumulatively over
Base and Step. A stop SHALL keep its original typed bound or cancellation
cause. Cold readback SHALL use the existing persisted route without
provider execution, fresh sidecar emission or new solver evidence.

### Retained recording rows after contextual acquisition refusal

When the original admitted computation has retained an independently admitted
recording assessment and its matching opaque native facts, but that operation's
subsequent contextual result acquisition fails, the command SHALL retain the
original computation terminal and original typed `AnalyzeRecord.accounting`
value privately. The actual `Result<ItemAccounting, AccountingError>` SHALL move
unchanged, before JSON rendering, beside the original terminal, assessment,
native facts and item scope through `SettledRun`, `AnalyzeFacts`, the original
session and the private command failure owner. Neither candidate JSON nor a
terminal label reconstructs that accounting or establishes recording provenance.
An original accounting error remains that error.

Before acquisition can deny further work, the original cumulative budget SHALL
fund a safe typed view of the independently admitted recording rows, closure and
recording identity in original request order and scope. The failure handler
moves that view; it SHALL NOT clone rows after denial, refill a ledger, execute
again, substitute empty evidence or reconstruct facts from candidate bytes.
Preparation or encoding refusal retains its original typed cause and resource
bounds; retention grants no unbounded output fallback. Ordinary original
recording admission or identity refusal gains no partial-row exception.

The failure view SHALL omit `global`, `instance_recovery`, global or summary
prefix/projection conclusions, certificates, counterexamples and other proof
conclusions, even if original native coverage was complete. Merely withholding
proved labels is insufficient. Originally incomplete or lifecycle-evidence-refused
owners retain their actual non-proof terminal and original accounting
applicability, including genuine pending distinctions. Only in this contextual
acquisition failure display, when an original partial, native-stop or
lifecycle-evidence-refused owner's retained accounting is `Err`, the safe item
SHALL omit the entire `accounting` member and retain that exact error privately.
The original partial terminal, category, cause and typed sources remain actual;
an original `Ok` accounting value remains exact. This omission requires the
actual carrying acquisition-failure document and original item/session
association as well as the retained partial owner and error. A non-proof label,
absent accounting or recording-shaped payload alone supplies no authority.
Native output and legacy `details.recording` use the same prepared typed items.
Byte admission grants only this carrying failure form's structure; the original
context SHALL verify the actual partial owner, terminal, stop/evidence provenance
and original accounting error. Missing accounting over original `Ok`, Complete
execution, foreign item/session or a naked entry without its failure carrier
SHALL refuse. A present accounting member retains every existing strict identity,
settlement and member rule. No null, empty object, successful reconstructed
accounting, `from_terminal` fallback or zero counter replaces an original error.
Normal fresh result writing remains fail-closed on accounting error; this rule
does not extend accounting omission to ordinary non-proof results or original
raw admission/identity refusals. For an originally complete
owner, its original terminal and executed-producer accounting remain private;
the exposed item instead carries the actual contextual acquisition disposition,
with no producing backend or assertion that engine execution failed. Acquisition
accounting contains exactly `request_index` and `settled_by: disposition`; it
copies no executed counters or producer metadata and invents no zero counts.
An acquisition refusal SHALL NOT relabel the original computation
`incomplete-input`.

The native failure document SHALL carry the actual acquisition category and
diagnostic, and the safe existing typed items for all originally selected
recordings with independently admitted raw assessments. Non-recording items
and items without such assessments SHALL NOT be reissued as failed executions.
An entry-attributed acquisition disposition uses the contextual reader's actual
original-scope item association and exact outer locus. Other retained recording
entries carry document-level acquisition dispositions and root locus; they SHALL
NOT inherit the failing entry's attribution. Envelope, meaning, canonical and
whole-batch resource refusals are document-level. Existing incomplete or refused
terminals remain unchanged. The diagnostic preserves its exact escaped
entry-relative pointer separately from its outer locus, original typed source,
cancellation kind and native first-denial fields; no display parsing supplies
classification or attribution.

The legacy failure retains its existing `Stage::Output` and closed failure
fields. Its open `details` object SHALL carry `recording`, when nonempty,
containing the same safe typed item array as native `items`. Exact acquisition
pointer, locus and resource or cancellation details remain sibling detail
members. There is no root `items` member or separate partial-result format in
the legacy failure. When no independently admitted recording rows are eligible,
`details.recording` is absent rather than an empty-array repair.

## Evidence attachment

`fsl_command::evidence_attachment::attach_evidence` consumes the JCS
attachment document of FSpec FR-310. The source-backed native recording
result owner supplies its admitted source document, emitted package, assessed
subject, provider, run and result artifact through an opaque recording
binding. The run names the logical slot formed by the independently admitted
invocation reference and the selected request index. Multiple executions of
that invocation item name one logical run. Its artifact is the lowercase
`sha256:` digest of the original canonical native outcome bytes.

The binder SHALL check the private original session and document before
projection. It SHALL admit preflight, writer work and storage, hashing and
identity names on the original read allowance and cancellation authority.
The bounded encoder and native reader SHALL use the same canonical outcome
bytes. A stop yields a typed refusal and no binding.

Another session's result and conflicting original projections for one
logical run SHALL refuse as caller-original errors. The attachment SHALL
check strict document framing and FSpec FR-310 graph violations before
checking graph custody. The FSpec graph causes are ordered by document
position. `unknown-identity` applies to edge endpoints missing from the
graph's nodes. An unbound protected graph name is
`invalid-request/unbound-evidence-identity` at the node's `name`. An edge
whose admitted endpoints have no matching original association is
`invalid-request/unbound-evidence-relation` at its `to`. Both carry the
offending JSON pointer in `details.member`. The caller transfers its
attachment document identity into the check. A refusal with a graph locus
takes that identity by ownership, and a member pointer is funded before
it is materialized. A successful attachment
classifies support in the graph and leaves the native disposition unchanged.
Claim, evidence and decision objects retain their separate kinds even when
their names coincide. Qualification takes ownership of the product's
canonical bytes and funds its structured comparison from the attachment's
output allowance.

## Acceptance Criteria

The Counter fixture is FR-620's.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-621-AC-1 | The item `{"claim": "Bounded"}` gives an item with category `success`, record `proved` with proof basis `exhaustive` and certification `certified`, `certificate.accepted` `true`, `exploration.states` 4 and `exploration.transitions` 3; the document exits 0 and `aggregate.status` is `complete`. | Test (TC-1581) |
| FR-621-AC-2 | A clause `always holds(c.value <= 2)` gives record `refuted`, a `counterexample` entry ending in the state `value = 3`, `replay.reproduced` `true`, category `violation`, exit 10. | Test (TC-1581) |
| FR-621-AC-3 | An item with `temporal.limits.max_states` 2 gives record `incomplete` with cause `LimitReached{max_states}`, `exploration.states` 2, no `counterexample`, exit 22, and `aggregate` `incomplete` naming request index 0. | Test (TC-1581) |
| FR-621-AC-4 | Every `category` and record label in the analyze documents of AC-1 to AC-3 is a kind FSpec FR-352 registers; a writer handed an unregistered kind writes an `internal-failure` document, exit 30, naming it. | Test (TC-1581) |
| FR-621-AC-5 | The document the library writes for a request and the document the driver writes in machine mode for the same request are byte-equal. | Test (TC-1581) |
| FR-621-AC-6 | In text mode the AC-2 request prints `0 Bounded refuted` as its first line and exits 10. | Test (TC-1581) |
| FR-621-AC-7 | The temporal clause `Reaches` (`eventually holds(r.level = 2)` under infinite-trace over a record trace subject), still pending at the end of the `finite` samples 0, 1 it is run over through the FR-641 clause-run request, reports `disposition.temporal` kind `pending` with category `pending`, basis `unsettled` and `axes.settlement` `unsettled`, exits 0; a `finite-replay` analyze item naming a temporal clause settles `invalid-request` `inapplicable-kind` with `detail.family` `temporal-trace`, exit 20; the state that the last step of AC-2's refuted counterexample names by `key` alone spells `value` as `{"type": "integer", "value": "3"}`. | Test (TC-1581) |
| FR-621-AC-8 | Over the Counter subject, the `proved` EN-1 item of `Bounded` carries `certificate.identity` with exactly the members `node_id`, `model` and `ordinal`, `model` the Counter model's identity text; the `refuted` item of `BelowThree` carries `replay.target` `{"state_clause": Q}` with `Q` ending in `BelowThree`; and, both items required, `aggregate` is `incomplete` with one gap for `BelowThree`'s index, `reason` `not-proved`, `result` `refuted`. | Test (TC-2184) |
| FR-621-AC-9 | Over the Counter subject provisioned with counters `a` at 1, `b` at 0 and `d` at 0, `always holds(c.value >= 1)` settles `refuted` with a counterexample whose `over_binding` names `b` (the first refuted instance in the instance order, though `a` precedes it and is proved), and the same document run twice writes equal items; the refuted `always possible (value = 0)` item over the one-counter fixture carries `replay.target` `{"state_clause": Q}` with `Q` ending in the claim's declared name, and `replay.reproduced` `true`. | Test (TC-2292) |
| FR-621-AC-10 | Over the Counter subject, the `proved` item of `Bounded` and the `refuted` item of `BelowThree` each carry `record.settled_by` `result` and `record.backend` `en-1`; the `invalid-request` item of an unknown claim `Missing` carries `record.settled_by` `disposition` and no `backend` member. | Test (TC-2296) |
| FR-621-AC-11 | Over the Counter subject, the analyze document of `[{"claim": "Bounded"}]` has `last_stage` `S6c`; of `[{"claim": "Bounded"}, {"claim": "BelowThree"}]`, whose refuted item is replayed, `S8`; of `[{"claim": "Bounded", "temporal": {"limits": {"max_states": 2}}}]`, whose item is `incomplete`, `S6c`; and of `[{"claim": "Nothing", "temporal": {"item_kind": "deadlock-freedom"}}]`, whose only item is an `unknown-claim` disposition, `S4`. | Test (TC-2381) |
| FR-621-AC-12 | A malformed `native-analyze/1` document gives `last_stage` `null`; a program the checker refuses gives `S3`; a snapshot naming the undeclared population `ix://test/counter/nowhere` gives `S4`; and a request cancelled before its first item gives `null`. | Test (TC-2382) |
| FR-621-AC-13 | A request over FR-246-AC-1's `Ctl` with the third WCET 6 and the items `CtlFp` and `CtlEdf` gives two `refuted` items, category `violation`, exit 10, each with a `counterexample` entry whose `counterexample` is FSpec FR-419's `schedulability-miss`: for `CtlFp` `analysis` `fixed-priority` and `miss` `{"kind": "response", "task": "c", "job": "0", "iterates": [6, 10, 13], "response": 13, "bound": 12}` in unit `ms`, for `CtlEdf` `analysis` `edf` and `miss` `{"kind": "utilization", "utilization": 13/12}`; neither carries `replay`, the document's `last_stage` is `S7`, and no item is refused for a missing counterexample. Over the unchanged `Ctl` both items are `proved` with no `counterexample`. | Test (TC-2960) |
| FR-621-AC-14 | A hybrid item whose `bounded-solver` proof FSpec FR-193 settles `insufficient-horizon` and whose entry carries a `flowpipe` writes `certificate` with exactly `identity` and `form`; a refuted hybrid item that exact replay reproduces and whose provider entry carried a `validated-witness` writes `certificate` with exactly `identity` and `form`; FSpec FR-652-AC-5's accepted certificate writes `checker`, `accepted` `true` and `form`; its `[1, 10]` variant writes `accepted` `false`, `rule` `jump` and `at` `/certificate/steps/160`; a witness check the work limit stops writes the `incomplete` item with `accepted` `false`, `rule` `work-limit` and an `at` rooted at `/certificate`. | Test (TC-3035) |
| FR-621-AC-15 | A statistical `probability` item over FR-193's violating model with `max_witnesses` 2, whose engine finds five sampled witnesses, writes a `measured` record with two `witnesses`, the first two in trace-index order, and `notes` `[{"code": "witnesses-beyond-limit", "details": {"kept": "2", "found": "5"}}]`; with `max_witnesses` 8 the item has no `notes` member. A kept witness with a member that has no FSpec FR-410 spelling is left out of `witnesses` and named by one `witness-omitted` note holding its `test`, its `trace` and the pointer `at` of that member, and the notes sort by `code`, then `test` and `trace` by numeric value, so a witness with `test` `"9"` precedes one with `"10"`. In each case the item's record, category, exit code and every identity are those of the same item with `notes` removed. | Test (TC-3136) |
| FR-621-AC-16 | Over the probability fixture `Eventually`, the `proved` exact item writes `certificate.identity` and `certificate.document` that validate against FSpec's backend-provider `CertificateIdentity` and `ProbabilityCertificate`, with `identity.model` the owning model's identity text and an `identity.node_id` that is the structural id, each path segment a string or a nested node id; the item's `request.claim.node` holds index segments and, resolved through the package graph, equals `certificate.identity.node_id`; the `refuted` exact item `TooLikely` writes a `request.claim` that validates as FSpec's `Locus`, a `counterexample` in which no node id's path holds a node id object; this criterion does not assert that the `counterexample` validates against `CounterexampleEntry`; and the independent EN-5 checker accepts the proved item's `certificate.document` as written, with the item naming the same model, and refuses it when `identity.node_id` is replaced by the held `request.claim.node`; the same checker accepts as written the `ratio` `ProbabilityCertificate` of a workload quantile claim and of an `on each` claim, and refuses it when a part's `identity.model` is not the item's model; and the checker's source route (`check_probability_certificate_source`) reads the identity of an exact `ProbabilityCertificate` in this held form as written when it nests past 128 JSON levels, resolving the document's held ids, and refuses one naming another claim as an identity mismatch without overflowing the stack; this criterion states nothing about the depth a value-bounds `lower` or `upper` document's reader admits. | Test (TC-3154) |
| FR-621-AC-17 | A composition's component-guarantee premise item writes a `package` member naming its dependency and node ids that index that dependency's graph, so that item holds no node id object whose path holds a node id outside a certificate identity; the composition item writes no `package` member, holds the node ids of each component-guarantee premise key in the graph of that slot's component package (so each key's `claim` equals its premise item's `request.claim` as written, and the item holds no node id object whose path holds a node id outside a certificate identity) and every other node id outside a certificate identity in the request package's graph; when the emit limit leaves no available graph, only an item requiring that graph reports its typed cause, and the document writes no unheld node id. | Test (TC-3154) |
| FR-621-AC-18 | A provider verdict carrying each FR-290 unusable-counterexample reason settles its item `inconclusive` with record cause `replay-parity`, no `counterexample` or `replay`, and exactly one item-level `diagnostics` entry `{"code":"invalid_result","cause":"invalid-value","reason":R}`; an item with mapped assignments has no item-level `diagnostics` entry. The document-level `diagnostics` remains unchanged. | Test (TC-774) |
| FR-621-AC-19 | Starting from `examples/lock/requests/fairness/one-served.json`, set the request format to `native-analyze/1`, set `request.documents` to `[ {"file":"examples/lock/data/lock-free.json"} ]`, and set `request.items` in order to `[{"claim":"ServedWithoutFairness"},{"claim":"ServedIfAcquireIsStronglyFair"},{"claim":"ServedIfEachAcquireIsStronglyFair"}]`. In `command::analyze`'s document, item 0 has `request_index` `0`, `claim_name` `ServedWithoutFairness`, `record.result` `refuted`, and a nonempty `counterexample.loop`. | Test (TC-1581) |
| FR-621-AC-20 | For the `command::analyze` request defined in AC-19, item 1 has `request_index` `1`, `claim_name` `ServedIfAcquireIsStronglyFair`, `record.result` `refuted`, and a nonempty `counterexample.loop`. | Test (TC-1581) |
| FR-621-AC-21 | For the `command::analyze` request defined in AC-19, item 2 has `request_index` `2`, `claim_name` `ServedIfEachAcquireIsStronglyFair`, `record.result` `proved`, and `certificate.accepted` `true`. | Test (TC-1581) |
| FR-621-AC-22 | For the `command::analyze` request defined in AC-19, the three outcome items have `request_index` `[0, 1, 2]` and `claim_name` `["ServedWithoutFairness", "ServedIfAcquireIsStronglyFair", "ServedIfEachAcquireIsStronglyFair"]` in request order, and the document exits 10. | Test (TC-1581) |
| FR-621-AC-23 | Over the Counter subject with universe list `[b, a]` and both counters at 0, `always holds(c.value >= 1)` settles `refuted` with a counterexample whose `over_binding` names `b`, the first in universe list order, not `a`, the first in key order. | Test (TC-3219) |
| FR-621-AC-24 | A state-graph item has two instances with their own FR-169 records, and one instance's evidence is altered so that its replay disagrees, giving `inconclusive`, `replay-parity`. When the other instance's refutation replays, the item is `refuted` with that instance's counterexample, replay and top-level `instance`, whichever of the two is earlier in the instance order. When the other instance is `proved`, the item is `inconclusive`, `replay-parity`, in either order, with the first non-proved instance at top-level `instance`. | Test (TC-3219) |
| FR-621-AC-25 | Two instances, `p` then `q`, are both `proved`; each case gives their records and the item's. (a) `exhaustive` `certified` and `exhaustive` `uncertified`: `uncertified`, with `q`'s record. (b) `bounded-complete` depth 3 `certified` and `exhaustive` `uncertified`: `exhaustive` `uncertified`, `q`'s, certification being chosen first. (c) `exhaustive` `uncertified` and `exhaustive` `trusted`: `trusted`, `q`'s. (d) `reduced` `uncertified` and `bounded-complete` depth 5 `uncertified`: `bounded-complete` depth 5, `q`'s, a bound being preferred over a reduction. (e) `bounded-complete` depth 5 and depth 3, both `uncertified`: depth 3, `q`'s. (f) `exhaustive` `uncertified` and `reduced` `uncertified`: `reduced`, `q`'s. (g) `exhaustive` `certified` twice, with different certificates: `p`'s record and `certificate`. (h) `exhaustive` and `inductive` depth 1, both `uncertified`: `p`'s `exhaustive`, an inductive basis not being depth-bounded. (i) `inductive` depth 1 and `bounded-complete` depth 5, both `uncertified`: `q`'s. (j) a witness basis and `bounded-complete` depth 5, both `certified`: `q`'s. (k) two `exhaustive` `uncertified` records, `q`'s run under a state constraint and `p`'s not: `q`'s. (l) `bounded-complete` depth 5 and a `bounded-solver` horizon of 3 time units, both `uncertified`: `p`'s, bounds in different units not being compared. In every case each instance's own record is unchanged. | Test (TC-3219) |
| FR-621-AC-26 | An engine that returns one outcome over all instances. Over FR-176-AC-8's first request (`p` at 0, `q` at 2), `check_hyper` returns `Violated` for `p`. With that counterexample replaced by the lasso for the instance `p`, from the same initial state, that takes `idle` at every step, on which `p` stays at 0, `settle_hyper_check` settles the item `inconclusive`, `replay-parity`, not `refuted`, although `q` is violated at position 0. For FR-177-AC-11's case with `v` violated at position 1 and `w` at position 0, the item likewise settles `inconclusive`, `replay-parity`, when `v`'s returned `WitnessExhausted` counterexample is replaced by one whose replay recomputes a non-empty witness set (FR-183-AC-4). | Test (TC-3219) |
| FR-621-AC-27 | On a 512 KiB stack, `check_probability_certificate_package` given a package with the deepest operand chain admitted by default checked-package limits (10,000 graph nodes, 9,999 operand links, and at most 1 MiB) and a held certificate whose first value holds an id into node 9,999 and whose next value holds the out-of-range index 10,000 returns typed `Malformed` without overflowing the stack. | Test (TC-3154) |
| FR-621-AC-28 | On a 512 KiB stack, `check_probability_certificate_source` given source that compiles under default limits to a package with 10,000 graph nodes and 9,999 operand links (within the default 1 MiB package-byte limit), and a held certificate whose first value holds an id into node 9,999 and whose next value holds the out-of-range index 10,000, returns typed `Malformed` without overflowing the stack. | Test (TC-3154) |
| FR-621-AC-29 | A temporal SMT `proved` result with a supplied certificate rejected by FR-314 and Z3 verdict `Refuted` settles the FSpec FR-331 record as `inconclusive`, `CertificateRejected` with the checker's exact rule and locus and no `cross_check` member. The item carries exactly one `smt-cross-check-disagreement` note with `tool` `z3`, `primary` `proved` and `cross_check` `refuted`; its FR-331 record does not change, and the FR-286 outcome document reads back strictly. The same rejected certificate with Z3 `Proved` has no disagreement note. | Test (TC-774) |
| FR-621-AC-30 | A request containing an unknown-claim item and an item whose held ids require a package graph, with emission stopped at its byte limit, retains the unknown-claim disposition and its request index; only the graph-dependent item reports the emitter's typed code and cause. Neither item writes an unheld node id, and the aggregate, last stage and exit reflect the two dispositions. The same graph-free item alone settles identically with and without the limit. | Test |
| FR-621-AC-31 | A source unit contains an unused configured temporal clause with no clock selection. An independent item whose ids require no graph settles as without that clause; an independent item whose nodes have an available canonical emission graph settles with the same structural identities, record, locations and accounting as with an explicit clock selection. An item needing unavailable emission reports its typed cause without changing the independent items. Run requirement items and planner steps retain this isolation; a document-held run requirement selection still resolves against its original full graph, and malformed or duplicate selections keep their existing refusal and member location. | Test |
| FR-621-AC-32 | An unavailable graph caused by the emitter's `SourceMapInvariant` retains that original typed refusal, code `runtime_invariant` and absent catalog cause, through the existing whole-request failure path. The item writer does not invent an `invalid-value` or other catalog cause and does not construct a replacement item record for it. | Test |
| FR-621-AC-33 | Fresh successful, refuted, inconclusive and deterministic-budget-incomplete analyze results read back as the same typed native result and category/exit semantics against their admitted context, without executing an engine. | Test |
| FR-621-AC-34 | Malformed or unknown closed members, wrong types, duplicate/missing/reordered indices, wrong backend, invalid category/terminal pairs and invalid required evidence produce typed refusal; a result bound to different package/request meaning is refused. | Test |
| FR-621-AC-35 | Reading observes explicit encoded-byte and native-reader quotas and cancellation, returning original typed refusal sources rather than constructing a partial result or resetting invocation budgets. | Test |
| FR-621-AC-36 | Read and fresh typed facts distinguish provider origin, cancellation, deadline/time-incomplete, internal failure, wall-time-bearing details and deterministic resource-incomplete outcomes without diagnostic-string classification. Other NativeResult command families are unchanged. | Test |
| FR-621-AC-37 | Every non-simulation item in native `analyze`, `prove` or `execute` output carries its FSpec FR-331 accounting record with the same `request_index` and actual `settled_by` as the item's terminal record, except exactly AC-42's original partial accounting-Err acquisition failure display. Result-settled controls retain their actual applicable producing method, horizon, sampling parameters, fingerprint measurement, spill ceiling, item-owned limits, reached limits, constraint, warnings and tool; a field is absent when its owning route did not use it. Limits and reached attribution follow FSpec FR-331-AC-85, including assigned task checker budgets and the exclusion of independent auxiliary defaults. A later result projection retains the original producer metadata; replacing that result with a disposition retains its index and emits only disposition accounting identity. Source and package routes preserve the same applicable metadata; normal fresh writing still refuses an original accounting error. | Test |
| FR-621-AC-38 | The strict native reader admits the accounting emitted by AC-37's result and disposition controls, preserving exact safe-number counts and canonical decimal u64 seeds, and refuses missing accounting except exactly AC-42's carrying acquisition failure display of an original partial accounting Err. Byte admission grants that form's structure only; original-context reading verifies the actual partial owner, error and item/session association and rejects omission over original Ok, Complete or foreign context and on a naked entry. A present accounting member still refuses a mismatched index or settlement, unknown or explicit-null members, empty optional collections and result-only members on disposition accounting. Accounting node operands are document-held indices resolved in the item's actual own or dependency graph; structural operand objects and out-of-range indices refuse. Without a diagnostic grant, accounting has no completion stream and asserts no no-warning fact. Simulation and itemless whole-request refusal controls keep their existing applicability. | Test |
| FR-621-AC-39 | A native request selecting `examples/hybrid-braking/braking.native`’s `TooSlow` with `hybrid.limits` `max_solver_steps` 1000000 and `max_solver_time` 60 and options `precision_bits` `"64"`, `refine_depth` `"32"` and `step` `"1/16"`, served by the real reference hybrid provider, retains those admitted limits and options in its item `request` and writes `requirements` `["hybrid-dynamics"]`. Its actual result accounting retains the consumed solver limits and the reproduced start-only refutation. An ordinary temporal item writes neither a hybrid requirement nor a hybrid budget. | Test |
| FR-621-AC-40 | When a temporal model or zone counterexample has no wire spelling, the failed item retains its original `runtime_invariant` / `established-invariant-broken` catalog and names the unavailable `member` in its existing diagnostic detail. A cross-model counterexample refusal retains its original ordered `models` detail. Statistical output uses the same conversion-refusal projection. A temporal counterexample that does have a wire spelling retains its existing result, replay and counterexample. | Test |
| FR-621-AC-41 | An item an engine refused after negotiation chose it, settled `unsupported` (an EN-5 or EN-1 `RequiresBound` or unsupported-with-detail refusal) or `invalid-request` (an engine's invalid option value), writes `record.settled_by` `disposition` and `record.backend` naming that engine (`en-5` or `en-1`); the `invalid-request` item of an unknown claim and a negotiation `unsupported` that no candidate met write `settled_by` `disposition` and no `backend` member. The record constructors and `producer` carry the engine now; the `into_terminal` wiring and the item-level test land in QSL-4178 round 2. | Test |
| FR-621-AC-42 | Original source and genuine-package recordings retain exact ordered independently admitted rows, witnesses, attempts, closure and recording identity when actual contextual result acquisition fails. Native items and legacy `details.recording` contain the same safe typed items, with global, recovery summaries and proof conclusions absent. Original terminal and typed `AnalyzeRecord.accounting`, including an original accounting error, remain private and unchanged through settlement, facts, original session and failure ownership; an originally complete owner exposes an acquisition disposition with accounting exactly `{request_index, settled_by: disposition}`, no executed counters or producer metadata and no invented zeros, including when its private original accounting is Err. Originally incomplete, native-stop or lifecycle-evidence-refused owners preserve their actual terminal, category, cause and typed sources: original Ok accounting remains exact, and original Err accounting omits the entire public accounting member only in the actual carrying acquisition failure display with original item/session association. Native and legacy displays share this omission. Missing accounting over original Ok, Complete execution, foreign context or a naked entry refuses; no null, empty object, from-terminal reconstruction, successful replacement or zero count repairs Err. Normal fresh writing remains fail-closed on accounting error. Exact escaped entry pointer and separate outer locus distinguish real entry attribution from document-level acquisition failure without relabeling unrelated engine executions. Mutated candidate rows or conclusions supply no retained evidence; real first-denial and Requested/Deadline stops preserve typed causes and bounds without late copying, refill, empty repair or rerun. Ordinary original raw admission/identity refusal gains no partial-row exception. | Test |
| FR-621-AC-43 | Serializing a `WeakAccessFailure` with site `SB::reader`, no transition and shape text `{"reads":["x","y"]}` writes `{"site":"SB::reader","shape":{"reads":["x","y"]}}`. The shape is a JSON object and the writer omits the absent transition. | Test |
| FR-621-AC-44 | A genuine source-backed native recording binding names the original admitted six-part tuple. Another session's result refuses, even with identical canonical bytes. Conflicting canonical outputs for the same logical invocation item refuse with both original positions. | Test |
| FR-621-AC-45 | Original projection funding and cancellation apply before encoding, hashing and owning names. The first denial preserves the originating counter and locus or cancellation cause. A successful artifact identity equals the SHA-256 of the original canonical outcome. | Test |
| FR-621-AC-46 | A graph name without a supplied admitted original and a relation without a same-original association report the distinct local causes and exact pointers. FSpec FR-310 graph violations take precedence over these local custody faults. A graph allowance denial retains the original document identity, and ownership of a dynamic member pointer requires the originating graph allowance. | Test |
| FR-621-AC-47 | An explicit-state item that its deadline cuts off gives record `incomplete` with cause `cancelled` and source `deadline`, and `exploration` with the states and transitions its engine had reached. A candidate-limited item keeps its typed limit and its own counts, including when another claim shares its model expansions. An item whose engine returned no counts has no `exploration`. | Test (TC-1581) |
| FR-621-AC-48 | An accepted authored induction certificate round-trips from checked source and compiled package with basis `inductive` depth zero. Cold readback opens each original input in a fresh checker context with no provider execution or fresh producer result. A valid proof of another obligation's query, carried with the selected occurrence's scope, gives `QueryMismatch` in live settlement and cold readback. Removing either part or substituting the scope, another query, a malformed proof, extra fields, or an unchecked rule does not authorize a certified result. | Test |
| FR-621-AC-49 | A supported first-party linked SMT proof round-trips with its exact `cross_check` and primary proof basis and certification. Cover an uncertified proof with Z3 agreement and a certified authored induction from checked source and compiled package with a Z3 `inconclusive` comparison. An extra or missing member, another tool, an unknown verdict, an uncertified proved result with a disagreeing verdict, a comparison on a non-proved result, or a foreign provider refuses. A changed request or rejected primary certificate continues to refuse with the comparison present. | Test |
| FR-621-AC-50 | Native result accounting exposes the exact alternate tool name and version when the selected linked SMT item starts a Z3 query. A checked proof, a disagreement, caller cancellation, caller deadline and backend expiry retain it when the alternate query started. A pre-launch refusal omits it. An otherwise supported stored result reads back with the same typed observation through the freshly admitted linked route with both executables unavailable, with the original basis, certification and primary evidence checks intact. Omitted older values remain absent. A null, positional array, extra or missing member, empty version, another tool, wrong request, process provider, or disposition attribution refuses. An invalid required primary certificate still refuses with the member present. | Test |
| FR-621-AC-51 | Rational and exact Decimal authored induction select `authored-induction-smt/2` and bind the distinct SHA-256 identities of both original handoff sidecars. Matching scope and query bytes reach the existing checker in live settlement and offline readback. Unknown versions, integer evidence carried as `/2`, exact evidence carried as `/1`, and extra, duplicate or missing scope members refuse. Omitting either supplied sidecar, swapping the pair, or replacing either file with different bytes refuses before proof credit, including when replacement bytes decode to equivalent rows. A mismatched carried query refuses, and a paired proof with an unchecked command retains `Unverifiable`. Only two independently verified parts can authorize certification. One-below cumulative proof byte or edge limits and original sidecar-admission exhaustion retain their typed stop. The integer `/1` round-trip retains its byte encoding. | Test |
| FR-621-AC-52 | When `emit.use_location_storage` denies the first source declaration node-text reservation while an item's held graph is being emitted, that item settles as a disposition with the original `stage_limit_exceeded` catalog/detail and an incomplete `stopped` cause carrying the full FR-286 stop plus `producer_locus: {type: "source_declaration", index: "0"}` for the first fact. The record carries `producer_stop: "source-use"`; on the 64-bit fixture, storage bound 63 refuses the first 64-byte render reservation with `needed` 64, and the record preserves the disposition settlement owner. The reader validates the producer identity, stop, locus kind and catalog as one typed pair: only `emit.use_location_storage` admits `source_declaration` or `composite_alias`, while `emit.use_location_steps` admits neither. It rejects the locus attached to `limit-reached` or an unrelated stop. Legacy source-use records without `producer_stop` are recognized only by the typed source-use setting and catalog fields, not the diagnostic reason string; a recognized legacy disposition with a missing cause is rejected. Producer-locus wire also admits `composite_alias` for a failed retained composite-alias declaration in its input order; it never labels that position as a root model alias. | Inspection; Readback |
| FR-621-AC-53 | A real analyze request emits a native closure sidecar after independent acceptance. A fresh source-backed request with producer execution unavailable accepts the same sidecar through the ordinary writer. The sidecar binds the original resolved meaning and contains each carried row's exact canonical octets and multiplicity. A legacy request writes the previous outcome bytes and has no sidecar. An existing destination, incomplete write, budget refusal or terminal cancellation publishes no partial sidecar or successful sidecar receipt. | Test |
| FR-621-AC-54 | An unknown sidecar version, missing, duplicate or additional member, noncanonical key, changed meaning digest, and forged or missing closure state refuse or reject at the applicable typed boundary. Exercise exact and one-below input bytes, state admission and transition limits, denied proof storage, first typed cancellation, and producer-free recheck of genuine evidence. The ordinary result writer and strict reader retain certification and the executed checker route without deriving credit from a requested route or caller marker. | Test |

## Dependencies

- FR-286 owns the outcome document; FR-281 owns the records and aggregate.
- FSpec FR-331 owns the record, counterexample and accounting spellings;
  FSpec FR-352 owns the registry of category and disposition kinds.

---
id: FR-530
title: "Carry and check liveness dependencies and fairness premises in native composition"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-031
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-017
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-020
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-529
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-259
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-489
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-491
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-492
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-348
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-001
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-176
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-380
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-177
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1044
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-1086
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1051
    type: references
---
# FR-530: Carry and check liveness dependencies and fairness premises in native composition

## Description

FSL SHALL compile, emit and read back FSpec FR-491's `composition-decl` over
checked component packages with FSpec FR-489's four premise lists kept
separate, and SHALL settle an `assume-guarantee` composition item from FSpec
FR-492's settlement request with FR-489's premise discharge record, in the
`fsl-replay` `planner` module FR-529 places, by FSpec FR-176 rule AG-1. An
`assume-guarantee` declaration selected by name through analyze is settled by
the same rule by FSL's native composition backend after its premise items
(FR-1044); every other rule stays FSpec FR-348's routed `composition` item. For a cyclic assume-guarantee
composition, source may select FSpec FR-176's versioned guarantee-powerset
profile through the declaration's `using` alias; the checked package retains
that exact profile reference and lock selection for planner admission.
When a caller requests a paired result for a settled composition, FSL SHALL
emit a QSL-owned `quire.planner-result/v1` envelope pairing the exact admitted
settlement request with the unchanged FSpec FR-492 planner result.

## Inputs

- A composing unit that imports the component checked packages and declares
  a `composition-decl` (FSpec FR-491).
- For settlement: the composing checked package, its component packages, and
  one `filament.planner-settlement/v1` request (FSpec FR-492) carrying the
  slots, the pool of supplied component guarantee results and any discharge
  records. A cycle is eligible for fixed-point settlement only when the
  declaration body and package lock bind the exact selected composition
  profile.

## Outputs

- At S2 to S4: the checked declaration, its `correspondence`/
  `component_composition` node and its derived item and slots; or FSpec
  FR-491's located refusals.
- At settlement: FSpec FR-492's planner result with FR-489's premise
  discharge record, or its `invalid_runtime_input` refusal.
- When requested by a caller, a `quire.planner-result/v1` envelope containing
  the complete admitted request and the unchanged FSpec FR-492 planner result.

## Behavior

### Authoring and compile

The declaration is a `Relation` family declaration (ADR-012 §3), built at S2,
checked at S3 by FSpec FR-491 "Static checks", and emitted and read back at
S4; its targets in component packages resolve through the S4 dependency
closure, as a refinement's abstract package does (ADR-020 RM-1). S3 builds the
dependency graph and finds its cycles (strongly connected components) per
FSpec FR-491 "Dependency graph and cycles". Under `assume-guarantee` it
derives one planner-local item and its slots, and, when an analyze request
selects the declaration by name (FR-1044), the same FR-331 `composition`
item the other rules use, which FR-1044's native composition backend settles
and `route` never negotiates; under any other rule it derives one FR-331 `composition`
requirement record whose `premises` and `assumptions` members `fsl-route`
writes from the slots and the declaration (FSpec FR-491 "Assumption
binding"), and `route` negotiates it as FSpec FR-348 states, with
`unsupported` when no composition-capable backend is registered
(FR-348-AC-4). Planner settlement reads FSpec FR-492's request and never an
analyze item; the native composition backend reads the analyze run's own
premise records and never an FR-492 request; both decide by one rule, so the
same premise records, documents and declaration give the same label, cause,
certification, counterexample or mismatch, and discharge record on both
(other than `run`, the planner's `by.guarantee` and each component entry's
`certificate`, which the planner writes `null` because an FSpec FR-492 premise
result carries no certificate bytes). S3 also refuses, by FSpec FR-491 static
check 2, a declaration with no `guarantee` member
(`invalid_model_binding`/`malformed-declaration`) and one with a duplicated
`guarantee` (`invalid_model_binding`/`conflicting-binding`, naming both).

### Owning layer and input type

Settlement is FR-529's `fsl_replay::planner` module, for the reasons and
under the layer allow-list FR-529 states. `read_settlement_request` reads a
composition request into the same `SettlementRequest`, whose pool holds one
`PremiseResult` per supplied component guarantee and whose discharge records
pair a slot index with a pool index; FSpec FR-492 "Admission" applies,
including step 7 for a discharge record.

### Pairable producer output

FSL SHALL use the immutable three-member envelope declared by
[`quire.planner-result/v1`](./FR-1086-quire-planner-result-v1-paired-envelope.md),
with the exact admitted request and the exact FSpec FR-492 result produced
from that request. The inner FR-492 result carries its complete producing
request as specified by FSpec FR-492; that value SHALL equal the outer
envelope's `request`. The outer Quire envelope remains a distinct QSL-owned
pairing format. The emitter SHALL NOT rewrite either FSpec document.
The complete request value is its semantic identity under FSpec FR-492.
Whenever a consumer compares request values, it SHALL compare their RFC 8785
canonical JSON bytes through
[`FR-259`](./FR-259-encode-identities-and-read-json-through-filament-canonical-at-any-depth.md).
Equal complete request values compare equal regardless of JSON object-member
order; changing any request member or value changes the comparison result.
This comparison is an equality operation over the complete request value and
adds no members to the envelope.

The envelope binds the result to the request structurally: the producer emits
the unchanged result produced by settling the exact complete request carried
in the same envelope, and the consumer treats those two members as one pair.
The consumer SHALL validate the result's references against that paired
request before accepting or persisting it. This binding does not authenticate
the producer or re-run the composition theorem, and SHALL NOT change the
result's trust or certification.

The Rust Producer/Consumer example SHALL also expose a `--verify` mode for
this scoped pair format. With no arguments it retains its producer behavior
and writes a genuine pair. With the sole argument `--verify`, it reads one
complete `quire.planner-result/v1` JSON envelope from standard input and calls
the example's producer-owned pair validation path, including `PlannerResultPair::read`
and `admit_request` with the real Producer/Consumer context. Only after that
admission succeeds does it write exactly one JSON object to standard output:
`{"format":"quire.planner-admission/v1","pair":<the unchanged input pair>}`.
Invalid envelopes, mismatched request/result bindings, or forged in-range
discharge links exit nonzero and write no success receipt. This command is a
reference consumer for this sample's own context; other producers can expose
their own scoped verifier commands using their corresponding owned context.

For each `result.discharge.discharges` entry whose `by` member is
`{"guarantee": n}`, `n` SHALL resolve directly to exactly the `request.guarantees[n]`
entry in the paired request. It SHALL NOT be resolved by guarantee name,
subject display text, pool search, or positional inference. The referenced
request entry is the complete premise result whose request identity and
assumptions were admitted for that slot; the planner's existing FR-489
discharge checks determine whether it discharges that slot. Repeated pool
indices may legitimately discharge different slots. An out-of-range index,
duplicate discharge for one slot, or reference that fails the existing
slot-to-guarantee discharge checks SHALL prevent the envelope from being
emitted. A consumer SHALL reject a pair whose discharge reference does not
resolve to exactly one entry in the paired request or fails the slot-to-
guarantee checks. This check compares the producer's typed references; it
does not re-run the composition theorem.

The consumer SHALL be able to compare a current
`filament.planner-settlement/v1` request without settling it. It SHALL compare
the stored paired request's canonical bytes with the producer-supplied current
request's canonical bytes. Equal bytes classify the evidence as current;
different bytes classify it as stale/invalidated. This freshness
classification is separate from the retained planner outcome: an
already-refuted result remains refuted as originally reported, while a
changed request alone never creates a refutation. If the current request is
unavailable, the consumer SHALL report that freshness is unavailable; it
SHALL NOT infer staleness or refutation. A stale/invalidated classification
SHALL NOT rewrite the retained planner result's original value, cause, trust,
certification, fairness, extent, or bounds, and SHALL NOT turn a non-refuted
result into `refuted`.

FSL SHALL expose one reachable Rust example that builds the real
`Producer`/`Consumer` composition, admits and settles its request through the
public planner API, and writes the resulting `quire.planner-result/v1` JSON
envelope to stdout. The example SHALL derive its output from the real producer
path at run time; it SHALL NOT copy a checked-in result fixture. The request
member inside its output SHALL be accepted by the public settlement-request
reader.

### What is reused from TL-9 and what FSL adds

FSL implements FSpec FR-176 rule AG-1 natively, on the planner and on the
analyze route, and the selected guarantee-powerset fixed point on the planner
route only. It holds no protocol-refinement or refinement-transfer algorithm
and adds none:

| Shape | Reused, as an input or a route | FSL addition |
| --- | --- | --- |
| Composition negotiation, `protocol-refinement`, `refinement-transfer` and `interface` when selected through analyze | FSpec FR-348's `composition` item, routed unchanged to a registered provider (FR-635, FR-1044); its result is read | the `premises` and `assumptions` members the request writer fills |
| Assume-guarantee discharge | FSpec FR-176 rule AG-1: scope, shared subject, weakening, fairness and the real-counterexample test | `planner` and the native composition backend (FR-1044) settle by it |
| Acyclic discharge order | FSpec FR-176 "Discharge fixed point": acyclic nodes discharge in topological order | `planner` discharges slots in that order |
| Fixed point over a cycle | FSpec FR-176's selected `filament.composition.guarantee-powerset/v1` rule and FR-492's exact component-guarantee result family | source selection and lock binding, synchronous subset iterations, exact predecessor-round assumptions, and iteration evidence |
| Protocol refinement and refinement transfer | FSpec FR-177 and FR-380 results, read as premise results | none |
| Fairness implication | FSpec FR-380 "Fairness implication" with FSpec FR-176 "Fairness"'s restriction (`weak` `each` never implies `weak` `whole`) | its application to each fairness premise, counting environment scheduling constraints as supplied |
| Premise transport and discharge record | none | the declaration, the four lists, the slots, admission, the discharge matching and the record |

### Discharge

`planner` discharges each slot by FSpec FR-489 "Implication": a supplied
guarantee discharges a `rely` or `liveness-dependency` slot only when its
request item's subject is the slot's peer subject, its claim node is the
peer guarantee clause, and its claim occurrence (origin role and ordinal) is
the occurrence in that peer guarantee's source-derived item key. Matching only
the node while changing the occurrence is insufficient. FR-363 gives it the
slot's form, its result is `proved`, and each of its fairness constraints is
implied by a `supplies` constraint. No other entailment is decided: a
different clause, a weaker claim, a guarantee of another kind, or a same-named
guarantee of another package leaves the slot undischarged. A
component-guarantee slot is
discharged by a `proved` result of that guarantee's item checked under
exactly its FR-176 assumption set (the peer guarantees its `rely` and
`depends` members name) or under a subset of it, none included (FSpec FR-176
"Filling a slot by weakening"); the set is part of its slot key as the member
`assumptions`, the strictly ascending `slots` indices of those peer
`component-guarantee` slots, empty where it assumes none and under every rule
but `assume-guarantee` (FSpec FR-491 "Assumption binding", FSpec FR-492
"Request"); the guarantee's own item carries no assumptions, and the premise
result's `assumptions_used`, absent meaning the empty set, names the set it
was made under. A `proved` result made under a subset of the key's
`assumptions` fills the slot and the record names that used set; one whose
`assumptions_used` is not a subset is refused at admission. A failed
component check leaves the slot undischarged; it settles the composition
`refuted` only by FSpec FR-176 "Failed component check". A discharge record that names an existing pool
entry over the right subject is used only after the same check; an
`inconclusive` referenced result discharges nothing.

### Cycles

This rule applies to planner settlement only. On the analyze route every cycle
settles `unsupported`, form `fixed-point`, whatever profile is selected
(FR-1044, FSpec FR-176 "Cycles on the analyze route").

For an acyclic declaration, each component-guarantee result SHALL retain
FR-492's exact source-derived assumption key. For every cyclic SCC in a
declaration, only the `assume-guarantee` rule with the exact selected and lock-bound
`filament.composition.guarantee-powerset/v1` profile SHALL enter fixed-point
settlement; any other rule, missing selection, or nonmatching body/lock
selection SHALL keep the existing `unsupported`, basis `unavailable`, and
`unsupported_projection`/`unsupported-requested-capability` result whose
`detail` names kind `composition`, form `fixed-point`, and the cycle's
guarantees in edge order. Each eligible SCC SHALL use its own powerset of that
SCC's qualified guarantee identities, ordered by subset, with the empty set as
bottom and the complete set as top.

For an eligible declaration, the planner SHALL condense the complete
component-guarantee dependency graph into strongly connected components
(SCCs), including acyclic singleton SCCs. It SHALL process SCCs dependency
first. Among ready independent SCCs it SHALL choose the ascending lexicographic
order of each SCC's strictly ascending component-guarantee slot vector. Each
group SHALL carry its zero-based `scc` marker in that complete order, its
`kind` (`cyclic` or `acyclic`), and its strictly ascending
`component_guarantees` slot vector. A self-edge is cyclic. Every component
guarantee slot SHALL occur in exactly one group.

For a cyclic group, the planner SHALL check every guarantee in a synchronous
round using only its source-authorized peers in this SCC that were proved in
the preceding local round. A request key SHALL retain the exact source-derived
indices of peers proved outside this SCC, and include only the current-SCC
peers proved before this round. A foreign peer, unauthorized peer or peer not
present in the preceding local round SHALL be refused `invalid_runtime_input`/
`invalid-value` at the first differing result entry. Results from the current
round SHALL NOT become assumptions until the next round. Only a `proved`
result SHALL add its guarantee to the next local set; after each round the set
SHALL be the prior local set union its proved results.

The planner result's existing composition `discharge` record SHALL carry the
exact `composition_profile` DefinitionRef and an `iterations` array containing
one group per SCC. Each group SHALL contain its marker, kind, slot vector, and
`rounds`. Each cyclic group's local rounds SHALL start at zero; each round
SHALL record the strictly ascending current-SCC slot indices proved before
that round as `assumptions`, and exactly one `{scc, slot, request, result}`
entry for each group slot in slot order. Each result request key SHALL carry
the exact outside-peer indices plus the intersection of the local proved set
and that guarantee's source-declared peers within the SCC. Round 0 has an empty
local `assumptions`; the final round is the equality round. The planner SHALL
derive each next set from checked results, never from a supplied set or
summary, and SHALL refuse omitted, duplicated, reordered or changed group,
round or result entries at the first differing location. An acyclic singleton
group SHALL contain one round numbered zero with empty local assumptions and
one result for its slot; its request SHALL retain the complete source-derived
assumption key. When the admitted source result carries FR-331's
`counterexamples` value, the iteration result SHALL retain that exact value
with its request and result so a refuted round preserves its counterexample.

The planner SHALL validate all member results in a cyclic round before
settlement. A valid `refuted` result whose counterexample is real (FSpec FR-176
"Failed component check") SHALL win over other valid outcomes, with the lowest
such slot supplying the counterexample; a valid `refuted` result whose
counterexample is not real SHALL add no guarantee, as an `inconclusive` result
does. Without a refutation,
the first `unsupported` or `incomplete` result by slot index SHALL supply its
typed outcome and cause, including cancellation. A premise result's cancellation SHALL
retain its typed incomplete outcome and cause; `max_steps` and `input_bytes`
are the only planner bounds, and `settle` takes no cancel parameter. Otherwise, only `proved` results
add guarantees. A cyclic group SHALL settle `proved` only when its local set
reaches all guarantees and an equality round confirms the least fixed point; a
stable proper subset after valid nonterminal results SHALL keep the existing
typed `unsupported` result. An acyclic singleton SHALL proceed only when its
result is `proved`; `unsupported`, `incomplete` or a premise result's cancellation retains its
typed outcome and cause, a real refutation settles `refuted`, and any other
non-proved result settles `inconclusive`/`premise-unproved` at that slot. Every terminal outcome stops
later groups. Malformed evidence, applicable item limits, and exhaustion of
`planner.max_steps` SHALL retain FSpec FR-489 and FR-492 precedence and typed
outcomes; a stable subset SHALL NOT overwrite them. An analyze item under
`protocol-refinement`, `refinement-transfer` or `interface` SHALL remain the
separate FR-348 provider route, and an `assume-guarantee` analyze item is
settled by FR-1044's native composition backend, where every cycle is
`unsupported`: this planner-local profile does not replace or add an analyze
result family. A declaration that is not well formed
keeps its located refusal, distinct from these outcomes, and other package
items settle unchanged.

### Settlement and outcomes

After cycle-eligibility handling, the planner SHALL decide FSpec FR-176
"Scope" before it reads any slot: a guarantee item that is not a
`temporal-satisfaction` formula item under the infinite-trace profile
(`reason` `item-kind`, which also covers an edge that would join two
profiles, since one of its ends is such an item), an edge whose ends are not
one shared subject (`subject`), and an edge whose bounded peer has another
extent record (`extent`) settle `unsupported` with that section's diagnostic. It decides one shared subject from the
model packages each premise subject reads, the effective precondition and
postcondition of each operation, and the request's `documents` digests
(FSpec FR-492 admission step 8), never from the native subject key alone.
After the scope answer, and before slots or fixed-point iterations, the
planner SHALL decide an interface mismatch by FSpec FR-492 "Interface
mismatch", from the declaration alone and never from a supplied result. The
order is reason-major: every `absent` mismatch over the `rely` and
`liveness-dependency` slots in ascending slot order, and only when there is none
every `weaker` mismatch over the same slots in the same order. The first mismatch
found SHALL settle the item `refuted`, basis `decisive-counterexample`, with
`mismatch` `{component, interface, premise, reason}`, no cause, certification or
conclusion, and, when the step limit suffices, `slots` the complete slot outcome
list in slot order; a mismatch relaxes no limit, so an exhausted step limit settles
`incomplete` naming `max_steps` with the slots read so far and no `mismatch`. A declared
interface that is present and not weaker, whose premise a supplied result does
not discharge (absent, `tested`, `inconclusive`, another subject, kind or
clause, or not `proved`), is never a mismatch. The `weaker` test reads the
conclusion fairness, `supplies` and environment scheduling constraints, under
FSpec FR-176 "Fairness".
An eligible cyclic item then validates its fixed-point iteration evidence
after the interface-mismatch decision and before deciding its stable-set
outcome. The item otherwise settles by FSpec FR-492 "Decision order", writing FSpec FR-489's
premise discharge record in FSpec FR-492's `discharge` shape: `rule`, `run`
(the content digest of the settlement request's canonical RFC 8785 bytes),
`order`, `fairness`, `environment`, and per slot the discharging pool entry or
supplied constraint, the subject, the relation (`identity`,
`fairness-implication` or `assumption`), its certification and extent, with
`assumptions`, `assumptions_used`, `premise`, `documents` and `certificate` on
a `component-guarantee` entry and `by.slot` with `by.guarantee` on a `rely` or
`liveness-dependency` entry. A `component-guarantee` slot whose valid result is
`refuted` with a real counterexample settles the item `refuted`, the lowest
such slot supplying the counterexample, before the first-slot rule. A `proved`
composition carries certification `uncertified`, or `trusted` when a deciding
premise is `trusted`: no checker re-derives its discharge record (FR-1051), so
the planner's fold never yields `certified`. An environment record is an
assumption: it neither raises nor lowers the composition's certification
(FSpec FR-489 "Certification of the composition"). The planner result states
that the verdict is conditional on the environment records it used, in its
`conditional_on` member, and its `discharge.environment` names each record
with the content digest of its canonical RFC 8785 bytes. A premise
discharged by a `trusted` plugin result settles `proved` with certification
`trusted`; a `rely` or liveness-dependency premise whose only discharger is
an environment record is `inconclusive`, `premise-unproved` with `result`
`assumption`, while an `environment` premise itself settles `supplied` and
is listed as an assumption. Unmet premise, trusted
assumption, declared interface mismatch, unsupported rule, cycle, failed check
and exhausted budget keep their distinct outcomes, trust basis and extent; the request's unrelated supported
claims settle unchanged. Backend execution stays with the TL-9 providers,
and Quoin consumes the result without validating the theorem anew.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-530-AC-1 | Compiling, emitting and reading back a `composition-decl` keeps the component subjects, the rule and the `environment`, `relies`, `liveness_dependencies` and `fairness` lists separate, with each slot's source span its member; a Boolean success flag in place of the slots is refused `invalid_runtime_input`/`wrong-value-kind`. | Test (TC-1330) |
| FR-530-AC-2 | The discharge record names, for each slot, its discharger; a supplied guarantee over another subject, the same peer node with a different claim occurrence role or ordinal, a weaker clause, a guarantee of another kind and a same-named guarantee of another package each leave the slot undischarged and, the declared interface being present and not weaker, the item `inconclusive`, `premise-unproved`, naming it and never `refuted`. Under `assume-guarantee`, a dependency whose peer has its own `component-guarantee` slot is discharged by that slot's result alone: a `discharges` entry naming any such supplied guarantee is refused `invalid_runtime_input`/`invalid-value` at that entry (AC-22), and the peer slot unproved leaves the item `inconclusive`, `premise-unproved`, naming the peer slot and never `refuted`. | Test (TC-1330) |
| FR-530-AC-3 | A `Producer`/`Consumer` fixture whose relies, dependencies and fairness are each discharged settles `proved`, `decisive-witness`, under `assume-guarantee` with the discharge record. | Test (TC-1330) |
| FR-530-AC-4 | A mutual liveness dependency in a well-formed declaration under each of the four rules that is not eligible under FR-176 (no exact selected and lock-bound profile, or a rule other than `assume-guarantee`) settles the composition item `unsupported`, basis `unavailable`, `unsupported_projection`/`unsupported-requested-capability` naming the kind `composition`, the form `fixed-point` and both guarantees in edge order, before any slot is read and before any planner or provider settlement runs, with or without a registered provider; no guarantee of the pair is used as an assumption and no pool, discharge entry or provider result makes it `proved`. | Test (TC-1330) |
| FR-530-AC-5 | **Withdrawn (QSL-2739).** The criterion settled a mutual dependency under a profile declaring FR-176's lattice with a `fixed-point` slot; FSpec FR-489 then defined no way to select that lattice. The successor behavior is specified by FR-530-AC-11 to AC-13. | Withdrawn |
| FR-530-AC-6 | A `trusted` plugin discharger, an assumption-only premise, an unsupported rule (`interface` with no composition-capable backend), a failed component check whose counterexample is not real (a liveness lasso that does not satisfy a supplied constraint) and an exhausted `max_steps` settle `proved`/`trusted`, `inconclusive`/`premise-unproved`, `unsupported`, `inconclusive`/`premise-unproved` and `incomplete`, each with its own trust basis and extent. The assumption-only premise is a dependency whose peer has no own `component-guarantee` slot; beside a peer's own proved slot an environment record is no premise and the item proves. | Test (TC-1330) |
| FR-530-AC-7 | A discharge record naming no pool entry, or a pool entry over another subject, is refused `invalid_runtime_input`/`invalid-value` at the record; one naming an `inconclusive` result discharges nothing. Where the slot's peer has its own `component-guarantee` slot, the named entry is that slot's own result (AC-22), and an `inconclusive` one leaves the item `inconclusive`, `premise-unproved`, naming the peer slot. | Test (TC-1330) |
| FR-530-AC-8 | Admission refuses a forged or reordered slot and a premise result whose obligation identity, computed with the slot's declaration-derived `assumptions`, is not its slot's; an unrelated supported item of the same package settles unchanged in every case. | Test (TC-1330) |
| FR-530-AC-9 | A composition whose `rely` slot names a peer clause that no declared `guarantee` covers, and one whose peer guarantee is conditional on a fairness constraint no `supplies` constraint implies, settle `refuted`, `decisive-counterexample`, with `mismatch` `{component, interface, premise, reason}` naming the peer component, its clause node, the slot and `absent` or `weaker`, no `cause`, certification or conclusion, and, when the step limit suffices, `slots` listing every slot outcome in slot order (an exhausted `max_steps` settles `incomplete` instead). A `weaker` mismatch at slot 3 and an `absent` one at slot 4 settle with the slot 4 `absent` mismatch; two `absent` slots, the lower; a supplied result that is absent, `tested`, `inconclusive`, over another subject or of another clause, with the interface declared and not weaker, settles `inconclusive`, `premise-unproved`, never `refuted`. | Test (TC-1330) |
| FR-530-AC-10 | A `component-guarantee` slot key carries `assumptions`, the strictly ascending peer slot indices from the declaration (empty under every rule but `assume-guarantee`), and a premise result whose request is another guarantee's item is refused `invalid_runtime_input`/`invalid-value` at `/slots/<i>/result`; a `proved` result of the same guarantee made under no assumptions, or under a subset of the key's `assumptions`, fills the slot by weakening and the record names that used set, while an `assumptions_used` that names a peer outside the key is refused at `/slots/<i>/result/assumptions_used`, and a `refuted` or `inconclusive` result with no `assumptions_used` for a slot keyed `[0]` never settles that slot `proved` and keeps its own value as the slot outcome. | Test (TC-1330) |
| FR-530-AC-11 | A source `compose` declaration whose `using` alias selects `filament.composition.guarantee-powerset/v1` retains that exact DefinitionRef in the checked composition body and exactly one matching `composition_profile` lock selection; no selection emits null and authorizes no cycle, while a missing alias, wrong selection role, absent lock row, or mismatched body/lock identity cannot authorize fixed-point settlement. | Test (TC-1330) |
| FR-530-AC-12 | For each selected cyclic assume-guarantee composition, the existing composition `discharge` record carries the exact profile DefinitionRef and one dependency-first group per SCC, including acyclic singleton groups, with deterministic lexicographic slot-vector tie-breaking. Each cyclic group records its local zero-based rounds and exact prior-round local assumption set; each result entry names its `scc` and slot. Request keys retain already-proved source-authorized peers outside the SCC and only prior-round proved peers inside it. Refuted evidence retains its exact FR-331 `counterexamples` value. Acyclic singleton groups have one round with empty local assumptions and retain the complete exact source-derived key. The planner derives sets and group order from the declaration and checked results, not caller summaries; malformed or changed group, round, slot or request evidence is refused at the first differing entry. | Test (TC-1330) |
| FR-530-AC-13 | Each cyclic SCC settles `proved` only after all its guarantees enter the local set and the following equality round confirms the least fixed point; a stable proper subset after valid nonterminal results remains `unsupported`. The planner validates the complete cyclic round before settlement; any valid refutation whose counterexample is real wins, with the lowest such slot supplying its counterexample, and a refutation whose counterexample is not real adds no guarantee. Without refutation the first typed `unsupported`/`incomplete` outcome by slot wins; a premise result's cancellation retains its typed incomplete result. An acyclic singleton proceeds only when proved; unsupported/incomplete or a premise result's cancellation retains its type, a real refutation settles refuted, and every other non-proved result settles inconclusive at that slot. Terminal outcomes stop later SCC groups. Applicable limits and malformed evidence retain FR-489/FR-492 precedence. | Test (TC-1330) |
| FR-530-AC-14 | The Rust Producer/Consumer example emits a `quire.planner-result/v1` document from the real planner path. Its `request` is the complete admitted `filament.planner-settlement/v1` input, and its `result` is the unchanged `filament.planner-result/v1` output from that settlement, including the complete producing request equal to the outer `request`; the request re-admits through the public planner reader, and no copied result fixture is used. | Test |
| FR-530-AC-15 | The complete request value is its semantic identity: canonical RFC 8785 bytes compare equal regardless of JSON object-member order, and changing any request member or value changes the comparison result. The envelope reader accepts exactly the three declared members and rejects a missing or extra member, wrong format, or request/result object with the wrong FSpec format. | Test |
| FR-530-AC-16 | Each `by.guarantee` index in the result resolves to exactly one `request.guarantees` array entry and matches FR-492's selected slot-to-guarantee discharge for the paired request; a missing, out-of-range, duplicate-for-slot, alternate in-range, or slot-mismatched reference is rejected before persistence. The consumer checks the retained request/result binding without settling the composition again. | Test |
| FR-530-AC-17 | Comparing a retained pair's complete request with an equal current request by canonical bytes yields current evidence; differing bytes yield stale/invalidated evidence, never a refutation, while preserving the stored result value, cause, trust, certification, fairness, extent and bounds. An unavailable current request remains unavailable and is not inferred stale or refuted. | Test |
| FR-530-AC-18 | Pair emission and read-back preserve each existing planner outcome and its original fields, including proved/trusted or certified, refuted with its counterexample, unsupported, incomplete, inconclusive, and bounded extent. The paired request retains each complete failed premise result. Pairing does not promote or demote trust or change an outcome. | Test |
| FR-530-AC-19 | A `compose` declaration with no `guarantee` member refuses `invalid_model_binding`/`malformed-declaration` at the declaration, and one that declares one `guarantee` twice refuses `invalid_model_binding`/`conflicting-binding` naming both members, under each of the four rules, at S3 and on read-back; no item or slot is derived. | Test (TC-3308) |
| FR-530-AC-20 | A planner request whose two components select one model package, add no operation contract and whose `documents` give their snapshot and universe digests settles by rule AG-1; the same request with a component that adds a `pre` clause to a model operation, one whose snapshot digest differs under the same reference label, one whose guarantee is a counted-window item, and one whose bounded peer has an extent record that differs in one bound each settle `unsupported`, form `assume-guarantee`, `reason` `subject`, `subject`, `item-kind` and `extent`, before any slot is read, although the first two have equal native subject keys. | Test (TC-3308) |
| FR-530-AC-21 | In an acyclic `assume-guarantee` request, a slot-0 safety result `refuted` by a reachable state that replays on the shared subject, with slot 1 `inconclusive`, settles `refuted`, `decisive-counterexample`, with slot 0's counterexample, no `mismatch` and no `cause`; with slot 0 instead the liveness guarantee `eventually holds(c.value = 3)` under no fairness, its item selecting `stutter_closure` (FSpec FR-364) and refuted by a lasso whose loop is the one-step closure stutter, it settles `inconclusive`, `premise-unproved` naming slot 0 with `result` `refuted`. | Test (TC-3308) |
| FR-530-AC-22 | A `proved` `assume-guarantee` planner result carries `discharge` with `rule`, `run.digest` equal to the content digest of the request's canonical RFC 8785 bytes, `order`, `fairness` listing every `supplies` and environment scheduling constraint, `environment`, per component entry `assumptions`, `assumptions_used`, `premise`, `documents` and `certificate`, and per `rely` entry `by.slot` and `by.guarantee`; with every premise `certified` its certification is `uncertified`, and with an `environment` record also used it stays `uncertified` and that record appears in `discharge.environment` with its digest and in `conditional_on`. A `discharges` entry selecting a pool entry that is not the peer slot's own result is refused `invalid-value` at that entry. | Test (TC-3308) |
| FR-530-AC-23 | A peer guarantee conditional on (`weak`, `Op`, `whole`) with only (`weak`, `Op`, `each`) supplied settles the composition `refuted` with a `weaker` mismatch; adding an `environment` scheduling constraint (`strong`, `Op`, `each`) removes the mismatch and lists that constraint in the record's `fairness`. | Test (TC-3308) |
| FR-530-AC-24 | In a selected powerset cycle, a round-0 `refuted` result whose lasso does not satisfy a supplied fairness constraint adds no guarantee and the rounds continue, so a guarantee that holds only under its peer's progress is proved in a later round; a round-0 `refuted` safety result that replays on the shared subject settles the composition `refuted`. | Test (TC-3308) |
| FR-530-AC-25 | The Rust Producer/Consumer example's no-argument invocation still emits its genuine `quire.planner-result/v1` pair. With sole argument `--verify`, it reads the complete envelope from stdin and emits exactly `{"format":"quire.planner-admission/v1","pair":<unchanged input pair>}` only after the example's real `validate_pair` path admits it through `PlannerResultPair::read` and `admit_request` with the actual Producer/Consumer context. Invalid or mismatched pairs, including forged in-range discharge links, exit nonzero and emit no success receipt; unknown or additional arguments are refused. | Test |

## Dependencies

- FSpec FR-331 (the `assumptions` member, the `interface-mismatch` counterexample
  and the producer-only `provider-answer-unconfirmed` cause); FR-1044 owns their
  analyze route.
- FSpec FR-001 (source selection), FR-176 (fixed-point rule), FR-322
  (checked-package body and lock binding), FR-489, FR-491 and FR-492 (with
  their TC-207, TC-983, TC-985 and TC-986);
  FSpec FR-348, FR-176, FR-177 and FR-380, reused as the table above states.
- [FR-259](./FR-259-encode-identities-and-read-json-through-filament-canonical-at-any-depth.md):
  canonical request bytes for semantic equality comparisons.
- [FR-529](FR-529-settle-a-temporal-guarantee-of-implementation-rust-natively.md):
  the `planner` module, its input type and the closed causes.
- This requirement adds no parallel evidence store and no theorem import.

## References

- Linear QSL-1542; TL-9.

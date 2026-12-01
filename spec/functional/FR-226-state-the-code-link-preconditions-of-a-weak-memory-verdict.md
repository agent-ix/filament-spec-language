---
id: FR-226
title: "State the code-link preconditions of a memory-model verdict and route by resolved model"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-025
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-025
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-017
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-075
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-219
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-220
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-224
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-353
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-439
    type: depends_on
---
# FR-226: State the code-link preconditions of a memory-model verdict and route by resolved model

## Description

A proof under resolved model `M` transfers to concurrent code only under the
preconditions MX-1 to MX-4 below, which FSL states as preconditions of the
code claim (ADR-025 §8). For an item resolved to `ra`, EN-1's pre-check SHALL
warn of each load-buffering shape of its subject (ADR-025 MX-4). EN-1's
provider manifest SHALL advertise the
memory models it decides, and FSL's `route` candidate step (FR-075) SHALL
give an item over a subject with a weak `parallel` only candidates that
advertise its resolved model (ADR-025 MX-7).

## Use case

A verification operator has proved a claim under `ra` and wants to rely on
it for their Rust code. They read which conditions the code must meet: one
atomic access per attempted operation, at least the declared ordering, race
freedom for plain fields, and a target that compiles RC11 soundly. The
item's terminal record warns them where a relaxed load followed by a store
needs a target that excludes load buffering, once the request has decided
which locations are shared.

## Inputs

- The checked protocol clause with its classified accesses (FR-220) and
  source defaults (FR-219).
- The item's resolved memory model (ADR-025 MM-2) and EN-1's instantiated
  footprints with the shared locations they decide (ADR-025 MA-1).
- The registered backends and their FSpec FR-290 provider manifests
  (FR-075).

## Outputs

- For an item resolved to `ra`, the warning
  `memory.load-buffering-shape{load, store}` on the item's FR-331 terminal
  record, naming the load and the store.
- EN-1's provider manifest entry carrying `memory_models` `sc`, `tso` and
  `ra` (FSpec FR-331).
- The candidate set of an item over a subject with a weak `parallel`.

## Preconditions

A code claim inherited from a verdict under resolved model `M`, read through
the abstraction relation (FSpec FR-353, ADR-017 AR-2), holds when all of the
following hold, together with the per-function proofs of each bound
function against its operation's contract (ADR-017 AR-5):

- **MX-1 Threads.** Each branch of a weak `parallel` runs as one thread
  whose program order follows the branch's causal order; entering the
  `parallel` and its `join` are thread spawn and join; a channel's `send` and
  `receive` synchronise as a release and an acquire.
- **MX-2 Locations.** Each shared location with an atomic access binds to a
  Rust atomic of a width that holds the field's domain; each shared location
  whose accesses are all non-atomic binds to plain state; a location with
  both binds to an atomic whose non-atomic accesses are `unsafe` non-atomic
  reads and writes; each branch-local location binds to state only its own
  thread accesses.
- **MX-3 Accesses.** The function bound to an attempted operation performs,
  on shared locations, exactly the one access its classification gives: a
  load, a store, or one RMW instruction. An atomic access's ordering is at
  least the declared ordering in C11's order. A `fence` control binds to a
  `std::sync::atomic::fence` with at least its ordering.
- **MX-4 Per model.** Under `sc`, every attempted operation that touches a
  shared location runs atomically with respect to every other branch: one
  `SeqCst` access, or a critical section under one lock guarding every
  shared location it touches. Under `tso`, the target is x86-64 with the
  standard C11-to-x86 mapping, every atomic shared load is at least
  `acquire` and every atomic shared store at least `release`; non-atomic
  shared accesses are covered by the race-freedom item below. Under `ra`, the target has a
  compilation scheme sound for RC11, and a branch with a load-buffering
  shape also needs a target whose compiled code excludes load buffering.
  Under either weak model with a non-atomic access, the subject's
  race-freedom item (FR-224) is proved.

## Behavior

- When an item's resolved model is `ra` and a branch of a `parallel` has a
  `relaxed` or non-atomic load followed in program order by a store to
  another shared location, with no `acquire` or `seq_cst` load and no
  `acquire` fence between them, EN-1's pre-check SHALL add one
  `memory.load-buffering-shape{load, store}` warning, naming the load and the
  store, to the `warnings` of the item's FR-331 terminal record for each
  distinct (load, store) shape.
- The warning SHALL be outside the counterexample, its replay identity and
  the obligation identity, and SHALL change no verdict, as FR-133 states of
  its hint.
- EN-1 SHALL add no such warning to an item resolved to `sc` or `tso`.

EN-1 SHALL classify each concrete application for the warning by its shared
pre/post values, as [FSpec FR-439](ix://agent-ix/filament-specification/FR-439)
specifies. An RMW whose shared location is unchanged in its
post-state is a load with the read part of its ordering (ADR-025 MA-5),
even if a branch-local register or result changes: `relaxed`, `release`
and an absent ordering read as `relaxed`; `acquire` and `acq_rel` as
`acquire`; `seq_cst` as `seq_cst`. The relaxed case can start a pair; the
acquiring cases clear pending loads on their application alternative.
A writing RMW remains one atomic RMW, neither endpoint nor the warning's
acquire-load barrier.

The pre-check SHALL retain concrete successor alternatives before classifying
the application's shared access, even if they have one transition identity. It SHALL
unite pending loads from those alternatives, preserving a writing
alternative's pending loads when a no-write alternative acquires. Source
and checked-package subjects SHALL use the same observation and domain
selection with bounded application results; potential footprints alone do
not decide whether a shared value changes. Only enabled application
footprints at that observation establish sharing (FR-220-AC-11); a
disabled writer contributes no shared location or warning eligibility.
Potential footprints reserve backing only. This pre-check adds no
reachable-state exploration. When classification stops on a budget or
refusal, EN-1 SHALL retain the existing stop outcome rather than report a
successful empty-warning pre-check.

The pair's program order SHALL remain within one thread. A parent's load
does not pair with a child branch's store, nor do sibling branches supply
each other's endpoints. A parent retains its own pending loads across a
nested parallel, and its own later store can complete the pair.

The terminal conversion and outcome JSON writer SHALL retain the exact
warning transition identities from the settled model-check record. Their
shared warning reader SHALL refuse a missing endpoint, an unknown member,
or an endpoint that is not a transition identity
([FSpec FR-331-AC-31](ix://agent-ix/filament-specification/FR-331)).
Existing cross-check warnings remain beside the transferred warnings.

Note. Which locations are shared is decided only at request time (ADR-025
MA-1), so EN-1's pre-check, not S3, reports the shape; a shared location
exists only in a weak `parallel`, and the load-buffering condition of MX-4
applies only under `ra`.

- EN-1's provider manifest descriptor SHALL carry the `memory_models` member
  (FSpec FR-331) listing `sc`, `tso` and `ra` by the names of the `memory`
  clause.
- The `route` candidate step SHALL include in the candidate set of an item
  over a subject with a weak `parallel` only backends whose manifest
  advertises the subject's resolved model (a descriptor with no
  `memory_models` advertises `sc` only), and SHALL write the request with
  the resolved model unchanged.
- When no backend advertises the resolved model, the `route` candidate
  step SHALL give the item an empty candidate set, and the item is written
  like any other with an empty set (FR-075).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-226-AC-1 | For a request resolved to `ra` over a package with branch `t` (`r1 := x (relaxed); y := 1 (relaxed)`) and branch `s` (`y := 0 (relaxed); x := 1 (relaxed)`), which makes `x` and `y` shared, EN-1's pre-check puts one `memory.load-buffering-shape{load, store}` warning naming both `t` attempts in the item's terminal record `warnings`, and the record's value, label, basis, counterexample and obligation identity equal those of the same request settled without the warning. With the load `acquire`, or an `acquire` fence between the two, no warning is reported. A load followed by a store to the same location reports none; neither does a variant whose load is of a location only `t` accesses, nor one whose store is to a location only `t` accesses. The same package resolved to `sc` or `tso` reports none. | Test (TC-671) |
| FR-226-AC-2 | EN-1's registered provider manifest descriptor carries `memory_models` `sc`, `tso` and `ra` (FSpec FR-331-AC-30); a descriptor without the member advertises `sc` only. | Test (TC-671) |
| FR-226-AC-3 | With EN-1 and a test candidate whose manifest advertises only `sc`, an item over `SB` resolved to `tso` has the candidate set `{EN-1}`. With the test candidate alone, the item's candidate set is empty, and the `sc` request over `SB` has the candidate set `{test candidate}`. A test candidate whose descriptor has no `memory_models` is a candidate for the `sc` request over `SB` and for no `tso` or `ra` request. | Test (TC-671) |
| FR-226-AC-4 | For both source and checked-package subjects, TC-671's effective-access cases yield exactly their named warning pairs: an unchanged shared RMW acts as a relaxed Load endpoint for written `relaxed`, `release` or no ordering and an acquire/seq_cst Load barrier for written `acquire`, `acq_rel` or `seq_cst`; a writing RMW is neither endpoint nor acquire-Load barrier. Writing/no-write successors under one transition identity remain alternatives until after effective classification. A branch-local change does not count as a shared write. A disabled writer in another branch contributes no enabled shared footprint, so its potential backing alone cannot make a local load/store pair warning-eligible. | Test |
| FR-226-AC-5 | A load in a parent branch pairs with the parent's own later store after a nested parallel, but not with a child's store; a load and store in sibling branches form no pair. | Test |
| FR-226-AC-6 | The same settled record converted through `ModelCheckRecord::to_terminal` and `OutcomeItem::from_terminal` writes its exact load-buffering warnings in terminal JSON, with the same value, proof basis and counterexample and no warning added under `sc` or `tso`. The shared warning reader admits the two transition identities and refuses a missing endpoint, unknown member or malformed endpoint; existing cross-check warnings remain preserved. | Test |

## Dependencies

- ADR-025 §8 MX-1 to MX-7; ADR-017 AR-2, AR-5.
- [FR-075](FR-075-compute-candidates-from-registered-backends.md)
  (candidates and manifests), FR-219, FR-220, FR-224.
- FSpec owns the provider manifest's memory-model member and the warning's
  wire form (FSpec FR-331) and the routing by
  resolved model (FSpec FR-439, FR-290) and the abstraction relation (FSpec
  FR-353).

## References

- Owning ticket: Linear QSL-372. FSpec half: FSpec FR-439 (Linear STD-138).

## Proposed amendment: producer contexts (not accepted)

**Status: PROPOSAL FOR REVIEW; NOT ACCEPTED; NOT IMPLEMENTED.** The Behavior
and Acceptance Criteria above remain the current contract. The proposed text
and proposed criteria below have no adopted normative force. A policy decision
and a demonstrated implementation design are both outstanding. This proposal
does not close the current implementation gaps or authorize diagnostic execution.

### Conflict and proposed replacement

The current Behavior states exactly: **“This pre-check adds no
reachable-state exploration.”** An early terminal result can precede every
protocol transition that produces a prior binder or historical send frame.
Retaining the transitions of that result cannot supply the missing context.
Conversely, an independent ordinary runtime sweep cannot replace the structural
warning walk: a rejected attempt blocks runtime continuation, but contributes no
barrier to the warning walk's pending loads and following structural sibling.

The proposal replaces only the quoted prohibition with the following bounded
permission and obligations, if accepted. The other current obligations and all
current effective-access fixture expectations remain in force.

> **PROPOSED replacement, not accepted:** EN-1 may generate diagnostic producer
> contexts independently of the item's verdict exploration. This permission
> includes bounded context exploration that the current prohibition excludes.
> EN-1 SHALL use the contexts only to classify native applications for the
> existing structural warning walk. EN-1 SHALL NOT select warning endpoints
> solely from runtime-reachable transitions. EN-1 SHALL generate every binding
> value through the native evaluator for the subject's admitted route.
> EN-1 SHALL retain a historical sender's context as data at its producer
> transition. A consumer SHALL read that retained data without reconstructing
> the sender's history through another search.

The proposed permission is for a new diagnostic relation, not an assertion that
an existing native reachability function implements it. An ordinary sweep, a
current-send-binder join and an independent union of sender values each fail
one or more obligations below.

### Proposed context and continuation contract

The following statements are proposed obligations only.

- EN-1 SHALL evaluate each diagnostic application at the pre-check's supplied
  model observation, using that application's actual selected-contract result
  and post-state. A diagnostic context edge SHALL retain its observation
  authority and complete readable binder projection. A post-state used to
  classify a concrete effect SHALL NOT silently become the observation of
  the next static node.
- A diagnostic binding SHALL retain its native producer node, typed value,
  instance-start provenance and inherited binding lineage. A diagnostic send
  SHALL retain the producer context associated with its admitted payload.
  A diagnostic receive SHALL bind exactly the payload of the send its `of`
  names, with that send's retained context. EN-1 SHALL NOT range an independent
  receive domain to supply that payload.
- A context alternative SHALL keep jointly produced ancestors together.
  Fork inheritance and all-join projection SHALL follow the checked native
  binder scope. Frozen captures SHALL keep their source-order values from
  their own instance start. EN-1 SHALL NOT combine contexts from different
  activations merely because their values or reusable ordinals are equal.
- EN-1 SHALL distinguish a visible current send binding from an older queued
  occurrence. Equal payloads SHALL NOT establish occurrence equality.
  EN-1 SHALL NOT invent a runtime occurrence ordinal to fill unavailable
  history. Native message and delivery identities, where present, SHALL be
  copied from the producer transition. Internal diagnostic evidence references
  SHALL NOT be published as new canonical runtime identities.
- When complete native evaluation proves that a node admits no application,
  the warning walk SHALL retain its incoming pending loads for the following
  structural sibling. The node contributes no access, result or barrier.
  A following node that reads no binding from that empty producer SHALL remain
  eligible for classification from its own complete dependencies. A following
  node that requires that producer's result SHALL receive no fabricated value.
- EN-1 SHALL distinguish an exhaustively established empty relation from an
  unavailable or stopped relation. An unavailable context SHALL NOT be read as
  True, False, an empty successful classification, a new unsupported-protocol
  policy or an internal invariant failure. A genuine empty relation is
  established only after all relevant native alternatives finish within their
  limits; it is not established by absence from a proof search prefix.
  An unavailable context remains unresolved diagnostic work. Before terminal
  settlement, EN-1 SHALL obtain its native producer evidence or propagate an
  actual existing typed stop encountered while obtaining it. Absence alone
  SHALL NOT introduce a new terminal outcome or refusal policy.
- EN-1 SHALL retain each admitted concrete successor effect until after its
  shared pre/post classification. Enabled application footprints alone SHALL
  establish sharing. Potential footprints SHALL reserve backing only.
  An uncertain writer SHALL NOT create another branch's load endpoint or
  acquire barrier.
- A queued message and each duplicate delivery SHALL retain the same sender
  evidence while either can be consumed. Rebinding a visible slot SHALL NOT
  replace the evidence of an older queued entry. EN-1 SHALL release evidence
  after its last binding, queue, active context or report consumer releases
  it. A request-level owner SHALL account for shared evidence once and for
  each retained reference. These lifetimes SHALL NOT add historical members
  to native state keys or change transition, replay or obligation identities.

The source route uses checked bodies and the native model evaluator. The
strict-package route uses admitted slot and binder identities, admitted model
observation and explicit reference provenance; it has no source fallback.
Source activation and source/package ordered origin captures have native
production sites. Package bytes also expose `ClauseActivation::Each`, but the
current package runtime program does not retain activation or its binder slot.
The package program's control conversion also falls back to `Unsupported` for
`Event`, `Effect` and `Commit`. These are unresolved route gaps, not evidence
that admitted package activation or prior-event controls are outside this work.
The design and implementation must reconcile the actual admitted and
advertised capabilities with the full source/strict-package context contract.
This proposal waives no activation, capture or prior-event control and adds no
unsupported-protocol policy; substituting a prior attempt merely to avoid a
prior-event route gap does not satisfy the proposed prior-event criterion.

### Proposed accounting and terminal behavior

`CandidateCount` counts candidates of one expansion under
`expansion.max_candidates`; it is not a cumulative retained-evidence allowance.
The analysis item's retained owner is `analysis.retained_bytes`. The existing
static warning interface receives neither that owner nor a historical context
ledger. Extending that interface and its typed settlement result is a design
obligation of this proposal, not a capability claimed to exist already.

- Within one diagnostic expansion, EN-1 SHALL charge candidate enumeration,
  context extension and deduplication trials before retaining their results
  against the same `CandidateCount`. EN-1 SHALL NOT reset that counter for
  each branch, tuple or dependency of that expansion.
- Across the diagnostic operation, EN-1 SHALL charge work and poll cancellation
  through the request's existing meter and cancellation ownership. EN-1 SHALL
  charge retained contexts, queued evidence, indexes and references against
  the same item's `analysis.retained_bytes` allowance before allocation.
  EN-1 SHALL NOT substitute a guessed context-count or history-depth cap.
- A stopped diagnostic operation SHALL return its existing typed cause and
  limit without publishing a partial successful warning set. Candidate,
  evaluation, cancellation and retained-byte stops SHALL retain their actual
  owners; the retained-byte stop SHALL NOT be relabelled `MaxCandidates` or
  an invariant failure. Native evaluator refusal or undefined outcomes SHALL
  retain their native typed interpretation rather than acquire a truth value.
- Completed diagnostics SHALL preserve the settled verdict, label, basis,
  counterexample and obligation identity. Diagnostic generation SHALL remain
  independent of early Refuted or Inconclusive settlement. A diagnostic stop
  SHALL use the item's existing stop/refusal settlement rules, with its exact
  cause and limit, instead of the late-warning adapter's internal-fault
  fallback. This can stop an item whose proof candidate alone fitted its
  allowance; acceptance of that additional bounded work is part of this policy
  proposal. The late-warning interface SHALL distinguish that stop from an
  exhaustively empty warning set.

The existing `load_buffering_warnings` late-settlement interface currently
returns a warning vector or `Option<ExpansionStop>` and maps a diagnostic error
after an explored result to failure. That result cannot represent every owner
above without an explicit typed bridge. This proposal does not assert that the
bridge, complete occurrence-compatibility relation, termination argument or
bound-preserving structural context generator has been established. Those are
required implementation-design work after the policy decision.

### Proposed acceptance controls (not accepted or executed)

The identifiers below are draft additions, not replacements for FR-226-AC-1
through FR-226-AC-6. No ignored or deliberately failing tests are introduced by
this proposal. Every future executable test must assert the named native route
and criterion rather than derive its expected answer from the producer.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-226-AC-7 | **PROPOSED, NOT ACCEPTED:** On source and strictly admitted package routes, a prior event constrained to true admits the later writer constrained by that binder; its false control admits none. A prior actual operation-result binder has the same correlation, while an unread result-free binder remains admitted without a fabricated result. Both routes retain exact Enabled sharing and warning pairs. | Test |
| FR-226-AC-8 | **PROPOSED, NOT ACCEPTED:** With ancestors constrained by `b = a`, the later constraint `a and not b` admits no writer and the `a = b` control admits the expected writer. Separate true/false scalar domains do not permit recombination into an incompatible joint frame. | Test |
| FR-226-AC-9 | **PROPOSED, NOT ACCEPTED:** Ordered frozen captures retain a later capture's dependence on the earlier value through fork/all-join and subsequent model mutation. Activation guards and trigger-dependent captures never join across instance starts or reused instance ordinals, including admitted package forms. Strict-package captures preserve admitted binder/reference provenance. Actual admitted and advertised package activation capabilities are reconciled explicitly; ignoring an exposed activation or adding a new unsupported policy does not satisfy this control. Every supported fixture admits before its sharing or warnings are checked. | Test |
| FR-226-AC-10 | **PROPOSED, NOT ACCEPTED:** A named send admitting only true supplies true to its unconstrained receive: downstream `sent and not received` admits no writer and `sent and received` admits the expected writer. Another send of false on the same channel cannot supply the named receive. Sender and receiver constraints over a shared prior binder retain the same correlated ancestor on both routes. | Test |
| FR-226-AC-11 | **PROPOSED, NOT ACCEPTED:** A repeated sender may leave an older payload opposite to its visible current binding, and the receiver may consume that older native occurrence. Maximum-zero and one-occurrence controls cannot invent a second occurrence. Equal-valued occurrences, re-forked paths and reused instance ordinals do not join different origin histories. Duplicate deliveries retain their sender evidence; loss, receipt and finish release it after its last consumer. Native runtime keys and replay identities remain equal to their uninstrumented controls. | Test |
| FR-226-AC-12 | **PROPOSED, NOT ACCEPTED:** Initial Refuted and early Inconclusive results retain the exact later structural warning pairs of their completed diagnostic control. For `Lx; F; Sy`, rejecting every no-write acquire application of `F` preserves `(Lx, Sy)`; admitting that acquire removes it. The diagnostic does not require the runtime to pass the disabled `F`. Completed diagnostics change no verdict evidence or obligation identity. | Test |
| FR-226-AC-13 | **PROPOSED, NOT ACCEPTED:** Candidate-zero, one-below/at/above a context-extension boundary, request work exhaustion, cancellation and one-below/at/above retained-evidence allowance controls report the exact existing stop cause and limit. Genuine exhaustively empty contexts complete with no admitted application; unavailable or stopped contexts produce no partial successful warning set, false sharing, unsupported policy or internal-fault substitution. Native refusal and undefined controls retain their typed outcomes on both routes. | Test |

The implementation fixture plan retains all six complete producer controls:
`load_buffering_uses_no_write_rmw_loads_and_their_read_barriers`,
`load_buffering_distinguishes_writing_and_mixed_rmw_successors`,
`a_no_write_rmw_load_can_change_a_local_field_without_writing_shared_memory`,
`load_buffering_does_not_promote_disabled_writer_backing_to_sharing`,
`load_buffering_attempt_constraints_decide_enabled_sharing` and
`load_buffering_rejects_acquire_applications_before_their_effects`.
Their ordering matrix, mixed-successor alternatives, real RA message/access
assertions, Enabled/Potential distinction, both-route checks and exact warning
expectations are retained. Implementation will restore them together with the
proposed adverse controls; absence of tests in this proposal is not a waiver.

This proposal depends on the existing payload rule in
[FR-206](FR-206-take-the-protocol-step-kinds-with-folded-structural-moves.md),
activation/capture rule in
[FR-209](FR-209-start-a-protocol-instance-per-trigger-under-the-instance-budget.md),
enabling footprint in
[FR-216](FR-216-give-every-protocol-step-a-static-footprint.md),
checked binder scopes in
[FR-218](FR-218-check-every-protocol-control-construct-at-s3.md),
Enabled/Potential ownership in
[FR-220](FR-220-check-access-orderings-fences-and-access-classification.md),
application budgeting in
[FR-120](FR-120-simulate-a-checked-package-s-state-family.md),
stop settlement in
[FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md)
and native identity/lifetime rules in
[ADR-027](../decisions/ADR-027-protocol-transition-system-for-parallel.md).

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

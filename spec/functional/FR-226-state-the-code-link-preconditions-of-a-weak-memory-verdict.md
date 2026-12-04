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
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-206
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-209
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-216
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-218
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-940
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
code claim (ADR-025 §8). For an item resolved to `ra`, EN-1's completed
diagnostic pre-check SHALL warn of each load-buffering shape of its subject
(ADR-025 MX-4). An incomplete diagnostic has an explicit warning-stream cause
and changes no verdict, verdict usage or evidence. EN-1's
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
- The caller's separately owned diagnostic allowance, with explicit candidate,
  work and retained-byte limits and cancellation context; this is independent
  of the verdict search's budget counters and usage.

## Outputs

- For an item resolved to `ra`, the warning
  `memory.load-buffering-shape{load, store}` on the item's FR-331 terminal
  record, naming the load and the store.
- A typed `Complete` or `Incomplete` warning stream, carrying a structured
  diagnostic cause on incompleteness and retaining any already validated pairs.
  Stream status and diagnostic usage remain outside verdict evidence/usage
  and canonical identities.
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

- When diagnostic generation completes for an item resolved to `ra` and a
  branch of a `parallel` has a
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
Potential footprints reserve backing only. EN-1 may generate bounded
diagnostic producer contexts under the independent ownership and structural
continuation rules below. When diagnostic classification stops or required
context remains unavailable, EN-1 SHALL return an explicitly incomplete
warning stream with its structured cause. Diagnostic completion or stopping
changes no verdict, verdict usage, evidence or canonical identity; existing
stop rules for verdict work remain independent.

The pair's program order SHALL remain within one thread. A parent's load
does not pair with a child branch's store, nor do sibling branches supply
each other's endpoints. A parent retains its own pending loads across a
nested parallel, and its own later store can complete the pair.

The terminal conversion and outcome JSON writer SHALL retain the exact
warning transition identities and stream completion/cause from the settled
model-check record. Their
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


## Diagnostic Rational literal preparation

When checked-package preparation constructs a native Rational literal, FSL
SHALL use the actual diagnostic invocation meter, original cancellation handle
and request-wide diagnostic allowance. It SHALL retain the original native
`Rational::new_reserved` result and its typed failures; it SHALL NOT replace the
native normalization algorithm, reconstruct the value through an encoding,
create an allowance or substitute an ordinary unmetered path.

The consumer SHALL inspect the actual native parts under that same allowance,
admit their maximum magnitude bit length at `rational-arithmetic.operands`,
and prepay the following finite conservative normalization work before calling
the constructor. Let `bn` and `bd` be the original parts' magnitude bit lengths,
where zero has length one. For nonzero numerator and denominator, define:

- `D = ceil(max(bn, bd) / 64) + 1`, including one padding digit;
- `G = (bn + bd + 2) * (24 * D + 16)`;
- `Q = (D + 1) * (2 * D + 16) + 12 * D + 16`;
- `N = G + 2 * Q + 8 * D + 8`.

For a zero numerator or denominator, the constructor's constant branch has
`N = 1`. The consumer SHALL charge `N` once at
`rational-arithmetic.normalize` on the original diagnostic work scope, before
normalization. Arithmetic that cannot represent this prepayment in the
consumer's work-charge word SHALL return the original size-overflow stop
before invoking the constructor; this is no replacement work limit.

This is a conservative native digit/control-step allowance, not measured
allocator bytes. `G` covers binary-gcd limb scans, comparisons, subtraction,
shifts, initialization and finalization. Each nonterminal subtraction/shift
reduces the sum of the positive operand bit lengths, so there are at most
`bn + bd` such steps; the two extra terms cover initialization and finalization.
A padded digit bounds every scan. The per-step bound covers the original
trim/compare and subtract/trailing-zero/shift passes. `Q` bounds one original
short or Knuth-D exact division: at most `D + 1` quotient digits, each with
bounded estimate correction and at most one multiply/subtract and add-back
pass over `D` divisor digits, plus normalization/copy/finalization passes.
The two quotients and the optional one-digit sign multiplication give the
remaining terms. The implementation's source proof SHALL maintain those
bounds against the consumed native algorithm.

The consumer SHALL check the same original cancellation handle before and
after the synchronous native construction. A denied prepayment SHALL stop
before normalization, retaining the exact original work denial. Cancellation
SHALL retain its original source. A native failure already returned by the
constructor SHALL not be replaced by a later cancellation observation.
Physical reservations SHALL remain separate from this work prepayment and
from logical retained lengths. The allocation-only native constructor contract
is [Exact FR-416](ix://agent-ix/filament-exact/FR-416).


## Acceptance Criteria

The shape and context cases require `Complete` with sufficient separately
granted diagnostic allowance. A forced diagnostic stop is checked by
FR-226-AC-13 and cannot satisfy a shape/context case by returning incomplete.
These criteria define architecture conformance targets, not a claim that the
current implementation has passed them.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-226-AC-1 | For a request resolved to `ra` over a package with branch `t` (`r1 := x (relaxed); y := 1 (relaxed)`) and branch `s` (`y := 0 (relaxed); x := 1 (relaxed)`), which makes `x` and `y` shared, EN-1's pre-check puts one `memory.load-buffering-shape{load, store}` warning naming both `t` attempts in the item's terminal record `warnings`, and the record's value, label, basis, counterexample and obligation identity equal those of the same request settled without the warning. With the load `acquire`, or an `acquire` fence between the two, no warning is reported. A load followed by a store to the same location reports none; neither does a variant whose load is of a location only `t` accesses, nor one whose store is to a location only `t` accesses. The same package resolved to `sc` or `tso` reports none. | Test (TC-671) |
| FR-226-AC-2 | EN-1's registered provider manifest descriptor carries `memory_models` `sc`, `tso` and `ra` (FSpec FR-331-AC-30); a descriptor without the member advertises `sc` only. | Test (TC-671) |
| FR-226-AC-3 | With EN-1 and a test candidate whose manifest advertises only `sc`, an item over `SB` resolved to `tso` has the candidate set `{EN-1}`. With the test candidate alone, the item's candidate set is empty, and the `sc` request over `SB` has the candidate set `{test candidate}`. A test candidate whose descriptor has no `memory_models` is a candidate for the `sc` request over `SB` and for no `tso` or `ra` request. | Test (TC-671) |
| FR-226-AC-4 | For both source and checked-package subjects, TC-671's effective-access cases yield exactly their named warning pairs: an unchanged shared RMW acts as a relaxed Load endpoint for written `relaxed`, `release` or no ordering and an acquire/seq_cst Load barrier for written `acquire`, `acq_rel` or `seq_cst`; a writing RMW is neither endpoint nor acquire-Load barrier. Writing/no-write successors under one transition identity remain alternatives until after effective classification. A branch-local change does not count as a shared write. A disabled writer in another branch contributes no enabled shared footprint, so its potential backing alone cannot make a local load/store pair warning-eligible. | Test |
| FR-226-AC-5 | A load in a parent branch pairs with the parent's own later store after a nested parallel, but not with a child's store; a load and store in sibling branches form no pair. | Test |
| FR-226-AC-6 | The same settled record converted through `ModelCheckRecord::to_terminal` and `OutcomeItem::from_terminal` writes its exact load-buffering warnings in terminal JSON, with the same value, proof basis and counterexample and no warning added under `sc` or `tso`. The shared warning reader admits the two transition identities and refuses a missing endpoint, unknown member or malformed endpoint; existing cross-check warnings remain preserved. | Test |
| FR-226-AC-7 | On source and strictly admitted package routes, a prior event constrained to true admits the later writer constrained by that binder; its false control admits none. A prior actual operation-result binder has the same correlation, while an unread result-free binder remains admitted without a fabricated result. Both routes retain exact Enabled sharing and warning pairs. | Test |
| FR-226-AC-8 | With ancestors constrained by `b = a`, the later constraint `a and not b` admits no writer and the `a = b` control admits the expected writer. Separate true/false scalar domains do not permit recombination into an incompatible joint frame. | Test |
| FR-226-AC-9 | Ordered frozen captures retain a later capture's dependence on the earlier value through fork/all-join and subsequent model mutation. Activation guards and trigger-dependent captures never join across instance starts or reused instance ordinals, including admitted package forms. Strict-package captures preserve admitted binder/reference provenance. Actual admitted and advertised package activation capabilities are reconciled explicitly; ignoring an exposed activation or adding a new unsupported policy does not satisfy this control. Every supported fixture admits before its sharing or warnings are checked. | Test |
| FR-226-AC-10 | A named send admitting only true supplies true to its unconstrained receive: downstream `sent and not received` admits no writer and `sent and received` admits the expected writer. Another send of false on the same channel cannot supply the named receive. Sender and receiver constraints over a shared prior binder retain the same correlated ancestor on both routes. | Test |
| FR-226-AC-11 | A repeated sender may leave an older payload opposite to its visible current binding, and the receiver may consume that older native occurrence. Maximum-zero and one-occurrence controls cannot invent a second occurrence. Equal-valued occurrences, re-forked paths and reused instance ordinals do not join different origin histories. Duplicate deliveries retain their sender evidence; loss, receipt and finish release it after its last consumer. Native runtime keys and replay identities remain equal to their uninstrumented controls. | Test |
| FR-226-AC-12 | Initial Refuted and early Inconclusive results retain the exact later structural warning pairs of their completed diagnostic control. For `Lx; F; Sy`, rejecting every no-write acquire application of `F` preserves `(Lx, Sy)`; admitting that acquire removes it. The diagnostic does not require runtime to pass the disabled `F`. Completed diagnostics change no verdict evidence or obligation identity. | Test |
| FR-226-AC-13 | On both native routes, finite fixtures have independently established exact costs `N > 0` for candidate/context-extension charges within one expansion and for cumulative diagnostic retained bytes. Vary each bound alone with all other grants sufficient: `N - 1` denies a required charge and returns `Incomplete` with the exact diagnostic owner, native cause and setting/bound; `N` and `N + 1` return `Complete` with the exact expected warning pairs. A zero candidate bound returns `Incomplete` when a candidate charge is owed; a genuinely empty control owing no candidate charge completes empty with sufficient other grants. Diagnostic work exhaustion and cancellation controls return `Incomplete` with their exact diagnostic owner, native cause, setting/bound or cancellation source. In every control, the verdict, verdict-search usage, value, label, basis, counterexample, proof evidence and identities equal those from the same verdict computation without diagnostic work. Validated warning pairs retain their identities; no stopped or partial stream is labelled complete and no diagnostic stop becomes a verdict stop/failure. | Test |
| FR-226-AC-14 | One inherited Boolean `a` enables `Lx; Sy` in branch t only when true and the X/Y writers in branch s only when false: neither compatible context has cross-branch sharing, so no warning appears. With independent shared backing, `Lx {a}; Sy {not a}` forms no pair. An acquire enabled in only one compatible alternative clears only that alternative's pending loads. Both routes reject incompatible per-node/global unions. | Test |
| FR-226-AC-15 | `Complete` and `Incomplete` streams traverse model-record conversion, terminal conversion and outcome JSON with the exact completion discriminator, structured cause and native warning identities. The shared reader refuses a missing discriminator, an incomplete stream without its required cause, an unknown member or a malformed status/cause; existing warning endpoint refusals and cross-check warnings remain preserved. Stream transport changes no verdict evidence, usage or identity. | Test |
| FR-226-AC-16 | Exhaustive native false constraints complete with an empty application relation; an unvisited dependency or unavailable required producer frame is explicitly incomplete with its diagnostic availability cause. Native refusal/undefined controls retain their typed reasons in the diagnostic stream, without Boolean coercion, a new unsupported-protocol policy or an item-level internal-fault substitution. Under sufficient diagnostic allowance, all supported positive context controls complete; always-incomplete output does not pass them. | Test |
| FR-226-AC-17 | Real checked-package Rational literal preparation preserves the native reduced parts for inline-minimum, sign, coprime and multi-digit cases. Under one original diagnostic owner, a work bound one below the independently established prepayment denies before normalization; exact and one-above bounds admit the same native result. Original pre-call and post-call cancellation sources and native reservation/allocation failures remain distinct, with no verdict or identity change. | Test |
| FR-226-AC-18 | The consumer's finite normalization bound covers the consumed native binary-gcd, both exact-division paths and optional sign multiplication, including allocation-free paths and the quotient estimate-correction/add-back bounds. Its source proof distinguishes digit/control work, actual reservation requests and logical retained lengths; no input-size or physical-byte count is treated as normalization work without that proof. | Analysis |

## Dependencies

- ADR-025 §8 MX-1 to MX-7; ADR-017 AR-2, AR-5.
- [FR-075](FR-075-compute-candidates-from-registered-backends.md)
  (candidates and manifests), FR-219, FR-220, FR-224.
- [FR-120](FR-120-simulate-a-checked-package-s-state-family.md) owns native
  applications and one-expansion candidate accounting;
  [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md) owns the
  shared budget types and named limits. The new diagnostic grant has a
  separate owner and never consumes the verdict's allowance.
- [FR-206](FR-206-take-the-protocol-step-kinds-with-folded-structural-moves.md),
  [FR-209](FR-209-start-a-protocol-instance-per-trigger-under-the-instance-budget.md),
  [FR-216](FR-216-give-every-protocol-step-a-static-footprint.md) and
  [FR-218](FR-218-check-every-protocol-control-construct-at-s3.md) own native
  payloads, ordered captures, enabling reads and checked binder scope.
  [FR-940](FR-940-analyze-through-one-sealed-package-read-view.md) owns the
  source/strict-package route boundary.
- FSpec owns the provider manifest's memory-model member and the warning's
  shared warning-entry and stream-completion wire contracts (FSpec FR-331)
  and the routing by
  resolved model (FSpec FR-439, FR-290) and the abstraction relation (FSpec
  FR-353).

## References

- Owning ticket: Linear QSL-372. FSpec half: FSpec FR-439 (Linear STD-138).

## Diagnostic producer contexts

EN-1 may generate bounded diagnostic producer contexts independently of the
item's verdict exploration. This permission replaces the former sentence
“This pre-check adds no reachable-state exploration.” It does not replace
the structural program-order warning walk with runtime-reachable endpoints.
An early terminal result may precede the transitions that produce a prior
binder or historical sender frame. Recording only that verdict search prefix
cannot supply those contexts. An ordinary independent runtime sweep is also
insufficient: runtime waits at a rejected attempt, while the structural
warning walk retains its pending loads for the following sibling.

### Native production and correlation

- EN-1 SHALL generate each diagnostic binding value through the native
  evaluator for the subject's selected route.
- EN-1 SHALL evaluate each diagnostic application at the supplied pre-check
  model observation, using its actual selected-contract result and post-state.
  A post-state used to classify an effect does not become the next static
  node's observation.
- A diagnostic context SHALL retain the complete readable binder projection,
  native producer node, typed values, observation authority, instance-start
  provenance and inherited binding lineage.
- EN-1 SHALL keep jointly produced ancestors correlated through application
  admission, sharing and pending-load transfer. Per-node existential admission
  followed by an incompatible global footprint union is insufficient.
- Fork inheritance and all-join projection SHALL follow the native checked
  binder scope. A copied binding keeps its origin; a rebind creates a new
  production occurrence. Frozen captures keep their source-order values from
  their own instance start.
- EN-1 SHALL retain a historical sender's context as data at its diagnostic
  producer transition. A consumer reads that data without reconstructing the
  sender's history through another search.
- A diagnostic receive SHALL bind exactly the payload of the send its `of`
  names, with that send's retained context. Independently ranging the receive's
  type cannot supply a payload.
- EN-1 SHALL distinguish a visible current send binding from an older queued
  occurrence. Equal payloads, static node names and reusable instance/fork
  ordinals do not establish occurrence equality or activation compatibility.
- EN-1 SHALL copy native message and delivery identities from the producer
  transition where present. An internal diagnostic evidence reference is not
  a new canonical runtime identity; no guessed runtime ordinal fills missing
  history.
- A queued message and its duplicate deliveries SHALL retain the same sender
  origin while either can be consumed. Rebinding the visible slot does not
  replace an older queued entry's evidence. Evidence is released after its
  last binding, queue, active context or report consumer releases it.
- Diagnostic provenance SHALL change no native runtime state key, transition
  identity, replay identity, obligation identity or runtime stepping rule.

The source route uses checked bodies and its native evaluator. The
strict-package route uses admitted slot and binder identities, admitted model
observation and explicit reference provenance, with no source fallback.
Source activation and source/package ordered origin captures have native
production sites. Package bytes also expose `ClauseActivation::Each`, while
the current package runtime program omits activation and its binder slot.
Its control conversion reaches an unsupported fallback for `Event`, `Effect`
and `Commit`. These are unresolved implementation gaps within the full
source/strict-package context contract, not exclusions or feature waivers.
Implementation must reconcile the actual admitted and advertised capabilities;
ignoring exposed activation or adding a new unsupported policy is insufficient.
Substituting a prior attempt to avoid the package prior-event gap does not
satisfy the prior-event criterion.

### Structural continuation and availability

- When complete native evaluation proves that a node admits no application,
  the warning walk SHALL retain its incoming pending loads for the following
  structural sibling. That node contributes no access, result or barrier.
- A following node SHALL use its own complete readable dependencies. A node
  that does not read the empty producer's result remains eligible for
  classification; a node that requires that result receives no fabricated
  value or stale value from an older occurrence.
- EN-1 SHALL establish a complete empty context relation only after all
  relevant native alternatives finish within the diagnostic allowance.
  Absence from a proof-search prefix, an unvisited dependency and unavailable
  evidence do not establish an empty relation.
- EN-1 SHALL report unresolved or unavailable required context through an
  incomplete warning stream with its structured diagnostic cause. Unavailable
  context is not True, False, complete empty success, a new unsupported
  protocol policy or an internal-fault substitution.
- EN-1 SHALL retain concrete application effects and compatible context until
  sharing, effective access/order and pending-load transfer are decided.
  A warning pair is projected to its existing transition identities only
  after a compatible same-thread witness exists. An uncertain writer cannot
  create another branch's load endpoint or acquire barrier.

## Diagnostic budget and warning completion

### Independent ownership

The caller supplies an explicit diagnostic allowance and cancellation context
through a typed bridge to the request's budget owners. The diagnostic allowance
has its own counters, work scope and stop owner, distinct from the verdict
search's allowance and usage. Its configuration retains the actual setting
names, configured bounds and cancellation source. The bridge reuses existing
budget/stop types rather than inventing a numeric context or history cap.
This is a required new interface, not an assertion that today's warning API
already receives such an owner.

- EN-1 SHALL charge diagnostic work only to the diagnostic owner. Cloning the
  verdict's `Budget` is not a separate owner because clones share counters
  and work. Diagnostic work does not consume, reset, refund or relabel the
  verdict's allowances or usage.
- Within one diagnostic expansion, EN-1 SHALL charge candidate enumeration,
  context extension and deduplication trials before retention against one
  `CandidateCount` under `expansion.max_candidates`. That counter is not
  reset per branch, tuple or dependency of the same expansion.
- Across diagnostic expansions, EN-1 SHALL charge every worklist advance,
  structural revisit and comparison through the diagnostic owner's finite
  work allowance and cancellation context. A per-expansion candidate bound
  alone does not bound a repeated diagnostic computation.
- EN-1 SHALL charge retained contexts, queued evidence, indexes and references
  before allocation to the diagnostic owner's explicit retained-byte grant.
  A grant using the `analysis.retained_bytes` setting retains that setting
  and bound under diagnostic ownership, separate from verdict usage.
  Shared evidence is accounted once and each retained reference separately.
  Dropping storage does not refund a cumulative allowance.
- A diagnostic stop SHALL terminate diagnostic generation only. It neither
  cancels verdict exploration nor changes a settled verdict, its usage,
  value, label, basis, counterexample, proof evidence or identities.

The current native `CandidateCount` belongs to one expansion. The existing
analysis-item `Budget` owns cumulative retained/work accounting and cancellation;
it cannot be passed or cloned as an independent diagnostic grant without an
explicit separate owner. The typed bridge must preserve both distinctions.
The diagnostic allowance must be granted explicitly by the request's owning
budget interface; no private default or guessed ceiling substitutes for it.

### Typed complete or incomplete stream

EN-1 SHALL return one shared typed warning-stream result with exactly one of
these completion states:

- `Complete { warnings }`: the required diagnostic frontier is exhausted.
  `Complete` with no warnings establishes that no shape was found in that
  completed diagnostic scope.
- `Incomplete { warnings, cause }`: the diagnostic stopped or required context
  remained unavailable. `warnings` retains any already validated pairs;
  `cause` identifies the diagnostic owner and preserves the structured stop,
  refusal, undefined-evaluation or context-availability reason. A limit cause
  retains its actual setting, configured bound and native cause; cancellation
  retains its source. An incomplete empty vector is not complete no-warning
  evidence.

The result's discriminant and cause are outside verdict evidence and identity.
A diagnostic exhaustion, cancellation, refusal or unavailable context SHALL
produce `Incomplete`, never an item-level verdict stop/failure and never a
silently successful empty or partial warning pre-check. Completing, stopping
or omitting further diagnostic work changes no verdict-search usage.

The terminal conversion, outcome writer and shared reader SHALL preserve the
completion state, structured cause and exact warning identities through one
shared declared type and admitted encoding. The FSpec FR-331 shared owner
still owns that encoding and existing warning-entry shape; a private parallel
JSON format or a dropped completion discriminator is insufficient. The typed
bridge and shared transport contract are prerequisites of runtime completion
reporting, not implementation claimed by this architecture amendment.

The current `load_buffering_warnings` interface returns a warning vector or
`Option<ExpansionStop>` and maps an error after an explored result to failure.
Implementation must replace that lossy bridge: `ExpansionStop` carries only
candidate/evaluation limits, whereas retained allowance and cancellation have
their own existing typed owners. A diagnostic retained-byte stop cannot be
relabelled `MaxCandidates`, and a late diagnostic error cannot call the
verdict's failed-record constructor. Existing verdict pre-check/stop rules
continue to govern verdict work independently.

## Validation boundary and fixture plan

Architecture status is **VALIDATED**. Bounded diagnostic generation is
architecture-authorized under independent diagnostic budget/stop ownership,
explicit incomplete warning reporting and preserved structural continuation.
This state is not implementation verification, feature completion or human
acceptance. The complete occurrence/control relation, package route mappings,
shared completion encoding and budget bridge remain implementation obligations;
no existing solver or feasible complete mechanism is asserted by this document.

Implementation order is the typed bridge and diagnostic ownership first,
producer/context generation second, and the complete unignored fixtures last.
No criterion is dropped. The six complete producer controls remain:
`load_buffering_uses_no_write_rmw_loads_and_their_read_barriers`,
`load_buffering_distinguishes_writing_and_mixed_rmw_successors`,
`a_no_write_rmw_load_can_change_a_local_field_without_writing_shared_memory`,
`load_buffering_does_not_promote_disabled_writer_backing_to_sharing`,
`load_buffering_attempt_constraints_decide_enabled_sharing` and
`load_buffering_rejects_acquire_applications_before_their_effects`.
Their ordering matrix, mixed successors, real RA message/access assertions,
Enabled/Potential distinction, both-route checks and exact warning expectations
remain required alongside the historical-context and stop controls above.

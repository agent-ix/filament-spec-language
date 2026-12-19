---
id: TC-525
title: "An EN-1 closure certificate is accepted or rejected by the core checker"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-338
    type: verifies
---
# TC-525: An EN-1 closure certificate is accepted or rejected by the core checker

## Description

Verify that `check_closure` accepts a safety proof's closure and rejects a
missing initial state, a missing successor and a bad state.

Scope: FR-338-AC-1 to FR-338-AC-7, FR-338-AC-10, FR-338-AC-16, FR-338-AC-23 to FR-338-AC-27, FR-338-AC-30 and FR-338-AC-31. Canonical translation-state cases below
are prospective qualification procedures; this artifact claims no execution.

## Test Procedure

1. Check the certificate of FR-126-AC-2's TP-1 proof over ADR-018 §6's
   subject.
2. Check it with the product state for model state `(1, 0)` removed; with
   the initial product state removed.
3. Check a certificate holding every reachable `Counter` state for the
   deadlock-freedom item, with no `terminal` declaration; then the same states
   for `always holds(c.value <= 3)`.
4. Check a certificate holding values 0 to 2 for `always holds(true)` over
   the `Counter` subject with `pre CanInc { odd_value(self.value) }`,
   `odd_value` being FR-338-AC-3's `Kernel`-checked function.
5. Derive each FR-338 canonical-vector context from its actual checked
   formula/profile/activation/binding; compare the full UTF-8 JCS key
   octets and the stated exact state-body octets. Construct equivalent
   subsets and window debts in reverse insertion/materialization order.
   For a nested eventually/always probability formula, independently derive
   each complete member `K_P` key under the property-automaton context,
   distinct from the outer item context `C`; embed its UTF-8 text as a JSON
   string, sort by complete member-key octets, and compare the complete outer
   qualified-formula-state key under `C`. Also compare the exact
   two-context encoding oracle in FR-338, then check the empty member set and
   settled-true decision body. Changing one member key changes the outer
   bytes; reversing member insertion order does not.
6. Supply every listed malformed/context negative, including the unguarded
   `on each` TP-4 waiting/active `each-buchi` forms and a profile-appropriate
   rejection of a `buchi` key under the timed profile. For the waiting-window
   negative, use `eventually[1,*] holds(p)` and the otherwise well-formed
   `["each-buchi","waiting",[[],[],[[[],"negative","shift","1"]],[]]]`;
   the shift refers to the checked root occurrence, so refusal must reach the
   waiting-phase shape rule rather than an unresolved-window rule. Keep two distinct
   operand occurrences of one shared interval subformula, changing one
   occurrence's debt only; change past memory and Büchi membership only.
7. Read `eventually[0,1] p` over false/true and false/false letters and at
   a terminal position under false-extension. Read it on each with a
   prior activation still open when a new activation is created. Compare
   verdicts with the one trace evaluator; under infinite-trace compare
   the terminal stutter letter instead of bounded false-extension. At
   origin compare `historically[0,1] holds(p)` for p true with
   `historically[0,1] true`, distinguishing missing atomic history from constants.
   Also read open `p until[1,*] q` and finite `p until[1,1] q` on
   p-false origin/q-true distance one and check their different prefix
   semantics and release dual. On an ordinary subject, read open
   `eventually[1,*] p` and `p until[1,*] q` before the shift completes,
   then at the first letter at distance one; verify least-fixed-point
   acceptance begins only after that shift. Insert a false fork before the counted
   p-true step; at distance one insert an uncounted p-true letter after
   a false letter. Compare all horizons/ages before and after a memory
   step, and compare mixed-truth protocol past bucket transforms.
   Offer a full closure for origin `eventually[1,1] true` on a real
   uncounted protocol loop under adversarial scheduling/no fairness,
   with and without a counted exit; compare with a graph where each
   cycle contains a counted step. Compare origin-discharged F[0,1]true
   and the dual G[1,1]false on the uncounted loop. Check exact auxiliary
   acceptance and replay the nonempty zero-counted lasso; repeat with
   an actual fairness constraint whose enabled/taken test excludes it.
8. Admit u64::MAX interval bounds and b+1 saturation; reach the actual
   automaton-state/identity-byte budget while encoding a reachable state.
   Exhaust the auxiliary graph max_states budget and the actual evaluation
   temporal evaluation-visit bound separately; cancel through FR-276 first
   with requested, then with deadline. Pass each common `StopRecord` through
   FR-127 and through the FR-339 closure call; compare the exact setting,
   bound, needed visit and cancellation source.
9. Over the `Counter` subject with no `terminal` declaration, build a
   checked package of its unit carrying each guarded clause's
   `temporal_clause` node in the shape S4 emits (FR-337-AC-6: `kind`
   `each`, `trigger` the `on each` parameter's node, `guard` the clause's
   guard term); use it as
   the engine's clause source and as the request's recompiled package, and
   read each `when` condition by the test's own letters. Check the
   certificates of FR-338-AC-10: `always holds(c.value <= 1)` infinite-trace
   `on each` when `c.value = 7`; `eventually[0,1] holds(c.value = 3)`
   false-extension `on each` when `c.value >= 2`, then with its value-2 body
   replaced by the obligation-free body, then with that misread state added
   beside the true one, then with every key's activation replaced by
   `"each"`; then, with the condition false at values 0 and 1 and undefined
   at value 2, the certificate of exactly the value-0 and value-1
   obligation-free `"each-when"` states.
10. Over FR-339-AC-5's fixture (FR-338-AC-16), encode binding `a`'s waiting
    key at `(0,0)` and active key at `(1,0)`; then supply that active key as
    `["buchi", branch]`, that waiting key carrying `[[],"negative"]`, a
    `guarded-buchi` key under the `"infinite"` activation, and the phase
    `"selected"`. With the condition undefined at version 0, check the
    empty certificate and FR-339-AC-5's accepted certificate.
11. Over an unguarded infinite-trace TP-4 clause
    `eventually holds(c.versionNumber = 2)` `on each`, encode the
    `each-buchi` waiting key and an active key selected at a position where
    the body is false. Verify that waiting has a waiting and an active
    successor on every defined letter, active never selects a second
    activation, and only active states belong to the derived
    `["activation"]` acceptance set. Check that the same body under
    `["buchi", branch]`, under `"each-when"`, and under a timed profile is
    refused.
12. For an infinite-trace TP-4 clause, reach an equivalent structural state
    through two different transition/materialization orders and compare the
    state keys emitted for their run-local `StateId`s (FR-338-AC-23).
13. For an infinite-trace TP-4 clause whose reached states carry at least two
    distinct keys, replay the engine independently to obtain the expected key
    set, check that the certificate carries exactly it and is accepted, then
    replace one key with another, swap two keys, rotate every key and drop
    each product state in turn, and verify each is rejected at a missing
    product state (FR-338-AC-24).
14. Replace one key with a well-formed key of another item context and verify
    `ShapeMismatch` at its product state before membership (FR-338-AC-25).
15. Over FR-205-AC-10's `Echo` subject and claim, check the certificate of
    cycle keys, then the same certificate with `s1`'s cycle key replaced by
    `s2`'s raw `ProtocolKey` (FR-338-AC-26).

Tag the tests `#[trace("TC-525", "FR-338-AC-n")]`.
16. FR-338-AC-27: check FR-337-AC-12's `on origin` capture monitor
    certificate as produced, with its capture vector changed to 1, omitted
    and extended by an unread capture; run FSpec FR-828-AC-8's `Once`
    message obligation and read the `bound` member and captured value before
    and after each removal; re-key a capture-free clause; read the context
    activation of the `on origin` variant over `Once`.
17. FR-338-AC-30: over the Counter subject, check the unguarded `on each`
    TP-3 clause with the body `holds(c.value = 1) implies once[1,1]
    holds(c.value = 0)`; for each of the bodies `holds(c.value = 2) implies
    once[1,1] holds(c.value = 0)`, `holds(c.value = 3) implies once[1,1]
    holds(c.value = 2)` and `holds(c.value <= 1) implies eventually[0,2]
    holds(c.value = 3)` check the certificate keyed under its own context, and
    offer the accepted certificate under its root; remove one reached product
    state; replace every activation by `"each"`; check the guarded variant
    `when (c.value >= 2)`; check the accepted clause with `max_states` one
    below its closure and cancelled during evaluation; read the atom
    undefined at model state 2.
18. FR-338-AC-31: over the repaired `Fill` check the `not once[1,2]` clause, the
    `eventually[0,2]` clause and its `eventually[0,1]` variant, replace a
    post-`attempt` key by the pre-`attempt` key and every activation by
    `"each"`; over `Echo` check the `on each` `eventually[1,2]` clause under
    the default package and under the `scheduling adversarial` package with
    the same certificate; each from source and from the S4 package, and with
    `max_states` one below the closure.

## Expected Results

- Step 1: accepted.
- Step 2: `SuccessorMissing` at `(1, 0)`; `InitialMissing` at the initial
  state.
- Step 3: `BadState` at value 3; accepted.
- Step 4: `BadState` at `t1`.
- Step 5: exact authored octets, including distinct origin `buchi` and
  unguarded-`on each` `each-buchi` state forms; reversed materialization
  yields equal keys. Qualified formula member keys use the distinct
  property-automaton context `P`, are complete UTF-8 keys embedded as JSON
  strings, and sort by their octets; the outer key uses item context `C`.
  The empty member set and settled-true decision have their specified bodies.
  Reversing member insertion order yields equal full keys and changing a
  member changes them. Different counters, paths, past memory and acceptance
  membership yield different full keys. No local graph or monitor index is
  an identity.
- Step 6: malformed, unsorted, duplicate, wrong-context, timed-profile and
  waiting-phase shift-window inputs refuse before certificate membership is
  used. The shift-window refusal reaches the waiting-phase rule after its
  checked occurrence has resolved.
- Step 7: accept then reject respectively; terminal semantics match the
  evaluator and a new activation does not erase an older open debt.
  The two historical origin cases are false and true respectively.
  Open until rejects at origin while finite until accepts; release
  preserves its dual. Fork/memory letters do not reduce distance, and
  a final-region zero-distance true letter can satisfy the pending F.
  For ordinary open-upper F/U, acceptance is absent during the lower shift
  and begins when the unbounded least-fixed-point obligation starts.
  The unresolved F[1,1]true starvation closure rejects WitnessFails,
  even with a counted exit; counted-progress cycles discharge it.
  F[0,1]true and the empty-window G dual do not falsely reject. Only
  the actual resolved fairness test can exclude a starvation lasso.
- Step 8: exact mathematical strings, including b+1 above u64::MAX;
  an explicit resource stop gives no truncated/default key.
  Also exhaust the auxiliary graph/state/automaton/evaluation budget
  before acceptance and cancel with Requested and Deadline during evaluation.
  The typed Stopped result preserves the common stop's setting, bound, needed
  amount or cancellation source; FR-127 settles Incomplete with
  those fields, never Accepted or CertificateRejected.
- Step 9: accepted with every body `["safety",[[[],[],[],[]]]]` and
  activation `"each-when"`, settling `proved`; accepted with the value-2
  deadline body; `SuccessorMissing` at the value-2 deadline state; accepted
  with the extra misread state; `ShapeMismatch` at the least refused state;
  `BadState` at the value-1 product state.
- Step 10: the bodies `["guarded-buchi","waiting",[[],[],[],[]]]` and
  `["guarded-buchi","active",[[[[],"negative"]],[],[],[]]]`; each supplied
  negative refuses `ShapeMismatch` at `ProductState`; `BadState` at
  `(0,0)` with binding `a`'s key `K_C(["guarded-buchi","waiting",[[],[],[],[]]])`
  for the empty certificate, and at binding `a`'s waiting `(0,0)` state for
  the accepted one.
- Step 11: `each-buchi` waiting has both waiting and active successors for
  every defined letter; active has no second-selection transition. The
  activation acceptance set contains active states only. The origin
  `buchi` tag, guarded `each-when` context and timed profile are refused.
- Step 12: equal structural states have equal FR-338 key octets even when
  their `StateId`s differ.
- Step 13: the certificate's keys equal the independently replayed key set,
  the complete certificate is accepted, and every tamper is rejected
  `InitialMissing` or `SuccessorMissing`.
- Step 14: a foreign context key is rejected `ShapeMismatch` at its product
  state.
- Step 15: the cycle-key certificate is accepted; the one holding `s2`'s raw
  key is rejected `SuccessorMissing` at the product state of `Echo`'s
  initial state, whose `send` successor's cycle key it lacks. The step fails
  if the checker matches raw keys (it would then also need `s2` and reject
  the first certificate) or accepts the raw key.
- Step 16: the produced certificate is accepted; each altered one is
  rejected `ShapeMismatch` at the first altered product state; `bound` turns
  `"removed"` with the message replaced by `null` and the post-removal states
  of the two lifetimes coincide; capture-free keys are byte-unchanged; the
  activation is `"each-activate"`.
- Step 17: accepted and `proved`, `Certified`; each violated body `BadState` at its stated model state; the foreign-root certificate `ShapeMismatch`, never `BadState`; `SuccessorMissing`; `ShapeMismatch`; the guarded variant accepted; `Stopped(LimitReached{MaxStates, ..})` and `Stopped(Cancelled{Requested})`, each settled `incomplete`; `UndefinedEvaluation` and `BadState` at model state 2.
- Step 18: `Fill` accepted and `proved`, `Certified`, with the `distance-history` and `deadline` keys as stated, `SuccessorMissing`, `BadState`, `ShapeMismatch`; `Echo` accepted under the default package and `WitnessFails` at the normative locus under `scheduling adversarial`; source and package agree; `Stopped(LimitReached{MaxStates, ..})` settled `incomplete`.

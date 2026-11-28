---
id: FR-187
title: "Give model transitions step probabilities and rewards"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-022
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-024
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-185
    type: depends_on
---
# FR-187: Give model transitions step probabilities and rewards

## Description

FR-120's `ModelSystem` SHALL enumerate a random parameter over its support
and SHALL give, at each state, the probabilistic structure of its
successors: the **actions** (scheduled identities, ADR-024 PM-2) with each
action's draw distribution, and under a workload the exact step probability
of each transition (PM-3), together with each transition's reward values
(PM-5). A scheduled identity and drawn vector with no post-state, or with
several under a workload, `ModelSystem` SHALL report as `NotMarkov` (PM-3). Both
EN-4 (FR-189) reads this structure and does not compute it itself.

## Use case

The statistical engine samples one step of `Service` at a `Busy` state under
`Steady`: it needs the enabled operations with their weights, the drawn
values of `d` and `outcome` with their probabilities, the post-state, and
the `duration` reward of the step.

## Inputs

- A `ModelSystem` over a checked package with FR-185's declarations.
- A model state, and for step probabilities a workload.

## Outputs

```rust
pub struct ScheduledIdentity {
    pub operation: String,            // the operation's declaration identity text, as ModelTransition::operation carries it
    pub receiver: ObjectReference,
    pub arguments: Vec<Value>,        // one per non-random parameter, declared order
}
pub struct Action {
    pub identity: ScheduledIdentity,
    pub draws: Vec<Draw>,                       // canonical order of random vectors
}
pub struct Draw {
    pub transition: ModelTransition,            // complete operation identity, including all arguments in declared order, retained even with no successor
    pub random: Vec<Value>,                     // one per random parameter, declared order
    pub probability: Rational,                  // product of the PM-1 probabilities
    pub successors: Vec<(ModelTransition, ModelSimState)>, // FR-120 post-states, canonical order
    pub rewards: Vec<(Identifier, Value)>,
}
pub enum TransitionId { Operation(ModelTransition), Stutter } // the terminal stutter step is no operation's
pub struct WeightedStep { pub transition: TransitionId, pub post: ModelSimState, pub probability: Rational, pub rewards: Vec<(Identifier, Value)> }
pub struct UndecidedSuccessor { pub state: StateKey, pub undefined: Option<UndefinedContract> } // a contract conjunction was undecided at the state; `undefined` names the first undefined one (AC-7)
pub enum Unsteppable { NotMarkov(Box<NotMarkov>), UndecidedSuccessor(UndecidedSuccessor) }
pub struct NotMarkov {
    pub state: StateKey, // the canonical state key (the RFC 8785 byte string of the state)
    pub transition: ScheduledIdentity,
    pub drawn_transition: ModelTransition, // the existing complete identity, including random arguments in declared order
    pub random: Vec<Value>,
    pub post_states: u64, // the actual number of distinct model post-states, checked without saturation
    pub post_state_examples: Vec<StateKey>, // the first min(post_states, 2) actual distinct keys in deterministic owner order
}

impl ModelSystem {
    pub fn actions(&self, state: &ModelSimState)
        -> Result<Result<Vec<Action>, UndecidedSuccessor>, ExpansionStop>;
    pub fn weighted_steps(&self, state: &ModelSimState, workload: &Workload)
        -> Result<Result<Vec<WeightedStep>, Unsteppable>, ExpansionStop>;
}
```

## Behavior

- FR-120's enumeration SHALL range a random parameter over its support in
  declared order, so the support is its finite domain for enumeration, for
  FR-101's requires-bound pre-check and for the transition identity.
- `ModelSystem` SHALL carry a transition's random arguments in its
  transition identity and omit them from its scheduled identity.
- `actions` SHALL return, in canonical transition order, each scheduled
  identity whose effective precondition holds at the state and that has at
  least one post-state for some drawn vector. Each `Draw` SHALL carry the
  product of its values' PM-1 probabilities, so the draws of an action sum
  to exactly 1.
- With `O(s)` the enabled operations at `s` and `P(s)` those of them whose
  workload weight is positive, `weighted_steps` SHALL give each operation `o`
  of `P(s)` probability `w(o) / Σ w(P(s))` and each operation of weight 0
  probability 0 when `P(s)` is not empty, and each operation of `O(s)`
  probability `1 / |O(s)|` when `P(s)` is empty (FSpec FR-406); then each of
  the chosen operation's enabled
  scheduled identities `1 / |E_o(s)|`, and each draw its probability; a
  step's probability SHALL be the product, in exact rationals. Steps that
  reach the same post-state by the same transition identity are one step.
  The probabilities at a non-terminal state SHALL sum to exactly 1.
- When a scheduled identity and drawn vector give no post-state, or, under
  `weighted_steps`, more than one, `weighted_steps` SHALL return
  `NotMarkov` naming the state key, the scheduled identity, the drawn
  vector and the number of post-states. `actions` SHALL return the several
  post-states of a draw for the scheduler to choose among, and SHALL report
  a draw with none as `NotMarkov` through the caller.
- At a terminal state (FR-125) the only step SHALL be the terminal stutter
  step, with probability 1 and every reward 0.
- A step's reward values SHALL be its operation's rewards evaluated on the
  transition's arguments, random ones included; an operation without a
  reward of a name contributes 0 for it.
- S3 refuses a reward that can be negative (FR-185), so a checked package
  this compiler produced holds none among the rewards whose read parameters
  have finite types. When `ModelSystem::new` admits a model from a checked
  package read from a wire carrier whose producer it did not run, or a model
  with a reward that reads a parameter whose finite domain only the subject's
  proof bounds supply (FR-185), it SHALL evaluate every reward on every argument vector of its
  operation's finite parameter domains, a random parameter ranging over its
  support, and refuse admission with the refusal record
  `invalid_probabilistic_model`/`negative-reward`, carrying `operation`,
  `reward` and `arguments`, for the first negative value in canonical order,
  the same refusal S3 gives (FSpec FR-411 "Package intake").
- The canonical order of that evaluation SHALL be the same on the source
  route and on the package route: rewards ascend by operation key (the
  operation's declaring type key, then its name), then by reward name, and
  within one reward the argument vectors ascend in the canonical order of
  the operation's finite parameter domains. A step's reward values are
  evaluated and listed in the same order. Declaration order is not used:
  the package carries no declaration order (its rewards are read in node
  order, which is an identity order, not a source one), so ordering by
  either would make the two routes name different rewards when several can
  be negative.
- If a contract conjunction is undecided at an application or at a
  postcondition candidate during expansion (FR-120's `ContractUndetermined`
  finding), then `ModelSystem` SHALL return `UndecidedSuccessor{state}` from
  `actions` and, under `weighted_steps`, `Unsteppable::UndecidedSuccessor`.
- If, in the same expansion, a contract conjunction evaluates undefined (no
  truth value, with an undefined cause) and another is refused, then
  `ModelSystem` SHALL give the undefined one precedence: the
  `UndecidedSuccessor` it returns SHALL carry that first undefined
  conjunction in `undefined`, and a route that reads it SHALL refute with it
  (ADR-018 UE-6) instead of reading the state as undecided (V-6). A state
  with only refused conjunctions SHALL return `undefined: None`. An undefined
  contract of an abstract protocol side keeps the undecided result
  (FR-148-AC-12, FR-142-AC-9).
- When a state has both an undecided conjunction and a drawn vector that is
  not Markov, `ModelSystem` SHALL return the undecided result, because the
  expansion that finds it runs before any draw is judged.

FR-120's state key and transition identity encode quantity values using the
typed rational-with-unit form, and encode other admitted FR-181 value families
in their typed canonical forms (FR-120-AC-16). FR-187-AC-1 keeps its `Phase`
enumeration represented as a bounded `Int` and its random parameter as
`Boolean` for that fixture; those choices do not prohibit quantity-valued
rewards or measures.

- Positive weights play no part in the support graph: at a state, the
  transitions that `weighted_steps` gives positive probability SHALL be
  exactly FR-120's successors by the operations of `P(s)`, or by those of
  `O(s)` when `P(s)` is empty (ADR-024 PM-6, refined by FSpec FR-406 for
  weight 0). A weight of 0 therefore never leaves a non-terminal state without
  a step.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-187-AC-1 | `Service` (ADR-024 §7.2) with `Phase` declared `Int[0, 2]` (`Idle` 0, `Busy` 1, `Done` 2), `outcome` a `Boolean` (true for `Ok`) and `d` typed `Millis`, at the state `phase = 1, attempts = 0` under `Steady`: `weighted_steps` returns six steps of `attempt`, with probabilities `441/500` (`d = 1`, `outcome = true`), `9/500` (`d = 1`, `false`), `343/5000` (`d = 3`, `true`), `7/5000` (`d = 3`, `false`), `147/5000` (`d = 12`, `true`), `3/5000` (`d = 12`, `false`), summing to 1; the `duration` reward is the drawn `d`. At `phase = 0` the only step is `request` with probability 1 and `duration` 0. | Test (TC-622) |
| FR-187-AC-2 | The `Link` model (object `m: Msg { delivered: Boolean, attempts: Int[0, 2] }`, initially undelivered with 0 attempts; operations `send_a(lost: Boolean)` with `random Msg::send_a(lost) ~ { true: 1, false: 9 };` and `send_b(lost: Boolean)` with `random Msg::send_b(lost) ~ { true: 1, false: 4 };`, each with precondition `not self.delivered and self.attempts < 2` and postcondition `self.attempts = pre(self.attempts) + 1 and self.delivered = not lost`; `terminal when self.delivered or self.attempts = 2`) under the workload `Even` (weight 1 on each operation) at its initial state: `send_a` with `lost = false` has probability `9/20`, `send_a` lost `1/20`, `send_b` delivered `2/5`, `send_b` lost `1/10`. `actions` at the same state returns two actions in canonical order, each with draws summing to 1. At a delivered state the only step is the stutter step with probability 1. | Test (TC-622) |
| FR-187-AC-3 | A variant of `Health` (ADR-024 §7.1) whose `tick` postcondition leaves a second Boolean field unconstrained: `weighted_steps` at the initial state returns `NotMarkov` naming the state key, `tick`, the drawn `fault` value and 2 post-states; `actions` returns one action whose draws each carry two successors. A variant whose postcondition is unsatisfiable for `fault = true` returns `NotMarkov` with 0 post-states from both. | Test (TC-622) |
| FR-187-AC-4 | A reward `refund = n - 3` on an operation with parameter `n: Int[0, 5]`, in a checked package read from the wire whose producer S3 did not check, refuses admission with `invalid_probabilistic_model`/`negative-reward` naming the operation, `refund` and `n = 0`. Over every state of `Service`, the set of transitions with positive probability under `Steady` equals FR-120's successor set. | Test (TC-622) |
| FR-187-AC-5 | `Service` under a workload with `Server::reset` at weight 0 and weight 1 on `Server::request` and `Server::attempt`: at every state where `reset` and another operation are enabled, `weighted_steps` gives `reset` no step and the other steps sum to 1; at a state where `reset` is the only enabled operation, its steps sum to 1; under weight 0 on all three operations every state gives the steps it gives under weight 1 on all three. A reward `refund = n - 3` over `n: Int[0, 5]` in a package that S3 checked never reaches `ModelSystem::new` (S3 refuses it, FR-185-AC-11); the same reward in a hand-built checked package read from the wire is refused at admission `invalid_probabilistic_model`/`negative-reward` naming `n = 0`. | Test (TC-2064) |
| FR-187-AC-6 | A model whose operation `Svc::serve(n: Int[0, 4])` declares the rewards `refund = n - 3` and then `credit = n - 2`, both negative at `n = 0`, is refused `invalid_probabilistic_model`/`negative-reward` naming `operation` `Svc::serve`, `reward` `credit` and `arguments` `[0]`, the first by (operation key, reward name), and not `refund`, the first declared; the same model admitted from its checked package read from the wire is refused with the identical record. | Test (TC-2064) |
| FR-187-AC-7 | In an expansion whose findings hold both an undefined and a refused contract conjunction, in either order, `guard_stop` returns `Undefined` naming the first undefined one (a contract with its clause, guarded transition and cause, or a protocol expression with its node and cause); with only refused conjunctions it returns `Refused`; with neither it returns none. At a state of a model with an undefined `pre` and a refused `pre`, `actions` and `weighted_steps` return `UndecidedSuccessor` whose `undefined` is the undefined contract; with only the refused `pre` it is `None`. An undefined contract of the abstract protocol side is not refuted by it: `Undefined(Protocol)` stays `relation-undetermined` (FR-148-AC-12), while an undefined concrete contract refutes (FR-142-AC-9). Every route that reads the findings gives the same result for the same findings (ADR-018 UE-6). | Test (TC-622) |

## Dependencies

- ADR-024 PM-1 to PM-6; ADR-018 SM-3, SM-4.
- [FR-120](FR-120-simulate-a-checked-package-s-state-family.md) (enumeration,
  successor relation, admission), [FR-125](FR-125-read-a-model-subject-s-behaviours-as-temporal-traces.md)
  (terminal stutter), [FR-185](FR-185-declare-random-parameters-workloads-and-rewards.md).

## References

- FSpec half, which owns the step probability, the Markov condition and the
  support graph in FSpec FR-181's successor relation: FSpec FR-406 (Linear
  STD-137).
- Owning ticket: Linear QSL-371.

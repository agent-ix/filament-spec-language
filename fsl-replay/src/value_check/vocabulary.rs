// SPDX-License-Identifier: AGPL-3.0-or-later
//! The value-check arm's domains, assignments, verdicts and replay evidence
//! (ADR-039 rank 0). Target selection and evaluation stay in the parent
//! module; the owned operations of `ParameterDomain` are in
//! `value_check::domain_walk`.

use filament_exact::{IntegerInterval, Value};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::BudgetStop;

/// What of a parameter's domain the arm cannot enumerate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnsupportedDomain {
    /// A parameter whose declared type is neither `Boolean` nor an integer
    /// type. The arm substitutes the `integer` domain kind only.
    ParameterType,
}

/// The values one parameter ranges over.
pub enum ParameterDomain {
    /// `Boolean`: `false` and `true`.
    Boolean,
    /// An integer type's inclusive bounds, restricted by the item's bounds.
    /// `None` when the restriction left no value.
    Integers(Option<IntegerInterval>),
    /// A finite enum or union domain, in the checked declaration's order.
    Values(Vec<Value>),
    /// A union whose payload domains are enumerated lazily under `max_cases`.
    /// Its payload domains are `Boolean` or `Integers` only: `union_domains`
    /// refuses any other payload (below, in the `position` match). Public
    /// construction may nest unions; their owned operations walk iteratively.
    Union(Vec<(filament_exact::UnionMember, Vec<ParameterDomain>)>),
    /// The mathematical `Integer`, which a bound must restrict.
    Unbounded,
    /// A type the arm does not enumerate.
    Unsupported(UnsupportedDomain),
}

/// The published default for `max_cases` (FSpec FR-483): the function-body
/// evaluations one assignment may spend when a caller names no case budget
/// (`evaluate` and `replay`). `fsl-analyze`'s value-validity descriptor
/// publishes the same value.
pub const DEFAULT_MAX_CASES: u64 = 1_048_576;

/// One assignment of a target's parameters, in declared order.
pub type Assignment = Vec<Value>;

/// Where an evaluation was undefined, and why.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndefinedAt {
    /// The `{node, occurrence}` of the innermost undefined subexpression.
    pub locus: OccurrenceKey,
    /// The catalogued reason the native evaluator reports.
    pub reason: &'static str,
}

/// A violation of the goal at one assignment.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Violation {
    /// `Some` when the goal had no value there (FSpec FR-484 "Clause and
    /// function application"); `None` when it was defined and false.
    pub undefined: Option<UndefinedAt>,
}

/// A violation the native replay reproduced: the only evidence of a
/// `refuted` arm outcome.
#[derive(Clone, Debug)]
pub struct ReproducedViolation {
    pub(super) assignment: Assignment,
    pub(super) violation: Violation,
    pub(super) package_wire:
        Option<Result<serde_json::Value, crate::outcome::counterexample::CounterexampleWireError>>,
}

impl ReproducedViolation {
    /// The violating assignment, in the target's parameter order.
    pub fn assignment(&self) -> &[Value] {
        &self.assignment
    }

    /// The violation the replay reproduced.
    pub fn violation(&self) -> &Violation {
        &self.violation
    }

    /// The assignment encoded with package-authenticated declarations, when replayed from bytes.
    pub fn package_wire(
        &self,
    ) -> Option<&Result<serde_json::Value, crate::outcome::counterexample::CounterexampleWireError>>
    {
        self.package_wire.as_ref()
    }
}

/// What evaluating one assignment showed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueCheckVerdict {
    /// The goal holds at the assignment.
    Holds,
    /// The goal is false or undefined at the assignment.
    Violated(Violation),
    /// The evaluation neither violated the claim nor showed it held: a
    /// `scalar-operation` assignment whose executed path did not reach the
    /// selected occurrence.
    NotDecisive,
    /// The evaluation stopped.
    Stopped(BudgetStop),
    /// A called function body is outside the checked package closure.
    CallNotEvaluable,
    /// A function body could not start within the remaining `max_cases`.
    CaseLimit,
    /// The evaluator refused: the result is defined but not admitted.
    Refused,
    /// The goal is undefined at the assignment but the package locates the
    /// undefined subexpression at no single `expression` occurrence, so the
    /// violation cannot be named: neither a refutation nor a pass.
    Unlocated,
}

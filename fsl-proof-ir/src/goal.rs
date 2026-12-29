// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shared checked assertion and its typed evaluation result.

use filament_exact::{Bounds, StorageBudget, Value};
use ix_trace_rs::implements;

use crate::rule::RuleKind;
use crate::shape::{QuantityDomain, ScalarLaw, Shape};
use crate::term::{
    BlockId, Diagnostic, DiagnosticCode, Eval, GoalId, Occurrence, Program, ProgramId,
    ProofRefusal, Site, SiteId, Slot,
};
use crate::transport::{admit, TransportError};

mod evaluate;

fn check_reached_value<'source>(
    program: &Program<'source>,
    site: &Site<'source>,
    value: &Value,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<(), ProofRefusal<'source>> {
    let refuse = |code| Diagnostic::at(code, program.original());
    if matches!(
        program.shape(site.shape()),
        Some(Shape::Ref(_) | Shape::Scalar(ScalarLaw::Quantity(QuantityDomain::Carrier(_))))
    ) {
        admit(program, site.shape(), value, bounds, storage).map_err(|error| match error {
            TransportError::Stopped(stop) => ProofRefusal::Stopped(stop),
            TransportError::MissingObservation(_) => refuse(DiagnosticCode::MissingMember).into(),
            _ => refuse(DiagnosticCode::InvalidProgram).into(),
        })?;
    } else if !site.read().read_domain().admits(value, bounds, storage)? {
        return Err(refuse(DiagnosticCode::InvalidProgram).into());
    }
    Ok(())
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct GoalRecord<'a> {
    pub(crate) id: GoalId,
    pub(crate) block: BlockId,
    pub(crate) condition: Slot,
    pub(crate) site: SiteId,
    pub(crate) origin: Occurrence<'a>,
}

/// What the original rule requires of the site's evaluation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GoalKind {
    /// The checked term must complete, regardless of its result's truth.
    Definedness,
    /// The checked Boolean term must be true.
    Truth,
}

/// The value of a completed goal evaluation.
#[derive(Debug)]
pub enum GoalValue {
    /// The completed original value under a definedness goal.
    Defined(Value),
    /// The original Boolean, including a completed false result.
    Truth(bool),
}

/// The local evidence subject for one assertion of one sealed program.
/// The backend still authenticates any persisted proof artifact separately.
///
/// ```compile_fail,E0616
/// use fsl_proof_ir::goal::EvidenceIdentity;
/// fn replace(mut id: EvidenceIdentity, other: EvidenceIdentity) {
///     id.goal = other.goal;
/// }
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EvidenceIdentity {
    program: ProgramId,
    goal: GoalId,
}

impl EvidenceIdentity {
    /// The original sealed program.
    pub const fn program(self) -> ProgramId {
        self.program
    }

    /// Its exact assertion.
    pub const fn goal(self) -> GoalId {
        self.goal
    }
}

/// A truth or definedness goal from the original checked program.
#[derive(Clone, Copy, Debug)]
pub struct Goal<'program, 'source> {
    program: &'program Program<'source>,
    record: &'program GoalRecord<'source>,
}

impl<'program, 'source> Goal<'program, 'source> {
    pub(crate) const fn new(
        program: &'program Program<'source>,
        record: &'program GoalRecord<'source>,
    ) -> Self {
        Self { program, record }
    }

    /// The exact semantic program and its original checked selection.
    pub const fn program(self) -> &'program Program<'source> {
        self.program
    }

    /// The rule that generated the obligation.
    pub const fn rule(self) -> RuleKind {
        self.program.kind()
    }

    /// The rule's original expectation of a completed evaluation.
    pub const fn kind(self) -> GoalKind {
        if self.rule().completion_goal() {
            GoalKind::Definedness
        } else {
            GoalKind::Truth
        }
    }

    /// The original selected assertion occurrence.
    pub const fn origin(self) -> Occurrence<'source> {
        self.record.origin
    }

    /// The region that evaluates this assertion.
    pub const fn block(self) -> BlockId {
        self.record.block
    }

    /// The original assertion site.
    pub const fn site(self) -> SiteId {
        self.record.site
    }

    /// The value or condition consumed by the original goal.
    pub const fn condition(self) -> Slot {
        self.record.condition
    }

    /// Identity shared by the emitter and the confirming evaluator.
    pub const fn evidence(self) -> EvidenceIdentity {
        EvidenceIdentity {
            program: self.program.id(),
            goal: self.record.id,
        }
    }

    /// Reify a result for this exact obligation under the original evaluation
    /// allowance. An evaluation result must inhabit the original domain.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn reify<Observations>(
        self,
        evidence: EvidenceIdentity,
        evaluation: Eval<Value, Observations>,
    ) -> Result<Eval<GoalValue, Observations>, ProofRefusal<'source>> {
        let refusal = |code| Diagnostic::at(code, self.program.original());
        if self.evidence() != evidence {
            return Err(refusal(DiagnosticCode::ForeignOwner).into());
        }
        let own = |site| {
            self.program
                .site_entry(site)
                .is_some()
                .then_some(())
                .ok_or_else(|| refusal(DiagnosticCode::ForeignOwner))
        };
        Ok(match evaluation {
            Eval::Val(value, observations) => {
                let site = self
                    .program
                    .site(self.site())
                    .ok_or_else(|| refusal(DiagnosticCode::ForeignOwner))?;
                let (bounds, storage) = self
                    .program
                    .evaluation
                    .ok_or_else(|| refusal(DiagnosticCode::MissingMember))?;
                check_reached_value(self.program, site, &value, (bounds, storage))?;
                let value = match (self.kind(), value) {
                    (GoalKind::Definedness, value) => GoalValue::Defined(value),
                    (GoalKind::Truth, Value::Boolean(value)) => GoalValue::Truth(value),
                    (GoalKind::Truth, _) => {
                        return Err(refusal(DiagnosticCode::InvalidProgram).into())
                    }
                };
                Eval::Val(value, observations)
            }
            Eval::Undefined(site, cause) => {
                own(site)?;
                Eval::Undefined(site, cause)
            }
            Eval::Refused(site, cause) => {
                own(site)?;
                Eval::Refused(site, cause)
            }
            Eval::Incomplete(site, cause) => {
                own(site)?;
                Eval::Incomplete(site, cause)
            }
            Eval::Stop(stop) => Eval::Stop(stop),
        })
    }
}

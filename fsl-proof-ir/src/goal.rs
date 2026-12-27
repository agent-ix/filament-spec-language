// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shared checked assertion and its typed evaluation result.

use filament_exact::Value;
use ix_trace_rs::implements;

use crate::rule::RuleKind;
use crate::term::{
    BlockId, Diagnostic, DiagnosticCode, Eval, GoalId, Occurrence, Program, ProgramId, SiteId, Slot,
};

#[derive(Clone, Copy, Debug)]
pub(crate) struct GoalRecord<'a> {
    pub(crate) id: GoalId,
    pub(crate) block: BlockId,
    pub(crate) condition: Slot,
    pub(crate) site: SiteId,
    pub(crate) origin: Occurrence<'a>,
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

/// A mandatory Boolean assertion from the original checked program.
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

    /// The Boolean value consumed by the assertion.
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

    /// Reify a result for this exact obligation. Both Boolean values are
    /// completed evaluations; only a true value satisfies the goal.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn reify<Observations>(
        self,
        evidence: EvidenceIdentity,
        evaluation: Eval<Value, Observations>,
    ) -> Result<Eval<bool, Observations>, Diagnostic<'source>> {
        let refusal = |code| Diagnostic::at(code, self.program.original());
        if self.evidence() != evidence {
            return Err(refusal(DiagnosticCode::ForeignOwner));
        }
        let own = |site| {
            self.program
                .site(site)
                .is_some()
                .then_some(())
                .ok_or_else(|| refusal(DiagnosticCode::ForeignOwner))
        };
        Ok(match evaluation {
            Eval::Val(Value::Boolean(value), observations) => Eval::Val(value, observations),
            Eval::Val(_, _) => return Err(refusal(DiagnosticCode::InvalidProgram)),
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

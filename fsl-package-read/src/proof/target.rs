// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rule targets and ordered members of the original checked proof item.

use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedNodeOwner, CheckedPackageV2,
    CheckedSchedulabilityClaimRef, CheckedSemanticNodeV2, CheckedTerm, CorrespondenceForm,
    ProtocolForm, RefinementStep, RelationForm, RequirementRecord, StateClauseKind, StateForm,
    TemporalForm,
};
use filament_exact::{Bounds, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_proof_ir::rule::{ClaimRoute, RuleKind};
use ix_trace_rs::implements;

use super::{
    local_node, InvariantProofMembers, NativeInvariantMembers, Occurrence, ProofJob,
    ProofSelectionRefusal, ProofSource,
};

/// The checked condition or obligation, with its original selected occurrence.
#[derive(Clone, Copy, Debug)]
pub struct ProofSubject<'a> {
    occurrence: Occurrence<'a>,
    body: &'a CheckedSemanticNodeV2,
}

impl<'a> ProofSubject<'a> {
    /// The source occurrence that owns this proof.
    pub const fn occurrence(self) -> Occurrence<'a> {
        self.occurrence
    }

    /// The admitted target from which the rule reads its operands.
    pub const fn body(self) -> &'a CheckedSemanticNodeV2 {
        self.body
    }
}

/// An original operation anchor and the exact frame retained by its body.
#[derive(Clone, Copy, Debug)]
pub struct CheckedInvocation<'a> {
    anchor: &'a CheckedSemanticNodeV2,
    frame: &'a CheckedSemanticNodeV2,
}

impl<'a> CheckedInvocation<'a> {
    /// The checked operation anchor.
    pub const fn anchor(self) -> &'a CheckedSemanticNodeV2 {
        self.anchor
    }

    /// The frame selected by the anchor's typed reference.
    pub const fn frame(self) -> &'a CheckedSemanticNodeV2 {
        self.frame
    }
}

/// The independent obligations retained from the selected checked target.
#[non_exhaustive]
pub enum ProofTarget<'a> {
    /// One ordinary rule, with an operation invocation where the source requires it.
    #[non_exhaustive]
    Rule {
        /// The original subject.
        subject: ProofSubject<'a>,
        /// The closed rule vocabulary.
        kind: RuleKind,
        /// The original operation when the rule names an operation context.
        call: Option<CheckedInvocation<'a>>,
    },
    /// An initial-state member followed by preservation over every checked operation.
    #[non_exhaustive]
    Invariant {
        /// The original invariant selected for both rules.
        subject: ProofSubject<'a>,
        /// Complete operation census in the checked reader's declaration order.
        members: InvariantProofMembers<'a>,
    },
    /// Initialization and the effective operations of an original native source object.
    #[non_exhaustive]
    NativeInvariant {
        /// The original invariant selected for initialization and preservation.
        subject: ProofSubject<'a>,
        /// The original checker-owned operation declarations in effective order.
        members: NativeInvariantMembers<'a>,
    },
    /// A temporal goal and its ordered fairness obligations.
    #[non_exhaustive]
    Temporal {
        /// The original temporal assertion, including its clock and body.
        subject: ProofSubject<'a>,
        /// The exact member terms of the original fairness argument.
        fairness: &'a [CheckedTerm],
    },
    /// The original refinement and its ordered step relation members.
    #[non_exhaustive]
    Refinement {
        /// The original related state and history observations.
        subject: ProofSubject<'a>,
        /// The originally checked steps, in producer order.
        steps: &'a [RefinementStep],
    },
    /// A schedulability claim for the dedicated analysis route. Its bound
    /// release and mode-switch premises are part of this checked loan.
    #[non_exhaustive]
    Schedulability {
        /// The original declaration and request occurrence.
        subject: ProofSubject<'a>,
        /// The admitted schedulability contract at that occurrence.
        claim: CheckedSchedulabilityClaimRef<'a>,
    },
    /// The selected target belongs to the package's dedicated analysis reader.
    #[non_exhaustive]
    Analysis(ProofSubject<'a>),
}

impl<'a> ProofTarget<'a> {
    /// The original subject of every member.
    pub const fn subject(&self) -> ProofSubject<'a> {
        match self {
            Self::Rule { subject, .. }
            | Self::Invariant { subject, .. }
            | Self::NativeInvariant { subject, .. }
            | Self::Temporal { subject, .. }
            | Self::Refinement { subject, .. }
            | Self::Schedulability { subject, .. }
            | Self::Analysis(subject) => *subject,
        }
    }
}

impl<'a> ProofJob<'a> {
    /// Read the selected target and its complete checked member census.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn target(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ProofTarget<'a>, ProofSelectionRefusal> {
        self.target_with_source(None, bounds, storage)
    }

    /// Read a target with the already selected native unit, when it owns
    /// source-only facts required for the proof.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn target_with_source(
        &self,
        source: Option<(&'a crate::CheckedPackage, &OccurrenceKey)>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ProofTarget<'a>, ProofSelectionRefusal> {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        let original = self.original();
        let package = original.package();
        let subject = ProofSubject {
            occurrence: original,
            body: original.original(),
        };
        let record = match self.source() {
            ProofSource::Function(_) => return Ok(rule(subject, RuleKind::Function, None)),
            ProofSource::Requirement(row) => row.record.as_ref(),
        };
        if matches!(record, Some(RequirementRecord::ValueValidity(_))) {
            return Ok(rule(subject, RuleKind::Value, None));
        }
        let kind = package.node_kind(&subject.body.node_id);
        let anchor = match record {
            Some(RequirementRecord::OperationContract(record)) => record.operation.as_ref(),
            _ => None,
        };
        match kind {
            Some(CheckedNodeKind::Claim(form)) => match ClaimRoute::from_form(form) {
                ClaimRoute::Rule(kind) => Ok(rule(subject, kind, None)),
                ClaimRoute::Analysis => Ok(ProofTarget::Analysis(subject)),
                ClaimRoute::TimingMembers => {
                    for claim in package.schedulability_claims() {
                        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
                        if claim.declaration() == original.node()
                            && claim.occurrence() == original.site()
                        {
                            return Ok(ProofTarget::Schedulability { subject, claim });
                        }
                    }
                    Err(ProofSelectionRefusal::Target)
                }
                ClaimRoute::Operation => Err(ProofSelectionRefusal::Target),
                ClaimRoute::VerificationTarget => {
                    Err(ProofSelectionRefusal::VerificationTargetMissing)
                }
            },
            Some(CheckedNodeKind::Function(_)) => Ok(rule(subject, RuleKind::Function, None)),
            Some(CheckedNodeKind::State(StateForm::StateClause)) => {
                state_clause(self, subject, anchor, source, bounds, storage)
            }
            Some(CheckedNodeKind::State(StateForm::Frame)) => {
                let binding = invocation(
                    package,
                    anchor.ok_or(ProofSelectionRefusal::Target)?,
                    bounds,
                )?;
                if !std::ptr::eq(binding.frame(), subject.body) {
                    return Err(ProofSelectionRefusal::Target);
                }
                Ok(rule(subject, RuleKind::Frame, Some(binding)))
            }
            Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause)) => {
                let CheckedTerm::Application { arguments, .. } = &subject.body.body else {
                    return Err(ProofSelectionRefusal::Target);
                };
                let [_, _, _, _, CheckedTerm::Aggregate { members, .. }, _] = arguments.as_slice()
                else {
                    return Err(ProofSelectionRefusal::Target);
                };
                Ok(ProofTarget::Temporal {
                    subject,
                    fairness: members,
                })
            }
            Some(CheckedNodeKind::Temporal(TemporalForm::Fairness)) => {
                Ok(rule(subject, RuleKind::Fairness, None))
            }
            Some(CheckedNodeKind::Temporal(TemporalForm::Deadline)) => {
                Ok(ProofTarget::Analysis(subject))
            }
            Some(CheckedNodeKind::Protocol(
                ProtocolForm::ProtocolClause
                | ProtocolForm::ProtocolReference
                | ProtocolForm::Obligation,
            )) => Ok(rule(subject, RuleKind::Protocol, None)),
            Some(CheckedNodeKind::Relation(RelationForm::Refinement)) => {
                let CheckedTerm::Refinement { steps, .. } = &subject.body.body else {
                    return Err(ProofSelectionRefusal::Target);
                };
                Ok(ProofTarget::Refinement { subject, steps })
            }
            Some(CheckedNodeKind::Correspondence(
                CorrespondenceForm::ImplementationGuarantee
                | CorrespondenceForm::ComponentComposition,
            )) => Ok(rule(subject, RuleKind::Refinement, None)),
            Some(
                CheckedNodeKind::Hybrid(_)
                | CheckedNodeKind::TimedModel(_)
                | CheckedNodeKind::Probabilistic(_),
            ) => Ok(ProofTarget::Analysis(subject)),
            _ => Err(ProofSelectionRefusal::Target),
        }
    }
}

fn rule<'a>(
    subject: ProofSubject<'a>,
    kind: RuleKind,
    call: Option<CheckedInvocation<'a>>,
) -> ProofTarget<'a> {
    ProofTarget::Rule {
        subject,
        kind,
        call,
    }
}

fn state_clause<'a>(
    job: &ProofJob<'a>,
    subject: ProofSubject<'a>,
    recorded: Option<&CheckedNodeId>,
    source: Option<(&'a crate::CheckedPackage, &OccurrenceKey)>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ProofTarget<'a>, ProofSelectionRefusal> {
    let package = subject.occurrence.package();
    let CheckedTerm::Application {
        operation,
        arguments,
        ..
    } = &subject.body.body
    else {
        return Err(ProofSelectionRefusal::Target);
    };
    let kind = operation
        .state_clause_kind()
        .ok()
        .flatten()
        .ok_or(ProofSelectionRefusal::Target)?;
    match kind {
        StateClauseKind::Precondition | StateClauseKind::Postcondition => {
            let [_, anchor, _] = arguments.as_slice() else {
                return Err(ProofSelectionRefusal::Target);
            };
            let call = invocation(
                package,
                reference(anchor).ok_or(ProofSelectionRefusal::Target)?,
                bounds,
            )?;
            if let Some(recorded) = recorded {
                let record = invocation(package, recorded, bounds)?;
                if !std::ptr::eq(record.frame(), call.frame()) {
                    return Err(ProofSelectionRefusal::Target);
                }
            }
            let rule_kind = match kind {
                StateClauseKind::Precondition => RuleKind::Precondition,
                _ => RuleKind::Postcondition,
            };
            Ok(rule(subject, rule_kind, Some(call)))
        }
        StateClauseKind::Invariant => {
            let [_, context, _] = arguments.as_slice() else {
                return Err(ProofSelectionRefusal::Target);
            };
            let context = reference(context).ok_or(ProofSelectionRefusal::Target)?;
            if matches!(
                package.node(context).and_then(|node| node.owner.as_ref()),
                Some(CheckedNodeOwner::Source { .. })
            ) {
                let (source, occurrence) = source.ok_or(ProofSelectionRefusal::Target)?;
                let members = super::source_invariant::borrow_members(
                    subject.occurrence,
                    context,
                    source,
                    occurrence,
                    bounds,
                    storage,
                )?;
                return Ok(ProofTarget::NativeInvariant { subject, members });
            }
            let members = job.invariant_members(None, (bounds, storage))?;
            Ok(ProofTarget::Invariant { subject, members })
        }
        StateClauseKind::Constraint => Ok(rule(subject, RuleKind::Constraint, None)),
    }
}

fn invocation<'a>(
    package: &'a CheckedPackageV2,
    anchor: &CheckedNodeId,
    bounds: &Bounds,
) -> Result<CheckedInvocation<'a>, ProofSelectionRefusal> {
    let anchor = local_node(package, anchor, bounds)?.ok_or(ProofSelectionRefusal::Target)?;
    let CheckedTerm::OperationAnchorBody(body) = &anchor.body else {
        return Err(ProofSelectionRefusal::Target);
    };
    let [_, _, CheckedTerm::Binding { value, .. }] = &body.members else {
        return Err(ProofSelectionRefusal::Target);
    };
    let frame = reference(value).ok_or(ProofSelectionRefusal::Target)?;
    let frame = local_node(package, frame, bounds)?.ok_or(ProofSelectionRefusal::Target)?;
    Ok(CheckedInvocation { anchor, frame })
}

fn reference(term: &CheckedTerm) -> Option<&CheckedNodeId> {
    match term {
        CheckedTerm::Reference { target } => Some(target),
        _ => None,
    }
}

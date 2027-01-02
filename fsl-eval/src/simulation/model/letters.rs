// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-125 Instancing, FR-107: the production [`ModelLetters`] of a checked
//! temporal clause over a [`ModelSystem`].
//!
//! A `holds` atom is evaluated through the one clause evaluator (FR-107)
//! over the state's synthesized observation, as a state-graph predicate is
//! ([`super::state_predicate`]). The clause's `over` parameter is bound to
//! the state's own reference to the object under the instance's key, matched
//! by key across every population that overlaps the parameter's type, never
//! by comparing the whole reference.
//!
//! Where no such object conforms to the parameter's type, or none is held
//! under the key, the clause is evaluated with the parameter at that key: a
//! read through it is `absent-key` undefined, but its use as the reference
//! operand of a `lookup<T>(p, x)`, the guard, is not, so the guard is false
//! where `p` holds no conforming object under the key (FR-125 Instancing). An
//! atom that does not read the parameter is evaluated normally.

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_checked::model::state_graph::StatePredicate;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::{CaptureSite, CheckedTemporalClause};
use filament_checked::CheckedNode;
use filament_eval::FamilyOutcome;
use filament_exact::{EffectiveId, NodeKey, ObjectReference, Outcome, Stop, Value, ValueType};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::{catalog::InternalFault, declaration::EnvironmentError};
use fsl_foundation::stop_record::StopRecord;
use fsl_semantics::model::footprint::{
    FootprintDerivationError, FootprintRefusal, SymbolicLocation,
};
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::StepPosition;
use fsl_semantics::model::observation::{AdmissionFailure, Observation};
use ix_trace_rs::implements;

use super::contracts::{verdict, ClauseEvaluationVerdict};
use super::reference_bindings::ReferenceBinding;
use super::walk::{rows_of, stop, Row};
use super::{
    state_document, BorrowedPredicateError, BoundPredicateReader, ClauseOutcome, ModelSimState,
    ModelSystem, PredicateReading, BROKEN,
};
use crate::automaton::{Atom, Letter};
use crate::context::EvalContext;
use crate::model_subject::{
    AtomStop, C4MaterializedPosition, ModelInstance, ModelLetters, TimedLetter, TimedLetterLocus,
    TimedLetterPlan,
};
use crate::simulation::protocol::StepReads;
use crate::simulation::StateKey;
use crate::temporal::{AtomReading, CaptureReading};
use crate::value::{
    evaluate_state_predicate_at_absent_key_with_reference_bindings,
    evaluate_state_predicate_with_reference_bindings,
};

/// Why a clause has no [`ClauseLetters`].
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum LettersRefusal {
    /// Exact consuming-use evaluation needs the package's reference execution.
    #[error("the package's reference execution is unavailable")]
    ReferenceExecutionUnavailable,
    /// The actual selected clause's native preparation or consuming use refused.
    #[error(transparent)]
    PackagePlanProjection(fsl_package_read::BareUseProjectionRefusal),
    /// A package capture or holds projection has no readable footprint.
    #[error(transparent)]
    PackageCaptureReads(#[from] FootprintRefusal),
    /// A package hyper reference literal projection could not be admitted.
    #[error("package hyper reference literal projection was refused: {0:?}")]
    PackageHyperReferenceProjection(fsl_package_read::BareClauseRefusal),
    /// The checked hyper clause has no package occurrence to authenticate.
    #[error("the checked hyper clause has no package occurrence")]
    HyperClauseOccurrenceMissing,
    /// The clause's `over` parameter is not an object reference, so the
    /// clause has no instance (FR-125 Instancing).
    #[error("the clause's `over` parameter is not an object reference")]
    OverNotReference,
    /// The `over` parameter's object type is declared by no model of the
    /// subject, so no reference to an object of it can be formed.
    #[error("the clause's `over` object type is declared by no model of the subject")]
    OverTypeUndeclared,
    /// A hyper clause's letters were given other than one system for each of
    /// the clause's trace variables (FR-487).
    #[error("a hyper clause needs one model system for each of its trace variables")]
    ComponentsMismatch,
    /// A hyper clause's components resolve at least one reference literal
    /// differently at subject admission (FR-1000-AC-11).
    #[error(
        "hyper components {components:?} disagree on reference literal {object_type}#{identity}: {bindings:?}"
    )]
    ReferenceBindingsDisagree {
        /// The effective object type named by the literal.
        object_type: String,
        /// The UTF-8 identity bytes, rendered as lowercase hexadecimal.
        identity: String,
        /// The first component and the component with a differing binding.
        components: Vec<usize>,
        /// The resolved binding for each reported component.
        bindings: Vec<String>,
    },
    /// A separately checked hyper clause contains a literal that the
    /// component subject cannot admit.
    #[error("hyper reference literal admission failed: {0}")]
    ReferenceBindingsAdmission(fsl_semantics::model::observation::AdmissionFailure),
    /// Cancellation, a value limit or a storage limit stopped the
    /// preparation; the stop is carried unchanged and is no verdict.
    #[error("letter preparation stopped: {0:?}")]
    Stopped(StopRecord),
    /// A native allocator refused the requested bytes.
    #[error("letter preparation allocation failed for {requested_bytes} bytes")]
    Allocation { requested_bytes: usize },
    /// A kernel refusal was not a caller stop.
    #[error("letter preparation fault: {0:?}")]
    Fault(filament_semantic_value::catalog::CatalogCode),
}

impl From<Stop> for LettersRefusal {
    fn from(stop: Stop) -> Self {
        match crate::simulation::ExpansionFailure::from_stop(stop) {
            crate::simulation::ExpansionFailure::Stopped(record) => Self::Stopped(record),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::Allocation { requested_bytes }
            }
            failure @ (crate::simulation::ExpansionFailure::Fault(_)
            | crate::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                Self::Fault(failure.catalog_code())
            }
        }
    }
}

impl From<fsl_foundation::stop_record::StopRecord> for LettersRefusal {
    fn from(record: fsl_foundation::stop_record::StopRecord) -> Self {
        Self::Stopped(record)
    }
}

impl From<fsl_package_read::BareUseProjectionRefusal> for LettersRefusal {
    fn from(failure: fsl_package_read::BareUseProjectionRefusal) -> Self {
        match failure.stop() {
            Some(stop) => Self::from(stop.clone()),
            None => Self::PackagePlanProjection(failure),
        }
    }
}

impl From<FootprintDerivationError> for LettersRefusal {
    fn from(error: FootprintDerivationError) -> Self {
        match error {
            FootprintDerivationError::Refused(refusal) => Self::PackageCaptureReads(refusal),
            FootprintDerivationError::Stopped(stop) => Self::Stopped(stop),
            FootprintDerivationError::Allocation { requested_bytes } => {
                Self::Allocation { requested_bytes }
            }
            FootprintDerivationError::Fault(_) => Self::Fault(BROKEN),
        }
    }
}

/// A reference-literal admission failure; a stop stays the stop it is.
fn binding_refusal(failure: AdmissionFailure) -> LettersRefusal {
    match failure {
        AdmissionFailure::Stopped(stop) => LettersRefusal::from(stop),
        AdmissionFailure::Recorded(record) => LettersRefusal::Stopped(record),
        other => LettersRefusal::ReferenceBindingsAdmission(other),
    }
}

/// A caller-budgeted letter preparation stopped in admission or accounting.
#[derive(Debug, thiserror::Error)]
pub enum LettersPreparationError {
    /// The existing clause/reference-binding admission refusal.
    #[error(transparent)]
    Admission(#[from] LettersRefusal),
    /// Original representation accounting, cancellation or storage refusal.
    #[error(transparent)]
    Policy(#[from] crate::automaton::PolicyStateError),
}

/// Immutable checked bindings shared by separate source-policy reads.
/// Each reader owns its observations and failures for only that read scope.
pub struct PreparedClauseLetters<'s, 'a> {
    identity: IdentityLimits,
    system: &'s ModelSystem<'a>,
    node: ClauseSource<'s>,
    /// Base package bindings extended with literals from this separately
    /// checked temporal clause.
    reference_bindings: std::borrow::Cow<'s, super::reference_bindings::ReferenceBindings>,
    capture_reads: Vec<usize>,
    capture_atoms: Vec<usize>,
    parameter: &'s EffectiveId,
    /// The declaration key of the parameter's object type.
    type_key: &'s DeclarationKey,
    overlapping: Vec<&'s DeclarationKey>,
    /// The step identities the clause reads, resolved when the letters are
    /// prepared so a stop is reported then, never read as unknown reads.
    step_reads: StepReads,
    /// Shared read classes for checked formula atoms, prepared under the same
    /// caller budget as the clause bindings.
    atom_classes: crate::temporal::AtomClasses,
}

enum Preparation<'s, 'a> {
    Owned(Box<PreparedClauseLetters<'s, 'a>>),
    Borrowed(&'s PreparedClauseLetters<'s, 'a>),
}

pub(super) struct BorrowedPositionReceiver {
    object: ObjectReference,
    absent: Option<PopulationKey>,
}

pub(super) type BorrowedPopulation = Result<Option<filament_exact::Refusal>, AdmissionFailure>;

#[derive(Clone, Copy)]
pub(super) enum PositionMembers<'a> {
    Packed(&'a [(&'a DeclarationKey, &'a ObjectReference)]),
    Materialized(&'a [Row]),
}

pub(super) fn require_borrowed_population(
    population: &BorrowedPopulation,
) -> Result<(), super::BorrowedPredicateError> {
    match population {
        Ok(None) => Ok(()),
        Ok(Some(refusal)) => {
            Err(AtomStop::Refused(Box::new(ClauseOutcome::KernelRefused(refusal.clone()))).into())
        }
        Err(AdmissionFailure::Stopped(stop)) => Err(AtomStop::from(stop.clone()).into()),
        Err(AdmissionFailure::Recorded(record)) => Err(AtomStop::Stopped(record.clone()).into()),
        Err(AdmissionFailure::Fault(fault)) => Err(AtomStop::Fault(fault.clone()).into()),
        Err(failure) => Err(super::BorrowedPredicateError::Admission(failure.clone())),
    }
}

impl<'s, 'a> std::ops::Deref for Preparation<'s, 'a> {
    type Target = PreparedClauseLetters<'s, 'a>;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Owned(prepared) => prepared,
            Self::Borrowed(prepared) => prepared,
        }
    }
}

impl<'a> PreparedClauseLetters<'_, 'a> {
    pub(super) fn matches_borrowed_model(&self, system: &ModelSystem<'_>) -> bool {
        std::ptr::eq(self.system, system)
    }

    pub(super) fn check_borrowed_binding(
        &self,
        instance: &ModelInstance,
    ) -> Result<(), super::BorrowedPredicateError> {
        self.check_position_binding(instance)?;
        if self.step_reads.reads_any() {
            return Err(super::BorrowedPredicateError::ProtocolStepRequired);
        }
        Ok(())
    }

    pub(crate) fn check_instance(
        &self,
        instance: &ModelInstance,
    ) -> Result<(), BorrowedPredicateError> {
        if !self.overlapping.contains(&&instance.population)
            || !self
                .system
                .universes
                .get(&instance.population)
                .is_some_and(|keys| keys.contains(&instance.key))
        {
            return Err(stop(BROKEN).into());
        }
        Ok(())
    }

    fn check_position_binding(
        &self,
        instance: &ModelInstance,
    ) -> Result<(), BorrowedPredicateError> {
        self.check_instance(instance)?;
        if matches!(
            self.node,
            ClauseSource::Package {
                use_claim: None,
                ..
            }
        ) {
            return Err(super::BorrowedPredicateError::MissingClaim);
        }
        Ok(())
    }

    #[implements("FR-1097-AC-10")]
    pub(super) fn read_borrowed_activation(
        &self,
        receiver: &BorrowedPositionReceiver,
        objects: &fsl_semantics::model::object_environment::ObjectEnvironment,
        field: Option<&crate::value::RowFieldRead<'_>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, super::BorrowedPredicateError> {
        let over = Value::Reference(receiver.object.clone());
        let absent = receiver.absent.as_ref();
        let evaluation = match self.node {
            ClauseSource::Source(node) => {
                let package = self.system.source_package().ok_or_else(|| stop(BROKEN))?;
                let claim = filament_semantic_value::provenance::OccurrenceKey::new(
                    node.identity().clone(),
                    node.claim().clone(),
                );
                crate::value::evaluate_model_guard_at_claim_with_rows(
                    package,
                    node.identity(),
                    over,
                    absent,
                    objects,
                    &self.reference_bindings,
                    ctx,
                    &claim,
                    field,
                )
                .map_err(|failure| borrowed_letter_failure(failure.into()))?
            }
            ClauseSource::Package {
                key,
                use_claim: Some(claim),
                ..
            } => {
                let package = self
                    .system
                    .input()
                    .package_owner()
                    .ok_or_else(|| stop(BROKEN))?
                    .package();
                crate::value::evaluate_model_guard_for_use_with_rows(
                    package,
                    key,
                    over,
                    absent,
                    objects,
                    &self.reference_bindings,
                    ctx,
                    claim,
                    field,
                )
                .map_err(borrowed_letter_failure)?
            }
            ClauseSource::Package {
                use_claim: None, ..
            } => {
                return Err(super::BorrowedPredicateError::MissingClaim);
            }
        };
        Ok(reading(evaluation.outcome, evaluation.location.as_ref())?)
    }

    #[implements("FR-1097-AC-10")]
    pub(super) fn read_borrowed_captures(
        &self,
        instance: &ModelInstance,
        receiver: &BorrowedPositionReceiver,
        objects: &fsl_semantics::model::object_environment::ObjectEnvironment,
        field: Option<&crate::value::RowFieldRead<'_>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(CaptureReading, Vec<Value>), super::BorrowedPredicateError> {
        let object = &receiver.object;
        let absent = receiver.absent.as_ref();
        let clause = self.clause();
        let binders = 1 + usize::from(clause.trigger().is_some());
        let mut values = Vec::new();
        for (index, (name, _)) in clause.captures().iter().enumerate() {
            let evaluation = match self.node {
                ClauseSource::Source(node) => {
                    let package = self.system.source_package().ok_or_else(|| stop(BROKEN))?;
                    let (body, slots) = node
                        .captures()
                        .get(index)
                        .map(|(body, slots)| (body.root(), *slots))
                        .ok_or_else(|| fault("engine-reads-the-typed-captures-of-a-clause"))?;
                    let (arguments, absent) = capture_arguments(
                        object,
                        binders,
                        &values,
                        absent.is_some().then_some(instance),
                        ctx,
                    )?;
                    crate::value::evaluate_capture_with_rows(
                        package,
                        &Condition { body, slots },
                        objects,
                        arguments,
                        absent,
                        Some(&self.reference_bindings),
                        ctx,
                        field,
                    )
                    .map_err(AtomStop::Fault)?
                }
                ClauseSource::Package {
                    key,
                    use_claim: Some(claim),
                    ..
                } => {
                    let package = self
                        .system
                        .input()
                        .package_owner()
                        .ok_or_else(|| stop(BROKEN))?
                        .package();
                    crate::value::evaluate_model_capture_with_rows(
                        package,
                        key,
                        index,
                        Value::Reference(object.clone()),
                        absent,
                        &values,
                        objects,
                        &self.reference_bindings,
                        ctx,
                        Some(claim),
                        field,
                    )
                    .map_err(borrowed_letter_failure)?
                }
                ClauseSource::Package {
                    use_claim: None, ..
                } => {
                    return Err(super::BorrowedPredicateError::MissingClaim);
                }
            };
            if let Some(reading) = capture_reading(name, evaluation, &mut values)? {
                return Ok((reading, values));
            }
        }
        Ok((CaptureReading::Fixed, values))
    }

    #[implements("FR-1097-AC-10")]
    pub(super) fn borrowed_position_receiver<'r>(
        &self,
        cached: &'r mut Option<BorrowedPositionReceiver>,
        instance: &ModelInstance,
        members: PositionMembers<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<&'r BorrowedPositionReceiver, super::BorrowedPredicateError> {
        match cached {
            Some(receiver) => Ok(receiver),
            None => {
                let bound = match members {
                    PositionMembers::Packed(members) => {
                        self.bound(members.iter().copied(), instance, ctx)
                    }
                    PositionMembers::Materialized(rows) => self.bound(
                        rows.iter().map(|row| (&row.population, &row.reference)),
                        instance,
                        ctx,
                    ),
                }?;
                let absent = bound
                    .is_none()
                    .then(|| PopulationKey::from_declaration(&instance.population));
                let object = match bound {
                    Some(reference) => reference,
                    None => self.key_reference(instance, ctx)?,
                };
                Ok(cached.insert(BorrowedPositionReceiver { object, absent }))
            }
        }
    }

    pub(super) fn validate_borrowed_captures(
        &self,
        captures: &[Value],
        ctx: &EvalContext<'_>,
    ) -> Result<(), super::BorrowedPredicateError> {
        let declared = self.clause().captures();
        if captures.len() != declared.len() {
            return Err(super::BorrowedPredicateError::CaptureCount {
                expected: declared.len(),
                actual: captures.len(),
            });
        }
        for (index, ((_, value_type), value)) in declared.iter().zip(captures).enumerate() {
            if !self
                .system
                .types
                .admits(value_type, value, ctx.bounds(), ctx.builder())
                .map_err(|error| match error {
                    EnvironmentError::Stopped(stop) => super::BorrowedPredicateError::Expansion(
                        crate::simulation::ExpansionFailure::from_stop(stop),
                    ),
                    EnvironmentError::Failure(failure) => {
                        crate::value::TemporalUseFailure::from(filament_eval::CallFailure::Body(
                            Box::new(filament_eval::BodyFailure::FsvEnvironment { failure }),
                        ))
                        .into()
                    }
                })?
            {
                return Err(super::BorrowedPredicateError::CaptureType { index });
            }
        }
        Ok(())
    }

    pub(super) fn check_borrowed_atom(
        &self,
        atom: FormulaNodeId,
    ) -> Result<(), super::BorrowedPredicateError> {
        if !matches!(
            self.clause().formula().nodes().get(atom.index()),
            Some(filament_checked::model::temporal::FormulaNode::Holds)
        ) {
            return Err(stop(BROKEN).into());
        }
        Ok(())
    }

    pub(super) fn atom_reads_captures(&self, atom: FormulaNodeId) -> bool {
        match self.node {
            ClauseSource::Source(node) => node.atom_reads_captures(atom),
            ClauseSource::Package { .. } => self.capture_atoms.binary_search(&atom.index()).is_ok(),
        }
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "The evaluator uses the original checked binding and row loan"
    )]
    #[implements("FR-1097-AC-10")]
    pub(super) fn read_borrowed_atom(
        &self,
        atom: FormulaNodeId,
        receiver: &BorrowedPositionReceiver,
        captures: &[Value],
        objects: &fsl_semantics::model::object_environment::ObjectEnvironment,
        field: Option<&crate::value::RowFieldRead<'_>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<super::PredicateReading, super::BorrowedPredicateError> {
        let over = Value::Reference(receiver.object.clone());
        let absent = receiver.absent.as_ref();
        let system = self.system;
        let evaluation = match self.node {
            ClauseSource::Source(node) => {
                let package = system.source_package().ok_or_else(|| stop(BROKEN))?;
                let claim = filament_semantic_value::provenance::OccurrenceKey::new(
                    node.identity().clone(),
                    node.claim().clone(),
                );
                crate::value::evaluate_model_holds_at_claim_with_rows(
                    package,
                    &crate::value::HoldsAtom {
                        clause: node.identity().clone(),
                        position: atom.index(),
                    },
                    over,
                    absent,
                    captures,
                    objects,
                    &self.reference_bindings,
                    ctx,
                    &claim,
                    field,
                )
                .map_err(crate::value::TemporalUseFailure::from)?
            }
            ClauseSource::Package {
                key,
                use_claim: Some(claim),
                ..
            } => {
                let package = system
                    .input()
                    .package_owner()
                    .ok_or_else(|| stop(BROKEN))?
                    .package();
                crate::value::evaluate_model_holds_for_use_with_rows(
                    package,
                    &crate::value::HoldsAtom {
                        clause: key.clone(),
                        position: atom.index(),
                    },
                    over,
                    absent,
                    captures,
                    objects,
                    &self.reference_bindings,
                    system.types,
                    ctx,
                    claim,
                    field,
                )?
            }
            ClauseSource::Package {
                use_claim: None, ..
            } => return Err(super::BorrowedPredicateError::MissingClaim),
        };
        system.check_replay_evaluation(&evaluation.outcome)?;
        let location = evaluation.location;
        super::state_predicate::reading_from_verdict(
            verdict(evaluation.outcome, location.as_ref()),
            location,
        )
        .map_err(Into::into)
    }

    /// Bind the first overlapping object's actual reference at this key.
    fn bound<'r>(
        &self,
        members: impl Iterator<Item = (&'r DeclarationKey, &'r ObjectReference)>,
        instance: &ModelInstance,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ObjectReference>, crate::simulation::ExpansionFailure> {
        for (population, reference) in members {
            if reference.object().as_str() == instance.key
                && self.overlapping.contains(&population)
                && self
                    .system
                    .types
                    .conforms(
                        reference.object_type(),
                        self.parameter,
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .map_err(crate::simulation::ExpansionFailure::from_stop)?
            {
                return Ok(Some(reference.clone()));
            }
        }
        Ok(None)
    }

    fn key_reference(
        &self,
        instance: &ModelInstance,
        ctx: &EvalContext<'_>,
    ) -> Result<ObjectReference, AdmissionFailure> {
        self.system.model.object_reference(
            self.type_key,
            &instance.key,
            ctx.bounds(),
            ctx.builder(),
        )
    }

    pub(super) fn borrowed_population_refusal(
        &self,
        objects: &fsl_semantics::model::object_environment::ObjectEnvironment,
        ctx: &EvalContext<'_>,
    ) -> BorrowedPopulation {
        let count_for = |model: &str, population: &str| {
            self.system.populations().iter().find_map(|candidate| {
                (candidate.key.package == model && candidate.key.node == population).then(|| {
                    let key = PopulationKey::from_declaration(&candidate.key);
                    let count = objects.population_members(&key).map_or(0, <[_]>::len);
                    u64::try_from(count).unwrap_or(u64::MAX)
                })
            })
        };
        self.population_refusal(&count_for, ctx)
    }

    pub(super) fn check_borrowed_population(
        &self,
        objects: &fsl_semantics::model::object_environment::ObjectEnvironment,
        ctx: &EvalContext<'_>,
    ) -> Result<(), super::BorrowedPredicateError> {
        require_borrowed_population(&self.borrowed_population_refusal(objects, ctx))
    }

    fn population_refusal(
        &self,
        count_for: &dyn Fn(&str, &str) -> Option<u64>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<filament_exact::Refusal>, AdmissionFailure> {
        let (clause, key, claim) = match self.node {
            ClauseSource::Source(node) => (
                node.clause(),
                node.identity(),
                Some(filament_semantic_value::provenance::OccurrenceKey::new(
                    node.identity().clone(),
                    node.claim().clone(),
                )),
            ),
            ClauseSource::Package {
                clause,
                key,
                use_claim,
                ..
            } => (clause, key, use_claim.cloned()),
        };
        self.system.evaluator().temporal_population_refusal(
            clause,
            key,
            claim.as_ref(),
            count_for,
            ctx.bounds(),
            ctx.builder(),
        )
    }

    /// The original clause whose selected policy terms this reader borrows.
    pub fn clause(&self) -> &CheckedTemporalClause {
        self.node.clause()
    }

    /// The authenticated clause occurrence used in this preparation.
    pub fn source(&self) -> ClauseSource<'_> {
        self.node
    }

    /// Authenticated package indices whose Holds bind a capture.
    pub fn package_capture_atoms(&self) -> &[usize] {
        &self.capture_atoms
    }

    /// Read with fresh transient state, borrowing only this checked preparation.
    #[must_use]
    #[implements("FSpec-FR-803-AC-3")]
    pub fn reader(&self) -> ClauseLetters<'_, 'a> {
        ClauseLetters::from_preparation(Preparation::Borrowed(self))
    }
}

type ObservedCache = RefCell<Option<(StateKey, Option<Arc<StepPosition>>, Rc<Observed>)>>;

/// The `holds` atoms of one checked temporal clause, read at the states of a
/// [`ModelSystem`].
///
/// A refused or faulted `holds` evaluation (for example an authored
/// population bound exceeded, FR-380, or a population a snapshot does not
/// list complete), a state that cannot be observed and a broken invariant are
/// each an [`AtomStop`] of [`ModelLetters::atom`], never a panic (QSL-1039).
///
/// The letters observe a state once, however many atoms and instances read
/// it: the state's key selects the last observation, which is kept for the
/// reads that follow. The observation is not part of the engine's evaluation,
/// as `state_predicates` does not charge it.
pub struct ClauseLetters<'s, 'a> {
    preparation: Preparation<'s, 'a>,
    /// The last observation, keyed by the state and protocol position.
    observed: ObservedCache,
    /// The protocol position the next clause readings observe.
    step: RefCell<Option<Arc<StepPosition>>>,
    /// How many states have been observed (not read from `observed`).
    observations: Cell<u64>,
    /// Original package call stop, retained beyond the letter engine boundary.
    call_failure: RefCell<Option<filament_eval::CallFailure>>,
    use_failure: RefCell<Option<fsl_package_read::occurrence_source::UseSourceRefusal>>,
}

/// The clause a [`ClauseLetters`] reads: the source route's checked node, or
/// the package route's package form keyed by its node (FR-940).
#[derive(Clone, Copy)]
pub enum ClauseSource<'s> {
    /// The original checked temporal declaration on the source route.
    Source(&'s CheckedTemporalClauseNode),
    /// The original package temporal clause and its declaration occurrence.
    Package {
        /// The authenticated checked clause read from this package.
        clause: &'s CheckedTemporalClause,
        /// The structural node of that clause.
        key: &'s NodeKey,
        /// The actual consuming claim, required for plan policies.
        use_claim: Option<&'s filament_semantic_value::provenance::OccurrenceKey>,
        /// The actual `over` binder used to key a canonical plan monitor.
        parameter: Option<&'s NodeKey>,
    },
}

impl<'s> ClauseSource<'s> {
    /// The original temporal semantics selected by this form.
    pub fn clause(self) -> &'s CheckedTemporalClause {
        match self {
            Self::Source(node) => node.clause(),
            Self::Package { clause, .. } => clause,
        }
    }

    /// The exact original declaration, claim and binder of this monitor.
    pub fn monitor_context(self) -> Option<(&'s NodeKey, &'s filament_exact::Origin, &'s NodeKey)> {
        match self {
            Self::Source(node) => Some((node.identity(), node.claim(), node.over())),
            Self::Package {
                key,
                use_claim: Some(claim),
                parameter: Some(parameter),
                ..
            } => Some((key, claim.origin(), parameter)),
            Self::Package { .. } => None,
        }
    }
}

/// A model state observed for the decisive atom of a violation.
#[derive(Clone, Debug)]
pub struct DecisiveObservation {
    /// The object the clause's `over` parameter reads as.
    pub over: ObjectReference,
    /// The objects of the state's observation.
    pub environment: fsl_semantics::model::object_environment::ObjectEnvironment,
    /// The identity of the state's synthesized observation.
    pub identity: fsl_semantics::model::observation::DocumentRef,
}

/// One state as the letters read it: its synthesized observation and its
/// objects.
pub(super) struct Observed {
    pub(super) observation: Observation,
    pub(super) rows: Vec<Row>,
}

impl<'a> ModelSystem<'a> {
    /// Lend a C4 observation for a row admitted by this model.
    #[implements("FR-1097-AC-10")]
    pub fn c4_observation<'s>(
        &'s self,
        state: &'s ModelSimState,
    ) -> Result<C4MaterializedPosition<'s>, BorrowedPredicateError> {
        let issuer = self.check_c4_owner(state)?;
        Ok(C4MaterializedPosition {
            issuer,
            row: std::borrow::Cow::Borrowed(state),
            step: None,
        })
    }

    pub(crate) fn check_c4_owner(
        &self,
        state: &ModelSimState,
    ) -> Result<&Arc<()>, BorrowedPredicateError> {
        if !state.admitted_by(&self.observation_owner) {
            return Err(fault("foreign-materialized-c4-row").into());
        }
        Ok(&self.observation_owner)
    }

    /// Authorize the original checked clause to read this model checkout.
    #[implements("FR-1097-AC-10")]
    pub fn bind_materialized_c4<'s>(
        &'s self,
        prepared: &'s PreparedClauseLetters<'_, '_>,
    ) -> Result<crate::model_subject::C4MaterializedRead<'s>, BorrowedPredicateError> {
        let receiver = prepared.system;
        let same_source = self
            .source_package()
            .zip(receiver.source_package())
            .is_some_and(|(producer, receiver)| std::ptr::eq(producer, receiver));
        let same_package = self
            .input()
            .admitted_package()
            .zip(receiver.input().admitted_package())
            .is_some_and(|(producer, receiver)| std::ptr::eq(producer, receiver));
        if !std::ptr::eq(self, receiver) && !same_source && !same_package {
            return Err(fault("foreign-materialized-c4-preparation").into());
        }
        Ok(crate::model_subject::C4MaterializedRead {
            issuer: &self.observation_owner,
            receiver: &receiver.observation_owner,
            clause: prepared.clause(),
        })
    }

    /// The [`ModelLetters`] of `node` over this system.
    ///
    /// # Errors
    ///
    /// [`LettersRefusal::OverNotReference`] when the clause's `over`
    /// parameter is not an object reference, and
    /// [`LettersRefusal::OverTypeUndeclared`] when no model of the subject
    /// declares its type. A clause that activates `on each ... when (g)`
    /// reads `g` through [`ModelLetters::activation`] (FR-337, FR-125-AC-18).
    pub fn clause_letters<'s>(
        &'s self,
        node: &'s CheckedTemporalClauseNode,
        ctx: &EvalContext<'_>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        self.clause_letters_with_identity(node, IdentityLimits::default(), ctx)
    }

    /// Construct source letters with the operation's canonical identity allowance.
    /// Observation-document admission continues to use its distinct limits.
    ///
    /// # Errors
    /// As [`Self::clause_letters`].
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn clause_letters_with_identity<'s>(
        &'s self,
        node: &'s CheckedTemporalClauseNode,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        self.letters(ClauseSource::Source(node), identity, ctx)
    }

    /// Prepare source policy letters under the caller's execution context, borrowing immutable model identities and admitted bindings.
    ///
    /// # Errors
    /// Existing clause admission, bound, cancellation or storage refusal.
    #[implements("FR-1011-AC-2", "FSpec-FR-803-AC-3")]
    pub fn clause_letters_with_context<'s>(
        &'s self,
        node: &'s CheckedTemporalClauseNode,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersPreparationError> {
        self.clause_source_letters_with_context(ClauseSource::Source(node), ctx)
    }

    /// Prepare source or package letters through the caller's execution context.
    ///
    /// # Errors
    /// The original clause admission, bound, cancellation or storage refusal.
    pub fn clause_source_letters_with_context<'s>(
        &'s self,
        source: ClauseSource<'s>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersPreparationError> {
        self.prepare_plan_clause_letters(source, ctx)
            .map(|prepared| ClauseLetters::from_preparation(Preparation::Owned(Box::new(prepared))))
    }

    /// Retain immutable source bindings under the caller's execution context.
    ///
    /// # Errors
    /// The original clause admission, bound, cancellation or storage refusal.
    #[implements("FR-1011-AC-2", "FSpec-FR-803-AC-3")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn prepare_clause_letters_with_context<'s>(
        &'s self,
        node: &'s CheckedTemporalClauseNode,
        ctx: &mut EvalContext<'_>,
    ) -> Result<PreparedClauseLetters<'s, 'a>, LettersPreparationError> {
        self.prepare_plan_clause_letters(ClauseSource::Source(node), ctx)
    }

    /// Prepare the policy's original declaration and exact term occurrences.
    /// # Errors
    /// Original native projection, instance, stop and binding refusals.
    pub fn prepare_plan_clause_letters<'s>(
        &'s self,
        source: ClauseSource<'s>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<PreparedClauseLetters<'s, 'a>, LettersPreparationError> {
        let budget: fsl_eval_kernel::policy_budget::Budget<'_, crate::automaton::PolicyStateError> =
            fsl_eval_kernel::policy_budget::Budget::new(ctx.bounds(), ctx.builder());
        budget.work(1)?;
        let ValueType::Reference(parameter) = &source.clause().over().1 else {
            return Err(LettersRefusal::OverNotReference.into());
        };
        let type_key = self
            .model
            .declaration_key_with_work(parameter, &mut |units| {
                budget.work(usize::try_from(units)?)
            })?
            .ok_or(LettersRefusal::OverTypeUndeclared)?;
        let mut capture_reads = Vec::new();
        let mut capture_atoms = Vec::new();
        let reference_bindings = match (source, self.source_package()) {
            (ClauseSource::Source(node), Some(package))
                if !self
                    .reference_bindings
                    .contains_temporal_literals_with_budget(package.checked(), node, &budget)? =>
            {
                // Separately checked clauses still need the shared resolver's
                // budgeted extension boundary; do not omit their admission.
                std::borrow::Cow::Owned(self.reference_bindings.with_temporal_clause_with_budget(
                    package.checked(),
                    node,
                    &self.model,
                    self.types,
                    &self.populations,
                    &self.universes,
                    &self.initial_base,
                    &budget,
                )?)
            }
            (
                ClauseSource::Package {
                    clause,
                    key,
                    use_claim: Some(claim),
                    ..
                },
                None,
            ) if claim.node() == key => {
                let package = self
                    .input()
                    .package_owner()
                    .ok_or(LettersRefusal::ReferenceExecutionUnavailable)?
                    .package();
                let mut literals = Vec::new();
                for (position, node) in clause.formula().nodes().iter().enumerate() {
                    budget.work(1)?;
                    if !matches!(node, filament_checked::model::temporal::FormulaNode::Holds) {
                        continue;
                    }
                    let term = package
                        .project_holds_for_use(claim, position, budget.bounds(), budget.storage())
                        .map_err(LettersRefusal::from)?;
                    let mut captures = false;
                    for &(_, binder) in term.binders() {
                        budget.work(1)?;
                        if let fsl_package_read::ClauseBinder::Capture(capture) = binder {
                            captures = true;
                            if !capture_reads.contains(&capture) {
                                budget.growth(&mut capture_reads, 1)?;
                                capture_reads.push(capture);
                            }
                        }
                    }
                    if captures {
                        budget.growth(&mut capture_atoms, 1)?;
                        capture_atoms.push(position);
                    }
                    retain_policy_literals(&term, &mut literals, &budget)?;
                }
                if let Some(term) = package
                    .project_guard_for_use(claim, budget.bounds(), budget.storage())
                    .map_err(LettersRefusal::from)?
                {
                    retain_policy_literals(&term, &mut literals, &budget)?;
                }
                for index in 0..clause.captures().len() {
                    let term = package
                        .project_capture_for_use(claim, index, budget.bounds(), budget.storage())
                        .map_err(LettersRefusal::from)?;
                    retain_policy_literals(&term, &mut literals, &budget)?;
                }
                std::borrow::Cow::Owned(self.reference_bindings.with_policy_literals(
                    literals,
                    super::reference_bindings::ReferenceLiteralContext {
                        model: &self.model,
                        types: self.types,
                        populations: &self.populations,
                        universes: &self.universes,
                        initial: &self.initial_base,
                    },
                    &budget,
                )?)
            }
            (ClauseSource::Package { .. }, _) => {
                return Err(LettersRefusal::ReferenceExecutionUnavailable.into());
            }
            _ => std::borrow::Cow::Borrowed(&self.reference_bindings),
        };
        let mut overlapping = Vec::new();
        for population in &self.populations {
            budget.work(1)?;
            if self.overlaps_with_budget(population, parameter, &budget)? {
                budget.growth(&mut overlapping, 1)?;
                overlapping.push(&population.key);
            }
        }
        let step_reads = self
            .source_step_reads(source, ctx)
            .map_err(LettersRefusal::from)?;
        let mut atom_classes = match source {
            ClauseSource::Source(node) => crate::temporal::checked_atom_classes_from_ids(
                source.clause().formula().nodes(),
                node.formula_nodes().iter(),
                ctx,
            ),
            ClauseSource::Package {
                clause,
                key,
                use_claim,
                ..
            } => self
                .evaluator()
                .temporal_atom_classes(clause, key, use_claim, ctx),
        };
        if let Some(stop) = atom_classes.stop.take() {
            let refusal = match stop {
                crate::temporal::LetterStop::Incomplete(record) => LettersRefusal::Stopped(*record),
                crate::temporal::LetterStop::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                ) => LettersRefusal::Allocation {
                    requested_bytes: requested,
                },
                crate::temporal::LetterStop::Fault(_) => LettersRefusal::Fault(BROKEN),
                _ => LettersRefusal::Fault(BROKEN),
            };
            return Err(refusal.into());
        }
        Ok(PreparedClauseLetters {
            identity: self.identity_limits(),
            system: self,
            node: source,
            capture_reads,
            capture_atoms,
            reference_bindings,
            parameter,
            type_key,
            overlapping,
            step_reads,
            atom_classes,
        })
    }

    /// FR-940: the [`ModelLetters`] of the package form `clause` of the
    /// temporal clause whose node key is `key`, over this system: each `holds`
    /// atom and the activation guard read through the input's evaluator keyed
    /// by node ([`super::ModelEvaluator::evaluate_holds`],
    /// [`super::ModelEvaluator::evaluate_guard`]). The package form lists each
    /// formula node once, so an atom's arena index is its use position.
    ///
    /// # Errors
    ///
    /// As [`Self::clause_letters`].
    pub fn package_clause_letters<'s>(
        &'s self,
        clause: &'s CheckedTemporalClause,
        key: &'s NodeKey,
        ctx: &EvalContext<'_>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        self.package_clause_letters_with_identity(clause, key, IdentityLimits::default(), ctx)
    }

    /// Construct package letters under the operation identity allowance.
    ///
    /// # Errors
    /// As the corresponding default constructor.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn package_clause_letters_with_identity<'s>(
        &'s self,
        clause: &'s CheckedTemporalClause,
        key: &'s NodeKey,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        self.letters(
            ClauseSource::Package {
                clause,
                key,
                use_claim: None,
                parameter: None,
            },
            identity,
            ctx,
        )
    }

    /// Prepare letters for the actual package claim under the retained invocation ledger.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    pub fn package_clause_letters_for_use<'s>(
        &'s self,
        clause: &'s CheckedTemporalClause,
        claim: &'s filament_semantic_value::provenance::OccurrenceKey,
        ctx: &EvalContext<'_>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        self.package_clause_letters_for_use_with_identity(
            clause,
            claim,
            IdentityLimits::default(),
            ctx,
        )
    }

    /// Construct package letters under the operation identity allowance.
    ///
    /// # Errors
    /// As the corresponding default constructor.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn package_clause_letters_for_use_with_identity<'s>(
        &'s self,
        clause: &'s CheckedTemporalClause,
        claim: &'s filament_semantic_value::provenance::OccurrenceKey,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        if self.input().reference_budget().is_none() {
            return Err(LettersRefusal::ReferenceExecutionUnavailable);
        }
        self.letters(
            ClauseSource::Package {
                clause,
                key: claim.node(),
                use_claim: Some(claim),
                parameter: None,
            },
            identity,
            ctx,
        )
    }

    /// The step identities the package clause at `key` reads (FSpec FR-828),
    /// read from the admitted package. A package or clause node the system
    /// cannot resolve reads every step.
    ///
    /// # Errors
    ///
    /// The kernel stop of resolving a package node key under `ctx`.
    #[implements("FR-205-AC-17")]
    pub fn package_clause_step_reads(
        &self,
        key: &NodeKey,
        ctx: &EvalContext<'_>,
    ) -> Result<StepReads, Stop> {
        let Some(package) = self.input().admitted_package() else {
            return Ok(StepReads::Unknown);
        };
        let bare = fsl_package_read::BarePackage::new(package);
        let mut clause = None;
        for node in &package.resolved_graph().nodes {
            if bare
                .node_key(&node.node_id, ctx.bounds(), ctx.builder())?
                .as_ref()
                == Some(key)
            {
                clause = Some(node);
                break;
            }
        }
        let Some(clause) = clause else {
            return Ok(StepReads::Unknown);
        };
        let reads = package.step_reads_of_clause(&clause.node_id);
        Ok(StepReads::Package {
            message: reads.message_targets().clone(),
            delivery: reads.delivery_targets().clone(),
            effect: reads.effect_targets().clone(),
            exact: reads.is_exact(),
        })
    }

    /// The step reads of the clause `source` reads, resolved once when its
    /// letters are prepared.
    fn source_step_reads(
        &self,
        source: ClauseSource<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<StepReads, Stop> {
        match source {
            ClauseSource::Source(node) => Ok(StepReads::Source(
                crate::simulation::protocol::clause_step_reads(node),
            )),
            ClauseSource::Package { key, .. } => self.package_clause_step_reads(key, ctx),
        }
    }

    #[implements("FR-337-AC-12")]
    fn letters<'s>(
        &'s self,
        node: ClauseSource<'s>,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let ValueType::Reference(ref parameter) = node.clause().over().1 else {
            return Err(LettersRefusal::OverNotReference);
        };
        let type_key = self
            .model
            .type_key(parameter.clone())
            .ok_or(LettersRefusal::OverTypeUndeclared)?;
        let reference_bindings = match (node, self.source_package()) {
            (ClauseSource::Source(source_node), Some(package)) => {
                super::reference_bindings::ReferenceBindings::with_temporal_clause(
                    &self.reference_bindings,
                    package.checked(),
                    source_node,
                    &self.model,
                    self.types,
                    &self.populations,
                    &self.universes,
                    &self.initial_base,
                    bounds,
                    storage,
                )
                .map_err(binding_refusal)?
            }
            (ClauseSource::Package { clause, key, .. }, _) => {
                let (literals, barred) = self
                    .evaluator()
                    .temporal_reference_literals(clause, key, bounds, storage)?;
                self.reference_bindings
                    .with_literals(
                        literals,
                        barred,
                        super::reference_bindings::ReferenceLiteralContext {
                            model: &self.model,
                            types: self.types,
                            populations: &self.populations,
                            universes: &self.universes,
                            initial: &self.initial_base,
                        },
                        bounds,
                        storage,
                    )
                    .map_err(binding_refusal)?
            }
            (ClauseSource::Source(_), None) => self.reference_bindings.clone(),
        };
        let capture_reads = match node {
            ClauseSource::Source(_) => Vec::new(),
            ClauseSource::Package { clause, key, .. } if !clause.captures().is_empty() => self
                .evaluator()
                .package_captured_reads(clause, key, bounds, storage)?,
            ClauseSource::Package { .. } => Vec::new(),
        };
        let mut overlapping = Vec::new();
        for population in &self.populations {
            if self.overlaps(population, parameter, bounds, storage)? {
                overlapping.push(&population.key);
            }
        }
        let step_reads = self.source_step_reads(node, ctx)?;
        Ok(ClauseLetters::from_preparation(Preparation::Owned(
            Box::new(PreparedClauseLetters {
                identity,
                system: self,
                node,
                capture_reads,
                capture_atoms: Vec::new(),
                reference_bindings: std::borrow::Cow::Owned(reference_bindings),
                parameter,
                type_key,
                overlapping,
                step_reads,
                atom_classes: crate::temporal::AtomClasses {
                    values: Vec::new(),
                    lease: None,
                    stop: None,
                },
            }),
        )))
    }
}

fn retain_policy_literals(
    term: &fsl_package_read::BareClauseTerm,
    literals: &mut Vec<super::ReferenceLiteralKey>,
    budget: &fsl_eval_kernel::policy_budget::Budget<'_, crate::automaton::PolicyStateError>,
) -> Result<(), crate::automaton::PolicyStateError> {
    let mut index = 0;
    while let Some(node) = term.projection().kind(index) {
        budget.work(1)?;
        if let filament_checked::node::NodeKind::ReferenceLiteral {
            object_type,
            identity,
        } = node
        {
            super::reference_bindings::retain_policy_literal(
                literals,
                object_type,
                identity,
                budget,
            )?;
        }
        index += 1;
    }
    Ok(())
}

/// One `holds` condition as a predicate of the clause evaluator.
struct Condition<'n> {
    body: CheckedNode<'n>,
    slots: usize,
}

impl StatePredicate for Condition<'_> {
    fn body(&self) -> Option<CheckedNode<'_>> {
        Some(self.body)
    }

    fn slots(&self) -> usize {
        self.slots
    }
}

impl<'s, 'a> ClauseLetters<'s, 'a> {
    pub(super) fn plan_clause(&self) -> &CheckedTemporalClause {
        self.preparation.clause()
    }

    pub(super) fn plan_atom_reads_captures(&self, atom: FormulaNodeId) -> bool {
        self.preparation.atom_reads_captures(atom)
    }
    #[implements("FSpec-FR-803-AC-3", "FR-205-AC-17")]
    fn from_preparation(preparation: Preparation<'s, 'a>) -> Self {
        Self {
            preparation,
            observed: RefCell::new(None),
            step: RefCell::new(None),
            observations: Cell::new(0),
            call_failure: RefCell::new(None),
            use_failure: RefCell::new(None),
        }
    }
}

impl ClauseLetters<'_, '_> {
    /// Lend the bound C4 reader for a position already materialized by this
    /// model's execution route. The observation and receiver cache belong to
    /// the visit and cannot be retained by its consumer.
    #[implements("FR-1097-AC-10")]
    pub fn with_materialized_position<T>(
        &self,
        authority: &crate::model_subject::C4MaterializedRead<'_>,
        instance: &ModelInstance,
        position: C4MaterializedPosition<'_>,
        ctx: &mut EvalContext<'_>,
        visit: impl FnOnce(&mut BoundPredicateReader<'_, '_, '_, '_>) -> T,
    ) -> Result<T, BorrowedPredicateError> {
        if !Arc::ptr_eq(authority.issuer, position.issuer)
            || !Arc::ptr_eq(
                authority.receiver,
                &self.preparation.system.observation_owner,
            )
            || !std::ptr::eq(authority.clause, self.preparation.clause())
        {
            return Err(fault("foreign-materialized-c4-observation").into());
        }
        self.with_position_readings(instance, &position.row, position.step, ctx, visit)
    }

    fn with_position_readings<T>(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        step: Option<Arc<StepPosition>>,
        ctx: &mut EvalContext<'_>,
        visit: impl FnOnce(&mut BoundPredicateReader<'_, '_, '_, '_>) -> T,
    ) -> Result<T, BorrowedPredicateError> {
        self.preparation.check_position_binding(instance)?;
        if step.is_none() && self.preparation.step_reads.reads_any() {
            return Err(BorrowedPredicateError::ProtocolStepRequired);
        }
        let observed = self.observe_at(state, step, ctx)?;
        let mut bound = BoundPredicateReader::materialized(
            &self.preparation,
            instance,
            &observed.rows,
            &observed.observation.environment,
            ctx,
        );
        Ok(visit(&mut bound))
    }

    fn timed_atom_stop(&self, error: BorrowedPredicateError) -> AtomStop {
        match error {
            BorrowedPredicateError::Atom(stop) => stop,
            BorrowedPredicateError::Expansion(stop) => stop.into(),
            BorrowedPredicateError::Evaluation(failure) => self.use_stop(failure),
            BorrowedPredicateError::Admission(AdmissionFailure::Stopped(stop)) => stop.into(),
            BorrowedPredicateError::Admission(AdmissionFailure::Recorded(stop)) => stop.into(),
            BorrowedPredicateError::Admission(AdmissionFailure::Fault(original)) => original.into(),
            BorrowedPredicateError::MissingClaim => fault("timed-letter-requires-consuming-claim"),
            BorrowedPredicateError::ProtocolStepRequired => fault("timed-letter-requires-protocol"),
            BorrowedPredicateError::Admission(_)
            | BorrowedPredicateError::CaptureCount { .. }
            | BorrowedPredicateError::CaptureType { .. } => fault("timed-letter-admission"),
        }
    }

    /// Take the original checked-package call failure after the letter engine
    /// stops. Its admission diagnostic and package locus are kept intact.
    #[implements("FR-1012-AC-19")]
    pub fn take_call_failure(&self) -> Option<filament_eval::CallFailure> {
        self.call_failure.borrow_mut().take()
    }

    /// Take the original consuming-use refusal before the engine stop is interpreted.
    #[implements("FR-1012-AC-19")]
    pub fn take_use_failure(
        &self,
    ) -> Option<fsl_package_read::occurrence_source::UseSourceRefusal> {
        self.use_failure.borrow_mut().take()
    }

    pub(super) fn atom_class(&self, atom: FormulaNodeId) -> usize {
        self.preparation
            .atom_classes
            .values
            .get(atom.index())
            .copied()
            .unwrap_or(atom.index())
    }

    fn use_stop(&self, failure: crate::value::TemporalUseFailure) -> AtomStop {
        match failure {
            crate::value::TemporalUseFailure::Call(failure) => self.call_stop(failure),
            crate::value::TemporalUseFailure::Use(failure) => {
                *self.use_failure.borrow_mut() = Some(failure);
                fault("package-consuming-use-stopped")
            }
        }
    }

    fn call_stop(&self, failure: filament_eval::CallFailure) -> AtomStop {
        if let filament_eval::CallFailure::Fault(fault) = failure {
            return AtomStop::Fault(fault);
        }
        *self.call_failure.borrow_mut() = Some(failure);
        // The engine accepts letter stops only; the caller reads the original
        // typed failure before interpreting this boundary stop.
        fault("package-call-stopped")
    }

    /// Evaluate one `holds` atom with the capture values fixed for its
    /// activation position.
    #[implements("FSpec-FR-803-AC-2")]
    pub(super) fn atom_with_captures(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        captures: &[Value],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        let node = match self.preparation.node {
            ClauseSource::Source(node) => node,
            ClauseSource::Package { key, use_claim, .. } => {
                let observed = self.observe(state, ctx)?;
                let bound = self.bound(&observed.rows, instance, ctx)?;
                let absent = bound
                    .is_none()
                    .then(|| PopulationKey::from_declaration(&instance.population));
                let over = match bound {
                    Some(bound) => bound,
                    None => self.key_reference(instance, ctx)?,
                };
                let evaluation = if let Some(claim) = use_claim {
                    self.preparation
                        .system
                        .evaluator()
                        .evaluate_model_holds_for_use(
                            &crate::value::HoldsAtom {
                                clause: key.clone(),
                                position: atom.index(),
                            },
                            Value::Reference(over),
                            absent.as_ref(),
                            captures,
                            &observed.observation.environment,
                            &self.preparation.reference_bindings,
                            self.preparation.system.types,
                            ctx,
                            claim,
                        )
                        .map_err(|failure| self.use_stop(failure))?
                } else {
                    self.preparation
                        .system
                        .evaluator()
                        .evaluate_model_holds(
                            &crate::value::HoldsAtom {
                                clause: key.clone(),
                                position: atom.index(),
                            },
                            Value::Reference(over),
                            absent.as_ref(),
                            captures,
                            &observed.observation.environment,
                            &self.preparation.reference_bindings,
                            self.preparation.system.types,
                            ctx,
                        )
                        .map_err(|failure| self.call_stop(failure))?
                };
                return reading(evaluation.outcome, evaluation.location.as_ref());
            }
        };
        let (body, slots) = node
            .conditions()
            .get(&atom.index())
            .map(|(body, slots)| (body.root(), *slots))
            .ok_or_else(|| fault("engine-reads-only-holds-atoms"))?;
        let observed = self.observe(state, ctx)?;
        let condition = Condition { body, slots };
        let mut further =
            Vec::with_capacity(captures.len() + usize::from(node.clause().trigger().is_some()));
        if node.clause().trigger().is_some() {
            further.push(Value::Reference(self.key_reference(instance, ctx)?));
        }
        for capture in captures {
            further.push(capture.checked_copy(ctx.bounds())?);
        }
        let bound = self.bound(&observed.rows, instance, ctx)?;
        let evaluation = if let Some(package) = self.preparation.system.source_package() {
            match bound {
                Some(bound) => evaluate_state_predicate_with_reference_bindings(
                    package,
                    &condition,
                    &observed.observation.environment,
                    Some(bound),
                    further,
                    Some(&self.preparation.reference_bindings),
                    ctx,
                )
                .map_err(AtomStop::Fault)?,
                None => evaluate_state_predicate_at_absent_key_with_reference_bindings(
                    package,
                    &condition,
                    &observed.observation.environment,
                    self.key_reference(instance, ctx)?,
                    instance.population.node.clone(),
                    Some(&self.preparation.reference_bindings),
                    ctx,
                )
                .map_err(AtomStop::Fault)?,
            }
        } else {
            match bound {
                Some(bound) => self
                    .preparation
                    .system
                    .evaluator()
                    .evaluate_state_predicate(
                        &condition,
                        self.preparation.system.input().types,
                        &observed.observation.environment,
                        Some(bound),
                        further,
                        ctx,
                    )
                    .map_err(predicate_failure)?,
                None => self
                    .preparation
                    .system
                    .evaluator()
                    .evaluate_state_predicate_at_absent_key(
                        &condition,
                        &observed.observation.environment,
                        self.key_reference(instance, ctx)?,
                        instance.population.node.clone(),
                        ctx,
                    )
                    .map_err(AtomStop::from)?,
            }
        };
        reading(evaluation.outcome, evaluation.location.as_ref())
    }

    /// Evaluate a clause's captures at an activation and return their typed
    /// values for the following `holds` reads.
    #[implements("FR-1000-AC-5", "FR-337-AC-11", "FR-090-AC-27")]
    pub(super) fn captures_with_values(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(CaptureReading, Vec<Value>), AtomStop> {
        let clause = self.preparation.node.clause();
        if clause.captures().iter().next().is_none() {
            return Ok((CaptureReading::Fixed, Vec::new()));
        }
        let observed = self.observe(state, ctx)?;
        let binders = 1 + usize::from(clause.trigger().is_some());
        let bound = self.bound(&observed.rows, instance, ctx)?;
        let absent_population = bound
            .is_none()
            .then(|| PopulationKey::from_declaration(&instance.population));
        let object = match &bound {
            Some(bound) => bound.clone(),
            None => self.key_reference(instance, ctx)?,
        };
        let mut values: Vec<Value> = Vec::new();
        for (index, (name, _)) in clause.captures().iter().enumerate() {
            let evaluation = match self.preparation.node {
                ClauseSource::Package { key, use_claim, .. } => self
                    .preparation
                    .system
                    .evaluator()
                    .evaluate_model_capture(
                        key,
                        index,
                        Value::Reference(object.clone()),
                        absent_population.as_ref(),
                        &values,
                        &observed.observation.environment,
                        &self.preparation.reference_bindings,
                        ctx,
                        use_claim,
                    )
                    .map_err(|failure| self.use_stop(failure))?,
                ClauseSource::Source(node) => {
                    let (body, slots) = node
                        .captures()
                        .get(index)
                        .map(|(body, slots)| (body.root(), *slots))
                        .ok_or_else(|| fault("engine-reads-the-typed-captures-of-a-clause"))?;
                    let capture = Condition { body, slots };
                    let (arguments, absent) = capture_arguments(
                        &object,
                        binders,
                        &values,
                        bound.is_none().then_some(instance),
                        ctx,
                    )?;
                    if let Some(package) = self.preparation.system.source_package() {
                        crate::value::evaluate_capture_with_reference_bindings(
                            package,
                            &capture,
                            &observed.observation.environment,
                            arguments,
                            absent,
                            Some(&self.preparation.reference_bindings),
                            ctx,
                        )
                    } else {
                        self.preparation.system.evaluator().evaluate_capture(
                            &capture,
                            &observed.observation.environment,
                            arguments,
                            absent,
                            ctx,
                        )
                    }
                    .map_err(AtomStop::Fault)?
                }
            };
            if let Some(reading) = capture_reading(name, evaluation, &mut values)? {
                return Ok((reading, values));
            }
        }
        Ok((CaptureReading::Fixed, values))
    }

    /// The reference the `over` parameter reads as under `instance`'s key in
    /// the observed state: the first object of an overlapping population held
    /// under the key whose most-specific type conforms to the parameter's.
    fn bound(
        &self,
        rows: &[Row],
        instance: &ModelInstance,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ObjectReference>, crate::simulation::ExpansionFailure> {
        self.preparation.bound(
            rows.iter().map(|row| (&row.population, &row.reference)),
            instance,
            ctx,
        )
    }

    /// Add the subject-dependent membership reads of CreatedObject literals
    /// from a separately checked temporal expression. The model evaluator's
    /// graph-only footprint cannot see these literals in the base package.
    fn add_reference_literal_reads(
        &self,
        root: CheckedNode<'_>,
        reads: &mut BTreeSet<SymbolicLocation>,
    ) {
        let Some(package) = self.preparation.system.source_package() else {
            return;
        };
        let mut literals = BTreeSet::new();
        super::reference_bindings::collect_literals(package.checked(), root, &mut literals);
        for literal in literals {
            if let Some(ReferenceBinding::CreatedObject { populations, .. }) = self
                .preparation
                .reference_bindings
                .get(&literal.object_type, &literal.identity)
            {
                reads.extend(
                    populations
                        .iter()
                        .cloned()
                        .map(|population| SymbolicLocation::AnyMembership { population }),
                );
            }
        }
    }
}

impl ClauseLetters<'_, '_> {
    /// Frame the original native capture key, preserving step identity presence
    /// after its bound instance is removed.
    #[implements("FR-338-AC-27")]
    fn capture_key_into(
        &self,
        value: &Value,
        key: &mut Vec<u8>,
        dead: bool,
    ) -> Result<(), AtomStop> {
        match value {
            Value::Bytes(bytes) => {
                key.push(b'b');
                key.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
                key.extend_from_slice(bytes);
            }
            Value::Composite(record) => {
                if dead {
                    key.push(b'c');
                    return Ok(());
                }
                let declaration =
                    fsl_foundation::identity_text::node_for_message(record.declaration());
                key.push(b'c');
                key.extend_from_slice(&(declaration.len() as u64).to_le_bytes());
                key.extend_from_slice(declaration.as_bytes());
                for slot in record.slots() {
                    match slot {
                        filament_exact::FieldValue::Present(inner) => {
                            key.push(b'p');
                            self.capture_key_into(inner, key, dead)?;
                        }
                        _ => key.push(b'a'),
                    }
                }
            }
            Value::Option(option) => match option.payload() {
                Some(inner) => {
                    key.push(b's');
                    self.capture_key_into(inner, key, dead)?;
                }
                None => key.push(b'n'),
            },
            other => {
                key.push(b'v');
                let typed = self
                    .preparation
                    .system
                    .value_key(other)
                    .map_err(AtomStop::Encoding)?;
                key.extend_from_slice(&(typed.len() as u64).to_le_bytes());
                key.extend(typed);
            }
        }
        Ok(())
    }

    /// The reference of the parameter's type under `instance`'s key, which no
    /// object of the state need hold.
    ///
    /// # Errors
    ///
    /// A fault when the model refuses a reference under the key (an empty
    /// key), which the subject's admission refuses before it forms an
    /// instance.
    fn key_reference(
        &self,
        instance: &ModelInstance,
        ctx: &EvalContext<'_>,
    ) -> Result<ObjectReference, AtomStop> {
        self.preparation
            .key_reference(instance, ctx)
            .map_err(|failure| match failure {
                AdmissionFailure::Stopped(stop) => AtomStop::from(stop),
                AdmissionFailure::Recorded(record) => AtomStop::Stopped(record),
                _ => fault("instance-key-names-a-reference"),
            })
    }

    /// The written binding of the clause's `over` parameter to `instance`
    /// (FSpec FR-364's `over_binding`; [`ModelSystem::written_reference`]), or
    /// `None` when the model refuses a reference under the key.
    ///
    /// # Errors
    ///
    /// The kernel stop of forming the reference under `ctx`.
    #[implements("FR-125-AC-9")]
    pub fn instance_reference(
        &self,
        instance: &ModelInstance,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ObjectReference>, fsl_foundation::stop_record::StopRecord> {
        Ok(self
            .preparation
            .system
            .written_reference(
                self.preparation.parameter.clone(),
                instance,
                ctx.bounds(),
                ctx.builder(),
            )?
            .ok())
    }

    /// FR-330 "The decisive atom" over a model state: the observation the
    /// letters read at `state`, the environment the atom is evaluated over,
    /// with the reference the `over` parameter reads as under `instance`'s
    /// key in it. `None` when the state holds no conforming object under
    /// the key.
    ///
    /// # Errors
    ///
    /// [`AtomStop::Unobservable`] when `state` is no state of the system.
    pub fn decisive_observation(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<DecisiveObservation>, AtomStop> {
        let observed = self.observe(state, ctx)?;
        Ok(self
            .bound(&observed.rows, instance, ctx)?
            .map(|over| DecisiveObservation {
                over,
                environment: observed.observation.environment.clone(),
                identity: observed.observation.identity.clone(),
            }))
    }

    /// How many states these letters have observed: a state read again, by
    /// another atom or instance, is not observed again.
    pub fn observations(&self) -> u64 {
        self.observations.get()
    }

    /// `state`, observed once however many reads follow.
    #[implements("FR-205-AC-17")]
    fn observe(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Rc<Observed>, AtomStop> {
        let step = self.step.borrow().clone();
        self.observe_at(state, step, ctx)
    }

    fn observe_at(
        &self,
        state: &ModelSimState,
        step: Option<Arc<StepPosition>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Rc<Observed>, AtomStop> {
        let key = self
            .preparation
            .system
            .canonical_state_key_ref_with_identity(state, self.preparation.identity, ctx)
            .map_err(AtomStop::from)?;
        let known = self
            .observed
            .borrow()
            .as_ref()
            .filter(|(known, position, _)| known == key && *position == step)
            .map(|(_, _, observed)| Rc::clone(observed));
        match known {
            Some(observed) => Ok(observed),
            None => {
                let mut observation = self
                    .preparation
                    .system
                    .model
                    .observation(state.state(), state_document(), ctx.bounds(), ctx.builder())
                    .map_err(|failure| match failure {
                        AdmissionFailure::Stopped(original) => AtomStop::from(original),
                        AdmissionFailure::Recorded(record) => AtomStop::Stopped(record),
                        _ => AtomStop::Unobservable(stop(BROKEN)),
                    })?;
                if let Some(position) = &step {
                    observation.environment = observation
                        .environment
                        .with_step_position(Arc::clone(position));
                }
                let rows =
                    rows_of(self.preparation.system, state.state(), ctx).map_err(AtomStop::from)?;
                let observed = Rc::new(Observed { observation, rows });
                self.observations
                    .set(self.observations.get().saturating_add(1));
                *self.observed.borrow_mut() = Some((key.clone(), step, Rc::clone(&observed)));
                Ok(observed)
            }
        }
    }
}

/// A broken invariant of the letters.
fn fault(invariant: &'static str) -> AtomStop {
    AtomStop::Fault(InternalFault::new("model-letters", invariant))
}

fn borrowed_letter_failure(
    failure: crate::value::TemporalUseFailure,
) -> super::BorrowedPredicateError {
    use crate::value::TemporalUseFailure;
    use filament_eval::CallFailure;

    match failure {
        TemporalUseFailure::Call(
            original @ (CallFailure::Fault(_)
            | CallFailure::Cancelled(_)
            | CallFailure::Storage { .. }),
        ) => AtomStop::from(original).into(),
        failure => super::BorrowedPredicateError::Evaluation(failure),
    }
}

#[cfg(test)]
#[test]
#[ix_trace_rs::trace("FR-1097-AC-10")]
fn borrowed_letter_call_keeps_cancellation_and_storage_stops() {
    use filament_eval::CallFailure;
    use filament_exact::{CancelCause, StorageBudget, StorageClass};
    use fsl_foundation::stop_record::{StopCause, StopRecord};

    let cancelled = borrowed_letter_failure(CallFailure::Cancelled(CancelCause::Requested).into());
    assert!(
        matches!(cancelled, super::BorrowedPredicateError::Atom(AtomStop::Stopped(record))
        if record == StopRecord::interruption(CancelCause::Requested))
    );

    let budget = StorageBudget::new(StorageClass::Builder, 0);
    let denied = budget.reserve(1).err().expect("the builder bound is zero");
    let storage = borrowed_letter_failure(
        CallFailure::Storage {
            parameter: 0,
            stop: denied,
        }
        .into(),
    );
    assert!(
        matches!(storage, super::BorrowedPredicateError::Atom(AtomStop::Stopped(record))
        if record.cause == StopCause::StorageLimit && record.bound == Some(0))
    );
}

/// A state predicate's admission failure at the atom boundary: a stop stays
/// the stop it is and a fault stays a fault; an observation the subject
/// already admitted is never refused.
fn predicate_failure(failure: AdmissionFailure) -> AtomStop {
    match failure {
        AdmissionFailure::Stopped(original) => AtomStop::from(original),
        AdmissionFailure::Recorded(record) => AtomStop::Stopped(record),
        AdmissionFailure::Fault(original) => AtomStop::Fault(original),
        AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => {
            fault("state-predicate-returns-no-admission-record")
        }
    }
}

fn capture_arguments(
    object: &ObjectReference,
    binders: usize,
    values: &[Value],
    absent: Option<&ModelInstance>,
    ctx: &EvalContext<'_>,
) -> Result<(Vec<Value>, Option<(Vec<usize>, String)>), AtomStop> {
    let mut arguments = Vec::with_capacity(binders + values.len());
    for _ in 0..binders {
        arguments.push(Value::Reference(object.clone()));
    }
    for value in values {
        arguments.push(value.checked_copy(ctx.bounds())?);
    }
    let absent = absent.map(|instance| ((0..binders).collect(), instance.population.node.clone()));
    Ok((arguments, absent))
}

fn capture_reading(
    name: &str,
    evaluation: filament_eval::Evaluation,
    values: &mut Vec<Value>,
) -> Result<Option<CaptureReading>, AtomStop> {
    let outcome = match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
            values.push(value);
            return Ok(None);
        }
        outcome => outcome,
    };
    match reading(outcome, evaluation.location.as_ref())? {
        AtomReading::Undefined(cause) => Ok(Some(CaptureReading::Undefined {
            capture: name.to_owned(),
            cause,
        })),
        AtomReading::True | AtomReading::False => {
            Err(fault("a-capture-completes-no-boolean-verdict"))
        }
    }
}

/// The reading of a condition's clause `outcome`.
#[implements("FR-090-AC-27")]
fn reading(
    outcome: FamilyOutcome<Value>,
    location: Option<&filament_semantic_value::location::ExpressionLocation>,
) -> Result<AtomReading, AtomStop> {
    match verdict(outcome, location) {
        ClauseEvaluationVerdict::True => Ok(AtomReading::True),
        ClauseEvaluationVerdict::False => Ok(AtomReading::False),
        ClauseEvaluationVerdict::Undecided(outcome) => {
            if let Some(cause) = outcome.undefined_cause() {
                Ok(AtomReading::Undefined(cause))
            } else if let ClauseOutcome::KernelStopped(stop) = outcome {
                Err(AtomStop::Stopped(stop))
            } else if let ClauseOutcome::FamilyIncomplete(cause) = outcome {
                Err(AtomStop::FamilyIncomplete(cause))
            } else {
                Err(AtomStop::Refused(Box::new(outcome)))
            }
        }
    }
}

impl ClauseLetters<'_, '_> {
    fn read_timed_bound_position(
        &self,
        plan: TimedLetterPlan<'_>,
        bound: &mut BoundPredicateReader<'_, '_, '_, '_>,
    ) -> Result<TimedLetter, AtomStop> {
        let mut letter = Letter::default();
        if let Some(guard) = plan.guard {
            match bound
                .read_activation()
                .map_err(|error| self.timed_atom_stop(error))?
            {
                AtomReading::True => letter = letter.with(guard),
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    return Ok(TimedLetter::Undefined(TimedLetterLocus::Activation, cause));
                }
            }
        }
        let capturing = match plan.captures {
            CaptureSite::Never => false,
            CaptureSite::Origin => plan.initial,
            CaptureSite::Activations => plan.guard.is_none_or(|guard| letter.holds(guard)),
        };
        if capturing {
            let (reading, _) = bound
                .read_captures()
                .map_err(|error| self.timed_atom_stop(error))?;
            if let CaptureReading::Undefined { capture, cause } = reading {
                return Ok(TimedLetter::Undefined(
                    TimedLetterLocus::Capture(capture),
                    cause,
                ));
            }
        }
        bound.with_uncaptured_atoms(|read| {
            for (index, &atom) in plan.atoms.iter().enumerate() {
                match read(atom).map_err(|error| self.timed_atom_stop(error))? {
                    PredicateReading::True => {
                        let slot =
                            Atom::new(index).map_err(|_| fault("timed-letter-atom-range"))?;
                        letter = letter.with(slot);
                    }
                    PredicateReading::False => {}
                    PredicateReading::Undefined { cause, .. } => {
                        return Ok(TimedLetter::Undefined(TimedLetterLocus::Atom(atom), cause));
                    }
                    PredicateReading::Refused(outcome) => {
                        let outcome = Arc::into_inner(outcome)
                            .ok_or_else(|| fault("timed-letter-owns-atom-outcome"))?;
                        return Err(match outcome {
                            ClauseOutcome::FamilyIncomplete(cause) => {
                                AtomStop::FamilyIncomplete(cause)
                            }
                            outcome => AtomStop::Refused(Box::new(outcome)),
                        });
                    }
                }
            }
            Ok(TimedLetter::Defined(letter))
        })
    }
}

impl ModelLetters for ClauseLetters<'_, '_> {
    fn prepared_clause(&self) -> Option<&PreparedClauseLetters<'_, '_>> {
        Some(&self.preparation)
    }

    fn with_c4_position(
        &self,
        authority: &crate::model_subject::C4MaterializedRead<'_>,
        instance: &ModelInstance,
        position: C4MaterializedPosition<'_>,
        ctx: &mut EvalContext<'_>,
        visit: &mut dyn FnMut(&mut BoundPredicateReader<'_, '_, '_, '_>),
    ) -> Result<(), BorrowedPredicateError> {
        self.with_materialized_position(authority, instance, position, ctx, visit)
    }

    fn c4_stop(&self, error: BorrowedPredicateError) -> AtomStop {
        self.timed_atom_stop(error)
    }

    #[implements("FR-1097-AC-10")]
    fn read_timed_position(
        &self,
        plan: TimedLetterPlan<'_>,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<TimedLetter, AtomStop> {
        self.with_position_readings(instance, state, None, ctx, |bound| {
            self.read_timed_bound_position(plan, bound)
        })
        .map_err(|error| self.timed_atom_stop(error))?
    }

    #[implements("FSpec-FR-370-AC-23")]
    fn begin_position(&self, state: &ModelSimState, ctx: &EvalContext<'_>) -> Result<(), AtomStop> {
        let count_for = |model: &str, population: &str| {
            state.state().populations.iter().find_map(|(key, objects)| {
                (key.package == model && key.node == population)
                    .then(|| u64::try_from(objects.len()).unwrap_or(u64::MAX))
            })
        };
        let refusal = self
            .preparation
            .population_refusal(&count_for, ctx)
            .map_err(|failure| match failure {
                AdmissionFailure::Stopped(original) => AtomStop::from(original),
                AdmissionFailure::Recorded(record) => AtomStop::Stopped(record),
                AdmissionFailure::Fault(original) => AtomStop::Fault(original),
                AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => {
                    fault("population-check-returns-no-admission-record")
                }
            })?;
        if let Some(refusal) = refusal {
            return Err(AtomStop::Refused(Box::new(ClauseOutcome::KernelRefused(
                refusal,
            ))));
        }
        Ok(())
    }

    #[implements("FR-205-AC-17")]
    fn at_step(&self, position: Option<StepPosition>) {
        *self.step.borrow_mut() = position.map(Arc::new);
    }

    #[implements("FR-205-AC-17")]
    fn step_reads(&self) -> StepReads {
        self.preparation.step_reads.clone()
    }

    /// # Errors
    ///
    /// [`AtomStop::Stopped`] when a bound, storage or cancellation stop ends the evaluation; [`AtomStop::Refused`] when the
    /// evaluation is refused or completes no Boolean;
    /// [`AtomStop::Unobservable`] when `state` is no state of the system; and
    /// [`AtomStop::Fault`] when `atom` is no `holds` atom of the clause,
    /// `instance`'s key names no reference, or the evaluator faults.
    #[implements("FR-090-AC-27")]
    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.atom_with_captures(atom, instance, state, &[], ctx)
    }

    /// The guard of the clause's `on each` activation (FR-337) for
    /// `instance` at `state`: the `over` parameter and the trigger binder are
    /// both the instance's object. A clause with no guard has no condition to
    /// read, and the engine does not ask.
    ///
    /// # Errors
    ///
    /// As [`Self::atom`]; [`AtomStop::Fault`] also when the clause has no
    /// guard.
    #[implements("FR-1000-AC-5")]
    fn activation(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        let node = match self.preparation.node {
            ClauseSource::Source(node) => node,
            ClauseSource::Package { key, use_claim, .. } => {
                let observed = self.observe(state, ctx)?;
                let bound = self.bound(&observed.rows, instance, ctx)?;
                let absent = bound
                    .is_none()
                    .then(|| PopulationKey::from_declaration(&instance.population));
                let over = match bound {
                    Some(bound) => bound,
                    None => self.key_reference(instance, ctx)?,
                };
                let evaluation = if let Some(claim) = use_claim {
                    self.preparation
                        .system
                        .evaluator()
                        .evaluate_model_guard_for_use(
                            key,
                            Value::Reference(over),
                            absent.as_ref(),
                            &observed.observation.environment,
                            &self.preparation.reference_bindings,
                            ctx,
                            claim,
                        )
                        .map_err(|failure| self.use_stop(failure))?
                } else {
                    self.preparation
                        .system
                        .evaluator()
                        .evaluate_model_guard(
                            key,
                            Value::Reference(over),
                            absent.as_ref(),
                            &observed.observation.environment,
                            &self.preparation.reference_bindings,
                            ctx,
                        )
                        .map_err(|failure| self.call_stop(failure))?
                };
                return reading(evaluation.outcome, evaluation.location.as_ref());
            }
        };
        let (body, slots) = node
            .guard()
            .ok_or_else(|| fault("engine-reads-the-guard-of-a-guarded-clause"))?;
        let observed = self.observe(state, ctx)?;
        let condition = Condition {
            body: body.root(),
            slots,
        };
        let evaluation = match self.bound(&observed.rows, instance, ctx)? {
            Some(bound) => {
                if let Some(package) = self.preparation.system.source_package() {
                    crate::value::evaluate_activation_guard_with_reference_bindings(
                        package,
                        &condition,
                        &observed.observation.environment,
                        bound,
                        Some(&self.preparation.reference_bindings),
                        ctx,
                    )
                    .map_err(AtomStop::from)
                } else {
                    self.preparation
                        .system
                        .evaluator()
                        .evaluate_activation_guard(
                            &condition,
                            &observed.observation.environment,
                            bound,
                            ctx,
                        )
                        .map_err(AtomStop::from)
                }
            }
            None => {
                let key = self.key_reference(instance, ctx)?;
                if let Some(package) = self.preparation.system.source_package() {
                    crate::value::evaluate_activation_guard_at_absent_key_with_reference_bindings(
                        package,
                        &condition,
                        &observed.observation.environment,
                        key,
                        instance.population.node.clone(),
                        Some(&self.preparation.reference_bindings),
                        ctx,
                    )
                    .map_err(AtomStop::from)
                } else {
                    self.preparation
                        .system
                        .evaluator()
                        .evaluate_activation_guard_at_absent_key(
                            &condition,
                            &observed.observation.environment,
                            key,
                            instance.population.node.clone(),
                            ctx,
                        )
                        .map_err(AtomStop::from)
                }
            }
        }?;
        reading(evaluation.outcome, evaluation.location.as_ref())
    }

    /// FR-337 "Capture observation": the captures in source order, each
    /// through the clause evaluator over the observation at the activation,
    /// the `over` parameter and the trigger binder the instance's object and
    /// each earlier capture its value. A capture with no value ends the
    /// reading at it.
    ///
    /// # Errors
    ///
    /// As [`Self::atom`].
    #[implements("FR-337-AC-11")]
    fn captures(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, AtomStop> {
        self.captures_with_values(instance, state, ctx)
            .map(|(reading, _)| reading)
    }

    #[implements("FR-337-AC-12")]
    fn captured_reads(&self) -> Vec<usize> {
        match self.preparation.node {
            ClauseSource::Source(node) => node.captured_reads(),
            ClauseSource::Package { .. } => self.preparation.capture_reads.clone(),
        }
    }

    #[implements("FR-337-AC-12")]
    fn captured_read(&self) -> Option<usize> {
        self.captured_reads().into_iter().min()
    }

    #[implements("FR-337-AC-12")]
    fn capture_values(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(CaptureReading, Vec<Value>), AtomStop> {
        self.captures_with_values(instance, state, ctx)
    }

    #[implements("FR-337-AC-12")]
    fn atom_under(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        captures: &[Value],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.atom_with_captures(atom, instance, state, captures, ctx)
    }

    #[implements("FR-338-AC-27")]
    fn capture_key(&self, value: &Value) -> Result<Vec<u8>, AtomStop> {
        let mut key = Vec::new();
        self.capture_key_into(value, &mut key, false)?;
        Ok(key)
    }

    #[implements("FR-338-AC-27")]
    fn capture_dead_key(&self, index: usize, value: &Value) -> Result<Vec<u8>, AtomStop> {
        let dead = match self.preparation.node {
            ClauseSource::Source(node) => node.dead_capture_reads().contains(&index),
            ClauseSource::Package { .. } => false,
        };
        let mut key = Vec::new();
        self.capture_key_into(value, &mut key, dead)?;
        Ok(key)
    }

    #[implements("FR-338-AC-27")]
    fn dead_capture_indices(&self) -> Vec<usize> {
        match self.preparation.node {
            ClauseSource::Source(node) => node.dead_capture_reads(),
            ClauseSource::Package { .. } => Vec::new(),
        }
    }

    #[implements("FR-338-AC-27")]
    fn capture_vector_values(
        &self,
        values: &[Value],
        removed: bool,
    ) -> Result<Vec<Option<serde_json::Value>>, AtomStop> {
        let dead = self.dead_capture_indices();
        self.captured_reads()
            .into_iter()
            .map(|index| {
                let value = values
                    .get(index)
                    .ok_or_else(|| fault("a-read-capture-has-a-fixed-value"))?;
                let absent = matches!(value, Value::Option(option) if option.payload().is_none());
                if removed && dead.contains(&index) && !absent {
                    return Ok(None);
                }
                let encoded = if crate::automaton::is_step_capture(value) {
                    crate::automaton::capture_value_json(
                        value,
                        self.preparation.identity.input_bytes,
                    )
                    .map_err(|failure| match failure {
                        crate::automaton::KeyRefusal::Canonical(error) => AtomStop::Encoding(error),
                        other => AtomStop::Encoding(
                            fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(
                                other.to_string(),
                            ),
                        ),
                    })?
                } else {
                    let bytes = crate::simulation::key::canonical_bytes(
                        &super::encode::value_enc(value, self.preparation.system.typing()),
                        self.preparation.identity,
                    )
                    .map_err(AtomStop::Encoding)?;
                    serde_json::from_slice(&bytes)
                        .map_err(|_| fault("a-canonical-value-is-valid-json"))?
                };
                Ok(Some(encoded))
            })
            .collect()
    }

    #[implements("FR-337-AC-14")]
    fn activation_reads(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        let node = match self.preparation.node {
            ClauseSource::Source(node) => node,
            ClauseSource::Package { clause, key, .. } => {
                let mut reads = self.preparation.system.activation_guard_reads(key, ctx)?;
                for index in 0..clause.captures().len() {
                    reads.extend(self.preparation.system.capture_reads(key, index, ctx)?);
                }
                return Ok(reads);
            }
        };
        let clause = node.clause();
        let mut reads = BTreeSet::new();
        let (over, over_type) = clause.over();
        let mut binders: Vec<(&str, &ValueType)> = vec![(over.as_str(), over_type)];
        binders.extend(
            clause
                .trigger()
                .map(|(name, value_type)| (name.as_str(), value_type)),
        );
        if let Some((guard, _)) = node.guard() {
            reads.extend(
                self.preparation
                    .system
                    .guard_reads(guard.root(), &binders, ctx)?,
            );
            self.add_reference_literal_reads(guard.root(), &mut reads);
        }
        for (index, (name, declared)) in clause.captures().iter().enumerate() {
            let (initializer, _) = node
                .captures()
                .get(index)
                .map(|(body, slots)| (body.root(), *slots))
                .ok_or(FootprintRefusal::Unresolved { what: "capture" })?;
            reads.extend(
                self.preparation
                    .system
                    .guard_reads(initializer, &binders, ctx)?,
            );
            self.add_reference_literal_reads(initializer, &mut reads);
            binders.push((name.as_str(), declared));
        }
        Ok(reads)
    }

    fn reads(
        &self,
        atom: FormulaNodeId,
        ctx: &EvalContext<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        let node = match self.preparation.node {
            ClauseSource::Source(node) => node,
            ClauseSource::Package { key, .. } => {
                return self.preparation.system.holds_reads(key, atom.index(), ctx);
            }
        };
        let (condition, _) = node
            .conditions()
            .get(&atom.index())
            .map(|(body, slots)| (body.root(), *slots))
            .ok_or(FootprintRefusal::Unresolved { what: "holds atom" })?;
        let mut reads = self
            .preparation
            .system
            .atom_reads(node.clause().over(), condition, ctx)?;
        self.add_reference_literal_reads(condition, &mut reads);
        Ok(reads)
    }
}

#[cfg(test)]
mod family_incomplete_atom_tests {
    use super::reading;
    use crate::model_subject::AtomStop;
    use crate::temporal::LetterStop;
    use filament_eval::{FamilyOutcome, FamilyResult};
    use filament_exact::{CancelCause, Outcome, Stop};
    use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
    use filament_semantic_value::incomplete::UnavailableObservation;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    #[derive(Debug)]
    struct RefusedCause;

    impl CatalogCoded for RefusedCause {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("unsupported_projection", "not-markov")
        }

        fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
            None
        }
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn reading_preserves_semantic_incomplete_at_the_atom_boundary() {
        let outcome = FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(Box::new(
            UnavailableObservation::new(2),
        )));
        let Err(AtomStop::FamilyIncomplete(cause)) = reading(outcome, None) else {
            panic!("a semantic incomplete remains distinct at the atom boundary")
        };

        assert_eq!(cause.code, "unavailable_observation");
        assert_eq!(cause.cause, "missing-required-valuation");
        assert_eq!(cause.occurrence_index, Some(2));
        assert!(matches!(
            cause.fields,
            fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected
        ));
        assert!(
            cause.source.is_some(),
            "the original cause remains retained"
        );
        let LetterStop::FamilyIncomplete(letter_cause) =
            LetterStop::from(AtomStop::FamilyIncomplete(cause))
        else {
            panic!("the semantic incomplete remains distinct at the letter boundary")
        };
        assert_eq!(letter_cause.code, "unavailable_observation");
        assert_eq!(letter_cause.cause, "missing-required-valuation");
        assert_eq!(letter_cause.occurrence_index, Some(2));
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn stop_and_refusal_siblings_keep_their_atom_stop_kinds() {
        let stopped = FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled {
            cause: CancelCause::Deadline,
        }));
        assert!(matches!(
            reading(stopped, None),
            Err(AtomStop::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::Deadline
        ));

        let refused = FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(Box::new(RefusedCause)));
        assert!(matches!(reading(refused, None), Err(AtomStop::Refused(_))));
    }
}

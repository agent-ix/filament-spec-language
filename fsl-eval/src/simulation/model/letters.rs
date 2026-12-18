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
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::CheckedNode;
use filament_eval::FamilyOutcome;
use filament_exact::{EffectiveId, Meter, NodeKey, ObjectReference, Outcome, Value, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_semantics::model::footprint::{FootprintRefusal, SymbolicLocation};
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::StepPosition;
use fsl_semantics::model::observation::Observation;
use ix_trace_rs::implements;

use super::contracts::{verdict, ClauseEvaluationVerdict};
use super::reference_bindings::ReferenceBinding;
use super::walk::{rows_of, stop, Row};
use super::BoundScalarEvaluator;
use super::{state_document, ClauseOutcome, ModelSimState, ModelSystem, BROKEN};
use crate::model_subject::{AtomStop, ModelInstance, ModelLetters};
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
    /// Exact consuming-use evaluation requires the invocation's original ledger.
    #[error("the original native join budget is unavailable")]
    NativeJoinBudgetUnavailable,
    /// The actual selected clause's native preparation or consuming use refused.
    #[error(transparent)]
    PackagePlanProjection(#[from] fsl_package_read::BareUseProjectionRefusal),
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
}

enum Preparation<'s, 'a> {
    Owned(PreparedClauseLetters<'s, 'a>),
    Borrowed(&'s PreparedClauseLetters<'s, 'a>),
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
/// reads that follow. The observation is not charged to the engine's meter,
/// as `state_predicates` does not charge it; charging it needs a ruling.
pub struct ClauseLetters<'s, 'a> {
    preparation: Preparation<'s, 'a>,
    /// The last observation, keyed by the state and protocol position.
    observed: ObservedCache,
    /// The protocol position the next clause readings observe.
    step: RefCell<Option<Arc<StepPosition>>>,
    /// How many states have been observed (not read from `observed`).
    observations: Cell<u64>,
    /// Original package call stop, retained beyond the letter engine boundary.
    call_failure: Rc<RefCell<Option<filament_eval::CallFailure>>>,
    use_failure: Rc<RefCell<Option<fsl_package_read::occurrence_source::UseSourceRefusal>>>,
    /// A prepared evaluator selected by the enclosing EN-1 run, when present.
    execution: Option<SelectedLetterExecution<'s>>,
}

struct SelectedLetterExecution<'s> {
    evaluator: &'s dyn BoundScalarEvaluator,
    limits: crate::execution::CallLimits,
    cancel: &'s filament_exact::Cancel,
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
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        self.clause_letters_with_identity(node, IdentityLimits::default())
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
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        self.letters(ClauseSource::Source(node), identity)
    }

    /// Prepare source policy letters on the caller's original representation
    /// ledger, borrowing immutable model identities and admitted bindings.
    ///
    /// # Errors
    /// Existing clause admission, accounting, cancellation or storage refusal.
    #[implements("FR-1011-AC-2", "FSpec-FR-803-AC-3")]
    pub fn clause_letters_with_meter<'s>(
        &'s self,
        node: &'s CheckedTemporalClauseNode,
        meter: &mut filament_exact::Meter,
    ) -> Result<ClauseLetters<'s, 'a>, LettersPreparationError> {
        self.prepare_clause_letters_with_meter(node, meter)
            .map(|prepared| ClauseLetters::from_preparation(Preparation::Owned(prepared)))
    }

    /// Retain immutable source bindings on the caller's original meter.
    ///
    /// # Errors
    /// The original clause admission, accounting, cancellation or storage refusal.
    #[implements("FR-1011-AC-2", "FSpec-FR-803-AC-3")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn prepare_clause_letters_with_meter<'s>(
        &'s self,
        node: &'s CheckedTemporalClauseNode,
        meter: &mut filament_exact::Meter,
    ) -> Result<PreparedClauseLetters<'s, 'a>, LettersPreparationError> {
        self.prepare_plan_clause_letters(ClauseSource::Source(node), meter)
    }

    /// Prepare the policy's original declaration and exact term occurrences.
    /// # Errors
    /// Original native projection, instance, accounting and binding refusals.
    pub fn prepare_plan_clause_letters<'s>(
        &'s self,
        source: ClauseSource<'s>,
        meter: &mut Meter,
    ) -> Result<PreparedClauseLetters<'s, 'a>, LettersPreparationError> {
        let budget: fsl_eval_kernel::policy_budget::Budget<'_, crate::automaton::PolicyStateError> =
            fsl_eval_kernel::policy_budget::Budget::new(meter);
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
                    .ok_or(LettersRefusal::NativeJoinBudgetUnavailable)?
                    .package();
                let (ledger, _) = self
                    .input()
                    .reference_budget()
                    .ok_or(LettersRefusal::NativeJoinBudgetUnavailable)?;
                let Ok(mut native) = ledger.lock() else {
                    return Err(LettersRefusal::NativeJoinBudgetUnavailable.into());
                };
                let mut literals = Vec::new();
                for (position, node) in clause.formula().nodes().iter().enumerate() {
                    budget.work(1)?;
                    if !matches!(node, filament_checked::model::temporal::FormulaNode::Holds) {
                        continue;
                    }
                    let term = package
                        .project_holds_for_use(claim, position, &mut native)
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
                    .project_guard_for_use(claim, &mut native)
                    .map_err(LettersRefusal::from)?
                {
                    retain_policy_literals(&term, &mut literals, &budget)?;
                }
                for index in 0..clause.captures().len() {
                    let term = package
                        .project_capture_for_use(claim, index, &mut native)
                        .map_err(LettersRefusal::from)?;
                    retain_policy_literals(&term, &mut literals, &budget)?;
                }
                drop(native);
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
                return Err(LettersRefusal::NativeJoinBudgetUnavailable.into());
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
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        self.package_clause_letters_with_identity(clause, key, IdentityLimits::default())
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
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        self.letters(
            ClauseSource::Package {
                clause,
                key,
                use_claim: None,
                parameter: None,
            },
            identity,
        )
    }

    /// Prepare letters for the actual package claim under the retained invocation ledger.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    pub fn package_clause_letters_for_use<'s>(
        &'s self,
        clause: &'s CheckedTemporalClause,
        claim: &'s filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        self.package_clause_letters_for_use_with_identity(clause, claim, IdentityLimits::default())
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
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        if self.input().reference_budget().is_none() {
            return Err(LettersRefusal::NativeJoinBudgetUnavailable);
        }
        self.letters(
            ClauseSource::Package {
                clause,
                key: claim.node(),
                use_claim: Some(claim),
                parameter: None,
            },
            identity,
        )
    }

    /// The step identities the package clause at `key` reads (FSpec FR-828),
    /// read from the admitted package. A package or clause node the system
    /// cannot resolve reads every step.
    #[must_use]
    #[implements("FR-205-AC-17")]
    pub fn package_clause_step_reads(
        &self,
        key: &NodeKey,
    ) -> crate::simulation::protocol::StepReads {
        use crate::simulation::protocol::StepReads;
        let Some(package) = self.input().admitted_package() else {
            return StepReads::Unknown;
        };
        let bare = fsl_package_read::BarePackage::new(package);
        let Some(clause) = package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| bare.node_key(&node.node_id).as_ref() == Some(key))
        else {
            return StepReads::Unknown;
        };
        let reads = package.step_reads_of_clause(&clause.node_id);
        StepReads::Package {
            message: reads.message_targets().clone(),
            delivery: reads.delivery_targets().clone(),
            effect: reads.effect_targets().clone(),
            exact: reads.is_exact(),
        }
    }

    #[implements("FR-337-AC-12")]
    fn letters<'s>(
        &'s self,
        node: ClauseSource<'s>,
        identity: IdentityLimits,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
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
                )
                .map_err(LettersRefusal::ReferenceBindingsAdmission)?
            }
            (ClauseSource::Package { clause, key, .. }, _) => {
                let (literals, barred) = self.evaluator().temporal_reference_literals(clause, key);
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
                    )
                    .map_err(LettersRefusal::ReferenceBindingsAdmission)?
            }
            (ClauseSource::Source(_), None) => self.reference_bindings.clone(),
        };
        let capture_reads = match node {
            ClauseSource::Source(_) => Vec::new(),
            ClauseSource::Package { clause, key, .. } if !clause.captures().is_empty() => {
                self.evaluator().package_captured_reads(clause, key)?
            }
            ClauseSource::Package { .. } => Vec::new(),
        };
        Ok(ClauseLetters::from_preparation(Preparation::Owned(
            PreparedClauseLetters {
                identity,
                system: self,
                node,
                capture_reads,
                capture_atoms: Vec::new(),
                reference_bindings: std::borrow::Cow::Owned(reference_bindings),
                parameter,
                type_key,
                overlapping: self
                    .populations
                    .iter()
                    .filter(|population| self.overlaps(population, parameter.clone()))
                    .map(|population| &population.key)
                    .collect(),
            },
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
        match self.preparation.node {
            ClauseSource::Source(node) => {
                node.atom_reads_captures(FormulaNodeId::from_arena_index(atom.index()))
            }
            ClauseSource::Package { .. } => self
                .preparation
                .capture_atoms
                .binary_search(&atom.index())
                .is_ok(),
        }
    }
    #[implements("FSpec-FR-803-AC-3", "FR-205-AC-17")]
    fn from_preparation(preparation: Preparation<'s, 'a>) -> Self {
        Self {
            preparation,
            observed: RefCell::new(None),
            step: RefCell::new(None),
            observations: Cell::new(0),
            call_failure: Rc::new(RefCell::new(None)),
            use_failure: Rc::new(RefCell::new(None)),
            execution: None,
        }
    }
}

impl<'s, 'a> ClauseLetters<'s, 'a> {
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

    fn with_execution_binding<'b>(
        &'b self,
        evaluator: &'b dyn BoundScalarEvaluator,
        limits: crate::execution::CallLimits,
        cancel: &'b filament_exact::Cancel,
    ) -> Result<ClauseLetters<'b, 'a>, filament_eval::UnsupportedEntry> {
        if !matches!(self.preparation.node, ClauseSource::Source(_)) {
            return Err(filament_eval::UnsupportedEntry {
                backend: evaluator.backend(),
                cause: filament_eval::UnsupportedCause::NotSupplied,
            });
        }
        let mut letters = ClauseLetters::from_preparation(Preparation::Borrowed(&self.preparation));
        letters.call_failure = Rc::clone(&self.call_failure);
        letters.use_failure = Rc::clone(&self.use_failure);
        letters.execution = Some(SelectedLetterExecution {
            evaluator,
            limits,
            cancel,
        });
        Ok(letters)
    }

    fn evaluate_selected_root(
        &self,
        root: &NodeKey,
        arguments: &[Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<filament_eval::Evaluation, AtomStop> {
        let Some(execution) = &self.execution else {
            return Err(fault("selected-letter-evaluation-has-a-prepared-binding"));
        };
        execution
            .evaluator
            .evaluate_expression_root(
                root,
                arguments,
                environment,
                &execution.limits,
                meter,
                execution.cancel,
            )
            .map_err(|failure| self.call_stop(failure))
    }

    fn selected_root_for(&self, expression: CheckedNode<'_>) -> Result<Option<NodeKey>, AtomStop> {
        let Some(package) = self.preparation.system.source_package() else {
            return Ok(None);
        };
        Ok(package.checked().node_key(expression).cloned())
    }

    fn unkeyed_interpreter_entry(&self) -> Result<(), AtomStop> {
        if self.execution.as_ref().is_some_and(|execution| {
            execution.evaluator.backend() == filament_eval::ExecutionBackendChoice::Interpreter
        }) {
            Ok(())
        } else {
            Err(self.call_stop(filament_eval::CallFailure::Unsupported(
                filament_eval::UnsupportedEntry {
                    backend: self.execution.as_ref().map_or(
                        filament_eval::ExecutionBackendChoice::Interpreter,
                        |execution| execution.evaluator.backend(),
                    ),
                    cause: filament_eval::UnsupportedCause::NotSupplied,
                },
            )))
        }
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
        meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        let node = match self.preparation.node {
            ClauseSource::Source(node) => node,
            ClauseSource::Package { key, use_claim, .. } => {
                let observed = self.observe(state)?;
                let bound = self.bound(&observed.rows, instance);
                let absent = bound
                    .is_none()
                    .then(|| PopulationKey::from_declaration(&instance.population));
                let over = match bound {
                    Some(bound) => bound,
                    None => self.key_reference(instance)?,
                };
                let evaluation = if let Some(claim) = use_claim {
                    let (shared, _) = self
                        .preparation
                        .system
                        .input()
                        .reference_budget()
                        .ok_or_else(|| fault("original-native-join-budget-is-retained"))?;
                    let mut budget = shared
                        .lock()
                        .map_err(|_| fault("native-join-budget-lock"))?;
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
                            meter,
                            claim,
                            &mut budget,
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
                            meter,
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
        let observed = self.observe(state)?;
        let condition = Condition { body, slots };
        let mut further =
            Vec::with_capacity(captures.len() + usize::from(node.clause().trigger().is_some()));
        if node.clause().trigger().is_some() {
            further.push(Value::Reference(self.key_reference(instance)?));
        }
        further.extend(captures.iter().cloned());
        if self.execution.is_some() {
            let over = self
                .bound(&observed.rows, instance)
                .unwrap_or(self.key_reference(instance)?);
            let mut arguments = vec![Value::Reference(over)];
            if node.clause().trigger().is_some() {
                arguments.push(Value::Reference(self.key_reference(instance)?));
            }
            arguments.extend(captures.iter().cloned());
            let evaluation = if let Some(root) = self.selected_root_for(body)? {
                self.evaluate_selected_root(
                    &root,
                    &arguments,
                    &observed.observation.environment,
                    meter,
                )?
            } else {
                self.unkeyed_interpreter_entry()?;
                let package =
                    self.preparation.system.source_package().ok_or_else(|| {
                        fault("selected-interpreter-entry-retains-checked-package")
                    })?;
                match self.bound(&observed.rows, instance) {
                    Some(bound) => evaluate_state_predicate_with_reference_bindings(
                        package,
                        &condition,
                        &observed.observation.environment,
                        Some(bound),
                        further,
                        Some(&self.preparation.reference_bindings),
                        meter,
                    ),
                    None => evaluate_state_predicate_at_absent_key_with_reference_bindings(
                        package,
                        &condition,
                        &observed.observation.environment,
                        self.key_reference(instance)?,
                        instance.population.node.clone(),
                        Some(&self.preparation.reference_bindings),
                        meter,
                    ),
                }
                .map_err(AtomStop::Fault)?
            };
            return reading(evaluation.outcome, evaluation.location.as_ref());
        }
        let evaluation = if let Some(package) = self.preparation.system.source_package() {
            match self.bound(&observed.rows, instance) {
                Some(bound) => evaluate_state_predicate_with_reference_bindings(
                    package,
                    &condition,
                    &observed.observation.environment,
                    Some(bound),
                    further,
                    Some(&self.preparation.reference_bindings),
                    meter,
                ),
                None => evaluate_state_predicate_at_absent_key_with_reference_bindings(
                    package,
                    &condition,
                    &observed.observation.environment,
                    self.key_reference(instance)?,
                    instance.population.node.clone(),
                    Some(&self.preparation.reference_bindings),
                    meter,
                ),
            }
        } else {
            match self.bound(&observed.rows, instance) {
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
                        meter,
                    ),
                None => self
                    .preparation
                    .system
                    .evaluator()
                    .evaluate_state_predicate_at_absent_key(
                        &condition,
                        &observed.observation.environment,
                        self.key_reference(instance)?,
                        instance.population.node.clone(),
                        meter,
                    ),
            }
        }
        .map_err(AtomStop::Fault)?;
        reading(evaluation.outcome, evaluation.location.as_ref())
    }

    /// Evaluate a clause's captures at an activation and return their typed
    /// values for the following `holds` reads.
    #[implements("FR-1000-AC-5", "FR-337-AC-11", "FR-090-AC-27")]
    pub(super) fn captures_with_values(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        meter: &mut Meter,
    ) -> Result<(CaptureReading, Vec<Value>), AtomStop> {
        let clause = self.preparation.node.clause();
        if clause.captures().iter().next().is_none() {
            return Ok((CaptureReading::Fixed, Vec::new()));
        }
        let observed = self.observe(state)?;
        let binders = 1 + usize::from(clause.trigger().is_some());
        let bound = self.bound(&observed.rows, instance);
        let absent_population = bound
            .is_none()
            .then(|| PopulationKey::from_declaration(&instance.population));
        let object = match &bound {
            Some(bound) => bound.clone(),
            None => self.key_reference(instance)?,
        };
        let mut values: Vec<Value> = Vec::new();
        for (index, (name, _)) in clause.captures().iter().enumerate() {
            let evaluation = match self.preparation.node {
                ClauseSource::Package { key, use_claim, .. } => {
                    let shared = self.preparation.system.input().reference_budget();
                    let mut budget = if use_claim.is_some() {
                        Some(
                            shared
                                .ok_or_else(|| fault("original-native-join-budget-is-retained"))?
                                .0
                                .lock()
                                .map_err(|_| fault("native-join-budget-lock"))?,
                        )
                    } else {
                        None
                    };
                    self.preparation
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
                            meter,
                            use_claim.zip(budget.as_deref_mut()),
                        )
                        .map_err(|failure| self.use_stop(failure))?
                }
                ClauseSource::Source(node) => {
                    let (body, slots) = node
                        .captures()
                        .get(index)
                        .map(|(body, slots)| (body.root(), *slots))
                        .ok_or_else(|| fault("engine-reads-the-typed-captures-of-a-clause"))?;
                    let capture = Condition { body, slots };
                    let mut arguments = vec![Value::Reference(object.clone()); binders];
                    arguments.extend(values.iter().cloned());
                    let absent = bound
                        .is_none()
                        .then(|| ((0..binders).collect(), instance.population.node.clone()));
                    if self.execution.is_some() {
                        if let Some(root) = self.selected_root_for(body)? {
                            Ok(self.evaluate_selected_root(
                                &root,
                                &arguments,
                                &observed.observation.environment,
                                meter,
                            )?)
                        } else {
                            self.unkeyed_interpreter_entry()?;
                            let package =
                                self.preparation.system.source_package().ok_or_else(|| {
                                    fault("selected-interpreter-entry-retains-checked-package")
                                })?;
                            crate::value::evaluate_capture_with_reference_bindings(
                                package,
                                &capture,
                                &observed.observation.environment,
                                arguments,
                                absent,
                                Some(&self.preparation.reference_bindings),
                                meter,
                            )
                        }
                    } else if let Some(package) = self.preparation.system.source_package() {
                        crate::value::evaluate_capture_with_reference_bindings(
                            package,
                            &capture,
                            &observed.observation.environment,
                            arguments,
                            absent,
                            Some(&self.preparation.reference_bindings),
                            meter,
                        )
                    } else {
                        self.preparation.system.evaluator().evaluate_capture(
                            &capture,
                            &observed.observation.environment,
                            arguments,
                            absent,
                            meter,
                        )
                    }
                    .map_err(AtomStop::Fault)?
                }
            };
            if let FamilyOutcome::Evaluated(Outcome::Completed(value)) = &evaluation.outcome {
                values.push(value.clone());
                continue;
            }
            let reading = match verdict(evaluation.outcome, evaluation.location.as_ref()) {
                ClauseEvaluationVerdict::Undecided(outcome) => {
                    if let Some(cause) = outcome.undefined_cause() {
                        CaptureReading::Undefined {
                            capture: name.to_owned(),
                            cause,
                        }
                    } else if let ClauseOutcome::Incomplete(incomplete) = outcome {
                        return Err(AtomStop::Incomplete(incomplete));
                    } else if let ClauseOutcome::FamilyIncomplete(cause) = outcome {
                        return Err(AtomStop::FamilyIncomplete(cause));
                    } else {
                        return Err(AtomStop::Refused(Box::new(outcome)));
                    }
                }
                ClauseEvaluationVerdict::True | ClauseEvaluationVerdict::False => {
                    return Err(fault("a-capture-completes-no-boolean-verdict"));
                }
            };
            return Ok((reading, values));
        }
        Ok((CaptureReading::Fixed, values))
    }

    /// The reference the `over` parameter reads as under `instance`'s key in
    /// the observed state: the first object of an overlapping population held
    /// under the key whose most-specific type conforms to the parameter's.
    fn bound(&self, rows: &[Row], instance: &ModelInstance) -> Option<ObjectReference> {
        rows.iter()
            .find(|row| {
                row.key == instance.key
                    && self
                        .preparation
                        .overlapping
                        .iter()
                        .any(|population| **population == row.population)
                    && self.preparation.system.types.conforms(
                        row.reference.object_type().clone(),
                        (*self.preparation.parameter).clone(),
                    )
            })
            .map(|row| row.reference.clone())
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
                let declaration = format!("{:?}", record.declaration());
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
    fn key_reference(&self, instance: &ModelInstance) -> Result<ObjectReference, AtomStop> {
        self.preparation
            .system
            .model
            .object_reference(self.preparation.type_key, &instance.key)
            .map_err(|_| fault("instance-key-names-a-reference"))
    }

    /// The written binding of the clause's `over` parameter to `instance`
    /// (FSpec FR-364's `over_binding`; [`ModelSystem::written_reference`]), or
    /// `None` when the model refuses a reference under the key.
    #[implements("FR-125-AC-9")]
    pub fn instance_reference(&self, instance: &ModelInstance) -> Option<ObjectReference> {
        self.preparation
            .system
            .written_reference(self.preparation.parameter.clone(), instance)
            .ok()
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
    ) -> Result<Option<DecisiveObservation>, AtomStop> {
        let observed = self.observe(state)?;
        Ok(self
            .bound(&observed.rows, instance)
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
    fn observe(&self, state: &ModelSimState) -> Result<Rc<Observed>, AtomStop> {
        let key = self
            .preparation
            .system
            .canonical_state_key_ref_with_identity(state, self.preparation.identity)
            .map_err(AtomStop::Encoding)?;
        let step = self.step.borrow().clone();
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
                    .observation(state.state(), state_document())
                    .map_err(|_| AtomStop::Unobservable(stop(BROKEN)))?;
                if let Some(position) = &step {
                    observation.environment = observation
                        .environment
                        .with_step_position(Arc::clone(position));
                }
                let rows = rows_of(self.preparation.system, state.state())
                    .map_err(AtomStop::Unobservable)?;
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
            } else if let ClauseOutcome::Incomplete(incomplete) = outcome {
                Err(AtomStop::Incomplete(incomplete))
            } else if let ClauseOutcome::FamilyIncomplete(cause) = outcome {
                Err(AtomStop::FamilyIncomplete(cause))
            } else {
                Err(AtomStop::Refused(Box::new(outcome)))
            }
        }
    }
}

impl ModelLetters for ClauseLetters<'_, '_> {
    #[implements("FR-1054-AC-1")]
    fn execution_entries(
        &self,
        atoms: &[FormulaNodeId],
        include_activation_guard: bool,
    ) -> Vec<crate::execution::EntrySelection> {
        let ClauseSource::Source(node) = self.preparation.node else {
            return Vec::new();
        };
        let formula_nodes = node.formula_nodes();
        let package = self.preparation.system.source_package();
        let mut entries = atoms
            .iter()
            .map(|atom| {
                let root = formula_nodes.get(atom.index()).cloned().or_else(|| {
                    node.conditions()
                        .get(&atom.index())
                        .and_then(|(body, _)| package?.checked().node_key(body.root()).cloned())
                });
                crate::execution::EntrySelection::expression(root)
            })
            .collect::<Vec<_>>();
        if include_activation_guard {
            let root = node
                .guard()
                .and_then(|(guard, _)| package?.checked().node_key(guard.root()).cloned());
            entries.push(crate::execution::EntrySelection::expression(root));
        }
        for (body, _) in node.captures() {
            let root = package.and_then(|package| package.checked().node_key(body.root()).cloned());
            entries.push(crate::execution::EntrySelection::expression(root));
        }
        let mut unique = Vec::with_capacity(entries.len());
        for entry in entries {
            if !unique.contains(&entry) {
                unique.push(entry);
            }
        }
        unique
    }

    fn supports_execution_binding(&self) -> bool {
        matches!(self.preparation.node, ClauseSource::Source(_))
    }

    fn with_execution_binding<'s>(
        &'s self,
        evaluator: &'s dyn BoundScalarEvaluator,
        limits: crate::execution::CallLimits,
        cancel: &'s filament_exact::Cancel,
    ) -> Result<Box<dyn ModelLetters + 's>, filament_eval::UnsupportedEntry> {
        ClauseLetters::with_execution_binding(self, evaluator, limits, cancel)
            .map(|letters| Box::new(letters) as Box<dyn ModelLetters + 's>)
    }

    fn take_execution_call_failure(&self) -> Option<filament_eval::CallFailure> {
        self.take_call_failure()
    }

    fn take_execution_use_failure(
        &self,
    ) -> Option<fsl_package_read::occurrence_source::UseSourceRefusal> {
        self.take_use_failure()
    }

    #[implements("FSpec-FR-370-AC-23")]
    fn begin_position(&self, state: &ModelSimState) -> Result<(), AtomStop> {
        let evaluator = self.preparation.system.evaluator();
        let (clause, key, claim) = match self.preparation.node {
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
        let count_for = |model: &str, population: &str| {
            state.state().populations.iter().find_map(|(key, objects)| {
                (key.package == model && key.node == population)
                    .then(|| u64::try_from(objects.len()).unwrap_or(u64::MAX))
            })
        };
        let refusal = evaluator
            .temporal_population_refusal(clause, key, claim.as_ref(), &count_for)
            .map_err(AtomStop::Fault)?;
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
        match self.preparation.node {
            ClauseSource::Source(node) => {
                StepReads::Source(crate::simulation::protocol::clause_step_reads(node))
            }
            ClauseSource::Package { key, .. } => {
                self.preparation.system.package_clause_step_reads(key)
            }
        }
    }

    /// # Errors
    ///
    /// [`AtomStop::Incomplete`] when the meter runs out in the evaluation; [`AtomStop::Refused`] when the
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
        meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        self.atom_with_captures(atom, instance, state, &[], meter)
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
        meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        let node = match self.preparation.node {
            ClauseSource::Source(node) => node,
            ClauseSource::Package { key, use_claim, .. } => {
                let observed = self.observe(state)?;
                let bound = self.bound(&observed.rows, instance);
                let absent = bound
                    .is_none()
                    .then(|| PopulationKey::from_declaration(&instance.population));
                let over = match bound {
                    Some(bound) => bound,
                    None => self.key_reference(instance)?,
                };
                let evaluation = if let Some(claim) = use_claim {
                    let (shared, _) = self
                        .preparation
                        .system
                        .input()
                        .reference_budget()
                        .ok_or_else(|| fault("original-native-join-budget-is-retained"))?;
                    let mut budget = shared
                        .lock()
                        .map_err(|_| fault("native-join-budget-lock"))?;
                    self.preparation
                        .system
                        .evaluator()
                        .evaluate_model_guard_for_use(
                            key,
                            Value::Reference(over),
                            absent.as_ref(),
                            &observed.observation.environment,
                            &self.preparation.reference_bindings,
                            meter,
                            claim,
                            &mut budget,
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
                            meter,
                        )
                        .map_err(|failure| self.call_stop(failure))?
                };
                return reading(evaluation.outcome, evaluation.location.as_ref());
            }
        };
        let (body, slots) = node
            .guard()
            .ok_or_else(|| fault("engine-reads-the-guard-of-a-guarded-clause"))?;
        let observed = self.observe(state)?;
        let condition = Condition {
            body: body.root(),
            slots,
        };
        if self.execution.is_some() {
            let object = self
                .bound(&observed.rows, instance)
                .unwrap_or(self.key_reference(instance)?);
            let binder_count = 1 + usize::from(node.clause().trigger().is_some());
            let arguments = vec![Value::Reference(object); binder_count];
            let evaluation = if let Some(root) = self.selected_root_for(body.root())? {
                self.evaluate_selected_root(
                    &root,
                    &arguments,
                    &observed.observation.environment,
                    meter,
                )?
            } else {
                self.unkeyed_interpreter_entry()?;
                let package =
                    self.preparation.system.source_package().ok_or_else(|| {
                        fault("selected-interpreter-entry-retains-checked-package")
                    })?;
                match self.bound(&observed.rows, instance) {
                    Some(bound) => crate::value::evaluate_activation_guard_with_reference_bindings(
                        package,
                        &condition,
                        &observed.observation.environment,
                        bound,
                        Some(&self.preparation.reference_bindings),
                        meter,
                    ),
                    None => crate::value::evaluate_activation_guard_at_absent_key_with_reference_bindings(
                        package,
                        &condition,
                        &observed.observation.environment,
                        self.key_reference(instance)?,
                        instance.population.node.clone(),
                        Some(&self.preparation.reference_bindings),
                        meter,
                    ),
                }
                .map_err(AtomStop::Fault)?
            };
            return reading(evaluation.outcome, evaluation.location.as_ref());
        }
        let evaluation = match self.bound(&observed.rows, instance) {
            Some(bound) => {
                if let Some(package) = self.preparation.system.source_package() {
                    crate::value::evaluate_activation_guard_with_reference_bindings(
                        package,
                        &condition,
                        &observed.observation.environment,
                        bound,
                        Some(&self.preparation.reference_bindings),
                        meter,
                    )
                } else {
                    self.preparation
                        .system
                        .evaluator()
                        .evaluate_activation_guard(
                            &condition,
                            &observed.observation.environment,
                            bound,
                            meter,
                        )
                }
            }
            None => {
                let key = self.key_reference(instance)?;
                if let Some(package) = self.preparation.system.source_package() {
                    crate::value::evaluate_activation_guard_at_absent_key_with_reference_bindings(
                        package,
                        &condition,
                        &observed.observation.environment,
                        key,
                        instance.population.node.clone(),
                        Some(&self.preparation.reference_bindings),
                        meter,
                    )
                } else {
                    self.preparation
                        .system
                        .evaluator()
                        .evaluate_activation_guard_at_absent_key(
                            &condition,
                            &observed.observation.environment,
                            key,
                            instance.population.node.clone(),
                            meter,
                        )
                }
            }
        }
        .map_err(AtomStop::Fault)?;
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
        meter: &mut Meter,
    ) -> Result<CaptureReading, AtomStop> {
        self.captures_with_values(instance, state, meter)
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
        meter: &mut Meter,
    ) -> Result<(CaptureReading, Vec<Value>), AtomStop> {
        self.captures_with_values(instance, state, meter)
    }

    #[implements("FR-337-AC-12")]
    fn atom_under(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        captures: &[Value],
        meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        self.atom_with_captures(atom, instance, state, captures, meter)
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
    fn activation_reads(&self) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        let node = match self.preparation.node {
            ClauseSource::Source(node) => node,
            ClauseSource::Package { clause, key, .. } => {
                let mut reads = self.preparation.system.activation_guard_reads(key)?;
                for index in 0..clause.captures().len() {
                    reads.extend(self.preparation.system.capture_reads(key, index)?);
                }
                return Ok(reads);
            }
        };
        let clause = node.clause();
        let mut reads = BTreeSet::new();
        let mut binders = vec![clause.over().clone()];
        binders.extend(
            clause
                .trigger()
                .map(|(name, value_type)| (name.to_owned(), value_type.clone())),
        );
        if let Some((guard, _)) = node.guard() {
            reads.extend(
                self.preparation
                    .system
                    .guard_reads(guard.root(), &binders)?,
            );
            self.add_reference_literal_reads(guard.root(), &mut reads);
        }
        for (index, (name, declared)) in clause.captures().iter().enumerate() {
            let (initializer, _) = node
                .captures()
                .get(index)
                .map(|(body, slots)| (body.root(), *slots))
                .ok_or(FootprintRefusal::Unresolved { what: "capture" })?;
            reads.extend(self.preparation.system.guard_reads(initializer, &binders)?);
            self.add_reference_literal_reads(initializer, &mut reads);
            binders.push((name.to_owned(), declared.clone()));
        }
        Ok(reads)
    }

    fn reads(&self, atom: FormulaNodeId) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        let node = match self.preparation.node {
            ClauseSource::Source(node) => node,
            ClauseSource::Package { key, .. } => {
                return self.preparation.system.holds_reads(key, atom.index());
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
            .atom_reads(node.clause().over(), condition)?;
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
    use filament_exact::{ChargePoint, Incomplete, LimitKind, Outcome};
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
    fn meter_and_refusal_siblings_keep_their_atom_stop_kinds() {
        let meter = FamilyOutcome::Evaluated(Outcome::Incomplete(Incomplete {
            limit_kind: LimitKind::WorkUnits,
            limit: 1,
            consumed: 1,
            next_charge: filament_exact::Integer::from(1_u64),
            charge_point: ChargePoint::FunctionCall,
        }));
        assert!(matches!(reading(meter, None), Err(AtomStop::Incomplete(_))));

        let refused = FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(Box::new(RefusedCause)));
        assert!(matches!(reading(refused, None), Err(AtomStop::Refused(_))));
    }
}

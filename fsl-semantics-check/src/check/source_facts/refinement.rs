// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts of the checked refinements (FR-400, FR-135 to FR-147).
//!
//! The provider's `CheckedRefinement` is the source-free rows, subjects and
//! identity an evaluator reads. What the checker and the package writer also
//! need is kept here, one [`RefinementFacts`] per refinement at the
//! refinement's index in `SourceCheckedGraph::refinements`. A refinement's row
//! expressions are numbered in the order of [`refinement_rows`]: each object
//! field's expression, each step row's receiver and arguments, then each
//! history update's expression; `RefinementFacts::row` gives the facts of
//! the row at that position.

use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::refinement::{
    CheckedPopulationUse, CheckedRefinement, CheckedRow, CheckedStepTarget, PopulationValue,
};
use filament_exact::{
    Bounds, CardinalityBound, CollectionKind, CollectionType, Integer, NodeKey, Stop,
    StorageBudget, ValueType,
};
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::Span;
use ix_trace_rs::implements;

use crate::check::refinement::{
    KeyedClassCatalog, KeyedRefinementRows, RefinementClassCatalog, RefinementFairness,
    RefinementStepSource, RowRoots,
};
use crate::check::exact_ops::Exact;
use crate::check::step_simulation::StepSimulationEntry;
use crate::check::{AbstractSide, AbstractStepClass, RefinementCause, RefinementRefusal};

/// The FSL-only facts of one row expression.
#[derive(Clone, Debug)]
pub struct RowFacts {
    pub(crate) site: String,
    pub(crate) spans: fsl_forms::ExpressionSpans,
    pub(crate) use_spans: Vec<Span>,
}

impl RowFacts {
    /// The declaration site the row body's locations name.
    pub fn site(&self) -> &str {
        &self.site
    }

    /// The row expression's span tree.
    pub fn spans(&self) -> &fsl_forms::ExpressionSpans {
        &self.spans
    }

    /// The span of each population use of the row, beside
    /// `CheckedRow::population_uses`.
    pub(crate) fn use_spans(&self) -> &[Span] {
        &self.use_spans
    }
}

/// The FSL-only facts of one step row.
#[derive(Clone, Debug)]
pub struct StepFacts {
    pub(crate) roots: Option<RowRoots>,
}

impl StepFacts {
    /// The concrete operation the row names and its name, when it names one.
    pub fn concrete_operation(&self) -> Option<(filament_exact::EffectiveId, &str)> {
        self.roots
            .as_ref()
            .map(|roots| (roots.operation.0.clone(), roots.operation.1.as_str()))
    }

}

/// The FSL-only facts of one checked refinement.
#[derive(Debug)]
pub struct RefinementFacts {
    pub(crate) profile: AuthoredProfileSelection,
    pub(crate) abstract_model_selection: DomainPackageRef,
    pub(crate) abstract_model_version: Option<String>,
    pub(crate) abstract_side: AbstractSide,
    pub(crate) abstract_internal: Vec<AbstractStepClass>,
    pub(crate) concrete_model_selection: DomainPackageRef,
    pub(crate) concrete_model_version: Option<String>,
    pub(crate) step_sources: Vec<RefinementStepSource>,
    pub(crate) concrete_fairness: Vec<RefinementFairness>,
    pub(crate) abstract_fairness: Vec<RefinementFairness>,
    pub(crate) class_catalog: Option<RefinementClassCatalog>,
    pub(crate) class_catalog_keys: Option<KeyedClassCatalog>,
    pub(crate) row_keys: Option<KeyedRefinementRows>,
    pub(crate) abstract_external_subject_node: Option<NodeKey>,
    pub(crate) package_name: Option<String>,
    pub(crate) declaration_span: Span,
    pub(crate) requirement: Option<filament_semantic_value::provenance::OccurrenceKey>,
    pub(crate) simulations: Vec<StepSimulationEntry>,
    pub(crate) rows: Vec<RowFacts>,
    pub(crate) steps: Vec<StepFacts>,
    pub(crate) history_order: Vec<usize>,
    pub(crate) v2_emittable: bool,
    pub(crate) proof_eligible: bool,
}

/// The canonical order of a refinement's history rows (FR-138).
#[implements("FR-138-AC-10")]
pub fn history_row_order_key<'a>(
    object_type: &'a DeclarationKey,
    field: &'a str,
) -> (&'a DeclarationKey, &'a str) {
    (object_type, field)
}

impl RefinementFacts {
    /// The infinite-trace profile selection.
    pub fn profile(&self) -> &AuthoredProfileSelection {
        &self.profile
    }

    /// The selected package identity for the abstract model.
    pub fn abstract_model_selection(&self) -> &DomainPackageRef {
        &self.abstract_model_selection
    }

    /// The selected abstract model package's source version, when admitted.
    pub fn abstract_model_version(&self) -> Option<&str> {
        self.abstract_model_version.as_deref()
    }

    /// The abstract subject: the model, or a protocol clause of it (FR-147).
    pub fn abstract_side(&self) -> &AbstractSide {
        &self.abstract_side
    }

    /// The abstract step classes the refinement's internal list makes
    /// internal, in ascending UTF-8 byte order of their alias-free spellings.
    pub fn abstract_internal(&self) -> &[AbstractStepClass] {
        &self.abstract_internal
    }

    /// The selected package identity for the concrete model.
    pub fn concrete_model_selection(&self) -> &DomainPackageRef {
        &self.concrete_model_selection
    }

    /// The selected concrete model package's source version, when admitted.
    pub fn concrete_model_version(&self) -> Option<&str> {
        self.concrete_model_version.as_deref()
    }

    /// Every authored step row's source region in source-row order.
    pub fn step_sources(&self) -> &[RefinementStepSource] {
        &self.step_sources
    }

    /// The authored refinement declaration span.
    pub const fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// The complete checked class catalogs for a refinement whose subjects
    /// contribute protocol or memory step classes.
    pub fn class_catalog(&self) -> Option<&RefinementClassCatalog> {
        self.class_catalog.as_ref()
    }

    /// The class catalog lowered to node keys, when every class node of it is
    /// in the package graph.
    pub fn class_catalog_keys(&self) -> Option<&KeyedClassCatalog> {
        self.class_catalog_keys.as_ref()
    }

    /// The concrete side's fairness set `F_C`.
    pub fn concrete_fairness(&self) -> &[RefinementFairness] {
        &self.concrete_fairness
    }

    /// The operation fairness constraints of [`Self::concrete_fairness`].
    pub fn concrete_operation_fairness(&self) -> impl Iterator<Item = &FairnessConstraint> + '_ {
        self.concrete_fairness
            .iter()
            .filter_map(RefinementFairness::operation_constraint)
    }

    /// The abstract side's fairness set `F_A`.
    pub fn abstract_fairness(&self) -> &[RefinementFairness] {
        &self.abstract_fairness
    }

    /// The operation fairness constraints of [`Self::abstract_fairness`].
    pub fn abstract_operation_fairness(&self) -> impl Iterator<Item = &FairnessConstraint> + '_ {
        self.abstract_fairness
            .iter()
            .filter_map(RefinementFairness::operation_constraint)
    }

    /// The abstract model's external `model_root` node (FSpec FR-375).
    pub fn abstract_external_subject_node(&self) -> Option<&NodeKey> {
        self.abstract_external_subject_node.as_ref()
    }

    /// The package name the refinement was checked in.
    pub fn package_name(&self) -> Option<&str> {
        self.package_name.as_deref()
    }

    /// FR-144: the occurrence that keys the refinement's requirement record.
    pub fn requirement_occurrence(
        &self,
    ) -> Option<&filament_semantic_value::provenance::OccurrenceKey> {
        self.requirement.as_ref()
    }

    /// FR-146: the per-step simulation records S3 wrote beside the
    /// refinement record.
    pub fn step_simulations(&self) -> &[StepSimulationEntry] {
        &self.simulations
    }

    /// FR-144 (ADR-020 "Negotiation"): the TP-5 property form of the
    /// refinement's record.
    pub fn property_form(&self) -> filament_semantic_value::fairness::PropertyForm {
        filament_semantic_value::fairness::PropertyForm::Refinement {
            liveness: !self.abstract_fairness.is_empty(),
        }
    }

    /// The facts of the row expression at `position` of [`refinement_rows`].
    pub(crate) fn row(&self, position: usize) -> Option<&RowFacts> {
        self.rows.get(position)
    }

    /// The facts of the step row at `index` of `CheckedRefinement::steps`.
    pub fn step(&self, index: usize) -> Option<&StepFacts> {
        self.steps.get(index)
    }

    /// Whether the declaration is in the current V2 emission slice.
    pub const fn v2_emittable(&self) -> bool {
        self.v2_emittable
    }

    /// Whether S5 states step-simulation obligations for the refinement
    /// (FSpec FR-322's proof-eligible owner).
    pub const fn proof_eligible(&self) -> bool {
        self.proof_eligible
    }

    /// The authored rows lowered to node keys, when every node they name is
    /// in the package graph.
    pub fn row_keys(&self) -> Option<&KeyedRefinementRows> {
        self.row_keys.as_ref()
    }

}

/// Every row expression of `refinement`, in the order `RefinementFacts::row`
/// numbers them.
pub fn refinement_rows(refinement: &CheckedRefinement) -> Vec<&CheckedRow> {
    let fields = refinement
        .objects()
        .iter()
        .flat_map(|object| object.fields().iter().map(|field| field.expression()));
    let steps = refinement
        .steps()
        .iter()
        .flat_map(|step| match step.target() {
            CheckedStepTarget::Abstract {
                receiver,
                arguments,
                ..
            } => std::iter::once(receiver.as_ref())
                .chain(arguments.iter().flatten())
                .collect::<Vec<_>>(),
            CheckedStepTarget::Node { arguments, .. } => arguments.iter().flatten().collect(),
            CheckedStepTarget::Stutter | CheckedStepTarget::Any => Vec::new(),
        });
    let updates = refinement
        .history()
        .iter()
        .flat_map(|history| history.updates().iter().map(|update| update.expression()));
    fields.chain(steps).chain(updates).collect()
}

/// Whether the refinement is step for step: no dense concrete time, and every
/// row maps a concrete operation to an abstract operation step. Protocol
/// rows, `stutter`, `any`, and dense-time subjects do not preserve the step
/// positions the `previous` and bounded interval operators need.
pub fn is_step_for_step(refinement: &CheckedRefinement, concrete_time_is_dense: bool) -> bool {
    use filament_checked::model::refinement::CheckedStepClass;
    !concrete_time_is_dense
        && refinement.steps().iter().all(|row| {
            matches!(row.class(), CheckedStepClass::Operation(_))
                && matches!(row.target(), CheckedStepTarget::Abstract { .. })
        })
}

/// The row value's type once the population's universe has `size` objects,
/// or `None` when that bound is not representable.
///
/// # Errors
///
/// The stop of building the type under `bounds` and `storage`.
pub fn admitted_population_type(
    used: &CheckedPopulationUse,
    size: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<ValueType>, Stop> {
    let exact = Exact::new(bounds, storage);
    let count = Integer::from(size);
    Ok(Some(match used.value() {
        PopulationValue::Objects => {
            let Ok(bound) = CardinalityBound::new(0, size) else {
                return Ok(None);
            };
            ValueType::collection(
                CollectionType::new(
                    CollectionKind::Set,
                    ValueType::Reference(used.member().clone()),
                    Some(bound),
                ),
                bounds,
                storage,
            )?
        }
        PopulationValue::Count => ValueType::Int(exact.interval(Integer::zero(), count)?),
        PopulationValue::Sum { summand } => {
            let lower = exact.mul(summand.lower(), &count)?;
            let upper = exact.mul(summand.upper(), &count)?;
            let zero = Integer::zero();
            ValueType::Int(exact.interval(
                if lower < zero { lower } else { Integer::zero() },
                if upper > zero { upper } else { zero },
            )?)
        }
    }))
}

/// Whether the row's value fits the type it is used as when the population
/// has `size` objects.
fn fits_at(
    used: &CheckedPopulationUse,
    size: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    let Some(actual) = admitted_population_type(used, size, bounds, storage)? else {
        return Ok(false);
    };
    let required = used.required();
    Ok(match (&actual, required) {
        (ValueType::Int(_), ValueType::Integer) => true,
        (ValueType::Int(source), ValueType::Int(target)) => {
            target.lower() <= source.lower() && source.upper() <= target.upper()
        }
        // `Set<Reference<T>>[0, n]` fits a set of the same element whose
        // bound contains `[0, n]`, or has none.
        (ValueType::Collection(source), ValueType::Collection(target)) => {
            source.kind() == target.kind()
                && source.element() == target.element()
                && match (source.bound(), target.bound()) {
                    (_, None) => true,
                    (Some(source), Some(target)) => {
                        target.minimum() <= source.minimum() && source.maximum() <= target.maximum()
                    }
                    (None, Some(_)) => false,
                }
        }
        _ => actual == *required,
    })
}

/// FR-139: checks the bounds that depend on a population's universe size,
/// once a request admits the concrete subject's `universes` and before
/// exploration. Each `universes` entry is the number of objects of one
/// concrete population. A row whose value, with that size substituted for
/// `n`, does not fit the type it is used as is refused `ill_typed`/
/// `type-mismatch`, naming the row, the population and its size; a population
/// with no entry is refused `missing_declaration`/`missing-name`.
///
/// # Errors
///
/// The stop of building a row's admitted type under `bounds` and `storage`;
/// otherwise every refusal, in row order, in the inner result.
pub fn admit_universes(
    refinement: &CheckedRefinement,
    facts: &RefinementFacts,
    universes: &BTreeMap<DeclarationKey, u64>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<(), Vec<RefinementRefusal>>, Stop> {
    // Fields and step rows only: a history update's population uses are not
    // universe-bounded.
    let history_rows: usize = refinement
        .history()
        .iter()
        .map(|history| history.updates().len())
        .sum();
    let rows = refinement_rows(refinement);
    let bounded = rows.len() - history_rows;
    let mut refusals = Vec::new();
    for (position, row) in rows.into_iter().take(bounded).enumerate() {
        let spans = facts.row(position).map_or(&[][..], RowFacts::use_spans);
        for (used, span) in row.population_uses().iter().zip(spans) {
            let cause = match universes.get(used.key()) {
                None => RefinementCause::Unresolved {
                    name: used.population().to_owned(),
                    held_by: None,
                },
                Some(size) if fits_at(used, *size, bounds, storage)? => continue,
                Some(size) => RefinementCause::PopulationBound {
                    row: used.row().to_owned(),
                    population: used.population().to_owned(),
                    size: *size,
                },
            };
            refusals.push(RefinementRefusal {
                refinement: refinement.name().to_owned(),
                span: *span,
                cause,
            });
        }
    }
    if refusals.is_empty() {
        Ok(Ok(()))
    } else {
        Ok(Err(refusals))
    }
}

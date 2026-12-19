// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original package plan terms under the invocation's preparation capability.

use crate::input_preparation::InputPreparation;
use crate::reader_protocol_projection::preparation::native_expression::NativeExpressionCaller;
use crate::wire_id::WireGraph;
use filament_contract_model::{
    BoundedDomainForm, CheckedLiteralValue, CheckedNodeId, CheckedNodeKind, ClaimForm, ModelForm,
    SelectedExactIdentity,
};
use filament_exact::ValueType;
use filament_semantic_value::declaration::CompositeShape;
use filament_semantic_value::location::ExpressionOwner;
use std::cell::RefCell;

use super::{BareSynthesis, BareSynthesisObjective};
use crate::bare::BarePackage;
use crate::bare_slot::{BareProtocolPreparationError, SlotAdmission, SlotFailure};
use crate::internal::plan_candidate::reference;
use crate::protocol_selection::SlotSelectionFailure;
use ix_trace_rs::implements;

use crate::reader_protocol_projection::{
    BareWalker, LookupPreparation, ReaderProtocolProjection, ReaderProvision,
};
use crate::BareWorld;

/// Original native preparation is retained separately from term selection.
/// Keeping it inline requires no new allocation after its owner has stopped.
#[derive(Debug, thiserror::Error)]
pub enum PlanSynthesisReadFailure {
    /// Original owner preparation or checked structural identity refusal.
    #[error(transparent)]
    Input(crate::input_preparation::InputPreparationFailure),
    /// Original world or native expression projection refusal.
    #[error("native plan projection refused")]
    Projection(BareProtocolPreparationError),
    /// Original S3 shape, world or field-product refusal.
    #[error("native plan shape refused: {site}", site = .0.site())]
    Shape(fsl_semantics::check::PackagePlanAdmissionFailure),
}

impl PlanSynthesisReadFailure {
    /// The caller's stop, carried as the input owner's stop.
    fn from_stop(stop: filament_exact::Stop) -> Self {
        Self::Input(stop.into())
    }
}

impl From<BareProtocolPreparationError> for PlanSynthesisReadFailure {
    fn from(original: BareProtocolPreparationError) -> Self {
        Self::Projection(original)
    }
}
impl From<crate::bare_slot::BareSelectionFailure> for PlanSynthesisReadFailure {
    fn from(original: crate::bare_slot::BareSelectionFailure) -> Self {
        Self::Projection(original.into())
    }
}

impl BarePackage<'_> {
    /// Compare a policy's original over type to the selected model's types.
    #[implements("FR-1012-AC-15", "FSpec-FR-806-AC-3", "FR-940-AC-67")]
    pub fn plan_model_contains_object(
        &self,
        view: &fsl_semantics::model::normalize::EffectiveView,
        object: &filament_exact::EffectiveId,
        input: &mut InputPreparation<'_>,
    ) -> Result<bool, PlanSynthesisReadFailure> {
        for (key, identity) in view.type_identities() {
            input.work(0).map_err(PlanSynthesisReadFailure::from_stop)?;
            if object == identity && view.model_index().is_object_type(key) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Read the original over binder from a selected temporal declaration.
    #[implements("FR-1012-AC-15", "FR-940-AC-67")]
    pub fn plan_temporal_parameter(
        &self,
        declaration: &CheckedNodeId,
        graph: &WireGraph,
        input: &mut InputPreparation<'_>,
    ) -> Result<CheckedNodeId, PlanSynthesisReadFailure> {
        use filament_contract_model::{CheckedTerm, TemporalForm, ValueForm};
        let package = self.package();
        let input = RefCell::new(input);
        let lookup = LookupPreparation::new(&input);
        let caller = NativeExpressionCaller::new(&input, &lookup);
        let admission = SlotAdmission::Provision(&caller);
        let projected = (|| {
            let selected = caller.key(graph, declaration)?;
            let bad = || malformed(&admission, &selected);
            if caller.node_kind(package, declaration)?
                != Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause))
            {
                return Err(bad());
            }
            let node = admission.lookup(package, declaration)?.ok_or_else(bad)?;
            let CheckedTerm::Application { arguments, .. } = &node.body else {
                return Err(bad());
            };
            let [over, .., _formula] = arguments.as_slice() else {
                return Err(bad());
            };
            let parameter = reference(over).ok_or_else(bad)?;
            if arguments.len() != 6
                || caller.node_kind(package, parameter)?
                    != Some(CheckedNodeKind::Value(ValueForm::Parameter))
            {
                return Err(bad());
            }
            Ok(caller.copy_id(parameter)?)
        })();
        if let Some(original) = caller.take_native_failure() {
            return Err(PlanSynthesisReadFailure::Input(original));
        }
        crate::reader_protocol_projection::preparation_finish(
            &caller,
            projected.map_err(|original| admission.error(original)),
        )
        .map_err(PlanSynthesisReadFailure::Projection)
    }

    /// Identify the selected native domain view by its authenticated object identity.
    /// The selected views are the original owners retained by model admission.
    #[implements("FR-1012-AC-15", "FR-940-AC-67")]
    pub fn plan_model_view<'a>(
        &self,
        synthesis: &BareSynthesis,
        models: Option<&'a [fsl_semantics::model::intake::NormalizedModel]>,
        input: &mut InputPreparation<'_>,
    ) -> Result<&'a fsl_semantics::model::normalize::EffectiveView, PlanSynthesisReadFailure> {
        let malformed = |locus| {
            PlanSynthesisReadFailure::Shape(
                fsl_semantics::check::PackagePlanAdmissionFailure::Malformed(locus),
            )
        };
        let models = models.ok_or_else(|| malformed("missing-model-views"))?;
        if !synthesis.belongs_to(self) {
            return Err(BareProtocolPreparationError::ForeignWorld.into());
        }
        let Some(grammar) = synthesis.grammar() else {
            return Err(malformed("plan-grammar-model"));
        };
        let selected = (|| {
            let mut selected: Option<&fsl_semantics::model::normalize::EffectiveView> = None;
            for model in models {
                input.work(0)?;
                let view = model.view();
                for (key, identity) in view.type_identities() {
                    input.work(0)?;
                    if grammar == identity && view.model_index().is_object_type(key) {
                        if selected.is_some_and(|found| !std::ptr::eq(found, view)) {
                            return Ok(None);
                        }
                        selected = Some(view);
                    }
                }
            }
            Ok::<_, filament_exact::Stop>(selected)
        })()
        .map_err(PlanSynthesisReadFailure::from_stop)?;
        selected.ok_or_else(|| malformed("plan-grammar-model"))
    }

    /// Admit the existing checked metadata through S3 on the original native input.
    #[implements("FR-1012-AC-15", "FR-1012-AC-18")]
    #[allow(clippy::too_many_arguments)]
    pub fn admit_plan_shape(
        &self,
        synthesis: &BareSynthesis,
        world: &BareWorld,
        view: &fsl_semantics::model::normalize::EffectiveView,
        field_model: &fsl_semantics::model::state::StateModel,
        operations: &filament_checked::model::operation::OperationTable,
        probabilities: &filament_checked::model::probabilistic::CheckedProbabilisticModel,
        source: Option<&filament_checked::model::timed::CheckedTimeSourceRef>,
        input: &mut InputPreparation<'_>,
    ) -> Result<filament_checked::model::plan::CheckedPlan, PlanSynthesisReadFailure> {
        use fsl_semantics::check::PackagePlanAdmissionFailure;
        if !synthesis.belongs_to(self) || !world.belongs_to(self) {
            return Err(BareProtocolPreparationError::ForeignWorld.into());
        }
        let (Some(grammar), Some(candidate)) = (synthesis.grammar(), synthesis.plan_type()) else {
            return Err(PlanSynthesisReadFailure::Shape(
                PackagePlanAdmissionFailure::Malformed("missing-plan-grammar"),
            ));
        };
        fsl_semantics::check::admit_package_plan(
            world.types(),
            world.enum_members(),
            view,
            operations,
            probabilities,
            grammar,
            candidate,
            source,
            field_model,
            input.bounds(),
            input.storage_owner(),
        )
        .map_err(PlanSynthesisReadFailure::from_stop)?
        .map_err(PlanSynthesisReadFailure::Shape)
    }

    /// Project a retained state clause for the plan result-domain proof using
    /// the same reader, checked terms and original caller session.
    ///
    /// # Errors
    /// Original owner, world or preparation refusal.
    pub fn project_plan_postcondition(
        &self,
        clause: &filament_exact::NodeKey,
        name: &str,
        world: &BareWorld,
        graph: &WireGraph,
        input: &mut InputPreparation<'_>,
    ) -> Result<crate::BareStateClause, PlanSynthesisReadFailure> {
        if !world.belongs_to(self) {
            return Err(BareProtocolPreparationError::ForeignWorld.into());
        }
        let (_, identities) = self.witness()?;
        let input = RefCell::new(input);
        let lookup = LookupPreparation::new(&input);
        let caller = NativeExpressionCaller::new(&input, &lookup);
        let admission = SlotAdmission::Provision(&caller);
        let projected = self.project_state_clause_using(
            clause,
            name,
            graph,
            &admission,
            crate::reader_protocol_projection::ReaderProvision::bounds(&caller),
            crate::reader_protocol_projection::ReaderProvision::storage_budget(&caller),
            || {
                BareWalker::new_with_retained_graph(
                    self.package(),
                    identities,
                    self.equality_decisions(),
                    self.exact_type_projections(),
                    self.dependency_views(),
                    graph,
                    &lookup,
                )
                .map_err(|original| {
                    BareProtocolPreparationError::Identity(
                        crate::reader_protocol_projection::native_index::diagnostic_failure(
                            original,
                        ),
                    )
                })
            },
            |projection, root, _node| {
                if projection.has_unrepresented_types_with(world.types(), &caller)? {
                    return Err(
                        admission.missing_type(self.package().name(), admission.key_copy(root)?)?
                    );
                }
                Ok(())
            },
        );
        if let Some(original) = caller.take_native_failure() {
            return Err(PlanSynthesisReadFailure::Input(original));
        }
        crate::reader_protocol_projection::preparation_finish(
            &caller,
            projected.map_err(|original| admission.error(original)),
        )
        .map_err(PlanSynthesisReadFailure::Projection)
    }

    /// Read a selected state-model plan declaration using the original world,
    /// native preparation budget and scalar meter. This projects original
    /// expressions; it neither checks source nor constructs source graph nodes.
    ///
    /// # Errors
    /// Original selection, world, structural preparation or literal failures.
    #[implements("FR-533-AC-6", "FR-226-AC-9", "FR-940-AC-67")]
    #[ix_trace_rs::string_edge]
    pub fn project_plan_synthesis_with(
        &self,
        declaration: &CheckedNodeId,
        world: &BareWorld,
        graph: &WireGraph,
        input: &mut InputPreparation<'_>,
    ) -> Result<BareSynthesis, PlanSynthesisReadFailure> {
        if !world.belongs_to(self) {
            return Err(BareProtocolPreparationError::ForeignWorld.into());
        }
        let package = self.package();
        let (_, identities) = self.witness()?;
        let input = RefCell::new(input);
        let lookup = LookupPreparation::new(&input);
        let walker = BareWalker::new_with_retained_graph(
            package,
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            graph,
            &lookup,
        )
        .map_err(PlanSynthesisReadFailure::Input)?;
        let caller = NativeExpressionCaller::new(&input, &lookup);
        let admission = SlotAdmission::Provision(&caller);
        let result = (|| {
            let selected = caller.key(graph, declaration)?;
            let malformed = || malformed(&admission, &selected);
            let node = admission
                .lookup(package, declaration)?
                .ok_or_else(malformed)?;
            if caller.node_kind(package, declaration)?
                != Some(CheckedNodeKind::Claim(ClaimForm::SynthesisRequest))
            {
                return Err(malformed());
            }
            let grammar_id = admission
                .group(&node.body, "grammar")?
                .and_then(reference)
                .ok_or_else(malformed)?;
            if caller.node_kind(package, grammar_id)?
                != Some(CheckedNodeKind::Model(ModelForm::ObjectType))
            {
                return Err(malformed());
            }
            let mut grammar = None;
            for row in identities.declaration_rows() {
                caller.work(1)?;
                if caller
                    .compare_ids(&row.structural_node, grammar_id)?
                    .is_eq()
                {
                    let SelectedExactIdentity::Object(object) = &row.exact_identity else {
                        return Err(malformed());
                    };
                    grammar = Some(caller.copy_effective(object)?);
                    break;
                }
            }
            let grammar = grammar.ok_or_else(malformed)?;
            let candidate_id = admission
                .group(&node.body, "candidate")?
                .and_then(reference)
                .ok_or_else(malformed)?;
            let domain_id = admission
                .group(&node.body, "domain")?
                .and_then(reference)
                .ok_or_else(malformed)?;
            let satisfies_id = admission
                .group(&node.body, "satisfies")?
                .and_then(reference)
                .ok_or_else(malformed)?;
            let domain_node = admission
                .lookup(package, domain_id)?
                .ok_or_else(malformed)?;
            if caller.node_kind(package, domain_id)?
                != Some(CheckedNodeKind::BoundedDomain(
                    BoundedDomainForm::IntegerRange,
                ))
            {
                return Err(malformed());
            }
            let bound = |name| {
                let term = admission
                    .group(&domain_node.body, name)?
                    .ok_or_else(malformed)?;
                match caller.literal_read(term)?.map(|literal| literal.value) {
                    Some(CheckedLiteralValue::Integer(value)) => Ok(value),
                    _ => Err(malformed()),
                }
            };
            let domain = crate::exact::interval(
                bound("min")?,
                bound("max")?,
                caller.bounds(),
                caller.storage_budget(),
            )
            .map_err(|stop| caller.stop(stop))?
            .ok_or_else(malformed)?;
            let candidate = caller.key(graph, candidate_id)?;
            let satisfies_key = caller.key(graph, satisfies_id)?;
            let project =
                |root: &filament_exact::NodeKey| -> Result<ReaderProtocolProjection, SlotFailure> {
                    let projection = admission.map_projection_result(walker.project_term_with(
                        root,
                        std::slice::from_ref(&candidate),
                        0,
                        ExpressionOwner::Expression,
                        &caller,
                    ))?;
                    if projection.has_unrepresented_types_with(world.types(), &caller)? {
                        return Err(malformed());
                    }
                    Ok(projection)
                };
            let candidate_projection = project(&candidate)?;
            let candidate_type = caller.copy_type(
                candidate_projection
                    .value_type(candidate_projection.root())
                    .ok_or_else(malformed)?,
            )?;
            let ValueType::Composite(record) = &candidate_type else {
                return Err(malformed());
            };
            let record = world
                .types()
                .composite(record, caller.bounds(), caller.storage_budget())
                .map_err(|stop| caller.stop(stop))?
                .ok_or_else(malformed)?;
            if !matches!(record.shape(), CompositeShape::Record(_)) {
                return Err(malformed());
            }
            let satisfies = project(&satisfies_key)?;
            let candidate_slot = satisfies
                .local_slot_with(&candidate, &caller)?
                .ok_or_else(malformed)?;
            let objective = match admission.group(&node.body, "objective")? {
                None => None,
                Some(filament_contract_model::CheckedTerm::Aggregate { members, .. })
                    if members.is_empty() =>
                {
                    None
                }
                Some(term) => {
                    let text = |name| {
                        let term = admission.group(term, name)?.ok_or_else(malformed)?;
                        match caller.literal_read(term)?.map(|literal| literal.value) {
                            Some(CheckedLiteralValue::Text(value)) => Ok(caller.text(value)?),
                            _ => Err(malformed()),
                        }
                    };
                    let direction = text("direction")?;
                    let text = text("text")?;
                    let root = admission
                        .group(term, "expression")?
                        .and_then(reference)
                        .ok_or_else(malformed)?;
                    let is_candidate = caller.compare_ids(root, candidate_id)?.is_eq();
                    let root = caller.key(graph, root)?;
                    Some(BareSynthesisObjective {
                        direction,
                        text,
                        is_candidate,
                        expression: project(&root)?,
                    })
                }
            };
            let population_bounds = read_plan_population_bounds(
                self, &node.body, graph, &walker, &admission, &caller, malformed,
            )?;
            // Acquire only the actual new outgoing owner reference; the
            // admitted package's immutable backing remains the same owner.
            caller.storage(std::mem::size_of::<std::sync::Arc<()>>())?;
            Ok(BareSynthesis {
                candidate,
                candidate_slot,
                domain,
                satisfies,
                objective,
                plan_type: Some(candidate_type),
                grammar: Some(grammar),
                population_bounds,
                owner: self.owner(),
            })
        })();
        let result = result.and_then(|synthesis| {
            caller.work(0)?;
            Ok(synthesis)
        });
        let projected = crate::reader_protocol_projection::preparation_finish(
            &caller,
            result.map_err(|original| admission.error(original)),
        );
        match caller.take_native_failure() {
            Some(original) => Err(PlanSynthesisReadFailure::Input(original)),
            None => projected.map_err(PlanSynthesisReadFailure::Projection),
        }
    }
}

#[implements("FR-1013-AC-2", "FSpec-FR-806-AC-4", "FR-940-AC-67")]
fn read_plan_population_bounds(
    bare: &BarePackage<'_>,
    body: &filament_contract_model::CheckedTerm,
    graph: &WireGraph,
    walker: &BareWalker<'_>,
    admission: &SlotAdmission<'_>,
    caller: &NativeExpressionCaller<'_, '_, '_>,
    malformed: impl Fn() -> SlotFailure,
) -> Result<Vec<(filament_checked::key::DeclarationKey, u64)>, SlotFailure> {
    use filament_checked::key::DeclarationKey;
    use filament_contract_model::{CheckedTerm, RelationForm};

    let mut bounds = Vec::new();
    let Some(bounds_term) = admission.group(body, "population_bounds")? else {
        return Ok(bounds);
    };
    let CheckedTerm::Aggregate { members, .. } = bounds_term else {
        return Err(malformed());
    };
    let package = bare.package();
    let (pairs, remainder) = members.as_chunks::<2>();
    if !remainder.is_empty() {
        return Err(malformed());
    }
    for (index, [declared, domain]) in pairs.iter().enumerate() {
        admission.work(1)?;
        let declared = reference(declared).ok_or_else(&malformed)?;
        let domain = reference(domain).ok_or_else(&malformed)?;
        if caller.node_kind(package, declared)?
            != Some(CheckedNodeKind::Relation(RelationForm::Population))
            || caller.node_kind(package, domain)?
                != Some(CheckedNodeKind::BoundedDomain(
                    BoundedDomainForm::ModelPopulation,
                ))
        {
            return Err(malformed());
        }
        for [previous, _] in pairs.iter().take(index) {
            let previous = reference(previous).ok_or_else(&malformed)?;
            if caller.compare_ids(previous, declared)?.is_eq() {
                return Err(malformed());
            }
        }
        let declared = caller.key(graph, declared)?;
        let (original, catalog_members) = bare
            .population_types_with(&declared, caller)?
            .ok_or_else(&malformed)?;
        let (member, maximum) = admission
            .map_projection_result(walker.plan_population_descriptor_with(domain, caller))?;
        let (ValueType::Reference(member), Some(maximum)) = (&member, maximum) else {
            return Err(malformed());
        };
        let mut agreed = false;
        for original_member in catalog_members {
            if caller.effective_equal(original_member, member)? {
                agreed = true;
                break;
            }
        }
        if !agreed {
            return Err(malformed());
        }
        admission.push(
            &mut bounds,
            (
                DeclarationKey {
                    package: caller.text(&original.package)?,
                    node: caller.text(&original.node)?,
                },
                maximum,
            ),
        )?;
    }
    Ok(bounds)
}

fn malformed(admission: &SlotAdmission<'_>, selected: &filament_exact::NodeKey) -> SlotFailure {
    match admission.key_copy(selected) {
        Ok(key) => SlotFailure::Selection(SlotSelectionFailure::MalformedNode(key).into()),
        Err(original) => original,
    }
}

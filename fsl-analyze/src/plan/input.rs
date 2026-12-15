// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole-plan admission over source or admitted package facts.

use super::*;
use fsl_package::AnalysisView;
use fsl_eval::simulation::model::{
    ModelBasedTestInput, ModelCheckInput, PackageModelInput, ReferenceBudget,
};

/// The retained invocation facts of a package plan.
pub struct PackagePlanInput<'a> {
    /// The package's model input, already carrying its original native ledger.
    pub model: &'a PackageModelInput<'a>,
    /// The exact admitted bytes for engine requests and replay.
    pub bytes: &'a [u8],
    /// The admitted dependency and witness supply.
    pub supply: fsl_replay::HandoffSupply<'a>,
}

/// The admitted owner of a verification plan's referenced declarations.
pub enum PlanPackage<'a> {
    /// An S4 source package.
    Source(&'a CheckedPackage),
    /// An admitted package invocation, with no source graph.
    Package(PackagePlanInput<'a>),
}

struct ResolvedNode {
    claim: OccurrenceKey,
    clause: filament_exact::NodeKey,
    state_subject: bool,
}

/// A plan whose complete reference graph was admitted before any dispatch.
pub struct ResolvedPlan<'a> {
    pub(super) owner: PlanPackage<'a>,
    document: &'a VerificationPlan,
    nodes: Vec<ResolvedNode>,
    pub(super) order: Vec<usize>,
    pub(super) budget: ReferenceBudget,
    model: ModelCheckInput<'a>,
}

impl std::ops::Deref for ResolvedPlan<'_> {
    type Target = VerificationPlan;
    fn deref(&self) -> &Self::Target {
        self.document
    }
}

impl<'a> ResolvedPlan<'a> {
    /// Resolve every plan node before snapshot admission or negotiation.
    ///
    /// # Errors
    /// A located malformed reference or the original package/plan refusal.
    pub fn admit(
        owner: PlanPackage<'a>,
        document: &'a VerificationPlan,
        limits: &AnalyzeLimits,
        cancel: &Cancel,
    ) -> Result<Self, StageFailure<PlanRefusal>> {
        match &owner {
            PlanPackage::Source(package) => validate_verification_plan(*package, document),
            PlanPackage::Package(package) => {
                validate_verification_plan(package.model.package().package(), document)
            }
        }
        .map_err(|error| StageFailure::Refused(PlanRefusal::Reader(error)))?;
        let order = execution_order(document)?;
        let budget = match &owner {
            PlanPackage::Source(_) => (
                std::sync::Arc::new(std::sync::Mutex::new(limits.read.native_join_budget())),
                crate::analyze::reference_output::identity_limits(limits),
            ),
            PlanPackage::Package(package) => package
                .model
                .input()
                .reference_budget()
                .map(|(budget, limits)| (budget.clone(), limits))
                .ok_or_else(|| malformed("", "the original native-join ledger is required"))?,
        };
        let model = match &owner {
            PlanPackage::Source(package) => ModelCheckInput::source(package),
            PlanPackage::Package(package) => package.model.input(),
        }.with_reference_budget(budget.0.clone(), budget.1);
        let mut nodes = Vec::with_capacity(document.nodes.len());
        for (index, node) in document.nodes.iter().enumerate() {
            if cancel.cause().is_some() {
                return Err(plan_fault("plan-admission-cancelled"));
            }
            let pointer = format!("/nodes/{index}");
            let expected = fsl_package::verification_plan::VerificationPlanMethod::named(
                &node.method.name,
                node.bound.is_some(),
            )
            .ok_or_else(|| {
                malformed(
                    &format!("{pointer}/method/name"),
                    "unknown verification method",
                )
            })?;
            for (field, equal) in [
                ("kind", node.method.kind == expected.kind),
                ("extent", node.method.extent == expected.extent),
                (
                    "evidence_kind",
                    node.method.evidence_kind == expected.evidence_kind,
                ),
            ] {
                if !equal {
                    return Err(malformed(
                        &format!("{pointer}/method/{field}"),
                        "inconsistent method metadata",
                    ));
                }
            }
            if let Some(bound) = &node.bound {
                if !bound
                    .parse::<u64>()
                    .is_ok_and(|value| value > 0 && value.to_string() == *bound)
                {
                    return Err(malformed(
                        &format!("{pointer}/bound"),
                        "a supplied bound is a positive canonical integer",
                    ));
                }
            }
            let resolved = match &owner {
                PlanPackage::Source(package) => {
                    let occurrence = super::claim(package, node).ok_or_else(|| {
                        malformed(
                            &format!("{pointer}/claim/occurrence/ordinal"),
                            "the exact selected claim occurrence is absent",
                        )
                    })?;
                    let clause = std::iter::once(*package).chain(package.dependencies().values().map(std::sync::Arc::as_ref))
                        .flat_map(|declaring| declaring.checker_record().semantic_graph().nodes())
                        .find(|declaration| {
                            declaration.function_body().as_ref() == Some(occurrence.node())
                        })
                        .map_or_else(
                            || occurrence.node().clone(),
                            |declaration| declaration.key(),
                        );
                    if clause == *occurrence.node() && !super::selected_frame(package, node)
                        && crate::claim_family::claim_family(package, fsl_route::request::ItemKind::Formula, &occurrence).is_none() {
                        return Err(malformed(&format!("{pointer}/claim/occurrence/ordinal"), "the selected occurrence is not an eligible claim"));
                    }
                    ResolvedNode {
                        claim: occurrence,
                        clause,
                        state_subject: super::consumes_initial(package, node),
                    }
                }
                PlanPackage::Package(package) => {
                    let bare = package.model.package();
                    let (declaring, candidate, found) = std::iter::once(bare).chain(bare.dependency_views())
                        .find_map(|declaring| declaring.package().resolved_graph().nodes.iter().find_map(|candidate| {
                            let key = declaring.node_key(&candidate.node_id)?;
                            if !node
                                .claim
                                .node
                                .matches_structural(&fsl_package_base::wire_id::structural_id(&key))
                            {
                                return None;
                            }
                            candidate
                                .occurrences
                                .iter()
                                .find(|occurrence| **occurrence == node.claim.occurrence)?;
                            Some((declaring, candidate, OccurrenceKey::new(
                                key,
                                filament_exact::Origin::new(
                                    filament_exact::Role::new(node.claim.occurrence.role.as_wire()),
                                    node.claim.occurrence.ordinal,
                                ),
                            )))
                        }))
                        .ok_or_else(|| {
                            malformed(
                                &format!("{pointer}/claim/occurrence/ordinal"),
                                "the exact selected claim occurrence is absent",
                            )
                        })?;
                    let state_subject = package.model.state_clause_at(found.node()).is_some()
                        || declaring
                            .package()
                            .temporal_clause_names()
                            .unwrap_or_default()
                            .iter()
                            .any(|row| {
                                declaring.node_key(&row.declaration).as_ref() == Some(found.node())
                            }) || (node.method.name == "model_based_test" && declaring.package().node_kind(&candidate.node_id) == Some(
                                filament_contract_model::CheckedNodeKind::State(filament_contract_model::StateForm::Frame)));
                    let clause = declaring.declared_names().into_iter().find_map(|(name, _)| {
                        let function = declaring.value_function(&name)?;
                        let body = declaring.value_function_clause(&function)?;
                        (body.node == *found.node() && body.occurrences.contains(&found))
                            .then(|| declaring.node_key(&function.node)).flatten()
                    }).unwrap_or_else(|| found.node().clone());
                    let eligible = state_subject || clause != *found.node()
                        || declaring.package().requirement_items().iter().any(|item| item.claim == candidate.node_id && item.occurrence == node.claim.occurrence);
                    if !eligible {
                        return Err(malformed(&format!("{pointer}/claim/occurrence/ordinal"), "the selected occurrence is not an eligible claim"));
                    }
                    ResolvedNode {
                        clause,
                        claim: found,
                        state_subject: state_subject && matches!(node.method.name.as_str(), "model_check" | "model_based_test" | "simulate" | "contract_check"),
                    }
                }
            };
            let model_domain = model.types.object_types().any(|declaration| {
                let key = declaration.key();
                key.original().package() == node.domain.package
                    && key.original().node() == node.domain.node
            });
            let value_domain = match &owner {
                PlanPackage::Source(package) => std::iter::once(*package).chain(package.dependencies().values().map(std::sync::Arc::as_ref))
                    .filter(|declaring| declaring.checked().package_name() == node.domain.package)
                    .flat_map(|declaring| declaring.checker_record().semantic_graph().nodes())
                    .any(|candidate| matches!(candidate.node_tag(), fsl_semantics::check::NodeTag::ScalarType | fsl_semantics::check::NodeTag::CompositeType)
                        && candidate.declaration().is_some_and(|names| names.iter().map(|name| name.as_str()).collect::<Vec<_>>().join("::") == node.domain.node)),
                PlanPackage::Package(package) => std::iter::once(package.model.package()).chain(package.model.package().dependency_views())
                    .filter(|declaring| declaring.package().name() == node.domain.package)
                    .flat_map(|declaring| &declaring.package().resolved_graph().nodes)
                    .any(|candidate| matches!(candidate.node_tag.as_ref(), "scalar_type" | "composite_type")
                        && candidate.declaration.as_ref().is_some_and(|declaration| declaration.qualified_name.iter().map(AsRef::as_ref).collect::<Vec<&str>>().join("::") == node.domain.node)),
            };
            if !model_domain && !value_domain {
                return Err(malformed(
                    &format!("{pointer}/domain/node"),
                    "the selected domain declaration is absent",
                ));
            }
            nodes.push(resolved);
        }
        Ok(Self {
            owner,
            document,
            nodes,
            order,
            budget,
            model,
        })
    }

    /// Borrow this plan's admitted model facts and its original native ledger.
    pub fn model_input(&self) -> ModelCheckInput<'_> {
        self.model.clone()
    }

    pub(super) fn tester(&self) -> ModelBasedTestInput<'_> {
        match &self.owner {
            PlanPackage::Source(_) => ModelBasedTestInput::Source(self.model_input()),
            PlanPackage::Package(package) => ModelBasedTestInput::Package(package.model),
        }
    }

    pub(super) fn selected(
        &self,
        node: &VerificationPlanNode,
    ) -> (&OccurrenceKey, &filament_exact::NodeKey, bool) {
        let index = self
            .document
            .nodes
            .iter()
            .position(|candidate| std::ptr::eq(candidate, node))
            .expect("a resolved step belongs to its admitted document");
        let selected = &self.nodes[index];
        (&selected.claim, &selected.clause, selected.state_subject)
    }
}

fn malformed(pointer: &str, reason: &str) -> StageFailure<PlanRefusal> {
    StageFailure::Refused(PlanRefusal::InvalidMember {
        pointer: pointer.to_owned(),
        reason: reason.to_owned(),
    })
}

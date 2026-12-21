// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole-plan admission over source or admitted package facts.

use super::*;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ModelBasedTestInput, ModelCheckInput, PackageModelInput, ReferenceBudget,
};
use ix_trace_rs::implements;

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
    value_bits: bool,
    package_selection: Option<(usize, usize)>,
    callable: Option<usize>,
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
    #[ix_trace_rs::string_edge]
    #[implements("FR-753-AC-8", "FR-753-AC-10", "FR-753-AC-11")]
    #[implements("FR-1039-AC-22")]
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
        let root = limits.route_root(cancel);
        let exec = root.exec();
        let order = execution_order(document)?;
        let budget = match &owner {
            PlanPackage::Source(_) => (
                std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
                    exec.bounds(), exec.builder(),
                )),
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
        }
        .with_reference_budget(budget.0.clone(), budget.1);
        let mut nodes = Vec::with_capacity(document.nodes.len());
        let mut unavailable_domain = None;
        for (index, node) in document.nodes.iter().enumerate() {
            if matches!(&owner, PlanPackage::Source(_)) {
                if let Some(cause) = cancel.cause() {
                    return Err(StageFailure::Cancelled(cause));
                }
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
                    let occurrence = source_claim(package, node, &pointer, &exec)?;
                    let clause = std::iter::once(*package)
                        .chain(package.dependencies().values().map(std::sync::Arc::as_ref))
                        .flat_map(|declaring| declaring.checker_record().semantic_graph().nodes())
                        .find(|declaration| {
                            declaration.function_body().as_ref() == Some(occurrence.node())
                        })
                        .map_or_else(
                            || occurrence.node().clone(),
                            |declaration| declaration.key(),
                        );
                    let callable = std::iter::once(*package)
                        .chain(package.dependencies().values().map(std::sync::Arc::as_ref))
                        .any(|declaring| {
                            declaring
                                .checked()
                                .functions()
                                .callable_by_identity(occurrence.node())
                                .is_some()
                        });
                    if clause == *occurrence.node()
                        && !callable
                        && !super::selected_frame(package, node)
                        && crate::claim_family::claim_family(
                            package,
                            fsl_route::request::ItemKind::Formula,
                            &occurrence,
                        )
                        .is_none()
                    {
                        return Err(malformed(
                            &format!("{pointer}/claim/occurrence/ordinal"),
                            "the selected occurrence is not an eligible claim",
                        ));
                    }
                    ResolvedNode {
                        claim: occurrence,
                        clause,
                        state_subject: super::consumes_initial(
                            package,
                            node,
                            exec.bounds(),
                            exec.builder(),
                        )
                        .map_err(|stop| StageFailure::Refused(PlanRefusal::Stopped(stop)))?,
                        value_bits: false,
                        package_selection: None,
                        callable: None,
                    }
                }
                PlanPackage::Package(package) => {
                    let (declaring, candidate, found, location) =
                        package_claim(package, node, &pointer, &exec)?;
                    let state_subject = package.model.state_clause_at(found.node()).is_some()
                        || declaring
                            .package()
                            .temporal_clause_names()
                            .unwrap_or_default()
                            .iter()
                            .any(|row| row.declaration == candidate.node_id)
                        || (node.method.name == "model_based_test"
                            && declaring.package().node_kind(&candidate.node_id)
                                == Some(filament_contract_model::CheckedNodeKind::State(
                                    filament_contract_model::StateForm::Frame,
                                )));
                    let read_parameters =
                        node.method.name == "model_based_test" && node.bound.is_some();
                    let (clause, value_bits, callable_index) =
                        package_callable(package, declaring, &found, read_parameters, &exec)?;
                    let callable = matches!(
                        declaring.package().node_kind(&candidate.node_id),
                        Some(filament_contract_model::CheckedNodeKind::Function(
                            filament_contract_model::FunctionForm::PureFunction
                                | filament_contract_model::FunctionForm::Predicate
                        ))
                    );
                    let eligible = state_subject
                        || callable
                        || clause != *found.node()
                        || declaring.package().requirement_items().iter().any(|item| {
                            item.claim == candidate.node_id
                                && item.occurrence == node.claim.occurrence
                        });
                    if !eligible {
                        return Err(malformed(
                            &format!("{pointer}/claim/occurrence/ordinal"),
                            "the selected occurrence is not an eligible claim",
                        ));
                    }
                    ResolvedNode {
                        clause,
                        claim: found,
                        state_subject: state_subject
                            && matches!(
                                node.method.name.as_str(),
                                "model_check" | "model_based_test" | "simulate" | "contract_check"
                            ),
                        value_bits,
                        package_selection: Some(location),
                        callable: callable_index,
                    }
                }
            };
            let domain_package_known =
                model.types.object_types().any(|declaration| {
                    declaration.key().original().package() == node.domain.package
                }) || match &owner {
                    PlanPackage::Source(package) => std::iter::once(*package)
                        .chain(package.dependencies().values().map(std::sync::Arc::as_ref))
                        .any(|declaring| declaring.checked().package_name() == node.domain.package),
                    PlanPackage::Package(package) => std::iter::once(package.model.package())
                        .chain(package.model.package().dependency_views())
                        .any(|declaring| declaring.package().name() == node.domain.package),
                };
            if !domain_package_known {
                return Err(malformed(
                    &format!("{pointer}/domain/package"),
                    "the selected domain package is absent",
                ));
            }
            let model_domain = model.types.object_types().any(|declaration| {
                let key = declaration.key();
                key.original().package() == node.domain.package
                    && key.original().node() == node.domain.node
            });
            let value_domain = match &owner {
                PlanPackage::Source(package) => {
                    std::iter::once(*package)
                        .chain(package.dependencies().values().map(std::sync::Arc::as_ref))
                        .any(|declaring| {
                            declaring
                                .checker_record()
                                .verification_plans()
                                .iter()
                                .enumerate()
                                .any(|(plan_index, form)| {
                                    form.steps.iter().enumerate().any(|(step_index, _)| {
                                        declaring
                                            .checker_record()
                                            .verification_plan_domain_key(plan_index, step_index)
                                            .is_some_and(|key| {
                                                key.package == node.domain.package
                                                    && key.node == node.domain.node
                                            })
                                    })
                                })
                        })
                        || std::iter::once(*package)
                            .chain(package.dependencies().values().map(std::sync::Arc::as_ref))
                            .filter(|declaring| {
                                declaring.checked().package_name() == node.domain.package
                            })
                            .flat_map(|declaring| {
                                declaring.checker_record().semantic_graph().nodes()
                            })
                            .any(|candidate| {
                                matches!(
                                    candidate.node_tag(),
                                    fsl_semantics::check::NodeTag::ScalarType
                                        | fsl_semantics::check::NodeTag::CompositeType
                                        | fsl_semantics::check::NodeTag::BoundedDomain
                                ) && candidate.declaration().is_some_and(|names| {
                                    names
                                        .iter()
                                        .map(|name| name.as_str())
                                        .collect::<Vec<_>>()
                                        .join("::")
                                        == node.domain.node
                                })
                            })
                }
                PlanPackage::Package(package) => std::iter::once(package.model.package())
                    .chain(package.model.package().dependency_views())
                    .filter(|declaring| declaring.package().name() == node.domain.package)
                    .flat_map(|declaring| &declaring.package().resolved_graph().nodes)
                    .any(|candidate| {
                        matches!(
                            candidate.node_tag.as_ref(),
                            "scalar_type" | "composite_type" | "bounded_domain"
                        ) && candidate.declaration.as_ref().is_some_and(|declaration| {
                            declaration
                                .qualified_name
                                .iter()
                                .map(AsRef::as_ref)
                                .collect::<Vec<&str>>()
                                .join("::")
                                == node.domain.node
                        })
                    }),
            };
            if !model_domain && !value_domain {
                let local_absence = match &owner {
                    PlanPackage::Source(_) => false,
                    PlanPackage::Package(package) => {
                        fsl_foundation::QualifiedName::parse(
                            &node.domain.node,
                            exec.bounds(),
                            exec.builder(),
                        )
                        .is_ok()
                            && std::iter::once(package.model.package())
                                .chain(package.model.package().dependency_views())
                                .any(|declaring| declaring.package().name() == node.domain.package)
                    }
                };
                if !local_absence {
                    return Err(malformed(
                        &format!("{pointer}/domain/node"),
                        "the selected domain declaration is absent",
                    ));
                }
                unavailable_domain.get_or_insert_with(|| {
                    PlanRefusal::UnavailableDomainDeclaration {
                        pointer: format!("{pointer}/domain/node"),
                        package: node.domain.package.clone(),
                        name: node.domain.node.clone(),
                    }
                });
            }
            nodes.push(resolved);
        }
        if let Some(refusal) = unavailable_domain {
            return Err(StageFailure::Refused(refusal));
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
    #[implements("FR-753-AC-10")]
    pub fn model_input(&self) -> ModelCheckInput<'_> {
        self.model.clone()
    }

    #[implements("FR-752-AC-25", "FR-753-AC-10")]
    pub(super) fn tester(&self) -> ModelBasedTestInput<'_> {
        match &self.owner {
            PlanPackage::Source(_) => ModelBasedTestInput::Source(Box::new(self.model_input())),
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

    pub(super) fn consumes_bits(&self, node: &VerificationPlanNode) -> bool {
        let index = self
            .document
            .nodes
            .iter()
            .position(|candidate| std::ptr::eq(candidate, node))
            .expect("a consumer belongs to its admitted plan");
        self.nodes[index].value_bits
    }

    pub(super) fn package_selection(
        &self,
        node: &VerificationPlanNode,
    ) -> Option<(
        &fsl_package::BarePackage<'_>,
        &filament_contract_model::CheckedNodeId,
        Option<&filament_contract_model::CheckedSemanticNodeV2>,
    )> {
        let PlanPackage::Package(package) = &self.owner else {
            return None;
        };
        let index = self
            .document
            .nodes
            .iter()
            .position(|candidate| std::ptr::eq(candidate, node))?;
        let (owner, declaration) = self.nodes[index].package_selection?;
        let declaring = std::iter::once(package.model.package())
            .chain(package.model.package().dependency_views())
            .nth(owner)?;
        let graph = &declaring.package().resolved_graph().nodes;
        let callable = self.nodes[index]
            .callable
            .and_then(|index| graph.get(index));
        Some((declaring, &graph.get(declaration)?.node_id, callable))
    }
}

#[implements("FR-753-AC-11")]
fn package_preflight_failure(
    package: &str,
    failure: fsl_eval::simulation::model::PendingPackageForm,
) -> StageFailure<PlanRefusal> {
    StageFailure::Refused(PlanRefusal::PackageInput {
        package: package.to_owned(),
        failure: Box::new(failure),
    })
}

#[implements("FR-753-AC-8", "FR-752-AC-23", "FR-752-AC-26")]
fn package_claim<'p>(
    package: &PackagePlanInput<'p>,
    node: &VerificationPlanNode,
    pointer: &str,
    exec: &EvalContext<'_>,
) -> Result<
    (
        &'p fsl_package::BarePackage<'p>,
        &'p filament_contract_model::CheckedSemanticNodeV2,
        OccurrenceKey,
        (usize, usize),
    ),
    StageFailure<PlanRefusal>,
> {
    let root = package.model.package();
    let mut package_found = false;
    for (owner, declaring) in std::iter::once(root)
        .chain(root.dependency_views())
        .enumerate()
    {
        package_found |= declaring.package().name() == node.claim.node.package;
        for (index, candidate) in declaring
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .enumerate()
        {
            if candidate.node_id.package.as_ref() != node.claim.node.package.as_str() {
                continue;
            }
            package_found = true;
            let key = package
                .model
                .prepare_node_key(declaring, &candidate.node_id, exec.bounds(), exec.builder())
                .map_err(|failure| {
                    package_preflight_failure(declaring.package().name(), failure)
                })?;
            if node
                .claim
                .node
                .matches_structural(&fsl_package_base::wire_id::structural_id(&key))
            {
                if !candidate
                    .occurrences
                    .iter()
                    .any(|occurrence| occurrence.role == node.claim.occurrence.role)
                {
                    return Err(malformed(
                        &format!("{pointer}/claim/occurrence/role"),
                        "the selected claim role is absent",
                    ));
                }
                if !candidate.occurrences.contains(&node.claim.occurrence) {
                    return Err(malformed(
                        &format!("{pointer}/claim/occurrence/ordinal"),
                        "the selected claim ordinal is absent",
                    ));
                }
                let role = filament_exact::Role::construct(
                    node.claim.occurrence.role.as_wire().to_owned(),
                    exec.bounds(),
                    exec.builder(),
                )
                .map_err(|stop| StageFailure::Refused(PlanRefusal::Stopped(stop)))?;
                let origin = filament_exact::Origin::construct(
                    role,
                    node.claim.occurrence.ordinal,
                    exec.bounds(),
                    exec.builder(),
                )
                .map_err(|stop| StageFailure::Refused(PlanRefusal::Stopped(stop)))?;
                return Ok((
                    declaring,
                    candidate,
                    OccurrenceKey::new(key, origin),
                    (owner, index),
                ));
            }
        }
    }
    let member = if package_found {
        "node"
    } else {
        "node/package"
    };
    Err(malformed(
        &format!("{pointer}/claim/{member}"),
        "the selected claim node is absent",
    ))
}

#[implements("FR-753-AC-8")]
fn source_claim(
    package: &CheckedPackage,
    node: &VerificationPlanNode,
    pointer: &str,
    exec: &EvalContext<'_>,
) -> Result<OccurrenceKey, StageFailure<PlanRefusal>> {
    let mut package_found = false;
    let mut node_found = false;
    let mut role_found = false;
    for declaring in
        std::iter::once(package).chain(package.dependencies().values().map(std::sync::Arc::as_ref))
    {
        package_found |= declaring.checked().package_name() == node.claim.node.package;
        let occurrences = declaring
            .checker_record()
            .occurrences(exec.bounds(), exec.builder())
            .map_err(|stop| StageFailure::Refused(PlanRefusal::Stopped(stop)))?;
        for (key, origin, _) in occurrences {
            let identity = fsl_package_base::wire_id::structural_id(&key);
            package_found |= identity.package.as_ref() == node.claim.node.package.as_str();
            if !node.claim.node.matches_structural(&identity) {
                continue;
            }
            node_found = true;
            if origin.role().as_str() != node.claim.occurrence.role.as_wire() {
                continue;
            }
            role_found = true;
            if origin.ordinal() == node.claim.occurrence.ordinal {
                return Ok(OccurrenceKey::new(key, origin));
            }
        }
    }
    let member = if !package_found {
        "node/package"
    } else if !node_found {
        "node"
    } else if !role_found {
        "occurrence/role"
    } else {
        "occurrence/ordinal"
    };
    Err(malformed(
        &format!("{pointer}/claim/{member}"),
        "the selected claim component is absent",
    ))
}

#[implements("FR-753-AC-8", "FR-752-AC-26")]
fn package_callable(
    package: &PackagePlanInput<'_>,
    declaring: &fsl_package::BarePackage<'_>,
    selected: &OccurrenceKey,
    read_parameters: bool,
    exec: &EvalContext<'_>,
) -> Result<(filament_exact::NodeKey, bool, Option<usize>), StageFailure<PlanRefusal>> {
    use filament_contract_model::{CheckedNodeKind, CheckedTerm, FunctionForm};
    let (bounds, storage) = (exec.bounds(), exec.builder());
    for (index, candidate) in declaring
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .enumerate()
    {
        let key = package
            .model
            .prepare_node_key(declaring, &candidate.node_id, bounds, storage)
            .map_err(|failure| package_preflight_failure(declaring.package().name(), failure))?;
        if !matches!(
            declaring.package().node_kind(&candidate.node_id),
            Some(CheckedNodeKind::Function(
                FunctionForm::PureFunction | FunctionForm::Predicate
            ))
        ) {
            continue;
        }
        let CheckedTerm::Aggregate { members, .. } = &candidate.body else {
            continue;
        };
        let mut body = None;
        for member in members {
            // Every original binding inspection borrows the same funded key owner.
            package
                .model
                .prepare_node_key(declaring, &candidate.node_id, bounds, storage)
                .map_err(|failure| {
                    package_preflight_failure(declaring.package().name(), failure)
                })?;
            if let CheckedTerm::Binding { name, value, .. } = member {
                if name.kind() == filament_contract_model::CheckedBindingNameKind::Body {
                    body = Some(value.as_ref());
                    break;
                }
            }
        }
        let Some(CheckedTerm::Reference { target }) = body else {
            continue;
        };
        let body = package
            .model
            .prepare_node_key(declaring, target, bounds, storage)
            .map_err(|failure| package_preflight_failure(declaring.package().name(), failure))?;
        if key != *selected.node() && body != *selected.node() {
            continue;
        }
        let Some(occurrence) = candidate.occurrences.iter().find(|occurrence| {
            occurrence.role == filament_contract_model::CheckedOccurrenceRole::Declaration
        }) else {
            continue;
        };
        let role =
            filament_exact::Role::construct(occurrence.role.as_wire().to_owned(), bounds, storage)
                .map_err(|stop| StageFailure::Refused(PlanRefusal::Stopped(stop)))?;
        let origin = filament_exact::Origin::construct(role, occurrence.ordinal, bounds, storage)
            .map_err(|stop| StageFailure::Refused(PlanRefusal::Stopped(stop)))?;
        let declaration = OccurrenceKey::new(key.clone(), origin);
        if !read_parameters {
            return Ok((key, false, Some(index)));
        }
        let function = fsl_package::ValueFunction {
            node: candidate.node_id.clone(),
            name: String::new(),
            declaration: occurrence.clone(),
        };
        let world = package
            .model
            .value_world_for(declaring, bounds, storage)
            .map_err(|failure| package_preflight_failure(declaring.package().name(), failure))?;
        let parameters = package
            .model
            .value_parameters_for(declaring, &function, &declaration, bounds, storage)
            .map_err(|failure| package_preflight_failure(declaring.package().name(), failure))?;
        let bits = match parameters {
            Some(parameters) => super::types_consume_value_bits(
                parameters
                    .iter()
                    .map(|parameter| &parameter.value_type)
                    .collect(),
                world.types(),
                exec,
            )?,
            None => false,
        };
        return Ok((key, bits, Some(index)));
    }
    Ok((selected.node().clone(), false, None))
}

fn malformed(pointer: &str, reason: &str) -> StageFailure<PlanRefusal> {
    StageFailure::Refused(PlanRefusal::InvalidMember {
        pointer: pointer.to_owned(),
        reason: reason.to_owned(),
    })
}

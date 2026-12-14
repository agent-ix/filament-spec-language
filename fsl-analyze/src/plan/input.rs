// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole-plan admission over source or admitted package facts.

use super::*;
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
                    let clause = package
                        .checker_record()
                        .semantic_graph()
                        .nodes()
                        .find(|declaration| {
                            declaration.function_body().as_ref() == Some(occurrence.node())
                        })
                        .map_or_else(
                            || occurrence.node().clone(),
                            |declaration| declaration.key(),
                        );
                    ResolvedNode {
                        claim: occurrence,
                        clause,
                        state_subject: super::consumes_initial(package, node),
                    }
                }
                PlanPackage::Package(package) => {
                    let bare = package.model.package();
                    let found = bare
                        .package()
                        .resolved_graph()
                        .nodes
                        .iter()
                        .find_map(|candidate| {
                            let key = bare.node_key(&candidate.node_id)?;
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
                            Some(OccurrenceKey::new(
                                key,
                                filament_exact::Origin::new(
                                    filament_exact::Role::new(node.claim.occurrence.role.as_wire()),
                                    node.claim.occurrence.ordinal,
                                ),
                            ))
                        })
                        .ok_or_else(|| {
                            malformed(
                                &format!("{pointer}/claim/occurrence/ordinal"),
                                "the exact selected claim occurrence is absent",
                            )
                        })?;
                    let state_subject = package.model.state_clause_at(found.node()).is_some()
                        || bare
                            .package()
                            .temporal_clause_names()
                            .unwrap_or_default()
                            .iter()
                            .any(|row| {
                                bare.node_key(&row.declaration).as_ref() == Some(found.node())
                            });
                    ResolvedNode {
                        clause: found.node().clone(),
                        claim: found,
                        state_subject,
                    }
                }
            };
            let input = match &owner {
                PlanPackage::Source(package) => ModelCheckInput::source(package),
                PlanPackage::Package(package) => package.model.input(),
            };
            if !input.types.object_types().any(|declaration| {
                let key = declaration.key();
                key.original().package() == node.domain.package
                    && key.original().node() == node.domain.node
            }) {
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
        })
    }

    /// Borrow this plan's admitted model facts and its original native ledger.
    pub fn model_input(&self) -> ModelCheckInput<'_> {
        let input = match &self.owner {
            PlanPackage::Source(package) => ModelCheckInput::source(package),
            PlanPackage::Package(package) => package.model.input(),
        };
        input.with_reference_budget(self.budget.0.clone(), self.budget.1)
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

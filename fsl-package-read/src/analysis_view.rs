// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: the one sealed read view the analysis engines read a checked
//! package through.
//!
//! [`AnalysisView`] is the table of FR-531 "What the entry derives from the
//! bytes" as a trait. It is implemented for [`AdmittedPackageRead`] (the strict
//! reader's admitted read-back of an in-process package's own emission) and
//! for [`BarePackage`] (a package admitted from bytes), and for no other
//! type: in particular not for [`crate::CheckedPackage`], so nothing read from
//! bytes becomes a checked package (FR-087 R-10). Both implementations read
//! the admitted [`CheckedPackageV2`], never a source-side value, so they
//! return equal values for a package and the bytes it was written to.
//!
//! Each engine family ports onto this trait by adding the accessor for the
//! fact row it reads; an accessor is a provided method over [`package`]
//! so an added fact needs no change to either implementation.
//!
//! [`package`]: AnalysisView::package

use std::collections::{BTreeSet, VecDeque};

use filament_checked::model::domain_package::DomainPackageRef;
use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedPackageV2, ClaimNameRow, FunctionForm, ProtocolForm,
    StateForm, TemporalClauseName,
};
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget};
use fsl_semantics::library::LibraryName;

use crate::checked_views::{self, TemporalSubjectView, ViewRefusal};
use crate::{AdmittedPackageRead, BarePackage};
use ix_trace_rs::implements;

/// The packages a view's package depends on, each once, nearest first, in
/// lock-selection order. The root package is not listed.
pub type DependencyClosure<'p> = Vec<&'p CheckedPackageV2>;

mod sealed {
    /// Private to `fsl_package`: no other type implements the view.
    pub trait Sealed {}
}

/// What an analysis engine reads of a checked package (FR-940).
///
/// The trait is sealed: `AdmittedPackageRead` and `BarePackage` are its only
/// implementors.
///
/// ```compile_fail,E0277
/// use fsl_package_read::analysis_view::AnalysisView;
/// struct Local;
/// impl AnalysisView for Local {
///     fn package(&self) -> &filament_contract_model::CheckedPackageV2 {
///         unreachable!()
///     }
///     fn identity(&self) -> &fsl_semantics::library::LibraryName {
///         unreachable!()
///     }
/// }
/// ```
///
/// A checked package is not a view.
///
/// ```compile_fail,E0277
/// use fsl_package_base::CheckedPackage;
/// use fsl_package_read::analysis_view::AnalysisView;
/// fn takes(_: &dyn AnalysisView) {}
/// fn pass(package: &CheckedPackage) {
///     takes(package);
/// }
/// ```
pub trait AnalysisView: sealed::Sealed {
    /// The admitted package every other accessor reads.
    fn package(&self) -> &CheckedPackageV2;

    /// The package's admitted abstraction rows, keyed by their typed model identities.
    #[implements("FR-940-AC-53")]
    fn abstraction_bindings(
        &self,
    ) -> Result<crate::PackageAbstractionBindings, crate::AbstractionBindingRefusal> {
        crate::PackageAbstractionBindings::read(self.package())
    }

    /// Borrow the original admitted model-refinement rows of this selected node.
    ///
    /// # Errors
    /// Refuses a wrong declaration form or fairness-bearing refinement by name.
    fn refinement<'p>(
        &'p self,
        node: &CheckedNodeId,
    ) -> Result<crate::RefinementView<'p>, crate::RefinementViewRefusal> {
        crate::refinement_view::refinement_view(self.package(), node)
    }

    /// Read an admitted refinement's complete form, including concrete and
    /// abstract fairness rows, for consumers that derive the exact property
    /// form and fairness constraints from those rows.
    #[implements("FR-940-AC-54")]
    fn refinement_with_fairness<'p>(
        &'p self,
        node: &CheckedNodeId,
    ) -> Result<crate::RefinementView<'p>, crate::RefinementViewRefusal> {
        crate::refinement_view::refinement_view_with_fairness(self.package(), node)
    }

    /// Read the admitted refinement facts required by operation-contract
    /// simulation. Fairness rows are intentionally outside this obligation's
    /// input; other unsupported refinement forms remain refused.
    #[implements("FR-940-AC-54")]
    fn operation_contract_refinement_view<'p>(
        &'p self,
        node: &CheckedNodeId,
    ) -> Result<crate::RefinementView<'p>, crate::RefinementViewRefusal> {
        crate::refinement_view::operation_contract_refinement_view(self.package(), node)
    }

    /// The package's identity: its admitted `name()`, which the strict
    /// reader keeps nonempty (FR-940 `identity`).
    fn identity(&self) -> &LibraryName;

    /// Read one admitted composition and its owner-bound member references.
    /// The node is a document-held declaration ID from this package.
    fn composition(
        &self,
        node: &CheckedNodeId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<crate::CompositionView<'_>, crate::CompositionViewRefusal> {
        crate::composition_view::composition_view(self.package(), node, bounds, storage)
    }

    /// Resolve an explicitly selected occurrence against this owning package.
    /// An ambiguous multi-region occurrence requires an exact region selector.
    fn occurrence_source(
        &self,
        application: &CheckedNodeId,
        occurrence: &filament_contract_model::CheckedOccurrence,
        selected: Option<&fsl_foundation::source::provenance::SourceRegion>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        crate::occurrence_source::OccurrenceSource,
        crate::occurrence_source::OccurrenceSourceRefusal,
    > {
        crate::occurrence_source::occurrence_source(
            self.package(),
            application,
            occurrence,
            selected,
            bounds,
            storage,
        )
    }

    /// Validate a complete captured function-body visit with the lending
    /// cursor under the caller's bounds and storage, returning its attribution.
    fn body_source(
        &self,
        coordinate: crate::occurrence_source::BodySourceCoordinate<'_>,
        selected: Option<&fsl_foundation::source::provenance::SourceRegion>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        crate::occurrence_source::OccurrenceSource,
        crate::occurrence_source::UseSourceRefusal,
    > {
        crate::occurrence_source::body_source(self.package(), coordinate, selected, bounds, storage)
    }

    /// Bounded independent path reconstruction is unavailable in the nominated
    /// provider cohort. Refuse before provider entry so no uncertain paid prefix
    /// can escape or be reused; exact admitted-row source lookup remains usable.
    #[implements("FR-531-AC-69")]
    fn use_location_cursor<'p>(
        &'p self,
        _root: &filament_contract_model::CheckedUseLocationRoot,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
    ) -> Result<
        filament_contract_model::CheckedUseLocations<'p>,
        crate::occurrence_source::UseSourceRefusal,
    > {
        Err(
            crate::occurrence_source::UseSourceRefusal::SetupAccountingUnavailable {
                followup: "QSL-3930",
            },
        )
    }

    /// Resolve one exact consuming root/visit under the invocation's bounds
    /// and storage. The admitted row selects its source region explicitly.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-67")]
    fn use_source(
        &self,
        coordinate: crate::occurrence_source::UseSourceCoordinate<'_>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        crate::occurrence_source::OccurrenceSource,
        crate::occurrence_source::UseSourceRefusal,
    > {
        crate::occurrence_source::use_source(self.package(), coordinate, bounds, storage)
    }

    /// The model identities the package selects, ascending (FR-533).
    fn model_selections(&self) -> Vec<DomainPackageRef> {
        self.package()
            .selected_model_packages()
            .map(|identity| DomainPackageRef {
                identity: identity.to_owned(),
            })
            .collect()
    }

    /// The dependency closure, read from the direct dependencies the package
    /// retains from its read evidence (FR-531).
    fn dependencies(&self) -> DependencyClosure<'_> {
        closure(self.package())
    }

    /// The package's FR-449 activation map: each protocol clause with the
    /// temporal clause its `requirements` name, in the package's row order.
    fn activation_relation(&self) -> Vec<(CheckedNodeId, CheckedNodeId)> {
        checked_views::activation_relation(self.package())
    }

    /// FR-940: the package-native execution structure of one protocol
    /// declaration, read from this view's admitted protocol nodes. This is
    /// independent of any source `CheckedProtocol` retained by an in-process
    /// compiler.
    ///
    /// # Errors
    ///
    /// `protocol_view::ViewRefusal` when the clause or one of its controls
    /// lacks a readable package form.
    fn protocol_execution(
        &self,
        protocol: &CheckedNodeId,
    ) -> Result<crate::protocol_view::ProtocolExecutionView<'_>, crate::protocol_view::ViewRefusal>
    {
        crate::protocol_view::protocol_execution_view(self.package(), protocol)
    }

    /// The package-native execution structure of the one protocol
    /// declaration whose qualified name is `name`, or `None` when the
    /// package has no unique declaration by that name.
    #[ix_trace_rs::string_edge]
    fn protocol_execution_named(
        &self,
        name: &str,
    ) -> Result<
        Option<crate::protocol_view::ProtocolExecutionView<'_>>,
        crate::protocol_view::ViewRefusal,
    > {
        let mut matches = self
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .filter(|node| {
                self.package().node_kind(&node.node_id)
                    == Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolClause))
            })
            .filter(|node| {
                node.declaration.as_ref().is_some_and(|declaration| {
                    let parts: Vec<&str> = declaration
                        .qualified_name
                        .iter()
                        .map(AsRef::as_ref)
                        .collect();
                    parts.join("::") == name || parts.last().copied() == Some(name)
                })
            });
        let Some(node) = matches.next() else {
            return Ok(None);
        };
        if matches.next().is_some() {
            return Ok(None);
        }
        self.protocol_execution(&node.node_id).map(Some)
    }
    /// The temporal subject of the clause node `clause` (FR-515): its
    /// identity, `over`, activation, captures, formula operations, operand
    /// edges and `holds` atoms.
    ///
    /// # Errors
    ///
    /// The caller's stop under `bounds` and `storage` outermost;
    /// [`ViewRefusal`] when the node is no readable temporal clause.
    fn temporal_subject(
        &self,
        clause: &CheckedNodeId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Result<TemporalSubjectView<'_>, ViewRefusal>, filament_exact::Stop> {
        checked_views::temporal_subject(self.package(), clause, bounds, storage)
    }

    /// The declared name of each temporal clause occurrence: the package's
    /// `temporal_clause_names` rows, in row order (FR-531 "clause name";
    /// FR-850 claim lookup). Empty when the package carries none.
    fn clause_names(&self) -> &[TemporalClauseName] {
        self.package().temporal_clause_names().unwrap_or_default()
    }

    /// Select the HP-1 model form from an already admitted claim occurrence.
    fn model_relation_form(
        &self,
        claim: &ClaimOccurrence,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<crate::PackageModelRelationForm, crate::ModelRelationFormRefusal> {
        crate::model_relation_form::model_relation_form(self.package(), claim, bounds, storage)
    }

    /// The admitted claim-name rows, in package order.
    fn claim_names(&self) -> &[ClaimNameRow] {
        self.package().claim_names().unwrap_or_default()
    }

    /// Typed requirement records in admitted package order (FR-940).
    fn requirement_items(&self) -> &[filament_contract_model::RequirementItemRow] {
        self.package().requirement_items()
    }

    /// Indices of the value-validity records owned by this function node.
    fn value_validity_records_of(&self, owner: &CheckedNodeId) -> &[usize] {
        self.package().value_validity_records_of(owner)
    }

    /// FR-940 "Claim names": the occurrence a request's claim `name` names,
    /// resolved against the rows of both name tables (FSpec FR-322 "One claim
    /// namespace"). A temporal clause is reached by its bare name; any other
    /// claim by its `qualified_name`, whole (`a::Name`) or by a bare name that
    /// is the last segment of one declaration's rows. Among the nodes that
    /// declaration's rows name, the answer is its own node (the one whose
    /// declaration set nests strictly inside every other's) at its claim row:
    /// the least `claim` occurrence, else the least row (FSpec FR-322 "Rows
    /// of one declaration"). `None` for a name no row carries or one that
    /// names no single declaration.
    fn claim_name(&self, name: &str) -> Option<ClaimOccurrence> {
        if let Some(row) = self
            .clause_names()
            .iter()
            .find(|row| row.name.as_ref() == name)
        {
            return Some(ClaimOccurrence {
                declaration: row.declaration.clone(),
                occurrence: filament_contract_model::CheckedOccurrence {
                    role: filament_contract_model::CheckedOccurrenceRole::Claim,
                    ordinal: row.occurrence,
                },
            });
        }
        own_claim_row(self.claim_names(), name)
    }

    /// Parameter declarations and their domain nodes in signature order.
    /// This reads admitted references directly, without an evaluator supply.
    ///
    /// # Errors
    ///
    /// The caller's bounds or storage owner stopped keying a node.
    #[implements("FSpec-FR-347-AC-2")]
    fn value_parameter_nodes(
        &self,
        function: &ValueFunction,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Vec<(NodeKey, NodeKey)>>, Stop> {
        let package = self.package();
        let graph = &package.resolved_graph().nodes;
        let mut node = None;
        for candidate in graph {
            bounds.poll()?;
            if candidate.node_id == function.node {
                node = Some(candidate);
                break;
            }
        }
        let Some(node) = node else {
            return Ok(None);
        };
        let Some((parameters, _)) = crate::reader_protocol_projection::function_parts(&node.body)
        else {
            return Ok(None);
        };
        let Some(wire) = keyed_graph(package, bounds, storage)? else {
            return Ok(None);
        };
        let mut nodes = Vec::with_capacity(parameters.len());
        for term in parameters {
            bounds.poll()?;
            let filament_contract_model::CheckedTerm::Reference { target } = term else {
                return Ok(None);
            };
            let mut parameter = None;
            for candidate in graph {
                bounds.poll()?;
                if candidate.node_id == *target {
                    parameter = Some(candidate);
                    break;
                }
            }
            let Some(parameter) = parameter else {
                return Ok(None);
            };
            let (Some(declaration), Some(domain)) = (
                keyed(&wire, target, bounds, storage)?,
                keyed(&wire, &parameter.semantic_type, bounds, storage)?,
            ) else {
                return Ok(None);
            };
            nodes.push((declaration, domain));
        }
        Ok(Some(nodes))
    }

    /// FR-940 "Claim names": the pure function or checked predicate
    /// a request name selects, with its `declaration` occurrence. The name is matched by the rule
    /// `claim_name` applies ([`qualified_name_matches`]): whole, or by a bare
    /// last segment. `None` for a name no pure function carries, one that
    /// names two, a FR-094 clause function (a source model's `pre` or `post`
    /// body, which carries a `clause` binding and is no request's function),
    /// or a function without exactly one `declaration` occurrence. A name a clause or claim table carries names no function
    /// node, so it returns `None` here; `claim_name` is asked first. This reads
    /// metadata; the ordinary call reader separately checks induction-role
    /// eligibility, while the funded workflow reader admits predicate targets.
    #[implements("FR-940-AC-71", "FSpec-FR-347-AC-1")]
    #[implements("FR-752-AC-23")]
    fn value_function(&self, name: &str) -> Option<ValueFunction> {
        use filament_contract_model::CheckedOccurrenceRole;
        let mut found = self.package().resolved_graph().nodes.iter().filter(|node| {
            // The name filter runs first: `node_kind` searches the graph by id.
            node.declaration.as_ref().is_some_and(|declared| {
                let qualified: Vec<&str> =
                    declared.qualified_name.iter().map(AsRef::as_ref).collect();
                qualified_name_matches(&qualified, name)
            }) && matches!(
                self.package().node_kind(&node.node_id),
                Some(CheckedNodeKind::Function(
                    FunctionForm::PureFunction | FunctionForm::Predicate
                ))
            ) && !is_clause_function(node)
        });
        let node = found.next()?;
        if found.next().is_some() {
            return None;
        }
        let declared = node.declaration.as_ref()?;
        let mut declarations = node
            .occurrences
            .iter()
            .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Declaration);
        let declaration = declarations.next()?.clone();
        if declarations.next().is_some() {
            return None;
        }
        Some(ValueFunction {
            node: node.node_id.clone(),
            name: declared.qualified_name.last()?.to_string(),
            declaration,
        })
    }

    /// The function's body node, semantic type and occurrences. When a package
    /// declares induction and several declarations share a Boolean expression,
    /// retain the clause roles anchored at this declaration in the source map.
    ///
    /// # Errors
    ///
    /// The caller's bounds or storage owner stopped keying a node or building
    /// an occurrence origin.
    #[implements("FR-940-AC-71", "FSpec-FR-347-AC-2")]
    fn value_function_clause(
        &self,
        function: &ValueFunction,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<crate::ReaderFunctionBody>, Stop> {
        use filament_contract_model::CheckedOccurrenceRole::{Claim, Declaration};
        let package = self.package();
        let graph = &package.resolved_graph().nodes;
        let mut node = None;
        for candidate in graph {
            bounds.poll()?;
            if candidate.node_id == function.node {
                node = Some(candidate);
                break;
            }
        }
        let Some(node) = node else {
            return Ok(None);
        };
        let Some((_, body)) = crate::reader_protocol_projection::function_parts(&node.body) else {
            return Ok(None);
        };
        let filament_contract_model::CheckedTerm::Reference { target } = body else {
            return Ok(None);
        };
        let mut body_node = None;
        for candidate in graph {
            bounds.poll()?;
            if candidate.node_id == *target {
                body_node = Some(candidate);
                break;
            }
        }
        let Some(body_node) = body_node else {
            return Ok(None);
        };
        let Some(wire) = keyed_graph(package, bounds, storage)? else {
            return Ok(None);
        };
        let Some(key) = keyed(&wire, target, bounds, storage)? else {
            return Ok(None);
        };
        let semantic_type = if body_node.semantic_type == body_node.node_id {
            None
        } else {
            let Some(semantic_type) = keyed(&wire, &body_node.semantic_type, bounds, storage)?
            else {
                return Ok(None);
            };
            Some(semantic_type)
        };
        let mut declaration_count = 0;
        for occurrence in &body_node.occurrences {
            bounds.poll()?;
            if occurrence.role == Declaration {
                declaration_count += 1;
                if declaration_count > 1 {
                    break;
                }
            }
        }
        let mut has_induction = false;
        if declaration_count > 1 {
            for candidate in graph {
                bounds.poll()?;
                if candidate.semantic_form.as_ref() == "induction" {
                    has_induction = true;
                    break;
                }
            }
        }
        let owned = if declaration_count > 1 && has_induction {
            let mut declaration = None;
            for row in package.source_map() {
                bounds.poll()?;
                if row.node_id == function.node
                    && row.role == Declaration
                    && row.ordinal == function.declaration.ordinal
                {
                    declaration = Some(row);
                    break;
                }
            }
            let Some(declaration) = declaration else {
                return Ok(None);
            };
            let mut roles = BTreeSet::new();
            for row in package.source_map() {
                bounds.poll()?;
                if row.node_id == *target
                    && matches!(row.role, Claim | Declaration)
                    && !row.regions.is_empty()
                    && row.regions == declaration.regions
                {
                    roles.insert((row.role.as_wire(), row.ordinal));
                }
            }
            Some(roles)
        } else {
            None
        };
        let mut occurrences = Vec::new();
        for occurrence in &body_node.occurrences {
            bounds.poll()?;
            if matches!(occurrence.role, Claim | Declaration)
                && owned.as_ref().is_some_and(|roles| {
                    !roles.contains(&(occurrence.role.as_wire(), occurrence.ordinal))
                })
            {
                continue;
            }
            let origin = crate::exact::origin(
                occurrence.role.as_wire(),
                occurrence.ordinal,
                bounds,
                storage,
            )?;
            occurrences.push(filament_semantic_value::provenance::OccurrenceKey::new(
                key.clone(),
                origin,
            ));
        }
        Ok(Some(crate::ReaderFunctionBody {
            node: key,
            semantic_type,
            occurrences,
        }))
    }

    /// The claim nodes whose name the package does not carry: each node
    /// with a `claim` occurrence that is neither named by a
    /// `temporal_clause_names` or `claim_names` row, nor a named
    /// declaration, nor a `pre` or `post` state clause (which no request
    /// names, FR-625). A package whose writer names every claim (FSpec FR-322
    /// "Claim names") has none (FR-850 claim lookup).
    #[ix_trace_rs::string_edge]
    fn unnamed_claims(&self) -> Vec<&CheckedNodeId> {
        use filament_contract_model::{CheckedNodePathSegment, CheckedOccurrenceRole};
        let named: Vec<&CheckedNodeId> = self
            .clause_names()
            .iter()
            .map(|row| &row.declaration)
            .chain(self.claim_names().iter().map(|row| &row.declaration))
            .collect();
        self.package()
            .resolved_graph()
            .nodes
            .iter()
            .filter(|node| {
                node.occurrences
                    .iter()
                    .any(|occurrence| occurrence.role == CheckedOccurrenceRole::Claim)
                    && node.declaration.is_none()
                    && !named.contains(&&node.node_id)
            })
            .filter(|node| {
                let contract = self.package().node_kind(&node.node_id)
                    == Some(CheckedNodeKind::State(StateForm::StateClause))
                    && !matches!(
                        node.node_id.path.get(2),
                        Some(CheckedNodePathSegment::Name(kind)) if kind.as_ref() == "invariant"
                    );
                !contract
            })
            .map(|node| &node.node_id)
            .collect()
    }

    /// Each named declaration's `declaration.qualified_name`, its segments
    /// joined by `::`, with its node, in the package's node order (FSpec
    /// FR-322; FR-850 claim lookup).
    fn declared_names(&self) -> Vec<(String, &CheckedNodeId)> {
        self.package()
            .resolved_graph()
            .nodes
            .iter()
            .filter_map(|node| {
                let declaration = node.declaration.as_ref()?;
                let name = declaration
                    .qualified_name
                    .iter()
                    .map(AsRef::as_ref)
                    .collect::<Vec<&str>>()
                    .join("::");
                Some((name, &node.node_id))
            })
            .collect()
    }
}

/// The checked induction roles are also needed when replay calls the base
/// and step predicates by name. No unrelated predicate enters that route.
#[implements("FSpec-FR-347-AC-1")]
pub(crate) fn selectable_function(package: &CheckedPackageV2, id: &CheckedNodeId) -> bool {
    match package.node_kind(id) {
        Some(CheckedNodeKind::Function(FunctionForm::PureFunction)) => true,
        Some(CheckedNodeKind::Function(FunctionForm::Predicate)) => package
            .resolved_graph()
            .nodes
            .iter()
            .filter(|node| node.semantic_form.as_ref() == "induction")
            .filter_map(|node| package.induction_body(&node.node_id))
            .any(|body| [body.property(), body.base(), body.step()].contains(&id)),
        _ => false,
    }
}

/// The pure function or checked induction predicate a request name selects (FR-940 "Claim names").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueFunction {
    /// The function node.
    pub node: CheckedNodeId,
    /// The function's declared name, its one segment.
    pub name: String,
    /// The function's `declaration` occurrence.
    pub declaration: filament_contract_model::CheckedOccurrence,
}

/// The (`declaration`, `occurrence`) a claim name resolves to (FR-940).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClaimOccurrence {
    /// The claim-bearing node.
    pub declaration: CheckedNodeId,
    /// One of its `declaration` or `claim` occurrences.
    pub occurrence: filament_contract_model::CheckedOccurrence,
}

/// A row's declaration key (FSpec FR-322 "Rows of one declaration"): its
/// `declaration_region` as (`source`, `start`, `end`).
fn declaration_key(row: &ClaimNameRow) -> (&str, &str, u64, u64) {
    let region = &row.declaration_region;
    (
        region.source.authority.as_ref(),
        region.source.identity.as_ref(),
        region.start,
        region.end,
    )
}

/// Whether `node` is a FR-094 clause function: a pure function synthesized
/// from a model clause, whose body carries the trailing `clause` binding.
/// Its declaration, when it has one, is the model's path and no function a
/// request names.
fn is_clause_function(node: &filament_contract_model::CheckedSemanticNodeV2) -> bool {
    let filament_contract_model::CheckedTerm::Aggregate { members, .. } = &node.body else {
        return false;
    };
    members.iter().any(|member| {
        matches!(
            member,
            filament_contract_model::CheckedTerm::Binding { name, .. }
                if matches!(name.kind(), filament_contract_model::CheckedBindingNameKind::Clause)
        )
    })
}

/// The one name-matching rule of FR-940 "Claim names", shared by every
/// resolver of a request name: a bare `name` matches a declaration whose
/// last segment it is, a qualified one matches the whole `qualified_name`.
pub(crate) fn qualified_name_matches(qualified: &[&str], name: &str) -> bool {
    let path: Vec<&str> = name.split("::").collect();
    if path.len() == 1 {
        qualified.last() == path.last()
    } else {
        qualified == path.as_slice()
    }
}

/// The claim row of the one declaration whose `qualified_name` `name`
/// names (whole, or by its last segment), on that declaration's own node.
pub(crate) fn own_claim_row(rows: &[ClaimNameRow], name: &str) -> Option<ClaimOccurrence> {
    use filament_contract_model::CheckedOccurrenceRole;
    let matches = |row: &ClaimNameRow| {
        let qualified: Vec<&str> = row.qualified_name.iter().map(AsRef::as_ref).collect();
        qualified_name_matches(&qualified, name)
    };
    let named: Vec<&ClaimNameRow> = rows.iter().filter(|row| matches(row)).collect();
    let first = named.first()?;
    // One declaration: every matching row shares its declaration key.
    if named
        .iter()
        .any(|row| declaration_key(row) != declaration_key(first))
    {
        return None;
    }
    let mut nodes: Vec<&CheckedNodeId> = named.iter().map(|row| &row.declaration).collect();
    nodes.sort();
    nodes.dedup();
    let set = |node: &CheckedNodeId| -> BTreeSet<(&str, &str, u64, u64)> {
        rows.iter()
            .filter(|row| row.declaration == *node)
            .map(declaration_key)
            .collect()
    };
    let own = nodes.iter().copied().find(|node| {
        let own = set(node);
        nodes.iter().filter(|other| **other != *node).all(|other| {
            let other = set(other);
            own.is_subset(&other) && own != other
        })
    })?;
    let on_own: Vec<&&ClaimNameRow> = named.iter().filter(|row| row.declaration == *own).collect();
    let row = on_own
        .iter()
        .filter(|row| row.occurrence.role == CheckedOccurrenceRole::Claim)
        .min_by(|left, right| left.occurrence.cmp(&right.occurrence))
        .or_else(|| {
            on_own
                .iter()
                .min_by(|left, right| left.occurrence.cmp(&right.occurrence))
        })?;
    Some(ClaimOccurrence {
        declaration: row.declaration.clone(),
        occurrence: row.occurrence.clone(),
    })
}

/// Walk each retained package once, preserving nearest-first lock order.
pub(crate) fn closure(package: &CheckedPackageV2) -> DependencyClosure<'_> {
    let mut closure: DependencyClosure<'_> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut queue: VecDeque<&CheckedPackageV2> = package.direct_dependencies().collect();
    while let Some(next) = queue.pop_front() {
        if !seen.insert(std::ptr::from_ref(next)) {
            continue;
        }
        closure.push(next);
        queue.extend(next.direct_dependencies());
    }
    closure
}

impl sealed::Sealed for AdmittedPackageRead<'_> {}
impl sealed::Sealed for BarePackage<'_> {}

impl AnalysisView for AdmittedPackageRead<'_> {
    fn package(&self) -> &CheckedPackageV2 {
        self.admitted()
    }

    fn identity(&self) -> &LibraryName {
        self.admitted_identity()
    }
}

impl AnalysisView for BarePackage<'_> {
    fn package(&self) -> &CheckedPackageV2 {
        BarePackage::package(self)
    }

    fn identity(&self) -> &LibraryName {
        self.admitted_identity()
    }
}

/// The package's wire graph, `None` when its identities do not decode; a
/// stop of the caller's bounds propagates.
fn keyed_graph(
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<crate::wire_id::WireGraph>, Stop> {
    match crate::read::wire_graph(package, bounds, storage) {
        Ok(graph) => Ok(Some(graph)),
        Err(crate::wire_id::WireIdError::Stopped(stop)) => Err(stop),
        Err(_) => Ok(None),
    }
}

/// The structural key of `id`, `None` when it decodes to none; a stop of
/// the caller's bounds propagates.
fn keyed(
    graph: &crate::wire_id::WireGraph,
    id: &CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<NodeKey>, Stop> {
    match graph.key(id, bounds, storage) {
        Ok(key) => Ok(Some(key)),
        Err(crate::wire_id::WireIdError::Stopped(stop)) => Err(stop),
        Err(_) => Ok(None),
    }
}

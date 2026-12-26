// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed model-refinement rows from an admitted package.

use filament_contract_model::{
    CheckedNodeId, CheckedPackageV2, CheckedSourceRegion, CheckedTerm, RefinementHistory,
    RefinementKey, RefinementObject, RefinementPopulation, RefinementStep,
};
use ix_trace_rs::implements;

pub(crate) mod projection;
pub use projection::{PreparedRefinementStep, RefinementProjector};

/// The unsupported fact that prevents a package refinement from executing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RefinementViewCode {
    /// The selected node is not an admitted refinement declaration.
    WrongForm,
    /// A protocol subject or step needs a protocol refinement execution form.
    Protocol,
    /// A history row is outside the operation-contract simulation form.
    History,
    /// Fairness needs a package liveness execution form.
    Fairness,
    /// An external abstract owner needs its retained model-refinement form.
    ExternalOwner,
    /// A selected row has no unambiguous original source region.
    RowSource,
    /// A mapping expression or parameter is outside the supported row subset.
    Expression,
}

/// An explicit unsupported package refinement fact, retaining its stable class.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("package refinement cannot execute its {fact} form")]
pub struct RefinementViewRefusal {
    /// Stable refusal class.
    pub code: RefinementViewCode,
    /// The original unsupported fact, named independently of the diagnostic prose.
    pub fact: &'static str,
}

/// A mapping row's original unsupported context or projection refusal.
#[derive(Debug, thiserror::Error)]
pub enum RefinementRowRefusal {
    /// The admitted row needs an execution form outside the supported subset.
    #[error(transparent)]
    View(#[from] RefinementViewRefusal),
    /// Preserve the existing package projection's identity, equality or fault class.
    #[error("refinement row projection refused: {0:?}")]
    Projection(crate::BareSelectionFailure),
    /// The original package preparation stopped before the projection could finish.
    #[error(transparent)]
    Preparation(Box<crate::input_preparation::InputPreparationFailure>),
    /// The original native scalar projection event.
    #[error("refinement literal preparation refused: {0:?}")]
    Diagnostic(Box<fsl_foundation::budget::DiagnosticStop>),
}

impl From<crate::input_preparation::InputPreparationFailure> for RefinementRowRefusal {
    fn from(original: crate::input_preparation::InputPreparationFailure) -> Self {
        Self::Preparation(Box::new(original))
    }
}

impl RefinementViewRefusal {
    pub(crate) const fn new(code: RefinementViewCode, fact: &'static str) -> Self {
        Self { code, fact }
    }
}

/// A refinement's original admitted node and borrowed, closed mapping tables.
#[derive(Clone, Copy)]
pub struct RefinementView<'p> {
    package: &'p CheckedPackageV2,
    node: &'p CheckedNodeId,
    name: &'p str,
    populations: &'p [RefinementPopulation],
    objects: &'p [RefinementObject],
    steps: &'p [RefinementStep],
    histories: &'p [RefinementHistory],
    assume: &'p [filament_contract_model::RefinementAssume],
    ensure: &'p [filament_contract_model::RefinementEnsure],
    abstract_root: &'p RefinementKey,
    concrete_root: &'p CheckedNodeId,
    protocol: Option<&'p RefinementKey>,
    abstract_internal: &'p [Box<str>],
    class_catalog: Option<&'p filament_contract_model::RefinementClassCatalog>,
}

impl<'p> RefinementView<'p> {
    /// The exact admitted owning package.
    pub fn package(self) -> &'p CheckedPackageV2 {
        self.package
    }
    /// The selected document-held refinement node.
    pub fn node(self) -> &'p CheckedNodeId {
        self.node
    }
    /// The identifier recorded by the original producer.
    pub fn name(self) -> &'p str {
        self.name
    }
    /// The original population rows, without rebuilding source checking data.
    pub fn populations(self) -> &'p [RefinementPopulation] {
        self.populations
    }
    /// The original object and field expression rows.
    pub fn objects(self) -> &'p [RefinementObject] {
        self.objects
    }
    /// The original step rows and application expressions.
    pub fn steps(self) -> &'p [RefinementStep] {
        self.steps
    }
    /// The original history declarations and update expressions.
    #[implements("FR-142-AC-4", "FR-149-AC-11")]
    pub fn histories(self) -> &'p [RefinementHistory] {
        self.histories
    }
    /// The original concrete fairness assumptions.
    pub fn assume(self) -> &'p [filament_contract_model::RefinementAssume] {
        self.assume
    }
    /// The original abstract fairness guarantees.
    pub fn ensure(self) -> &'p [filament_contract_model::RefinementEnsure] {
        self.ensure
    }
    /// The exact admitted abstract subject selection, retaining its dependency owner.
    #[implements("FR-630-AC-13")]
    pub fn abstract_root(self) -> &'p RefinementKey {
        self.abstract_root
    }
    /// The original selected abstract protocol, including its dependency owner.
    #[implements("FR-630-AC-13")]
    pub fn protocol(self) -> Option<&'p RefinementKey> {
        self.protocol
    }
    /// The admitted alias-free internal class spellings.
    #[implements("FR-630-AC-13")]
    pub fn abstract_internal(self) -> &'p [Box<str>] {
        self.abstract_internal
    }
    /// The admitted correspondence of classes and their declaration nodes.
    #[implements("FR-630-AC-13")]
    pub fn class_catalog(self) -> Option<&'p filament_contract_model::RefinementClassCatalog> {
        self.class_catalog
    }
    /// The exact admitted concrete model root.
    pub fn concrete_root(self) -> &'p CheckedNodeId {
        self.concrete_root
    }
    /// The original declaration region, when it is unambiguous.
    pub fn declaration_region(self) -> Option<&'p CheckedSourceRegion> {
        let mut regions = self
            .package
            .source_map()
            .iter()
            .filter(|entry| {
                entry.node_id == *self.node
                    && entry.role == filament_contract_model::CheckedOccurrenceRole::Declaration
                    && entry.ordinal == 0
            })
            .flat_map(|entry| &entry.regions);
        let first = regions.next()?;
        regions.next().is_none().then_some(first)
    }
    /// The source region of the actual authored step at `ordinal`.
    pub fn step_region(self, ordinal: usize) -> Option<&'p CheckedSourceRegion> {
        let ordinal = u64::try_from(ordinal).ok()?;
        self.package
            .refinement_step_rows()?
            .iter()
            .find(|row| row.node_id == *self.node && row.ordinal == ordinal)
            .map(|row| &row.region)
    }
}

pub(crate) fn refinement_view<'p>(
    package: &'p CheckedPackageV2,
    node: &CheckedNodeId,
) -> Result<RefinementView<'p>, RefinementViewRefusal> {
    refinement_view_inner(package, node, Form::Whole)
}

/// Read only the admitted facts used by the operation-contract simulation
/// adapter. Fairness is not part of that obligation's input; the general
/// [`refinement_view`] keeps refusing fairness-bearing forms for execution
/// consumers.
#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-55", "FR-940-AC-57")]
pub(crate) fn operation_contract_refinement_view<'p>(
    package: &'p CheckedPackageV2,
    node: &CheckedNodeId,
) -> Result<RefinementView<'p>, RefinementViewRefusal> {
    refinement_view_inner(package, node, Form::OperationContract)
}

/// Read the complete admitted refinement form, including its fairness rows.
/// The caller remains responsible for selecting the corresponding execution
/// form and fairness constraints.
#[implements("FR-940-AC-54")]
pub(crate) fn refinement_view_with_fairness<'p>(
    package: &'p CheckedPackageV2,
    node: &CheckedNodeId,
) -> Result<RefinementView<'p>, RefinementViewRefusal> {
    refinement_view_inner(package, node, Form::WithFairness)
}

#[derive(Clone, Copy)]
enum Form {
    Whole,
    WithFairness,
    OperationContract,
}

#[implements("FR-940-AC-54")]
#[implements("FR-630-AC-13")]
fn refinement_view_inner<'p>(
    package: &'p CheckedPackageV2,
    node: &CheckedNodeId,
    form: Form,
) -> Result<RefinementView<'p>, RefinementViewRefusal> {
    use RefinementViewCode as Code;
    let node = &package
        .resolved_graph()
        .nodes
        .iter()
        .find(|candidate| candidate.node_id == *node)
        .ok_or_else(|| RefinementViewRefusal::new(Code::WrongForm, "declaration"))?
        .node_id;
    let CheckedTerm::Refinement {
        name,
        abstract_key,
        populations,
        objects,
        steps,
        assume,
        ensure,
        histories,
        protocol,
        abstract_internal,
        class_catalog,
        ..
    } = package
        .term(node)
        .ok_or_else(|| RefinementViewRefusal::new(Code::WrongForm, "declaration"))?
    else {
        return Err(RefinementViewRefusal::new(Code::WrongForm, "declaration"));
    };
    if matches!(form, Form::OperationContract) && !histories.is_empty() {
        return Err(RefinementViewRefusal::new(Code::History, "history"));
    }
    if matches!(form, Form::Whole) && (!assume.is_empty() || !ensure.is_empty()) {
        return Err(RefinementViewRefusal::new(Code::Fairness, "fairness"));
    }
    let concrete_root = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|candidate| candidate.node_id == *node)
        .map(|candidate| &candidate.semantic_type)
        .ok_or_else(|| RefinementViewRefusal::new(Code::WrongForm, "concrete model root"))?;
    Ok(RefinementView {
        package,
        node,
        name,
        populations,
        objects,
        steps,
        histories,
        assume,
        ensure,
        abstract_root: abstract_key,
        concrete_root,
        protocol: protocol.as_deref(),
        abstract_internal: abstract_internal.as_deref().unwrap_or_default(),
        class_catalog: class_catalog.as_ref(),
    })
}

impl crate::BarePackage<'_> {
    /// Project the original row expression over its authentic `self` binder,
    /// borrowing the already constructed model world for representation checks.
    ///
    /// # Errors
    /// Refuses ambiguous row attribution, operation-parameter rows and unsupported
    /// projections. No world, checked source expression or binder is manufactured.
    pub fn project_refinement_row(
        &self,
        term: &CheckedTerm,
        region: &CheckedSourceRegion,
        world: &crate::BareWorld,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<crate::ReaderProtocolProjection, RefinementRowRefusal> {
        self.project_refinement_row_with_parameter(term, None, region, world, bounds, storage)
    }

    /// Project one argument expression of an admitted refinement step,
    /// allowing its checked source-operation parameter to bind.
    pub fn project_refinement_step_argument(
        &self,
        term: &CheckedTerm,
        receiver: &CheckedTerm,
        region: &CheckedSourceRegion,
        world: &crate::BareWorld,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<crate::ReaderProtocolProjection, RefinementRowRefusal> {
        self.project_refinement_row_with_parameter(
            term,
            Some(receiver),
            region,
            world,
            bounds,
            storage,
        )
    }

    /// A step argument (one with a `receiver`) may bind its checked
    /// source-operation parameter; a mapping row may not.
    #[ix_trace_rs::string_edge]
    fn project_refinement_row_with_parameter(
        &self,
        term: &CheckedTerm,
        receiver: Option<&CheckedTerm>,
        region: &CheckedSourceRegion,
        world: &crate::BareWorld,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<crate::ReaderProtocolProjection, RefinementRowRefusal> {
        use RefinementViewCode as Code;
        let allow_operation_parameter = receiver.is_some();
        let unsupported = |code, fact| RefinementViewRefusal::new(code, fact);
        let CheckedTerm::Reference { target } = term else {
            return Err(unsupported(Code::Expression, "inline mapping expression").into());
        };
        let package = self.package();
        let root = self
            .node_key(target, bounds, storage)
            .map_err(crate::BareSelectionFailure::stopped(
                "refinement-row-root-key",
            ))
            .map_err(RefinementRowRefusal::Projection)?
            .ok_or_else(|| unsupported(Code::Expression, "mapping expression identity"))?;
        let sources: Vec<_> = package
            .source_map()
            .iter()
            .filter(|entry| entry.node_id == *target)
            .flat_map(|entry| &entry.regions)
            .filter(|source| {
                source.source == region.source
                    && source.start >= region.start
                    && source.end <= region.end
            })
            .collect();
        let site = match sources.as_slice() {
            [] => return Err(unsupported(Code::RowSource, "mapping row source").into()),
            [site] => *site,
            [first, rest @ ..]
                if rest.iter().all(|site| {
                    site.source == first.source
                        && site.start == first.start
                        && site.end == first.end
                }) =>
            {
                *first
            }
            sites if allow_operation_parameter => *sites
                .iter()
                .min_by_key(|site| site.end.saturating_sub(site.start))
                .expect("a nonempty source region list"),
            _ => {
                return Err(unsupported(Code::RowSource, "ambiguous mapping row source").into());
            }
        };
        let owner = filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
            name: format!("refinement row {}..{}", site.start, site.end),
        };
        let mut binders = Vec::new();
        let mut seen_binders = std::collections::BTreeSet::new();
        let mut unsupported_parameter = false;
        let lookup = |id: &CheckedNodeId| {
            package
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| node.node_id == *id)
        };
        let mut stopped = None;
        let mut walked = Ok(());
        if let Some(receiver) = receiver {
            walked = crate::introduced_binders::reach_term(
                &lookup,
                receiver,
                None,
                &mut |node| {
                    let name = crate::reader_protocol_projection::parameter_name(
                        &node.body, bounds, storage,
                    )
                    .unwrap_or_else(|stop| {
                        stopped.get_or_insert(stop);
                        None
                    });
                    if name == Some("self") && seen_binders.insert(node.node_id.clone()) {
                        binders.push(node.node_id.clone());
                    }
                },
                bounds,
                storage,
            );
        }
        if walked.is_ok() {
            walked = crate::introduced_binders::reach_term(
                &lookup,
                term,
                None,
                &mut |node| {
                    let name = crate::reader_protocol_projection::parameter_name(
                        &node.body, bounds, storage,
                    )
                    .unwrap_or_else(|stop| {
                        stopped.get_or_insert(stop);
                        None
                    });
                    let is_self = name == Some("self");
                    let is_allowed_parameter = allow_operation_parameter
                        && name.is_some_and(|name| !name.is_empty() && name != "self");
                    if !is_self && !is_allowed_parameter {
                        unsupported_parameter = true;
                        return;
                    }
                    if seen_binders.insert(node.node_id.clone()) {
                        binders.push(node.node_id.clone());
                    }
                },
                bounds,
                storage,
            );
        }
        if let Some(stop) = stopped.or(walked.err()) {
            return Err(RefinementRowRefusal::Projection(
                crate::BareSelectionFailure::stopped("refinement-row-parameter-name")(stop),
            ));
        }
        if unsupported_parameter || binders.len() > usize::from(receiver.is_some()) + 1 {
            return Err(unsupported(Code::Expression, "mapping operation parameters").into());
        }
        let mut binder_keys = Vec::new();
        for node in &binders {
            let key = self
                .node_key(node, bounds, storage)
                .map_err(crate::BareSelectionFailure::stopped(
                    "refinement-row-binder-key",
                ))
                .map_err(RefinementRowRefusal::Projection)?
                .ok_or_else(|| unsupported(Code::Expression, "mapping binder identity"))?;
            binder_keys.push(key);
        }
        let binders = binder_keys;
        let (_, identities) = self.witness().map_err(RefinementRowRefusal::Projection)?;
        let walker = crate::reader_protocol_projection::BareWalker::new(
            package,
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(crate::BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))
        .map_err(RefinementRowRefusal::Projection)?;
        let projection = walker
            .project_term(&root, &binders, owner)
            .map_err(crate::bare_term::walk_failure)
            .map_err(RefinementRowRefusal::Projection)?;
        if projection
            .has_unrepresented_types(world.types(), bounds, storage)
            .map_err(crate::BareSelectionFailure::stopped(
                "bare-type-representation",
            ))
            .map_err(RefinementRowRefusal::Projection)?
        {
            return Err(unsupported(Code::Expression, "mapping type representation").into());
        }
        Ok(projection)
    }
}

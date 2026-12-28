// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-485: in-process checked-closure acquisition and application through the replay facade.

use fsl_replay_spine::spine::lifecycle::CheckedUnitExt as _;
macro_rules! test_support_public {
    ($fallback:vis, $(#[$attr:meta])* fn $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub fn $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback fn $($item)*
    };
}

use ix_trace_rs::implements;

use filament_checked::node::NodeKind;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_checked::model::expression::ExpressionRecord;
use filament_checked::CheckedNode;
use filament_eval::{
    Admission, BodyFactory, CallFailure, Evaluation, Exec, Progress, Registry, Session,
    SessionLimits, Signature,
};
use filament_exact::{
    Bounds, Identifier, NodeKey, Origin as OccurrenceOrigin, Presence, Role, SemanticStop, Stop,
    StorageBudget, UnionMember, Value, ValueType, VariantId,
};
use filament_semantic_value::declaration::CompositeShape;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_eval::value::PackageClosure;
use fsl_package_base::{CheckedPackage, EmittedPackage};
use fsl_replay_base::limits::spine_limits::StageLimits;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::object_environment::ObjectEnvironment;

use fsl_replay_spine::admitted::{context_of, AdmittedContext, AdmittedRefusal};
use fsl_replay_spine::spine::{CheckedUnit, EmittedUnit};

/// The checked form of a nominal declaration available through the closure facade.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NominalDeclarationForm {
    /// A record with ordered named fields.
    Record,
    /// A tuple with ordered zero-based positions.
    Tuple,
    /// A union with ordered, sealed variants.
    Union,
}

/// One checked member of a nominal declaration, in source order.
#[derive(Debug, Eq, PartialEq)]
pub enum NominalDeclarationMember {
    /// A record field, its exact admitted type and its presence.
    RecordField {
        /// The field's checked identifier.
        identifier: Identifier,
        /// The field's exact admitted value type.
        value_type: ValueType,
        /// Whether the checked declaration makes the field required or
        /// optional. The value type does not determine it (FR-485-AC-18).
        presence: Presence,
    },
    /// A tuple position and its exact admitted type.
    TuplePosition {
        /// The zero-based position in the checked tuple.
        position: usize,
        /// The position's exact admitted value type.
        value_type: ValueType,
    },
    /// A union member with the sealed identity, variant and ordered payload types.
    UnionMember {
        /// The checked sealed member binding; clone it to preserve its identity.
        member: UnionMember,
        /// The exact variant identity carried by values of this member.
        variant: VariantId,
        /// The member's payload types in declared order.
        payload: Vec<ValueType>,
    },
}

/// An immutable view of one owner-authored checked nominal declaration.
#[derive(Debug, Eq, PartialEq)]
pub struct NominalDeclaration {
    package: LibraryName,
    node: NodeKey,
    key: NodeKey,
    qualified_name: Vec<Identifier>,
    form: NominalDeclarationForm,
    members: Vec<NominalDeclarationMember>,
}

impl NominalDeclaration {
    /// The package that checked and owns this declaration.
    pub fn package_name(&self) -> &LibraryName {
        &self.package
    }

    /// The exact checked `composite_type` node id.
    pub fn node(&self) -> &NodeKey {
        &self.node
    }

    /// The exact admitted kernel declaration key used by `ValueType::Composite`.
    pub fn key(&self) -> &NodeKey {
        &self.key
    }

    /// The checked qualified declaration name.
    pub fn qualified_name(&self) -> &[Identifier] {
        &self.qualified_name
    }

    /// The checked declaration form.
    pub fn form(&self) -> NominalDeclarationForm {
        self.form
    }

    /// Every checked member in its declared order.
    pub fn members(&self) -> &[NominalDeclarationMember] {
        &self.members
    }
}

/// Why a checked nominal declaration view could not be issued.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NominalDeclarationRefusal {
    /// The selection was issued by a different checked acquisition.
    #[error("selection belongs to another checked acquisition")]
    WrongAcquisition,
    /// The node is owned by exactly one other package in the closure.
    #[error("nominal declaration belongs to another package {0:?}")]
    Foreign(LibraryName),
    /// No declaration reachable from this selected callable was found.
    #[error("unknown nominal declaration")]
    Unknown,
    /// The selected package owns the node, but it is not a composite declaration.
    #[error("node is not a nominal composite declaration")]
    WrongKind,
    /// Checked node metadata and the owner's admitted declaration disagree.
    #[error("checked nominal declaration data is inconsistent")]
    Inconsistent,
    /// The caller's bounds stopped reading or copying the declaration.
    #[error("nominal declaration read stopped: {0:?}")]
    Stopped(Stop),
}

/// Why no imported-owner package bytes were returned (FR-485-AC-17).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ClosureOwnerRefusal {
    /// The selection was issued by a different checked acquisition.
    #[error("selection belongs to another checked acquisition")]
    WrongAcquisition,
    /// No library of this closure has that name.
    #[error("no imported owner of this closure has that name")]
    Unknown,
    /// The owner is the acquired unit itself; its bytes are the acquisition's
    /// `package()`.
    #[error("the owner is the acquired unit, not an imported library")]
    OwnUnit,
}

type Adapter = PackageClosure<Arc<CheckedPackage>, Arc<ExpressionRecord>>;

/// The emitted package for one checked closure acquisition, its admitted
/// tables, and its retained checked closure.
pub struct CheckedClosureCompilation {
    package: EmittedUnit,
    context: AdmittedContext,
    handle: CheckedClosureHandle,
    stage_limits: StageLimits,
}

impl CheckedClosureCompilation {
    /// The emitted package produced by this checked-closure acquisition.
    pub fn package(&self) -> &EmittedUnit {
        &self.package
    }

    /// The same admitted tables that `compile_admitted` returns.
    pub fn context(&self) -> &AdmittedContext {
        &self.context
    }

    /// The exact typed setting selection consumed by this source acquisition.
    #[implements("FSpec-FR-840-AC-6", "FR-255-AC-49")]
    pub fn stage_limits(&self) -> &StageLimits {
        &self.stage_limits
    }

    /// The exact v2 bytes the imported owner `owner` was admitted from, as
    /// retained by this one acquisition (no recompile, recheck or copy).
    pub fn owner_package_bytes(&self, owner: &LibraryName) -> Result<&[u8], ClosureOwnerRefusal> {
        self.handle.owner_package_bytes(owner)
    }

    /// The retained checked closure, valid independently of these public values.
    pub fn handle(&self) -> &CheckedClosureHandle {
        &self.handle
    }

    /// Separate the three independently owned results.
    pub fn into_parts(self) -> (EmittedUnit, AdmittedContext, CheckedClosureHandle) {
        (self.package, self.context, self.handle)
    }
}

/// The checked package and exact linked dependency closure of one acquisition.
#[derive(Clone)]
pub struct CheckedClosureHandle {
    package: Arc<CheckedPackage>,
    package_name: LibraryName,
    acquisition: Arc<()>,
    library_packages: Arc<BTreeMap<LibraryName, EmittedPackage>>,
}

impl CheckedClosureHandle {
    /// The exact v2 bytes the imported owner `owner` was admitted from.
    /// Refuses `Unknown` for a name no library of this closure has, and
    /// `OwnUnit` for the acquired unit. Identity is the exact library name; the
    /// bytes carry no authority by themselves.
    pub fn owner_package_bytes(&self, owner: &LibraryName) -> Result<&[u8], ClosureOwnerRefusal> {
        if *owner == self.package_name {
            return Err(ClosureOwnerRefusal::OwnUnit);
        }
        self.library_packages
            .get(owner)
            .map(EmittedPackage::bytes)
            .ok_or(ClosureOwnerRefusal::Unknown)
    }

    /// The v2 bytes of the imported owner of `selection`; `WrongAcquisition`
    /// when another acquisition issued it, before any lookup.
    pub fn selection_owner_package_bytes(
        &self,
        selection: &CallableSelection,
    ) -> Result<&[u8], ClosureOwnerRefusal> {
        if !Arc::ptr_eq(&self.acquisition, &selection.acquisition) {
            return Err(ClosureOwnerRefusal::WrongAcquisition);
        }
        self.owner_package_bytes(&selection.owner)
    }

    /// The compiled unit's package name.
    pub fn package_name(&self) -> &LibraryName {
        &self.package_name
    }

    /// Look up a check-minted callable in the selected owner of this closure.
    ///
    /// The selection's signature types are copied under the caller's
    /// `bounds` and `storage`; a stop there is [`CallableLookupRefusal::Stopped`].
    pub fn lookup_callable(
        &self,
        owner: &LibraryName,
        node: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<CallableSelection, CallableLookupRefusal> {
        let mut packages = vec![(self.package_name.clone(), self.package.as_ref())];
        let mut visited = BTreeSet::new();
        let mut selected = None;
        let mut other_owner = None;
        let mut ambiguous = false;
        while let Some((id, package)) = packages.pop() {
            if !visited.insert(id.clone()) {
                continue;
            }
            if id == *owner {
                selected = Some(package);
            } else if has_node(package, node) && other_owner.replace(id).is_some() {
                ambiguous = true;
            }
            packages.extend(
                package
                    .dependencies()
                    .iter()
                    .map(|(id, dependency)| (id.clone(), dependency.as_ref())),
            );
        }
        let Some(package) = selected else {
            return Err(CallableLookupRefusal::Unknown);
        };
        {
            if let Some(key) = package
                .checker_record()
                .semantic_graph()
                .nodes()
                .map(|node| node.key().clone())
                .find(|key| key == node)
            {
                if let Some(function) = package
                    .checked()
                    .functions()
                    .callable_by_identity(&key.clone())
                {
                    let parameters = function
                        .parameters()
                        .iter()
                        .map(|(_, ty)| ty.checked_copy(bounds, storage))
                        .collect::<Result<Vec<_>, Stop>>()
                        .map_err(CallableLookupRefusal::Stopped)?;
                    let result = function
                        .result()
                        .checked_copy(bounds, storage)
                        .map_err(CallableLookupRefusal::Stopped)?;
                    return Ok(CallableSelection {
                        owner: owner.clone(),
                        key,
                        signature: Signature::new(parameters, result),
                        acquisition: Arc::clone(&self.acquisition),
                    });
                }
                return Err(CallableLookupRefusal::WrongKind);
            }
        }
        match (other_owner, ambiguous) {
            (Some(owner), false) => Err(CallableLookupRefusal::Foreign(owner)),
            _ => Err(CallableLookupRefusal::Unknown),
        }
    }

    /// Read one checked nominal declaration reachable from `selection`'s
    /// signature, from the exact package that owns that callable. The view
    /// retains the check-minted node, declaration and union-member identities;
    /// it exposes no checked graph and carries no application authority.
    ///
    /// Member types and identifiers are copied under the caller's `bounds`
    /// and `storage`; a stop there is [`NominalDeclarationRefusal::Stopped`].
    pub fn nominal_declaration(
        &self,
        selection: &CallableSelection,
        declaration: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<NominalDeclaration, NominalDeclarationRefusal> {
        let stopped = NominalDeclarationRefusal::Stopped;
        if !Arc::ptr_eq(&self.acquisition, &selection.acquisition) {
            return Err(NominalDeclarationRefusal::WrongAcquisition);
        }
        let packages = self.closure_packages();
        let Some(owner) = packages
            .iter()
            .find(|(id, _)| *id == selection.owner)
            .map(|(_, package)| *package)
        else {
            return Err(NominalDeclarationRefusal::Unknown);
        };
        let Some(node) = owner
            .checker_record()
            .semantic_graph()
            .nodes()
            .find(|node| node.key() == *declaration)
        else {
            let foreign: Vec<_> = packages
                .iter()
                .filter(|(id, package)| *id != selection.owner && has_node(package, declaration))
                .map(|(id, _)| id.clone())
                .collect();
            return match foreign.as_slice() {
                [package] => Err(NominalDeclarationRefusal::Foreign(package.clone())),
                _ => Err(NominalDeclarationRefusal::Unknown),
            };
        };
        let graph = owner.checker_record();
        let Some(checked) = graph.checked().checked_type_node(&node.key()) else {
            return if node.node_tag() == fsl_semantics::check::NodeTag::CompositeType {
                Err(NominalDeclarationRefusal::Inconsistent)
            } else {
                Err(NominalDeclarationRefusal::WrongKind)
            };
        };
        let filament_checked::model::type_node::CheckedTypeNode::Composite {
            node: checked_node,
            declaration: key,
            form,
            ..
        } = checked
        else {
            return Err(NominalDeclarationRefusal::WrongKind);
        };
        if checked_node.clone() != node.key().clone()
            || node.node_tag() != fsl_semantics::check::NodeTag::CompositeType
        {
            return Err(NominalDeclarationRefusal::Inconsistent);
        }
        let Some(qualified_name) = node.declaration() else {
            return Err(NominalDeclarationRefusal::Inconsistent);
        };
        let Some(composite) = graph
            .scope()
            .types()
            .composite(key, bounds, storage)
            .map_err(stopped)?
        else {
            return Err(NominalDeclarationRefusal::Inconsistent);
        };
        let declaration_form = nominal_declaration_form(*form, composite.shape())?;
        let reachable = reachable_composites(graph, &selection.signature, bounds, storage)?;
        if !reachable.contains(key) {
            return Err(NominalDeclarationRefusal::Unknown);
        }
        let members = match composite.shape() {
            CompositeShape::Record(fields) => fields
                .iter()
                .map(|field| {
                    let identifier =
                        Identifier::construct(field.name().to_owned(), bounds, storage).map_err(
                            |stop| match stop {
                                Stop::Semantic(SemanticStop::InvalidIdentifier) => {
                                    NominalDeclarationRefusal::Inconsistent
                                }
                                stop => NominalDeclarationRefusal::Stopped(stop),
                            },
                        )?;
                    Ok(NominalDeclarationMember::RecordField {
                        identifier,
                        value_type: field
                            .value_type()
                            .checked_copy(bounds, storage)
                            .map_err(stopped)?,
                        presence: field.presence(),
                    })
                })
                .collect::<Result<Vec<_>, NominalDeclarationRefusal>>()?,
            CompositeShape::Tuple(positions) => positions
                .iter()
                .enumerate()
                .map(|(position, value_type)| {
                    Ok(NominalDeclarationMember::TuplePosition {
                        position,
                        value_type: value_type.checked_copy(bounds, storage).map_err(stopped)?,
                    })
                })
                .collect::<Result<Vec<_>, NominalDeclarationRefusal>>()?,
            CompositeShape::Union(members) => members
                .iter()
                .map(|member| {
                    let binding = member
                        .member()
                        .ok_or(NominalDeclarationRefusal::Inconsistent)?;
                    if binding.declaration() != checked_node
                        || binding.identifier() != member.identifier()
                    {
                        return Err(NominalDeclarationRefusal::Inconsistent);
                    }
                    Ok(NominalDeclarationMember::UnionMember {
                        member: binding.clone(),
                        variant: binding.variant().clone(),
                        payload: member
                            .positions()
                            .iter()
                            .map(|position| position.checked_copy(bounds, storage))
                            .collect::<Result<Vec<_>, Stop>>()
                            .map_err(stopped)?,
                    })
                })
                .collect::<Result<Vec<_>, NominalDeclarationRefusal>>()?,
        };
        Ok(NominalDeclaration {
            package: selection.owner.clone(),
            node: checked_node.clone(),
            key: key.clone(),
            qualified_name: qualified_name.to_vec(),
            form: declaration_form,
            members,
        })
    }

    /// Issue the checked source location of one nested `call` expression inside
    /// the selected caller's checked body, minted from this acquisition's
    /// retained closure. The result is a pure function of the acquisition, the
    /// caller, and the occurrence: it is unchanged by registration, Begin or
    /// sealing, and a refusal makes no registry change and no charge.
    pub fn nested_call_site(
        &self,
        caller: &CallableSelection,
        call: NestedCallOccurrence,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<NestedCallSite, NestedCallSiteRefusal> {
        if !Arc::ptr_eq(&self.acquisition, &caller.acquisition) {
            return Err(NestedCallSiteRefusal::WrongAcquisition);
        }
        let packages = self.closure_packages();
        // A selection of this acquisition names an owner and body of this
        // closure; were either absent, no occurrence could be reached from it.
        let Some(owner) = packages
            .iter()
            .find(|(id, _)| *id == caller.owner)
            .map(|(_, package)| *package)
        else {
            return Err(NestedCallSiteRefusal::Unreachable);
        };
        let graph = owner.checker_record();
        let Some(node) = graph
            .semantic_graph()
            .nodes()
            .find(|node| node.key() == call.call_node)
        else {
            let owners: Vec<_> = packages
                .iter()
                .filter(|(id, package)| *id != caller.owner && has_node(package, &call.call_node))
                .map(|(id, _)| id.clone())
                .collect();
            return Err(foreign_or_unknown(&owners));
        };
        if !is_call_form(node.semantic_form()) {
            return Err(NestedCallSiteRefusal::WrongKind);
        }
        let origin = Role::construct(String::from("expression"), bounds, storage)
            .and_then(|role| OccurrenceOrigin::construct(role, call.ordinal, bounds, storage))
            .map_err(NestedCallSiteRefusal::Stopped)?;
        let Some(site) = graph.checked().occurrences().resolve(&node.key(), &origin) else {
            return Err(NestedCallSiteRefusal::UnknownOccurrence);
        };
        let Some(caller_function) = graph
            .checked()
            .functions()
            .function_by_identity(&caller.key.clone())
        else {
            return Err(NestedCallSiteRefusal::Unreachable);
        };
        if !body_holds_call_at(caller_function.body(), site) {
            return Err(NestedCallSiteRefusal::Unreachable);
        }
        Ok(NestedCallSite {
            owner: caller.owner.clone(),
            location: site.clone(),
        })
    }

    /// Every distinct checked package of the closure with its exact id.
    fn closure_packages(&self) -> Vec<(LibraryName, &CheckedPackage)> {
        let mut pending = vec![(self.package_name.clone(), self.package.as_ref())];
        let mut visited = BTreeSet::new();
        let mut packages = Vec::new();
        while let Some((id, package)) = pending.pop() {
            if !visited.insert(id.clone()) {
                continue;
            }
            packages.push((id, package));
            pending.extend(
                package
                    .dependencies()
                    .iter()
                    .map(|(id, dependency)| (id.clone(), dependency.as_ref())),
            );
        }
        packages
    }

    /// Create a fresh registry over the designated FSL adapter and leaf scheduler.
    #[implements("FR-284-AC-4")]
    pub fn registry(&self) -> ApplicationRegistry {
        ApplicationRegistry {
            acquisition: Arc::clone(&self.acquisition),
            inner: Registry::new(PackageClosure::new(Arc::clone(&self.package))),
        }
    }
}

/// Internal operations on [`CheckedClosureHandle`] used by higher replay layers.
impl CheckedClosureHandle {
    pub(crate) fn checked_package(&self) -> &CheckedPackage {
        &self.package
    }
}

fn has_node(package: &CheckedPackage, node: &NodeKey) -> bool {
    package
        .checker_record()
        .semantic_graph()
        .nodes()
        .any(|candidate| candidate.key() == *node)
}

test_support_public!(pub(crate),
/// Collect the composite declaration keys reachable through one admitted
/// signature and its nested record, tuple and union members. Any broken link
/// in the checked owner's own descriptor makes the result inconsistent.
#[implements("FR-485-AC-13", "FR-485-AC-14")]
fn reachable_composites(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    signature: &Signature,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<BTreeSet<NodeKey>, NominalDeclarationRefusal> {
    let mut pending = signature
        .parameters()
        .iter()
        .chain(std::iter::once(signature.result()))
        .collect::<Vec<&ValueType>>();
    let mut reachable = BTreeSet::new();
    while let Some(value_type) = pending.pop() {
        match value_type {
            ValueType::Option(payload) => pending.push(payload),
            ValueType::Collection(collection) => pending.push(collection.element()),
            // A map is type-only (it admits no value) but its value type can
            // still name a composite declaration, so the walk follows it.
            ValueType::Map(map) => pending.push(map.values()),
            ValueType::Composite(key) => {
                if !reachable.insert(key.clone()) {
                    continue;
                }
                let checked = graph
                    .checked().checked_type_nodes()
                    .find(|type_node| {
                        matches!(type_node, filament_checked::model::type_node::CheckedTypeNode::Composite { declaration, .. } if declaration == key)
                    })
                    .ok_or(NominalDeclarationRefusal::Inconsistent)?;
                let filament_checked::model::type_node::CheckedTypeNode::Composite {
                    node,
                    declaration,
                    form,
                    ..
                } = checked
                else {
                    return Err(NominalDeclarationRefusal::Inconsistent);
                };
                if declaration != key
                    || graph.semantic_graph().node(node.clone()).is_none_or(|node| {
                        node.node_tag() != fsl_semantics::check::NodeTag::CompositeType
                    })
                {
                    return Err(NominalDeclarationRefusal::Inconsistent);
                }
                let composite = graph
                    .scope()
                    .types()
                    .composite(key, bounds, storage)
                    .map_err(NominalDeclarationRefusal::Stopped)?
                    .ok_or(NominalDeclarationRefusal::Inconsistent)?;
                if nominal_declaration_form(*form, composite.shape()).is_err() {
                    return Err(NominalDeclarationRefusal::Inconsistent);
                }
                match composite.shape() {
                    CompositeShape::Record(fields) => {
                        pending.extend(fields.iter().map(|field| field.value_type()));
                    }
                    CompositeShape::Tuple(positions) => pending.extend(positions.iter()),
                    CompositeShape::Union(members) => {
                        for member in members {
                            if member.member().is_none_or(|binding| {
                                binding.declaration() != node
                                    || binding.identifier() != member.identifier()
                            }) {
                                return Err(NominalDeclarationRefusal::Inconsistent);
                            }
                            pending.extend(member.positions().iter());
                        }
                    }
                }
            }
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            // A bounded quantity is a quantity leaf and names no composite.
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Text(_)
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Enum(_)
            | ValueType::Reference(_)
            | ValueType::ClockReference
            | ValueType::Population(_) => {}
        }
    }
    Ok(reachable)
}
);

test_support_public!(pub(crate),
/// Resolve the nominal form shared by the declaration and its checked composite shape.
fn nominal_declaration_form(
    form: filament_checked::model::type_node::CompositeForm,
    shape: &CompositeShape,
) -> Result<NominalDeclarationForm, NominalDeclarationRefusal> {
    let shape_form = match shape {
        CompositeShape::Record(_) => filament_checked::model::type_node::CompositeForm::Record,
        CompositeShape::Tuple(_) => filament_checked::model::type_node::CompositeForm::Tuple,
        CompositeShape::Union(_) => filament_checked::model::type_node::CompositeForm::Union,
    };
    if shape_form != form {
        return Err(NominalDeclarationRefusal::Inconsistent);
    }
    Ok(match form {
        filament_checked::model::type_node::CompositeForm::Record => NominalDeclarationForm::Record,
        filament_checked::model::type_node::CompositeForm::Tuple => NominalDeclarationForm::Tuple,
        filament_checked::model::type_node::CompositeForm::Union => NominalDeclarationForm::Union,
    })
}
);

test_support_public!(pub(crate),
/// The refusal for a node the caller's package lacks: its one actual owner, and
/// never an arbitrary one of several.
fn foreign_or_unknown(owners: &[LibraryName]) -> NestedCallSiteRefusal {
    match owners {
        [owner] => NestedCallSiteRefusal::ForeignCall(owner.clone()),
        _ => NestedCallSiteRefusal::UnknownCall,
    }
}
);

/// Whether the checked body holds a `call` or imported `call` node whose
/// checked location is exactly `site`, walking without recursion.
fn body_holds_call_at(root: CheckedNode<'_>, site: &Location) -> bool {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        let is_call = matches!(
            node.kind(),
            NodeKind::Call { .. } | NodeKind::ImportedCall { .. }
        );
        if is_call && node.location() == site {
            return true;
        }
        pending.extend(node.children());
    }
    false
}

test_support_public!(pub(crate),
/// Whether a checked node's FR-322 semantic form is the function application.
#[ix_trace_rs::string_edge]
fn is_call_form(form: &str) -> bool {
    form == "call"
}
);

/// A checker-issued callable bound to one acquisition, with no public constructor.
pub struct CallableSelection {
    owner: LibraryName,
    key: NodeKey,
    signature: Signature,
    acquisition: Arc<()>,
}

impl CallableSelection {
    /// The package that owns this callable.
    pub fn owner_package_name(&self) -> &LibraryName {
        &self.owner
    }
    /// The check-minted key, for generated-body diagnostics only.
    pub fn key(&self) -> &NodeKey {
        &self.key
    }
    /// The exact admitted signature.
    pub fn signature(&self) -> &Signature {
        &self.signature
    }
}

/// Why a callable lookup did not issue a selection.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum CallableLookupRefusal {
    /// The owner or node is absent, or several other packages own the node.
    #[error("unknown callable")]
    Unknown,
    /// Exactly one other package in the closure owns the node.
    #[error("callable belongs to package {0:?}")]
    Foreign(LibraryName),
    /// The selected package owns the node but it is not callable by name.
    #[error("node is not callable by name")]
    WrongKind,
    /// The caller's bounds stopped copying the admitted signature.
    #[error("callable lookup stopped: {0:?}")]
    Stopped(Stop),
}

/// The identity a CG consumer holds for one nested call: the checked `call`
/// node's wire id and the ordinal of its `expression` occurrence, the same
/// pair its checked-package source map records. It names nothing by itself;
/// [`CheckedClosureHandle::nested_call_site`] resolves it inside a selected caller.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NestedCallOccurrence {
    call_node: NodeKey,
    ordinal: u64,
}

impl NestedCallOccurrence {
    /// Name the `ordinal`th `expression` occurrence of the `call_node`.
    pub fn new(call_node: NodeKey, ordinal: u64) -> Self {
        Self { call_node, ordinal }
    }
}

/// The checked location of one nested call, issued by the retained closure and
/// constructible nowhere else.
#[derive(Clone, Debug)]
pub struct NestedCallSite {
    owner: LibraryName,
    location: Location,
}

impl NestedCallSite {
    /// The declaring package whose checked body holds the call.
    pub fn owner_package_name(&self) -> &LibraryName {
        &self.owner
    }
    /// The exact checked location of the call expression, for the leaf
    /// `ChildRequest::site`.
    pub fn location(&self) -> &Location {
        &self.location
    }
}

/// Why no call site was issued.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NestedCallSiteRefusal {
    /// The caller selection was issued by another acquisition.
    #[error("caller selection belongs to another acquisition")]
    WrongAcquisition,
    /// No package owns the node, or several other packages do.
    #[error("unknown call node")]
    UnknownCall,
    /// Exactly one other package in the closure owns the node.
    #[error("call node belongs to package {0:?}")]
    ForeignCall(LibraryName),
    /// The caller's package owns the node but it is not a function call.
    #[error("node is not a call")]
    WrongKind,
    /// The call node has no `expression` occurrence with this ordinal.
    #[error("call node has no such occurrence")]
    UnknownOccurrence,
    /// The occurrence is not a call within the selected caller's checked body
    /// (including a caller body the closure does not hold).
    #[error("call occurrence is not reachable from the caller body")]
    Unreachable,
    /// The caller's bounds stopped naming the occurrence.
    #[error("nested call site lookup stopped: {0:?}")]
    Stopped(Stop),
}

pub(crate) fn retain_compiled_closure(
    checked: &CheckedUnit,
    emitted: EmittedUnit,
    package_name: LibraryName,
    stage_limits: StageLimits,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<CheckedClosureCompilation, AdmittedRefusal> {
    let context = context_of(
        checked.package(),
        &package_name,
        emitted.package(),
        exec.bounds(),
        exec.storage().budget(),
    )?;
    Ok(CheckedClosureCompilation {
        package: emitted,
        context,
        stage_limits,
        handle: CheckedClosureHandle {
            package: Arc::clone(checked.retained_package()),
            package_name,
            acquisition: Arc::new(()),
            library_packages: Arc::clone(checked.shared_library_packages()),
        },
    })
}

/// The object closure as admitted by the existing FSL environment constructor.
pub struct ApplicationEnvironment(ObjectEnvironment);

impl ApplicationEnvironment {
    /// Use the supplied object closure without inventing population data.
    pub fn new(objects: ObjectClosure) -> Self {
        Self(ObjectEnvironment::new(objects))
    }
}

/// A leaf registration result or an acquisition-identity refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum SelectionRefusal {
    /// The selection was issued by another acquisition.
    #[error("selection belongs to another acquisition")]
    WrongAcquisition,
}

/// A leaf Begin failure or an acquisition-identity refusal.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum ApplicationBeginRefusal {
    /// The selection was issued by another acquisition.
    #[error("selection belongs to another acquisition")]
    WrongAcquisition,
    /// The leaf refused admission before starting a session.
    #[error(transparent)]
    Call(#[from] CallFailure),
}

/// A binding set over precisely one retained acquisition.
pub struct ApplicationRegistry {
    acquisition: Arc<()>,
    inner: Registry<Adapter>,
}

impl ApplicationRegistry {
    /// Bind a generated body after checking acquisition identity.
    #[implements("FR-284-AC-4")]
    pub fn register(
        &mut self,
        selection: &CallableSelection,
        signature: &Signature,
        factory: impl BodyFactory + 'static,
    ) -> Result<Admission, SelectionRefusal> {
        if !Arc::ptr_eq(&self.acquisition, &selection.acquisition) {
            return Err(SelectionRefusal::WrongAcquisition);
        }
        Ok(self
            .inner
            .register(selection.key.clone(), signature, factory))
    }

    /// Begin a call under the leaf's admission and permanent sealing rules.
    ///
    /// The caller's `limits` are forwarded unchanged; set `held` when an
    /// enclosing application already owns live frames.
    #[implements("FR-284-AC-4", "FR-485-AC-19")]
    pub fn begin_call<'a, 'e>(
        &mut self,
        selection: &CallableSelection,
        arguments: Vec<Value>,
        limits: SessionLimits,
        environment: &'a ApplicationEnvironment,
        exec: &'a mut Exec<'e>,
    ) -> Result<CheckedApplicationSession<'a, 'e>, ApplicationBeginRefusal> {
        if !Arc::ptr_eq(&self.acquisition, &selection.acquisition) {
            return Err(ApplicationBeginRefusal::WrongAcquisition);
        }
        self.inner
            .begin_call(
                selection.key.clone(),
                arguments,
                limits,
                &environment.0,
                exec,
            )
            .map(|inner| CheckedApplicationSession { inner })
            .map_err(ApplicationBeginRefusal::Call)
    }

    /// Begin an independent call under the default session limit.
    ///
    /// Use [`Self::begin_call`] when this call inherits a caller's bound or
    /// held live-occurrence count.
    #[implements("FR-284-AC-4")]
    pub fn begin_call_default<'a, 'e>(
        &mut self,
        selection: &CallableSelection,
        arguments: Vec<Value>,
        environment: &'a ApplicationEnvironment,
        exec: &'a mut Exec<'e>,
    ) -> Result<CheckedApplicationSession<'a, 'e>, ApplicationBeginRefusal> {
        self.begin_call(
            selection,
            arguments,
            SessionLimits::default(),
            environment,
            exec,
        )
    }

    /// Whether a successful Begin permanently sealed this binding set.
    pub fn is_sealed(&self) -> bool {
        self.inner.is_sealed()
    }
}

/// A live leaf application whose execution context belongs to its caller.
pub struct CheckedApplicationSession<'a, 'e> {
    inner: Session<'a, 'e, Adapter>,
}

impl<'a, 'e> CheckedApplicationSession<'a, 'e> {
    /// Take one leaf transition, consuming this session.
    #[implements("FR-284-AC-4")]
    pub fn step(self) -> CheckedApplicationProgress<'a, 'e> {
        match self.inner.step() {
            Progress::Runnable(inner) => CheckedApplicationProgress::Runnable(Self { inner }),
            Progress::Terminal(result) => CheckedApplicationProgress::Terminal(result),
        }
    }

    /// Drive this leaf session to its terminal result.
    pub fn run(self) -> Result<Evaluation, CallFailure> {
        let mut session = self;
        loop {
            match session.step() {
                CheckedApplicationProgress::Runnable(next) => session = next,
                CheckedApplicationProgress::Terminal(result) => return result,
            }
        }
    }
}

/// The runnable or terminal state of one leaf step.
#[must_use = "dropping a runnable session abandons the application"]
pub enum CheckedApplicationProgress<'a, 'e> {
    /// The same application can be stepped again.
    Runnable(CheckedApplicationSession<'a, 'e>),
    /// The application ended and its session was consumed.
    Terminal(Result<Evaluation, CallFailure>),
}

/// Why [`CheckedClosureHandle::refinement_node_key`] gave no key.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum RefinementKeyRefusal {
    /// The closure declares nothing named `name`.
    #[error("the closure declares no refinement named {name}")]
    UnknownName {
        /// The requested declared name.
        name: String,
    },
    /// `name` is declared, but it is a state clause and not a refinement.
    #[error("{name} is declared, but not as a refinement")]
    NotARefinement {
        /// The requested declared name.
        name: String,
    },
    /// The named refinement has no emitted node.
    #[error("the refinement does not emit: {invariant}")]
    NotEmitted {
        /// The broken invariant.
        invariant: &'static str,
    },
}

impl CheckedClosureHandle {
    /// The node key of the refinement declared as `name`, resolved from the
    /// closure.
    ///
    /// # Errors
    ///
    /// [`RefinementKeyRefusal`] for a name the closure does not declare, a
    /// name declared as another kind, or a refinement with no emitted node.
    pub fn refinement_node_key(&self, name: &str) -> Result<NodeKey, RefinementKeyRefusal> {
        use filament_checked::model::refinement::RefinementEmissionFailure;
        let graph = self.checked_package().checker_record();
        let Some(refinement) = graph
            .checked()
            .refinements()
            .iter()
            .find(|refinement| refinement.name() == name)
        else {
            return Err(if graph.checked().state_clause(name).is_some() {
                RefinementKeyRefusal::NotARefinement {
                    name: name.to_owned(),
                }
            } else {
                RefinementKeyRefusal::UnknownName {
                    name: name.to_owned(),
                }
            });
        };
        refinement
            .emission()
            .map(|emission| emission.identity().clone())
            .map_err(|error| RefinementKeyRefusal::NotEmitted {
                invariant: match error {
                    RefinementEmissionFailure::MissingSubject => {
                        "the refinement selects its model subjects"
                    }
                    RefinementEmissionFailure::MissingRows => {
                        "the refinement rows are lowered to node keys"
                    }
                    _ => "the refinement emits its V2 body",
                },
            })
    }
}

#[cfg(feature = "test-support")]
impl CheckedClosureHandle {
    /// Borrow the original checked package retained by this fixture handle.
    pub fn fixture_package(&self) -> &Arc<CheckedPackage> {
        &self.package
    }
}
#[cfg(feature = "test-support")]
impl CallableSelection {
    /// Replace this fixture selection\'s callable key.
    pub fn replace_fixture_key(&mut self, key: NodeKey) {
        self.key = key;
    }
}
#[cfg(feature = "test-support")]
impl NestedCallOccurrence {
    /// Borrow the call node key retained by this fixture occurrence.
    pub fn fixture_node(&self) -> &NodeKey {
        &self.call_node
    }
}

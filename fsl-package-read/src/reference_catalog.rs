// SPDX-License-Identifier: AGPL-3.0-or-later
//! Package-admitted declaration identities joined to genuine native references.

use filament_checked::key::DeclarationKey;
use filament_contract_model::{
    CheckedNodeId, CheckedNodeOwner, CheckedNodePathSegment, CheckedPackageV2,
    ExactTypeProjectionError, SelectedExactDeclarationForm, SelectedExactDeclarationRow,
    SelectedExactFieldRow, SelectedExactIdentities, SelectedExactIdentity,
};
use filament_exact::{EffectiveId, StorageLease};
use fsl_semantics::model::domain_package::DomainPackageRecord;
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::model::normalize::ObjectUniverse;
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;

use crate::native_row::NativeChargeKind;
use crate::{AdmittedPackageRead, BarePackage, CheckedPackage};

/// A catalog could not establish a complete authoritative reference mapping.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReferenceCatalogError {
    /// The actual normalized model owner's cumulative allowance stopped.
    #[error("reference normalization stopped: {0:?}")]
    Normalization(fsl_semantics::model::accounting::NormalizationIncomplete),
    /// Structural package admission rejected the genuine producer rows.
    #[error(transparent)]
    Projection(#[from] ExactTypeProjectionError),
    /// The caller's bounds, cancellation or storage owner stopped the operation.
    #[error("reference catalog admission stopped: {0:?}")]
    Denied(filament_exact::Stop),
    /// A producer identity has no object declaration in the actual native model.
    #[error("reference declaration is absent from the native model")]
    UnknownDeclaration,
    /// Authoritative rows disagree about a complete identity or declaration.
    #[error("conflicting reference declaration mapping")]
    ConflictingMapping,
    /// Structural and native declaring identities disagree.
    #[error("reference declaration belongs to another model selection")]
    ForeignModel,
    /// A platform size or fallible allocation cannot be satisfied.
    #[error("reference catalog storage cannot be represented or allocated")]
    Allocation,
}

/// One admitted object-type mapping. Fields cannot be supplied by consumers.
#[derive(Debug)]
pub struct ReferenceDeclaration<'a> {
    row: &'a SelectedExactDeclarationRow,
    effective: &'a EffectiveId,
    key: &'a DeclarationKey,
    universe: &'a ObjectUniverse,
    normalization_owner: Option<&'a fsl_semantics::model::intake::NormalizedModel>,
}

impl<'a> ReferenceDeclaration<'a> {
    /// The genuine snapshot-normalization owner of this declaration, when
    /// the call obtained its model from snapshot admission.
    pub fn normalization_owner(&self) -> Option<&'a fsl_semantics::model::intake::NormalizedModel> {
        self.normalization_owner
    }
    /// The original normalization producer's structural model declaration.
    /// Source objects have separate checked or admitted source-object authority.
    pub fn node(&self) -> &CheckedNodeId {
        &self.row.structural_node
    }

    /// The complete native object-type identity.
    pub fn effective(&self) -> &EffectiveId {
        self.effective
    }

    /// The native model owner's declaring key.
    pub fn key(&self) -> &DeclarationKey {
        self.key
    }

    /// The model owner's normalized object universe.
    pub fn universe(&self) -> &ObjectUniverse {
        self.universe
    }
}

/// Invocation-local reference authority, borrowing its real producer owners.
/// There is no constructor from bare rows, maps or Exact projection output.
#[derive(Debug)]
pub struct ReferenceCatalog<'a> {
    package: Option<&'a CheckedPackageV2>,
    source: Option<&'a CheckedPackage>,
    model: Option<&'a StateModel>,
    selected_models: Option<&'a SelectedModels>,
    snapshot_models: Option<&'a [fsl_semantics::model::intake::NormalizedModel]>,
    declarations: Retained<'a>,
}

/// The declarations a catalog retains and the lease on the bytes reserved for
/// them; the lease lives exactly as long as the declarations do.
#[derive(Debug, Default)]
struct Retained<'a> {
    items: Vec<ReferenceDeclaration<'a>>,
    lease: Option<StorageLease>,
}

impl Retained<'_> {
    /// Take over `lease`, merging it into the bytes already held.
    fn hold(&mut self, lease: Option<StorageLease>) -> Result<(), ReferenceCatalogError> {
        let Some(lease) = lease else {
            return Ok(());
        };
        match &mut self.lease {
            Some(held) => held
                .merge(lease)
                .map_err(|_| ReferenceCatalogError::Allocation),
            None => {
                self.lease = Some(lease);
                Ok(())
            }
        }
    }
}

#[derive(Clone, Copy)]
enum CallModels<'a> {
    Unit(&'a SelectedModels),
    Snapshot(&'a fsl_semantics::model::intake::NormalizedModel),
}

impl<'a> CallModels<'a> {
    fn rows(self) -> &'a [SelectedExactDeclarationRow] {
        match self {
            Self::Unit(models) => models.exact_declaration_rows(),
            Self::Snapshot(model) => model.exact_declaration_rows(),
        }
    }
    fn views(self) -> impl Iterator<Item = &'a fsl_semantics::model::normalize::EffectiveView> {
        let unit = match self {
            Self::Unit(models) => Some(models),
            Self::Snapshot(_) => None,
        };
        let snapshot = match self {
            Self::Snapshot(model) => Some(model),
            Self::Unit(_) => None,
        };
        unit.into_iter()
            .flat_map(|models| models.iter().map(|model| &model.view))
            .chain(snapshot.into_iter().map(|model| model.view()))
    }
    fn owner(self) -> Option<&'a fsl_semantics::model::intake::NormalizedModel> {
        match self {
            Self::Unit(_) => None,
            Self::Snapshot(model) => Some(model),
        }
    }
}

struct SnapshotCatalogBudget<'a>(&'a fsl_semantics::model::intake::NormalizedModel);
impl CatalogBudget for SnapshotCatalogBudget<'_> {
    fn charge(
        &mut self,
        kind: NativeChargeKind,
        amount: u128,
    ) -> Result<Option<StorageLease>, ReferenceCatalogError> {
        match kind {
            NativeChargeKind::Work => self
                .0
                .charge_reference_work(
                    fsl_semantics::model::accounting::NormalizationChargePoint::ReferenceCatalog,
                    u64::try_from(amount).map_err(|_| ReferenceCatalogError::Allocation)?,
                )
                .map(|()| None)
                .map_err(ReferenceCatalogError::Normalization),
            // Physical reservations remain fallible at their actual allocation;
            // normalization has no invented generic-storage dimension.
            NativeChargeKind::Storage => Ok(None),
        }
    }
}

trait CatalogBudget {
    fn charge(
        &mut self,
        kind: NativeChargeKind,
        amount: u128,
    ) -> Result<Option<StorageLease>, ReferenceCatalogError>;
}

struct CoreCatalogBudget<'b> {
    bounds: &'b filament_exact::Bounds,
    storage: &'b filament_exact::StorageBudget,
}

impl CatalogBudget for CoreCatalogBudget<'_> {
    fn charge(
        &mut self,
        kind: NativeChargeKind,
        amount: u128,
    ) -> Result<Option<StorageLease>, ReferenceCatalogError> {
        admit(self.bounds, self.storage, kind, amount)
    }
}

/// Observe cancellation for work, and admit the bytes a storage charge asks
/// for against the caller's live storage owner.
fn admit(
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    kind: NativeChargeKind,
    amount: u128,
) -> Result<Option<StorageLease>, ReferenceCatalogError> {
    bounds.poll().map_err(ReferenceCatalogError::Denied)?;
    if kind != NativeChargeKind::Storage {
        return Ok(None);
    }
    let bytes = u64::try_from(amount).map_err(|_| ReferenceCatalogError::Allocation)?;
    storage
        .reserve(bytes)
        .map(Some)
        .map_err(ReferenceCatalogError::Denied)
}

fn work_len(budget: &mut dyn CatalogBudget, amount: usize) -> Result<(), ReferenceCatalogError> {
    work(budget, amount as u64)
}

/// Reserve `amount` retained bytes; the caller holds the lease for as long as
/// it retains them. A budget with no storage dimension returns no lease.
fn reserve(
    budget: &mut dyn CatalogBudget,
    amount: usize,
) -> Result<Option<StorageLease>, ReferenceCatalogError> {
    budget.charge(NativeChargeKind::Storage, amount as u128)
}

fn work(budget: &mut dyn CatalogBudget, amount: u64) -> Result<(), ReferenceCatalogError> {
    budget
        .charge(NativeChargeKind::Work, u128::from(amount))
        .map(drop)
}

fn join_catalog_rows<'a>(
    package: &CheckedPackageV2,
    declarations: impl Iterator<Item = &'a SelectedExactDeclarationRow>,
    fields: impl Iterator<Item = &'a SelectedExactFieldRow>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<SelectedExactIdentities, ReferenceCatalogError> {
    use filament_contract_model::ExactTypeProjectionBoundedError;
    use fsl_semantics::model::intake::{
        selected_exact_declaration_row_matches_node, selected_exact_field_row_matches_node,
    };

    let nodes = &package.resolved_graph().nodes;
    let mut declaration_rows = Vec::new();
    let mut field_rows = Vec::new();
    let mut leases = Vec::new();
    for row in declarations {
        bounds.poll().map_err(ReferenceCatalogError::Denied)?;
        let mut matched = false;
        for node in nodes {
            bounds.poll().map_err(ReferenceCatalogError::Denied)?;
            if selected_exact_declaration_row_matches_node(row, node) {
                matched = true;
                break;
            }
        }
        if matched {
            let bytes = u64::try_from(std::mem::size_of::<SelectedExactDeclarationRow>())
                .map_err(|_| ReferenceCatalogError::Allocation)?;
            let lease = storage
                .reserve(bytes)
                .map_err(ReferenceCatalogError::Denied)?;
            declaration_rows
                .try_reserve_exact(1)
                .map_err(|_| ReferenceCatalogError::Allocation)?;
            leases
                .try_reserve_exact(1)
                .map_err(|_| ReferenceCatalogError::Allocation)?;
            declaration_rows.push(row.clone());
            leases.push(lease);
        }
    }
    for row in fields {
        bounds.poll().map_err(ReferenceCatalogError::Denied)?;
        let mut matched = false;
        for node in nodes {
            bounds.poll().map_err(ReferenceCatalogError::Denied)?;
            if selected_exact_field_row_matches_node(row, node) {
                matched = true;
                break;
            }
        }
        if matched {
            let bytes = u64::try_from(std::mem::size_of::<SelectedExactFieldRow>())
                .map_err(|_| ReferenceCatalogError::Allocation)?;
            let lease = storage
                .reserve(bytes)
                .map_err(ReferenceCatalogError::Denied)?;
            field_rows
                .try_reserve_exact(1)
                .map_err(|_| ReferenceCatalogError::Allocation)?;
            leases
                .try_reserve_exact(1)
                .map_err(|_| ReferenceCatalogError::Allocation)?;
            field_rows.push(row.clone());
            leases.push(lease);
        }
    }
    let projected = SelectedExactIdentities::from_stage_rows_bounded(
        package,
        declaration_rows.iter().cloned(),
        field_rows.iter().cloned(),
        bounds,
        storage,
    );
    projected.map_err(|error| match error {
        ExactTypeProjectionBoundedError::Refused(error) => ReferenceCatalogError::Projection(error),
        ExactTypeProjectionBoundedError::Stopped(stop) => ReferenceCatalogError::Denied(stop),
    })
}

fn text_equal(
    left: &str,
    right: &str,
    budget: &mut dyn CatalogBudget,
) -> Result<bool, ReferenceCatalogError> {
    work_len(budget, left.len().max(right.len()))?;
    Ok(left == right)
}

#[implements("FR-940-AC-61")]
fn object_node_equal(
    left: &CheckedNodeId,
    right: &CheckedNodeId,
    budget: &mut dyn CatalogBudget,
) -> Result<bool, ReferenceCatalogError> {
    work(budget, 1)?;
    // Both imported declarations and source declarations have flat named
    // paths. Never unfold operand subgraphs while comparing their authority.
    if left.ordinal != right.ordinal || left.path.len() != right.path.len() {
        return Ok(false);
    }
    if !text_equal(&left.package, &right.package, budget)? {
        return Ok(false);
    }
    for (left, right) in left.path.iter().zip(&right.path) {
        work(budget, 1)?;
        let (CheckedNodePathSegment::Name(left), CheckedNodePathSegment::Name(right)) =
            (left, right)
        else {
            return Ok(false);
        };
        if !text_equal(left, right, budget)? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[implements("FR-940-AC-61", "FR-628-AC-4")]
fn source_owner<'p>(
    package: &'p CheckedPackageV2,
    key: &CheckedNodeId,
    budget: &mut dyn CatalogBudget,
) -> Result<Option<(&'p str, &'p str)>, ReferenceCatalogError> {
    for node in &package.resolved_graph().nodes {
        work(budget, 1)?;
        if !text_equal(
            &node.node_tag,
            filament_contract_model::CheckedNodeTag::Model.as_wire(),
            budget,
        )? || !text_equal(
            &node.semantic_form,
            filament_contract_model::ModelForm::ObjectType.as_wire(),
            budget,
        )? || !object_node_equal(key, &node.node_id, budget)?
        {
            continue;
        }
        if let Some(CheckedNodeOwner::Source {
            authority,
            identity,
        }) = &node.owner
        {
            return Ok(Some((authority, identity)));
        }
    }
    Ok(None)
}

#[implements("FR-940-AC-61", "FR-628-AC-4")]
fn admitted_source_row(
    bare: &BarePackage<'_>,
    row: &SelectedExactDeclarationRow,
    owner: &mut dyn CatalogBudget,
    core: &mut CoreCatalogBudget<'_>,
) -> Result<bool, ReferenceCatalogError> {
    let Ok((supply, _)) = bare.witness() else {
        return Ok(false);
    };
    let package = bare.package();
    // Read the normalized source package prefix without allocating or
    // splitting the complete authored declaration name.
    work_len(owner, row.original_identity.len())?;
    work_len(owner, row.selected_document.len())?;
    let Some(name) = row
        .original_identity
        .strip_prefix("ix://")
        .and_then(|identity| identity.strip_prefix(row.selected_document.as_ref()))
        .and_then(|identity| identity.strip_prefix('/'))
        .filter(|name| !name.is_empty())
    else {
        return Ok(false);
    };
    for source in supply.identities.source_objects() {
        work(owner, 1)?;
        if !text_equal(name, &source.source_identity, owner)? {
            continue;
        }
        let Some((authority, identity)) = source_owner(package, &source.structural_node, owner)?
        else {
            continue;
        };
        if !text_equal(authority, &source.source_authority, owner)? {
            return Err(ReferenceCatalogError::ForeignModel);
        }
        let mut position = 0_usize;
        for locked in &package.lock().sources {
            work(owner, 1)?;
            let mut declares_objects = false;
            for node in &package.resolved_graph().nodes {
                work(owner, 1)?;
                if !text_equal(
                    &node.node_tag,
                    filament_contract_model::CheckedNodeTag::Model.as_wire(),
                    owner,
                )? || !text_equal(
                    &node.semantic_form,
                    filament_contract_model::ModelForm::ObjectType.as_wire(),
                    owner,
                )? {
                    continue;
                }
                if let Some(CheckedNodeOwner::Source {
                    authority,
                    identity,
                }) = &node.owner
                {
                    if text_equal(authority, &locked.authority, owner)?
                        && text_equal(identity, &locked.identity, owner)?
                    {
                        declares_objects = true;
                        break;
                    }
                }
            }
            if !declares_objects {
                continue;
            }
            if text_equal(authority, &locked.authority, owner)?
                && text_equal(identity, &locked.identity, owner)?
            {
                // FR-569's existing source-unit identity owner remains the
                // one formatter; this join selects its admitted unit rank.
                let suffix = if position == 0 {
                    0
                } else {
                    usize::try_from(position.ilog10())
                        .map_err(|_| ReferenceCatalogError::Allocation)?
                        + 2
                };
                let bytes = package
                    .name()
                    .len()
                    .checked_add(7)
                    .and_then(|bytes| bytes.checked_add(suffix))
                    .ok_or(ReferenceCatalogError::Allocation)?;
                // The selected name lives until this function returns.
                let _selected_name = reserve(core, bytes)?;
                work_len(owner, bytes)?;
                let selected = fsl_semantics::check::source_identity(package.name(), position);
                return text_equal(&selected, &row.selected_document, owner);
            }
            position = position
                .checked_add(1)
                .ok_or(ReferenceCatalogError::Allocation)?;
        }
    }
    Ok(false)
}

fn insert_declaration<'a>(
    declarations: &mut Retained<'a>,
    row: &'a SelectedExactDeclarationRow,
    actual: &'a EffectiveId,
    key: &'a DeclarationKey,
    universe: &'a ObjectUniverse,
    normalization_owner: Option<&'a fsl_semantics::model::intake::NormalizedModel>,
    budget: &mut dyn CatalogBudget,
) -> Result<(), ReferenceCatalogError> {
    let SelectedExactIdentity::Object(effective) = &row.exact_identity else {
        return Err(ReferenceCatalogError::ForeignModel);
    };
    if !StateModel::reference_identity_equal_with_work(effective, actual, &mut |units| {
        work(budget, units)
    })? {
        return Err(ReferenceCatalogError::ConflictingMapping);
    }
    let node = &row.structural_node;
    let [CheckedNodePathSegment::Name(tag), CheckedNodePathSegment::Name(form), CheckedNodePathSegment::Name(original)] =
        node.path.as_slice()
    else {
        return Err(ReferenceCatalogError::ForeignModel);
    };
    if node.ordinal != 0
        || !text_equal(
            tag,
            filament_contract_model::CheckedNodeTag::Model.as_wire(),
            budget,
        )?
        || !text_equal(
            form,
            filament_contract_model::ModelForm::ObjectType.as_wire(),
            budget,
        )?
        || !text_equal(&node.package, &key.package, budget)?
        || !text_equal(original, &key.node, budget)?
        || !text_equal(&row.selected_document, &key.package, budget)?
        || !text_equal(&row.original_identity, &key.node, budget)?
    {
        return Err(ReferenceCatalogError::ForeignModel);
    }
    let mut duplicate = false;
    for previous in declarations.items.iter() {
        let same_type = StateModel::reference_identity_equal_with_work(
            previous.effective,
            actual,
            &mut |units| work(budget, units),
        )?;
        let same_node = text_equal(&previous.key.package, &key.package, budget)?
            && text_equal(&previous.key.node, &key.node, budget)?;
        if same_type != same_node {
            return Err(ReferenceCatalogError::ConflictingMapping);
        }
        if same_type {
            if !match (previous.normalization_owner, normalization_owner) {
                (None, None) => true,
                (Some(left), Some(right)) => std::ptr::eq(left, right),
                (Some(_), None) | (None, Some(_)) => false,
            } {
                return Err(ReferenceCatalogError::ConflictingMapping);
            }
            if !text_equal(
                &previous.universe.model_selection.identity,
                &universe.model_selection.identity,
                budget,
            )? || previous.universe.root_types.len() != universe.root_types.len()
            {
                return Err(ReferenceCatalogError::ConflictingMapping);
            }
            for (left, right) in previous
                .universe
                .root_types
                .iter()
                .zip(&universe.root_types)
            {
                if !StateModel::reference_identity_equal_with_work(left, right, &mut |units| {
                    work(budget, units)
                })? {
                    return Err(ReferenceCatalogError::ConflictingMapping);
                }
            }
            duplicate = true;
        }
    }
    if !duplicate {
        let lease = reserve(budget, size_of::<ReferenceDeclaration<'a>>())?;
        declarations.hold(lease)?;
        declarations
            .items
            .try_reserve_exact(1)
            .map_err(|_| ReferenceCatalogError::Allocation)?;
        declarations.items.push(ReferenceDeclaration {
            row,
            effective: actual,
            key,
            universe,
            normalization_owner,
        });
    }
    Ok(())
}

impl<'a> ReferenceCatalog<'a> {
    /// Authenticate a checked-source runtime directly against its real
    /// checker and retained normalization owners. Strict whole-package
    /// emission is not required to use an available model declaration.
    ///
    /// # Errors
    /// Refuses foreign runtime payloads, conflicting mappings and the original
    /// normalization or caller-native allowance denial.
    #[implements("FR-940-AC-61", "FR-621-AC-31", "FR-628-AC-4")]
    pub fn from_checked_model(
        source: &'a CheckedPackage,
        model: &'a StateModel,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ReferenceCatalogError> {
        let budget = &mut CoreCatalogBudget { bounds, storage };
        let owners = model
            .normalized_models()
            .ok_or(ReferenceCatalogError::ForeignModel)?;
        let mut declarations = Retained::default();
        for row in source.selected_rows().declarations() {
            work(budget, 1)?;
            if row.form != SelectedExactDeclarationForm::ObjectType {
                continue;
            }
            let SelectedExactIdentity::Object(effective) = &row.exact_identity else {
                return Err(ReferenceCatalogError::ForeignModel);
            };
            // An alias system intentionally contains only its selected model.
            if model
                .declaration_key_with_work(effective, &mut |units| work(budget, units))?
                .is_none()
            {
                continue;
            }
            let mut found = false;
            for owner in owners {
                let mut owner_budget = SnapshotCatalogBudget(owner);
                work(&mut owner_budget, 1)?;
                if !text_equal(
                    &owner.view().model_selection().identity,
                    &row.selected_document,
                    &mut owner_budget,
                )? {
                    continue;
                }
                Self::join_call_rows(
                    std::slice::from_ref(row),
                    CallModels::Snapshot(owner),
                    &mut declarations,
                    &mut owner_budget,
                )?;
                found = true;
            }
            if !found {
                return Err(ReferenceCatalogError::ForeignModel);
            }
        }
        if !source.checker_record().source_packages().is_empty() {
            Self::join_source_rows(owners, &mut declarations, budget, |row, owner, _| {
                for package in source.checker_record().source_packages() {
                    work(owner, 1)?;
                    if !text_equal(
                        &package.model_selection.identity,
                        &row.selected_document,
                        owner,
                    )? {
                        continue;
                    }
                    for record in &package.records {
                        work(owner, 1)?;
                        let DomainPackageRecord::ObjectType(object) = record else {
                            continue;
                        };
                        if text_equal(&object.key.package, &row.selected_document, owner)?
                            && text_equal(&object.key.node, &row.original_identity, owner)?
                        {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            })?;
        }
        Self {
            package: None,
            source: Some(source),
            model: None,
            selected_models: None,
            snapshot_models: Some(owners),
            declarations,
        }
        .bind_runtime(model, budget)
    }

    /// Join a strictly admitted package to this runtime's genuine retained
    /// owners, using the same structural join as direct admitted calls.
    ///
    /// # Errors
    /// Preserves structural, owner-normalization and native allowance refusals.
    #[implements("FR-940-AC-61")]
    pub fn from_admitted_model(
        package: &'a CheckedPackageV2,
        model: &'a StateModel,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ReferenceCatalogError> {
        let owners = model
            .normalized_models()
            .ok_or(ReferenceCatalogError::ForeignModel)?;
        Self::from_admitted_call(package, owners, bounds, storage)?
            .bind_runtime(model, &mut CoreCatalogBudget { bounds, storage })
    }

    /// Join model references including the source objects authenticated by
    /// this bare package's original identity supply. Normalized rows and
    /// their cumulative meters are borrowed from the consuming runtime.
    ///
    /// # Errors
    /// Preserves identity admission, original normalization and caller denials.
    #[implements("FR-940-AC-61", "FR-628-AC-4")]
    pub fn from_bare_model(
        package: &BarePackage<'a>,
        model: &'a StateModel,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ReferenceCatalogError> {
        let owners = model
            .normalized_models()
            .ok_or(ReferenceCatalogError::ForeignModel)?;
        let mut catalog = Self::from_admitted_call(package.package(), owners, bounds, storage)?;
        let budget = &mut CoreCatalogBudget { bounds, storage };
        if package
            .witness()
            .is_ok_and(|(supply, _)| !supply.identities.source_objects().is_empty())
        {
            Self::join_source_rows(
                owners,
                &mut catalog.declarations,
                budget,
                |row, owner, core| admitted_source_row(package, row, owner, core),
            )?;
        }
        catalog.bind_runtime(model, budget)
    }

    #[implements("FR-940-AC-61", "FR-628-AC-4")]
    fn join_source_rows(
        owners: &'a [fsl_semantics::model::intake::NormalizedModel],
        declarations: &mut Retained<'a>,
        core: &mut CoreCatalogBudget<'_>,
        mut admitted: impl FnMut(
            &SelectedExactDeclarationRow,
            &mut dyn CatalogBudget,
            &mut CoreCatalogBudget<'_>,
        ) -> Result<bool, ReferenceCatalogError>,
    ) -> Result<(), ReferenceCatalogError> {
        for owner in owners {
            let mut budget = SnapshotCatalogBudget(owner);
            for row in owner.exact_declaration_rows() {
                work(&mut budget, 1)?;
                if row.form != SelectedExactDeclarationForm::ObjectType
                    || !admitted(row, &mut budget, core)?
                {
                    continue;
                }
                let mut present = false;
                for declaration in declarations.items.iter() {
                    work(&mut budget, 1)?;
                    if std::ptr::eq(declaration.row, row) {
                        present = true;
                        break;
                    }
                }
                if !present {
                    declarations.hold(reserve(core, size_of::<ReferenceDeclaration<'a>>())?)?;
                    Self::join_call_rows(
                        std::slice::from_ref(row),
                        CallModels::Snapshot(owner),
                        declarations,
                        &mut budget,
                    )?;
                }
            }
        }
        Ok(())
    }

    #[implements("FR-940-AC-61")]
    fn bind_runtime(
        mut self,
        model: &'a StateModel,
        budget: &mut CoreCatalogBudget<'_>,
    ) -> Result<Self, ReferenceCatalogError> {
        let mut keep = 0;
        for index in 0..self.declarations.items.len() {
            work(budget, 1)?;
            let declaration = &self.declarations.items[index];
            let components = model.reference_components(declaration.key);
            budget
                .bounds
                .poll()
                .map_err(ReferenceCatalogError::Denied)?;
            let Some((effective, universe)) = components else {
                // Shared preparation can retain siblings outside this runtime.
                continue;
            };
            if declaration.normalization_owner.is_none()
                || !std::ptr::eq(effective, declaration.effective)
                || !std::ptr::eq(universe, declaration.universe)
            {
                return Err(ReferenceCatalogError::ForeignModel);
            }
            self.declarations.items.swap(keep, index);
            keep += 1;
        }
        self.declarations.items.truncate(keep);
        self.model = Some(model);
        Ok(self)
    }

    /// Bind a direct source function call to its checked package and original
    /// model admission. This route executes S4 directly; it does not claim I2
    /// byte admission or construct a simulator to supply reference authority.
    ///
    /// # Errors
    /// Refuses a different admission, conflicting complete identities and
    /// caller work/storage denials. No caller-built row collection is accepted.
    pub fn from_checked_call(
        source: &'a CheckedPackage,
        models: &'a SelectedModels,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ReferenceCatalogError> {
        let mut declarations = Retained::default();
        Self::join_call_rows(
            source.selected_rows().declarations(),
            CallModels::Unit(models),
            &mut declarations,
            &mut CoreCatalogBudget { bounds, storage },
        )?;
        Ok(Self {
            package: None,
            source: Some(source),
            model: None,
            selected_models: Some(models),
            snapshot_models: None,
            declarations,
        })
    }

    /// Bind a package function call to strict byte admission and the actual
    /// model-admission rows, without constructing a state simulator.
    ///
    /// # Errors
    /// Preserves the strict structural join and charged identity refusals.
    pub fn from_admitted_call(
        package: &'a CheckedPackageV2,
        models: &'a [fsl_semantics::model::intake::NormalizedModel],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ReferenceCatalogError> {
        for model in models {
            bounds.poll().map_err(ReferenceCatalogError::Denied)?;
            let rows = model
                .exact_declaration_rows()
                .len()
                .saturating_add(model.exact_field_rows().len());
            model
                .charge_reference_work(
                    fsl_semantics::model::accounting::NormalizationChargePoint::ReferenceCatalog,
                    u64::try_from(rows).map_err(|_| ReferenceCatalogError::Allocation)?,
                )
                .map_err(ReferenceCatalogError::Normalization)?;
        }
        let identities = join_catalog_rows(
            package,
            models
                .iter()
                .flat_map(|model| model.exact_declaration_rows()),
            models.iter().flat_map(|model| model.exact_field_rows()),
            bounds,
            storage,
        )?;
        let mut declarations = Retained::default();
        for admitted in identities.declaration_rows() {
            // Borrow the genuine producer row, not the join's owned copy.
            for model in models {
                let mut owner = SnapshotCatalogBudget(model);
                for row in model.exact_declaration_rows() {
                    bounds.poll().map_err(ReferenceCatalogError::Denied)?;
                    work(&mut owner, 1)?;
                    if row.form != SelectedExactDeclarationForm::ObjectType
                        || !object_node_equal(
                            &row.structural_node,
                            &admitted.structural_node,
                            &mut owner,
                        )?
                    {
                        continue;
                    }
                    Self::join_call_rows(
                        std::slice::from_ref(row),
                        CallModels::Snapshot(model),
                        &mut declarations,
                        &mut owner,
                    )?;
                }
            }
        }
        Ok(Self {
            package: Some(package),
            source: None,
            model: None,
            selected_models: None,
            snapshot_models: Some(models),
            declarations,
        })
    }

    fn join_call_rows(
        rows: &'a [SelectedExactDeclarationRow],
        models: CallModels<'a>,
        declarations: &mut Retained<'a>,
        budget: &mut dyn CatalogBudget,
    ) -> Result<(), ReferenceCatalogError> {
        for row in rows {
            work(budget, 1)?;
            if row.form != SelectedExactDeclarationForm::ObjectType {
                continue;
            }
            let SelectedExactIdentity::Object(effective) = &row.exact_identity else {
                return Err(ReferenceCatalogError::ForeignModel);
            };
            let mut admitted_row = false;
            for admitted in models.rows() {
                work(budget, 1)?;
                if admitted.form != SelectedExactDeclarationForm::ObjectType
                    || !object_node_equal(&row.structural_node, &admitted.structural_node, budget)?
                    || !text_equal(&row.selected_document, &admitted.selected_document, budget)?
                    || !text_equal(&row.original_identity, &admitted.original_identity, budget)?
                {
                    continue;
                }
                let SelectedExactIdentity::Object(actual) = &admitted.exact_identity else {
                    return Err(ReferenceCatalogError::ForeignModel);
                };
                if !StateModel::reference_identity_equal_with_work(
                    effective,
                    actual,
                    &mut |units| work(budget, units),
                )? {
                    return Err(ReferenceCatalogError::ConflictingMapping);
                }
                admitted_row = true;
            }
            if !admitted_row {
                return Err(ReferenceCatalogError::ForeignModel);
            }
            let mut found = false;
            for view in models.views() {
                work(budget, 1)?;
                if !text_equal(
                    &view.model_selection().identity,
                    &row.selected_document,
                    budget,
                )? {
                    continue;
                }
                for (key, actual) in view.type_identities() {
                    work(budget, 1)?;
                    if !text_equal(&key.package, &row.selected_document, budget)?
                        || !text_equal(&key.node, &row.original_identity, budget)?
                    {
                        continue;
                    }
                    let universe = view
                        .object_universe_with_work(key, &mut |units| work(budget, units))?
                        .ok_or(ReferenceCatalogError::UnknownDeclaration)?;
                    insert_declaration(
                        declarations,
                        row,
                        actual,
                        key,
                        universe,
                        models.owner(),
                        budget,
                    )?;
                    found = true;
                }
            }
            if !found {
                return Err(ReferenceCatalogError::UnknownDeclaration);
            }
        }
        Ok(())
    }
    /// Join rows retained by the source checker to its own admitted emission.
    ///
    /// # Errors
    /// Preserves structural admission, work/storage and mapping refusals.
    #[implements("FR-940-AC-61")]
    pub fn from_source(
        read: &'a AdmittedPackageRead<'_>,
        model: &'a StateModel,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ReferenceCatalogError> {
        let source = read.source();
        let rows = source.selected_rows();
        join_catalog_rows(
            read.admitted(),
            rows.declarations().iter(),
            rows.fields().iter(),
            bounds,
            storage,
        )?;
        if model.normalized_models().is_some() {
            let mut catalog = Self::from_checked_model(read.source(), model, bounds, storage)?;
            catalog.package = Some(read.admitted());
            return Ok(catalog);
        }
        Self::join(
            read.admitted(),
            Some(read.source()),
            model,
            source.selected_rows().declarations(),
            &mut CoreCatalogBudget { bounds, storage },
        )
    }

    /// Join the actual model-admission producer to a strictly admitted package.
    ///
    /// # Errors
    /// Preserves structural admission, work/storage and mapping refusals.
    #[implements("FR-940-AC-61")]
    pub fn from_admitted(
        package: &'a CheckedPackageV2,
        models: &'a SelectedModels,
        model: &'a StateModel,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ReferenceCatalogError> {
        join_catalog_rows(
            package,
            models.exact_declaration_rows().iter(),
            models.exact_field_rows().iter(),
            bounds,
            storage,
        )?;
        if model.normalized_models().is_some() {
            return Self::from_admitted_model(package, model, bounds, storage);
        }
        Self::join(
            package,
            None,
            model,
            models.exact_declaration_rows(),
            &mut CoreCatalogBudget { bounds, storage },
        )
    }

    fn join(
        package: &'a CheckedPackageV2,
        source: Option<&'a CheckedPackage>,
        model: &'a StateModel,
        rows: &'a [SelectedExactDeclarationRow],
        budget: &mut CoreCatalogBudget<'_>,
    ) -> Result<Self, ReferenceCatalogError> {
        let mut declarations = Retained::default();
        for row in rows {
            work(budget, 1)?;
            if row.form != SelectedExactDeclarationForm::ObjectType {
                continue;
            }
            // Only rows retained by this package's genuine structural join
            // participate. Do not turn every model-stage row into package authority.
            let mut admitted = false;
            for node in &package.resolved_graph().nodes {
                work(budget, 1)?;
                if text_equal(
                    &node.node_tag,
                    filament_contract_model::CheckedNodeTag::Model.as_wire(),
                    budget,
                )? && text_equal(
                    &node.semantic_form,
                    filament_contract_model::ModelForm::ObjectType.as_wire(),
                    budget,
                )? && object_node_equal(&row.structural_node, &node.node_id, budget)?
                {
                    admitted = true;
                    break;
                }
            }
            if !admitted {
                continue;
            }
            let SelectedExactIdentity::Object(effective) = &row.exact_identity else {
                return Err(ReferenceCatalogError::ForeignModel);
            };
            let key = model
                .declaration_key_with_work(effective, &mut |units| work(budget, units))?
                .ok_or(ReferenceCatalogError::UnknownDeclaration)?;
            let components = model.reference_components(key);
            budget
                .bounds
                .poll()
                .map_err(ReferenceCatalogError::Denied)?;
            let Some((actual, universe)) = components else {
                return Err(ReferenceCatalogError::UnknownDeclaration);
            };
            insert_declaration(&mut declarations, row, actual, key, universe, None, budget)?;
        }
        Ok(Self {
            package: Some(package),
            source,
            model: Some(model),
            selected_models: None,
            snapshot_models: None,
            declarations,
        })
    }

    /// The exact admitted byte package, absent for direct checked source calls.
    pub fn package(&self) -> Option<&CheckedPackageV2> {
        self.package
    }

    /// The genuine source checker owner, when built from its own emission.
    pub fn source(&self) -> Option<&CheckedPackage> {
        self.source
    }

    /// The actual simulator model, absent for direct function-call admission.
    pub fn model(&self) -> Option<&StateModel> {
        self.model
    }

    /// The original model-admission owner of a direct source function call.
    pub fn selected_models(&self) -> Option<&SelectedModels> {
        self.selected_models
    }

    /// The exact per-package snapshot-normalization owners of a package call.
    pub fn snapshot_models(&self) -> Option<&[fsl_semantics::model::intake::NormalizedModel]> {
        self.snapshot_models
    }

    /// Resolve the actual declaration's normalization owner, charging each
    /// inspected identity before comparison. Catalog construction has already
    /// refused duplicate complete identities with different owners.
    pub fn normalization_owner_for(
        &self,
        reference: &filament_exact::ObjectReference,
    ) -> Result<
        Option<&'a fsl_semantics::model::intake::NormalizedModel>,
        fsl_semantics::model::accounting::NormalizationIncomplete,
    > {
        for declaration in &self.declarations.items {
            let Some(owner) = declaration.normalization_owner else {
                return Ok(None);
            };
            owner.charge_reference_work(
                fsl_semantics::model::accounting::NormalizationChargePoint::ReferenceResult,
                1,
            )?;
            if StateModel::reference_identity_equal_with_work(
                declaration.effective,
                reference.object_type(),
                &mut |units| {
                    owner.charge_reference_work(
                        fsl_semantics::model::accounting::NormalizationChargePoint::ReferenceResult,
                        units,
                    )
                },
            )? {
                return Ok(Some(owner));
            }
        }
        Ok(None)
    }

    /// Borrow the admitted declarations; no unchecked insertion is exposed.
    pub fn declarations(&self) -> &[ReferenceDeclaration<'a>] {
        &self.declarations.items
    }
}

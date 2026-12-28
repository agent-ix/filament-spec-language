// SPDX-License-Identifier: AGPL-3.0-or-later
//! The source-owned nominal unit graph reconstructed from admitted package nodes.

use filament_contract_model::nominal_reads::{
    NominalDeclarationRow, NominalIdentity, NominalReadBoundedError, NominalReadCode,
};
use filament_contract_model::{
    CheckedDimensionOperand, CheckedNodeComparisonError, CheckedNodeId, CheckedNodeKind,
    CheckedNodeOwner, CheckedPackageV2, CheckedRational, CheckedTerm, NativeJoinLocus,
    NativeJoinLocusSource, ScalarTypeForm, SelectedSourceUnitRow,
};
use filament_exact::{
    Bounds, Integer, Needed, NodeKey, PhysicalStop, Rational, SemanticStop, Stop, StorageBox,
    StorageBudget, StorageLease,
};
use filament_semantic_value::quantity::UnitTable;
use fsl_semantics::value::{
    admit_unit_graph, DimensionPreimage, NodeOwner, NominalRefusal, OwnerSelection, OwnerSubject,
    UnitPreimage,
};
use ix_trace_rs::implements;

use crate::native_row::NativeLedger;
use crate::wire_id::{structural_key, WireIdError};

const UNIT_LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "unit_definition_rows",
};

/// Definitions backed by one original admitted package.
#[derive(Debug, Default)]
pub struct UnitDefinitions<'p> {
    source: Option<&'p CheckedPackageV2>,
    dimensions: Vec<(DimensionPreimage, NodeKey)>,
    units: Vec<(UnitPreimage, NodeKey)>,
    owners: Vec<NodeOwner>,
    admitted: UnitTable,
    _storage: Option<StorageLease>,
}

impl<'p> UnitDefinitions<'p> {
    /// Bind the empty projection for a package without a selected unit witness.
    ///
    /// A world checks that the package requires no source-unit rows before
    /// accepting this empty projection.
    pub fn empty_for_package(package: &'p CheckedPackageV2) -> Self {
        Self {
            source: Some(package),
            ..Self::default()
        }
    }

    /// Original dimension definitions in this package's projection.
    pub fn dimensions(&self) -> &[(DimensionPreimage, NodeKey)] {
        &self.dimensions
    }

    /// Original unit definitions in this package's projection.
    pub fn units(&self) -> &[(UnitPreimage, NodeKey)] {
        &self.units
    }

    /// The unit table admitted from these definitions alone.
    pub const fn admitted(&self) -> &UnitTable {
        &self.admitted
    }
}

/// A unit table reconstructed from the original checked package closure.
#[derive(Debug)]
pub struct AdmittedUnitWorld<'p> {
    source: &'p CheckedPackageV2,
    table: UnitTable,
}

impl AdmittedUnitWorld<'_> {
    /// Whether this world belongs to this exact package admission.
    pub fn belongs_to(&self, package: &CheckedPackageV2) -> bool {
        std::ptr::eq(self.source, package)
    }

    /// Borrow the admitted table, keeping the original package binding.
    pub const fn table(&self) -> &UnitTable {
        &self.table
    }

    /// Move the table into the original native world.
    pub fn into_table(self) -> UnitTable {
        self.table
    }
}

struct PackageCensus<'p, 'b> {
    packages: Vec<(&'p CheckedPackageV2, bool)>,
    ledger: NativeLedger<'b>,
}

impl<'p, 'b> PackageCensus<'p, 'b> {
    fn new(
        root: &'p CheckedPackageV2,
        bounds: &'b Bounds,
        storage: &'b StorageBudget,
    ) -> Result<Self, UnitTableReadFailure> {
        let mut census = Self {
            packages: Vec::new(),
            ledger: NativeLedger::new(bounds, storage)?,
        };
        census.push(root)?;
        let mut next = 0;
        while let Some(&(package, _)) = census.packages.get(next) {
            census.ledger.poll()?;
            for dependency in package.direct_dependencies() {
                if census.position(dependency)?.is_none() {
                    census.push(dependency)?;
                }
            }
            next += 1;
        }
        Ok(census)
    }

    fn position(&self, package: &CheckedPackageV2) -> Result<Option<usize>, UnitTableReadFailure> {
        for (index, (original, _)) in self.packages.iter().enumerate() {
            self.ledger.poll()?;
            if original.name() == package.name() {
                return if original.retains(&package.admission_binding()) {
                    Ok(Some(index))
                } else {
                    Err(UnitDefinitionRefusal::Unjoined.into())
                };
            }
        }
        Ok(None)
    }

    fn push(&mut self, package: &'p CheckedPackageV2) -> Result<(), Stop> {
        reserve_slot(&mut self.packages, &mut self.ledger)?;
        self.packages.push((package, false));
        Ok(())
    }

    fn admit(
        &mut self,
        package: &CheckedPackageV2,
        definitions: &UnitDefinitions<'_>,
    ) -> Result<Option<&'p CheckedPackageV2>, UnitTableReadFailure> {
        use UnitDefinitionRefusal::Unjoined;
        let Some(index) = self.position(package)? else {
            return Ok(None);
        };
        if !definitions
            .source
            .is_some_and(|source| std::ptr::eq(source, package))
        {
            return Err(Unjoined.into());
        }
        let (original, admitted) = &mut self.packages[index];
        if *admitted || index == 0 && !std::ptr::eq(*original, package) {
            return Err(Unjoined.into());
        }
        if definitions.units.is_empty() {
            require_unit_rows(original, 0, self.ledger.bounds())?;
        }
        *admitted = true;
        Ok(Some(*original))
    }

    fn complete(&self) -> Result<bool, Stop> {
        for (_, admitted) in &self.packages {
            self.ledger.poll()?;
            if !admitted {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn reserve_slot<T>(items: &mut Vec<T>, ledger: &mut NativeLedger<'_>) -> Result<(), Stop> {
    reserve_items(items, 1, ledger)
}

fn reserve_items<T>(
    items: &mut Vec<T>,
    count: usize,
    ledger: &mut NativeLedger<'_>,
) -> Result<(), Stop> {
    let bytes = std::mem::size_of::<T>();
    let requested_bytes = items
        .len()
        .checked_add(count)
        .and_then(|length| length.checked_mul(bytes))
        .ok_or(Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable,
        }))?;
    ledger.reserve_bytes(count as u128 * bytes as u128)?;
    items
        .try_reserve_exact(count)
        .map_err(|_| Stop::Physical(PhysicalStop::Allocation { requested_bytes }))
}

fn reserve_ordered_row<T>(ledger: &mut NativeLedger<'_>) -> Result<(), Stop> {
    // The native ordered indexes reserve the payload and a logical entry
    // allowance before tree growth.
    ledger.reserve_bytes(std::mem::size_of::<T>() as u128 + 256)
}

fn owner_text_bytes(owner: &NodeOwner) -> u128 {
    match owner {
        NodeOwner::Source(subject) | NodeOwner::Definition(subject) => {
            subject.authority.len() as u128
                + subject.identity.len() as u128
                + subject.package_name.len() as u128
        }
        NodeOwner::Model(subject) => subject.identity.len() as u128 + subject.node.len() as u128,
    }
}

fn require_unit_rows(
    package: &CheckedPackageV2,
    mut remaining: usize,
    bounds: &Bounds,
) -> Result<(), UnitTableReadFailure> {
    use UnitDefinitionRefusal::Unjoined;
    for (node, kind) in package
        .resolved_graph()
        .nodes
        .iter()
        .zip(package.node_kinds())
    {
        bounds.poll()?;
        if *kind == CheckedNodeKind::ScalarType(ScalarTypeForm::Unit)
            && matches!(node.owner, Some(CheckedNodeOwner::Source { .. }))
        {
            remaining = remaining.checked_sub(1).ok_or(Unjoined)?;
        }
    }
    if remaining == 0 {
        Ok(())
    } else {
        Err(Unjoined.into())
    }
}

fn integer(text: &str, bounds: &Bounds, storage: &StorageBudget) -> Result<Option<Integer>, Stop> {
    match Integer::parse_canonical(text, bounds, storage) {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(SemanticStop::IntegerSpelling)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

fn package_key(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
    ledger: &mut NativeLedger<'_>,
) -> Result<NodeKey, UnitTableReadFailure> {
    let canonical = package
        .structural_key_with_budget(id, ledger, UNIT_LOCUS)
        .map_err(comparison_stop)?
        .ok_or(UnitDefinitionRefusal::Graph)?;
    structural_key(canonical, ledger.bounds(), ledger.owner()).map_err(wire)
}

fn equivalence_operand(
    package: &CheckedPackageV2,
    operand: &CheckedDimensionOperand,
    ledger: &mut NativeLedger<'_>,
) -> Result<NodeKey, UnitTableReadFailure> {
    use UnitDefinitionRefusal::Graph;
    let (owner, id) = match operand {
        CheckedDimensionOperand::Local(id) => (package, id),
        CheckedDimensionOperand::Package(reference) => {
            let mut owner = None;
            for dependency in package.direct_dependencies() {
                ledger.poll()?;
                if dependency.name() == reference.package.as_ref() {
                    owner = Some(dependency);
                    break;
                }
            }
            (owner.ok_or(Graph)?, reference.node.node_id())
        }
    };
    // The original dependency owns the operand, even when the importer
    // holds a structurally similar dimension.
    if owner
        .node_kind_with_budget(id, ledger, UNIT_LOCUS)
        .map_err(comparison_stop)?
        != Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Dimension))
    {
        return Err(Graph.into());
    }
    package_key(owner, id, ledger)
}

fn comparison_stop(error: CheckedNodeComparisonError<Stop>) -> Stop {
    match error {
        CheckedNodeComparisonError::Budget(stop) => stop,
        CheckedNodeComparisonError::Allocation { requested, .. } => {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: requested,
            })
        }
    }
}

/// Why the selected source-unit rows are no unit table.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub enum UnitDefinitionRefusal {
    /// IR's nominal read refused with its own code; `LimitReached` is the
    /// caller's native allowance running out.
    Read(NominalReadCode),
    /// The read definitions are not an admitted unit graph.
    Graph,
    /// A selected row names no node of the package.
    Unjoined,
    /// Two views define one dimension, unit or dimension-equivalence node key
    /// differently.
    Disagreement,
}

/// Why no unit table was read: a refusal of the rows, or the caller's stop.
#[derive(Clone, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub enum UnitTableReadFailure {
    /// The rows are no unit table.
    Refused(UnitDefinitionRefusal),
    /// The caller's bounds or storage owner stopped the read.
    Stopped(Stop),
}

impl From<UnitDefinitionRefusal> for UnitTableReadFailure {
    fn from(refusal: UnitDefinitionRefusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<Stop> for UnitTableReadFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// A preimage or graph refusal is no unit graph; a stop stays a stop.
fn nominal(refusal: NominalRefusal) -> UnitTableReadFailure {
    match refusal {
        NominalRefusal::Stopped(stop) => UnitTableReadFailure::Stopped(stop),
        NominalRefusal::Graph(_) => UnitDefinitionRefusal::Graph.into(),
    }
}

/// A structural-key refusal is no unit graph; a stop stays a stop.
fn wire(error: WireIdError) -> UnitTableReadFailure {
    match error {
        WireIdError::Stopped(stop) => UnitTableReadFailure::Stopped(stop),
        _ => UnitDefinitionRefusal::Graph.into(),
    }
}

/// A checked rational as `Rational`, only when its spelling is the reduced one:
/// a preimage carries canonical spellings, so an unreduced spelling is refused
/// rather than silently normalised.
///
/// # Errors
///
/// The kernel [`Stop`] when the caller's `bounds` or `storage` stop the read.
#[doc(hidden)]
pub fn rational(
    value: &CheckedRational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Rational>, Stop> {
    let Some(numerator) = integer(&value.numerator, bounds, storage)? else {
        return Ok(None);
    };
    let Some(denominator) = integer(&value.denominator, bounds, storage)? else {
        return Ok(None);
    };
    if denominator.is_zero() {
        return Ok(None);
    }
    let parsed = Rational::from_parts(&numerator, &denominator, bounds, storage)?;
    Ok(
        (*parsed.numerator() == numerator && *parsed.denominator() == denominator)
            .then_some(parsed),
    )
}

/// The preimage owner of a source-owned node; only a source owns a unit or
/// dimension the bare route reads.
#[doc(hidden)]
pub fn owner(package_name: &str, owner: Option<&CheckedNodeOwner>) -> Option<NodeOwner> {
    match owner? {
        CheckedNodeOwner::Source {
            authority,
            identity,
        } => Some(NodeOwner::Source(OwnerSubject::new(
            &**authority,
            &**identity,
            package_name,
        ))),
        CheckedNodeOwner::ModelRoot { .. } | CheckedNodeOwner::Model { .. } => None,
    }
}

fn copy_text(text: &str, ledger: &mut NativeLedger<'_>) -> Result<String, Stop> {
    ledger.reserve_bytes(text.len() as u128)?;
    let mut copy = String::new();
    copy.try_reserve_exact(text.len()).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: text.len(),
        })
    })?;
    copy.push_str(text);
    Ok(copy)
}

fn copy_source_owner(
    authority: &str,
    identity: &str,
    package_name: &str,
    ledger: &mut NativeLedger<'_>,
) -> Result<NodeOwner, Stop> {
    Ok(NodeOwner::Source(OwnerSubject::new(
        copy_text(authority, ledger)?,
        copy_text(identity, ledger)?,
        copy_text(package_name, ledger)?,
    )))
}

fn preimage_subject(
    package_name: &str,
    owner: Option<&CheckedNodeOwner>,
    declaration: Option<&filament_contract_model::CheckedDeclaration>,
    ledger: &mut NativeLedger<'_>,
) -> Result<(NodeOwner, Vec<String>), UnitTableReadFailure> {
    use UnitDefinitionRefusal::Graph;
    let Some(CheckedNodeOwner::Source {
        authority,
        identity,
    }) = owner
    else {
        return Err(Graph.into());
    };
    let declaration = declaration.ok_or(Graph)?;
    let owner = copy_source_owner(authority, identity, package_name, ledger)?;
    let mut name = Vec::new();
    reserve_items(&mut name, declaration.qualified_name.len(), ledger)?;
    for segment in &declaration.qualified_name {
        name.push(copy_text(segment, ledger)?);
    }
    Ok((owner, name))
}

fn copy_requested_id(
    id: &CheckedNodeId,
    ledger: &mut NativeLedger<'_>,
) -> Result<CheckedNodeId, Stop> {
    let mut path = Vec::new();
    reserve_items(&mut path, id.path.len(), ledger)?;
    for segment in &id.path {
        ledger.poll()?;
        path.push(segment.clone());
    }
    Ok(CheckedNodeId {
        package: id.package.clone(),
        path,
        ordinal: id.ordinal,
    })
}

/// The unit table of the source-owned units `rows` select. A selected row
/// that IR already joined to the package's nodes is
/// read; the read and the graph's admission are IR's and the source route's,
/// not a second implementation.
///
/// # Errors
///
/// [`UnitTableReadFailure::Refused`] when the rows are no unit table, and
/// [`UnitTableReadFailure::Stopped`] when `bounds` or the storage owner
/// stop the read.
#[doc(hidden)]
pub fn read_unit_table<'p>(
    package: &'p CheckedPackageV2,
    rows: &[SelectedSourceUnitRow],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UnitDefinitions<'p>, UnitTableReadFailure> {
    use UnitDefinitionRefusal::{Graph, Read, Unjoined};
    bounds.poll()?;
    require_unit_rows(package, rows.len(), bounds)?;
    if rows.is_empty() {
        return Ok(UnitDefinitions::empty_for_package(package));
    }
    let mut preparation = NativeLedger::new(bounds, storage)?;
    let mut declared = Vec::new();
    let mut requested = Vec::new();
    reserve_items(&mut declared, rows.len(), &mut preparation)?;
    reserve_items(&mut requested, rows.len(), &mut preparation)?;
    for row in rows {
        let mut selected = None;
        for node in &package.resolved_graph().nodes {
            bounds.poll()?;
            if node.node_id == row.structural_node {
                selected = Some(node);
                break;
            }
        }
        let node = selected.ok_or(Unjoined)?;
        let (Some(owner), Some(declaration)) = (node.owner.as_ref(), node.declaration.as_ref())
        else {
            return Err(Unjoined.into());
        };
        if !matches!(owner, CheckedNodeOwner::Source { authority, identity }
            if authority == &row.source_authority && identity == &row.source_identity)
            || declaration.qualified_name.len() != row.qualified_declaration.len()
        {
            return Err(Unjoined.into());
        }
        for (expected, actual) in declaration
            .qualified_name
            .iter()
            .zip(&row.qualified_declaration)
        {
            bounds.poll()?;
            if expected != actual {
                return Err(Unjoined.into());
            }
        }
        declared.push(NominalDeclarationRow {
            node: &row.structural_node,
            owner,
            declaration,
            identity: NominalIdentity::Unit(&row.unit_id),
        });
        requested.push(copy_requested_id(&row.structural_node, &mut preparation)?);
    }
    let read = package
        .read_unit_definition_bounded(&requested, &declared, bounds, storage)
        .map_err(|failure| match failure {
            NominalReadBoundedError::Stopped(stop) => UnitTableReadFailure::Stopped(stop),
            NominalReadBoundedError::Refused(refusal) => Read(refusal.code).into(),
        })?;
    let mut key = |id: &CheckedNodeId| package_key(package, id, &mut preparation);
    let mut retained = NativeLedger::new(bounds, storage)?;
    let mut dimensions = Vec::new();
    reserve_items(&mut dimensions, read.dimensions.len(), &mut retained)?;
    for dimension in &read.dimensions {
        let mut terms = Vec::new();
        reserve_items(&mut terms, dimension.terms.len(), &mut retained)?;
        for term in dimension.terms {
            let exponent = integer(&term.exponent, bounds, storage)?.ok_or(Graph)?;
            terms.push((key(&term.dimension_node_id)?, exponent));
        }
        terms.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        // A dimension no selected source owns is not in the owner selection.
        let (owner, qualified) = preimage_subject(
            package.name(),
            dimension.node.owner.as_ref(),
            dimension.node.declaration.as_ref(),
            &mut retained,
        )?;
        let preimage = if dimension.base {
            DimensionPreimage::new(owner, qualified, terms, bounds, storage)
        } else {
            DimensionPreimage::new_derived(owner, qualified, terms, bounds, storage)
        }
        .map_err(nominal)?;
        dimensions.push((preimage, key(&dimension.node.node_id)?));
    }
    let mut units = Vec::new();
    reserve_items(&mut units, read.units.len(), &mut retained)?;
    for unit in &read.units {
        let (owner, qualified) = preimage_subject(
            package.name(),
            unit.node.owner.as_ref(),
            unit.node.declaration.as_ref(),
            &mut retained,
        )?;
        let target = unit.target.map(|target| key(&target.node_id)).transpose()?;
        let scale = rational(unit.scale, bounds, storage)?.ok_or(Graph)?;
        let offset = rational(unit.offset, bounds, storage)?.ok_or(Graph)?;
        let preimage = UnitPreimage::new(
            owner,
            qualified,
            key(&unit.dimension.node_id)?,
            target,
            (&scale, &offset),
            bounds,
            storage,
        )
        .map_err(nominal)?;
        // The row's identity is a claim of the producer: it must be the key
        // the table holds the unit by, or a quantity naming it would not
        // resolve.
        let unit_key = key(&unit.node.node_id)?;
        if *unit.identity != filament_exact::UnitId::Declared(unit_key.clone()) {
            return Err(Graph.into());
        }
        units.push((preimage, unit_key));
    }
    drop(read);
    drop(requested);
    drop(declared);
    drop(preparation);
    // The owners the package selected: its locked raw sources.
    let sources = &package.lock().sources;
    let mut owners = Vec::new();
    reserve_items(&mut owners, sources.len(), &mut retained)?;
    for source in sources {
        owners.push(copy_source_owner(
            &source.authority,
            &source.identity,
            package.name(),
            &mut retained,
        )?);
    }
    let admitted = admit_read_definitions(&dimensions, &units, &owners, bounds, storage)?;
    Ok(UnitDefinitions {
        source: Some(package),
        dimensions,
        units,
        owners,
        admitted,
        _storage: Some(retained.into_lease()),
    })
}

fn reserve_preimage_subject(
    owner: &NodeOwner,
    name: &[String],
    scratch: &mut NativeLedger<'_>,
) -> Result<(), Stop> {
    scratch.reserve_bytes(owner_text_bytes(owner))?;
    scratch.reserve_bytes(name.len() as u128 * std::mem::size_of::<String>() as u128)?;
    for segment in name {
        scratch.reserve_bytes(segment.len() as u128)?;
    }
    Ok(())
}

fn admit_read_definitions(
    dimensions: &[(DimensionPreimage, NodeKey)],
    units: &[(UnitPreimage, NodeKey)],
    owners: &[NodeOwner],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UnitTable, UnitTableReadFailure> {
    let mut scratch = NativeLedger::new(bounds, storage)?;
    let mut admitted_dimensions = Vec::new();
    reserve_items(&mut admitted_dimensions, dimensions.len(), &mut scratch)?;
    for (definition, key) in dimensions {
        reserve_preimage_subject(
            definition.owner(),
            definition.qualified_declaration(),
            &mut scratch,
        )?;
        scratch.reserve_bytes(
            definition.terms().len() as u128 * std::mem::size_of::<(NodeKey, Integer)>() as u128,
        )?;
        admitted_dimensions.push((definition.checked_copy(bounds, storage)?, key.clone()));
    }
    let mut admitted_units = Vec::new();
    reserve_items(&mut admitted_units, units.len(), &mut scratch)?;
    for (definition, key) in units {
        reserve_preimage_subject(
            definition.owner(),
            definition.qualified_declaration(),
            &mut scratch,
        )?;
        admitted_units.push((definition.checked_copy(bounds, storage)?, key.clone()));
    }
    for owner in owners {
        reserve_ordered_row::<NodeOwner>(&mut scratch)?;
        scratch.reserve_bytes(owner_text_bytes(owner))?;
    }
    admit(
        admitted_dimensions,
        admitted_units,
        &OwnerSelection::new(owners.iter().cloned()),
        bounds,
        storage,
    )
}

/// Rebuild the world's graph from its admitted package definitions, then apply
/// the same equivalence classes and runtime projection as the source route.
/// Supply the root and each retained dependency exactly once. A dependency
/// view may share the original admission through a package clone. Views for
/// names outside the selected closure are ignored.
///
/// # Errors
///
/// [`UnitDefinitionRefusal::Disagreement`] when two views hold unequal unit,
/// dimension or dimension-equivalence definitions under one node key: neither
/// replaces the other. [`UnitTableReadFailure::Stopped`] when the caller's
/// `bounds` or `storage` stop the rebuild.
#[implements("FR-531-AC-62")]
#[doc(hidden)]
pub fn world_units<'p, 'v>(
    root: &'p CheckedPackageV2,
    views: impl IntoIterator<Item = (&'p CheckedPackageV2, &'v UnitDefinitions<'p>)>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedUnitWorld<'p>, UnitTableReadFailure>
where
    'p: 'v,
{
    use filament_semantic_value::unit::DimensionEquivalenceError;
    use fsl_semantics::check::EquivalenceClasses;
    use UnitDefinitionRefusal::{Disagreement, Graph, Unjoined};

    let mut census = PackageCensus::new(root, bounds, storage)?;
    let mut scratch = NativeLedger::new(bounds, storage)?;
    let mut dimensions = std::collections::BTreeMap::new();
    let mut units = std::collections::BTreeMap::new();
    let mut owners = Vec::new();
    let mut equivalences = std::collections::BTreeMap::new();
    let mut pairs = Vec::new();
    for (admitted, definitions) in views {
        let Some(admitted) = census.admit(admitted, definitions)? else {
            continue;
        };
        for (definition, key) in &definitions.dimensions {
            bounds.poll()?;
            match dimensions.get(key) {
                Some(held) if held != definition => return Err(Disagreement.into()),
                Some(_) => {}
                None => {
                    reserve_ordered_row::<(NodeKey, DimensionPreimage)>(&mut scratch)?;
                    dimensions.insert(key.clone(), definition.checked_copy(bounds, storage)?);
                }
            }
        }
        for (definition, key) in &definitions.units {
            bounds.poll()?;
            match units.get(key) {
                Some(held) if held != definition => return Err(Disagreement.into()),
                Some(_) => {}
                None => {
                    reserve_ordered_row::<(NodeKey, UnitPreimage)>(&mut scratch)?;
                    units.insert(key.clone(), definition.checked_copy(bounds, storage)?);
                }
            }
        }
        for owner in &definitions.owners {
            reserve_slot(&mut owners, &mut scratch)?;
            reserve_ordered_row::<NodeOwner>(&mut scratch)?;
            scratch.reserve_bytes(owner_text_bytes(owner))?;
            owners.push(owner.clone());
        }
        for node in &admitted.resolved_graph().nodes {
            bounds.poll()?;
            let CheckedTerm::NominalBody(body) = &node.body else {
                continue;
            };
            let Some(([first, second], ratio)) = body.dimension_equivalence_details() else {
                continue;
            };
            let ratio = rational(ratio, bounds, storage)?.ok_or(Graph)?;
            let pair = (
                equivalence_operand(admitted, first, &mut scratch)?,
                equivalence_operand(admitted, second, &mut scratch)?,
                StorageBox::admitted(ratio, bounds, storage)?,
            );
            let key = package_key(admitted, &node.node_id, &mut scratch)?;
            match equivalences.get(&key) {
                Some(held) if *held != pair => return Err(Disagreement.into()),
                Some(_) => {}
                None => {
                    reserve_ordered_row::<(NodeKey, (NodeKey, NodeKey, StorageBox<Rational>))>(
                        &mut scratch,
                    )?;
                    equivalences.insert(key, pair.clone());
                }
            }
            reserve_slot(&mut pairs, &mut scratch)?;
            pairs.push(pair);
        }
    }
    if !census.complete()? {
        return Err(Unjoined.into());
    }
    drop(census);
    let graph = admit_unit_graph(
        dimensions
            .into_iter()
            .map(|(key, definition)| (definition, key)),
        units.into_iter().map(|(key, definition)| (definition, key)),
        &OwnerSelection::new(owners),
        bounds,
        storage,
    )
    .map_err(nominal)?;
    let classes = EquivalenceClasses::from_pairs(&pairs, bounds, storage)?;
    let graph = graph
        .with_dimension_equivalences(&classes.memberships(bounds, storage)?, bounds, storage)
        .map_err(|error| match error {
            DimensionEquivalenceError::Stopped(stop) => UnitTableReadFailure::Stopped(stop),
            DimensionEquivalenceError::Refused(_) => Graph.into(),
        })?;
    Ok(AdmittedUnitWorld {
        source: root,
        table: UnitTable::declared(&graph, bounds, storage)?,
    })
}

/// The unit table of the dimension and unit nodes, admitted as the source
/// route admits its units.
///
/// # Errors
///
/// [`UnitDefinitionRefusal::Graph`] when the nodes are no unit graph, and
/// [`UnitTableReadFailure::Stopped`] when `bounds` or `storage` stop the
/// admission.
#[doc(hidden)]
pub fn admit(
    dimensions: Vec<(DimensionPreimage, NodeKey)>,
    units: Vec<(UnitPreimage, NodeKey)>,
    owners: &OwnerSelection,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UnitTable, UnitTableReadFailure> {
    let graph = admit_unit_graph(dimensions, units, owners, bounds, storage).map_err(nominal)?;
    Ok(UnitTable::declared(&graph, bounds, storage)?)
}

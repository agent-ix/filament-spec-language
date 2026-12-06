// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reader-owned protocol expression nodes projected from admitted I2 terms
//! (FR-390 "Composed roots from the reader").
//!
//! The whole package is projected once, when its reader-backed view is
//! created: every slot of every protocol node, each a tree of positions in
//! FR-383's slot-walk order, its applications paired with the admitted
//! `protocol_locations` rows of the slot's own origin. A node reads its
//! location from that row or, for a leaf, `let`, conditional or case, from its
//! own admitted node, which the wire does not carry yet (FSpec
//! FR-322-AC-310), so it reads none. Nothing here takes a location from the
//! source package.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::node::{
    Arithmetic, CaseArm, CheckedLiteral, Connective, ConnectiveOrigin, IntegerDivisionOperator,
    NodeKind, OrderedKind, RecordField, RecordSlot, Visit,
};
use filament_contract_model::{
    CheckedBodyLocation, CheckedBodyLocationOrigin, CheckedNodeId, CheckedPackageV2,
    CheckedProtocolLocation, CheckedProtocolSemanticLocation, CheckedSemanticNodeV2, CheckedTerm,
    OperationModeKind,
};
use filament_exact::{
    admit_text, ArithmeticOperator, Meter, NodeKey, OrderingOperator, ScalarLimits, TextPayload,
    Timestamp, Uuid, Value, ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{
    CheckedEquality, EqualityOperand, EqualityOperator, FieldRef, TypeEnvironment,
};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_semantics::check::wire_id::WireGraph;
use ix_trace_rs::implements;

use crate::equality_file::{EqualityWitnessRefusal, ReadEqualityRows};
use crate::introduced_binders::is_sum_identity;
use crate::wire_form::{has_form, has_tag, split_tag_form, OperationSuffix, WireForm, WireTag};

mod preparation;
mod storage;
pub use preparation::admit_exact_type_copy;
pub(crate) use preparation::caller::{
    preparation_finish, AdmissionStopped, PreparationCaller, ReaderProvision,
};
pub(crate) use preparation::compare_node_ids;
pub use storage::ReaderStorageSink;

/// One projected protocol slot: owned evaluator nodes, the admitted function
/// table its calls reach, and the frame its locals and case binders use.
/// Wire terms and producer rows stay inside fsl-package.
pub struct ReaderProtocolProjection {
    nodes: Vec<ReaderProjectedNode>,
    runtime_positions: Vec<Option<usize>>,
    functions: Vec<ReaderFunction>,
    root: usize,
    selected_function: Option<usize>,
    selected_function_node: Option<NodeKey>,
    frame_slots: usize,
    locals: BTreeMap<NodeKey, usize>,
}

impl ReaderProtocolProjection {
    /// Pair original consuming applications in wire visit order. Function
    /// bodies keep the locations selected by their own admitted body owner.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69", "FR-531-AC-71")]
    pub(crate) fn pair_use(
        &mut self,
        package: &CheckedPackageV2,
        root: &filament_contract_model::CheckedUseLocationRoot,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<(), crate::bare_term::BareUseProjectionRefusal> {
        use crate::occurrence_source::{
            admitted_use_rows, source_from_use_row, OccurrenceSourceRefusal, UsePathState,
            UseSourceRefusal,
        };
        let missing = || {
            UseSourceRefusal::Source(OccurrenceSourceRefusal::Use(
                filament_contract_model::CheckedUseLocationReadError::MissingRow,
            ))
        };
        let rows = admitted_use_rows(package, root, budget)?;
        let locus = crate::native_row::start(budget, "consuming_use_projection")?;
        let mut pending = Vec::new();
        crate::native_row::items(budget, locus, self.nodes.len())?;
        pending
            .try_reserve_exact(self.nodes.len())
            .map_err(|source| UseSourceRefusal::Allocation {
                additional: self.nodes.len() as u128,
                source,
            })?;
        crate::native_row::work(budget, locus, self.nodes.len() as u128)?;
        crate::native_row::items(budget, locus, self.nodes.len())?;
        self.runtime_positions
            .try_reserve_exact(self.nodes.len())
            .map_err(|source| UseSourceRefusal::Allocation {
                additional: self.nodes.len() as u128,
                source,
            })?;
        self.runtime_positions.resize(self.nodes.len(), None);
        let mut runtime_position = 0_usize;
        pending.push(self.root);
        let mut keys = fsl_semantics::check::wire_id::StructuralKeys::default();
        let mut path = UsePathState::new(Location::root(Origin::Expression));
        let mut visit = 0_usize;
        while let Some(position) = pending.pop() {
            crate::native_row::work(budget, locus, 1)?;
            *self
                .runtime_positions
                .get_mut(position)
                .ok_or_else(missing)? = Some(runtime_position);
            runtime_position = runtime_position
                .checked_add(1)
                .ok_or(UseSourceRefusal::SizeOverflow)?;
            for part in 0..3 {
                let node = self.nodes.get(position).ok_or_else(missing)?;
                let application = match part {
                    0 => node.absorbed.as_ref(),
                    1 => node.use_absorbed.as_ref(),
                    _ => node.term.as_ref(),
                };
                let Some(application) = application else {
                    continue;
                };
                crate::native_row::work(budget, locus, 1)?;
                let expected_visit =
                    u64::try_from(visit).map_err(|_| UseSourceRefusal::SizeOverflow)?;
                let row = rows
                    .rows()
                    .get(visit)
                    .filter(|row| row.visit == expected_visit && row.application == *application)
                    .ok_or_else(missing)?;
                let location = path.advance(&row.location, budget)?;
                if part == 2 && !node.captured_body {
                    let source = source_from_use_row(package, row, &mut keys, budget)?;
                    let target = &mut self.nodes[position];
                    target.location = Some(location);
                    target.occurrence = Some(source.occurrence);
                    target.selected_region = Some(source.region);
                }
                visit = visit.checked_add(1).ok_or(UseSourceRefusal::SizeOverflow)?;
            }
            let node = &self.nodes[position];
            let required = pending
                .len()
                .checked_add(node.children.len())
                .ok_or(UseSourceRefusal::SizeOverflow)?;
            if required > pending.capacity() {
                let target = pending
                    .capacity()
                    .checked_mul(2)
                    .map(|target| target.max(required))
                    .ok_or(UseSourceRefusal::SizeOverflow)?;
                let additional = target - pending.len();
                crate::native_row::items(budget, locus, target - pending.capacity())?;
                pending.try_reserve_exact(additional).map_err(|source| {
                    UseSourceRefusal::Allocation {
                        additional: additional as u128,
                        source,
                    }
                })?;
            }
            pending.extend(node.children.iter().rev().copied());
        }
        if visit != rows.rows().len() {
            return Err(missing().into());
        }
        Ok(())
    }

    /// Resolve runtime representations against the closed declarations. A
    /// native-authenticated reference needs no object population environment.
    /// Whether any projected value requires a runtime type absent from the
    /// supplied model environment.
    #[ix_trace_rs::implements("FR-940-AC-39")]
    pub fn has_unrepresented_types(&self, types: &TypeEnvironment) -> bool {
        self.nodes.iter().any(|node| {
            let mut pending = vec![node.value_type.clone()];
            if let NodeKind::Case { declaration, .. } | NodeKind::UnionValue { declaration, .. } =
                &node.kind
            {
                pending.push(ValueType::Composite(declaration.clone()));
            }
            let mut visited = BTreeSet::new();
            while let Some(value_type) = pending.pop() {
                if types.runtime_type(&value_type).is_none() {
                    return true;
                }
                match &value_type {
                    ValueType::Option(payload) => pending.push((**payload).clone()),
                    ValueType::Collection(collection) => pending.push(collection.element().clone()),
                    ValueType::Map(map) => pending.push(map.values().clone()),
                    ValueType::Composite(key) if visited.insert(key.clone()) => {
                        let Some(declaration) = types.composite(key.clone()) else {
                            return true;
                        };
                        match declaration.shape() {
                            filament_semantic_value::declaration::CompositeShape::Record(
                                fields,
                            ) => {
                                pending
                                    .extend(fields.iter().map(|field| field.value_type().clone()));
                            }
                            filament_semantic_value::declaration::CompositeShape::Tuple(
                                positions,
                            ) => {
                                pending.extend(positions.iter().cloned());
                            }
                            filament_semantic_value::declaration::CompositeShape::Union(
                                members,
                            ) => {
                                pending.extend(
                                    members
                                        .iter()
                                        .flat_map(|member| member.positions().iter().cloned()),
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
            false
        })
    }

    /// Index of the selected root node.
    pub fn root(&self) -> usize {
        self.root
    }

    /// The exact node kind at an arena index.
    pub fn kind(&self, index: usize) -> Option<&NodeKind<usize, CheckedLiteral>> {
        self.nodes.get(index).map(|node| &node.kind)
    }

    /// The declaration key of the alias the source wrote as the type argument
    /// of the application at `index`, when it wrote one.
    pub fn type_argument(&self, index: usize) -> Option<&str> {
        self.nodes.get(index)?.type_argument.as_deref()
    }

    /// The selected exact type of an arena node.
    pub fn value_type(&self, index: usize) -> Option<&ValueType> {
        self.nodes.get(index).map(|node| &node.value_type)
    }

    /// The admitted location of an arena node: its paired
    /// `protocol_locations` row for a slot-walk application, `None` where
    /// the admitted wire carries none for it (FR-390, FSpec FR-322-AC-310).
    pub fn location(&self, index: usize) -> Option<&Location> {
        self.nodes
            .get(index)
            .and_then(|node| node.location.as_ref())
    }

    /// A position in this projection's actual root operand traversal. This is
    /// only a runtime decision coordinate; it carries no source attribution
    /// and does not enter called function bodies.
    #[implements("FR-531-AC-71")]
    pub fn runtime_position(&self, index: usize) -> Option<usize> {
        self.runtime_positions.get(index).copied().flatten()
    }

    /// The structural key of the node at an arena index.
    pub fn node_key(&self, index: usize) -> Option<&NodeKey> {
        self.nodes.get(index).and_then(|node| node.key.as_ref())
    }

    /// Each application a function body's admitted `body_locations` rows
    /// locate: its location and the occurrence its row binds (FSpec FR-322).
    pub fn located_applications(
        &self,
    ) -> impl Iterator<
        Item = (
            &Location,
            &filament_semantic_value::provenance::OccurrenceKey,
        ),
    > {
        self.nodes
            .iter()
            .filter(|node| node.captured_body)
            .filter_map(|node| Some((node.location.as_ref()?, node.occurrence.as_ref()?)))
    }

    /// The occurrence bound to this walk position by its captured location
    /// row, or its unique admitted expression occurrence when no row applies.
    pub fn occurrence(
        &self,
        index: usize,
    ) -> Option<&filament_semantic_value::provenance::OccurrenceKey> {
        self.nodes
            .get(index)
            .and_then(|node| node.occurrence.as_ref())
    }

    /// Resolve a captured semantic location through its actual occurrence
    /// and the owning admitted package. Equal locations with unequal source
    /// attributions are ambiguous; a structural match never chooses a site.
    pub fn source_at_location(
        &self,
        package: &crate::BarePackage<'_>,
        location: &Location,
    ) -> Result<
        Option<fsl_foundation::source::provenance::SourceRegion>,
        crate::occurrence_source::OccurrenceSourceRefusal,
    > {
        self.resolve_source_at_location(package, location, None)
    }

    /// Resolve root expression regions only within the selected declaration.
    /// Captured function-body rows retain their own admitted source identity.
    pub fn source_at_location_within(
        &self,
        package: &crate::BarePackage<'_>,
        location: &Location,
        declaration: &fsl_foundation::source::provenance::SourceRegion,
    ) -> Result<
        Option<fsl_foundation::source::provenance::SourceRegion>,
        crate::occurrence_source::OccurrenceSourceRefusal,
    > {
        self.resolve_source_at_location(package, location, Some(declaration))
    }

    fn resolve_source_at_location(
        &self,
        package: &crate::BarePackage<'_>,
        location: &Location,
        declaration: Option<&fsl_foundation::source::provenance::SourceRegion>,
    ) -> Result<
        Option<fsl_foundation::source::provenance::SourceRegion>,
        crate::occurrence_source::OccurrenceSourceRefusal,
    > {
        let mut selected = None;
        for node in self
            .nodes
            .iter()
            .filter(|node| node.location.as_ref() == Some(location))
        {
            if let Some(region) = &node.selected_region {
                if selected.as_ref().is_some_and(|previous| previous != region) {
                    return Err(crate::occurrence_source::OccurrenceSourceRefusal::AmbiguousRegion);
                }
                selected = Some(region.clone());
                continue;
            }
            let Some(application) = &node.term else {
                continue;
            };
            let owner = if application.package.as_ref() == package.package().name() {
                package
            } else {
                package
                    .dependency_views()
                    .iter()
                    .find(|view| view.package().name() == application.package.as_ref())
                    .ok_or(crate::occurrence_source::OccurrenceSourceRefusal::UnknownNode)?
            };
            let admitted = owner
                .package()
                .resolved_graph()
                .nodes
                .iter()
                .find(|candidate| candidate.node_id == *application)
                .ok_or(crate::occurrence_source::OccurrenceSourceRefusal::UnknownNode)?;
            if let Some(declaration) = declaration.filter(|_| !node.captured_body) {
                let mut found = false;
                for row in owner.package().source_map().iter().filter(|row| {
                    row.node_id == *application
                        && row.role == filament_contract_model::CheckedOccurrenceRole::Expression
                }) {
                    for region in &row.regions {
                        let region = crate::checked_v2::source_region(region).map_err(|_| {
                            crate::occurrence_source::OccurrenceSourceRefusal::MissingRegion
                        })?;
                        if region.source() != declaration.source()
                            || region.start() < declaration.start()
                            || region.end() > declaration.end()
                        {
                            continue;
                        }
                        found = true;
                        if selected
                            .as_ref()
                            .is_some_and(|previous| previous != &region)
                        {
                            return Err(
                                crate::occurrence_source::OccurrenceSourceRefusal::AmbiguousRegion,
                            );
                        }
                        selected = Some(region);
                    }
                }
                if !found {
                    return Err(crate::occurrence_source::OccurrenceSourceRefusal::MissingRegion);
                }
                continue;
            }
            let occurrence = node
                .occurrence
                .as_ref()
                .ok_or(crate::occurrence_source::OccurrenceSourceRefusal::UnknownOccurrence)?;
            let admitted_occurrence = admitted
                .occurrences
                .iter()
                .find(|candidate| {
                    candidate.ordinal == occurrence.origin().ordinal()
                        && crate::checked_v2::role_spelling(&candidate.role)
                            == occurrence.origin().role().as_str()
                })
                .ok_or(crate::occurrence_source::OccurrenceSourceRefusal::UnknownOccurrence)?;
            let region = crate::occurrence_source::occurrence_source(
                owner.package(),
                application,
                admitted_occurrence,
                None,
            )?
            .region;
            if selected
                .as_ref()
                .is_some_and(|previous| previous != &region)
            {
                return Err(crate::occurrence_source::OccurrenceSourceRefusal::AmbiguousRegion);
            }
            selected = Some(region);
        }
        Ok(selected)
    }

    /// Ordered child node indices.
    pub fn children(&self, index: usize) -> Option<&[usize]> {
        self.nodes.get(index).map(|node| node.children.as_slice())
    }

    /// Function table entry for a checked call.
    pub fn function(&self, index: usize) -> Option<ReaderProtocolFunction<'_>> {
        let function = self.functions.get(index)?;
        Some(ReaderProtocolFunction {
            name: &function.name,
            node: &function.key,
            body: function.body,
            body_location: function.body_location.as_ref(),
            slots: function.slots,
            parameters: &function.parameters,
            result_type: function.result_type.as_ref()?,
        })
    }

    /// The selected entry function when this projection was built for a
    /// top-level function call. Protocol-slot projections have no selected
    /// entry function.
    pub fn selected_function(&self) -> Option<ReaderProtocolFunction<'_>> {
        self.function(self.selected_function?)
    }

    /// Structural key of the selected top-level function, when present.
    pub fn selected_function_node(&self) -> Option<&NodeKey> {
        self.selected_function_node.as_ref()
    }

    /// The number of frame slots the slot's root context uses: its binders
    /// and the binders of every `case` it holds outside a function.
    pub fn frame_slots(&self) -> usize {
        self.frame_slots
    }

    /// Locate every node of the root context under `owner`, by its
    /// child-index path from the root: a clause term is checked as its own
    /// expression rooted at the term, owned by its clause site (FR-337), so
    /// this is the location the source route's checked term gives each node.
    /// A node reached twice keeps the location of its first walk position.
    fn locate_under(&mut self, owner: Origin) {
        self.locate_from(self.root, owner);
    }

    /// Name the expression occurrence of each node that structurally equal
    /// expressions of several clauses share, by the clause that owns this
    /// projection: the one occurrence whose `source_map` region lies inside
    /// `declaration`, the clause's own declaration region. A node with no
    /// such occurrence, or with more than one, keeps none. The source map is
    /// read once, not once per node.
    #[implements("FR-1039-AC-14")]
    pub(crate) fn select_occurrences_within(
        &mut self,
        source_map: &[filament_contract_model::CheckedSourceMapEntry],
        declaration: &filament_contract_model::CheckedSourceRegion,
    ) {
        let mut inside: BTreeMap<
            &CheckedNodeId,
            Vec<&filament_contract_model::CheckedSourceMapEntry>,
        > = BTreeMap::new();
        for entry in source_map {
            if entry.role == filament_contract_model::CheckedOccurrenceRole::Expression
                && entry.regions.iter().any(|region| {
                    region.source == declaration.source
                        && region.start >= declaration.start
                        && region.end <= declaration.end
                })
            {
                inside.entry(&entry.node_id).or_default().push(entry);
            }
        }
        for node in &mut self.nodes {
            if node.occurrence.is_some() || node.captured_body {
                continue;
            }
            let (Some(application), Some(key)) = (&node.term, &node.key) else {
                continue;
            };
            if let Some([only]) = inside.get(application).map(Vec::as_slice) {
                node.occurrence = Some(filament_semantic_value::provenance::OccurrenceKey::new(
                    key.clone(),
                    filament_exact::Origin::new(
                        filament_exact::Role::new(crate::checked_v2::role_spelling(&only.role)),
                        only.ordinal,
                    ),
                ));
            }
        }
    }

    /// Locate each term of every function body from the admitted
    /// `body_locations` rows of its function (FSpec FR-322): visit `k` of an
    /// application in the body's walk takes the application's row `k` of the
    /// function, in (occurrence, `term_ordinal`) order. A node the wire
    /// carries no row for keeps no location, and the evaluator faults rather
    /// than invent one (FR-390).
    #[implements("FR-531-AC-38", "FR-531-AC-39", "FR-940-AC-30")]
    fn locate_function_bodies(&mut self, admitted: &CheckedPackageV2) -> Result<(), InternalFault> {
        let Some(data) = admitted.checked_term_data() else {
            return Ok(());
        };
        let has_rows: BTreeSet<CheckedNodeId> = data
            .body_locations
            .iter()
            .map(|row| {
                let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &row.location.origin;
                function.clone()
            })
            .collect();
        let mut body_roots = BTreeMap::new();
        for row in &data.body_locations {
            let CheckedBodyLocationOrigin::FunctionBody {
                function,
                name,
                index,
            } = &row.location.origin;
            let index = usize::try_from(*index).map_err(|_| fault("body-index-fits"))?;
            let root = Location::at(
                Origin::Body {
                    function: name.to_string(),
                    index,
                },
                &[],
            );
            if body_roots
                .insert(function.clone(), root.clone())
                .is_some_and(|previous| previous != root)
            {
                return Err(fault("function-body-origin-is-consistent"));
            }
        }
        for function in &mut self.functions {
            if let Some(root) = body_roots.get(&function.node) {
                function.body_location = Some(root.clone());
            }
        }
        let mut rows: BTreeMap<CheckedNodeId, BTreeMap<CheckedNodeId, Vec<CapturedBodyLocation>>> =
            BTreeMap::new();
        for projected in &self.functions {
            let function = &projected.node;
            if !has_rows.contains(function) {
                continue;
            }
            let work_limit = body_location_allowance(admitted, function)
                .ok_or_else(|| fault("body-location-reconstruction-size-fits"))?;
            rows.insert(
                function.clone(),
                reconstructed_body_locations(admitted, function, work_limit)?,
            );
        }
        let mut located = Vec::new();
        for function in &self.functions {
            let Some(applications) = rows.get(&function.node) else {
                continue;
            };
            let mut seen: BTreeMap<&CheckedNodeId, usize> = BTreeMap::new();
            for position in walk_following(&self.nodes, function.body, |node| node.body_walk_node) {
                let Some(node) = self.nodes.get(position) else {
                    continue;
                };
                for application in node.terms() {
                    let visit = seen.entry(application).or_default();
                    let row = applications
                        .get(application)
                        .and_then(|group| group.get(*visit));
                    *visit += 1;
                    if node.term.as_ref() == Some(application) {
                        let captured =
                            row.ok_or_else(|| fault("projected-body-term-has-captured-location"))?;
                        let key = node
                            .key
                            .as_ref()
                            .ok_or_else(|| fault("captured-body-application-has-admitted-key"))?;
                        let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
                            key.clone(),
                            filament_exact::Origin::new(
                                filament_exact::Role::new(crate::checked_v2::role_spelling(
                                    &captured.occurrence.role,
                                )),
                                captured.occurrence.ordinal,
                            ),
                        );
                        located.push((position, captured.location.clone(), occurrence));
                    }
                }
            }
        }
        for (position, location, occurrence) in located {
            if let Some(node) = self.nodes.get_mut(position) {
                node.location = Some(location);
                node.occurrence = Some(occurrence);
                node.captured_body = true;
            }
        }
        // A `let`, conditional or `case` is no term and has no row (FSpec
        // FR-322), so one the author wrote stays unlocated: an evaluator never
        // invents a location. The checker locates the `let` it synthesizes
        // for an IEEE ordering at its body's position, so that node takes its
        // last child's location, children first.
        for function in &self.functions {
            if !has_rows.contains(&function.node) {
                continue;
            }
            for position in walk_following(&self.nodes, function.body, |node| node.body_walk_node)
                .into_iter()
                .rev()
            {
                let Some(node) = self.nodes.get(position) else {
                    continue;
                };
                if node.location.is_some()
                    || !matches!(
                        &node.kind,
                        NodeKind::Let { name, .. } if crate::introduced_binders::is_ieee_operand(name)
                    )
                {
                    continue;
                }
                let inherited = node
                    .children
                    .last()
                    .and_then(|child| self.nodes.get(*child))
                    .and_then(|child| child.location.clone());
                if let Some(node) = self.nodes.get_mut(position) {
                    node.location = inherited;
                }
            }
        }
        Ok(())
    }

    fn locate_from(&mut self, root: usize, owner: Origin) {
        let mut pending = vec![(root, Location::root(owner))];
        while let Some((index, location)) = pending.pop() {
            let Some(node) = self.nodes.get_mut(index) else {
                continue;
            };
            if node.location.is_some() {
                continue;
            }
            let children = node.children.clone();
            let coerced = matches!(node.kind, NodeKind::Coerce(..));
            node.location = Some(location.clone());
            if coerced {
                // The checker locates an implicit coercion at its operand's
                // position, so the operand shares the coercion's location.
                pending.extend(children.into_iter().map(|child| (child, location.clone())));
                continue;
            }
            pending.extend(
                children
                    .into_iter()
                    .enumerate()
                    .rev()
                    .map(|(position, child)| (child, location.child(position))),
            );
        }
    }

    /// The location of every node of the root context a `pre(..)` reads
    /// (FR-104): each node below a `Pre` node, which observes the pre
    /// snapshot. Empty for a projection with no location.
    pub fn pre_read_locations(&self) -> Vec<Location> {
        let mut found = Vec::new();
        let mut pending = vec![(self.root, false)];
        let mut seen = BTreeSet::new();
        while let Some((index, under_pre)) = pending.pop() {
            if !seen.insert((index, under_pre)) {
                continue;
            }
            let Some(node) = self.nodes.get(index) else {
                continue;
            };
            if under_pre {
                found.extend(node.location.clone());
            }
            let below = under_pre || matches!(node.kind, NodeKind::Pre(_));
            pending.extend(node.children.iter().map(|child| (*child, below)));
        }
        found
    }

    /// The local slot a supplied binder is read through.
    pub fn local_slot(&self, binder: &NodeKey) -> Option<usize> {
        self.locals.get(binder).copied()
    }

    /// Whether any projected expression reads a local parameter slot.
    pub fn reads_local(&self, slot: usize) -> bool {
        self.nodes
            .iter()
            .any(|node| matches!(node.kind, NodeKind::Local(read) if read == slot))
    }

    /// Join a projected HP-1 read to its admitted symbolic execution owner.
    pub(crate) fn model_relation_components(
        &self,
        symbolic: &[crate::model_relation_form::ModelRelationRead],
    ) -> Option<BTreeMap<Location, usize>> {
        let mut reads = BTreeMap::new();
        for index in walk(&self.nodes, self.root) {
            let node = self.nodes.get(index)?;
            if !matches!(
                node.kind,
                NodeKind::Attribute { .. } | NodeKind::Navigate { .. }
            ) {
                continue;
            }
            let term = node.term.as_ref()?;
            let owners: BTreeSet<_> = symbolic
                .iter()
                .filter(|read| &read.node == term)
                .map(|read| read.execution)
                .collect();
            if owners.len() != 1 {
                return None;
            }
            reads.insert(node.location.clone()?, *owners.first()?);
        }
        Some(reads)
    }

    /// The location of each application position of the slot's walk, in
    /// walk order (FR-383).
    #[cfg(test)]
    pub(crate) fn term_locations(&self) -> Vec<Option<&Location>> {
        walk(&self.nodes, self.root)
            .into_iter()
            .filter_map(|index| self.nodes.get(index))
            .filter(|node| node.term.is_some())
            .map(|node| node.location.as_ref())
            .collect()
    }
}

/// One admitted pure function available to a projected protocol expression.
pub struct ReaderProtocolFunction<'a> {
    /// Function name used by evaluator diagnostics.
    pub name: &'a str,
    /// Structural identity of the admitted function declaration.
    pub node: &'a NodeKey,
    /// Function body node index.
    pub body: usize,
    /// Body-root location reconstructed from admitted body-origin metadata,
    /// when this function has at least one body-location row. This supports
    /// top-level call accounting when the root is a control form without its
    /// own term-location row.
    pub body_location: Option<&'a Location>,
    /// Number of checked parameter slots.
    pub slots: usize,
    /// The checked parameters, in declaration order.
    pub parameters: &'a [ReaderProtocolParameter],
    /// The checked result type.
    pub result_type: &'a ValueType,
}

/// One checked parameter of a reader-projected pure function.
pub struct ReaderProtocolParameter {
    /// Parameter name admitted from its declaration.
    pub name: String,
    /// Structural key of the parameter declaration.
    pub node: NodeKey,
    /// Parameter type admitted from its checked type node.
    pub value_type: ValueType,
}

/// The projection of one slot, or why it has none.
pub enum ReaderSlot {
    /// The slot's admitted expression projected to evaluator nodes.
    Projected(ReaderProtocolProjection),
    /// An admitted form or operation without a projection (FR-390
    /// "Typed projection admission"), a typed refusal of this slot.
    Unsupported(UnsupportedView),
    /// The admitted package broke a projection invariant.
    Fault(InternalFault),
}

/// Every protocol slot of one reader-backed package, keyed by the slot's root
/// node and its type-declaration origin name (FR-383's site name).
pub struct ReaderProtocolSlots {
    slots: BTreeMap<(NodeKey, String), ReaderSlot>,
}

impl ReaderProtocolSlots {
    /// The projection of the slot rooted at `root` under `origin`.
    pub(crate) fn slot(&self, root: &NodeKey, origin: &str) -> Option<&ReaderSlot> {
        self.slots.get(&(root.clone(), origin.to_owned()))
    }

    /// The slot projection under `origin`, whatever its root.
    #[cfg(test)]
    pub(crate) fn slot_named(&self, origin: &str) -> Option<&ReaderSlot> {
        self.slots
            .iter()
            .find(|((_, name), _)| name == origin)
            .map(|(_, slot)| slot)
    }
}

/// FR-390's typed unsupported view: the catalog pair
/// `unknown_required_feature`/`unsupported-feature`, the owning package, a
/// typed locus and one typed reason.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsupportedView {
    package: String,
    locus: ViewLocus,
    reason: UnsupportedReason,
}

impl UnsupportedView {
    /// A binder type with no kernel representation, at its node.
    pub(crate) fn missing_type(package: &str, key: NodeKey) -> Self {
        Self {
            package: package.to_owned(),
            locus: ViewLocus::node(key),
            reason: UnsupportedReason::MissingTypeRepresentation,
        }
    }

    /// A witness refusal (FR-390, FR-531): the package-scoped locus, no node
    /// key and no location, because producer-row validity is a property of
    /// the package.
    pub(crate) fn witness(package: &str, reason: UnsupportedReason) -> Self {
        Self {
            package: package.to_owned(),
            locus: ViewLocus::Package,
            reason,
        }
    }

    /// The order view creation reports the first unsupported projection by
    /// (FR-390-AC-67): ascending package identity, then locus (`Package`
    /// before `Node`), then ascending node key, then FR-390's reason order. A
    /// location reason breaks its own tie as FR-390-AC-33..38 state: a visit
    /// without its row before a row without its visit, then the unpaired
    /// index.
    pub(crate) fn order(&self) -> (&str, u8, Option<&NodeKey>, u8, bool, usize) {
        let (surplus_rows, index) = match &self.reason {
            UnsupportedReason::MissingLocationProjection(missing) => {
                (missing.rows > missing.visits, missing.index)
            }
            _ => (false, 0),
        };
        (
            &self.package,
            u8::from(matches!(self.locus, ViewLocus::Node { .. })),
            self.locus.key(),
            self.reason.rank(),
            surplus_rows,
            index,
        )
    }

    /// The catalog code and cause every unsupported view carries.
    pub fn catalog(&self) -> (&'static str, &'static str) {
        ("unknown_required_feature", "unsupported-feature")
    }

    /// The owning package identity.
    pub fn package(&self) -> &str {
        &self.package
    }

    /// Where the unsupported projection is.
    pub fn locus(&self) -> &ViewLocus {
        &self.locus
    }

    /// Why the projection is unsupported.
    pub fn reason(&self) -> &UnsupportedReason {
        &self.reason
    }
}

/// The locus of an [`UnsupportedView`] (FR-390 "Typed projection admission").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ViewLocus {
    /// The package as a whole, with no node key and no location: the locus of
    /// every witness refusal, because producer-row validity is package-scoped.
    Package,
    /// The affected admitted node and its own admitted location (`None` where
    /// the wire carries none for it).
    Node {
        /// The node's structural key.
        key: NodeKey,
        /// The node's own admitted location.
        location: Option<Location>,
    },
}

impl ViewLocus {
    /// The affected node's structural key; `None` at the `Package` locus.
    pub fn key(&self) -> Option<&NodeKey> {
        match self {
            Self::Package => None,
            Self::Node { key, .. } => Some(key),
        }
    }

    /// The affected node's admitted location; `None` at the `Package` locus
    /// and where the wire carries none.
    pub fn location(&self) -> Option<&Location> {
        match self {
            Self::Package => None,
            Self::Node { location, .. } => location.as_ref(),
        }
    }

    fn node(key: NodeKey) -> Self {
        Self::Node {
            key,
            location: None,
        }
    }
}

/// The typed reason of an [`UnsupportedView`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UnsupportedReason {
    /// An admitted type without a kernel representation.
    MissingTypeRepresentation,
    /// An admitted literal without a kernel value.
    MissingLiteralProjection,
    /// An admitted expression form or operation without a `NodeKind`.
    MissingOperationProjection {
        /// The operation identity, or the node's tag and form.
        operation: String,
    },
    /// A slot-walk visit without its `protocol_locations` row, or a row
    /// without its visit.
    MissingLocationProjection(Box<MissingLocation>),
    /// The identity rows of a bytes-only supply are absent (FR-531).
    MissingIdentityWitness,
    /// The identity rows name no identity the package admits (FR-531).
    UnknownIdentityWitness,
    /// The identity rows were produced for another package (FR-531).
    ForeignIdentityWitness,
    /// A slot reaches an equality application and the supply holds no
    /// equality rows (FR-531 "The equality file").
    MissingEqualityWitness,
    /// The equality rows join to no equality application the slot reaches.
    UnknownEqualityWitness,
    /// The equality rows were produced for another package.
    ForeignEqualityWitness,
}

impl UnsupportedReason {
    /// The reason's stable name; an operation reason carries its identity.
    pub fn name(&self) -> String {
        match self {
            Self::MissingTypeRepresentation => "missing-type-representation".to_owned(),
            Self::MissingLiteralProjection => "missing-literal-projection".to_owned(),
            Self::MissingOperationProjection { operation } => {
                format!("missing-operation-projection:{operation}")
            }
            Self::MissingLocationProjection(_) => "missing-location-projection".to_owned(),
            Self::MissingIdentityWitness => "missing-identity-witness".to_owned(),
            Self::UnknownIdentityWitness => "unknown-identity-witness".to_owned(),
            Self::ForeignIdentityWitness => "foreign-identity-witness".to_owned(),
            Self::MissingEqualityWitness => "missing-equality-witness".to_owned(),
            Self::UnknownEqualityWitness => "unknown-equality-witness".to_owned(),
            Self::ForeignEqualityWitness => "foreign-equality-witness".to_owned(),
        }
    }

    /// The position of this reason in FR-390's reason order, the last key of
    /// the order view creation reports the first unsupported projection by.
    fn rank(&self) -> u8 {
        match self {
            Self::MissingTypeRepresentation => 0,
            Self::MissingIdentityWitness => 1,
            Self::UnknownIdentityWitness => 2,
            Self::ForeignIdentityWitness => 3,
            Self::MissingEqualityWitness => 4,
            Self::UnknownEqualityWitness => 5,
            Self::ForeignEqualityWitness => 6,
            Self::MissingLiteralProjection => 7,
            Self::MissingOperationProjection { .. } => 8,
            Self::MissingLocationProjection(_) => 9,
        }
    }
}

impl From<crate::bare::IdentityWitnessRefusal> for UnsupportedReason {
    fn from(refusal: crate::bare::IdentityWitnessRefusal) -> Self {
        use crate::bare::IdentityWitnessRefusal as Refusal;
        match refusal {
            Refusal::Missing => Self::MissingIdentityWitness,
            Refusal::Unknown => Self::UnknownIdentityWitness,
            Refusal::Foreign => Self::ForeignIdentityWitness,
        }
    }
}

impl From<EqualityWitnessRefusal> for UnsupportedReason {
    fn from(refusal: EqualityWitnessRefusal) -> Self {
        match refusal {
            EqualityWitnessRefusal::Missing => Self::MissingEqualityWitness,
            EqualityWitnessRefusal::Unknown => Self::UnknownEqualityWitness,
            EqualityWitnessRefusal::Foreign => Self::ForeignEqualityWitness,
        }
    }
}

/// The evidence of a [`UnsupportedReason::MissingLocationProjection`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MissingLocation {
    /// The slot's type-declaration origin name.
    pub origin: String,
    /// The application's structural key.
    pub application: NodeKey,
    /// The unpaired visit number, or the unpaired row's index among the
    /// application's rows of this origin.
    pub index: usize,
    /// The application's rows of this origin.
    pub rows: usize,
    /// The application's visits in this slot's walk.
    pub visits: usize,
    /// The producer-defect classification, `invalid_package`/`invalid-value`.
    pub defect: (&'static str, &'static str),
    /// `/checked_term_data/protocol_locations/<index>/location/origin` of the
    /// origin's first row for the application, or
    /// `/checked_term_data/protocol_locations` when it has none.
    pub pointer: String,
}

/// Why view creation refused the whole package.
pub(crate) enum PackageRefusal {
    Unsupported(UnsupportedView),
    Fault(InternalFault),
    Exhausted(crate::NativeJoinFailure),
}

/// One slot to project: its root, origin name and binders in local-slot order.
pub(crate) struct SlotRequest {
    pub(crate) root: NodeKey,
    pub(crate) origin: String,
    pub(crate) binders: Vec<NodeKey>,
    /// The checker binders in scope that no local slot holds: a term that reads
    /// only some of its clause's binders is given slots for those alone, while
    /// the checker numbers an introduced binder's level after every binder of
    /// the clause.
    pub(crate) level_offset: usize,
}

/// Project every slot of `admitted`, over the selected `identities` the view
/// entry joined once under the pass's native budget, and pair each projected slot's walk with
/// its origin's `protocol_locations` rows (FR-390 view creation).
pub(crate) fn project_package(
    admitted: &CheckedPackageV2,
    emission: &crate::Emission,
    package: &str,
    requests: Vec<SlotRequest>,
    identities: filament_contract_model::SelectedExactIdentities,
    dependencies: &[(&CheckedPackageV2, &crate::Emission)],
    budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<ReaderProtocolSlots, PackageRefusal> {
    use crate::checked_v2::EvaluationWitnessSupplier;
    let mut index = source_index(admitted, emission, identities, budget)?;
    for (admitted, emission) in dependencies {
        let supplied = crate::checked_v2::SourceWitnessSupplier::new(emission)
            .supply(admitted, budget)
            .map_err(|failure| match failure {
                crate::checked_v2::WitnessSupplyFailure::Exhausted(native) => {
                    PackageRefusal::Exhausted((*native).into())
                }
                crate::checked_v2::WitnessSupplyFailure::Rows(rows) => {
                    PackageRefusal::Exhausted(rows.into())
                }
                crate::checked_v2::WitnessSupplyFailure::Fault => {
                    PackageRefusal::Fault(fault("dependency-emission-witness-is-admitted"))
                }
            })?;
        let identities = supplied
            .identities
            .ok_or_else(|| {
                PackageRefusal::Fault(fault("dependency-emission-holds-identity-witness"))
            })?
            .validate_and_rebind(admitted, budget)
            .map_err(|error| PackageRefusal::Exhausted(error.into()))?;
        index
            .dependencies
            .push(source_index(admitted, emission, identities, budget)?);
    }
    project_index(&index, admitted, package, requests)
}

fn source_index<'wire>(
    admitted: &'wire CheckedPackageV2,
    emission: &crate::Emission,
    identities: filament_contract_model::SelectedExactIdentities,
    budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<WireIndex<'wire>, PackageRefusal> {
    let mut projections = BTreeMap::new();
    for node in &admitted.resolved_graph().nodes {
        let projection = admitted.project_exact_type(&node.node_id, &identities, budget);
        if let Err(denial) = &projection {
            if fsl_semantics::model::intake::is_native_budget_denial(denial) {
                return Err(PackageRefusal::Exhausted(denial.clone().into()));
            }
        }
        projections.insert(node.node_id.clone(), projection);
    }
    let equality =
        admit_equality_decisions(admitted, ProjectionSource::Source { emission }, budget)
            .map_err(PackageRefusal::Exhausted)?;
    WireIndex::new(
        std::borrow::Cow::Owned(equality),
        std::borrow::Cow::Owned(identities),
        admitted,
        std::borrow::Cow::Owned(projections),
    )
    .map_err(PackageRefusal::Fault)
}

fn project_index(
    index: &WireIndex<'_>,
    admitted: &CheckedPackageV2,
    package: &str,
    requests: Vec<SlotRequest>,
) -> Result<ReaderProtocolSlots, PackageRefusal> {
    let rows = OriginRows::new(admitted);
    let mut slots = BTreeMap::new();
    let mut refusal: Option<UnsupportedView> = None;
    for request in requests {
        let slot = match index.project_slot(&request) {
            Ok(mut projection) => {
                let found = rows.pair(&mut projection, &request.origin, package, index)?;
                refusal = first_refusal(refusal, found);
                ReaderSlot::Projected(projection)
            }
            Err(BuildError::Unsupported { reason, node }) => {
                let unsupported = UnsupportedView {
                    package: package.to_owned(),
                    locus: ViewLocus::node(index.key(&node).map_err(PackageRefusal::Fault)?),
                    reason,
                };
                refusal = first_refusal(refusal, Some(unsupported.clone()));
                ReaderSlot::Unsupported(unsupported)
            }
            Err(BuildError::Fault(fault)) => return Err(PackageRefusal::Fault(fault)),
            Err(BuildError::Equality(_)) => {
                return Err(PackageRefusal::Fault(self::fault(
                    "source-route-equality-has-producer-rows",
                )));
            }
            Err(BuildError::Suspended) => {
                return Err(PackageRefusal::Fault(self::fault(
                    "reader-projection-resolves-its-suspensions",
                )));
            }
        };
        slots.insert((request.root, request.origin), slot);
    }
    match refusal {
        Some(view) => Err(PackageRefusal::Unsupported(view)),
        None => Ok(ReaderProtocolSlots { slots }),
    }
}

/// Whether `identity` names one of the equality operations whose decision
/// the equality rows carry.
#[implements("FR-940-AC-70", "FSpec-FR-322-AC-481")]
fn is_equality_identity(identity: &str) -> bool {
    matches!(
        identity,
        "filament.op.string.eq"
            | "filament.op.string.ne"
            | "filament.op.bytes.eq"
            | "filament.op.bytes.ne"
            | "filament.op.json_object.eq"
            | "filament.op.json_object.ne"
            | "filament.op.uuid.eq"
            | "filament.op.uuid.ne"
            | "filament.op.timestamp.eq"
            | "filament.op.timestamp.ne"
            | "filament.op.boolean.eq"
            | "filament.op.boolean.ne"
            | "filament.op.integer.eq"
            | "filament.op.integer.ne"
            | "filament.op.rational.eq"
            | "filament.op.rational.ne"
            | "filament.op.decimal.eq"
            | "filament.op.decimal.ne"
            | "filament.op.enum.eq"
            | "filament.op.enum.ne"
            | "filament.op.quantity.eq"
            | "filament.op.quantity.ne"
            | "filament.op.reference.eq"
            | "filament.op.reference.ne"
            | "filament.op.step_identity.eq"
            | "filament.op.step_identity.ne"
            | "filament.op.clock_reference.eq"
            | "filament.op.clock_reference.ne"
            | "filament.op.structural.eq"
            | "filament.op.structural.ne"
    )
}

/// The refusal FR-390 reports: the first by [`UnsupportedView::order`], never
/// the walk order that found it.
fn first_refusal(
    current: Option<UnsupportedView>,
    found: Option<UnsupportedView>,
) -> Option<UnsupportedView> {
    match (current, found) {
        (Some(left), Some(right)) => Some(if right.order() < left.order() {
            right
        } else {
            left
        }),
        (left, right) => left.or(right),
    }
}

enum BuildError {
    Unsupported {
        reason: UnsupportedReason,
        node: CheckedNodeId,
    },
    /// The bytes route holds no admitted equality decision for an
    /// application (FR-531 "The equality file").
    Equality(EqualityWitnessRefusal),
    Fault(InternalFault),
    /// The node being projected reads a child [`ReaderBuilder::project_tree`]
    /// has not projected yet; the walk projects the child first and then the
    /// node again. It never leaves the walk.
    Suspended,
}

impl From<InternalFault> for BuildError {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

fn unsupported_operation(node: &CheckedNodeId, operation: impl Into<String>) -> BuildError {
    BuildError::Unsupported {
        reason: UnsupportedReason::MissingOperationProjection {
            operation: operation.into(),
        },
        node: node.clone(),
    }
}

/// The admitted package's nodes indexed by id and key, built once per view.
type ExactProjections = BTreeMap<
    CheckedNodeId,
    Result<
        filament_contract_model::ExactTypeProjection,
        filament_contract_model::ExactTypeProjectionError,
    >,
>;

/// Equality decisions admitted once under the caller's shared native allowance.
pub(crate) type EqualityDecisions = BTreeMap<
    CheckedNodeId,
    Result<filament_semantic_value::declaration::AdmittedEqualityDecision, EqualityWitnessRefusal>,
>;

pub(crate) fn admit_equality_decisions(
    admitted: &CheckedPackageV2,
    source: ProjectionSource<'_>,
    budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<EqualityDecisions, crate::NativeJoinFailure> {
    let mut decisions = BTreeMap::new();
    let rows = match &source {
        ProjectionSource::Source { emission } => Some(emission.equality_rows(budget)?),
        _ => None,
    };
    let Some(data) = admitted.checked_term_data() else {
        return Ok(decisions);
    };
    for decision in &data.equality_decisions {
        let result = match &source {
            ProjectionSource::Source { emission } => {
                let result = emission.admitted_equality_from(
                    rows.as_ref().expect("source rows were retained"),
                    admitted,
                    &decision.application,
                    &decision.occurrence,
                    budget,
                );
                match result {
                    Ok(value) => Ok(value),
                    Err(error)
                        if matches!(
                            error.code,
                            filament_contract_model::AdmittedEqualityReadErrorCode::WorkLimit
                                | filament_contract_model::AdmittedEqualityReadErrorCode::StorageLimit
                        ) =>
                    {
                        return Err(crate::NativeJoinFailure::Equality(Box::new(error)))
                    }
                    Err(_) => Err(EqualityWitnessRefusal::Unknown),
                }
            }
            ProjectionSource::Bytes { equality: None } => Err(EqualityWitnessRefusal::Missing),
            ProjectionSource::Bytes {
                equality: Some(rows),
            } => match rows.decision(admitted, &decision.application, budget) {
                Ok(value) => Ok(value),
                Err(crate::equality_file::EqualityDecisionFailure::Witness(error)) => Err(error),
                Err(crate::equality_file::EqualityDecisionFailure::Exhausted(error)) => {
                    return Err(crate::NativeJoinFailure::Equality(error));
                }
            },
        };
        decisions.insert(decision.application.clone(), result);
    }
    Ok(decisions)
}

struct WireIndex<'wire> {
    dependencies: Vec<WireIndex<'wire>>,
    populations: Option<&'wire crate::bare::BarePackage<'wire>>,
    equality: std::borrow::Cow<'wire, EqualityDecisions>,
    projections: std::borrow::Cow<'wire, ExactProjections>,
    admitted: &'wire CheckedPackageV2,
    nodes: BTreeMap<&'wire CheckedNodeId, &'wire CheckedSemanticNodeV2>,
    ids: std::collections::HashMap<NodeKey, &'wire CheckedNodeId>,
    graph: WireGraph,
    identities: std::borrow::Cow<'wire, filament_contract_model::SelectedExactIdentities>,
    /// Source-object identities joined to this package for source-operation
    /// function signatures. Other reader routes leave this absent.
    source_object_ids: Option<&'wire BTreeMap<CheckedNodeId, filament_exact::EffectiveId>>,
    /// Direct source-object declarations derived from this package's typed
    /// source member facts. Other reader routes leave this absent.
    source_object_declarations:
        Option<&'wire [filament_semantic_value::declaration::ObjectTypeDeclaration]>,
    /// Whether the walk reads names and term structure for printing an atom,
    /// which needs no exact type of a declaration the identity rows select
    /// (FR-931 "The lowering input").
    print: bool,
}

/// What the projection reads beside the admitted package.
pub(crate) enum ProjectionSource<'wire> {
    /// The in-process route: the emission's equality rows. The identities
    /// are the source graph's, joined once by the view entry.
    Source { emission: &'wire crate::Emission },
    /// The bytes route: where the handoff carried one, the equality rows
    /// (FR-531). The identity witness the supply gave is borrowed.
    Bytes {
        equality: Option<&'wire ReadEqualityRows>,
    },
}

impl<'wire> WireIndex<'wire> {
    fn new(
        equality: std::borrow::Cow<'wire, EqualityDecisions>,
        identities: std::borrow::Cow<'wire, filament_contract_model::SelectedExactIdentities>,
        admitted: &'wire CheckedPackageV2,
        projections: std::borrow::Cow<'wire, ExactProjections>,
    ) -> Result<Self, InternalFault> {
        let graph = crate::checked_v2::wire_graph(admitted)
            .map_err(|_| fault("reader-protocol-graph-has-structural-keys"))?;
        let mut nodes = BTreeMap::new();
        let mut ids = std::collections::HashMap::new();
        for node in &admitted.resolved_graph().nodes {
            nodes.insert(&node.node_id, node);
            let key = graph
                .key(&node.node_id)
                .map_err(|_| fault("reader-protocol-graph-has-structural-keys"))?;
            ids.insert(key, &node.node_id);
        }
        Ok(Self {
            dependencies: Vec::new(),
            populations: None,
            equality,
            projections,
            admitted,
            nodes,
            ids,
            graph,
            identities,
            source_object_ids: None,
            source_object_declarations: None,
            print: false,
        })
    }

    fn node(&self, id: &CheckedNodeId) -> Option<&'wire CheckedSemanticNodeV2> {
        self.nodes.get(id).copied()
    }

    /// The members of the union whose declaration node is `declared`.
    fn union_members(&self, declared: &CheckedNodeId) -> Option<UnionMembers<'_>> {
        let node = self.node(declared)?;
        if has_form(node, WireTag::CompositeType, WireForm::Union) {
            let CheckedTerm::Aggregate { members, .. } = &node.body else {
                return None;
            };
            return Some(UnionMembers::Source(members));
        }
        self.identities
            .model_union_row(declared)
            .map(UnionMembers::Model)
    }

    /// The admitted equality decision of application `id`: from the
    /// emission's producer rows on the source route, from the handoff's
    /// equality file on the bytes route (FR-531 "The equality file").
    fn equality_decision(
        &self,
        admitted: &CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_semantic_value::declaration::AdmittedEqualityDecision, BuildError> {
        let _ = admitted;
        self.equality
            .get(id)
            .cloned()
            .unwrap_or(Err(EqualityWitnessRefusal::Unknown))
            .map_err(BuildError::Equality)
    }

    /// The equality-witness refusal of
    /// the equality applications reachable from `root`, whatever the walk
    /// reached first (FR-390-AC-67: `Package` before `Node`).
    fn equality_refusal(&self, root: &CheckedNodeId) -> Option<EqualityWitnessRefusal> {
        let mut seen = BTreeSet::new();
        let mut pending = vec![root.clone()];
        let mut first: Option<EqualityWitnessRefusal> = None;
        while let Some(id) = pending.pop() {
            if !seen.insert(id.clone()) {
                continue;
            }
            let Some(node) = self.node(&id) else { continue };
            pending.extend(node.body.reference_targets().into_iter().cloned());
            let is_equality = matches!(
                &node.body,
                CheckedTerm::Application { operation, .. }
                    if operation.identity().is_some_and(is_equality_identity)
            );
            if !is_equality {
                continue;
            }
            if let Err(BuildError::Equality(refusal)) = self.equality_decision(self.admitted, &id) {
                // One supply gives one reason: Missing (no rows) and Foreign
                // (another package's rows) hold for every application, and a
                // present supply can only fail as Unknown.
                first.get_or_insert(refusal);
            }
        }
        first
    }

    /// The type a print walk gives node `id` when its exact type is not
    /// selected: the record, tuple or union declaration its own type node is,
    /// or the model object type it references, each named by the structural
    /// key of that declaration node alone.
    fn declared_type(&self, id: &CheckedNodeId) -> Option<ValueType> {
        let node = self.node(id)?;
        let declaration = if self.is_declared_type(node) {
            node
        } else {
            self.node(&node.semantic_type)?
        };
        let key = self.key(&declaration.node_id).ok()?;
        if has_tag(declaration, WireTag::CompositeType)
            && (has_form(declaration, WireTag::CompositeType, WireForm::Record)
                || has_form(declaration, WireTag::CompositeType, WireForm::Union)
                || has_form(declaration, WireTag::CompositeType, WireForm::Tuple))
        {
            return Some(ValueType::Composite(key));
        }
        let object = if has_form(declaration, WireTag::CompositeType, WireForm::Reference) {
            let CheckedTerm::Aggregate { members, .. } = &declaration.body else {
                return None;
            };
            let target = reference_target(members.first()?)?;
            self.key(target).ok()?
        } else {
            key
        };
        let object_node = self.ids.get(&object)?;
        self.admitted
            .model_object_fields(object_node)
            .ok()
            .map(|_| ValueType::Reference(print_effective_id(&object)))
    }

    /// Whether `node` is itself a type declaration node.
    fn is_declared_type(&self, node: &CheckedSemanticNodeV2) -> bool {
        has_tag(node, WireTag::CompositeType)
            || self.admitted.model_object_fields(&node.node_id).is_ok()
    }

    fn types(&self) -> TypeReader<'_> {
        TypeReader {
            admitted: self.admitted,
            identities: &self.identities,
            nodes: &self.nodes,
            graph: &self.graph,
            projections: &self.projections,
            source_object_ids: self.source_object_ids,
        }
    }

    fn key(&self, id: &CheckedNodeId) -> Result<NodeKey, InternalFault> {
        self.graph
            .key(id)
            .map_err(|_| fault("reader-node-has-structural-key"))
    }

    fn project_slot(&self, request: &SlotRequest) -> Result<ReaderProtocolProjection, BuildError> {
        self.project_slot_operand(request, None)
    }

    #[implements("FR-531-AC-76")]
    fn project_slot_operand(
        &self,
        request: &SlotRequest,
        inline: Option<&CheckedTerm>,
    ) -> Result<ReaderProtocolProjection, BuildError> {
        let root = *self
            .ids
            .get(&request.root)
            .ok_or_else(|| fault("reader-selected-protocol-node-is-retained"))?;
        let mut locals = BTreeMap::new();
        let mut local_keys = BTreeMap::new();
        for (slot, binder) in request.binders.iter().enumerate() {
            let id = *self
                .ids
                .get(binder)
                .ok_or_else(|| fault("reader-protocol-binder-is-retained"))?;
            locals.insert(id.clone(), slot);
            local_keys.insert(binder.clone(), slot);
        }
        let mut builder = ReaderBuilder {
            root_index: self,
            owner: 0,
            index: self,
            nodes: Vec::new(),
            functions: Vec::new(),
            function_indexes: BTreeMap::new(),
            binders: BTreeMap::new(),
            root_slots: request.binders.len(),
            level_offset: request.level_offset,
            active: None,
            suspended: Vec::new(),
            ordinal: 0,
        };
        let root_index = if let Some(inline) = inline {
            builder.project_inline_literal(root, inline)?
        } else {
            builder.read_functions(root)?;
            builder.project_tree(NodeRequest {
                owner: 0,
                id: root.clone(),
                context: Context::Root,
                locals: std::rc::Rc::new(locals),
            })?
        };
        let mut projection = ReaderProtocolProjection {
            runtime_positions: Vec::new(),
            nodes: builder.nodes,
            functions: builder.functions,
            root: root_index,
            selected_function: None,
            selected_function_node: None,
            frame_slots: builder.root_slots,
            locals: local_keys,
        };
        projection.locate_function_bodies(self.admitted)?;
        for dependency in &self.dependencies {
            projection.locate_function_bodies(dependency.admitted)?;
        }
        Ok(projection)
    }

    fn project_function(
        &self,
        root: &CheckedNodeId,
    ) -> Result<ReaderProtocolProjection, BuildError> {
        let selected_function_node = Some(self.key(root).map_err(BuildError::Fault)?);
        let mut builder = ReaderBuilder {
            root_index: self,
            owner: 0,
            index: self,
            nodes: Vec::new(),
            functions: Vec::new(),
            function_indexes: BTreeMap::new(),
            binders: BTreeMap::new(),
            root_slots: 0,
            level_offset: 0,
            active: None,
            suspended: Vec::new(),
            ordinal: 0,
        };
        builder.read_functions(root)?;
        let selected = *builder
            .function_indexes
            .get(&(0, root.clone()))
            .ok_or_else(|| fault("reader-selected-function-is-in-function-table"))?;
        let function = builder
            .functions
            .get(selected)
            .ok_or_else(|| fault("reader-selected-function-index-is-retained"))?;
        let root = function.body;
        let frame_slots = function.slots;
        let mut projection = ReaderProtocolProjection {
            runtime_positions: Vec::new(),
            nodes: builder.nodes,
            functions: builder.functions,
            root,
            selected_function: Some(selected),
            selected_function_node,
            frame_slots,
            locals: BTreeMap::new(),
        };
        projection.locate_function_bodies(self.admitted)?;
        for dependency in &self.dependencies {
            projection.locate_function_bodies(dependency.admitted)?;
        }
        Ok(projection)
    }
}

/// One application's rows of one origin, each with its index among all rows.
type ApplicationRows<'wire> = Vec<(usize, &'wire CheckedProtocolSemanticLocation)>;

/// The admitted `protocol_locations` rows by origin name and application,
/// each application's rows in ascending (occurrence, `term_ordinal`) order.
struct OriginRows<'wire> {
    rows: BTreeMap<&'wire str, BTreeMap<&'wire CheckedNodeId, ApplicationRows<'wire>>>,
}

const ROWS_POINTER: &str = "/checked_term_data/protocol_locations";

impl<'wire> OriginRows<'wire> {
    fn new(admitted: &'wire CheckedPackageV2) -> Self {
        let mut rows: BTreeMap<_, BTreeMap<_, Vec<_>>> = BTreeMap::new();
        let all = admitted
            .checked_term_data()
            .map_or(&[][..], |data| data.protocol_locations.as_slice());
        for (position, row) in all.iter().enumerate() {
            let filament_contract_model::CheckedProtocolLocationOrigin::TypeDeclaration { name } =
                &row.location.origin
            else {
                // A protocol-attempt origin names no slot.
                continue;
            };
            rows.entry(name.as_ref())
                .or_default()
                .entry(&row.application)
                .or_default()
                .push((position, row));
        }
        for applications in rows.values_mut() {
            for group in applications.values_mut() {
                group.sort_by(|(_, left), (_, right)| {
                    (&left.occurrence.ordinal, left.term_ordinal)
                        .cmp(&(&right.occurrence.ordinal, right.term_ordinal))
                });
            }
        }
        Self { rows }
    }

    /// Pair visit `k` of each application in the slot's walk with the
    /// application's row `k` of the slot's origin, and refuse a visit
    /// without a row or a row without a visit (FR-390-AC-33..38, AC-57).
    fn pair(
        &self,
        projection: &mut ReaderProtocolProjection,
        origin: &str,
        package: &str,
        index: &WireIndex<'_>,
    ) -> Result<Option<UnsupportedView>, PackageRefusal> {
        let order = walk(&projection.nodes, projection.root);
        let empty = BTreeMap::new();
        let applications = self.rows.get(origin).unwrap_or(&empty);
        let mut visits: BTreeMap<CheckedNodeId, usize> = BTreeMap::new();
        for &position in &order {
            for application in projection.nodes[position].terms() {
                *visits.entry(application.clone()).or_default() += 1;
            }
        }
        let missing = |application: &CheckedNodeId, at: usize, rows: usize, visits: usize| {
            let pointer = applications
                .get(application)
                .and_then(|group| group.first())
                .map_or_else(
                    || ROWS_POINTER.to_owned(),
                    |(row, _)| format!("{ROWS_POINTER}/{row}/location/origin"),
                );
            match index.key(application) {
                Ok(key) => Ok(UnsupportedView {
                    package: package.to_owned(),
                    locus: ViewLocus::node(key.clone()),
                    reason: UnsupportedReason::MissingLocationProjection(Box::new(
                        MissingLocation {
                            origin: origin.to_owned(),
                            application: key,
                            index: at,
                            rows,
                            visits,
                            defect: ("invalid_package", "invalid-value"),
                            pointer,
                        },
                    )),
                }),
                Err(fault) => Err(PackageRefusal::Fault(fault)),
            }
        };
        let mut refusal = None;
        let mut seen: BTreeMap<CheckedNodeId, usize> = BTreeMap::new();
        for &position in &order {
            let terms: Vec<CheckedNodeId> = projection.nodes[position].terms().cloned().collect();
            for application in terms {
                let visit = seen.entry(application.clone()).or_default();
                let group = applications
                    .get(&application)
                    .map_or(&[][..], Vec::as_slice);
                let total = visits.get(&application).copied().unwrap_or_default();
                let Some((_, row)) = group.get(*visit) else {
                    refusal = first_refusal(
                        refusal,
                        Some(missing(&application, *visit, group.len(), total)?),
                    );
                    continue;
                };
                let location = location(&row.location)
                    .ok_or_else(|| PackageRefusal::Fault(fault("reader-location-ordinal-fits")))?;
                *visit += 1;
                // The node's own term is its last; an absorbed conversion's
                // row is paired and consumed before it.
                if projection.nodes[position].term.as_ref() == Some(&application) {
                    projection.nodes[position].location = Some(location);
                }
            }
        }
        for (application, group) in applications {
            let total = visits.get(*application).copied().unwrap_or_default();
            if group.len() > total {
                refusal = first_refusal(
                    refusal,
                    Some(missing(application, total, group.len(), total)?),
                );
            }
        }
        Ok(refusal)
    }
}

/// Why the walk of a bytes-route slot produced no visits.
pub(crate) enum WalkFailure {
    /// An admitted form, operation or type without a projection.
    Unsupported(UnsupportedView),
    /// A function parameter's type has no native run value form.
    FunctionParameterType {
        position: usize,
        view: Box<UnsupportedView>,
    },
    /// A function result's type has no native run value form.
    FunctionResultType {
        function: String,
        view: Box<UnsupportedView>,
    },
    /// The equality rows do not give an application its decision.
    Equality(EqualityWitnessRefusal),
    /// The admitted package broke a projection invariant.
    Fault(InternalFault),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FunctionTypePosition {
    Parameter(usize),
    Result,
}

fn function_type_position(
    reason: &UnsupportedReason,
    parameter_position: Option<usize>,
    body_is_node: bool,
) -> Option<FunctionTypePosition> {
    if !matches!(reason, UnsupportedReason::MissingTypeRepresentation) {
        return None;
    }
    parameter_position
        .map(FunctionTypePosition::Parameter)
        .or_else(|| body_is_node.then_some(FunctionTypePosition::Result))
}

/// The slot walks of a package read from its bytes alone (FR-533 "Slot
/// naming on the bytes route"): the projection of FR-390 over the package's
/// own nodes, the identity witness and the equality rows.
pub(crate) struct BareWalker<'wire> {
    index: WireIndex<'wire>,
}

impl<'wire> BareWalker<'wire> {
    /// Read named population operands from the already admitted catalog.
    pub(crate) fn with_populations(
        mut self,
        package: &'wire crate::bare::BarePackage<'wire>,
    ) -> Self {
        self.index.populations = Some(package);
        self
    }

    /// Resolve source-object reference types only for a route whose package
    /// supply joined those source identities. The identity rows stay scoped
    /// to this package walk.
    pub(crate) fn with_source_objects(
        mut self,
        identities: Option<&'wire BTreeMap<CheckedNodeId, filament_exact::EffectiveId>>,
        declarations: Option<&'wire [filament_semantic_value::declaration::ObjectTypeDeclaration]>,
    ) -> Self {
        self.index.source_object_ids = identities;
        self.index.source_object_declarations = declarations;
        self
    }

    /// A walk that reads a term for printing: a node whose exact type the
    /// identity rows do not select is typed by its own declaration node.
    pub(crate) fn printing(mut self) -> Self {
        self.index.print = true;
        self
    }

    pub(crate) fn new(
        admitted: &'wire CheckedPackageV2,
        identities: &'wire filament_contract_model::SelectedExactIdentities,
        equality: &'wire EqualityDecisions,
        projections: &'wire ExactProjections,
        dependencies: &'wire [crate::BarePackage<'wire>],
    ) -> Result<Self, InternalFault> {
        let mut index = WireIndex::new(
            std::borrow::Cow::Borrowed(equality),
            std::borrow::Cow::Borrowed(identities),
            admitted,
            std::borrow::Cow::Borrowed(projections),
        )?;
        for dependency in dependencies {
            let identities = dependency
                .identities()
                .ok_or_else(|| fault("dependency-identity-witness-is-admitted"))?;
            index.dependencies.push(WireIndex::new(
                std::borrow::Cow::Borrowed(dependency.equality_decisions()),
                std::borrow::Cow::Borrowed(identities),
                dependency.package(),
                std::borrow::Cow::Borrowed(dependency.exact_type_projections()),
            )?);
        }
        Ok(Self { index })
    }

    /// The pure function `function` selects, when the package holds it.
    fn selected_function(&self, function: FunctionSelector<'_>) -> Option<&CheckedSemanticNodeV2> {
        match function {
            FunctionSelector::Name(name) => self.index.nodes.values().copied().find(|node| {
                has_form(node, WireTag::Function, WireForm::PureFunction)
                    && node.declaration.as_ref().is_some_and(|declaration| {
                        declaration.qualified_name.len() == 1
                            && declaration.qualified_name[0].as_ref() == name
                    })
            }),
            FunctionSelector::Node(key) => self
                .index
                .ids
                .get(key)
                .and_then(|id| self.index.node(id))
                .filter(|node| has_form(node, WireTag::Function, WireForm::PureFunction)),
        }
    }

    /// The name a refusal gives the selected function: its declared name,
    /// empty for a clause function.
    pub(crate) fn selected_function_name(&self, function: FunctionSelector<'_>) -> String {
        self.selected_function(function)
            .and_then(function_label)
            .unwrap_or_default()
    }

    /// Read the checked result type of a selected pure function without
    /// projecting its body. This lets callers reject an unrepresentable
    /// result before a body operation can produce an earlier refusal.
    pub(crate) fn function_result_type(
        &self,
        function: FunctionSelector<'_>,
    ) -> Result<Option<ReaderFunctionResultType>, WalkFailure> {
        let Some(selected) = self.selected_function(function) else {
            return Ok(None);
        };
        let function = function_label(selected)
            .ok_or_else(|| WalkFailure::Fault(fault("reader-function-name-is-admitted")))?;
        let (_, body) = function_parts(&selected.body)
            .ok_or_else(|| WalkFailure::Fault(fault("reader-pure-function-has-checked-body")))?;
        let CheckedTerm::Reference { target } = body else {
            return Err(WalkFailure::Fault(fault(
                "reader-function-body-has-checked-identity",
            )));
        };
        let result_node = self.index.key(target).map_err(WalkFailure::Fault)?;
        let value_type =
            node_value_type(&self.index.types(), target).map_err(|error| match error {
                TypeError::Unsupported => WalkFailure::FunctionResultType {
                    function,
                    view: Box::new(UnsupportedView {
                        package: self.index.admitted.name().to_owned(),
                        locus: ViewLocus::node(result_node),
                        reason: UnsupportedReason::MissingTypeRepresentation,
                    }),
                },
                TypeError::Fault(fault) => WalkFailure::Fault(fault),
            })?;
        Ok(Some(ReaderFunctionResultType {
            function_node: self
                .index
                .key(&selected.node_id)
                .map_err(WalkFailure::Fault)?,
            value_type,
        }))
    }

    /// The body expression node of the selected pure function and the
    /// occurrences the package records at it, in the package's order.
    pub(crate) fn function_body(
        &self,
        function: FunctionSelector<'_>,
    ) -> Result<Option<ReaderFunctionBody>, InternalFault> {
        let Some(selected) = self.selected_function(function) else {
            return Ok(None);
        };
        let (_, body) = function_parts(&selected.body)
            .ok_or_else(|| fault("reader-pure-function-has-checked-body"))?;
        let CheckedTerm::Reference { target } = body else {
            return Err(fault("reader-function-body-has-checked-identity"));
        };
        let node = self.index.key(target)?;
        let body_node = self
            .index
            .node(target)
            .ok_or_else(|| fault("reader-function-body-is-admitted"))?;
        let semantic_type = if body_node.semantic_type == body_node.node_id {
            None
        } else {
            Some(self.index.key(&body_node.semantic_type)?)
        };
        let occurrences = body_node
            .occurrences
            .iter()
            .map(|occurrence| {
                filament_semantic_value::provenance::OccurrenceKey::new(
                    node.clone(),
                    filament_exact::Origin::new(
                        filament_exact::Role::new(crate::checked_v2::role_spelling(
                            &occurrence.role,
                        )),
                        occurrence.ordinal,
                    ),
                )
            })
            .collect();
        Ok(Some(ReaderFunctionBody {
            node,
            semantic_type,
            occurrences,
        }))
    }

    /// Project the named pure function and every function its body reaches.
    /// The function's body has no protocol-origin location rows, so this
    /// route retains the admitted node types and evaluator operations only.
    pub(crate) fn project_function(
        &self,
        function: FunctionSelector<'_>,
    ) -> Result<Option<ReaderProtocolProjection>, WalkFailure> {
        let Some(selected) = self.selected_function(function) else {
            return Ok(None);
        };
        let failure = match self.index.project_function(&selected.node_id) {
            Ok(projection) => return Ok(Some(projection)),
            Err(BuildError::Fault(fault)) => return Err(WalkFailure::Fault(fault)),
            Err(failure) => failure,
        };
        if let Some(refusal) = self.index.equality_refusal(&selected.node_id) {
            return Err(WalkFailure::Equality(refusal));
        }
        match failure {
            BuildError::Equality(refusal) => Err(WalkFailure::Equality(refusal)),
            BuildError::Unsupported { reason, node } => {
                let view = UnsupportedView {
                    package: self.index.admitted.name().to_owned(),
                    locus: ViewLocus::node(self.index.key(&node).map_err(WalkFailure::Fault)?),
                    reason,
                };
                let (parameters, body) = function_parts(&selected.body).ok_or_else(|| {
                    WalkFailure::Fault(fault("reader-pure-function-has-checked-body"))
                })?;
                let parameter_position = parameters.iter().position(|parameter| {
                    matches!(parameter, CheckedTerm::Reference { target } if target == &node)
                });
                let body_is_node =
                    matches!(body, CheckedTerm::Reference { target } if target == &node);
                match function_type_position(&view.reason, parameter_position, body_is_node) {
                    Some(FunctionTypePosition::Parameter(position)) => {
                        Err(WalkFailure::FunctionParameterType {
                            position,
                            view: Box::new(view),
                        })
                    }
                    Some(FunctionTypePosition::Result) => {
                        let function = function_label(selected).ok_or_else(|| {
                            WalkFailure::Fault(fault("reader-function-name-is-admitted"))
                        })?;
                        Err(WalkFailure::FunctionResultType {
                            function,
                            view: Box::new(view),
                        })
                    }
                    None => Err(WalkFailure::Unsupported(view)),
                }
            }
            BuildError::Fault(fault) => Err(WalkFailure::Fault(fault)),
            BuildError::Suspended => Err(WalkFailure::Fault(fault(
                "reader-function-projection-resolves-its-suspensions",
            ))),
        }
    }

    /// `project_slot`, reporting the first refusal of the whole walk by
    /// FR-390-AC-67's order: an equality-witness refusal anywhere in the
    /// walk (a `Package` locus) is reported before a `Node` refusal the walk
    /// reached first.
    #[implements("FR-390-AC-67")]
    fn slot(&self, request: &SlotRequest) -> Result<ReaderProtocolProjection, WalkFailure> {
        self.slot_operand(request, None)
    }

    #[implements("FR-390-AC-67", "FR-531-AC-76")]
    fn slot_operand(
        &self,
        request: &SlotRequest,
        inline: Option<&CheckedTerm>,
    ) -> Result<ReaderProtocolProjection, WalkFailure> {
        let failure = match self.index.project_slot_operand(request, inline) {
            Ok(projection) => return Ok(projection),
            Err(BuildError::Fault(fault)) => return Err(WalkFailure::Fault(fault)),
            Err(failure) => failure,
        };
        let root = self.index.ids.get(&request.root).ok_or_else(|| {
            WalkFailure::Fault(fault("reader-selected-protocol-node-is-retained"))
        })?;
        if let Some(refusal) = self.index.equality_refusal(root) {
            return Err(WalkFailure::Equality(refusal));
        }
        match failure {
            BuildError::Equality(refusal) => Err(WalkFailure::Equality(refusal)),
            BuildError::Unsupported { reason, node } => {
                Err(WalkFailure::Unsupported(UnsupportedView {
                    package: self.index.admitted.name().to_owned(),
                    locus: ViewLocus::node(self.index.key(&node).map_err(WalkFailure::Fault)?),
                    reason,
                }))
            }
            BuildError::Fault(fault) => Err(WalkFailure::Fault(fault)),
            BuildError::Suspended => Err(WalkFailure::Fault(fault(
                "reader-projection-resolves-its-suspensions",
            ))),
        }
    }

    /// The applications the walk of the slot rooted at `root` visits, each
    /// with its number of visits (FR-383 "Protocol term locations").
    pub(crate) fn visits(
        &self,
        root: &NodeKey,
        binders: &[NodeKey],
    ) -> Result<BTreeMap<CheckedNodeId, usize>, WalkFailure> {
        let request = SlotRequest {
            root: root.clone(),
            origin: String::new(),
            binders: binders.to_vec(),
            level_offset: 0,
        };
        let projection = self.slot(&request)?;
        let mut visits: BTreeMap<CheckedNodeId, usize> = BTreeMap::new();
        for position in walk(&projection.nodes, projection.root) {
            for application in projection.nodes[position].terms() {
                *visits.entry(application.clone()).or_default() += 1;
            }
        }
        Ok(visits)
    }

    /// The projection of the slot rooted at `root` under `origin` (`None`
    /// for a slot with no application to locate), its applications paired
    /// with the origin's `protocol_locations` rows (FR-390 view creation,
    /// FR-533). The first unsupported projection by [`UnsupportedView::order`]
    /// is the failure.
    pub(crate) fn project(
        &self,
        root: &NodeKey,
        origin: Option<&str>,
        binders: &[NodeKey],
    ) -> Result<ReaderProtocolProjection, WalkFailure> {
        let package = self.index.admitted.name();
        let request = SlotRequest {
            root: root.clone(),
            origin: origin.unwrap_or_default().to_owned(),
            binders: binders.to_vec(),
            level_offset: 0,
        };
        let mut projection = self.slot(&request)?;
        let rows = OriginRows::new(self.index.admitted);
        match rows.pair(&mut projection, &request.origin, package, &self.index) {
            Ok(None) => Ok(projection),
            Ok(Some(view)) => Err(WalkFailure::Unsupported(view)),
            Err(PackageRefusal::Unsupported(view)) => Err(WalkFailure::Unsupported(view)),
            Err(PackageRefusal::Fault(fault)) => Err(WalkFailure::Fault(fault)),
            Err(PackageRefusal::Exhausted(_)) => Err(WalkFailure::Fault(fault(
                "location-pairing-does-not-project-types",
            ))),
        }
    }

    /// The projection of the clause term rooted at `root` over `binders`
    /// (FR-940 "Package forms of the source-checked evaluators"): a temporal
    /// clause's `holds` condition or activation guard. The package writes no
    /// `protocol_locations` row for a clause term (FR-383 rows are written for
    /// protocol slots only), so each node is located under `owner`, the
    /// term's clause site.
    pub(crate) fn project_term(
        &self,
        root: &NodeKey,
        binders: &[NodeKey],
        owner: Origin,
    ) -> Result<ReaderProtocolProjection, WalkFailure> {
        self.project_term_at(root, binders, 0, owner)
    }

    /// [`Self::project_term`] for a term whose scope holds `level_offset`
    /// checker binders beyond `binders`.
    pub(crate) fn project_term_at(
        &self,
        root: &NodeKey,
        binders: &[NodeKey],
        level_offset: usize,
        owner: Origin,
    ) -> Result<ReaderProtocolProjection, WalkFailure> {
        let mut projection = self.slot(&SlotRequest {
            root: root.clone(),
            origin: String::new(),
            binders: binders.to_vec(),
            level_offset,
        })?;
        projection.locate_under(owner);
        projection
            .locate_function_bodies(self.index.admitted)
            .map_err(WalkFailure::Fault)?;
        Ok(projection)
    }

    /// Project a byte-owned expression without manufacturing a native source
    /// declaration index. Its exact use rows supply locations separately.
    #[implements("FR-531-AC-65", "FR-531-AC-66")]
    pub(crate) fn project_term_at_unlocated(
        &self,
        root: &NodeKey,
        binders: &[NodeKey],
        level_offset: usize,
    ) -> Result<ReaderProtocolProjection, WalkFailure> {
        let mut projection = self.slot(&SlotRequest {
            root: root.clone(),
            origin: String::new(),
            binders: binders.to_vec(),
            level_offset,
        })?;
        projection
            .locate_function_bodies(self.index.admitted)
            .map_err(WalkFailure::Fault)?;
        Ok(projection)
    }

    /// Read an admitted inline literal through the same operand projector.
    #[implements("FR-531-AC-76")]
    pub(crate) fn project_inline_literal(
        &self,
        parent: &CheckedNodeId,
        term: &CheckedTerm,
    ) -> Result<ReaderProtocolProjection, WalkFailure> {
        self.slot_operand(
            &SlotRequest {
                root: self.index.key(parent).map_err(WalkFailure::Fault)?,
                origin: String::new(),
                binders: Vec::new(),
                level_offset: 0,
            },
            Some(term),
        )
    }

    /// The number of rows each type-declaration origin holds for each
    /// application, by origin name.
    pub(crate) fn origin_rows(&self) -> BTreeMap<&'wire str, BTreeMap<CheckedNodeId, usize>> {
        OriginRows::new(self.index.admitted)
            .rows
            .into_iter()
            .map(|(origin, applications)| {
                (
                    origin,
                    applications
                        .into_iter()
                        .map(|(application, rows)| (application.clone(), rows.len()))
                        .collect(),
                )
            })
            .collect()
    }

    /// The key of `application`, as the package's wire graph spells it.
    pub(crate) fn key(&self, application: &CheckedNodeId) -> Result<NodeKey, InternalFault> {
        self.index.key(application)
    }
}

/// The body expression node of a pure function and the occurrences its
/// package records at it.
pub struct ReaderFunctionBody {
    /// The body node.
    pub node: NodeKey,
    /// The body node's semantic type, `None` for a self-typed node: the
    /// `result_bound` of the body's clause item.
    pub semantic_type: Option<NodeKey>,
    /// Every occurrence of the body node, in the package's order.
    pub occurrences: Vec<filament_semantic_value::provenance::OccurrenceKey>,
}

pub(crate) struct ReaderFunctionResultType {
    pub(crate) function_node: NodeKey,
    pub(crate) value_type: ValueType,
}

/// The positions of a slot in FR-383's walk order: pre-order, children in
/// `NodeKind` operand order.
#[implements("FR-531-AC-38")]
fn walk(nodes: &[ReaderProjectedNode], root: usize) -> Vec<usize> {
    walk_following(nodes, root, |_| true)
}

#[implements("FR-531-AC-38", "FR-940-AC-30")]
fn walk_following(
    nodes: &[ReaderProjectedNode],
    root: usize,
    follow: impl Fn(&ReaderProjectedNode) -> bool,
) -> Vec<usize> {
    let mut order = Vec::with_capacity(nodes.len());
    let mut stack = vec![root];
    while let Some(index) = stack.pop() {
        if nodes.get(index).is_some_and(|node| !follow(node)) {
            continue;
        }
        order.push(index);
        if let Some(node) = nodes.get(index) {
            stack.extend(node.children.iter().rev().copied());
        }
    }
    order
}

/// Where a projected node lives: the slot's own walk, or one function body.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Context {
    Root,
    Function(usize),
}

struct ReaderBuilder<'index, 'wire> {
    root_index: &'index WireIndex<'wire>,
    owner: usize,
    index: &'index WireIndex<'wire>,
    nodes: Vec<ReaderProjectedNode>,
    functions: Vec<ReaderFunction>,
    function_indexes: BTreeMap<(usize, CheckedNodeId), usize>,
    /// The binder of each `let` or query scope read so far, which a node
    /// projected again does not look up again.
    binders: BTreeMap<(usize, CheckedNodeId), Option<CheckedNodeId>>,
    root_slots: usize,
    /// [`SlotRequest::level_offset`].
    level_offset: usize,
    /// The node [`Self::project_tree`] is projecting now.
    active: Option<Frame>,
    /// The children the active node's projection asked for and did not
    /// find, by the ordinal of the lookup that asked.
    suspended: Vec<(usize, NodeRequest)>,
    /// The number of child lookups the active attempt has made.
    ordinal: usize,
}

/// A node to project: where it lives and the locals its subtree reads.
struct NodeRequest {
    owner: usize,
    id: CheckedNodeId,
    context: Context,
    locals: std::rc::Rc<BTreeMap<CheckedNodeId, usize>>,
}

/// A child's finished projection, kept by the node that asked for it.
struct Finished {
    index: usize,
    /// The context's frame size once the child's subtree was projected.
    slots: usize,
}

/// One node on [`ReaderBuilder::project_tree`]'s heap stack.
struct Frame {
    request: std::rc::Rc<NodeRequest>,
    /// The context's frame size when the node was first entered.
    entered: usize,
    /// The node's children projected so far, by the ordinal of the lookup
    /// that asked for each: a node's projection asks for the same children in
    /// the same order every time it is attempted.
    finished: BTreeMap<usize, Finished>,
    /// The children still to project before the node is attempted again,
    /// next last.
    queue: Vec<(usize, NodeRequest)>,
    /// The ordinal of the child being projected.
    waiting: usize,
}

impl<'wire> ReaderBuilder<'_, 'wire> {
    fn admitted(&self) -> &'wire CheckedPackageV2 {
        self.index.admitted
    }

    fn node(&self, id: &CheckedNodeId) -> Result<&'wire CheckedSemanticNodeV2, InternalFault> {
        self.index
            .node(id)
            .ok_or_else(|| fault("reader-expression-child-is-admitted"))
    }

    fn select_owner(&mut self, owner: usize) -> Result<(), BuildError> {
        self.index = if owner == 0 {
            self.root_index
        } else {
            self.root_index
                .dependencies
                .get(owner - 1)
                .ok_or_else(|| fault("reader-function-owner-is-retained"))?
        };
        self.owner = owner;
        Ok(())
    }

    fn callee(&self, term: &CheckedTerm) -> Result<(usize, CheckedNodeId), BuildError> {
        match term {
            CheckedTerm::Reference { target } => Ok((self.owner, target.clone())),
            CheckedTerm::DependencyReference { package, node } => {
                let (position, owner) = self
                    .root_index
                    .dependencies
                    .iter()
                    .enumerate()
                    .find(|(_, owner)| owner.admitted.name() == package.as_ref())
                    .ok_or_else(|| fault("reader-selected-library-is-retained"))?;
                let key = fsl_semantics::check::wire_id::structural_key(node)
                    .map_err(|_| fault("reader-library-function-has-structural-key"))?;
                let target = owner
                    .ids
                    .get(&key)
                    .ok_or_else(|| fault("reader-library-function-is-admitted"))?;
                Ok((position + 1, (*target).clone()))
            }
            _ => Err(fault("reader-call-has-callee").into()),
        }
    }

    fn read_functions(&mut self, root: &CheckedNodeId) -> Result<(), BuildError> {
        let mut reachable = BTreeSet::new();
        let mut pending = vec![(0, root.clone())];
        let mut declarations = Vec::new();
        while let Some((owner, id)) = pending.pop() {
            if !reachable.insert((owner, id.clone())) {
                continue;
            }
            self.select_owner(owner)?;
            let node = self
                .index
                .node(&id)
                .ok_or_else(|| fault("reader-reachable-node-is-admitted"))?;
            pending.extend(
                node.body
                    .reference_targets()
                    .into_iter()
                    .cloned()
                    .map(|id| (owner, id)),
            );
            if let CheckedTerm::Application {
                operation,
                arguments,
                ..
            } = &node.body
            {
                if operation.identity() == Some("filament.op.function.call") {
                    let callee = arguments
                        .first()
                        .ok_or_else(|| fault("reader-call-has-callee"))?;
                    pending.push(self.callee(callee)?);
                }
            }
            if matches!(
                self.index.admitted.node_kind(&id),
                Some(filament_contract_model::CheckedNodeKind::Function(
                    filament_contract_model::FunctionForm::PureFunction
                        | filament_contract_model::FunctionForm::Predicate
                ))
            ) {
                declarations.push((owner, id));
            }
        }
        // Assign every function index before walking any body, including local
        // recursion and a dependency reached from several imported functions.
        for (owner, id) in &declarations {
            self.select_owner(*owner)?;
            let node = self
                .index
                .node(id)
                .ok_or_else(|| fault("reader-function-is-admitted"))?;
            let (parameters, body) = function_parts(&node.body)
                .ok_or_else(|| fault("reader-pure-function-has-checked-body"))?;
            let mut parameter_ids = Vec::new();
            let mut projected = Vec::new();
            for parameter in parameters {
                let CheckedTerm::Reference { target } = parameter else {
                    return Err(fault("reader-function-parameter-has-checked-identity").into());
                };
                let parameter = self
                    .index
                    .node(target)
                    .ok_or_else(|| fault("reader-function-parameter-is-admitted"))?;
                let name = parameter_name(&parameter.body)
                    .ok_or_else(|| fault("reader-function-parameter-name-is-admitted"))?;
                projected.push(ReaderProtocolParameter {
                    name: name.to_owned(),
                    node: self.index.key(target)?,
                    value_type: self.value_type(target)?,
                });
                parameter_ids.push(target.clone());
            }
            let CheckedTerm::Reference { .. } = body else {
                return Err(fault("reader-function-body-has-checked-identity").into());
            };
            let index = self.functions.len();
            self.function_indexes.insert((*owner, id.clone()), index);
            self.functions.push(ReaderFunction {
                node: id.clone(),
                name: function_label(node)
                    .ok_or_else(|| fault("reader-function-name-is-admitted"))?,
                key: self.index.key(id)?,
                body: usize::MAX,
                body_location: None,
                slots: parameter_ids.len(),
                parameters: projected,
                result_type: None,
            });
        }
        for (index, (owner, id)) in declarations.iter().enumerate() {
            self.select_owner(*owner)?;
            let node = self
                .index
                .node(id)
                .ok_or_else(|| fault("reader-function-is-admitted"))?;
            let (parameters, body) = function_parts(&node.body)
                .ok_or_else(|| fault("reader-pure-function-has-checked-body"))?;
            let CheckedTerm::Reference { target: body } = body else {
                return Err(fault("reader-function-body-has-checked-identity").into());
            };
            let locals = parameters
                .iter()
                .enumerate()
                .map(|(slot, parameter)| {
                    let CheckedTerm::Reference { target } = parameter else {
                        return Err(fault("reader-function-parameter-has-checked-identity"));
                    };
                    Ok((target.clone(), slot))
                })
                .collect::<Result<BTreeMap<_, _>, _>>()?;
            let body = self.project_tree(NodeRequest {
                owner: *owner,
                id: body.clone(),
                context: Context::Function(index),
                locals: std::rc::Rc::new(locals),
            })?;
            self.functions[index].body = body;
            self.functions[index].result_type = Some(
                self.nodes
                    .get(body)
                    .ok_or_else(|| fault("reader-function-body-is-projected"))?
                    .value_type
                    .clone(),
            );
        }
        self.select_owner(0)?;
        Ok(())
    }

    /// The occurrence key of `node` (ADR-013 O-07) when it has exactly one
    /// `expression` occurrence. A node shared by structurally equal
    /// expressions has several, and the wire pairs none with a position of
    /// this walk, so such a node names none.
    fn sole_expression_occurrence(
        &self,
        id: &CheckedNodeId,
        node: &CheckedSemanticNodeV2,
    ) -> Option<filament_semantic_value::provenance::OccurrenceKey> {
        let mut expression = node.occurrences.iter().filter(|occurrence| {
            occurrence.role == filament_contract_model::CheckedOccurrenceRole::Expression
        });
        let (Some(only), None) = (expression.next(), expression.next()) else {
            return None;
        };
        Some(filament_semantic_value::provenance::OccurrenceKey::new(
            self.index.key(id).ok()?,
            filament_exact::Origin::new(
                filament_exact::Role::new(crate::checked_v2::role_spelling(&only.role)),
                only.ordinal,
            ),
        ))
    }

    fn push(&mut self, node: ReaderProjectedNode) -> usize {
        let index = self.nodes.len();
        self.nodes.push(node);
        index
    }

    /// The frame size of `context`.
    fn slots(&self, context: Context) -> usize {
        match context {
            Context::Root => self.root_slots,
            Context::Function(function) => self
                .functions
                .get(function)
                .map_or(0, |function| function.slots),
        }
    }

    /// Set the frame size of `context`.
    fn set_slots(&mut self, context: Context, slots: usize) {
        match context {
            Context::Root => self.root_slots = slots,
            Context::Function(function) => {
                if let Some(function) = self.functions.get_mut(function) {
                    function.slots = slots;
                }
            }
        }
    }

    /// The projection of `id`, as the node being projected reads it. A child
    /// the walk has projected for this node is returned; any other is
    /// requested ([`BuildError::Suspended`]) and the node is projected again
    /// once it exists. A function body shares a node reached twice.
    fn project_node(
        &mut self,
        id: &CheckedNodeId,
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<usize, BuildError> {
        let ordinal = self.ordinal;
        self.ordinal = ordinal.saturating_add(1);
        let finished = self
            .active
            .as_ref()
            .and_then(|frame| frame.finished.get(&ordinal))
            .map(|child| (child.index, child.slots));
        if let Some((index, slots)) = finished {
            // The frame size the child's subtree left, as the node saw it.
            self.set_slots(context, self.slots(context).max(slots));
            return Ok(index);
        }
        self.suspended = vec![(
            ordinal,
            NodeRequest {
                owner: self.owner,
                id: id.clone(),
                context,
                locals: std::rc::Rc::new(locals.clone()),
            },
        )];
        Err(BuildError::Suspended)
    }

    /// The projections of `terms`, in order. Every child of `terms` the walk
    /// has not projected is requested at once, so a node of any width is
    /// attempted twice at most for these children.
    fn project_terms<'a>(
        &mut self,
        parent: &CheckedNodeId,
        terms: impl Iterator<Item = &'a CheckedTerm> + Clone,
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<Vec<usize>, BuildError> {
        let mut ordinal = self.ordinal;
        let mut missing = Vec::new();
        let mut shared = None;
        for term in terms.clone() {
            let CheckedTerm::Reference { target } = term else {
                continue;
            };
            let known = self
                .active
                .as_ref()
                .is_some_and(|frame| frame.finished.contains_key(&ordinal));
            if !known {
                let locals = shared.get_or_insert_with(|| std::rc::Rc::new(locals.clone()));
                missing.push((
                    ordinal,
                    NodeRequest {
                        owner: self.owner,
                        id: target.clone(),
                        context,
                        locals: std::rc::Rc::clone(locals),
                    },
                ));
            }
            ordinal = ordinal.saturating_add(1);
        }
        if !missing.is_empty() {
            self.ordinal = ordinal;
            self.suspended = missing;
            return Err(BuildError::Suspended);
        }
        terms
            .map(|term| self.project_argument(parent, term, context, locals))
            .collect()
    }

    /// Project `root` and its subtree on a heap stack, one frame per node
    /// being projected, however deep the subtree nests (ADR-030 D-1): a node
    /// that reads an unprojected child leaves the stack top, the child is
    /// projected, and the node is projected again with the child at hand.
    /// A projection attempt changes nothing but the projected nodes it adds,
    /// which are dropped when it suspends, and the context's frame size,
    /// which each attempt restarts from the size at the node's entry and
    /// raises by each child's as it reads the child, so every node sees the
    /// sizes the nested projection of its children would give it. The heap
    /// stack holds one frame per node on the path from `root`, and each
    /// frame one entry per child.
    fn project_tree(&mut self, root: NodeRequest) -> Result<usize, BuildError> {
        let mut parents: Vec<Frame> = Vec::new();
        let mut frame = self.enter(root);
        loop {
            let request = std::rc::Rc::clone(&frame.request);
            self.select_owner(request.owner)?;
            self.set_slots(request.context, frame.entered);
            self.ordinal = 0;
            let added = self.nodes.len();
            self.active = Some(frame);
            let result = self.project_fresh(&request.id, request.context, &request.locals);
            frame = self
                .active
                .take()
                .ok_or_else(|| fault("reader-projection-frame-is-active"))?;
            let finished = match result {
                Ok(index) => Finished {
                    index,
                    slots: self.slots(request.context),
                },
                Err(BuildError::Suspended) => {
                    self.nodes.truncate(added);
                    frame.queue = std::mem::take(&mut self.suspended);
                    frame.queue.reverse();
                    parents.push(frame);
                    frame = match self.next_child(&mut parents)? {
                        Some(next) => next,
                        None => parents
                            .pop()
                            .ok_or_else(|| fault("reader-projection-parent-is-waiting"))?,
                    };
                    continue;
                }
                Err(failure) => return Err(failure),
            };
            // The node is projected: its parent takes it, then asks for the
            // children still queued, then is attempted again.
            let Some(mut parent) = parents.pop() else {
                return Ok(finished.index);
            };
            parent.finished.insert(parent.waiting, finished);
            parents.push(parent);
            frame = match self.next_child(&mut parents)? {
                Some(next) => next,
                None => parents
                    .pop()
                    .ok_or_else(|| fault("reader-projection-parent-is-waiting"))?,
            };
        }
    }

    /// The frame of the next child the node on top of `parents` waits for,
    /// entered; a child a function body shares and that is projected by now
    /// is taken at once, as the nested projection would. `None` once the node
    /// waits for no child.
    fn next_child(&mut self, parents: &mut [Frame]) -> Result<Option<Frame>, BuildError> {
        let Some(parent) = parents.last_mut() else {
            return Ok(None);
        };
        let Some((ordinal, wanted)) = parent.queue.pop() else {
            return Ok(None);
        };
        parent.waiting = ordinal;
        Ok(Some(self.enter(wanted)))
    }

    /// A frame for `request`, entered at the context's current frame size.
    fn enter(&self, request: NodeRequest) -> Frame {
        Frame {
            entered: self.slots(request.context),
            request: std::rc::Rc::new(request),
            finished: BTreeMap::new(),
            queue: Vec::new(),
            waiting: 0,
        }
    }

    #[implements("FR-940-AC-30", "FR-940-AC-29", "FSpec-FR-828-AC-3")]
    fn project_fresh(
        &mut self,
        id: &CheckedNodeId,
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<usize, BuildError> {
        if let Some(slot) = locals.get(id).copied() {
            let value_type = self.value_type(id)?;
            return Ok(self.push(ReaderProjectedNode::leaf(NodeKind::Local(slot), value_type)));
        }
        if let Some(package) = self.index.populations {
            let key = self.index.key(id).map_err(BuildError::Fault)?;
            if let Some((population, members)) = package.population_types(&key) {
                return Ok(self.push(ReaderProjectedNode::leaf(
                    NodeKind::NamedPopulation {
                        population: population.clone(),
                        members: members.to_vec(),
                    },
                    // The all_instances/lookup result carries the bound;
                    // the population reference itself is bound-independent.
                    ValueType::Population(None),
                )));
            }
        }
        let node = self.node(id)?;
        let (kind, children, term) = match &node.body {
            CheckedTerm::Literal { .. }
                if matches!(
                    node.body.literal_read().map(|literal| literal.value),
                    Some(filament_contract_model::CheckedLiteralValue::Reference(_))
                ) =>
            {
                let Some(filament_contract_model::CheckedLiteralValue::Reference(identity)) =
                    node.body.literal_read().map(|literal| literal.value)
                else {
                    return Err(fault("reader-reference-literal-has-identity").into());
                };
                let ValueType::Reference(ref object_type) = self.value_type(id)? else {
                    return Err(fault("reader-reference-literal-has-object-type").into());
                };
                let bytes = identity.as_bytes();
                let canonical = !bytes.is_empty()
                    && bytes.len() % 2 == 0
                    && bytes
                        .iter()
                        .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(byte));
                let identity = canonical
                    .then(|| {
                        bytes
                            .as_chunks::<2>()
                            .0
                            .iter()
                            .map(|pair| {
                                u8::from_str_radix(std::str::from_utf8(pair).ok()?, 16).ok()
                            })
                            .collect::<Option<Vec<_>>>()
                    })
                    .flatten()
                    .ok_or_else(|| BuildError::Unsupported {
                        reason: UnsupportedReason::MissingLiteralProjection,
                        node: id.clone(),
                    })?;
                (
                    NodeKind::ReferenceLiteral {
                        object_type: object_type.clone(),
                        identity,
                    },
                    Vec::new(),
                    None,
                )
            }
            CheckedTerm::Literal { .. } => {
                let literal = node
                    .body
                    .literal_read()
                    .and_then(|literal| literal_value(literal.value, literal.type_id, self.index))
                    .ok_or_else(|| BuildError::Unsupported {
                        reason: UnsupportedReason::MissingLiteralProjection,
                        node: id.clone(),
                    })?;
                (NodeKind::Literal(CheckedLiteral(literal)), Vec::new(), None)
            }
            CheckedTerm::Aggregate { members, .. }
                if has_form(node, WireTag::Value, WireForm::UnionValue) =>
            {
                let (kind, children) = self.union_value(node, members, context, locals)?;
                (kind, children, None)
            }
            CheckedTerm::Aggregate { members, .. }
                if has_form(node, WireTag::Value, WireForm::TupleValue) =>
            {
                let value_type = self.value_type(id)?;
                let ValueType::Composite(declaration) = &value_type else {
                    return Err(fault("reader-tuple-value-has-declared-type").into());
                };
                let children = self.project_terms(id, members.iter(), context, locals)?;
                (
                    NodeKind::Tuple {
                        declaration: declaration.clone(),
                        arguments: children.clone(),
                    },
                    children,
                    None,
                )
            }
            CheckedTerm::Aggregate { members, .. }
                if has_form(node, WireTag::Value, WireForm::OptionValue) =>
            {
                let [member] = members.as_slice() else {
                    return Err(fault("reader-option-value-has-one-member").into());
                };
                let child = self.project_argument(id, member, context, locals)?;
                (NodeKind::OptionSome(child), vec![child], None)
            }
            CheckedTerm::Aggregate { members, .. }
                if has_form(node, WireTag::Value, WireForm::CollectionValue) =>
            {
                let value_type = self.value_type(id)?;
                let ValueType::Collection(collection_type) = &value_type else {
                    return Err(fault("reader-collection-value-has-collection-type").into());
                };
                let children = self.project_terms(id, members.iter(), context, locals)?;
                (
                    NodeKind::Collection {
                        collection_type: (**collection_type).clone(),
                        elements: children.clone(),
                    },
                    children,
                    None,
                )
            }
            CheckedTerm::Aggregate { members, .. }
                if has_form(node, WireTag::Value, WireForm::MapValue) =>
            {
                let value_type = self.value_type(id)?;
                let ValueType::Map(map_type) = &value_type else {
                    return Err(fault("reader-map-value-has-map-type").into());
                };
                let mut entries = Vec::with_capacity(members.len());
                let mut children = Vec::with_capacity(members.len().saturating_mul(2));
                for member in members {
                    let CheckedTerm::Aggregate { members: pair, .. } = member else {
                        return Err(fault("reader-map-entry-has-pair-aggregate").into());
                    };
                    let [key, value] = pair.as_slice() else {
                        return Err(fault("reader-map-entry-has-two-values").into());
                    };
                    let key = self.project_argument(id, key, context, locals)?;
                    let value = self.project_argument(id, value, context, locals)?;
                    entries.push((key, value));
                    children.extend([key, value]);
                }
                (
                    NodeKind::Map {
                        map_type: (**map_type).clone(),
                        entries,
                    },
                    children,
                    None,
                )
            }
            CheckedTerm::Aggregate { members, .. } => {
                let (kind, children) = self.record_value(id, members, context, locals)?;
                (kind, children, None)
            }
            // FSpec FR-828 "Values at a position": a read of the step identity
            // at a control. A target that is no control of any protocol has no
            // step to read and stays unsupported.
            CheckedTerm::StepRead { field, target } => {
                use filament_checked::node::StepIdentityField as Checked;
                let Some((protocol, control)) =
                    crate::protocol_view::step_read_site(self.index.admitted, target)
                else {
                    return Err(unsupported_operation(
                        id,
                        "step read of a non-control".to_owned(),
                    ));
                };
                let field = match field {
                    filament_contract_model::StepIdentityField::Message => Checked::Message,
                    filament_contract_model::StepIdentityField::Delivery => Checked::Delivery,
                    filament_contract_model::StepIdentityField::Effect => Checked::Effect,
                };
                (
                    NodeKind::StepRead {
                        field,
                        protocol,
                        node: filament_checked::construct::protocol_node_id(control.0),
                    },
                    Vec::new(),
                    None,
                )
            }
            CheckedTerm::Reference { target } => {
                if let Some(slot) = locals.get(target).copied() {
                    (NodeKind::Local(slot), Vec::new(), None)
                } else {
                    return self.project_node(target, context, locals);
                }
            }
            CheckedTerm::Application {
                operation,
                arguments,
                ..
            } => {
                let identity = operation.identity();
                let (kind, children) =
                    self.project_application(id, operation, arguments, context, locals)?;
                // FR-383 assumption A1: a `case` (like a `let` or a
                // conditional) is no term and has no row; every other
                // application of the slot's own walk has one.
                let has_location_row = !matches!(
                    identity,
                    Some(
                        "filament.op.control.let"
                            | "filament.op.control.if"
                            | "filament.op.control.case"
                    )
                );
                let term = has_location_row.then(|| id.clone());
                (kind, children, term)
            }
            _ => {
                return Err(unsupported_operation(
                    id,
                    format!("{}/{}", node.node_tag, node.semantic_form),
                ));
            }
        };
        let type_argument = match &node.body {
            CheckedTerm::Application { operation, .. } => {
                operation.read().ok().and_then(|read| match read.member {
                    Some(filament_contract_model::CheckedOperationMember::TypeArgument {
                        alias: Some(alias),
                        ..
                    }) => Some(alias.node.clone()),
                    _ => None,
                })
            }
            _ => None,
        };
        let value_type = self.value_type(id)?;
        Ok(self.push(ReaderProjectedNode {
            kind,
            value_type,
            location: None,
            children,
            term,
            absorbed: None,
            use_absorbed: None,
            type_argument,
            occurrence: self.sole_expression_occurrence(id, node),
            captured_body: false,
            selected_region: None,
            body_walk_node: crate::emit::body_locations::is_walk_node(node),
            key: Some(self.index.key(id)?),
        }))
    }

    fn union_value(
        &mut self,
        node: &CheckedSemanticNodeV2,
        members: &[CheckedTerm],
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        // A sealed member can only be interpreted against the original
        // union declaration carried by the selected type projection.
        let ValueType::Composite(union_key) = &self.value_type(&node.semantic_type)? else {
            return Err(fault("reader-union-value-has-declaration-key").into());
        };
        let union_key = union_key.clone();
        let union_members = self
            .index
            .union_members(&node.semantic_type)
            .ok_or_else(|| fault("reader-union-value-type-is-union"))?;
        let [CheckedTerm::Binding { name, value, .. }] = members else {
            return Err(fault("reader-union-value-has-one-member").into());
        };
        let filament_contract_model::CheckedBindingNameKind::Other(member_name) = name.kind()
        else {
            return Err(fault("reader-union-value-has-member-name").into());
        };
        let member = union_members
            .position(member_name)
            .ok_or_else(|| fault("reader-union-value-member-is-declared"))?;
        let CheckedTerm::Aggregate { members, .. } = value.as_ref() else {
            return Err(fault("reader-union-value-has-payload-list").into());
        };
        let children = self.project_terms(&node.node_id, members.iter(), context, locals)?;
        Ok((
            NodeKind::UnionValue {
                declaration: union_key,
                member,
                arguments: children.clone(),
            },
            children,
        ))
    }

    fn record_value(
        &mut self,
        id: &CheckedNodeId,
        members: &[CheckedTerm],
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        let ValueType::Composite(declaration) = &self.value_type(id)? else {
            return Err(fault("reader-aggregate-has-checked-record-type").into());
        };
        let declaration = declaration.clone();
        let mut values = Vec::with_capacity(members.len());
        for member in members {
            let CheckedTerm::Binding { name, value, .. } = member else {
                return Err(fault("reader-record-value-has-checked-field-binding").into());
            };
            if !matches!(
                name.kind(),
                filament_contract_model::CheckedBindingNameKind::Other(_)
            ) {
                return Err(fault("reader-record-value-has-declared-field-names").into());
            }
            values.push(value.as_ref());
        }
        let slots = self
            .project_terms(id, values.iter().copied(), context, locals)?
            .into_iter()
            .map(RecordSlot::Present)
            .collect::<Vec<_>>();
        let children = slots
            .iter()
            .filter_map(|slot| match slot {
                RecordSlot::Present(child) => Some(*child),
                RecordSlot::Absent | RecordSlot::Null => None,
            })
            .collect();
        Ok((NodeKind::Record { declaration, slots }, children))
    }

    /// `#[string_edge]`: operation names are the admitted wire's fixed
    /// discriminator vocabulary, not source text selected at runtime.
    #[ix_trace_rs::string_edge]
    #[implements("FR-390-AC-17")]
    #[implements("FR-940-AC-30")]
    #[implements("FR-940-AC-29")]
    #[implements("FR-940-AC-70")]
    fn project_application(
        &mut self,
        id: &CheckedNodeId,
        operation: &filament_contract_model::CheckedApplicationOperation,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        let identity = operation.identity();
        match identity {
            Some("filament.op.control.let") => {
                let [CheckedTerm::Binding { name, value, .. }, body] = arguments else {
                    return Err(fault("reader-let-has-binding-and-body").into());
                };
                let filament_contract_model::CheckedBindingNameKind::Other(_) = name.kind() else {
                    return Err(fault("reader-let-binder-has-name").into());
                };
                let slot = self.next_slot(context, locals);
                let binder = self.binder_of(id, name.as_ref(), body, slot, context)?;
                let value = self.project_argument(id, value, context, locals)?;
                let mut body_locals = locals.clone();
                body_locals.extend(binder.map(|binder| (binder, slot)));
                let body = self.project_argument(id, body, context, &body_locals)?;
                self.grow_frame(context, slot.saturating_add(1));
                Ok((
                    NodeKind::Let {
                        slot,
                        name: name.as_ref().to_owned(),
                        value,
                        body,
                    },
                    vec![value, body],
                ))
            }
            Some("filament.op.function.call") => {
                let callee = arguments
                    .first()
                    .ok_or_else(|| fault("reader-call-has-callee"))?;
                let callee = self.callee(callee)?;
                let function = self
                    .function_indexes
                    .get(&callee)
                    .copied()
                    .ok_or_else(|| fault("reader-call-callee-is-admitted"))?;
                let children = self.project_arguments(id, arguments.get(1..), context, locals)?;
                Ok((
                    NodeKind::Call {
                        function,
                        arguments: children.clone(),
                    },
                    children,
                ))
            }
            Some(
                "filament.op.boolean.and"
                | "filament.op.boolean.or"
                | "filament.op.boolean.implies",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-connective-has-two-operands").into());
                };
                let connective = match identity {
                    Some("filament.op.boolean.and") => Connective::And,
                    Some("filament.op.boolean.or") => Connective::Or,
                    _ => Connective::Implies,
                };
                Ok((
                    NodeKind::Connective(connective, ConnectiveOrigin::Authored, *left, *right),
                    children,
                ))
            }
            Some("filament.op.boolean.not") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-not-has-one-operand").into());
                };
                Ok((NodeKind::Not(*operand), children))
            }
            Some("filament.op.control.if") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [condition, then, otherwise] = children.as_slice() else {
                    return Err(fault("reader-conditional-has-three-operands").into());
                };
                Ok((
                    NodeKind::If {
                        condition: *condition,
                        then: *then,
                        otherwise: *otherwise,
                    },
                    children,
                ))
            }
            Some("filament.op.integer.negate") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-integer-negation-has-one-operand").into());
                };
                Ok((NodeKind::Negate(*operand), children))
            }
            Some(
                "filament.op.integer.div" | "filament.op.integer.rem" | "filament.op.integer.mod",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-integer-division-has-two-operands").into());
                };
                let operator = match identity {
                    Some("filament.op.integer.div") => IntegerDivisionOperator::Div,
                    Some("filament.op.integer.rem") => IntegerDivisionOperator::Rem,
                    Some("filament.op.integer.mod") => IntegerDivisionOperator::Mod,
                    _ => return Err(fault("reader-integer-division-identity-is-catalogued").into()),
                };
                let selection = if operator == IntegerDivisionOperator::Mod {
                    None
                } else {
                    let references = operation
                        .law_definitions()
                        .map_err(|_| fault("reader-integer-division-law-is-admitted"))?;
                    let definitions = references
                        .iter()
                        .map(|reference| fsl_semantics::value::DefinitionReference {
                            authority: reference.authority.to_string(),
                            identity: reference.identity.to_string(),
                        })
                        .collect::<Vec<_>>();
                    Some(
                        fsl_semantics::value::admit_integer_division(&definitions, None)
                            .map_err(|_| fault("reader-integer-division-law-is-admitted"))?,
                    )
                };
                Ok((
                    NodeKind::IntegerDivision {
                        operator,
                        selection,
                        left: *left,
                        right: *right,
                    },
                    children,
                ))
            }
            Some(
                "filament.op.integer.add" | "filament.op.integer.sub" | "filament.op.integer.mul",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-integer-arithmetic-has-two-operands").into());
                };
                let operator = match identity {
                    Some("filament.op.integer.add") => Arithmetic::Add,
                    Some("filament.op.integer.sub") => Arithmetic::Subtract,
                    _ => Arithmetic::Multiply,
                };
                Ok((NodeKind::Arithmetic(operator, *left, *right), children))
            }
            Some("filament.op.rational.div") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-rational-division-has-two-operands").into());
                };
                let value_type = self.value_type(id)?;
                let ValueType::Rational(domain) = &value_type else {
                    return Err(fault("reader-rational-division-has-rational-result").into());
                };
                // The catalog identity is shared by integer operands promoted
                // to a Rational result and by Rational operands; the operand
                // type selects the node.
                let operand_types = [*left, *right].map(|operand| &self.nodes[operand].value_type);
                let kind = if operand_types
                    .iter()
                    .all(|ty| matches!(ty, ValueType::Integer | ValueType::Int(_)))
                {
                    NodeKind::Divide {
                        left: *left,
                        right: *right,
                        domain: domain.clone(),
                    }
                } else if operand_types
                    .iter()
                    .all(|ty| matches!(ty, ValueType::Rational(_)))
                {
                    NodeKind::Rational {
                        operator: ArithmeticOperator::Divide,
                        left: *left,
                        right: *right,
                        domain: domain.clone(),
                    }
                } else {
                    return Err(fault("reader-rational-division-operands-share-a-type").into());
                };
                Ok((kind, children))
            }
            Some(
                "filament.op.rational.add"
                | "filament.op.rational.sub"
                | "filament.op.rational.mul",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-rational-arithmetic-has-two-operands").into());
                };
                let value_type = self.value_type(id)?;
                let ValueType::Rational(domain) = &value_type else {
                    return Err(fault("reader-rational-arithmetic-has-rational-result").into());
                };
                let operator = identity
                    .and_then(arithmetic_operator)
                    .ok_or_else(|| fault("reader-rational-arithmetic-is-catalogued"))?;
                Ok((
                    NodeKind::Rational {
                        operator,
                        left: *left,
                        right: *right,
                        domain: domain.clone(),
                    },
                    children,
                ))
            }
            Some(
                "filament.op.decimal.add"
                | "filament.op.decimal.sub"
                | "filament.op.decimal.mul"
                | "filament.op.decimal.div",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-decimal-arithmetic-has-two-operands").into());
                };
                let value_type = self.value_type(id)?;
                let ValueType::Decimal(target) = &value_type else {
                    return Err(fault("reader-decimal-arithmetic-has-decimal-result").into());
                };
                let operator = identity
                    .and_then(arithmetic_operator)
                    .ok_or_else(|| fault("reader-decimal-arithmetic-is-catalogued"))?;
                Ok((
                    NodeKind::Decimal {
                        operator,
                        left: *left,
                        right: *right,
                        target: target.clone(),
                    },
                    children,
                ))
            }
            Some("filament.op.rational.negate") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-rational-negation-has-one-operand").into());
                };
                let value_type = self.value_type(id)?;
                let ValueType::Rational(domain) = &value_type else {
                    return Err(fault("reader-rational-negation-has-rational-result").into());
                };
                Ok((NodeKind::RationalNegate(*operand, domain.clone()), children))
            }
            Some("filament.op.decimal.negate") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-decimal-negation-has-one-operand").into());
                };
                let value_type = self.value_type(id)?;
                let ValueType::Decimal(target) = &value_type else {
                    return Err(fault("reader-decimal-negation-has-decimal-result").into());
                };
                Ok((NodeKind::DecimalNegate(*operand, target.clone()), children))
            }
            Some("filament.op.state.pre") => {
                // FR-104: `pre(e)` reads `e` at the pre observation; its
                // value is the operand's own.
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-pre-read-has-one-operand").into());
                };
                Ok((NodeKind::Pre(*operand), children))
            }
            Some("filament.op.clock_reference.ref") => {
                let [CheckedTerm::Reference { target: place }, _, ..] = arguments else {
                    return Err(fault("reader-clock-reference-has-place-and-owner").into());
                };
                if self.index.admitted.node_kind(place)
                    != Some(filament_contract_model::CheckedNodeKind::TimedModel(
                        filament_contract_model::TimedModelForm::Place,
                    ))
                {
                    return Err(fault("reader-clock-reference-target-is-admitted-place").into());
                }
                // The first argument is the admitted declaration, not an
                // evaluated value. Retain its actual run key for the shared
                // authority lookup; owner and selectors keep operand order.
                let place = self.index.key(place)?;
                let children =
                    self.project_arguments(id, Some(&arguments[1..]), context, locals)?;
                let Some((&reference, slots)) = children.split_first() else {
                    return Err(fault("reader-clock-reference-has-owner").into());
                };
                Ok((
                    NodeKind::PlaceReference {
                        reference,
                        place,
                        slots: slots.to_vec(),
                    },
                    children,
                ))
            }
            Some("filament.op.option.present") => {
                if let Some(CheckedTerm::Reference { target: place }) = arguments.first() {
                    if self.index.admitted.node_kind(place)
                        == Some(filament_contract_model::CheckedNodeKind::TimedModel(
                            filament_contract_model::TimedModelForm::Place,
                        ))
                    {
                        if let Some((field, case)) = self.index.node(place).and_then(|node| {
                            crate::CheckedClockPlace::direct_union_presence_path(node)
                                .ok()
                                .flatten()
                        }) {
                            let children =
                                self.project_arguments(id, Some(&arguments[1..]), context, locals)?;
                            let [reference] = children.as_slice() else {
                                return Err(fault("reader-clock-place-presence-has-owner").into());
                            };
                            let projected_reference =
                                self.nodes.get(*reference).ok_or_else(|| {
                                    fault("reader-clock-place-presence-owner-retained")
                                })?;
                            let ValueType::Reference(owner) = &projected_reference.value_type
                            else {
                                return Err(fault(
                                    "reader-clock-place-presence-owner-is-reference",
                                )
                                .into());
                            };
                            return Ok((
                                NodeKind::PlacePresence {
                                    reference: *reference,
                                    field: FieldRef::new(owner.clone(), field),
                                    case: Some(case),
                                },
                                children,
                            ));
                        }
                        let place = self.index.key(place)?;
                        let children =
                            self.project_arguments(id, Some(&arguments[1..]), context, locals)?;
                        let Some((&reference, slots)) = children.split_first() else {
                            return Err(fault("reader-clock-place-presence-has-owner").into());
                        };
                        let mut place_reference = ReaderProjectedNode::leaf(
                            NodeKind::PlaceReference {
                                reference,
                                place,
                                slots: slots.to_vec(),
                            },
                            fsl_semantics::model::clock_reference::reference_type(),
                        );
                        place_reference.children = children;
                        let place_reference = self.push(place_reference);
                        return Ok((NodeKind::Present(place_reference), vec![place_reference]));
                    }
                }
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-presence-test-has-one-operand").into());
                };
                Ok((NodeKind::Present(*operand), children))
            }
            Some("filament.op.option.value") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-option-value-has-one-operand").into());
                };
                Ok((NodeKind::Value(*operand), children))
            }
            Some("filament.op.collection.sequence") => {
                let value_type = self.value_type(id)?;
                let ValueType::Collection(collection_type) = &value_type else {
                    return Err(fault("reader-sequence-has-collection-type").into());
                };
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                Ok((
                    NodeKind::Collection {
                        collection_type: (**collection_type).clone(),
                        elements: children.clone(),
                    },
                    children,
                ))
            }
            Some("filament.op.bytes.length") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-bytes-length-has-one-operand").into());
                };
                Ok((NodeKind::BytesLength(*operand), children))
            }
            Some("filament.op.bytes.concat") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-bytes-concat-has-two-operands").into());
                };
                Ok((NodeKind::BytesConcat(*left, *right), children))
            }
            Some("filament.op.collection.size") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-collection-size-has-one-operand").into());
                };
                Ok((NodeKind::Size(*operand), children))
            }
            Some("filament.op.collection.contains") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [collection, item] = children.as_slice() else {
                    return Err(fault("reader-collection-containment-has-two-operands").into());
                };
                Ok((NodeKind::Contains(*collection, *item), children))
            }
            Some(query)
                if is_sum_identity(query)
                    || matches!(
                        query,
                        "filament.op.collection.map"
                            | "filament.op.collection.filter"
                            | "filament.op.collection.forall"
                            | "filament.op.collection.exists"
                            | "filament.op.collection.count"
                    ) =>
            {
                let [source_term, CheckedTerm::Binding { name, value, .. }] = arguments else {
                    return Err(fault("reader-collection-query-has-source-and-binder").into());
                };
                let filament_contract_model::CheckedBindingNameKind::Other(_) = name.kind() else {
                    return Err(fault("reader-collection-query-binder-has-name").into());
                };
                let slot = self.next_slot(context, locals);
                let binder = self.binder_of(id, name.as_ref(), value, slot, context)?;
                let source = self.project_argument(id, source_term, context, locals)?;
                let mut body_locals = locals.clone();
                body_locals.extend(binder.map(|binder| (binder, slot)));
                let body = self.project_argument(id, value, context, &body_locals)?;
                self.grow_frame(context, slot.saturating_add(1));
                let visit = match identity {
                    Some("filament.op.collection.map") => Visit::Map,
                    Some("filament.op.collection.filter") => Visit::Filter,
                    Some("filament.op.collection.forall") => Visit::Forall,
                    Some("filament.op.collection.exists") => Visit::Exists,
                    Some("filament.op.collection.count") => Visit::Count,
                    Some(sum) if is_sum_identity(sum) => Visit::Sum,
                    _ => return Err(fault("reader-collection-query-identity-is-catalogued").into()),
                };
                Ok((
                    NodeKind::Query {
                        visit,
                        slot,
                        name: name.as_ref().to_owned(),
                        source,
                        body,
                    },
                    vec![source, body],
                ))
            }
            Some("filament.op.collection.seq") => {
                // FR-322 `seq`: two bounds outside the binder, the body inside.
                let [low_term, high_term, CheckedTerm::Binding { name, value, .. }] = arguments
                else {
                    return Err(fault("reader-seq-has-two-bounds-and-binder").into());
                };
                let slot = self.next_slot(context, locals);
                let binder = self.binder_of(id, name.as_ref(), value, slot, context)?;
                let low = self.project_argument(id, low_term, context, locals)?;
                let high = self.project_argument(id, high_term, context, locals)?;
                let mut body_locals = locals.clone();
                body_locals.extend(binder.map(|binder| (binder, slot)));
                let body = self.project_argument(id, value, context, &body_locals)?;
                self.grow_frame(context, slot.saturating_add(1));
                Ok((
                    NodeKind::Seq {
                        slot,
                        name: name.as_ref().to_owned(),
                        low,
                        high,
                        body,
                    },
                    vec![low, high, body],
                ))
            }
            Some("filament.op.collection.convert") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-collection-conversion-has-one-operand").into());
                };
                let value_type = self.value_type(id)?;
                let ValueType::Collection(target) = &value_type else {
                    return Err(fault("reader-collection-conversion-has-collection-result").into());
                };
                Ok((
                    NodeKind::ConvertCollection {
                        target: (**target).clone(),
                        operand: *operand,
                    },
                    children,
                ))
            }
            Some("filament.op.collection.flatten") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-collection-flatten-has-one-operand").into());
                };
                Ok((NodeKind::Flatten(*operand), children))
            }
            Some(
                "filament.op.collection.sequence.drop_first"
                | "filament.op.collection.ordered_set.drop_first",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [source] = children.as_slice() else {
                    return Err(fault("reader-drop-first-has-one-source").into());
                };
                Ok((NodeKind::DropFirst(*source), children))
            }
            Some("filament.op.collection.remove_one") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [collection, item] = children.as_slice() else {
                    return Err(fault("reader-remove-one-has-collection-and-item").into());
                };
                Ok((NodeKind::RemoveOne(*collection, *item), children))
            }
            Some("filament.op.model.all_instances") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [population] = children.as_slice() else {
                    return Err(fault("reader-all-instances-has-one-population").into());
                };
                Ok((
                    NodeKind::AllInstances {
                        population: *population,
                    },
                    children,
                ))
            }
            Some("filament.op.model.lookup") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [population, reference] = children.as_slice() else {
                    return Err(fault("reader-lookup-has-population-and-reference").into());
                };
                let mode = operation
                    .mode()
                    .map_err(|_| fault("reader-lookup-absence-mode-is-admitted"))?
                    .filter(|mode| mode.kind == OperationModeKind::Absence)
                    .ok_or_else(|| fault("reader-lookup-has-absence-mode"))?;
                let absence = match mode.value {
                    "undefined" => filament_semantic_value::absence::AbsenceMode::Undefined,
                    "empty" => filament_semantic_value::absence::AbsenceMode::Empty,
                    "refused" => filament_semantic_value::absence::AbsenceMode::Refused,
                    _ => return Err(fault("reader-lookup-absence-mode-is-catalogued").into()),
                };
                Ok((
                    NodeKind::Lookup {
                        population: *population,
                        reference: *reference,
                        absence,
                    },
                    children,
                ))
            }
            Some(
                "filament.op.numeric.convert"
                | "filament.op.ieee.from_exact"
                | "filament.op.ieee.to_float32"
                | "filament.op.ieee.to_float64",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-numeric-conversion-has-one-operand").into());
                };
                let operand_id = arguments
                    .first()
                    .and_then(reference_target)
                    .ok_or_else(|| fault("reader-numeric-conversion-has-checked-operand"))?;
                let source = self.value_type(operand_id)?;
                let target = self.value_type(id)?;
                Ok((
                    NodeKind::ConvertScalar(EqualityOperand::converted(source, target), *operand),
                    children,
                ))
            }
            Some(
                "filament.op.quantity.add"
                | "filament.op.quantity.sub"
                | "filament.op.quantity.mul"
                | "filament.op.quantity.div",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-quantity-arithmetic-has-two-operands").into());
                };
                let operator = match identity {
                    Some("filament.op.quantity.add") => ArithmeticOperator::Add,
                    Some("filament.op.quantity.sub") => ArithmeticOperator::Subtract,
                    Some("filament.op.quantity.mul") => ArithmeticOperator::Multiply,
                    _ => ArithmeticOperator::Divide,
                };
                Ok((NodeKind::Quantity(operator, *left, *right), children))
            }
            Some("filament.op.quantity.pow") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [base, exponent] = children.as_slice() else {
                    return Err(fault("reader-quantity-power-has-two-operands").into());
                };
                Ok((NodeKind::QuantityPower(*base, *exponent), children))
            }
            Some("filament.op.numeric.narrow") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-narrow-has-one-operand").into());
                };
                let ValueType::Int(target) = &self.value_type(id)? else {
                    return Err(fault("reader-narrow-has-exact-integer-target").into());
                };
                Ok((NodeKind::Coerce(*operand, target.clone()), children))
            }
            Some("filament.op.quantity.convert") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-quantity-conversion-has-one-operand").into());
                };
                let operand_id = arguments
                    .first()
                    .and_then(reference_target)
                    .ok_or_else(|| fault("reader-quantity-conversion-has-checked-operand"))?;
                let source = self.value_type(operand_id)?;
                let target = self.value_type(id)?;
                if !matches!(source, ValueType::Quantity(_))
                    || !matches!(target, ValueType::Quantity(_))
                {
                    return Err(fault("reader-quantity-conversion-has-exact-units").into());
                }
                Ok((
                    NodeKind::ConvertScalar(EqualityOperand::converted(source, target), *operand),
                    children,
                ))
            }
            Some("filament.op.control.case") => self.case(id, arguments, context, locals),
            Some(
                "filament.op.integer.lt"
                | "filament.op.integer.le"
                | "filament.op.integer.gt"
                | "filament.op.integer.ge"
                | "filament.op.rational.lt"
                | "filament.op.rational.le"
                | "filament.op.rational.gt"
                | "filament.op.rational.ge"
                | "filament.op.decimal.lt"
                | "filament.op.decimal.le"
                | "filament.op.decimal.gt"
                | "filament.op.decimal.ge"
                | "filament.op.enum.lt"
                | "filament.op.enum.le"
                | "filament.op.enum.gt"
                | "filament.op.enum.ge"
                | "filament.op.text.lt"
                | "filament.op.text.le"
                | "filament.op.text.gt"
                | "filament.op.text.ge"
                | "filament.op.quantity.lt"
                | "filament.op.quantity.le"
                | "filament.op.quantity.gt"
                | "filament.op.quantity.ge",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-order-has-two-operands").into());
                };
                let (kind, operator) = identity
                    .and_then(order_of)
                    .ok_or_else(|| fault("reader-order-family-is-catalogued"))?;
                Ok((NodeKind::Order(operator, kind, *left, *right), children))
            }
            Some(
                "filament.op.ieee.numeric_equal"
                | "filament.op.ieee.total_order"
                | "filament.op.ieee.bit_identical",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-ieee-comparison-has-two-operands").into());
                };
                let kind = match identity {
                    Some("filament.op.ieee.numeric_equal") => {
                        NodeKind::IeeeNumericEquality(*left, *right)
                    }
                    Some("filament.op.ieee.total_order") => {
                        NodeKind::IeeeTotalOrder(OrderedKind::Float, *left, *right)
                    }
                    _ => NodeKind::IeeeBitIdentical(*left, *right),
                };
                Ok((kind, children))
            }
            Some("filament.op.ieee.float32.negate" | "filament.op.ieee.float64.negate") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-ieee-negation-has-one-operand").into());
                };
                self.ieee_width_matches(id, identity)?;
                Ok((NodeKind::Negate(*operand), children))
            }
            Some(
                "filament.op.ieee.float32.add"
                | "filament.op.ieee.float32.sub"
                | "filament.op.ieee.float32.mul"
                | "filament.op.ieee.float32.div"
                | "filament.op.ieee.float64.add"
                | "filament.op.ieee.float64.sub"
                | "filament.op.ieee.float64.mul"
                | "filament.op.ieee.float64.div",
            ) => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [left, right] = children.as_slice() else {
                    return Err(fault("reader-ieee-arithmetic-has-two-operands").into());
                };
                let operator = identity
                    .and_then(arithmetic_operator)
                    .ok_or_else(|| fault("reader-ieee-arithmetic-is-catalogued"))?;
                self.ieee_width_matches(id, identity)?;
                let rounding = ieee_rounding(operation)?;
                Ok((NodeKind::Ieee(operator, rounding, *left, *right), children))
            }
            Some("filament.op.ieee.float32.sqrt" | "filament.op.ieee.float64.sqrt") => {
                let children = self.project_arguments(id, Some(arguments), context, locals)?;
                let [operand] = children.as_slice() else {
                    return Err(fault("reader-ieee-square-root-has-one-operand").into());
                };
                self.ieee_width_matches(id, identity)?;
                let rounding = ieee_rounding(operation)?;
                Ok((NodeKind::IeeeSquareRoot(rounding, *operand), children))
            }
            Some("filament.op.record.project") => {
                self.projection(id, operation, arguments, context, locals)
            }
            Some("filament.op.tuple.project") => {
                self.tuple_projection(id, operation, arguments, context, locals)
            }
            Some("filament.op.step_identity.project") => {
                self.step_identity_projection(id, operation, arguments, context, locals)
            }
            Some(name) if is_equality_identity(name) => {
                self.equality(id, identity, arguments, context, locals)
            }
            _ => Err(unsupported_operation(
                id,
                identity.unwrap_or("unidentified operation"),
            )),
        }
    }

    /// A width-specific IEEE identity (`float32.*` or `float64.*`) names the
    /// width of the float its application yields; a mismatch is an admitted
    /// package the source lowering never writes.
    #[ix_trace_rs::string_edge]
    fn ieee_width_matches(
        &self,
        id: &CheckedNodeId,
        identity: Option<&str>,
    ) -> Result<(), BuildError> {
        let named = match identity.and_then(|identity| identity.strip_prefix("filament.op.ieee.")) {
            Some(rest) if rest.starts_with("float32.") => filament_exact::IeeeWidth::Binary32,
            Some(rest) if rest.starts_with("float64.") => filament_exact::IeeeWidth::Binary64,
            _ => return Err(fault("reader-ieee-identity-names-a-width").into()),
        };
        match self.value_type(id)? {
            ValueType::Float(float) if float.width() == named => Ok(()),
            _ => Err(fault("reader-ieee-width-matches-its-operation").into()),
        }
    }

    fn project_arguments(
        &mut self,
        id: &CheckedNodeId,
        arguments: Option<&[CheckedTerm]>,
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<Vec<usize>, BuildError> {
        let arguments = arguments.ok_or_else(|| fault("reader-application-has-operands"))?;
        self.project_terms(id, arguments.iter(), context, locals)
    }

    fn equality(
        &mut self,
        id: &CheckedNodeId,
        identity: Option<&str>,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        // The admitted equality decision applies the authored conversion
        // plan to its operand, so a quantity equality reads the conversion's
        // own operand and the conversion is not applied twice.
        let quantity = matches!(
            identity,
            Some("filament.op.quantity.eq" | "filament.op.quantity.ne")
        );
        let children = arguments
            .iter()
            .map(|argument| {
                let conversion = quantity
                    .then(|| self.quantity_conversion(argument))
                    .flatten();
                let Some((conversion, operand)) = conversion else {
                    return self.project_argument(id, argument, context, locals);
                };
                let (conversion, operand) = (conversion.clone(), operand.clone());
                let child = self.project_argument(id, &operand, context, locals)?;
                // The conversion stays a position of the slot's walk (FR-383)
                // with its own row, held by the operand it converts.
                if context == Context::Root {
                    if let Some(node) = self.nodes.get_mut(child) {
                        node.absorbed = Some(conversion);
                    }
                }
                Ok(child)
            })
            .collect::<Result<Vec<_>, BuildError>>()?;
        let decision = self.index.equality_decision(self.admitted(), id)?;
        let equality = CheckedEquality::from_admitted_decision(&decision);
        let operator = if identity.and_then(OperationSuffix::of) == Some(OperationSuffix::Ne) {
            EqualityOperator::NotEqual
        } else {
            EqualityOperator::Equal
        };
        let [left, right] = children.as_slice() else {
            return Err(fault("reader-equality-has-two-operands").into());
        };
        Ok((
            NodeKind::Equality(operator, Box::new(equality), *left, *right),
            children,
        ))
    }

    /// A `case` over a union scrutinee. Its binders take the frame slots
    /// after every slot of the enclosing context; the root context's frame
    /// grows to hold them, as a function's does.
    fn case(
        &mut self,
        id: &CheckedNodeId,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        let scrutinee_term = arguments
            .first()
            .ok_or_else(|| fault("reader-case-has-scrutinee"))?;
        let scrutinee = self.project_argument(id, scrutinee_term, context, locals)?;
        let scrutinee_id = reference_target(scrutinee_term)
            .ok_or_else(|| fault("reader-union-case-scrutinee-has-identity"))?;
        let ValueType::Composite(declaration) = &self.value_type(scrutinee_id)? else {
            return Err(fault("reader-union-case-scrutinee-has-union-type").into());
        };
        let declaration = declaration.clone();
        let union_members = self
            .index
            .node(scrutinee_id)
            .and_then(|scrutinee| self.index.union_members(&scrutinee.semantic_type))
            .ok_or_else(|| fault("reader-union-case-declaration-is-admitted"))?;
        let mut arms = Vec::with_capacity(arguments.len().saturating_sub(1));
        let mut children = vec![scrutinee];
        let first_free = match context {
            Context::Root => self.root_slots,
            Context::Function(function) => self
                .functions
                .get(function)
                .map_or(0, |function| function.slots),
        };
        let mut next_slot = locals
            .values()
            .copied()
            .max()
            .map_or(0, |slot| slot.saturating_add(1))
            .max(first_free);
        for argument in arguments.iter().skip(1) {
            let CheckedTerm::Binding { name, value, .. } = argument else {
                return Err(fault("reader-union-case-arm-is-binding").into());
            };
            let filament_contract_model::CheckedBindingNameKind::Other(member_name) = name.kind()
            else {
                return Err(fault("reader-union-case-arm-has-member-name").into());
            };
            let member = union_members
                .position(member_name)
                .ok_or_else(|| fault("reader-union-case-arm-is-declared"))?;
            let CheckedTerm::Aggregate { members, .. } = value.as_ref() else {
                return Err(fault("reader-union-case-arm-has-body").into());
            };
            let [CheckedTerm::Aggregate {
                members: binders, ..
            }, body] = members.as_slice()
            else {
                return Err(fault("reader-union-case-arm-has-binders-and-body").into());
            };
            let mut arm_locals = locals.clone();
            let mut arm_slots = Vec::with_capacity(binders.len());
            let mut arm_names = Vec::with_capacity(binders.len());
            for binder in binders {
                let target = reference_target(binder)
                    .ok_or_else(|| fault("reader-union-case-binder-has-identity"))?;
                // FR-400: the declared name is the parameter node's `name`.
                let declared = self
                    .index
                    .node(target)
                    .and_then(|node| parameter_name(&node.body))
                    .ok_or_else(|| fault("reader-union-case-binder-has-name"))?;
                arm_names.push(declared.to_owned());
                arm_slots.push(next_slot);
                arm_locals.insert(target.clone(), next_slot);
                next_slot = next_slot
                    .checked_add(1)
                    .ok_or_else(|| fault("reader-union-case-slot-index-fits"))?;
            }
            // Record the grown frame before the arm body, so a nested case
            // in it numbers its binders after these.
            self.grow_frame(context, next_slot);
            let body = self.project_argument(id, body, context, &arm_locals)?;
            children.push(body);
            arms.push(CaseArm {
                member,
                binders: arm_slots,
                names: arm_names,
                body,
            });
        }
        self.grow_frame(context, next_slot);
        Ok((
            NodeKind::Case {
                scrutinee,
                declaration,
                arms,
            },
            children,
        ))
    }

    fn grow_frame(&mut self, context: Context, slots: usize) {
        match context {
            Context::Root => self.root_slots = self.root_slots.max(slots),
            Context::Function(function) => {
                if let Some(function) = self.functions.get_mut(function) {
                    function.slots = function.slots.max(slots);
                }
            }
        }
    }

    fn next_slot(&self, context: Context, locals: &BTreeMap<CheckedNodeId, usize>) -> usize {
        let first_free = match context {
            Context::Root => self.root_slots,
            Context::Function(function) => self
                .functions
                .get(function)
                .map_or(0, |function| function.slots),
        };
        let after_active_locals = locals
            .values()
            .copied()
            .max()
            .map_or(0, |slot| slot.saturating_add(1));
        first_free.max(after_active_locals)
    }

    /// The binder a `let` or a collection query introduces, recovered from
    /// its scope: the one `value`/`parameter` node of `name` the scope reaches
    /// outside every nested scope that rebinds `name` (FR-390 rule 3). A scope
    /// that never reads its binder reaches none, and the binder then takes a
    /// frame slot no node reads. Levels are slot-relative and play no part.
    fn binder_of(
        &mut self,
        id: &CheckedNodeId,
        name: &str,
        scope: &CheckedTerm,
        slot: usize,
        context: Context,
    ) -> Result<Option<CheckedNodeId>, BuildError> {
        if let Some(binder) = self.binders.get(&(self.owner, id.clone())) {
            return Ok(binder.clone());
        }
        let binder = self.binder_node(name, scope, slot, context)?;
        self.binders
            .insert((self.owner, id.clone()), binder.clone());
        Ok(binder)
    }

    /// [`Self::binder_of`] without the memo.
    fn binder_node(
        &self,
        name: &str,
        scope: &CheckedTerm,
        slot: usize,
        context: Context,
    ) -> Result<Option<CheckedNodeId>, BuildError> {
        let mut found = BTreeSet::new();
        let lookup = |id: &CheckedNodeId| self.index.node(id);
        crate::introduced_binders::reach_term(&lookup, scope, Some(name), &mut |node| {
            if parameter_name(&node.body) == Some(name) {
                found.insert(node.node_id.clone());
            }
        });
        if crate::introduced_binders::is_ieee_operand(name) {
            // The checker names every operand binder of an IEEE ordering
            // lowering `#ieee_operand` and nests them, so a scope reads the
            // binders of its enclosing lets by that one name. A let binds the
            // operand whose level is the let's own slot (FR-092).
            if found.is_empty() {
                return Ok(None);
            }
            // A function body numbers its levels from its own parameters.
            let offset = if context == Context::Root {
                self.level_offset
            } else {
                0
            };
            let slot = u64::try_from(slot.saturating_add(offset))
                .map_err(|_| fault("reader-let-slot-is-in-range"))?;
            return found
                .into_iter()
                .find(|node| {
                    self.index.node(node).and_then(|n| parameter_level(&n.body)) == Some(slot)
                })
                .map(Some)
                .ok_or_else(|| fault("reader-ieee-operand-binder-is-at-the-let-slot").into());
        }
        let mut found = found.into_iter();
        match (found.next(), found.next()) {
            (binder, None) => Ok(binder),
            _ => Err(fault("reader-expression-binder-is-admitted").into()),
        }
    }

    /// Project a reader-admitted Delivery component with its typed member.
    #[implements("FSpec-FR-828-AC-1", "FSpec-FR-828-AC-9", "FSpec-FR-322-AC-482")]
    fn step_identity_projection(
        &mut self,
        id: &CheckedNodeId,
        operation: &filament_contract_model::CheckedApplicationOperation,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        use filament_checked::node::StepIdentityMember;
        let admitted = operation
            .read()
            .map_err(|_| fault("reader-step-identity-projection-is-admitted"))?;
        let Some(filament_contract_model::CheckedOperationMember::StepIdentityComponent { name }) =
            admitted.member
        else {
            return Err(fault("reader-step-identity-projection-has-component").into());
        };
        let member = match name.as_ref() {
            "index" => StepIdentityMember::Index,
            "message" => StepIdentityMember::Message,
            _ => return Err(fault("reader-step-identity-projection-component-is-admitted").into()),
        };
        let [argument] = arguments else {
            return Err(fault("reader-step-identity-projection-has-one-operand").into());
        };
        let operand = self.project_argument(id, argument, context, locals)?;
        Ok((
            NodeKind::StepIdentityProject { operand, member },
            vec![operand],
        ))
    }

    /// Project the reader-admitted tuple position with its original declaration.
    #[implements("FR-940-AC-30")]
    fn tuple_projection(
        &mut self,
        id: &CheckedNodeId,
        operation: &filament_contract_model::CheckedApplicationOperation,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        let admitted = operation
            .read()
            .map_err(|_| fault("reader-tuple-projection-is-admitted"))?;
        let Some(filament_contract_model::CheckedOperationMember::Position {
            declaration,
            position,
        }) = admitted.member
        else {
            return Err(fault("reader-tuple-projection-has-admitted-position").into());
        };
        let tuple_type = self.value_type(declaration)?;
        let ValueType::Composite(declaration) = &tuple_type else {
            return Err(fault("reader-tuple-projection-has-declared-type").into());
        };
        let position = position
            .to_u64()
            .and_then(|position| usize::try_from(position).ok())
            .ok_or_else(|| fault("reader-tuple-position-fits"))?;
        let [argument] = arguments else {
            return Err(fault("reader-tuple-projection-has-one-operand").into());
        };
        let operand = self.project_argument(id, argument, context, locals)?;
        Ok((
            NodeKind::TupleProject {
                operand,
                declaration: declaration.clone(),
                position,
            },
            vec![operand],
        ))
    }

    /// `record.project`: a field of a record value, or an attribute of a
    /// model object read through `model.deref` (FR-107's charged read).
    #[implements("FR-531-AC-64", "FR-531-AC-65")]
    fn projection(
        &mut self,
        id: &CheckedNodeId,
        operation: &filament_contract_model::CheckedApplicationOperation,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        let operand_term = arguments
            .first()
            .ok_or_else(|| fault("reader-record-projection-has-operand"))?;
        let operand_id = reference_target(operand_term)
            .ok_or_else(|| fault("reader-record-projection-has-operand"))?;
        let admitted_operation = operation
            .read()
            .map_err(|_| fault("reader-record-projection-has-admitted-field"))?;
        let Some(filament_contract_model::CheckedOperationMember::Field {
            declaration: field_declaration,
            name: field_name,
            read_form,
            population: _population,
        }) = admitted_operation.member
        else {
            return Err(fault("reader-record-projection-has-admitted-field").into());
        };
        if let Some(owner) = self
            .index
            .source_object_ids
            .and_then(|source_objects| source_objects.get(field_declaration))
        {
            let declarations = self
                .index
                .source_object_declarations
                .ok_or_else(|| fault("reader-source-object-field-has-declarations"))?;
            let declaration = declarations
                .iter()
                .find(|declaration| declaration.key() == *owner)
                .ok_or_else(|| fault("reader-source-object-owner-has-declaration"))?;
            let field = declaration
                .attributes()
                .iter()
                .find(|field| field.name() == field_name.as_ref())
                .ok_or_else(|| fault("reader-source-object-field-is-direct"))?;
            let operand = self.node(operand_id)?;
            let use_deref = matches!(&operand.body, CheckedTerm::Application { operation, .. } if operation.identity() == Some("filament.op.model.deref"));
            let explicit_deref = matches!(
                read_form,
                Some(filament_contract_model::CheckedFieldReadForm::ExplicitDeref)
            ) && matches!(
                &operand.body,
                CheckedTerm::Application { operation, .. }
                    if operation.identity() == Some("filament.op.model.deref")
            );
            let reference = match &operand.body {
                CheckedTerm::Application {
                    operation,
                    arguments,
                    ..
                } if operation.identity() == Some("filament.op.model.deref") => arguments
                    .first()
                    .ok_or_else(|| fault("reader-attribute-deref-has-operand"))?
                    .clone(),
                _ => operand_term.clone(),
            };
            let child = self.project_argument(id, &reference, context, locals)?;
            if explicit_deref && context == Context::Root {
                if let Some(node) = self.nodes.get_mut(child) {
                    node.absorbed = Some(operand_id.clone());
                }
            } else if context == Context::Root && use_deref {
                if let Some(node) = self.nodes.get_mut(child) {
                    node.use_absorbed = Some(operand_id.clone());
                }
            }
            return Ok((
                NodeKind::Attribute {
                    reference: child,
                    field: FieldRef::new(owner.clone(), field_name.to_string()),
                    optional: field.presence() == filament_exact::Presence::Optional,
                    derefed: matches!(
                        read_form,
                        Some(filament_contract_model::CheckedFieldReadForm::ExplicitDeref)
                    ),
                },
                vec![child],
            ));
        }
        let selected = self
            .index
            .identities
            .declaration_rows()
            .find(|row| row.structural_node == *field_declaration)
            .map(|row| &row.exact_identity);
        let object_owner = match selected {
            Some(filament_contract_model::SelectedExactIdentity::Object(owner)) => {
                Some(owner.clone())
            }
            None if self.index.print
                && self
                    .admitted()
                    .model_object_fields(field_declaration)
                    .is_ok() =>
            {
                Some(print_effective_id(&self.index.key(field_declaration)?))
            }
            _ => None,
        };
        if object_owner.is_some() {
            // A model attribute reads the reference under its `model.deref`.
            let operand = self.node(operand_id)?;
            let use_deref = matches!(&operand.body, CheckedTerm::Application { operation, .. } if operation.identity() == Some("filament.op.model.deref"));
            let explicit_deref = matches!(
                read_form,
                Some(filament_contract_model::CheckedFieldReadForm::ExplicitDeref)
            ) && matches!(
                &operand.body,
                CheckedTerm::Application { operation, .. }
                    if operation.identity() == Some("filament.op.model.deref")
            );
            let reference = match &operand.body {
                CheckedTerm::Application {
                    operation,
                    arguments,
                    ..
                } if operation.identity() == Some("filament.op.model.deref") => arguments
                    .first()
                    .ok_or_else(|| fault("reader-attribute-deref-has-operand"))?
                    .clone(),
                _ => operand_term.clone(),
            };
            let fields = self
                .admitted()
                .model_object_fields(field_declaration)
                .map_err(|_| fault("reader-field-declaration-is-admitted"))?;
            let field = fields
                .field(field_name)
                .ok_or_else(|| fault("reader-field-member-is-admitted"))?;
            let declaring = self
                .admitted()
                .structural_key(field.declaring_node_id())
                .ok_or_else(|| fault("reader-field-declaration-is-admitted"))?;
            let owner = match self
                .index
                .identities
                .declaration_rows()
                .find(|row| row.structural_node == *declaring)
                .map(|row| &row.exact_identity)
            {
                Some(filament_contract_model::SelectedExactIdentity::Object(owner)) => {
                    owner.clone()
                }
                None if self.index.print => print_effective_id(&self.index.key(declaring)?),
                _ => return Err(fault("reader-field-declaration-is-admitted").into()),
            };
            let optional = matches!(
                field.member_type(),
                Some(filament_contract_model::CheckedMemberType::Option(_))
            );
            let child = self.project_argument(id, &reference, context, locals)?;
            // The explicit `deref` stays a position of the slot's walk (FR-383)
            // with its own row, held by the reference it reads.
            if explicit_deref && context == Context::Root {
                if let Some(node) = self.nodes.get_mut(child) {
                    node.absorbed = Some(operand_id.clone());
                }
            } else if context == Context::Root && use_deref {
                if let Some(node) = self.nodes.get_mut(child) {
                    node.use_absorbed = Some(operand_id.clone());
                }
            }
            return Ok((
                NodeKind::Attribute {
                    reference: child,
                    field: FieldRef::new(owner.clone(), field_name.to_string()),
                    optional,
                    derefed: matches!(
                        read_form,
                        Some(filament_contract_model::CheckedFieldReadForm::ExplicitDeref)
                    ),
                },
                vec![child],
            ));
        }
        let ValueType::Composite(record_key) = &self.value_type(operand_id)? else {
            return Err(fault("reader-record-projection-operand-has-composite-type").into());
        };
        let record_key = record_key.clone();
        let selected_record = match selected {
            Some(filament_contract_model::SelectedExactIdentity::Record(key)) => Some(key),
            _ => None,
        };
        if selected_record != Some(&record_key) {
            // With no selected identity row for the field's declaring node,
            // its checked record declaration key must be the exact operand
            // identity; equal field shape is never evidence.
            let declaration_key = self
                .index
                .graph
                .key(field_declaration)
                .map_err(|_| fault("reader-record-field-node-has-wire-key"))?;
            let declaration = self
                .index
                .node(field_declaration)
                .ok_or_else(|| fault("reader-record-field-node-is-admitted"))?;
            let record_form = (has_form(declaration, WireTag::Model, WireForm::RecordValueType))
                || (has_form(declaration, WireTag::CompositeType, WireForm::Record));
            if !record_form || declaration_key != record_key {
                return Err(fault("reader-record-field-exact-type-matches-operand").into());
            }
        }
        // Selected model records retain field presence independently from
        // member-type projection, so nested option and collection types do not
        // require projecting the record's complete Exact type.
        let selected_presence = selected_record
            .map(|record| {
                let record_id = self
                    .index
                    .ids
                    .get(record)
                    .ok_or_else(|| fault("reader-selected-record-has-admitted-node"))?;
                let fields = self
                    .admitted()
                    .model_record_fields(record_id)
                    .map_err(|_| fault("reader-selected-record-fields-are-admitted"))?;
                let field = fields
                    .field(field_name.as_ref())
                    .ok_or_else(|| fault("reader-selected-record-field-is-admitted"))?;
                Ok::<_, InternalFault>(if field.optional() {
                    filament_exact::Presence::Optional
                } else {
                    filament_exact::Presence::Required
                })
            })
            .transpose()?;
        let presence = match selected_presence {
            Some(presence) => presence,
            None => {
                let from_view = [operand_id, field_declaration]
                    .into_iter()
                    .find_map(|node| {
                        let projection = self.index.projections.get(node)?.as_ref().ok()?;
                        let view = projection.record_view()?;
                        if view.record_key() != &record_key {
                            return None;
                        }
                        view.fields()
                            .iter()
                            .find(|field| field.name() == field_name.as_ref())
                            .map(|field| field.presence())
                    });
                from_view
                    .or(self.declared_member_presence(&record_key, field_name.as_ref())?)
                    .ok_or_else(|| BuildError::Unsupported {
                        reason: UnsupportedReason::MissingTypeRepresentation,
                        node: id.clone(),
                    })?
            }
        };
        let optional = presence == filament_exact::Presence::Optional;
        let child = self.project_argument(id, operand_term, context, locals)?;
        Ok((
            NodeKind::Field {
                operand: child,
                field: RecordField::new(record_key, field_name.to_string()),
                optional,
            },
            vec![child],
        ))
    }

    /// The presence of record member `field` as the admitted record
    /// declaration `record` declares it.
    fn declared_member_presence(
        &self,
        record: &NodeKey,
        field: &str,
    ) -> Result<Option<filament_exact::Presence>, InternalFault> {
        let declaration = self
            .index
            .ids
            .get(record)
            .and_then(|id| self.index.node(id))
            .ok_or_else(|| fault("reader-record-declaration-is-admitted"))?;
        if !has_form(declaration, WireTag::CompositeType, WireForm::Record) {
            return Ok(None);
        }
        let CheckedTerm::Aggregate { members, .. } = &declaration.body else {
            return Err(fault("reader-record-declaration-has-members"));
        };
        let member_type = members
            .iter()
            .find_map(|member| match member {
                CheckedTerm::Binding { name, value, .. } => {
                    use filament_contract_model::CheckedBindingNameKind as Kind;
                    let named = match name.kind() {
                        Kind::Parameters => "parameters",
                        Kind::Body => "body",
                        Kind::Optional => "optional",
                        Kind::Clause => "clause",
                        Kind::Other(name) => name,
                    };
                    (named == field).then(|| reference_target(value)).flatten()
                }
                _ => None,
            })
            .and_then(|target| self.index.node(target))
            .ok_or_else(|| fault("reader-record-field-member-is-admitted"))?;
        Ok(Some(
            if has_form(member_type, WireTag::CompositeType, WireForm::Option) {
                filament_exact::Presence::Optional
            } else {
                filament_exact::Presence::Required
            },
        ))
    }

    fn project_argument(
        &mut self,
        parent: &CheckedNodeId,
        argument: &CheckedTerm,
        context: Context,
        locals: &BTreeMap<CheckedNodeId, usize>,
    ) -> Result<usize, BuildError> {
        match argument {
            CheckedTerm::Reference { target } => self.project_node(target, context, locals),
            CheckedTerm::Literal { .. } => self.project_inline_literal(parent, argument),
            _ => Err(unsupported_operation(parent, "inline operand form")),
        }
    }

    /// The `quantity.convert` application `argument` names, with its operand.
    fn quantity_conversion<'a>(
        &'a self,
        argument: &'a CheckedTerm,
    ) -> Option<(&'a CheckedNodeId, &'a CheckedTerm)> {
        let id = reference_target(argument)?;
        let conversion = self.index.node(id)?;
        let CheckedTerm::Application {
            operation,
            arguments,
            ..
        } = &conversion.body
        else {
            return None;
        };
        (operation.identity() == Some("filament.op.quantity.convert"))
            .then(|| arguments.first().map(|operand| (id, operand)))
            .flatten()
    }

    fn value_type(&self, id: &CheckedNodeId) -> Result<ValueType, BuildError> {
        match node_value_type(&self.index.types(), id) {
            Ok(value_type) => Ok(value_type),
            Err(TypeError::Unsupported) => self
                .index
                .print
                .then(|| self.index.declared_type(id))
                .flatten()
                .ok_or_else(|| BuildError::Unsupported {
                    reason: UnsupportedReason::MissingTypeRepresentation,
                    node: id.clone(),
                }),
            Err(TypeError::Fault(fault)) => Err(BuildError::Fault(fault)),
        }
    }

    #[implements("FR-531-AC-77")]
    fn project_inline_literal(
        &mut self,
        parent: &CheckedNodeId,
        term: &CheckedTerm,
    ) -> Result<usize, BuildError> {
        let unsupported = || BuildError::Unsupported {
            reason: UnsupportedReason::MissingLiteralProjection,
            node: parent.clone(),
        };
        let literal = term
            .literal_read()
            .ok_or_else(|| fault("reader-inline-literal-is-typed"))?;
        // Aggregate thresholds carry an exact rational literal over the scalar
        // carrier. Its singleton domain is the source checker's literal domain.
        if let filament_contract_model::CheckedLiteralValue::Rational {
            numerator,
            denominator,
        } = &literal.value
        {
            if self
                .index
                .node(literal.type_id)
                .is_some_and(|node| has_form(node, WireTag::ScalarType, WireForm::Rational))
            {
                let value = filament_exact::Rational::new(numerator.clone(), denominator.clone())
                    .map_err(|_| unsupported())?;
                let point = |value: &filament_exact::Integer| {
                    filament_exact::IntegerInterval::new(value.clone(), value.clone())
                        .map_err(|_| unsupported())
                };
                let domain = filament_exact::RationalDomain::new(
                    point(value.numerator())?,
                    point(value.denominator())?,
                )
                .map_err(|_| unsupported())?;
                return Ok(self.push(ReaderProjectedNode::leaf(
                    NodeKind::Literal(CheckedLiteral(Value::Rational(value))),
                    ValueType::Rational(domain),
                )));
            }
        }
        let value =
            literal_value(literal.value, literal.type_id, self.index).ok_or_else(unsupported)?;
        let value_type = match self
            .index
            .projections
            .get(literal.type_id)
            .ok_or_else(unsupported)?
            .as_ref()
        {
            Ok(projection) => projection.value_type().clone(),
            Err(error)
                if error.form.as_deref().and_then(split_tag_form)
                    == Some((WireTag::ScalarType, WireForm::Text)) =>
            {
                ValueType::String
            }
            Err(error)
                if error.form.as_deref().and_then(split_tag_form)
                    == Some((WireTag::ScalarType, WireForm::Bytes)) =>
            {
                ValueType::Bytes
            }
            Err(error)
                if error.form.as_deref().and_then(split_tag_form)
                    == Some((WireTag::ScalarType, WireForm::JsonObject)) =>
            {
                ValueType::JsonObject
            }
            // A quantity literal is typed by its declared unit node, which has
            // no exact-type projection of its own; `project_literal_type`
            // reads the unit (FR-194-AC-13's `<= 5 ms` threshold).
            Err(_) => project_literal_type(literal.type_id, self.index).ok_or_else(unsupported)?,
        };
        Ok(self.push(ReaderProjectedNode::leaf(
            NodeKind::Literal(CheckedLiteral(value)),
            value_type,
        )))
    }
}

pub(crate) enum TypeError {
    Unsupported,
    Fault(InternalFault),
}

impl From<InternalFault> for TypeError {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

/// What reading the exact type of an admitted node needs: the package, the
/// selected identity witness, the nodes by id and the structural keys.
pub(crate) struct TypeReader<'a> {
    pub(crate) admitted: &'a CheckedPackageV2,
    pub(crate) identities: &'a filament_contract_model::SelectedExactIdentities,
    pub(crate) nodes: &'a BTreeMap<&'a CheckedNodeId, &'a CheckedSemanticNodeV2>,
    pub(crate) graph: &'a WireGraph,
    pub(crate) projections: &'a ExactProjections,
    pub(crate) source_object_ids: Option<&'a BTreeMap<CheckedNodeId, filament_exact::EffectiveId>>,
}

impl TypeReader<'_> {
    fn node(&self, id: &CheckedNodeId) -> Option<&CheckedSemanticNodeV2> {
        self.nodes.get(id).copied()
    }
}

/// The comparison family and operator a `filament.op.<family>.<operator>` order
/// identity names, `None` for any other identity.
#[ix_trace_rs::string_edge]
fn order_of(identity: &str) -> Option<(OrderedKind, OrderingOperator)> {
    let (family, operator) = identity.strip_prefix("filament.op.")?.split_once('.')?;
    let kind = match family {
        "integer" => OrderedKind::Integers,
        "rational" => OrderedKind::Rationals,
        "decimal" => OrderedKind::Decimals,
        "enum" => OrderedKind::Enums,
        "text" => OrderedKind::Texts,
        "quantity" => OrderedKind::Quantities,
        _ => return None,
    };
    let operator = match operator {
        "lt" => OrderingOperator::Less,
        "le" => OrderingOperator::LessOrEqual,
        "gt" => OrderingOperator::Greater,
        "ge" => OrderingOperator::GreaterOrEqual,
        _ => return None,
    };
    Some((kind, operator))
}

#[ix_trace_rs::string_edge]
fn arithmetic_operator(identity: &str) -> Option<ArithmeticOperator> {
    match identity.rsplit('.').next()? {
        "add" => Some(ArithmeticOperator::Add),
        "sub" => Some(ArithmeticOperator::Subtract),
        "mul" => Some(ArithmeticOperator::Multiply),
        "div" => Some(ArithmeticOperator::Divide),
        _ => None,
    }
}

/// The selected exact type of admitted node `id`, joining declared and
/// structural identities where IR's projection leaves the join to FSL.
#[implements("FR-940-AC-30", "FSpec-FR-828-AC-1")]
#[ix_trace_rs::string_edge]
pub(crate) fn node_value_type(
    index: &TypeReader<'_>,
    id: &CheckedNodeId,
) -> Result<ValueType, TypeError> {
    use filament_contract_model::ExactTypeProjectionErrorCode as Code;
    use filament_contract_model::SelectedExactIdentity as Identity;
    let error = match index
        .projections
        .get(id)
        .ok_or(TypeError::Unsupported)?
        .as_ref()
    {
        Ok(projection) => return Ok(projection.value_type().clone()),
        Err(error) => error,
    };
    if error.code == Code::UnsupportedExactType {
        if let Some(clock) = clock_reference_carrier_type(index, id)? {
            return Ok(clock);
        }
        let declaration = &index.node(id).ok_or(TypeError::Unsupported)?.semantic_type;
        if let Some(identity) = step_identity_carrier_type(index, declaration)? {
            return Ok(identity);
        }
    }
    if matches!(
        error.code,
        Code::UnsupportedExactType | Code::UnavailableIdentityWitness
    ) && error.form.as_deref().is_some_and(is_collection_bounds)
    {
        return collection_node_type(index, id);
    }
    if index
        .node(id)
        .and_then(|node| index.node(&node.semantic_type))
        .is_some_and(|node| {
            matches!(
                index.admitted.node_kind(&node.node_id),
                Some(filament_contract_model::CheckedNodeKind::CompositeType(
                    filament_contract_model::CompositeTypeForm::Sequence
                        | filament_contract_model::CompositeTypeForm::Set
                        | filament_contract_model::CompositeTypeForm::Bag
                        | filament_contract_model::CompositeTypeForm::OrderedSet
                ))
            )
        })
    {
        return collection_node_type(index, id);
    }
    let unresolved = matches!(
        error.code,
        Code::UnsupportedExactType | Code::UnresolvedSelectedDeclaration
    );
    // IR names the first failing type node inside the requested type. A
    // scalar failure types the requested node only when that node is the
    // scalar itself or has it as its semantic type; a record whose member
    // names the scalar is not that scalar (a `Recovery` whose `receipts` are
    // quantities of a source-owned unit is no quantity).
    let own = index.node(id).map(|node| &node.semantic_type);
    let at = error.at.as_deref();
    let scalar_at = at.filter(|failed| *failed == id || own == Some(failed));
    if matches!(
        error.code,
        Code::UnsupportedExactType
            | Code::UnresolvedSelectedDeclaration
            | Code::UnavailableIdentityWitness
    ) {
        if let Some(tuple) = scalar_at.and_then(|declaration| {
            index
                .identities
                .model_tuple_rows()
                .find(|row| row.structural_node == *declaration)
        }) {
            return Ok(ValueType::Composite(tuple.node_key.clone()));
        }
    }
    if unresolved {
        if let Some(declaration) = own.and_then(|declaration| index.node(declaration)) {
            if declaration.node_tag.as_ref() == "bounded_domain"
                && declaration.semantic_form.as_ref() == "model_population"
            {
                return population_node_type(index, &declaration.node_id);
            }
            if has_form(declaration, WireTag::CompositeType, WireForm::Reference) {
                return reference_node_type(index, &declaration.node_id);
            }
            // Keep an option's wrappers and its already represented leaf,
            // including the selected object identity of an optional lookup.
            if has_form(declaration, WireTag::CompositeType, WireForm::Option) {
                return declared_value_type(index, &declaration.node_id);
            }
        }
    }
    let selected = |declaration: &CheckedNodeId| {
        index
            .identities
            .declaration_rows()
            .find(|row| row.structural_node == *declaration)
            .map(|row| &row.exact_identity)
    };
    // A checked declaration node of `form` is itself the exact structural
    // identity when no selected identity row exists; equal shape never is.
    let structural = |declaration: &CheckedNodeId, tag: WireTag, form: WireForm| {
        index
            .node(declaration)
            .filter(|node| has_form(node, tag, form))
            .and_then(|_| index.graph.key(declaration).ok())
    };
    if error.code == Code::UnsupportedExactType
        && error.form.as_deref() == Some("bounded_domain/rational_range")
    {
        let declaration = scalar_at.ok_or(TypeError::Unsupported)?;
        return rational_range_type(index.node(declaration).ok_or(TypeError::Unsupported)?);
    }
    if error.code == Code::UnsupportedExactType
        && error.form.as_deref() == Some("bounded_domain/decimal_range")
    {
        let declaration = scalar_at.ok_or(TypeError::Unsupported)?;
        return Ok(crate::checked_v2::decimal_range_type(
            index.admitted,
            declaration,
        )?);
    }
    if unresolved && error.form.as_deref() == Some("bounded_domain/float_rounding") {
        // Only the requested node's own float type is typed here; a float
        // nested in an option, collection, tuple, record or map is refused
        // like the sibling scalar forms.
        let declaration = scalar_at.ok_or(TypeError::Unsupported)?;
        return Ok(crate::checked_v2::float_rounding_type(
            index.admitted,
            declaration,
        )?);
    }
    match error.form.as_deref().and_then(split_tag_form) {
        Some((WireTag::ScalarType, WireForm::Text)) if unresolved => {
            index
                .node(scalar_at.ok_or(TypeError::Unsupported)?)
                .filter(|node| has_form(node, WireTag::ScalarType, WireForm::Text))
                .ok_or_else(|| fault("reader-string-type-has-checked-form"))?;
            Ok(ValueType::String)
        }
        Some((WireTag::ScalarType, form @ (WireForm::Bytes | WireForm::JsonObject)))
            if unresolved =>
        {
            index
                .node(scalar_at.ok_or(TypeError::Unsupported)?)
                .filter(|node| has_form(node, WireTag::ScalarType, form))
                .ok_or_else(|| fault("reader-native-scalar-type-has-checked-form"))?;
            Ok(if form == WireForm::Bytes {
                ValueType::Bytes
            } else {
                ValueType::JsonObject
            })
        }
        Some((WireTag::CompositeType, WireForm::Record)) if unresolved => {
            let declaration = at.ok_or_else(|| fault("reader-record-type-error-has-node"))?;
            let key = match selected(declaration) {
                Some(Identity::Record(key)) => Some(key.clone()),
                _ => structural(declaration, WireTag::CompositeType, WireForm::Record),
            }
            .ok_or_else(|| fault("reader-record-type-has-exact-identity"))?;
            Ok(ValueType::Composite(key))
        }
        Some((WireTag::ScalarType, WireForm::Unit)) if unresolved => {
            let declaration = scalar_at.ok_or(TypeError::Unsupported)?;
            let unit = declared_unit(index, declaration)
                .ok_or_else(|| fault("reader-unit-has-exact-identity"))?;
            Ok(ValueType::Quantity(unit))
        }
        Some((WireTag::ScalarType, WireForm::CompoundUnit)) if unresolved => {
            let unit_node = scalar_at.ok_or(TypeError::Unsupported)?;
            let unit = crate::checked_v2::compound_unit(index.admitted, unit_node)
                .ok_or_else(|| fault("reader-compound-unit-has-exact-identity"))?;
            Ok(ValueType::Quantity(unit))
        }
        _ => {
            // A package-local record or unit is typed by its checked
            // semantic-type declaration, the node's exact structural identity.
            let semantic_type = &index
                .node(id)
                .ok_or_else(|| fault("reader-expression-child-is-admitted"))?
                .semantic_type;
            if error.code == Code::UnresolvedSelectedDeclaration {
                let record = match selected(semantic_type) {
                    Some(Identity::Record(key)) => Some(key.clone()),
                    _ => structural(semantic_type, WireTag::Model, WireForm::RecordValueType),
                };
                if let Some(key) = record {
                    return Ok(ValueType::Composite(key));
                }
            }
            if unresolved
                && error.form.as_deref().and_then(split_tag_form)
                    == Some((WireTag::ScalarType, WireForm::Dimension))
            {
                if let Some(unit) = declared_unit(index, semantic_type) {
                    return Ok(ValueType::Quantity(unit));
                }
            }
            Err(TypeError::Unsupported)
        }
    }
}

/// The identity of the declared unit node `declaration`: its selected identity
/// row, or else its own structural key.
fn declared_unit(
    index: &TypeReader<'_>,
    declaration: &CheckedNodeId,
) -> Option<filament_exact::UnitId> {
    declared_unit_of(index.identities, declaration, || {
        index
            .node(declaration)
            .filter(|node| has_form(node, WireTag::ScalarType, WireForm::Unit))
            .and_then(|_| index.graph.key(declaration).ok())
    })
}

/// The one rule that names a declared unit: its selected identity row, or
/// else the unit its own structural key declares, which `own_key` supplies
/// only for a unit node.
fn declared_unit_of(
    identities: &filament_contract_model::SelectedExactIdentities,
    declaration: &CheckedNodeId,
    own_key: impl FnOnce() -> Option<NodeKey>,
) -> Option<filament_exact::UnitId> {
    let selected = identities
        .declaration_rows()
        .find(|row| row.structural_node == *declaration)
        .map(|row| &row.exact_identity);
    if let Some(filament_contract_model::SelectedExactIdentity::DeclaredUnit(unit)) = selected {
        return Some(unit.clone());
    }
    own_key().map(filament_exact::UnitId::declared)
}

/// One `Option` or collection layer a type node wraps around its leaf type.
enum TypeLayer {
    Option,
    Collection(
        filament_exact::CollectionKind,
        Option<filament_exact::CardinalityBound>,
    ),
}

/// The collection kind a composite type node of kind `kind` is, `None` for any
/// other node.
fn collection_kind(
    kind: Option<filament_contract_model::CheckedNodeKind>,
) -> Option<filament_exact::CollectionKind> {
    use filament_contract_model::{CheckedNodeKind, CompositeTypeForm};
    use filament_exact::CollectionKind;
    match kind? {
        CheckedNodeKind::CompositeType(CompositeTypeForm::Sequence) => {
            Some(CollectionKind::Sequence)
        }
        CheckedNodeKind::CompositeType(CompositeTypeForm::Set) => Some(CollectionKind::Set),
        CheckedNodeKind::CompositeType(CompositeTypeForm::Bag) => Some(CollectionKind::Bag),
        CheckedNodeKind::CompositeType(CompositeTypeForm::OrderedSet) => {
            Some(CollectionKind::OrderedSet)
        }
        _ => None,
    }
}

/// The bounds a `collection_bounds` node states.
fn cardinality_bound(
    node: &CheckedSemanticNodeV2,
) -> Result<filament_exact::CardinalityBound, TypeError> {
    let (Some(min), Some(max)) = (
        bound_member(&node.body, "min"),
        bound_member(&node.body, "max"),
    ) else {
        return Err(fault("reader-type-collection-bounds-are-admitted").into());
    };
    filament_exact::CardinalityBound::new(min, max)
        .map_err(|_| fault("reader-type-collection-bounds-are-ordered").into())
}

/// The bounded map the `collection_bounds` node `bounds` declares: the key and
/// value types of the map node under it, inside the node's own bounds. Bounds
/// over anything else are unsupported.
#[implements("FR-740-AC-6")]
fn bounded_map_type(
    index: &TypeReader<'_>,
    bounds: &CheckedSemanticNodeV2,
) -> Result<ValueType, TypeError> {
    let base = node_value_type(index, &bounds.semantic_type)?;
    let ValueType::Map(map) = &base else {
        return Err(TypeError::Unsupported);
    };
    let map = filament_exact::MapType::new(
        map.key().clone(),
        map.values().clone(),
        Some(cardinality_bound(bounds)?),
    )
    .map_err(|_| fault("reader-type-map-key-is-a-leaf"))?;
    Ok(ValueType::map(map))
}

/// The `Option` and collection layers of type node `id`, outermost first, with
/// the leaf type node under them. Cardinality bounds belong to the collection
/// layer they constrain; bounds over any other node (a map) are the leaf
/// itself, so no bound is ever dropped. `None` for a type that reaches no
/// leaf: a recursive type stays unsupported instead of looping.
fn type_layers<'a>(
    index: &'a TypeReader<'_>,
    id: &'a CheckedNodeId,
) -> Result<Option<(Vec<TypeLayer>, &'a CheckedSemanticNodeV2)>, TypeError> {
    use filament_contract_model::{BoundedDomainForm, CheckedNodeKind, CompositeTypeForm};
    let mut current = id;
    let mut layers = Vec::new();
    // A finite type cannot revisit a type node.
    for _ in 0..=index.nodes.len() {
        let node = index.node(current).ok_or(TypeError::Unsupported)?;
        let (wrapper, layer) = match index.admitted.node_kind(current) {
            Some(CheckedNodeKind::BoundedDomain(BoundedDomainForm::CollectionBounds)) => {
                let bound = cardinality_bound(node)?;
                let base = index
                    .node(&node.semantic_type)
                    .ok_or(TypeError::Unsupported)?;
                let Some(kind) = collection_kind(index.admitted.node_kind(&base.node_id)) else {
                    return Ok(Some((layers, node)));
                };
                (base, TypeLayer::Collection(kind, Some(bound)))
            }
            Some(CheckedNodeKind::CompositeType(CompositeTypeForm::Option)) => {
                (node, TypeLayer::Option)
            }
            kind => match collection_kind(kind) {
                Some(kind) => (node, TypeLayer::Collection(kind, None)),
                None => return Ok(Some((layers, node))),
            },
        };
        let CheckedTerm::Aggregate { members, .. } = &wrapper.body else {
            return Err(fault("reader-type-layer-has-admitted-aggregate").into());
        };
        let [CheckedTerm::Reference { target }] = members.as_slice() else {
            return Err(fault("reader-type-layer-has-one-element").into());
        };
        layers.push(layer);
        current = target;
    }
    Ok(None)
}

/// `leaf` inside `layers`, which are listed outermost first.
fn wrap_layers(leaf: ValueType, layers: Vec<TypeLayer>) -> ValueType {
    layers
        .into_iter()
        .rev()
        .fold(leaf, |value, layer| match layer {
            TypeLayer::Option => ValueType::option(value),
            TypeLayer::Collection(kind, bound) => {
                ValueType::collection(filament_exact::CollectionType::new(kind, value, bound))
            }
        })
}

/// FSL supplies the runtime meaning of the admitted Clock-reference leaf;
/// the already admitted Option/collection nodes retain their exact wrappers.
/// Other leaves remain the shared exact projection's responsibility.
fn clock_reference_carrier_type(
    index: &TypeReader<'_>,
    id: &CheckedNodeId,
) -> Result<Option<ValueType>, TypeError> {
    use filament_contract_model::{CheckedNodeKind, ScalarTypeForm};
    let Some(carrier) = index.node(id).map(|node| &node.semantic_type) else {
        return Ok(None);
    };
    let Some((layers, leaf)) = type_layers(index, carrier)? else {
        return Ok(None);
    };
    if index.admitted.node_kind(&leaf.node_id)
        != Some(CheckedNodeKind::ScalarType(ScalarTypeForm::ClockReference))
    {
        return Ok(None);
    }
    Ok(Some(wrap_layers(
        fsl_semantics::model::clock_reference::reference_type(),
        layers,
    )))
}

/// The admitted identity declaration supplies the runtime composite key;
/// its option wrappers retain the identity instead of erasing it to Bytes.
#[implements("FSpec-FR-828-AC-1", "FSpec-FR-828-AC-3")]
fn step_identity_carrier_type(
    index: &TypeReader<'_>,
    declaration: &CheckedNodeId,
) -> Result<Option<ValueType>, TypeError> {
    let Some((layers, leaf)) = type_layers(index, declaration)? else {
        return Ok(None);
    };
    let CheckedTerm::StepIdentityType { kind } = leaf.body else {
        return Ok(None);
    };
    let identity = fsl_semantics::source::step_identity_value_type(kind, &leaf.node_id.package)
        .ok_or_else(|| fault("reader-step-identity-has-canonical-type"))?;
    Ok(Some(wrap_layers(identity, layers)))
}

/// The type the type node `id` declares, as a source-object row's data entry
/// names it (FSL FR-740 "Source objects"). [`node_value_type`] types a value
/// node by its semantic type; read that way, a bounded type node would give its
/// unbounded base, so the bounds are read from the node itself. A bounded form
/// this does not read is unsupported, never widened to its base.
#[implements("FR-740-AC-6")]
pub(crate) fn declared_value_type(
    index: &TypeReader<'_>,
    id: &CheckedNodeId,
) -> Result<ValueType, TypeError> {
    use filament_contract_model::{
        BoundedDomainForm, CheckedNodeKind, CompositeTypeForm, ScalarTypeForm,
    };
    let (layers, leaf) = type_layers(index, id)?.ok_or(TypeError::Unsupported)?;
    let value = match index.admitted.node_kind(&leaf.node_id) {
        Some(CheckedNodeKind::BoundedDomain(BoundedDomainForm::IntegerRange)) => {
            integer_range_type(leaf)?
        }
        Some(CheckedNodeKind::BoundedDomain(BoundedDomainForm::TextBounds)) => {
            text_bounds_type(leaf)?
        }
        Some(CheckedNodeKind::BoundedDomain(BoundedDomainForm::DecimalRange)) => {
            crate::checked_v2::decimal_range_type(index.admitted, &leaf.node_id)?
        }
        // Bounds no layer took are a map's.
        Some(CheckedNodeKind::BoundedDomain(BoundedDomainForm::CollectionBounds)) => {
            bounded_map_type(index, leaf)?
        }
        Some(CheckedNodeKind::CompositeType(CompositeTypeForm::Reference)) => {
            reference_node_type(index, &leaf.node_id)?
        }
        // A quantity's type node is its unit's own node.
        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Unit)) => ValueType::Quantity(
            declared_unit(index, &leaf.node_id)
                .ok_or_else(|| fault("reader-unit-has-exact-identity"))?,
        ),
        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::CompoundUnit)) => ValueType::Quantity(
            crate::checked_v2::compound_unit(index.admitted, &leaf.node_id)
                .ok_or_else(|| fault("reader-compound-unit-has-exact-identity"))?,
        ),
        // Any other node declares a type only when it is its own semantic type.
        _ if leaf.semantic_type == leaf.node_id => node_value_type(index, &leaf.node_id)?,
        _ => return Err(TypeError::Unsupported),
    };
    Ok(wrap_layers(value, layers))
}

/// A reference retains the selected model object's effective identity.
fn reference_node_type(
    index: &TypeReader<'_>,
    declaration: &CheckedNodeId,
) -> Result<ValueType, TypeError> {
    let reference = index.node(declaration).ok_or(TypeError::Unsupported)?;
    if !has_form(reference, WireTag::CompositeType, WireForm::Reference) {
        return Err(TypeError::Unsupported);
    }
    let CheckedTerm::Aggregate { members, .. } = &reference.body else {
        return Err(TypeError::Unsupported);
    };
    let [CheckedTerm::Reference { target }] = members.as_slice() else {
        return Err(TypeError::Unsupported);
    };
    if let Some(identity) =
        index
            .identities
            .declaration_rows()
            .find_map(|row| match &row.exact_identity {
                filament_contract_model::SelectedExactIdentity::Object(identity)
                    if row.structural_node == *target =>
                {
                    Some(ValueType::Reference(identity.clone()))
                }
                _ => None,
            })
    {
        return Ok(identity);
    }
    index
        .source_object_ids
        .and_then(|identities| identities.get(target))
        .cloned()
        .map(ValueType::Reference)
        .ok_or(TypeError::Unsupported)
}

/// The admitted population node distinguishes no maximum from a zero maximum.
#[ix_trace_rs::string_edge]
fn population_node_type(
    index: &TypeReader<'_>,
    declaration: &CheckedNodeId,
) -> Result<ValueType, TypeError> {
    let population = index.node(declaration).ok_or(TypeError::Unsupported)?;
    if population.node_tag.as_ref() != "bounded_domain"
        || population.semantic_form.as_ref() != "model_population"
    {
        return Err(TypeError::Unsupported);
    }
    let set = index
        .node(&population.semantic_type)
        .filter(|node| {
            matches!(
                index.admitted.node_kind(&node.node_id),
                Some(filament_contract_model::CheckedNodeKind::CompositeType(
                    filament_contract_model::CompositeTypeForm::Set
                ))
            )
        })
        .ok_or(TypeError::Unsupported)?;
    let CheckedTerm::Aggregate { members, .. } = &set.body else {
        return Err(TypeError::Unsupported);
    };
    let [CheckedTerm::Reference { target }] = members.as_slice() else {
        return Err(TypeError::Unsupported);
    };
    reference_node_type(index, target)?;
    let CheckedTerm::Aggregate { members, .. } = &population.body else {
        return Err(TypeError::Unsupported);
    };
    let maximum = match members.as_slice() {
        [] => None,
        [CheckedTerm::Binding { name, value, .. }] if name.as_ref() == "max" => {
            let Some(filament_contract_model::CheckedLiteralValue::Integer(maximum)) =
                value.literal_read().map(|literal| literal.value)
            else {
                return Err(TypeError::Unsupported);
            };
            Some(
                maximum
                    .to_string()
                    .parse()
                    .map_err(|_| TypeError::Unsupported)?,
            )
        }
        _ => return Err(TypeError::Unsupported),
    };
    Ok(ValueType::Population(maximum))
}

/// `#[string_edge]`: `form` is the admitted `tag/form` wire word an IR type
/// error names.
#[ix_trace_rs::string_edge]
fn is_collection_bounds(form: &str) -> bool {
    form == "bounded_domain/collection_bounds"
}

/// The `Rational[nmin, nmax; dmin, dmax]` a `rational_range` node holds, its
/// four bounds exact integers.
#[ix_trace_rs::string_edge]
pub(crate) fn rational_range_type(node: &CheckedSemanticNodeV2) -> Result<ValueType, TypeError> {
    let interval = |lower: &str, upper: &str| integer_interval(&node.body, lower, upper);
    let numerator = interval("numerator_min", "numerator_max").ok_or(TypeError::Unsupported)?;
    let denominator =
        interval("denominator_min", "denominator_max").ok_or(TypeError::Unsupported)?;
    filament_exact::RationalDomain::new(numerator, denominator)
        .map(ValueType::Rational)
        .map_err(|_| TypeError::Unsupported)
}

/// The `Int[min, max]` an `integer_range` node holds.
#[ix_trace_rs::string_edge]
pub(crate) fn integer_range_type(node: &CheckedSemanticNodeV2) -> Result<ValueType, TypeError> {
    integer_interval(&node.body, "min", "max")
        .map(ValueType::Int)
        .ok_or(TypeError::Unsupported)
}

/// The `Text[min, max; profile]` a `text_bounds` node holds.
#[ix_trace_rs::string_edge]
fn text_bounds_type(node: &CheckedSemanticNodeV2) -> Result<ValueType, TypeError> {
    let read = || {
        let profile = match literal_member(&node.body, "text_profile")? {
            filament_contract_model::CheckedLiteralValue::Text(code) => {
                filament_exact::TextProfile::from_code(code)?
            }
            _ => return None,
        };
        filament_exact::TextType::new(
            bound_member(&node.body, "min")?,
            bound_member(&node.body, "max")?,
            profile,
        )
        .ok()
    };
    read().map(ValueType::Text).ok_or(TypeError::Unsupported)
}

/// The literal the member `wanted` of a bounds node holds.
#[ix_trace_rs::string_edge]
fn literal_member<'a>(
    body: &'a CheckedTerm,
    wanted: &str,
) -> Option<filament_contract_model::CheckedLiteralValue<'a>> {
    let CheckedTerm::Aggregate { members, .. } = body else {
        return None;
    };
    members.iter().find_map(|member| {
        let CheckedTerm::Binding { name, value, .. } = member else {
            return None;
        };
        (name.as_ref() == wanted).then(|| value.literal_read().map(|literal| literal.value))?
    })
}

/// The exact integer the member `wanted` of a bounds node holds.
fn integer_member(body: &CheckedTerm, wanted: &str) -> Option<filament_exact::Integer> {
    match literal_member(body, wanted)? {
        filament_contract_model::CheckedLiteralValue::Integer(value) => {
            value.to_string().parse().ok()
        }
        _ => None,
    }
}

/// The interval between the integer members `lower` and `upper` of a bounds
/// node.
fn integer_interval(
    body: &CheckedTerm,
    lower: &str,
    upper: &str,
) -> Option<filament_exact::IntegerInterval> {
    filament_exact::IntegerInterval::new(integer_member(body, lower)?, integer_member(body, upper)?)
        .ok()
}

/// The count a `min` or `max` member of a bounds node holds.
#[ix_trace_rs::string_edge]
fn bound_member(body: &CheckedTerm, wanted: &str) -> Option<u64> {
    integer_member(body, wanted)?.to_string().parse().ok()
}

/// The exact type of a node whose semantic type is a collection, optionally
/// cardinality-bounded. IR's projection reads a collection only as a record member, so
/// the join is FSL's: the bounds node gives the cardinality, the collection
/// type node the kind and its element. References retain their selected
/// object identity directly; other elements use IR's projection of a node
/// that has the element as its semantic type.
#[ix_trace_rs::string_edge]
fn collection_node_type(
    index: &TypeReader<'_>,
    id: &CheckedNodeId,
) -> Result<ValueType, TypeError> {
    let semantic_type = index
        .node(id)
        .and_then(|node| index.node(&node.semantic_type))
        .ok_or_else(|| fault("reader-collection-type-node-is-admitted"))?;
    let (collection, bound) = if semantic_type.node_tag.as_ref() == "bounded_domain"
        && semantic_type.semantic_form.as_ref() == "collection_bounds"
    {
        let (Some(minimum), Some(maximum)) = (
            bound_member(&semantic_type.body, "min"),
            bound_member(&semantic_type.body, "max"),
        ) else {
            return Err(fault("reader-collection-bounds-are-integers").into());
        };
        let bound = filament_exact::CardinalityBound::new(minimum, maximum)
            .map_err(|_| fault("reader-collection-bounds-are-ordered"))?;
        let collection = index
            .node(&semantic_type.semantic_type)
            .filter(|node| node.node_tag.as_ref() == "composite_type")
            .ok_or_else(|| fault("reader-collection-type-node-is-admitted"))?;
        (collection, Some(bound))
    } else {
        (semantic_type, None)
    };
    let kind = match collection.semantic_form.as_ref() {
        "sequence" => filament_exact::CollectionKind::Sequence,
        "set" => filament_exact::CollectionKind::Set,
        "bag" => filament_exact::CollectionKind::Bag,
        "ordered_set" => filament_exact::CollectionKind::OrderedSet,
        _ => return Err(TypeError::Unsupported),
    };
    let element = match &collection.body {
        CheckedTerm::Aggregate { members, .. } => match members.as_slice() {
            [CheckedTerm::Reference { target }] => target,
            _ => return Err(fault("reader-collection-type-has-one-element").into()),
        },
        _ => return Err(fault("reader-collection-type-has-one-element").into()),
    };
    let element = if index
        .node(element)
        .is_some_and(|node| has_form(node, WireTag::CompositeType, WireForm::Reference))
    {
        reference_node_type(index, element)?
    } else {
        let witness = index
            .nodes
            .values()
            .find(|node| node.semantic_type == *element && node.node_id != *id)
            .ok_or(TypeError::Unsupported)?;
        node_value_type(index, &witness.node_id)?
    };
    Ok(ValueType::collection(filament_exact::CollectionType::new(
        kind, element, bound,
    )))
}

/// `#[string_edge]`: `name` is an admitted binding key in the parameter wire
/// form.
#[ix_trace_rs::string_edge]
pub(crate) fn parameter_name(term: &CheckedTerm) -> Option<&str> {
    let CheckedTerm::Aggregate { members, .. } = term else {
        return None;
    };
    members.iter().find_map(|member| {
        let CheckedTerm::Binding { name, value, .. } = member else {
            return None;
        };
        (name.as_ref() == "name").then(|| match value.literal_read()?.value {
            filament_contract_model::CheckedLiteralValue::Text(name) => Some(name),
            _ => None,
        })?
    })
}

/// The `level` binding of a parameter node's body.
///
/// `#[string_edge]`: `name` is an admitted binding key in the parameter wire
/// form.
#[ix_trace_rs::string_edge]
fn parameter_level(term: &CheckedTerm) -> Option<u64> {
    let CheckedTerm::Aggregate { members, .. } = term else {
        return None;
    };
    members.iter().find_map(|member| {
        let CheckedTerm::Binding { name, value, .. } = member else {
            return None;
        };
        if name.as_ref() != "level" {
            return None;
        }
        match value.literal_read()?.value {
            filament_contract_model::CheckedLiteralValue::Integer(level) => {
                level.to_string().parse().ok()
            }
            _ => None,
        }
    })
}

fn reference_target(term: &CheckedTerm) -> Option<&CheckedNodeId> {
    match term {
        CheckedTerm::Reference { target } => Some(target),
        _ => None,
    }
}

fn member_position(members: &[CheckedTerm], wanted: &str) -> Option<usize> {
    members.iter().position(|candidate| match candidate {
        CheckedTerm::Binding { name, .. } => matches!(
            name.kind(),
            filament_contract_model::CheckedBindingNameKind::Other(name) if name == wanted
        ),
        _ => false,
    })
}

/// The members of the union a node is typed by: a source union's checked
/// bindings, or a selected model union's joined row. A member's position is
/// its place in the declaration the value type carries: declaration order for
/// a source union, canonical case-name rank for a model union.
enum UnionMembers<'a> {
    Source(&'a [CheckedTerm]),
    Model(&'a filament_contract_model::SelectedModelUnionRow),
}

impl UnionMembers<'_> {
    fn position(&self, wanted: &str) -> Option<usize> {
        match self {
            Self::Source(members) => member_position(members, wanted),
            Self::Model(row) => row
                .cases
                .iter()
                .position(|case| case.name.as_ref() == wanted),
        }
    }
}

/// A wire location as the evaluator's `Location`; `None` for an ordinal no
/// `usize` holds.
fn location(admitted: &CheckedProtocolLocation) -> Option<Location> {
    let origin = match &admitted.origin {
        filament_contract_model::CheckedProtocolLocationOrigin::TypeDeclaration { name } => {
            Origin::TypeDeclaration {
                name: name.to_string(),
            }
        }
        filament_contract_model::CheckedProtocolLocationOrigin::ProtocolAttempt {
            protocol,
            attempt,
        } => Origin::ProtocolAttempt {
            protocol: usize::try_from(*protocol).ok()?,
            attempt: usize::try_from(*attempt).ok()?,
        },
    };
    let path = admitted
        .path
        .iter()
        .map(|ordinal| match ordinal {
            filament_contract_model::CheckedKeyOrdinal::Safe(value) => usize::try_from(*value).ok(),
            filament_contract_model::CheckedKeyOrdinal::BeyondSafe(value) => {
                value.parse::<usize>().ok()
            }
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Location::at(origin, &path))
}

/// Reconstruct through the admitted lending cursor. An exhausted cursor or an
/// unrepresentable coordinate fails the whole function before any projection
/// node receives a location.
struct CapturedBodyLocation {
    location: Location,
    occurrence: filament_contract_model::CheckedOccurrence,
}

fn reconstructed_body_locations(
    admitted: &CheckedPackageV2,
    function: &CheckedNodeId,
    work_limit: u64,
) -> Result<BTreeMap<CheckedNodeId, Vec<CapturedBodyLocation>>, InternalFault> {
    let mut rows: BTreeMap<CheckedNodeId, Vec<CapturedBodyLocation>> = BTreeMap::new();
    let mut cursor = admitted
        .body_locations(function, work_limit)
        .map_err(|_| fault("admitted-body-locations-reconstruct"))?;
    let mut previous = Location::root(Origin::Expression);
    while let Some(view) = cursor
        .next_location()
        .map_err(|_| fault("admitted-body-locations-reconstruct"))?
    {
        let location = body_location(&view.row.location, &previous)
            .ok_or_else(|| fault("body-location-coordinates-fit"))?;
        previous = location.clone();
        let occurrence = view.row.occurrence.clone();
        rows.entry(view.row.application.clone())
            .or_default()
            .push(CapturedBodyLocation {
                location,
                occurrence,
            });
    }
    Ok(rows)
}

/// This projection predates a caller-owned work meter. Bound reconstruction
/// from the admitted DAG instead: count lending-cursor tasks with memoized
/// subtree costs, retaining multiplicity at shared references. No full paths
/// are rebuilt to establish the allowance. Overflow or a cycle is a fault.
fn body_location_allowance(admitted: &CheckedPackageV2, function: &CheckedNodeId) -> Option<u64> {
    let nodes: BTreeMap<_, _> = admitted
        .resolved_graph()
        .nodes
        .iter()
        .map(|node| (&node.node_id, node))
        .collect();
    let function = nodes.get(function)?;
    let CheckedTerm::Aggregate { members, .. } = &function.body else {
        return None;
    };
    let start = members.iter().find_map(|term| match term {
        CheckedTerm::Binding { name, value, .. }
            if name.kind() == filament_contract_model::CheckedBindingNameKind::Body =>
        {
            Some(value.as_ref())
        }
        _ => None,
    })?;
    let mut pending = Vec::new();
    if let CheckedTerm::Reference { target } = start {
        if target.package.as_ref() == admitted.name() {
            pending.push((target, false));
        }
    }
    let root = pending.first().map(|(id, _)| *id);
    let mut costs: BTreeMap<&CheckedNodeId, Option<u64>> = BTreeMap::new();
    while let Some((id, finish)) = pending.pop() {
        if !finish && costs.contains_key(id) {
            costs.get(id).copied().flatten()?;
            continue;
        }
        let node = nodes.get(id)?;
        let mut terms = vec![&node.body];
        let mut own = 1_u64; // One Node task, then every inline Term task.
        let mut children = Vec::new();
        while let Some(term) = terms.pop() {
            own = own.checked_add(1)?;
            match term {
                CheckedTerm::Reference { target } => {
                    if target.package.as_ref() != admitted.name() {
                        continue;
                    }
                    if let Some(child) = nodes.get(target) {
                        if has_tag(child, WireTag::Expression)
                            || has_form(child, WireTag::Value, WireForm::RecordValue)
                            || has_form(child, WireTag::Value, WireForm::TupleValue)
                        {
                            children.push(target);
                        }
                    }
                }
                CheckedTerm::Application { arguments, .. } => terms.extend(arguments),
                CheckedTerm::Aggregate { members, .. } => terms.extend(members),
                CheckedTerm::Binding { value, .. } => terms.push(value),
                _ => {}
            }
        }
        if finish {
            let total = children.into_iter().try_fold(own, |total, child| {
                total.checked_add(costs.get(child).copied().flatten()?)
            })?;
            costs.insert(id, Some(total));
        } else {
            costs.insert(id, None);
            pending.push((id, true));
            pending.extend(children.into_iter().rev().map(|child| (child, false)));
        }
    }
    let tasks = root.map_or(Some(0), |root| costs.get(root).copied().flatten())?;
    let rows = &admitted.checked_term_data()?.body_locations;
    let mut encoded = 0_u64;
    for row in rows {
        encoded = encoded.checked_add(row.location.up)?;
        encoded = encoded.checked_add(u64::try_from(row.location.down.len()).ok()?)?;
        for ordinal in &row.location.down {
            if let filament_contract_model::CheckedKeyOrdinal::BeyondSafe(text) = ordinal {
                encoded = encoded.checked_add(u64::try_from(text.len()).ok()?)?;
            }
        }
    }
    // Each task pays at most three traversal/push charges. Doubling pending
    // capacity costs less than two tasks per task; six leaves slack for the
    // first allocation. Three encoded units cover deltas and doubled path
    // capacity. Setup pays nodes, all rows twice, and matching rows once.
    tasks
        .checked_mul(6)?
        .checked_add(u64::try_from(nodes.len()).ok()?)?
        .checked_add(u64::try_from(rows.len()).ok()?.checked_mul(3)?)?
        .checked_add(encoded.checked_mul(3)?)?
        .checked_add(16)
}

/// The checker's location of a function-body term, as its row captured it.
fn body_location(admitted: &CheckedBodyLocation, previous: &Location) -> Option<Location> {
    let CheckedBodyLocationOrigin::FunctionBody { name, index, .. } = &admitted.origin;
    let origin = Origin::Body {
        function: name.to_string(),
        index: usize::try_from(*index).ok()?,
    };
    let mut location = previous.clone();
    for _ in 0..admitted.up {
        location = location.parent()?;
    }
    location.origin = origin;
    for ordinal in &admitted.down {
        let index = match ordinal {
            filament_contract_model::CheckedKeyOrdinal::Safe(value) => usize::try_from(*value).ok(),
            filament_contract_model::CheckedKeyOrdinal::BeyondSafe(value) => {
                value.parse::<usize>().ok()
            }
        }?;
        location = location.child(index);
    }
    Some(location)
}

/// The name of a function node: its declared name, or empty for a clause
/// function, which carries a model owner and no declaration. `None` for any
/// other function without a declared name.
fn function_label(node: &CheckedSemanticNodeV2) -> Option<String> {
    match node.declaration.as_ref() {
        Some(declaration) => declaration.qualified_name.last().map(ToString::to_string),
        None => node.owner.is_some().then(String::new),
    }
}

/// How a pure function is selected from a package's nodes.
#[derive(Clone, Copy)]
pub(crate) enum FunctionSelector<'a> {
    /// By its declared, unqualified name: the call routes' by-name lookup,
    /// which matches a single-segment declaration only.
    Name(&'a str),
    /// By its node's structural key: how a request claim's function
    /// (`AnalysisView::value_function`) and a clause function, which has no
    /// declared name, are selected.
    Node(&'a NodeKey),
}

pub(crate) fn function_parts(term: &CheckedTerm) -> Option<(&[CheckedTerm], &CheckedTerm)> {
    let CheckedTerm::Aggregate { members, .. } = term else {
        return None;
    };
    let mut parameters = None;
    let mut body = None;
    for member in members {
        let CheckedTerm::Binding { name, value, .. } = member else {
            continue;
        };
        match name.kind() {
            filament_contract_model::CheckedBindingNameKind::Parameters => {
                let CheckedTerm::Aggregate { members, .. } = value.as_ref() else {
                    return None;
                };
                parameters = Some(members.as_slice());
            }
            filament_contract_model::CheckedBindingNameKind::Body => body = Some(value.as_ref()),
            _ => {}
        }
    }
    Some((parameters?, body?))
}

#[implements("FR-940-AC-70", "FSpec-FR-828-AC-3")]
fn literal_value(
    value: filament_contract_model::CheckedLiteralValue<'_>,
    type_id: &CheckedNodeId,
    index: &WireIndex<'_>,
) -> Option<Value> {
    use filament_contract_model::CheckedLiteralValue as Literal;
    Some(match value {
        Literal::None => {
            let ValueType::Option(ref payload) = project_literal_type(type_id, index)? else {
                return None;
            };
            filament_exact::OptionValue::none((**payload).clone())
        }
        Literal::Boolean(value) => Value::Boolean(value),
        Literal::Integer(value) => Value::Integer(value.to_string().parse().ok()?),
        Literal::Rational {
            numerator,
            denominator,
        } => {
            let magnitude = filament_exact::Rational::new(
                numerator.to_string().parse().ok()?,
                denominator.to_string().parse().ok()?,
            )
            .ok()?;
            let literal_type = project_literal_type(type_id, index)?;
            match &literal_type {
                ValueType::Quantity(unit) => {
                    Value::Quantity(filament_exact::Quantity::new(magnitude, unit.clone()))
                }
                ValueType::Rational(_) => Value::Rational(magnitude),
                _ => return None,
            }
        }
        Literal::Decimal { coefficient, scale } => {
            let scale = u32::try_from(scale).ok()?;
            let decimal =
                filament_exact::Decimal::new(coefficient.to_string().parse().ok()?, scale);
            let ValueType::Decimal(ref domain) =
                crate::checked_v2::decimal_range_type(index.admitted, type_id).ok()?
            else {
                return None;
            };
            if !domain.contains(&decimal) {
                return None;
            }
            Value::Decimal(decimal)
        }
        Literal::Float32Bits(bits) => Value::Float(filament_exact::IeeeValue::binary32(bits)),
        Literal::Float64Bits(bits) => Value::Float(filament_exact::IeeeValue::binary64(bits)),
        Literal::String(value) => Value::String(value.into()),
        Literal::Bytes(value) => Value::Bytes(value),
        Literal::JsonObject(value) => {
            Value::JsonObject(filament_exact::JsonObject::from_json_text(value).ok()?)
        }
        Literal::Text(value) => {
            let checked_type = index.node(type_id)?;
            if has_form(checked_type, WireTag::ScalarType, WireForm::Text) {
                return Some(Value::String(value.into()));
            }
            let type_projection = index.projections.get(type_id)?.as_ref();
            let projection = type_projection.ok()?;
            let ValueType::Text(text_type) = projection.value_type() else {
                return None;
            };
            let payload = TextPayload::from_utf8(value.as_bytes()).ok()?;
            let mut meter = Meter::new(ScalarLimits {
                integer_bits: u64::MAX,
                decimal_digits: u64::MAX,
                scale_expansion: u64::MAX,
                text_input_bytes: u64::MAX,
                text_scalars: u64::MAX,
                normalized_scalars: u64::MAX,
                unit_edges: u64::MAX,
                value_occurrences: u64::MAX,
                work_units: u64::MAX,
                result_units: u64::MAX,
                projection_bytes: u64::MAX,
            });
            Value::Text(admit_text(&payload, text_type, &mut meter).completed()?)
        }
        Literal::Uuid(value) => Value::Uuid(Uuid::from_canonical_text(value).ok()?),
        Literal::Timestamp(value) => {
            Value::Timestamp(Timestamp::from_canonical_text(&value.to_string()).ok()?)
        }
        Literal::Enum(case) => {
            let projection = index.projections.get(type_id)?.as_ref().ok()?;
            let ValueType::Enum(shape) = projection.value_type() else {
                return None;
            };
            let (rank, variant) = shape
                .variants()
                .enumerate()
                .find(|(_, variant)| variant.case() == case)?;
            Value::Enum(filament_exact::EnumMember::new(
                variant.clone(),
                u32::try_from(rank).ok()?,
            ))
        }
        _ => return None,
    })
}

/// The `Rational[..]` type of a literal declared with a bounded
/// `rational_range`. The exact-type projection of that declaration fails at its
/// semantic type, the bare `scalar_type/rational`; the bounds are read from
/// the declaration itself, never from that scalar.
#[ix_trace_rs::string_edge]
fn bounded_rational_literal_type(
    error: &filament_contract_model::ExactTypeProjectionError,
    type_id: &CheckedNodeId,
    index: &WireIndex<'_>,
) -> Option<ValueType> {
    if error.code != filament_contract_model::ExactTypeProjectionErrorCode::UnsupportedExactType
        || error.form.as_deref() != Some("scalar_type/rational")
    {
        return None;
    }
    let range = index.node(type_id)?;
    if range.node_tag.as_ref() != "bounded_domain"
        || range.semantic_form.as_ref() != "rational_range"
        || error.at.as_deref() != Some(&range.semantic_type)
        || !has_form(
            index.node(&range.semantic_type)?,
            WireTag::ScalarType,
            WireForm::Rational,
        )
    {
        return None;
    }
    rational_range_type(range).ok()
}

#[implements("FSpec-FR-828-AC-1")]
fn project_literal_type(type_id: &CheckedNodeId, index: &WireIndex<'_>) -> Option<ValueType> {
    match index.projections.get(type_id)?.as_ref() {
        Ok(projection) => Some(projection.value_type().clone()),
        Err(error) => {
            if let Ok(value_type) = declared_value_type(&index.types(), type_id) {
                return Some(value_type);
            }
            if let Some(value_type) = bounded_rational_literal_type(error, type_id, index) {
                return Some(value_type);
            }
            if !matches!(
                error.code,
                filament_contract_model::ExactTypeProjectionErrorCode::UnsupportedExactType
                    | filament_contract_model::ExactTypeProjectionErrorCode::UnresolvedSelectedDeclaration
            ) || !matches!(
                error.form.as_deref().and_then(split_tag_form),
                Some((WireTag::ScalarType, WireForm::Unit | WireForm::Dimension))
            )
            {
                return None;
            }
            let declaration = type_id;
            let unit_node = index.node(declaration)?;
            if !has_form(unit_node, WireTag::ScalarType, WireForm::Unit) {
                return None;
            }
            let unit = declared_unit_of(&index.identities, declaration, || {
                index.key(declaration).ok()
            })?;
            Some(ValueType::Quantity(unit))
        }
    }
}

/// The reader route's reading of the type node `id` (the node's own exact
/// type, then its declared type) and the literal route's reading of the same
/// node as a literal's declared type, for tests that hold them against each
/// other and against the hybrid route.
#[cfg(test)]
pub(crate) fn route_types_of(
    admitted: &CheckedPackageV2,
    emission: &crate::Emission,
    identities: filament_contract_model::SelectedExactIdentities,
    id: &CheckedNodeId,
) -> RouteTypes {
    let mut budget = filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000);
    let index = source_index(admitted, emission, identities, &mut budget)
        .unwrap_or_else(|_| panic!("the projection index builds"));
    RouteTypes {
        node: node_value_type(&index.types(), id).ok(),
        declared: declared_value_type(&index.types(), id).ok(),
        literal: project_literal_type(id, &index),
    }
}

/// What [`route_types_of`] read.
#[cfg(test)]
pub(crate) struct RouteTypes {
    pub(crate) node: Option<ValueType>,
    pub(crate) declared: Option<ValueType>,
    pub(crate) literal: Option<ValueType>,
}

struct ReaderProjectedNode {
    kind: NodeKind<usize, CheckedLiteral>,
    value_type: ValueType,
    /// Set from the paired row for a slot-walk application; `None` for any
    /// other node, the wire carrying no location of its own for it.
    location: Option<Location>,
    children: Vec<usize>,
    /// The admitted occurrence bound to this particular walk position.
    occurrence: Option<filament_semantic_value::provenance::OccurrenceKey>,
    captured_body: bool,
    /// The explicitly selected region of this exact consuming use.
    selected_region: Option<fsl_foundation::source::provenance::SourceRegion>,
    /// Whether the admitted function-body location walk follows this node.
    body_walk_node: bool,
    /// The shared key already rebuilt by the owning admitted index. A row
    /// can bind a repeated occurrence without rebuilding this structural key.
    key: Option<NodeKey>,
    /// The application this slot-walk position is a term of (FR-383).
    term: Option<CheckedNodeId>,
    /// A quantity conversion the walk visits directly above this node,
    /// which the enclosing equality's admitted decision applies itself.
    absorbed: Option<CheckedNodeId>,
    /// An introduced dereference retained by the generic use walk; legacy
    /// protocol/body channels retain their existing authored-term walk.
    use_absorbed: Option<CheckedNodeId>,
    /// The declaration key of the alias the source wrote as this aggregate's
    /// type argument (FSpec FR-322 "Named type arguments").
    type_argument: Option<Box<str>>,
}

impl ReaderProjectedNode {
    #[implements("FR-940-AC-30")]
    fn leaf(kind: NodeKind<usize, CheckedLiteral>, value_type: ValueType) -> Self {
        Self {
            kind,
            value_type,
            location: None,
            children: Vec::new(),
            term: None,
            absorbed: None,
            use_absorbed: None,
            type_argument: None,
            occurrence: None,
            captured_body: false,
            selected_region: None,
            body_walk_node: false,
            key: None,
        }
    }

    /// The applications this position is visited for, in walk order: an
    /// absorbed conversion, then the node's own term.
    fn terms(&self) -> impl Iterator<Item = &CheckedNodeId> {
        self.absorbed.iter().chain(&self.term)
    }
}

struct ReaderFunction {
    node: CheckedNodeId,
    name: String,
    key: NodeKey,
    body: usize,
    body_location: Option<Location>,
    slots: usize,
    parameters: Vec<ReaderProtocolParameter>,
    result_type: Option<ValueType>,
}

fn fault(invariant: &'static str) -> InternalFault {
    InternalFault::new("FR-390", invariant)
}

/// The rounding mode an IEEE operation application declares.
fn ieee_rounding(
    operation: &filament_contract_model::CheckedApplicationOperation,
) -> Result<filament_exact::RoundingMode, BuildError> {
    let mode = operation
        .mode()
        .map_err(|_| fault("reader-ieee-rounding-mode-is-admitted"))?
        .filter(|mode| mode.kind == OperationModeKind::Rounding)
        .ok_or_else(|| fault("reader-ieee-operation-has-rounding-mode"))?;
    filament_exact::RoundingMode::from_code(mode.value)
        .ok_or_else(|| fault("reader-ieee-rounding-mode-is-catalogued").into())
}

impl UnsupportedView {
    /// A span-named slot whose root holds an application and which no origin
    /// of the package names (FR-533 "Slot naming on the bytes route", rule
    /// 5): `rows` is the number of candidate origins and `visits` the
    /// application's visits in the slot's walk.
    pub(crate) fn missing_origin(
        package: &str,
        prefix: &str,
        application: NodeKey,
        visits: usize,
    ) -> Self {
        Self {
            package: package.to_owned(),
            locus: ViewLocus::node(application.clone()),
            reason: UnsupportedReason::MissingLocationProjection(Box::new(MissingLocation {
                origin: prefix.trim_end().to_owned(),
                application,
                index: 0,
                rows: 0,
                visits,
                defect: ("invalid_package", "invalid-value"),
                pointer: ROWS_POINTER.to_owned(),
            })),
        }
    }
}

/// The effective identity a print walk gives the model object type whose
/// declaration node is `key`: the original declaration key alone.
fn print_effective_id(key: &NodeKey) -> filament_exact::EffectiveId {
    let node = key
        .view()
        .path()
        .filter_map(|segment| match segment {
            filament_exact::PathSegmentView::Text(text) => Some(text),
            filament_exact::PathSegmentView::Node(_) => None,
        })
        .last()
        .unwrap_or_default();
    filament_exact::EffectiveId::new(
        None,
        filament_exact::OriginalDeclarationKey::new(key.package(), node),
    )
}

#[cfg(test)]
mod order_tests {
    use super::*;
    use crate::bare::IdentityWitnessRefusal;
    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

    fn key(name: &str) -> NodeKey {
        NodeKey::new("pkg", vec![PathSegment::Text(name.to_owned())], 0).expect("a key")
    }

    #[trace("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-67", "FR-531-AC-69")]
    #[test]
    fn rooted_conditions_keep_claim_regions_and_raw_formula_visits() {
        use filament_contract_model::{
            CheckedUseLocationRoot, CheckedUseLocationSlot, NativeJoinBudget,
        };
        use filament_semantic_value::provenance::OccurrenceKey;
        let (text, checked) = crate::emit::tests::package_from_text_prepared(
            "profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
             record Counter { ok: Boolean; }\n\
             temporal A using t over (c: Counter) clock \"events\" on origin { holds( c.ok ) and holds(c.ok) }\n\
             temporal B using t over (c: Counter) clock \"events\" on origin { holds(c.ok) and holds( c.ok ) }\n",
        );
        let selections = checked
            .graph()
            .temporal_clauses()
            .iter()
            .map(|clause| {
                crate::emit::TemporalClockSelection::new(
                    checked.graph().source().clone(),
                    clause.clause().span(),
                    filament_contract_model::ClockConfiguration::EventPosition {
                        sequence_authority: "sequence".into(),
                    },
                )
            })
            .collect::<Vec<_>>();
        let emission = checked
            .original_source_operation()
            .unwrap()
            .emit_with_temporal_selections(&selections, crate::EmitLimits::fixture())
            .unwrap();
        let admitted = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            crate::checked_v2::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("authentic consuming rows admit: {other:?}"),
        };
        let mut supply_budget = NativeJoinBudget::new(10_000_000, 10_000_000);
        let identities = emission
            .identity_rows(&admitted, &mut supply_budget)
            .unwrap();
        let package = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &mut supply_budget,
            )
            .unwrap();
        let names = admitted.temporal_clause_names().unwrap();
        assert_eq!(names.len(), 2);
        let graph = crate::checked_v2::wire_graph(&admitted).unwrap();
        let mut regions = Vec::new();
        for name in names {
            let claim = OccurrenceKey::new(
                graph.key(&name.declaration).unwrap(),
                filament_exact::Origin::new(filament_exact::Role::new("claim"), name.occurrence),
            );
            let subject =
                crate::checked_views::temporal_subject(&admitted, &name.declaration).unwrap();
            for (position, formula) in
                subject
                    .formula_graph()
                    .iter()
                    .enumerate()
                    .filter(|(_, formula)| {
                        formula.kind() == Some(crate::checked_views::FormulaOperation::Holds)
                    })
            {
                let root = CheckedUseLocationRoot {
                    declaration: name.declaration.clone(),
                    occurrence: name.occurrence,
                    slot: CheckedUseLocationSlot::Holds {
                        formula_ordinal: u64::try_from(position).unwrap(),
                    },
                };
                let expected = admitted
                    .checked_term_data()
                    .unwrap()
                    .use_locations
                    .as_ref()
                    .unwrap()
                    .iter()
                    .find(|row| row.root == root && row.visit == 0)
                    .unwrap();
                let mut measured = NativeJoinBudget::new(10_000_000, 10_000_000);
                let term = package
                    .project_holds_for_use(&claim, position, &mut measured)
                    .unwrap();
                let projection = term.projection();
                let location = projection.location(projection.root()).unwrap();
                let region = projection
                    .source_at_location(&package, location)
                    .unwrap()
                    .unwrap();
                assert_eq!(
                    region,
                    crate::checked_v2::source_region(&expected.region).unwrap()
                );
                assert_eq!(
                    projection.nodes[projection.root()]
                        .occurrence
                        .as_ref()
                        .unwrap()
                        .origin()
                        .ordinal(),
                    expected.occurrence.ordinal
                );
                let spend = measured.consumed();
                package
                    .project_holds_for_use(
                        &claim,
                        position,
                        &mut NativeJoinBudget::new(spend.work, spend.storage),
                    )
                    .unwrap();
                assert!(matches!(
                    package.project_holds_for_use(
                        &claim,
                        position,
                        &mut NativeJoinBudget::new(spend.work - 1, spend.storage)
                    ),
                    Err(crate::bare_term::BareUseProjectionRefusal::Use(
                        crate::occurrence_source::UseSourceRefusal::Native(_)
                    ))
                ));
                assert!(matches!(
                    package.project_holds_for_use(
                        &claim,
                        position,
                        &mut NativeJoinBudget::new(spend.work, spend.storage - 1)
                    ),
                    Err(crate::bare_term::BareUseProjectionRefusal::Use(
                        crate::occurrence_source::UseSourceRefusal::Native(_)
                    ))
                ));
                let mut whole = None;
                package
                    .visit_temporal_atom_sources_with_budget(
                        &claim,
                        position,
                        &mut measured,
                        |source| {
                            whole = Some(source.region);
                            false
                        },
                    )
                    .unwrap();
                let whole = whole.unwrap();
                let formula_row = admitted
                    .checked_term_data()
                    .unwrap()
                    .use_locations
                    .as_ref()
                    .unwrap()
                    .iter()
                    .find(|row| {
                        row.root.declaration == name.declaration
                            && row.root.occurrence == name.occurrence
                            && row.root.slot == CheckedUseLocationSlot::Formula
                            && row.visit == u64::try_from(position).unwrap()
                    })
                    .unwrap();
                assert_eq!(formula_row.application, *formula.node);
                assert_eq!(
                    whole,
                    crate::checked_v2::source_region(&formula_row.region).unwrap()
                );
                assert!(text[usize::try_from(whole.start()).unwrap()
                    ..usize::try_from(whole.end()).unwrap()]
                    .starts_with("holds("));
                regions.push(whole);
            }
        }
        assert_eq!(regions.len(), 4);
        assert!(
            regions.windows(2).all(|pair| pair[0] != pair[1]),
            "equal nodes retain distinct authored use regions"
        );
    }

    #[trace("FR-531-AC-71", "FR-265-AC-3")]
    #[test]
    fn rooted_control_positions_do_not_supply_missing_source_locations() {
        use filament_contract_model::NativeJoinBudget;
        use filament_semantic_value::provenance::OccurrenceKey;
        let (_, checked) = crate::emit::tests::package_from_text_prepared(
            r#"profile t = "filament.temporal.event-position.false-extension/v1";
record Counter { ok: Boolean; }
temporal A using t over (c: Counter) clock "events" on origin { holds(if c.ok then c.ok else false) }
"#,
        );
        let selections = checked
            .graph()
            .temporal_clauses()
            .iter()
            .map(|clause| {
                crate::emit::TemporalClockSelection::new(
                    checked.graph().source().clone(),
                    clause.clause().span(),
                    filament_contract_model::ClockConfiguration::EventPosition {
                        sequence_authority: "sequence".into(),
                    },
                )
            })
            .collect::<Vec<_>>();
        let emission = checked
            .original_source_operation()
            .unwrap()
            .emit_with_temporal_selections(&selections, crate::EmitLimits::fixture())
            .unwrap();
        let admitted = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            crate::checked_v2::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("authentic consuming rows admit: {other:?}"),
        };
        let mut supply_budget = NativeJoinBudget::new(10_000_000, 10_000_000);
        let identities = emission
            .identity_rows(&admitted, &mut supply_budget)
            .unwrap();
        let package = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &mut supply_budget,
            )
            .unwrap();
        let name = &admitted.temporal_clause_names().unwrap()[0];
        let graph = crate::checked_v2::wire_graph(&admitted).unwrap();
        let claim = OccurrenceKey::new(
            graph.key(&name.declaration).unwrap(),
            filament_exact::Origin::new(filament_exact::Role::new("claim"), name.occurrence),
        );
        let subject = crate::checked_views::temporal_subject(&admitted, &name.declaration).unwrap();
        let position = subject
            .formula_graph()
            .iter()
            .position(|formula| {
                formula.kind() == Some(crate::checked_views::FormulaOperation::Holds)
            })
            .unwrap();
        let mut budget = NativeJoinBudget::new(10_000_000, 10_000_000);
        let term = package
            .project_holds_for_use(&claim, position, &mut budget)
            .unwrap();
        let projection = term.projection();
        let root = projection.root();
        assert!(matches!(projection.kind(root), Some(NodeKind::If { .. })));
        assert_eq!(projection.runtime_position(root), Some(0));
        assert_eq!(projection.location(root), None);
        let mut controls = admitted.resolved_graph().nodes.iter().filter(|node| {
            matches!(&node.body, CheckedTerm::Application { operation, .. }
                if operation.identity() == Some("filament.op.control.if"))
        });
        let control = controls.next().unwrap();
        assert!(controls.next().is_none());
        let mut original = control.occurrences.iter().filter(|occurrence| {
            occurrence.role == filament_contract_model::CheckedOccurrenceRole::Expression
        });
        let original = original.next().unwrap();
        let occurrence = projection.occurrence(root).unwrap();
        assert_eq!(occurrence.node(), &graph.key(&control.node_id).unwrap());
        assert_eq!(occurrence.origin().role().as_str(), "expression");
        assert_eq!(occurrence.origin().ordinal(), original.ordinal);
        assert_eq!(projection.nodes[root].selected_region, None);
        for (expected, node) in walk(&projection.nodes, root).into_iter().enumerate() {
            assert_eq!(projection.runtime_position(node), Some(expected));
        }
        let spent = budget.consumed();
        assert!(matches!(
            package.project_holds_for_use(
                &claim,
                position,
                &mut NativeJoinBudget::new(spent.work, spent.storage - 1)
            ),
            Err(crate::bare_term::BareUseProjectionRefusal::Use(
                crate::occurrence_source::UseSourceRefusal::Native(_)
            ))
        ));
    }

    /// Source-emitted population parameters retain their exact optional maximum.
    #[trace("FR-945-AC-1", "FR-650-AC-1", "FR-1039-AC-11")]
    #[test]
    fn admitted_population_parameter_types_preserve_absence_zero_and_maximum() {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        let mut model: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../tests/fixtures/spine-model.semantic-ir.json"
        ))
        .unwrap();
        model["constructs"].as_array_mut().unwrap().push(serde_json::json!({
            "kind": {"module": "acme/orders", "name": "population"},
            "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {}, "meaning": "filament.meaning.model.population/v1"},
        }));
        model["populations"] = serde_json::json!([{
            "identity": "ix://acme/orders/widgets",
            "displayName": "ix://acme/orders/widgets",
            "kind": {"module": "acme/orders", "name": "population"},
            "members": ["ix://acme/orders/Widget"],
            "extent": "closed",
            "origin": {"generated": {"generatorIdentity": "ix://acme/orders/widgets", "generatorVersion": "1.0.0", "inputIdentities": ["ix://acme/orders/widgets"]}},
        }]);
        let model = crate::emit::tests::wire_bytes(&model).unwrap();
        let packages = fsl_model_intake::package_input([model.as_slice()]).unwrap();
        let text = "language \"ix:native\" edition \"1-draft\";\n\
                    profile v = \"filament.model.complete/v1\";\n\
                    profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
                    model M = \"acme/orders\";\n\
                    record Counter { level: Int[0, 9]; }\n\
                    function unbounded using v(p: Population<M::Widget>): Boolean pure { true }\n\
                    function zero using v(p: Population<M::Widget>[0]): Boolean pure { true }\n\
                    function maximum using v(p: Population<M::Widget>[18446744073709551615]): Boolean pure { true }\n\
                    function reference using v(p: Reference<M::Widget>): Boolean pure { true }\n\
                    function population using v(p: Population<M::Widget>[0]): Population<M::Widget>[0] pure { p }\n\
                    function tally using v(p: Population<M::Gadget>[1]): Integer pure { size(allInstances<M::Gadget>(p)) }\n\
                    temporal C using t over (c: Counter) clock \"sensor\" on origin { always[0,5] holds(size(allInstances<M::Widget>(M::widgets)) >= 0) }\n";
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("agent-ix", "test:population-projection"),
            "population.native",
            text.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .unwrap();
        assert_eq!(parsed.diagnostics(), []);
        let raw = parsed.source().reference().clone();
        let unit = fsl_forms::build_unit(&parsed).unwrap();
        let models = fsl_semantics::model::intake::admit_unit(
            &unit.selections().models,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        )
        .unwrap();
        let declarations = fsl_semantics::check::PackageDeclarations::assemble(
            raw,
            "pkg".to_owned(),
            unit,
            models,
            Vec::new(),
        )
        .unwrap();
        let (graph, owner) = crate::emit::tests::check_prepared(
            declarations,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .unwrap();
        let checked = crate::CheckedPackage::link_prepared(graph, owner).unwrap();
        let clocks = checked
            .graph()
            .temporal_clauses()
            .iter()
            .map(|temporal| {
                crate::emit::TemporalClockSelection::new(
                    checked.graph().source().clone(),
                    temporal.clause().span(),
                    filament_contract_model::ClockConfiguration::EventPosition {
                        sequence_authority: "population-sequence".into(),
                    },
                )
            })
            .collect::<Vec<_>>();
        let emission = checked
            .original_source_operation()
            .unwrap()
            .emit_with_temporal_selections(&clocks, crate::EmitLimits::fixture())
            .unwrap();
        let mut evidence = emission.evidence().clone();
        evidence
            .insert_domain_package_document("acme/orders", model.as_slice())
            .unwrap();
        let admitted = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            crate::checked_v2::V2ReadLimits::fixture().for_ir(),
            &evidence,
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("source-emitted package must be admitted: {other:?}"),
        };
        let mut budget = filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000);
        let identities = emission.identity_rows(&admitted, &mut budget).unwrap();
        let package = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &mut budget,
            )
            .unwrap();
        let clause = &emission.temporal_rows().clauses()[0].declaration;
        let subject = crate::checked_views::temporal_subject(&admitted, clause).unwrap();
        let position = subject
            .formula_graph()
            .iter()
            .position(|entry| entry.kind() == Some(crate::checked_views::FormulaOperation::Holds))
            .unwrap();
        let key = crate::checked_v2::wire_graph(&admitted)
            .unwrap()
            .key(clause)
            .unwrap();
        let condition = package.project_holds(&key, position).unwrap();
        assert!(condition.projection().nodes.iter().any(|node| matches!(&node.kind, NodeKind::NamedPopulation { population, .. } if population.package == "acme/orders" && population.node == "ix://acme/orders/widgets")), "the condition reads the checked population declaration through its authoritative catalog");
        for (name, maximum) in [
            ("unbounded", None),
            ("zero", Some(0)),
            ("maximum", Some(u64::MAX)),
        ] {
            let projection = package.project_function(name).unwrap().unwrap();
            assert_eq!(
                projection.selected_function().unwrap().parameters[0].value_type,
                ValueType::Population(maximum),
                "{name}"
            );
        }
        let projection = package.project_function("population").unwrap().unwrap();
        assert_eq!(
            projection.selected_function().unwrap().result_type,
            &ValueType::Population(Some(0))
        );
        let projection = package.project_function("tally").unwrap().unwrap();
        assert_eq!(
            projection.selected_function().unwrap().result_type,
            &ValueType::Integer
        );
        let projection = package.project_function("reference").unwrap().unwrap();
        assert_eq!(
            &projection.selected_function().unwrap().parameters[0].value_type,
            &checked.graph().callable("reference").unwrap().parameters[0].1,
            "the package retains the source-selected object identity"
        );
        let selected = fsl_semantics::model::observation::DocumentRef {
            authority: "agent-ix".to_owned(),
            identity: "test:population-snapshot".to_owned(),
        };
        let snapshot = serde_json::to_vec(&serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": selected.authority, "identity": selected.identity},
            "observation": "current",
            "model": {"identity": "acme/orders"},
            "populations": [{"population": "ix://acme/orders/widgets", "complete": true, "objects": []}],
        }))
        .unwrap();
        let provision = BTreeMap::from([(selected.clone(), snapshot.clone())]);
        let limits = fsl_semantics::model::observation::ObservationLimits::default();
        let model_limits = fsl_semantics::model::accounting::ModelNormalizationLimits::default();
        let (objects, usage, views) = package
            .admit_call_snapshot_with_views(&packages, model_limits, &provision, &selected, limits)
            .unwrap();
        let (legacy_objects, legacy_usage) = package
            .admit_call_snapshot(&packages, model_limits, &provision, &selected, limits)
            .unwrap();
        assert_eq!(usage, legacy_usage);
        assert_eq!(usage.document_bytes, u64::try_from(snapshot.len()).unwrap());
        assert_eq!(
            objects.population_completeness(),
            legacy_objects.population_completeness()
        );
        assert!(objects.population_complete("ix://acme/orders/widgets"));
        assert_eq!(views.len(), 1);
        assert_eq!(views[0].model_selection().identity, "acme/orders");
        let ValueType::Reference(expected) =
            &checked.graph().callable("reference").unwrap().parameters[0].1
        else {
            panic!("the source parameter is a reference");
        };
        assert!(
            views[0]
                .type_identities()
                .values()
                .any(|identity| identity == expected),
            "retained views preserve the source-selected effective identity"
        );
        let empty_rows = crate::ReadIdentityRows::of_rows(
            &admitted,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let without_identities = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &empty_rows,
                    equality: None,
                },
                &mut budget,
            )
            .unwrap();
        assert!(
            matches!(
                without_identities.project_function("zero"),
                Err(crate::BareSelectionFailure::FunctionParameterType { position: 0, .. })
            ),
            "population projection requires the selected object identity witness"
        );
    }

    /// Representation admission preserves opaque references and still checks
    /// every later nested composite in the same projected arena.
    #[trace("TC-1333", "FR-533-AC-20")]
    #[test]
    fn a_reference_does_not_mask_an_unrepresented_composite_in_the_same_projection() {
        let types = TypeEnvironment::new(Vec::new(), Vec::new()).expect("an empty closed world");
        let reference = ValueType::Reference(filament_exact::EffectiveId::new(
            None,
            filament_exact::OriginalDeclarationKey::new("model", "Node"),
        ));
        let nested = |value_type| {
            ValueType::option(ValueType::map(
                filament_exact::MapType::new(ValueType::String, value_type, None)
                    .expect("a leaf key"),
            ))
        };
        let mut projection = ReaderProtocolProjection {
            runtime_positions: Vec::new(),
            nodes: vec![ReaderProjectedNode::leaf(
                NodeKind::Local(0),
                nested(reference),
            )],
            functions: Vec::new(),
            root: 0,
            selected_function: None,
            selected_function_node: None,
            frame_slots: 2,
            locals: BTreeMap::new(),
        };
        assert!(
            !projection.has_unrepresented_types(&types),
            "a reference's native identity does not require an object declaration in the bare value environment"
        );
        projection.nodes.push(ReaderProjectedNode::leaf(
            NodeKind::Local(1),
            nested(ValueType::Composite(key("missing"))),
        ));
        assert!(
            projection.has_unrepresented_types(&types),
            "accepting the earlier reference must not hide a later unrepresented composite under wrappers"
        );
    }

    /// Real emitted bytes exercise the consumer's lending-cursor boundary;
    /// exhaustion returns a typed fault instead of a partly located function.
    #[trace("FR-531-AC-39", "FSpec-FR-322-AC-510")]
    #[test]
    fn compact_body_projection_reconstructs_paths_and_refuses_exhaustion() {
        let (_, checked) = crate::emit::tests::package_from_text(
            "function f using v(x: Integer): Integer pure { (x + 1) * (x - 2) }\n",
        );
        let emission =
            crate::emit::emit_checked(&checked, crate::checked::EmitLimits::new(1 << 20)).unwrap();
        let package = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            crate::checked_v2::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("the authentic emitted body must read: {other:?}"),
        };
        let rows = &package.checked_term_data().unwrap().body_locations;
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &rows[0].location.origin;
        let allowance =
            body_location_allowance(&package, function).expect("a finite DAG allowance");
        let locations = reconstructed_body_locations(&package, function, allowance).unwrap();
        let mut paths: Vec<_> = locations
            .values()
            .flatten()
            .map(|row| row.location.path())
            .collect();
        paths.sort();
        assert_eq!(paths, vec![vec![], vec![0], vec![1]]);
        assert!(
            reconstructed_body_locations(&package, function, 0).is_err(),
            "an unpaid cursor must fail the whole projection boundary"
        );
        let mut cursor = package.body_locations(function, allowance).unwrap();
        while cursor.next_location().unwrap().is_some() {}
        let consumed = cursor.work_consumed();
        assert!(consumed <= allowance);
        assert!(
            reconstructed_body_locations(&package, function, consumed - 1).is_err(),
            "late exhaustion must discard every reconstructed partial row"
        );
        assert_eq!(
            reconstructed_body_locations(&package, function, consumed)
                .unwrap()
                .len(),
            locations.len()
        );
    }

    #[trace("FR-531-AC-39", "FSpec-FR-322-AC-510")]
    #[test]
    fn compact_body_projection_refuses_a_captured_coordinate_that_cannot_fit() {
        let (_, checked) = crate::emit::tests::package_from_text(
            "function f using v(x: Integer): Integer pure { x + 1 }\n",
        );
        let emission =
            crate::emit::emit_checked(&checked, crate::checked::EmitLimits::new(1 << 20)).unwrap();
        let mut wire: serde_json::Value =
            serde_json::from_slice(emission.package().bytes()).unwrap();
        wire["checked_term_data"]["body_locations"][0]["location"]["down"] =
            serde_json::json!(["18446744073709551616"]);
        let package = match filament_contract_model::read_checked_package(
            &serde_json::to_vec(&wire).unwrap(),
            crate::checked_v2::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => {
                panic!("the reader retains arbitrary producer-selected coordinates: {other:?}")
            }
        };
        let row = &package.checked_term_data().unwrap().body_locations[0];
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &row.location.origin;
        let allowance = body_location_allowance(&package, function).unwrap();
        assert!(
            reconstructed_body_locations(&package, function, allowance).is_err(),
            "native usize projection must not drop or truncate a captured coordinate"
        );
    }

    fn node(package: &str, node: &str, reason: UnsupportedReason) -> UnsupportedView {
        UnsupportedView {
            package: package.to_owned(),
            locus: ViewLocus::node(key(node)),
            reason,
        }
    }

    fn witness(reason: impl Into<UnsupportedReason>) -> UnsupportedView {
        UnsupportedView::witness("pkg", reason.into())
    }

    /// Only a missing type representation can be attributed to a function's
    /// parameter or result type; an unsupported body operation stays generic.
    #[trace("TC-1333")]
    #[test]
    fn unsupported_root_operation_is_not_a_function_result_type() {
        let operation = UnsupportedReason::MissingOperationProjection {
            operation: "future-operation".to_owned(),
        };
        assert_eq!(
            function_type_position(&operation, None, true),
            None,
            "a body-root operation refusal must not carry function-result details"
        );
        assert_eq!(
            function_type_position(&UnsupportedReason::MissingTypeRepresentation, None, true),
            Some(FunctionTypePosition::Result)
        );
        assert_eq!(
            function_type_position(&operation, Some(0), false),
            None,
            "an operation refusal must not be attributed to a parameter type"
        );
    }

    fn first(views: Vec<UnsupportedView>) -> String {
        let mut views = views.into_iter();
        let mut chosen = views.next();
        for view in views {
            chosen = first_refusal(chosen, Some(view));
        }
        chosen.map(|view| view.reason.name()).unwrap_or_default()
    }

    /// FR-390-AC-67: view creation reports the first unsupported projection
    /// by package identity, then locus (`Package` before `Node`), then node
    /// key, then FR-390's reason order, whatever order they were found in.
    #[trace("FR-390-AC-67", "TC-1070")]
    #[test]
    fn the_first_unsupported_projection_is_by_package_locus_node_and_reason() {
        let type_at_node = node("pkg", "a", UnsupportedReason::MissingTypeRepresentation);
        let literal_at_node = node("pkg", "a", UnsupportedReason::MissingLiteralProjection);
        let foreign = || witness(IdentityWitnessRefusal::Foreign);
        let missing_identity = || witness(IdentityWitnessRefusal::Missing);
        let missing_equality = || witness(EqualityWitnessRefusal::Missing);
        // A Node-locus type refusal and a foreign identity witness: Package first.
        for views in [
            vec![type_at_node.clone(), foreign()],
            vec![foreign(), type_at_node.clone()],
        ] {
            assert_eq!(first(views), "foreign-identity-witness");
        }
        // A Node-locus literal refusal and a missing equality witness.
        for views in [
            vec![literal_at_node.clone(), missing_equality()],
            vec![missing_equality(), literal_at_node.clone()],
        ] {
            assert_eq!(first(views), "missing-equality-witness");
        }
        // Both at the Package locus: the reason order breaks the tie.
        for views in [
            vec![foreign(), missing_equality()],
            vec![missing_equality(), foreign()],
        ] {
            assert_eq!(first(views), "foreign-identity-witness");
        }
        for views in [
            vec![missing_identity(), missing_equality()],
            vec![missing_equality(), missing_identity()],
        ] {
            assert_eq!(first(views), "missing-identity-witness");
        }
        // Ascending package identity precedes locus; ascending node key
        // precedes reason; reason order decides at one node.
        let earlier_package = node("aaa", "z", UnsupportedReason::MissingLiteralProjection);
        assert_eq!(
            first(vec![
                witness(IdentityWitnessRefusal::Missing),
                earlier_package
            ]),
            "missing-literal-projection"
        );
        assert_eq!(
            first(vec![
                node("pkg", "b", UnsupportedReason::MissingTypeRepresentation),
                literal_at_node.clone(),
            ]),
            "missing-literal-projection",
            "the lower node key wins over an earlier reason"
        );
        assert_eq!(
            first(vec![literal_at_node, type_at_node]),
            "missing-type-representation"
        );
    }
}

#[cfg(test)]
mod declared_unit_tests {
    use super::declared_unit_of;
    use filament_contract_model::SelectedExactIdentities;
    use filament_exact::{NodeKey, PathSegment, UnitId};

    /// The one rule that names a declared unit: with no selected identity row
    /// the unit is the one its own key declares, and no key (a node that is not
    /// a unit) names none.
    #[test]
    fn a_declared_unit_without_a_row_is_its_own_key_or_none() {
        let identities = SelectedExactIdentities::default();
        let declaration = filament_contract_model::CheckedNodeId {
            package: "p".into(),
            path: vec![filament_contract_model::CheckedNodePathSegment::Name(
                "ms".into(),
            )],
            ordinal: 0,
        };
        let key = NodeKey::new("p", vec![PathSegment::Text("ms".to_owned())], 0).unwrap();
        assert_eq!(
            declared_unit_of(&identities, &declaration, || Some(key.clone())),
            Some(UnitId::declared(key))
        );
        assert_eq!(declared_unit_of(&identities, &declaration, || None), None);
    }
}

impl crate::BarePackage<'_> {
    /// Lend the ORIGINAL admitted equality inputs used by this owner's paid
    /// projection, including its actual dependency owner. No decision, key,
    /// type, unit or enum index is copied or rebuilt by this visitor.
    ///
    /// `false` means the supplied product is foreign, ordinary/unbound, or
    /// lacks an original equality input; it is not an empty execution result.
    /// The owner token authenticates lineage only. Node-key equality selects
    /// the original row INSIDE that owner; it is never shared-storage identity.
    /// Callers may mark shared roots only where the native copy preserves the
    /// backing. Owned operand/UnitTable buffers retain their own copy contract.
    /// This metadata view grants no observation or evaluator authority.
    ///
    /// # Errors
    /// Returns the first original work/comparison/visitor error unchanged,
    /// before the declined acquisition, advance or comparison.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn try_for_each_projection_equality_input_with_work<'package, E>(
        &'package self,
        projection: &ReaderProtocolProjection,
        work: &mut impl FnMut(u64) -> Result<(), E>,
        equal: &mut impl FnMut(&NodeKey, &NodeKey) -> Result<bool, E>,
        visit: &mut impl FnMut(
            &'package filament_semantic_value::declaration::AdmittedEqualityDecision,
        ) -> Result<(), E>,
    ) -> Result<bool, E> {
        work(1)?;
        let Some(owner) = &projection.prepared_owner else {
            return Ok(false);
        };
        if !std::sync::Arc::ptr_eq(owner, self.owner_ref()) {
            return Ok(false);
        }
        work(1)?;
        let mut nodes = projection.nodes.iter();
        loop {
            work(1)?;
            let Some(node) = nodes.next() else {
                return Ok(true);
            };
            if !matches!(&node.kind, NodeKind::Equality(..)) {
                continue;
            }
            let Some(key) = &node.key else {
                return Ok(false);
            };
            work(1)?;
            // SAME exact ordinal/order as BareWalker::new_with and
            // ReaderBuilder::select_owner: root0, dependency_views()[n-1].
            let original = if node.owner == 0 {
                self
            } else {
                let Some(original) = self.dependency_views().get(node.owner - 1) else {
                    return Ok(false);
                };
                original
            };
            work(1)?;
            let mut decisions = original.equality_decisions().values();
            let mut found = false;
            loop {
                work(1)?;
                let Some(decision) = decisions.next() else {
                    break;
                };
                let Ok(decision) = decision else { continue };
                if equal(decision.application(), key)? {
                    visit(decision)?;
                    found = true;
                    break;
                }
            }
            if !found {
                return Ok(false);
            }
        }
    }
}

#[cfg(test)]
mod select_occurrence_tests {
    use super::*;
    use filament_contract_model::{
        CheckedNodePathSegment, CheckedOccurrenceRole, CheckedSourceMapEntry, CheckedSourceRef,
        CheckedSourceRegion,
    };
    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

    fn node_id(name: &str) -> CheckedNodeId {
        CheckedNodeId {
            package: "pkg".into(),
            path: vec![CheckedNodePathSegment::Name(name.into())],
            ordinal: 0,
        }
    }

    fn region(start: u64, end: u64) -> CheckedSourceRegion {
        CheckedSourceRegion {
            source: CheckedSourceRef {
                authority: "a".into(),
                identity: "s".into(),
            },
            start,
            end,
        }
    }

    fn entry(node: &str, ordinal: u64, start: u64, end: u64) -> CheckedSourceMapEntry {
        CheckedSourceMapEntry {
            node_id: node_id(node),
            role: CheckedOccurrenceRole::Expression,
            ordinal,
            regions: vec![region(start, end)],
            temporal_intervals: None,
        }
    }

    fn projection_of(node: &str) -> ReaderProtocolProjection {
        let mut leaf = ReaderProjectedNode::leaf(
            NodeKind::Literal(CheckedLiteral(filament_exact::Value::Boolean(true))),
            ValueType::Boolean,
        );
        leaf.term = Some(node_id(node));
        leaf.key =
            Some(NodeKey::new("pkg", vec![PathSegment::Text(node.to_owned())], 0).expect("a key"));
        ReaderProtocolProjection {
            nodes: vec![leaf],
            runtime_positions: vec![None],
            functions: Vec::new(),
            root: 0,
            selected_function: None,
            selected_function_node: None,
            frame_slots: 0,
            locals: BTreeMap::new(),
        }
    }

    fn selected(
        source_map: &[CheckedSourceMapEntry],
        declaration: &CheckedSourceRegion,
    ) -> Option<u64> {
        let mut projection = projection_of("shared");
        projection.select_occurrences_within(source_map, declaration);
        projection.occurrence(0).map(|key| key.origin().ordinal())
    }

    #[trace("FR-1039-AC-14")]
    #[test]
    fn a_shared_node_takes_the_one_occurrence_inside_the_clause() {
        let map = [entry("shared", 0, 10, 20), entry("shared", 1, 40, 50)];
        assert_eq!(selected(&map, &region(30, 60)), Some(1));
        assert_eq!(selected(&map, &region(0, 25)), Some(0));
    }

    #[trace("FR-1039-AC-14")]
    #[test]
    fn a_shared_node_with_two_occurrences_inside_the_clause_stays_unnamed() {
        let map = [entry("shared", 0, 10, 20), entry("shared", 1, 22, 28)];
        assert_eq!(selected(&map, &region(0, 60)), None);
    }

    #[trace("FR-1039-AC-14")]
    #[test]
    fn a_shared_node_with_no_occurrence_inside_the_clause_stays_unnamed() {
        let map = [entry("shared", 0, 10, 20), entry("other", 0, 40, 50)];
        assert_eq!(selected(&map, &region(30, 60)), None);
    }
}

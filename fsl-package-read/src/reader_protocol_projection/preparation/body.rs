// SPDX-License-Identifier: AGPL-3.0-or-later
//! One native body-location pairing policy for ordinary and paid readers.

use crate::wire_id::WireGraphPreparationError;
use filament_contract_model::{
    CheckedBodyLocationCursorError, CheckedBodyLocationOrigin, CheckedBodyLocationRead,
    CheckedBodyLocations, CheckedBodyLocationsWithBudget, CheckedKeyOrdinal, CheckedNodeId,
    CheckedOccurrence, CheckedPackageV2, CheckedTraversalBudget, CheckedTraversalCharge,
};
use ix_trace_rs::implements;

use super::super::{fault, BuildError, Location, NodeKind, Origin, ReaderProtocolProjection};
use super::caller::{AdmissionStopped, ReaderProvision};
use super::map_funding::MapFunding;
use super::LocationAdmission;

/// This adapter only translates the original traversal events. Work, logical
/// initialized ownership and the actual allocator request remain distinct.
pub(super) struct Traversal<'a>(pub(super) &'a dyn ReaderProvision);
impl CheckedTraversalBudget for Traversal<'_> {
    type Error = AdmissionStopped;
    #[implements("FR-226-AC-13")]
    fn charge(&mut self, event: CheckedTraversalCharge) -> Result<(), Self::Error> {
        match event {
            CheckedTraversalCharge::Work { units, .. } => self
                .0
                .work(usize::try_from(units).map_err(|_| self.0.overflow())?),
            CheckedTraversalCharge::Storage { footprint, .. } => self
                .0
                .storage(usize::try_from(footprint.owned_bytes).map_err(|_| self.0.overflow())?),
            CheckedTraversalCharge::AllocationReservation { bytes, .. } => {
                self.0.permit_allocation(bytes)
            }
        }
    }
}

struct Admission<'a> {
    caller: Option<MapFunding<'a>>,
}
impl Admission<'_> {
    #[implements("FR-226-AC-13")]
    fn wire(&self, original: WireGraphPreparationError) -> BuildError {
        match self.caller {
            Some(caller) => caller.codec_failure(original),
            None => BuildError::Fault(fault("body-location-coordinates-fit")),
        }
    }
    #[implements("FR-226-AC-13")]
    fn work(&self, units: usize) -> Result<(), BuildError> {
        if let Some(caller) = self.caller {
            caller.work(units)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), BuildError> {
        self.work(1)?;
        if let Some(caller) = self.caller {
            caller.room(values)?;
        }
        values.push(value);
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn same(&self, left: &CheckedNodeId, right: &CheckedNodeId) -> Result<bool, BuildError> {
        self.work(1)?;
        match self.caller {
            Some(caller) => caller
                .compare(left, right)
                .map(|order| order.is_eq())
                .map_err(|_| BuildError::Preparation),
            None => Ok(left == right),
        }
    }
    #[implements("FR-226-AC-13")]
    fn text(&self, original: &str) -> Result<String, BuildError> {
        self.work(original.len())?;
        if let Some(caller) = self.caller {
            caller.text(original)
        } else {
            Ok(original.to_owned())
        }
    }
    #[implements("FR-226-AC-13")]
    fn copy_id(&self, original: &CheckedNodeId) -> Result<CheckedNodeId, BuildError> {
        match self.caller {
            Some(caller) => caller
                .copy_id(original)
                .map_err(|_| BuildError::Preparation),
            None => Ok(original.clone()),
        }
    }
    #[implements("FR-226-AC-13")]
    fn location_copy(&self, original: &Location) -> Result<Location, BuildError> {
        LocationAdmission {
            caller: None,
            provision: match self.caller {
                Some(MapFunding::Diagnostic(caller)) => Some(caller),
                _ => None,
            },
            native: match self.caller {
                Some(MapFunding::Native(native)) => Some(native),
                _ => None,
            },
        }
        .copy(original)
        .map_err(|original| self.wire(original))
    }
    #[implements("FR-226-AC-13")]
    fn location(
        &self,
        origin: &CheckedBodyLocationOrigin,
        path: &[CheckedKeyOrdinal],
    ) -> Result<Location, BuildError> {
        self.location_sharing(origin, path, &mut Vec::new())
    }
    /// [`Self::location`], sharing with `built` (the previous location's
    /// chain, one entry per path step) every leading step the two paths have
    /// in common, so consecutive cursor rows hold one parent chain instead of
    /// a copy each. The charges are those of building the whole path.
    #[implements("FR-226-AC-13")]
    fn location_sharing(
        &self,
        origin: &CheckedBodyLocationOrigin,
        path: &[CheckedKeyOrdinal],
        built: &mut Vec<(usize, Location)>,
    ) -> Result<Location, BuildError> {
        let CheckedBodyLocationOrigin::FunctionBody { name, index, .. } = origin;
        let index = usize::try_from(*index).map_err(|_| fault("body-index-fits"))?;
        let root = Location::root(Origin::Body {
            function: self.text(name)?,
            index,
        });
        if built
            .first()
            .is_some_and(|(_, first)| first.origin != root.origin)
        {
            built.clear();
        }
        for (step, ordinal) in path.iter().enumerate() {
            self.work(1)?;
            let index = match ordinal {
                CheckedKeyOrdinal::Safe(value) => usize::try_from(*value).ok(),
                CheckedKeyOrdinal::BeyondSafe(text) => {
                    self.work(text.len())?;
                    text.parse::<usize>().ok()
                }
            }
            .ok_or_else(|| fault("body-location-coordinates-fit"))?;
            let parent = match step.checked_sub(1) {
                Some(above) => &built[above].1,
                None => &root,
            };
            let mut admission = LocationAdmission {
                caller: None,
                provision: match self.caller {
                    Some(MapFunding::Diagnostic(caller)) => Some(caller),
                    _ => None,
                },
                native: match self.caller {
                    Some(MapFunding::Native(native)) => Some(native),
                    _ => None,
                },
            };
            if built.get(step).is_some_and(|(held, _)| *held == index) {
                admission
                    .charge_child(parent)
                    .map_err(|original| self.wire(original))?;
            } else {
                let child = admission
                    .child(parent, index)
                    .map_err(|original| self.wire(original))?;
                built.truncate(step);
                self.push(built, (index, child))?;
            }
        }
        built.truncate(path.len());
        match built.last() {
            Some((_, location)) => self.location_copy(location),
            None => Ok(root),
        }
    }
}

enum Cursor<'p, 'c> {
    Existing(CheckedBodyLocations<'p>),
    Caller(CheckedBodyLocationsWithBudget<'p, FundedTraversal<'c>>),
}

pub(in crate::reader_protocol_projection) struct FundedTraversal<'a>(
    pub(in crate::reader_protocol_projection) MapFunding<'a>,
);
impl CheckedTraversalBudget for FundedTraversal<'_> {
    type Error = BuildError;
    fn charge(&mut self, event: CheckedTraversalCharge) -> Result<(), Self::Error> {
        match event {
            CheckedTraversalCharge::Work { units, .. } => {
                self.0.work(usize::try_from(units).map_err(|_| {
                    self.0
                        .codec_failure(WireGraphPreparationError::SizeOverflow)
                })?)
            }
            CheckedTraversalCharge::Storage { footprint, .. } => match self.0 {
                MapFunding::Native(native) => native
                    .storage(
                        usize::try_from(footprint.logical_units).map_err(|_| {
                            self.0
                                .codec_failure(WireGraphPreparationError::SizeOverflow)
                        })?,
                        usize::try_from(footprint.owned_bytes).map_err(|_| {
                            self.0
                                .codec_failure(WireGraphPreparationError::SizeOverflow)
                        })?,
                    )
                    .map_err(BuildError::from),
                MapFunding::Diagnostic(_) => {
                    self.0
                        .storage(usize::try_from(footprint.owned_bytes).map_err(|_| {
                            self.0
                                .codec_failure(WireGraphPreparationError::SizeOverflow)
                        })?)
                }
            },
            CheckedTraversalCharge::AllocationReservation { bytes, .. } => self.0.permit(bytes),
        }
    }
}
impl<'p, 'c> Cursor<'p, 'c> {
    #[implements("FR-226-AC-13")]
    fn new(
        package: &'p CheckedPackageV2,
        function: &CheckedNodeId,
        admission: &Admission<'c>,
    ) -> Result<Self, BuildError> {
        match admission.caller {
            None => {
                let work = super::super::body_location_allowance(package, function)
                    .ok_or_else(|| fault("body-location-reconstruction-size-fits"))?;
                package
                    .body_locations(function, work)
                    .map(Self::Existing)
                    .map_err(|_| fault("admitted-body-locations-reconstruct").into())
            }
            Some(caller) => package
                .body_locations_with_budget(function, FundedTraversal(caller))
                .map(Self::Caller)
                .map_err(|original| cursor_error(caller, original)),
        }
    }
    #[implements("FR-226-AC-13")]
    fn next(
        &mut self,
        admission: &Admission<'_>,
    ) -> Result<Option<CheckedBodyLocationRead<'_>>, BuildError> {
        match self {
            Self::Existing(cursor) => cursor
                .next_location()
                .map_err(|_| fault("admitted-body-locations-reconstruct").into()),
            Self::Caller(cursor) => cursor.next_location().map_err(|original| {
                cursor_error(
                    admission
                        .caller
                        .expect("the paid cursor retains its caller"),
                    original,
                )
            }),
        }
    }
}

#[implements("FR-226-AC-13")]
fn cursor_error(
    caller: MapFunding<'_>,
    original: CheckedBodyLocationCursorError<BuildError>,
) -> BuildError {
    let original = match original {
        CheckedBodyLocationCursorError::Budget(original) => return original,
        CheckedBodyLocationCursorError::Read(original) => {
            CheckedBodyLocationCursorError::Read(original)
        }
        CheckedBodyLocationCursorError::Allocation { requested, source } => {
            CheckedBodyLocationCursorError::Allocation { requested, source }
        }
    };
    caller.codec_failure(WireGraphPreparationError::Body(original))
}

struct Captured {
    application: CheckedNodeId,
    location: Location,
    occurrence: CheckedOccurrence,
}

/// The original function/body/application pairing, using the original lending
/// reader in both modes. All captured rows of one function are reconstructed
/// before its projected application nodes receive any location.
#[implements("FR-226-AC-13")]
pub(in crate::reader_protocol_projection) fn locate(
    projection: &mut ReaderProtocolProjection,
    package: &CheckedPackageV2,
    caller: Option<MapFunding<'_>>,
) -> Result<(), BuildError> {
    let Some(data) = package.checked_term_data() else {
        return Ok(());
    };
    let admission = Admission { caller };
    // The original policy validates all captured origins, including a
    // function this particular projection does not call. Keep that check
    // independent of reachability while borrowing its original rows.
    for (position, row) in data.body_locations.iter().enumerate() {
        let CheckedBodyLocationOrigin::FunctionBody {
            function,
            name,
            index,
        } = &row.location.origin;
        for previous in &data.body_locations[..position] {
            let CheckedBodyLocationOrigin::FunctionBody {
                function: owner,
                name: before,
                index: prior,
            } = &previous.location.origin;
            if admission.same(function, owner)? {
                admission.work(name.len())?;
                admission.work(before.len())?;
                if name != before || index != prior {
                    return Err(fault("function-body-origin-is-consistent").into());
                }
            }
        }
    }
    let mut located = Vec::new();
    let mut functions_with_rows = Vec::new();
    for function_index in 0..projection.functions.len() {
        let function = &projection.functions[function_index];
        admission.work(1)?;
        let mut root: Option<&CheckedBodyLocationOrigin> = None;
        for row in &data.body_locations {
            admission.work(1)?;
            let CheckedBodyLocationOrigin::FunctionBody {
                function: owner,
                name,
                index,
            } = &row.location.origin;
            if !admission.same(owner, &function.node)? {
                continue;
            }
            if let Some(CheckedBodyLocationOrigin::FunctionBody {
                name: previous,
                index: before,
                ..
            }) = root
            {
                admission.work(previous.len())?;
                admission.work(name.len())?;
                if previous != name || before != index {
                    return Err(fault("function-body-origin-is-consistent").into());
                }
            }
            root = Some(&row.location.origin);
        }
        let Some(root) = root else {
            continue;
        };
        admission.push(&mut functions_with_rows, function_index)?;
        let body_root = admission.location(root, &[])?;
        let mut cursor = Cursor::new(package, &function.node, &admission)?;
        let mut captured = Vec::new();
        let mut built = Vec::new();
        while let Some(view) = cursor.next(&admission)? {
            admission.work(1)?;
            let location =
                admission.location_sharing(&view.row.location.origin, view.path, &mut built)?;
            let application = admission.copy_id(&view.row.application)?;
            admission.push(
                &mut captured,
                Captured {
                    application,
                    location,
                    occurrence: view.row.occurrence.clone(),
                },
            )?;
        }
        let mut seen = super::node_map::NodeMap::new(caller);
        let order = super::super::walk_following_using(
            &projection.nodes,
            function.body,
            |node| node.body_walk_node,
            caller,
        )?;
        for position in order {
            admission.work(1)?;
            let Some(node) = projection.nodes.get(position) else {
                continue;
            };
            for application in node.terms() {
                let visit = seen
                    .get(0, application, caller)
                    .map_err(|_| BuildError::Preparation)?
                    .copied()
                    .unwrap_or(0_u64);
                let id = admission.copy_id(application)?;
                let next = visit
                    .checked_add(1)
                    .ok_or_else(|| admission.wire(WireGraphPreparationError::SizeOverflow))?;
                seen.insert(0, id, next, caller)
                    .map_err(|_| BuildError::Preparation)?;
                let mut rank = 0;
                let mut selected = None;
                for row in &captured {
                    if admission.same(&row.application, application)? {
                        if rank == visit {
                            selected = Some(row);
                            break;
                        }
                        rank += 1;
                    }
                }
                if match node.term.as_ref() {
                    Some(term) => admission.same(term, application)?,
                    None => false,
                } {
                    let row = selected
                        .ok_or_else(|| fault("projected-body-term-has-captured-location"))?;
                    let original_key = node
                        .key
                        .as_ref()
                        .ok_or_else(|| fault("captured-body-application-has-admitted-key"))?;
                    let key = match caller {
                        Some(caller) => caller
                            .copy_key(original_key)
                            .map_err(|_| BuildError::Preparation)?,
                        None => original_key.clone(),
                    };
                    let role = row.occurrence.role.as_wire();
                    let role = admission.text(role)?;
                    let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
                        key,
                        filament_exact::Origin::new(
                            filament_exact::Role::new(role),
                            row.occurrence.ordinal,
                        ),
                    );
                    let location = admission.location_copy(&row.location)?;
                    admission.push(&mut located, (position, location, occurrence))?;
                }
            }
        }
        // The function header receives its actual captured root only after
        // successful reconstruction. It owns this freshly built String.
        projection.functions[function_index].body_location = Some(body_root);
    }
    for (position, location, occurrence) in located {
        if let Some(node) = projection.nodes.get_mut(position) {
            node.location = Some(location);
            node.occurrence = Some(occurrence);
            node.captured_body = true;
        }
    }
    for function in functions_with_rows {
        let body = projection.functions[function].body;
        let order = super::super::walk_following_using(
            &projection.nodes,
            body,
            |node| node.body_walk_node,
            caller,
        )?;
        for position in order.into_iter().rev() {
            admission.work(1)?;
            let Some(node) = projection.nodes.get(position) else {
                continue;
            };
            if node.location.is_some()
                || !matches!(&node.kind,NodeKind::Let {name,..} if crate::introduced_binders::is_ieee_operand(name))
            {
                continue;
            }
            let inherited = node
                .children
                .last()
                .and_then(|child| projection.nodes.get(*child))
                .and_then(|child| child.location.as_ref());
            let inherited = inherited
                .map(|location| admission.location_copy(location))
                .transpose()?;
            if let Some(node) = projection.nodes.get_mut(position) {
                node.location = inherited;
            }
        }
    }
    Ok(())
}

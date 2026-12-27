// SPDX-License-Identifier: AGPL-3.0-or-later
//! One native body-location pairing policy for ordinary and paid readers.

use filament_contract_model::{
    CheckedBodyLocationCursorError, CheckedBodyLocationOrigin, CheckedBodyLocationRead,
    CheckedBodyLocationsWithBudget, CheckedBodySemanticLocation, CheckedKeyOrdinal, CheckedNodeId,
    CheckedOccurrence, CheckedPackageV2, CheckedTraversalBudget,
};
use filament_exact::{Bounds, Stop, StorageBudget};
use ix_trace_rs::implements;

use super::super::{fault, BuildError, Location, NodeKind, Origin, ReaderProtocolProjection};
use super::caller::ReaderProvision;
use super::id_order::IdOrder;
use super::map_funding::MapFunding;
use super::{LocationAdmission, LocationError};
use crate::wire_id::{NativeIdRanks, NativeWireGraphError, WireGraphPreparationError};

/// Lend the reader's bounds and storage owner to a checked-package traversal.
/// A stop returns unchanged; the caller records it before unwinding.
pub(super) struct Traversal<'a>(pub(super) &'a dyn ReaderProvision);
impl CheckedTraversalBudget for Traversal<'_> {
    type Error = Stop;
    fn bounds(&self) -> &Bounds {
        self.0.bounds()
    }
    fn storage(&self) -> &StorageBudget {
        self.0.storage_budget()
    }
}

struct Admission<'a> {
    caller: Option<MapFunding<'a>>,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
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
    /// `len` counters at zero.
    #[implements("FR-226-AC-13")]
    fn counters(&self, len: usize) -> Result<Vec<usize>, BuildError> {
        let mut counters = Vec::new();
        if let Some(caller) = self.caller {
            caller.storage(len.saturating_mul(std::mem::size_of::<usize>()))?;
            caller.allocation(counters.try_reserve_exact(len))?;
        }
        counters.resize(len, 0);
        Ok(counters)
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
            Some(caller) => caller.copy_id(original),
            None => Ok(original.clone()),
        }
    }

    #[implements("FR-752-AC-26")]
    fn rank_ids(&self, ids: &[&CheckedNodeId]) -> Result<NativeIdRanks, BuildError> {
        if let Some(caller) = self.caller {
            return caller.rank_ids(ids);
        }
        let mut budget =
            filament_contract_model::CheckedNativeTraversalBudget::new(self.bounds, self.storage);
        crate::wire_id::rank_node_ids_native(ids, &mut budget).map_err(|original| {
            let original = match original {
                NativeWireGraphError::Funding(stop) => WireGraphPreparationError::from(stop),
                NativeWireGraphError::NativeAllocation { requested, source } => {
                    WireGraphPreparationError::NativeAllocation { requested, source }
                }
                NativeWireGraphError::SizeOverflow => WireGraphPreparationError::SizeOverflow,
                NativeWireGraphError::Allocation(original) => {
                    WireGraphPreparationError::Allocation(original)
                }
                NativeWireGraphError::Wire(original) => WireGraphPreparationError::Wire(original),
                NativeWireGraphError::Preparation(original) => original,
            };
            self.wire(original)
        })
    }
    #[implements("FR-226-AC-13")]
    fn location_copy(&self, original: &Location) -> Result<Location, BuildError> {
        self.with_location_admission(|admission| admission.copy(original))
    }

    #[implements("FR-752-AC-26")]
    fn with_location_admission<T>(
        &self,
        visit: impl FnOnce(&mut LocationAdmission<'_>) -> Result<T, LocationError>,
    ) -> Result<T, BuildError> {
        let mut admission = LocationAdmission {
            caller: None,
            held: None,
            provision: match self.caller {
                Some(MapFunding::Diagnostic(caller)) => Some(caller),
                _ => None,
            },
            native: match self.caller {
                Some(MapFunding::Native(native)) => Some(native),
                _ => None,
            },
            failure: None,
        };
        let result = visit(&mut admission);
        match admission.failure.take() {
            Some(original) => Err(original),
            None => result.map_err(|original| match original {
                LocationError::Wire(original) => self.wire(original),
                LocationError::Retained => BuildError::Preparation,
            }),
        }
    }

    /// The captured root of one function's body.
    #[implements("FR-226-AC-13")]
    fn root(&self, origin: &CheckedBodyLocationOrigin) -> Result<Location, BuildError> {
        let CheckedBodyLocationOrigin::FunctionBody { name, index, .. } = origin;
        let index = usize::try_from(*index).map_err(|_| fault("body-index-fits"))?;
        Ok(Location::root(Origin::Body {
            function: self.text(name)?,
            index,
        }))
    }

    /// The location of the cursor's row `view` below `root`. `built` holds the
    /// previous row's chain, one entry per path step. The row writes its path
    /// as the steps it adds to a prefix of the previous row's, so only those
    /// steps are read, built and charged, and the rows of one body share one
    /// parent chain.
    #[implements("FR-226-AC-13")]
    fn location(
        &self,
        root: &Location,
        view: &CheckedBodyLocationRead<'_>,
        built: &mut Vec<Location>,
    ) -> Result<Location, BuildError> {
        let added = &view.row.location.down;
        built.truncate(view.path.len().saturating_sub(added.len()));
        for ordinal in added {
            self.work(1)?;
            let index = match ordinal {
                CheckedKeyOrdinal::Safe(value) => usize::try_from(*value).ok(),
                CheckedKeyOrdinal::BeyondSafe(text) => {
                    self.work(text.len())?;
                    text.parse::<usize>().ok()
                }
            }
            .ok_or_else(|| fault("body-location-coordinates-fit"))?;
            let parent = built.last().unwrap_or(root);
            let child = self.with_location_admission(|admission| admission.child(parent, index))?;
            self.push(built, child)?;
        }
        self.location_copy(built.last().unwrap_or(root))
    }
}

struct Cursor<'p, 'c>(
    CheckedBodyLocationsWithBudget<'p, filament_contract_model::CheckedNativeTraversalBudget<'c>>,
);

impl<'p, 'c> Cursor<'p, 'c> {
    #[implements("FR-226-AC-13")]
    fn new(
        package: &'p CheckedPackageV2,
        function: &CheckedNodeId,
        admission: &Admission<'c>,
    ) -> Result<Self, BuildError> {
        package
            .body_locations_with_native_budget(function, admission.bounds, admission.storage)
            .map(Self)
            .map_err(|original| cursor_error(admission.caller, original))
    }
    #[implements("FR-226-AC-13")]
    fn next(
        &mut self,
        admission: &Admission<'_>,
    ) -> Result<Option<CheckedBodyLocationRead<'_>>, BuildError> {
        self.0
            .next_location()
            .map_err(|original| cursor_error(admission.caller, original))
    }
}

#[implements("FR-226-AC-13")]
fn cursor_error(
    caller: Option<MapFunding<'_>>,
    original: CheckedBodyLocationCursorError<Stop>,
) -> BuildError {
    let original = match original {
        CheckedBodyLocationCursorError::Budget(stop) => match caller {
            Some(caller) => return caller.codec_failure(WireGraphPreparationError::from(stop)),
            None => return BuildError::Fault(fault("ordinary-body-locations-complete")),
        },
        CheckedBodyLocationCursorError::Read(original) => {
            CheckedBodyLocationCursorError::Read(original)
        }
        CheckedBodyLocationCursorError::Allocation { requested, source } => {
            CheckedBodyLocationCursorError::Allocation { requested, source }
        }
    };
    match caller {
        Some(caller) => caller.codec_failure(WireGraphPreparationError::Body(original)),
        None => BuildError::Fault(fault("admitted-body-locations-reconstruct")),
    }
}

struct Captured {
    application: CheckedNodeId,
    location: Location,
    occurrence: CheckedOccurrence,
}

/// The body rows of one package, ordered by their function. It is built when
/// a projection with functions first reads the package and serves every later
/// projection of it.
#[derive(Default)]
pub(in crate::reader_protocol_projection) struct BodyRows(std::cell::OnceCell<IdOrder>);

impl BodyRows {
    /// The origin the rows of `function` hold. An admitted package gives all
    /// rows of one function the same name and body index.
    #[implements("FR-226-AC-13", "FR-752-AC-26")]
    fn origin<'p>(
        &self,
        rows: &'p [CheckedBodySemanticLocation],
        function: &CheckedNodeId,
        caller: Option<MapFunding<'_>>,
    ) -> Result<Option<&'p CheckedBodyLocationOrigin>, BuildError> {
        let mut funding = caller;
        let function_at = |row: usize| {
            let CheckedBodyLocationOrigin::FunctionBody { function, .. } =
                &rows[row].location.origin;
            function
        };
        let order = match self.0.get() {
            Some(order) => order,
            None => {
                let order = IdOrder::new(rows.len(), function_at, &mut funding)?;
                self.0.get_or_init(|| order)
            }
        };
        let mut places = order.group(function, function_at, &mut funding)?;
        Ok(places
            .next_back()
            .map(|place| &rows[order.row(place)].location.origin))
    }
}

/// The original function/body/application pairing, using the original lending
/// reader in both modes. All captured rows of one function are reconstructed
/// before its projected application nodes receive any location. `body_rows`
/// is the order of `package`'s own rows.
#[implements("FR-226-AC-13")]
#[implements("FR-752-AC-26")]
pub(in crate::reader_protocol_projection) fn locate(
    projection: &mut ReaderProtocolProjection,
    package: &CheckedPackageV2,
    body_rows: &BodyRows,
    bounds: &Bounds,
    storage: &StorageBudget,
    caller: Option<MapFunding<'_>>,
) -> Result<(), BuildError> {
    let Some(data) = package.checked_term_data() else {
        return Ok(());
    };
    let admission = Admission {
        caller,
        bounds,
        storage,
    };
    let mut located = Vec::new();
    let mut functions_with_rows = Vec::new();
    for function_index in 0..projection.functions.len() {
        let function = &projection.functions[function_index];
        admission.work(1)?;
        let Some(origin) = body_rows.origin(&data.body_locations, &function.node, caller)? else {
            continue;
        };
        admission.push(&mut functions_with_rows, function_index)?;
        let body_root = admission.root(origin)?;
        let mut cursor = Cursor::new(package, &function.node, &admission)?;
        let mut captured = Vec::new();
        let mut built = Vec::new();
        while let Some(view) = cursor.next(&admission)? {
            admission.work(1)?;
            let location = admission.location(&body_root, &view, &mut built)?;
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
        let order = super::super::walk_following_using(
            &projection.nodes,
            function.body,
            |node| node.body_walk_node,
            caller,
        )?;
        let mut identity_count = captured.len();
        for position in &order {
            if let Some(node) = projection.nodes.get(*position) {
                identity_count = identity_count
                    .checked_add(usize::from(node.term.is_some()))
                    .and_then(|count| count.checked_add(node.terms().count()))
                    .ok_or_else(|| fault("body-location-identities-fit"))?;
            }
        }
        let mut identities = Vec::new();
        let _identities_held = if caller.is_none() {
            let bytes = identity_count
                .checked_mul(std::mem::size_of::<&CheckedNodeId>())
                .ok_or_else(|| fault("body-location-identities-fit"))?;
            let bytes = u64::try_from(bytes).map_err(|_| fault("body-location-identities-fit"))?;
            let held = storage
                .reserve(bytes)
                .map_err(|stop| admission.wire(stop.into()))?;
            identities
                .try_reserve_exact(identity_count)
                .map_err(|original| {
                    admission.wire(WireGraphPreparationError::Allocation(original))
                })?;
            Some(held)
        } else {
            None
        };
        for row in &captured {
            if caller.is_some() {
                admission.push(&mut identities, &row.application)?;
            } else {
                identities.push(&row.application);
            }
        }
        for position in &order {
            let Some(node) = projection.nodes.get(*position) else {
                continue;
            };
            if let Some(term) = node.term.as_ref() {
                if caller.is_some() {
                    admission.push(&mut identities, term)?;
                } else {
                    identities.push(term);
                }
            }
            for application in node.terms() {
                if caller.is_some() {
                    admission.push(&mut identities, application)?;
                } else {
                    identities.push(application);
                }
            }
        }
        let native_ranks = admission.rank_ids(&identities)?;
        let mut funding = caller;
        let by_application = IdOrder::new_by_rank(
            captured.len(),
            |row| {
                native_ranks
                    .rank_at(row)
                    .expect("captured application has a native rank")
            },
            &mut funding,
        )?;
        // The visits of each captured application so far, at the first place
        // of its rows in `by_application`.
        let mut visits = admission.counters(captured.len())?;
        let mut identity_position = captured.len();
        for position in order {
            admission.work(1)?;
            let Some(node) = projection.nodes.get(position) else {
                continue;
            };
            let term_rank = if node.term.is_some() {
                let rank = native_ranks
                    .rank_at(identity_position)
                    .ok_or_else(|| fault("projected-body-term-has-native-rank"))?;
                identity_position += 1;
                Some(rank)
            } else {
                None
            };
            for _application in node.terms() {
                let application_rank = native_ranks
                    .rank_at(identity_position)
                    .ok_or_else(|| fault("projected-body-application-has-native-rank"))?;
                identity_position += 1;
                let places = by_application.group_rank(
                    application_rank,
                    |row| {
                        native_ranks
                            .rank_at(row)
                            .expect("captured application has a native rank")
                    },
                    || admission.work(1),
                )?;
                let selected = match visits.get_mut(places.start) {
                    Some(visit) if !places.is_empty() => {
                        let place = places.start.saturating_add(*visit);
                        *visit = visit.saturating_add(1);
                        (place < places.end).then(|| &captured[by_application.row(place)])
                    }
                    _ => None,
                };
                if match node.term.as_ref() {
                    Some(_term) => {
                        admission.work(1)?;
                        term_rank == Some(application_rank)
                    }
                    None => false,
                } {
                    let row = selected
                        .ok_or_else(|| fault("projected-body-term-has-captured-location"))?;
                    let original_key = node
                        .key
                        .as_ref()
                        .ok_or_else(|| fault("captured-body-application-has-admitted-key"))?;
                    let key = match caller {
                        Some(caller) => caller.copy_key(original_key)?,
                        None => original_key.clone(),
                    };
                    let origin = crate::exact::origin(
                        row.occurrence.role.as_wire(),
                        row.occurrence.ordinal,
                        bounds,
                        storage,
                    )?;
                    let occurrence =
                        filament_semantic_value::provenance::OccurrenceKey::new(key, origin);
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

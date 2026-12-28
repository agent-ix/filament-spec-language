// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original protocol-row grouping and visit pairing under either caller.

use ix_trace_rs::implements;
use std::cell::RefCell;
use std::collections::HashMap;

use super::super::{
    fault, first_refusal, walk_using, BuildError, Location, MissingLocation, Origin,
    PackageRefusal, ReaderProtocolProjection, UnsupportedReason, UnsupportedView, ViewLocus,
    WireIndex, ROWS_POINTER,
};
use super::caller::ReaderProvision;
use super::list_room::list_room;
use super::map_funding::MapFunding;
use super::node_map::NodeMap;
use super::LocationAdmission;
use filament_contract_model::{
    CheckedNodeId, CheckedPackageV2, CheckedProtocolLocation, CheckedProtocolLocationOrigin,
    CheckedProtocolSemanticLocation,
};

type ApplicationRows<'a> = Vec<(usize, &'a CheckedProtocolSemanticLocation)>;
pub(in crate::reader_protocol_projection) struct OriginRows<'a> {
    rows: Vec<(&'a str, NodeMap<ApplicationRows<'a>>)>,
}

struct Admission<'a>(
    Option<&'a dyn ReaderProvision>,
    RefCell<HashMap<(Location, usize), Location>>,
);
impl Admission<'_> {
    #[implements("FR-226-AC-13")]
    fn work(&self, units: usize) -> Result<(), BuildError> {
        if let Some(caller) = self.0 {
            caller.work(units).map_err(BuildError::from)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), BuildError> {
        self.work(1)?;
        if let Some(caller) = self.0 {
            list_room(values, |bytes| caller.storage(bytes))
                .and_then(|grown| caller.allocation(grown))
                .map_err(BuildError::from)?;
        }
        values.push(value);
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn text(&self, original: &str) -> Result<String, BuildError> {
        match self.0 {
            Some(caller) => caller.text(original).map_err(BuildError::from),
            None => Ok(original.to_owned()),
        }
    }
    #[implements("FR-226-AC-13")]
    fn copy_id(&self, id: &CheckedNodeId) -> Result<CheckedNodeId, BuildError> {
        match self.0 {
            Some(caller) => caller.copy_id(id).map_err(BuildError::from),
            None => Ok(id.clone()),
        }
    }
    #[implements("FR-226-AC-13")]
    fn same(&self, left: &CheckedNodeId, right: &CheckedNodeId) -> Result<bool, BuildError> {
        match self.0 {
            Some(caller) => caller
                .compare_ids(left, right)
                .map(|order| order.is_eq())
                .map_err(BuildError::from),
            None => Ok(left == right),
        }
    }
    #[implements("FR-226-AC-13")]
    fn key(
        &self,
        index: &WireIndex<'_>,
        id: &CheckedNodeId,
    ) -> Result<filament_exact::NodeKey, BuildError> {
        match self.0 {
            Some(caller) => caller.key(&index.graph, id).map_err(BuildError::from),
            None => index.key(id),
        }
    }
    #[implements("FR-226-AC-13")]
    fn increment(
        &self,
        table: &mut NodeMap<usize>,
        id: &CheckedNodeId,
    ) -> Result<usize, BuildError> {
        let previous = table
            .get(0, id, self.0.map(MapFunding::Diagnostic))?
            .copied()
            .unwrap_or(0);
        let next = previous.checked_add(1).ok_or_else(|| {
            if let Some(caller) = self.0 {
                caller.overflow();
            }
            BuildError::Preparation
        })?;
        table.insert(0, self.copy_id(id)?, next, self.0.map(MapFunding::Diagnostic))?;
        Ok(previous)
    }
    #[implements("FR-226-AC-13")]
    fn format(&self, arguments: core::fmt::Arguments<'_>) -> Result<String, BuildError> {
        use core::fmt::Write;
        let Some(caller) = self.0 else {
            return Ok(arguments.to_string());
        };
        struct Output<'a> {
            caller: &'a dyn ReaderProvision,
            text: String,
            failed: bool,
        }
        impl Write for Output<'_> {
            #[implements("FR-226-AC-13")]
            fn write_str(&mut self, text: &str) -> core::fmt::Result {
                let paid = (|| {
                    self.caller.work(text.len())?;
                    self.caller.storage(text.len())?;
                    self.caller
                        .allocation(self.text.try_reserve_exact(text.len()))?;
                    self.text.push_str(text);
                    Ok::<_, super::caller::AdmissionStopped>(())
                })();
                if paid.is_err() {
                    self.failed = true;
                    return Err(core::fmt::Error);
                }
                Ok(())
            }
        }
        let mut output = Output {
            caller,
            text: String::new(),
            failed: false,
        };
        let result = output.write_fmt(arguments);
        if output.failed {
            return Err(BuildError::Preparation);
        }
        result.expect("native record formatting writes only admitted fragments");
        Ok(output.text)
    }
    #[implements("FR-226-AC-13")]
    fn location(&self, original: &CheckedProtocolLocation) -> Result<Location, BuildError> {
        let owner = match &original.origin {
            CheckedProtocolLocationOrigin::TypeDeclaration { name } => Origin::TypeDeclaration {
                name: self.text(name)?,
            },
            CheckedProtocolLocationOrigin::ProtocolAttempt { protocol, attempt } => {
                Origin::ProtocolAttempt {
                    protocol: usize::try_from(*protocol)
                        .map_err(|_| fault("reader-location-ordinal-fits"))?,
                    attempt: usize::try_from(*attempt)
                        .map_err(|_| fault("reader-location-ordinal-fits"))?,
                }
            }
        };
        let mut location = Location::root(owner);
        for ordinal in &original.path {
            self.work(1)?;
            let at = match ordinal {
                filament_contract_model::CheckedKeyOrdinal::Safe(value) => {
                    usize::try_from(*value).ok()
                }
                filament_contract_model::CheckedKeyOrdinal::BeyondSafe(text) => {
                    self.work(text.len())?;
                    text.parse().ok()
                }
            }
            .ok_or_else(|| fault("reader-location-ordinal-fits"))?;
            if let Some(child) = self.1.borrow().get(&(location.clone(), at)).cloned() {
                // Keep the native work charge of LocationAdmission::child;
                // only its allocations are avoided by reusing this prefix.
                self.work(1)?;
                if let Origin::TypeDeclaration { name } = &location.origin {
                    self.work(name.len())?;
                }
                location = child;
                continue;
            }
            let child = LocationAdmission {
                caller: None,
                held: None,
                provision: self.0,
                native: None,
                failure: None,
            }
            .child(&location, at)
            .map_err(|original| match (self.0, original) {
                (Some(_), super::LocationError::Retained) => BuildError::Preparation,
                (Some(caller), super::LocationError::Wire(original)) => {
                    caller.fail(original.into());
                    BuildError::Preparation
                }
                (None, _) => BuildError::Fault(fault("reader-location-ordinal-fits")),
            })?;
            let mut prefixes = self.1.borrow_mut();
            if let Some(caller) = self.0 {
                let entry_bytes = core::mem::size_of::<((Location, usize), Location)>();
                caller
                    .storage(entry_bytes)
                    .map_err(|_| BuildError::Preparation)?;
                caller
                    .allocation(prefixes.try_reserve(1))
                    .map_err(|_| BuildError::Preparation)?;
            } else {
                prefixes
                    .try_reserve(1)
                    .map_err(|_| BuildError::Fault(fault("reader-location-prefix-allocation")))?;
            }
            prefixes.insert((location.clone(), at), child.clone());
            drop(prefixes);
            location = child;
        }
        Ok(location)
    }
    #[implements("FR-226-AC-13")]
    #[expect(
        clippy::too_many_arguments,
        reason = "each argument is a distinct original row field needed to preserve the refusal locus"
    )]
    fn missing(
        &self,
        index: &WireIndex<'_>,
        origin: &str,
        package: &str,
        application: &CheckedNodeId,
        group: &ApplicationRows<'_>,
        at: usize,
        visits: usize,
    ) -> Result<UnsupportedView, BuildError> {
        let pointer = match group.first() {
            Some((row, _)) => self.format(format_args!("{ROWS_POINTER}/{row}/location/origin"))?,
            None => self.text(ROWS_POINTER)?,
        };
        let key = self.key(index, application)?;
        let locus = match self.0 {
            Some(caller) => caller.copy_key(&key).map_err(BuildError::from)?,
            None => key.clone(),
        };
        if let Some(caller) = self.0 {
            caller.storage(256).map_err(BuildError::from)?;
        }
        Ok(UnsupportedView {
            package: self.text(package)?,
            locus: ViewLocus::node(locus),
            reason: UnsupportedReason::MissingLocationProjection(Box::new(MissingLocation {
                origin: self.text(origin)?,
                application: key,
                index: at,
                rows: group.len(),
                visits,
                defect: ("invalid_package", "invalid-value"),
                pointer,
            })),
        })
    }
    #[implements("FR-226-AC-13")]
    fn first(
        &self,
        current: Option<UnsupportedView>,
        found: UnsupportedView,
    ) -> Result<Option<UnsupportedView>, BuildError> {
        if let (Some(caller), Some(left)) = (self.0, current.as_ref()) {
            self.work(left.package.len())?;
            self.work(found.package.len())?;
            self.work(1)?;
            if let (Some(left), Some(right)) = (left.locus.key(), found.locus.key()) {
                caller.compare_keys(left, right).map_err(BuildError::from)?;
            }
        }
        Ok(first_refusal(current, Some(found)))
    }
}

impl<'a> OriginRows<'a> {
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn new(admitted: &'a CheckedPackageV2) -> Self {
        Self::new_using(admitted, None)
            .unwrap_or_else(|_| unreachable!("ordinary protocol rows have no caller admission"))
    }
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn new_using(
        admitted: &'a CheckedPackageV2,
        caller: Option<&dyn ReaderProvision>,
    ) -> Result<Self, BuildError> {
        let admission = Admission(caller, RefCell::new(HashMap::new()));
        let mut rows: Vec<(&str, NodeMap<ApplicationRows<'a>>)> = Vec::new();
        let all = admitted
            .checked_term_data()
            .map_or(&[][..], |data| data.protocol_locations.as_slice());
        for (position, row) in all.iter().enumerate() {
            admission.work(1)?;
            let CheckedProtocolLocationOrigin::TypeDeclaration { name } = &row.location.origin
            else {
                continue;
            };
            let mut at = 0;
            while at < rows.len() {
                admission.work(name.len())?;
                admission.work(rows[at].0.len())?;
                match rows[at].0.cmp(name) {
                    core::cmp::Ordering::Less => at += 1,
                    _ => break,
                }
            }
            let same = match rows.get(at) {
                Some((held, _)) => {
                    admission.work(held.len())?;
                    admission.work(name.len())?;
                    *held == name.as_ref()
                }
                None => false,
            };
            if !same {
                admission.work(rows.len() - at)?;
                admission.push(
                    &mut rows,
                    (
                        name.as_ref(),
                        NodeMap::new(caller.map(MapFunding::Diagnostic)),
                    ),
                )?;
                let last = rows.len() - 1;
                rows[at..=last].rotate_right(1);
            }
            let applications = &mut rows[at].1;
            if applications
                .get(0, &row.application, caller.map(MapFunding::Diagnostic))?
                .is_none()
            {
                applications.insert(
                    0,
                    admission.copy_id(&row.application)?,
                    Vec::new(),
                    caller.map(MapFunding::Diagnostic),
                )?;
            }
            let group = applications
                .get_mut(0, &row.application, caller.map(MapFunding::Diagnostic))?
                .expect("the same actual application was inserted above");
            // Stable insertion by the original two scalar keys; no private
            // native-ID sorting or unadmitted sort workspace is invoked.
            let mut at = group.len();
            for (position, (_, held)) in group.iter().enumerate() {
                admission.work(1)?;
                if (row.occurrence.ordinal, row.term_ordinal)
                    < (held.occurrence.ordinal, held.term_ordinal)
                {
                    at = position;
                    break;
                }
            }
            admission.work(group.len() - at)?;
            admission.push(group, (position, row))?;
            let last = group.len() - 1;
            group[at..=last].rotate_right(1);
        }
        Ok(Self { rows })
    }
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn groups(
        &self,
    ) -> impl Iterator<Item = (&'a str, &NodeMap<ApplicationRows<'a>>)> {
        self.rows.iter().map(|(name, rows)| (*name, rows))
    }
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn into_groups(
        self,
    ) -> impl Iterator<Item = (&'a str, NodeMap<ApplicationRows<'a>>)> {
        self.rows.into_iter()
    }
    #[implements("FR-226-AC-13")]
    fn applications(
        &self,
        name: &str,
        admission: &Admission<'_>,
    ) -> Result<Option<&NodeMap<ApplicationRows<'a>>>, BuildError> {
        for (held, rows) in &self.rows {
            admission.work(held.len())?;
            admission.work(name.len())?;
            if *held == name {
                return Ok(Some(rows));
            }
        }
        Ok(None)
    }
    #[implements("FR-390-AC-31", "FR-390-AC-52", "FR-390-AC-53")]
    #[implements("FR-226-AC-16")]
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn pair(
        &self,
        projection: &mut ReaderProtocolProjection,
        origin: &str,
        package: &str,
        index: &WireIndex<'_>,
    ) -> Result<Option<UnsupportedView>, PackageRefusal> {
        match self.pair_using(projection, origin, package, index, None) {
            Ok(view) => Ok(view),
            Err(BuildError::Fault(original)) => Err(PackageRefusal::Fault(original)),
            Err(_) => {
                unreachable!("ordinary protocol pairing has no projection or caller admission")
            }
        }
    }
    #[implements("FR-390-AC-31", "FR-390-AC-52", "FR-390-AC-53")]
    #[implements("FR-226-AC-16")]
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn pair_using(
        &self,
        projection: &mut ReaderProtocolProjection,
        origin: &str,
        package: &str,
        index: &WireIndex<'_>,
        caller: Option<&dyn ReaderProvision>,
    ) -> Result<Option<UnsupportedView>, BuildError> {
        let admission = Admission(caller, RefCell::new(HashMap::new()));
        let empty = NodeMap::new(caller.map(MapFunding::Diagnostic));
        let applications = self.applications(origin, &admission)?.unwrap_or(&empty);
        let order = walk_using(&projection.nodes, projection.root, caller)?;
        let mut visits = NodeMap::new(caller.map(MapFunding::Diagnostic));
        for &position in &order {
            for application in projection.nodes[position].terms() {
                admission.increment(&mut visits, application)?;
            }
        }
        let mut seen = NodeMap::new(caller.map(MapFunding::Diagnostic));
        let mut refusal = None;
        for position in order {
            let mut terms = Vec::new();
            for application in projection.nodes[position].terms() {
                admission.push(&mut terms, admission.copy_id(application)?)?;
            }
            for application in terms {
                let visit = seen
                    .get(0, &application, caller.map(MapFunding::Diagnostic))?
                    .copied()
                    .unwrap_or(0);
                let group =
                    applications.get(0, &application, caller.map(MapFunding::Diagnostic))?;
                let total = visits
                    .get(0, &application, caller.map(MapFunding::Diagnostic))?
                    .copied()
                    .unwrap_or(0);
                let empty = Vec::new();
                let group = group.unwrap_or(&empty);
                let Some((_, row)) = group.get(visit) else {
                    let missing = admission.missing(
                        index,
                        origin,
                        package,
                        &application,
                        group,
                        visit,
                        total,
                    )?;
                    refusal = admission.first(refusal, missing)?;
                    continue;
                };
                let location = admission.location(&row.location)?;
                admission.increment(&mut seen, &application)?;
                let own = projection.nodes[position]
                    .term
                    .as_ref()
                    .map(|held| admission.same(held, &application))
                    .transpose()?
                    .unwrap_or(false);
                if own {
                    let key = projection.nodes[position]
                        .key
                        .as_ref()
                        .ok_or_else(|| fault("protocol-application-has-admitted-key"))?;
                    let key = match caller {
                        Some(caller) => caller.copy_key(key).map_err(BuildError::from)?,
                        None => key.clone(),
                    };
                    let origin = crate::exact::origin(
                        row.occurrence.role.as_wire(),
                        row.occurrence.ordinal,
                        index.bounds,
                        index.storage,
                    )?;
                    let node = &mut projection.nodes[position];
                    node.location = Some(location);
                    node.occurrence = Some(
                        filament_semantic_value::provenance::OccurrenceKey::new(key, origin),
                    );
                }
            }
        }
        for (_, application, group) in applications.iter() {
            admission.work(1)?;
            let total = visits
                .get(0, application, caller.map(MapFunding::Diagnostic))?
                .copied()
                .unwrap_or(0);
            if group.len() > total {
                let missing =
                    admission.missing(index, origin, package, application, group, total, total)?;
                refusal = admission.first(refusal, missing)?;
            }
        }
        Ok(refusal)
    }
}

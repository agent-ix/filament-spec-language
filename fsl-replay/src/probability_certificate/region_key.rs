// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one shared region product-key type (ADR-038 RL-5, FR-920 "Keys").
//!
//! The producer and the checker each build their own region and read its
//! places and fraction classes themselves; this module only validates and
//! writes the bytes (wire format only, FR-921). Nothing here derives a place or
//! a class from a clock valuation, and there is no constructor from one.
//!
//! Places are in base units: every constant is an integer after the FR-196 LCD
//! scale. A clock compared with constants up to `c` has cap `c + 1`. A clock
//! above `c` is saturated, whatever its fraction: the order of fractions
//! matters only among clocks at most `c` (Alur-Dill).

use ix_trace_rs::implements;
use serde_json::Value;

use super::MonitorMember;

use super::{canonical_json, DigitalTail, ExactProbabilityGraphError, ProbabilityProductKey};
use super::{GeneralLongRunControl, ModelKeyScope};
use filament_exact::Cancel;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError};
use quire_canonical::{Encode, Node, NodeRef, Sink, Writer};

/// Where one clock lies, in base units.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClockPlace {
    /// The clock equals the integer; at most the cap minus one.
    Integer(u64),
    /// The clock lies strictly between `integer` and `integer + 1`, at most
    /// the cap minus two below the upper end. `class` is the 1-based rank of
    /// its fractional part among the key's distinct nonzero fractions.
    Open {
        /// The integer part.
        integer: u64,
        /// The fraction class, 1-based.
        class: u32,
    },
    /// The clock is above its largest compared constant: encoded as the cap
    /// with fraction class 0.
    Saturated,
}

/// One model clock in a region key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RegionClock {
    /// The legacy declaring-type/field/receiver triple, or the original
    /// authenticated `clock_place` object under the General projection.
    pub identity: Value,
    /// The clock's cap: its largest compared constant plus one, in base units.
    pub cap: u64,
    /// Where the clock lies.
    pub place: ClockPlace,
}

/// A clock the claim adds: a list in the key type so that step 7 adds no wire
/// change. At most one entry is encodable today.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClaimClock {
    /// Elapsed time since the current General plan; its cap is `bound + 1`.
    Commit {
        /// Least current Given delay, or zero for an all-free plan.
        bound: u64,
        /// The COMMIT clock's joint region place.
        place: ClockPlace,
    },
    /// The never-reset deadline clock; its cap is `limit + 1`.
    Deadline {
        /// The closed deadline bound in base units.
        limit: u64,
        /// Where the clock lies.
        place: ClockPlace,
    },
    /// The elapsed-time measure clock; `None` before activation. Its cap is
    /// `window + 1`.
    Elapsed {
        /// The measure window in base units.
        window: u64,
        /// Where the clock lies, `None` before activation.
        place: Option<ClockPlace>,
    },
}

impl ClaimClock {
    fn cap(self) -> Option<u64> {
        match self {
            Self::Commit { bound, .. } => bound.checked_add(1),
            Self::Deadline { limit, .. } => limit.checked_add(1),
            Self::Elapsed { window, .. } => window.checked_add(1),
        }
    }

    fn place(self) -> Option<ClockPlace> {
        match self {
            Self::Commit { place, .. } => Some(place),
            Self::Deadline { place, .. } => Some(place),
            Self::Elapsed { place, .. } => place,
        }
    }
}

/// The vertex of the closure of a region a boundary-region key names.
///
/// The coordinates follow the clock entries in input order: the model clocks
/// as listed in [`RegionKey::clocks`], then a deadline or COMMIT claim clock. Each is a
/// count of `ticks_per_unit` ticks per base unit (1 once the corner is a
/// vertex in base units); the key writes the counts as decimal strings.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Corner {
    /// One coordinate per clock entry.
    pub coordinates: Vec<u64>,
    /// Ticks per base unit in which the coordinates are counted.
    pub ticks_per_unit: u64,
}

/// The checked semantic components of one region or boundary-region key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RegionKey {
    /// The checked claim's `over` binding, or `None` when there is no binding.
    pub binding: Option<Value>,
    /// The complete non-clock simulation-state form.
    pub discrete: Value,
    /// FR-196's closed time-unit form.
    pub unit: Value,
    /// The FR-196 LCD scale of the constraint constants.
    pub scale: u64,
    /// Every model clock; the encoder orders them by their identity bytes.
    pub clocks: Vec<RegionClock>,
    /// The clocks the claim adds.
    pub claim_clocks: Vec<ClaimClock>,
    /// TS-5 tail control for the state.
    pub tail: DigitalTail,
    /// The checked claim's monitor state, or `None` when it has no monitor.
    pub monitor: Option<MonitorMember>,
    /// The checked claim's exact measure accumulator, if present.
    pub accumulator: Option<Value>,
    /// The actual pending draw control, if present.
    pub pending: Option<Value>,
    /// The corner, for a boundary-region key; `None` for a region key.
    pub corner: Option<Corner>,
}

/// Whether `monitor` is FR-196's `["window",residual]` member.
fn window_monitor(monitor: Option<&Value>) -> bool {
    monitor
        .and_then(Value::as_array)
        .is_some_and(|parts| parts.len() == 2 && parts[0].as_str() == Some("window"))
}

fn place_is_valid(place: ClockPlace, cap: u64) -> bool {
    match place {
        ClockPlace::Integer(integer) => cap >= 1 && integer < cap,
        ClockPlace::Open { integer, class } => class >= 1 && cap >= 2 && integer <= cap - 2,
        ClockPlace::Saturated => cap >= 1,
    }
}

/// Recognize the family discriminator, including malformed unknown stages so
/// they cannot bypass its closed admission through the legacy region encoder.
fn general_monitor(value: &Value) -> bool {
    value.as_array().is_some_and(|parts| {
        parts.first().and_then(Value::as_str) == Some("delay-long-run")
            && parts
                .get(1)
                .and_then(Value::as_str)
                .is_some_and(|stage| stage.starts_with("region-"))
    })
}

/// The original timed owner's resolved clock-place syntax. Declaration and
/// liveness authentication remain the independent source reconstruction's.
#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn clock_place_form(value: &Value) -> bool {
    let Some(parts) = value.as_object() else {
        return false;
    };
    if parts.len() != 4
        || value["type"].as_str() != Some("clock_place")
        || !value["object"].as_object().is_some_and(|object| {
            object.len() == 4
                && object.get("type").and_then(Value::as_str) == Some("reference")
                && object.get("identity").is_some_and(Value::is_string)
                && object.get("object_type").is_some_and(Value::is_object)
                && object.get("universe").is_some_and(Value::is_object)
        })
        || !value["field"].as_object().is_some_and(|field| {
            field.len() == 2
                && field.get("node").is_some_and(Value::is_string)
                && field.get("package").is_some_and(Value::is_string)
        })
    {
        return false;
    }
    value["path"].as_array().is_some_and(|path| {
        path.iter().all(|step| {
            step.as_object().is_some_and(|members| members.len() == 2)
                && match step["type"].as_str() {
                    Some("field") => step["name"].is_string(),
                    Some("union") => step["case"].is_string(),
                    Some("slot") => natural(&step["index"]).is_some(),
                    _ => false,
                }
        })
    })
}

fn natural(value: &Value) -> Option<u64> {
    let text = value.as_str()?;
    let number = text.parse::<u64>().ok()?;
    (number.to_string() == text).then_some(number)
}

#[implements("FR-920-AC-2", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn validate_geometry(
    clocks: &[(u64, ClockPlace)],
    claims: &[ClaimClock],
    corner: Option<&Corner>,
    window: bool,
) -> Result<(), ExactProbabilityGraphError> {
    let invalid = ExactProbabilityGraphError::InvalidDigitalKey;
    if claims.len() > 1
        || clocks
            .iter()
            .any(|(cap, place)| !place_is_valid(*place, *cap))
    {
        return Err(invalid);
    }
    for claim in claims {
        let cap = claim.cap().ok_or(invalid)?;
        if claim
            .place()
            .is_some_and(|place| !place_is_valid(place, cap))
        {
            return Err(invalid);
        }
    }
    let places = || {
        clocks
            .iter()
            .map(|(_, place)| Some(*place))
            .chain(claims.iter().map(|claim| claim.place()))
    };
    let class = |place| match place {
        Some(ClockPlace::Open { class, .. }) => Some(class),
        _ => None,
    };
    let open_count = places().filter_map(class).count();
    let maximum = places().filter_map(class).max().unwrap_or(0);
    if !window
        && (usize::try_from(maximum).map_err(|_| invalid)? > open_count
            || (1..=maximum)
                .any(|expected| !places().filter_map(class).any(|class| class == expected)))
    {
        return Err(invalid);
    }
    if let Some(corner) = corner {
        if corner.ticks_per_unit == 0
            || claims
                .iter()
                .any(|claim| matches!(claim, ClaimClock::Elapsed { .. }))
            || corner.coordinates.len() != clocks.len() + claims.len()
        {
            return Err(invalid);
        }
        for (coordinate, cap) in corner.coordinates.iter().zip(
            clocks
                .iter()
                .map(|(cap, _)| Some(*cap))
                .chain(claims.iter().map(|claim| claim.cap())),
        ) {
            let limit = cap
                .and_then(|cap| cap.checked_mul(corner.ticks_per_unit))
                .ok_or(invalid)?;
            if *coordinate > limit {
                return Err(invalid);
            }
        }
    }
    Ok(())
}

fn bad_region() -> ModelKeyError {
    ModelKeyError::Unsupported("canonical region geometry")
}

/// Native node admission shares the same cap, fraction and corner validator as
/// RegionKey. Source authentication is deliberately outside this wire owner.
#[implements("FR-920-AC-2", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
pub(crate) fn admit_model_with_scope(
    node: NodeRef<'_>,
    general: bool,
    window: bool,
    corner_ticks: u64,
    scope: &ModelKeyScope<'_>,
) -> Result<(), ModelKeyError> {
    let Node::Array(parts) = node.node() else {
        return Err(bad_region());
    };
    let part = |index| parts.clone().nth(index).ok_or_else(bad_region);
    let boundary = matches!(part(0)?.node(), Node::String("boundary-region"));
    if parts.len() != if boundary { 8 } else { 7 }
        || general && !boundary
        || !matches!(part(0)?.node(), Node::String("region" | "boundary-region"))
        || super::document::general_long_run::count_node(part(3)?, scope)? == 0
    {
        return Err(bad_region());
    }
    let Node::Array(rows) = part(4)?.node() else {
        return Err(bad_region());
    };
    let complexity = rows
        .len()
        .checked_add(1)
        .and_then(|n| n.checked_mul(n))
        .ok_or(ModelKeyError::SizeOverflow)?;
    scope.work(complexity)?;
    let mut clocks = scope.vector(rows.len())?;
    let mut previous: Option<Vec<u8>> = None;
    for row in rows {
        let Node::Array(mut row) = row.node() else {
            return Err(bad_region());
        };
        if row.len() != 4 {
            return Err(bad_region());
        }
        let identity = row.next().ok_or_else(bad_region)?;
        if general {
            clock_place_node(identity, scope)?;
        } else if !matches!(identity.node(), Node::Array(parts) if parts.len() == 3) {
            return Err(bad_region());
        }
        let bytes = scope.encode(&identity)?;
        if let Some(previous) = previous.as_ref() {
            if !scope.compare(previous, &bytes)?.is_lt() {
                return Err(bad_region());
            }
        }
        previous = Some(bytes);
        let integer = super::document::general_long_run::count_node(
            row.next().ok_or_else(bad_region)?,
            scope,
        )?;
        let cap = super::document::general_long_run::count_node(
            row.next().ok_or_else(bad_region)?,
            scope,
        )?;
        let class = super::document::general_long_run::count_node(
            row.next().ok_or_else(bad_region)?,
            scope,
        )?;
        clocks.push((cap, place_from_counts(integer, class, cap)?));
    }
    let mut claims = scope.vector(1)?;
    match part(5)?.node() {
        Node::Null => {}
        Node::Array(mut claim) if claim.len() == 4 => {
            let tag = claim.next().ok_or_else(bad_region)?;
            let bound = super::document::general_long_run::count_node(
                claim.next().ok_or_else(bad_region)?,
                scope,
            )?;
            let integer = claim.next().ok_or_else(bad_region)?;
            let class = super::document::general_long_run::count_node(
                claim.next().ok_or_else(bad_region)?,
                scope,
            )?;
            let place = if matches!(integer.node(), Node::Null) {
                None
            } else {
                Some(place_from_counts(
                    super::document::general_long_run::count_node(integer, scope)?,
                    class,
                    bound.checked_add(1).ok_or_else(bad_region)?,
                )?)
            };
            let clock = match tag.node() {
                Node::String("commit") if general => ClaimClock::Commit {
                    bound,
                    place: place.ok_or_else(bad_region)?,
                },
                Node::String("deadline") if !general => ClaimClock::Deadline {
                    limit: bound,
                    place: place.ok_or_else(bad_region)?,
                },
                Node::String("elapsed") if !general && (place.is_some() || class == 0) => {
                    ClaimClock::Elapsed {
                        window: bound,
                        place,
                    }
                }
                _ => return Err(bad_region()),
            };
            claims.push(clock);
        }
        _ => return Err(bad_region()),
    }
    if !matches!(
        part(6)?.node(),
        Node::String("running" | "idle-ready" | "idle-delayed" | "idle-entry")
    ) {
        return Err(bad_region());
    }
    let corner = if boundary {
        let Node::Array(coordinates) = part(7)?.node() else {
            return Err(bad_region());
        };
        let mut output = scope.vector(coordinates.len())?;
        for coordinate in coordinates {
            output.push(super::document::general_long_run::count_node(
                coordinate, scope,
            )?);
        }
        Some(Corner {
            coordinates: output,
            ticks_per_unit: corner_ticks,
        })
    } else {
        None
    };
    validate_geometry(&clocks, &claims, corner.as_ref(), window).map_err(|_| bad_region())
}

fn place_from_counts(integer: u64, class: u64, cap: u64) -> Result<ClockPlace, ModelKeyError> {
    let class = u32::try_from(class).map_err(|_| bad_region())?;
    Ok(match (integer, class) {
        (integer, 0) if integer == cap => ClockPlace::Saturated,
        (integer, 0) => ClockPlace::Integer(integer),
        (integer, class) => ClockPlace::Open { integer, class },
    })
}

#[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn clock_place_node(node: NodeRef<'_>, scope: &ModelKeyScope<'_>) -> Result<(), ModelKeyError> {
    let Node::Object(members) = node.node() else {
        return Err(bad_region());
    };
    scope.work(members.len())?;
    if members.len() != 4
        || !matches!(
            node.get("type").map(|v| v.node()),
            Some(Node::String("clock_place"))
        )
    {
        return Err(bad_region());
    }
    let object = node.get("object").ok_or_else(bad_region)?;
    if !matches!(object.node(), Node::Object(parts) if parts.len() == 4)
        || !matches!(
            object.get("type").map(|v| v.node()),
            Some(Node::String("reference"))
        )
        || !matches!(
            object.get("identity").map(|v| v.node()),
            Some(Node::String(_))
        )
        || !matches!(
            object.get("object_type").map(|v| v.node()),
            Some(Node::Object(_))
        )
        || !matches!(
            object.get("universe").map(|v| v.node()),
            Some(Node::Object(_))
        )
    {
        return Err(bad_region());
    }
    let field = node.get("field").ok_or_else(bad_region)?;
    if !matches!(field.node(), Node::Object(parts) if parts.len() == 2)
        || !matches!(field.get("node").map(|v| v.node()), Some(Node::String(_)))
        || !matches!(
            field.get("package").map(|v| v.node()),
            Some(Node::String(_))
        )
    {
        return Err(bad_region());
    }
    let Node::Array(path) = node.get("path").ok_or_else(bad_region)?.node() else {
        return Err(bad_region());
    };
    for step in path {
        scope.work(1)?;
        if !matches!(step.node(), Node::Object(parts) if parts.len() == 2) {
            return Err(bad_region());
        }
        match step.get("type").map(|v| v.node()) {
            Some(Node::String("field"))
                if matches!(step.get("name").map(|v| v.node()), Some(Node::String(_))) => {}
            Some(Node::String("union"))
                if matches!(step.get("case").map(|v| v.node()), Some(Node::String(_))) => {}
            Some(Node::String("slot")) => {
                super::document::general_long_run::count_node(
                    step.get("index").ok_or_else(bad_region)?,
                    scope,
                )?;
            }
            _ => return Err(bad_region()),
        }
    }
    Ok(())
}

impl RegionKey {
    /// Check the key's structure: places within caps, classes `1..=K` with no
    /// gap over every open place (under a window monitor, over the open places
    /// and the obligation clocks together, which its reader checks),
    /// identities are distinct legacy triples or General clock-place objects,
    /// at most one claim clock, and a corner of the right shape. General uses
    /// only COMMIT and an integral LCD corner; other families retain their roles.
    ///
    /// Structural only. Whether a corner is a vertex of the closure of the
    /// region is geometry, which each side tests against its own region.
    #[implements("FR-920-AC-2", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn validate(&self) -> Result<(), ExactProbabilityGraphError> {
        let general = self.monitor.as_deref().is_some_and(general_monitor);
        if general {
            super::GeneralLongRunControl::validate_monitor(
                self.monitor
                    .as_deref()
                    .ok_or(ExactProbabilityGraphError::InvalidDigitalKey)?,
            )
            .map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
        }
        self.validate_structure(general)
    }

    #[implements("FR-920-AC-2", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn validate_structure(&self, general: bool) -> Result<(), ExactProbabilityGraphError> {
        let invalid = ExactProbabilityGraphError::InvalidDigitalKey;
        if self.scale == 0
            || self.claim_clocks.len() > 1
            || general
                && (self.accumulator.is_some()
                    || self
                        .corner
                        .as_ref()
                        .is_none_or(|corner| corner.ticks_per_unit != 1))
            || self
                .claim_clocks
                .iter()
                .any(|claim| general != matches!(claim, ClaimClock::Commit { .. }))
        {
            return Err(invalid);
        }
        let mut identities = Vec::with_capacity(self.clocks.len());
        for clock in &self.clocks {
            let identity_valid = if general {
                clock_place_form(&clock.identity)
            } else {
                clock
                    .identity
                    .as_array()
                    .is_some_and(|parts| parts.len() == 3)
            };
            if !identity_valid || !place_is_valid(clock.place, clock.cap) {
                return Err(invalid);
            }
            identities.push(canonical_json(&clock.identity)?);
        }
        identities.sort();
        if identities.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(invalid);
        }
        let clocks = self
            .clocks
            .iter()
            .map(|clock| (clock.cap, clock.place))
            .collect::<Vec<_>>();
        validate_geometry(
            &clocks,
            &self.claim_clocks,
            self.corner.as_ref(),
            window_monitor(self.monitor.as_deref()),
        )
    }

    /// Validate, then write the FR-920 canonical ProductKey.
    #[implements("FR-920-AC-2", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn encode(&self) -> Result<ProbabilityProductKey, ExactProbabilityGraphError> {
        self.validate()?;
        let mut order = self
            .clocks
            .iter()
            .enumerate()
            .map(|(index, clock)| canonical_json(&clock.identity).map(|bytes| (bytes, index)))
            .collect::<Result<Vec<_>, _>>()?;
        order.sort();
        let events = RegionEvents {
            key: self,
            order: &order,
            control: None,
            pending: None,
            metadata: None,
            bytes: u64::MAX,
        };
        let key = ProbabilityProductKey(
            quire_canonical::to_vec(&events, quire_canonical::Limits::new(u64::MAX))
                .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?,
        );
        if self.monitor.as_deref().is_some_and(general_monitor) {
            super::GeneralLongRunControl::validate_key(&key)
                .map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
        }
        Ok(key)
    }

    /// Encode the native region key with the original caller's cumulative
    /// admission for identity ordering, validation, canonical staging and output.
    ///
    /// # Errors
    /// Caller denial, cancellation, malformed geometry and encoding refusals.
    #[implements("FR-196-AC-28", "FR-920-AC-2", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn encode_with_budget(
        &self,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        self.encode_in_scope(
            None,
            None,
            None,
            &ModelKeyScope::new(identity, budget, cancel),
        )
    }

    /// Emit typed General control and existing canonical pending octets directly,
    /// without constructing intermediate JSON control or draw values.
    /// `monitor` and `pending` in this RegionKey must be absent.
    ///
    /// # Errors
    /// The same original caller and canonical-key refusals as `encode_with_budget`.
    #[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn encode_general_with_budget(
        &self,
        control: &GeneralLongRunControl,
        pending: Option<&[u8]>,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        if self.monitor.is_some() || self.pending.is_some() {
            return Err(bad_region());
        }
        let scope = ModelKeyScope::new(identity, budget, cancel);
        let pending = pending.map(|bytes| scope.read(bytes)).transpose()?;
        self.encode_in_scope(
            Some(control),
            pending.as_ref().map(|doc| doc.root()),
            None,
            &scope,
        )
    }

    /// Emit the same General key from original canonical model/clock bytes and
    /// borrowed native binding/unit identities, without constructing JSON values.
    /// The metadata Value fields in this RegionKey must be null or absent; its
    /// clock caps/places, scale, tail and corner remain the existing geometry.
    ///
    /// # Errors
    /// Original caller admission, byte/cancellation and canonical-key refusals.
    #[allow(
        clippy::too_many_arguments,
        reason = "One native key combines its existing geometry, original metadata and caller admission."
    )]
    #[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn encode_general_from_canonical_with_budget(
        &self,
        control: &GeneralLongRunControl,
        pending: Option<&[u8]>,
        model_bytes: &[u8],
        clock_identities: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        self.encode_canonical_metadata(
            Some(control),
            pending,
            model_bytes,
            clock_identities,
            binding,
            unit,
            identity,
            budget,
            cancel,
        )
    }

    /// Emit the ordinary region key from original canonical model and legacy
    /// clock-identity bytes, borrowing its native binding and declared unit.
    /// Geometry and bytes have the same meaning as [`Self::encode_with_budget`].
    /// Metadata Value fields must be null or absent; no General control or
    /// additional key member is introduced.
    ///
    /// # Errors
    /// Original caller admission, cancellation and canonical-key refusals.
    #[allow(
        clippy::too_many_arguments,
        reason = "Existing region geometry, original metadata and caller admission form one key."
    )]
    #[implements("FR-920-AC-11", "FR-198-AC-15")]
    pub fn encode_from_canonical_with_budget(
        &self,
        model_bytes: &[u8],
        clock_identities: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        self.encode_canonical_metadata(
            None,
            None,
            model_bytes,
            clock_identities,
            binding,
            unit,
            identity,
            budget,
            cancel,
        )
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "The existing canonical metadata owner serves ordinary and General keys."
    )]
    #[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14", "FR-198-AC-15")]
    fn encode_canonical_metadata(
        &self,
        control: Option<&GeneralLongRunControl>,
        pending: Option<&[u8]>,
        model_bytes: &[u8],
        clock_identities: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: IdentityLimits,
        budget: &mut dyn ModelKeyBudget,
        cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        if self.binding.is_some()
            || !self.discrete.is_null()
            || !self.unit.is_null()
            || self.monitor.is_some()
            || self.pending.is_some()
            || self.accumulator.is_some()
            || self.clocks.iter().any(|clock| !clock.identity.is_null())
            || self.clocks.len() != clock_identities.len()
        {
            return Err(bad_region());
        }
        let scope = ModelKeyScope::new(identity, budget, cancel);
        let model = scope.read(model_bytes)?;
        let mut clocks = scope.vector(clock_identities.len())?;
        for bytes in clock_identities {
            clocks.push(scope.read(bytes)?);
        }
        let metadata = RegionMetadata {
            binding,
            discrete: model.root(),
            unit,
            clocks: &clocks,
        };
        let pending = pending.map(|bytes| scope.read(bytes)).transpose()?;
        self.encode_in_scope(
            control,
            pending.as_ref().map(|doc| doc.root()),
            Some(&metadata),
            &scope,
        )
    }

    #[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn encode_in_scope(
        &self,
        control: Option<&GeneralLongRunControl>,
        pending: Option<NodeRef<'_>>,
        metadata: Option<&RegionMetadata<'_>>,
        scope: &ModelKeyScope<'_>,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        scope.poll()?;
        let general = control.is_some() || self.monitor.as_deref().is_some_and(general_monitor);
        if general
            && self
                .corner
                .as_ref()
                .is_none_or(|corner| corner.ticks_per_unit != 1)
        {
            return Err(bad_region());
        }
        let mut order: Vec<(Vec<u8>, usize)> = scope.vector(self.clocks.len())?;
        for (index, clock) in self.clocks.iter().enumerate() {
            scope.work(1)?;
            let bytes = match metadata {
                Some(source) => {
                    scope.encode(&source.clocks.get(index).ok_or_else(bad_region)?.root())?
                }
                None => scope.encode(&clock.identity)?,
            };
            order.push((bytes, index));
            let mut position = order.len() - 1;
            while position > 0 {
                let comparison = scope.compare(&order[position - 1].0, &order[position].0)?;
                if comparison.is_eq() {
                    return Err(bad_region());
                }
                if comparison.is_lt() {
                    break;
                }
                scope.work(1)?;
                order.swap(position - 1, position);
                position -= 1;
            }
        }
        let events = RegionEvents {
            key: self,
            order: &order,
            control,
            pending,
            metadata,
            bytes: scope.identity.input_bytes,
        };
        let bytes = scope.encode(&events)?;
        let parsed = scope.read(&bytes)?;
        if general {
            super::document::admit_general_node_with_scope(parsed.root(), scope)?;
        } else {
            let Node::Array(parts) = parsed.root().node() else {
                return Err(bad_region());
            };
            let Node::Array(model) = parts.clone().nth(4).ok_or_else(bad_region)?.node() else {
                return Err(bad_region());
            };
            admit_model_with_scope(
                model.clone().nth(1).ok_or_else(bad_region)?,
                false,
                window_monitor(self.monitor.as_deref()),
                self.corner
                    .as_ref()
                    .map_or(1, |corner| corner.ticks_per_unit),
                scope,
            )?;
        }
        Ok(ProbabilityProductKey(bytes))
    }
}

struct RegionEvents<'a> {
    key: &'a RegionKey,
    order: &'a [(Vec<u8>, usize)],
    control: Option<&'a GeneralLongRunControl>,
    pending: Option<NodeRef<'a>>,
    metadata: Option<&'a RegionMetadata<'a>>,
    bytes: u64,
}

/// Borrowed inputs to the existing event owner, never a transported key type.
struct RegionMetadata<'a> {
    binding: Option<&'a filament_exact::ObjectReference>,
    discrete: NodeRef<'a>,
    unit: &'a filament_exact::NodeKey,
    clocks: &'a [quire_canonical::Document],
}

impl Encode for RegionEvents<'_> {
    #[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        use super::document::general_long_run::{decimal, ControlEvents};
        let malformed = || quire_canonical::Error::Serialize("region-key shape".into());
        let key = self.key;
        if key.claim_clocks.len() > 1 {
            return Err(malformed());
        }
        writer.begin_array()?;
        writer.string("filament.probability-product-key/v1")?;
        match self.metadata {
            Some(source) => match source.binding {
                Some(reference) => {
                    fsl_eval::simulation::model::encode_reference(reference, writer)?
                }
                None => writer.null()?,
            },
            None => match key.binding.as_ref() {
                Some(value) => value.encode_into(writer)?,
                None => writer.null()?,
            },
        }
        writer.null()?;
        writer.null()?;
        writer.begin_array()?;
        writer.string("filament.simulation.state-key/v1")?;
        writer.begin_array()?;
        writer.string(if key.corner.is_some() {
            "boundary-region"
        } else {
            "region"
        })?;
        match self.metadata {
            Some(source) => {
                source.discrete.encode_into(writer)?;
                writer.begin_array()?;
                writer.string("declared")?;
                fsl_foundation::node_wire::encode_node_key(source.unit, writer)?;
                writer.end_array()?;
            }
            None => {
                key.discrete.encode_into(writer)?;
                key.unit.encode_into(writer)?;
            }
        }
        decimal(key.scale, writer)?;
        writer.begin_array()?;
        for (_, index) in self.order {
            let clock = key.clocks.get(*index).ok_or_else(malformed)?;
            writer.begin_array()?;
            match self.metadata {
                Some(source) => source
                    .clocks
                    .get(*index)
                    .ok_or_else(malformed)?
                    .root()
                    .encode_into(writer)?,
                None => clock.identity.encode_into(writer)?,
            }
            place_events(clock.place, clock.cap, writer)?;
            writer.end_array()?;
        }
        writer.end_array()?;
        match key.claim_clocks.first().copied() {
            None => writer.null()?,
            Some(claim) => {
                writer.begin_array()?;
                let (tag, bound) = match claim {
                    ClaimClock::Commit { bound, .. } => ("commit", bound),
                    ClaimClock::Deadline { limit, .. } => ("deadline", limit),
                    ClaimClock::Elapsed { window, .. } => ("elapsed", window),
                };
                writer.string(tag)?;
                decimal(bound, writer)?;
                let cap = claim.cap().ok_or_else(malformed)?;
                match claim.place() {
                    Some(place) => {
                        let (integer, class) = place_counts(place, cap);
                        decimal(integer, writer)?;
                        decimal(u64::from(class), writer)?;
                    }
                    None => {
                        writer.null()?;
                        decimal(0, writer)?;
                    }
                }
                writer.end_array()?;
            }
        }
        writer.string(key.tail.tag())?;
        if let Some(corner) = key.corner.as_ref() {
            if corner.coordinates.len() != key.clocks.len() + key.claim_clocks.len() {
                return Err(malformed());
            }
            writer.begin_array()?;
            for (_, index) in self.order {
                decimal(
                    *corner.coordinates.get(*index).ok_or_else(malformed)?,
                    writer,
                )?;
            }
            for coordinate in corner
                .coordinates
                .get(key.clocks.len()..)
                .ok_or_else(malformed)?
            {
                decimal(*coordinate, writer)?;
            }
            writer.end_array()?;
        }
        writer.end_array()?;
        writer.end_array()?;
        match (self.control, key.monitor.as_deref()) {
            (Some(control), None) => ControlEvents {
                control,
                bytes: self.bytes,
            }
            .encode_into(writer)?,
            (None, Some(value)) => value.encode_into(writer)?,
            (None, None) => writer.null()?,
            (Some(_), Some(_)) => return Err(malformed()),
        }
        match key.accumulator.as_ref() {
            Some(value) => value.encode_into(writer)?,
            None => writer.null()?,
        }
        match (self.pending, key.pending.as_ref()) {
            (Some(node), None) => node.encode_into(writer)?,
            (None, Some(value)) => value.encode_into(writer)?,
            (None, None) => writer.null()?,
            _ => return Err(malformed()),
        }
        writer.end_array()
    }
}

fn place_counts(place: ClockPlace, cap: u64) -> (u64, u32) {
    match place {
        ClockPlace::Integer(integer) => (integer, 0),
        ClockPlace::Open { integer, class } => (integer, class),
        ClockPlace::Saturated => (cap, 0),
    }
}

fn place_events<S: Sink + ?Sized>(
    place: ClockPlace,
    cap: u64,
    writer: &mut Writer<'_, S>,
) -> Result<(), quire_canonical::Error> {
    let (integer, class) = place_counts(place, cap);
    super::document::general_long_run::decimal(integer, writer)?;
    super::document::general_long_run::decimal(cap, writer)?;
    super::document::general_long_run::decimal(u64::from(class), writer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ActivationPhase, ProbabilityDocumentError, ProbabilityKeyAdmission};
    use filament_exact::{CancelCause, Meter, ObjectId, ObjectReference};
    use ix_trace_rs::trace;
    use serde_json::json;

    fn funded<T>(
        storage_bound: u64,
        accounting: filament_exact::ScalarLimits,
        cancel: &Cancel,
        operation: impl FnOnce(&mut dyn ModelKeyBudget) -> Result<T, ModelKeyError>,
    ) -> (Result<T, ProbabilityDocumentError>, u64) {
        let mut meter = Meter::new(accounting).with_cancel(cancel.clone());
        let mut storage = 0;
        let result = {
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, storage_bound, cancel);
            operation(&mut admission).map_err(|error| admission.refusal(error))
        };
        (result, storage)
    }

    fn native_general() -> RegionKey {
        RegionKey {
            discrete: json!({"type":"simulation-state","semantic":null,"control":null,"queues":null,"roles":null,"observations":null,"bounds":null,"memory":null}),
            unit: json!([
                "declared",
                fsl_foundation::node_wire::node_key_to_json(&crate::fixture_node(2)).unwrap()
            ]),
            monitor: None,
            corner: Some(Corner {
                coordinates: Vec::new(),
                ticks_per_unit: 1,
            }),
            ..base()
        }
    }

    #[trace("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    #[test]
    fn admitted_canonical_metadata_uses_the_same_key_bytes_without_value_staging() {
        let unit = crate::fixture_node(2);
        let binding = ObjectReference::new(
            crate::fixture_universe(1),
            crate::fixture_effective(2),
            ObjectId::new("receiver").unwrap(),
        );
        let object: Value = serde_json::from_str(
            &fsl_eval::simulation::model::reference_canonical_text(&binding).unwrap(),
        )
        .unwrap();
        let mut original = native_general();
        original.binding = Some(object.clone());
        original.clocks = vec![
            RegionClock {
                identity: json!({"type":"clock_place","object":object,"field":{"package":"fixture","node":"z"},"path":[]}),
                cap: 3,
                place: ClockPlace::Integer(1),
            },
            RegionClock {
                identity: json!({"type":"clock_place","object":object,"field":{"package":"fixture","node":"a"},"path":[]}),
                cap: 2,
                place: ClockPlace::Integer(0),
            },
        ];
        original.corner.as_mut().unwrap().coordinates = vec![1, 0];
        let model = canonical_json(&original.discrete).unwrap();
        let clocks = original
            .clocks
            .iter()
            .map(|clock| canonical_json(&clock.identity).unwrap())
            .collect::<Vec<_>>();
        let control = GeneralLongRunControl::Ready { held: false };
        let cancel = Cancel::new();
        let identity = IdentityLimits::default();
        let accounting = crate::AccountingLimits::default().0;
        let (expected, _) = funded(u64::MAX, accounting, &cancel, |budget| {
            original.encode_general_with_budget(&control, None, identity, budget, &cancel)
        });
        let expected = expected.unwrap();
        let mut geometry = original;
        geometry.binding = None;
        geometry.discrete = Value::Null;
        geometry.unit = Value::Null;
        for clock in &mut geometry.clocks {
            clock.identity = Value::Null;
        }
        let (actual, used) = funded(u64::MAX, accounting, &cancel, |budget| {
            geometry.encode_general_from_canonical_with_budget(
                &control,
                None,
                &model,
                &clocks,
                Some(&binding),
                &unit,
                identity,
                budget,
                &cancel,
            )
        });
        assert_eq!(actual.unwrap(), expected);
        assert!(used > u64::try_from(expected.as_bytes().len()).unwrap());
        let (denied, _) = funded(used - 1, accounting, &cancel, |budget| {
            geometry.encode_general_from_canonical_with_budget(
                &control,
                None,
                &model,
                &clocks,
                Some(&binding),
                &unit,
                identity,
                budget,
                &cancel,
            )
        });
        assert!(matches!(
            denied,
            Err(ProbabilityDocumentError::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        let (missing, _) = funded(u64::MAX, accounting, &cancel, |budget| {
            geometry.encode_general_from_canonical_with_budget(
                &control,
                None,
                &model,
                &clocks[..1],
                Some(&binding),
                &unit,
                identity,
                budget,
                &cancel,
            )
        });
        assert!(
            missing.is_err(),
            "canonical clock coverage is complete at the shared encoder boundary"
        );
    }

    #[trace("FR-920-AC-11", "FR-198-AC-15")]
    #[test]
    fn ordinary_canonical_metadata_preserves_exact_bytes_and_original_storage_denial() {
        let unit = crate::fixture_node(2);
        let binding = ObjectReference::new(
            crate::fixture_universe(1),
            crate::fixture_effective(2),
            ObjectId::new("receiver").expect("object id"),
        );
        let object: Value = serde_json::from_str(
            &fsl_eval::simulation::model::reference_canonical_text(&binding).expect("reference"),
        )
        .expect("reference JSON");
        let mut original = native_general();
        original.binding = Some(object);
        original.clocks = vec![RegionClock {
            identity: identity("x"),
            cap: 3,
            place: ClockPlace::Open {
                integer: 1,
                class: 1,
            },
        }];
        original.corner = Some(Corner {
            coordinates: vec![4],
            ticks_per_unit: 2,
        });
        let model = canonical_json(&original.discrete).expect("model bytes");
        let clocks = vec![canonical_json(&original.clocks[0].identity).expect("clock bytes")];
        let cancel = Cancel::new();
        let identity = IdentityLimits::default();
        let accounting = crate::AccountingLimits::default().0;
        let (expected, _) = funded(u64::MAX, accounting, &cancel, |budget| {
            original.encode_with_budget(identity, budget, &cancel)
        });
        let expected = expected.expect("ordinary original key");
        let mut geometry = original;
        geometry.binding = None;
        geometry.discrete = Value::Null;
        geometry.unit = Value::Null;
        geometry.clocks[0].identity = Value::Null;
        let (actual, used) = funded(u64::MAX, accounting, &cancel, |budget| {
            geometry.encode_from_canonical_with_budget(
                &model,
                &clocks,
                Some(&binding),
                &unit,
                identity,
                budget,
                &cancel,
            )
        });
        assert_eq!(actual.expect("admitted ordinary key"), expected);
        assert!(used > 0);
        let (denied, _) = funded(used - 1, accounting, &cancel, |budget| {
            geometry.encode_from_canonical_with_budget(
                &model,
                &clocks,
                Some(&binding),
                &unit,
                identity,
                budget,
                &cancel,
            )
        });
        assert!(matches!(
            denied,
            Err(ProbabilityDocumentError::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
    }

    #[trace("FR-196-AC-28", "FR-920-AC-2", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    #[test]
    fn admitted_region_encoding_retains_legacy_bytes_and_cumulative_caller_storage() {
        let key = with_clock(ClockPlace::Integer(1), 3);
        let expected = key.encode().unwrap();
        let cancel = Cancel::new();
        let accounting = crate::AccountingLimits::default().0;
        let identity = IdentityLimits::default();
        let (actual, used) = funded(u64::MAX, accounting, &cancel, |budget| {
            key.encode_with_budget(identity, budget, &cancel)
        });
        assert_eq!(actual.unwrap(), expected);
        assert!(
            used > u64::try_from(expected.as_bytes().len()).unwrap(),
            "canonical staging and destination both consume the original caller"
        );
        let (twice, cumulative) = funded(u64::MAX, accounting, &cancel, |budget| {
            key.encode_with_budget(identity, budget, &cancel)?;
            key.encode_with_budget(identity, budget, &cancel)
        });
        assert_eq!(twice.unwrap(), expected);
        assert_eq!(cumulative, used * 2);
        let (denied, _) = funded(used, accounting, &cancel, |budget| {
            key.encode_with_budget(identity, budget, &cancel)?;
            key.encode_with_budget(identity, budget, &cancel)
        });
        assert!(matches!(
            denied,
            Err(ProbabilityDocumentError::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
    }

    #[trace("FR-196-AC-14", "FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    #[test]
    fn admitted_general_control_pending_and_activation_preserve_original_octets() {
        let source = native_general();
        let control = GeneralLongRunControl::Ready { held: false };
        let mut legacy = source.clone();
        legacy.monitor = Some(control.to_json().unwrap().into());
        let expected = legacy.encode().unwrap();
        let identity = IdentityLimits::default();
        let cancel = Cancel::new();
        let accounting = crate::AccountingLimits::default().0;
        let (key, _) = funded(u64::MAX, accounting, &cancel, |budget| {
            source.encode_general_with_budget(&control, None, identity, budget, &cancel)
        });
        let key = key.unwrap();
        assert_eq!(key, expected);
        let instance = ObjectReference::new(
            crate::fixture_universe(1),
            crate::fixture_effective(2),
            ObjectId::new("receiver").unwrap(),
        );
        for phase in [ActivationPhase::Waiting, ActivationPhase::Active] {
            let expected = key
                .with_activation(
                    &instance,
                    phase,
                    crate::ProbabilityDocumentIoLimits::default(),
                    &cancel,
                )
                .unwrap();
            let (activated, _) = funded(u64::MAX, accounting, &cancel, |budget| {
                key.with_activation_with_budget(&instance, phase, identity, budget, &cancel)
            });
            assert_eq!(activated.unwrap(), expected);
        }
        let pending=br#"["drawn",[{"node":"A","package":"fixture"},{"receiver":"original"},[{"field":{"node":"x","package":"fixture"},"object":{"receiver":"original"},"path":[],"type":"clock_place"}]],[]]"#;
        let (operation, _) = funded(u64::MAX, accounting, &cancel, |budget| {
            let schedule =
                crate::Schedule::read_pending_with_budget(pending, identity, budget, &cancel)?;
            let control = GeneralLongRunControl::Operation {
                held: false,
                physical_pre: key.clone(),
                identity: Box::new(schedule),
            };
            source.encode_general_with_budget(&control, Some(pending), identity, budget, &cancel)
        });
        let operation = operation.unwrap();
        let raw: Value = serde_json::from_slice(operation.as_bytes()).unwrap();
        assert_eq!(
            raw[7],
            serde_json::from_slice::<Value>(pending).unwrap(),
            "full opaque clock selectors and the empty public draw survive"
        );
        let (read, _) = funded(u64::MAX, accounting, &cancel, |budget| {
            GeneralLongRunControl::from_key_with_budget(&operation, identity, budget, &cancel)
        });
        assert!(matches!(
            read.unwrap(),
            GeneralLongRunControl::Operation { .. }
        ));
    }

    #[trace("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    #[test]
    fn admitted_key_denials_keep_storage_work_byte_and_original_cancel_causes() {
        let source = native_general();
        let control = GeneralLongRunControl::Ready { held: false };
        let identity = IdentityLimits::default();
        let cancel = Cancel::new();
        let accounting = crate::AccountingLimits::default().0;
        let (storage, _) = funded(0, accounting, &cancel, |budget| {
            source.encode_general_with_budget(&control, None, identity, budget, &cancel)
        });
        assert!(matches!(
            storage,
            Err(ProbabilityDocumentError::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        let mut no_work = accounting;
        no_work.work_units = 0;
        let (work, _) = funded(u64::MAX, no_work, &cancel, |budget| {
            source.encode_general_with_budget(&control, None, identity, budget, &cancel)
        });
        assert!(matches!(work, Err(ProbabilityDocumentError::Accounting(_))));
        let mut small = identity;
        small.input_bytes = 1;
        let (bytes, _) = funded(u64::MAX, accounting, &cancel, |budget| {
            source.encode_general_with_budget(&control, None, small, budget, &cancel)
        });
        assert!(matches!(
            bytes,
            Err(ProbabilityDocumentError::KeyEncoding(
                fsl_eval::simulation::EncodingRefusal::Limit(_)
            ))
        ));
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let (stopped, used) = funded(u64::MAX, accounting, &cancel, |budget| {
            source.encode_general_with_budget(&control, None, identity, budget, &cancel)
        });
        assert_eq!(
            stopped,
            Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
        );
        assert_eq!(used, 0);
    }

    fn identity(name: &str) -> Value {
        json!(["Type", name, ["u", "object"]])
    }

    fn base() -> RegionKey {
        RegionKey {
            binding: None,
            discrete: json!([]),
            unit: json!(["unit", "second"]),
            scale: 1,
            clocks: Vec::new(),
            claim_clocks: Vec::new(),
            tail: DigitalTail::Running,
            monitor: Some(json!(["measure", null, "active"]).into()),
            accumulator: None,
            pending: None,
            corner: None,
        }
    }

    fn text(key: &RegionKey) -> String {
        String::from_utf8_lossy(key.encode().expect("encodes").as_bytes()).into_owned()
    }

    fn with_clock(place: ClockPlace, cap: u64) -> RegionKey {
        RegionKey {
            clocks: vec![RegionClock {
                identity: identity("x"),
                cap,
                place,
            }],
            ..base()
        }
    }

    #[trace("FR-920-AC-1", "FR-920-AC-2", "FR-920-AC-11")]
    #[test]
    fn legacy_region_clock_and_deadline_bytes_remain_unchanged() {
        let mut key = with_clock(ClockPlace::Integer(1), 3);
        key.claim_clocks = vec![ClaimClock::Deadline {
            limit: 2,
            place: ClockPlace::Integer(0),
        }];
        key.corner = Some(Corner {
            coordinates: vec![1, 0],
            ticks_per_unit: 1,
        });
        assert_eq!(
            text(&key),
            r#"["filament.probability-product-key/v1",null,null,null,["filament.simulation.state-key/v1",["boundary-region",[],["unit","second"],"1",[[["Type","x",["u","object"]],"1","3","0"]],["deadline","2","0","0"],"running",["1","0"]]],["measure",null,"active"],null,null]"#
        );
    }

    #[trace("FR-920-AC-1")]
    #[test]
    fn a_clock_above_its_constant_is_saturated_with_no_fraction() {
        // cap 3: the largest constant is 2.
        assert!(text(&with_clock(ClockPlace::Saturated, 3)).contains(r#","3","3","0"]"#));
        assert!(text(&with_clock(ClockPlace::Integer(2), 3)).contains(r#","2","3","0"]"#));
        assert_ne!(
            text(&with_clock(ClockPlace::Saturated, 3)),
            text(&with_clock(ClockPlace::Integer(2), 3)),
            "the largest constant is not saturated"
        );
        let deadline = |place| RegionKey {
            claim_clocks: vec![ClaimClock::Deadline { limit: 2, place }],
            ..base()
        };
        // A deadline clock in (2, 3) is the same region as one at 5.
        assert!(text(&deadline(ClockPlace::Saturated)).contains(r#"["deadline","2","3","0"]"#));
        assert!(text(&deadline(ClockPlace::Open {
            integer: 1,
            class: 1
        }))
        .contains(r#"["deadline","2","1","1"]"#));
    }

    #[trace("FR-920-AC-1")]
    #[test]
    fn the_elapsed_measure_clock_encodes_with_its_fraction_and_null_before_activation() {
        let elapsed = |place| RegionKey {
            claim_clocks: vec![ClaimClock::Elapsed { window: 2, place }],
            ..base()
        };
        assert!(text(&elapsed(Some(ClockPlace::Open {
            integer: 1,
            class: 1
        })))
        .contains(r#"["elapsed","2","1","1"]"#));
        assert!(text(&elapsed(None)).contains(r#"["elapsed","2",null,"0"]"#));
        assert_ne!(
            text(&elapsed(Some(ClockPlace::Integer(1)))),
            text(&elapsed(Some(ClockPlace::Open {
                integer: 1,
                class: 1
            }))),
            "a whole clock differs from a fractional one"
        );
        assert_eq!(
            elapsed(Some(ClockPlace::Integer(3))).encode(),
            Err(ExactProbabilityGraphError::InvalidDigitalKey),
            "the clock is saturated above the window"
        );
    }

    #[trace("FR-920-AC-2")]
    #[test]
    fn keys_that_differ_only_in_a_fraction_class_are_distinct() {
        let two = |first, second| RegionKey {
            clocks: vec![
                RegionClock {
                    identity: identity("a"),
                    cap: 4,
                    place: ClockPlace::Open {
                        integer: 1,
                        class: first,
                    },
                },
                RegionClock {
                    identity: identity("b"),
                    cap: 4,
                    place: ClockPlace::Open {
                        integer: 1,
                        class: second,
                    },
                },
            ],
            ..base()
        };
        let (a, b) = (two(1, 2).encode().unwrap(), two(2, 1).encode().unwrap());
        assert_ne!(a, b);
        assert_ne!(a, two(1, 1).encode().unwrap());
    }

    /// FR-196 "Timed window monitor key" and FR-920 "Keys": an obligation clock
    /// ranks among the model clocks, so a valid window key can leave the
    /// model clocks' classes with a gap the obligation fills. Here an
    /// obligation at elapsed 0.1 holds class 1 and the model clock at 0.5
    /// class 2; the same model place under a monitor that is not a window
    /// monitor is still refused.
    #[trace("FR-196-AC-19")]
    #[test]
    fn a_window_key_whose_obligation_holds_a_class_below_the_model_clock_validates() {
        let mut key = with_clock(
            ClockPlace::Open {
                integer: 0,
                class: 2,
            },
            3,
        );
        key.monitor = Some(json!(["window", ["eventually", "0", "0", "1"]]).into());
        assert_eq!(key.validate(), Ok(()));
        assert!(text(&key).contains(r#"["window",["eventually","0","0","1"]]"#));
        key.monitor = Some(json!(["deadline", "eventually", "pending"]).into());
        assert_eq!(
            key.validate(),
            Err(ExactProbabilityGraphError::InvalidDigitalKey)
        );
    }

    #[trace("FR-920-AC-2")]
    #[test]
    fn validate_refuses_a_class_gap_a_place_above_the_cap_and_a_bad_corner() {
        let refused = ExactProbabilityGraphError::InvalidDigitalKey;
        assert_eq!(
            with_clock(
                ClockPlace::Open {
                    integer: 0,
                    class: 2
                },
                3
            )
            .validate(),
            Err(refused),
            "classes 1..=K with no gap"
        );
        assert_eq!(
            with_clock(
                ClockPlace::Open {
                    integer: 2,
                    class: 1
                },
                3
            )
            .validate(),
            Err(refused),
            "an open place has integer at most cap - 2"
        );
        assert_eq!(
            with_clock(ClockPlace::Integer(3), 3).validate(),
            Err(refused)
        );
        let mut corner = with_clock(ClockPlace::Integer(1), 3);
        corner.corner = Some(Corner {
            coordinates: vec![1, 1],
            ticks_per_unit: 1,
        });
        assert_eq!(corner.validate(), Err(refused), "wrong arity");
        corner.corner = Some(Corner {
            coordinates: vec![4],
            ticks_per_unit: 1,
        });
        assert_eq!(corner.validate(), Err(refused), "above the cap");
        corner.corner = Some(Corner {
            coordinates: vec![3],
            ticks_per_unit: 1,
        });
        assert!(text(&corner).contains("boundary-region"));
    }

    #[trace("FR-920-AC-1")]
    #[test]
    fn the_corner_follows_the_sorted_clock_entries() {
        let mut key = RegionKey {
            clocks: vec![
                RegionClock {
                    identity: identity("b"),
                    cap: 4,
                    place: ClockPlace::Integer(1),
                },
                RegionClock {
                    identity: identity("a"),
                    cap: 4,
                    place: ClockPlace::Integer(2),
                },
            ],
            ..base()
        };
        key.corner = Some(Corner {
            coordinates: vec![10, 20],
            ticks_per_unit: 8,
        });
        // "a" sorts before "b", so its coordinate (20) is written first.
        assert!(text(&key).contains(r#"["20","10"]"#));
    }
}

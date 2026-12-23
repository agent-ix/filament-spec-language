// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-920's reset-position wire owner and FR-921's independent ratio checker.

use super::refutation::{copy_draw, copy_scheduled};
use super::*;
use crate::probability_certificate::region_key::NativeRegionKey;
use crate::probability_certificate::{copy_bound, negative, positive};
mod ordered_node;
use crate::{ProductAction, Schedule};
use ix_trace_rs::implements;
use ordered_node::insert_ordered_node;
use serde_json::value::RawValue;

/// Candidate reset-position evidence. Construction grants no acceptance.
#[derive(Debug, Eq, PartialEq)]
pub struct ResetLongRunDocument {
    /// Shared identity, predicate, value and component rows.
    pub certificate: LongRunProbabilityDocument,
    /// Checked physical time unit.
    pub unit: filament_exact::NodeKey,
    /// Positive least common denominator of the source constants.
    pub scale: u64,
    /// Independently reconstructed reset-position projection.
    pub projection: ResetLongRunProjection,
    /// Proper transient continuation ranks, excluding committed and terminal keys.
    pub ranking: Vec<(ProbabilityProductKey, u64)>,
    /// Transient continuation, excluding committed and terminal keys.
    pub policy: Vec<LongRunPolicyRow>,
    /// Concrete endpoint realization for all selected scoped policies.
    pub realization: ResetLongRunRealization,
}

/// The closed source projection selected by a conditional delay-ratio document.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResetLongRunProjection {
    /// Every live source clock resets at each actual operation.
    Reset,
    /// Only the canonical observed-field closure contributes clock ages.
    ObservedReset,
}

impl ResetLongRunProjection {
    #[implements("FR-920-AC-10")]
    fn as_str(self) -> &'static str {
        match self {
            Self::Reset => "reset-position/v1",
            Self::ObservedReset => "observed-reset-position/v1",
        }
    }
}

/// The one document-level concrete realization.
#[derive(Debug, Eq, PartialEq)]
pub enum ResetLongRunRealization {
    /// Every selected endpoint is literally included.
    Fixed,
    /// Open endpoints approach their closure with operation-count harmonic error.
    Epsilon(Vec<ResetLongRunAnchor>),
}

/// One selected open endpoint's strictly interior scaled-time anchor.
#[derive(Debug, Eq, PartialEq)]
pub struct ResetLongRunAnchor {
    /// Selected top or component policy.
    pub scope: ResetLongRunScope,
    /// Complete reset root key.
    pub state: ProbabilityProductKey,
    /// Existing post-state action naming the selected endpoint key.
    pub choice: ProductAction,
    /// Strictly interior anchor, in LCD-scaled ticks.
    pub anchor: Rational,
}

/// The policy to which an anchor belongs; quotient sorts before components.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ResetLongRunScope {
    /// The transient continuation.
    Quotient,
    /// A component, named by its independent least complete key.
    Component(ProbabilityProductKey),
}

/// A single constant-law operation delay interval, in scaled ticks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResetLongRunInterval {
    /// Lower endpoint.
    pub lower: u64,
    /// Whether the lower endpoint belongs to the interval.
    pub lower_closed: bool,
    /// Finite upper endpoint.
    pub upper: u64,
    /// Whether the upper endpoint belongs to the interval.
    pub upper_closed: bool,
}

/// The endpoint approached from a specific constant-law interval.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResetLongRunSide {
    /// Lower closure endpoint.
    Lower,
    /// Upper closure endpoint.
    Upper,
    /// A singleton, necessarily included.
    Point,
}

/// Shared wire-only control for the region key's monitor member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ResetLongRunControl {
    /// Actual position with all next-live clocks zero.
    Reset {
        /// Predicate read at the actual position.
        held: bool,
    },
    /// Endpoint or pending-draw state; the pending member distinguishes them.
    Endpoint {
        /// Predicate inherited from the source reset position.
        held: bool,
        /// Complete source reset key.
        source: ProbabilityProductKey,
        /// Actual operation identity including nonrandom arguments.
        identity: Box<Schedule>,
        /// Source-derived constant-law interval.
        interval: ResetLongRunInterval,
        /// Closure side within that interval.
        side: ResetLongRunSide,
    },
    /// Independently derived operation-free lock, whose payoff is zero.
    StopLock {
        /// Predicate inherited from the source reset position.
        held: bool,
        /// Complete source reset key.
        source: ProbabilityProductKey,
    },
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireInterval {
    lower: String,
    lower_closed: bool,
    upper: String,
    upper_closed: bool,
}

#[derive(Serialize, Deserialize)]
#[serde(untagged)]
enum WireControl<Identity = Box<RawValue>> {
    Reset((String, String, bool)),
    Endpoint((String, String, bool, String, Identity, WireInterval, String)),
    Stop((String, String, bool, String, String)),
}

impl ResetLongRunControl {
    /// Validate and write the reviewed monitor bytes, without deriving a premise.
    #[implements("FR-920-AC-7")]
    pub fn to_json(&self) -> Result<Value, ProbabilityDocumentError> {
        match self {
            Self::Reset { held } => serde_json::to_value(WireControl::<Box<RawValue>>::Reset((
                "delay-long-run".into(),
                "reset".into(),
                *held,
            )))
            .map_err(|_| ProbabilityDocumentError::Malformed),
            Self::Endpoint {
                held,
                source,
                identity,
                interval,
                side,
            } => {
                if interval.lower == 0
                    || interval.lower > interval.upper
                    || (interval.lower == interval.upper
                        && (!interval.lower_closed
                            || !interval.upper_closed
                            || *side != ResetLongRunSide::Point))
                    || (interval.lower < interval.upper && *side == ResetLongRunSide::Point)
                {
                    return Err(ProbabilityDocumentError::MalformedMember("timed"));
                }
                let action = action_raw(&ProductAction::Identity(identity.as_ref().clone()))?;
                serde_json::to_value(WireControl::Endpoint((
                    "delay-long-run".into(),
                    "endpoint".into(),
                    *held,
                    key_text(source),
                    action,
                    WireInterval {
                        lower: interval.lower.to_string(),
                        lower_closed: interval.lower_closed,
                        upper: interval.upper.to_string(),
                        upper_closed: interval.upper_closed,
                    },
                    match side {
                        ResetLongRunSide::Lower => "lower",
                        ResetLongRunSide::Upper => "upper",
                        ResetLongRunSide::Point => "point",
                    }
                    .into(),
                )))
                .map_err(|_| ProbabilityDocumentError::Malformed)
            }
            Self::StopLock { held, source } => {
                serde_json::to_value(WireControl::<Box<RawValue>>::Stop((
                    "delay-long-run".into(),
                    "stop".into(),
                    *held,
                    key_text(source),
                    "lock".into(),
                )))
                .map_err(|_| ProbabilityDocumentError::Malformed)
            }
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct TimedObjective {
    route: String,
    unit: Box<RawValue>,
    scale: String,
    form: String,
    semantics: String,
    reading: String,
    projection: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Objective {
    profile: String,
    optimization: String,
    fairness: Vec<Box<RawValue>>,
    predicate_states: Vec<String>,
    timed: TimedObjective,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireAnchor<Choice = Box<RawValue>> {
    scope: Vec<String>,
    state: String,
    choice: Choice,
    anchor: WireRational,
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
enum WireRealization<Choice = Box<RawValue>> {
    #[serde(rename = "fixed/v1")]
    Fixed,
    #[serde(rename = "reset-epsilon/v1")]
    Epsilon { anchors: Vec<WireAnchor<Choice>> },
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireDocument<Choice = Box<RawValue>> {
    identity: WireIdentity,
    objective: Objective,
    kind: String,
    values: Vec<WireValue>,
    ranking: Vec<WireRank>,
    policy: Vec<long_run::WirePolicy>,
    components: Vec<long_run::Component>,
    realization: WireRealization<Choice>,
}

fn key_text(key: &ProbabilityProductKey) -> String {
    URL_SAFE_NO_PAD.encode(key.as_bytes())
}

fn wire_ratio(
    value: &Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<WireRational, ProbabilityDocumentError> {
    Ok(WireRational {
        numerator: meter.integer_text(value.numerator())?.as_str().to_owned(),
        denominator: meter.integer_text(value.denominator())?.as_str().to_owned(),
    })
}

/// The action `bytes` name, or `MalformedMember(member)`; a kernel stop is the error.
fn parse_action(
    bytes: &[u8],
    member: &'static str,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProductAction, ProbabilityDocumentError> {
    match ProductAction::parse(bytes, meter.bounds(), meter.storage()) {
        Ok(Ok(action)) => Ok(action),
        Ok(Err(_)) => Err(ProbabilityDocumentError::MalformedMember(member)),
        Err(stop) => Err(meter.stop_error(stop)),
    }
}

/// A kernel stop of a route-only construction: a semantic refusal leaves the
/// staged family, every other stop is kept.
fn route_stop(
    stop: filament_exact::Stop,
    meter: &ProbabilityCheck<'_>,
) -> ProbabilityDocumentError {
    match stop {
        filament_exact::Stop::Semantic(_) => general_route(),
        other => meter.stop_error(other),
    }
}

fn expansion(error: fsl_eval::simulation::ExpansionFailure) -> ProbabilityDocumentError {
    ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::Expansion(error)))
}

fn action_raw(action: &ProductAction) -> Result<Box<RawValue>, ProbabilityDocumentError> {
    let bytes = action
        .to_bytes()
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
    RawValue::from_string(
        String::from_utf8(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?,
    )
    .map_err(|_| ProbabilityDocumentError::Malformed)
}

fn wire_rows(
    rows: &[ExactProbabilityValue],
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<WireValue>, ProbabilityDocumentError> {
    let mut result = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut result,
        rows.len(),
        meter,
    ))?;
    for row in rows {
        result.push(WireValue {
            state: key_text(&row.state),
            value: wire_ratio(&row.value, meter)?,
        });
    }
    Ok(result)
}

fn wire_policy(
    rows: &[LongRunPolicyRow],
) -> Result<Vec<long_run::WirePolicy>, ProbabilityDocumentError> {
    rows.iter()
        .map(|row| {
            let LongRunPolicyChoice::Deterministic(action) = &row.choice else {
                return Err(ProbabilityDocumentError::MalformedMember("policy"));
            };
            Ok(long_run::WirePolicy {
                state: key_text(&row.state),
                choice: action_raw(action)?,
            })
        })
        .collect()
}

fn read_policy(
    rows: Vec<long_run::WirePolicy>,
    cx: &mut Context<'_, '_>,
) -> Result<Vec<LongRunPolicyRow>, ProbabilityDocumentError> {
    cx.rows(rows.len())?;
    let mut result: Vec<LongRunPolicyRow> = Vec::with_capacity(rows.len());
    for row in rows {
        cx.work(1)?;
        let state = decode_key(&row.state, cx.limits, cx.meter)?;
        if result.last().is_some_and(|last| last.state >= state) {
            return Err(ProbabilityDocumentError::MalformedMember("policy"));
        }
        let choice = parse_action(row.choice.get().as_bytes(), "policy", cx.meter)?;
        action_size(&choice)?;
        result.push(LongRunPolicyRow {
            state,
            choice: LongRunPolicyChoice::Deterministic(choice),
        });
    }
    Ok(result)
}

fn read_rows(
    rows: Vec<WireValue>,
    probability: bool,
    member: &'static str,
    cx: &mut Context<'_, '_>,
) -> Result<Vec<ExactProbabilityValue>, ProbabilityDocumentError> {
    cx.rows(rows.len())?;
    let mut result: Vec<ExactProbabilityValue> = Vec::with_capacity(rows.len());
    for row in rows {
        cx.work(1)?;
        let state = decode_key(&row.state, cx.limits, cx.meter)?;
        if result.last().is_some_and(|last| last.state >= state) {
            return Err(ProbabilityDocumentError::MalformedMember(member));
        }
        let value = ratio_checked(
            row.value,
            cx.limits.scalar_bits,
            cx.meter,
            cx.cancel,
            probability,
        )?;
        result.push(ExactProbabilityValue { state, value });
    }
    Ok(result)
}

/// Write canonical conditional evidence using the shared component/action codecs.
#[implements("FR-920-AC-6", "FR-920-AC-7", "FR-920-AC-8")]
#[implements("FR-920-AC-10")]
pub fn write_reset_long_run_probability_certificate(
    document: &ResetLongRunDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check);
    // Admit transport storage before constructing owned wire leaves.
    let size = document_size(document, &mut cx)?;
    cx.reserve(size)?;
    let certificate = &document.certificate;
    let optimization = match certificate.optimization {
        LongRunOptimization::Minimum => "minimum",
        LongRunOptimization::Maximum => "maximum",
        LongRunOptimization::Workload
        | LongRunOptimization::WorkloadMinimum
        | LongRunOptimization::WorkloadMaximum => {
            return Err(ProbabilityDocumentError::Unsupported)
        }
    };
    if !certificate.fairness.is_empty() {
        return Err(ProbabilityDocumentError::MalformedMember("fairness"));
    }
    let node = cx
        .meter
        .kernel(fsl_foundation::node_wire::node_key_to_text(
            certificate.identity.node(),
            cx.meter.bounds(),
            cx.meter.storage(),
        ))?
        .as_str()
        .to_owned();
    let unit = serde_json::to_string(&(
        "declared",
        fsl_foundation::node_wire::WireNodeId(document.unit.clone()),
    ))
    .map_err(|_| ProbabilityDocumentError::Malformed)?;
    let mut components = Vec::with_capacity(certificate.components.len());
    for component in &certificate.components {
        if component.zero_weight.is_some() {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        cx.work(1)?;
        components.push(long_run::Component {
            zero_weight: None,
            value: wire_ratio(&component.value, cx.meter)?,
            gain: wire_ratio(&component.gain, cx.meter)?,
            bias: wire_rows(&component.bias, cx.meter)?,
            policy: Some(wire_policy(
                component
                    .policy
                    .as_deref()
                    .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?,
            )?),
        });
    }
    let realization = match &document.realization {
        ResetLongRunRealization::Fixed => WireRealization::Fixed,
        ResetLongRunRealization::Epsilon(rows) => {
            let mut anchors = Vec::with_capacity(rows.len());
            for row in rows {
                cx.work(1)?;
                anchors.push(WireAnchor {
                    scope: match &row.scope {
                        ResetLongRunScope::Quotient => vec!["quotient".into()],
                        ResetLongRunScope::Component(key) => {
                            vec!["component".into(), key_text(key)]
                        }
                    },
                    state: key_text(&row.state),
                    choice: action_raw(&row.choice)?,
                    anchor: wire_ratio(&row.anchor, cx.meter)?,
                });
            }
            WireRealization::Epsilon { anchors }
        }
    };
    let wire = WireDocument {
        identity: WireIdentity {
            node_id: RawValue::from_string(node)
                .map_err(|_| ProbabilityDocumentError::Malformed)?,
            model: certificate
                .identity
                .model()
                .map(|model| model.as_str().to_owned()),
            ordinal: certificate.identity.ordinal(),
        },
        objective: Objective {
            profile: TIMED_PROFILE.into(),
            optimization: optimization.into(),
            fairness: Vec::new(),
            predicate_states: certificate.predicate_states.iter().map(key_text).collect(),
            timed: TimedObjective {
                route: "region".into(),
                unit: RawValue::from_string(unit)
                    .map_err(|_| ProbabilityDocumentError::Malformed)?,
                scale: document.scale.to_string(),
                form: "delay-weighted-long-run".into(),
                semantics: "directional-limits/v1".into(),
                reading: if certificate.optimization == LongRunOptimization::Minimum {
                    "liminf"
                } else {
                    "limsup"
                }
                .into(),
                projection: document.projection.as_str().into(),
            },
        },
        kind: "long-run".into(),
        values: wire_rows(&certificate.values, cx.meter)?,
        ranking: document
            .ranking
            .iter()
            .map(|(state, rank)| WireRank {
                state: key_text(state),
                rank: *rank,
            })
            .collect(),
        policy: wire_policy(&document.policy)?,
        components,
        realization,
    };
    let bytes = canonical(&wire, limits.bytes)?;
    read_reset_long_run_probability_certificate(&bytes, limits, cancel)?;
    Ok(bytes)
}

/// Decode the closed family without trusting source premises or numerical rows.
#[implements("FR-920-AC-7", "FR-920-AC-8")]
#[implements("FR-920-AC-10")]
pub fn read_reset_long_run_probability_certificate(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ResetLongRunDocument, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    read(bytes, &mut Context::new(limits, cancel, &own_check))
}

#[implements("FR-920-AC-7", "FR-920-AC-8")]
fn read(
    bytes: &[u8],
    cx: &mut Context<'_, '_>,
) -> Result<ResetLongRunDocument, ProbabilityDocumentError> {
    read_with_metadata(bytes, cx, |_, _, _, _| Ok(()))
}

#[implements("FR-920-AC-7", "FR-920-AC-8", "FR-921-AC-24")]
#[implements("FR-920-AC-10")]
fn read_with_metadata(
    bytes: &[u8],
    cx: &mut Context<'_, '_>,
    compare: impl FnOnce(
        &ObligationIdentity,
        &filament_exact::NodeKey,
        u64,
        LongRunOptimization,
    ) -> Result<(), ProbabilityDocumentError>,
) -> Result<ResetLongRunDocument, ProbabilityDocumentError> {
    if profile_dispatch(bytes, cx.limits, cx.cancel)? != ProfileDispatch::ResetLongRun {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    cx.reserve(bytes.len().saturating_mul(20))?;
    cx.work(u64::try_from(bytes.len()).unwrap_or(u64::MAX))?;
    let wire: WireDocument<Value> =
        serde_json::from_slice(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    if canonical(&wire, cx.limits.bytes)? != bytes {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    let objective = wire.objective;
    let timed = objective.timed;
    if objective.profile != TIMED_PROFILE
        || wire.kind != "long-run"
        || timed.form != "delay-weighted-long-run"
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let projection = match timed.projection.as_str() {
        "reset-position/v1" => ResetLongRunProjection::Reset,
        "observed-reset-position/v1" => ResetLongRunProjection::ObservedReset,
        _ => return Err(ProbabilityDocumentError::MalformedMember("projection")),
    };
    let optimization = match objective.optimization.as_str() {
        "minimum" => LongRunOptimization::Minimum,
        "maximum" => LongRunOptimization::Maximum,
        _ => return Err(ProbabilityDocumentError::MalformedMember("optimization")),
    };
    if !objective.fairness.is_empty() {
        return Err(ProbabilityDocumentError::MalformedMember("fairness"));
    }
    let scale = timed
        .scale
        .parse::<u64>()
        .ok()
        .filter(|scale| *scale > 0 && *scale <= MAX_COUNT && scale.to_string() == timed.scale)
        .ok_or(ProbabilityDocumentError::MalformedMember("timed"))?;
    for (valid, member) in [
        (timed.route == "region", "route"),
        (timed.semantics == "directional-limits/v1", "semantics"),
        (
            timed.reading
                == if optimization == LongRunOptimization::Minimum {
                    "liminf"
                } else {
                    "limsup"
                },
            "reading",
        ),
    ] {
        if !valid {
            return Err(ProbabilityDocumentError::MalformedMember(member));
        }
    }
    let unit = read_timed_unit(timed.unit.get(), cx.meter)?;
    let identity = ObligationIdentity::new(
        cx.meter
            .kernel(fsl_foundation::node_wire::node_key_from_text(
                wire.identity.node_id.get(),
                cx.meter.bounds(),
                cx.meter.storage(),
            ))?,
        wire.identity.model.map(crate::ModelIdentity::new),
        wire.identity.ordinal,
    );
    compare(&identity, &unit, scale, optimization)?;
    cx.rows(objective.predicate_states.len())?;
    let predicate_states: Vec<ProbabilityProductKey> = objective
        .predicate_states
        .iter()
        .map(|key| decode_key(key, cx.limits, cx.meter))
        .collect::<Result<_, _>>()?;
    let predicate_states = ordered(predicate_states)?;
    let values = read_rows(wire.values, true, "values", cx)?;
    cx.rows(
        wire.components
            .iter()
            .map(|component| component.bias.len())
            .fold(0_usize, usize::saturating_add),
    )?;
    let mut components: Vec<LongRunProbabilityComponent> =
        Vec::with_capacity(wire.components.len());
    cx.rows(wire.components.len())?;
    for component in wire.components {
        cx.work(1)?;
        let value = ratio(component.value, cx.limits.scalar_bits, cx.meter, cx.cancel)?;
        let gain = ratio_checked(
            component.gain,
            cx.limits.scalar_bits,
            cx.meter,
            cx.cancel,
            false,
        )?;
        let bias = read_rows(component.bias, false, "components", cx)?;
        if bias.is_empty()
            || components
                .last()
                .is_some_and(|last| last.bias[0].state >= bias[0].state)
        {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        let policy = read_policy(
            component
                .policy
                .ok_or(ProbabilityDocumentError::MissingMember("policy"))?,
            cx,
        )?;
        if component.zero_weight.is_some() {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        components.push(LongRunProbabilityComponent {
            zero_weight: None,
            value,
            gain,
            bias,
            policy: Some(policy),
        });
    }
    cx.rows(wire.ranking.len())?;
    let mut ranking: Vec<(ProbabilityProductKey, u64)> = Vec::with_capacity(wire.ranking.len());
    for row in wire.ranking {
        cx.work(1)?;
        let state = decode_key(&row.state, cx.limits, cx.meter)?;
        if row.rank == 0
            || row.rank > MAX_COUNT
            || ranking.last().is_some_and(|last| last.0 >= state)
        {
            return Err(ProbabilityDocumentError::MalformedMember("ranking"));
        }
        ranking.push((state, row.rank));
    }
    let policy = read_policy(wire.policy, cx)?;
    let realization = match wire.realization {
        WireRealization::Fixed => ResetLongRunRealization::Fixed,
        WireRealization::Epsilon { anchors } => {
            if anchors.is_empty() {
                return Err(ProbabilityDocumentError::MalformedMember("anchors"));
            }
            cx.rows(anchors.len())?;
            let mut rows: Vec<ResetLongRunAnchor> = Vec::with_capacity(anchors.len());
            let mut previous = None;
            for anchor in anchors {
                cx.work(1)?;
                let scope = match anchor.scope.as_slice() {
                    [kind] if kind == "quotient" => ResetLongRunScope::Quotient,
                    [kind, key] if kind == "component" => {
                        ResetLongRunScope::Component(decode_key(key, cx.limits, cx.meter)?)
                    }
                    _ => return Err(ProbabilityDocumentError::MalformedMember("scope")),
                };
                let state = decode_key(&anchor.state, cx.limits, cx.meter)?;
                let choice = parse_action(
                    &canonical(&anchor.choice, cx.limits.bytes)?,
                    "anchor",
                    cx.meter,
                )?;
                if !matches!(choice, ProductAction::PostState(_)) {
                    return Err(ProbabilityDocumentError::MalformedMember("anchor"));
                }
                let order = (
                    scope.clone(),
                    state.clone(),
                    choice
                        .to_bytes()
                        .map_err(|_| ProbabilityDocumentError::MalformedMember("anchor"))?,
                );
                if previous.as_ref().is_some_and(|previous| previous >= &order) {
                    return Err(ProbabilityDocumentError::MalformedMember("anchors"));
                }
                previous = Some(order);
                let anchor = ratio_checked(
                    anchor.anchor,
                    cx.limits.scalar_bits,
                    cx.meter,
                    cx.cancel,
                    false,
                )?;
                rows.push(ResetLongRunAnchor {
                    scope,
                    state,
                    choice,
                    anchor,
                });
            }
            ResetLongRunRealization::Epsilon(rows)
        }
    };
    Ok(ResetLongRunDocument {
        certificate: LongRunProbabilityDocument {
            identity,
            optimization,
            fairness: Vec::new(),
            predicate_states,
            values,
            components,
        },
        unit,
        scale,
        projection,
        ranking,
        policy,
        realization,
    })
}

fn document_size(
    document: &ResetLongRunDocument,
    cx: &mut Context<'_, '_>,
) -> Result<usize, ProbabilityDocumentError> {
    let certificate = &document.certificate;
    let mut size = std::mem::size_of::<WireDocument>();
    cx.rows(certificate.values.len())?;
    cx.rows(certificate.predicate_states.len())?;
    cx.rows(document.ranking.len())?;
    cx.rows(document.policy.len())?;
    cx.rows(
        certificate
            .components
            .iter()
            .map(|component| component.bias.len())
            .fold(0_usize, usize::saturating_add),
    )?;
    for row in certificate.values.iter().chain(
        certificate
            .components
            .iter()
            .flat_map(|component| &component.bias),
    ) {
        cx.work(1)?;
        check_scalar(&row.value, cx.limits)?;
        size = size
            .saturating_add(row.state.as_bytes().len().saturating_mul(4))
            .saturating_add(std::mem::size_of::<WireValue>())
            .saturating_add(
                usize::try_from(
                    row.value
                        .numerator()
                        .magnitude_bits()
                        .saturating_add(row.value.denominator().magnitude_bits()),
                )
                .unwrap_or(usize::MAX),
            );
    }
    for row in document.policy.iter().chain(
        certificate
            .components
            .iter()
            .flat_map(|component| component.policy.iter().flatten()),
    ) {
        cx.work(1)?;
        let LongRunPolicyChoice::Deterministic(choice) = &row.choice else {
            return Err(ProbabilityDocumentError::MalformedMember("policy"));
        };
        size = size
            .saturating_add(row.state.as_bytes().len().saturating_mul(8))
            .saturating_add(action_size(choice)?)
            .saturating_add(std::mem::size_of::<long_run::WirePolicy>());
    }
    for (state, _) in &document.ranking {
        cx.work(1)?;
        size = size
            .saturating_add(state.as_bytes().len().saturating_mul(4))
            .saturating_add(std::mem::size_of::<WireRank>());
    }
    for key in &certificate.predicate_states {
        cx.work(1)?;
        size = size.saturating_add(key.as_bytes().len().saturating_mul(4));
    }
    for component in &certificate.components {
        cx.work(1)?;
        check_scalar(&component.value, cx.limits)?;
        check_scalar(&component.gain, cx.limits)?;
        size = size.saturating_add(
            usize::try_from(
                component
                    .value
                    .numerator()
                    .magnitude_bits()
                    .saturating_add(component.value.denominator().magnitude_bits())
                    .saturating_add(component.gain.numerator().magnitude_bits())
                    .saturating_add(component.gain.denominator().magnitude_bits()),
            )
            .unwrap_or(usize::MAX),
        );
    }
    if let ResetLongRunRealization::Epsilon(rows) = &document.realization {
        cx.rows(rows.len())?;
        for row in rows {
            cx.work(1)?;
            check_scalar(&row.anchor, cx.limits)?;
            size = size
                .saturating_add(row.state.as_bytes().len().saturating_mul(4))
                .saturating_add(action_size(&row.choice)?)
                .saturating_add(std::mem::size_of::<WireAnchor>());
            if let ResetLongRunScope::Component(key) = &row.scope {
                size = size.saturating_add(key.as_bytes().len().saturating_mul(4));
            }
            size = size.saturating_add(
                usize::try_from(
                    row.anchor
                        .numerator()
                        .magnitude_bits()
                        .saturating_add(row.anchor.denominator().magnitude_bits()),
                )
                .unwrap_or(usize::MAX),
            );
        }
    }
    Ok(size.saturating_mul(4))
}

fn action_size(action: &ProductAction) -> Result<usize, ProbabilityDocumentError> {
    match action {
        ProductAction::PostState(key) => Ok(key.as_bytes().len().saturating_add(32)),
        ProductAction::Identity(schedule) => Ok(schedule.as_bytes().len().saturating_add(32)),
        _ => Err(ProbabilityDocumentError::MalformedMember("policy")),
    }
}

struct Context<'a, 'c> {
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
    storage: u64,
    retained_fields: Vec<bool>,
}

impl<'a, 'c> Context<'a, 'c> {
    #[implements("FR-921-AC-29")]
    fn new(
        limits: ProbabilityDocumentLimits,
        cancel: &'a Cancel,
        meter: &'a ProbabilityCheck<'c>,
    ) -> Self {
        Self {
            limits,
            cancel,
            meter,
            storage: 0,
            retained_fields: Vec::new(),
        }
    }
    fn work(&mut self, count: u64) -> Result<(), ProbabilityDocumentError> {
        poll(self.cancel)?;
        self.meter
            .visit_edges(usize::try_from(count).unwrap_or(usize::MAX))
    }
    fn reserve(&mut self, bytes: usize) -> Result<(), ProbabilityDocumentError> {
        poll(self.cancel)?;
        let required = self
            .storage
            .saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
        if required > self.limits.storage_bytes {
            return Err(exceeded(
                ProbabilityDocumentLimit::StorageBytes,
                self.limits.storage_bytes,
                required,
            ));
        }
        self.storage = required;
        Ok(())
    }
    fn rows(&mut self, count: usize) -> Result<(), ProbabilityDocumentError> {
        if count > self.limits.states {
            return Err(exceeded(
                ProbabilityDocumentLimit::States,
                u64::try_from(self.limits.states).unwrap_or(u64::MAX),
                u64::try_from(count).unwrap_or(u64::MAX),
            ));
        }
        self.work(u64::try_from(count).unwrap_or(u64::MAX))
    }
    fn arithmetic(
        &mut self,
        operation: filament_exact::RationalArithmetic<'_>,
    ) -> Result<Rational, ProbabilityDocumentError> {
        let value = super::arithmetic(operation, self.meter, self.cancel)?;
        check_scalar(&value, self.limits)?;
        Ok(value)
    }
}

use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    ClockValuation, GuardedStep, TimedState, TimedStop, TimedSystem,
};

#[derive(Clone, Copy, Eq, PartialEq)]
enum Stage {
    Reset,
    Endpoint,
    Draw,
    Lock,
}

struct Action {
    choice: ProductAction,
    successors: Vec<(ProbabilityProductKey, Rational)>,
    elapsed: Rational,
}

struct Node {
    stage: Stage,
    held: bool,
    terminal: Option<bool>,
    actions: Vec<Action>,
    endpoint: Option<(ResetLongRunInterval, ResetLongRunSide)>,
}

struct Root {
    position: u32,
    binding: Option<ObjectReference>,
    key: ProbabilityProductKey,
    initial: Option<ModelSimState>,
}

struct Graph {
    nodes: BTreeMap<ProbabilityProductKey, Node>,
    roots: Vec<Root>,
    tau: Option<Rational>,
}

struct DrawLaw {
    pending: Vec<u8>,
    probability: Rational,
    posts: Vec<(ProbabilityProductKey, TimedState, bool)>,
}

struct Law {
    interval: ResetLongRunInterval,
    draws: Vec<DrawLaw>,
}

fn general_route() -> ProbabilityDocumentError {
    ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::RegionNotBuilt(
        fsl_eval::simulation::model::RegionCause::DelayWeightedFraction,
    )))
}

#[implements("FR-187-AC-7")]
pub(super) fn timed_stop(
    error: TimedStop,
    meter: &ProbabilityCheck<'_>,
) -> ProbabilityDocumentError {
    use fsl_eval::simulation::model::{guard_stop, GuardSite, GuardStop};

    match error {
        TimedStop::Expansion(error) => {
            ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::Expansion(error)))
        }
        TimedStop::MaxClocks { max_clocks } => {
            ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::Limit {
                limit: crate::ModelCheckLimit::MaxClocks,
                value: max_clocks,
            }))
        }
        TimedStop::Undefined(finding) => match guard_stop(std::slice::from_ref(finding.as_ref())) {
            Some(GuardStop::Undefined(GuardSite::Contract(contract))) => {
                ProbabilityDocumentError::UndefinedPredicate(contract.cause)
            }
            Some(GuardStop::Undefined(GuardSite::Protocol { cause, .. })) => {
                ProbabilityDocumentError::UndefinedPredicate(cause)
            }
            Some(GuardStop::Refused) | None => ProbabilityDocumentError::Build(Box::new(
                crate::ExactProbBuildIssue::BrokenInvariant,
            )),
        },
        TimedStop::Undecided(reading) => match reading.cause {
            Some(cause) => ProbabilityDocumentError::UndefinedPredicate(cause),
            None => ProbabilityDocumentError::Build(Box::new(
                crate::ExactProbBuildIssue::UndecidedSuccessor,
            )),
        },
        TimedStop::PredicateReadingRefused(_) => ProbabilityDocumentError::Build(Box::new(
            crate::ExactProbBuildIssue::UndecidedSuccessor,
        )),
        TimedStop::PredicateStopped(stop) => meter.stop_error(stop),
        TimedStop::PredicateAllocation { requested, .. } => timed_stop(
            TimedStop::Expansion(fsl_eval::simulation::ExpansionFailure::allocation(
                requested,
            )),
            meter,
        ),
        TimedStop::UnplacedElement { .. } => {
            ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::BrokenInvariant))
        }
    }
}

fn whole(value: u64, meter: &ProbabilityCheck<'_>) -> Result<Rational, ProbabilityDocumentError> {
    meter.from_integer(&Integer::from(value))
}

fn ticks(
    value: &Rational,
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<u64, ProbabilityDocumentError> {
    let scaled = meter.mul(value, &whole(scale, meter)?)?;
    if !scaled.is_integer() {
        return Err(general_route());
    }
    scaled.numerator().to_u64().ok_or_else(general_route)
}

fn physical(
    value: u64,
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    meter.ratio(&Integer::from(value), &Integer::from(scale))
}

#[implements("FR-921-AC-24")]
#[implements("FR-921-AC-24", "FR-921-AC-31")]
fn source_scale(
    model: &filament_checked::model::timed::CheckedTimedModel,
    cx: &mut Context<'_, '_>,
) -> Result<u64, ProbabilityDocumentError> {
    source_scale_with_budget(model, cx.limits, cx.cancel, cx.meter, &mut cx.storage)
}

pub(super) struct ScaleAdmission<'a, 'c> {
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) cancel: &'a Cancel,
    pub(super) meter: &'a ProbabilityCheck<'c>,
    pub(super) storage: &'a mut u64,
}

impl ScaleAdmission<'_, '_> {
    fn work(&mut self, count: u64) -> Result<(), ProbabilityDocumentError> {
        super::timed::charge_work(self.meter, self.cancel, count)
    }

    fn reserve(&mut self, bytes: usize) -> Result<(), ProbabilityDocumentError> {
        super::timed::reserve_storage(self.storage, bytes, self.limits)
    }
}

/// The checker's existing Fresh-aware static traversal, shared only among
/// checker projections. General adds its original claim and Given constants.
#[implements("FR-921-AC-31", "FR-921-AC-33", "FSpec-FR-725-AC-19")]
pub(super) fn source_scale_with_budget(
    model: &filament_checked::model::timed::CheckedTimedModel,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<u64, ProbabilityDocumentError> {
    let values = source_clock_constants_with_budget(model, limits, cancel, meter, storage)?;
    let mut cx = ScaleAdmission {
        limits,
        cancel,
        meter,
        storage,
    };
    let mut scale = Integer::one();
    for (_, value) in values {
        cx.work(1)?;
        // lcm(s, d) = s * (d / gcd(s, d)): the reduced `s / d` has denominator d / gcd(s, d).
        let reduced = cx.meter.ratio(&scale, value.denominator())?;
        scale = cx
            .meter
            .integer_arithmetic(filament_exact::IntegerArithmetic::Multiply(
                &scale,
                reduced.denominator(),
            ))?;
        if scale.magnitude_bits() > cx.limits.scalar_bits {
            return Err(exceeded(
                ProbabilityDocumentLimit::RationalBits,
                cx.limits.scalar_bits,
                scale.magnitude_bits(),
            ));
        }
    }
    scale
        .to_u64()
        .filter(|scale| *scale > 0 && *scale <= MAX_COUNT)
        .ok_or_else(general_route)
}

/// The original static provenance walk, retaining each normalized clock id
/// for canonical source-grid closure. It visits disabled and absent Fresh
/// constructors as well as direct guards, invariants and resets.
#[implements("FR-921-AC-31", "FR-921-AC-33", "FSpec-FR-725-AC-19")]
pub(super) fn source_clock_constants_with_budget<'m>(
    model: &'m filament_checked::model::timed::CheckedTimedModel,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<Vec<(filament_checked::model::timed::ClockId, &'m Rational)>, ProbabilityDocumentError>
{
    let mut cx = ScaleAdmission {
        limits,
        cancel,
        meter,
        storage,
    };
    let mut parts: Vec<&filament_checked::model::timed::CheckedClockGuardPart> = Vec::new();
    for guard in model.guards() {
        cx.reserve(guard.parts().len().saturating_mul(std::mem::size_of::<
            &filament_checked::model::timed::CheckedClockGuardPart,
        >()))?;
        parts.extend(guard.parts());
    }
    let mut next = 0;
    let mut values = Vec::new();
    while let Some(part) = parts.get(next).copied() {
        cx.work(1)?;
        next += 1;
        cx.reserve(part.clocks().len().saturating_mul(std::mem::size_of::<(
            filament_checked::model::timed::ClockId,
            &Rational,
        )>()))?;
        values.extend(
            part.clocks()
                .iter()
                .map(|clock| (clock.clock(), clock.bound())),
        );
        for family in part.families() {
            cx.reserve(family.parts().len().saturating_mul(std::mem::size_of::<
                &filament_checked::model::timed::CheckedClockGuardPart,
            >()))?;
            parts.extend(family.parts());
        }
    }
    for invariant in model.invariants() {
        cx.reserve(
            invariant
                .bounds()
                .len()
                .saturating_mul(std::mem::size_of::<(
                    filament_checked::model::timed::ClockId,
                    &Rational,
                )>()),
        )?;
        values.extend(
            invariant
                .bounds()
                .iter()
                .map(|clock| (clock.clock(), clock.bound())),
        );
    }
    let mut writes = Vec::new();
    for resets in model.resets() {
        cx.work(1)?;
        cx.reserve(resets.resets().len().saturating_mul(std::mem::size_of::<(
            filament_checked::model::timed::ClockId,
            &Rational,
        )>()))?;
        values.extend(
            resets
                .resets()
                .iter()
                .map(|reset| (reset.clock(), reset.value())),
        );
        cx.reserve(resets.writes().len().saturating_mul(std::mem::size_of::<
            &filament_checked::model::timed::CheckedClockWritten,
        >()))?;
        writes.extend(resets.writes().iter().map(|write| write.written()));
    }
    // Independently read all static provenance, including unreachable and
    // currently absent fresh slots. Do not use a selected runtime expansion.
    let mut next_write = 0;
    while let Some(written) = writes.get(next_write).copied() {
        use filament_checked::model::timed::CheckedClockWritten;
        cx.work(1)?;
        next_write += 1;
        match written {
            CheckedClockWritten::Fresh(constants) => {
                cx.reserve(constants.len().saturating_mul(std::mem::size_of::<(
                    filament_checked::model::timed::ClockId,
                    &Rational,
                )>()))?;
                values.extend(constants.iter().map(|(clock, value)| (*clock, value)));
            }
            CheckedClockWritten::Literal { occurrences, .. } => {
                cx.reserve(
                    occurrences
                        .len()
                        .saturating_mul(std::mem::size_of::<&CheckedClockWritten>()),
                )?;
                writes.extend(occurrences);
            }
            CheckedClockWritten::Map { source, body } => {
                cx.reserve(2_usize.saturating_mul(std::mem::size_of::<&CheckedClockWritten>()))?;
                writes.push(source.as_ref());
                writes.push(body.as_ref());
            }
            CheckedClockWritten::Filter(source)
            | CheckedClockWritten::Flatten(source)
            | CheckedClockWritten::Convert(source) => {
                cx.reserve(std::mem::size_of::<&CheckedClockWritten>())?;
                writes.push(source.as_ref());
            }
            CheckedClockWritten::Field { .. } | CheckedClockWritten::Element(_) => {}
        }
    }
    Ok(values)
}

impl Context<'_, '_> {
    fn model<T>(
        &mut self,
        operation: impl FnOnce(
            &mut fsl_eval::context::EvalContext<'_>,
        )
            -> Result<T, fsl_eval::simulation::model::ModelKeyExpansionError>,
    ) -> Result<T, ProbabilityDocumentError> {
        let result = operation(&mut self.meter.ctx_mut());
        let mut admission = ProbabilityKeyAdmission::new(
            self.meter,
            &mut self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        result.map_err(|error| admission.expansion_refusal(error))
    }
    fn discrete(
        &mut self,
        system: &ModelSystem<'_>,
        state: &ModelSimState,
    ) -> Result<Vec<u8>, ProbabilityDocumentError> {
        self.model(|budget| {
            system
                .state_key_bytes_with_budget(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    budget,
                )
                .map_err(Into::into)
        })
    }
    fn add_node(
        &mut self,
        nodes: &mut BTreeMap<ProbabilityProductKey, Node>,
        key: ProbabilityProductKey,
        node: Node,
    ) -> Result<(), ProbabilityDocumentError> {
        if nodes.contains_key(&key) {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        self.rows(nodes.len().saturating_add(1))?;
        self.reserve(
            key.as_bytes()
                .len()
                .saturating_mul(3)
                .saturating_add(std::mem::size_of::<Node>()),
        )?;
        nodes.insert(key, node);
        Ok(())
    }
    fn add_action(
        &mut self,
        node: &mut Node,
        action: Action,
        edges: &mut usize,
    ) -> Result<(), ProbabilityDocumentError> {
        *edges = edges.saturating_add(action.successors.len());
        if *edges > self.limits.edges {
            return Err(exceeded(
                ProbabilityDocumentLimit::Edges,
                u64::try_from(self.limits.edges).unwrap_or(u64::MAX),
                u64::try_from(*edges).unwrap_or(u64::MAX),
            ));
        }
        self.reserve(
            std::mem::size_of::<Action>().saturating_add(
                action
                    .successors
                    .iter()
                    .map(|(key, _)| {
                        key.as_bytes()
                            .len()
                            .saturating_add(std::mem::size_of::<Rational>())
                    })
                    .sum::<usize>(),
            ),
        )?;
        self.work(u64::try_from(action.successors.len()).unwrap_or(u64::MAX))?;
        node.actions.push(action);
        Ok(())
    }
}

#[implements("FR-921-AC-25")]
fn read_held(
    system: &ModelSystem<'_>,
    predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    state: &ModelSimState,
    binding: Option<&ObjectReference>,
    cx: &mut Context<'_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    cx.work(1)?;
    if predicate.clock_parts().is_some() {
        return Err(general_route());
    }
    let mut readings = system
        .state_predicates(state, &[(predicate, binding)], &mut cx.meter.ctx_mut())
        .map_err(expansion)?
        .into_iter();
    let (Some(reading), None) = (readings.next(), readings.next()) else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    match reading {
        fsl_eval::simulation::model::PredicateReading::True => Ok(true),
        fsl_eval::simulation::model::PredicateReading::False => Ok(false),
        fsl_eval::simulation::model::PredicateReading::Undefined { cause, .. } => {
            Err(ProbabilityDocumentError::UndefinedPredicate(cause))
        }
        fsl_eval::simulation::model::PredicateReading::Refused(outcome) => {
            Err(ProbabilityDocumentError::Build(Box::new(
                crate::ExactProbBuildIssue::PredicateShared(outcome),
            )))
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-920-AC-7", "FR-921-AC-25")]
#[implements("FR-196-AC-26", "FR-921-AC-30")]
fn key(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    binding: Option<&ObjectReference>,
    scale: u64,
    caps: &[u64],
    control: &ResetLongRunControl,
    endpoint: u64,
    pending: Option<Value>,
    cx: &mut Context<'_, '_>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    cx.work(1)?;
    cx.reserve(
        timed
            .places()
            .len()
            .saturating_mul(std::mem::size_of::<crate::RegionClock>().saturating_add(512)),
    )?;
    let discrete = serde_json::from_slice(&cx.discrete(system, state.discrete())?)
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    let binding = binding
        .map(|binding| {
            fsl_eval::simulation::model::reference_canonical_text(binding)
                .map_err(|_| ProbabilityDocumentError::Malformed)
                .and_then(|text| {
                    serde_json::from_str(&text).map_err(|_| ProbabilityDocumentError::Malformed)
                })
        })
        .transpose()?;
    let mut identities = BTreeSet::new();
    let mut clocks = Vec::new();
    let mut corners = Vec::new();
    for (index, place) in timed.places().iter().enumerate() {
        cx.work(1)?;
        if !cx
            .retained_fields
            .get(place.clock().index())
            .copied()
            .ok_or_else(general_route)?
        {
            continue;
        }
        let field = timed
            .model()
            .clock(place.clock())
            .ok_or_else(general_route)?;
        let owner = field.owner();
        let owner = owner.original();
        let declaring = fsl_semantics::model::key::model_node_key(
            owner.package(),
            "model",
            "object_type",
            owner.node(),
            cx.meter.bounds(),
            cx.meter.storage(),
        )
        .map_err(|stop| route_stop(stop, cx.meter))?;
        let receiver = fsl_eval::simulation::model::reference_canonical_text(place.object())
            .map_err(|_| general_route())?;
        let receiver: Value =
            serde_json::from_str(&receiver).map_err(|_| ProbabilityDocumentError::Malformed)?;
        let identity = serde_json::to_value((
            fsl_foundation::node_wire::node_key_to_json(
                &declaring,
                cx.meter.bounds(),
                cx.meter.storage(),
            )
            .map_err(|stop| route_stop(stop, cx.meter))?,
            field.name(),
            receiver,
        ))
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
        // Multiple collection slots cannot be silently collapsed to one identity.
        if !identities.insert(canonical_json(&identity).map_err(ProbabilityDocumentError::Graph)?) {
            return Err(general_route());
        }
        let cap = *caps.get(index).ok_or_else(general_route)?;
        let live = timed
            .live(place, state.discrete(), &cx.meter.ctx())
            .map_err(expansion)?;
        let end = if live { endpoint } else { 0 };
        let approach = match control {
            ResetLongRunControl::Endpoint { interval, side, .. } => match side {
                ResetLongRunSide::Lower if !interval.lower_closed => 1_i8,
                ResetLongRunSide::Upper if !interval.upper_closed => -1_i8,
                _ => 0_i8,
            },
            _ => 0_i8,
        };
        let clock_place = if !live {
            crate::ClockPlace::Integer(0)
        } else if end >= cap || end == cap.saturating_sub(1) && approach > 0 {
            crate::ClockPlace::Saturated
        } else if approach > 0 {
            crate::ClockPlace::Open {
                integer: end,
                class: 1,
            }
        } else if approach < 0 {
            crate::ClockPlace::Open {
                integer: end.checked_sub(1).ok_or_else(general_route)?,
                class: 1,
            }
        } else {
            crate::ClockPlace::Integer(end)
        };
        clocks.push(crate::RegionClock {
            identity,
            cap,
            place: clock_place,
        });
        corners.push(end.min(cap.saturating_sub(1)));
    }
    let result = crate::RegionKey {
        binding,
        discrete,
        unit: serde_json::to_value((
            "declared",
            fsl_foundation::node_wire::node_key_to_json(
                timed.source().unit_node(),
                cx.meter.bounds(),
                cx.meter.storage(),
            )
            .map_err(|stop| route_stop(stop, cx.meter))?,
        ))
        .map_err(|_| ProbabilityDocumentError::Malformed)?,
        scale,
        clocks,
        claim_clocks: Vec::new(),
        tail: crate::DigitalTail::Running,
        monitor: Some(control.to_json()?.into()),
        accumulator: None,
        pending,
        corner: Some(crate::Corner {
            coordinates: corners,
            ticks_per_unit: 1,
        }),
    }
    .encode()
    .map_err(ProbabilityDocumentError::Graph)?;
    cx.reserve(result.as_bytes().len().saturating_mul(4))?;
    Ok(result)
}

/// Original constraint intake shared by the checker's clock projections.
/// General adds its claim atoms before deriving its full LCD and clock facts.
#[implements("FR-921-AC-29", "FR-921-AC-30", "FR-921-AC-33", "FSpec-FR-725-AC-19")]
pub(super) fn source_constraints_with_budget<'m>(
    timed: &'m TimedSystem<'_, '_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<Vec<&'m filament_checked::model::timed::CheckedClockConstraint>, ProbabilityDocumentError>
{
    let mut cx = ScaleAdmission {
        limits,
        cancel,
        meter,
        storage,
    };
    crate::timed::clock_constraints_with_budget(timed, &mut |work, storage| {
        cx.work(u64::try_from(work).unwrap_or(u64::MAX))?;
        cx.reserve(storage)
    })
}

/// Caps use native place order; observed membership uses original ClockId order.
/// These are two projections of one independently reconstructed provenance fact.
pub(super) struct SourceClockFacts {
    pub(super) caps: Vec<u64>,
    pub(super) observed: Vec<bool>,
}

/// Encode a compared bound b as b+1 and an unread field as zero. Backward
/// maximum closure then proves both the comparison cap and exact observed
/// membership, including bound zero and original clock-selector domains.
#[implements("FR-921-AC-29", "FR-921-AC-30", "FR-921-AC-33", "FR-922-AC-8")]
#[implements("FSpec-FR-725-AC-10", "FSpec-FR-725-AC-12", "FSpec-FR-725-AC-19")]
pub(super) fn source_clock_facts_with_budget(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    compared: &[&filament_checked::model::timed::CheckedClockConstraint],
    cx: &mut ScaleAdmission<'_, '_>,
) -> Result<SourceClockFacts, ProbabilityDocumentError> {
    let count = timed.model().clocks().len();
    cx.reserve(count.saturating_mul(std::mem::size_of::<u64>()))?;
    let mut seeds = vec![0_u64; count];
    for constraint in compared {
        cx.work(1)?;
        let value = super::arithmetic(
            filament_exact::RationalArithmetic::Multiply(
                constraint.bound(),
                &whole(scale, cx.meter)?,
            ),
            cx.meter,
            cx.cancel,
        )?;
        check_scalar(&value, cx.limits)?;
        if !value.is_integer() {
            return Err(general_route());
        }
        let seed = value
            .numerator()
            .to_u64()
            .and_then(|value| value.checked_add(1))
            .ok_or_else(general_route)?;
        let entry = seeds
            .get_mut(constraint.clock().index())
            .ok_or_else(general_route)?;
        *entry = (*entry).max(seed);
    }
    for (owner, name, _) in system.operations() {
        cx.work(1)?;
        let declared = system.input().operations.declared_by(owner.clone());
        let operation = declared
            .iter()
            .find(|operation| operation.name() == name)
            .ok_or_else(general_route)?;
        for (position, _) in operation.clock_parameters() {
            cx.work(1)?;
            if let Some(selection) = timed.model().clock_parameters().iter().find(|selection| {
                selection.position() == *position
                    && selection.operation().declaring() == &owner
                    && selection.operation().declaration().name() == name
            }) {
                for clock in selection.range() {
                    cx.work(1)?;
                    let seed = seeds.get_mut(clock.index()).ok_or_else(general_route)?;
                    *seed = (*seed).max(1);
                }
            } else {
                for seed in &mut seeds {
                    cx.work(1)?;
                    *seed = (*seed).max(1);
                }
            }
        }
    }
    crate::timed::follow_carries_with_budget(timed, &mut seeds, &mut |work, storage| {
        cx.work(u64::try_from(work).unwrap_or(u64::MAX))?;
        cx.reserve(storage)
    })?;
    cx.reserve(count)?;
    let observed = seeds.iter().map(|seed| *seed > 0).collect();
    cx.reserve(
        timed
            .places()
            .len()
            .saturating_mul(std::mem::size_of::<u64>()),
    )?;
    let mut caps = Vec::with_capacity(timed.places().len());
    for place in timed.places() {
        cx.work(1)?;
        caps.push((*seeds.get(place.clock().index()).ok_or_else(general_route)?).max(1));
    }
    Ok(SourceClockFacts { caps, observed })
}

fn same_law(left: &[DrawLaw], right: &[DrawLaw]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|(left, right)| {
            left.pending == right.pending
                && left.probability == right.probability
                && left.posts.len() == right.posts.len()
                && left
                    .posts
                    .iter()
                    .zip(&right.posts)
                    .all(|(left, right)| left.0 == right.0)
        })
}

/// A concrete step retains the original drawn data and the selector tail
/// chosen before that draw, in the existing transition argument order.
#[implements("FR-196-AC-25", "FR-921-AC-25")]
pub(super) fn matches_selected_draw(
    full: &ModelTransition,
    drawn_data: &ModelTransition,
    scheduled: &ModelTransition,
    nonrandom_data: usize,
) -> bool {
    full.operation() == drawn_data.operation()
        && full.receiver() == drawn_data.receiver()
        && scheduled.operation() == drawn_data.operation()
        && scheduled.receiver() == drawn_data.receiver()
        && full
            .arguments()
            .strip_prefix(drawn_data.arguments())
            .zip(scheduled.arguments().get(nonrandom_data..))
            .is_some_and(|(actual, selected)| actual == selected)
}

#[implements("FR-196-AC-25", "FR-921-AC-25")]
fn selected_drawn_transition(
    drawn_data: &ModelTransition,
    scheduled: &ModelTransition,
    nonrandom_data: usize,
    cx: &mut Context<'_, '_>,
) -> Result<ModelTransition, ProbabilityDocumentError> {
    let tail = scheduled
        .arguments()
        .get(nonrandom_data..)
        .ok_or_else(|| ProbabilityDocumentError::MalformedMember("policy"))?;
    cx.work(1)?;
    cx.reserve(
        drawn_data
            .retained_bytes()
            .saturating_add(scheduled.retained_bytes()),
    )?;
    ModelTransition::new(
        drawn_data.operation().to_owned(),
        drawn_data.receiver().map(str::to_owned),
        drawn_data.arguments().iter().chain(tail).cloned().collect(),
        filament_canonical::Limits::new(
            filament_semantic_value::identity_limits::IdentityLimits::default().input_bytes,
        ),
    )
    .map_err(|_| {
        ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::BrokenInvariant))
    })
}

#[implements("FR-196-AC-25", "FR-921-AC-25")]
fn scheduled_identities(
    system: &ModelSystem<'_>,
    action: &fsl_eval::simulation::model::Action,
    steps: &[GuardedStep],
    cx: &mut Context<'_, '_>,
) -> Result<Vec<ModelTransition>, ProbabilityDocumentError> {
    scheduled_identities_with_budget(
        system,
        action,
        steps,
        cx.limits,
        cx.cancel,
        cx.meter,
        &mut cx.storage,
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-196-AC-25", "FR-921-AC-25", "FR-921-AC-33")]
pub(super) fn scheduled_identities_with_budget(
    system: &ModelSystem<'_>,
    action: &fsl_eval::simulation::model::Action,
    steps: &[GuardedStep],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<Vec<ModelTransition>, ProbabilityDocumentError> {
    let mut cx = ScaleAdmission {
        limits,
        cancel,
        meter,
        storage,
    };
    let mut identities = BTreeSet::new();
    for step in steps {
        cx.work(1)?;
        if !action
            .draws
            .iter()
            .filter(|draw| positive(&draw.probability))
            .any(|draw| {
                step.transition().operation() == draw.transition.operation()
                    && step.transition().receiver() == draw.transition.receiver()
                    && step
                        .transition()
                        .arguments()
                        .starts_with(draw.transition.arguments())
            })
        {
            continue;
        }
        cx.reserve(step.transition().retained_bytes())?;
        let scheduled = system
            .scheduled_transition(step.transition())
            .ok_or_else(general_route)?;
        identities.insert(scheduled);
    }
    Ok(identities.into_iter().collect())
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-196-AC-25", "FR-921-AC-25")]
#[implements("FR-921-AC-30")]
fn law_at(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    root: &TimedState,
    action: &fsl_eval::simulation::model::Action,
    scheduled: &ModelTransition,
    binding: Option<&ObjectReference>,
    predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    sample: &Rational,
    scale: u64,
    caps: &[u64],
    cx: &mut Context<'_, '_>,
) -> Result<Vec<DrawLaw>, ProbabilityDocumentError> {
    cx.work(1)?;
    let meter = cx.meter;
    let Some(delayed) = timed
        .delay(root, sample, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop(stop, meter))?
    else {
        return Ok(Vec::new());
    };
    let steps = timed
        .steps(&delayed, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop(stop, meter))?;
    cx.reserve(
        steps
            .len()
            .saturating_mul(std::mem::size_of::<GuardedStep>().saturating_add(256)),
    )?;
    let mut result = Vec::new();
    let mut missing = None;
    for draw in &action.draws {
        cx.work(1)?;
        if !positive(&draw.probability) {
            continue;
        }
        check_scalar(&draw.probability, cx.limits)?;
        let pending = cx.model(|budget| {
            system
                .pending_transition_key_bytes_with_budget(
                    scheduled,
                    &draw.random,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    budget,
                )
                .map_err(Into::into)
        })?;
        let mut posts = BTreeMap::new();
        for (transition, post) in &draw.successors {
            let expected = cx.discrete(system, post)?;
            for (step, reached) in &steps {
                cx.work(1)?;
                if !matches_selected_draw(
                    step.transition(),
                    transition,
                    scheduled,
                    action.identity.arguments.len(),
                ) || cx.discrete(system, reached.discrete())? != expected
                {
                    continue;
                }
                for (place, value) in timed.places().iter().zip(reached.clocks().values()) {
                    cx.work(1)?;
                    if cx
                        .retained_fields
                        .get(place.clock().index())
                        .copied()
                        .ok_or_else(general_route)?
                        && timed
                            .live(place, reached.discrete(), &meter.ctx())
                            .map_err(expansion)?
                        && !value.is_zero()
                    {
                        return Err(general_route());
                    }
                }
                let held = read_held(system, predicate, reached.discrete(), binding, cx)?;
                let clocks = meter.kernel(ClockValuation::from_fn(
                    timed.places().len(),
                    meter.bounds(),
                    meter.storage(),
                    |_| crate::certificate::exact_ops::whole(&Integer::zero(), meter),
                ))?;
                let reached = TimedState::new(reached.discrete().clone(), clocks);
                let post_key = key(
                    system,
                    timed,
                    &reached,
                    binding,
                    scale,
                    caps,
                    &ResetLongRunControl::Reset { held },
                    0,
                    None,
                    cx,
                )?;
                posts.entry(post_key).or_insert((reached, held));
            }
        }
        if posts.is_empty() && missing.is_none() {
            missing = Some(draw);
        }
        result.push(DrawLaw {
            pending,
            probability: meter.copy(&draw.probability)?,
            posts: posts
                .into_iter()
                .map(|(key, (state, held))| (key, state, held))
                .collect(),
        });
    }
    if result.iter().all(|draw| draw.posts.is_empty()) {
        return Ok(Vec::new());
    }
    if let Some(draw) = missing {
        return Err(ProbabilityDocumentError::Build(Box::new(
            crate::ExactProbBuildIssue::NotMarkov(Box::new(
                fsl_eval::simulation::model::NotMarkov {
                    state: fsl_eval::simulation::StateKey::from_canonical_bytes(
                        cx.discrete(system, root.discrete())?,
                    ),
                    transition: copy_scheduled(&action.identity, cx.meter)?,
                    drawn_transition: selected_drawn_transition(
                        &draw.transition,
                        scheduled,
                        action.identity.arguments.len(),
                        cx,
                    )?,
                    random: copy_draw(&draw.random, cx.meter)?,
                    post_states: 0,
                    post_state_examples: Vec::new(),
                },
            )),
        )));
    }
    let mut total = cx.meter.integer(0)?;
    for draw in &result {
        total = cx.arithmetic(filament_exact::RationalArithmetic::Add(
            &total,
            &draw.probability,
        ))?;
    }
    if total != cx.meter.integer(1)? {
        return Err(general_route());
    }
    Ok(result)
}

/// The `over` references the claim's source graph is rooted at, one `None`
/// for a claim with no `over`.
fn claim_bindings(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    cx: &mut Context<'_, '_>,
) -> Result<Vec<Option<filament_exact::ObjectReference>>, ProbabilityDocumentError> {
    Ok(match &claim.over() {
        None => vec![None],
        Some(over) => {
            let filament_exact::ValueType::Reference(object) = over.1 else {
                return Err(ExactProbabilityGraphError::UnsupportedBinding.into());
            };
            let instances = system
                .claim_instances(over.1, cx.meter.bounds(), cx.meter.storage())
                .map_err(|error| match error {
                    fsl_eval::simulation::model::NoClaimInstances::NotSimulated(error) => {
                        instance_graph_error(error)
                    }
                    fsl_eval::simulation::model::NoClaimInstances::NoInitialState => {
                        ExactProbabilityGraphError::NoInitialState
                    }
                    fsl_eval::simulation::model::NoClaimInstances::NoInstance => {
                        ExactProbabilityGraphError::NoInstance
                    }
                })?;
            let mut bindings = Vec::new();
            for instance in instances.as_slice() {
                cx.work(1)?;
                bindings.push(Some(
                    system
                        .written_reference(
                            object.clone(),
                            instance,
                            cx.meter.bounds(),
                            cx.meter.storage(),
                        )
                        .map_err(|stop| cx.meter.stop_record_error(stop))?
                        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?,
                ));
            }
            bindings
        }
    })
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-196-AC-25", "FR-921-AC-25", "FR-921-AC-29")]
#[implements("FR-480-AC-22")]
#[implements("FR-921-AC-30")]
fn source_graph(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    scale: u64,
    projection: ResetLongRunProjection,
    cx: &mut Context<'_, '_>,
) -> Result<Graph, ProbabilityDocumentError> {
    let compared =
        source_constraints_with_budget(timed, cx.limits, cx.cancel, cx.meter, &mut cx.storage)?;
    let facts = source_clock_facts_with_budget(
        system,
        timed,
        scale,
        &compared,
        &mut ScaleAdmission {
            limits: cx.limits,
            cancel: cx.cancel,
            meter: cx.meter,
            storage: &mut cx.storage,
        },
    )?;
    let caps = facts.caps;
    cx.retained_fields = match projection {
        ResetLongRunProjection::Reset => {
            cx.reserve(timed.model().clocks().len())?;
            vec![true; timed.model().clocks().len()]
        }
        ResetLongRunProjection::ObservedReset => {
            // A cap raiser's conservative aggregate/presence dependencies
            // do not establish exact canonical membership. Retain the
            // required general route until those bindings are proved.
            if timed.model().clocks().iter().any(|clock| {
                clock.presence_bit()
                    || !matches!(
                        clock.path(),
                        [filament_checked::model::timed::ClockPlaceStep::Field(_)]
                    )
            }) {
                return Err(general_route());
            }
            facts.observed
        }
    };
    let bindings = claim_bindings(system, claim, cx)?;
    let mut graph = Graph {
        nodes: BTreeMap::new(),
        roots: Vec::new(),
        tau: None,
    };
    let mut queue = VecDeque::new();
    let mut scheduled = BTreeSet::new();
    let meter = cx.meter;
    let initial = timed.initial(&meter.ctx()).map_err(expansion)?;
    for (position, state) in initial.into_iter().enumerate() {
        for binding in &bindings {
            cx.work(1)?;
            for (place, value) in timed.places().iter().zip(state.clocks().values()) {
                if timed
                    .live(place, state.discrete(), &meter.ctx())
                    .map_err(expansion)?
                    && !value.is_zero()
                {
                    return Err(general_route());
                }
            }
            let held = read_held(system, predicate, state.discrete(), binding.as_ref(), cx)?;
            let root = key(
                system,
                timed,
                &state,
                binding.as_ref(),
                scale,
                &caps,
                &ResetLongRunControl::Reset { held },
                0,
                None,
                cx,
            )?;
            graph.roots.push(Root {
                position: u32::try_from(position)
                    .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
                binding: binding.clone(),
                key: root.clone(),
                initial: Some(state.discrete().clone()),
            });
            if scheduled.insert(root.clone()) {
                queue.push_back((root, state.clone(), binding.clone(), held));
            }
        }
    }
    if graph.roots.is_empty() {
        return Err(ExactProbabilityGraphError::NoInitialState.into());
    }
    let mut edges = 0;
    while let Some((root_key, root, binding, held)) = queue.pop_front() {
        cx.work(1)?;
        let expanded = timed
            .guarded_expansion(root.discrete(), &mut meter.ctx_mut())
            .map_err(|stop| timed_stop(stop, meter))?;
        if let Some(finding) = expanded.undefined {
            let stop = timed.undefined_stop(finding, &meter.ctx());
            return Err(timed_stop(stop, meter));
        }
        if let Some(finding) = expanded.refused {
            return Err(refused_finding(&finding, cx.cancel));
        }
        let flow = timed
            .admissible_delays(&root, &mut meter.ctx_mut())
            .map_err(|stop| timed_stop(stop, meter))?;
        let mut points = BTreeSet::from([0_u64]);
        if let Some((upper, _)) = flow.upper() {
            points.insert(ticks(upper, scale, meter)?);
        }
        for step in &expanded.steps {
            cx.work(1)?;
            let intervals = timed
                .enabled_delays(&root, step, &mut meter.ctx_mut())
                .map_err(|stop| timed_stop(stop, meter))?;
            for interval in intervals {
                let (lower, _) = interval.lower();
                if !negative(lower) {
                    points.insert(ticks(lower, scale, meter)?);
                }
                if let Some((upper, _)) = interval.upper() {
                    if !negative(upper) {
                        points.insert(ticks(upper, scale, meter)?);
                    }
                }
            }
        }
        cx.reserve(points.len().saturating_mul(96))?;
        let points = points.into_iter().collect::<Vec<_>>();
        let actions = cx
            .model(|budget| {
                timed.actions_with_budget(
                    root.discrete(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    budget,
                )
            })?
            .map_err(|_| {
                ProbabilityDocumentError::Build(Box::new(
                    crate::ExactProbBuildIssue::UndecidedSuccessor,
                ))
            })?;
        let mut node = Node {
            stage: Stage::Reset,
            held,
            terminal: None,
            actions: Vec::new(),
            endpoint: None,
        };
        for action in &actions {
            cx.work(1)?;
            if system.input().probabilistic.delays().iter().any(|delay| {
                claim
                    .subject()
                    .owns_operation(delay.operation().model(), delay.operation().key())
                    && system.operation_text(
                        delay.operation().declaring().clone(),
                        delay.operation().name(),
                    ) == Some(action.identity.operation.as_str())
            }) {
                return Err(general_route());
            }
            for selected_identity in scheduled_identities(system, action, &expanded.steps, cx)? {
                cx.reserve(selected_identity.retained_bytes())?;
                let transition_bytes = system
                    .transition_key(&selected_identity)
                    .map_err(ProbabilityDocumentError::KeyEncoding)?;
                let identity = Schedule::read_transition(
                    &transition_bytes,
                    filament_canonical::Limits::new(cx.limits.bytes),
                )
                .map_err(|_| general_route())?;
                let mut laws: Vec<Law> = Vec::new();
                for (index, point) in points.iter().enumerate() {
                    for interval in std::iter::once(ResetLongRunInterval {
                        lower: *point,
                        lower_closed: true,
                        upper: *point,
                        upper_closed: true,
                    })
                    .chain(points.get(index + 1).map(|next| {
                        ResetLongRunInterval {
                            lower: *point,
                            lower_closed: false,
                            upper: *next,
                            upper_closed: false,
                        }
                    })) {
                        cx.work(1)?;
                        let sample = if interval.lower == interval.upper {
                            physical(interval.lower, scale, meter)?
                        } else {
                            let sum = meter.integer_arithmetic(
                                filament_exact::IntegerArithmetic::Add(
                                    &Integer::from(interval.lower),
                                    &Integer::from(interval.upper),
                                ),
                            )?;
                            let twice = meter.integer_arithmetic(
                                filament_exact::IntegerArithmetic::Multiply(
                                    &Integer::from(scale),
                                    &Integer::from(2_u64),
                                ),
                            )?;
                            meter.ratio(&sum, &twice)?
                        };
                        let draws = law_at(
                            system,
                            timed,
                            &root,
                            action,
                            &selected_identity,
                            binding.as_ref(),
                            predicate,
                            &sample,
                            scale,
                            &caps,
                            cx,
                        )?;
                        if draws.is_empty() {
                            continue;
                        }
                        if interval.lower == 0 {
                            return Err(general_route());
                        }
                        if let Some(previous) = laws.last_mut() {
                            if previous.interval.upper == interval.lower
                                && (previous.interval.upper_closed || interval.lower_closed)
                                && same_law(&previous.draws, &draws)
                            {
                                previous.interval.upper = interval.upper;
                                previous.interval.upper_closed = interval.upper_closed;
                                continue;
                            }
                        }
                        laws.push(Law { interval, draws });
                    }
                }
                if let Some(last) = points.last() {
                    let sample =
                        physical(last.checked_add(1).ok_or_else(general_route)?, scale, meter)?;
                    if !law_at(
                        system,
                        timed,
                        &root,
                        action,
                        &selected_identity,
                        binding.as_ref(),
                        predicate,
                        &sample,
                        scale,
                        &caps,
                        cx,
                    )?
                    .is_empty()
                    {
                        return Err(general_route());
                    }
                }
                for law in laws {
                    let delay = physical(law.interval.lower, scale, meter)?;
                    graph.tau = Some(match graph.tau.take() {
                        Some(tau) => meter.min(&tau, &delay)?,
                        None => delay,
                    });
                    for side in if law.interval.lower == law.interval.upper {
                        vec![ResetLongRunSide::Point]
                    } else {
                        vec![ResetLongRunSide::Lower, ResetLongRunSide::Upper]
                    } {
                        cx.work(1)?;
                        let endpoint = match side {
                            ResetLongRunSide::Lower | ResetLongRunSide::Point => law.interval.lower,
                            ResetLongRunSide::Upper => law.interval.upper,
                        };
                        let control = ResetLongRunControl::Endpoint {
                            held,
                            source: root_key.clone(),
                            identity: Box::new(identity.clone()),
                            interval: law.interval.clone(),
                            side,
                        };
                        let boundary = key(
                            system,
                            timed,
                            &root,
                            binding.as_ref(),
                            scale,
                            &caps,
                            &control,
                            endpoint,
                            None,
                            cx,
                        )?;
                        let mut boundary_node = Node {
                            stage: Stage::Endpoint,
                            held,
                            terminal: None,
                            actions: Vec::new(),
                            endpoint: Some((law.interval.clone(), side)),
                        };
                        let mut draws = Vec::new();
                        for draw in &law.draws {
                            cx.work(1)?;
                            let pending = serde_json::from_slice(&draw.pending)
                                .map_err(|_| ProbabilityDocumentError::Malformed)?;
                            let drawn = key(
                                system,
                                timed,
                                &root,
                                binding.as_ref(),
                                scale,
                                &caps,
                                &control,
                                endpoint,
                                Some(pending),
                                cx,
                            )?;
                            let mut drawn_node = Node {
                                stage: Stage::Draw,
                                held,
                                terminal: None,
                                actions: Vec::new(),
                                endpoint: None,
                            };
                            for (post_key, post, post_held) in &draw.posts {
                                cx.add_action(
                                    &mut drawn_node,
                                    Action {
                                        choice: ProductAction::PostState(post_key.clone()),
                                        successors: vec![(post_key.clone(), meter.integer(1)?)],
                                        elapsed: meter.integer(0)?,
                                    },
                                    &mut edges,
                                )?;
                                if scheduled.insert(post_key.clone()) {
                                    queue.push_back((
                                        post_key.clone(),
                                        post.clone(),
                                        binding.clone(),
                                        *post_held,
                                    ));
                                }
                            }
                            cx.add_node(&mut graph.nodes, drawn.clone(), drawn_node)?;
                            draws.push((drawn, meter.copy(&draw.probability)?));
                        }
                        cx.add_action(
                            &mut boundary_node,
                            Action {
                                choice: ProductAction::Identity(identity.clone()),
                                successors: draws,
                                elapsed: meter.integer(0)?,
                            },
                            &mut edges,
                        )?;
                        cx.add_node(&mut graph.nodes, boundary.clone(), boundary_node)?;
                        let endpoint_action = Action {
                            choice: ProductAction::PostState(boundary.clone()),
                            successors: vec![(boundary, meter.integer(1)?)],
                            elapsed: physical(endpoint, scale, meter)?,
                        };
                        cx.add_action(&mut node, endpoint_action, &mut edges)?;
                    }
                }
            }
        }
        if flow.upper().is_none() {
            if !node.actions.is_empty() {
                return Err(general_route());
            }
            node.terminal = Some(held);
        } else if let Some((end, true)) = flow.upper() {
            // Only a closed flow endpoint is an actual state that can lock.
            // An open invariant limit contributes no L row.
            let delayed = timed
                .delay(&root, end, &mut meter.ctx_mut())
                .map_err(|stop| timed_stop(stop, meter))?
                .ok_or_else(general_route)?;
            if timed
                .time_lock(&delayed, cx.limits.states, &mut meter.ctx_mut())
                .map_err(|stop| timed_stop(stop, meter))?
                .is_some()
            {
                if node.actions.is_empty() {
                    node.terminal = Some(false);
                } else {
                    let end = ticks(end, scale, meter)?;
                    let lock = key(
                        system,
                        timed,
                        &delayed,
                        binding.as_ref(),
                        scale,
                        &caps,
                        &ResetLongRunControl::StopLock {
                            held,
                            source: root_key.clone(),
                        },
                        end,
                        None,
                        cx,
                    )?;
                    cx.add_node(
                        &mut graph.nodes,
                        lock.clone(),
                        Node {
                            stage: Stage::Lock,
                            held,
                            terminal: Some(false),
                            actions: Vec::new(),
                            endpoint: None,
                        },
                    )?;
                    cx.add_action(
                        &mut node,
                        Action {
                            choice: ProductAction::PostState(lock.clone()),
                            successors: vec![(lock, meter.integer(1)?)],
                            elapsed: physical(end, scale, meter)?,
                        },
                        &mut edges,
                    )?;
                }
            } else if node.actions.is_empty() {
                return Err(general_route());
            }
        } else if node.actions.is_empty() {
            // Convergent waiting alone supplies no staged divergent policy
            // and must not be assigned the payoff of a reached lock.
            return Err(general_route());
        }
        insert_ordered_node(&mut graph, root_key, node, cx)?;
    }
    Ok(graph)
}

/// FR-921 "Independent check of a fairness set on an expected elapsed claim":
/// whether the premises of FR-198's fairness profile hold, read from this
/// checker's own reset-root reconstruction (every live clock retained, every
/// `over` binding). A reconstruction outside this staged family is a failed
/// premise; every other error keeps its own cause.
#[implements("FR-921-AC-37", "FR-921-AC-29", "FR-198-AC-12")]
pub(super) fn fairness_premises_hold(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<bool, ProbabilityDocumentError> {
    let ProbForm::MeanTime { until, .. } = &claim.form() else {
        return Ok(false);
    };
    if claim.activation().is_each()
        || !matches!(claim.scheduler(), ProbScheduler::Every)
        || until.clock_parts().is_some()
    {
        return Ok(false);
    }
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut cx = Context::new(limits, cancel, meter);
        let input = system.input();
        let Some(model) =
            input.timed_model_in(&claim.subject().alias, &claim.subject().package.identity)
        else {
            return Ok(false);
        };
        let Some(source) = input
            .time_sources
            .iter()
            .find(|source| model.is_timed_by(source))
        else {
            return Ok(false);
        };
        if !matches!(
            *source.source(),
            filament_checked::model::temporal::TimeSourceKind::Dense
        ) {
            return Ok(false);
        }
        let outside = |error: ProbabilityDocumentError| match error {
            ProbabilityDocumentError::Build(issue)
                if matches!(
                    *issue,
                    crate::ExactProbBuildIssue::RegionNotBuilt(
                        fsl_eval::simulation::model::RegionCause::DelayWeightedFraction
                    )
                ) =>
            {
                Ok(false)
            }
            other => Err(other),
        };
        let scale = match source_scale(model, &mut cx) {
            Ok(scale) => scale,
            Err(error) => return outside(error),
        };
        let worker = system
            .probability_worker(&mut cx.meter.ctx_mut())
            .map_err(|failure| worker_failure(failure, cx.cancel, cx.meter))?;
        let timed = match TimedSystem::for_subject(&worker, claim.subject(), &cx.meter.ctx()) {
            Ok(timed) => timed,
            Err(refusal) => {
                // A stop is the check's stop record; any other refusal
                // leaves the subject outside this route.
                super::refutation::timed_refusal(refusal, cx.meter)?;
                return Ok(false);
            }
        };
        let graph = match source_graph(
            &worker,
            &timed,
            claim,
            until,
            scale,
            ResetLongRunProjection::Reset,
            &mut cx,
        ) {
            Ok(graph) => graph,
            Err(error) => return outside(error),
        };
        // Exactly one original initial state: a root is named by its position.
        if graph.roots.iter().any(|root| root.position != 0) {
            return Ok(false);
        }
        let mut index = BTreeMap::new();
        for (key, node) in &graph.nodes {
            cx.work(1)?;
            if node.stage == Stage::Reset {
                let next = index.len();
                index.insert(key, next);
            }
        }
        cx.reserve(
            index
                .len()
                .saturating_mul(std::mem::size_of::<super::fair_elapsed::Root>()),
        )?;
        let mut roots = Vec::with_capacity(index.len());
        for node in graph.nodes.values() {
            cx.work(1)?;
            if node.stage != Stage::Reset {
                continue;
            }
            let mut locked = false;
            let mut actions = Vec::with_capacity(node.actions.len());
            for action in &node.actions {
                cx.work(1)?;
                let [(next, _)] = action.successors.as_slice() else {
                    return Ok(false);
                };
                let Some(endpoint) = graph.nodes.get(next) else {
                    return Ok(false);
                };
                match endpoint.stage {
                    Stage::Lock => locked = true,
                    Stage::Endpoint => {
                        let [law] = endpoint.actions.as_slice() else {
                            return Ok(false);
                        };
                        cx.reserve(law.successors.len().saturating_mul(std::mem::size_of::<(
                            usize,
                            Rational,
                        )>(
                        )))?;
                        let mut draws = Vec::with_capacity(law.successors.len());
                        for (draw_key, probability) in &law.successors {
                            cx.work(1)?;
                            let Some(draw) = graph.nodes.get(draw_key) else {
                                return Ok(false);
                            };
                            let [post] = draw.actions.as_slice() else {
                                // two posts for one draw: a nondeterministic effect
                                return Ok(false);
                            };
                            let [(post_key, _)] = post.successors.as_slice() else {
                                return Ok(false);
                            };
                            let Some(post_root) = index.get(&post_key) else {
                                return Ok(false);
                            };
                            draws.push((*post_root, cx.meter.copy(probability)?));
                        }
                        actions.push(draws);
                    }
                    _ => return Ok(false),
                }
            }
            roots.push(super::fair_elapsed::Root {
                target: node.held,
                terminal: node.terminal,
                locked,
                actions,
            });
        }
        let meter = cx.meter;
        super::fair_elapsed::premises_hold(&roots, meter, |count, bytes| {
            cx.reserve(bytes)?;
            cx.work(u64::try_from(count).unwrap_or(u64::MAX))
        })
    })
}
fn failed(state: &ProbabilityProductKey) -> Option<ProbabilityCertificateRejection> {
    Some(ProbabilityCertificateRejection {
        rule: ProbabilityCertificateRule::InequalityFails,
        at: ProbabilityCertificateLocus::ProductState(state.clone()),
    })
}

fn side_holds(
    minimum: bool,
    own: &Rational,
    alternative: &Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    if minimum {
        meter.le(own, alternative)
    } else {
        meter.ge(own, alternative)
    }
}

fn expected(
    action: &Action,
    values: &BTreeMap<ProbabilityProductKey, &Rational>,
    cx: &mut Context<'_, '_>,
) -> Result<Rational, ProbabilityDocumentError> {
    let mut sum = cx.meter.integer(0)?;
    for (next, probability) in &action.successors {
        cx.work(1)?;
        let next = values
            .get(next)
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("values"))?;
        let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
            probability,
            next,
        ))?;
        sum = cx.arithmetic(filament_exact::RationalArithmetic::Add(&sum, &term))?;
    }
    Ok(sum)
}

fn selected<'a>(
    node: &'a Node,
    row: &LongRunPolicyRow,
) -> Result<&'a Action, ProbabilityDocumentError> {
    let LongRunPolicyChoice::Deterministic(choice) = &row.choice else {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    };
    node.actions
        .iter()
        .find(|action| &action.choice == choice)
        .ok_or_else(|| ProbabilityDocumentError::MalformedMember("policy"))
}

/// Repeated SCC refinement removes actions escaping their current candidate.
#[implements("FR-921-AC-25")]
fn components(
    graph: &Graph,
    keys: &[&ProbabilityProductKey],
    cx: &mut Context<'_, '_>,
) -> Result<Vec<Vec<usize>>, ProbabilityDocumentError> {
    let indices = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (*key, index))
        .collect::<BTreeMap<_, _>>();
    cx.reserve(keys.len().saturating_mul(64))?;
    let mut active = keys
        .iter()
        .map(|key| graph.nodes[*key].terminal.is_none())
        .collect::<Vec<_>>();
    let mut actions = Vec::new();
    for key in keys {
        cx.work(1)?;
        let mut rows = Vec::new();
        for action in &graph.nodes[*key].actions {
            rows.push(
                action
                    .successors
                    .iter()
                    .map(|(next, _)| {
                        indices
                            .get(next)
                            .copied()
                            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("values"))
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            );
        }
        actions.push(rows);
    }
    let mut enabled = actions
        .iter()
        .map(|rows| vec![true; rows.len()])
        .collect::<Vec<_>>();
    loop {
        let mut changed = false;
        loop {
            let mut removed = false;
            for (state, rows) in actions.iter().enumerate() {
                cx.work(1)?;
                if !active[state] {
                    continue;
                }
                for (index, successors) in rows.iter().enumerate() {
                    if enabled[state][index] && successors.iter().any(|next| !active[*next]) {
                        enabled[state][index] = false;
                        removed = true;
                    }
                }
                if !enabled[state].iter().any(|present| *present) {
                    active[state] = false;
                    removed = true;
                }
            }
            changed |= removed;
            if !removed {
                break;
            }
        }
        let mut forward = vec![Vec::new(); keys.len()];
        let mut reverse = vec![Vec::new(); keys.len()];
        for (state, rows) in actions.iter().enumerate() {
            if !active[state] {
                continue;
            }
            for (index, successors) in rows.iter().enumerate() {
                if !enabled[state][index] {
                    continue;
                }
                for next in successors {
                    cx.work(1)?;
                    forward[state].push(*next);
                    reverse[*next].push(state);
                }
            }
        }
        let (component_of, groups, _) =
            super::super::bottom_components(&forward, &reverse, &mut |_| cx.work(1))?;
        for (state, rows) in actions.iter().enumerate() {
            if !active[state] {
                continue;
            }
            for (index, successors) in rows.iter().enumerate() {
                cx.work(1)?;
                if enabled[state][index]
                    && successors
                        .iter()
                        .any(|next| component_of[*next] != component_of[state])
                {
                    enabled[state][index] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            let mut result = groups
                .into_iter()
                .filter(|group| group.iter().all(|state| active[*state]))
                .collect::<Vec<_>>();
            for group in &mut result {
                group.sort_unstable();
            }
            result.sort_by_key(|group| group[0]);
            return Ok(result);
        }
    }
}

/// Exact Gaussian elimination for a stationary distribution's normalized system.
fn linear(
    mut rows: Vec<Vec<Rational>>,
    cx: &mut Context<'_, '_>,
) -> Result<Vec<Rational>, ProbabilityDocumentError> {
    let size = rows.len();
    for pivot in 0..size {
        cx.work(1)?;
        let swap = (pivot..size)
            .find(|row| !rows[*row][pivot].is_zero())
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("components"))?;
        rows.swap(pivot, swap);
        let divisor = cx.meter.copy(&rows[pivot][pivot])?;
        for value in &mut rows[pivot][pivot..=size] {
            *value = cx.arithmetic(filament_exact::RationalArithmetic::Divide(value, &divisor))?;
        }
        let (before_pivot, pivot_and_after) = rows.split_at_mut(pivot);
        let (pivot_row, after_pivot) = pivot_and_after
            .split_first_mut()
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("components"))?;
        let before = before_pivot.iter_mut().enumerate();
        let after = after_pivot
            .iter_mut()
            .enumerate()
            .map(|(offset, row)| (pivot + offset + 1, row));
        for (_, row) in before.chain(after) {
            if row[pivot].is_zero() {
                continue;
            }
            let multiplier = cx.meter.copy(&row[pivot])?;
            for (value, pivot_value) in row[pivot..=size].iter_mut().zip(&pivot_row[pivot..=size]) {
                cx.work(1)?;
                let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                    &multiplier,
                    pivot_value,
                ))?;
                *value =
                    cx.arithmetic(filament_exact::RationalArithmetic::Subtract(value, &term))?;
            }
        }
    }
    rows.into_iter()
        .map(|mut row| {
            row.pop()
                .ok_or(ProbabilityDocumentError::MalformedMember("components"))
        })
        .collect()
}

#[implements("FR-921-AC-26", "FR-924-AC-7")]
fn selected_ratios(
    graph: &Graph,
    members: &[&ProbabilityProductKey],
    policy: &[LongRunPolicyRow],
    rho: &Rational,
    cx: &mut Context<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    let positions = members
        .iter()
        .enumerate()
        .map(|(index, key)| (*key, index))
        .collect::<BTreeMap<_, _>>();
    let mut actions = Vec::new();
    let mut edges = vec![Vec::new(); members.len()];
    let mut reverse = vec![Vec::new(); members.len()];
    for (state, row) in policy.iter().enumerate() {
        cx.work(1)?;
        let action = selected(&graph.nodes[&row.state], row)?;
        for (next, probability) in &action.successors {
            if !positive(probability) {
                return Err(ProbabilityDocumentError::MalformedMember("components"));
            }
            let next = *positions
                .get(next)
                .ok_or_else(|| ProbabilityDocumentError::MalformedMember("policy"))?;
            edges[state].push(next);
            reverse[next].push(state);
        }
        actions.push(action);
    }
    let (_, groups, bottom) =
        super::super::bottom_components(&edges, &reverse, &mut |_| cx.work(1))?;
    for (group, is_bottom) in groups.iter().zip(bottom) {
        if !is_bottom {
            continue;
        }
        let size = group.len();
        cx.reserve(
            size.saturating_mul(size.saturating_add(1))
                .saturating_mul(std::mem::size_of::<Rational>()),
        )?;
        let local = group
            .iter()
            .enumerate()
            .map(|(local, state)| (*state, local))
            .collect::<BTreeMap<_, _>>();
        let mut matrix = Vec::new();
        for _ in 0..size {
            let mut row = Vec::new();
            for _ in 0..=size {
                row.push(cx.meter.integer(0)?);
            }
            matrix.push(row);
        }
        let one = cx.meter.integer(1)?;
        for (column, state) in group.iter().enumerate() {
            cx.work(1)?;
            for (target, probability) in &actions[*state].successors {
                let target = positions
                    .get(target)
                    .ok_or_else(|| ProbabilityDocumentError::MalformedMember("components"))?;
                let row = *local
                    .get(target)
                    .ok_or_else(|| ProbabilityDocumentError::MalformedMember("components"))?;
                matrix[row][column] = cx.arithmetic(filament_exact::RationalArithmetic::Add(
                    &matrix[row][column],
                    probability,
                ))?;
            }
            matrix[column][column] = cx.arithmetic(
                filament_exact::RationalArithmetic::Subtract(&matrix[column][column], &one),
            )?;
        }
        let last = matrix
            .last_mut()
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("components"))?;
        for value in last.iter_mut() {
            *value = cx.meter.copy(&one)?;
        }
        let stationary = linear(matrix, cx)?;
        let mut elapsed = cx.meter.integer(0)?;
        let mut numerator = cx.meter.integer(0)?;
        for (local, state) in group.iter().enumerate() {
            cx.work(1)?;
            if !positive(&stationary[local]) {
                return Err(ProbabilityDocumentError::MalformedMember("components"));
            }
            let time = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                &stationary[local],
                &actions[*state].elapsed,
            ))?;
            elapsed = cx.arithmetic(filament_exact::RationalArithmetic::Add(&elapsed, &time))?;
            if graph.nodes[members[*state]].held {
                numerator =
                    cx.arithmetic(filament_exact::RationalArithmetic::Add(&numerator, &time))?;
            }
        }
        if !positive(&elapsed) {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        let ratio = cx.arithmetic(filament_exact::RationalArithmetic::Divide(
            &numerator, &elapsed,
        ))?;
        if &ratio != rho {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
    }
    Ok(())
}

#[implements("FR-920-AC-8", "FR-921-AC-28")]
fn realization(
    document: &ResetLongRunDocument,
    graph: &Graph,
    cx: &mut Context<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    let mut required = BTreeMap::new();
    let policies = std::iter::once((ResetLongRunScope::Quotient, document.policy.as_slice()))
        .chain(document.certificate.components.iter().map(|component| {
            (
                ResetLongRunScope::Component(component.bias[0].state.clone()),
                component.policy.as_deref().unwrap_or(&[]),
            )
        }));
    for (scope, rows) in policies {
        for row in rows {
            cx.work(1)?;
            let node = graph
                .nodes
                .get(&row.state)
                .ok_or_else(|| ProbabilityDocumentError::MalformedMember("policy"))?;
            let action = selected(node, row)?;
            if node.stage != Stage::Reset {
                continue;
            }
            let ProductAction::PostState(next) = &action.choice else {
                return Err(ProbabilityDocumentError::MalformedMember("policy"));
            };
            let next = graph
                .nodes
                .get(next)
                .ok_or_else(|| ProbabilityDocumentError::MalformedMember("policy"))?;
            let Some((interval, side)) = &next.endpoint else {
                continue;
            };
            let open = match side {
                ResetLongRunSide::Lower => !interval.lower_closed,
                ResetLongRunSide::Upper => !interval.upper_closed,
                ResetLongRunSide::Point => false,
            };
            if open {
                let bytes = action
                    .choice
                    .to_bytes()
                    .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
                required.insert((scope.clone(), row.state.clone(), bytes), interval);
            }
        }
    }
    let anchors = match &document.realization {
        ResetLongRunRealization::Fixed if required.is_empty() => return Ok(()),
        ResetLongRunRealization::Fixed => {
            return Err(ProbabilityDocumentError::MalformedMember("realization"))
        }
        ResetLongRunRealization::Epsilon(rows) => rows,
    };
    if anchors.len() != required.len() || anchors.is_empty() {
        return Err(ProbabilityDocumentError::MalformedMember("anchors"));
    }
    for row in anchors {
        cx.work(1)?;
        let order = (
            row.scope.clone(),
            row.state.clone(),
            row.choice
                .to_bytes()
                .map_err(|_| ProbabilityDocumentError::MalformedMember("anchor"))?,
        );
        let interval = required
            .remove(&order)
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("anchor"))?;
        if cx
            .meter
            .le(&row.anchor, &whole(interval.lower, cx.meter)?)?
            || cx
                .meter
                .ge(&row.anchor, &whole(interval.upper, cx.meter)?)?
        {
            return Err(ProbabilityDocumentError::MalformedMember("anchor"));
        }
    }
    if !required.is_empty() {
        return Err(ProbabilityDocumentError::MalformedMember("anchors"));
    }
    Ok(())
}

#[implements(
    "FR-920-AC-6",
    "FR-921-AC-25",
    "FR-921-AC-26",
    "FR-921-AC-27",
    "FR-924-AC-7"
)]
fn validate_graph(
    document: &ResetLongRunDocument,
    graph: &Graph,
    cx: &mut Context<'_, '_>,
) -> Result<Option<ProbabilityCertificateRejection>, ProbabilityDocumentError> {
    let certificate = &document.certificate;
    let minimum = certificate.optimization == LongRunOptimization::Minimum;
    if !graph
        .nodes
        .keys()
        .eq(certificate.values.iter().map(|row| &row.state))
    {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    if !graph
        .nodes
        .iter()
        .filter(|(_, node)| node.held)
        .map(|(key, _)| key)
        .eq(&certificate.predicate_states)
    {
        return Err(ProbabilityDocumentError::MalformedMember(
            "predicate_states",
        ));
    }
    let keys = graph.nodes.keys().collect::<Vec<_>>();
    let mecs = components(graph, &keys, cx)?;
    if mecs.len() != certificate.components.len() {
        return Err(ProbabilityDocumentError::MalformedMember("components"));
    }
    // Compare every membership before using any candidate component value.
    for (members, component) in mecs.iter().zip(&certificate.components) {
        if !members
            .iter()
            .map(|index| keys[*index])
            .eq(component.bias.iter().map(|row| &row.state))
        {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        let policy = component
            .policy
            .as_deref()
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("policy"))?;
        if !members
            .iter()
            .map(|index| keys[*index])
            .eq(policy.iter().map(|row| &row.state))
        {
            return Err(ProbabilityDocumentError::MalformedMember("policy"));
        }
    }
    let values = certificate
        .values
        .iter()
        .map(|row| (row.state.clone(), &row.value))
        .collect::<BTreeMap<_, _>>();
    let mut committed = BTreeSet::new();
    for (members, component) in mecs.iter().zip(&certificate.components) {
        cx.work(1)?;
        if component.gain != component.value || !component.bias[0].value.is_zero() {
            return Ok(failed(&component.bias[0].state));
        }
        let membership = members
            .iter()
            .map(|index| keys[*index])
            .collect::<BTreeSet<_>>();
        let bias = component
            .bias
            .iter()
            .map(|row| (row.state.clone(), &row.value))
            .collect::<BTreeMap<_, _>>();
        let policy = component
            .policy
            .as_deref()
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("policy"))?;
        let value = values
            .get(keys[members[0]])
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("values"))?;
        if !side_holds(minimum, value, &component.value, cx.meter)? {
            return Ok(failed(keys[members[0]]));
        }
        let tau = graph
            .tau
            .as_ref()
            .filter(|tau| positive(tau))
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("components"))?;
        let three = cx.meter.integer(3)?;
        let delta = cx.arithmetic(filament_exact::RationalArithmetic::Divide(tau, &three))?;
        let still = cx.meter.integer(0)?;
        let endpoint_q = cx
            .meter
            .neg(&cx.meter.mul(&delta, &cx.meter.integer(2)?)?)?;
        let draw_q = cx.meter.neg(&delta)?;
        let q = |stage: Stage| match stage {
            Stage::Reset | Stage::Lock => &still,
            Stage::Endpoint => &endpoint_q,
            Stage::Draw => &draw_q,
        };
        for (index, row) in members.iter().zip(policy) {
            cx.work(1)?;
            let state = keys[*index];
            if values[state] != *value {
                return Ok(failed(state));
            }
            if **value == component.value {
                committed.insert(state.clone());
            }
            let node = &graph.nodes[state];
            let own = bias[state];
            let selected_action = selected(node, row)?;
            if !selected_action
                .successors
                .iter()
                .all(|(next, _)| membership.contains(next))
            {
                return Err(ProbabilityDocumentError::MalformedMember("policy"));
            }
            let held = cx.meter.integer(i64::from(node.held))?;
            let centered = cx.arithmetic(filament_exact::RationalArithmetic::Subtract(
                &held,
                &component.value,
            ))?;
            for action in &node.actions {
                if !action
                    .successors
                    .iter()
                    .all(|(next, _)| membership.contains(next))
                {
                    continue;
                }
                cx.work(1)?;
                let reward = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                    &centered,
                    &action.elapsed,
                ))?;
                let next = expected(action, &bias, cx)?;
                let sum = cx.arithmetic(filament_exact::RationalArithmetic::Add(&reward, &next))?;
                if !side_holds(minimum, own, &sum, cx.meter)?
                    || action.choice == selected_action.choice && *own != sum
                {
                    return Ok(failed(state));
                }
                let mut progress = cx.meter.copy(&action.elapsed)?;
                for (next, probability) in &action.successors {
                    let next_node = &graph.nodes[next];
                    if !matches!(
                        (node.stage, next_node.stage),
                        (Stage::Reset, Stage::Endpoint)
                            | (Stage::Endpoint, Stage::Draw)
                            | (Stage::Draw, Stage::Reset)
                    ) {
                        return Err(ProbabilityDocumentError::MalformedMember("components"));
                    }
                    let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                        probability,
                        q(next_node.stage),
                    ))?;
                    progress =
                        cx.arithmetic(filament_exact::RationalArithmetic::Add(&progress, &term))?;
                }
                progress = cx.arithmetic(filament_exact::RationalArithmetic::Subtract(
                    &progress,
                    q(node.stage),
                ))?;
                if cx.meter.lt(&progress, &delta)? {
                    return Ok(failed(state));
                }
            }
        }
        let members = members.iter().map(|index| keys[*index]).collect::<Vec<_>>();
        selected_ratios(graph, &members, policy, &component.value, cx)?;
    }
    let transient = graph
        .nodes
        .iter()
        .filter(|(key, node)| node.terminal.is_none() && !committed.contains(*key))
        .map(|(key, _)| key)
        .collect::<Vec<_>>();
    if !transient
        .iter()
        .copied()
        .eq(document.policy.iter().map(|row| &row.state))
    {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    if !transient
        .iter()
        .copied()
        .eq(document.ranking.iter().map(|row| &row.0))
    {
        return Err(ProbabilityDocumentError::MalformedMember("ranking"));
    }
    let top = document
        .policy
        .iter()
        .map(|row| (&row.state, row))
        .collect::<BTreeMap<_, _>>();
    let ranks = document
        .ranking
        .iter()
        .map(|(key, rank)| (key, *rank))
        .collect::<BTreeMap<_, _>>();
    for (key, node) in &graph.nodes {
        cx.work(1)?;
        let value = values[key];
        if let Some(terminal) = node.terminal {
            if *value != cx.meter.integer(i64::from(terminal))? {
                return Ok(failed(key));
            }
            continue;
        }
        for action in &node.actions {
            let sum = expected(action, &values, cx)?;
            if !side_holds(minimum, value, &sum, cx.meter)? {
                return Ok(failed(key));
            }
        }
        if committed.contains(key) {
            continue;
        }
        let row = top
            .get(key)
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("policy"))?;
        let action = selected(node, row)?;
        if *value != expected(action, &values, cx)? {
            return Ok(failed(key));
        }
        let rank = *ranks
            .get(key)
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("ranking"))?;
        if rank == 0
            || !action.successors.iter().any(|(next, probability)| {
                positive(probability)
                    && (graph.nodes[next].terminal.is_some()
                        || committed.contains(next)
                        || ranks.get(next).is_some_and(|next_rank| *next_rank < rank))
            })
        {
            return Ok(Some(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::RankBroken,
                at: ProbabilityCertificateLocus::ProductState(key.clone()),
            }));
        }
    }
    realization(document, graph, cx)?;
    Ok(None)
}

enum SubjectCheck {
    Checked(Box<ResetLongRunDocument>, Box<Graph>, Bound),
    Rejected(ProbabilityCertificateRejection),
}

#[implements("FR-187-AC-8", "FR-921-AC-29")]
pub(super) fn refused_finding(
    finding: &fsl_eval::simulation::model::ModelFinding,
    cancel: &Cancel,
) -> ProbabilityDocumentError {
    cancel.poll();
    if let Some(cause) = cancel.tripped() {
        return ProbabilityDocumentError::Cancelled(cause);
    }
    ProbabilityDocumentError::Build(Box::new(match finding.retained_refused_evaluation() {
        Some(evaluation) => crate::ExactProbBuildIssue::PredicateShared(evaluation),
        None => crate::ExactProbBuildIssue::BrokenInvariant,
    }))
}

#[implements("FR-921-AC-29")]
pub(super) fn worker_failure(
    failure: fsl_eval::simulation::model::ProbabilityAdmissionFailure,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> ProbabilityDocumentError {
    let failure = match failure {
        fsl_eval::simulation::model::ProbabilityAdmissionFailure::NativeConstruction(stop) => {
            return expansion(stop);
        }
        other => other,
    };
    cancel.poll();
    if let Some(cause) = cancel.tripped() {
        return ProbabilityDocumentError::Cancelled(cause);
    }
    match failure {
        fsl_eval::simulation::model::ProbabilityAdmissionFailure::NativeConstruction(stop) => {
            ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop)))
        }
        fsl_eval::simulation::model::ProbabilityAdmissionFailure::Admission(failure) => {
            ProbabilityDocumentError::Subject(Box::new(failure))
        }
        fsl_eval::simulation::model::ProbabilityAdmissionFailure::Evaluation(stop) => {
            meter.stop_record_error(stop)
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-920-AC-9", "FR-921-AC-24", "FR-921-AC-29")]
#[implements("FR-480-AC-22")]
#[implements("FR-921-AC-30")]
fn checked_subject(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    cx: &mut Context<'_, '_>,
) -> Result<SubjectCheck, ProbabilityDocumentError> {
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, item, cx.cancel)?;
    if claim.activation().is_each() {
        return Err(general_route());
    }
    let ProbForm::LongRunFraction {
        bound,
        predicate,
        weight: Some(filament_checked::model::probabilistic::Weighting::Delay),
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    };
    if !matches!(claim.scheduler(), ProbScheduler::Every)
        || !claim.fairness().is_empty()
        || predicate.clock_parts().is_some()
    {
        return Err(general_route());
    }
    let input = system.input();
    let model = input
        .timed_model_in(&claim.subject().alias, &claim.subject().package.identity)
        .ok_or_else(general_route)?;
    let source = input
        .time_sources
        .iter()
        .find(|source| model.is_timed_by(source))
        .ok_or_else(general_route)?;
    if !matches!(
        *source.source(),
        filament_checked::model::temporal::TimeSourceKind::Dense
    ) {
        return Err(general_route());
    }
    let scale = source_scale(model, cx)?;
    let optimization = match bound {
        Bound::AtLeast(_) => LongRunOptimization::Minimum,
        Bound::AtMost(_) => LongRunOptimization::Maximum,
    };
    let document = read_with_metadata(
        bytes,
        cx,
        |identity, unit, offered_scale, offered_optimization| {
            if identity != item {
                return Err(ProbabilityDocumentError::IdentityMismatch);
            }
            if offered_optimization != optimization {
                return Err(ProbabilityDocumentError::OptimizationMismatch);
            }
            if unit != source.unit_node() || offered_scale != scale {
                return Err(ProbabilityDocumentError::ObjectiveMismatch);
            }
            Ok(())
        },
    )?;
    let worker = system
        .probability_worker(&mut cx.meter.ctx_mut())
        .map_err(|failure| worker_failure(failure, cx.cancel, cx.meter))?;
    let timed = TimedSystem::for_subject(&worker, claim.subject(), &cx.meter.ctx())
        .map_err(|_| general_route())?;
    let graph = source_graph(
        &worker,
        &timed,
        claim,
        predicate,
        scale,
        document.projection,
        cx,
    )?;
    if let Some(rejection) = validate_graph(&document, &graph, cx)? {
        return Ok(SubjectCheck::Rejected(rejection));
    }
    Ok(SubjectCheck::Checked(
        Box::new(document),
        Box::new(graph),
        copy_bound(bound, cx.meter)?,
    ))
}

#[implements("FR-921-AC-25", "FR-921-AC-26", "FR-921-AC-27", "FR-921-AC-28")]
#[allow(clippy::too_many_arguments)]
pub(super) fn check(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut cx = Context::new(limits, cancel, meter);
        let (document, graph, bound) = match checked_subject(system, claims, item, bytes, &mut cx) {
            Ok(SubjectCheck::Checked(document, graph, bound)) => (document, graph, bound),
            Ok(SubjectCheck::Rejected(rejection)) => {
                return Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
            }
            Err(error) => return document_admission_error(error),
        };
        let values = document
            .certificate
            .values
            .iter()
            .map(|row| (&row.state, &row.value))
            .collect::<BTreeMap<_, _>>();
        let mut coverage = Vec::new();
        let mut bindings = Vec::new();
        let mut initial_value: Option<Rational> = None;
        for root in &graph.roots {
            cx.work(1)?;
            let value = values
                .get(&root.key)
                .ok_or_else(|| ProbabilityDocumentError::MalformedMember("values"))?;
            let meets = match &bound {
                Bound::AtLeast(threshold) => meter.ge(value, threshold)?,
                Bound::AtMost(threshold) => meter.le(value, threshold)?,
            };
            if !meets {
                return Ok(ExactProbabilityCertificateCheck::Rejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::ThresholdMissed,
                        at: ProbabilityCertificateLocus::ProductState(root.key.clone()),
                    },
                ));
            }
            coverage.push((root.position, Some(meter.copy(value)?)));
            bindings.push(root.binding.clone());
            initial_value = Some(match initial_value {
                Some(previous) => match bound {
                    Bound::AtLeast(_) => meter.min(&previous, value)?,
                    Bound::AtMost(_) => meter.max(&previous, value)?,
                },
                None => meter.copy(value)?,
            });
        }
        poll(cancel)?;
        Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
            ExactProbabilityAcceptance {
                initial_values: Some(CheckedInitialValues {
                    instances: Some(vec![None; coverage.len()]),
                    values: coverage,
                    bindings,
                }),
                value: initial_value
                    .ok_or_else(|| ProbabilityDocumentError::MalformedMember("values"))?,
                side: match bound {
                    Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                    Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
                },
                certificate: ExactProbabilityCertificate {
                    values: document.certificate.values,
                },
                document: Some(bytes.into()),
                bound: None,
                policy: Vec::new(),
            },
        )))
    })
}

/// Identify only the exact joint profile/form; old timed families keep their codec.
pub(in crate::probability_certificate) fn owns(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    Ok(profile_dispatch(bytes, limits, cancel)? == ProfileDispatch::ResetLongRun)
}

/// Recheck every original action and the strict bound at the actual named root.
#[implements("FR-921-AC-24", "FR-921-AC-28", "FR-921-AC-29")]
pub(in crate::probability_certificate) fn replay(
    system: &ModelSystem<'_>,
    witness: &ProbabilisticCounterexample,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    if !witness.paths.is_empty() || !witness.scheduler.is_empty() || witness.instance.is_some() {
        return Err(ProbabilityWitnessError::CertificateRejected(
            ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::Malformed,
                at: ProbabilityCertificateLocus::Member("policy"),
            },
        ));
    }
    let subsystem = witness
        .subsystem
        .as_ref()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let claims = system
        .input()
        .source_probabilistic
        .ok_or(ProbabilityDocumentError::IdentityMismatch)?
        .claims();
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut cx = Context::new(limits, cancel, meter);
        let (document, graph, bound) =
            match checked_subject(system, claims, &witness.item, subsystem.as_bytes(), &mut cx)? {
                SubjectCheck::Checked(document, graph, bound) => (document, graph, bound),
                SubjectCheck::Rejected(rejection) => {
                    return Err(ProbabilityWitnessError::CertificateRejected(rejection))
                }
            };
        super::refutation::replay_exact_initial_value(
            system,
            witness,
            graph
                .roots
                .iter()
                .map(|root| (&root.key, &root.binding, root.initial.as_ref())),
            &document.certificate.values,
            &bound,
            &mut ScaleAdmission {
                limits,
                cancel,
                meter: cx.meter,
                storage: &mut cx.storage,
            },
        )
    })
}

enum KeyFrame {
    Stop(super::KeyTransport),
    Endpoint {
        transport: super::KeyTransport,
        held: bool,
        identity: Value,
        interval: WireInterval,
        side: String,
    },
}

/// Decode the same complete-key transport while keeping the new control
/// grammar local to this joint family. Older families use their original admission.
#[implements("FR-920-AC-7", "FR-920-AC-9")]
#[implements("FR-196-AC-9", "FR-196-AC-18")]
fn decode_key(
    text: &str,
    limits: ProbabilityDocumentLimits,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let mut text = std::borrow::Cow::Borrowed(text);
    let mut pending = Vec::new();
    loop {
        let transport = super::read_key_transport(&text, limits)?;
        let parts = transport.parts();
        match read_key_control(parts.as_slice(), limits)? {
            WireControl::Reset((tag, kind, _)) if tag == "delay-long-run" && kind == "reset" => {
                admit_key_pending(parts.as_slice(), false)?;
                let mut key = transport.into_key();
                while let Some(frame) = pending.pop() {
                    key = match frame {
                        KeyFrame::Stop(transport) => {
                            drop(key);
                            admit_key_pending(transport.parts().as_slice(), false)?;
                            transport.into_key()
                        }
                        KeyFrame::Endpoint {
                            transport,
                            held,
                            identity,
                            interval,
                            side,
                        } => {
                            admit_key_endpoint(held, key, identity, interval, side, limits, meter)?;
                            admit_key_pending(transport.parts().as_slice(), true)?;
                            transport.into_key()
                        }
                    };
                }
                return Ok(key);
            }
            WireControl::Stop((tag, kind, _, source, terminal))
                if tag == "delay-long-run" && kind == "stop" && terminal == "lock" =>
            {
                pending.push(KeyFrame::Stop(transport));
                text = std::borrow::Cow::Owned(source);
            }
            WireControl::Endpoint((tag, kind, held, source, identity, interval, side))
                if tag == "delay-long-run" && kind == "endpoint" =>
            {
                pending.push(KeyFrame::Endpoint {
                    transport,
                    held,
                    identity,
                    interval,
                    side,
                });
                text = std::borrow::Cow::Owned(source);
            }
            _ => return Err(ProbabilityDocumentError::MalformedMember("values")),
        }
    }
}

#[implements("FR-920-AC-7", "FR-920-AC-9")]
fn read_key_control(
    parts: &[filament_canonical::NodeRef<'_>],
    limits: ProbabilityDocumentLimits,
) -> Result<WireControl<Value>, ProbabilityDocumentError> {
    use filament_canonical::Node;
    if !matches!(parts[2].node(), Node::Null)
        || !matches!(parts[3].node(), Node::Null)
        || !matches!(parts[6].node(), Node::Null)
    {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    let Node::Array(model) = parts[4].node() else {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    };
    let model = model.collect::<Vec<_>>();
    if model.len() != 2
        || !matches!(
            model[0].node(),
            Node::String("filament.simulation.state-key/v1")
        )
        || !super::key::model_form(model[1])
    {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    let raw = filament_canonical::to_vec(&parts[5], filament_canonical::Limits::new(limits.bytes))
        .map_err(|_| ProbabilityDocumentError::MalformedMember("values"))?;
    serde_json::from_slice(&raw).map_err(|_| ProbabilityDocumentError::MalformedMember("values"))
}

#[implements("FR-920-AC-7")]
fn admit_key_endpoint(
    held: bool,
    source: ProbabilityProductKey,
    identity: Value,
    interval: WireInterval,
    side: String,
    limits: ProbabilityDocumentLimits,
    meter: &ProbabilityCheck<'_>,
) -> Result<(), ProbabilityDocumentError> {
    let ProductAction::Identity(identity) =
        parse_action(&canonical(&identity, limits.bytes)?, "values", meter)?
    else {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    };
    let natural = |value: String| {
        value
            .parse::<u64>()
            .ok()
            .filter(|number| number.to_string() == value)
            .ok_or_else(|| ProbabilityDocumentError::MalformedMember("values"))
    };
    let interval = ResetLongRunInterval {
        lower: natural(interval.lower)?,
        lower_closed: interval.lower_closed,
        upper: natural(interval.upper)?,
        upper_closed: interval.upper_closed,
    };
    let side = match side.as_str() {
        "lower" => ResetLongRunSide::Lower,
        "upper" => ResetLongRunSide::Upper,
        "point" => ResetLongRunSide::Point,
        _ => return Err(ProbabilityDocumentError::MalformedMember("values")),
    };
    ResetLongRunControl::Endpoint {
        held,
        source,
        identity: Box::new(identity),
        interval,
        side,
    }
    .to_json()?;
    Ok(())
}

#[implements("FR-920-AC-7")]
#[implements("FR-196-AC-9", "FR-196-AC-18")]
fn admit_key_pending(
    parts: &[filament_canonical::NodeRef<'_>],
    endpoint: bool,
) -> Result<(), ProbabilityDocumentError> {
    use filament_canonical::Node;
    if !matches!(parts[7].node(), Node::Null) {
        if !endpoint {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        // Compare payload bytes with the evaluator's drawn owner during
        // independent reconstruction, after the child and endpoint admission.
        let Node::Array(pending) = parts[7].node() else {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        };
        let pending = pending.collect::<Vec<_>>();
        if pending.len() != 3
            || !matches!(pending[0].node(), Node::String("drawn"))
            || !matches!(pending[1].node(), Node::Array(schedule) if schedule.len() == 3)
            || !matches!(pending[2].node(), Node::Array(_))
        {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
    }
    super::key::admit_root(parts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    mod key_decode;

    /// A check over the limits and cancellation, kept for the rest of the test process
    /// so the contexts built inline can borrow it.
    fn check_for(
        limits: &ProbabilityDocumentLimits,
        cancel: &Cancel,
    ) -> &'static ProbabilityCheck<'static> {
        let bounds: &'static ProbabilityBounds =
            Box::leak(Box::new(ProbabilityBounds::new(limits, cancel)));
        Box::leak(Box::new(ProbabilityCheck::start(bounds)))
    }

    /// The record of a visit refused by a zero bound.
    fn exhausted_visit_record() -> Box<fsl_foundation::stop_record::StopRecord> {
        let mut limits = limits();
        limits.state_edge_visits = 0;
        let cancel = Cancel::new();
        match check_for(&limits, &cancel).visit() {
            Err(ProbabilityDocumentError::Stopped(record)) => record,
            other => panic!("a zero bound refuses the first visit: {other:?}"),
        }
    }

    fn limits() -> ProbabilityDocumentLimits {
        super::super::tests::limits()
    }
    fn whole(value: u64) -> Rational {
        fixture_rational(i64::try_from(value).unwrap(), 1)
    }
    fn state(index: usize) -> ProbabilityProductKey {
        let mut discrete: Value =
            serde_json::from_slice(super::super::tests::model_bytes(0)).unwrap();
        discrete["semantic"]["entries"][0]["value"]["entries"][0]["key"]["identity"] =
            Value::String(format!("s{index}"));
        let fixture = FixtureContext::new();
        crate::RegionKey {
            binding: None,
            discrete,
            unit: serde_json::json!([
                "declared",
                fsl_foundation::node_wire::node_key_to_json(
                    &crate::fixture_node(2),
                    fixture.bounds(),
                    fixture.storage(),
                )
                .unwrap()
            ]),
            scale: 1,
            clocks: Vec::new(),
            claim_clocks: Vec::new(),
            tail: crate::DigitalTail::Running,
            monitor: Some(
                ResetLongRunControl::Reset { held: false }
                    .to_json()
                    .unwrap()
                    .into(),
            ),
            accumulator: None,
            pending: None,
            corner: Some(crate::Corner {
                coordinates: Vec::new(),
                ticks_per_unit: 1,
            }),
        }
        .encode()
        .unwrap()
    }
    fn ratio_of(numerator: i64, denominator: i64) -> Rational {
        fixture_rational(numerator, denominator)
    }

    // Two deterministic phases, true for three units and false for one.
    // The unique ratio is 3/4, independent of the starting stage.
    fn two_phase() -> (ResetLongRunDocument, Graph) {
        let keys = (0..6).map(state).collect::<Vec<_>>();
        let ratio = ratio_of(3, 4);
        let mut nodes = BTreeMap::new();
        let mut policy = Vec::new();
        for (index, key) in keys.iter().enumerate() {
            let next = keys[(index + 1) % keys.len()].clone();
            let choice = ProductAction::PostState(next.clone());
            policy.push(LongRunPolicyRow {
                state: key.clone(),
                choice: LongRunPolicyChoice::Deterministic(choice.clone()),
            });
            nodes.insert(
                key.clone(),
                Node {
                    stage: match index % 3 {
                        0 => Stage::Reset,
                        1 => Stage::Endpoint,
                        _ => Stage::Draw,
                    },
                    held: index < 3,
                    terminal: None,
                    actions: vec![Action {
                        choice,
                        successors: vec![(next, whole(1))],
                        elapsed: match index {
                            0 => whole(3),
                            3 => whole(1),
                            _ => whole(0),
                        },
                    }],
                    endpoint: None,
                },
            );
        }
        let mut bias = keys
            .iter()
            .enumerate()
            .map(|(index, key)| ExactProbabilityValue {
                state: key.clone(),
                value: if (1..=3).contains(&index) {
                    ratio_of(-3, 4)
                } else {
                    whole(0)
                },
            })
            .collect::<Vec<_>>();
        bias.sort_by(|left, right| left.state.cmp(&right.state));
        policy.sort_by(|left, right| left.state.cmp(&right.state));
        let document = ResetLongRunDocument {
            certificate: LongRunProbabilityDocument {
                identity: ObligationIdentity::new(
                    crate::fixture_node(1),
                    Some(crate::ModelIdentity::new("model")),
                    0,
                ),
                optimization: LongRunOptimization::Maximum,
                fairness: Vec::new(),
                predicate_states: nodes
                    .iter()
                    .filter(|(_, node)| node.held)
                    .map(|(key, _)| key.clone())
                    .collect(),
                values: nodes
                    .keys()
                    .map(|key| ExactProbabilityValue {
                        state: key.clone(),
                        value: ratio.fixture_copy(),
                    })
                    .collect(),
                components: vec![LongRunProbabilityComponent {
                    zero_weight: None,
                    value: ratio.fixture_copy(),
                    gain: ratio,
                    bias,
                    policy: Some(policy),
                }],
            },
            unit: crate::fixture_node(2),
            scale: 1,
            projection: ResetLongRunProjection::Reset,
            ranking: Vec::new(),
            policy: Vec::new(),
            realization: ResetLongRunRealization::Fixed,
        };
        (
            document,
            Graph {
                nodes,
                roots: vec![Root {
                    position: 0,
                    binding: None,
                    key: keys[0].clone(),
                    initial: None,
                }],
                tau: Some(whole(1)),
            },
        )
    }

    #[trace("FR-920-AC-7")]
    #[test]
    fn qsl4565_reset_codec_does_not_discard_weighted_auxiliary_potentials() {
        let (mut document, _) = two_phase();
        let component = &mut document.certificate.components[0];
        let cancel = Cancel::new();
        let meter = check_for(&limits(), &cancel);
        let copied_bias = component
            .bias
            .iter()
            .map(|row| ExactProbabilityValue {
                state: row.state.clone(),
                value: row
                    .value
                    .checked_copy(meter.bounds(), meter.storage())
                    .unwrap(),
            })
            .collect();
        let copied_policy = component
            .policy
            .as_ref()
            .unwrap()
            .iter()
            .map(|row| LongRunPolicyRow {
                state: row.state.clone(),
                choice: super::long_run::copy_choice(&row.choice, meter).unwrap(),
            })
            .collect();
        component.zero_weight = Some(super::super::LongRunClassPair {
            value: component.value.fixture_copy(),
            gain: fixture_rational(0, 1),
            bias: copied_bias,
            policy: copied_policy,
        });
        assert!(matches!(
            write_reset_long_run_probability_certificate(&document, limits(), &Cancel::new()),
            Err(ProbabilityDocumentError::MalformedMember("components"))
        ));
    }

    #[trace("FR-920-AC-6", "FR-920-AC-7")]
    #[test]
    fn timed_ratio_wire_keeps_transported_gain_and_shared_raw_post_state() {
        let (document, _) = two_phase();
        let cancel = Cancel::new();
        let bytes =
            write_reset_long_run_probability_certificate(&document, limits(), &cancel).unwrap();
        super::super::tests::assert_backend_provider_schema(&bytes);
        let wire: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(wire["objective"]["timed"]["unit"][0], "declared");
        assert_eq!(wire["objective"]["timed"]["scale"], "1");
        assert_eq!(
            wire["components"][0]["gain"],
            serde_json::json!({"numerator":"3","denominator":"4"})
        );
        assert_eq!(
            wire["components"][0]["value"],
            wire["components"][0]["gain"]
        );
        assert!(wire["components"][0]["policy"][0]["choice"][1].is_array());
        assert_eq!(
            read_reset_long_run_probability_certificate(&bytes, limits(), &cancel).unwrap(),
            document
        );
    }

    #[trace("FR-920-AC-10", "FSpec-FR-725-AC-11")]
    #[test]
    fn both_reset_projection_discriminators_round_trip_without_new_members() {
        let (mut document, _) = two_phase();
        let cancel = Cancel::new();
        for projection in [
            ResetLongRunProjection::Reset,
            ResetLongRunProjection::ObservedReset,
        ] {
            document.projection = projection;
            let bytes =
                write_reset_long_run_probability_certificate(&document, limits(), &cancel).unwrap();
            super::super::tests::assert_backend_provider_schema(&bytes);
            let mut wire: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(
                wire["objective"]["timed"]["projection"],
                projection.as_str()
            );
            assert_eq!(
                read_reset_long_run_probability_certificate(&bytes, limits(), &cancel).unwrap(),
                document
            );
            wire["objective"]["timed"]["projection"] = json!("raw-regions/v1");
            let wrong = canonical_json(&wire).unwrap();
            assert!(matches!(
                read_reset_long_run_probability_certificate(&wrong, limits(), &cancel),
                Err(ProbabilityDocumentError::MalformedMember("projection"))
            ));
        }
    }

    #[trace("FR-920-AC-7", "FR-920-AC-8", "FR-920-AC-9")]
    #[test]
    fn endpoint_control_and_epsilon_anchor_decode_through_shared_action_bodies() {
        let (mut document, _) = two_phase();
        let check_limits = limits();
        let cancel = Cancel::new();
        let meter = check_for(&check_limits, &cancel);
        let ProductAction::Identity(identity) = ProductAction::parse(
            br#"["identity",[{"op":"A"},{"o":"1"},[]]]"#,
            meter.bounds(),
            meter.storage(),
        )
        .unwrap()
        .unwrap() else {
            panic!("the shared action parser must return the identity");
        };
        let control = ResetLongRunControl::Endpoint {
            held: true,
            source: state(0),
            identity: Box::new(identity),
            interval: ResetLongRunInterval {
                lower: 1,
                lower_closed: false,
                upper: 3,
                upper_closed: true,
            },
            side: ResetLongRunSide::Lower,
        };
        let mut raw: Value = serde_json::from_slice(state(1).as_bytes()).unwrap();
        raw[5] = control.to_json().unwrap();
        let endpoint =
            ProbabilityProductKey::from_canonical_bytes(canonical(&raw, limits().bytes).unwrap());
        assert_eq!(
            decode_key(&key_text(&endpoint), check_limits, meter).unwrap(),
            endpoint
        );
        raw[2] = serde_json::json!(["foreign-instance"]);
        raw[3] = Value::String("active".into());
        let foreign =
            ProbabilityProductKey::from_canonical_bytes(canonical(&raw, limits().bytes).unwrap());
        assert!(matches!(
            decode_key(&key_text(&foreign), check_limits, meter),
            Err(ProbabilityDocumentError::MalformedMember("values"))
        ));
        document.realization = ResetLongRunRealization::Epsilon(vec![ResetLongRunAnchor {
            scope: ResetLongRunScope::Component(
                document.certificate.components[0].bias[0].state.clone(),
            ),
            state: state(0),
            choice: ProductAction::PostState(endpoint),
            anchor: whole(2),
        }]);
        let cancel = Cancel::new();
        let bytes =
            write_reset_long_run_probability_certificate(&document, limits(), &cancel).unwrap();
        super::super::tests::assert_backend_provider_schema(&bytes);
        assert_eq!(
            read_reset_long_run_probability_certificate(&bytes, limits(), &cancel).unwrap(),
            document
        );
    }

    #[trace("FR-921-AC-24", "FR-921-AC-26", "FR-924-AC-7")]
    #[test]
    fn independent_ratio_checker_accepts_physical_residence_and_rejects_zero_gain() {
        let (mut document, graph) = two_phase();
        let cancel = Cancel::new();
        assert_eq!(
            validate_graph(
                &document,
                &graph,
                &mut Context::new(limits(), &cancel, check_for(&limits(), &cancel)),
            )
            .unwrap(),
            None
        );
        document.certificate.components[0].gain = whole(0);
        assert_eq!(
            validate_graph(
                &document,
                &graph,
                &mut Context::new(limits(), &cancel, check_for(&limits(), &cancel))
            )
            .unwrap(),
            failed(&state(0))
        );
    }

    #[trace("FR-921-AC-25")]
    #[test]
    fn an_omitted_pending_draw_row_cannot_hide_behind_the_selected_cycle() {
        let (mut document, graph) = two_phase();
        document
            .certificate
            .values
            .retain(|row| row.state != state(2));
        let cancel = Cancel::new();
        assert!(matches!(
            validate_graph(
                &document,
                &graph,
                &mut Context::new(limits(), &cancel, check_for(&limits(), &cancel))
            ),
            Err(ProbabilityDocumentError::MalformedMember("values"))
        ));
    }

    #[trace("FR-921-AC-26", "FR-924-AC-7")]
    #[test]
    fn all_true_residence_cannot_have_zero_ratio_with_a_constant_potential() {
        let (mut document, mut graph) = two_phase();
        for node in graph.nodes.values_mut() {
            node.held = true;
        }
        document.certificate.predicate_states = graph.nodes.keys().cloned().collect();
        for row in &mut document.certificate.values {
            row.value = whole(0);
        }
        let component = &mut document.certificate.components[0];
        component.value = whole(0);
        component.gain = whole(0);
        for row in &mut component.bias {
            row.value = whole(0);
        }
        let cancel = Cancel::new();
        assert_eq!(
            validate_graph(
                &document,
                &graph,
                &mut Context::new(limits(), &cancel, check_for(&limits(), &cancel))
            )
            .unwrap(),
            failed(&state(0))
        );
    }

    #[trace("FR-920-AC-8", "FR-921-AC-28")]
    #[test]
    fn unvisited_component_and_transient_open_choices_each_require_their_anchor() {
        let (mut document, mut graph) = two_phase();
        graph.nodes.get_mut(&state(1)).unwrap().endpoint = Some((
            ResetLongRunInterval {
                lower: 1,
                lower_closed: false,
                upper: 3,
                upper_closed: true,
            },
            ResetLongRunSide::Lower,
        ));
        let first = document.certificate.components[0].bias[0].state.clone();
        let component_anchor = ResetLongRunAnchor {
            scope: ResetLongRunScope::Component(first),
            state: state(0),
            choice: ProductAction::PostState(state(1)),
            anchor: whole(2),
        };
        let transient = state(7);
        let boundary = state(8);
        graph.nodes.insert(
            transient.clone(),
            Node {
                stage: Stage::Reset,
                held: false,
                terminal: None,
                actions: vec![Action {
                    choice: ProductAction::PostState(boundary.clone()),
                    successors: vec![(boundary.clone(), whole(1))],
                    elapsed: whole(1),
                }],
                endpoint: None,
            },
        );
        graph.nodes.insert(
            boundary.clone(),
            Node {
                stage: Stage::Endpoint,
                held: false,
                terminal: None,
                actions: Vec::new(),
                endpoint: Some((
                    ResetLongRunInterval {
                        lower: 1,
                        lower_closed: false,
                        upper: 2,
                        upper_closed: false,
                    },
                    ResetLongRunSide::Lower,
                )),
            },
        );
        document.policy.push(LongRunPolicyRow {
            state: transient.clone(),
            choice: LongRunPolicyChoice::Deterministic(ProductAction::PostState(boundary.clone())),
        });
        document.realization = ResetLongRunRealization::Epsilon(vec![ResetLongRunAnchor {
            scope: component_anchor.scope.clone(),
            state: component_anchor.state.clone(),
            choice: component_anchor.choice.clone(),
            anchor: component_anchor.anchor.fixture_copy(),
        }]);
        let cancel = Cancel::new();
        assert!(matches!(
            realization(
                &document,
                &graph,
                &mut Context::new(limits(), &cancel, check_for(&limits(), &cancel))
            ),
            Err(ProbabilityDocumentError::MalformedMember("anchors"))
        ));
        let transient_anchor = ResetLongRunAnchor {
            scope: ResetLongRunScope::Quotient,
            state: transient,
            choice: ProductAction::PostState(boundary),
            anchor: ratio_of(3, 2),
        };
        document.realization =
            ResetLongRunRealization::Epsilon(vec![transient_anchor, component_anchor]);
        realization(
            &document,
            &graph,
            &mut Context::new(limits(), &cancel, check_for(&limits(), &cancel)),
        )
        .unwrap();
        if let ResetLongRunRealization::Epsilon(anchors) = &mut document.realization {
            anchors[0].anchor = whole(1);
        }
        assert!(matches!(
            realization(
                &document,
                &graph,
                &mut Context::new(limits(), &cancel, check_for(&limits(), &cancel))
            ),
            Err(ProbabilityDocumentError::MalformedMember("anchor"))
        ));
    }

    #[trace("FR-920-AC-7", "FR-920-AC-8")]
    #[test]
    fn closed_recipe_rejects_extra_counter_and_empty_epsilon_anchors() {
        let (document, _) = two_phase();
        let cancel = Cancel::new();
        let bytes =
            write_reset_long_run_probability_certificate(&document, limits(), &cancel).unwrap();
        let mut wire: Value = serde_json::from_slice(&bytes).unwrap();
        wire["realization"] = serde_json::json!({"kind":"fixed/v1","counter":0});
        assert!(read_reset_long_run_probability_certificate(
            &canonical(&wire, limits().bytes).unwrap(),
            limits(),
            &cancel
        )
        .is_err());
        wire["realization"] = serde_json::json!({"kind":"reset-epsilon/v1","anchors":[]});
        assert!(matches!(
            read_reset_long_run_probability_certificate(
                &canonical(&wire, limits().bytes).unwrap(),
                limits(),
                &cancel
            ),
            Err(ProbabilityDocumentError::MalformedMember("anchors"))
        ));
    }

    #[trace("FR-921-AC-24")]
    #[test]
    fn source_metadata_mismatch_precedes_any_numerical_row_decoding() {
        let (document, _) = two_phase();
        let cancel = Cancel::new();
        let bytes =
            write_reset_long_run_probability_certificate(&document, limits(), &cancel).unwrap();
        let mut wire: Value = serde_json::from_slice(&bytes).unwrap();
        wire["values"][0]["value"]["numerator"] = Value::String("not-an-integer".into());
        let bytes = canonical(&wire, limits().bytes).unwrap();
        assert!(matches!(
            read_with_metadata(
                &bytes,
                &mut Context::new(limits(), &cancel, check_for(&limits(), &cancel)),
                |_, _, _, _| { Err(ProbabilityDocumentError::ObjectiveMismatch) }
            ),
            Err(ProbabilityDocumentError::ObjectiveMismatch)
        ));
    }

    #[trace("FR-921-AC-29")]
    #[test]
    fn checker_context_shares_the_item_visit_count_and_owns_a_fresh_one_alone() {
        let cancel = Cancel::new();
        let mut limits = limits();
        limits.state_edge_visits = 10;
        let item_bounds = ProbabilityBounds::new(&limits, &cancel);
        let item = ProbabilityCheck::start(&item_bounds);
        item.visit_edges(4).unwrap();
        let mut cx = Context::new(limits, &cancel, &item);
        cx.work(6).unwrap();
        assert!(matches!(
            cx.work(1),
            Err(ProbabilityDocumentError::Stopped(_))
        ));

        let mut private = Context::new(limits, &cancel, check_for(&limits, &cancel));
        private.work(10).unwrap();
        assert!(matches!(
            private.work(1),
            Err(ProbabilityDocumentError::Stopped(_))
        ));
    }

    #[trace("FR-921-AC-29")]
    #[test]
    fn scoped_worker_failures_retain_native_admission_stop_and_cancel_causes() {
        use fsl_eval::simulation::model::ProbabilityAdmissionFailure;
        use fsl_semantics::model::observation::AdmissionFailure;

        let failure = || {
            AdmissionFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                "observation-admission",
                "retained-original-input",
            ))
        };
        let cancel = Cancel::new();
        let limits = limits();
        let meter = check_for(&limits, &cancel);
        let error = worker_failure(
            ProbabilityAdmissionFailure::Admission(failure()),
            &cancel,
            meter,
        );
        let ProbabilityDocumentError::Subject(actual) = &error else {
            panic!("the original subject failure must be retained");
        };
        let AdmissionFailure::Fault(fault) = actual.as_ref() else {
            panic!("the admission fault must remain a fault");
        };
        assert_eq!(fault.stage(), "observation-admission");
        assert_eq!(fault.invariant(), "retained-original-input");
        let original = std::ptr::from_ref(actual.as_ref());
        let ProbabilityWitnessError::Subject(actual) = ProbabilityWitnessError::from(error) else {
            panic!("witness conversion must retain the subject failure");
        };
        assert_eq!(std::ptr::from_ref(actual.as_ref()), original);

        let record = exhausted_visit_record();
        assert!(matches!(
            worker_failure(
                ProbabilityAdmissionFailure::Evaluation(
                    fsl_foundation::stop_record::StopRecord::from_kernel(
                        filament_exact::Stop::ValueLimit {
                            limit: filament_exact::LimitKind::ValueOccurrences,
                            bound: 0,
                            needed: filament_exact::Needed::Exact(1),
                        },
                        "probability.population",
                    )
                    .expect("value limit records"),
                ),
                &cancel,
                meter,
            ),
            ProbabilityDocumentError::Stopped(actual)
                if actual.setting == record.setting && actual.bound == record.bound
        ));
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            let meter = check_for(&limits, &cancel);
            cancel.cancel(cause);
            assert!(matches!(
                worker_failure(
                    ProbabilityAdmissionFailure::Admission(failure()),
                    &cancel,
                    meter,
                ),
                ProbabilityDocumentError::Cancelled(actual) if actual == cause
            ));
        }
    }

    #[trace("FR-187-AC-8", "FR-921-AC-29")]
    #[test]
    fn original_refused_guard_retains_its_stop_or_family_stop() {
        use fsl_eval::simulation::model::{ClauseOutcome, ModelFinding};

        let transition = ModelTransition::new(
            "\"operation\"".to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(1 << 16),
        )
        .unwrap();
        for evaluation in [
            ClauseOutcome::KernelStopped(fsl_foundation::stop_record::StopRecord::interruption(
                CancelCause::Requested,
            )),
            ClauseOutcome::FamilyRefused(filament_semantic_value::catalog::CatalogCode::new(
                "resource_exhausted",
                "insufficient-next-charge",
            )),
        ] {
            let evaluation = std::sync::Arc::new(evaluation);
            for finding in [
                ModelFinding::ProtocolExpressionUndetermined {
                    node: "Main/guard".into(),
                    evaluation: std::sync::Arc::clone(&evaluation),
                },
                ModelFinding::ContractUndetermined {
                    transition: transition.clone(),
                    candidate: None,
                    clause: "Main/pre".into(),
                    evaluation: fsl_eval::simulation::model::SharedClauseOutcome::from_shared(
                        "Main/pre".into(),
                        std::sync::Arc::clone(&evaluation),
                    ),
                },
            ] {
                let retained = finding.retained_refused_evaluation().unwrap();
                assert!(std::sync::Arc::ptr_eq(&retained, &evaluation));
                let ProbabilityDocumentError::Build(issue) =
                    refused_finding(&finding, &Cancel::new())
                else {
                    panic!("the original refused evaluation must be retained");
                };
                let crate::ExactProbBuildIssue::PredicateShared(retained) = *issue else {
                    panic!("the predicate cause must remain shared");
                };
                assert!(std::sync::Arc::ptr_eq(&retained, &evaluation));
                let cancel = Cancel::new();
                cancel.cancel(CancelCause::Deadline);
                assert!(matches!(
                    refused_finding(&finding, &cancel),
                    ProbabilityDocumentError::Cancelled(CancelCause::Deadline)
                ));
            }
        }
        let undefined = ModelFinding::ProtocolExpressionUndetermined {
            node: "Main/guard".into(),
            evaluation: std::sync::Arc::new(ClauseOutcome::KernelUndefined(
                filament_exact::Undefined::DivisionByZero,
            )),
        };
        assert!(undefined.retained_refused_evaluation().is_none());
    }

    #[trace("FR-187-AC-7")]
    #[test]
    fn non_contract_timed_undefined_retains_its_kernel_or_family_cause() {
        use filament_semantic_value::catalog::{UndefinedReason, UndefinedRecord};
        use fsl_eval::simulation::model::{ClauseOutcome, ModelFinding};
        use fsl_eval::temporal::UndefinedCause;

        let cancel = Cancel::new();
        let check_limits = limits();
        let meter = check_for(&check_limits, &cancel);

        for (evaluation, cause) in [
            (
                ClauseOutcome::KernelUndefined(filament_exact::Undefined::DivisionByZero),
                UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
            ),
            (
                ClauseOutcome::FamilyUndefined(UndefinedReason::AbsentKey),
                UndefinedCause::Family(UndefinedRecord {
                    reason: UndefinedReason::AbsentKey,
                    fields: BTreeMap::new(),
                }),
            ),
        ] {
            let finding = ModelFinding::ProtocolExpressionUndetermined {
                node: "Main/Both".into(),
                evaluation: std::sync::Arc::new(evaluation),
            };
            assert!(matches!(
                timed_stop(TimedStop::Undefined(Box::new(finding)), meter),
                ProbabilityDocumentError::UndefinedPredicate(actual) if actual == cause
            ));
        }
    }

    #[trace("FR-921-AC-25", "FR-196-AC-25")]
    #[test]
    fn selected_clock_identity_is_fixed_before_the_current_draw() {
        let transition = |arguments: &[&str]| {
            ModelTransition::new(
                r#"{"node":"Cell/choose","package":"fixture"}"#.into(),
                Some(r#"{"o":"cell"}"#.into()),
                arguments
                    .iter()
                    .map(|argument| (*argument).to_owned())
                    .collect(),
                filament_canonical::Limits::new(u64::MAX),
            )
            .unwrap()
        };
        let data = r#"{"type":"integer","value":"3"}"#;
        let draw_zero = r#"{"type":"integer","value":"0"}"#;
        let draw_one = r#"{"type":"integer","value":"1"}"#;
        let x = r#"{"field":{"node":"x","package":"fixture"},"object":{"o":"cell"},"path":[],"type":"clock_place"}"#;
        let y = r#"{"field":{"node":"y","package":"fixture"},"object":{"o":"cell"},"path":[],"type":"clock_place"}"#;
        let scheduled_x = transition(&[data, x]);
        let scheduled_y = transition(&[data, y]);
        let current_draw = transition(&[data, draw_zero]);
        let full_x = transition(&[data, draw_zero, x]);
        let full_y = transition(&[data, draw_zero, y]);
        assert!(matches_selected_draw(
            &full_x,
            &current_draw,
            &scheduled_x,
            1
        ));
        assert!(matches_selected_draw(
            &full_y,
            &current_draw,
            &scheduled_y,
            1
        ));
        assert!(!matches_selected_draw(
            &full_y,
            &current_draw,
            &scheduled_x,
            1
        ));
        assert!(!matches_selected_draw(
            &full_x,
            &transition(&[data, draw_one]),
            &scheduled_x,
            1
        ));
        assert!(!matches_selected_draw(
            &current_draw,
            &current_draw,
            &scheduled_x,
            1
        ));
        let cancel = Cancel::new();
        assert_eq!(
            selected_drawn_transition(
                &current_draw,
                &scheduled_x,
                1,
                &mut Context::new(limits(), &cancel, check_for(&limits(), &cancel))
            )
            .unwrap(),
            full_x
        );
    }

    #[trace("FR-921-AC-29")]
    #[test]
    fn checker_must_admit_component_work_before_using_candidate_ratios() {
        let (document, graph) = two_phase();
        let mut bounded = limits();
        bounded.state_edge_visits = 0;
        let cancel = Cancel::new();
        assert!(matches!(
            validate_graph(
                &document,
                &graph,
                &mut Context::new(bounded, &cancel, check_for(&bounded, &cancel))
            ),
            Err(ProbabilityDocumentError::Stopped(_))
        ));
    }
}

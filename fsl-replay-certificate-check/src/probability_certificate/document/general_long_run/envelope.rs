// SPDX-License-Identifier: AGPL-3.0-or-later
//! The closed General initial-envelope document. Decoding establishes no source premise.

use super::super::scheduler_choice::{read_scheduler_choice, write_scheduler_choice};
use super::super::{
    canonical, check_scalar, exceeded, fairness, long_run, ratio_checked, ExactProbabilityValue,
    LongRunOptimization, LongRunPolicyChoice, LongRunPolicyRow, LongRunProbabilityComponent,
    LongRunProbabilityDocument, ObligationIdentity, ProbabilityConditional,
    ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityDocumentLimits,
    ProbabilityProductKey, WireIdentity, WireRank, WireRational, WireValue, MAX_COUNT,
    TIMED_PROFILE,
};
use super::GeneralLongRunControl;
use super::NativeGeneralLongRunControl;
use crate::probability_certificate::{ProbabilityBounds, ProbabilityCheck};
use crate::{Cancel, ProductAction};
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
use filament_exact::NodeKey;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;

mod reset;
pub(in super::super) use reset::read_reset_with_budget;
pub use reset::{
    read_general_long_run_reset_probability_certificate,
    write_general_long_run_reset_probability_certificate,
};

/// The original comparison's directional pathwise limit.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ProbabilityLimitReading {
    /// Lower limit of the pathwise elapsed fraction.
    #[serde(rename = "liminf")]
    Liminf,
    /// Upper limit of the pathwise elapsed fraction.
    #[serde(rename = "limsup")]
    Limsup,
}

/// Candidate evidence for an original initial dense-time envelope.
///
/// The family fixes `region-corner-envelope/v1` and `corner-limit/v1`.
/// Values refer to the independently rebuilt abstract graph.
#[derive(Debug, Eq, PartialEq)]
pub struct GeneralLongRunDocument {
    /// Shared identity, objective, predicate, values and component rows.
    pub certificate: LongRunProbabilityDocument,
    /// Original declared physical time unit.
    pub unit: NodeKey,
    /// Full source least common denominator.
    pub scale: u64,
    /// Direction selected by the original comparison, including a workload chain.
    pub reading: ProbabilityLimitReading,
    /// Positive transient ranks outside committed components and physical payoffs.
    pub ranking: Vec<(ProbabilityProductKey, u64)>,
    /// Proper transient routing in complete-key order.
    pub policy: Vec<LongRunPolicyRow>,
    /// Original conditional role documents, still untrusted canonical octets.
    /// The outer conditional carries no components, routing or realization.
    pub conditional: Option<ProbabilityConditional<Vec<u8>>>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Timed {
    route: String,
    unit: Box<RawValue>,
    scale: String,
    form: String,
    semantics: String,
    reading: ProbabilityLimitReading,
    projection: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Objective {
    profile: String,
    optimization: String,
    fairness: Vec<Box<RawValue>>,
    predicate_states: Vec<String>,
    timed: Timed,
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
enum Realization {
    #[serde(rename = "corner-limit/v1")]
    CornerLimit,
}

type RawEnvelope =
    Envelope<Box<RawValue>, Box<RawValue>, Box<RawValue>, Box<RawValue>, Box<RawValue>>;

#[derive(Serialize, Deserialize)]
#[serde(
    deny_unknown_fields,
    bound(
        deserialize = "O: Deserialize<'de>, V: Deserialize<'de>, R: Deserialize<'de>, P: Deserialize<'de>, C: Deserialize<'de>"
    )
)]
struct Envelope<
    O = Objective,
    V = WireValue,
    R = WireRank,
    P = long_run::WirePolicy,
    C = long_run::Component,
> {
    identity: WireIdentity,
    objective: O,
    kind: String,
    values: Vec<V>,
    #[serde(
        default,
        deserialize_with = "super::super::present_conditional_part",
        skip_serializing_if = "Option::is_none"
    )]
    ranking: Option<Vec<R>>,
    #[serde(
        default,
        deserialize_with = "super::super::present_conditional_part",
        skip_serializing_if = "Option::is_none"
    )]
    policy: Option<Vec<P>>,
    #[serde(
        default,
        deserialize_with = "super::super::present_conditional_part",
        skip_serializing_if = "Option::is_none"
    )]
    components: Option<Vec<C>>,
    #[serde(
        default,
        deserialize_with = "super::super::present_conditional_part",
        skip_serializing_if = "Option::is_none"
    )]
    realization: Option<Realization>,
    #[serde(
        default,
        deserialize_with = "super::super::present_conditional_part",
        skip_serializing_if = "Option::is_none"
    )]
    conditional: Option<ProbabilityConditional>,
}

impl<O, V, R, P, C> Envelope<O, V, R, P, C> {
    #[implements("FR-920-AC-12", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
    fn check_members(&self) -> Result<(), ProbabilityDocumentError> {
        let flat = match self.kind.as_str() {
            "long-run" => true,
            "conditional" => false,
            _ => return Err(ProbabilityDocumentError::MalformedMember("kind")),
        };
        for (present, member) in [
            (self.ranking.is_some(), "ranking"),
            (self.policy.is_some(), "policy"),
            (self.components.is_some(), "components"),
            (self.realization.is_some(), "realization"),
        ] {
            if flat && !present {
                return Err(ProbabilityDocumentError::MissingMember(member));
            }
            if !flat && present {
                return Err(ProbabilityDocumentError::MalformedMember(member));
            }
        }
        if flat && self.conditional.is_some() {
            return Err(ProbabilityDocumentError::MalformedMember("conditional"));
        }
        if !flat && self.conditional.is_none() {
            return Err(ProbabilityDocumentError::MissingMember("conditional"));
        }
        if matches!(self.conditional, Some(ProbabilityConditional::Vacuous))
            && !self.values.is_empty()
        {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        Ok(())
    }
}

/// Read identity and the outer closed member set before original instancing.
/// Numerical rows and objective values remain unparsed raw JSON at this stage.
#[implements("FR-921-AC-33", "FR-920-AC-12", "FSpec-FR-725-AC-15")]
pub(in super::super) fn identity_with_budget(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<ObligationIdentity, ProbabilityDocumentError> {
    let mut cx = Context {
        limits,
        cancel,
        meter,
        storage,
        reset_roots: None,
        reset_fair: false,
    };
    cx.work(bytes.len())?;
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.bytes {
        return Err(exceeded(
            ProbabilityDocumentLimit::Bytes,
            limits.bytes,
            u64::try_from(bytes.len()).unwrap_or(u64::MAX),
        ));
    }
    cx.reserve(bytes.len().saturating_mul(8))?;
    let wire: RawEnvelope =
        serde_json::from_slice(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    wire.check_members()?;
    let parsed = filament_canonical::read_bounded(bytes, limits.bytes, limits.storage_bytes)
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    if filament_canonical::to_vec(&parsed, filament_canonical::Limits::new(limits.bytes))
        .map_err(|_| ProbabilityDocumentError::Malformed)?
        != bytes
    {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    Ok(ObligationIdentity::new(
        cx.node(wire.identity.node_id.get())?,
        wire.identity.model.map(crate::ModelIdentity::new),
        wire.identity.ordinal,
    ))
}

struct Context<'a, 'c> {
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
    storage: &'a mut u64,
    reset_roots: Option<usize>,
    reset_fair: bool,
}

impl Context<'_, '_> {
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn node(&mut self, text: &str) -> Result<NodeKey, ProbabilityDocumentError> {
        let admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let (bounds, storage) = admission.bounds();
        fsl_foundation::node_wire::node_key_from_text(text, bounds, storage).map_err(|stop| {
            match stop {
                filament_exact::Stop::Semantic(_) => ProbabilityDocumentError::Malformed,
                other => admission.stop_error(other),
            }
        })
    }
    fn work(&mut self, count: usize) -> Result<(), ProbabilityDocumentError> {
        super::super::timed::charge_work(
            self.meter,
            self.cancel,
            u64::try_from(count).unwrap_or(u64::MAX),
        )
    }

    fn rows(&mut self, count: usize) -> Result<(), ProbabilityDocumentError> {
        if count > self.limits.states {
            return Err(exceeded(
                ProbabilityDocumentLimit::States,
                u64::try_from(self.limits.states).unwrap_or(u64::MAX),
                u64::try_from(count).unwrap_or(u64::MAX),
            ));
        }
        self.work(count)
    }

    #[implements("FR-921-AC-33", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    fn key(&mut self, text: &str) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        self.work(text.len())?;
        let identity = filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: self.limits.bytes,
        };
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let result = if let Some(root_count) = self.reset_roots {
            let staged = {
                let (bounds, storage) = admission.bounds();
                let scope = super::super::key::ModelKeyScope::new(identity, bounds, storage);
                (|| {
                    scope.reserve(text.len())?;
                    let bytes = URL_SAFE_NO_PAD.decode(text).map_err(|_| {
                        fsl_eval::simulation::model::ModelKeyError::Unsupported("reset KeyText")
                    })?;
                    if URL_SAFE_NO_PAD.encode(&bytes) != text {
                        return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                            "canonical reset KeyText",
                        ));
                    }
                    let key = ProbabilityProductKey::from_canonical_bytes(bytes);
                    let (source, _) =
                        super::super::key::reset_source_key_with_scope(&key, root_count, &scope)?;
                    let parsed = scope.read(source.as_bytes())?;
                    let filament_canonical::Node::Array(parts) = parsed.root().node() else {
                        return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                            "reset waiting key",
                        ));
                    };
                    if !matches!(
                        parts.clone().nth(3).map(|part| part.node()),
                        Some(filament_canonical::Node::String("waiting"))
                    ) {
                        return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                            "reset waiting key",
                        ));
                    }
                    Ok((key, source))
                })()
            };
            let (key, source) = staged.map_err(|error| wire_key_error(&mut admission, error))?;
            GeneralLongRunControl::read_key_with_budget(
                &URL_SAFE_NO_PAD.encode(source.as_bytes()),
                identity,
                &admission.meter().ctx(),
            )
            .map(|_| key)
        } else {
            GeneralLongRunControl::read_key_with_budget(text, identity, &admission.meter().ctx())
        };
        result.map_err(|error| wire_key_error(&mut admission, error))
    }

    fn reserve(&mut self, bytes: usize) -> Result<(), ProbabilityDocumentError> {
        super::super::timed::reserve_storage(self.storage, bytes, self.limits)
    }

    fn value(
        &mut self,
        value: WireRational,
        probability: bool,
    ) -> Result<filament_exact::Rational, ProbabilityDocumentError> {
        ratio_checked(
            value,
            self.limits.scalar_bits,
            self.meter,
            self.cancel,
            probability,
        )
    }

    fn values(
        &mut self,
        rows: Vec<WireValue>,
        probability: bool,
        member: &'static str,
    ) -> Result<Vec<ExactProbabilityValue>, ProbabilityDocumentError> {
        self.rows(rows.len())?;
        let mut result: Vec<ExactProbabilityValue> = Vec::with_capacity(rows.len());
        for row in rows {
            let state = self
                .key(&row.state)
                .map_err(|error| reset::at_member(error, member))?;
            if result.last().is_some_and(|last| last.state >= state) {
                return Err(ProbabilityDocumentError::MalformedMember(member));
            }
            let value = self.value(row.value, probability)?;
            result.push(ExactProbabilityValue { state, value });
        }
        Ok(result)
    }

    fn policy(
        &mut self,
        rows: Vec<long_run::WirePolicy>,
    ) -> Result<Vec<LongRunPolicyRow>, ProbabilityDocumentError> {
        self.rows(rows.len())?;
        let mut result: Vec<LongRunPolicyRow> = Vec::with_capacity(rows.len());
        for row in rows {
            let state = self
                .key(&row.state)
                .map_err(|error| reset::at_member(error, "policy"))?;
            if result.last().is_some_and(|last| last.state >= state) {
                return Err(ProbabilityDocumentError::MalformedMember("policy"));
            }
            let choice = if self.reset_roots.is_some() {
                reset::read_choice(row.choice.get().as_bytes(), self)?
            } else {
                let choice = read_scheduler_choice(
                    row.choice.get().as_bytes(),
                    self.limits,
                    self.cancel,
                    (self.meter, self.storage),
                )?;
                match choice {
                    crate::ProbabilisticSchedulerChoice::Deterministic(action) => {
                        admit_action(&action, self)?;
                        LongRunPolicyChoice::Deterministic(action)
                    }
                    crate::ProbabilisticSchedulerChoice::Randomized(_) => {
                        return Err(ProbabilityDocumentError::MalformedMember("policy"));
                    }
                }
            };
            result.push(LongRunPolicyRow { state, choice });
        }
        Ok(result)
    }
}

#[implements("FR-920-AC-12", "FSpec-FR-725-AC-13")]
fn admit_action(
    action: &ProductAction,
    cx: &mut Context<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    match action {
        ProductAction::Identity(_)
        | ProductAction::UnitDelay
        | ProductAction::TerminalStutter
        | ProductAction::EnterIdleDelay
        | ProductAction::EnterIdleTail
        | ProductAction::IdleDelay
        | ProductAction::IdleObserve => Ok(()),
        ProductAction::PostState(key) => {
            let identity = filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: cx.limits.bytes,
            };
            let mut admission = crate::ProbabilityKeyAdmission::new(
                cx.meter,
                cx.storage,
                cx.limits.storage_bytes,
                cx.cancel,
            );
            GeneralLongRunControl::from_key_with_budget(key, identity, &admission.meter().ctx())
                .map_err(|error| wire_key_error(&mut admission, error))?;
            Ok(())
        }
        ProductAction::Reset
        | ProductAction::WorkloadResolve { .. }
        | ProductAction::FreeDelays(_) => Err(ProbabilityDocumentError::MalformedMember("policy")),
    }
}

fn wire_key_error(
    admission: &mut crate::ProbabilityKeyAdmission<'_, '_>,
    error: fsl_eval::simulation::model::ModelKeyError,
) -> ProbabilityDocumentError {
    match error {
        fsl_eval::simulation::model::ModelKeyError::Unsupported(_) => {
            ProbabilityDocumentError::Malformed
        }
        other => admission.refusal(other),
    }
}

#[implements("FR-920-AC-12", "FSpec-FR-725-AC-13")]
fn optimization(text: &str) -> Result<LongRunOptimization, ProbabilityDocumentError> {
    match text {
        "minimum" => Ok(LongRunOptimization::Minimum),
        "maximum" => Ok(LongRunOptimization::Maximum),
        "workload" => Ok(LongRunOptimization::Workload),
        "workload-minimum" => Ok(LongRunOptimization::WorkloadMinimum),
        "workload-maximum" => Ok(LongRunOptimization::WorkloadMaximum),
        _ => Err(ProbabilityDocumentError::MalformedMember("optimization")),
    }
}

#[derive(Clone, Copy)]
enum Role {
    General,
    Reset,
}

#[implements("FR-920-AC-12", "FSpec-FR-725-AC-13", "FSpec-FR-725-AC-15")]
fn check_metadata(
    wire: &Envelope,
    role: Role,
) -> Result<(LongRunOptimization, u64), ProbabilityDocumentError> {
    let timed = &wire.objective.timed;
    let optimization = optimization(&wire.objective.optimization)?;
    let scale = timed
        .scale
        .parse::<u64>()
        .ok()
        .filter(|scale| *scale > 0 && *scale <= MAX_COUNT && scale.to_string() == timed.scale)
        .ok_or(ProbabilityDocumentError::MalformedMember("scale"))?;
    for (valid, member) in [
        (wire.objective.profile == TIMED_PROFILE, "profile"),
        (
            match role {
                Role::General => matches!(wire.kind.as_str(), "long-run" | "conditional"),
                Role::Reset => wire.kind == "exact",
            },
            "kind",
        ),
        (timed.route == "region", "route"),
        (timed.form == "delay-weighted-long-run", "form"),
        (timed.semantics == "directional-limits/v1", "semantics"),
        (
            timed.projection == "region-corner-envelope/v1",
            "projection",
        ),
        (
            match optimization {
                LongRunOptimization::Minimum | LongRunOptimization::WorkloadMinimum => {
                    timed.reading == ProbabilityLimitReading::Liminf
                }
                LongRunOptimization::Maximum | LongRunOptimization::WorkloadMaximum => {
                    timed.reading == ProbabilityLimitReading::Limsup
                }
                LongRunOptimization::Workload => true,
            },
            "reading",
        ),
        (
            wire.objective.fairness.is_empty()
                || matches!(
                    optimization,
                    LongRunOptimization::Minimum | LongRunOptimization::Maximum
                ),
            "fairness",
        ),
    ] {
        if !valid {
            return Err(ProbabilityDocumentError::MalformedMember(member));
        }
    }
    Ok((optimization, scale))
}

/// Read a closed General envelope without asserting source law or numerical validity.
#[implements("FR-920-AC-12", "FR-921-AC-33", "FSpec-FR-725-AC-13")]
pub fn read_general_long_run_probability_certificate(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<GeneralLongRunDocument, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    read_with_budget(bytes, limits, cancel, meter, &mut storage)
}

/// Decode using the original check's work and storage budget.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-13")]
pub(in super::super) fn read_with_budget(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<GeneralLongRunDocument, ProbabilityDocumentError> {
    read_with_metadata(
        bytes,
        limits,
        cancel,
        meter,
        storage,
        |_, _, _, _, _| Ok(()),
    )
}

/// Compare the original objective before decoding numerical evidence rows.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-13")]
pub(in super::super) fn read_with_metadata(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    compare: impl FnOnce(
        &ObligationIdentity,
        &NodeKey,
        u64,
        LongRunOptimization,
        ProbabilityLimitReading,
    ) -> Result<(), ProbabilityDocumentError>,
) -> Result<GeneralLongRunDocument, ProbabilityDocumentError> {
    read_role(bytes, limits, cancel, meter, storage, None, compare)
}

#[implements("FR-920-AC-12", "FSpec-FR-725-AC-13")]
fn read_role(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    reset_roots: Option<usize>,
    compare: impl FnOnce(
        &ObligationIdentity,
        &NodeKey,
        u64,
        LongRunOptimization,
        ProbabilityLimitReading,
    ) -> Result<(), ProbabilityDocumentError>,
) -> Result<GeneralLongRunDocument, ProbabilityDocumentError> {
    let mut cx = Context {
        limits,
        cancel,
        meter,
        storage,
        reset_roots,
        reset_fair: false,
    };
    cx.work(bytes.len())?;
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.bytes {
        return Err(exceeded(
            ProbabilityDocumentLimit::Bytes,
            limits.bytes,
            u64::try_from(bytes.len()).unwrap_or(u64::MAX),
        ));
    }
    cx.reserve(bytes.len().saturating_mul(20))?;
    let wire: Envelope =
        serde_json::from_slice(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    if canonical(&wire, limits.bytes)? != bytes {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    let role = match reset_roots {
        Some(_) => Role::Reset,
        None => Role::General,
    };
    let (optimization, scale) = check_metadata(&wire, role)?;
    if reset_roots.is_some() {
        reset::check_members(&wire)?;
    } else {
        wire.check_members()?;
    }
    let identity = ObligationIdentity::new(
        cx.node(wire.identity.node_id.get())?,
        wire.identity.model.map(crate::ModelIdentity::new),
        wire.identity.ordinal,
    );
    let unit = {
        let mut admission =
            crate::ProbabilityKeyAdmission::new(cx.meter, cx.storage, limits.storage_bytes, cancel);
        super::super::read_timed_unit_with_budget(wire.objective.timed.unit.get(), &mut admission)?
    };
    compare(
        &identity,
        &unit,
        scale,
        optimization,
        wire.objective.timed.reading,
    )?;
    let fairness = fairness::read(
        &wire.objective.fairness,
        limits,
        cancel,
        cx.meter,
        cx.storage,
    )?;
    cx.reset_fair = !fairness.is_empty();
    cx.rows(wire.objective.predicate_states.len())?;
    let mut predicate_states = Vec::with_capacity(wire.objective.predicate_states.len());
    for text in wire.objective.predicate_states {
        let key = cx.key(&text)?;
        if predicate_states
            .last()
            .is_some_and(|previous| previous >= &key)
        {
            return Err(ProbabilityDocumentError::MalformedMember(
                "predicate_states",
            ));
        }
        predicate_states.push(key);
    }
    let values = cx.values(wire.values, true, "values")?;
    let component_rows = wire.components.unwrap_or_default();
    cx.rows(component_rows.len())?;
    cx.rows(
        component_rows
            .iter()
            .map(|row| row.bias.len())
            .fold(0_usize, usize::saturating_add),
    )?;
    let mut components: Vec<LongRunProbabilityComponent> = Vec::with_capacity(component_rows.len());
    for component in component_rows {
        let value = cx.value(component.value, true)?;
        let gain = cx.value(component.gain, false)?;
        let bias = cx.values(component.bias, false, "components")?;
        let first = bias
            .first()
            .ok_or(ProbabilityDocumentError::MalformedMember("components"))?;
        if components
            .last()
            .and_then(|last| last.bias.first())
            .is_some_and(|last| last.state >= first.state)
        {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        let policy = component.policy.map(|rows| cx.policy(rows)).transpose()?;
        if policy.as_ref().is_none_or(Vec::is_empty) {
            return Err(ProbabilityDocumentError::MissingMember("policy"));
        }
        if component.zero_weight.is_some() {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        components.push(LongRunProbabilityComponent {
            zero_weight: None,
            value,
            gain,
            bias,
            policy,
        });
    }
    let rank_rows = wire.ranking.unwrap_or_default();
    cx.rows(rank_rows.len())?;
    let mut ranking: Vec<(ProbabilityProductKey, u64)> = Vec::with_capacity(rank_rows.len());
    for row in rank_rows {
        let state = cx
            .key(&row.state)
            .map_err(|error| reset::at_member(error, "ranking"))?;
        if row.rank == 0
            || row.rank > MAX_COUNT
            || ranking.last().is_some_and(|last| last.0 >= state)
        {
            return Err(ProbabilityDocumentError::MalformedMember("ranking"));
        }
        ranking.push((state, row.rank));
    }
    let policy = cx.policy(wire.policy.unwrap_or_default())?;
    let conditional = wire
        .conditional
        .map(|conditional| {
            map_parts(conditional, |part| {
                canonical_part(part.get().as_bytes(), &mut cx)?;
                Ok(part.get().as_bytes().to_vec())
            })
        })
        .transpose()?;
    Ok(GeneralLongRunDocument {
        certificate: LongRunProbabilityDocument {
            identity,
            optimization,
            fairness,
            predicate_states,
            values,
            components,
        },
        unit,
        scale,
        reading: wire.objective.timed.reading,
        ranking,
        policy,
        conditional,
    })
}

fn map_parts<A, B>(
    conditional: ProbabilityConditional<A>,
    mut map: impl FnMut(A) -> Result<B, ProbabilityDocumentError>,
) -> Result<ProbabilityConditional<B>, ProbabilityDocumentError> {
    Ok(match conditional {
        ProbabilityConditional::Ratio {
            numerator,
            denominator,
        } => ProbabilityConditional::Ratio {
            numerator: map(numerator)?,
            denominator: map(denominator)?,
        },
        ProbabilityConditional::Optimum { post, reset } => ProbabilityConditional::Optimum {
            post: map(post)?,
            reset: map(reset)?,
        },
        ProbabilityConditional::Vacuous => ProbabilityConditional::Vacuous,
    })
}

#[implements("FR-920-AC-12", "FSpec-FR-725-AC-15")]
fn canonical_part(bytes: &[u8], cx: &mut Context<'_, '_>) -> Result<(), ProbabilityDocumentError> {
    cx.work(bytes.len())?;
    cx.reserve(bytes.len())?;
    let parsed = filament_canonical::read_bounded(bytes, cx.limits.bytes, cx.limits.storage_bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("conditional"))?;
    if !matches!(parsed.root().node(), filament_canonical::Node::Object(_)) {
        return Err(ProbabilityDocumentError::MalformedMember("conditional"));
    }
    if filament_canonical::to_vec(&parsed, filament_canonical::Limits::new(cx.limits.bytes))
        .map_err(|_| ProbabilityDocumentError::MalformedMember("conditional"))?
        != bytes
    {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    Ok(())
}

fn wire_ratio(
    value: &filament_exact::Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<WireRational, ProbabilityDocumentError> {
    Ok(WireRational {
        numerator: meter.integer_text(value.numerator())?.as_str().to_owned(),
        denominator: meter.integer_text(value.denominator())?.as_str().to_owned(),
    })
}

fn wire_values(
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
            state: URL_SAFE_NO_PAD.encode(row.state.as_bytes()),
            value: wire_ratio(&row.value, meter)?,
        });
    }
    Ok(result)
}

#[implements("FR-920-AC-12", "FSpec-FR-725-AC-13")]
fn wire_policy(
    rows: &[LongRunPolicyRow],
    cx: &mut Context<'_, '_>,
) -> Result<Vec<long_run::WirePolicy>, ProbabilityDocumentError> {
    cx.rows(rows.len())?;
    let mut result = Vec::with_capacity(rows.len());
    for row in rows {
        let choice = match &row.choice {
            LongRunPolicyChoice::Deterministic(action) => {
                admit_action(action, cx)?;
                crate::ProbabilisticSchedulerChoice::Deterministic(action.clone())
            }
            LongRunPolicyChoice::Randomized(distribution) => {
                for (action, _) in distribution {
                    admit_action(action, cx)?;
                }
                crate::ProbabilisticSchedulerChoice::Randomized(long_run::copy_distribution(
                    distribution,
                    cx.meter,
                )?)
            }
        };
        let bytes = write_scheduler_choice(&choice, cx.limits, cx.cancel)?;
        cx.reserve(bytes.len())?;
        let text = String::from_utf8(bytes)
            .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
        result.push(long_run::WirePolicy {
            state: URL_SAFE_NO_PAD.encode(row.state.as_bytes()),
            choice: RawValue::from_string(text)
                .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?,
        });
    }
    Ok(result)
}

/// Write the one closed General family; construction alone grants no acceptance.
#[implements("FR-920-AC-12", "FSpec-FR-725-AC-13")]
pub fn write_general_long_run_probability_certificate(
    document: &GeneralLongRunDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    write_role(document, limits, cancel, None)
}

#[implements("FR-920-AC-12", "FSpec-FR-725-AC-13")]
fn write_role(
    document: &GeneralLongRunDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    reset_roots: Option<usize>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut cx = Context {
        limits,
        cancel,
        meter,
        storage: &mut storage,
        reset_roots,
        reset_fair: !document.certificate.fairness.is_empty(),
    };
    let certificate = &document.certificate;
    if reset_roots.is_some()
        && (!certificate.components.is_empty() || document.conditional.is_some())
    {
        return Err(ProbabilityDocumentError::MalformedMember("components"));
    }
    if let Some(conditional) = &document.conditional {
        for (nonempty, member) in [
            (!certificate.components.is_empty(), "components"),
            (!document.ranking.is_empty(), "ranking"),
            (!document.policy.is_empty(), "policy"),
        ] {
            if nonempty {
                return Err(ProbabilityDocumentError::MalformedMember(member));
            }
        }
        if matches!(conditional, ProbabilityConditional::Vacuous) && !certificate.values.is_empty()
        {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
    }
    let mut size = std::mem::size_of::<Envelope>();
    for rows in std::iter::once(certificate.values.as_slice()).chain(
        certificate
            .components
            .iter()
            .map(|component| component.bias.as_slice()),
    ) {
        cx.rows(rows.len())?;
        for row in rows {
            check_scalar(&row.value, limits)?;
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
    }
    for key in certificate
        .predicate_states
        .iter()
        .chain(document.ranking.iter().map(|(key, _)| key))
        .chain(document.policy.iter().map(|row| &row.state))
        .chain(
            certificate
                .components
                .iter()
                .flat_map(|component| component.policy.iter().flatten().map(|row| &row.state)),
        )
    {
        size = size
            .saturating_add(key.as_bytes().len().saturating_mul(4))
            .saturating_add(128);
    }
    cx.reserve(size.saturating_mul(4))?;
    let mut fairness_rows = Vec::with_capacity(certificate.fairness.len());
    for record in &certificate.fairness {
        cx.work(1)?;
        let bytes =
            filament_canonical::to_vec(record, filament_canonical::Limits::new(limits.bytes))
                .map_err(|_| ProbabilityDocumentError::MalformedMember("fairness"))?;
        cx.reserve(bytes.len())?;
        fairness_rows.push(
            RawValue::from_string(
                String::from_utf8(bytes)
                    .map_err(|_| ProbabilityDocumentError::MalformedMember("fairness"))?,
            )
            .map_err(|_| ProbabilityDocumentError::MalformedMember("fairness"))?,
        );
    }
    cx.rows(certificate.components.len())?;
    let mut components = Vec::with_capacity(certificate.components.len());
    for component in &certificate.components {
        if component.zero_weight.is_some() {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        check_scalar(&component.value, limits)?;
        check_scalar(&component.gain, limits)?;
        components.push(long_run::Component {
            zero_weight: None,
            value: wire_ratio(&component.value, meter)?,
            gain: wire_ratio(&component.gain, meter)?,
            bias: wire_values(&component.bias, meter)?,
            policy: component
                .policy
                .as_deref()
                .map(|rows| wire_policy(rows, &mut cx))
                .transpose()?,
        });
    }
    let unit = serde_json::to_string(&(
        "declared",
        fsl_foundation::node_wire::WireNodeId(document.unit.clone()),
    ))
    .map_err(|_| ProbabilityDocumentError::Malformed)?;
    let conditional = document
        .conditional
        .as_ref()
        .map(|conditional| {
            map_parts(conditional.clone(), |part| {
                canonical_part(&part, &mut cx)?;
                RawValue::from_string(
                    String::from_utf8(part)
                        .map_err(|_| ProbabilityDocumentError::MalformedMember("conditional"))?,
                )
                .map_err(|_| ProbabilityDocumentError::MalformedMember("conditional"))
            })
        })
        .transpose()?;
    let flat = conditional.is_none() && reset_roots.is_none();
    let wire = Envelope {
        identity: WireIdentity {
            node_id: RawValue::from_string(
                meter
                    .kernel(fsl_foundation::node_wire::node_key_to_text(
                        certificate.identity.node(),
                        meter.bounds(),
                        meter.storage(),
                    ))?
                    .as_str()
                    .to_owned(),
            )
            .map_err(|_| ProbabilityDocumentError::Malformed)?,
            model: certificate
                .identity
                .model()
                .map(|model| model.as_str().to_owned()),
            ordinal: certificate.identity.ordinal(),
        },
        objective: Objective {
            profile: TIMED_PROFILE.into(),
            optimization: certificate.optimization.as_str().into(),
            fairness: fairness_rows,
            predicate_states: certificate
                .predicate_states
                .iter()
                .map(|key| URL_SAFE_NO_PAD.encode(key.as_bytes()))
                .collect(),
            timed: Timed {
                route: "region".into(),
                unit: RawValue::from_string(unit)
                    .map_err(|_| ProbabilityDocumentError::Malformed)?,
                scale: document.scale.to_string(),
                form: "delay-weighted-long-run".into(),
                semantics: "directional-limits/v1".into(),
                reading: document.reading,
                projection: "region-corner-envelope/v1".into(),
            },
        },
        kind: if reset_roots.is_some() {
            "exact"
        } else if flat {
            "long-run"
        } else {
            "conditional"
        }
        .into(),
        values: wire_values(&certificate.values, meter)?,
        ranking: (flat || reset_roots.is_some()).then(|| {
            document
                .ranking
                .iter()
                .map(|(state, rank)| WireRank {
                    state: URL_SAFE_NO_PAD.encode(state.as_bytes()),
                    rank: *rank,
                })
                .collect()
        }),
        policy: if reset_roots.is_some() {
            Some(reset::wire_policy(&document.policy, &mut cx)?)
        } else if flat {
            Some(wire_policy(&document.policy, &mut cx)?)
        } else {
            None
        },
        components: flat.then_some(components),
        realization: flat.then_some(Realization::CornerLimit),
        conditional,
    };
    let bytes = canonical(&wire, limits.bytes)?;
    read_role(
        &bytes,
        limits,
        cancel,
        cx.meter,
        cx.storage,
        reset_roots,
        |_, _, _, _, _| Ok(()),
    )?;
    Ok(bytes)
}

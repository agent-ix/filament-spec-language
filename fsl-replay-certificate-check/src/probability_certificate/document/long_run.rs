// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent gain–bias checking of the closed DTMC long-run profiles.

use super::refutation::untimed;
use super::*;
use crate::probability_certificate::{copy_bound, negative, positive};
use filament_canonical::{Encode, Error, Sink, Writer};
use ix_trace_rs::implements;
use std::cell::RefCell;

mod general;
pub(super) use general::{approximation_rate_bound, positive_core_elapsed};

/// Actual long-run checking phase entered under the caller's control.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LongRunProbabilityPhase {
    /// Canonical document admission.
    Admission,
    /// Complete model/product key encoding.
    Key,
    /// Checked state predicate evaluation.
    Predicate,
    /// Qualified workload expansion.
    Workload,
    /// Checked named weight and selected unit resolution.
    Unit,
    /// Actual outgoing draw, before reading its checked weight magnitude.
    Weight,
    /// Positive-support component traversal.
    Components,
    /// Supplied versus independent membership comparison.
    Membership,
    /// Exact rational sums and equations.
    Arithmetic,
}

const PROFILE: &str = "filament.probability-objective/dtmc-long-run/v1";
const WEIGHTED_PROFILE: &str = "filament.probability-objective/dtmc-weighted-long-run/v1";
mod ordinary_choice;
mod zero_weight;
#[derive(Clone, Copy, Eq, PartialEq)]
enum PolicyWire {
    Native,
    Weighted,
}

/// Candidate evidence for one complete recurrent component.
#[derive(Debug, Eq, PartialEq)]
pub struct LongRunProbabilityComponent {
    /// Long-run fraction, or the positive-denominator optimum in a mixed weighted MEC.
    pub value: Rational,
    /// Centered gain zero for weighted every-scheduler evidence; otherwise `value`.
    pub gain: Rational,
    /// Signed biases in strictly ascending complete-key order. Unweighted and
    /// workload evidence normalizes the first bias to zero.
    pub bias: Vec<ExactProbabilityValue>,
    /// The component's policy: present exactly under `minimum` or `maximum`,
    /// with one row per state of the component in ascending key order (FR-412
    /// "Long-run certificate wire shape and witnesses").
    pub policy: Option<Vec<LongRunPolicyRow>>,
    /// Independent unweighted bound and one attaining zero subcomponent.
    pub zero_weight: Option<LongRunClassPair>,
}

/// Scalar evidence over the independently rebuilt zero-weight subcomponents.
#[derive(Debug, Eq, PartialEq)]
pub struct LongRunClassPair {
    /// The extremal unweighted fraction of the zero subcomponents.
    pub value: Rational,
    /// Gain of the centered reward, exactly zero.
    pub gain: Rational,
    /// One signed row per state in their exact union, in complete-key order.
    pub bias: Vec<ExactProbabilityValue>,
    /// An attaining policy covering exactly one zero subcomponent.
    pub policy: Vec<LongRunPolicyRow>,
}

/// One state's action in a component's policy.
#[derive(Debug, Eq, PartialEq)]
pub struct LongRunPolicyRow {
    /// The complete product key of the state.
    pub state: ProbabilityProductKey,
    /// The action the state takes: its scheduled identity, or a terminal
    /// stutter at a state with no action, or the original-root reset in a reset role.
    pub choice: LongRunPolicyChoice,
}

/// A deterministic or randomized stationary choice for a component or reset role.
/// `ProductAction::Reset` is admitted only by the contextual reset-role codec.
#[derive(Debug, Eq, PartialEq)]
pub enum LongRunPolicyChoice {
    /// One product action with probability one.
    Deterministic(crate::ProductAction),
    /// Two or more distinct product actions with exact positive probabilities.
    Randomized(Vec<(crate::ProductAction, Rational)>),
}

/// The scheduler optimisation a long-run document is written for (FR-412
/// "Long-run certificate wire shape and witnesses").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LongRunOptimization {
    /// `under W`: the workload's single chain.
    Workload,
    /// `under every scheduler` with a `>=` bound.
    Minimum,
    /// `under every scheduler` with a `<=` bound.
    Maximum,
    /// A General delay-weighted workload with residual minimum choices.
    WorkloadMinimum,
    /// A General delay-weighted workload with residual maximum choices.
    WorkloadMaximum,
}

impl LongRunOptimization {
    #[implements("FR-920-AC-12", "FSpec-FR-725-AC-13")]
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::Workload => "workload",
            Self::Minimum => "minimum",
            Self::Maximum => "maximum",
            Self::WorkloadMinimum => "workload-minimum",
            Self::WorkloadMaximum => "workload-maximum",
        }
    }

    fn of(scheduler: &ProbScheduler, bound: &Bound) -> Self {
        match (scheduler, bound) {
            (ProbScheduler::Workload(_), _) => Self::Workload,
            (ProbScheduler::Every, Bound::AtLeast(_)) => Self::Minimum,
            (ProbScheduler::Every, Bound::AtMost(_)) => Self::Maximum,
        }
    }
}

/// Canonical long-run document; construction alone grants no acceptance.
#[derive(Debug, Eq, PartialEq)]
pub struct LongRunProbabilityDocument {
    /// Structural checked claim identity.
    pub identity: ObligationIdentity,
    /// The scheduler optimisation the document is written for.
    pub optimization: LongRunOptimization,
    /// The claim's fairness set, empty unless `optimization` is not `Workload`.
    pub fairness: Vec<super::fairness::Record>,
    /// Exact reachable keys where the independently checked predicate holds.
    pub predicate_states: Vec<ProbabilityProductKey>,
    /// Exact long-run values on the whole original reachable graph.
    pub values: Vec<ExactProbabilityValue>,
    /// Every bottom component, ordered by its first complete bias key.
    pub components: Vec<LongRunProbabilityComponent>,
}

/// Weighted long-run evidence, retaining the original unweighted row representation.
#[derive(Debug, Eq, PartialEq)]
pub struct WeightedLongRunProbabilityDocument {
    /// Common identity, predicate, values and recurrent-component evidence.
    pub certificate: LongRunProbabilityDocument,
    /// Actual checked weight identity and selected magnitude unit.
    pub weight: ProbabilityRewardObjective,
}

struct Decoded {
    document: LongRunProbabilityDocument,
    weight: Option<ProbabilityRewardObjective>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WeightedObjective {
    profile: String,
    predicate_states: Vec<String>,
    weight: (Box<serde_json::value::RawValue>, String),
    unit: Box<serde_json::value::RawValue>,
    optimization: String,
    fairness: Vec<Box<serde_json::value::RawValue>>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Objective {
    profile: String,
    predicate_states: Vec<String>,
    optimization: String,
    fairness: Vec<Box<serde_json::value::RawValue>>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Component {
    pub(super) value: WireRational,
    pub(super) gain: WireRational,
    pub(super) bias: Vec<WireValue>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) policy: Option<Vec<WirePolicy>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) zero_weight: Option<WireClassPair>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct WireClassPair {
    value: WireRational,
    gain: WireRational,
    bias: Vec<WireValue>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    policy: Option<Vec<WirePolicy>>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct WirePolicy {
    pub(super) state: String,
    pub(super) choice: Box<serde_json::value::RawValue>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Document<O = Objective> {
    identity: WireIdentity,
    objective: O,
    kind: String,
    values: Vec<WireValue>,
    components: Vec<Component>,
}

pub(super) fn is_profile(profile: &str) -> bool {
    matches!(profile, PROFILE | WEIGHTED_PROFILE)
}

pub(super) fn certificate_identity(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ObligationIdentity, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check);
    Ok(read(bytes, &mut cx)?.document.identity)
}

/// Read canonical long-run bytes without trusting their component partition.
pub fn read_long_run_probability_certificate(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<LongRunProbabilityDocument, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check);
    let decoded = read(bytes, &mut cx)?;
    if decoded.weight.is_some() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    Ok(decoded.document)
}

/// Read the strict weighted objective without trusting component evidence.
pub fn read_weighted_long_run_probability_certificate(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<WeightedLongRunProbabilityDocument, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check);
    let decoded = read(bytes, &mut cx)?;
    Ok(WeightedLongRunProbabilityDocument {
        certificate: decoded.document,
        weight: decoded
            .weight
            .ok_or(ProbabilityDocumentError::Unsupported)?,
    })
}

#[ix_trace_rs::string_edge]
#[implements("FR-201-AC-92")]
fn read(bytes: &[u8], cx: &mut Context<'_, '_>) -> Result<Decoded, ProbabilityDocumentError> {
    #[cfg(feature = "test-support")]
    cx.phase(LongRunProbabilityPhase::Admission)?;
    if profile_dispatch(bytes, cx.limits, cx.cancel)? != ProfileDispatch::LongRun {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    // Account wire strings, parsed rows and decoded key storage before serde growth.
    cx.reserve(bytes.len().saturating_mul(16))?;
    cx.work(bytes.len() as u64)?;
    let parsed = filament_canonical::read_bounded(bytes, cx.limits.bytes, cx.limits.storage_bytes)
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    admit_members(parsed.root(), cx)?;
    let weighted = matches!(
        parsed
            .root()
            .get("objective")
            .and_then(|o| o.get("profile"))
            .map(|p| p.node()),
        Some(filament_canonical::Node::String(WEIGHTED_PROFILE))
    );
    cx.policy_wire = if weighted {
        PolicyWire::Weighted
    } else {
        PolicyWire::Native
    };
    drop(parsed);
    let (wire, weight) = if weighted {
        let wire: Document<WeightedObjective> =
            serde_json::from_slice(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
        if canonical(&wire, cx.limits.bytes)? != bytes {
            return Err(ProbabilityDocumentError::Noncanonical);
        }
        let weight = ProbabilityRewardObjective {
            model: cx
                .meter
                .kernel(fsl_foundation::node_wire::node_key_from_text(
                    wire.objective.weight.0.get(),
                    cx.meter.bounds(),
                    cx.meter.storage(),
                ))?,
            name: cx.meter.kernel(filament_exact::Identifier::construct(
                wire.objective.weight.1,
                cx.meter.bounds(),
                cx.meter.storage(),
            ))?,
            unit: unit::read(
                wire.objective.unit.get().as_bytes(),
                cx.limits,
                cx.cancel,
                cx.meter,
            )?,
        };
        (
            Document {
                identity: wire.identity,
                objective: Objective {
                    profile: wire.objective.profile,
                    predicate_states: wire.objective.predicate_states,
                    optimization: wire.objective.optimization,
                    fairness: wire.objective.fairness,
                },
                kind: wire.kind,
                values: wire.values,
                components: wire.components,
            },
            Some(weight),
        )
    } else {
        let wire: Document =
            serde_json::from_slice(bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
        if canonical(&wire, cx.limits.bytes)? != bytes {
            return Err(ProbabilityDocumentError::Noncanonical);
        }
        (wire, None)
    };
    if wire.kind != "long-run"
        || !matches!(wire.objective.profile.as_str(), PROFILE | WEIGHTED_PROFILE)
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let optimization = match wire.objective.optimization.as_str() {
        "workload" => LongRunOptimization::Workload,
        "minimum" => LongRunOptimization::Minimum,
        "maximum" => LongRunOptimization::Maximum,
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    // A fairness set belongs to `every scheduler`, and to the unweighted form.
    if !wire.objective.fairness.is_empty()
        && (optimization == LongRunOptimization::Workload || weight.is_some())
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let fairness = super::fairness::read(
        &wire.objective.fairness,
        cx.limits,
        cx.cancel,
        cx.meter,
        &mut cx.storage,
    )?;
    cx.rows(wire.values.len())?;
    cx.rows(wire.objective.predicate_states.len())?;
    cx.rows(wire.components.len())?;
    let mut total = 0usize;
    for component in &wire.components {
        total = total.saturating_add(component.bias.len());
        if let Some(pair) = &component.zero_weight {
            total = total.saturating_add(pair.bias.len());
        }
    }
    cx.rows(total)?;
    let node = cx
        .meter
        .kernel(fsl_foundation::node_wire::node_key_from_text(
            wire.identity.node_id.get(),
            cx.meter.bounds(),
            cx.meter.storage(),
        ))?;
    let identity = ObligationIdentity::new(
        node,
        wire.identity.model.map(crate::ModelIdentity::new),
        wire.identity.ordinal,
    );
    let predicate_states = ordered(
        wire.objective
            .predicate_states
            .iter()
            .map(|key| decode_key(key, cx.limits))
            .collect::<Result<Vec<_>, _>>()?,
    )?;
    let values = read_rows(wire.values, true, cx)?;
    let mut components = Vec::new();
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
        let bias = read_rows(component.bias, false, cx)?;
        if bias.is_empty()
            || components
                .last()
                .is_some_and(|previous: &LongRunProbabilityComponent| {
                    previous.bias[0].state >= bias[0].state
                })
        {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        // Whether `policy` is present exactly under `minimum` or `maximum`
        // (FR-412) is decided against the checked claim, after its objective.
        let policy = match component.policy {
            None => None,
            Some(rows) => {
                cx.rows(rows.len())?;
                let mut policy: Vec<LongRunPolicyRow> = Vec::new();
                for row in rows {
                    cx.work(1)?;
                    let state = decode_key(&row.state, cx.limits)?;
                    // A duplicated or unordered row is not a policy.
                    if policy.last().is_some_and(|last| last.state >= state) {
                        return Err(ProbabilityDocumentError::MalformedMember("policy"));
                    }
                    let choice = parse_long_run_policy_choice(row.choice.get(), cx)?;
                    policy.push(LongRunPolicyRow { state, choice });
                }
                Some(policy)
            }
        };
        let zero_weight = component
            .zero_weight
            .map(|pair| zero_weight::read_pair(pair, cx))
            .transpose()?;
        if zero_weight.is_some()
            && (weight.is_none() || optimization == LongRunOptimization::Workload)
        {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        components.push(LongRunProbabilityComponent {
            value,
            gain,
            bias,
            policy,
            zero_weight,
        });
    }
    Ok(Decoded {
        document: LongRunProbabilityDocument {
            identity,
            optimization,
            fairness,
            predicate_states,
            values,
            components,
        },
        weight,
    })
}

// Keep structural rejection loci separate from JSON and scalar syntax errors.
#[implements("FR-201-AC-92")]
fn admit_members(
    root: filament_canonical::NodeRef<'_>,
    cx: &mut Context<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    fn rows(
        node: Option<filament_canonical::NodeRef<'_>>,
        member: &'static str,
        cx: &mut Context<'_, '_>,
    ) -> Result<(), ProbabilityDocumentError> {
        let Some(filament_canonical::Node::Array(rows)) = node.map(|node| node.node()) else {
            return Err(ProbabilityDocumentError::MalformedMember(member));
        };
        for row in rows {
            cx.work(1)?;
            if row.get("state").is_none() || row.get("value").is_none() {
                return Err(ProbabilityDocumentError::MalformedMember(member));
            }
        }
        Ok(())
    }
    rows(root.get("values"), "values", cx)?;
    let components = root
        .get("components")
        .ok_or(ProbabilityDocumentError::MissingMember("components"))?;
    let filament_canonical::Node::Array(components) = components.node() else {
        return Err(ProbabilityDocumentError::MalformedMember("components"));
    };
    for component in components {
        cx.work(1)?;
        if component.get("value").is_none() || component.get("gain").is_none() {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        rows(component.get("bias"), "components", cx)?;
        if let Some(pair) = component.get("zero_weight") {
            if pair.get("value").is_none() || pair.get("gain").is_none() {
                return Err(ProbabilityDocumentError::MalformedMember("components"));
            }
            rows(pair.get("bias"), "components", cx)?;
            let Some(policy) = pair.get("policy") else {
                return Err(ProbabilityDocumentError::MalformedMember("policy"));
            };
            let filament_canonical::Node::Array(policy) = policy.node() else {
                return Err(ProbabilityDocumentError::MalformedMember("policy"));
            };
            for row in policy {
                cx.work(1)?;
                if row.get("state").is_none() || row.get("choice").is_none() {
                    return Err(ProbabilityDocumentError::MalformedMember("policy"));
                }
            }
        }
    }
    Ok(())
}

fn read_rows(
    rows: Vec<WireValue>,
    probability: bool,
    cx: &mut Context<'_, '_>,
) -> Result<Vec<ExactProbabilityValue>, ProbabilityDocumentError> {
    let mut values = Vec::new();
    for row in rows {
        cx.work(1)?;
        let state = decode_key(&row.state, cx.limits)?;
        if values
            .last()
            .is_some_and(|previous: &ExactProbabilityValue| previous.state >= state)
        {
            return Err(ProbabilityDocumentError::MalformedMember(if probability {
                "values"
            } else {
                "components"
            }));
        }
        let value = ratio_checked(
            row.value,
            cx.limits.scalar_bits,
            cx.meter,
            cx.cancel,
            probability,
        )?;
        values.push(ExactProbabilityValue { state, value });
    }
    Ok(values)
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-412-AC-29", "FSpec-FR-412-AC-30")]
fn parse_long_run_policy_choice(
    bytes: &str,
    cx: &mut Context<'_, '_>,
) -> Result<LongRunPolicyChoice, ProbabilityDocumentError> {
    let choice = match cx.policy_wire {
        PolicyWire::Weighted => ordinary_choice::read(bytes.as_bytes(), cx)?,
        PolicyWire::Native => read_scheduler_choice(
            bytes.as_bytes(),
            cx.limits,
            cx.cancel,
            (cx.meter, &mut cx.storage),
        )?,
    };
    Ok(match choice {
        super::super::ProbabilisticSchedulerChoice::Deterministic(action) => {
            LongRunPolicyChoice::Deterministic(action)
        }
        super::super::ProbabilisticSchedulerChoice::Randomized(distribution) => {
            LongRunPolicyChoice::Randomized(distribution)
        }
    })
}

struct Events<'a> {
    document: &'a LongRunProbabilityDocument,
    weight: Option<&'a ProbabilityRewardObjective>,
    text: writer::Text<'a>,
    /// Each component's policy choices as canonical documents, in row order.
    choices: Vec<Vec<filament_canonical::Document>>,
}

/// An owned copy of a randomized choice, under the check's bounds.
pub(super) fn copy_distribution(
    distribution: &[(crate::ProductAction, Rational)],
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<(crate::ProductAction, Rational)>, ProbabilityDocumentError> {
    let mut copy = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut copy,
        distribution.len(),
        meter,
    ))?;
    for (action, probability) in distribution {
        copy.push((action.clone(), meter.copy(probability)?));
    }
    Ok(copy)
}

/// An owned copy of a policy choice, under the check's bounds.
pub(super) fn copy_choice(
    choice: &LongRunPolicyChoice,
    meter: &ProbabilityCheck<'_>,
) -> Result<LongRunPolicyChoice, ProbabilityDocumentError> {
    Ok(match choice {
        LongRunPolicyChoice::Deterministic(action) => {
            LongRunPolicyChoice::Deterministic(action.clone())
        }
        LongRunPolicyChoice::Randomized(distribution) => {
            LongRunPolicyChoice::Randomized(copy_distribution(distribution, meter)?)
        }
    })
}

/// Every policy choice of `document` as a canonical document, ready to embed.
#[implements("FSpec-FR-412-AC-29", "FSpec-FR-412-AC-30")]
fn policy_choices(
    document: &LongRunProbabilityDocument,
    policy_wire: PolicyWire,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<Vec<filament_canonical::Document>>, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let check = ProbabilityCheck::start(&own_bounds);
    let mut all = Vec::new();
    for component in &document.components {
        let mut rows = Vec::new();
        for row in component
            .policy
            .iter()
            .flatten()
            .chain(component.zero_weight.iter().flat_map(|pair| &pair.policy))
        {
            let choice = match &row.choice {
                LongRunPolicyChoice::Deterministic(action) => {
                    super::super::ProbabilisticSchedulerChoice::Deterministic(action.clone())
                }
                LongRunPolicyChoice::Randomized(distribution) => {
                    super::super::ProbabilisticSchedulerChoice::Randomized(copy_distribution(
                        distribution,
                        &check,
                    )?)
                }
            };
            let bytes = match policy_wire {
                PolicyWire::Weighted => ordinary_choice::write(&choice, limits, cancel)?,
                PolicyWire::Native => write_scheduler_choice(&choice, limits, cancel)?,
            };
            rows.push(
                filament_canonical::read_bounded(&bytes, limits.bytes, limits.storage_bytes)
                    .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?,
            );
        }
        all.push(rows);
    }
    Ok(all)
}
impl Events<'_> {
    fn ratio<S: Sink + ?Sized>(
        &self,
        value: &Rational,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("denominator")?;
        self.text.integer(value.denominator(), writer)?;
        writer.name("numerator")?;
        self.text.integer(value.numerator(), writer)?;
        writer.end_object()
    }
    fn rows<S: Sink + ?Sized>(
        &self,
        rows: &[ExactProbabilityValue],
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error> {
        writer.begin_array()?;
        for row in rows {
            self.text.poll()?;
            writer.begin_object()?;
            writer.name("state")?;
            self.text.key(&row.state, writer, false)?;
            writer.name("value")?;
            self.ratio(&row.value, writer)?;
            writer.end_object()?;
        }
        writer.end_array()
    }
}
impl Encode for Events<'_> {
    #[implements("FR-201-AC-92")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        self.text.poll()?;
        // Members are written in RFC 8785 order: the writer is in-order.
        writer.begin_object()?;
        writer.name("components")?;
        writer.begin_array()?;
        for (index, component) in self.document.components.iter().enumerate() {
            writer.begin_object()?;
            writer.name("bias")?;
            self.rows(&component.bias, writer)?;
            writer.name("gain")?;
            self.ratio(&component.gain, writer)?;
            if let (Some(policy), Some(choices)) = (&component.policy, self.choices.get(index)) {
                writer.name("policy")?;
                writer.begin_array()?;
                for (row, choice) in policy.iter().zip(choices) {
                    self.text.poll()?;
                    writer.begin_object()?;
                    writer.name("choice")?;
                    choice.root().encode_into(writer)?;
                    writer.name("state")?;
                    self.text.key(&row.state, writer, false)?;
                    writer.end_object()?;
                }
                writer.end_array()?;
            }
            writer.name("value")?;
            self.ratio(&component.value, writer)?;
            if let Some(pair) = &component.zero_weight {
                writer.name("zero_weight")?;
                writer.begin_object()?;
                writer.name("bias")?;
                self.rows(&pair.bias, writer)?;
                writer.name("gain")?;
                self.ratio(&pair.gain, writer)?;
                writer.name("policy")?;
                writer.begin_array()?;
                let offset = component.policy.as_ref().map_or(0, Vec::len);
                for (row, choice) in pair
                    .policy
                    .iter()
                    .zip(self.choices[index].iter().skip(offset))
                {
                    self.text.poll()?;
                    writer.begin_object()?;
                    writer.name("choice")?;
                    choice.root().encode_into(writer)?;
                    writer.name("state")?;
                    self.text.key(&row.state, writer, false)?;
                    writer.end_object()?;
                }
                writer.end_array()?;
                writer.name("value")?;
                self.ratio(&pair.value, writer)?;
                writer.end_object()?;
            }
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.name("identity")?;
        writer.begin_object()?;
        writer.name("model")?;
        match self.document.identity.model() {
            Some(model) => writer.string(model.as_str())?,
            None => writer.null()?,
        }
        writer.name("node_id")?;
        fsl_foundation::node_wire::encode_node_key(self.document.identity.node(), writer)?;
        writer.name("ordinal")?;
        writer.integer(i128::from(self.document.identity.ordinal()))?;
        writer.end_object()?;
        writer.name("kind")?;
        writer.string("long-run")?;
        writer.name("objective")?;
        writer.begin_object()?;
        writer.name("fairness")?;
        writer.begin_array()?;
        for record in &self.document.fairness {
            self.text.poll()?;
            record.encode_into(writer)?;
        }
        writer.end_array()?;
        writer.name("optimization")?;
        writer.string(self.document.optimization.as_str())?;
        writer.name("predicate_states")?;
        writer.begin_array()?;
        for (index, key) in self.document.predicate_states.iter().enumerate() {
            self.text.key(key, writer, index != 0)?;
        }
        writer.end_array()?;
        writer.name("profile")?;
        writer.string(if self.weight.is_some() {
            WEIGHTED_PROFILE
        } else {
            PROFILE
        })?;
        if let Some(weight) = self.weight {
            writer.name("unit")?;
            self.text.unit(weight.unit.as_ref(), writer)?;
            writer.name("weight")?;
            writer.begin_array()?;
            fsl_foundation::node_wire::encode_node_key(&weight.model, writer)?;
            writer.string(weight.name.as_str())?;
            writer.end_array()?;
        }
        writer.end_object()?;
        writer.name("values")?;
        self.rows(&self.document.values, writer)?;
        writer.end_object()
    }
}

/// Write only the canonical, structurally admitted long-run representation.
#[implements("FR-920-AC-12", "FSpec-FR-725-AC-13")]
pub fn write_long_run_probability_certificate(
    document: &LongRunProbabilityDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    if matches!(
        document.optimization,
        LongRunOptimization::WorkloadMinimum | LongRunOptimization::WorkloadMaximum
    ) {
        return Err(ProbabilityDocumentError::OptimizationMismatch);
    }
    poll(cancel)?;
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let events = Events {
        document,
        weight: None,
        text: writer::Text::new(
            limits,
            cancel,
            own_check.bounds(),
            own_check.storage().clone(),
        ),
        choices: policy_choices(document, PolicyWire::Native, limits, cancel)?,
    };
    let admission = RefCell::new(writer::Admission::new(limits.storage_bytes, cancel));
    let result = writer::encode_reserved(&events, limits.bytes, &admission);
    if let Some(error) = events.text.take_stop() {
        return Err(error);
    }
    let bytes = result?;
    read_long_run_probability_certificate(&bytes, limits, cancel)?;
    Ok(bytes)
}

/// Write a canonical weighted long-run document; construction grants no verdict.
#[implements("FR-920-AC-12", "FSpec-FR-725-AC-13")]
pub fn write_weighted_long_run_probability_certificate(
    document: &WeightedLongRunProbabilityDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    if matches!(
        document.certificate.optimization,
        LongRunOptimization::WorkloadMinimum | LongRunOptimization::WorkloadMaximum
    ) {
        return Err(ProbabilityDocumentError::OptimizationMismatch);
    }
    poll(cancel)?;
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let events = Events {
        document: &document.certificate,
        weight: Some(&document.weight),
        text: writer::Text::new(
            limits,
            cancel,
            own_check.bounds(),
            own_check.storage().clone(),
        ),
        choices: policy_choices(&document.certificate, PolicyWire::Weighted, limits, cancel)?,
    };
    let admission = RefCell::new(writer::Admission::new(limits.storage_bytes, cancel));
    let result = writer::encode_reserved(&events, limits.bytes, &admission);
    if let Some(error) = events.text.take_stop() {
        return Err(error);
    }
    let bytes = result?;
    read_weighted_long_run_probability_certificate(&bytes, limits, cancel)?;
    Ok(bytes)
}

struct Subject {
    graph: CheckerGraph,
    optimization: LongRunOptimization,
    /// The claim's fairness set as canonical records, and as checked constraints.
    fairness: Vec<super::fairness::Record>,
    constraints: Vec<filament_semantic_value::fairness::FairnessConstraint>,
    reference: Option<ObjectReference>,
    bound: Bound,
    weight: Option<ProbabilityRewardObjective>,
    weights: BTreeMap<ProbabilityProductKey, Rational>,
    /// Per-action expected reward magnitudes for the every-scheduler objective.
    action_weights: BTreeMap<ProbabilityProductKey, Vec<Rational>>,
}

struct Context<'a, 'c> {
    policy_wire: PolicyWire,
    ordinary_operations: Option<crate::written_operation::OperationIdentities>,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
    storage: u64,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    /// The initial state a witness names, in the counterexample role: the
    /// chain starts there, and its value is compared strictly against the
    /// failing side of the bound.
    witness_root: Option<ProbabilityProductKey>,
    /// The chain is the one a scheduler witness induces over every scheduler.
    scheduled: bool,
    #[cfg(feature = "test-support")]
    observe: Option<&'a mut dyn FnMut(LongRunProbabilityPhase)>,
}
impl<'a, 'c> Context<'a, 'c> {
    fn new(
        limits: ProbabilityDocumentLimits,
        cancel: &'a Cancel,
        meter: &'a ProbabilityCheck<'c>,
    ) -> Self {
        Self {
            policy_wire: PolicyWire::Native,
            ordinary_operations: None,
            limits,
            cancel,
            meter,
            storage: 0,
            identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
            witness_root: None,
            scheduled: false,
            #[cfg(feature = "test-support")]
            observe: None,
        }
    }
    #[cfg(feature = "test-support")]
    fn phase(&mut self, phase: LongRunProbabilityPhase) -> Result<(), ProbabilityDocumentError> {
        if let Some(observe) = self.observe.as_mut() {
            observe(phase);
        }
        poll(self.cancel)
    }
    fn rows(&self, n: usize) -> Result<(), ProbabilityDocumentError> {
        if n > self.limits.states {
            return Err(exceeded(
                ProbabilityDocumentLimit::States,
                self.limits.states as u64,
                n as u64,
            ));
        }
        Ok(())
    }
    fn reserve(&mut self, bytes: usize) -> Result<(), ProbabilityDocumentError> {
        poll(self.cancel)?;
        let actual = self.storage.saturating_add(bytes as u64);
        if actual > self.limits.storage_bytes {
            return Err(exceeded(
                ProbabilityDocumentLimit::StorageBytes,
                self.limits.storage_bytes,
                actual,
            ));
        }
        self.storage = actual;
        Ok(())
    }
    fn work(&mut self, n: u64) -> Result<(), ProbabilityDocumentError> {
        poll(self.cancel)?;
        for _ in 0..n {
            self.meter.visit()?;
        }
        Ok(())
    }
    /// Every enabled action of `state` as one distribution each, under the
    /// document's meter and storage.
    fn distributions(
        &mut self,
        system: &ModelSystem<'_>,
        state: &ModelSimState,
    ) -> Result<Vec<super::super::ModelDistribution>, ProbabilityDocumentError> {
        let mut admission = ProbabilityKeyAdmission::new(
            self.meter,
            &mut self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        super::super::model_distributions_with_budget(
            system,
            state,
            None,
            self.identity,
            &mut admission,
            self.cancel,
        )
    }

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

    fn arithmetic(
        &mut self,
        operation: filament_exact::RationalArithmetic<'_>,
    ) -> Result<Rational, ProbabilityDocumentError> {
        #[cfg(feature = "test-support")]
        self.phase(LongRunProbabilityPhase::Arithmetic)?;
        let value = arithmetic(operation, self.meter, self.cancel)?;
        check_scalar(&value, self.limits)?;
        Ok(value)
    }
}

#[implements("FR-199-AC-6")]
fn subject(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    cx: &mut Context<'_, '_>,
) -> Result<Subject, ProbabilityDocumentError> {
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, item, cx.cancel)?;
    let ProbForm::LongRunFraction {
        bound,
        predicate,
        weight,
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    if !matches!(
        fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity()),
        Some(
            filament_checked::model::temporal::TemporalProfile::InfiniteTrace
                | filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
        )
    ) || !untimed(system, claim, cx.meter)?
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let binding = claim_binding(system, claim, cx.meter.bounds(), cx.meter.storage())?;
    let reference = binding.as_ref().map(|b| &b.reference);
    // `None` is `under every scheduler`: the graph keeps every action as a choice.
    let workload = claim_workload(system, claim)?;
    let optimization = LongRunOptimization::of(claim.scheduler(), bound);
    let fairness = if claim.fairness().is_empty() {
        Vec::new()
    } else {
        super::fairness::records(
            system,
            claim,
            cx.limits,
            cx.cancel,
            cx.meter,
            &mut cx.storage,
            &super::fairness::Control::new(cx.cancel),
        )?
    };
    let limits = cx.limits;
    let cancel = cx.cancel;
    let identity = cx.identity;
    let objective = match weight {
        // FR-186 delay weighting reads a timed subject, which the guard above
        // already refused: this certificate covers untimed workloads only.
        Some(filament_checked::model::probabilistic::Weighting::Delay) => {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        Some(filament_checked::model::probabilistic::Weighting::Reward(name)) => {
            #[cfg(feature = "test-support")]
            cx.phase(LongRunProbabilityPhase::Unit)?;
            cx.work(1)?;
            Some(super::super::reward::objective(
                system,
                claim,
                name,
                limits,
                cancel,
                &mut cx.storage,
                cx.meter,
            )?)
        }
        None => None,
    };
    if workload.is_none() && objective.is_some() && !claim.fairness().is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let mut weights = BTreeMap::new();
    let mut action_weights = BTreeMap::new();
    let mut remaining_weight_edges = limits.edges;
    let cx = RefCell::new(cx);
    let stopped = RefCell::new(None);
    let meter = cx.borrow().meter;
    let key_of = |state: &ModelSimState| {
        let encoded = (|| {
            #[cfg(feature = "test-support")]
            cx.borrow_mut().phase(LongRunProbabilityPhase::Key)?;
            cx.borrow_mut().work(1)?;
            cx.borrow_mut().model(|budget| {
                use fsl_eval::simulation::model::ModelKeyExpansionError as Error;
                let bytes = system
                    .state_key_bytes_with_budget(state, identity, budget)
                    .map_err(Error::Key)?;
                model_product_key_with_budget(reference, &bytes, identity, budget)
                    .map_err(Error::Key)
            })
        })();
        encoded.map_err(|error| {
            *stopped.borrow_mut() = Some(error);
            ExactProbabilityGraphError::ExpansionRefused
        })
    };
    let mut predicate_keys = BTreeSet::new();
    let mut issue = None;
    let graph = enumerate_model_graph_with_distributions(
        system,
        None::<&filament_checked::model::probabilistic::CheckedPredicate>,
        reference,
        limits.states,
        limits.edges,
        cancel,
        meter,
        false,
        &key_of,
        &mut |bytes| {
            let result = {
                let mut context = cx.borrow_mut();
                context.reserve(bytes).and_then(|()| context.work(1))
            };
            result.map_err(|error| {
                *stopped.borrow_mut() = Some(error);
                ExactProbabilityGraphError::ExpansionRefused
            })
        },
        &mut |state, failure| {
            let evaluated = (|| {
                #[cfg(feature = "test-support")]
                cx.borrow_mut().phase(LongRunProbabilityPhase::Workload)?;
                let Some(workload) = workload else {
                    return cx.borrow_mut().distributions(system, state);
                };
                let steps = cx.borrow_mut().model(|budget| {
                    system.weighted_steps_with_budget(state, workload, identity, budget)
                })?;
                let steps = steps.map_err(|stop| {
                    failure(match stop {
                        fsl_eval::simulation::model::Unsteppable::NotMarkov(cause) => {
                            crate::ExactProbBuildIssue::NotMarkov(cause)
                        }
                        fsl_eval::simulation::model::Unsteppable::UndecidedSuccessor(_) => {
                            crate::ExactProbBuildIssue::UndecidedSuccessor
                        }
                    });
                    ProbabilityDocumentError::Graph(ExactProbabilityGraphError::ExpansionRefused)
                })?;
                if steps.iter().any(|step| {
                    matches!(
                        step.transition,
                        fsl_eval::simulation::model::TransitionId::Stutter
                    )
                }) {
                    if steps.len() == 1 {
                        return Ok(Vec::new());
                    }
                    return Err(ProbabilityDocumentError::Graph(
                        ExactProbabilityGraphError::UnsupportedDraw,
                    ));
                }
                Ok(vec![(
                    None,
                    steps
                        .into_iter()
                        .map(|step| (step.probability, step.post))
                        .collect(),
                )])
            })();
            evaluated.map_err(|error| {
                *stopped.borrow_mut() = Some(error);
                ExactProbabilityGraphError::ExpansionRefused
            })
        },
        &mut |key, state| {
            let evaluated = (|| {
                if let Some(objective) = &objective {
                    let mut context = cx.borrow_mut();
                    if let Some(workload) = workload {
                        let steps = context
                            .model(|budget| {
                                system.weighted_steps_with_budget(state, workload, identity, budget)
                            })?
                            .map_err(|stop| {
                                ProbabilityDocumentError::Build(Box::new(match stop {
                                    fsl_eval::simulation::model::Unsteppable::NotMarkov(cause) => {
                                        crate::ExactProbBuildIssue::NotMarkov(cause)
                                    }
                                    fsl_eval::simulation::model::Unsteppable::UndecidedSuccessor(
                                        _,
                                    ) => crate::ExactProbBuildIssue::UndecidedSuccessor,
                                }))
                            })?;
                        let mut total = context.meter.integer(0)?;
                        for step in steps {
                            context.work(1)?;
                            if matches!(
                                step.transition,
                                fsl_eval::simulation::model::TransitionId::Stutter
                            ) {
                                continue;
                            }
                            #[cfg(feature = "test-support")]
                            context.phase(LongRunProbabilityPhase::Weight)?;
                            let magnitude = {
                                let context = &mut **context;
                                super::super::reward::magnitude(
                                    &step.rewards,
                                    objective,
                                    limits,
                                    cancel,
                                    &mut context.storage,
                                    &mut remaining_weight_edges,
                                    context.meter,
                                )?
                            };
                            if step.probability.is_zero() {
                                continue;
                            }
                            let term = context.arithmetic(
                                filament_exact::RationalArithmetic::Multiply(
                                    &step.probability,
                                    &magnitude,
                                ),
                            )?;
                            total = context.arithmetic(filament_exact::RationalArithmetic::Add(
                                &total, &term,
                            ))?;
                        }
                        context.reserve(key.as_bytes().len().saturating_add(
                            std::mem::size_of::<(ProbabilityProductKey, Rational)>(),
                        ))?;
                        weights.insert(key.clone(), total);
                    } else {
                        let actions = context
                            .model(|budget| system.actions_with_budget(state, identity, budget))?;
                        let actions = actions.map_err(|_| {
                            ProbabilityDocumentError::Build(Box::new(
                                crate::ExactProbBuildIssue::UndecidedSuccessor,
                            ))
                        })?;
                        let mut action_values = Vec::with_capacity(actions.len());
                        for action in actions {
                            let mut total = context.meter.integer(0)?;
                            for draw in action.draws {
                                context.work(1)?;
                                #[cfg(feature = "test-support")]
                                context.phase(LongRunProbabilityPhase::Weight)?;
                                let magnitude = {
                                    let context = &mut **context;
                                    super::super::reward::magnitude(
                                        &draw.rewards,
                                        objective,
                                        limits,
                                        cancel,
                                        &mut context.storage,
                                        &mut remaining_weight_edges,
                                        context.meter,
                                    )?
                                };
                                let term = context.arithmetic(
                                    filament_exact::RationalArithmetic::Multiply(
                                        &draw.probability,
                                        &magnitude,
                                    ),
                                )?;
                                total = context.arithmetic(
                                    filament_exact::RationalArithmetic::Add(&total, &term),
                                )?;
                            }
                            action_values.push(total);
                        }
                        context.reserve(
                            key.as_bytes()
                                .len()
                                .saturating_add(std::mem::size_of::<(
                                    ProbabilityProductKey,
                                    Vec<Rational>,
                                )>())
                                .saturating_add(
                                    action_values
                                        .len()
                                        .saturating_mul(std::mem::size_of::<Rational>()),
                                ),
                        )?;
                        action_weights.insert(key.clone(), action_values);
                    }
                }
                #[cfg(feature = "test-support")]
                cx.borrow_mut().phase(LongRunProbabilityPhase::Predicate)?;
                cx.borrow_mut().work(1)?;
                let meter = cx.borrow().meter;
                let readings = system
                    .state_predicates(state, &[(predicate, reference)], &mut meter.ctx_mut())
                    .map_err(|stop| {
                        ProbabilityDocumentError::Build(Box::new(
                            crate::ExactProbBuildIssue::Expansion(stop),
                        ))
                    })?;
                poll(cancel)?;
                match readings
                    .into_iter()
                    .next()
                    .ok_or(ProbabilityDocumentError::Malformed)?
                {
                    fsl_eval::simulation::model::PredicateReading::True => {
                        cx.borrow_mut().reserve(
                            key.as_bytes()
                                .len()
                                .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
                        )?;
                        predicate_keys.insert(key.clone());
                    }
                    fsl_eval::simulation::model::PredicateReading::False => {}
                    fsl_eval::simulation::model::PredicateReading::Undefined { cause, .. } => {
                        return Err(ProbabilityDocumentError::UndefinedPredicate(cause));
                    }
                    fsl_eval::simulation::model::PredicateReading::Refused(outcome) => {
                        return Err(ProbabilityDocumentError::Build(Box::new(
                            crate::ExactProbBuildIssue::PredicateShared(outcome),
                        )));
                    }
                }
                Ok(())
            })();
            evaluated.map_err(|error| {
                *stopped.borrow_mut() = Some(error);
                ExactProbabilityGraphError::ExpansionRefused
            })
        },
        &mut |error| issue = Some(error),
    );
    if let Some(error) = stopped.borrow_mut().take() {
        let meter = cx.borrow().meter;
        return Err(error.retain_reference_output(system, meter.bounds(), meter.storage()));
    }
    if let Some(issue) = issue {
        let meter = cx.borrow().meter;
        return Err(
            ProbabilityDocumentError::Build(Box::new(issue)).retain_reference_output(
                system,
                meter.bounds(),
                meter.storage(),
            ),
        );
    }
    let mut graph = graph.map_err(|error| match error {
        ExactProbabilityGraphError::LimitReached => exceeded(
            ProbabilityDocumentLimit::States,
            limits.states as u64,
            (limits.states as u64).saturating_add(1),
        ),
        ExactProbabilityGraphError::EdgeLimitReached => exceeded(
            ProbabilityDocumentLimit::Edges,
            limits.edges as u64,
            (limits.edges as u64).saturating_add(1),
        ),
        other => other.into(),
    })?;
    for (key, state) in &mut graph.states {
        cx.borrow_mut().work(1)?;
        if predicate_keys.contains(key) {
            state.terminal = Some(true);
        }
    }
    let meter = cx.borrow().meter;
    Ok(Subject {
        graph,
        optimization,
        fairness,
        constraints: claim.fairness().to_vec(),
        reference: reference.cloned(),
        bound: copy_bound(bound, meter)?,
        weight: objective,
        weights,
        action_weights,
    })
}

#[implements("FR-203-AC-30")]
#[implements("FR-201-AC-2")]
pub(super) fn check(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    scope: super::DocumentCheckScope<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    scope.within(&own_bounds, |meter| {
        let mut cx = Context::new(limits, cancel, meter);
        check_with_context(system, claims, item, bytes, &mut cx)
    })
}

/// FR-202's counterexample role: every proof-side condition over the rebuilt
/// workload chain, then the strict refutation comparison instead of the
/// inclusive claim-side threshold. Acceptance means the claim is refuted.
///
/// Under `every scheduler` the chain is the one `scheduler` induces (FR-412
/// "Long-run certificate wire shape and witnesses"); under a workload it must
/// be empty.
#[implements("FR-203-AC-32")]
#[allow(clippy::too_many_arguments)]
#[implements("FR-202-AC-49")]
pub(in crate::probability_certificate) fn check_refutation(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    scheduler: &[(ProbabilityProductKey, LongRunPolicyChoice)],
    witness_root: &ProbabilityProductKey,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<LongRunRefutation, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut cx = Context::new(limits, cancel, meter);
        cx.witness_root = Some(witness_root.clone());
        check_scheduled(system, claims, item, bytes, scheduler, &mut cx)
    })
}

/// The outcome of checking long-run evidence in its counterexample role.
pub(in crate::probability_certificate) enum LongRunRefutation {
    /// The rebuilt chain's check, accepted or rejected.
    Checked(Box<ExactProbabilityCertificateCheck>),
    /// The scheduler is missing, extra or names no choice of the rebuilt graph.
    SchedulerRefused,
}

fn checked(check: ExactProbabilityCertificateCheck) -> LongRunRefutation {
    LongRunRefutation::Checked(Box::new(check))
}

/// Admit canonical long-run or weighted long-run bytes without checking them.
pub(in crate::probability_certificate) fn admit(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check);
    read(bytes, &mut cx).map(|_| ())
}

/// Check with a phase observer while retaining the original caller controls.
#[cfg(feature = "test-support")]
pub(crate) fn check_long_run_probability_certificate_observing(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(LongRunProbabilityPhase),
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check);
    cx.observe = Some(observe);
    check_with_context(system, claims, item, bytes, &mut cx)
}

/// Check using an explicit raw/full identity byte ceiling for resource controls.
#[cfg(feature = "test-support")]
pub(crate) fn check_long_run_probability_certificate_with_identity(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    cancel: &Cancel,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check);
    cx.identity = identity;
    check_with_context(system, claims, item, bytes, &mut cx)
}

#[implements("FR-203-AC-25")]
fn check_with_context(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    cx: &mut Context<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    match check_scheduled(system, claims, item, bytes, &[], cx)? {
        LongRunRefutation::Checked(check) => {
            if matches!(&*check, ExactProbabilityCertificateCheck::Accepted(_)) {
                let roots = super::super::initial_roots::model_roots(
                    system,
                    claims,
                    item,
                    cx.limits,
                    cx.cancel,
                    Some(cx.meter),
                )?;
                super::super::initial_roots::retain_checked(*check, roots, &[], cx.meter)
            } else {
                Ok(*check)
            }
        }
        LongRunRefutation::SchedulerRefused => Err(ProbabilityDocumentError::Unsupported),
    }
}

/// The chain `rows` induce from the initial state: only the reached states,
/// each keeping its one scheduled choice. `None` when the rows are not exactly
/// one enabled action for every reached choice state.
#[implements("FSpec-FR-412-AC-27", "FSpec-FR-412-AC-29")]
fn induced_graph(
    system: &ModelSystem<'_>,
    graph: &CheckerGraph,
    reference: Option<&ObjectReference>,
    rows: &[(ProbabilityProductKey, LongRunPolicyChoice)],
    with_enabled: bool,
    cx: &mut Context<'_, '_>,
) -> Result<Option<Induced>, ProbabilityDocumentError> {
    let mut enabled = BTreeMap::new();
    let distributions = rows
        .iter()
        .map(|(key, choice)| {
            let distribution = match ordinary_choice::restore(choice, system, cx)? {
                LongRunPolicyChoice::Deterministic(action) => vec![(action, cx.meter.integer(1)?)],
                LongRunPolicyChoice::Randomized(distribution) => distribution,
            };
            Ok((key.clone(), distribution))
        })
        .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
    let Some(chosen) = super::refutation::randomized_scheduled_choices(
        system,
        super::refutation::ScheduleEvidence {
            graph,
            reference,
            rows: &distributions,
        },
        cx.limits,
        cx.cancel,
        cx.meter,
        &mut cx.storage,
        with_enabled.then_some(&mut enabled),
    )?
    else {
        return Ok(None);
    };
    let mut states = BTreeMap::new();
    let mut pending = VecDeque::from(graph.initial_states.clone());
    while let Some(key) = pending.pop_front() {
        cx.work(1)?;
        if states.contains_key(&key) {
            continue;
        }
        let source = graph
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let mut state = CheckerState {
            terminal: source.terminal,
            choices: Vec::new(),
        };
        if !source.choices.is_empty() {
            let Some(distribution) = chosen.get(&key) else {
                return Ok(None);
            };
            let mut choice = Vec::new();
            for (index, scheduler_probability) in distribution {
                let edges = source
                    .choices
                    .get(*index)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                for edge in edges {
                    cx.work(1)?;
                    if positive(&edge.probability) {
                        pending.push_back(edge.target.clone());
                    }
                    choice.push(ProbabilityEdge {
                        target: edge.target.clone(),
                        probability: cx.meter.mul(&edge.probability, scheduler_probability)?,
                    });
                }
            }
            state.choices = vec![choice];
        }
        cx.reserve(
            key.as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<(ProbabilityProductKey, CheckerState)>()),
        )?;
        states.insert(key, state);
    }
    Ok(Some(Induced {
        graph: CheckerGraph {
            initial_states: graph.initial_states.clone(),
            initial: graph.initial.clone(),
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        },
        chosen: chosen
            .into_iter()
            .map(|(key, distribution)| {
                (
                    key,
                    distribution.into_iter().map(|(index, _)| index).collect(),
                )
            })
            .collect(),
        enabled,
    }))
}

/// Independently check fairness for a deterministic cyclic refutation
/// scheduler by rebuilding its induced graph and every bottom component.
pub(super) fn scheduler_is_fair(
    system: &ModelSystem<'_>,
    graph: &CheckerGraph,
    reference: Option<&ObjectReference>,
    rows: &[(ProbabilityProductKey, crate::ProductAction)],
    constraints: &[filament_semantic_value::fairness::FairnessConstraint],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Option<bool>, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check);
    let rows = rows
        .iter()
        .map(|(key, action)| {
            (
                key.clone(),
                LongRunPolicyChoice::Deterministic(action.clone()),
            )
        })
        .collect::<Vec<_>>();
    let Some(induced) = induced_graph(system, graph, reference, &rows, true, &mut cx)? else {
        return Ok(None);
    };
    Ok(Some(!has_unfair_bottom(
        system,
        &induced,
        constraints,
        &mut cx,
    )?))
}

/// The chain a scheduler induces, with what it chose and what it left enabled.
struct Induced {
    graph: CheckerGraph,
    /// The action index each reached choice state takes.
    chosen: BTreeMap<ProbabilityProductKey, Vec<usize>>,
    /// Every enabled identity at each reached choice state, in action order;
    /// filled only when a fairness set is checked.
    enabled: BTreeMap<ProbabilityProductKey, Vec<fsl_eval::simulation::model::ScheduledIdentity>>,
}

/// Whether some bottom component of the induced chain is unfair for the set
/// (FR-411): a weak constraint whose operation or identity is enabled at every
/// state of the component, or a strong one enabled at some state, yet taken
/// at none, is violated. The checker recomputes the components itself.
fn has_unfair_bottom(
    system: &ModelSystem<'_>,
    induced: &Induced,
    constraints: &[filament_semantic_value::fairness::FairnessConstraint],
    cx: &mut Context<'_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
    let graph = &induced.graph;
    let keys = graph.states.keys().collect::<Vec<_>>();
    let positions = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (*key, index))
        .collect::<BTreeMap<_, _>>();
    let mut edges = vec![Vec::new(); keys.len()];
    let mut reverse = vec![Vec::new(); keys.len()];
    for (index, key) in keys.iter().enumerate() {
        cx.work(1)?;
        let state = &graph.states[*key];
        let Some(choice) = state.choices.first() else {
            edges[index].push(index);
            reverse[index].push(index);
            continue;
        };
        for edge in choice {
            cx.work(1)?;
            if positive(&edge.probability) {
                let next = *positions
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                edges[index].push(next);
                reverse[next].push(index);
            }
        }
    }
    let (_, components, bottom) =
        super::super::bottom_components(&edges, &reverse, &mut |_| cx.work(1))?;
    for (index, component) in components.iter().enumerate() {
        if !bottom[index] {
            continue;
        }
        for constraint in constraints {
            cx.work(1)?;
            let Some(text) = system.operation_text(
                constraint.operation().declaring_type(),
                constraint.operation().name(),
            ) else {
                // An operation the model does not declare is never enabled.
                continue;
            };
            let identities = |state: usize| -> &[fsl_eval::simulation::model::ScheduledIdentity] {
                induced
                    .enabled
                    .get(keys[state])
                    .map_or(&[][..], Vec::as_slice)
            };
            let taken_identity = |state: usize,
                                  matches: &dyn Fn(
                &fsl_eval::simulation::model::ScheduledIdentity,
            ) -> bool| {
                induced.chosen.get(keys[state]).is_some_and(|indices| {
                    indices
                        .iter()
                        .any(|index| identities(state).get(*index).is_some_and(matches))
                })
            };
            // One obligation per operation, or per scheduled identity.
            let mut obligations: Vec<Option<&fsl_eval::simulation::model::ScheduledIdentity>> =
                Vec::new();
            if constraint.granularity() == FairnessGranularity::Whole {
                obligations.push(None);
            } else {
                for &state in component {
                    for identity in identities(state) {
                        cx.work(1)?;
                        if identity.operation == text && !obligations.contains(&Some(identity)) {
                            obligations.push(Some(identity));
                        }
                    }
                }
            }
            for obligation in obligations {
                let matches = |identity: &fsl_eval::simulation::model::ScheduledIdentity| {
                    identity.operation == text && obligation.is_none_or(|wanted| identity == wanted)
                };
                let mut enabled_all = true;
                let mut enabled_any = false;
                let mut taken = false;
                for &state in component {
                    cx.work(1)?;
                    let here = identities(state).iter().any(matches);
                    enabled_all &= here;
                    enabled_any |= here;
                    taken |= taken_identity(state, &matches);
                }
                let required = match constraint.kind() {
                    FairnessKind::Weak => enabled_all,
                    FairnessKind::Strong => enabled_any,
                };
                if required && !taken {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

#[implements("FR-202-AC-49")]
fn check_scheduled(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    scheduler: &[(ProbabilityProductKey, LongRunPolicyChoice)],
    cx: &mut Context<'_, '_>,
) -> Result<LongRunRefutation, ProbabilityDocumentError> {
    let decoded = match read(bytes, cx) {
        Ok(document) => document,
        Err(ProbabilityDocumentError::MissingMember("components")) => {
            return Ok(checked(malformed_member("components")));
        }
        Err(ProbabilityDocumentError::MalformedMember(member)) => {
            return Ok(checked(malformed_member(member)));
        }
        Err(error) => return Err(error),
    };
    let document = decoded.document;
    if &document.identity != item {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let mut subject = subject(system, claims, item, cx)?;
    if decoded.weight != subject.weight || document.optimization != subject.optimization {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    if !super::fairness::same(
        &subject.fairness,
        &document.fairness,
        cx.limits,
        cx.cancel,
        cx.meter,
        &mut cx.storage,
    )? {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let workload = subject.optimization == LongRunOptimization::Workload;
    if workload && document.components.iter().any(|c| c.policy.is_some()) {
        // Under a workload no choice exists to name.
        return Ok(checked(malformed_member("policy")));
    }
    if !workload
        && cx.witness_root.is_some()
        && document.components.iter().any(|c| c.zero_weight.is_some())
    {
        // The scheduled-witness route checks no zero-weight pair, so an extra
        // pair would be accepted unchecked: it is malformed evidence here.
        return Ok(checked(malformed_member("components")));
    }
    if workload && !scheduler.is_empty() {
        // A workload has no scheduler to rebuild a chain from.
        return Ok(LongRunRefutation::SchedulerRefused);
    }
    if !document.predicate_states.iter().eq(subject
        .graph
        .states
        .iter()
        .filter(|(_, state)| state.terminal == Some(true))
        .map(|(key, _)| key))
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    if !workload && cx.witness_root.is_none() {
        return check_mdp(system, &document, &subject, cx).map(|mut check| {
            if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
                accepted.document = cx.meter.copy_document(bytes);
            }
            checked(check)
        });
    }
    if !workload && !policy_matches_scheduler(&document, scheduler, system, cx)? {
        return Ok(checked(malformed_member("policy")));
    }
    if let Some(root) = &cx.witness_root {
        super::refutation::root_at(&mut subject.graph, root)?;
    }
    let scheduler_weights = if !workload && subject.weight.is_some() && cx.witness_root.is_some() {
        Some(scheduler_weights(
            &subject.graph,
            &subject.action_weights,
            scheduler,
            cx,
        )?)
    } else {
        None
    };
    let graph = subject.graph;
    cx.scheduled = !workload;
    let graph = if workload {
        graph
    } else {
        let fair = !subject.constraints.is_empty();
        let Some(induced) = induced_graph(
            system,
            &graph,
            subject.reference.as_ref(),
            scheduler,
            fair,
            cx,
        )?
        else {
            return Ok(LongRunRefutation::SchedulerRefused);
        };
        // FR-412-AC-27: under a fairness set a deterministic witness counts
        // only if every bottom component of its induced chain is fair.
        if fair && has_unfair_bottom(system, &induced, &subject.constraints, cx)? {
            return Ok(checked(rejected(
                ProbabilityCertificateRule::InequalityFails,
                induced.graph.initial.clone(),
            )));
        }
        induced.graph
    };
    let weights = scheduler_weights
        .as_ref()
        .or_else(|| subject.weight.as_ref().map(|_| &subject.weights));
    check_graph(&graph, &document, &subject.bound, weights, cx).map(|mut check| {
        if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
            accepted.document = cx.meter.copy_document(bytes);
        }
        checked(check)
    })
}

fn scheduler_weights(
    graph: &CheckerGraph,
    action_weights: &BTreeMap<ProbabilityProductKey, Vec<Rational>>,
    scheduler: &[(ProbabilityProductKey, LongRunPolicyChoice)],
    cx: &mut Context<'_, '_>,
) -> Result<BTreeMap<ProbabilityProductKey, Rational>, ProbabilityDocumentError> {
    let actions_by_state = graph
        .actions_by_state
        .as_ref()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let scheduled = scheduler
        .iter()
        .map(|(key, policy)| (key, policy))
        .collect::<BTreeMap<_, _>>();
    let mut weights = BTreeMap::new();
    for key in graph.states.keys() {
        cx.work(1)?;
        let offered = actions_by_state.get(key).map(Vec::as_slice).unwrap_or(&[]);
        let Some(policy) = scheduled.get(&key).copied() else {
            // The counterexample scheduler only names states reachable from
            // the initial state. `induced_graph` prunes all other states, so
            // their reward values are unused by the chain checker.
            weights.insert(key.clone(), cx.meter.integer(0)?);
            continue;
        };
        let values = action_weights
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let mut total = cx.meter.integer(0)?;
        let one = cx.meter.integer(1)?;
        let deterministic;
        let distribution: &[(crate::ProductAction, Rational)] = match policy {
            LongRunPolicyChoice::Deterministic(action) => {
                deterministic = [(action.clone(), one)];
                &deterministic
            }
            LongRunPolicyChoice::Randomized(distribution) => distribution,
        };
        for (action, probability) in distribution {
            let value = match action {
                crate::ProductAction::TerminalStutter if offered.is_empty() => {
                    cx.meter.integer(0)?
                }
                crate::ProductAction::Identity(schedule) => {
                    let index = offered
                        .iter()
                        .position(|offered| offered.as_ref() == Some(schedule))
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    cx.meter.copy(
                        values
                            .get(index)
                            .ok_or(ProbabilityDocumentError::Malformed)?,
                    )?
                }
                _ => return Err(ProbabilityDocumentError::Malformed),
            };
            let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                probability,
                &value,
            ))?;
            total = cx.arithmetic(filament_exact::RationalArithmetic::Add(&total, &term))?;
        }
        weights.insert(key.clone(), total);
    }
    Ok(weights)
}

#[implements("FR-202-AC-49")]
fn check_graph(
    graph: &CheckerGraph,
    document: &LongRunProbabilityDocument,
    bound: &Bound,
    weights: Option<&BTreeMap<ProbabilityProductKey, Rational>>,
    cx: &mut Context<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    cx.reserve(
        graph.states.len().saturating_mul(256).saturating_add(
            graph
                .states
                .values()
                .map(|s| s.choices.iter().map(Vec::len).sum::<usize>().max(1))
                .sum::<usize>()
                .saturating_mul(32),
        ),
    )?;
    let keys = graph.states.keys().collect::<Vec<_>>();
    let positions = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (*key, index))
        .collect::<BTreeMap<_, _>>();
    let mut edges = vec![Vec::new(); keys.len()];
    let mut reverse = vec![Vec::new(); keys.len()];
    for (i, key) in keys.iter().enumerate() {
        cx.work(1)?;
        let state = &graph.states[*key];
        if state.choices.is_empty() {
            edges[i].push(i);
            reverse[i].push(i);
            continue;
        }
        let [choice] = state.choices.as_slice() else {
            return Err(ProbabilityDocumentError::Unsupported);
        };
        let mut mass = cx.meter.integer(0)?;
        for edge in choice {
            cx.work(1)?;
            check_scalar(&edge.probability, cx.limits)?;
            if negative(&edge.probability) {
                return Err(ProbabilityDocumentError::Malformed);
            }
            mass = cx.arithmetic(filament_exact::RationalArithmetic::Add(
                &mass,
                &edge.probability,
            ))?;
            if positive(&edge.probability) {
                let next = *positions
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                edges[i].push(next);
                reverse[next].push(i);
            }
        }
        if mass != cx.meter.integer(1)? {
            return Err(ProbabilityDocumentError::Malformed);
        }
    }
    let (_, components, bottom) = super::super::bottom_components(&edges, &reverse, &mut |pass| {
        #[cfg(feature = "test-support")]
        if pass == super::super::ComponentPass::Order {
            cx.phase(LongRunProbabilityPhase::Components)?;
        }
        #[cfg(not(feature = "test-support"))]
        let _ = pass;
        cx.work(1)
    })?;
    let mut expected = vec![None; keys.len()];
    let mut unweighted_zero_component = vec![false; keys.len()];
    for (index, component) in components.iter().enumerate() {
        if bottom[index] {
            cx.work(component.len() as u64)?;
            let first = *component
                .iter()
                .min()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if let Some(weights) = weights {
                let mut positive = false;
                for &state in component {
                    cx.work(1)?;
                    if crate::probability_certificate::positive(
                        weights
                            .get(keys[state])
                            .ok_or(ProbabilityDocumentError::Malformed)?,
                    ) {
                        positive = true;
                    }
                }
                if !positive {
                    // FR-199 defines a weighted component with no positive
                    // expected weight by its unweighted state occupancy.
                    // Derive that case from the independently evaluated
                    // rewards; never accept a producer-supplied fallback flag.
                    for &state in component {
                        cx.work(1)?;
                        unweighted_zero_component[state] = true;
                    }
                }
            }
            for &state in component {
                expected[state] = Some(first);
            }
        }
    }
    let mut offered = vec![None; keys.len()];
    let mut source = vec![None; keys.len()];
    for (index, component) in document.components.iter().enumerate() {
        let Some(first) = component.bias.first() else {
            return Ok(malformed_member("components"));
        };
        let Some(&first_index) = positions.get(&first.state) else {
            return Ok(malformed_member("components"));
        };
        for row in &component.bias {
            cx.work(1)?;
            let Some(&state) = positions.get(&row.state) else {
                return Ok(malformed_member("components"));
            };
            if offered[state].replace(first_index).is_some() {
                return Ok(malformed_member("components"));
            }
            source[state] = Some(index);
        }
    }
    for (state, key) in keys.iter().enumerate() {
        #[cfg(feature = "test-support")]
        cx.phase(LongRunProbabilityPhase::Membership)?;
        cx.work(1)?;
        if expected[state] != offered[state] {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                (*key).clone(),
            ));
        }
    }
    let mut values = BTreeMap::new();
    for row in &document.values {
        cx.work(1)?;
        if !graph.states.contains_key(&row.state) || values.insert(&row.state, &row.value).is_some()
        {
            return Ok(malformed_member("values"));
        }
    }
    if values.len() != keys.len() {
        return Ok(malformed_member("values"));
    }
    for (state, key) in keys.iter().enumerate() {
        cx.work(1)?;
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let current = &graph.states[*key];
        let expected_value = if let Some(index) = source[state] {
            let component = &document.components[index];
            let first = &component.bias[0];
            if *key == &first.state && (component.gain != component.value || !first.value.is_zero())
            {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    (*key).clone(),
                ));
            }
            let bias = component
                .bias
                .binary_search_by(|row| row.state.cmp(key))
                .ok()
                .and_then(|index| component.bias.get(index))
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let mut sum = cx
                .meter
                .integer(i64::from(current.terminal == Some(true)))?;
            sum = cx.arithmetic(filament_exact::RationalArithmetic::Subtract(
                &sum,
                &component.value,
            ))?;
            if let Some(weights) = weights {
                let effective_weight = if unweighted_zero_component[state] {
                    cx.meter.integer(1)?
                } else {
                    cx.meter.copy(
                        weights
                            .get(*key)
                            .ok_or(ProbabilityDocumentError::Malformed)?,
                    )?
                };
                sum = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                    &sum,
                    &effective_weight,
                ))?;
            }
            if current.choices.is_empty() {
                sum = cx.arithmetic(filament_exact::RationalArithmetic::Add(&sum, &bias.value))?;
            } else {
                for edge in &current.choices[0] {
                    cx.work(1)?;
                    let next = component
                        .bias
                        .binary_search_by(|row| row.state.cmp(&edge.target))
                        .ok()
                        .and_then(|index| component.bias.get(index))
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                        &edge.probability,
                        &next.value,
                    ))?;
                    sum = cx.arithmetic(filament_exact::RationalArithmetic::Add(&sum, &term))?;
                }
            }
            if sum != bias.value {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    (*key).clone(),
                ));
            }
            cx.meter.copy(&component.value)?
        } else {
            let mut sum = cx.meter.integer(0)?;
            for edge in &current.choices[0] {
                cx.work(1)?;
                let next = values
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                    &edge.probability,
                    next,
                ))?;
                sum = cx.arithmetic(filament_exact::RationalArithmetic::Add(&sum, &term))?;
            }
            sum
        };
        if **value != expected_value {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                (*key).clone(),
            ));
        }
    }
    let (initial_state, initial) = extreme_initial(
        graph
            .initial_states
            .iter()
            .filter_map(|key| values.get(key).map(|value| (key, *value))),
        bound,
        cx.meter,
    )?;
    let threshold = match bound {
        Bound::AtLeast(v) | Bound::AtMost(v) => v,
    };
    check_scalar(threshold, cx.limits)?;
    let on_side = if cx.witness_root.is_some() {
        match bound {
            Bound::AtLeast(v) => cx.meter.lt(initial, v)?,
            Bound::AtMost(v) => cx.meter.gt(initial, v)?,
        }
    } else {
        match bound {
            Bound::AtLeast(v) => cx.meter.ge(initial, v)?,
            Bound::AtMost(v) => cx.meter.le(initial, v)?,
        }
    };
    if !on_side {
        // FR-412-AC-27: a scheduler witness whose induced value meets the
        // bound fails the comparison like any other condition, at the initial state.
        let rule = if cx.scheduled {
            ProbabilityCertificateRule::InequalityFails
        } else {
            ProbabilityCertificateRule::ThresholdMissed
        };
        return Ok(rejected(rule, initial_state.clone()));
    }
    poll(cx.cancel)?;
    Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
        ExactProbabilityAcceptance {
            initial_values: None,
            bound: None,
            policy: Vec::new(),
            certificate: ExactProbabilityCertificate {
                values: super::refutation::copy_values(&document.values, cx.meter)?,
            },
            document: None,
            value: cx.meter.copy(initial)?,
            side: match bound {
                Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
            },
        },
    )))
}

/// The initial state whose value is extreme on the bound's failing side: the
/// least under `at least`, the greatest under `at most`, the first on a tie.
fn extreme_initial<'v>(
    candidates: impl Iterator<Item = (&'v ProbabilityProductKey, &'v Rational)>,
    bound: &Bound,
    meter: &ProbabilityCheck<'_>,
) -> Result<(&'v ProbabilityProductKey, &'v Rational), ProbabilityDocumentError> {
    let mut chosen: Option<(&ProbabilityProductKey, &Rational)> = None;
    for right in candidates {
        chosen = Some(match chosen {
            None => right,
            Some(left) => {
                let keep = match bound {
                    Bound::AtLeast(_) => meter.le(left.1, right.1)?,
                    Bound::AtMost(_) => meter.ge(left.1, right.1)?,
                };
                if keep {
                    left
                } else {
                    right
                }
            }
        });
    }
    chosen.ok_or(ProbabilityDocumentError::Malformed)
}

/// The maximal end components of an MDP given as, per state, each action's
/// successor states, by repeated strongly-connected-component refinement:
/// drop every action that leaves its state's component, drop states left with
/// no action, and repeat until nothing changes. Components are ordered by
/// their least state.
#[implements("FR-199-AC-6", "FR-921-AC-33")]
fn maximal_end_components(
    actions: &[Vec<Vec<usize>>],
    cx: &mut Context<'_, '_>,
) -> Result<Vec<Vec<usize>>, ProbabilityDocumentError> {
    reconstructed_end_components(actions, &mut || cx.work(1))
}

/// Existing checker MEC refinement over a separately reconstructed timed
/// graph, charged to the caller's original work scope.
#[implements("FR-199-AC-6", "FR-921-AC-33")]
pub(super) fn reconstructed_end_components(
    actions: &[Vec<Vec<usize>>],
    work: &mut impl FnMut() -> Result<(), ProbabilityDocumentError>,
) -> Result<Vec<Vec<usize>>, ProbabilityDocumentError> {
    let count = actions.len();
    for state in actions {
        for action in state {
            for successor in action {
                work()?;
                if *successor >= count {
                    return Err(ProbabilityDocumentError::Malformed);
                }
            }
        }
    }
    let mut alive_state = vec![true; count];
    let mut alive_action = actions
        .iter()
        .map(|state| vec![true; state.len()])
        .collect::<Vec<_>>();
    loop {
        let mut changed = false;
        // An action with a dead successor is gone; a state with no action dies.
        loop {
            let mut again = false;
            for state in 0..count {
                work()?;
                if !alive_state[state] {
                    continue;
                }
                for (index, successors) in actions[state].iter().enumerate() {
                    if alive_action[state][index]
                        && successors.iter().any(|next| !alive_state[*next])
                    {
                        alive_action[state][index] = false;
                        again = true;
                    }
                }
                if !alive_action[state].iter().any(|alive| *alive) {
                    alive_state[state] = false;
                    again = true;
                }
            }
            changed |= again;
            if !again {
                break;
            }
        }
        let mut edges = vec![Vec::new(); count];
        let mut reverse = vec![Vec::new(); count];
        for state in 0..count {
            if !alive_state[state] {
                continue;
            }
            for (index, successors) in actions[state].iter().enumerate() {
                if !alive_action[state][index] {
                    continue;
                }
                for &next in successors {
                    work()?;
                    edges[state].push(next);
                    reverse[next].push(state);
                }
            }
        }
        let (component_of, components, _) =
            super::super::bottom_components(&edges, &reverse, &mut |_| work())?;
        for state in 0..count {
            if !alive_state[state] {
                continue;
            }
            for (index, successors) in actions[state].iter().enumerate() {
                work()?;
                if alive_action[state][index]
                    && successors
                        .iter()
                        .any(|next| component_of[*next] != component_of[state])
                {
                    alive_action[state][index] = false;
                    changed = true;
                }
            }
            if !alive_action[state].iter().any(|alive| *alive) {
                alive_state[state] = false;
                changed = true;
            }
        }
        if !changed {
            let mut result = components
                .into_iter()
                .filter(|component| component.iter().all(|state| alive_state[*state]))
                .map(|mut component| {
                    component.sort_unstable();
                    component
                })
                .collect::<Vec<_>>();
            result.sort_by_key(|component| component[0]);
            return Ok(result);
        }
    }
}

/// FR-412-AC-26 over every scheduler with no fairness set: one entry per
/// maximal end component of the rebuilt graph, each with its gain-bias pair
/// and policy; the equalities under the policy and the inequalities over every
/// action; and the value of every other state as the optimal Bellman value
/// over the components. The checker rebuilds the components, every action and
/// its schedule itself, and reads the supplied policy rows only as hints it
/// verifies.
#[implements("FR-199-AC-6", "FR-201-AC-92")]
fn check_mdp(
    system: &ModelSystem<'_>,
    document: &LongRunProbabilityDocument,
    subject: &Subject,
    cx: &mut Context<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let graph = &subject.graph;
    let bound = &subject.bound;
    let reference = subject.reference.as_ref();
    let constraints = &subject.constraints;
    let action_weights = subject.weight.as_ref().map(|_| &subject.action_weights);
    let minimum = document.optimization == LongRunOptimization::Minimum;
    let keys = graph.states.keys().collect::<Vec<_>>();
    let positions = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (*key, index))
        .collect::<BTreeMap<_, _>>();
    let one = cx.meter.integer(1)?;
    // Per state, per action: the successors with positive probability. A state
    // with no action stutters forever: one action to itself.
    let mut actions: Vec<Vec<Vec<(usize, Rational)>>> = Vec::with_capacity(keys.len());
    for (index, key) in keys.iter().enumerate() {
        cx.work(1)?;
        let state = &graph.states[*key];
        if state.choices.is_empty() {
            actions.push(vec![vec![(index, cx.meter.copy(&one)?)]]);
            continue;
        }
        let mut per_action = Vec::with_capacity(state.choices.len());
        for choice in &state.choices {
            let mut successors = Vec::new();
            for edge in choice {
                cx.work(1)?;
                check_scalar(&edge.probability, cx.limits)?;
                if positive(&edge.probability) {
                    let next = *positions
                        .get(&edge.target)
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    successors.push((next, cx.meter.copy(&edge.probability)?));
                }
            }
            per_action.push(successors);
        }
        actions.push(per_action);
    }
    let shape = actions
        .iter()
        .map(|state| {
            state
                .iter()
                .map(|action| action.iter().map(|(next, _)| *next).collect())
                .collect()
        })
        .collect::<Vec<Vec<Vec<usize>>>>();
    let mecs = if constraints.is_empty() {
        maximal_end_components(&shape, cx)?
    } else {
        let fair = super::fairness::fair_end_component_keys(
            system,
            graph,
            None,
            reference,
            None,
            constraints,
            false,
            cx.limits,
            cx.cancel,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            cx.meter,
            &mut cx.storage,
            None,
        )?;
        fair.into_iter()
            .map(|component| {
                component
                    .into_iter()
                    .map(|key| {
                        positions
                            .get(&key)
                            .copied()
                            .ok_or(ProbabilityDocumentError::Malformed)
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?
    };
    let mut zero_weight_component = vec![false; mecs.len()];
    if let Some(weights) = action_weights {
        for key in &keys {
            let expected = graph.states[*key].choices.len();
            if weights
                .get(*key)
                .is_none_or(|per_action| per_action.len() != expected)
            {
                return Ok(malformed_member("weight"));
            }
            cx.work(1)?;
        }
        for (index, component) in mecs.iter().enumerate() {
            let mut has_positive_internal_weight = false;
            for &state in component {
                let per_action = weights
                    .get(keys[state])
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                for (action, successors) in actions[state].iter().enumerate() {
                    cx.work(1)?;
                    if successors
                        .iter()
                        .all(|(next, _)| mecs[index].contains(next))
                        && per_action.get(action).is_some_and(positive)
                    {
                        has_positive_internal_weight = true;
                    }
                }
            }
            zero_weight_component[index] = !has_positive_internal_weight;
        }
    }
    let mut mec_of = vec![None; keys.len()];
    for (index, mec) in mecs.iter().enumerate() {
        for &state in mec {
            mec_of[state] = Some(index);
        }
    }
    let zero_components = zero_weight::components(
        &keys,
        &actions,
        &mecs,
        action_weights,
        &zero_weight_component,
        cx,
    )?;
    // One entry per component; a missing or an extra one is malformed.
    let mut entry_of = vec![None; mecs.len()];
    for (index, component) in document.components.iter().enumerate() {
        let membership = (|| {
            let first = positions.get(&component.bias.first()?.state)?;
            let mec = mec_of[*first]?;
            if entry_of[mec].is_some() || component.bias.len() != mecs[mec].len() {
                return None;
            }
            for row in &component.bias {
                if mec_of[*positions.get(&row.state)?] != Some(mec) {
                    return None;
                }
            }
            Some(mec)
        })();
        let Some(mec) = membership else {
            return Ok(malformed_member("components"));
        };
        entry_of[mec] = Some(index);
    }
    if entry_of.iter().any(Option::is_none) {
        return Ok(malformed_member("components"));
    }
    let schedules = super::refutation::enabled_schedules(
        system,
        graph,
        reference,
        cx.limits,
        cx.cancel,
        cx.meter,
        &mut cx.storage,
    )?;
    let mut values = vec![None; keys.len()];
    for row in &document.values {
        cx.work(1)?;
        let Some(&state) = positions.get(&row.state) else {
            return Ok(malformed_member("values"));
        };
        if values[state].replace(&row.value).is_some() {
            return Ok(malformed_member("values"));
        }
    }
    if values.iter().any(Option::is_none) {
        return Ok(malformed_member("values"));
    }
    let values = values.into_iter().flatten().collect::<Vec<_>>();
    // FR-412: malformed component coverage is decided for every component
    // before any equation of any component.
    for (mec, entry) in entry_of.iter().enumerate() {
        let component = &document.components[entry.ok_or(ProbabilityDocumentError::Malformed)?];
        if let Some(rejection) = zero_weight::coverage(component, &zero_components[mec], &keys, cx)?
        {
            return Ok(rejection);
        }
    }
    // Each component, in ascending order of its least state.
    for (mec, entry) in entry_of.iter().enumerate() {
        let component = &document.components[entry.ok_or(ProbabilityDocumentError::Malformed)?];
        let first = &component.bias[0];
        // The policy: one row per state of the component, each an action of
        // the state that stays inside it.
        let Some(rows) = &component.policy else {
            return Ok(malformed_member("policy"));
        };
        if rows.len() != mecs[mec].len() {
            return Ok(malformed_member("policy"));
        }
        let mut policy: BTreeMap<usize, std::collections::BTreeSet<usize>> = BTreeMap::new();
        for row in rows {
            cx.work(1)?;
            let Some(&state) = positions.get(&row.state) else {
                return Ok(malformed_member("policy"));
            };
            if mec_of[state] != Some(mec) {
                return Ok(malformed_member("policy"));
            }
            let restored = match ordinary_choice::restore(&row.choice, system, cx) {
                Ok(choice) => choice,
                Err(error) => return super::document_admission_error(error),
            };
            let selected = match (&restored, schedules.get(keys[state])) {
                (
                    LongRunPolicyChoice::Deterministic(crate::ProductAction::TerminalStutter),
                    None,
                ) => vec![0],
                (
                    LongRunPolicyChoice::Deterministic(crate::ProductAction::Identity(schedule)),
                    Some(row),
                ) => match row.iter().position(|offered| offered == schedule) {
                    Some(index) => vec![index],
                    None => return Ok(malformed_member("policy")),
                },
                (LongRunPolicyChoice::Randomized(distribution), Some(row)) => {
                    let mut selected = Vec::with_capacity(distribution.len());
                    for (action, _) in distribution {
                        let crate::ProductAction::Identity(schedule) = action else {
                            return Ok(malformed_member("policy"));
                        };
                        let Some(index) = row.iter().position(|offered| offered == schedule) else {
                            return Ok(malformed_member("policy"));
                        };
                        selected.push(index);
                    }
                    selected
                }
                _ => return Ok(malformed_member("policy")),
            };
            let stays = selected.iter().all(|index| {
                actions[state]
                    .get(*index)
                    .is_some_and(|action| action.iter().all(|(next, _)| mec_of[*next] == Some(mec)))
            });
            if !stays
                || policy
                    .insert(state, selected.into_iter().collect())
                    .is_some()
            {
                return Ok(malformed_member("policy"));
            }
        }
        if let Some(rejection) = zero_weight::check(
            zero_weight::Evidence {
                component,
                system,
                graph,
                parts: &zero_components[mec],
                keys: &keys,
                actions: &actions,
                weights: action_weights,
                schedules: &schedules,
                minimum,
            },
            cx,
        )? {
            return Ok(rejection);
        }
        let policy_has_positive = if let Some(weights) = action_weights {
            let local_of = mecs[mec]
                .iter()
                .enumerate()
                .map(|(local, state)| (*state, local))
                .collect::<BTreeMap<_, _>>();
            let mut policy_edges = vec![Vec::new(); mecs[mec].len()];
            let mut policy_reverse = vec![Vec::new(); mecs[mec].len()];
            let mut state_zero_weight = vec![false; mecs[mec].len()];
            for (local, &state) in mecs[mec].iter().enumerate() {
                let selected = policy
                    .get(&state)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let per_action = weights
                    .get(keys[state])
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                state_zero_weight[local] = selected.iter().all(|action| {
                    per_action
                        .get(*action)
                        .is_none_or(|weight| weight.is_zero())
                });
                for action in selected {
                    for (next, _) in actions[state]
                        .get(*action)
                        .ok_or(ProbabilityDocumentError::Malformed)?
                    {
                        let next = *local_of
                            .get(next)
                            .ok_or(ProbabilityDocumentError::Malformed)?;
                        policy_edges[local].push(next);
                        policy_reverse[next].push(local);
                    }
                }
            }
            let (_, classes, bottom) =
                super::super::bottom_components(&policy_edges, &policy_reverse, &mut |_| {
                    cx.work(1)
                })?;
            bottom.iter().enumerate().any(|(class, is_bottom)| {
                *is_bottom
                    && classes[class]
                        .iter()
                        .any(|state| !state_zero_weight[*state])
            })
        } else {
            false
        };
        if (action_weights.is_some()
            && (!component.gain.is_zero() || (!zero_weight_component[mec] && !policy_has_positive)))
            || (action_weights.is_none()
                && (component.gain != component.value || !first.value.is_zero()))
        {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                first.state.clone(),
            ));
        }
        let bias = |state: usize| -> Option<&Rational> {
            component
                .bias
                .binary_search_by(|row| row.state.cmp(keys[state]))
                .ok()
                .map(|index| &component.bias[index].value)
        };
        for &state in &mecs[mec] {
            cx.work(1)?;
            let own = bias(state).ok_or(ProbabilityDocumentError::Malformed)?;
            let indicator = cx
                .meter
                .integer(i64::from(graph.states[keys[state]].terminal == Some(true)))?;
            let centered = cx.arithmetic(filament_exact::RationalArithmetic::Subtract(
                &indicator,
                &component.value,
            ))?;
            for (index, successors) in actions[state].iter().enumerate() {
                if !successors
                    .iter()
                    .all(|(next, _)| mec_of[*next] == Some(mec))
                {
                    continue;
                }
                let action_weight = if zero_weight_component[mec] {
                    cx.meter.integer(1)?
                } else if let Some(weights) = action_weights {
                    match weights.get(keys[state]).and_then(|rows| rows.get(index)) {
                        Some(weight) => cx.meter.copy(weight)?,
                        None if graph.states[keys[state]].choices.is_empty() => {
                            cx.meter.integer(0)?
                        }
                        None => return Err(ProbabilityDocumentError::Malformed),
                    }
                } else {
                    cx.meter.integer(1)?
                };
                let reward = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                    &action_weight,
                    &centered,
                ))?;
                let mut sum = reward;
                for (next, probability) in successors {
                    cx.work(1)?;
                    let next = bias(*next).ok_or(ProbabilityDocumentError::Malformed)?;
                    let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                        probability,
                        next,
                    ))?;
                    sum = cx.arithmetic(filament_exact::RationalArithmetic::Add(&sum, &term))?;
                }
                let optimal = if minimum {
                    cx.meter.le(own, &sum)?
                } else {
                    cx.meter.ge(own, &sum)?
                };
                let attained = !policy
                    .get(&state)
                    .is_some_and(|selected| selected.contains(&index))
                    || *own == sum;
                if !optimal || !attained {
                    return Ok(rejected(
                        ProbabilityCertificateRule::InequalityFails,
                        keys[state].clone(),
                    ));
                }
            }
        }
    }
    // A component's states share one value, which may be better than the
    // component's own `rho` because a scheduler can leave it for another
    // component: it is on the right side of `rho` and of every action that
    // leaves the component, and equals one of them (staying or an exit).
    for (mec, entry) in entry_of.iter().enumerate() {
        let component = &document.components[entry.ok_or(ProbabilityDocumentError::Malformed)?];
        let first = mecs[mec][0];
        let shared = values[first];
        let rho = zero_weight::combined(component, minimum, cx.meter)?;
        let mut attained = *shared == rho;
        let meter = cx.meter;
        let on_side = |sum: &Rational| -> Result<bool, ProbabilityDocumentError> {
            if minimum {
                meter.le(shared, sum)
            } else {
                meter.ge(shared, sum)
            }
        };
        if !on_side(&rho)? {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                keys[first].clone(),
            ));
        }
        for &state in &mecs[mec] {
            cx.work(1)?;
            if values[state] != shared {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    keys[state].clone(),
                ));
            }
            for successors in &actions[state] {
                if successors
                    .iter()
                    .all(|(next, _)| mec_of[*next] == Some(mec))
                {
                    continue;
                }
                let mut sum = cx.meter.integer(0)?;
                for (next, probability) in successors {
                    cx.work(1)?;
                    let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                        probability,
                        values[*next],
                    ))?;
                    sum = cx.arithmetic(filament_exact::RationalArithmetic::Add(&sum, &term))?;
                }
                if !on_side(&sum)? {
                    return Ok(rejected(
                        ProbabilityCertificateRule::InequalityFails,
                        keys[state].clone(),
                    ));
                }
                attained |= *shared == sum;
            }
        }
        if !attained {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                keys[first].clone(),
            ));
        }
    }
    // The value of a state outside every component is its optimal value over
    // the actions.
    for (state, key) in keys.iter().enumerate() {
        cx.work(1)?;
        let expected = match mec_of[state] {
            Some(_) => continue,
            None => {
                let mut best: Option<Rational> = None;
                for successors in &actions[state] {
                    let mut sum = cx.meter.integer(0)?;
                    for (next, probability) in successors {
                        cx.work(1)?;
                        let term = cx.arithmetic(filament_exact::RationalArithmetic::Multiply(
                            probability,
                            values[*next],
                        ))?;
                        sum =
                            cx.arithmetic(filament_exact::RationalArithmetic::Add(&sum, &term))?;
                    }
                    best = Some(match best {
                        Some(best)
                            if (minimum && cx.meter.le(&best, &sum)?)
                                || (!minimum && cx.meter.ge(&best, &sum)?) =>
                        {
                            best
                        }
                        _ => sum,
                    });
                }
                best.ok_or(ProbabilityDocumentError::Malformed)?
            }
        };
        if *values[state] != expected {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                (*key).clone(),
            ));
        }
    }
    let (initial_state, initial) = extreme_initial(
        graph
            .initial_states
            .iter()
            .filter_map(|key| positions.get(key).map(|position| (key, values[*position]))),
        bound,
        cx.meter,
    )?;
    let threshold = match bound {
        Bound::AtLeast(v) | Bound::AtMost(v) => v,
    };
    check_scalar(threshold, cx.limits)?;
    let holds = match bound {
        Bound::AtLeast(v) => cx.meter.ge(initial, v)?,
        Bound::AtMost(v) => cx.meter.le(initial, v)?,
    };
    if !holds {
        return Ok(rejected(
            ProbabilityCertificateRule::ThresholdMissed,
            initial_state.clone(),
        ));
    }
    poll(cx.cancel)?;
    Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
        ExactProbabilityAcceptance {
            initial_values: None,
            bound: None,
            certificate: ExactProbabilityCertificate {
                values: super::refutation::copy_values(&document.values, cx.meter)?,
            },
            document: None,
            value: cx.meter.copy(initial)?,
            policy: Vec::new(),
            side: match bound {
                Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
            },
        },
    )))
}

/// FR-412-AC-27: a refutation document's component policy rows are the
/// witness scheduler's rows (and a terminal stutter at a state with none), one
/// per state of the component.
#[implements("FSpec-FR-412-AC-27", "FR-201-AC-92")]
fn policy_matches_scheduler(
    document: &LongRunProbabilityDocument,
    scheduler: &[(ProbabilityProductKey, LongRunPolicyChoice)],
    system: &ModelSystem<'_>,
    cx: &mut Context<'_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    let rows = scheduler
        .iter()
        .map(|(key, action)| (key, action))
        .collect::<BTreeMap<_, _>>();
    for component in &document.components {
        let Some(policy) = &component.policy else {
            return Ok(false);
        };
        if policy.len() != component.bias.len() {
            return Ok(false);
        }
        for (row, bias) in policy.iter().zip(&component.bias) {
            let restored = ordinary_choice::restore(&row.choice, system, cx)?;
            if row.state != bias.state
                || match rows.get(&row.state) {
                    Some(choice) => *choice != &restored,
                    None => !matches!(
                        restored,
                        LongRunPolicyChoice::Deterministic(crate::ProductAction::TerminalStutter)
                    ),
                }
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Builds an exact probability-certificate malformed-member rejection.
fn malformed_member(member: &'static str) -> ExactProbabilityCertificateCheck {
    ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
        rule: ProbabilityCertificateRule::Malformed,
        at: ProbabilityCertificateLocus::Member(member),
    })
}

#[cfg(test)]
mod wire_round_trip_tests {
    use super::super::tests::{assert_backend_provider_schema, limits as probability_limits};
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn key() -> ProbabilityProductKey {
        super::super::tests::fixture_key(0)
    }

    fn document() -> LongRunProbabilityDocument {
        let state = key();
        let value = fixture_rational(1, 1);
        LongRunProbabilityDocument {
            identity: ObligationIdentity::new(
                crate::fixture_node(1),
                Some(crate::ModelIdentity::new("model".to_owned())),
                0,
            ),
            optimization: LongRunOptimization::Workload,
            fairness: Vec::new(),
            predicate_states: vec![state.clone()],
            values: vec![ExactProbabilityValue {
                state: state.clone(),
                value: value.fixture_copy(),
            }],
            components: vec![LongRunProbabilityComponent {
                value: value.fixture_copy(),
                gain: value.fixture_copy(),
                bias: vec![ExactProbabilityValue {
                    state,
                    value: fixture_rational(0, 1),
                }],
                policy: None,
                zero_weight: None,
            }],
        }
    }

    #[trace("FSpec-FR-412-AC-26")]
    #[test]
    fn long_run_probability_certificate_round_trips() {
        let cancel = Cancel::new();
        let original = document();
        let bytes =
            write_long_run_probability_certificate(&original, probability_limits(), &cancel)
                .unwrap();
        assert_backend_provider_schema(&bytes);
        let decoded =
            read_long_run_probability_certificate(&bytes, probability_limits(), &cancel).unwrap();
        assert_eq!(decoded, original);
        assert_eq!(
            write_long_run_probability_certificate(&decoded, probability_limits(), &cancel)
                .unwrap(),
            bytes
        );
    }

    #[trace("FSpec-FR-412-AC-26")]
    #[test]
    fn weighted_long_run_probability_certificate_round_trips() {
        let cancel = Cancel::new();
        let certificate = document();
        let original = WeightedLongRunProbabilityDocument {
            certificate,
            weight: ProbabilityRewardObjective {
                model: crate::fixture_node(1),
                name: fsl_replay_base::test_support::fixture_identifier("cost"),
                unit: None,
            },
        };
        let bytes = write_weighted_long_run_probability_certificate(
            &original,
            probability_limits(),
            &cancel,
        )
        .unwrap();
        assert_backend_provider_schema(&bytes);
        let decoded =
            read_weighted_long_run_probability_certificate(&bytes, probability_limits(), &cancel)
                .unwrap();
        assert_eq!(decoded, original);
        assert_eq!(
            write_weighted_long_run_probability_certificate(
                &decoded,
                probability_limits(),
                &cancel,
            )
            .unwrap(),
            bytes
        );
    }
}

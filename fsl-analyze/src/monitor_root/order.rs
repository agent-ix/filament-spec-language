// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-251: canonical model-step order values from the original checked owner.

// Preserve inline authority refusals without allocating on a budget-denial path.
#![allow(clippy::result_large_err)]

use filament_canonical::{Encode, Error, Limits, Sink, Writer};
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::TimeSourceKind;
use filament_exact::{Bounds, DecimalText, NodeKey, Stop, StorageBudget};
use fsl_package_base::wire_id::structural_id;
use fsl_semantics::source::ModelTimeSource;

use super::PlanRoot;

mod admission;

/// Original canonical model-step order value, admitted by the FSL producer.
/// Its node components are original checker keys, not final writer addresses.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelStepOrder {
    bytes: Vec<u8>,
}

impl ModelStepOrder {
    /// The complete canonical value, never a bare identity or source document.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// Stable reason a checked owner supplies no model-step order value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ModelStepOrderRefusalCode {
    /// The retained unit does not contain the selected clause and occurrence.
    MissingClause,
    /// The selected clause has no checked model-time binding.
    MissingModelTime,
    /// The selected binding does not select exactly one checked time source.
    MissingTimeSource,
    /// A digital source has no checked operation anchor.
    MissingTickOperation,
    /// The canonical encoder refused its finite allowance or value.
    Encoding,
}

impl ModelStepOrderRefusalCode {
    /// Every stable model-step admission refusal code.
    pub const fn all() -> &'static [Self] {
        &[
            Self::MissingClause,
            Self::MissingModelTime,
            Self::MissingTimeSource,
            Self::MissingTickOperation,
            Self::Encoding,
        ]
    }

    /// The stable catalog spelling of this condition.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MissingClause => "missing_clause",
            Self::MissingModelTime => "missing_model_time",
            Self::MissingTimeSource => "missing_time_source",
            Self::MissingTickOperation => "missing_tick_operation",
            Self::Encoding => "encoding",
        }
    }

    /// Resolve a catalog spelling without accepting unknown conditions.
    pub fn from_code(code: &str) -> Option<Self> {
        Self::all()
            .iter()
            .copied()
            .find(|value| value.as_str() == code)
    }
}

/// Typed refusal without a partial admitted order value.
#[derive(Debug, thiserror::Error)]
#[error("model-step order refused: {code:?}")]
pub struct ModelStepOrderRefusal {
    /// Stable condition.
    pub code: ModelStepOrderRefusalCode,
    /// Original canonical encoder refusal, when encoding failed.
    #[source]
    pub encoding: Option<Error>,
}

/// A typed refusal or the caller's original bounded-operation Stop.
#[derive(Debug, thiserror::Error)]
pub enum ModelStepOrderError {
    /// The original checked owner had no admissible model-step order.
    #[error(transparent)]
    Refused(#[from] ModelStepOrderRefusal),
    /// Bounds or the storage owner stopped bounded order projection.
    #[error("model-step order stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for ModelStepOrderError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

pub(super) fn refuse(code: ModelStepOrderRefusalCode) -> ModelStepOrderRefusal {
    ModelStepOrderRefusal {
        code,
        encoding: None,
    }
}

/// Resolve the original clause and exactly its checked model time source.
/// This selection is shared by order encoding and progress-field comparison.
pub(super) fn selected_time_source(
    root: &PlanRoot,
) -> Result<(&CheckedTemporalClauseNode, &ModelTimeSource, usize), ModelStepOrderRefusal> {
    select_time_source(root, &mut OriginalSelection)
}

trait Selection {
    type Error: From<ModelStepOrderRefusal>;
    fn poll(&mut self) -> Result<(), Self::Error>;
    fn text(&mut self, left: &str, right: &str) -> Result<bool, Self::Error>;
    fn node(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, Self::Error>;
    fn kind(&mut self, left: &TimeSourceKind, right: &TimeSourceKind) -> Result<bool, Self::Error>;
}

struct OriginalSelection;

impl Selection for OriginalSelection {
    type Error = ModelStepOrderRefusal;
    fn poll(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn text(&mut self, left: &str, right: &str) -> Result<bool, Self::Error> {
        Ok(left == right)
    }
    fn node(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, Self::Error> {
        Ok(left == right)
    }
    fn kind(&mut self, left: &TimeSourceKind, right: &TimeSourceKind) -> Result<bool, Self::Error> {
        Ok(left == right)
    }
}

impl Selection for super::progress::admission::SelectionBudget<'_> {
    type Error = super::PlanAuthorityRefusal;
    fn poll(&mut self) -> Result<(), Self::Error> {
        self.poll()
    }
    fn text(&mut self, left: &str, right: &str) -> Result<bool, Self::Error> {
        self.text(left, right)
    }
    fn node(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, Self::Error> {
        self.node(left, right)
    }
    fn kind(&mut self, left: &TimeSourceKind, right: &TimeSourceKind) -> Result<bool, Self::Error> {
        self.poll()?;
        match (left, right) {
            (TimeSourceKind::Dense, TimeSourceKind::Dense) => Ok(true),
            (
                TimeSourceKind::Tick {
                    operation: left_operation,
                    period: left,
                },
                TimeSourceKind::Tick {
                    operation: right_operation,
                    period: right,
                },
            ) => {
                if !self.text(left_operation, right_operation)? {
                    return Ok(false);
                }
                // Integer equality borrows the retained limbs.
                for (left, right) in [
                    (left.numerator(), right.numerator()),
                    (left.denominator(), right.denominator()),
                ] {
                    self.poll()?;
                    if left != right {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }
}

pub(super) fn selected_time_source_bounded<'a>(
    root: &'a PlanRoot,
    selection_budget: &mut super::progress::admission::SelectionBudget<'_>,
) -> Result<(&'a CheckedTemporalClauseNode, &'a ModelTimeSource, usize), super::PlanAuthorityRefusal>
{
    select_time_source(root, selection_budget)
}

fn select_time_source<'a, Policy: Selection>(
    root: &'a PlanRoot,
    policy: &mut Policy,
) -> Result<(&'a CheckedTemporalClauseNode, &'a ModelTimeSource, usize), Policy::Error> {
    let graph = root.checked_unit().package().checker_record();
    let subject = root.plan().subject();
    let mut selected = None;
    for clause in graph.checked().temporal_clauses() {
        policy.poll()?;
        if !policy.node(clause.identity(), subject.clause_node())?
            || !policy.text(
                clause.claim().role().as_str(),
                subject.occurrence().origin().role().as_str(),
            )?
        {
            continue;
        }
        policy.poll()?;
        if clause.claim().ordinal() == subject.occurrence().origin().ordinal() {
            selected = Some(clause);
            break;
        }
    }
    let clause = selected.ok_or_else(|| refuse(ModelStepOrderRefusalCode::MissingClause))?;
    let binding = graph
        .temporal_clause_facts_of(clause)
        .and_then(|facts| facts.time_binding())
        .ok_or_else(|| refuse(ModelStepOrderRefusalCode::MissingModelTime))?;
    let mut model = None;
    for candidate in graph.checked().timed_models() {
        policy.poll()?;
        if policy.text(candidate.model(), binding.model())? {
            model = Some(candidate);
            break;
        }
    }
    let model = model.ok_or_else(|| refuse(ModelStepOrderRefusalCode::MissingModelTime))?;
    let mut selected = None;
    for (slot, source) in graph.time_sources().iter().enumerate() {
        policy.poll()?;
        if policy.text(&source.model, model.model())?
            && policy.node(&source.model_node, model.model_node())?
            && policy.kind(&source.source, binding.source())?
            && policy.text(&source.unit, binding.unit())?
        {
            if selected.is_some() {
                return Err(refuse(ModelStepOrderRefusalCode::MissingTimeSource).into());
            }
            selected = Some((slot, source));
        }
    }
    let (slot, source) =
        selected.ok_or_else(|| refuse(ModelStepOrderRefusalCode::MissingTimeSource))?;
    Ok((clause, source, slot))
}

impl PlanRoot {
    /// Admit the model-step order of this root's original checked clause.
    ///
    /// FSpec FR-252 establishes step order for both dense and digital model
    /// time. No event arrival order, numeric tick comparison or caller label
    /// supplies authority. Encoding is bounded by `limits`; original checker
    /// node components must be joined to final identities through the emission.
    pub fn model_step_order(
        &self,
        limits: Limits,
        bounds: &Bounds,
        storage: &mut StorageBudget,
    ) -> Result<ModelStepOrder, ModelStepOrderError> {
        self.model_step_order_with_period(limits, None, bounds, storage)
    }

    pub(super) fn model_step_order_with_period_bounded(
        &self,
        limits: Limits,
        admitted_period: Option<&filament_contract_model::CheckedRational>,
        budget: &mut super::progress::admission::SelectionBudget<'_>,
    ) -> Result<ModelStepOrder, super::PlanAuthorityRefusal> {
        let (_, source, _) = selected_time_source_bounded(self, budget)?;
        if matches!(source.source, TimeSourceKind::Tick { .. }) && admitted_period.is_none() {
            return Err(super::PlanAuthorityRefusal::FinalEmission);
        }
        let period = match &source.source {
            TimeSourceKind::Dense => None,
            TimeSourceKind::Tick { .. } => Some(PeriodEncoding::Admitted(
                admitted_period.expect("tick source requires its admitted period"),
            )),
        };
        let value = order_value(source, period, |key| budget.node_id(key))?;
        admission::encode(&value, limits, budget)
    }

    // Only the same-emission constructor supplies an already compared IR period.
    // This does not expose a caller substitution path for the original order.
    pub(super) fn model_step_order_with_period(
        &self,
        limits: Limits,
        admitted_period: Option<&filament_contract_model::CheckedRational>,
        bounds: &Bounds,
        storage: &mut StorageBudget,
    ) -> Result<ModelStepOrder, ModelStepOrderError> {
        let (_, source, _) = selected_time_source(self)?;
        let period = match &source.source {
            TimeSourceKind::Dense => None,
            TimeSourceKind::Tick { period, .. } => match admitted_period {
                Some(admitted) => Some(PeriodEncoding::Admitted(admitted)),
                None => Some(PeriodEncoding::Kernel {
                    numerator: period
                        .numerator()
                        .to_decimal_text(bounds, storage)
                        ?,
                    denominator: period
                        .denominator()
                        .to_decimal_text(bounds, storage)
                        ?,
                }),
            },
        };
        let value = order_value::<_, ModelStepOrderRefusal>(source, period, |key| {
            Ok(OriginalNode(key))
        })?;
        let bytes = filament_canonical::to_vec(&value, limits).map_err(|encoding| {
            ModelStepOrderRefusal {
                code: ModelStepOrderRefusalCode::Encoding,
                encoding: Some(encoding),
            }
        })?;
        Ok(ModelStepOrder { bytes })
    }
}

fn order_value<'a, Node, Error>(
    source: &'a ModelTimeSource,
    encoded_period: Option<PeriodEncoding<'a>>,
    mut convert: impl FnMut(&'a NodeKey) -> Result<Node, Error>,
) -> Result<OrderValue<'a, Node>, Error>
where
    Error: From<ModelStepOrderRefusal>,
{
    let kind = match &source.source {
        TimeSourceKind::Dense => SourceEncoding::Dense,
        TimeSourceKind::Tick { .. } => SourceEncoding::Tick {
            operation: source
                .tick_operation_anchor
                .as_ref()
                .ok_or_else(|| refuse(ModelStepOrderRefusalCode::MissingTickOperation))?,
            period: encoded_period
                .unwrap_or_else(|| unreachable!("tick source has a prepared period")),
        },
    };
    let model = convert(&source.model_node)?;
    let unit = convert(&source.unit_node)?;
    let dimension = convert(&source.time_dimension)?;
    let kind = match kind {
        SourceEncoding::Dense => SourceEncoding::Dense,
        SourceEncoding::Tick { operation, period } => SourceEncoding::Tick {
            operation: convert(operation)?,
            period,
        },
    };
    Ok(OrderValue {
        model,
        unit,
        dimension,
        kind,
    })
}

/// A borrowed encoding of existing checked facts, with no second model carrier.
struct OrderValue<'a, Node> {
    model: Node,
    unit: Node,
    dimension: Node,
    kind: SourceEncoding<'a, Node>,
}

enum SourceEncoding<'a, Node> {
    Dense,
    Tick {
        operation: Node,
        period: PeriodEncoding<'a>,
    },
}

enum PeriodEncoding<'a> {
    Kernel {
        numerator: DecimalText,
        denominator: DecimalText,
    },
    Admitted(&'a filament_contract_model::CheckedRational),
}

struct OriginalNode<'a>(&'a NodeKey);

impl Encode for OriginalNode<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        structural_id(self.0).encode_into(writer)
    }
}

impl<Node: Encode> Encode for OrderValue<'_, Node> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("kind")?;
        writer.string("model-step")?;
        writer.name("model")?;
        self.model.encode_into(writer)?;
        writer.name("unit")?;
        self.unit.encode_into(writer)?;
        writer.name("dimension")?;
        self.dimension.encode_into(writer)?;
        writer.name("source")?;
        writer.begin_object()?;
        match &self.kind {
            SourceEncoding::Dense => {
                writer.name("kind")?;
                writer.string("dense")?;
            }
            SourceEncoding::Tick { operation, period } => {
                writer.name("kind")?;
                writer.string("tick")?;
                writer.name("operation")?;
                operation.encode_into(writer)?;
                writer.name("period")?;
                writer.begin_object()?;
                writer.name("numerator")?;
                match period {
                    PeriodEncoding::Kernel { numerator, .. } => {
                        writer.string(numerator.as_str())?
                    }
                    PeriodEncoding::Admitted(value) => writer.string(&value.numerator)?,
                }
                writer.name("denominator")?;
                match period {
                    PeriodEncoding::Kernel { denominator, .. } => {
                        writer.string(denominator.as_str())?
                    }
                    PeriodEncoding::Admitted(value) => writer.string(&value.denominator)?,
                }
                writer.end_object()?;
            }
        }
        writer.end_object()?;
        writer.end_object()
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-357: the scalar-parity arms of the replay facade -- the claim, outcome
//! and result types both arms share, and the operator-level entry
//! [`replay_operator_parity`]. The function-level entry,
//! [`crate::replay_value_parity`], is in `execute`.
//!
//! A scalar claim says the generated code agrees with FSL's exact
//! semantics: the generated outcome equals the exact one. It is a claim
//! about the lowering, never a property of a spec, so no arm settles
//! `Refuted`: that stays with a `Boolean` predicate that is false at its
//! bindings ([`crate::replay`]).

use fsl_replay_base::proof_result::scalar_agreement::ScalarAgreementExt as _;
use fsl_replay_base::witness::ReplaySourceExt as _;
use filament_exact::NodeKey;
use filament_exact::{
    evaluate_integer_arithmetic, Incomplete, Integer, IntegerArithmetic, IntegerInterval, Meter,
    Origin, Outcome, Refusal, ScalarLimits, Value,
};
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::Code;

use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::supplied_stop::SuppliedLimits;

use crate::execute::ReplayRefusal;
use crate::proof_result::scalar_agreement::{AgreedScalar, ScalarAgreement};
use crate::proof_result::{IncompleteCause, InconclusiveCause, TerminalValue};
use crate::request::decoder::ReplayRequestWire;
use crate::result::{same_element, value_bytes};
use crate::witness::ReplaySource;
use fsl_foundation::QualifiedName;
use fsl_package_base::ObligationIdentity;
use ix_trace_rs::implements;

mod composite;
pub(crate) use fsl_replay_spine::scalar::operator;

pub use composite::{
    CompositeEvidence, CompositeIdentity, CompositeParityClaim, EqualityOutcome, FalsifiedParity,
    NativeCause, NativeParityObservation, Refinement, VerifiedShadow,
};
pub use operator::ScalarOperator;

/// The outcome of one scalar evaluation, FSL's exact one or the generated
/// code's: a value, a result outside the declared result range, or an
/// undefined or otherwise refused evaluation.
#[derive(Clone, Debug)]
pub enum ScalarOutcome {
    /// The evaluation completed this value. An operator claim's is a
    /// `Value::Integer`.
    Value(Value),
    /// The result is outside the declared result range (an integer, a
    /// decimal, a rational, a text length or a collection cardinality
    /// outside its declared bounds, or a division member outside the
    /// consumer's domain).
    OutOfRange,
    /// The evaluation is undefined: it has no mathematical value (division
    /// by zero, say).
    Undefined,
    /// The evaluation is refused for a reason other than range, such as an
    /// inexact decimal. A refusal because the result is outside its range
    /// is [`Self::OutOfRange`], never this.
    OtherRefusal,
    /// A composite equality completed this verdict and occurrence-pair
    /// count (FR-358).
    Equality(EqualityOutcome),
}

impl ScalarOutcome {
    /// Whether `self` and `other` are the same outcome: the same variant,
    /// and for two values, equal under ADR-013 O-13 semantic equality.
    pub fn same_as(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Value(left), Self::Value(right)) => same_element(left, right),
            (Self::Equality(left), Self::Equality(right)) => left == right,
            (Self::OutOfRange, Self::OutOfRange)
            | (Self::Undefined, Self::Undefined)
            | (Self::OtherRefusal, Self::OtherRefusal) => true,
            (
                Self::Value(_),
                Self::Equality(_) | Self::OutOfRange | Self::Undefined | Self::OtherRefusal,
            )
            | (
                Self::Equality(_),
                Self::Value(_) | Self::OutOfRange | Self::Undefined | Self::OtherRefusal,
            )
            | (
                Self::OutOfRange,
                Self::Value(_) | Self::Equality(_) | Self::Undefined | Self::OtherRefusal,
            )
            | (
                Self::Undefined,
                Self::Value(_) | Self::Equality(_) | Self::OutOfRange | Self::OtherRefusal,
            )
            | (
                Self::OtherRefusal,
                Self::Value(_) | Self::Equality(_) | Self::OutOfRange | Self::Undefined,
            ) => false,
        }
    }

    fn measured_bytes(&self) -> usize {
        match self {
            Self::Value(value) => value_bytes(value),
            Self::Equality(_) => 2 * std::mem::size_of::<u64>(),
            Self::OutOfRange | Self::Undefined | Self::OtherRefusal => 0,
        }
    }
}

impl PartialEq for ScalarOutcome {
    fn eq(&self, other: &Self) -> bool {
        self.same_as(other)
    }
}

impl Eq for ScalarOutcome {}

/// How an operand is named in the obligation identity (ADR-013 O-09's
/// operator-parity preimage).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OperandIdentity {
    /// The operand is a graph node: its node id.
    GraphChild(NodeKey),
    /// The operand is an IR v2 inline literal, which has no node id: it is
    /// named by the application's node id and occurrence key and by its own
    /// position, all of which the claim already holds.
    InlineLiteral,
}

/// One recorded operand and the range the harness drew it from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScalarOperand {
    /// The operand's recorded value, decoded from the witness.
    pub value: i64,
    /// The inclusive range the operand must lie in.
    pub range: IntegerInterval,
    /// How the obligation identity names the operand.
    pub identity: OperandIdentity,
}

impl ScalarOperand {
    /// A graph-node operand named by `node`, drawn from `range`.
    pub fn graph_child(value: i64, range: IntegerInterval, node: NodeKey) -> Self {
        Self {
            value,
            range,
            identity: OperandIdentity::GraphChild(node),
        }
    }

    /// An inline literal operand: its range is the singleton
    /// `(value, value)`.
    pub fn literal(value: i64) -> Self {
        let exact = Integer::from(value);
        Self {
            value,
            range: IntegerInterval::spanning(exact.clone(), exact),
            identity: OperandIdentity::InlineLiteral,
        }
    }

    fn exact(&self) -> Integer {
        Integer::from(self.value)
    }

    fn admitted(&self) -> bool {
        self.range.contains(&self.exact())
    }

    fn measured_bytes(&self) -> usize {
        std::mem::size_of::<i64>()
            + 32
            + self.range.lower().to_string().len()
            + self.range.upper().to_string().len()
    }
}

/// One filament-exact integer operator and its operands, in position order.
/// Only the operators FSL lowers to a checked application node are here;
/// integer division, remainder and modulo are added when FSL lowers them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScalarOperation {
    /// `left + right`.
    Add {
        /// The left operand.
        left: ScalarOperand,
        /// The right operand.
        right: ScalarOperand,
    },
    /// `left - right`.
    Subtract {
        /// The left operand.
        left: ScalarOperand,
        /// The right operand.
        right: ScalarOperand,
    },
    /// `left * right`.
    Multiply {
        /// The left operand.
        left: ScalarOperand,
        /// The right operand.
        right: ScalarOperand,
    },
    /// `-operand`.
    Negate {
        /// The operand.
        operand: ScalarOperand,
    },
}

impl ScalarOperation {
    /// The catalog operator.
    pub fn operator(&self) -> ScalarOperator {
        match self {
            Self::Add { .. } => ScalarOperator::Add,
            Self::Subtract { .. } => ScalarOperator::Subtract,
            Self::Multiply { .. } => ScalarOperator::Multiply,
            Self::Negate { .. } => ScalarOperator::Negate,
        }
    }

    /// The first operand and the second, where the operator takes one.
    pub(crate) fn operands(&self) -> (&ScalarOperand, Option<&ScalarOperand>) {
        match self {
            Self::Negate { operand } => (operand, None),
            Self::Add { left, right }
            | Self::Subtract { left, right }
            | Self::Multiply { left, right } => (left, Some(right)),
        }
    }

    fn measured_bytes(&self) -> usize {
        let (first, second) = self.operands();
        first.measured_bytes() + second.map_or(0, ScalarOperand::measured_bytes)
    }
}

/// The native outcome of the proved generated artifact at the recorded
/// operands, as the driver observed it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeOutcome {
    /// The artifact completed this value.
    Completed(Integer),
    /// The artifact refused because its result is outside the result
    /// range. It maps to [`ScalarOutcome::OutOfRange`].
    RefusedOutOfRange,
    /// The artifact's operator is undefined at the operands.
    Undefined,
    /// The artifact's run stopped at a limit. A generated-artifact fault.
    Incomplete,
    /// The artifact's run failed. A generated-artifact fault.
    ExecutionFault,
}

impl NativeOutcome {
    fn measured_bytes(&self) -> usize {
        match self {
            Self::Completed(value) => value.to_string().len(),
            Self::RefusedOutOfRange | Self::Undefined | Self::Incomplete | Self::ExecutionFault => {
                0
            }
        }
    }
}

/// An operator-level claim (FR-357): the generated artifact's native outcome
/// for one catalog operator at recorded operands equals the exact one,
/// compared on the proof projection only: `Completed(v)` agrees iff the exact
/// result is in range and equals `v`, `RefusedOutOfRange` iff the exact result is
/// outside the result range, `Undefined` iff the exact operator is undefined
/// there. Refusal causes and charge totals are not compared.
#[derive(Clone, Debug)]
pub struct OperatorClaim {
    /// The scalar node the operator is tied to.
    pub node: NodeKey,
    /// The catalog operator and its recorded operands, each with its range.
    pub operation: ScalarOperation,
    /// The application node's occurrence key within the package (its role
    /// and ordinal), a member of the obligation's preimage.
    pub occurrence: Origin,
    /// The CG `ObligationKind` wire string, a member of the obligation's
    /// preimage and opaque to FSL.
    pub obligation_kind: String,
    /// The proving package's range the result must lie in.
    pub result_range: IntegerInterval,
    /// The accounting limits the exact evaluation runs under.
    pub limits: ScalarLimits,
    /// The native outcome of the same proved generated artifact at the
    /// operands.
    pub generated: NativeOutcome,
}

impl OperatorClaim {
    /// The claim's identity under `obligation`: what every outcome of the
    /// replay carries as `claim()`, and what a consumer builds to compare
    /// with it.
    pub fn identity(&self, obligation: ObligationIdentity) -> OperatorIdentity {
        OperatorIdentity {
            obligation,
            node: self.node.clone(),
            operation: self.operation.clone(),
            occurrence: self.occurrence.clone(),
            obligation_kind: self.obligation_kind.clone(),
            result_range: self.result_range.clone(),
            limits: self.limits,
            generated: self.generated.clone(),
        }
    }
}

/// The identity of an operator-level claim, comprising the retained request
/// and observation fields.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperatorIdentity {
    /// The obligation the claim replays, as the request carried it.
    pub obligation: ObligationIdentity,
    /// The scalar node the operator is tied to.
    pub node: NodeKey,
    /// The operator and its operands.
    pub operation: ScalarOperation,
    /// The application node's occurrence key.
    pub occurrence: Origin,
    /// The CG `ObligationKind` wire string.
    pub obligation_kind: String,
    /// The result range.
    pub result_range: IntegerInterval,
    /// The limits the exact evaluation ran under.
    pub limits: ScalarLimits,
    /// The native outcome the claim says the exact one equals.
    pub generated: NativeOutcome,
}

/// FR-484: what the generated-code driver observed for a function-value
/// parity claim, handed to [`crate::replay_value_parity`] beside the request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueClaim {
    /// The generated outcome at the request's bindings.
    pub generated: ScalarOutcome,
}

/// The identity of a function-level value-parity claim (FR-484): every
/// retained input the request and the generated observation fixed, so two
/// claims are equal exactly when they replay the same obligation against the
/// same package, function, occurrence, bindings, limits and generated
/// observation. It is built from the request before anything is decoded, so
/// every outcome of the replay carries it, a refusal included.
#[derive(Clone, Debug)]
pub struct ValueIdentity {
    /// The obligation the claim replays, as the request carried it.
    pub obligation: ObligationIdentity,
    /// The complete raw package as supplied, including invalid input on a refusal.
    pub package: crate::ReplayPackage,
    /// The `function` replay target as the request sent it; `None` when the
    /// request carried another target (such a claim refuses before any
    /// evaluation).
    pub function: Option<QualifiedName>,
    /// The request's `occurrence_key` as sent; `None` when the request
    /// carried none.
    pub occurrence_key: Option<OccurrenceKey>,
    /// The request's `source`: the bindings of the function's declared
    /// parameters, as supplied.
    pub source: ReplaySource,
    /// The accounting limits the exact evaluation runs under.
    pub limits: ScalarLimits,
    /// The effective supplied-value ceilings A, H and B, each omitted
    /// ceiling resolved to its published default.
    pub supplied: SuppliedLimits,
    /// The generated outcome the claim says FSL's exact one equals.
    pub generated: ScalarOutcome,
}

impl ValueIdentity {
    /// Bytes this identity adds to an encoded record beyond its fixed size.
    fn measured_bytes(&self) -> usize {
        32 + self.package.bytes().len()
            + self
                .function
                .iter()
                .flat_map(|name| name.segments())
                .map(|segment| segment.as_str().len())
                .sum::<usize>()
            + self
                .occurrence_key
                .iter()
                .map(|key| 32 + key.origin().role().as_str().len())
                .sum::<usize>()
            + self.source.measured_bytes()
            + self.generated.measured_bytes()
    }

    /// The identity of the claim a consumer sent: `wire` and the driver's
    /// `claim`, exactly as [`crate::replay_value_parity`] reads them.
    pub fn sent(wire: &ReplayRequestWire, claim: &ValueClaim) -> Self {
        Self {
            obligation: wire.obligation_identity.clone(),
            package: wire.package.clone(),
            function: wire.replay_target.members.function.clone(),
            occurrence_key: wire.replay_target.occurrence_key.clone(),
            source: wire.source.clone(),
            limits: wire.effective_accounting_limits(),
            supplied: wire.supplied_limits.unwrap_or_default(),
            generated: claim.generated.clone(),
        }
    }
}

/// The identity of the claim a [`ScalarAgreement`] settles: the same value
/// the replay's report carries as its `claim()`.
#[derive(Clone, Debug)]
pub enum ScalarClaim {
    /// An operator-level claim: its operator, operands with their ranges,
    /// result range and limits.
    Operator(Box<OperatorIdentity>),
    /// A function-level claim: the function and its parameter bindings.
    Function(Box<ValueIdentity>),
    /// A composite equality-parity claim (FR-358).
    CompositeEquality(Box<CompositeIdentity>),
}

/// The claim and the agreed outcome that a [`ScalarAgreement`] retains.
#[derive(Clone)]
struct Agreed {
    claim: ScalarClaim,
    outcome: ScalarOutcome,
}

impl std::fmt::Debug for Agreed {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ScalarAgreement")
            .field("claim", &self.claim)
            .field("outcome", &self.outcome)
            .finish()
    }
}

impl AgreedScalar for Agreed {
    #[implements("FR-357-AC-10")]
    fn measured_bytes(&self) -> usize {
        let claim = match &self.claim {
            ScalarClaim::Operator(identity) => {
                2 * 32
                    + identity.operation.measured_bytes()
                    + identity.generated.measured_bytes()
                    + identity.occurrence.role().as_str().len()
                    + identity.obligation_kind.len()
                    + identity.result_range.lower().to_string().len()
                    + identity.result_range.upper().to_string().len()
            }
            ScalarClaim::Function(identity) => identity.measured_bytes(),
            ScalarClaim::CompositeEquality(identity) => identity.measured_bytes(),
        };
        claim + self.outcome.measured_bytes()
    }

    fn clone_boxed(&self) -> Box<dyn AgreedScalar> {
        Box::new(self.clone())
    }
}

pub(crate) fn scalar_agreement(claim: ScalarClaim, outcome: ScalarOutcome) -> ScalarAgreement {
    ScalarAgreement::retaining(Agreed { claim, outcome })
}

/// The claim and the outcome a [`ScalarAgreement`] retains.
pub trait ScalarAgreementView {
    /// The claim that did not reproduce. A scalar replay retains one in every
    /// agreement it builds.
    fn claim(&self) -> Option<&ScalarClaim>;

    /// The outcome both sides reached.
    fn outcome(&self) -> Option<&ScalarOutcome>;
}

impl ScalarAgreementView for ScalarAgreement {
    #[implements("FR-357-AC-10")]
    fn claim(&self) -> Option<&ScalarClaim> {
        self.agreed()
            .downcast_ref::<Agreed>()
            .map(|agreed| &agreed.claim)
    }

    #[implements("FR-357-AC-10")]
    fn outcome(&self) -> Option<&ScalarOutcome> {
        self.agreed()
            .downcast_ref::<Agreed>()
            .map(|agreed| &agreed.outcome)
    }
}

/// An operand outside the range it was drawn from, refused before any
/// evaluation (`invalid_runtime_input`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OperandRefusal {
    /// The operand's position: 0 for the first, 1 for the second.
    pub index: usize,
}

impl OperandRefusal {
    /// The catalog code of this refusal.
    pub fn code(&self) -> Code {
        Code::InvalidRuntimeInput
    }
}

/// A generated-artifact fault: the native run stopped before it produced
/// an outcome to compare.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GeneratedFault {
    /// The native run stopped at a limit.
    Incomplete,
    /// The native run failed.
    ExecutionFault,
}

/// What an operator-level replay found. None of these is a `Refuted`
/// result.
#[derive(Debug)]
pub enum OperatorParityResult {
    /// The exact outcome and the generated one differ on the proof
    /// projection: a lowering defect, a generator fault
    /// (`TerminalValue::Failed`).
    Diverged {
        /// The exact outcome.
        exact: ScalarOutcome,
        /// The generated outcome, on the proof projection.
        generated: ScalarOutcome,
        /// The accounting charges the evaluation incurred.
        charges: ScalarLimits,
    },
    /// The exact outcome equals the generated one: the counterexample does
    /// not reproduce, which is `inconclusive` with
    /// `InconclusiveCause::ScalarAgrees`, a harness defect.
    Agrees {
        /// The claim and the outcome both sides reached.
        agreement: ScalarAgreement,
        /// The accounting charges the evaluation incurred.
        charges: ScalarLimits,
    },
    /// The native run was incomplete or failed: a generated-artifact fault
    /// (`TerminalValue::Failed`), settled without any comparison.
    GeneratedFault(GeneratedFault),
    /// An operand is outside its range, so no outcome is compared.
    RefusedInput(OperandRefusal),
    /// The exact evaluation reached a limit before it produced an outcome.
    Incomplete(Box<Incomplete>),
    /// The proving context did not recompile to the claim's package, or the
    /// claim's node or operator is not that package's: refused before any
    /// evaluation, as FR-098's identity checks refuse.
    Refused(Box<ReplayRefusal>),
}

/// What an operator-level replay settled, with the full claim identity
/// carried through unchanged on every outcome, a refusal included.
#[derive(Debug)]
pub struct OperatorParityReport {
    claim: OperatorIdentity,
    result: OperatorParityResult,
}

impl OperatorParityReport {
    pub(crate) fn new(claim: OperatorIdentity, result: OperatorParityResult) -> Self {
        Self { claim, result }
    }

    /// The claim identity the request and claim carried: the obligation,
    /// scalar node, operator, operands with their ranges, result range,
    /// limits and generated outcome. A consumer checks `claim()` equals the
    /// claim it sent.
    pub fn claim(&self) -> &OperatorIdentity {
        &self.claim
    }

    /// The obligation identity the request carried.
    pub fn obligation(&self) -> ObligationIdentity {
        self.claim.obligation.clone()
    }

    /// What the replay found.
    pub fn result(&self) -> &OperatorParityResult {
        &self.result
    }

    /// The terminal value this report settles ([`OperatorParityResult::terminal_value`]).
    pub fn terminal_value(&self) -> TerminalValue {
        self.result.terminal_value()
    }
}

impl OperatorParityResult {
    /// The terminal value this result settles: `Failed` for a divergence or
    /// a generated-artifact fault, `Inconclusive(ScalarAgrees)` for an
    /// agreement, `Inconclusive(ReplayRefused)` with `invalid_runtime_input`
    /// for a refused operand and `Incomplete` for a reached limit.
    pub fn terminal_value(&self) -> TerminalValue {
        match self {
            Self::Diverged { .. } | Self::GeneratedFault(_) => TerminalValue::Failed,
            Self::Agrees { agreement, .. } => {
                TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(agreement.clone()))
            }
            Self::RefusedInput(refusal) => {
                TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(refusal.code()))
            }
            Self::Incomplete(_) => TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
            Self::Refused(refusal) => TerminalValue::from(&**refusal),
        }
    }
}

/// An exact scalar evaluation: its outcome, or the limit it reached.
pub(crate) enum Evaluated {
    Outcome(ScalarOutcome),
    Incomplete(Box<Incomplete>),
}

/// The scalar outcome of a kernel outcome. A broken checked invariant is a
/// fault.
#[deny(clippy::wildcard_enum_match_arm)]
pub(crate) fn evaluated(outcome: Outcome<Value>) -> Result<Evaluated, InternalFault> {
    Ok(match outcome {
        Outcome::Completed(value) => Evaluated::Outcome(ScalarOutcome::Value(value)),
        Outcome::Undefined(_) => Evaluated::Outcome(ScalarOutcome::Undefined),
        Outcome::Refused(refusal) => match refusal {
            Refusal::DecimalOutOfDomain { .. }
            | Refusal::DivisionOutOfDomain { .. }
            | Refusal::ModuloOutOfDomain { .. }
            | Refusal::TextLengthOutOfDomain { .. }
            | Refusal::IntegerOutOfDomain { .. }
            | Refusal::RationalOutOfDomain { .. }
            | Refusal::BoundedQuantityOutOfDomain { .. }
            | Refusal::IeeeRationalOutOfDomain { .. }
            | Refusal::CardinalityOutOfBound { .. } => {
                Evaluated::Outcome(ScalarOutcome::OutOfRange)
            }
            Refusal::InexactDecimal { .. }
            | Refusal::InexactConversion { .. }
            | Refusal::IeeeNotExact { .. }
            | Refusal::IeeeNanPayloadNotRepresentable { .. }
            | Refusal::ForeignReference { .. } => Evaluated::Outcome(ScalarOutcome::OtherRefusal),
            Refusal::CheckedInvariant { cause } => {
                return Err(InternalFault::from_kernel(
                    "replay",
                    "scalar-evaluation-keeps-its-checked-invariants",
                    cause,
                ))
            }
        },
        Outcome::Incomplete(incomplete) => Evaluated::Incomplete(Box::new(incomplete)),
    })
}

/// The comparison of an operator-level claim, once its proving context is
/// admitted. Each operand is admitted against its range first (a miss is
/// [`OperatorParityResult::RefusedInput`], with nothing evaluated); the
/// filament-exact operator then runs on the operands under the claim's limits,
/// with `result_range` as its result bound, and its outcome is compared with
/// the generated one on the proof projection.
///
/// The caller projects the original evaluation meter into its accounting
/// record after the operator runs and before its outcome is classified.
///
/// The only `Err` is a broken filament-exact invariant.
#[implements("FR-357-AC-7", "FR-357-AC-8", "FR-357-AC-9", "FR-357-AC-10")]
pub(crate) fn compare(
    claim: &OperatorIdentity,
    consumed: fn(&Meter) -> ScalarLimits,
) -> Result<OperatorParityResult, InternalFault> {
    let generated = match &claim.generated {
        NativeOutcome::Completed(value) => ScalarOutcome::Value(Value::Integer(value.clone())),
        NativeOutcome::RefusedOutOfRange => ScalarOutcome::OutOfRange,
        NativeOutcome::Undefined => ScalarOutcome::Undefined,
        NativeOutcome::Incomplete => {
            return Ok(OperatorParityResult::GeneratedFault(
                GeneratedFault::Incomplete,
            ))
        }
        NativeOutcome::ExecutionFault => {
            return Ok(OperatorParityResult::GeneratedFault(
                GeneratedFault::ExecutionFault,
            ))
        }
    };
    let (first, second) = claim.operation.operands();
    for (index, operand) in std::iter::once(first).chain(second).enumerate() {
        if !operand.admitted() {
            return Ok(OperatorParityResult::RefusedInput(OperandRefusal { index }));
        }
    }
    let mut meter = Meter::new(claim.limits);
    let range = &claim.result_range;
    let outcome = match &claim.operation {
        ScalarOperation::Add { left, right } => evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&left.exact(), &right.exact()),
            Some(range),
            &mut meter,
        ),
        ScalarOperation::Subtract { left, right } => evaluate_integer_arithmetic(
            IntegerArithmetic::Subtract(&left.exact(), &right.exact()),
            Some(range),
            &mut meter,
        ),
        ScalarOperation::Multiply { left, right } => evaluate_integer_arithmetic(
            IntegerArithmetic::Multiply(&left.exact(), &right.exact()),
            Some(range),
            &mut meter,
        ),
        ScalarOperation::Negate { operand } => evaluate_integer_arithmetic(
            IntegerArithmetic::Negate(&operand.exact()),
            Some(range),
            &mut meter,
        ),
    };
    let charges = consumed(&meter);
    let exact = match evaluated(as_value(outcome))? {
        Evaluated::Outcome(exact) => exact,
        Evaluated::Incomplete(incomplete) => {
            return Ok(OperatorParityResult::Incomplete(incomplete))
        }
    };
    Ok(if !exact.same_as(&generated) {
        OperatorParityResult::Diverged {
            exact,
            generated,
            charges,
        }
    } else {
        OperatorParityResult::Agrees {
            agreement: scalar_agreement(ScalarClaim::Operator(Box::new(claim.clone())), exact),
            charges,
        }
    })
}

/// A kernel integer outcome as a kernel value outcome.
fn as_value(outcome: Outcome<Integer>) -> Outcome<Value> {
    match outcome {
        Outcome::Completed(integer) => Outcome::Completed(Value::Integer(integer)),
        Outcome::Undefined(undefined) => Outcome::Undefined(undefined),
        Outcome::Refused(refusal) => Outcome::Refused(refusal),
        Outcome::Incomplete(incomplete) => Outcome::Incomplete(incomplete),
    }
}

#[cfg(test)]
mod terminal_record_tests;

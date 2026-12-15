// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scalar claim data and the checked comparison retained by an inconclusive record.
use filament_exact::NodeKey;
use filament_exact::{
    Integer, IntegerInterval, Origin, ScalarLimits, Value,
};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::supplied_stop::SuppliedLimits;
use crate::result::{same_element, value_bytes, ReplaySource, ReplaySourceExt as _};
use fsl_foundation::QualifiedName;
use fsl_package_base::ObligationIdentity;
use ix_trace_rs::implements;

mod composite;

pub use composite::{
    CompositeEvidence, CompositeIdentity, CompositeParityClaim, EqualityOutcome, FalsifiedParity,
    NativeCause, NativeParityObservation, Refinement, VerifiedShadow,
};
/// The catalog operator of a [`ScalarOperation`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarOperator {
    /// `filament.op.integer.add`.
    Add,
    /// `filament.op.integer.sub`.
    Subtract,
    /// `filament.op.integer.mul`.
    Multiply,
    /// `filament.op.integer.negate`.
    Negate,
}

/// The outcome of one scalar evaluation, FSL's exact one or the generated
/// code's: a value, a result outside the declared result range, or an
/// undefined or otherwise refused evaluation.
#[derive(Clone, Debug)]
pub enum ScalarOutcome {
    /// The evaluation completed this value. An operator claim's is a
    /// `Value::Integer`.
    Value(Box<Value>),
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

    /// Return the exact integer represented by this operand.
    #[implements("FR-357-AC-7")]
    pub fn exact(&self) -> Integer {
        Integer::from(self.value)
    }

    /// Whether the exact operand lies within its admitted interval.
    #[implements("FR-357-AC-9")]
    pub fn admitted(&self) -> bool {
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
    pub fn operands(&self) -> (&ScalarOperand, Option<&ScalarOperand>) {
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
/// parity claim, handed to `replay_value_parity` beside the request.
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
    pub package: crate::request::package::ReplayPackage,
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

    /// Read the unvalidated claim exactly as supplied, including refused inputs.
    pub fn sent(wire: &impl ValueClaimSource, claim: &ValueClaim) -> Self {
        wire.sent_identity(claim)
    }
}

/// Projection of raw request fields, before replay makes a decision.
pub trait ValueClaimSource {
    /// Read the original wire fields and generated observation.
    fn sent_identity(&self, claim: &ValueClaim) -> ValueIdentity;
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

/// An inconclusive agreement retains the exact claim and its equal outcome.
/// The same closed data determines its encoded size.
#[derive(Clone)]
pub struct ScalarAgreement(Box<Agreed>);

impl std::fmt::Debug for ScalarAgreement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl ScalarAgreement {
    /// Compare a completed exact evaluation with the observation in its claim.
    /// Return the original outcome on divergence, without constructing an agreement.
    #[implements("FR-357-AC-10")]
    pub fn compare(claim: ScalarClaim, outcome: ScalarOutcome) -> Result<Self, ScalarOutcome> {
        let same = match &claim {
            ScalarClaim::Function(value) => value.generated.same_as(&outcome),
            ScalarClaim::Operator(operator) => match (&operator.generated, &outcome) {
                (NativeOutcome::Completed(generated), ScalarOutcome::Value(exact)) => {
                    matches!(exact.as_ref(), Value::Integer(exact) if generated == exact)
                }
                (NativeOutcome::Undefined, ScalarOutcome::Undefined)
                | (NativeOutcome::RefusedOutOfRange, ScalarOutcome::OutOfRange) => true,
                _ => false,
            },
            ScalarClaim::CompositeEquality(identity) => matches!(
                (&identity.evidence, &outcome),
                (CompositeEvidence::Falsified(item), ScalarOutcome::Equality(exact)) if item.shadow == *exact
            ),
        };
        if same {
            Ok(Self(Box::new(Agreed { claim, outcome })))
        } else {
            Err(outcome)
        }
    }

    test_support_public!(pub(crate),
    /// Count the claim, operands and outcome actually retained.
    #[implements("FR-357-AC-10")]
    fn measured_bytes(&self) -> usize {
        let claim = match &self.0.claim {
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
        claim + self.0.outcome.measured_bytes()
    }
    );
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
        Some(&self.0.claim)
    }

    #[implements("FR-357-AC-10")]
    fn outcome(&self) -> Option<&ScalarOutcome> {
        Some(&self.0.outcome)
    }
}

#[cfg(test)]
mod value_tests {
    use super::*;
    use ix_trace_rs::trace;

    fn function_claim(generated: ScalarOutcome) -> ScalarClaim {
        ScalarClaim::Function(Box::new(ValueIdentity {
            obligation: ObligationIdentity::new(crate::test_support::fixture_node(1), None, 0),
            package: crate::request::package::ReplayPackage::read(b"{}", 2)
                .expect("raw claim metadata is readable"),
            function: Some(
                QualifiedName::new(vec![filament_exact::Identifier::new("f").unwrap()]).unwrap(),
            ),
            occurrence_key: None,
            source: ReplaySource::Input(Vec::new()),
            limits: ScalarLimits {
                integer_bits: 1,
                decimal_digits: 1,
                scale_expansion: 1,
                text_input_bytes: 1,
                text_scalars: 1,
                normalized_scalars: 1,
                unit_edges: 1,
                value_occurrences: 1,
                work_units: 1,
                result_units: 1,
                projection_bytes: 1,
            },
            supplied: SuppliedLimits::default(),
            generated,
        }))
    }

    #[test]
    #[trace("FR-357-AC-10")]
    fn boxed_value_agreement_retains_value_and_counts_content_bytes() {
        // Six UTF-8 bytes per repetition; this is content, not a Box pointer.
        let outcome = ScalarOutcome::Value(Box::new(Value::String("Aλ雪".repeat(16))));
        assert_eq!(outcome.measured_bytes(), 96);
        let equal = ScalarOutcome::Value(Box::new(Value::String("Aλ雪".repeat(16))));
        let unequal = ScalarOutcome::Value(Box::new(Value::String("Aλ雪".repeat(16) + "!")));
        assert!(outcome.same_as(&equal));
        assert_eq!(outcome, equal);
        assert!(!outcome.same_as(&unequal));
        assert_ne!(outcome, unequal);

        let ScalarOutcome::Value(value) = &outcome else {
            panic!("the fixture must retain a real value");
        };
        let original = std::ptr::from_ref(value.as_ref());
        let claim = function_claim(equal);
        let ScalarClaim::Function(identity) = &claim else {
            panic!("the fixture must retain its function claim");
        };
        let claim_bytes = identity.measured_bytes();
        let agreement =
            ScalarAgreement::compare(claim, outcome).expect("equal value contents must agree");
        assert_eq!(agreement.measured_bytes(), claim_bytes + 96);
        let Some(ScalarOutcome::Value(value)) = agreement.outcome() else {
            panic!("the agreement must retain the exact value");
        };
        assert!(std::ptr::eq(value.as_ref(), original));
        assert!(matches!(value.as_ref(), Value::String(text) if text == &"Aλ雪".repeat(16)));

        let copied = agreement.clone();
        assert_eq!(copied.outcome(), agreement.outcome());
        assert_eq!(copied.measured_bytes(), agreement.measured_bytes());
    }

    #[test]
    #[trace("FR-357-AC-10")]
    fn boxed_value_divergence_returns_the_original_unequal_outcome() {
        let generated = ScalarOutcome::Value(Box::new(Value::String("Aλ雪".repeat(16))));
        let outcome = ScalarOutcome::Value(Box::new(Value::String("Aλ雪".repeat(16) + "!")));
        let ScalarOutcome::Value(value) = &outcome else {
            panic!("the fixture must retain a real value");
        };
        let original = std::ptr::from_ref(value.as_ref());
        let returned = ScalarAgreement::compare(function_claim(generated.clone()), outcome)
            .expect_err("unequal value contents must not construct an agreement");
        assert_ne!(returned, generated);
        assert_eq!(returned.measured_bytes(), 97);
        let ScalarOutcome::Value(value) = returned else {
            panic!("divergence must return its original value");
        };
        assert!(std::ptr::eq(value.as_ref(), original));
        assert!(
            matches!(value.as_ref(), Value::String(text) if text == &("Aλ雪".repeat(16) + "!"))
        );
    }
}

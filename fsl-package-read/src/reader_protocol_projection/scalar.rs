// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scalar applications whose laws and conversion targets are carried by the
//! admitted operation. Both reader entry points use the same projection.

use super::operation::{Scalar, Target, TextSource};
use super::*;
use filament_contract_model::{CheckedApplicationOperation, CheckedOperationMember, LawRole};
use filament_exact::{IeeeWidth, RoundingMode};
use fsl_semantics::value::DefinitionRole;

impl ReaderBuilder<'_, '_> {
    /// IR selects laws against the lock. Pin the actual authority and identity
    /// the native operation implements, including in packages with opaque laws.
    #[implements("FR-390-AC-41", "FR-226-AC-13")]
    fn scalar_laws(
        &self,
        operation: &CheckedApplicationOperation,
        expected: &[LawRole],
    ) -> Result<(), BuildError> {
        let read = operation
            .read()
            .map_err(|_| fault("reader-scalar-operation-is-admitted"))?;
        if read.laws.len() != expected.len() {
            return Err(fault("reader-scalar-has-exact-law-count").into());
        }
        for (law, role) in read.laws.iter().zip(expected) {
            self.work(1)?;
            let definition = match role {
                LawRole::TextProfile => DefinitionRole::TextProfile,
                LawRole::IeeeProfile => DefinitionRole::IeeeProfile,
                _ => return Err(fault("reader-scalar-law-has-profile-role").into()),
            };
            let (authority, identity) = DefinitionRole::reference_parts(definition);
            if law.role != *role
                || !self.same_text(&law.definition.authority, authority)?
                || !self.same_text(&law.definition.identity, identity)?
            {
                return Err(fault("reader-scalar-has-selected-profile").into());
            }
        }
        Ok(())
    }

    fn operand_type(&self, index: usize) -> Result<&ValueType, BuildError> {
        self.nodes
            .get(index)
            .map(|node| &node.value_type)
            .ok_or_else(|| fault("reader-scalar-operand-is-projected").into())
    }

    #[implements("FR-390-AC-41", "FR-093-AC-6")]
    pub(super) fn text_profile(
        &self,
        operation: &CheckedApplicationOperation,
        children: &[usize],
    ) -> Result<(), BuildError> {
        self.scalar_laws(operation, &[LawRole::TextProfile])?;
        let mode = operation
            .mode()
            .map_err(|_| fault("reader-text-mode-is-admitted"))?
            .filter(|mode| mode.kind == OperationModeKind::TextProfile)
            .ok_or_else(|| fault("reader-text-has-profile-mode"))?;
        for child in children {
            self.work(1)?;
            let ValueType::Text(text) = self.operand_type(*child)? else {
                return Err(fault("reader-text-operand-is-text").into());
            };
            if !self.same_text(mode.value, text.profile().as_str())? {
                return Err(fault("reader-text-profile-matches-operand").into());
            }
        }
        Ok(())
    }

    #[implements("FR-390-AC-41", "FR-226-AC-13")]
    fn conversion_target(
        &self,
        id: &CheckedNodeId,
        operation: &CheckedApplicationOperation,
    ) -> Result<ValueType, BuildError> {
        let read = operation
            .read()
            .map_err(|_| fault("reader-conversion-is-admitted"))?;
        let Some(CheckedOperationMember::TypeArgument { declaration, .. }) = read.member else {
            return Err(fault("reader-conversion-has-type-argument").into());
        };
        if !self
            .types()
            .same_id(&self.node(id)?.semantic_type, declaration)
            .ok_or(BuildError::Preparation)?
        {
            return Err(fault("reader-conversion-type-argument-is-result").into());
        }
        self.value_type(id)
    }

    #[implements("FR-390-AC-41")]
    fn parse_scalar(
        &self,
        id: &CheckedNodeId,
        operation: &CheckedApplicationOperation,
        source: TextSource,
        target: Target,
        child: usize,
    ) -> Result<NodeKind<usize, CheckedLiteral>, BuildError> {
        let float = matches!(target, Target::Float(_));
        let laws: &[LawRole] = match (source, self.operand_type(child)?, float) {
            (TextSource::String, ValueType::String, false) => &[],
            (TextSource::String, ValueType::String, true) => &[LawRole::IeeeProfile],
            (TextSource::Text, ValueType::Text(_), false) => &[LawRole::TextProfile],
            (TextSource::Text, ValueType::Text(_), true) => {
                &[LawRole::TextProfile, LawRole::IeeeProfile]
            }
            _ => return Err(fault("reader-conversion-has-declared-source").into()),
        };
        self.scalar_laws(operation, laws)?;
        let descriptor = self.conversion_target(id, operation)?;
        let rounding = match (target, &descriptor) {
            (Target::Integer, ValueType::Integer | ValueType::Int(_))
            | (Target::Rational, ValueType::Rational(_)) => None,
            (Target::Quantity, ValueType::Quantity(_)) => Some(RoundingMode::Exact),
            (Target::Decimal, ValueType::Decimal(decimal)) => Some(decimal.rounding()),
            (Target::Float(width), ValueType::Float(float)) if float.width() == width => {
                Some(float.rounding())
            }
            _ => return Err(fault("reader-conversion-has-declared-target").into()),
        };
        if let Some(rounding) = rounding {
            if ieee_rounding(operation)? != rounding {
                return Err(fault("reader-conversion-rounding-matches-target").into());
            }
        }
        Ok(NodeKind::ConvertText(descriptor, child))
    }

    #[implements("FR-390-AC-41", "FR-226-AC-13")]
    pub(super) fn scalar_operation(
        &mut self,
        id: &CheckedNodeId,
        kind: Scalar,
        operation: &CheckedApplicationOperation,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &NodeMap<usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        let children = self.project_arguments(id, Some(arguments), context, locals)?;
        let unary = || match children.as_slice() {
            [child] => Ok(*child),
            _ => Err(fault("reader-scalar-has-one-operand")),
        };
        let node = match kind {
            Scalar::TextSize => {
                let child = unary()?;
                self.text_profile(operation, &children)?;
                NodeKind::Size(child)
            }
            Scalar::Parse(source, target) => {
                self.parse_scalar(id, operation, source, target, unary()?)?
            }
            Scalar::Round => {
                let target = self.conversion_target(id, operation)?;
                let ValueType::Decimal(decimal) = &target else {
                    return Err(fault("reader-rounding-has-decimal-target").into());
                };
                if ieee_rounding(operation)? != decimal.rounding() {
                    return Err(fault("reader-decimal-rounding-matches-target").into());
                }
                self.admit_type_copy(&target)?;
                NodeKind::ConvertDecimal(
                    unary()?,
                    decimal.checked_copy(self.index.bounds, self.index.storage)?,
                )
            }
            Scalar::RationalNarrow => {
                let child = unary()?;
                let source = self.copy_type(self.operand_type(child)?)?;
                let target = self.conversion_target(id, operation)?;
                if !matches!(
                    (&source, &target),
                    (ValueType::Rational(_), ValueType::Rational(_))
                ) {
                    return Err(fault("reader-narrowing-has-rational-types").into());
                }
                NodeKind::ConvertScalar(
                    filament_exact::StorageBox::admitted(
                        EqualityOperand::converted(source, target),
                        self.index.bounds,
                        self.index.storage,
                    )?,
                    child,
                )
            }
            Scalar::ToRational => {
                self.scalar_laws(operation, &[LawRole::IeeeProfile])?;
                let target = self.conversion_target(id, operation)?;
                let ValueType::Rational(domain) = &target else {
                    return Err(fault("reader-ieee-conversion-has-rational-target").into());
                };
                self.admit_type_copy(&target)?;
                NodeKind::IeeeToRational(
                    unary()?,
                    domain.checked_copy(self.index.bounds, self.index.storage)?,
                )
            }
            Scalar::Fma(width) => {
                let [a, b, c] = children.as_slice() else {
                    return Err(fault("reader-fma-has-three-operands").into());
                };
                self.scalar_laws(operation, &[LawRole::IeeeProfile])?;
                self.ieee_width_matches(id, width)?;
                let rounding = ieee_rounding(operation)?;
                match width {
                    IeeeWidth::Binary32 => NodeKind::IeeeFloat32Fma(rounding, *a, *b, *c),
                    IeeeWidth::Binary64 => NodeKind::IeeeFloat64Fma(rounding, *a, *b, *c),
                }
            }
            Scalar::NegateQuantity => NodeKind::QuantityNegate(unary()?),
            Scalar::Scale => {
                let [quantity, factor] = children.as_slice() else {
                    return Err(fault("reader-scale-has-quantity-and-factor").into());
                };
                NodeKind::QuantityScale {
                    quantity: *quantity,
                    factor: *factor,
                }
            }
            Scalar::ScaleDivide => {
                let [quantity, factor] = children.as_slice() else {
                    return Err(fault("reader-scale-divide-has-quantity-and-factor").into());
                };
                NodeKind::QuantityScaleDiv {
                    quantity: *quantity,
                    factor: *factor,
                }
            }
        };
        Ok((node, children))
    }
}

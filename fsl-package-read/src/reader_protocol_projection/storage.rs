// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow the original reader arena's actual native storage inputs.

use filament_checked::node::{CheckedLiteral, RecordField};
use filament_checked::NodeKind;
use filament_exact::{NodeKey, Value, ValueType};
use ix_trace_rs::implements;

/// Original native storage roots, without a copy, ledger or allowance.
///
/// The consumer owns admission and keeper/reference slots. Borrowed callbacks
/// do not imply that an input or fresh product was retained for free. A field
/// callback keeps the original opaque RecordField so the consumer can preadmit
/// its public owned declaration getter before that actual shallow copy.
pub trait ReaderStorageSink<'input> {
    /// The caller's unchanged error.
    type Error;
    /// Before original cursor acquisition/advance or metadata dispatch.
    fn work(&mut self, units: u64) -> Result<(), Self::Error>;
    /// An actual native literal, not a source-value reconstruction.
    fn value(&mut self, value: &'input Value) -> Result<(), Self::Error>;
    /// The original native type metadata at this particular input position.
    fn value_type(&mut self, value: &'input ValueType) -> Result<(), Self::Error>;
    /// An original structural node handle.
    fn node(&mut self, node: &'input NodeKey) -> Result<(), Self::Error>;
    /// The original record-field owner. Its public declaration getter clones
    /// one native NodeKey; it is not an allocation-free borrowed key view.
    fn record_field(&mut self, field: &'input RecordField) -> Result<(), Self::Error>;
}

impl super::ReaderProtocolProjection {
    /// Visit actual owned arena inputs, function metadata, binders and
    /// occurrences without cloning or reconstructing them. The opaque equality
    /// plan's input roots are lent separately by its authenticated Bare owner
    /// through try_for_each_projection_equality_input_with_work. The actual
    /// factory uses BOTH views; a Boolean output type is not plan coverage.
    ///
    /// # Errors
    /// The first original callback error, before the declined cursor action.
    #[implements("FR-226-AC-13")]
    pub fn visit_storage_inputs<'input, S: ReaderStorageSink<'input>>(
        &'input self,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        sink.work(1)?;
        let mut nodes = self.nodes.iter();
        loop {
            sink.work(1)?;
            let Some(node) = nodes.next() else { break };
            sink.value_type(&node.value_type)?;
            if let Some(key) = &node.key {
                sink.node(key)?;
            }
            if let Some(occurrence) = &node.occurrence {
                sink.node(occurrence.node())?;
            }
            visit_kind(&node.kind, sink)?;
        }
        sink.work(1)?;
        let mut functions = self.functions.iter();
        loop {
            sink.work(1)?;
            let Some(function) = functions.next() else {
                break;
            };
            sink.node(&function.key)?;
            if let Some(result) = &function.result_type {
                sink.value_type(result)?;
            }
            sink.work(1)?;
            let mut parameters = function.parameters.iter();
            loop {
                sink.work(1)?;
                let Some(parameter) = parameters.next() else {
                    break;
                };
                sink.node(&parameter.node)?;
                sink.value_type(&parameter.value_type)?;
            }
        }
        sink.work(1)?;
        let mut locals = self.locals.keys();
        loop {
            sink.work(1)?;
            let Some(local) = locals.next() else { break };
            sink.node(local)?;
        }
        if let Some(selected) = &self.selected_function_node {
            sink.node(selected)?;
        }
        Ok(())
    }
}

#[implements("FR-226-AC-13", "FR-063-AC-1")]
fn visit_kind<'input, S: ReaderStorageSink<'input>>(
    kind: &'input NodeKind<usize, CheckedLiteral>,
    sink: &mut S,
) -> Result<(), S::Error> {
    sink.work(1)?;
    match kind {
        #[cfg(seam_probe)]
        NodeKind::__SeamProbe => Ok(()),
        NodeKind::Literal(literal) => sink.value(&literal.0),
        NodeKind::Field { field, .. } => sink.record_field(field),
        NodeKind::TupleProject { declaration, .. }
        | NodeKind::Tuple { declaration, .. }
        | NodeKind::Record { declaration, .. }
        | NodeKind::Case { declaration, .. }
        | NodeKind::UnionValue { declaration, .. } => sink.node(declaration),
        NodeKind::ImportedCall { callee, .. } => sink.node(callee),
        NodeKind::PlaceReference { place, .. } => sink.node(place),
        NodeKind::Collection { collection_type, .. } => sink.value_type(collection_type.element()),
        NodeKind::Map { map_type, .. } => {
            sink.value_type(map_type.key())?;
            sink.value_type(map_type.values())
        }
        NodeKind::ConvertCollection { target, .. } => sink.value_type(target.element()),
        NodeKind::ConvertText(target, _) => sink.value_type(target),
        NodeKind::ConvertScalar(operand, _) => {
            sink.value_type(operand.source())?;
            if let Some(target) = operand.target() { sink.value_type(target)?; }
            Ok(())
        }
        // Equality's private checked value is covered by its actual admitted
        // input-owner view, not its output Boolean or a copied plan inspector.
        NodeKind::Equality(..)
        // Remaining fields are owned scalar/text/EffectiveId/FieldRef or
        // declaration-wire data, Copy selections, or arena child positions.
        // They hold no independent native NodeKey/std-descriptor/enum root.
        | NodeKind::ReferenceLiteral { .. }
        | NodeKind::Coerce(..)
        | NodeKind::StepIdentityProject { .. }
        | NodeKind::Local(..)
        | NodeKind::Let { .. }
        | NodeKind::If { .. }
        | NodeKind::Arithmetic(..)
        | NodeKind::IntegerDivision { .. }
        | NodeKind::Negate(..)
        | NodeKind::Divide { .. }
        | NodeKind::Rational { .. }
        | NodeKind::RationalNegate(..)
        | NodeKind::Decimal { .. }
        | NodeKind::DecimalNegate(..)
        | NodeKind::Ieee(..)
        | NodeKind::IeeeSquareRoot(..)
        | NodeKind::IeeeFloat32Fma(..)
        | NodeKind::IeeeFloat64Fma(..)
        | NodeKind::Quantity(..)
        | NodeKind::QuantityScale { .. }
        | NodeKind::QuantityScaleDiv { .. }
        | NodeKind::QuantityNegate(..)
        | NodeKind::QuantityPower(..)
        | NodeKind::ConvertDecimal(..)
        | NodeKind::Order(..)
        | NodeKind::IeeeNumericEquality(..)
        | NodeKind::IeeeTotalOrder(..)
        | NodeKind::IeeeBitIdentical(..)
        | NodeKind::Connective(..)
        | NodeKind::Not(..)
        | NodeKind::Index { .. }
        | NodeKind::Attribute { .. }
        | NodeKind::Navigate { .. }
        | NodeKind::Present(..)
        | NodeKind::PlacePresence { .. }
        | NodeKind::SlotPresence { .. }
        | NodeKind::Value(..)
        | NodeKind::OptionSome(..)
        | NodeKind::Call { .. }
        | NodeKind::IeeeToRational(..)
        | NodeKind::Query { .. }
        | NodeKind::Flatten(..)
        | NodeKind::Fold { .. }
        | NodeKind::Size(..)
        | NodeKind::Contains(..)
        | NodeKind::BytesLength(..)
        | NodeKind::BytesConcat(..)
        | NodeKind::DropFirst(..)
        | NodeKind::RemoveOne(..)
        | NodeKind::AllInstances { .. }
        | NodeKind::Lookup { .. }
        | NodeKind::Dispatch { .. }
        | NodeKind::StepRead { .. }
        | NodeKind::Pre(..)
        | NodeKind::Reaches { .. }
        | NodeKind::ReachesEnd { .. }
        | NodeKind::ProtocolReference { .. }
        | NodeKind::PopulationObjects { .. }
        | NodeKind::NamedPopulation { .. }
        | NodeKind::History { .. }
        | NodeKind::Seq { .. } => Ok(()),
    }
}

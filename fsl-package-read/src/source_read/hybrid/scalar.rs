// SPDX-License-Identifier: AGPL-3.0-or-later
//! One original scalar-domain reader, borrowing its actual preparation caller.
use ix_trace_rs::implements;

use super::*;
use crate::reader_protocol_projection::preparation::native_type::NativeTypeProvision;
use crate::reader_protocol_projection::{ReaderProvision, TypeError};

struct Reader<'a> {
    package: &'a CheckedPackageV2,
    caller: Option<&'a dyn ReaderProvision>,
    native: Option<&'a dyn NativeTypeProvision>,
    /// The read's bounds and storage owner, where neither provision lends
    /// its own.
    exact: Option<(
        &'a filament_exact::Bounds,
        &'a filament_exact::StorageBudget,
    )>,
}
impl Reader<'_> {
    /// `construct`'s value under the bounds and storage owner of this read's
    /// provision; a stop is the provision's first failure.
    fn exact<T>(
        &self,
        construct: impl FnOnce(
            &filament_exact::Bounds,
            &filament_exact::StorageBudget,
        ) -> Result<T, filament_exact::Stop>,
    ) -> Result<T, TypeError> {
        if let Some(native) = self.native {
            return crate::reader_protocol_projection::preparation::native_type::exact_with(
                native, construct,
            );
        }
        if let Some(caller) = self.caller {
            return construct(caller.bounds(), caller.storage_budget()).map_err(|stop| {
                caller.stop(stop);
                TypeError::Preparation
            });
        }
        match self.exact {
            Some((bounds, storage)) => construct(bounds, storage).map_err(TypeError::Stopped),
            None => Err(fault("reader-decimal-range-has-bounds")),
        }
    }
    #[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
    fn work(&self, units: usize) -> Result<(), TypeError> {
        if let Some(native) = self.native {
            native.work(units)?;
        }
        if let Some(caller) = self.caller {
            caller.work(units).map_err(|_| TypeError::Preparation)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
    fn node(&self, id: &CheckedNodeId) -> Result<Option<&CheckedSemanticNodeV2>, TypeError> {
        for node in &self.package.resolved_graph().nodes {
            self.work(1)?;
            let same = if let Some(native) = self.native {
                native.compare_ids(&node.node_id, id)?.is_eq()
            } else {
                match self.caller {
                    Some(caller) => caller
                        .compare_ids(&node.node_id, id)
                        .map_err(|_| TypeError::Preparation)?
                        .is_eq(),
                    None => node.node_id == *id,
                }
            };
            if same {
                return Ok(Some(node));
            }
        }
        Ok(None)
    }
    #[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
    fn kind(&self, id: &CheckedNodeId) -> Result<Option<CheckedNodeKind>, TypeError> {
        if let Some(native) = self.native {
            return native.kind(self.package, id);
        }
        match self.caller {
            Some(caller) => caller
                .node_kind(self.package, id)
                .map_err(|_| TypeError::Preparation),
            None => Ok(self.package.node_kind(id)),
        }
    }
    #[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
    fn member<'a>(&self, body: &'a CheckedTerm, name: &str) -> Result<&'a str, TypeError> {
        let value = super::bound_using(body, name, &mut |units| self.work(units))?
            .ok_or_else(|| fault("reader-decimal-range-has-typed-members"))?;
        self.work(1)?;
        let CheckedTerm::Literal { value, .. } = value else {
            return Err(fault("reader-decimal-range-has-typed-members"));
        };
        value
            .as_str()
            .ok_or_else(|| fault("reader-decimal-range-has-typed-members"))
    }
    #[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
    fn integer(&self, body: &CheckedTerm, name: &str) -> Result<Integer, TypeError> {
        let text = self.member(body, name)?;
        let parsed = if let Some(native) = self.native {
            native.parse_integer(text)?
        } else {
            match self.caller {
                Some(caller) => caller
                    .parse_integer(text)
                    .map_err(|_| TypeError::Preparation)?,
                None => {
                    self.exact(|bounds, storage| crate::exact::integer(text, bounds, storage))?
                }
            }
        };
        parsed.ok_or_else(|| fault("reader-decimal-range-coefficient-is-an-integer"))
    }
    #[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
    fn scale(&self, body: &CheckedTerm, name: &str) -> Result<u64, TypeError> {
        let text = self.member(body, name)?;
        self.work(text.len())?;
        text.parse()
            .map_err(|_| fault("reader-decimal-range-scale-is-a-nonnegative-integer"))
    }
}
#[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
fn fault(invariant: &'static str) -> TypeError {
    TypeError::Fault(InternalFault::new("FR-390", invariant))
}

#[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn float_rounding_type(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
    caller: Option<&dyn ReaderProvision>,
    native: Option<&dyn NativeTypeProvision>,
) -> Result<ValueType, TypeError> {
    let reader = Reader {
        package,
        caller,
        native,
        exact: None,
    };
    let node = reader
        .node(id)?
        .ok_or_else(|| fault("reader-float-rounding-node-is-admitted"))?;
    if !matches!(
        reader.kind(id)?,
        Some(CheckedNodeKind::BoundedDomain(
            BoundedDomainForm::FloatRounding
        ))
    ) {
        return Err(fault(
            "reader-float-rounding-node-is-a-float-rounding-domain",
        ));
    }
    // The original float-domain reader uses the same bound/text policy, but
    // its named invariant differs from Decimal's missing-member invariant.
    let code = reader
        .member(&node.body, "rounding")
        .map_err(|original| match original {
            TypeError::Preparation => original,
            _ => fault("reader-float-rounding-binds-a-rounding-mode"),
        })?;
    reader.work(code.len())?;
    let rounding = RoundingMode::from_code(code)
        .ok_or_else(|| fault("reader-float-rounding-mode-is-catalogued"))?;
    let width = match reader.kind(&node.semantic_type)? {
        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Float32)) => IeeeWidth::Binary32,
        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Float64)) => IeeeWidth::Binary64,
        _ => return Err(fault("reader-float-rounding-type-is-a-float")),
    };
    Ok(ValueType::Float(FloatType::new(width, rounding)))
}

#[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn decimal_range_type(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
    caller: Option<&dyn ReaderProvision>,
    native: Option<&dyn NativeTypeProvision>,
    exact: Option<(&filament_exact::Bounds, &filament_exact::StorageBudget)>,
) -> Result<ValueType, TypeError> {
    let reader = Reader {
        package,
        caller,
        native,
        exact,
    };
    if !matches!(
        reader.kind(id)?,
        Some(CheckedNodeKind::BoundedDomain(
            BoundedDomainForm::DecimalRange
        ))
    ) {
        return Err(fault("reader-decimal-type-is-a-decimal-range"));
    }
    let node = reader
        .node(id)?
        .ok_or_else(|| fault("reader-decimal-range-node-is-admitted"))?;
    let code = reader.member(&node.body, "rounding")?;
    reader.work(code.len())?;
    let rounding = RoundingMode::from_code(code)
        .ok_or_else(|| fault("reader-decimal-range-rounding-is-catalogued"))?;
    let lower = reader.integer(&node.body, "coefficient_min")?;
    let upper = reader.integer(&node.body, "coefficient_max")?;
    let scale_min = reader.scale(&node.body, "scale_min")?;
    let scale_max = reader.scale(&node.body, "scale_max")?;
    // Integer's original Ord reads its canonical native limb slices. Admit
    // both possible scans before the original domain validates its bounds.
    let limbs = lower
        .copy_footprint()
        .limbs
        .checked_add(upper.copy_footprint().limbs)
        .ok_or_else(|| {
            if let Some(native) = native {
                native.overflow();
            }
            if let Some(caller) = caller {
                caller.overflow();
            }
            TypeError::Preparation
        })?;
    reader.work(limbs)?;
    reader.work(1)?;
    reader
        .exact(|bounds, storage| {
            DecimalType::from_bounds(
                lower, upper, scale_min, scale_max, rounding, bounds, storage,
            )
        })?
        .map(ValueType::Decimal)
        .map_err(|_| fault("reader-decimal-range-bounds-are-valid"))
}

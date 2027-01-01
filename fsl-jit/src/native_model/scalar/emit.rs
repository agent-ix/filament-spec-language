// SPDX-License-Identifier: AGPL-3.0-or-later
//! Visit ordered action positions directly on a packed predecessor.

use super::{
    read_bits, write_lane, Action, ArithmeticComparison, PackedArithmeticField, Plan,
    PreparedArithmeticEffect,
};
use super::{PreparedArithmeticExpr, PreparedArithmeticGuard};
use fsl_eval::simulation::model::NativeScalarPositionOutcome;
use fsl_eval::simulation::NativeKernelProviderFailure;
use ix_trace_rs::implements;

enum Position {
    PreconditionFalse,
    PostconditionFalse,
    Enabled(u64),
}

/// Lend each visited position in prepared order, including disabled positions.
/// An enabled self-loop lends the predecessor word. Returning false from `emit`
/// counts the current position and stops before evaluating the next guard.
#[implements("FR-1070-AC-1")]
pub(super) fn visit(
    plan: &Plan<'_>,
    parent: u64,
    emit: &mut dyn FnMut(u32, Option<u64>) -> bool,
) -> Result<u32, NativeKernelProviderFailure> {
    if !plan.complete {
        return Err(NativeKernelProviderFailure::Backend);
    }
    let bytes = parent.to_le_bytes();
    for (index, slot) in plan.actions.iter().enumerate() {
        let action = slot
            .effect
            .as_ref()
            .ok_or(NativeKernelProviderFailure::Backend)?;
        let index = index as u32;
        let post = match successor(plan, action, parent, &bytes)? {
            Position::Enabled(row) => Some(row),
            Position::PreconditionFalse | Position::PostconditionFalse => None,
        };
        if !emit(index, post) {
            return Ok(index + 1);
        }
    }
    Ok(plan.actions.len() as u32)
}

pub(super) fn execute_position(
    plan: &Plan<'_>,
    index: u32,
    parent: &[u8],
    post: &mut [u8],
) -> Result<NativeScalarPositionOutcome, NativeKernelProviderFailure> {
    let action = plan
        .actions
        .get(index as usize)
        .and_then(|slot| slot.effect.as_ref())
        .ok_or(NativeKernelProviderFailure::Backend)?;
    let width = plan.fixed_root.as_ref().map_or(8, Vec::len);
    if parent.len() != width || post.len() != width {
        return Err(NativeKernelProviderFailure::Backend);
    }
    let register = if let Some(projection) = &action.projection {
        let mut register = 0;
        for lane in &projection.lanes {
            let value = read_bits(parent, lane.row_offset, usize::from(lane.width))
                .map_err(|_| NativeKernelProviderFailure::Backend)?;
            register |= value << lane.register_offset;
        }
        register
    } else {
        u64::from_le_bytes(
            parent
                .try_into()
                .map_err(|_| NativeKernelProviderFailure::Backend)?,
        )
    };
    Ok(match successor(plan, action, register, parent)? {
        Position::PreconditionFalse => NativeScalarPositionOutcome::PreconditionFalse,
        Position::PostconditionFalse => NativeScalarPositionOutcome::PostconditionFalse,
        Position::Enabled(row) => {
            if let Some(projection) = &action.projection {
                post.copy_from_slice(parent);
                for lane in &projection.lanes {
                    let mask = (1_u64 << lane.width) - 1;
                    let value = (row >> lane.register_offset) & mask;
                    write_lane(post, lane.row_offset, lane.width, value)
                        .ok_or(NativeKernelProviderFailure::Backend)?;
                }
            } else {
                post.copy_from_slice(&row.to_le_bytes());
            }
            NativeScalarPositionOutcome::Enabled
        }
    })
}

fn successor(
    plan: &Plan<'_>,
    action: &Action,
    parent: u64,
    bytes: &[u8],
) -> Result<Position, NativeKernelProviderFailure> {
    for predicate in &action.predicates {
        if !plan
            .model
            .clauses
            .evaluate(
                predicate.entry,
                bytes,
                bytes,
                &predicate.locals,
                predicate.receiver,
            )
            .map_err(|_| NativeKernelProviderFailure::Backend)?
        {
            return Ok(Position::PreconditionFalse);
        }
    }
    if parent & action.guard.mask != action.guard.value {
        return Ok(Position::PostconditionFalse);
    }
    if let Some(effect) = &action.arithmetic {
        return Ok(arithmetic_successor(effect, parent)?
            .map_or(Position::PostconditionFalse, Position::Enabled));
    }

    let mut successor = (parent & !action.write.mask) | action.write.value;
    // Copy operands always come from the predecessor, even for a swap.
    for copy in &action.copies {
        let rank = (parent & copy.source_mask) >> copy.source_shift;
        successor |= (rank + copy.bias) << copy.destination_shift;
    }
    Ok(Position::Enabled(successor))
}

fn arithmetic_successor(
    effect: &PreparedArithmeticEffect,
    parent: u64,
) -> Result<Option<u64>, NativeKernelProviderFailure> {
    let mut selected = None;
    'arms: for arm in &effect.arms {
        for guard in &arm.guards {
            if !arithmetic_guard(guard, parent).ok_or(NativeKernelProviderFailure::Backend)? {
                continue 'arms;
            }
        }
        if selected.replace(arm).is_some() {
            return Err(NativeKernelProviderFailure::Backend);
        }
    }
    let Some(arm) = selected else {
        return Ok(None);
    };

    let mut successor = parent;
    for write in &arm.writes {
        let bits = arithmetic_value(&write.value, parent)
            .and_then(|value| arithmetic_bits(&write.target, value))
            .ok_or(NativeKernelProviderFailure::Backend)?;
        successor = (successor & !write.target.mask) | bits;
    }
    Ok(Some(successor))
}

fn arithmetic_guard(guard: &PreparedArithmeticGuard, parent: u64) -> Option<bool> {
    let left = arithmetic_value(&guard.left, parent)?;
    let right = arithmetic_value(&guard.right, parent)?;
    Some(match guard.comparison {
        ArithmeticComparison::Equal => left == right,
        ArithmeticComparison::NotEqual => left != right,
        ArithmeticComparison::Less => left < right,
        ArithmeticComparison::LessEqual => left <= right,
        ArithmeticComparison::Greater => left > right,
        ArithmeticComparison::GreaterEqual => left >= right,
    })
}

fn arithmetic_value(expression: &PreparedArithmeticExpr, parent: u64) -> Option<i128> {
    match expression {
        PreparedArithmeticExpr::Constant(value) => Some(*value),
        PreparedArithmeticExpr::ParentField(field) => {
            let rank = (parent & field.mask).checked_shr(field.shift.try_into().ok()?)?;
            let value = field.lower.checked_add(i128::from(rank))?;
            (value <= field.upper).then_some(value)
        }
        PreparedArithmeticExpr::Add(left, right) => {
            arithmetic_value(left, parent)?.checked_add(arithmetic_value(right, parent)?)
        }
        PreparedArithmeticExpr::Subtract(left, right) => {
            arithmetic_value(left, parent)?.checked_sub(arithmetic_value(right, parent)?)
        }
    }
}

fn arithmetic_bits(field: &PackedArithmeticField, value: i128) -> Option<u64> {
    if !(field.lower..=field.upper).contains(&value) {
        return None;
    }
    let rank = u64::try_from(value.abs_diff(field.lower)).ok()?;
    let shift = field.shift.try_into().ok()?;
    let rank_mask = field.mask.checked_shr(shift)?;
    if rank & !rank_mask != 0 {
        return None;
    }
    Some(rank << shift)
}

#[cfg(test)]
mod tests {
    use super::super::{
        ActionSlot, Bits, BoundGuard, PreparedArithmeticArm, PreparedArithmeticWrite,
    };
    use super::*;
    use crate::NativeModelCompiler;
    use filament_checked::key::DeclarationKey;
    use filament_exact::{Bounds, Cancel, NodeKey, PathSegment, StorageBudget, StorageClass};
    use fsl_eval::simulation::model::{
        NativeKernelPreparationMeter, NativeKernelPreparationStopped,
    };
    use fsl_eval::simulation::{
        NativeClause, NativeExpression, NativeExpressionNode, NativeInitialStates,
        NativeIrNodeIdentity, NativeLiteral, NativeModelIr, NativeScalarPlan, NativeSourceLocus,
        NativeStateLayout, NativeValueDomain,
    };
    use fsl_foundation::setting::default_value_limits;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1070-AC-1", "FR-1097-AC-9")]
    fn prepared_position_reports_rejection_phase_and_writes_only_enabled_rows() {
        struct Meter;

        impl NativeKernelPreparationMeter for Meter {
            fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
                Ok(())
            }

            fn retain_code(&mut self, _: u64) -> Result<(), NativeKernelPreparationStopped> {
                Ok(())
            }
        }

        let declaration = DeclarationKey {
            package: "test/packed-position".into(),
            node: "ix://test/packed-position/Reject".into(),
        };
        let bounds = Bounds::new(default_value_limits(), Cancel::new());
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 16);
        let identity = NodeKey::construct(
            declaration.package.clone(),
            vec![PathSegment::Text("Reject".into())],
            0,
            &bounds,
            &storage,
        )
        .unwrap();
        let locus = NativeSourceLocus {
            declaration,
            node: NativeIrNodeIdentity::Clause(identity.clone()),
            artifact_id: None,
            coordinates: None,
        };
        let model = NativeModelCompiler
            .prepare(
                NativeModelIr {
                    layout: NativeStateLayout {
                        objects: vec![],
                        references: vec![],
                        bit_len: 64,
                    },
                    initial: NativeInitialStates::ReferenceGenerator,
                    operations: vec![],
                    invariants: vec![NativeClause {
                        name: "Reject".into(),
                        identity,
                        locus: locus.clone(),
                        parameters: vec![],
                        nodes: vec![NativeExpressionNode {
                            expression: NativeExpression::Literal(NativeLiteral::Boolean(false)),
                            domain: NativeValueDomain::Boolean,
                            locus,
                        }],
                        root: 0,
                    }],
                },
                &mut Meter,
            )
            .unwrap();
        let parent = (1_u64 << 63) | 1;
        let slot = |index, effect| ActionSlot {
            binding: (index, 0, 0),
            effect: Some(effect),
        };
        let mut plan = Plan {
            model: &model,
            root: parent,
            fixed_root: None,
            actions: vec![
                slot(
                    0,
                    Action {
                        predicates: vec![BoundGuard {
                            entry: 0,
                            receiver: 0,
                            locals: vec![],
                        }],
                        guard: Bits { mask: 1, value: 0 },
                        ..Action::default()
                    },
                ),
                slot(
                    1,
                    Action {
                        guard: Bits { mask: 1, value: 0 },
                        ..Action::default()
                    },
                ),
                slot(
                    2,
                    Action {
                        write: Bits { mask: 3, value: 2 },
                        ..Action::default()
                    },
                ),
                slot(3, Action::default()),
                slot(
                    4,
                    Action {
                        arithmetic: Some(PreparedArithmeticEffect { arms: vec![] }),
                        ..Action::default()
                    },
                ),
            ],
            labels: vec![],
            invariant: Some(0),
            locals: vec![],
            complete: true,
            shift: 0,
            bits: 64,
        };
        assert!(plan.supports_invariant());
        let executor = plan.position_executor().unwrap();
        let parent = parent.to_le_bytes();
        let mut post = [0xff; 8];

        use NativeScalarPositionOutcome::{Enabled, PostconditionFalse, PreconditionFalse};
        assert_eq!(
            executor.execute_position(0, &parent, &mut post),
            Ok(PreconditionFalse)
        );
        assert_eq!(
            executor.execute_position(1, &parent, &mut post),
            Ok(PostconditionFalse)
        );
        assert_eq!(
            executor.execute_position(4, &parent, &mut post),
            Ok(PostconditionFalse)
        );
        assert_eq!(post, [0xff; 8]);
        assert_eq!(
            executor.execute_position(2, &parent, &mut post),
            Ok(Enabled)
        );
        assert_eq!(u64::from_le_bytes(post), (1_u64 << 63) | 2);
        assert_eq!(
            executor.execute_position(3, &parent, &mut post),
            Ok(Enabled)
        );
        assert_eq!(post, parent);
        assert_eq!(
            executor.execute_position(5, &parent, &mut post),
            Err(NativeKernelProviderFailure::Backend)
        );
        assert_eq!(
            executor.execute_position(1, &parent[..7], &mut post),
            Err(NativeKernelProviderFailure::Backend)
        );
        assert_eq!(
            executor.execute_position(1, &parent, &mut post[..7]),
            Err(NativeKernelProviderFailure::Backend)
        );
        assert_eq!(post, parent);

        let mut positions = Vec::new();
        assert_eq!(
            plan.visit_positions(u64::from_le_bytes(parent), &mut |index, row| {
                positions.push((index, row));
                index < 3
            })
            .unwrap(),
            4
        );
        assert_eq!(
            positions,
            [
                (0, None),
                (1, None),
                (2, Some((1_u64 << 63) | 2)),
                (3, Some(u64::from_le_bytes(parent)))
            ]
        );

        plan.invariant = None;
        assert!(!plan.supports_invariant());
        assert!(plan.position_executor().unwrap().supports_position(2));

        plan.actions[2].effect = None;
        plan.complete = false;
        let executor = plan.position_executor().unwrap();
        assert_eq!(plan.action_count(), 5);
        assert_eq!(plan.action_binding(2), Some((2, 0, 0)));
        assert!(executor.supports_position(1));
        assert!(!executor.supports_position(2));
        assert!(!executor.supports_position(5));
        assert_eq!(
            executor.execute_position(2, &parent, &mut post),
            Err(NativeKernelProviderFailure::Backend)
        );
        assert_eq!(post, parent);
        assert_eq!(
            plan.visit_positions(u64::from_le_bytes(parent), &mut |_, _| panic!(
                "sparse table cannot visit a whole plan"
            )),
            Err(NativeKernelProviderFailure::Backend)
        );
    }

    fn left_field() -> PackedArithmeticField {
        PackedArithmeticField {
            mask: 0b0000_0111,
            shift: 0,
            lower: -3,
            upper: 4,
        }
    }

    fn right_field() -> PackedArithmeticField {
        PackedArithmeticField {
            mask: 0b0111_0000,
            shift: 4,
            lower: 1,
            upper: 8,
        }
    }

    #[test]
    #[trace("FR-1070-AC-1")]
    fn arithmetic_arms_write_from_the_same_predecessor_and_preserve_frame() {
        use PreparedArithmeticExpr::{Add, Constant, ParentField, Subtract};
        let effect = PreparedArithmeticEffect {
            arms: vec![
                PreparedArithmeticArm {
                    guards: vec![PreparedArithmeticGuard {
                        left: ParentField(left_field()),
                        comparison: ArithmeticComparison::Less,
                        right: Constant(0),
                    }],
                    writes: vec![
                        PreparedArithmeticWrite {
                            target: left_field(),
                            value: Subtract(
                                Box::new(ParentField(right_field())),
                                Box::new(Constant(2)),
                            ),
                        },
                        PreparedArithmeticWrite {
                            target: right_field(),
                            value: Add(Box::new(ParentField(left_field())), Box::new(Constant(5))),
                        },
                    ],
                },
                PreparedArithmeticArm {
                    guards: vec![PreparedArithmeticGuard {
                        left: ParentField(left_field()),
                        comparison: ArithmeticComparison::GreaterEqual,
                        right: Constant(0),
                    }],
                    writes: vec![],
                },
            ],
        };
        let frame = 1_u64 << 63 | 0b1000_1000;
        let parent = frame | 0b0011_0001; // -2 and 4
        let successor = frame | 0b0010_0101; // 2 and 3
        assert_eq!(
            arithmetic_successor(&effect, parent).unwrap(),
            Some(successor)
        );
        assert_eq!(
            arithmetic_successor(&effect, successor).unwrap(),
            Some(successor)
        );
    }

    #[test]
    #[trace("FR-1070-AC-1")]
    fn arithmetic_arms_skip_undemanded_faults_and_reject_invalid_matching_arms() {
        use PreparedArithmeticExpr::{Add, Constant};
        let overflow = || Add(Box::new(Constant(i128::MAX)), Box::new(Constant(1)));
        let mut effect = PreparedArithmeticEffect {
            arms: vec![PreparedArithmeticArm {
                guards: vec![
                    PreparedArithmeticGuard {
                        left: Constant(0),
                        comparison: ArithmeticComparison::Equal,
                        right: Constant(1),
                    },
                    PreparedArithmeticGuard {
                        left: overflow(),
                        comparison: ArithmeticComparison::Equal,
                        right: Constant(0),
                    },
                ],
                writes: vec![PreparedArithmeticWrite {
                    target: left_field(),
                    value: overflow(),
                }],
            }],
        };
        assert_eq!(arithmetic_successor(&effect, 0).unwrap(), None);
        effect.arms[0].guards.remove(0);
        assert!(matches!(
            arithmetic_successor(&effect, 0),
            Err(NativeKernelProviderFailure::Backend)
        ));

        effect.arms[0].guards.clear();
        effect.arms[0].writes[0].value = Constant(5);
        assert!(matches!(
            arithmetic_successor(&effect, 0),
            Err(NativeKernelProviderFailure::Backend)
        ));

        effect.arms[0].writes.clear();
        effect.arms.push(PreparedArithmeticArm {
            guards: vec![],
            writes: vec![],
        });
        assert!(matches!(
            arithmetic_successor(&effect, 0),
            Err(NativeKernelProviderFailure::Backend)
        ));
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ownership and formatting of retained consuming-slot wrappers.

use core::fmt;

use filament_walk::drop_children;
use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;

use super::ClauseDisposition;

impl Drop for ClauseDisposition {
    #[implements("FR-356-AC-14")]
    fn drop(&mut self) {
        drop_children(self, |disposition, children| {
            if let Self::ConsumingSlot { original, .. } = disposition {
                children.push(core::mem::replace(
                    original.as_mut(),
                    Self::MissingName {
                        name: String::new(),
                    },
                ));
            }
        });
    }
}

impl fmt::Debug for ClauseDisposition {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, self, |disposition| {
            macro_rules! tuple {
                ($name:literal, $value:expr) => {
                    DebugNode::tuple($name, [DebugField::Value($value)])
                };
            }
            macro_rules! record {
                ($name:literal, $( $field:ident ),+ $(,)?) => {
                    DebugNode::record($name, [$( (stringify!($field), DebugField::Value($field)) ),+])
                };
            }
            match disposition {
                Self::UseSource { failure, slot } => record!("UseSource", failure, slot),
                Self::ConsumingSlot { original, slot } => DebugNode::record(
                    "ConsumingSlot",
                    [
                        ("original", DebugField::Node(original.as_ref())),
                        ("slot", DebugField::Value(slot)),
                    ],
                ),
                Self::Compile(value) => tuple!("Compile", value),
                Self::UnknownLanguage { language } => record!("UnknownLanguage", language),
                Self::ExtractionClauseCount { actual } => record!("ExtractionClauseCount", actual),
                Self::MissingName { name } => record!("MissingName", name),
                Self::NotAPredicate {
                    name,
                    actual,
                    result_type_locus,
                } => record!("NotAPredicate", name, actual, result_type_locus),
                Self::Admit(value) => tuple!("Admit", value),
                Self::PackageAdmission(value) => tuple!("PackageAdmission", value),
                Self::SnapshotAdmission {
                    failure,
                    document,
                    path,
                } => record!("SnapshotAdmission", failure, document, path),
                Self::ArgumentRefusal(value) => tuple!("ArgumentRefusal", value),
                Self::Evaluate(value) => tuple!("Evaluate", value),
                Self::FrameViolation(value) => tuple!("FrameViolation", value),
                Self::OperationContractViolation(value) => {
                    tuple!("OperationContractViolation", value)
                }
                Self::Temporal(value) => tuple!("Temporal", value),
                Self::TemporalRefusal(value) => tuple!("TemporalRefusal", value),
                Self::TraceRefused(value) => tuple!("TraceRefused", value),
                Self::ProgressContradiction(value) => tuple!("ProgressContradiction", value),
                Self::EvaluateFault(value) => tuple!("EvaluateFault", value),
                Self::TemporalValuation(value) => tuple!("TemporalValuation", value),
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_spine::spine::{CallOutcome, CallValue};
    use filament_contract_model::CheckedUseLocationSlot;
    use filament_semantic_value::catalog::Category;
    use ix_trace_rs::trace;

    #[derive(Debug)]
    #[expect(
        dead_code,
        reason = "prior-derived oracle payloads are observed through Debug"
    )]
    enum Derived {
        Evaluate(Box<CallOutcome>),
        MissingName {
            name: String,
        },
        ConsumingSlot {
            original: Box<Self>,
            slot: CheckedUseLocationSlot,
        },
    }

    fn recursive_stage(value: &ClauseDisposition) -> super::super::ClauseRunStage {
        match value {
            ClauseDisposition::ConsumingSlot { original, .. } => recursive_stage(original),
            leaf => leaf.stage(),
        }
    }

    fn recursive_category(value: &ClauseDisposition) -> Category {
        match value {
            ClauseDisposition::ConsumingSlot { original, .. } => recursive_category(original),
            leaf => leaf.category(),
        }
    }

    fn recursive_truth(value: &ClauseDisposition) -> Option<bool> {
        match value {
            ClauseDisposition::ConsumingSlot { original, .. } => recursive_truth(original),
            leaf => leaf.truth(),
        }
    }

    #[test]
    #[trace("FR-109-AC-1", "FR-109-AC-2", "FR-356-AC-14")]
    fn wrappers_preserve_leaf_mapping_and_six_derived_debug_forms() {
        for depth in 0..12 {
            for truth in [None, Some(false), Some(true)] {
                let (mut actual, mut expected) = match truth {
                    Some(value) => (
                        ClauseDisposition::Evaluate(CallOutcome::Completed(CallValue::Boolean(
                            value,
                        ))),
                        Derived::Evaluate(Box::new(CallOutcome::Completed(CallValue::Boolean(
                            value,
                        )))),
                    ),
                    None => (
                        ClauseDisposition::MissingName {
                            name: "Absent".into(),
                        },
                        Derived::MissingName {
                            name: "Absent".into(),
                        },
                    ),
                };
                for index in 0..depth {
                    let slot = CheckedUseLocationSlot::Holds {
                        formula_ordinal: index,
                    };
                    actual = ClauseDisposition::ConsumingSlot {
                        original: Box::new(actual),
                        slot,
                    };
                    expected = Derived::ConsumingSlot {
                        original: Box::new(expected),
                        slot,
                    };
                }
                assert_eq!(actual.stage(), recursive_stage(&actual));
                assert_eq!(actual.category(), recursive_category(&actual));
                assert_eq!(actual.truth(), recursive_truth(&actual));
                assert_eq!(actual.truth(), truth);
                assert_eq!(
                    actual.category(),
                    match truth {
                        Some(true) => Category::Success,
                        Some(false) => Category::Violation,
                        None => Category::Refusal,
                    }
                );
                assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
                assert_eq!(format!("{actual:#?}"), format!("{expected:#?}"));
                assert_eq!(format!("{actual:x?}"), format!("{expected:x?}"));
                assert_eq!(format!("{actual:X?}"), format!("{expected:X?}"));
                assert_eq!(format!("{actual:#x?}"), format!("{expected:#x?}"));
                assert_eq!(format!("{actual:#X?}"), format!("{expected:#X?}"));
            }
        }
    }

    struct Count {
        wrappers: usize,
    }
    impl fmt::Write for Count {
        fn write_str(&mut self, value: &str) -> fmt::Result {
            if value == "ConsumingSlot" {
                self.wrappers += 1;
            }
            Ok(())
        }
    }

    #[test]
    #[trace("FR-109-AC-1", "FR-356-AC-14")]
    fn deep_wrappers_map_format_and_release_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut value =
                    ClauseDisposition::Evaluate(CallOutcome::Completed(CallValue::Boolean(true)));
                for index in 0..100_000 {
                    value = ClauseDisposition::ConsumingSlot {
                        original: Box::new(value),
                        slot: CheckedUseLocationSlot::Holds {
                            formula_ordinal: index,
                        },
                    };
                }
                assert_eq!(value.stage(), super::super::ClauseRunStage::Evaluate);
                assert_eq!(value.category(), Category::Success);
                assert_eq!(value.truth(), Some(true));
                let mut count = Count { wrappers: 0 };
                fmt::write(&mut count, format_args!("{value:?}")).expect("wrapper debug writes");
                assert_eq!(count.wrappers, 100_000);
            })
            .expect("small-stack worker starts")
            .join()
            .expect("mapping, formatting and normal cleanup complete");
    }

    /// Supplied-record ownership control, not an injected native allocator test.
    #[test]
    #[trace("FR-356-AC-14", "FR-643-AC-12")]
    fn native_construction_extraction_keeps_the_leaf_through_consuming_slots() {
        use fsl_replay_spine::spine::NativeConstructionFailure as ClauseOutcome;
        use fsl_replay_spine::spine::TemporalTraceRefusal;

        for depth in [0, 1, 4] {
            let mut disposition = ClauseDisposition::TemporalRefusal(
                TemporalTraceRefusal::NativeConstruction(ClauseOutcome::Allocation {
                    requested: 8192,
                    location: None,
                }),
            );
            for formula_ordinal in 0..depth {
                disposition = ClauseDisposition::ConsumingSlot {
                    original: Box::new(disposition),
                    slot: CheckedUseLocationSlot::Holds { formula_ordinal },
                };
            }
            assert!(matches!(
                disposition.take_native_construction(),
                Some(ClauseOutcome::Allocation {
                    requested: 8192,
                    location: None,
                })
            ));
            // The moved-from owner is discarded, never emitted or settled.
            drop(disposition);
        }
        let mut ordinary =
            ClauseDisposition::Evaluate(CallOutcome::Completed(CallValue::Boolean(true)));
        assert!(ordinary.take_native_construction().is_none());
        assert_eq!(ordinary.truth(), Some(true));
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn owned_extraction_keeps_fault_admission_and_original_progress_payloads() {
        use fsl_replay_spine::spine::ProgressRefusal;
        use fsl_foundation::progress::{ContradictedDimension, ProgressContradiction};
        use filament_semantic_value::catalog::InternalFault;
        use fsl_semantics::model::observation::AdmissionFailure;

        let fault =
            InternalFault::new("stage", "original").with_named(vec![("field", "retained".into())]);
        let disposition = ClauseDisposition::EvaluateFault(fault.clone());
        assert_eq!(disposition.into_evaluation_fault(), Some(fault.clone()));
        let mut disposition = ClauseDisposition::Admit(AdmissionFailure::Fault(fault.clone()));
        assert_eq!(
            disposition.take_admission(),
            Some(AdmissionFailure::Fault(fault))
        );
        let refusal = Box::new(ProgressRefusal::from(ProgressContradiction {
            dimension: ContradictedDimension::Watermark,
            clock: "original-clock".into(),
            retained: fsl_foundation::progress::ProgressValue::Watermark(17),
            asserted: fsl_foundation::progress::ProgressValue::Watermark(16),
        }));
        let address = refusal.as_ref() as *const ProgressRefusal;
        let expected = refusal.contradiction.clone();
        let disposition = ClauseDisposition::ProgressContradiction(refusal);
        let extracted = disposition
            .into_progress_refusal()
            .expect("progress payload is held");
        assert_eq!(extracted.as_ref() as *const ProgressRefusal, address);
        assert_eq!(extracted.contradiction, expected);
        assert_eq!(extracted.record.fields["clock"], "original-clock");
    }
}

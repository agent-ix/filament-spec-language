// SPDX-License-Identifier: AGPL-3.0-or-later
//! Separate compiled native model explorer provider for EN-1.

mod compile;
mod frame_candidates;
mod odometer;
mod provider;
mod relation;

use fsl_eval::simulation::NativeKernelCompileError;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CompileError {
    Target,
    Declare,
    Define,
    Finalize,
    Abi,
    MalformedIr,
    Allocation,
    PreparationStopped,
}

impl From<CompileError> for NativeKernelCompileError {
    fn from(error: CompileError) -> Self {
        match error {
            CompileError::Target => Self::Target,
            CompileError::MalformedIr | CompileError::Abi => Self::MalformedIr,
            CompileError::PreparationStopped => Self::PreparationStopped,
            CompileError::Declare
            | CompileError::Define
            | CompileError::Finalize
            | CompileError::Allocation => Self::Backend,
        }
    }
}

/// Safe compiler for the complete v1 packed native-model profile.
#[derive(Clone, Copy, Debug, Default)]
pub struct NativeModelCompiler;

#[cfg(test)]
mod tests {
    use super::*;
    use filament_checked::key::DeclarationKey;
    use fsl_eval::simulation::{
        NativeFieldLayout, NativeFrameAction, NativeFrameObject, NativeIrNodeIdentity,
        NativeObjectIdentity, NativeObjectLayout, NativeOperation, NativeSourceLocus,
        NativeStateLayout, NativeValueDomain, NativeVariantLayout,
    };
    use fsl_eval::simulation::{
        NativeInitialStates, NativeKernelCompiler, NativeKernelPreparationMeter,
        NativeKernelPreparationStopped, NativeModelIr,
    };
    use ix_trace_rs::trace;

    #[derive(Default)]
    struct Meter {
        visits: u64,
        bytes: u64,
    }

    impl NativeKernelPreparationMeter for Meter {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            self.visits += 1;
            Ok(())
        }

        fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            self.bytes += bytes;
            Ok(())
        }
    }

    #[derive(Default)]
    struct RejectCode {
        visits: u64,
        charged_bytes: u64,
    }

    impl NativeKernelPreparationMeter for RejectCode {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            self.visits += 1;
            Ok(())
        }

        fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            if self.visits == 0 {
                return Ok(());
            }
            self.charged_bytes += bytes;
            Err(NativeKernelPreparationStopped)
        }
    }

    #[test]
    fn empty_finite_profile_compiles_through_the_safe_provider_api() {
        let ir = NativeModelIr {
            layout: NativeStateLayout {
                objects: Vec::new(),
                references: Vec::new(),
                bit_len: 0,
            },
            initial: NativeInitialStates::ReferenceGenerator,
            operations: Vec::new(),
            invariants: Vec::new(),
        };
        let compiler = NativeModelCompiler;
        let mut meter = Meter::default();
        let kernel = NativeKernelCompiler::compile(&compiler, ir, &mut meter)
            .expect("the admitted empty finite model compiles");
        assert_eq!(meter.visits, 0);
        assert_eq!(meter.bytes, 0);
        drop(kernel);
    }

    #[test]
    fn compiled_frame_writes_preserve_membership_and_field_bit_order() {
        let object_key = declaration("Counter");
        let field_key = declaration("Counter/value");
        let operation_key = declaration("Counter/set");
        let locus = NativeSourceLocus {
            declaration: operation_key.clone(),
            node: NativeIrNodeIdentity::Declaration(operation_key.clone()),
            artifact_id: None,
            coordinates: None,
        };
        let ir = NativeModelIr {
            layout: NativeStateLayout {
                objects: vec![NativeObjectLayout {
                    identity: NativeObjectIdentity {
                        population: declaration("counters"),
                        key: b"a".to_vec(),
                        universe: None,
                    },
                    variants: vec![NativeVariantLayout {
                        declaration: object_key.clone(),
                        effective: None,
                        conforms_to: vec![object_key.clone()],
                        fields: vec![NativeFieldLayout {
                            index: 0,
                            owner: None,
                            declaration: field_key,
                            name: "value".to_owned(),
                            domain: NativeValueDomain::Boolean,
                            optional: false,
                            bit_offset: 2,
                            bit_width: 1,
                        }],
                    }],
                    presence_bit: 0,
                    variant_bit: 1,
                    variant_width: 0,
                }],
                references: Vec::new(),
                bit_len: 3,
            },
            initial: NativeInitialStates::Explicit(vec![vec![1]]),
            operations: vec![NativeOperation {
                declaration: operation_key,
                operation_text: "Counter::set".to_owned(),
                receiver_variant: object_key,
                parameters: Vec::new(),
                preconditions: Vec::new(),
                postconditions: Vec::new(),
                frame: vec![NativeFrameAction::WriteField {
                    object: NativeFrameObject::Fixed(0),
                    field: 0,
                    value_slot: 0,
                }],
                candidate_order: Vec::new(),
                locus,
            }],
            invariants: Vec::new(),
        };
        let mut meter = Meter::default();
        let frames = compile::CompiledFrames::compile(&ir, &mut meter)
            .expect("the declared fixed-field write lowers");

        assert_eq!(
            frames
                .apply(0, &[1], &[1], 0)
                .expect("the operation entry is valid"),
            Some(vec![0b101]),
        );
        assert_eq!(
            frames
                .apply(0, &[0], &[1], 0)
                .expect("an absent identity is still a valid input"),
            Some(vec![0]),
        );
        assert!(meter.visits > 0);
        assert!(meter.bytes > 0);
    }

    #[test]
    fn compiled_frame_encodes_negative_bounded_integer_by_interval_rank() {
        let object_key = declaration("Counter");
        let operation_key = declaration("Counter/setNegativeRange");
        let mut ir = one_field_write_ir(object_key, operation_key);
        let field = &mut ir.layout.objects[0].variants[0].fields[0];
        field.domain = NativeValueDomain::Integer {
            lower: "-2".to_owned(),
            upper: "2".to_owned(),
            lower_value: std::sync::Arc::new(filament_exact::Integer::from(-2_i64)),
            upper_value: std::sync::Arc::new(filament_exact::Integer::from(2_i64)),
        };
        field.bit_width = 3;
        ir.layout.bit_len = 5;

        let mut meter = Meter::default();
        let frames = compile::CompiledFrames::compile(&ir, &mut meter)
            .expect("negative finite integer offsets lower without signed truncation");
        assert_eq!(
            frames
                .apply(0, &[1], &[4], 0)
                .expect("the maximum interval rank is valid"),
            Some(vec![0b10001]),
        );
    }

    #[test]
    fn compiled_frame_keeps_optional_presence_distinct_from_payload() {
        let object_key = declaration("Counter");
        let operation_key = declaration("Counter/setOptional");
        let mut ir = one_field_write_ir(object_key, operation_key);
        let field = &mut ir.layout.objects[0].variants[0].fields[0];
        field.optional = true;
        field.bit_width = 2;
        ir.layout.bit_len = 4;

        let mut meter = Meter::default();
        let frames = compile::CompiledFrames::compile(&ir, &mut meter)
            .expect("optional finite fields lower with a separate presence bit");
        assert_eq!(
            frames.apply(0, &[1], &[0], 0).expect("none is valid"),
            Some(vec![1]),
        );
        assert_eq!(
            frames.apply(0, &[1], &[2], 0).expect("some(true) is valid"),
            Some(vec![0b1101]),
        );
    }

    #[test]
    #[trace("FR-1070-AC-1")]
    fn compiled_postcondition_frame_distinguishes_maximum_optional_binary64_rank() {
        let mut ir = one_field_write_ir(declaration("Counter"), declaration("Counter/setWide"));
        let field = &mut ir.layout.objects[0].variants[0].fields[0];
        field.domain = NativeValueDomain::Optional {
            inner: Box::new(NativeValueDomain::Binary64),
            depth: 1,
        };
        field.bit_width = 65;
        ir.layout.bit_len = 67;
        let mut predecessor = [0; 9];
        predecessor[0] = 1;
        let mut meter = Meter::default();
        let frames = compile::CompiledFrames::compile(&ir, &mut meter).unwrap();
        let rank = 1_u128 << 64;
        let some = frames.apply(0, &predecessor, &[rank], 0).unwrap().unwrap();
        assert_eq!(some, [0xfd, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x07]);
        let none = frames.apply(0, &some, &[0], 0).unwrap().unwrap();
        assert_eq!(none, predecessor);
    }

    #[test]
    fn generated_bytes_are_charged_before_the_frame_function_is_retained() {
        let object_key = declaration("Counter");
        let operation_key = declaration("Counter/set");
        let ir = one_field_write_ir(object_key, operation_key);
        let mut meter = RejectCode::default();

        assert_eq!(
            compile::CompiledFrames::compile(&ir, &mut meter).err(),
            Some(CompileError::PreparationStopped),
        );
        assert_eq!(meter.visits, 1);
        assert!(meter.charged_bytes > 0);
    }

    #[test]
    fn compiled_frame_updates_only_the_selected_fixed_variant_tag() {
        let object_key = declaration("Counter");
        let next_variant = declaration("CounterVariant");
        let operation_key = declaration("Counter/changeVariant");
        let mut ir = one_field_write_ir(object_key.clone(), operation_key.clone());
        ir.layout.objects[0].variants.push(NativeVariantLayout {
            declaration: next_variant.clone(),
            effective: None,
            conforms_to: vec![next_variant],
            fields: Vec::new(),
        });
        ir.layout.objects[0].variant_width = 1;
        ir.operations[0].frame = vec![NativeFrameAction::SetVariant {
            object: NativeFrameObject::Fixed(0),
            variant: 1,
        }];
        let mut meter = Meter::default();
        let frames = compile::CompiledFrames::compile(&ir, &mut meter)
            .expect("the variant tag write lowers");

        assert_eq!(
            frames
                .apply(0, &[1], &[], 0)
                .expect("the operation entry is valid"),
            Some(vec![0b11]),
        );
    }

    #[test]
    fn compiled_frame_can_clear_membership_and_enumerate_creation_choice() {
        let object_key = declaration("Counter");
        let presence_key = declaration("Counter/setPresence");
        let mut presence_ir = one_field_write_ir(object_key.clone(), presence_key);
        presence_ir.operations[0].frame = vec![NativeFrameAction::SetPresence {
            object: NativeFrameObject::Fixed(0),
            present: false,
        }];
        let mut meter = Meter::default();
        let presence = compile::CompiledFrames::compile(&presence_ir, &mut meter)
            .expect("the checked membership frame lowers");
        assert_eq!(
            presence
                .apply(0, &[1], &[], 0)
                .expect("the presence entry is valid"),
            Some(vec![0]),
        );

        let delete_key = declaration("Counter/delete");
        let mut delete_ir = one_field_write_ir(object_key.clone(), delete_key.clone());
        delete_ir.operations[0].frame = vec![NativeFrameAction::DeleteMatchingType {
            object: NativeFrameObject::Fixed(0),
            types: vec![object_key.clone()],
            receiver: false,
            arguments: Vec::new(),
            selection_slot: 0,
        }];
        let delete = compile::CompiledFrames::compile(&delete_ir, &mut meter)
            .expect("the checked deletion frame lowers");
        assert_eq!(
            delete
                .apply(0, &[1], &[1], 0)
                .expect("the deletion entry is valid"),
            Some(vec![0]),
        );

        let create_key = declaration("Counter/create");
        let mut create_ir = one_field_write_ir(object_key.clone(), create_key);
        create_ir.operations[0].frame = vec![NativeFrameAction::Create {
            population: declaration("counters"),
            object: 0,
            choice_slot: 0,
            variants: vec![fsl_eval::simulation::NativeCreateVariant {
                declaration: object_key,
                fields: Vec::new(),
            }],
        }];
        let create = compile::CompiledFrames::compile(&create_ir, &mut meter)
            .expect("the checked creation frame lowers");
        assert_eq!(
            create
                .apply(0, &[0], &[1], 0)
                .expect("the creation entry is valid"),
            Some(vec![1]),
        );
    }

    fn one_field_write_ir(
        object_key: filament_checked::key::DeclarationKey,
        operation_key: filament_checked::key::DeclarationKey,
    ) -> NativeModelIr {
        let field_key = declaration("Counter/value");
        let locus = NativeSourceLocus {
            declaration: operation_key.clone(),
            node: NativeIrNodeIdentity::Declaration(operation_key.clone()),
            artifact_id: None,
            coordinates: None,
        };
        NativeModelIr {
            layout: NativeStateLayout {
                objects: vec![NativeObjectLayout {
                    identity: NativeObjectIdentity {
                        population: declaration("counters"),
                        key: b"a".to_vec(),
                        universe: None,
                    },
                    variants: vec![NativeVariantLayout {
                        declaration: object_key.clone(),
                        effective: None,
                        conforms_to: vec![object_key.clone()],
                        fields: vec![NativeFieldLayout {
                            index: 0,
                            owner: None,
                            declaration: field_key,
                            name: "value".to_owned(),
                            domain: NativeValueDomain::Boolean,
                            optional: false,
                            bit_offset: 2,
                            bit_width: 1,
                        }],
                    }],
                    presence_bit: 0,
                    variant_bit: 1,
                    variant_width: 0,
                }],
                references: Vec::new(),
                bit_len: 3,
            },
            initial: NativeInitialStates::Explicit(vec![vec![1]]),
            operations: vec![NativeOperation {
                declaration: operation_key,
                operation_text: "Counter::set".to_owned(),
                receiver_variant: object_key,
                parameters: Vec::new(),
                preconditions: Vec::new(),
                postconditions: Vec::new(),
                frame: vec![NativeFrameAction::WriteField {
                    object: NativeFrameObject::Fixed(0),
                    field: 0,
                    value_slot: 0,
                }],
                candidate_order: Vec::new(),
                locus,
            }],
            invariants: Vec::new(),
        }
    }

    fn declaration(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "native-test".to_owned(),
            node: format!("ix://native-test/{node}"),
        }
    }
}

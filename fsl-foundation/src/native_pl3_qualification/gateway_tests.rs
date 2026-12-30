// SPDX-License-Identifier: AGPL-3.0-or-later
//! NativeCallCodec regression using Eval's real typed input-refusal leaf.

use filament_canonical::Node;
use filament_eval::CallFailure;
use filament_exact::{Cancel, StorageBudget, StorageClass};
use filament_semantic_value::call::InputRefusal;
use fsl_foundation::identity_text::WireLimits;
use ix_trace_rs::trace;

use super::super::{framing::write_native_request, ContentDigest};
use super::{Binding, FrameBudget, FrameError, Kind, NativeCallCodec, NativeCallWireError};

#[path = "gateway_fixture.rs"]
mod fixture;
use fixture::{
    binding, bounds, exchange_budget, owners, owners_with_registry, FUNCTION, REQUEST_ID,
};

#[test]
#[trace("FR-1059-AC-3", "FR-1059-AC-4", "FR-1059-AC-6")]
fn native_call_correlates_before_decoding_and_retains_the_typed_refusal() {
    let parent_bounds = bounds(Cancel::new());
    let parent_storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
    let parent_wire = WireLimits::new(&parent_bounds, &parent_storage);
    let parent_types = filament_semantic_value::declaration::TypeEnvironment::default();
    let parent_owners = owners(&parent_bounds, &parent_storage, &parent_types);
    let parent = NativeCallCodec::new(&parent_owners, parent_wire);

    let child_bounds = bounds(Cancel::new());
    let child_storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
    let child_types = filament_semantic_value::declaration::TypeEnvironment::default();
    let child_owners = owners(&child_bounds, &child_storage, &child_types);
    let child = NativeCallCodec::new(
        &child_owners,
        WireLimits::new(&child_bounds, &child_storage),
    );

    let plan = ContentDigest([3; 32]);
    let expected = binding(ContentDigest([1; 32]), plan, &parent_wire);
    let wrong = binding(ContentDigest([2; 32]), plan, &parent_wire);
    let baseline = parent_storage.live();
    let mut request = Vec::new();
    let mut parent_budget = exchange_budget();
    write_native_request(
        &mut request,
        &mut parent_budget,
        REQUEST_ID,
        Kind::Call,
        &expected,
        &parent_wire,
        |writer| writer.string(FUNCTION),
        |writer| writer.integer(7),
        |writer| writer.bool(false),
    )
    .unwrap()
    .unwrap();

    let mut discarded_reply = Vec::new();
    assert!(matches!(
        child.serve::<bool>(
            &mut request.as_slice(),
            &mut discarded_reply,
            &mut exchange_budget(),
            &wrong,
            |_, _, _, _| panic!("an uncorrelated request reached the child executor"),
        ),
        Err(NativeCallWireError::Frame(FrameError::Identity))
    ));
    assert!(discarded_reply.is_empty());

    let mut reply = Vec::new();
    child
        .serve(
            &mut request.as_slice(),
            &mut reply,
            &mut exchange_budget(),
            &expected,
            |_, inputs, limits, state| {
                assert!(matches!(inputs.node(), Node::String(FUNCTION)));
                assert!(matches!(limits.node(), Node::Number(n) if n.text() == "7"));
                assert!(matches!(state.node(), Node::Bool(false)));
                let refusal = InputRefusal::UnknownFunction(FUNCTION.into());
                Ok((Err(CallFailure::Input(refusal)), false))
            },
        )
        .unwrap();
    assert_eq!(child_storage.live(), 0);

    assert!(matches!(
        parent.receive(
            &mut reply.as_slice(),
            &mut exchange_budget(),
            REQUEST_ID - 1,
            &expected,
        ),
        Err(NativeCallWireError::Frame(FrameError::Identity))
    ));
    let mut duplicate = reply.clone();
    duplicate.extend_from_slice(&reply);
    assert!(matches!(
        parent.receive(
            &mut duplicate.as_slice(),
            &mut exchange_budget(),
            REQUEST_ID,
            &expected,
        ),
        Err(NativeCallWireError::Frame(FrameError::Trailing))
    ));
    assert_eq!(parent_storage.live(), baseline);

    let retained = parent
        .receive(
            &mut reply.as_slice(),
            &mut parent_budget,
            REQUEST_ID,
            &expected,
        )
        .unwrap();
    assert!(matches!(
        retained.as_result(),
        Err(CallFailure::Input(InputRefusal::UnknownFunction(name))) if name == FUNCTION
    ));
    assert_eq!(parent_storage.live(), baseline + FUNCTION.len() as u64);
    drop(retained);
    assert_eq!(parent_storage.live(), baseline);
}

#[test]
#[trace("FSL-FR-1059-AC-3", "FSL-FR-1059-AC-4")]
fn registered_family_results_round_trip_every_public_field() {
    use std::collections::BTreeMap;

    use filament_canonical::{Limits, Writer};
    use filament_eval::result_wire::{self, ResultOwners};
    use filament_eval::{
        Evaluation, FamilyOutcome, FamilyResult, ReferenceUnresolved, StateModelUndefined,
        StopRecord,
    };
    use filament_semantic_value::catalog::{
        projection, CatalogCode, CatalogCoded, UndefinedCoded,
    };
    use filament_semantic_value::incomplete::{IncompleteCoded, UnavailableObservation};
    use filament_semantic_value::value_path::{
        InvocationBinding, InvocationIdentity, ObservationIdentity, RuntimeValuePath,
        ValuePathStep, ValuePathSubject,
    };

    use super::super::result_owner::{
        FamilyResultCategory, FamilyResultDefinition, FamilyResultRegistry,
    };

    #[derive(Debug)]
    struct Incomplete {
        fields: BTreeMap<&'static str, String>,
        path: Option<RuntimeValuePath>,
    }
    impl IncompleteCoded for Incomplete {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("fixture_incomplete", "missing-input")
        }
        fn value_path(&self) -> Option<&RuntimeValuePath> {
            self.path.as_ref()
        }
        fn occurrence_index(&self) -> Option<usize> {
            Some(9)
        }
        fn project_incomplete_fields(
            &self,
            output: &mut projection::FieldFormatter<'_>,
        ) -> Result<Option<()>, projection::ProjectionFailure> {
            for (name, value) in &self.fields {
                output.text(name, value)?;
            }
            Ok(Some(()))
        }
    }

    const DEFINITIONS: &[FamilyResultDefinition] = &[
        FamilyResultDefinition {
            category: FamilyResultCategory::Refused,
            code: "unknown_required_feature",
            cause: "unsupported-feature",
            prefix: None,
            fields: &["construct"],
        },
        FamilyResultDefinition {
            category: FamilyResultCategory::Undefined,
            code: "state-model/only-not-one",
            cause: "only-not-one",
            prefix: Some("state-model"),
            fields: &["population", "found"],
        },
        FamilyResultDefinition {
            category: FamilyResultCategory::Incomplete,
            code: "fixture_incomplete",
            cause: "missing-input",
            prefix: None,
            fields: &["index"],
        },
        FamilyResultDefinition {
            category: FamilyResultCategory::Incomplete,
            code: "unavailable_observation",
            cause: "missing-required-valuation",
            prefix: None,
            fields: &[],
        },
    ];

    fn round_trip(
        case: &str,
        owners: &impl ResultOwners,
        evaluation: Evaluation,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> filament_eval::result_wire::RetainedResult {
        let mut bytes = Vec::new();
        let mut writer = Writer::new(&mut bytes, Limits::new(8192));
        result_wire::write_result(&Ok(evaluation), owners, &mut writer)
            .unwrap_or_else(|error| panic!("{case} write failed: {error}"));
        writer.finish().unwrap();
        let document = filament_canonical::read(&bytes, 8192).unwrap();
        result_wire::read_result(document.root(), owners, bounds, storage)
            .unwrap_or_else(|error| panic!("{case} read failed: {error}"))
    }

    fn make_eval(result: FamilyResult) -> Evaluation {
        Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(result),
            location: None,
            losses: Vec::new(),
            stop: Some(Box::new(StopRecord {
                operation: Some("filament.op.text.to_integer"),
                location: None,
                frames: Vec::new(),
                depth: 0,
                steps: 1,
                canonical: None,
            })),
            peak_live_occurrences: 0,
        }
    }

    fn fields(name: &'static str, value: &str) -> BTreeMap<&'static str, String> {
        BTreeMap::from([(name, value.to_owned())])
    }

    let bounds = bounds(Cancel::new());
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
    let types = filament_semantic_value::declaration::TypeEnvironment::default();
    let registry = FamilyResultRegistry::new(DEFINITIONS).unwrap();
    let owners = owners_with_registry(&bounds, &storage, &types, registry);

    // The checked definition table is the sole code-to-owner authority for
    // both directions. A pair absent from it cannot be written or admitted
    // from a child, even when its wire shape is otherwise valid.
    let restricted = owners_with_registry(
        &bounds,
        &storage,
        &types,
        FamilyResultRegistry::new(&[]).unwrap(),
    );
    let refusal = FamilyResult::Refused(Box::new(ReferenceUnresolved));
    let mut bytes = Vec::new();
    let mut writer = Writer::new(&mut bytes, Limits::new(8192));
    result_wire::write_result(&Ok(make_eval(refusal)), &owners, &mut writer)
        .expect("registered family writes with its owner table");
    writer.finish().unwrap();
    let document = filament_canonical::read(&bytes, 8192).unwrap();
    assert!(matches!(
        result_wire::read_result(document.root(), &restricted, &bounds, &storage),
        Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner)
    ));

    let mut rejected = Vec::new();
    let mut writer = Writer::new(&mut rejected, Limits::new(8192));
    assert!(matches!(
        result_wire::write_result(
            &Ok(make_eval(FamilyResult::Refused(Box::new(ReferenceUnresolved)))),
            &restricted,
            &mut writer,
        ),
        Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner)
    ));
    const WRONG_CAUSE: &[FamilyResultDefinition] = &[FamilyResultDefinition {
        category: FamilyResultCategory::Refused,
        code: "unknown_required_feature",
        cause: "wrong-cause",
        prefix: None,
        fields: &["construct"],
    }];
    let wrong_cause_owners = owners_with_registry(
        &bounds,
        &storage,
        &types,
        FamilyResultRegistry::new(WRONG_CAUSE).unwrap(),
    );
    let mut wrong_cause_wire = Vec::new();
    let mut writer = Writer::new(&mut wrong_cause_wire, Limits::new(8192));
    assert!(matches!(
        result_wire::write_result(
            &Ok(make_eval(FamilyResult::Refused(Box::new(ReferenceUnresolved)))),
            &wrong_cause_owners,
            &mut writer,
        ),
        Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner)
    ));
    let wrong_cause_document = filament_canonical::read(&bytes, 8192).unwrap();
    assert!(matches!(
        result_wire::read_result(
            wrong_cause_document.root(),
            &wrong_cause_owners,
            &bounds,
            &storage,
        ),
        Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner)
    ));

    const WRONG_PREFIX: &[FamilyResultDefinition] = &[FamilyResultDefinition {
        category: FamilyResultCategory::Undefined,
        code: "only-not-one",
        cause: "only-not-one",
        prefix: None,
        fields: &["population", "found"],
    }];
    let wrong_prefix_owners = owners_with_registry(
        &bounds,
        &storage,
        &types,
        FamilyResultRegistry::new(WRONG_PREFIX).unwrap(),
    );
    let mut wrong_prefix_wire = Vec::new();
    let mut writer = Writer::new(&mut wrong_prefix_wire, Limits::new(8192));
    assert!(matches!(
        result_wire::write_result(
            &Ok(make_eval(FamilyResult::Undefined(Box::new(
                StateModelUndefined::OnlyNotOne {
                    population: "customers".into(),
                    found: 2,
                }
            )))),
            &wrong_prefix_owners,
            &mut writer,
        ),
        Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner)
    ));

    let refusal = ReferenceUnresolved;
    let refusal_code = refusal.catalog_code();
    let refusal_fields = refusal.catalog_fields();
    let refusal_projection = projection::catalog_fields(&refusal, &bounds, &storage, &mut |_| {
        Ok::<_, filament_exact::Stop>(())
    })
    .unwrap()
    .unwrap()
    .unwrap();
    let retained = round_trip(
        "refused",
        &owners,
        make_eval(FamilyResult::Refused(Box::new(refusal))),
        &bounds,
        &storage,
    );
    let Ok(evaluation) = retained.as_result() else {
        panic!("family refusal changed to a call failure");
    };
    assert_eq!(
        evaluation.stop.as_ref().unwrap().operation,
        Some("filament.op.text.to_integer")
    );
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(refusal)) = &evaluation.outcome else {
        panic!("family refusal category changed");
    };
    assert_eq!(refusal.catalog_code(), refusal_code);
    assert_eq!(refusal.catalog_fields(), refusal_fields);
    let refusal_projection_after =
        projection::catalog_fields(refusal.as_ref(), &bounds, &storage, &mut |_| {
            Ok::<_, filament_exact::Stop>(())
        })
        .unwrap()
        .unwrap()
        .unwrap();
    assert_eq!(
        refusal_projection.iter().collect::<Vec<_>>(),
        refusal_projection_after.iter().collect::<Vec<_>>()
    );
    drop(retained);

    let undefined = StateModelUndefined::OnlyNotOne {
        population: "customers".into(),
        found: 2,
    };
    let undefined_record = undefined.undefined_record();
    let undefined_code = undefined.catalog_code();
    let undefined_prefix = undefined.catalog_prefix();
    let undefined_projection =
        projection::undefined_record(&undefined, &bounds, &storage, &mut |_| {
            Ok::<_, filament_exact::Stop>(())
        })
        .unwrap()
        .unwrap();
    let retained = round_trip(
        "undefined",
        &owners,
        make_eval(FamilyResult::Undefined(Box::new(undefined))),
        &bounds,
        &storage,
    );
    let Ok(evaluation) = retained.as_result() else {
        panic!("family undefined changed to a call failure");
    };
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(undefined)) = &evaluation.outcome
    else {
        panic!("family undefined category changed");
    };
    assert_eq!(undefined.catalog_code(), undefined_code);
    assert_eq!(undefined.catalog_prefix(), undefined_prefix);
    assert_eq!(undefined.undefined_record(), undefined_record);
    let undefined_projection_after =
        projection::undefined_record(undefined.as_ref(), &bounds, &storage, &mut |_| {
            Ok::<_, filament_exact::Stop>(())
        })
        .unwrap()
        .unwrap();
    assert_eq!(undefined_projection_after, undefined_projection);
    drop(retained);

    // Keep the registered code and cause intact while changing only the
    // producer prefix. The decoder must reject this same-code, same-cause pair.
    let mut prefixed_wire = Vec::new();
    let mut writer = Writer::new(&mut prefixed_wire, Limits::new(8192));
    result_wire::write_result(
        &Ok(make_eval(FamilyResult::Undefined(Box::new(
            StateModelUndefined::OnlyNotOne {
                population: "customers".into(),
                found: 2,
            },
        )))),
        &owners,
        &mut writer,
    )
    .unwrap();
    writer.finish().unwrap();
    let prefix = b"state-model";
    let replacement = b"other-model";
    assert_eq!(prefix.len(), replacement.len());
    let start = prefixed_wire
        .windows(prefix.len())
        .rposition(|window| window == prefix)
        .expect("the encoded prefix is present");
    prefixed_wire[start..start + prefix.len()].copy_from_slice(replacement);
    let document = filament_canonical::read(&prefixed_wire, 8192).unwrap();
    assert!(matches!(
        result_wire::read_result(document.root(), &owners, &bounds, &storage),
        Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner)
    ));

    let incomplete = Incomplete {
        fields: fields("index", "9"),
        path: None,
    };
    let incomplete_code = incomplete.catalog_code();
    let incomplete_index = incomplete.occurrence_index();
    let incomplete_has_path = incomplete.value_path().is_some();
    let incomplete_projection =
        projection::incomplete_fields(&incomplete, &bounds, &storage, &mut |_| {
            Ok::<_, filament_exact::Stop>(())
        })
        .unwrap()
        .unwrap()
        .unwrap();
    let retained = round_trip(
        "incomplete without path",
        &owners,
        make_eval(FamilyResult::Incomplete(Box::new(incomplete))),
        &bounds,
        &storage,
    );
    let Ok(evaluation) = retained.as_result() else {
        panic!("family incomplete changed to a call failure");
    };
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(incomplete)) = &evaluation.outcome
    else {
        panic!("family incomplete category changed");
    };
    assert_eq!(incomplete.catalog_code(), incomplete_code);
    assert_eq!(incomplete.occurrence_index(), incomplete_index);
    assert_eq!(incomplete.value_path().is_some(), incomplete_has_path);
    let incomplete_projection_after =
        projection::incomplete_fields(incomplete.as_ref(), &bounds, &storage, &mut |_| {
            Ok::<_, filament_exact::Stop>(())
        })
        .unwrap()
        .unwrap()
        .unwrap();
    assert_eq!(
        incomplete_projection.iter().collect::<Vec<_>>(),
        incomplete_projection_after.iter().collect::<Vec<_>>()
    );
    drop(retained);

    let unavailable = UnavailableObservation::new(9);
    let unavailable_code = unavailable.catalog_code();
    let unavailable_index = unavailable.occurrence_index();
    let unavailable_has_path = unavailable.value_path().is_some();
    let unavailable_projection =
        projection::incomplete_fields(&unavailable, &bounds, &storage, &mut |_| {
            Ok::<_, filament_exact::Stop>(())
        })
        .unwrap()
        .unwrap();
    let retained = round_trip(
        "incomplete unavailable fields",
        &owners,
        make_eval(FamilyResult::Incomplete(Box::new(unavailable))),
        &bounds,
        &storage,
    );
    let Ok(evaluation) = retained.as_result() else {
        panic!("unavailable incomplete changed to a call failure");
    };
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(incomplete)) = &evaluation.outcome
    else {
        panic!("unavailable incomplete category changed");
    };
    assert_eq!(incomplete.catalog_code(), unavailable_code);
    assert_eq!(incomplete.occurrence_index(), unavailable_index);
    assert_eq!(incomplete.value_path().is_some(), unavailable_has_path);
    let unavailable_projection_after =
        projection::incomplete_fields(incomplete.as_ref(), &bounds, &storage, &mut |_| {
            Ok::<_, filament_exact::Stop>(())
        })
        .unwrap()
        .unwrap();
    assert_eq!(unavailable_projection_after, unavailable_projection);
    drop(retained);

    let expected_path = RuntimeValuePath {
        observation: ObservationIdentity {
            authority: "fixture-authority".to_owned(),
            identity: "fixture-observation".to_owned(),
        },
        subject: ValuePathSubject::Invocation {
            invocation: InvocationIdentity::Observation(ObservationIdentity {
                authority: "fixture-authority".to_owned(),
                identity: "fixture-invocation".to_owned(),
            }),
            binding: InvocationBinding::Result,
        },
        steps: vec![
            ValuePathStep::MapKey(filament_exact::Value::Integer(
                filament_exact::Integer::one(),
            )),
            ValuePathStep::Index(9_007_199_254_740_992),
        ],
    };
    let retained = round_trip(
        "incomplete with path",
        &owners,
        make_eval(FamilyResult::Incomplete(Box::new(Incomplete {
            fields: fields("index", "9"),
            path: Some(expected_path),
        }))),
        &bounds,
        &storage,
    );
    let Ok(evaluation) = retained.as_result() else {
        panic!("family incomplete changed to a call failure");
    };
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(incomplete)) = &evaluation.outcome
    else {
        panic!("family incomplete category changed");
    };
    let path = incomplete.value_path().expect("value path must round-trip");
    assert_eq!(path.observation.authority, "fixture-authority");
    assert_eq!(path.observation.identity, "fixture-observation");
    let ValuePathSubject::Invocation {
        invocation: InvocationIdentity::Observation(invocation),
        binding: InvocationBinding::Result,
    } = &path.subject
    else {
        panic!("value path subject changed");
    };
    assert_eq!(invocation.authority, "fixture-authority");
    assert_eq!(invocation.identity, "fixture-invocation");
    assert!(matches!(
        path.steps.as_slice(),
        [
            ValuePathStep::MapKey(filament_exact::Value::Integer(value)),
            ValuePathStep::Index(9_007_199_254_740_992)
        ] if *value == filament_exact::Integer::one()
    ));
}

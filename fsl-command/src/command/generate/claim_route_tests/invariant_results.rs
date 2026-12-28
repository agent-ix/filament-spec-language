// SPDX-License-Identifier: AGPL-3.0-or-later
//! Package-mode Generate controls for original source invariant signatures.

use super::*;
use filament_checked::model::capability::Capability;
use filament_contract_model::CheckedSourceOperationReadErrorCode;
use fsl_package::proof::ProofSelectionRefusal;
#[cfg(feature = "test-support")]
use fsl_replay::spine::compile_request_count;
#[cfg(feature = "test-support")]
use fsl_replay_spine::spine::lifecycle::UNIT_FINISHES;

fn invariant_handoff() -> tempfile::TempDir {
    let directory = tempfile::tempdir().unwrap();
    compile(
        directory.path(),
        "language \"ix:native\" edition \"1-draft\";
         profile v = \"filament.model.complete/v1\";
         object Order {
             total: Int[0, 9];
             operation measure(n: Integer): Integer;
             operation tally(): Integer;
         }
         object Sub extends Order {
             operation measure(m: Integer): Integer redefines Order::measure;
         }
         body B using v on Sub::measure(m) { m }
         body C using v on Order::measure(n) { n }
         invariant J using v on Sub at current { self.total >= 0 }",
        json!({}),
    );
    directory
}

fn invariant_request(directory: &Path) -> PathBuf {
    let mut invariant = item("J");
    invariant["kind"] = json!("operation-contract");
    write_request(directory, package_items(json!([invariant])))
}

#[test]
#[trace("FSpec-FR-610-AC-10", "FSpec-FR-840-AC-6")]
fn prepared_bare_invariant_lends_the_original_effective_census() {
    let directory = invariant_handoff();
    let path = invariant_request(directory.path());
    let mut executor = Recorder::default();
    run(&path, &mut executor);
    assert_eq!(
        executor.bare_operations,
        [(1, "measure".to_owned()), (2, "tally".to_owned())]
    );
}

#[test]
#[trace("FSpec-FR-610-AC-13")]
fn prepared_bare_invariant_refuses_missing_same_operation_result() {
    #[cfg(feature = "test-support")]
    let before_fixture = UNIT_FINISHES.with(std::cell::Cell::get);
    let directory = invariant_handoff();
    #[cfg(feature = "test-support")]
    let after_fixture = UNIT_FINISHES.with(std::cell::Cell::get);
    #[cfg(feature = "test-support")]
    assert!(
        after_fixture > before_fixture,
        "fixture compilation exercises the counter"
    );
    let handoff = directory.path().join("handoff");
    #[cfg(feature = "test-support")]
    let (compile_requests, unit_finishes) = exercise_compile_request(directory.path());
    let identities_path = handoff.join("identities.json");
    let mut identities: Value =
        serde_json::from_slice(&std::fs::read(&identities_path).unwrap()).unwrap();
    let order = identities["source_objects"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["source_identity"] == "Order")
        .unwrap();
    let tally = order["operations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|operation| operation["identity"] == "Order::tally")
        .unwrap();
    assert!(tally
        .as_object_mut()
        .unwrap()
        .remove("result")
        .unwrap()
        .is_object());
    std::fs::write(identities_path, identities.to_string()).unwrap();

    let package_path = handoff.join("checked-package.json");
    let mut wire: Value = serde_json::from_slice(&std::fs::read(&package_path).unwrap()).unwrap();
    assert!(wire
        .as_object_mut()
        .unwrap()
        .remove("operation_bodies")
        .is_some());
    let legacy =
        filament_canonical::to_vec(&wire, filament_canonical::Limits::new(1_000_000)).unwrap();
    std::fs::write(package_path, legacy).unwrap();
    assert!(directory.path().join("unit.native").is_file());

    let (declaring, claim, occurrence) = with_inputs(directory.path(), json!([]), |inputs| {
        assert!(inputs.package().operation_body_rows().is_none());
        let row = inputs
            .identity_rows()
            .source_objects()
            .iter()
            .find(|row| row.source_identity.as_ref() == "Order")
            .expect("the original source object is admitted");
        let key = inputs
            .package()
            .structural_key(&row.structural_node)
            .unwrap()
            .clone();
        let context = FixtureContext::new();
        let ClaimRoute::Row(index) = inputs
            .requirement_rows(context.bounds(), context.storage())
            .claim_route("J", Capability::OperationContract)
            .unwrap()
        else {
            panic!("the original invariant has an admitted requirement");
        };
        let requirement = &inputs.requirement_items()[index];
        let claim = inputs.package().structural_key(&requirement.claim).unwrap();
        (key, claim.clone(), requirement.occurrence.clone())
    });

    // Package mode provides a strict I2 loan to the existing preparation
    // callback. The authored source is available on disk without a source
    // acquisition in this request.
    struct PackageOnly(Recorder);
    impl GenerateExecutor for PackageOnly {
        type Prepared = Prepared;

        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            items: &[GenerateRequestItem],
            cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            assert!(matches!(inputs, GenerateAdmittedInputs::Package(_)));
            self.0.prepare(inputs, items, cancel)
        }

        fn generate_item(
            &mut self,
            _: &Self::Prepared,
            _: &GenerateDispatch<'_>,
        ) -> GenerateExecution {
            panic!("missing same-operation evidence must refuse before backend dispatch")
        }
    }
    let request = invariant_request(directory.path());
    let mut executor = PackageOnly(Recorder::default());
    let result = generate_from_path(
        &request,
        None,
        &mut executor,
        &crate::command::CommandLimits::generate(),
        crate::command::RunLimits::default(),
        &Cancel::new(),
    );
    let Err(GenerateRunFailure::ProofSelection(ProofSelectionRefusal::MissingOperationResult(
        missing,
    ))) = result
    else {
        panic!("the original inherited operation must refuse before generation: {result:?}");
    };
    assert_eq!(missing.operation, "Order::tally");
    assert_eq!(missing.ordinal, 2);
    assert_eq!(missing.declaring.as_ref(), &declaring);
    assert_eq!(missing.claim.as_ref(), &claim);
    assert_eq!(missing.occurrence, occurrence);
    assert_eq!(
        missing.code(),
        CheckedSourceOperationReadErrorCode::UnavailableSignature
    );
    assert_eq!(
        executor.0.parts.len(),
        1,
        "the invariant reached preparation"
    );
    #[cfg(feature = "test-support")]
    assert_eq!(
        UNIT_FINISHES.with(std::cell::Cell::get),
        unit_finishes,
        "package admission and proof selection must not execute the compiler"
    );
    #[cfg(feature = "test-support")]
    assert_eq!(
        compile_request_count(),
        compile_requests,
        "package admission and proof selection must not request a recompile"
    );
}

#[cfg(feature = "test-support")]
fn exercise_compile_request(directory: &Path) -> (u64, usize) {
    use fsl_replay::{CompileRequest, CompileUnit, StageLimits};
    use fsl_replay_base::bounds::ReplayLimits;
    use fsl_replay_spine::spine::DependencyInput;
    use fsl_semantics::model::intake::ModelPackageInput;

    let bytes = std::fs::read(directory.join("unit.native")).unwrap();
    let packages = ModelPackageInput::new();
    let dependencies = DependencyInput::default();
    let context = FixtureContext::new();
    let request = CompileRequest::new(
        CompileUnit {
            source: fsl_foundation::SourceIdentity::new("agent-ix", "test:claims"),
            package_name: "test:claims".to_owned(),
            path: "unit.native",
            bytes: &bytes,
        },
        &packages,
        &dependencies,
        StageLimits::default(),
        ReplayLimits::default(),
    );
    let before = compile_request_count();
    fsl_replay::compile_admitted(request, &context.exec())
        .expect("the original source admits through the authenticated compiler route");
    let requests = compile_request_count();
    assert_eq!(
        requests,
        before + 1,
        "the compile-admission request is counted"
    );
    (requests, UNIT_FINISHES.with(std::cell::Cell::get))
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1275 (FR-492-AC-1, FR-492-AC-5 to FR-492-AC-7): a consumer encodes a
//! refinement's `Initial` and `Step { row }` queries through the `fsl_replay`
//! root. The queries are called as `fsl_replay::encode_refinement_query`
//! over a `RefinementQueryRequest` built from `fsl_replay` root items alone
//! (the retained checked closure from `acquire_checked_closure`, the node key
//! from `refinement_node_key`, the population key from
//! `RefinementUniverse::for_population`). The fixture supplies only document
//! values and the assertion oracle.

use filament_eval::StorageLimits;
use fsl_package::EmitLimits;
use fsl_replay::{
    acquire_checked_closure, encode_refinement_query, CheckedClosureHandle, DependencyInput,
    RefinementKeyRefusal, RefinementQueryKind, RefinementQueryRequest, RefinementQuerySubject,
    RefinementUniverse, ReplayLimits, SourceIdentity, StageLimits,
};
use fsl_replay_spine::route::{route_bounds, route_ctx, test_bounds, test_limits};
use ix_trace_rs::trace;

use crate::refinement_fixture::{
    cas_refines_counter, key, packages, unit_text, Variant, World, CAS, SPEC,
};
use crate::refinement_proofs::row_of;

/// The declared name of the refinement in the fixture text.
const REFINEMENT: &str = "CasRefinesCounter";

/// Run `body` with the retained checked closure of the unit that declares
/// the refinement text `refinement`, obtained through `acquire_checked_closure`.
fn with_closure<T>(refinement: &str, body: impl FnOnce(&CheckedClosureHandle, &World) -> T) -> T {
    let world = World::new(refinement);
    let documents = packages(Variant::CAS);
    let text = unit_text(&documents, refinement, Variant::CAS);
    let native = fsl_package::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let compiled = acquire_checked_closure(
        fsl_replay::CompileUnit {
            source: SourceIdentity::new("agent-ix", "refinement"),
            package_name: "fixture".to_owned(),
            path: "refinement.native",
            bytes: text.as_bytes(),
        },
        &documents,
        &DependencyInput::default(),
        StageLimits::default(),
        ReplayLimits::default(),
        &native,
    )
    .expect("the unit compiles");
    body(compiled.handle(), &world)
}

/// Run `body` with the facade request of the refinement text `refinement`.
///
/// The closure, the refinement's `NodeKey` (by declared name) and the
/// population's `DeclarationKey` (by declared package and name) come from
/// `fsl_replay` root items alone. What still comes from the fixture `World`
/// is the document values: the provision maps, the initial documents and the
/// object keys (QSL-1282 scope), and the oracle used only by the assertions.
fn with_request<T>(
    refinement: &str,
    body: impl FnOnce(&RefinementQueryRequest<'_>, &World) -> T,
) -> T {
    with_closure(refinement, |handle, world| {
        let subject = |model: &str, initial| {
            RefinementQuerySubject::new(
                world.package_provision(),
                world.snapshot_provision(),
                vec![initial],
                vec![RefinementUniverse::for_population(
                    model,
                    &fsl_foundation::ident::PopulationName::decode("counters".to_owned()),
                    world.object_keys().to_vec(),
                )],
                1_000_000,
                EmitLimits::fixture(),
            )
        };
        let node = handle
            .refinement_node_key(REFINEMENT)
            .expect("the refinement is declared");
        let request = RefinementQueryRequest::new(
            handle,
            node,
            subject(CAS, world.concrete_initial()),
            subject(SPEC, world.abstract_initial()),
        );
        body(&request, world)
    })
}

fn script(request: &RefinementQueryRequest<'_>, kind: RefinementQueryKind) -> String {
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    String::from_utf8(encode_refinement_query(request, kind, &mut ctx).expect("encodes"))
        .expect("UTF-8")
}

/// FR-492-AC-1: the facade entry encodes the `Initial` query and the
/// `Step` query of a named row, and the script of a row is not the script of
/// another row.
#[trace("TC-1275", "FR-492-AC-1")]
#[test]
fn the_facade_encodes_initial_and_step_queries() {
    with_request(&cas_refines_counter(), |request, world| {
        let peek = row_of(world, "peek");
        let commit = row_of(world, "commitA");
        let initial = script(request, RefinementQueryKind::Initial);
        assert!(initial.starts_with("(set-logic QF_LIA)\n"));
        assert!(initial.ends_with("(check-sat)\n"));
        assert!(!initial.contains("s1."));
        let stutter = script(request, RefinementQueryKind::Step { row: peek });
        let operation = script(request, RefinementQueryKind::Step { row: commit });
        assert!(stutter.contains("s1.c.value"));
        assert_ne!(stutter, operation);
        assert_eq!(
            stutter,
            script(request, RefinementQueryKind::Step { row: peek })
        );
    });
}

/// FR-492-AC-5: the declared name of a refinement resolves to its node key,
/// and the key names the same refinement the checked graph holds.
#[trace("TC-1275", "FR-492-AC-5")]
#[test]
fn a_declared_refinement_name_resolves_to_its_node_key() {
    with_closure(&cas_refines_counter(), |handle, world| {
        let node = handle.refinement_node_key(REFINEMENT).expect("resolves");
        assert_eq!(node, world.refinement().identity().expect("emits").clone());
        assert_eq!(
            node,
            handle.refinement_node_key(REFINEMENT).expect("stable")
        );
    });
}

/// FR-492-AC-6: an unknown name and a name declared as another kind each
/// refuse with their own typed refusal.
#[trace("TC-1275", "FR-492-AC-6")]
#[test]
fn an_unknown_or_non_refinement_name_is_refused() {
    with_closure(&cas_refines_counter(), |handle, _| {
        assert_eq!(
            handle.refinement_node_key("Missing"),
            Err(RefinementKeyRefusal::UnknownName {
                name: "Missing".to_owned()
            })
        );
        assert_eq!(
            handle.refinement_node_key("CanInc"),
            Err(RefinementKeyRefusal::NotARefinement {
                name: "CanInc".to_owned()
            })
        );
    });
}

/// FR-492-AC-7: the by-name population constructor builds the declaration key
/// of the population declared in the package.
#[trace("TC-1275", "FR-492-AC-7")]
#[test]
fn a_population_universe_is_keyed_by_declared_name() {
    let universe = RefinementUniverse::for_population(
        CAS,
        &fsl_foundation::ident::PopulationName::decode("counters".to_owned()),
        vec!["a".to_owned()],
    );
    assert_eq!(
        universe,
        RefinementUniverse::new(key(CAS, "counters"), vec!["a".to_owned()])
    );
}

// A zero-row refinement needs models with no operation classes. Merely
// deleting rows from CasRefinesCounter correctly fails FSL MissingRow.
fn with_zero_step_request(body: impl FnOnce(&RefinementQueryRequest<'_>)) {
    let world = World::new(&cas_refines_counter());
    let original = packages(Variant::CAS);
    let mut documents = fsl_semantics::model::intake::ModelPackageInput::new();
    for (identity, package) in original.iter() {
        let mut document = package.tree().clone();
        for declaration in document["types"].as_array_mut().expect("selected types") {
            if let Some(operations) = declaration.get_mut("operations") {
                operations
                    .as_array_mut()
                    .expect("operation declarations")
                    .clear();
            }
        }
        let bytes = serde_json::to_vec(&document).expect("operation-free fixture document");
        documents
            .insert(
                identity.clone(),
                fsl_semantics::model::intake::ModelPackageDocument::from_value(document),
                u64::try_from(bytes.len()).expect("fixture size fits u64"),
            )
            .expect("operation-free fixture identities remain unique");
    }
    let native = fsl_package::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         model Spec = \"{SPEC}\";\n\
         model Impl = \"{CAS}\";\n\
         refinement CasRefinesCounter using inf abstract Spec concrete Impl {{\n\
         population Spec::counters from Impl::counters;\n\
         object Spec::Counter from Impl::Counter {{ value = self.value; }}\n\
         }}\n"
    );
    let compiled = acquire_checked_closure(
        fsl_replay::CompileUnit {
            source: SourceIdentity::new("agent-ix", "zero-step-refinement"),
            package_name: "zero-step".to_owned(),
            path: "zero.native",
            bytes: text.as_bytes(),
        },
        &documents,
        &DependencyInput::default(),
        StageLimits::default(),
        ReplayLimits::default(),
        &native,
    )
    .expect("operation-free models admit a genuine zero-row refinement");
    let subject = |model: &str, initial| {
        RefinementQuerySubject::new(
            &documents,
            world.snapshot_provision(),
            vec![initial],
            vec![RefinementUniverse::for_population(
                model,
                &fsl_foundation::ident::PopulationName::decode("counters".to_owned()),
                world.object_keys().to_vec(),
            )],
            1_000_000,
            EmitLimits::fixture(),
        )
    };
    let request = RefinementQueryRequest::new(
        compiled.handle(),
        compiled
            .handle()
            .refinement_node_key(REFINEMENT)
            .expect("zero-row refinement key"),
        subject(CAS, world.concrete_initial()),
        subject(SPEC, world.abstract_initial()),
    );
    body(&request);
}

// These are authored adapter framing controls, not CG solver-run evidence.
type HandoffPart = (Option<u64>, Vec<u8>, Vec<u8>);

fn handoff(parts: &[HandoffPart]) -> Vec<u8> {
    let mut bytes = u64::try_from(parts.len())
        .expect("fixture count")
        .to_le_bytes()
        .to_vec();
    for (row, query, proof) in parts {
        append_handoff_part(&mut bytes, *row, Some(query), Some(proof));
    }
    bytes
}

fn append_handoff_part(
    bytes: &mut Vec<u8>,
    row: Option<u64>,
    query: Option<&[u8]>,
    proof: Option<&[u8]>,
) {
    match row {
        None => bytes.push(0),
        Some(row) => {
            bytes.push(1);
            bytes.extend_from_slice(&row.to_le_bytes());
        }
    }
    for field in [query, proof].into_iter().flatten() {
        bytes.extend_from_slice(
            &u64::try_from(field.len())
                .expect("fixture bytes")
                .to_le_bytes(),
        );
        bytes.extend_from_slice(field);
    }
}

fn public_parts(request: &RefinementQueryRequest<'_>) -> Vec<HandoffPart> {
    use crate::refinement_proofs::{initial_proof, step_proof};
    let query = script(request, RefinementQueryKind::Initial);
    let mut parts = vec![(
        None,
        query.as_bytes().to_vec(),
        initial_proof(&query).into_bytes(),
    )];
    for row in 0..request.step_count().expect("selected steps") {
        let row = u64::try_from(row).expect("fixture row");
        let query = script(request, RefinementQueryKind::Step { row });
        parts.push((
            Some(row),
            query.as_bytes().to_vec(),
            step_proof(&query).into_bytes(),
        ));
    }
    parts
}

#[trace(
    "TC-1275",
    "FR-314-AC-10",
    "FR-492-AC-8",
    "FR-492-AC-10",
    "FR-492-AC-12",
    "FR-492-AC-13"
)]
#[test]
fn public_handoff_preserves_selected_rows_and_delegates_the_native_checker() {
    use filament_exact::Cancel;
    use fsl_replay::{CertificateCheckLimits, SmtProofCheck};
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    with_request(&cas_refines_counter(), |request, world| {
        assert_eq!(
            request.refinement_key(),
            world.refinement().identity().expect("emits")
        );
        assert_eq!(request.step_count().expect("row count"), 7);
        let parts = public_parts(request);
        let limits = CertificateCheckLimits::default();
        let certificate = request
            .assemble_smt_certificate(&handoff(&parts), &limits, &Cancel::new())
            .expect("complete adapter input");
        let mut reversed = parts.clone();
        reversed.reverse();
        assert!(request
            .assemble_smt_certificate(&handoff(&reversed), &limits, &Cancel::new())
            .is_ok());
        assert_eq!(certificate.base.query, parts[0].1);
        assert_eq!(certificate.base.proof, parts[0].2);
        for (part, expected) in certificate.steps.iter().zip(parts.iter().skip(1)) {
            assert_eq!(part.query, expected.1);
            assert_eq!(part.proof, expected.2);
        }
        assert!(matches!(
            request.check_smt_proof(&certificate, &limits, &mut ctx),
            Ok(SmtProofCheck::Verified)
        ));
    });
    with_zero_step_request(|request| {
        assert_eq!(request.step_count().expect("zero selected rows"), 0);
        let parts = public_parts(request);
        let certificate = request
            .assemble_smt_certificate(
                &handoff(&parts),
                &CertificateCheckLimits::default(),
                &Cancel::new(),
            )
            .expect("base only");
        assert!(certificate.steps.is_empty());
        assert!(matches!(
            request.check_smt_proof(
                &certificate,
                &CertificateCheckLimits::default(),
                &mut ctx
            ),
            Ok(SmtProofCheck::Verified)
        ));
    });
}

#[trace(
    "TC-1275",
    "FR-314-AC-11",
    "FR-314-AC-12",
    "FR-314-AC-13",
    "FR-314-AC-14",
    "FR-314-AC-15",
    "FR-314-AC-16",
    "FR-492-AC-9"
)]
#[test]
fn public_handoff_refuses_invalid_framing_and_selected_record_shapes() {
    use filament_exact::Cancel;
    use fsl_replay::{CertificateCheckLimits, RefinementHandoffRefusal as Error};
    with_request(&cas_refines_counter(), |request, _| {
        let original = public_parts(request);
        let limits = CertificateCheckLimits::default();
        let assert_error = |bytes: Vec<u8>| {
            let result = request.assemble_smt_certificate(&bytes, &limits, &Cancel::new());
            assert!(
                matches!(result, Err(Error::Shape)),
                "expected shape refusal: {result:?}"
            );
        };
        let assert_malformed = |bytes: Vec<u8>| {
            assert!(
                matches!(
                    request.assemble_smt_certificate(&bytes, &limits, &Cancel::new()),
                    Err(Error::Malformed(_))
                ),
                "expected malformed handoff"
            )
        };
        for removed in [0, 4] {
            let mut parts = original.clone();
            parts.remove(removed);
            assert_error(handoff(&parts));
        }
        for slot in [0, 4] {
            let mut parts = original.clone();
            parts[slot] = parts[1].clone();
            assert_error(handoff(&parts));
        }
        let mut duplicate_base = original.clone();
        duplicate_base[4] = original[0].clone();
        assert_error(handoff(&duplicate_base));
        let mut duplicate_step = original.clone();
        duplicate_step[5] = original[4].clone();
        assert_error(handoff(&duplicate_step));
        let mut parts = original.clone();
        parts[4].0 = Some(7);
        assert_error(handoff(&parts));

        let mut prefix = u64::try_from(original.len())
            .expect("fixture count")
            .to_le_bytes()
            .to_vec();
        for part in original.iter().filter(|(row, _, _)| *row != Some(3)) {
            append_handoff_part(&mut prefix, part.0, Some(&part.1), Some(&part.2));
        }
        let mut absent_query = prefix.clone();
        append_handoff_part(&mut absent_query, Some(3), None, None);
        assert_malformed(absent_query);
        let mut absent_proof = prefix;
        append_handoff_part(&mut absent_proof, Some(3), Some(b"row-three-query"), None);
        assert_malformed(absent_proof);

        assert_error(handoff(&original[..1]));
        let honest = handoff(&original);
        for end in 0..honest.len() {
            let result = request.assemble_smt_certificate(&honest[..end], &limits, &Cancel::new());
            assert!(
                matches!(result, Err(Error::Malformed(_))),
                "truncated at {end}: {result:?}"
            );
        }
        let mut unknown = honest.clone();
        unknown[8] = 2;
        assert_malformed(unknown);
        let mut impossible = honest.clone();
        impossible[9..17].copy_from_slice(&u64::MAX.to_le_bytes());
        assert_malformed(impossible);
        let mut trailing = honest;
        trailing.push(0);
        assert_malformed(trailing);
    });
}

#[trace("TC-1275", "FR-314-AC-17", "FR-492-AC-10")]
#[test]
fn public_assembly_keeps_bad_proofs_present_for_the_native_checker() {
    use filament_exact::Cancel;
    use fsl_replay::{CertificateCheckLimits, CertificateLocus, CertificateRule, QueryPart};
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    with_request(&cas_refines_counter(), |request, _| {
        let limits = CertificateCheckLimits::default();
        for (proof, rule) in [
            (vec![], CertificateRule::NotRefutation),
            (vec![0xff], CertificateRule::Malformed),
        ] {
            let mut parts = public_parts(request);
            parts[0].2 = proof.clone();
            let certificate = request
                .assemble_smt_certificate(&handoff(&parts), &limits, &Cancel::new())
                .expect("present proof assembles");
            assert_eq!(certificate.base.proof, proof);
            let rejected = request
                .check_smt_proof(&certificate, &limits, &mut ctx)
                .expect_err("native proof rejection");
            assert_eq!(rejected.rule, rule);
            assert!(matches!(
                rejected.at,
                CertificateLocus::Query {
                    part: QueryPart::Base
                }
            ));
        }
        let mut parts = public_parts(request);
        parts[0].1.push(b' ');
        let certificate = request
            .assemble_smt_certificate(&handoff(&parts), &limits, &Cancel::new())
            .expect("query copied without reinterpretation");
        let rejected = request
            .check_smt_proof(&certificate, &limits, &mut ctx)
            .expect_err("wrong query refuses");
        assert_eq!(rejected.rule, CertificateRule::QueryMismatch);
    });
}

/// FR-314 / FR-492-AC-10: a well-formed proof whose last command uses a rule
/// the checker does not decide (`symm`) reaches the checker with its bytes
/// unchanged and is `Unverifiable` at that command, never `Verified`.
#[trace("TC-1275", "FR-314-AC-2", "FR-492-AC-10")]
#[test]
fn public_check_reports_an_unsupported_rule_as_unverifiable_not_verified() {
    use crate::refinement_proofs::initial_proof;
    use filament_exact::Cancel;
    use fsl_replay::{CertificateCheckLimits, QueryPart, SmtProofCheck};
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    with_request(&cas_refines_counter(), |request, _| {
        let limits = CertificateCheckLimits::default();
        let mut parts = public_parts(request);
        let query = String::from_utf8(parts[0].1.clone()).expect("query is text");
        let proof = format!(
            "{}(step t2 (cl) :rule symm :premises (t1))\n",
            initial_proof(&query)
        );
        parts[0].2 = proof.clone().into_bytes();
        let certificate = request
            .assemble_smt_certificate(&handoff(&parts), &limits, &Cancel::new())
            .expect("an unsupported rule still assembles");
        assert_eq!(certificate.base.proof, proof.as_bytes());
        assert!(matches!(
            request.check_smt_proof(&certificate, &limits, &mut ctx),
            Ok(SmtProofCheck::Unverifiable {
                part: QueryPart::Base,
                step: 4
            })
        ));
    });
}

#[trace("TC-1275", "FR-492-AC-11")]
#[test]
fn public_handoff_stops_at_its_own_exact_stage_limits_and_cancellation() {
    use filament_exact::{Cancel, CancelCause};
    use fsl_replay::{
        CertificateCheckLimits, IncompleteCause, ModelCheckLimit,
        RefinementHandoffRefusal as Error, SmtProofCheck,
    };
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    with_request(&cas_refines_counter(), |request, _| {
        let bytes = handoff(&public_parts(request));
        let limits = CertificateCheckLimits {
            max_certificate_bytes: u64::try_from(bytes.len()).expect("size"),
            max_certificate_edges: 8,
            ..CertificateCheckLimits::default()
        };
        let certificate = request
            .assemble_smt_certificate(&bytes, &limits, &Cancel::new())
            .expect("exact assembly budgets");
        for bound in [0, limits.max_certificate_bytes - 1] {
            let short = CertificateCheckLimits {
                max_certificate_bytes: bound,
                ..limits
            };
            assert!(matches!(
                request.assemble_smt_certificate(&bytes, &short, &Cancel::new()),
                Err(Error::Stopped(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::CertificateMaxBytes,
                    value: _bound,
                    required: None,
                }))
            ));
        }
        for bound in [0, 7] {
            let short = CertificateCheckLimits {
                max_certificate_edges: bound,
                ..limits
            };
            assert!(matches!(
                request.assemble_smt_certificate(&bytes, &short, &Cancel::new()),
                Err(Error::Stopped(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::CertificateMaxEdges,
                    value: _bound,
                    required: None,
                }))
            ));
        }
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            request.assemble_smt_certificate(&bytes, &limits, &cancel),
            Err(Error::Stopped(IncompleteCause::Cancelled {
                source: CancelCause::Requested
            }))
        ));
        assert!(matches!(
            request.check_smt_proof(&certificate, &limits, &mut ctx),
            Ok(SmtProofCheck::Stopped(IncompleteCause::LimitReached { .. }))
        ));
        assert!(matches!(
            request.check_smt_proof(
                &certificate,
                &CertificateCheckLimits::default(),
                &mut ctx
            ),
            Ok(SmtProofCheck::Verified)
        ));
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let cancelled = route_bounds(test_limits(), &cancel);
        let mut cancelled_ctx = route_ctx(&cancelled, StorageLimits::default());
        let checked = request.check_smt_proof(
            &certificate,
            &CertificateCheckLimits::default(),
            &mut cancelled_ctx,
        );
        assert!(
            matches!(
                &checked,
                Ok(SmtProofCheck::Stopped(IncompleteCause::Stopped { stop }))
                    if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
            ),
            "{checked:?}"
        );
    });
}

#[trace("TC-1275", "FR-492-AC-9", "FR-492-AC-13")]
#[test]
fn a_request_key_from_another_refinement_cannot_define_the_selected_rows() {
    use filament_exact::Cancel;
    use fsl_replay::{CertificateCheckLimits, RefinementHandoffRefusal, SmtEncodingRefusal};
    let foreign = World::new(&cas_refines_counter().replace(
        "refinement CasRefinesCounter ",
        "refinement OtherRefinement ",
    ));
    let foreign_key = foreign
        .refinement()
        .identity()
        .expect("foreign refinement emits")
        .clone();
    with_closure(&cas_refines_counter(), |handle, world| {
        let subject = |model: &str, initial| {
            RefinementQuerySubject::new(
                world.package_provision(),
                world.snapshot_provision(),
                vec![initial],
                vec![RefinementUniverse::for_population(
                    model,
                    &fsl_foundation::ident::PopulationName::decode("counters".to_owned()),
                    world.object_keys().to_vec(),
                )],
                1_000_000,
                EmitLimits::fixture(),
            )
        };
        let request = RefinementQueryRequest::new(
            handle,
            foreign_key.clone(),
            subject(CAS, world.concrete_initial()),
            subject(SPEC, world.abstract_initial()),
        );
        assert_eq!(request.refinement_key(), &foreign_key);
        assert!(matches!(
            request.step_count(),
            Err(SmtEncodingRefusal::Fault(_))
        ));
        assert!(matches!(
            request.assemble_smt_certificate(
                &handoff(&[(None, vec![], vec![])]),
                &CertificateCheckLimits::default(),
                &Cancel::new()
            ),
            Err(RefinementHandoffRefusal::Fault(_))
        ));
    });
}

#[trace("TC-1275", "FR-492-AC-8", "FR-492-AC-13")]
#[test]
fn removing_steps_from_a_model_with_operations_is_not_a_zero_row_selection() {
    use fsl_replay::{AdmittedRefusal, CompileRefusal};
    use fsl_semantics::check::{CheckCause, RefinementCause};
    let native = fsl_package::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let documents = packages(Variant::CAS);
    let missing = cas_refines_counter()
        .lines()
        .filter(|line| !line.trim_start().starts_with("step "))
        .collect::<Vec<_>>()
        .join("\n");
    let source = unit_text(&documents, &missing, Variant::CAS);
    let result = acquire_checked_closure(
        fsl_replay::CompileUnit {
            source: SourceIdentity::new("agent-ix", "missing-step-refinement"),
            package_name: "missing-step".to_owned(),
            path: "missing.native",
            bytes: source.as_bytes(),
        },
        &documents,
        &DependencyInput::default(),
        StageLimits::default(),
        ReplayLimits::default(),
        &native,
    );
    let Err(AdmittedRefusal::Package(refusal)) = result else {
        panic!("missing operation rows must not produce a retained closure");
    };
    let CompileRefusal::Check { refusals } = *refusal else {
        panic!("operation completeness must reach the checker");
    };
    assert!(refusals.iter().any(|refusal| matches!(refusal.cause.as_ref(),
        CheckCause::Refinement(refusal) if matches!(refusal.cause, RefinementCause::MissingRow { .. }))));
}

#[trace("FR-090-AC-28")]
#[test]
fn public_handoff_fault_keeps_its_source_and_identity() {
    use filament_exact::Cancel;
    use filament_semantic_value::catalog::InternalFault;
    use fsl_foundation::diagnostic::FaultEnvelope;
    use fsl_replay::{CertificateCheckLimits, RefinementHandoffRefusal};
    use std::error::Error as _;

    with_request(&cas_refines_counter(), |request, _| {
        let honest = handoff(&public_parts(request));
        let refusal = request
            .assemble_smt_certificate(
                &honest[..4],
                &CertificateCheckLimits::default(),
                &Cancel::new(),
            )
            .expect_err("a truncated record count is malformed");
        assert!(matches!(refusal, RefinementHandoffRefusal::Malformed(_)));
        let envelope = refusal
            .source()
            .and_then(|source| source.downcast_ref::<FaultEnvelope>())
            .expect("the refusal retains its fault envelope");
        let identity = InternalFault::new("refinement-smt-handoff", "malformed-input");
        assert_eq!(envelope.stage(), identity.stage());
        assert_eq!(envelope.invariant(), identity.invariant());
        assert_eq!(envelope.catalog_code(), identity.catalog_code());
        assert_eq!(envelope.category(), identity.category());
        let reader = envelope
            .source()
            .and_then(|source| source.downcast_ref::<std::io::Error>())
            .expect("the envelope retains the reader's error");
        assert_eq!(reader.kind(), std::io::ErrorKind::UnexpectedEof);
    });
}

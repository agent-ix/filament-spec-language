// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod tests {
    use filament_canonical::Limits;
    use ix_trace_rs::trace;

    use super::*;

    /// FR-090-AC-27: both expression routes keep the family's catalog code,
    /// cause and occurrence index. The cause stays unprojected until its
    /// owner projects it, which yields the cause's own (empty) field set.
    #[trace("FR-090-AC-27", "FR-1048-AC-4")]
    #[test]
    fn loop_proof_values_preserve_the_semantic_incomplete_snapshot() {
        use fsl_foundation::semantic_incomplete::IncompleteFields;

        fn project_owned(
            mut snapshot: crate::semantic_incomplete::SemanticIncomplete,
        ) -> crate::semantic_incomplete::SemanticIncomplete {
            assert!(matches!(snapshot.fields, IncompleteFields::Unprojected));
            assert!(snapshot.source.is_some(), "the original cause is retained");
            snapshot
                .project_fields(
                    &crate::test_support::context().0,
                    &crate::test_support::context().1,
                    &mut |_| Ok::<(), std::convert::Infallible>(()),
                )
                .expect("the owner funds the cause's projection");
            assert!(matches!(snapshot.fields, IncompleteFields::Projected(None)));
            assert!(snapshot.source_value_path().is_none());
            snapshot
        }

        let cause = filament_semantic_value::incomplete::UnavailableObservation::new(7);
        let result = crate::simulation::test_route::with_ctx(|ctx| {
            loop_value_outcome(
                FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(Box::new(cause))),
                ctx,
            )
        })
        .expect("the semantic family outcome has no kernel stop");
        let Err(ProtocolLoopProofFailure::FamilyIncomplete(actual)) = result else {
            panic!("the shared source/package conversion preserves the family incomplete")
        };
        let actual = std::sync::Arc::into_inner(actual).expect("the failure owns its snapshot");
        assert_eq!(actual.code, "unavailable_observation");
        assert_eq!(actual.cause, "missing-required-valuation");
        assert_eq!(actual.occurrence_index, Some(7));
        assert!(actual.value_path.is_none());
        assert!(matches!(actual.fields, IncompleteFields::Unprojected));
        assert!(actual.source.is_some());

        let value = value_outcome(filament_eval::Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(Box::new(
                filament_semantic_value::incomplete::UnavailableObservation::new(7),
            ))),
            location: None,
            losses: Vec::new(),
            stop: None,
            peak_live_occurrences: 0,
        })
        .expect("a semantic incomplete is not an expansion stop")
        .expect_err("the expression route preserves family incompleteness");
        let ClauseOutcome::FamilyIncomplete(value) = value else {
            panic!("the value route preserves the family incomplete")
        };
        assert_eq!(value.code, actual.code);
        assert_eq!(value.cause, actual.cause);
        assert_eq!(value.occurrence_index, actual.occurrence_index);
        let value = project_owned(*value);
        assert!(matches!(value.fields, IncompleteFields::Projected(None)));
    }

    /// The same root fault is reported within budget and never constructed
    /// when its root identity crosses the budget. A repeated key coalesces:
    /// it takes no slot and its root is not constructed again.
    #[trace("TC-521", "FR-126-AC-26")]
    #[test]
    fn protocol_initial_faults_follow_distinct_root_admission() {
        let fault = ProtocolRefusal::fault("settling-reaches-a-rest-point");
        let run = |limit| {
            let mut admitted = BTreeMap::new();
            let mut settled = 0;
            let result = crate::simulation::test_route::with_ctx(|ctx| {
                [0, 0, 1, 2].into_iter().try_for_each(|root| {
                    admit_initial_root(&mut admitted, vec![root], limit, ctx, |_| {
                        settled += 1;
                        if root == 1 {
                            return Err(fault.clone());
                        }
                        Ok(())
                    })
                })
            });
            (result, settled)
        };
        let (within, settled) = run(2);
        assert!(matches!(within, Err(InitialStateRefusal::Construction(found)) if found == fault));
        assert_eq!(settled, 2);
        let (outside, settled) = run(1);
        assert!(matches!(outside, Err(InitialStateRefusal::OverBudget(1))));
        assert_eq!(settled, 1);
    }

    /// Trace:
    #[test]
    fn generated_reference_binders_do_not_acquire_the_over_population() {
        let (bounds, storage) = crate::test_support::context();
        let over_binder = fsl_package::checked_node_id_of(&crate::test_ids::node_key(b"over"));
        let payload_binder =
            fsl_package::checked_node_id_of(&crate::test_ids::node_key(b"payload"));
        let reference = || {
            ObjectReference::construct(
                crate::test_ids::universe_id(b"shared"),
                crate::test_ids::effective_id(b"Call"),
                filament_exact::ObjectId::construct("call-1".to_owned(), &bounds, &storage)
                    .expect("object key"),
                &bounds,
                &storage,
            )
            .expect("a small reference")
        };
        let over = ModelInstance {
            population: filament_checked::key::DeclarationKey {
                package: "fixture".to_owned(),
                node: "calls".to_owned(),
            },
            key: "call-1".to_owned(),
        };
        let packaged = |value: Value, binder| {
            crate::simulation::test_route::with_ctx(|ctx| {
                package_binder_value(Some(value), binder, &over_binder, &over, ctx)
            })
        };
        let declared =
            packaged(Value::Reference(reference()), &over_binder).expect("declared over packages");
        assert_eq!(declared.references.len(), 1);
        assert!(declared.references[0].path.is_empty());
        assert_eq!(
            declared.references[0].population,
            fsl_semantics::model::key::population_node_key(&over.population, &bounds, &storage)
                .expect("population identity")
        );
        // The identical reference under a different binder is still ordinary
        // data; equal type, universe and key confer no population authority.
        let generated = packaged(Value::Reference(reference()), &payload_binder)
            .expect("generated reference remains packageable");
        assert!(generated.references.is_empty());
        let crate::value::SuppliedValue::Value(Value::Reference(actual)) = generated.value else {
            panic!("the generated reference must remain available")
        };
        assert_eq!(actual, reference());

        let nested = crate::test_support::option(
            ValueType::Reference(crate::test_ids::effective_id(b"Call")),
            Some(Value::Reference(reference())),
        );
        let packaged =
            packaged(nested, &over_binder).expect("nested reference remains packageable");
        assert!(packaged.references.is_empty());
        let crate::value::SuppliedValue::Value(Value::Option(actual)) = packaged.value else {
            panic!("the nested reference must remain available")
        };
        assert!(matches!(actual.payload(), Some(Value::Reference(held)) if *held == reference()));
    }

    /// The envelope's directly written result, bytes or refusal, against
    /// `filament_canonical::to_vec` of the same envelope.
    fn written_as_encoded(
        envelope: &Envelope<'_, Enc>,
        memory: Option<&[u8]>,
        bound: u64,
    ) -> Result<Vec<u8>, Error> {
        let limits = Limits::new(bound);
        let written = envelope.to_vec(&Canonicalizer::default(), memory, limits);
        let encoded = filament_canonical::to_vec(envelope, limits);
        assert_eq!(
            format!("{written:?}"),
            format!("{encoded:?}"),
            "under {bound} bytes"
        );
        written
    }

    /// FR-101-AC-2 and FR-101-AC-11: a protocol state key written from its
    /// members and the memory model's own bytes is the key's RFC 8785
    /// encoding, and refuses as that encoding does: a member or a memory
    /// component with no encoding, a member named `memory`, or a key past
    /// the byte bound.
    #[trace("TC-453", "FR-101-AC-2", "FR-101-AC-11")]
    #[test]
    fn a_protocol_key_is_written_and_refused_as_it_encodes() {
        let members = vec![
            ("type", Enc::text("simulation-state")),
            (
                "control",
                map_enc(vec![
                    (Enc::text("b"), Enc::Null),
                    (Enc::text("a"), Enc::Null),
                ]),
            ),
        ];
        let memory = Enc::Object(vec![("z", Enc::Null), ("y", Enc::text("\n"))]);
        let memory_bytes =
            filament_canonical::to_vec(&memory, Limits::new(u64::MAX)).expect("the memory encodes");
        let envelope = Envelope {
            members: &members,
            memory: &memory,
        };
        let length = filament_canonical::to_vec(&envelope, Limits::new(u64::MAX))
            .expect("the key encodes")
            .len();
        let length = u64::try_from(length).expect("a length fits u64");
        for bound in 0..length {
            written_as_encoded(&envelope, Some(&memory_bytes), bound)
                .expect_err("a key past the bound refuses");
        }
        written_as_encoded(&envelope, Some(&memory_bytes), length).expect("the key encodes");
        // The memory model wrote no bytes: the envelope's encoding decides.
        written_as_encoded(&envelope, None, u64::MAX).expect("the key encodes");

        let unencodable_memory = Enc::Unencodable("a memory component");
        written_as_encoded(
            &Envelope {
                members: &members,
                memory: &unencodable_memory,
            },
            None,
            u64::MAX,
        )
        .expect_err("the key has no encoding");
        let mut refused = members.clone();
        refused.push(("rest", Enc::Unencodable("a rest point")));
        written_as_encoded(
            &Envelope {
                members: &refused,
                memory: &memory,
            },
            Some(&memory_bytes),
            u64::MAX,
        )
        .expect_err("the key has no encoding");
        let mut duplicated = members;
        duplicated.push(("memory", Enc::Null));
        written_as_encoded(
            &Envelope {
                members: &duplicated,
                memory: &memory,
            },
            Some(&memory_bytes),
            u64::MAX,
        )
        .expect_err("the key has no encoding");
    }
}

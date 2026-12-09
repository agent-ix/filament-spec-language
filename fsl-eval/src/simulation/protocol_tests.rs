#[cfg(test)]
mod tests {
    use filament_canonical::Limits;
    use ix_trace_rs::trace;

    use super::*;

    #[trace("FR-090-AC-27", "FR-1048-AC-4")]
    #[ignore = "QSL-4365"]
    #[test]
    fn loop_proof_values_preserve_the_semantic_incomplete_snapshot() {
        let cause = filament_semantic_value::incomplete::UnavailableObservation::new(7);
        let result = loop_value_outcome(FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(
            Box::new(cause),
        )));
        let Err(ProtocolLoopProofFailure::FamilyIncomplete(actual)) = result else {
            panic!("the shared source/package conversion preserves the family incomplete")
        };
        assert_eq!(actual.code, "unavailable_observation");
        assert_eq!(actual.cause, "missing-required-valuation");
        assert!(matches!(
            actual.fields,
            fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None)
        ));
        assert_eq!(actual.occurrence_index, Some(7));
        assert!(actual.value_path.is_none());
        assert!(actual.source.is_none());

        let value = value_outcome(filament_eval::Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(Box::new(
                filament_semantic_value::incomplete::UnavailableObservation::new(7),
            ))),
            location: None,
            losses: Vec::new(),
            frame_depth: 0,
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
        assert!(matches!(
            value.fields,
            fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None)
        ));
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
            let result = [0, 0, 1, 2].into_iter().try_for_each(|root| {
                admit_initial_root(&mut admitted, vec![root], limit, || {
                    settled += 1;
                    if root == 1 {
                        return Err(fault.clone());
                    }
                    Ok(())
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
        let over_binder = fsl_package::checked_node_id_of(&crate::test_ids::node_key(b"over"));
        let payload_binder =
            fsl_package::checked_node_id_of(&crate::test_ids::node_key(b"payload"));
        let reference = ObjectReference::new(
            crate::test_ids::universe_id(b"shared"),
            crate::test_ids::effective_id(b"Call"),
            filament_exact::ObjectId::new("call-1").expect("object key"),
        );
        let over = ModelInstance {
            population: filament_checked::key::DeclarationKey {
                package: "fixture".to_owned(),
                node: "calls".to_owned(),
            },
            key: "call-1".to_owned(),
        };
        let root = Value::Reference(reference.clone());
        let declared = package_binder_value(Some(root.clone()), &over_binder, &over_binder, &over)
            .expect("declared over packages");
        assert_eq!(declared.references.len(), 1);
        assert!(declared.references[0].path.is_empty());
        assert_eq!(
            declared.references[0].population,
            fsl_semantics::model::key::population_node_key(&over.population)
                .expect("population identity")
        );
        // The identical reference under a different binder is still ordinary
        // data; equal type, universe and key confer no population authority.
        let generated = package_binder_value(Some(root), &payload_binder, &over_binder, &over)
            .expect("generated reference remains packageable");
        assert!(generated.references.is_empty());
        let crate::value::SuppliedValue::Value(Value::Reference(actual)) = generated.value else {
            panic!("the generated reference must remain available")
        };
        assert_eq!(actual, reference);

        let nested = filament_exact::OptionValue::present(
            ValueType::Reference(reference.object_type().clone()),
            Value::Reference(reference.clone()),
        )
        .expect("typed option");
        let packaged = package_binder_value(Some(nested), &over_binder, &over_binder, &over)
            .expect("nested reference remains packageable");
        assert!(packaged.references.is_empty());
        let crate::value::SuppliedValue::Value(Value::Option(actual)) = packaged.value else {
            panic!("the nested reference must remain available")
        };
        assert!(matches!(actual.payload(), Some(Value::Reference(held)) if *held == reference));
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

// Original protocol owner: all fields are borrowed before their row transfer.
impl<M: MemoryModel + 'static> ProtocolSystem<'_, M> {
    /// Admit the authentic state/optional transition's shallow logical ownership.
    ///
    /// This currently supports the actual selected Sc owner only. It does not
    /// encode memory, substitute a memory model, or inspect shared descendants.
    /// Physical engine, identity and retained-exploration policies are separate.
    #[implements("FR-895-AC-54", "FR-895-AC-59")]
    pub fn admit_prefix_ownership(
        &self,
        state: &ProtocolState<M>,
        transition: Option<&ProtocolTransition>,
        budget: &mut dyn crate::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        let scope = crate::simulation::model::OwnershipScope::new(budget, cancel);
        scope.visit()?;
        let Some(memory) = (self.memory() as &dyn std::any::Any).downcast_ref::<Sc>() else {
            return Err(crate::simulation::model::ModelKeyError::Unsupported(
                "native prefix memory ownership",
            ));
        };
        state.admit_prefix_ownership(&scope)?;
        memory.admit_prefix_ownership(&scope)?;
        if let Some(transition) = transition {
            transition.admit_prefix_ownership(&scope)?;
        }
        Ok(())
    }
}

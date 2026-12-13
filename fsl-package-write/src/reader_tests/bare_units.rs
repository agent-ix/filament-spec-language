// SPDX-License-Identifier: AGPL-3.0-or-later
use std::collections::BTreeSet;
use filament_contract_model::{
    CheckedNodeOwner, CheckedPackageV2, CheckedRational, NativeJoinBudget, SelectedSourceUnitRow,
};
use filament_exact::{Integer, NodeKey, Rational};
use filament_semantic_value::quantity::UnitTable;
use fsl_semantics::value::{
    admit_unit_graph, DimensionPreimage, NodeOwner, OwnerSelection, OwnerSubject, UnitPreimage,
};
use fsl_package_read::bare_units::{admit, owner, rational, read_unit_table, world_units};
use fsl_package_read::bare::BarePackage;
use fsl_package_read::bare_units::UnitDefinitionRefusal;
use fsl_package_read::internal::read::wire_graph;
use fsl_package_read::dependency_artifact::DependencyArtifact;
use fsl_package_read::equality_file::ReadEqualityRows;
use fsl_package_read::{BareSupply, ReadIdentityRows};

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn source_owner(identity: &str) -> NodeOwner {
        NodeOwner::Source(OwnerSubject::new("a", identity, "pkg"))
    }

    /// R's `Money` and `U`, owned by `owner`, with their keys.
    fn money(owner: &NodeOwner) -> (DimensionPreimage, NodeKey, UnitPreimage, NodeKey) {
        let dimension = DimensionPreimage::new(owner.clone(), vec!["Money".to_owned()], Vec::new())
            .expect("a dimension");
        let dimension_key = dimension.key().expect("a key");
        let unit = UnitPreimage::new(
            owner.clone(),
            vec!["U".to_owned()],
            dimension_key.clone(),
            None,
            &Rational::from_integer(Integer::from(1_i64)),
            &Rational::from_integer(Integer::from(0_i64)),
        )
        .expect("a unit");
        let unit_key = unit.key().expect("a key");
        (dimension, dimension_key, unit, unit_key)
    }

    /// FR-533-AC-19: the unit table admits the units of a selected owner and
    /// refuses a unit whose owner the package did not select.
    #[trace("TC-1333", "FR-533-AC-19")]
    #[test]
    fn a_unit_of_an_unselected_owner_is_no_unit_graph() {
        let owned = source_owner("u");
        let (dimension, dimension_key, unit, unit_key) = money(&owned);
        let parts = || {
            (
                vec![(dimension.clone(), dimension_key.clone())],
                vec![(unit.clone(), unit_key.clone())],
            )
        };
        let (dimensions, units) = parts();
        assert!(admit(dimensions, units, &OwnerSelection::new([owned.clone()])).is_ok());
        let (dimensions, units) = parts();
        assert_eq!(
            admit(
                dimensions,
                units,
                &OwnerSelection::new([source_owner("other")])
            )
            .unwrap_err(),
            UnitDefinitionRefusal::Graph
        );
    }

    /// FR-533-AC-19: only a source owns a unit or dimension the bare route
    /// reads; a node of a model owner has no owner in the selection, so a
    /// dimension (or unit) it owns is refused as no unit graph.
    #[trace("TC-1333", "FR-533-AC-19")]
    #[test]
    fn a_node_no_source_owns_has_no_selectable_owner() {
        let source = CheckedNodeOwner::Source {
            authority: "a".into(),
            identity: "u".into(),
        };
        assert_eq!(owner("pkg", Some(&source)), Some(self::source_owner("u")));
        for other in [
            CheckedNodeOwner::ModelRoot {
                identity: "m".into(),
            },
            CheckedNodeOwner::Model {
                identity: "m".into(),
                node: "n".into(),
            },
        ] {
            assert_eq!(owner("pkg", Some(&other)), None);
        }
        assert_eq!(owner("pkg", None), None);
    }

    /// FR-533-AC-19: a conversion spelled unreduced is refused, not normalised.
    #[trace("TC-1333", "FR-533-AC-19")]
    #[test]
    fn an_unreduced_conversion_spelling_is_refused() {
        let spelled = |numerator: &str, denominator: &str| CheckedRational {
            numerator: numerator.into(),
            denominator: denominator.into(),
        };
        assert!(rational(&spelled("1", "2")).is_some());
        assert!(rational(&spelled("2", "4")).is_none());
        assert!(rational(&spelled("0", "1")).is_some());
        assert!(rational(&spelled("0", "3")).is_none());
    }

    fn admitted_units(
        name: &str,
        declarations: &str,
    ) -> (fsl_package_base::Emission, std::sync::Arc<CheckedPackageV2>) {
        use filament_contract_model::CheckedPackageEvidence;
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        use fsl_semantics::check::PackageDeclarations;
        use fsl_semantics::library::LibraryName;
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{declarations}"
        );
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("fixture", name),
            "unit.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("the source parses");
        let declarations = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            name.to_owned(),
            fsl_forms::build_unit(&parsed).expect("the unit forms"),
            Vec::new(),
            Vec::new(),
        )
        .expect("the unit assembles");
        let checked = crate::CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                )
                .expect("the unit checks"),
        );
        let emission = crate::emit(
            &checked,
            &crate::EmitRequest::new(fsl_package_base::EmitLimits::fixture()),
        )
        .expect("the declarations emit");
        let wire: serde_json::Value =
            serde_json::from_slice(emission.package().bytes()).expect("the emitted wire");
        let mut evidence = CheckedPackageEvidence::new();
        for feature in wire["lock"]["required_features"]
            .as_array()
            .expect("the selected features")
        {
            evidence.support_feature(feature.as_str().expect("a feature identity"));
        }
        let crate::read::Read::Verified { admitted, .. } = crate::read::read_v2(
            emission.package().bytes(),
            LibraryName::new(emission.package().name()).expect("the package name"),
            fsl_package_base::V2ReadLimits::fixture(),
            &evidence,
        ) else {
            panic!("the actual emitted declarations must admit");
        };
        (emission, admitted)
    }

    #[trace("FR-944-AC-10", "FR-944-AC-13", "FR-533-AC-19")]
    #[test]
    fn admitted_time_unit_scales_keep_exact_factors_and_reject_other_dimensions() {
        let (emission, package) = admitted_units(
            "clock-units",
            "dimension Time; unit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\n\
             dimension Money; unit U : Money = rational(1, 1);",
        );
        let mut budget = fsl_package_base::V2ReadLimits::fixture().native_join_budget();
        let identities =
            crate::emit::identity_rows::identity_rows(&emission, &package, &mut budget).unwrap();
        let equality =
            crate::emit::equality_reader::equality_witness(&emission, &package, &mut budget)
                .unwrap();
        let bare = fsl_package_read::bare::BarePackage::new(&package)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut budget,
            )
            .expect("the actual admitted units join");
        assert_eq!(
            bare.time_unit_scale("s"),
            Some(Rational::from_integer(Integer::one()))
        );
        assert_eq!(
            bare.time_unit_scale("ms"),
            Some(Rational::new(Integer::one(), Integer::from(1000_i64)).unwrap())
        );
        assert!(bare.declares_unit("U"));
        assert_eq!(bare.time_unit_scale("U"), None);
        assert_eq!(bare.time_unit_scale("missing"), None);
    }

    /// FR-533-AC-23: an equivalence's package operand reads the exact admitted
    /// direct dependency, and the resulting world converts into its actual unit.
    /// Source-library quantity exports remain owned by their producer contract.
    #[trace("FR-533-AC-23", "TC-1333", "FSpec-FR-142-AC-26")]
    #[test]
    fn a_package_equivalence_resolves_its_admitted_direct_dependency() {
        use filament_contract_model::{
            encode_checked_package_v2, CheckedDeclaredNodeId, CheckedDependencySelection,
            CheckedDimensionOperand, CheckedNodeId, CheckedNodeKind, CheckedNodePathSegment,
            CheckedOccurrence, CheckedOccurrenceRole, CheckedPackageEvidence,
            CheckedPackageNodeRef, CheckedPackageSidecarsRef,
            CheckedPackageSourceCorrespondenceRef, CheckedTerm, NominalBody, ScalarTypeForm,
        };
        use filament_exact::{Meter, Outcome, Quantity, ScalarLimits, UnitId};
        use filament_semantic_value::quantity::{convert_quantity, QuantityTarget};
        use fsl_semantics::library::LibraryName;
        let (dependency_emission, dependency) = admitted_units(
            "time-library",
            "dimension Time; unit s : Time = rational(1, 1);",
        );
        let (root_emission, root) = admitted_units(
            "importing-unit",
            "dimension Beat; unit beat : Beat = rational(1, 1);",
        );
        let dimension = |package: &CheckedPackageV2| {
            package
                .resolved_graph()
                .nodes
                .iter()
                .position(|node| {
                    matches!(
                        package.node_kind(&node.node_id),
                        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Dimension))
                    )
                })
                .expect("the declared dimension")
        };
        let local_index = dimension(&root);
        let foreign_index = dimension(&dependency);
        let local = root.resolved_graph().nodes[local_index].node_id.clone();
        let foreign = dependency.resolved_graph().nodes[foreign_index]
            .node_id
            .clone();
        assert!(
            matches!(&dependency.resolved_graph().nodes[foreign_index].owner,
            Some(CheckedNodeOwner::Source { authority, identity }) if &**authority == "fixture" && &**identity == "time-library")
        );
        let local_key = wire_graph(&root)
            .expect("the root keys")
            .key(&local)
            .expect("the local dimension key");
        let foreign_key = wire_graph(&dependency)
            .expect("the dependency keys")
            .key(&foreign)
            .expect("the exact dependency dimension key");
        let quarter = Rational::new(Integer::from(1_i64), Integer::from(4_i64)).expect("a quarter");
        let foreign_operand = CheckedDimensionOperand::Package(CheckedPackageNodeRef {
            package: dependency.name().into(),
            node: CheckedDeclaredNodeId::try_new(foreign.clone())
                .expect("the actual declared dimension"),
        });
        let local_operand = CheckedDimensionOperand::Local(local.clone());
        let (operands, dimension_ids, ratio) = if local_key < foreign_key {
            (
                [local_operand, foreign_operand],
                [local.clone(), foreign],
                quarter,
            )
        } else {
            (
                [foreign_operand, local_operand],
                [foreign, local.clone()],
                Rational::from_integer(Integer::from(4_i64)),
            )
        };
        // As in IR's mixed dimension-operand fixture, the producer-selected
        // anchor path names the two genuine declared dimensions. The body
        // carries the typed Package reference authenticated during admission.
        let mut path = vec![
            CheckedNodePathSegment::Name("scalar_type".into()),
            CheckedNodePathSegment::Name("dimension_equivalence".into()),
        ];
        for dimension in &dimension_ids {
            path.push(CheckedNodePathSegment::Name(dimension.package.clone()));
            path.extend(dimension.path.iter().cloned());
            path.push(CheckedNodePathSegment::Name(
                dimension.ordinal.to_string().into(),
            ));
        }
        let id = CheckedNodeId {
            package: root.name().into(),
            path,
            ordinal: 0,
        };
        let mut graph = root.graph().to_owned_wire();
        let mut equivalence = graph.nodes[local_index].clone();
        equivalence.node_id = id.clone();
        equivalence.semantic_type = id.clone();
        equivalence.semantic_form = "dimension_equivalence".into();
        equivalence.dependencies = vec![local.clone()];
        equivalence.declaration = None;
        equivalence.occurrences = vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Anchor,
            ordinal: 0,
        }];
        equivalence.body = CheckedTerm::NominalBody(Box::new(
            NominalBody::try_dimension_equivalence(
                operands,
                CheckedRational {
                    numerator: ratio.numerator().to_string().into(),
                    denominator: ratio.denominator().to_string().into(),
                },
            )
            .expect("the admitted dimension pair"),
        ));
        graph.nodes.push(equivalence);
        graph.operand_rows.push(Vec::new());
        let mut source_map = root.source_map().to_vec();
        let mut occurrence = source_map
            .iter()
            .find(|entry| entry.node_id == local)
            .expect("the local source occurrence")
            .clone();
        occurrence.node_id = id;
        occurrence.role = CheckedOccurrenceRole::Anchor;
        occurrence.ordinal = 0;
        source_map.push(occurrence);
        let mut lock = root.lock().clone();
        lock.dependency_selections.push(CheckedDependencySelection {
            identity: dependency.name().into(),
        });
        let bytes = encode_checked_package_v2(
            root.name(),
            &lock,
            &graph,
            CheckedPackageSourceCorrespondenceRef {
                source_map: &source_map,
                refinement_step_rows: None,
            },
            CheckedPackageSidecarsRef {
                checked_term_data: root.checked_term_data(),
                temporal_bindings: root.temporal_bindings(),
                temporal_clause_names: root.temporal_clause_names(),
                claim_names: root.claim_names(),
                schedulability_claims: None,
                operation_effects: None,
                operation_bodies: None,
            },
            root.capability_report(),
            root.diagnostics(),
            fsl_package_base::internal::canonical_limits(fsl_package_base::EmitLimits::fixture()),
        )
        .expect("the real IR writer encodes the selected package");
        let mut evidence = CheckedPackageEvidence::new();
        for feature in &lock.required_features {
            evidence.support_feature(&**feature);
        }
        evidence
            .insert_dependency_package(dependency.name(), (*dependency).clone())
            .expect("the actual admitted dependency evidence");
        let read = crate::read::read_v2(
            &bytes,
            LibraryName::new(root.name()).expect("the importing identity"),
            fsl_package_base::V2ReadLimits::fixture(),
            &evidence,
        );
        let crate::read::Read::Verified { admitted, .. } = read else {
            panic!("the selected dependency package must admit: {read:?}");
        };
        assert_eq!(admitted.direct_dependencies().len(), 1);
        let last = admitted
            .resolved_graph()
            .nodes
            .last()
            .expect("the equivalence");
        let Some(CheckedTerm::NominalBody(body)) = admitted.term(&last.node_id) else {
            panic!("the admitted nominal body");
        };
        let (operands, _) = body
            .dimension_equivalence_details()
            .expect("the actual shared accessor");
        assert_eq!(
            operands
                .iter()
                .filter(|operand| matches!(operand, CheckedDimensionOperand::Package(_)))
                .count(),
            1
        );
        let mut budget = fsl_package_base::V2ReadLimits::fixture().native_join_budget();
        let root_equality =
            crate::emit::equality_reader::equality_witness(&root_emission, &admitted, &mut budget)
                .expect("the original root's unit witnesses");
        let identities = crate::emit::identity_rows::identity_rows(
            &dependency_emission,
            &dependency,
            &mut budget,
        )
        .expect("dependency identities");
        let equality = crate::emit::equality_reader::equality_witness(
            &dependency_emission,
            &dependency,
            &mut budget,
        )
        .expect("dependency unit witnesses");
        let artifacts = [fsl_package_read::dependency_artifact::DependencyArtifact {
            identity: dependency.name().to_owned(),
            bytes: dependency_emission.package().bytes().into(),
            identity_bytes: identities
                .to_bytes(&dependency)
                .expect("identity bytes")
                .into(),
            equality_bytes: equality
                .to_bytes(&dependency)
                .expect("equality bytes")
                .into(),
            package: dependency,
            identities,
            equality,
        }];
        let mut bare = fsl_package_read::bare::BarePackage::new(&admitted)
            .with_dependency_artifacts(&artifacts, &mut budget)
            .expect("the actual dependency artifacts join");
        bare.replace_units_for_test(read_unit_table(&admitted, root_equality.source_units(), &mut budget)
            .expect("the admitted local unit definitions"));
        let table = world_units(&bare).expect("the Package operand reconstructs the runtime graph");
        let declared_unit = |package: &CheckedPackageV2| {
            let node = package
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| {
                    matches!(
                        package.node_kind(&node.node_id),
                        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Unit))
                    )
                })
                .expect("the actual declared unit");
            UnitId::declared(
                wire_graph(package)
                    .expect("the keys")
                    .key(&node.node_id)
                    .expect("the unit key"),
            )
        };
        let source = Quantity::new(
            Rational::from_integer(Integer::one()),
            declared_unit(&admitted),
        );
        let target = declared_unit(&artifacts[0].package);
        let mut meter = Meter::new(ScalarLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
            work_units: u64::MAX,
            result_units: u64::MAX,
            projection_bytes: u64::MAX,
        });
        let Outcome::Completed(converted) = convert_quantity(
            table.resolve(&source).expect("the local source unit"),
            table
                .get(target.clone())
                .expect("the actual dependency unit"),
            &QuantityTarget::Exact,
            &mut meter,
        )
        .expect("the class conversion is eligible") else {
            panic!("the exact conversion completes");
        };
        let (quantity, _) = converted
            .identified_quantity()
            .expect("the exact target quantity");
        assert_eq!(
            quantity.magnitude(),
            &Rational::new(Integer::from(1_i64), Integer::from(4_i64)).expect("a quarter")
        );
        assert_eq!(quantity.unit(), &target);
    }
}

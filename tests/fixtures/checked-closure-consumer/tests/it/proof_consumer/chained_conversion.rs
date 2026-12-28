// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_contract_model::CheckedNodeId;
use filament_exact::{IeeeFlag, IeeeValue};
use fsl_proof_ir::law::ScalarObservation;
use fsl_proof_ir::shape::DomainSite;

struct ConversionDomains<'a> {
    package: &'a CheckedPackageV2,
    intermediate: &'a CheckedNodeId,
    loan: &'a ValueType,
    identities: &'a SelectedExactIdentities,
}

impl<'a> Declarations<'a> for ConversionDomains<'a> {
    fn exact_identities(&self) -> &SelectedExactIdentities {
        self.identities
    }

    fn inferred_type(
        &self,
        package: &'a CheckedPackageV2,
        subject: &CheckedNodeId,
    ) -> Option<&'a ValueType> {
        let requested = package.structural_key(subject)?;
        let intermediate = self.package.structural_key(self.intermediate)?;
        (std::ptr::eq(self.package, package) && std::ptr::eq(requested, intermediate))
            .then_some(self.loan)
    }

    fn nominal(&self, _: &NodeKey) -> Option<Nominal<'a>> {
        None
    }

    fn reference(
        &self,
        _: DomainSite<'_, 'a>,
    ) -> Result<Option<ReferenceDomain<'a>>, ProofRefusal<'a>> {
        Ok(None)
    }

    fn population(
        &self,
        _: DomainSite<'_, 'a>,
    ) -> Result<Option<(&'a ValueType, &'a PopulationId)>, ProofRefusal<'a>> {
        Ok(None)
    }
}

struct ConversionMember<'a> {
    original: Occurrence<'a>,
    declarations: ConversionDomains<'a>,
    bounds: Bounds,
    reads: [ReadSite<'a>; 2],
    invocation: Invocation<'a, (), ()>,
}

impl<'a> MemberSource<'a, (), ()> for ConversionMember<'a> {
    type Declarations = ConversionDomains<'a>;

    fn original(&self) -> Occurrence<'a> {
        self.original
    }

    fn selection(&self) -> Option<MemberOrigin<'a>> {
        Some(MemberOrigin::Function(self.original))
    }

    fn declarations(&self) -> &Self::Declarations {
        &self.declarations
    }

    fn kind(&self) -> RuleKind {
        RuleKind::Function
    }

    fn bounds(&self) -> &Bounds {
        &self.bounds
    }

    fn reads(&self) -> &[ReadSite<'a>] {
        &self.reads
    }

    fn invocation(&self) -> &Invocation<'a, (), ()> {
        &self.invocation
    }
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn chained_conversion_borrows_its_original_checked_intermediate_type() {
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function chain using v(input: Float64): Float64 pure {
    convert<Float64>(convert<Float32>(input))
}
"#;
    let (bounds, storage) = execution();
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    let function = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            matches!(
                package.node_kind(&node.node_id),
                Some(CheckedNodeKind::Function(_))
            )
        })
        .unwrap();
    let declaration = function
        .occurrences
        .iter()
        .find(|site| site.role == CheckedOccurrenceRole::Declaration)
        .unwrap();
    let original = Occurrence::from_checked(&package, &function.node_id, declaration).unwrap();
    let invocation = Invocation::<(), ()>::InputsOnly;
    let census = original_reads(
        MemberOrigin::Function(original),
        RuleKind::Function,
        original,
        &invocation,
        &bounds,
        &storage,
    )
    .unwrap();
    let binding = census.bindings().next().unwrap();
    let condition = census.condition();
    let CheckedTerm::Application { arguments, .. } =
        package.term(condition.type_subject()).unwrap()
    else {
        panic!("original outer conversion");
    };
    let [inner] = arguments.as_slice() else {
        panic!("one intermediate conversion");
    };
    let inner = match inner {
        CheckedTerm::Reference { target } => package.term(target).unwrap(),
        inline => inline,
    };
    let CheckedTerm::Application {
        result_type: intermediate,
        ..
    } = inner
    else {
        panic!("original intermediate type");
    };
    let identities = SelectedExactIdentities::default();
    let project = |subject| {
        package
            .project_exact_type_bounded(subject, &identities, &bounds, &storage)
            .unwrap()
    };
    let input = project(binding.target());
    let result = project(condition.type_subject());
    let intermediate_domain = project(intermediate);
    assert_ne!(intermediate_domain.value_type(), result.value_type());
    let member = |loan| ConversionMember {
        original,
        declarations: ConversionDomains {
            package: &package,
            intermediate,
            loan,
            identities: &identities,
        },
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: [
            binding.project(input.value_type()).unwrap(),
            ReadSite::project(
                original,
                condition.phase(),
                0,
                condition.path(),
                result.value_type(),
            ),
        ],
        invocation: Invocation::InputsOnly,
    };
    let wrong = member(result.value_type());
    assert!(matches!(prepare_member(&wrong, &bounds, &storage),
        Err(ProofRefusal::Admission(diagnostic)) if diagnostic.code() == DiagnosticCode::InvalidProgram
    ));

    let checked = member(intermediate_domain.value_type());
    let prepared = prepare_member(&checked, &bounds, &storage).unwrap();
    let program = prepared.program();
    let goal = program.goals().next().unwrap();
    let mut observations = Vec::new();
    let evaluated = goal
        .evaluate_observing(
            |_, _| Eval::Val(Value::Float(IeeeValue::binary64(0x3ff0_0000_0000_0001)), ()),
            |site, value| {
                observations.push((site, value));
                Ok(())
            },
        )
        .unwrap();
    assert!(matches!(evaluated,
        Eval::Val(GoalValue::Defined(Value::Float(value)), ()) if value.bits() == 0x3ff0_0000_0000_0000
    ));
    let [(site, ScalarObservation::IeeeFlags(flags))] = observations.as_slice() else {
        panic!("only the reached narrowing is inexact");
    };
    assert_ne!(*site, goal.site());
    assert!(std::ptr::eq(
        program.site(*site).unwrap().read().domain(),
        intermediate_domain.value_type()
    ));
    assert_eq!(flags.iter().collect::<Vec<_>>(), [IeeeFlag::Inexact]);
}

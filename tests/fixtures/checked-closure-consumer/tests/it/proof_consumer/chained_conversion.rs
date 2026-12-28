// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_contract_model::CheckedNodeId;
use filament_exact::{
    convert_ieee_width, IeeeFlag, IeeeFlags, IeeeValue, IeeeWidth, Outcome, Refusal, RoundingMode,
    SemanticStop, Stop,
};
use fsl_proof_ir::law::ScalarObservation;
use fsl_proof_ir::shape::DomainSite;
use fsl_proof_ir::term::Cause;

pub(super) struct ConversionDomains<'a> {
    pub(super) package: &'a CheckedPackageV2,
    pub(super) intermediate: &'a CheckedNodeId,
    pub(super) loan: &'a ValueType,
    pub(super) identities: &'a SelectedExactIdentities,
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

    fn nominal(&'a self, _: &NodeKey) -> Option<Nominal<'a>> {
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

pub(super) struct ConversionMember<'a> {
    pub(super) original: Occurrence<'a>,
    pub(super) declarations: ConversionDomains<'a>,
    pub(super) bounds: Bounds,
    pub(super) reads: [ReadSite<'a>; 2],
    pub(super) invocation: Invocation<'a, (), ()>,
}

impl<'a> MemberSource<'a, (), ()> for ConversionMember<'a> {
    type Declarations = ConversionDomains<'a>;

    fn original(&self) -> Occurrence<'a> {
        self.original
    }

    fn selection(&self) -> Option<MemberOrigin<'a>> {
        Some(MemberOrigin::Function(self.original))
    }

    fn declarations(&'a self) -> &'a Self::Declarations {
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
    for (annotation, mode) in [
        ("[nearest-even]", RoundingMode::NearestEven),
        ("", RoundingMode::Exact),
    ] {
        check_chained_conversion(annotation, mode);
    }
}

fn check_chained_conversion(annotation: &str, mode: RoundingMode) {
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function chain using v(input: Float64): Float64 pure {
    convert<Float64>(convert<Float32MODE>(input))
}
"#
    .replace("MODE", annotation);
    let (bounds, storage) = execution();
    let compiled = compile_fixture(&source, None, &bounds, &storage);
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
    let ValueType::Float(intermediate_float) = intermediate_domain.value_type() else {
        panic!("the original intermediate has a Float type");
    };
    let ValueType::Float(result_float) = result.value_type() else {
        panic!("the original result has a Float type");
    };
    assert_eq!(intermediate_float.width(), IeeeWidth::Binary32);
    assert_eq!(intermediate_float.rounding(), mode);
    assert_eq!(result_float.width(), IeeeWidth::Binary64);
    assert_eq!(result_float.rounding(), RoundingMode::Exact);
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
    let inner_site = |site| {
        assert_ne!(site, goal.site());
        assert!(std::ptr::eq(
            program.site(site).unwrap().read().domain(),
            intermediate_domain.value_type()
        ));
    };
    for (bits, inexact) in [
        (0x3ff0_0000_0000_0000, false),
        (0x3ff0_0000_0000_0001, true),
    ] {
        let input = IeeeValue::binary64(bits);
        let mut observations = Vec::new();
        let evaluated = goal
            .evaluate_observing(
                |_, _| Eval::Val(Value::Float(input), ()),
                |site, value| {
                    observations.push((site, value));
                    Ok(())
                },
            )
            .unwrap();
        let native = convert_ieee_width(input, intermediate_float.width(), mode, &bounds, &storage);
        if inexact && mode == RoundingMode::Exact {
            let Outcome::Stopped(Stop::Semantic(
                native @ SemanticStop::Refused(Refusal::IeeeNotExact {
                    would_be,
                    target: IeeeWidth::Binary32,
                }),
            )) = native
            else {
                panic!("exact narrowing must refuse at the intermediate conversion");
            };
            assert_eq!(would_be.iter().collect::<Vec<_>>(), [IeeeFlag::Inexact]);
            let Eval::Refused(site, Cause::Semantic(_, actual)) = evaluated else {
                panic!("the strict Program must refuse: {evaluated:?}");
            };
            inner_site(site);
            assert_eq!(actual, native);
            assert!(observations.is_empty());
            continue;
        }

        let Outcome::Completed(narrowed) = native else {
            panic!("the authored narrowing must complete: {native:?}");
        };
        let widened = convert_ieee_width(
            narrowed.value(),
            result_float.width(),
            result_float.rounding(),
            &bounds,
            &storage,
        );
        let Outcome::Completed(widened) = widened else {
            panic!("the exact widening must complete: {widened:?}");
        };
        assert_eq!(widened.value(), IeeeValue::binary64(0x3ff0_0000_0000_0000));
        assert_eq!(widened.flags(), IeeeFlags::EMPTY);
        assert!(
            matches!(evaluated,
                Eval::Val(GoalValue::Defined(Value::Float(value)), ()) if value == widened.value()
            ),
            "the Program must match both native conversions: {evaluated:?}"
        );
        if inexact {
            let [(site, ScalarObservation::IeeeFlags(flags))] = observations.as_slice() else {
                panic!("only the reached narrowing is inexact");
            };
            inner_site(*site);
            assert_eq!(*flags, narrowed.flags());
            assert_eq!(flags.iter().collect::<Vec<_>>(), [IeeeFlag::Inexact]);
        } else {
            assert_eq!(narrowed.flags(), IeeeFlags::EMPTY);
            assert!(observations.is_empty());
        }
    }
}

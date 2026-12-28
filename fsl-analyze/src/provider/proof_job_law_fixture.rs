// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reader-owned LawId fixture for `provider::proof_job` unit tests.

use filament_contract_model::{
    read_checked_package, CheckedPackageDispatchResult, CheckedPackageEvidence,
    CheckedPackageReadLimits, CheckedPackageV2,
};
use filament_exact::ValueType;
use fsl_proof_ir::{
    rule::RuleKind,
    shape::{Declarations, Nominal, ReferenceDomain},
    term::{
        Bounds, Invocation, LawId, MemberSource, Occurrence, Profile, ProgramBuilder, ProofRefusal,
        ReadSite,
    },
};

struct Types(filament_contract_model::SelectedExactIdentities);

impl<'a> Declarations<'a> for Types {
    fn exact_identities(&self) -> &filament_contract_model::SelectedExactIdentities {
        &self.0
    }

    fn nominal(&self, _key: &filament_exact::NodeKey) -> Option<Nominal<'a>> {
        None
    }

    fn reference(
        &self,
        _site: fsl_proof_ir::shape::DomainSite<'_, 'a>,
    ) -> Result<Option<ReferenceDomain<'a>>, ProofRefusal<'a>> {
        Ok(None)
    }

    fn population(
        &self,
        _site: fsl_proof_ir::shape::DomainSite<'_, 'a>,
    ) -> Result<Option<(&'a ValueType, &'a filament_exact::PopulationId)>, ProofRefusal<'a>> {
        Ok(None)
    }
}

struct Source<'a> {
    original: Occurrence<'a>,
    types: Types,
    bounds: Bounds,
    invocation: Invocation<'a, (), ()>,
}

impl<'a> MemberSource<'a, (), ()> for Source<'a> {
    type Declarations = Types;

    fn original(&self) -> Occurrence<'a> {
        self.original
    }

    fn declarations(&self) -> &Self::Declarations {
        &self.types
    }

    fn kind(&self) -> RuleKind {
        RuleKind::Value
    }

    fn bounds(&self) -> &Bounds {
        &self.bounds
    }

    fn reads(&self) -> &[ReadSite<'a>] {
        &[]
    }

    fn invocation(&self) -> &Invocation<'a, (), ()> {
        &self.invocation
    }
}

pub(super) fn checked_package() -> Box<CheckedPackageV2> {
    let bytes =
        include_bytes!("../../../fsl-package-write/tests/fixtures/scc-order/recursive-f.json");
    let mut evidence = CheckedPackageEvidence::new();
    evidence.support_feature("filament.value.complete/v1");
    match read_checked_package(bytes, CheckedPackageReadLimits::bounded(), &evidence) {
        CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("the emitted recursive example admits: {other:?}"),
    }
}

/// Return ordinal-zero law IDs from two independent builders over the same
/// reader-owned occurrence. Neither ID is manufactured by the test.
pub(super) fn distinct_same_ordinal_laws() -> (LawId, LawId) {
    use fsl_proof_ir::law::{Law, Operator};

    let package = checked_package();
    let row = &package.requirement_items()[1];
    let original = Occurrence::from_checked(&package, &row.claim, &row.occurrence)
        .expect("reader-owned requirement occurrence");
    let source = Source {
        original,
        types: Types(filament_contract_model::SelectedExactIdentities::default()),
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).expect("empty test scope"),
        invocation: Invocation::InputsOnly,
    };
    let mut first = ProgramBuilder::new(&source).expect("first builder");
    let first_law = first
        .law(Law::Builtin(Operator::Read, Profile([1; 32])))
        .expect("first reader-owned law");
    let mut second = ProgramBuilder::new(&source).expect("second builder");
    let second_law = second
        .law(Law::Builtin(Operator::Read, Profile([1; 32])))
        .expect("second reader-owned law");
    assert_eq!(first_law.ordinal(), second_law.ordinal());
    assert_ne!(first_law, second_law);
    (first_law, second_law)
}

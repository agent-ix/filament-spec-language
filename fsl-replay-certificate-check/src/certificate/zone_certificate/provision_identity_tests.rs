// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source identity binding for byte-only refinement evidence.

use super::bind_source_identities;
use crate::model_check::identity::PackageProvisionBindingRefusal;
use fsl_foundation::source::provenance::RawSourceRef;

fn source(identity: &str) -> RawSourceRef {
    RawSourceRef::new("test/zone", identity).expect("fixture source identity is valid")
}

/// The artifact identity must occur in both the admitted lock and source map.
/// No acceptance criterion covers this diagnostic-locus-only membership rule.
#[test]
fn refinement_artifact_identity_must_match_admitted_package_and_source_map() {
    let admitted = source("abstract.fsl");
    let other_unit = source("abstract-helper.fsl");
    let package_sources = [Ok(admitted.clone()), Ok(other_unit.clone())];
    let source_map = [Ok(admitted.clone()), Ok(other_unit.clone())];
    assert!(
        bind_source_identities(&admitted, package_sources.clone(), source_map.clone(),).is_ok()
    );
    assert!(
        bind_source_identities(&other_unit, package_sources.clone(), source_map.clone()).is_ok()
    );
    assert_eq!(
        bind_source_identities(
            &source("forged.fsl"),
            package_sources.clone(),
            source_map.clone(),
        ),
        Err(PackageProvisionBindingRefusal::ArtifactIdentity),
    );
    assert_eq!(
        bind_source_identities(
            &admitted,
            package_sources.clone(),
            [Ok(source("unrelated.fsl"))],
        ),
        Err(PackageProvisionBindingRefusal::ArtifactIdentity),
    );
    assert_eq!(
        bind_source_identities(&admitted, [Ok(other_unit)], [Ok(admitted.clone())],),
        Err(PackageProvisionBindingRefusal::ArtifactIdentity),
    );
    assert_eq!(
        bind_source_identities(&source("missing.fsl"), [], []),
        Err(PackageProvisionBindingRefusal::ArtifactIdentity),
    );
}

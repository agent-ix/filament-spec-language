// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source identity binding for byte-only refinement evidence.

use super::bind_source_identities;
use crate::model_check::identity::PackageProvisionBindingRefusal;
use fsl_foundation::source::provenance::RawSourceRef;
use ix_trace_rs::trace;

fn source(identity: &str) -> RawSourceRef {
    RawSourceRef::new("test/zone", identity).expect("fixture source identity is valid")
}

/// The abstract artifact identity is accepted only when it agrees with the
/// source identity reconstructed from the admitted source map.
#[trace("FR-1051-AC-4")]
#[test]
fn refinement_artifact_identity_must_match_admitted_source_map() {
    let admitted = source("abstract.fsl");
    assert!(
        bind_source_identities(&admitted, [Ok(admitted.clone()), Ok(admitted.clone())],).is_ok()
    );
    assert_eq!(
        bind_source_identities(
            &source("forged.fsl"),
            [Ok(admitted.clone()), Ok(admitted.clone())],
        ),
        Err(PackageProvisionBindingRefusal::ArtifactIdentity),
    );
    assert_eq!(
        bind_source_identities(
            &admitted,
            [Ok(admitted.clone()), Ok(source("unrelated.fsl"))],
        ),
        Err(PackageProvisionBindingRefusal::ArtifactIdentity),
    );
    assert_eq!(
        bind_source_identities(&source("missing.fsl"), []),
        Err(PackageProvisionBindingRefusal::ArtifactIdentity),
    );
}

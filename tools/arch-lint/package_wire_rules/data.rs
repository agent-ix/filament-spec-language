// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed checked-package reader role decoder sites allowed by ADR-044.

pub(super) const CHECKED_OCCURRENCE_ROLE_READER_CALLS: &[(&str, &str, usize)] = &[
    (
        "fsl-package-read/src/source_read/clause_root.rs",
        "resolve_clause_root_base",
        1,
    ),
    (
        "fsl-package-read/src/read/hyper_root.rs",
        "resolve_hyper_root",
        1,
    ),
    (
        "fsl-package-read/src/read/schedulability_root.rs",
        "resolve_schedulability_root",
        1,
    ),
    (
        "fsl-package-read/src/read/state_graph_root.rs",
        "resolve_state_graph_root",
        1,
    ),
    ("fsl-package-read/src/protocol_selection.rs", "root_node", 1),
    (
        "fsl-replay-certificate-check/src/contract_check.rs",
        "select_contract",
        1,
    ),
    (
        "fsl-replay-certificate-check/src/contract_check/entry.rs",
        "with_package",
        1,
    ),
    (
        "fsl-replay-base/src/shared_wire/locus.rs",
        "read_occurrence_role",
        1,
    ),
    ("fsl-replay-base/src/outcome/locus.rs", "claim_key", 1),
    (
        "fsl-replay-base/src/shared_wire/diagnostic.rs",
        "encode_occurrence",
        1,
    ),
];

// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    read_checked_package, CheckedPackageDispatchResult, CheckedPackageEvidence,
    CheckedPackageReadLimits, CheckedPackageV2,
};

pub fn bounds() -> filament_exact::Bounds {
    use filament_exact::{Bounds, Cancel, ValueLimits};
    Bounds::new(
        ValueLimits {
            integer_bits: 1000,
            decimal_digits: 1000,
            scale_expansion: 1000,
            text_input_bytes: 1000,
            text_scalars: 1000,
            normalized_scalars: 1000,
            unit_edges: 1000,
            value_occurrences: 1000,
        },
        Cancel::new(),
    )
}

pub fn checked_package() -> Box<CheckedPackageV2> {
    let bytes =
        include_bytes!("../../../fsl-package-write/tests/fixtures/scc-order/recursive-f.json");
    let mut evidence = CheckedPackageEvidence::new();
    evidence.support_feature("filament.value.complete/v1");
    match read_checked_package(bytes, CheckedPackageReadLimits::bounded(), &evidence) {
        CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("the emitted recursive example is admitted: {other:?}"),
    }
}

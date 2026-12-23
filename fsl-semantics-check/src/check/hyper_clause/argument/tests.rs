// SPDX-License-Identifier: AGPL-3.0-or-later
use super::{package_argument_read, DeclarationKey, StateModel, StepRead, ValueType};
use crate::check::StateModelAssembly;
use crate::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;

#[derive(Debug, PartialEq)]
enum Denial {
    Work,
    Storage,
    Stopped,
}

impl From<filament_exact::Stop> for Denial {
    fn from(_: filament_exact::Stop) -> Self {
        Self::Stopped
    }
}

#[test]
#[trace("FR-940-AC-84")]
fn argument_joins_preserve_cumulative_work_and_storage_denials() {
    let bytes = include_bytes!("../../../../../examples/switch-transition/switch.semantic-ir.json");
    let packages = crate::test_package_input([bytes.as_slice()]).unwrap();
    let (selection, document) = crate::model::intake::admit(
        "test/orders",
        &packages,
        fsl_foundation::IntakeLimits::default(),
    )
    .unwrap();
    let package = crate::model::intake::read_domain_package(
        selection,
        &document,
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .expect("within the fixture limits")
    .unwrap();
    let limits = ModelNormalizationLimits::default();
    let crate::model::normalize::NormalizeOutcome::Completed(view) =
        crate::model::normalize::normalize(
            &package,
            limits,
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
    else {
        panic!("switch fixture normalizes")
    };
    let types = crate::check::model_type_environment(
        "M",
        &view,
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .unwrap();
    let model = StateModel::from_views(
        [view],
        types
            .checked_copy(
                crate::check::test_exact::bounds(),
                crate::check::test_exact::storage(),
            )
            .expect("within the fixture limits"),
        ModelNormalizationLimits::default(),
    );
    let operations = model
        .operation_table(
            &Default::default(),
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .unwrap();
    let key = DeclarationKey {
        package: "test/orders".into(),
        node: "ix://test/orders/Switch".into(),
    };
    let owner = model.type_identity(&key).unwrap();
    let join = |trace: &str, charge: &mut super::Charge<'_, Denial>| {
        package_argument_read(
            (&model, &types, &operations),
            (&key, &owner),
            trace.to_owned(),
            "set",
            "flag",
            &ValueType::Boolean,
            charge,
            (
                crate::check::test_exact::bounds(),
                crate::check::test_exact::storage(),
            ),
        )
    };
    let (mut work, mut storage) = (0, 0);
    let first = join("a", &mut |steps, bytes| {
        work += steps;
        storage += bytes;
        Ok(())
    })
    .unwrap();
    assert!(matches!(first, Some(StepRead::Argument(_))));
    assert!(work > 0 && storage > 0);
    for (mut available, mut capacity, expected) in [
        (2 * work - 1, 2 * storage, Denial::Work),
        (2 * work, 2 * storage - 1, Denial::Storage),
    ] {
        let mut meter = |steps, bytes| {
            available = available.checked_sub(steps).ok_or(Denial::Work)?;
            capacity = capacity.checked_sub(bytes).ok_or(Denial::Storage)?;
            Ok(())
        };
        assert_eq!(join("a", &mut meter).unwrap(), first);
        assert_eq!(join("b", &mut meter).unwrap_err(), expected);
    }
}

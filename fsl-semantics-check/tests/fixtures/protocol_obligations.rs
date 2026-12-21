// SPDX-License-Identifier: AGPL-3.0-or-later
// The model fixture of the protocol obligation tests (FR-381, TC-1057,
// TC-1058), owned by those tests.
use semantics::model::accounting::ModelNormalizationLimits;
use filament_checked::model::domain_package::OperationEffect;
use semantics::model::domain_package::{DomainPackage, DomainPackageRecord, EventTypeRecord, FieldMemberRecord, EnumRecord, Multiplicity, NativeValueType, ObjectTypeRecord, OperationMemberRecord, RecordValueTypeRecord, ScalarTypeRecord, ScalarValueDomain, ValueTypeRef, VariantRecord};
use filament_checked::model::domain_package::DomainPackageRef;
use semantics::model::intake::SelectedModel;
use filament_checked::key::DeclarationKey;
use semantics::model::normalize::{normalize, NormalizeOutcome};

/// The native header of the obligation tests' units: model alias `M`,
/// profile alias `v` and temporal profile alias `t`, which a `compensate`
/// template and an `await` need (FSpec FR-464).
pub(super) const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile t = \"filament.temporal.infinite-trace/v1\";\n\
    profile e = \"filament.temporal.timed/v1\";\n\
    profile p = \"filament.protocol.finite-global/v1\";\n\
    model M = \"example/protocol-obligations\";\n";

fn key(name: &str) -> DeclarationKey {
    DeclarationKey {
        package: "example/protocol-obligations".to_owned(),
        node: format!("ix://example/protocol-obligations/{name}"),
    }
}

fn scalar(name: &str, lower: i128, upper: i128) -> DomainPackageRecord {
    DomainPackageRecord::ScalarType(ScalarTypeRecord {
        key: key(name),
        domain: ScalarValueDomain::Integer { lower, upper },
    })
}

fn field(owner: &str, name: &str, value_type: ValueTypeRef) -> DomainPackageRecord {
    DomainPackageRecord::FieldMember(FieldMemberRecord {
        key: key(&format!("{owner}/{name}")),
        owner: key(owner),
        value_type,
        multiplicity: Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        },
        presence: filament_exact::Presence::Required,
        subsets: Vec::new(),
        redefines: None, position: 0, })
}

fn record(name: &str) -> DomainPackageRecord {
    DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
        key: key(name),
        identity_fields: Vec::new(),
        supertypes: Vec::new(),
    })
}

/// An operation result of `value_type`, exactly one.
fn one_of(value_type: ValueTypeRef) -> semantics::model::domain_package::OperationResult {
    semantics::model::domain_package::OperationResult {
        value_type,
        multiplicity: Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        },
    }
}

fn package(name: &str) -> ValueTypeRef {
    ValueTypeRef::Package(key(name))
}

fn native(native: NativeValueType) -> ValueTypeRef {
    ValueTypeRef::Native(native)
}

/// The TC-1057 fixture R: the scalar types `Total` (`0..1000`), `Tally`
/// (`0..3`) and `Digit` (`0..9`); the variant type `Mode`; the object type `Node{total, tally, n}`
/// with the operation `step`; the record value types `Receipt{total, tally,
/// n}`, `Attempt{tally}`, `Flag{ready}`, `Tick{ready, count}` and
/// `Hop{ready, node}`; and the event type `Pulse{ready, occurred}`; all
/// normalized to a [`SelectedModel`] aliased `M`.
// Unused by the includers that build their own populated model.
#[allow(dead_code)]
pub(super) fn obligation_model() -> SelectedModel {
    obligation_model_with(Vec::new())
}

/// Fixture R's records followed by `extra`, normalized to a
/// [`SelectedModel`] aliased `M`.
pub(super) fn obligation_model_with(extra: Vec<DomainPackageRecord>) -> SelectedModel {
    let mut records = vec![
        scalar("Total", 0, 1000),
        scalar("Tally", 0, 3),
        scalar("Digit", 0, 9),
        DomainPackageRecord::Enum(EnumRecord {
            key: key("Mode"),
            name: "Mode".to_owned(),
            members: vec!["Off".to_owned(), "On".to_owned()],
        }),
        DomainPackageRecord::Variant(VariantRecord {
            key: key("Mode/Off"),
            owner: key("Mode"),
            case: "Off".to_owned(),
            payload_type: None,
            position: 0,
        }),
        DomainPackageRecord::Variant(VariantRecord {
            key: key("Mode/On"),
            owner: key("Mode"),
            case: "On".to_owned(),
            payload_type: None,
            position: 1,
        }),
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("Node"),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        }),
        field("Node", "total", package("Total")),
        field("Node", "tally", package("Tally")),
        field("Node", "n", package("Digit")),
        DomainPackageRecord::OperationMember(OperationMemberRecord {
            key: key("Node/step"),
            owner: key("Node"),
            parameters: Vec::new(),
            // An attempt binder reads the result (FR-218 "Attempts"): `step`
            // returns a `Flag`.
            result: Some(one_of(package("Flag"))),
            effect: OperationEffect::default(),
            requires: Vec::new(),
            ensures: Vec::new(),
            has_body: false,
            redefines: None,
        }),
        // A second operation with a frame of its own, for a template that
        // names another operation than the protocol's attempt (FR-381-AC-5).
        DomainPackageRecord::OperationMember(OperationMemberRecord {
            key: key("Node/undo"),
            owner: key("Node"),
            parameters: Vec::new(),
            // An attempt binder of type `Receipt` reads it (FR-218
            // "Attempts").
            result: Some(one_of(package("Receipt"))),
            effect: OperationEffect {
                receiver_modifies: vec![key("Node/total")],
                ..OperationEffect::default()
            },
            requires: Vec::new(),
            ensures: Vec::new(),
            has_body: false,
            redefines: None,
        }),
        record("Receipt"),
        field("Receipt", "total", package("Total")),
        field("Receipt", "tally", package("Tally")),
        field("Receipt", "n", package("Digit")),
        record("Attempt"),
        field("Attempt", "tally", package("Tally")),
        record("Flag"),
        field("Flag", "ready", native(NativeValueType::Boolean)),
        record("Tick"),
        field("Tick", "ready", native(NativeValueType::Boolean)),
        field("Tick", "count", package("Digit")),
        record("Hop"),
        field("Hop", "ready", native(NativeValueType::Boolean)),
        field("Hop", "node", package("Node")),
        DomainPackageRecord::EventType(EventTypeRecord {
            key: key("Pulse"),
            identity_fields: Vec::new(),
            occurrence_field: Some(key("Pulse/occurred")),
            supertypes: Vec::new(),
        }),
        field("Pulse", "ready", native(NativeValueType::Boolean)),
        field("Pulse", "occurred", native(NativeValueType::Timestamp)),
    ];
    records.extend(extra);
    let package = DomainPackage::new(
        DomainPackageRef {
            identity: "example/protocol-obligations".to_owned(),
        },
        records,
    );
    let NormalizeOutcome::Completed(view) =
        normalize(
            &package,
            ModelNormalizationLimits::UNLIMITED,
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
    else {
        panic!("the obligation fixture normalizes");
    };
    SelectedModel {
        alias: "M".to_owned(),
        span: fsl_foundation::Span { start: 0, end: 0 },
        view,
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    }
}

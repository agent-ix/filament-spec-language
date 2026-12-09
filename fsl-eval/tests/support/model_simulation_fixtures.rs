// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `test/counters` fixture domain package and the raw state-key read.
//! Binaries without the model simulation tests load this file as
//! `crate::model_simulation`; the binary that holds them
//! (`it/model_simulation.rs`) re-exports it.

use filament_exact::Cancel;
use fsl_eval::simulation::model::ModelSystem;
use fsl_semantics::model::intake::meaning;
use serde_json::{json, Value as Json};

pub(crate) const PACKAGE: &str = "test/counters";

pub(crate) fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

pub(crate) fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

pub(crate) fn wire_type(identity: &str, kind: &str, extra: Json) -> Json {
    let mut node = json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": PACKAGE, "name": kind}, "roles": [],
        "origin": origin(identity), "constraints": [], "extensions": [],
        "unknownPolicy": "reject",
    });
    for (name, value) in extra.as_object().expect("extra members") {
        node[name] = value.clone();
    }
    node
}

pub(crate) fn wire_field(name: &str, type_ref: &str, presence: &str) -> Json {
    let identity = ident(&format!("Counter/{name}"));
    json!({
        "identity": identity, "name": name, "typeRef": type_ref, "presence": presence,
        "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": origin(&identity),
    })
}

pub(crate) fn bound_type(name: &str, upper: u64) -> Json {
    let identity = ident(name);
    let constraint = |keyword: &str, value: String| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    wire_type(
        &identity,
        "value_type",
        json!({"scalar": "integer",
            "constraints": [constraint("min", "0".into()), constraint("max", upper.to_string())]}),
    )
}

/// One operation of `Counter`: parameters as `(name, type)` with a native
/// or package type reference, an optional result and its frame.
pub(crate) fn operation(
    name: &str,
    params: &[(&str, &str)],
    result: Option<&str>,
    frame: Json,
) -> Json {
    let identity = ident(&format!("Counter/{name}"));
    let params: Vec<Json> = params
        .iter()
        .map(|(parameter, type_ref)| {
            let parameter_identity = format!("{identity}/{parameter}");
            json!({
                "identity": parameter_identity, "name": parameter, "typeRef": type_ref,
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(&parameter_identity),
            })
        })
        .collect();
    let mut node = json!({
        "identity": identity, "name": name, "params": params, "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": frame,
    });
    if let Some(type_ref) = result {
        node["returns"] = json!({"typeRef": type_ref, "nullable": false,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}});
    }
    node
}

pub(crate) fn frame(modifies: &[&str], creates: bool, deletes: bool) -> Json {
    json!({
        "modifies": modifies.iter().map(|name| ident(&format!("Counter/{name}"))).collect::<Vec<_>>(),
        "creates": if creates { vec![ident("Counter")] } else { vec![] },
        "deletes": if deletes { vec![ident("Counter")] } else { vec![] },
    })
}

pub(crate) fn increment() -> Json {
    operation("increment", &[], None, frame(&["value"], false, false))
}

pub(crate) fn acquire() -> Json {
    operation("acquire", &[], None, frame(&["value"], false, false))
}

pub(crate) fn release() -> Json {
    operation("release", &[], None, frame(&["value"], false, false))
}

pub(crate) fn counters_document(operations: Vec<Json>, extras: bool) -> Vec<u8> {
    counters_document_with(operations, extras, Vec::new())
}

/// [`counters_document`] with `relationships` on `Counter`.
pub(crate) fn counters_document_with(
    operations: Vec<Json>,
    extras: bool,
    relationships: Vec<Json>,
) -> Vec<u8> {
    let counter_identity = ident("Counter");
    let constructs = vec![
        ("object_type", meaning::OBJECT_TYPE),
        ("population", meaning::POPULATION),
        ("value_type", meaning::VALUE_TYPE),
    ];
    let constructs: Vec<Json> = constructs
        .into_iter()
        .map(|(name, meaning)| {
            json!({"kind": {"module": PACKAGE, "name": name}, "moduleVersion": "1.0.0",
                "construct": {"identity": "none", "shape": "record", "members": {},
                    "meaning": meaning}})
        })
        .collect();
    let population = ident("counters");
    let mut fields = vec![
        wire_field("value", &ident("Level"), "required"),
        wire_field("label", &ident("Flag"), "required"),
        wire_field("next", &counter_identity, "optional"),
    ];
    if extras {
        // Granted by no frame and with no finite domain.
        fields.push(wire_field(
            "tag",
            "ix://filament/native/Integer",
            "optional",
        ));
        fields.push(wire_field("id", "ix://filament/native/Integer", "required"));
    }
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": [
            bound_type("Level", 2),
            bound_type("Flag", 1),
            bound_type("Count", 100),
            bound_type("Huge", 1_000_000_000_000_000),
            wire_type(&counter_identity, "object_type", json!({
                "supertypes": [],
                "fields": fields,
                "operations": operations,
                "relationships": relationships,
            })),
        ],
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [counter_identity], "extent": "closed", "origin": origin(&population),
        }],
    })
    .to_string()
    .into_bytes()
}

#[derive(Clone)]
pub(crate) struct RawKeyBudget {
    pub(crate) storage: usize,
    pub(crate) largest_request: usize,
    pub(crate) work: u64,
    pub(crate) storage_limit: usize,
    pub(crate) work_limit: u64,
    pub(crate) cause: Option<&'static str>,
    pub(crate) cancel_on_integer: Option<filament_exact::Cancel>,
}
impl RawKeyBudget {
    pub(crate) fn unlimited() -> Self {
        Self {
            storage: 0,
            largest_request: 0,
            work: 0,
            storage_limit: usize::MAX,
            work_limit: u64::MAX,
            cause: None,
            cancel_on_integer: None,
        }
    }
}
impl filament_exact::Reservation for RawKeyBudget {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.largest_request = self.largest_request.max(bytes);
        match self
            .storage
            .checked_add(bytes)
            .filter(|next| *next <= self.storage_limit)
        {
            Some(next) => {
                self.storage = next;
                Ok(())
            }
            None => {
                self.cause = Some("storage");
                Err(filament_exact::ReservationDenied)
            }
        }
    }
}
impl filament_exact::IntegerDecimalBudget for RawKeyBudget {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        match self
            .work
            .checked_add(units)
            .filter(|next| *next <= self.work_limit)
        {
            Some(next) => {
                self.work = next;
                Ok(())
            }
            None => {
                self.cause = Some("work");
                Err(filament_exact::ReservationDenied)
            }
        }
    }
}
impl fsl_eval::simulation::model::ModelKeyBudget for RawKeyBudget {
    fn integer(
        &mut self,
        _: &filament_exact::Integer,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if let Some(cancel) = &self.cancel_on_integer {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        Ok(())
    }
}

pub(crate) fn admitted_raw_key(
    system: &ModelSystem<'_>,
    state: &fsl_eval::simulation::model::ModelSimState,
) -> Vec<u8> {
    let bytes = system
        .state_key_bytes_with_budget(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut RawKeyBudget::unlimited(),
            &Cancel::new(),
        )
        .expect("admitted raw identity");
    assert_eq!(
        bytes,
        system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default()
            )
            .expect("legacy raw identity")
            .0
    );
    bytes
}

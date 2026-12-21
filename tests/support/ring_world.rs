// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 §8's ring buffer refined to a queue (`RingIsQueue`), as a world
//! the refinement tests run: the abstract `example/ring-queue-spec` and the
//! concrete `example/ring-queue-impl` packages with the contracts of
//! `enq`, `deq`, `put` and `take`, one native unit that selects both and
//! declares the refinement, the initial snapshots and the two model systems.
//!
//! The abstract queue holds `items` only. [`Variant`] selects the broken
//! `take` of ADR-020 §8, which takes the slot after the head, and the `only`
//! row of FR-140-AC-3, which is undefined wherever the queue is not empty.

#![allow(
    dead_code,
    reason = "each test binary uses the part of the fixture it needs"
)]

use std::sync::Arc;

use filament_semantic_value::checking::CheckMode;
use fsl_replay_base::test_support::prelude::*;
use std::collections::BTreeMap;

use filament_exact::{FieldValue, UnionMember, UnionValue, Value, ValueType};
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_foundation::SourceIdentity;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use fsl_semantics::model::state::{ModelState, StateObject};
use serde_json::{json, Value as Json};

#[path = "ring_queue.rs"]
pub(crate) mod ring_queue;

pub(crate) use ring_queue::{key, node, QUEUE, RING};

const BOOLEAN: &str = "ix://filament/native/Boolean";

/// The reference to the object `key_text` of `type_key` in `system`, taken
/// under fresh test bounds.
fn object_reference(
    system: &ModelSystem<'_>,
    type_key: &filament_checked::key::DeclarationKey,
    key_text: &str,
) -> filament_exact::ObjectReference {
    let fixture = FixtureContext::new();
    let ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    system
        .object_reference(type_key, key_text, &ctx)
        .expect("the object is referenced")
}

/// Which ring model a [`RingWorld`] is.
#[derive(Clone, Copy, Debug, Default)]
pub struct Variant {
    /// `take` precondition selects the slot after the head, so it returns
    /// the second item where the queue's `deq` needs the first.
    pub broken_take: bool,
    /// The `items` row's `only` condition is `s.ring = self`, which two
    /// slots satisfy: undefined wherever the queue is not empty.
    pub only_ring: bool,
    /// The concrete `Ring` also has `next: Reference<Ring>`, the abstract
    /// `Queue` has `next: Reference<Queue>`, and `rings` admits a subtype
    /// `SubRing` of `Ring` that no object row names (FR-140-AC-6).
    pub next: bool,
    /// The concrete `Ring` also has `chain: Sequence<Reference<Ring>>[0, 2]`,
    /// the abstract `Queue` has `chain: Sequence<Reference<Queue>>[0, 2]`,
    /// and `rings` admits the subtype `SubRing` (FR-140-AC-16). The abstract
    /// `enq` also takes `rs: Sequence<Reference<Queue>>[0, 2]`, whose
    /// postcondition requires `size(rs) = size(self.chain)`: a size check keeps
    /// the fixture in the layer the unit selects, and the test asserts the
    /// lifted `rs` itself exactly (FR-141-AC-13).
    pub chain: bool,
    /// The abstract package also declares `Cell { value: Digit }` in a
    /// population `cells`, and the abstract `Queue` a `twin: Reference<Cell>`:
    /// `Queue` and `Cell` can both be mapped from the one concrete `Ring`
    /// (FR-140-AC-17, [`twin_refinement`]).
    pub twin: bool,
    /// The abstract package also declares the subtypes `FastQueue` and
    /// `SlowQueue` of `Queue` (`queues` admits `Queue` and `FastQueue`; `slows`
    /// holds `SlowQueue`), and the concrete `Slot` a second operation `put2`
    /// beside `put` (FR-141-AC-16, FR-140-AC-18).
    pub subtypes: bool,
    /// The abstract `enq` stutters and the refinement's `items` row is a
    /// source-compatible empty sequence literal for package-reader tests.
    pub package_readback: bool,
    /// The abstract `Queue` has an optional `head: Digit?` field
    /// (FR-140-AC-11).
    pub optional_head: bool,
    /// The abstract `Queue` has a required `head: Option<Digit>` field
    /// (FR-140-AC-11).
    pub explicit_option_head: bool,
    /// Initial payload for the explicit option field; `None` admits `none`.
    pub explicit_option_head_initial: Option<i64>,
    /// `rings` admits the subtype `SubRing` of `Ring` (FR-140-AC-9).
    pub sub_ring: bool,
    /// The abstract `Queue` also has `x: Int[0, 1]` and `y: Int[0, 1]`
    /// (FR-140-AC-13).
    pub xy: bool,
    /// A record field whose payload is a reference to the owning object type.
    pub boxed_reference: bool,
    /// Both models carry `Pair(Reference<self>, Boolean)`.
    pub tuple_reference: bool,
    /// Both models carry `Holder { Empty, Has(Reference<self>) }`.
    pub union_reference: bool,
    /// Both models carry `Parcel { owners: Sequence<Option<Reference<self>>> }`.
    pub parcel_reference: bool,
    /// Initial `a` references a distinct initial `b` for record and parcel
    /// certificate fixtures (FR-630-AC-7/10).
    pub composite_two_targets: bool,
    /// The abstract `enq` postcondition is its conjunction repeated this
    /// many times more, so it costs more than the concrete clauses
    /// (`HeavyEnq`, FR-141-AC-9).
    pub heavy: u32,
    /// The abstract `enq` takes a second argument `y: Digit`, which its
    /// postcondition does not read (`Reads`, FR-141-AC-10).
    pub two_args: bool,
}

/// `operation` with the frame that grants `modifies` on every object and
/// `receiver_modifies` on the receiver only, as field identities of
/// `package`.
fn framed(
    mut operation: Json,
    package: &str,
    modifies: &[&str],
    receiver_modifies: &[&str],
) -> Json {
    let identities = |paths: &[&str]| {
        paths
            .iter()
            .map(|path| node(package, path))
            .collect::<Vec<_>>()
    };
    operation["frame"]["modifies"] = json!(identities(modifies));
    operation["frame"]["modifies_receiver"] = json!(identities(receiver_modifies));
    operation
}

fn pair_type(package: &str, object: &str) -> Json {
    ring_queue::declaration(
        package,
        "Pair",
        "tuple_type",
        json!({"positions": [
            {"identity": node(package, "Pair/p0"), "typeRef": node(package, object), "origin": ring_queue::origin(package, "Pair/p0")},
            {"identity": node(package, "Pair/p1"), "typeRef": BOOLEAN, "origin": ring_queue::origin(package, "Pair/p1")},
        ]}),
    )
}

fn holder_type(package: &str, object: &str) -> Json {
    let source = |line| {
        json!({"source": {
            "sourceIdentity": node(package, "spec"), "path": "spec.fspec",
            "startLine": line, "startColumn": 1,
        }})
    };
    ring_queue::declaration(
        package,
        "Holder",
        "variant_type",
        json!({"variants": [
            {"identity": node(package, "variant/Holder-Empty"), "name": "Empty", "origin": source(1)},
            {"identity": node(package, "variant/Holder-Has"), "name": "Has", "payloadType": node(package, object), "origin": source(2)},
        ]}),
    )
}

fn parcel_type(package: &str, object: &str) -> (Json, Json) {
    let option = ring_queue::option(package, "MaybeRef", &node(package, object));
    let parcel = ring_queue::declaration(
        package,
        "Parcel",
        "record_value_type",
        json!({"fields": [ring_queue::field(
            package,
            "Parcel",
            "owners",
            &node(package, "MaybeRef"),
            (0, 2, true),
        )]}),
    );
    (option, parcel)
}

/// The abstract package: `Queue { items }` with `enq(x)` and `deq()`.
fn queue_document(variant: Variant) -> Vec<u8> {
    let digit = node(QUEUE, "Digit");
    let parameters: Vec<(&str, &str)> = if variant.two_args {
        vec![("x", &digit), ("y", &digit)]
    } else {
        vec![("x", &digit)]
    };
    let queue = node(QUEUE, "Queue");
    let parameters: Vec<(&str, &str)> = if variant.chain {
        parameters
            .into_iter()
            .chain([("rs", queue.as_str())])
            .collect()
    } else {
        parameters
    };
    let mut enq = framed(
        ring_queue::operation(QUEUE, "Queue", "enq", &parameters, None, &[]),
        QUEUE,
        if variant.package_readback {
            &[]
        } else {
            &["Queue/items"]
        },
        &[],
    );
    if variant.chain {
        // `rs` is a `Sequence<Reference<Queue>>[0, 2]`.
        enq["params"][parameters.len() - 1]["multiplicity"] =
            json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    }
    let deq = framed(
        ring_queue::operation(QUEUE, "Queue", "deq", &[], Some(&digit), &[]),
        QUEUE,
        if variant.package_readback {
            &[]
        } else {
            &["Queue/items"]
        },
        &[],
    );
    let mut types = vec![ring_queue::bounded(QUEUE, "Digit", 1)];
    if variant.explicit_option_head {
        types.push(ring_queue::option(
            QUEUE,
            "OptionDigit",
            &node(QUEUE, "Digit"),
        ));
    }
    if variant.boxed_reference
        || variant.tuple_reference
        || variant.union_reference
        || variant.parcel_reference
    {
        types.push(ring_queue::declaration(
            QUEUE,
            "Box",
            "record_value_type",
            json!({"fields": [ring_queue::single(QUEUE, "Box", "target", &node(QUEUE, "Queue"))]}),
        ));
        types.push(pair_type(QUEUE, "Queue"));
        types.push(holder_type(QUEUE, "Queue"));
        let (option, parcel) = parcel_type(QUEUE, "Queue");
        types.push(option);
        types.push(parcel);
    }
    types.push(ring_queue::object_type(
        QUEUE,
        "Queue",
        queue_fields(variant),
        vec![enq, deq],
    ));
    let mut queues = ring_queue::population(QUEUE, "queues", "Queue");
    if variant.subtypes {
        queues["members"] = json!([node(QUEUE, "Queue"), node(QUEUE, "FastQueue")]);
    }
    let mut populations = vec![queues];
    if variant.subtypes {
        for name in ["FastQueue", "SlowQueue"] {
            let mut subtype = ring_queue::object_type(QUEUE, name, Vec::new(), Vec::new());
            subtype["supertypes"] = json!([node(QUEUE, "Queue")]);
            types.push(subtype);
        }
        populations.push(ring_queue::population(QUEUE, "slows", "SlowQueue"));
    }
    if variant.twin {
        types.push(ring_queue::object_type(
            QUEUE,
            "Cell",
            vec![ring_queue::single(QUEUE, "Cell", "value", &digit)],
            Vec::new(),
        ));
        populations.push(ring_queue::population(QUEUE, "cells", "Cell"));
    }
    ring_queue::document(QUEUE, types, populations)
}

/// The fields of the abstract `Queue` of `variant`.
fn queue_fields(variant: Variant) -> Vec<Json> {
    if variant.package_readback {
        return Vec::new();
    }
    let digit = node(QUEUE, "Digit");
    let mut fields = vec![ring_queue::field(
        QUEUE,
        "Queue",
        "items",
        &digit,
        (0, 2, true),
    )];
    if variant.next {
        fields.push(ring_queue::single(
            QUEUE,
            "Queue",
            "next",
            &node(QUEUE, "Queue"),
        ));
    }
    if variant.twin {
        fields.push(ring_queue::single(
            QUEUE,
            "Queue",
            "twin",
            &node(QUEUE, "Cell"),
        ));
    }
    if variant.chain {
        fields.push(ring_queue::field(
            QUEUE,
            "Queue",
            "chain",
            &node(QUEUE, "Queue"),
            (0, 2, true),
        ));
    }
    if variant.optional_head {
        let mut head = ring_queue::single(QUEUE, "Queue", "head", &digit);
        head["presence"] = json!("optional");
        fields.push(head);
    }
    if variant.explicit_option_head {
        fields.push(ring_queue::single(
            QUEUE,
            "Queue",
            "head",
            &node(QUEUE, "OptionDigit"),
        ));
    }
    if variant.xy {
        fields.push(ring_queue::single(QUEUE, "Queue", "x", &digit));
        fields.push(ring_queue::single(QUEUE, "Queue", "y", &digit));
    }
    if variant.boxed_reference {
        fields.push(ring_queue::single(
            QUEUE,
            "Queue",
            "box",
            &node(QUEUE, "Box"),
        ));
    }
    if variant.tuple_reference {
        let mut pair = ring_queue::single(QUEUE, "Queue", "pair", &node(QUEUE, "Pair"));
        pair["presence"] = json!("optional");
        fields.push(pair);
    }
    if variant.union_reference {
        let mut holder = ring_queue::single(QUEUE, "Queue", "holder", &node(QUEUE, "Holder"));
        holder["presence"] = json!("optional");
        fields.push(holder);
    }
    if variant.parcel_reference {
        fields.push(ring_queue::single(
            QUEUE,
            "Queue",
            "parcel",
            &node(QUEUE, "Parcel"),
        ));
    }
    fields
}

/// The concrete package: `Ring { head, size }` and `Slot { ring, index,
/// value }` with `put(x)` and `take()`.
fn ring_document(variant: Variant) -> Vec<u8> {
    let digit = node(RING, "Digit");
    let put = framed(
        ring_queue::operation(RING, "Slot", "put", &[("x", &digit)], None, &[]),
        RING,
        &["Ring/size"],
        &["Slot/value"],
    );
    let put2 = framed(
        ring_queue::operation(RING, "Slot", "put2", &[("x", &digit)], None, &[]),
        RING,
        &["Ring/size"],
        &["Slot/value"],
    );
    let take = framed(
        ring_queue::operation(RING, "Slot", "take", &[], Some(&digit), &[]),
        RING,
        &["Ring/head", "Ring/size"],
        &[],
    );
    let take2 = framed(
        ring_queue::operation(RING, "Slot", "take2", &[], Some(&digit), &[]),
        RING,
        &["Ring/head", "Ring/size"],
        &[],
    );
    let mut types = vec![
        ring_queue::bounded(RING, "Digit", 1),
        ring_queue::bounded(RING, "Two", 2),
    ];
    if variant.boxed_reference
        || variant.tuple_reference
        || variant.union_reference
        || variant.parcel_reference
    {
        types.push(ring_queue::declaration(
            RING,
            "Box",
            "record_value_type",
            json!({"fields": [ring_queue::single(RING, "Box", "target", &node(RING, "Ring"))]}),
        ));
        types.push(pair_type(RING, "Ring"));
        types.push(holder_type(RING, "Ring"));
        let (option, parcel) = parcel_type(RING, "Ring");
        types.push(option);
        types.push(parcel);
    }
    types.extend([
        ring_queue::object_type(RING, "Ring", ring_fields(variant), Vec::new()),
        ring_queue::object_type(
            RING,
            "Slot",
            vec![
                ring_queue::single(RING, "Slot", "ring", &node(RING, "Ring")),
                ring_queue::single(RING, "Slot", "index", &digit),
                ring_queue::single(RING, "Slot", "value", &digit),
            ],
            if variant.subtypes {
                vec![put, put2, take, take2]
            } else {
                vec![put, take]
            },
        ),
    ]);
    ring_queue::document(
        RING,
        types
            .into_iter()
            .chain((variant.next || variant.sub_ring || variant.chain).then(sub_ring))
            .collect(),
        vec![
            rings_population(variant),
            ring_queue::population(RING, "slots", "Slot"),
        ],
    )
}

/// The fields of the concrete `Ring` of `variant`.
fn ring_fields(variant: Variant) -> Vec<Json> {
    let mut fields = vec![
        ring_queue::single(RING, "Ring", "head", &node(RING, "Digit")),
        ring_queue::single(RING, "Ring", "size", &node(RING, "Two")),
    ];
    if variant.next {
        fields.push(ring_queue::single(
            RING,
            "Ring",
            "next",
            &node(RING, "Ring"),
        ));
    }
    if variant.chain {
        fields.push(ring_queue::field(
            RING,
            "Ring",
            "chain",
            &node(RING, "Ring"),
            (0, 2, true),
        ));
    }
    if variant.boxed_reference {
        fields.push(ring_queue::single(RING, "Ring", "box", &node(RING, "Box")));
    }
    if variant.tuple_reference {
        let mut pair = ring_queue::single(RING, "Ring", "pair", &node(RING, "Pair"));
        pair["presence"] = json!("optional");
        fields.push(pair);
    }
    if variant.union_reference {
        let mut holder = ring_queue::single(RING, "Ring", "holder", &node(RING, "Holder"));
        holder["presence"] = json!("optional");
        fields.push(holder);
    }
    if variant.parcel_reference {
        fields.push(ring_queue::single(
            RING,
            "Ring",
            "parcel",
            &node(RING, "Parcel"),
        ));
    }
    fields
}

/// The population `rings`, admitting `SubRing` when `variant` declares it.
fn rings_population(variant: Variant) -> Json {
    let mut rings = ring_queue::population(RING, "rings", "Ring");
    if variant.next || variant.sub_ring || variant.chain {
        rings["members"] = json!([node(RING, "Ring"), node(RING, "SubRing")]);
    }
    rings
}

/// The object type `SubRing`, a subtype of `Ring`.
fn sub_ring() -> Json {
    let mut sub = ring_queue::object_type(RING, "SubRing", Vec::new(), Vec::new());
    sub["supertypes"] = json!([node(RING, "Ring")]);
    sub
}

/// The contracts of both models.
fn contracts(variant: Variant) -> String {
    if variant.package_readback {
        return format!(
            "pre CanEnq using v on Q::Queue::enq {{ true }}\n\
             post Enq using v on Q::Queue::enq {{ true }}\n\
             pre CanDeq using v on Q::Queue::deq {{ true }}\n\
             post Deq using v on Q::Queue::deq {{ true }}\n\
             pre CanPut using v on R::Slot::put {{ true }}\n\
             post Put using v on R::Slot::put {{ true }}\n\
             pre CanTake using v on R::Slot::take {{ true }}\n\
             post Take using v on R::Slot::take {{ true }}\n\
             {}",
            if variant.subtypes {
                "pre CanPut2 using v on R::Slot::put2 { true }\npost Put2 using v on R::Slot::put2 { true }\npre CanTake2 using v on R::Slot::take2 { true }\npost Take2 using v on R::Slot::take2 { true }\n"
            } else {
                ""
            }
        );
    }
    let at = if variant.broken_take {
        "(self.ring.head + 1) mod 2"
    } else {
        "self.ring.head"
    };
    let enq = if variant.package_readback {
        "self.items = pre(self.items)"
    } else {
        "(size(pre(self.items)) = 0 and self.items = sequence[x]) or (pre(self.items) = sequence[0] and self.items = sequence[0, x]) or (pre(self.items) = sequence[1] and self.items = sequence[1, x])"
    };
    let enq =
        vec![format!("({enq})"); 1 + usize::try_from(variant.heavy).unwrap_or(0)].join(" and ");
    let enq = if variant.chain {
        format!("{enq} and size(rs) = size(self.chain)")
    } else {
        enq
    };
    let put2 = if variant.subtypes {
        "pre CanPut2 using v on R::Slot::put2 { self.ring.size < 2 and self.index + 0 = (self.ring.head + self.ring.size) mod 2 }\npost Put2 using v on R::Slot::put2 { self.value = x and pre(self.ring.size) < 2 and self.ring.size = pre(self.ring.size) + 1 }\n"
    } else {
        ""
    };
    format!(
        "pre CanEnq using v on Q::Queue::enq {{ size(self.items) < 2 }}\n\
         post Enq using v on Q::Queue::enq {{ {enq} }}\n\
         pre CanDeq using v on Q::Queue::deq {{ size(self.items) > 0 }}\n\
         post Deq using v on Q::Queue::deq {{ (pre(self.items) = sequence[0] and result = 0 and size(self.items) = 0) or (pre(self.items) = sequence[1] and result = 1 and size(self.items) = 0) or (pre(self.items) = sequence[0, 0] and result = 0 and self.items = sequence[0]) or (pre(self.items) = sequence[0, 1] and result = 0 and self.items = sequence[1]) or (pre(self.items) = sequence[1, 0] and result = 1 and self.items = sequence[0]) or (pre(self.items) = sequence[1, 1] and result = 1 and self.items = sequence[1]) }}\n\
         pre CanPut using v on R::Slot::put {{ self.ring.size < 2 and self.index + 0 = (self.ring.head + self.ring.size) mod 2 }}\n\
         post Put using v on R::Slot::put {{ self.value = x and pre(self.ring.size) < 2 and self.ring.size = pre(self.ring.size) + 1 }}\n\
         {put2}\
         pre CanTake using v on R::Slot::take {{ self.ring.size > 0 and self.index + 0 = {at} }}\n\
         post Take using v on R::Slot::take {{ result = pre(self.value) and pre(self.ring.size) > 0 and self.ring.size = pre(self.ring.size) - 1 and self.ring.head + 0 = (pre(self.ring.head) + 1) mod 2 }}\n"
    )
}

/// The `items` row of ADR-020 §8; with `only_ring` the `only` condition is
/// `s.ring = self`.
fn items_row(variant: Variant) -> String {
    let condition = if variant.only_ring {
        "s.ring = self".to_owned()
    } else {
        "s.ring = self and s.index + 0 = (self.head + i) mod 2".to_owned()
    };
    format!("items = seq(i in 0 .. self.size - 1: only(s in R::slots where {condition}: s.value));")
}

/// `RingIsQueue` with the `items` row `items`.
pub fn ring_is_queue(items: &str) -> String {
    format!(
        "refinement RingIsQueue using inf abstract Q concrete R {{\n\
         population Q::queues from R::rings;\n\
         object Q::Queue from R::Ring {{ {items} }}\n\
         step R::Slot::put -> Q::Queue::enq(self.ring, x);\n\
         step R::Slot::take -> Q::Queue::deq(self.ring);\n\
         }}"
    )
}

/// `RingIsQueue` with a by-name `Box.target: Reference<Ring>` carrier.
pub fn boxed_refinement() -> String {
    ring_is_queue("items = sequence[]; box = self.box;")
}

/// `RingIsQueue` with an ordinal-paired `Pair` row.
pub fn pair_refinement() -> String {
    ring_is_queue("items = sequence[]; pair = self.pair;")
}

/// `RingIsQueue` with a tag-paired `Holder` row.
pub fn holder_refinement() -> String {
    ring_is_queue("items = sequence[]; holder = self.holder;")
}

/// `RingIsQueue` with recursively paired Parcel fields, sequence positions,
/// and option payloads.
pub fn parcel_refinement() -> String {
    ring_is_queue("items = sequence[]; parcel = self.parcel;")
}

/// `RingIsQueue` over the `twin` variant: the one concrete `Ring` is the
/// source of both `Q::Queue` (whose `twin = self` is a `Reference<Cell>`
/// field) and `Q::Cell`, written in the order `cell_first` says.
pub fn twin_refinement(cell_first: bool) -> String {
    let queue = format!(
        "object Q::Queue from R::Ring {{ {} twin = self; }}",
        items_row(Variant::default())
    );
    let cell = "object Q::Cell from R::Ring { value = self.head; }";
    let (first, second) = if cell_first {
        (cell.to_owned(), queue)
    } else {
        (queue, cell.to_owned())
    };
    format!(
        "refinement RingIsQueue using inf abstract Q concrete R {{\n\
         population Q::queues from R::rings;\n\
         population Q::cells from R::rings;\n\
         {first}\n\
         {second}\n\
         step R::Slot::put -> Q::Queue::enq(self.ring, x);\n\
         step R::Slot::take -> Q::Queue::deq(self.ring);\n\
         }}"
    )
}

/// The unit text: both models, the contracts of `variant` and `refinement`.
fn unit_text(
    documents: &fsl_semantics::model::intake::ModelPackageInput,
    refinement: &str,
    variant: Variant,
) -> String {
    let _ = documents;
    let mut profiles = String::new();
    let mut declarations = refinement;
    while let Some((line, rest)) = declarations.split_once('\n') {
        if !line.starts_with("profile ") {
            break;
        }
        profiles.push_str(line);
        profiles.push('\n');
        declarations = rest;
    }
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         {profiles}\
         model Q = \"{QUEUE}\";\n\
         model R = \"{RING}\";\n\
         {}{declarations}\n",
        contracts(variant),
    )
}

/// The two domain packages' documents, by identity.
fn packages(variant: Variant) -> fsl_semantics::model::intake::ModelPackageInput {
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    fsl_model_intake::package_input(
        [
            queue_document(variant).as_slice(),
            ring_document(variant).as_slice(),
        ],
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap()
}

/// The checked graph of the unit with `refinement`, or its refusals.
pub fn check(variant: Variant, refinement: &str) -> Result<SourceCheckedGraph, String> {
    check_in(CheckMode::Linked, variant, refinement)
}

/// The checked graph of the unit with `refinement` under `mode`, or its
/// refusals.
pub fn check_in(
    mode: CheckMode,
    variant: Variant,
    refinement: &str,
) -> Result<SourceCheckedGraph, String> {
    let documents = packages(variant);
    let text = unit_text(&documents, refinement, variant);
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "ring"),
        "ring.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let fixture = FixtureContext::new();
    let models = admit_unit(
        &built.selections().models,
        &documents,
        ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the model selections admit")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &fsl_cst::ParserContext::new(),
            text,
            fsl_cst::SyntaxLimits::default(),
            fixture.bounds().cancel(),
        )
    })
    .expect("the operation clauses parse");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_string(),
        built,
        models,
        Vec::new(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the unit assembles");
    declarations
        .with_unwritten_refinements()
        .check(
            mode,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .map_err(|refusals| format!("{refusals:?}"))
}

/// An initialization snapshot of `package` holding `populations`
/// (population name, objects as (key, type name, fields)).
fn snapshot(
    package: &str,
    populations: Vec<Json>,
    snapshots: &mut fsl_semantics::model::observation::DocumentProvision,
) -> DocumentRef {
    let name = format!("{package}/start");
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": name},
        "observation": "current",
        "model": {"identity": package},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": populations,
    });
    let bytes = snapshot.to_string().into_bytes();
    snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    DocumentRef {
        authority: "test".to_owned(),
        identity: name,
    }
}

/// The unit's package, the two models' documents and their initial states.
pub struct RingWorld {
    composite_two_targets: bool,
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    queue_initial: DocumentRef,
    ring_initial: DocumentRef,
}

impl RingWorld {
    /// The world of the unit of `variant` with `refinement`.
    pub fn with(variant: Variant, refinement: &str) -> Self {
        Self::with_mode(CheckMode::Linked, variant, refinement)
    }

    /// The world of the unit checked under `mode` (FR-068); a Kernel unit
    /// may divide where Linked would demand a proved nonzero divisor.
    pub fn with_mode(mode: CheckMode, variant: Variant, refinement: &str) -> Self {
        let graph = check_in(mode, variant, refinement).unwrap_or_else(|refusals| {
            panic!("{refinement}: the unit checks: {refusals}");
        });
        let mut snapshots = BTreeMap::new();
        let mut queue_fields = json!({});
        if !variant.package_readback {
            queue_fields["items"] = json!({"sequence": []});
        }
        if variant.optional_head {
            queue_fields["head"] = json!({"absent": {}});
        }
        if variant.explicit_option_head {
            queue_fields["head"] = variant
                .explicit_option_head_initial
                .map(|value| json!({"present": {"integer": value.to_string()}}))
                .unwrap_or_else(|| json!({"absent": {}}));
        }
        if variant.next {
            queue_fields["next"] =
                json!({"reference": {"population": node(QUEUE, "queues"), "key": "r"}});
        }
        if variant.chain {
            queue_fields["chain"] = json!({"sequence": []});
        }
        if variant.twin {
            queue_fields["twin"] =
                json!({"reference": {"population": node(QUEUE, "cells"), "key": "r"}});
        }
        if variant.xy {
            queue_fields["x"] = json!({"integer": "0"});
            queue_fields["y"] = json!({"integer": "0"});
        }
        if variant.boxed_reference {
            queue_fields["box"] = json!({"record": {"type": node(QUEUE, "Box"), "fields": {
                "target": {"reference": {"population": node(QUEUE, "queues"), "key":
                    if variant.composite_two_targets { "b" } else { "r" }}}
            }}});
        }
        if variant.tuple_reference {
            queue_fields["pair"] = json!({"present": {"tuple": {
                "type": node(QUEUE, "Pair"),
                "components": [
                    {"reference": {"population": node(QUEUE, "queues"), "key":
                        if variant.composite_two_targets { "b" } else { "r" }}},
                    {"boolean": true}
                ]
            }}});
        }
        if variant.union_reference {
            queue_fields["holder"] = json!({"present": {"variant": {
                "type": node(QUEUE, "Holder"),
                "case": "Has",
                "components": [{"reference": {"population": node(QUEUE, "queues"), "key":
                    if variant.composite_two_targets { "b" } else { "r" }}}
                ]
            }}});
        }
        if variant.parcel_reference {
            let owners = if variant.composite_two_targets {
                json!({"sequence": [
                    {"present": {"reference": {"population": node(QUEUE, "queues"), "key": "b"}}},
                    {"absent": {}}
                ]})
            } else {
                json!({"sequence": []})
            };
            queue_fields["parcel"] = json!({"record": {"type": node(QUEUE, "Parcel"), "fields": {
                "owners": owners
            }}});
        }
        let queue_objects = if variant.composite_two_targets {
            vec![
                json!({"key": "a", "type": node(QUEUE, "Queue"), "fields": queue_fields.clone()}),
                json!({"key": "b", "type": node(QUEUE, "Queue"), "fields": queue_fields.clone()}),
            ]
        } else {
            vec![json!({"key": "r", "type": node(QUEUE, "Queue"), "fields": queue_fields})]
        };
        let mut queue_populations = vec![
            json!({"population": node(QUEUE, "queues"), "complete": true,
            "objects": queue_objects}),
        ];
        if variant.subtypes {
            queue_populations
                .push(json!({"population": node(QUEUE, "slows"), "complete": true, "objects": []}));
        }
        if variant.twin {
            queue_populations.push(json!({"population": node(QUEUE, "cells"),
                "complete": true,
                "objects": [{"key": "r", "type": node(QUEUE, "Cell"),
                    "fields": {"value": {"integer": "0"}}}]}));
        }
        let queue_initial = snapshot(QUEUE, queue_populations, &mut snapshots);
        let mut ring_fields = json!({"head": {"integer": "0"}, "size": {"integer": "0"}});
        if variant.next {
            ring_fields["next"] =
                json!({"reference": {"population": node(RING, "rings"), "key": "r"}});
        }
        if variant.chain {
            ring_fields["chain"] = json!({"sequence": []});
        }
        if variant.boxed_reference {
            ring_fields["box"] = json!({"record": {"type": node(RING, "Box"), "fields": {
                "target": {"reference": {"population": node(RING, "rings"), "key":
                    if variant.composite_two_targets { "b" } else { "r" }}}
            }}});
        }
        if variant.tuple_reference {
            ring_fields["pair"] = json!({"present": {"tuple": {
                "type": node(RING, "Pair"),
                "components": [
                    {"reference": {"population": node(RING, "rings"), "key":
                        if variant.composite_two_targets { "b" } else { "r" }}},
                    {"boolean": true}
                ]
            }}});
        }
        if variant.union_reference {
            ring_fields["holder"] = json!({"present": {"variant": {
                "type": node(RING, "Holder"),
                "case": "Has",
                "components": [{"reference": {"population": node(RING, "rings"), "key":
                    if variant.composite_two_targets { "b" } else { "r" }}}
                ]
            }}});
        }
        if variant.parcel_reference {
            let owners = if variant.composite_two_targets {
                json!({"sequence": [
                    {"present": {"reference": {"population": node(RING, "rings"), "key": "b"}}},
                    {"absent": {}}
                ]})
            } else {
                json!({"sequence": []})
            };
            ring_fields["parcel"] = json!({"record": {"type": node(RING, "Parcel"), "fields": {
                "owners": owners
            }}});
        }
        let slot = |key: &str, index: u8| {
            json!({"key": key, "type": node(RING, "Slot"), "fields": {
                "ring": {"reference": {"population": node(RING, "rings"), "key":
                    if variant.composite_two_targets { "a" } else { "r" } }},
                "index": {"integer": index.to_string()}, "value": {"integer": "0"},
            }})
        };
        let ring_objects = if variant.composite_two_targets {
            vec![
                json!({"key": "a", "type": node(RING, "Ring"), "fields": ring_fields.clone()}),
                json!({"key": "b", "type": node(RING, "Ring"), "fields": ring_fields.clone()}),
            ]
        } else {
            vec![json!({"key": "r", "type": node(RING, "Ring"), "fields": ring_fields})]
        };
        let ring_initial = snapshot(
            RING,
            vec![
                json!({"population": node(RING, "rings"), "complete": true,
                    "objects": ring_objects}),
                json!({"population": node(RING, "slots"), "complete": true,
                    "objects": [slot("s0", 0), slot("s1", 1)]}),
            ],
            &mut snapshots,
        );
        Self {
            composite_two_targets: variant.composite_two_targets,
            package: CheckedPackage::link(graph),
            packages: packages(variant),
            snapshots,
            queue_initial,
            ring_initial,
        }
    }

    /// The compare-the-ring world: the broken-`take` and `only` variants are
    /// built by [`Self::with`].
    pub fn new() -> Self {
        Self::with(
            Variant::default(),
            &ring_is_queue(&items_row(Variant::default())),
        )
    }

    /// `RingIsQueue` of `variant`.
    pub fn variant(variant: Variant) -> Self {
        Self::with(variant, &ring_is_queue(&items_row(variant)))
    }

    /// The unit's checked package.
    pub fn package(&self) -> &CheckedPackage {
        &self.package
    }

    /// The domain package documents selected by the unit.
    pub fn packages(&self) -> &fsl_semantics::model::intake::ModelPackageInput {
        &self.packages
    }

    /// The unit's one refinement.
    pub fn refinement(&self) -> fsl_replay::SourceRefinement<'_> {
        let [refinement] = self.package.checked().refinements() else {
            panic!("one refinement");
        };
        fsl_replay::SourceRefinement::new(
            refinement,
            &self.package.checker_record().refinement_facts()[0],
        )
    }

    /// The abstract subject's initial snapshot.
    pub fn abstract_initial(&self) -> DocumentRef {
        self.queue_initial.clone()
    }

    /// The request over `model` with `initial` states and the universes
    /// `rings = {r}`, `slots = {s0, s1}` (the abstract model's derived).
    pub fn request(&self, model: &str, initial: Vec<DocumentRef>) -> ModelSimulationRequest<'_> {
        let universes = if model == QUEUE {
            vec![PopulationUniverse {
                population: key(QUEUE, "queues"),
                keys: if self.composite_two_targets {
                    vec!["a".to_owned(), "b".to_owned()]
                } else {
                    vec!["r".to_owned()]
                },
            }]
        } else {
            vec![
                PopulationUniverse {
                    population: key(RING, "rings"),
                    keys: if self.composite_two_targets {
                        vec!["a".to_owned(), "b".to_owned()]
                    } else {
                        vec!["r".to_owned()]
                    },
                },
                PopulationUniverse {
                    population: key(RING, "slots"),
                    keys: vec!["s0".to_owned(), "s1".to_owned()],
                },
            ]
        };
        ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
            packages: &self.packages,
            snapshots: &self.snapshots,
            initial,
            universes,
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                emit: fsl_package::EmitLimits::fixture(),
            },
        }
    }

    /// The concrete subject's request.
    pub fn concrete_request(&self) -> ModelSimulationRequest<'_> {
        self.request(RING, vec![self.ring_initial.clone()])
    }

    /// The abstract subject's system, admitted under `ctx`.
    pub fn abstract_system(&self, ctx: &mut EvalContext<'_>) -> ModelSystem<'_> {
        ModelSystem::over_model(
            self.request(QUEUE, vec![self.queue_initial.clone()]),
            QUEUE,
            ctx,
        )
        .expect("the abstract system admits")
    }

    /// The concrete subject's system, admitted under `ctx`.
    pub fn concrete_system(&self, ctx: &mut EvalContext<'_>) -> ModelSystem<'_> {
        ModelSystem::over_model(self.concrete_request(), RING, ctx)
            .expect("the concrete system admits")
    }
}

fn integer(value: i64) -> Value {
    Value::Integer(fixture_integer_value(i128::from(value)))
}

pub(crate) fn box_value(value: Value) -> filament_exact::StorageBox<Value> {
    let fixture = FixtureContext::new();
    filament_exact::StorageBox::admitted(value, fixture.bounds(), fixture.storage())
        .expect("the fixture field value admits")
}

pub(crate) fn collection_value(
    declared: &filament_exact::CollectionType,
    values: Vec<Value>,
) -> Value {
    let fixture = FixtureContext::new();
    // The fixture members already have their declared model types, including
    // nominal subtypes of the collection's reference type.
    fsl_eval::value::stop::into_stop(filament_exact::form(
        declared,
        values,
        fixture.bounds(),
        fixture.storage(),
    ))
    .expect("the fixture collection admits")
}

/// The concrete state with the ring `r` at `head` holding `size` items and
/// the slots `s0` and `s1` (indices 0 and 1) holding `values`.
pub fn ring_state(system: &ModelSystem<'_>, head: i64, size: i64, values: [i64; 2]) -> ModelState {
    let fixture = FixtureContext::new();
    let ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let ring = |field: &str| key(RING, &format!("Ring/{field}"));
    let slot = |field: &str| key(RING, &format!("Slot/{field}"));
    let reference = object_reference(system, &key(RING, "Ring"), "r");
    let mut ring_fields =
        BTreeMap::from([(ring("head"), integer(head)), (ring("size"), integer(size))]);
    if let Some(ValueType::Composite(box_type)) = system
        .fields_of(&key(RING, "Ring"))
        .and_then(|fields| fields.iter().find(|field| field.name == "box"))
        .map(|field| field.value_type.as_ref())
    {
        ring_fields.insert(
            ring("box"),
            fsl_eval::value::stop::into_stop(filament_exact::from_admitted_slots(
                box_type.clone(),
                vec![FieldValue::Present(Value::Reference(reference.clone()))].into_boxed_slice(),
                fixture.bounds(),
                fixture.storage(),
            ))
            .expect("the Box record admits"),
        );
    }
    if let Some(ValueType::Composite(pair_type)) = system
        .fields_of(&key(RING, "Ring"))
        .and_then(|fields| fields.iter().find(|field| field.name == "pair"))
        .map(|field| field.value_type.as_ref())
    {
        ring_fields.insert(
            ring("pair"),
            fsl_eval::value::stop::into_stop(filament_exact::from_admitted_slots(
                pair_type.clone(),
                vec![
                    FieldValue::Present(Value::Reference(reference.clone())),
                    FieldValue::Present(Value::Boolean(true)),
                ]
                .into_boxed_slice(),
                fixture.bounds(),
                fixture.storage(),
            ))
            .expect("the Pair tuple admits"),
        );
    }
    if let Some(ValueType::Composite(holder_type)) = system
        .fields_of(&key(RING, "Ring"))
        .and_then(|fields| fields.iter().find(|field| field.name == "holder"))
        .map(|field| field.value_type.as_ref())
    {
        let member = UnionMember::construct(
            holder_type.clone(),
            "Has".to_owned(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the Holder Has tag is admitted");
        ring_fields.insert(
            ring("holder"),
            fsl_eval::value::stop::into_stop(UnionValue::construct_admitted(
                member,
                vec![Value::Reference(reference.clone())],
                fixture.bounds(),
                fixture.storage(),
            ))
            .expect("the Holder union admits"),
        );
    }
    if let Some(ValueType::Composite(parcel_type)) = system
        .fields_of(&key(RING, "Ring"))
        .and_then(|fields| fields.iter().find(|field| field.name == "parcel"))
        .map(|field| field.value_type.as_ref())
    {
        let Some(filament_semantic_value::declaration::CompositeShape::Record(fields)) = system
            .composite_shape(parcel_type, &ctx)
            .expect("the Parcel declaration lookup completes")
        else {
            panic!("Parcel is a record");
        };
        let ValueType::Collection(owners) = &fields
            .iter()
            .find(|field| field.name() == "owners")
            .expect("Parcel.owners")
            .value_type()
        else {
            panic!("Parcel.owners is a sequence");
        };
        let ValueType::Option(owner) = owners.element() else {
            panic!("Parcel.owners contains options");
        };
        let some =
            fsl_eval::value::stop::into_stop(filament_exact::OptionValue::construct_admitted(
                owner
                    .payload()
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("the option type copies"),
                Some(Value::Reference(reference.clone())),
                fixture.bounds(),
                fixture.storage(),
            ))
            .expect("the present owner admits");
        let none =
            fsl_eval::value::stop::into_stop(filament_exact::OptionValue::construct_admitted(
                owner
                    .payload()
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("the option type copies"),
                None,
                fixture.bounds(),
                fixture.storage(),
            ))
            .expect("the absent owner admits");
        let values = collection_value(owners, vec![some, none]);
        ring_fields.insert(
            ring("parcel"),
            fsl_eval::value::stop::into_stop(filament_exact::from_admitted_slots(
                parcel_type.clone(),
                vec![FieldValue::Present(values)].into_boxed_slice(),
                fixture.bounds(),
                fixture.storage(),
            ))
            .expect("the Parcel record admits"),
        );
    }
    let slots = values
        .iter()
        .enumerate()
        .map(|(index, value)| {
            (
                Arc::<str>::from(format!("s{index}")),
                Arc::new(StateObject {
                    type_identity: key(RING, "Slot"),
                    fields: BTreeMap::from([
                        (slot("ring"), box_value(Value::Reference(reference.clone()))),
                        (
                            slot("index"),
                            box_value(integer(i64::try_from(index).expect("an index"))),
                        ),
                        (slot("value"), box_value(integer(*value))),
                    ]),
                }),
            )
        })
        .collect();
    ModelState {
        populations: BTreeMap::from([
            (
                key(RING, "rings"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("r"),
                    Arc::new(StateObject {
                        type_identity: key(RING, "Ring"),
                        fields: ring_fields
                            .into_iter()
                            .map(|(key, value)| (key, box_value(value)))
                            .collect(),
                    }),
                )])),
            ),
            (key(RING, "slots"), Arc::new(slots)),
        ]),
        extents: Vec::new(),
    }
}

/// One ring of [`custom_state`].
pub struct RingSpec<'a> {
    /// The ring's key.
    pub key: &'a str,
    /// Its most-specific type, `Ring` or `SubRing`.
    pub type_name: &'a str,
    /// Its `head`.
    pub head: i64,
    /// Its `size`.
    pub size: i64,
    /// Its `next`, as the key and type name of the ring it references.
    pub next: Option<(&'a str, &'a str)>,
    /// Its `chain`, as the key and type name of each ring it references; read
    /// only by a variant whose `Ring` declares a `chain`.
    pub chain: &'a [(&'a str, &'a str)],
}

/// The concrete state with `rings` and the slots `slots`, each as (key, the
/// key of its ring, index, value).
pub fn custom_state(
    system: &ModelSystem<'_>,
    rings: &[RingSpec<'_>],
    slots: &[(&str, &str, i64, i64)],
) -> ModelState {
    let reference = |type_name: &str, key_text: &str| {
        Value::Reference(object_reference(system, &key(RING, type_name), key_text))
    };
    let ring_objects = rings
        .iter()
        .map(|ring| {
            let mut fields = BTreeMap::from([
                (key(RING, "Ring/head"), integer(ring.head)),
                (key(RING, "Ring/size"), integer(ring.size)),
            ]);
            if let Some((target, type_name)) = ring.next {
                fields.insert(key(RING, "Ring/next"), reference(type_name, target));
            }
            let chain_key = key(RING, "Ring/chain");
            let declared = system
                .fields_of(&key(RING, "Ring"))
                .and_then(|declared| declared.iter().find(|field| field.key == chain_key))
                .and_then(|field| match field.value_type.as_ref() {
                    filament_exact::ValueType::Collection(collection) => Some(collection.as_ref()),
                    _ => None,
                });
            if let Some(declared) = declared {
                let elements = ring
                    .chain
                    .iter()
                    .map(|(target, type_name)| reference(type_name, target))
                    .collect();
                fields.insert(chain_key, collection_value(declared, elements));
            }
            (
                Arc::<str>::from(ring.key),
                Arc::new(StateObject {
                    type_identity: key(RING, ring.type_name),
                    fields: fields
                        .into_iter()
                        .map(|(key, value)| (key, box_value(value)))
                        .collect(),
                }),
            )
        })
        .collect();
    let slot_objects = slots
        .iter()
        .map(|(slot, ring, index, value)| {
            let type_name = rings
                .iter()
                .find(|candidate| candidate.key == *ring)
                .map_or("Ring", |found| found.type_name);
            (
                Arc::<str>::from(*slot),
                Arc::new(StateObject {
                    type_identity: key(RING, "Slot"),
                    fields: BTreeMap::from([
                        (
                            key(RING, "Slot/ring"),
                            box_value(reference(type_name, ring)),
                        ),
                        (key(RING, "Slot/index"), box_value(integer(*index))),
                        (key(RING, "Slot/value"), box_value(integer(*value))),
                    ]),
                }),
            )
        })
        .collect();
    ModelState {
        populations: BTreeMap::from([
            (key(RING, "rings"), Arc::new(ring_objects)),
            (key(RING, "slots"), Arc::new(slot_objects)),
        ]),
        extents: Vec::new(),
    }
}

/// The ring buffer and queue packages of `tests/support/ring_queue.rs`, whose
/// abstract `Queue` declares every field FR-139 reads, with the refinement
/// that maps only the rows given: the systems of a mapping test, which has no
/// initial state.
pub struct MapWorld {
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
}

impl MapWorld {
    /// The world of `RingIsQueue` whose `Queue` object row holds `rows`.
    pub fn new(rows: &str) -> Self {
        Self::with_cell_rows(rows, "value = self.value;")
    }

    /// [`Self::new`] whose `Cell` object row holds `cell_rows`.
    pub fn with_cell_rows(rows: &str, cell_rows: &str) -> Self {
        let checked = ring_queue::checked(&ring_queue::ring_is_queue_over(rows, cell_rows));
        Self {
            package: CheckedPackage::link(checked.graph),
            packages: checked.packages,
            snapshots: BTreeMap::new(),
        }
    }

    /// The unit's one refinement.
    pub fn refinement(&self) -> fsl_replay::SourceRefinement<'_> {
        let [refinement] = self.package.checked().refinements() else {
            panic!("one refinement");
        };
        fsl_replay::SourceRefinement::new(
            refinement,
            &self.package.checker_record().refinement_facts()[0],
        )
    }

    fn system(
        &self,
        model: &str,
        universes: Vec<PopulationUniverse>,
        ctx: &mut EvalContext<'_>,
    ) -> ModelSystem<'_> {
        ModelSystem::over_model(
            ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
                packages: &self.packages,
                snapshots: &self.snapshots,
                initial: Vec::new(),
                universes,
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: ModelNormalizationLimits::default(),
                    observation: ObservationLimits::default(),
                    expansion: ExpansionLimits {
                        max_candidates: 1_000_000,
                    },
                    emit: fsl_package::EmitLimits::fixture(),
                },
            },
            model,
            ctx,
        )
        .expect("the system admits")
    }

    /// The abstract subject's system.
    pub fn abstract_system(&self, ctx: &mut EvalContext<'_>) -> ModelSystem<'_> {
        let keys = |names: &[&str]| names.iter().map(|name| (*name).to_owned()).collect();
        self.system(
            QUEUE,
            vec![
                PopulationUniverse {
                    population: key(QUEUE, "queues"),
                    keys: keys(&["r"]),
                },
                PopulationUniverse {
                    population: key(QUEUE, "cells"),
                    keys: keys(&["s0", "s1"]),
                },
            ],
            ctx,
        )
    }

    /// The concrete subject's system.
    pub fn concrete_system(&self, ctx: &mut EvalContext<'_>) -> ModelSystem<'_> {
        let keys = |names: &[&str]| names.iter().map(|name| (*name).to_owned()).collect();
        self.system(
            RING,
            vec![
                PopulationUniverse {
                    population: key(RING, "rings"),
                    keys: keys(&["r"]),
                },
                PopulationUniverse {
                    population: key(RING, "slots"),
                    keys: keys(&["s0", "s1"]),
                },
            ],
            ctx,
        )
    }
}

/// The `items` row of ADR-020 §8, for a [`MapWorld`] that adds rows of its
/// own.
#[allow(
    unused_imports,
    reason = "each test binary uses the part of the fixture it needs"
)]
pub(crate) use ring_queue::ITEMS;

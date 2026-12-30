// SPDX-License-Identifier: AGPL-3.0-or-later

use std::fmt::Write as _;

use fsl_bench::world::{Model, Operation};

use super::{Counterpart, Jugs, SEATS};

pub(super) fn model(counterpart: Counterpart) -> Model {
    let mut model = Model {
        package: format!("bench/{}", counterpart.label()),
        object: "System".to_owned(),
        population: "systems".to_owned(),
        symmetric: false,
        integers: Vec::new(),
        fields: Vec::new(),
        operations: Vec::new(),
        profiles: String::new(),
        body: String::new(),
        objects: vec![("system".to_owned(), Vec::new())],
        unrelated: 0,
    };
    let predicate = match counterpart.jugs() {
        Some(jugs) => water_jugs(&mut model, jugs),
        None => dining(&mut model),
    };
    let claim = counterpart.claim();
    writeln!(
        model.body,
        "possible {claim} using v over (system: M::System) {{ {predicate} }}"
    )
    .expect("writing to a String succeeds");
    model
}

fn field(model: &mut Model, name: String, domain: &str) {
    let type_ref = format!("ix://{}/{domain}", model.package);
    model.fields.push((name.clone(), type_ref));
    model.objects[0].1.push((name, 0));
}

fn action(model: &mut Model, name: &str, modifies: &[&str], expression: &str) {
    model.operations.push(Operation {
        name: name.to_owned(),
        parameters: Vec::new(),
        modifies: modifies.iter().map(|&field| field.to_owned()).collect(),
    });
    writeln!(
        model.body,
        "post Action{} using v on M::System::{name} {{ {expression} }}",
        model.operations.len()
    )
    .expect("writing to a String succeeds");
}

fn water_jugs(
    model: &mut Model,
    Jugs {
        small,
        large,
        target,
    }: Jugs,
) -> String {
    model.integers.extend([
        ("SmallAmount".to_owned(), 0, i64::from(small)),
        ("LargeAmount".to_owned(), 0, i64::from(large)),
    ]);
    for (name, suffix, domain, capacity) in [
        ("small", "Small", "SmallAmount", small),
        ("large", "Large", "LargeAmount", large),
    ] {
        field(model, name.to_owned(), domain);
        action(
            model,
            &format!("fill{suffix}"),
            &[name],
            &format!("pre(self.{name}) < {capacity} and self.{name} = {capacity}"),
        );
        action(
            model,
            &format!("empty{suffix}"),
            &[name],
            &format!("pre(self.{name}) > 0 and self.{name} = 0"),
        );
    }
    pour(model, "pourSmall", "small", "large", large);
    pour(model, "pourLarge", "large", "small", small);
    format!("system.large = {target}")
}

fn pour(model: &mut Model, name: &str, from: &str, to: &str, capacity: u8) {
    let source = format!("pre(self.{from})");
    let destination = format!("pre(self.{to})");
    let space = format!("({capacity} - {destination})");
    action(
        model,
        name,
        &[from, to],
        &format!(
            "{source} > 0 and {destination} < {capacity} and (\
             ({source} <= {space} and self.{from} = 0 and self.{to} = {destination} + {source}) or \
             ({source} > {space} and self.{from} = {source} - {space} and self.{to} = {capacity}))"
        ),
    );
}

fn dining(model: &mut Model) -> String {
    model
        .integers
        .extend([("Stage".to_owned(), 0, 2), ("Held".to_owned(), 0, 1)]);
    for seat in 0..SEATS {
        field(model, format!("stage{seat}"), "Stage");
        field(model, format!("fork{seat}"), "Held");
    }
    for seat in 0..SEATS {
        let stage = format!("stage{seat}");
        let left = format!("fork{seat}");
        let right = format!("fork{}", (seat + 1) % SEATS);
        action(
            model,
            &format!("takeLeft{seat}"),
            &[&stage, &left],
            &format!(
                "pre(self.{stage}) = 0 and pre(self.{left}) = 0 and self.{stage} = 1 and self.{left} = 1"
            ),
        );
        action(
            model,
            &format!("takeRight{seat}"),
            &[&stage, &right],
            &format!(
                "pre(self.{stage}) = 1 and pre(self.{right}) = 0 and self.{stage} = 2 and self.{right} = 1"
            ),
        );
        action(
            model,
            &format!("putBoth{seat}"),
            &[&stage, &left, &right],
            &format!(
                "pre(self.{stage}) = 2 and self.{stage} = 0 and self.{left} = 0 and self.{right} = 0"
            ),
        );
    }
    (0..SEATS)
        .map(|seat| format!("system.stage{seat} = 1"))
        .collect::<Vec<_>>()
        .join(" and ")
}

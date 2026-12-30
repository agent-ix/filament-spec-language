// SPDX-License-Identifier: AGPL-3.0-or-later
//! Materialize finite public-model inputs for the QSL-5114 scaling corpus.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use serde_json::{json, Map, Value};

#[derive(Clone, Copy, Debug)]
enum ValueKind {
    Integer(i64),
    Boolean(bool),
}

#[derive(Clone, Debug)]
struct Field {
    name: String,
    domain: String,
}

#[derive(Clone, Debug)]
struct Operation {
    name: String,
    parameters: Vec<(String, String)>,
    modifies: Vec<String>,
}

#[derive(Clone, Debug)]
struct Fixture {
    slug: String,
    object: String,
    claims: Vec<String>,
    source_module: String,
    source_config: String,
    fields: Vec<Field>,
    operations: Vec<Operation>,
    rules: String,
    roots: Vec<Vec<(String, ValueKind)>>,
}

fn scaled_fixtures() -> Result<Vec<Fixture>, String> {
    let mut fixtures = Vec::new();
    for disks in [8, 10, 12] {
        fixtures.push(hanoi(disks)?);
    }
    fixtures.push(die_hard(11, 17, 6)?);
    fixtures.push(die_hard(89, 144, 4)?);
    fixtures.push(coffee_can(64)?);
    fixtures.push(coffee_can(128)?);
    fixtures.push(token_ring(6, 5)?);
    fixtures.push(blocking_queue(6, 6, 2)?);
    fixtures.push(token_ring(3, 3)?);
    fixtures.push(blocking_queue(2, 2, 1)?);
    Ok(fixtures)
}

fn hanoi(disks: usize) -> Result<Fixture, String> {
    if disks < 1 {
        return Err("Hanoi requires at least one disk".into());
    }
    let slug = format!("hanoi-n{disks}");
    let package = format!("example/qsl-5114/scaled/{slug}");
    let mut fields = Vec::new();
    let mut operations = Vec::new();
    let mut rules = String::new();
    for disk in 0..disks {
        let field = format!("disk{disk}");
        fields.push(Field {
            name: field.clone(),
            domain: "Int[0, 2]".into(),
        });
        operations.push(Operation {
            name: format!("move{disk}"),
            parameters: vec![("destination".into(), "Int[0, 2]".into())],
            modifies: vec![field.clone()],
        });
        let mut guard = vec![
            format!("destination >= 0 and destination <= 2"),
            format!("self.{field} != destination"),
        ];
        for smaller in 0..disk {
            let smaller_field = format!("disk{smaller}");
            guard.push(format!("self.{smaller_field} != self.{field}"));
            guard.push(format!("self.{smaller_field} != destination"));
        }
        writeln!(
            rules,
            "pre Move{disk}Guard using v on M::Hanoi::move{disk} {{\n  {}\n}}",
            guard.join(" and ")
        )
        .map_err(|error| error.to_string())?;
        writeln!(
            rules,
            "post Move{disk} using v on M::Hanoi::move{disk} {{ self.{field} = destination }}"
        )
        .map_err(|error| error.to_string())?;
    }
    let invariant = fields
        .iter()
        .map(|field| format!("self.{} >= 0 and self.{} <= 2", field.name, field.name))
        .collect::<Vec<_>>()
        .join(" and ");
    writeln!(
        rules,
        "invariant HanoiInvariant using v on M::Hanoi at current {{\n  {invariant}\n}}"
    )
    .map_err(|error| error.to_string())?;
    Ok(Fixture {
        slug,
        object: "Hanoi".into(),
        claims: vec!["HanoiInvariant".into()],
        source_module: "Hanoi".into(),
        source_config: format!("CONSTANT N = {disks}\nSPECIFICATION Spec\nINVARIANT HanoiInvariant\n"),
        roots: vec![(0..disks).map(|disk| (format!("disk{disk}"), ValueKind::Integer(0))).collect()],
        fields,
        operations,
        rules: format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel M = \"{package}\";\n{rules}"),
    })
}

fn die_hard(small: u16, large: u16, target: u16) -> Result<Fixture, String> {
    if small == 0 || large == 0 || target == 0 || target > large || large > 255 {
        return Err(
            "Die Hard bounds require positive capacities, target <= large, and u8-sized capacities"
                .into(),
        );
    }
    let slug = format!("die-hard-{small}-{large}-target-{target}");
    let package = format!("example/qsl-5114/scaled/{slug}");
    let rules = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = \"{package}\";\n\
         pre FillSmallEnabled using v on M::System::fillSmall {{ self.small < {small} }}\n\
         post FillSmall using v on M::System::fillSmall {{ self.small = {small} and self.large = pre(self.large) }}\n\
         pre FillLargeEnabled using v on M::System::fillLarge {{ self.large < {large} }}\n\
         post FillLarge using v on M::System::fillLarge {{ self.large = {large} and self.small = pre(self.small) }}\n\
         pre EmptySmallEnabled using v on M::System::emptySmall {{ self.small > 0 }}\n\
         post EmptySmall using v on M::System::emptySmall {{ self.small = 0 and self.large = pre(self.large) }}\n\
         pre EmptyLargeEnabled using v on M::System::emptyLarge {{ self.large > 0 }}\n\
         post EmptyLarge using v on M::System::emptyLarge {{ self.large = 0 and self.small = pre(self.small) }}\n\
         pre SmallToLargeEnabled using v on M::System::pourSmall {{ self.small > 0 and self.large < {large} }}\n\
         post SmallToLarge using v on M::System::pourSmall {{\n\
           self.small + self.large = pre(self.small) + pre(self.large)\n\
             and (self.small = 0 or self.large = {large})\n\
         }}\n\
         pre LargeToSmallEnabled using v on M::System::pourLarge {{ self.large > 0 and self.small < {small} }}\n\
         post LargeToSmall using v on M::System::pourLarge {{\n\
           self.small + self.large = pre(self.small) + pre(self.large)\n\
             and (self.large = 0 or self.small = {small})\n\
         }}\n\
         invariant TypeOK using v on M::System at current {{\n\
           self.small >= 0 and self.small <= {small}\n\
             and self.large >= 0 and self.large <= {large}\n\
         }}\n"
    );
    Ok(Fixture {
        slug,
        object: "System".into(),
        claims: vec!["TypeOK".into()],
        source_module: "DieHardScaled".into(),
        source_config: format!(
            "CONSTANTS SmallCapacity = {small} LargeCapacity = {large} Target = {target}\nSPECIFICATION Spec\nINVARIANT TypeOK\n"
        ),
        fields: vec![
            Field { name: "small".into(), domain: format!("Int[0, {small}]") },
            Field { name: "large".into(), domain: format!("Int[0, {large}]") },
        ],
        operations: ["fillSmall", "fillLarge", "emptySmall", "emptyLarge", "pourSmall", "pourLarge"]
            .into_iter()
            .map(|name| Operation { name: name.into(), parameters: Vec::new(), modifies: vec!["small".into(), "large".into()] })
            .collect(),
        rules,
        roots: vec![vec![("small".into(), ValueKind::Integer(0)), ("large".into(), ValueKind::Integer(0))]],
    })
}

fn coffee_can(max_beans: usize) -> Result<Fixture, String> {
    if max_beans == 0 || max_beans > 256 {
        return Err("Coffee Can requires 1..=256 beans for this fixture generator".into());
    }
    let slug = format!("coffee-can-max-{max_beans}");
    let package = format!("example/qsl-5114/scaled/{slug}");
    let rules = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = \"{package}\";\n\
         pre BlackPairEnabled using v on M::Can::pickBlackPair {{ self.black >= 2 and self.black + self.white > 1 }}\n\
         post BlackPair using v on M::Can::pickBlackPair {{ self.black = pre(self.black) - 1 and self.white = pre(self.white) }}\n\
         pre WhitePairEnabled using v on M::Can::pickWhitePair {{ self.white >= 2 and self.black + self.white > 1 }}\n\
         post WhitePair using v on M::Can::pickWhitePair {{ self.black = pre(self.black) + 1 and self.white = pre(self.white) - 2 }}\n\
         pre MixedPairEnabled using v on M::Can::pickMixedPair {{ self.black >= 1 and self.white >= 1 }}\n\
         post MixedPair using v on M::Can::pickMixedPair {{ self.black = pre(self.black) - 1 and self.white = pre(self.white) }}\n\
         pre TerminationEnabled using v on M::Can::termination {{ self.black + self.white = 1 }}\n\
         post Termination using v on M::Can::termination {{ self.black = pre(self.black) and self.white = pre(self.white) }}\n\
         invariant TypeInvariant using v on M::Can at current {{\n\
           self.black >= 0 and self.black <= {max_beans}\n\
             and self.white >= 0 and self.white <= {max_beans}\n\
         }}\n"
    );
    let mut roots = Vec::new();
    for black in 0..=max_beans {
        for white in 0..=max_beans - black {
            if black + white == 0 {
                continue;
            }
            roots.push(vec![
                ("black".into(), ValueKind::Integer(black as i64)),
                ("white".into(), ValueKind::Integer(white as i64)),
            ]);
        }
    }
    Ok(Fixture {
        slug,
        object: "Can".into(),
        claims: vec!["TypeInvariant".into()],
        source_module: "CoffeeCan".into(),
        source_config: format!(
            "CONSTANT MaxBeanCount = {max_beans}\nSPECIFICATION Spec\nINVARIANT TypeInvariant\n"
        ),
        fields: vec![
            Field {
                name: "black".into(),
                domain: format!("Int[0, {max_beans}]"),
            },
            Field {
                name: "white".into(),
                domain: format!("Int[0, {max_beans}]"),
            },
        ],
        operations: [
            "pickBlackPair",
            "pickWhitePair",
            "pickMixedPair",
            "termination",
        ]
        .into_iter()
        .map(|name| Operation {
            name: name.into(),
            parameters: Vec::new(),
            modifies: vec!["black".into(), "white".into()],
        })
        .collect(),
        rules,
        roots,
    })
}

fn token_ring(nodes: usize, modulus: usize) -> Result<Fixture, String> {
    if nodes < 2 || modulus < 2 || nodes > modulus + 1 || modulus > 255 {
        return Err("EWD426 requires N >= 2, M >= 2, N <= M + 1, and M <= 255".into());
    }
    let slug = format!("token-ring-n{nodes}-m{modulus}");
    let package = format!("example/qsl-5114/scaled/{slug}");
    let mut fields = Vec::new();
    let mut operations = Vec::new();
    let mut rules = String::new();
    for node in 0..nodes {
        fields.push(Field {
            name: format!("c{node}"),
            domain: format!("Int[0, {}]", modulus - 1),
        });
        if node == 0 {
            operations.push(Operation {
                name: "createToken".into(),
                parameters: Vec::new(),
                modifies: vec!["c0".into()],
            });
            writeln!(
                rules,
                "pre CreateTokenEnabled using v on M::Ring::createToken {{ self.c0 = self.c{} }}",
                nodes - 1
            )
            .map_err(|error| error.to_string())?;
            writeln!(rules, "post CreateToken using v on M::Ring::createToken {{\n  (pre(self.c{}) = {} and self.c0 = 0) or (pre(self.c{}) < {} and self.c0 = pre(self.c{}) + 1)\n}}", nodes - 1, modulus - 1, nodes - 1, modulus - 1, nodes - 1)
                .map_err(|error| error.to_string())?;
        } else {
            let previous = node - 1;
            operations.push(Operation {
                name: format!("passToken{node}"),
                parameters: Vec::new(),
                modifies: vec![format!("c{node}")],
            });
            writeln!(rules, "pre PassToken{node}Enabled using v on M::Ring::passToken{node} {{ self.c{node} != self.c{previous} }}")
                .map_err(|error| error.to_string())?;
            writeln!(rules, "post PassToken{node} using v on M::Ring::passToken{node} {{ self.c{node} = pre(self.c{previous}) }}")
                .map_err(|error| error.to_string())?;
        }
    }
    let invariant = fields
        .iter()
        .map(|field| {
            format!(
                "self.{} >= 0 and self.{} < {modulus}",
                field.name, field.name
            )
        })
        .collect::<Vec<_>>()
        .join(" and ");
    writeln!(
        rules,
        "invariant TypeOK using v on M::Ring at current {{\n  {invariant}\n}}"
    )
    .map_err(|error| error.to_string())?;
    let roots = cartesian_roots(&fields, modulus)?;
    Ok(Fixture {
        slug,
        object: "Ring".into(),
        claims: vec!["TypeOK".into()],
        source_module: "TokenRing".into(),
        source_config: format!("CONSTANTS N = {nodes} M = {modulus}\nSPECIFICATION Spec\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n"),
        fields,
        operations,
        rules: format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel M = \"{package}\";\n{rules}"),
        roots,
    })
}

fn cartesian_roots(
    fields: &[Field],
    modulus: usize,
) -> Result<Vec<Vec<(String, ValueKind)>>, String> {
    let root_count = (0..fields.len())
        .try_fold(1usize, |count, _| count.checked_mul(modulus))
        .ok_or("TokenRing root count overflow")?;
    let mut roots = Vec::with_capacity(root_count);
    for ordinal in 0..root_count {
        let mut remaining = ordinal;
        let mut root = Vec::with_capacity(fields.len());
        for field in fields.iter().rev() {
            root.push((
                field.name.clone(),
                ValueKind::Integer((remaining % modulus) as i64),
            ));
            remaining /= modulus;
        }
        root.reverse();
        roots.push(root);
    }
    Ok(roots)
}

fn blocking_queue(producers: usize, consumers: usize, capacity: usize) -> Result<Fixture, String> {
    if producers < 1
        || consumers < 1
        || capacity < 1
        || capacity > 2
        || producers > 16
        || consumers > 16
    {
        return Err(
            "BlockingQueue fixture requires 1..=16 producers/consumers and capacity 1 or 2".into(),
        );
    }
    let slug = format!("blocking-queue-p{producers}-c{consumers}-cap{capacity}");
    let package = format!("example/qsl-5114/scaled/{slug}");
    let queue_states = all_queues(producers, capacity)?;
    let max_queue_code = i64::try_from(queue_states.len().saturating_sub(1))
        .map_err(|_| "queue encoding exceeds i64")?;
    let mut fields = vec![Field {
        name: "buffer".into(),
        domain: format!("Int[0, {}]", queue_states.len().saturating_sub(1)),
    }];
    for id in 1..=producers {
        let name = format!("p{id}Waiting");
        fields.push(Field {
            name: name.clone(),
            domain: "Boolean".into(),
        });
    }
    for id in 1..=consumers {
        let name = format!("c{id}Waiting");
        fields.push(Field {
            name: name.clone(),
            domain: "Boolean".into(),
        });
    }
    let operations = vec![
        Operation {
            name: "put".into(),
            parameters: vec![
                ("p".into(), format!("Int[1, {producers}]")),
                ("wake".into(), format!("Int[0, {consumers}]")),
            ],
            modifies: fields.iter().map(|field| field.name.clone()).collect(),
        },
        Operation {
            name: "get".into(),
            parameters: vec![
                ("c".into(), format!("Int[1, {consumers}]")),
                ("wake".into(), format!("Int[0, {producers}]")),
            ],
            modifies: fields.iter().map(|field| field.name.clone()).collect(),
        },
    ];
    let mut rules = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel M = \"{package}\";\n");
    let p_wait_guard = (1..=producers)
        .map(|id| format!("(p = {id} and not self.p{id}Waiting)"))
        .collect::<Vec<_>>()
        .join(" or ");
    let c_wait_guard = (1..=consumers)
        .map(|id| format!("(c = {id} and not self.c{id}Waiting)"))
        .collect::<Vec<_>>()
        .join(" or ");
    let mut put_pre = Vec::new();
    let mut put_post = Vec::new();
    let mut get_pre = Vec::new();
    let mut get_post = Vec::new();
    let queue_codes: BTreeMap<Vec<usize>, i64> = queue_states
        .iter()
        .enumerate()
        .map(|(code, queue)| {
            (
                queue.clone(),
                i64::try_from(code).expect("bounded queue state count fits i64"),
            )
        })
        .collect();
    for (queue, &code) in &queue_codes {
        let full = queue.len() == capacity;
        if full {
            put_pre.push(format!("(self.buffer = {code} and wake = 0)"));
            for p in 1..=producers {
                put_post.push((
                    format!("(pre(self.buffer) = {code} and p = {p} and wake = 0)"),
                    queue.clone(),
                    Some(p),
                    None,
                ));
            }
        } else {
            for wake in 0..=consumers {
                put_pre.push(format!(
                    "(self.buffer = {code} and {})",
                    wake_condition("c", wake, consumers)
                ));
                for p in 1..=producers {
                    put_post.push((
                        format!("(pre(self.buffer) = {code} and p = {p} and wake = {wake})"),
                        queue.iter().copied().chain(std::iter::once(p)).collect(),
                        None,
                        (wake > 0).then_some(wake),
                    ));
                }
            }
        }
        if queue.is_empty() {
            get_pre.push(format!("(self.buffer = {code} and wake = 0)"));
            for c in 1..=consumers {
                get_post.push((
                    format!("(pre(self.buffer) = {code} and c = {c} and wake = 0)"),
                    queue.clone(),
                    None,
                    Some(c),
                ));
            }
        } else {
            let after = queue[1..].to_vec();
            for wake in 0..=producers {
                get_pre.push(format!(
                    "(self.buffer = {code} and {})",
                    wake_condition("p", wake, producers)
                ));
                for c in 1..=consumers {
                    get_post.push((
                        format!("(pre(self.buffer) = {code} and c = {c} and wake = {wake})"),
                        after.clone(),
                        (wake > 0).then_some(wake),
                        None,
                    ));
                }
            }
        }
    }
    writeln!(
        rules,
        "pre PutEnabled using v on M::Queue::put {{ ({p_wait_guard}) and ({}) }}",
        put_pre.join(" or ")
    )
    .map_err(|e| e.to_string())?;
    let put_post_terms = put_post
        .iter()
        .map(|(guard, after, blocked_producer, woken_consumer)| {
            let code = queue_codes[after];
            let mut conditions = vec![format!("self.buffer = {code}")];
            for p in 1..=producers {
                conditions.push(if blocked_producer == &Some(p) {
                    format!("self.p{p}Waiting = true")
                } else {
                    format!("self.p{p}Waiting = pre(self.p{p}Waiting)")
                });
            }
            for c in 1..=consumers {
                conditions.push(if woken_consumer == &Some(c) {
                    format!("not self.c{c}Waiting")
                } else {
                    format!("self.c{c}Waiting = pre(self.c{c}Waiting)")
                });
            }
            format!("({guard} and {})", conditions.join(" and "))
        })
        .collect::<Vec<_>>()
        .join(" or\n");
    writeln!(
        rules,
        "post Put using v on M::Queue::put {{\n  {put_post_terms}\n}}"
    )
    .map_err(|e| e.to_string())?;
    writeln!(
        rules,
        "pre GetEnabled using v on M::Queue::get {{ ({c_wait_guard}) and ({}) }}",
        get_pre.join(" or ")
    )
    .map_err(|e| e.to_string())?;
    let get_post_terms = get_post
        .iter()
        .map(|(guard, after, woken_producer, blocked_consumer)| {
            let code = queue_codes[after];
            let mut conditions = vec![format!("self.buffer = {code}")];
            for p in 1..=producers {
                conditions.push(if woken_producer == &Some(p) {
                    format!("not self.p{p}Waiting")
                } else {
                    format!("self.p{p}Waiting = pre(self.p{p}Waiting)")
                });
            }
            for c in 1..=consumers {
                conditions.push(if blocked_consumer == &Some(c) {
                    format!("self.c{c}Waiting = true")
                } else {
                    format!("self.c{c}Waiting = pre(self.c{c}Waiting)")
                });
            }
            format!("({guard} and {})", conditions.join(" and "))
        })
        .collect::<Vec<_>>()
        .join(" or\n");
    writeln!(
        rules,
        "post Get using v on M::Queue::get {{\n  {get_post_terms}\n}}"
    )
    .map_err(|e| e.to_string())?;
    writeln!(rules, "invariant TypeInv using v on M::Queue at current {{ self.buffer >= 0 and self.buffer <= {max_queue_code} }}").map_err(|e| e.to_string())?;
    let all_waiting = (1..=producers)
        .map(|p| format!("self.p{p}Waiting"))
        .chain((1..=consumers).map(|c| format!("self.c{c}Waiting")))
        .collect::<Vec<_>>()
        .join(" and ");
    writeln!(
        rules,
        "invariant Invariant using v on M::Queue at current {{ not ({all_waiting}) }}"
    )
    .map_err(|e| e.to_string())?;
    let mut root = vec![("buffer".into(), ValueKind::Integer(0))];
    for p in 1..=producers {
        root.push((format!("p{p}Waiting"), ValueKind::Boolean(false)));
    }
    for c in 1..=consumers {
        root.push((format!("c{c}Waiting"), ValueKind::Boolean(false)));
    }
    Ok(Fixture {
        slug,
        object: "Queue".into(),
        claims: vec!["Invariant".into(), "TypeInv".into()],
        source_module: "BlockingQueue".into(),
        source_config: format!("CONSTANTS\n  BufCapacity = {capacity}\n  Producers = {{{}}}\n  Consumers = {{{}}}\nSPECIFICATION FairSpec\nINVARIANTS Invariant TypeInv\n", (1..=producers).map(|p| format!("p{p}")).collect::<Vec<_>>().join(","), (1..=consumers).map(|c| format!("c{c}")).collect::<Vec<_>>().join(",")),
        fields,
        operations,
        rules,
        roots: vec![root],
    })
}

fn wake_condition(prefix: &str, wake: usize, count: usize) -> String {
    if wake == 0 {
        let mut conditions = vec!["wake = 0".to_owned()];
        conditions.extend((1..=count).map(|id| format!("not self.{prefix}{id}Waiting")));
        return conditions.join(" and ");
    }
    format!("wake = {wake} and self.{prefix}{wake}Waiting")
}

fn all_queues(producers: usize, capacity: usize) -> Result<Vec<Vec<usize>>, String> {
    let mut queues = vec![Vec::new()];
    let mut frontier = vec![Vec::new()];
    for _ in 0..capacity {
        let mut next = Vec::new();
        for queue in &frontier {
            for producer in 1..=producers {
                let mut extended = queue.clone();
                extended.push(producer);
                next.push(extended);
            }
        }
        queues.extend(next.iter().cloned());
        frontier = next;
    }
    Ok(queues)
}

fn domain_source(fixture: &Fixture) -> String {
    let package = format!("example/qsl-5114/scaled/{}", fixture.slug);
    let mut source = format!(
        "language \"ix:native\" edition \"1-draft\";\ndomain \"{package}\";\n\nobject {} {{\n",
        fixture.object
    );
    for field in &fixture.fields {
        let _ = writeln!(source, "  {}: {};", field.name, field.domain);
    }
    for operation in &fixture.operations {
        let parameters = operation
            .parameters
            .iter()
            .map(|(name, domain)| format!("{name}: {domain}"))
            .collect::<Vec<_>>()
            .join(", ");
        let modifies = operation
            .modifies
            .iter()
            .map(|name| format!("self.{name}"))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            source,
            "  operation {}({parameters}) modifies {modifies};",
            operation.name
        );
    }
    let _ = writeln!(source, "}}\npopulation systems: {};", fixture.object);
    source
}

fn snapshot(fixture: &Fixture, ordinal: usize, root: &[(String, ValueKind)]) -> Value {
    let package = format!("example/qsl-5114/scaled/{}", fixture.slug);
    let identity = format!("ix://{package}/initial-{ordinal:05}");
    let mut values = Map::new();
    for (name, value) in root {
        let value = match value {
            ValueKind::Integer(value) => json!({"integer": value.to_string()}),
            ValueKind::Boolean(value) => json!({"boolean": value}),
        };
        values.insert(name.clone(), value);
    }
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "example", "identity": identity},
        "model": {"identity": package},
        "observation": "current",
        "anchor": {"kind": "initialization", "name": format!("init-{ordinal:05}")},
        "populations": [{"population": format!("ix://{package}/systems"), "complete": true,
            "objects": [{"key": "system", "type": format!("ix://{package}/{}", fixture.object), "fields": values}]}]
    })
}

fn request(fixture: &Fixture) -> Value {
    let package = format!("example/qsl-5114/scaled/{}", fixture.slug);
    let roots = (0..fixture.roots.len())
        .map(|ordinal| {
            let identity = format!("ix://{package}/initial-{ordinal:05}");
            json!({"authority": "example", "identity": identity})
        })
        .collect::<Vec<_>>();
    let documents = (0..fixture.roots.len())
        .map(|ordinal| json!({"file": format!("initials/initial-{ordinal:05}.json")}))
        .collect::<Vec<_>>();
    json!({
        "format": "native-analyze/1",
        "request": {
            "program": {"source": {"file": "program.fsl", "authority": "example", "identity": format!("qsl-5114:{}:rules", fixture.slug), "document": "Rules", "formal_revision": 1}},
            "models": [{"format": "native-model-unit/1", "source": {"file": "model.fsl", "authority": "example", "identity": package, "document": "Domain", "formal_revision": 1}}],
            "documents": documents,
            "subject": {"initial_states": roots, "universes": roots},
            "items": fixture
                .claims
                .iter()
                .map(|claim| json!({"claim": claim}))
                .collect::<Vec<_>>()
        }
    })
}

fn write_fixture(root: &Path, fixture: &Fixture) -> Result<(), String> {
    let directory = root.join(&fixture.slug);
    std::fs::create_dir_all(directory.join("initials"))
        .map_err(|error| format!("create {}: {error}", directory.display()))?;
    write_text(&directory.join("model.fsl"), &domain_source(fixture))?;
    write_text(&directory.join("program.fsl"), &fixture.rules)?;
    write_text(
        &directory.join("tla-module.txt"),
        &format!("{}\n", fixture.source_module),
    )?;
    write_text(&directory.join("tla-config.cfg"), &fixture.source_config)?;
    write_text(
        &directory.join("analyze.json"),
        &serde_json::to_string_pretty(&request(fixture)).map_err(|error| error.to_string())?,
    )?;
    for (ordinal, root_state) in fixture.roots.iter().enumerate() {
        let path = directory
            .join("initials")
            .join(format!("initial-{ordinal:05}.json"));
        write_text(
            &path,
            &serde_json::to_string_pretty(&snapshot(fixture, ordinal, root_state))
                .map_err(|error| error.to_string())?,
        )?;
    }
    Ok(())
}

fn write_text(path: &Path, content: &str) -> Result<(), String> {
    std::fs::write(path, content).map_err(|error| format!("write {}: {error}", path.display()))
}

fn usage() -> ! {
    eprintln!("usage: fsl-bench-scale-corpus <output-dir>");
    std::process::exit(2);
}

fn main() {
    let mut arguments = std::env::args_os().skip(1);
    let Some(output) = arguments.next() else {
        usage()
    };
    if arguments.next().is_some() {
        usage()
    }
    let output = PathBuf::from(output);
    if let Err(error) = std::fs::create_dir_all(&output) {
        eprintln!("cannot create {}: {error}", output.display());
        std::process::exit(2);
    }
    let fixtures = scaled_fixtures().unwrap_or_else(|error| {
        eprintln!("invalid scaled corpus: {error}");
        std::process::exit(2);
    });
    for fixture in &fixtures {
        if let Err(error) = write_fixture(&output, fixture) {
            eprintln!("cannot write {}: {error}", fixture.slug);
            std::process::exit(2);
        }
    }
    println!(
        "generated {} finite input fixtures under {}",
        fixtures.len(),
        output.display()
    );
}

#[cfg(test)]
mod tests {
    use super::{all_queues, request, scaled_fixtures};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1098-AC-1")]
    fn scaled_corpus_has_the_requested_family_sizes_and_complete_initial_domains() {
        let fixtures = scaled_fixtures().expect("fixed corpus parameters are valid");
        assert_eq!(fixtures.len(), 11);
        assert_eq!(fixtures[0].roots.len(), 1);
        assert_eq!(fixtures[2].roots[0].len(), 12);
        assert_eq!(fixtures[5].roots.len(), 64 * 67 / 2);
        assert_eq!(fixtures[6].roots.len(), 128 * 131 / 2);
        assert_eq!(fixtures[7].roots.len(), 5usize.pow(6));
        assert_eq!(fixtures[8].roots.len(), 1);
        assert_eq!(fixtures[9].roots.len(), 3usize.pow(3));
        assert_eq!(fixtures[10].roots.len(), 1);
        assert_eq!(all_queues(6, 2).unwrap().len(), 1 + 6 + 36);
        assert!(fixtures[7].source_config.contains("N = 6 M = 5"));
        assert_eq!(fixtures[7].claims, ["TypeOK"]);
        assert_eq!(fixtures[8].claims, ["Invariant", "TypeInv"]);
        assert_eq!(fixtures[9].claims, ["TypeOK"]);
        assert_eq!(fixtures[10].claims, ["Invariant", "TypeInv"]);
        assert!(fixtures[5]
            .operations
            .iter()
            .any(|operation| operation.name == "termination"));
        assert!(fixtures[5].rules.contains("self.black + self.white = 1"));
        for (short, unique) in [
            ("BlackPair", "BlackPairEnabled"),
            ("WhitePair", "WhitePairEnabled"),
            ("MixedPair", "MixedPairEnabled"),
            ("Termination", "TerminationEnabled"),
        ] {
            assert!(!fixtures[5].rules.contains(&format!("pre {short} using")));
            assert!(fixtures[5]
                .rules
                .contains(&format!("pre {unique} using")));
        }
        assert_eq!(
            request(&fixtures[8])["request"]["items"]
                .as_array()
                .unwrap()
                .len(),
            2
        );
    }
}

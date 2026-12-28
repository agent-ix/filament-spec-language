// SPDX-License-Identifier: AGPL-3.0-or-later
//! The spec-consistency reading of FR-1051 (AC-9, AC-15): the requirement's
//! classes, trusted base, exception rows, routes and producer-built types,
//! compared with the check's data. Test code: nothing else reads the tables.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use super::{Extent, Policy};

/// The text of the section headed `heading`, up to the next heading.
fn section<'a>(text: &'a str, heading: &str) -> &'a str {
    let Some(start) = text.find(&format!("\n{heading}\n")) else {
        return "";
    };
    let body = &text[start + heading.len() + 2..];
    &body[..body.find("\n#").unwrap_or(body.len())]
}

/// The body rows of the section's table, as trimmed cells.
fn rows(section: &str) -> Vec<Vec<&str>> {
    section
        .lines()
        .map(str::trim_start)
        .filter(|line| line.starts_with('|'))
        .skip(2)
        .map(|line| line.trim_matches('|').split('|').map(str::trim).collect())
        .collect()
}

/// Every backtick-quoted name of `text`.
fn names(text: &str) -> BTreeSet<String> {
    text.split('`')
        .skip(1)
        .step_by(2)
        .map(str::to_owned)
        .collect()
}

/// `text` without its parentheses, which describe and do not narrow.
fn without_parentheses(text: &str) -> String {
    let mut depth = 0_u32;
    text.chars()
        .filter(|&character| {
            match character {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    return false;
                }
                _ => {}
            }
            depth == 0
        })
        .collect()
}

fn owned(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|item| (*item).to_owned()).collect()
}

fn compare(
    differences: &mut Vec<String>,
    subject: &str,
    spec: &BTreeSet<String>,
    data: &BTreeSet<String>,
) {
    for missing in spec.difference(data) {
        differences.push(format!(
            "{subject}: FR-1051 has {missing}, the data does not"
        ));
    }
    for extra in data.difference(spec) {
        differences.push(format!("{subject}: the data has {extra}, FR-1051 does not"));
    }
}

/// The route ids of a Routes cell: `R-3`, `R-1 to R-16` or `R-17, R-18`.
fn route_ids(cell: &str) -> Vec<String> {
    let number = |id: &str| {
        id.trim()
            .strip_prefix("R-")
            .and_then(|number| number.parse::<u32>().ok())
    };
    cell.split(',')
        .flat_map(|part| {
            let (first, last) = part.split_once(" to ").unwrap_or((part, part));
            match (number(first), number(last)) {
                (Some(first), Some(last)) => (first..=last).map(|id| format!("R-{id}")).collect(),
                _ => vec![format!("unreadable route cell {part}")],
            }
        })
        .collect()
}

#[implements("FR-1051-AC-9")]
fn class_differences(differences: &mut Vec<String>, text: &str, policy: &Policy) {
    let classes = &policy.classes;
    let mut checker = owned(classes.checker_files);
    for (file, item) in classes.checker_items {
        checker.insert((*file).to_owned());
        checker.insert((*item).to_owned());
    }
    checker.extend(owned(classes.checker_crates));
    let mut producer = owned(classes.producer_crates);
    producer.extend(owned(classes.producer_files));
    producer.extend(
        classes
            .producer_launchers
            .iter()
            .map(|(_, file)| (*file).to_owned()),
    );
    producer.extend(
        classes
            .by_file
            .iter()
            .map(|package| format!("{package}/src")),
    );
    let data = BTreeMap::from([
        ("Checker code", checker),
        ("Settling code", owned(classes.settling_files)),
        ("Trusted-base crates", owned(classes.trusted_crates)),
        ("Out of scope", owned(classes.out_of_scope_files)),
        ("Producer code", producer),
        ("Tools", owned(classes.tool_crates)),
    ]);
    let mut spec: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for row in rows(section(text, "### Classes of code")) {
        if let [class, members] = row.as_slice() {
            spec.insert(class, names(&without_parentheses(members)));
        }
    }
    let all: BTreeSet<&str> = spec.keys().chain(data.keys()).copied().collect();
    let empty = BTreeSet::new();
    for class in all {
        compare(
            differences,
            &format!("class \"{class}\""),
            spec.get(class).unwrap_or(&empty),
            data.get(class).unwrap_or(&empty),
        );
    }
}

#[implements("FR-1051-AC-9")]
fn base_differences(differences: &mut Vec<String>, text: &str, policy: &Policy) {
    for (id, heading, subject) in [
        (
            "B-9",
            "#### Native automaton state data (B-9)",
            "B-9 native automaton type items",
        ),
        (
            "B-12",
            "#### Native interface data (B-12)",
            "B-12 native interface type items",
        ),
        (
            "B-13",
            "#### Plan certificate evaluator types (B-13)",
            "B-13 plan certificate evaluator type items",
        ),
        (
            "B-14",
            "#### Moved model StateKey type (B-14)",
            "B-14 moved model StateKey type items",
        ),
        (
            "B-15",
            "#### Shared task-transition data (B-15)",
            "B-15 shared task-transition data type items",
        ),
        (
            "B-17",
            "#### Route context types (B-17)",
            "B-17 route context type items",
        ),
        (
            "B-18",
            "#### Checked proof intermediate representation types (B-18)",
            "B-18 checked proof intermediate representation type items",
        ),
    ] {
        let types = policy
            .base
            .iter()
            .find(|row| row.id == id)
            .map(|row| row.type_items)
            .unwrap_or_default();
        let rows = section(text, heading)
            .lines()
            .filter(|line| line.starts_with("- "))
            .collect::<Vec<_>>();
        let rows = if id == "B-12" {
            rows.into_iter()
                .chain(
                    section(text, "#### Plan certificate transport data (B-12)")
                        .lines()
                        .filter(|line| line.starts_with("- ")),
                )
                .collect::<Vec<_>>()
                .join("\n")
        } else {
            rows.join("\n")
        };
        compare(differences, subject, &names(&rows), &owned(types));
    }
    for (id, heading, subject) in [
        (
            "B-13",
            "#### Plan certificate evaluation functions (B-13)",
            "B-13 plan certificate evaluator function items",
        ),
        (
            "B-14",
            "#### Kernel data constructors (B-14)",
            "B-14 kernel data constructors",
        ),
        (
            "B-16",
            "#### Temporal profile vocabulary (B-16)",
            "B-16 temporal profile vocabulary",
        ),
        (
            "B-17",
            "#### Route context and stop operations (B-17)",
            "B-17 route context and stop operations",
        ),
        (
            "B-18",
            "#### Checked proof intermediate representation reads (B-18)",
            "B-18 checked proof intermediate representation function items",
        ),
        (
            "B-19",
            "#### Hybrid replay setting names (B-19)",
            "B-19 hybrid replay setting-name items",
        ),
    ] {
        let items = policy
            .base
            .iter()
            .find(|row| row.id == id)
            .map(|row| row.recorded)
            .unwrap_or_default();
        let listed = section(text, heading)
            .lines()
            .filter(|line| line.starts_with("- "))
            .flat_map(names)
            .collect();
        compare(differences, subject, &listed, &owned(items));
    }
    let mut seen = BTreeSet::new();
    for row in rows(section(text, "### Trusted base")) {
        let [id, _, modules, extent] = row.as_slice() else {
            continue;
        };
        let id = (*id).to_owned();
        seen.insert(id.clone());
        let Some(data) = policy.base.iter().find(|row| row.id == id) else {
            differences.push(format!("base row {id}: not in the data"));
            continue;
        };
        compare(
            differences,
            &format!("base row {id}"),
            &names(&without_parentheses(modules)),
            &owned(data.modules),
        );
        let stated = [
            ("whole crate", Extent::WholeCrate),
            ("module", Extent::Module),
            ("type items", Extent::TypeItems),
            ("the items the check's data records", Extent::Recorded),
            ("data items only", Extent::DataItems),
        ]
        .into_iter()
        .find(|(start, _)| extent.starts_with(start))
        .map(|(_, extent)| extent);
        if stated != Some(data.extent) {
            differences.push(format!(
                "base row {id}: extent \"{extent}\" is not the data's {:?}",
                data.extent
            ));
        }
        let excepted: BTreeSet<String> = extent
            .split_whitespace()
            .map(|word| word.trim_matches(','))
            .filter(|word| word.starts_with("S-"))
            .map(str::to_owned)
            .collect();
        compare(
            differences,
            &format!("base row {id} exceptions"),
            &excepted,
            &data
                .except
                .iter()
                .filter(|item| item.starts_with("S-"))
                .map(|item| (*item).to_owned())
                .collect(),
        );
        compare(
            differences,
            &format!("base row {id} producer files"),
            &names(extent)
                .into_iter()
                .filter(|item| item.contains('/'))
                .collect(),
            &data
                .except
                .iter()
                .filter(|item| item.contains('/'))
                .map(|item| (*item).to_owned())
                .collect(),
        );
    }
    for row in policy.base {
        if !seen.contains(row.id) {
            differences.push(format!("base row {}: not in FR-1051", row.id));
        }
    }
}

/// The names a concern with a `{a,b}` group stands for.
fn expansions(name: &str) -> Vec<String> {
    let group = name.split_once('{').and_then(|(before, rest)| {
        let (members, after) = rest.split_once('}')?;
        Some((before, members, after))
    });
    match group {
        Some((before, members, after)) => members
            .split(',')
            .map(|member| format!("{before}{member}{after}"))
            .collect(),
        None => vec![name.to_owned()],
    }
}

/// Whether `selector` covers no more than the concern `name` says: a file
/// ending in it, or a module path equal to or under it.
fn selects(name: &str, selector: &str) -> bool {
    expansions(name).iter().any(|name| {
        let separator = if selector.contains('/') { "/" } else { "::" };
        let within = format!("{separator}{selector}{separator}");
        selector == name
            || selector.ends_with(&format!("{separator}{name}"))
            || (separator == "::" && within.contains(&format!("::{name}::")))
    })
}

fn exception_differences(differences: &mut Vec<String>, text: &str, policy: &Policy) {
    let premise_paths = rows(section(
        text,
        "#### Retained earlier-settlement premise findings (O-10)",
    ))
    .into_iter()
    .filter_map(|row| {
        let [entry, taken, path] = row.as_slice() else {
            return None;
        };
        Some(format!(
            "{} {} through {}",
            entry.trim_matches('`'),
            taken.trim_matches('`'),
            path.trim_matches('`')
        ))
    })
    .collect();
    let recorded_paths = policy
        .entries
        .iter()
        .filter(|entry| entry.row == "O-10")
        .map(|entry| format!("{} {}", entry.item, entry.takes))
        .collect();
    compare(
        differences,
        "O-10 retained premise paths",
        &premise_paths,
        &recorded_paths,
    );
    let mut seen = BTreeSet::new();
    for row in rows(section(text, "### Recorded exceptions")) {
        let [id, rule, concerns, ..] = row.as_slice() else {
            continue;
        };
        seen.insert((*id).to_owned());
        let Some(data) = policy.exceptions.iter().find(|row| row.id == *id) else {
            differences.push(format!("exception row {id}: not in the data"));
            continue;
        };
        if *rule != data.rule.as_str() {
            differences.push(format!(
                "exception row {id}: rule \"{rule}\" is not the data's \"{}\"",
                data.rule.as_str()
            ));
        }
        for (name, selectors) in data.concerns {
            // S-9 names the loop-proof types of `protocol.rs` one by one.
            if *id == "S-9" && *name == "protocol.rs" {
                continue;
            }
            for selector in *selectors {
                if !selects(name, selector) {
                    differences.push(format!(
                        "exception row {id}: selector {selector} does not match the concern {name}"
                    ));
                }
            }
        }
        compare(
            differences,
            &format!("exception row {id}"),
            &names(concerns),
            &data
                .concerns
                .iter()
                .map(|(name, _)| (*name).to_owned())
                .collect(),
        );
    }
    for row in policy.exceptions {
        if !seen.contains(row.id) {
            differences.push(format!("exception row {}: not in FR-1051", row.id));
        }
    }
}

/// Compare the closed checked-settlement entry list independently of
/// unrelated certificate-route debt in the full requirement comparison.
#[implements("FR-1051-AC-9")]
pub(super) fn settlement_entry_differences(text: &str, policy: &Policy) -> Vec<String> {
    let mut differences = Vec::new();
    // Contract prose can quote operands. Only the entry column names a boundary.
    let entries = rows(section(text, "### Checked settlement entries"))
        .iter()
        .flat_map(|row| names(row[0]))
        .collect();
    compare(
        &mut differences,
        "checked settlement entry",
        &entries,
        &owned(policy.settlement_entries),
    );
    differences
}

/// Every difference between FR-1051's text and `policy`.
pub(super) fn replay_decision_type_differences(text: &str, policy: &Policy) -> Vec<String> {
    let mut differences = Vec::new();
    compare(
        &mut differences,
        "replay decision type",
        &names(section(
            text,
            "### Replay decisions excluded from settlement inputs",
        )),
        &owned(policy.replay_decision_types),
    );
    differences
}

/// Every difference between FR-1051's text and `policy`.
#[implements("FR-1051-AC-9", "FR-1051-AC-20", "FR-1051-AC-22")]
pub(super) fn differences(text: &str, policy: &Policy) -> Vec<String> {
    let mut differences = Vec::new();
    differences.extend(settlement_entry_differences(text, policy));
    differences.extend(replay_decision_type_differences(text, policy));
    class_differences(&mut differences, text, policy);
    base_differences(&mut differences, text, policy);
    exception_differences(&mut differences, text, policy);
    // This section also contains preflight and entry tables. Only the
    // canonical-owner table declares rules, with their defining crate.
    let parity = section(text, "### Route parity and admission");
    let owner_table = parity
        .find("| Rule | Canonical owner |")
        .map(|start| parity[start..].split("\n\n").next().unwrap_or_default())
        .unwrap_or_default();
    let mut rule_owners = BTreeSet::new();
    let mut seen_rules = BTreeSet::new();
    for row in rows(owner_table) {
        let [id, owner, _] = row.as_slice() else {
            differences.push(format!("malformed route rule row: {row:?}"));
            continue;
        };
        if !seen_rules.insert(*id) {
            differences.push(format!("route rule {id}: duplicate owner row"));
        }
        // Count before deduplication so a repeated path also fails.
        let path = owner.strip_prefix('`').and_then(|cell| cell.split_once('`'));
        match path {
            Some((name, "" | " (B-12)")) if !name.trim().is_empty() => {
                rule_owners.insert(format!("{id}:{name}"));
            }
            _ => differences.push(format!("route rule {id}: expected exactly one owner")),
        }
    }
    let recorded: BTreeSet<String> = policy
        .route_rules
        .iter()
        .map(|rule| format!("{}:{}", rule.id, rule.owner))
        .collect();
    compare(
        &mut differences,
        "route rule owner",
        &rule_owners,
        &recorded,
    );
    let routes: BTreeSet<String> = rows(section(text, "### Routes"))
        .iter()
        .filter_map(|row| row.first())
        .flat_map(|cell| route_ids(cell))
        .collect();
    compare(&mut differences, "routes", &routes, &owned(policy.routes));
    let objects = section(text, "### No producer objects");
    let bullet = objects
        .split("\n- ")
        .find(|bullet| bullet.starts_with("A check entry SHALL NOT take"))
        .unwrap_or_default();
    let types: BTreeSet<String> = names(bullet)
        .into_iter()
        .filter(|name| name.starts_with(|c: char| c.is_ascii_uppercase()))
        .collect();
    compare(
        &mut differences,
        "producer-built types",
        &types,
        &owned(policy.producer_types),
    );
    differences
}

/// AC-15: ADR-028 CE-7 says the checker shares the concrete run alone, and
/// does not say that the product construction is shared with EN-1.
pub(super) fn ce_7_difference(adr: &str) -> Option<String> {
    let narrowed = adr
        .lines()
        .find(|line| line.starts_with("| CE-7 |"))
        .is_some_and(|line| {
            line.contains("checker shares is the concrete run alone")
                && !line.contains("product construction is shared with EN-1")
        });
    (!narrowed).then(|| {
        "ADR-028 CE-7 does not limit what the checker shares to the concrete run alone".to_owned()
    })
}

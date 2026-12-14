// SPDX-License-Identifier: AGPL-3.0-or-later
//! The root `Cargo.lock` holds one revision of each agent-ix git package
//! (QSL-4634), so a consumer that builds FSL inherits one revision of each.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// Git sources this check covers.
const AGENT_IX_GIT: &str = "git+https://github.com/agent-ix/";

/// Packages that today hold more than one revision through pins this repository
/// does not own alone. Each entry is the exact revision set, so a new revision
/// fails the check, and an entry that no longer holds two revisions fails as
/// stale: the list only shrinks.
const KNOWN_SPLITS: &[(&str, &[&str])] = &[
    // QSL-4637. FSL's `fsl-conformance` pins e8167ac7; filament-contract-ir ac524cd0
    // (`filament-contract-model`) pins ed348066.
    (
        "filament-verification-contracts",
        &[
            "e8167ac733a57bc01c90592b8afa41ceed8ca210",
            "ed348066f72daa4ab05582b7ee71fafa4c59fb77",
        ],
    ),
    // QSL-4638. FSL's `fsl-eval` dev-dependency pins 4cd56e1c; `filament-semantic-value`
    // 39fdb64c brings its own 39fdb64c.
    (
        "fsv-failing-allocator",
        &[
            "39fdb64c5bac78ab8833d646c97ebc1ba77cd1c3",
            "4cd56e1cca7f5ecdf72bbb17e48737b458c3313f",
        ],
    ),
    // QSL-4639. FSL pins tag v0.1.2; quire-rs pins branch main; filament-core-data
    // pins tag v0.1.1.
    (
        "ix-trace-rs",
        &[
            "2ce4ebf47f726b9d76388220545cd0abda8a5cfb",
            "4d2747f82a155a2d4cdae060f1f29b2c6a3bf206",
            "e29cc07f70394ff018884d12406c1e150bded5f4",
        ],
    ),
];

/// Every agent-ix git package in `lock` with the full sources it is locked
/// at. Cargo keys a git package by its whole source (reference and commit),
/// so one commit spelled two ways is two packages.
fn agent_ix_sources(lock: &str) -> BTreeMap<String, BTreeSet<String>> {
    let lock: toml::Table = lock.parse().expect("Cargo.lock is TOML");
    let mut sources: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let packages = lock
        .get("package")
        .and_then(toml::Value::as_array)
        .expect("Cargo.lock has a package array");
    for package in packages {
        let Some(source) = package.get("source").and_then(toml::Value::as_str) else {
            continue;
        };
        if !source.starts_with(AGENT_IX_GIT) {
            continue;
        }
        let name = package
            .get("name")
            .and_then(toml::Value::as_str)
            .expect("a locked package has a name");
        sources
            .entry(name.to_owned())
            .or_default()
            .insert(source.to_owned());
    }
    sources
}

/// The commit a locked git source names.
fn commit(source: &str) -> &str {
    source
        .rsplit_once('#')
        .expect("a locked git source ends in #<commit>")
        .1
}

/// One message per package locked under more than one source, other than
/// the exact commit sets in `known` (one source per commit), and one per
/// `known` entry the lock no longer matches.
fn split_revisions(lock: &str, known: &[(&str, &[&str])]) -> Vec<String> {
    let sources = agent_ix_sources(lock);
    let mut revisions: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut problems = Vec::new();
    for (name, spellings) in &sources {
        let commits: BTreeSet<&str> = spellings.iter().map(|source| commit(source)).collect();
        if spellings.len() > commits.len() {
            let listed: Vec<&str> = spellings.iter().map(String::as_str).collect();
            problems.push(format!(
                "{name} is locked under {} sources for {} commit(s): {}",
                spellings.len(),
                commits.len(),
                listed.join(", ")
            ));
        }
        revisions.insert(name, commits);
    }
    for (name, commits) in &revisions {
        if commits.len() < 2 {
            continue;
        }
        let expected = known
            .iter()
            .find(|(known_name, _)| known_name == name)
            .map(|(_, known_commits)| known_commits.iter().copied().collect::<BTreeSet<_>>());
        if expected.as_ref() != Some(commits) {
            let listed: Vec<&str> = commits.iter().copied().collect();
            problems.push(format!(
                "{name} is locked at {} revisions: {}",
                listed.len(),
                listed.join(", ")
            ));
        }
    }
    for (name, known_commits) in known {
        let still_split = revisions
            .get(name)
            .is_some_and(|commits| commits.len() >= 2);
        if !still_split {
            problems.push(format!(
                "{name} no longer holds the {} revisions listed for it; remove its entry",
                known_commits.len()
            ));
        }
    }
    problems
}

#[test]
fn the_workspace_lock_holds_one_revision_of_each_agent_ix_git_package() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lock = std::fs::read_to_string(root.join("Cargo.lock")).expect("the workspace lock");
    let problems = split_revisions(&lock, KNOWN_SPLITS);
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// Adverse control: two revisions of one agent-ix package fail, naming the
/// package and both commits; a non-agent-ix git package is out of scope.
#[test]
fn a_lock_with_two_revisions_of_an_agent_ix_package_fails() {
    let lock = r#"
version = 4

[[package]]
name = "quire-rs"
version = "0.64.1"
source = "git+https://github.com/agent-ix/quire-rs?rev=1ee3800e7c5fab09aa6de2c0a54d645bf7478099#1ee3800e7c5fab09aa6de2c0a54d645bf7478099"

[[package]]
name = "quire-rs"
version = "0.67.1"
source = "git+https://github.com/agent-ix/quire-rs?rev=222970fb32c7aaed30296240b0d907293953272e#222970fb32c7aaed30296240b0d907293953272e"

[[package]]
name = "elsewhere"
version = "0.1.0"
source = "git+https://github.com/example/elsewhere?rev=a#aaaa"

[[package]]
name = "elsewhere"
version = "0.2.0"
source = "git+https://github.com/example/elsewhere?rev=b#bbbb"
"#;
    assert_eq!(
        split_revisions(lock, &[]),
        vec!["quire-rs is locked at 2 revisions: \
             1ee3800e7c5fab09aa6de2c0a54d645bf7478099, \
             222970fb32c7aaed30296240b0d907293953272e"
            .to_owned()]
    );
    let one = lock.replace(
        "1ee3800e7c5fab09aa6de2c0a54d645bf7478099",
        "222970fb32c7aaed30296240b0d907293953272e",
    );
    assert!(split_revisions(&one, &[]).is_empty());
    assert_eq!(
        split_revisions(&one, &[("quire-rs", &["a", "b"])]),
        vec!["quire-rs no longer holds the 2 revisions listed for it; remove its entry".to_owned()]
    );
    // A known split whose commit set changed fails, naming the new set.
    assert_eq!(
        split_revisions(
            lock,
            &[(
                "quire-rs",
                &[
                    "1ee3800e7c5fab09aa6de2c0a54d645bf7478099",
                    "0000000000000000000000000000000000000000"
                ]
            )]
        ),
        vec!["quire-rs is locked at 2 revisions: \
             1ee3800e7c5fab09aa6de2c0a54d645bf7478099, \
             222970fb32c7aaed30296240b0d907293953272e"
            .to_owned()]
    );
}

/// Adverse control: one commit locked under two references (a tag and a
/// branch) is two packages to Cargo, so it fails too.
#[test]
fn one_commit_under_two_references_fails() {
    let lock = r#"
version = 4

[[package]]
name = "ix-trace-rs"
version = "0.1.2"
source = "git+https://github.com/agent-ix/ix-trace-rs?tag=v0.1.2#e29cc07f70394ff018884d12406c1e150bded5f4"

[[package]]
name = "ix-trace-rs"
version = "0.1.2"
source = "git+https://github.com/agent-ix/ix-trace-rs?branch=main#e29cc07f70394ff018884d12406c1e150bded5f4"
"#;
    assert_eq!(
        split_revisions(lock, &[]),
        vec!["ix-trace-rs is locked under 2 sources for 1 commit(s): \
             git+https://github.com/agent-ix/ix-trace-rs?branch=main#e29cc07f70394ff018884d12406c1e150bded5f4, \
             git+https://github.com/agent-ix/ix-trace-rs?tag=v0.1.2#e29cc07f70394ff018884d12406c1e150bded5f4"
            .to_owned()]
    );
}

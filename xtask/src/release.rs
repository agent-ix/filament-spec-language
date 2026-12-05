// SPDX-License-Identifier: AGPL-3.0-or-later
//! NFR-018 release tag checks and creation.

use std::path::Path;
use std::process::{Command, Output, Stdio};

use ix_trace_rs::implements;

use crate::{clean_clone, Outcome};

/// The `git` binary could not be started.
#[derive(Debug, thiserror::Error)]
#[error("cannot launch git: {0}")]
struct GitLaunchError(std::io::Error);

/// A release revision could not be resolved to a commit.
#[derive(Debug, thiserror::Error)]
enum ReleaseError {
    #[error("cannot resolve tag {tag}: {source}")]
    TagLookup { tag: String, source: GitLaunchError },
    #[error("tag {0} does not exist")]
    TagMissing(String),
    #[error("tag {0} resolved to no commit")]
    TagEmpty(String),
    #[error("cannot resolve {revision}: {source}")]
    RevisionLookup {
        revision: String,
        source: GitLaunchError,
    },
    #[error("cannot resolve {revision}: {stderr}")]
    RevisionRejected { revision: String, stderr: String },
    #[error("{0} resolved to no commit")]
    RevisionEmpty(String),
}

/// Check a release tag by running the clean-clone build and source steps at its
/// commit. The documented examples step is skipped because examples change
/// between releases.
#[implements("NFR-018-AC-1", "NFR-018-AC-2")]
pub fn release_check(workspace_root: &Path, tag: &str) -> Outcome {
    release_check_with(workspace_root, tag, |repository, commit| {
        clean_clone::run_at(repository.as_os_str(), commit, false)
    })
}

#[implements("NFR-018-AC-1", "NFR-018-AC-2")]
fn release_check_with<F>(workspace_root: &Path, tag: &str, clean_clone: F) -> Outcome
where
    F: FnOnce(&Path, &str) -> Outcome,
{
    let commit = match resolve_tag(workspace_root, tag) {
        Ok(commit) => commit,
        Err(error) => {
            return Outcome {
                stdout: format!("release-check: {error}; clone not started\n"),
                code: 2,
            };
        }
    };
    let mut outcome = clean_clone(workspace_root, &commit);
    outcome.stdout = format!("release-check tag {tag} at {commit}\n{}", outcome.stdout);
    outcome
}

/// Run the clean-clone gate at HEAD, then create an annotated release tag only
/// if the checked commit is still HEAD and the gate passed.
#[implements("NFR-018-AC-3")]
pub fn tag_release(workspace_root: &Path, tag: &str) -> Outcome {
    tag_release_with(workspace_root, tag, |repository, commit| {
        clean_clone::run_at(repository.as_os_str(), commit, true)
    })
}

#[implements("NFR-018-AC-3")]
fn tag_release_with<F>(workspace_root: &Path, tag: &str, clean_clone: F) -> Outcome
where
    F: FnOnce(&Path, &str) -> Outcome,
{
    let tag_ref = format!("refs/tags/{tag}");
    let valid = matches!(
        git(workspace_root, &["check-ref-format", &tag_ref]),
        Ok(output) if output.status.success()
    );
    if !valid {
        return failed(
            2,
            format!("tag-release: invalid tag name {tag:?}; no tag created"),
        );
    }
    match git(
        workspace_root,
        &["show-ref", "--verify", "--quiet", &tag_ref],
    ) {
        Ok(output) if output.status.success() => {
            return failed(
                2,
                format!("tag-release: tag {tag} already exists; no tag created"),
            );
        }
        Err(error) => return failed(2, format!("tag-release: {error}; no tag created")),
        _ => {}
    }
    let commit = match resolve_commit(workspace_root, "HEAD") {
        Ok(commit) => commit,
        Err(error) => return failed(2, format!("tag-release: {error}; no tag created")),
    };
    let mut outcome = clean_clone(workspace_root, &commit);
    if outcome.code != 0 {
        outcome.stdout = format!(
            "tag-release {tag} at {commit}: clean-clone gate failed; no tag created\n{}",
            outcome.stdout
        );
        return outcome;
    }
    match resolve_commit(workspace_root, "HEAD") {
        Ok(current) if current == commit => {}
        Ok(current) => {
            outcome.stdout = format!(
                "tag-release {tag}: HEAD changed from {commit} to {current}; no tag created\n{}",
                outcome.stdout
            );
            outcome.code = 1;
            return outcome;
        }
        Err(error) => {
            outcome.stdout = format!(
                "tag-release {tag}: {error}; no tag created\n{}",
                outcome.stdout
            );
            outcome.code = 1;
            return outcome;
        }
    }
    let message = format!("Release {tag}");
    match git(
        workspace_root,
        &["tag", "--annotate", "--message", &message, tag, &commit],
    ) {
        Ok(output) if output.status.success() => {
            outcome.stdout = format!(
                "tag-release {tag} at {commit}: annotated tag created\n{}",
                outcome.stdout
            );
            outcome
        }
        Ok(output) => failed(
            1,
            format!(
                "tag-release: git tag exited {}: {}; gate passed but tag was not created\n{}",
                output.status,
                String::from_utf8_lossy(&output.stderr).trim(),
                outcome.stdout
            ),
        ),
        Err(error) => failed(
            1,
            format!(
                "tag-release: {error}; gate passed but tag was not created\n{}",
                outcome.stdout
            ),
        ),
    }
}

#[implements("NFR-018-AC-1", "NFR-018-AC-2")]
fn resolve_tag(repository: &Path, tag: &str) -> Result<String, ReleaseError> {
    let tag_ref = format!("refs/tags/{tag}^{{commit}}");
    let output = git(
        repository,
        &["rev-parse", "--verify", "--end-of-options", &tag_ref],
    )
    .map_err(|source| ReleaseError::TagLookup {
        tag: tag.to_owned(),
        source,
    })?;
    if !output.status.success() {
        return Err(ReleaseError::TagMissing(tag.to_owned()));
    }
    let commit = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    if commit.is_empty() {
        return Err(ReleaseError::TagEmpty(tag.to_owned()));
    }
    Ok(commit)
}

#[implements("NFR-018-AC-3")]
fn resolve_commit(repository: &Path, revision: &str) -> Result<String, ReleaseError> {
    let revision = format!("{revision}^{{commit}}");
    let output = git(
        repository,
        &["rev-parse", "--verify", "--end-of-options", &revision],
    )
    .map_err(|source| ReleaseError::RevisionLookup {
        revision: revision.clone(),
        source,
    })?;
    if !output.status.success() {
        return Err(ReleaseError::RevisionRejected {
            revision,
            stderr: String::from_utf8_lossy(&output.stderr).trim().to_owned(),
        });
    }
    let commit = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    if commit.is_empty() {
        return Err(ReleaseError::RevisionEmpty(revision));
    }
    Ok(commit)
}

#[implements("NFR-018-AC-1", "NFR-018-AC-2", "NFR-018-AC-3")]
fn git(repository: &Path, arguments: &[&str]) -> Result<Output, GitLaunchError> {
    Command::new("git")
        .arg("-C")
        .arg(repository)
        .args(arguments)
        .stdin(Stdio::null())
        .output()
        .map_err(GitLaunchError)
}

#[implements("NFR-018-AC-1", "NFR-018-AC-2", "NFR-018-AC-3")]
fn failed(code: u8, message: String) -> Outcome {
    Outcome {
        stdout: format!("{message}\n"),
        code,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::ffi::OsString;
    use std::path::PathBuf;

    const BASE_MANIFEST: &str =
        "[package]\nname = \"release-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";
    const BASE_LOCK: &str =
        "version = 4\n\n[[package]]\nname = \"release-fixture\"\nversion = \"0.1.0\"\n";

    fn scratch_repo(root: &Path, manifest: &str, lock: &str) -> PathBuf {
        let repository = root.join("repo");
        std::fs::create_dir_all(repository.join("src")).expect("repository source");
        std::fs::write(repository.join("Cargo.toml"), manifest).expect("manifest");
        std::fs::write(repository.join("Cargo.lock"), lock).expect("lockfile");
        std::fs::write(repository.join("src/lib.rs"), "pub fn fixture() {}\n").expect("source");
        git_ok(&repository, &["init", "--quiet"]);
        commit_fixture(&repository);
        repository
    }

    fn commit_fixture(repository: &Path) {
        git_ok(repository, &["config", "user.name", "QSL test"]);
        git_ok(
            repository,
            &["config", "user.email", "qsl-test@example.invalid"],
        );
        git_ok(repository, &["add", "--all"]);
        git_ok(repository, &["commit", "--quiet", "-m", "fixture"]);
    }

    fn git_ok(repository: &Path, arguments: &[&str]) -> Output {
        let output = git(repository, arguments).expect("git fixture command");
        assert!(
            output.status.success(),
            "git {:?} failed: {}",
            arguments,
            String::from_utf8_lossy(&output.stderr)
        );
        output
    }

    fn tag(repository: &Path, name: &str) -> String {
        tag_at(repository, name, "HEAD")
    }

    fn tag_at(repository: &Path, name: &str, revision: &str) -> String {
        git_ok(
            repository,
            &["tag", "--annotate", "--message", "fixture", name, revision],
        );
        resolve_tag(repository, name).expect("tag commit")
    }

    fn workspace_repository() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask lives under the workspace root")
            .to_path_buf()
    }

    fn workspace_main_revision(repository: &Path) -> String {
        let output = git_ok(
            repository,
            &["rev-parse", "--verify", "refs/remotes/origin/main^{commit}"],
        );
        String::from_utf8_lossy(&output.stdout).trim().to_owned()
    }

    fn current_release_repository(root: &Path) -> (PathBuf, String) {
        let source = workspace_repository();
        let main_revision = workspace_main_revision(&source);
        let tags = git_ok(&source, &["tag", "--list", "v*", "--sort=-version:refname"]);
        if let Some(tag) = String::from_utf8_lossy(&tags.stdout)
            .lines()
            .map(str::trim)
            .find(|tag| !matches!(*tag, "v0.1.0" | "v0.2.0"))
        {
            return (source, tag.to_owned());
        }

        // Before the first non-retired release tag exists, NFR-018 defines the
        // current-release check at the scratch tag created by AC-3. Keep that
        // tag in a temporary clone, never in the working repository.
        let repository = root.join("current-release");
        let output = Command::new("git")
            .args([
                "clone",
                "--no-local",
                "--",
                source.to_str().unwrap(),
                repository.to_str().unwrap(),
            ])
            .stdin(Stdio::null())
            .output()
            .expect("clone current workspace for the scratch release tag");
        assert!(
            output.status.success(),
            "scratch release clone failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        git_ok(
            &repository,
            &["fetch", "--no-tags", "origin", &main_revision],
        );
        git_ok(&repository, &["config", "user.name", "QSL test"]);
        git_ok(
            &repository,
            &["config", "user.email", "qsl-test@example.invalid"],
        );
        let tag_name = "v2097.0.0";
        let commit = tag_at(&repository, tag_name, &main_revision);
        assert!(
            !commit.is_empty(),
            "scratch release tag resolves to a commit"
        );
        (repository, tag_name.to_owned())
    }

    fn assert_no_tag(repository: &Path, name: &str) {
        let tag_ref = format!("refs/tags/{name}");
        let output =
            git(repository, &["show-ref", "--verify", "--quiet", &tag_ref]).expect("git show-ref");
        assert!(!output.status.success(), "unexpected tag {tag_ref}");
    }

    const RELEASE_TEST_REPOSITORY_ENV: &str = "FSL_RELEASE_TEST_REPOSITORY";

    fn run_release_test_child(test_name: &str, repository: &Path, root: &Path) -> Output {
        let home = root.join("clean-home");
        let cargo_home = root.join("clean-cargo-home");
        std::fs::create_dir(&home).expect("clean HOME");
        std::fs::create_dir(&cargo_home).expect("clean CARGO_HOME");

        Command::new(std::env::current_exe().expect("release test binary"))
            .args(["--exact", test_name, "--ignored", "--nocapture"])
            .current_dir(repository)
            .env("HOME", &home)
            .env("CARGO_HOME", &cargo_home)
            .env("TMPDIR", root)
            .env(RELEASE_TEST_REPOSITORY_ENV, repository)
            .stdin(Stdio::null())
            .output()
            .expect("run release test with isolated Cargo and home directories")
    }

    fn release_test_repository() -> PathBuf {
        PathBuf::from(
            std::env::var_os(RELEASE_TEST_REPOSITORY_ENV)
                .expect("release test child repository path"),
        )
    }

    fn assert_clean_release_test_environment() {
        let home = PathBuf::from(std::env::var_os("HOME").expect("isolated HOME"));
        let cargo_home =
            PathBuf::from(std::env::var_os("CARGO_HOME").expect("isolated CARGO_HOME"));
        assert!(home.is_dir(), "isolated HOME must exist");
        assert!(cargo_home.is_dir(), "isolated CARGO_HOME must exist");
        for config in [
            home.join(".cargo/config"),
            home.join(".cargo/config.toml"),
            cargo_home.join("config"),
            cargo_home.join("config.toml"),
        ] {
            assert!(
                !config.exists(),
                "release test child must not inherit Cargo config at {}",
                config.display()
            );
        }
    }

    fn assert_child_test_passed(output: &Output, test_name: &str) {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let expected = format!("test {test_name} ... ok");
        assert!(
            stdout.lines().any(|line| line.trim() == expected),
            "child did not run the named test exactly: expected {expected:?}; stdout:\n{stdout}"
        );
    }

    #[test]
    #[trace("TC-1399", "NFR-018-AC-1")]
    fn release_check_builds_the_tagged_commit_without_running_examples() {
        let root = clean_clone::test_tempdir();
        let repository = scratch_repo(root.path(), BASE_MANIFEST, BASE_LOCK);
        tag(&repository, "v9.9.9");

        let output = run_release_test_child(
            "release::tests::release_check_runs_with_a_clean_home_child",
            &repository,
            root.path(),
        );

        assert!(
            output.status.success(),
            "release-check child failed:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert_child_test_passed(
            &output,
            "release::tests::release_check_runs_with_a_clean_home_child",
        );
    }

    #[test]
    #[ignore = "QSL-2097: scheduled release measurement; runs a fresh locked build of the current release"]
    #[trace("TC-1399", "NFR-018-M-1")]
    fn current_release_tag_has_no_failed_release_check_steps() {
        let root = clean_clone::test_tempdir();
        let (repository, tag) = current_release_repository(root.path());

        let outcome = release_check(&repository, &tag);

        assert_eq!(outcome.code, 0, "{}", outcome.stdout);
        for evidence in [
            "step 1 (clone and reject ambient Cargo configuration): passed",
            "step 2 (create empty Cargo home and target): passed",
            "step 3 (locked workspace build): passed",
            "step 4 (verify package sources): passed",
            "step 5 (documented examples): skipped for release check",
            "step 7 (temporary directory cleanup): passed",
        ] {
            assert!(
                outcome.stdout.contains(evidence),
                "missing {evidence}: {}",
                outcome.stdout
            );
        }
    }

    #[test]
    #[ignore = "launched by tests::release_check_builds_the_tagged_commit_without_running_examples"]
    #[trace("TC-1399", "NFR-018-AC-1")]
    fn release_check_runs_with_a_clean_home_child() {
        assert_clean_release_test_environment();
        let repository = release_test_repository();
        let commit = resolve_tag(&repository, "v9.9.9").expect("fixture tag commit");

        let outcome = release_check(&repository, "v9.9.9");

        assert_eq!(outcome.code, 0, "{}", outcome.stdout);
        assert!(outcome.stdout.contains(&commit), "{}", outcome.stdout);
        for evidence in [
            "step 1 (clone and reject ambient Cargo configuration): passed",
            "step 2 (create empty Cargo home and target): passed",
            "step 3 (locked workspace build): passed",
            "step 4 (verify package sources): passed",
            "step 5 (documented examples): skipped for release check",
            "step 7 (temporary directory cleanup): passed",
        ] {
            assert!(
                outcome.stdout.contains(evidence),
                "missing {evidence}: {}",
                outcome.stdout
            );
        }
    }

    #[test]
    #[trace("TC-1399", "NFR-018-AC-2")]
    fn missing_release_tag_refuses_without_starting_a_clone() {
        let root = clean_clone::test_tempdir();
        let repository = scratch_repo(root.path(), BASE_MANIFEST, BASE_LOCK);
        let clone_started = std::cell::Cell::new(false);

        let outcome = release_check_with(&repository, "v9.9.9", |_, _| {
            clone_started.set(true);
            Outcome {
                stdout: "unexpected clone\n".to_owned(),
                code: 0,
            }
        });

        assert_eq!(outcome.code, 2, "{}", outcome.stdout);
        assert!(
            outcome.stdout.contains("tag v9.9.9 does not exist"),
            "{}",
            outcome.stdout
        );
        assert!(
            outcome.stdout.contains("clone not started"),
            "{}",
            outcome.stdout
        );
        assert!(!clone_started.get(), "missing tag started a clean clone");
    }

    #[test]
    #[trace("TC-1399", "NFR-018-AC-2")]
    fn vanished_locked_revision_fails_at_the_tagged_commit() {
        let root = clean_clone::test_tempdir();
        let bare = root.path().join("dependency.git");
        let source = root.path().join("dependency-source");
        std::fs::create_dir_all(source.join("src")).expect("dependency source");
        git_ok(
            root.path(),
            &[
                "init",
                "--bare",
                "--initial-branch=main",
                bare.to_str().unwrap(),
            ],
        );
        std::fs::write(
            source.join("Cargo.toml"),
            "[package]\nname = \"vanishing-dependency\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .expect("dependency manifest");
        std::fs::write(source.join("src/lib.rs"), "pub fn fixture() {}\n")
            .expect("dependency source file");
        git_ok(&source, &["init", "--quiet"]);
        commit_fixture(&source);
        let revision = String::from_utf8_lossy(&git_ok(&source, &["rev-parse", "HEAD"]).stdout)
            .trim()
            .to_owned();
        git_ok(
            &source,
            &["remote", "add", "origin", bare.to_str().unwrap()],
        );
        git_ok(&source, &["push", "--quiet", "origin", "HEAD:main"]);
        let manifest = format!(
            "{BASE_MANIFEST}\n[dependencies]\nvanishing-dependency = {{ git = {:?}, rev = {:?} }}\n",
            format!("file://{}", bare.display()),
            revision
        );
        let repository = root.path().join("repo");
        std::fs::create_dir_all(repository.join("src")).expect("repository source");
        std::fs::write(repository.join("Cargo.toml"), manifest).expect("root manifest");
        std::fs::write(repository.join("src/lib.rs"), "pub fn fixture() {}\n")
            .expect("root source");
        git_ok(&repository, &["init", "--quiet"]);
        let cargo_home = root.path().join("cargo-home");
        std::fs::create_dir(&cargo_home).expect("fixture Cargo home");
        let lock = Command::new("cargo")
            .args(["generate-lockfile"])
            .current_dir(&repository)
            .env("CARGO_HOME", &cargo_home)
            .stdin(Stdio::null())
            .output()
            .expect("generate dependency lockfile");
        assert!(
            lock.status.success(),
            "cargo generate-lockfile failed: {}",
            String::from_utf8_lossy(&lock.stderr)
        );
        commit_fixture(&repository);
        tag(&repository, "v9.9.9");
        git_ok(&bare, &["update-ref", "-d", "refs/heads/main"]);
        git_ok(&bare, &["reflog", "expire", "--expire=now", "--all"]);
        git_ok(&bare, &["gc", "--prune=now"]);

        let outcome = release_check_with(&repository, "v9.9.9", |repository, commit| {
            let temp = clean_clone::test_tempdir();
            clean_clone::run_at_in_for_test(repository.as_os_str(), commit, false, temp.path())
        });

        assert_eq!(outcome.code, 1, "{}", outcome.stdout);
        assert!(
            outcome
                .stdout
                .contains("first failing step: 3 (locked workspace build)"),
            "{}",
            outcome.stdout
        );
        assert!(
            outcome.stdout.contains("vanishing-dependency"),
            "{}",
            outcome.stdout
        );
        assert!(outcome.stdout.contains(&revision), "{}", outcome.stdout);
    }

    #[test]
    #[trace("TC-1399", "NFR-018-AC-3", "NFR-018-M-2")]
    fn failed_clean_clone_gate_does_not_create_a_release_tag() {
        let root = clean_clone::test_tempdir();
        let outside = root.path().join("outside");
        std::fs::create_dir_all(outside.join("src")).expect("path dependency");
        std::fs::write(
            outside.join("Cargo.toml"),
            "[package]\nname = \"missing-lock-dependency\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .expect("dependency manifest");
        std::fs::write(outside.join("src/lib.rs"), "pub fn fixture() {}\n")
            .expect("dependency source");
        let manifest = format!(
            "{BASE_MANIFEST}\n[dependencies]\nmissing-lock-dependency = {{ path = {:?} }}\n",
            outside.display()
        );
        let repository = scratch_repo(root.path(), &manifest, BASE_LOCK);

        let outcome = tag_release_with(&repository, "v9.9.9", |repository, commit| {
            let temp = clean_clone::test_tempdir();
            clean_clone::run_at_in_for_test(repository.as_os_str(), commit, true, temp.path())
        });

        assert_ne!(outcome.code, 0, "{}", outcome.stdout);
        assert!(outcome.stdout.contains("--locked"), "{}", outcome.stdout);
        assert!(
            outcome.stdout.contains("no tag created"),
            "{}",
            outcome.stdout
        );
        assert_no_tag(&repository, "v9.9.9");
    }

    #[test]
    #[trace("TC-1399", "NFR-018-AC-3")]
    fn production_tag_release_runs_full_gate_before_creating_annotated_tag() {
        let root = clean_clone::test_tempdir();
        let repository = scratch_repo(root.path(), BASE_MANIFEST, BASE_LOCK);
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask workspace parent");
        let model = workspace_root.join("examples/switch-transition/switch.semantic-ir.json");
        let source = workspace_root.join("examples/switch-transition/switch.native");
        let mut package_bytes = Vec::new();
        let arguments = [
            OsString::from("--package-name"),
            OsString::from("switch"),
            OsString::from("--model"),
            model.clone().into_os_string(),
            source.into_os_string(),
        ];
        fsl_command::emit_checked_v2::run(&arguments, &mut package_bytes)
            .expect("emit switch package fixture");
        add_documented_example_fixtures(&repository, &model, &package_bytes);
        git_ok(&repository, &["add", "--all"]);
        git_ok(
            &repository,
            &["commit", "--quiet", "-m", "documented example fixtures"],
        );
        let expected = resolve_commit(&repository, "HEAD").expect("fixture commit");

        let output = run_release_test_child(
            "release::tests::tag_release_runs_with_a_clean_home_child",
            &repository,
            root.path(),
        );

        assert!(
            output.status.success(),
            "tag-release child failed:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert_child_test_passed(
            &output,
            "release::tests::tag_release_runs_with_a_clean_home_child",
        );
        let tag_object = git_ok(&repository, &["cat-file", "-t", "refs/tags/v9.9.9"]);
        assert_eq!(String::from_utf8_lossy(&tag_object.stdout).trim(), "tag");
        let target = resolve_tag(&repository, "v9.9.9").expect("release tag target");
        assert_eq!(target, expected);
    }

    #[test]
    #[ignore = "launched by tests::production_tag_release_runs_full_gate_before_creating_annotated_tag"]
    #[trace("TC-1399", "NFR-018-AC-3")]
    fn tag_release_runs_with_a_clean_home_child() {
        assert_clean_release_test_environment();
        let repository = release_test_repository();
        let expected = resolve_commit(&repository, "HEAD").expect("fixture commit");

        let outcome = tag_release(&repository, "v9.9.9");

        assert_eq!(outcome.code, 0, "{}", outcome.stdout);
        assert!(
            outcome
                .stdout
                .contains("step 5 (run documented examples): passed"),
            "full NFR-017 example step did not pass: {}",
            outcome.stdout
        );
        assert!(
            outcome
                .stdout
                .contains("step 7 (temporary directory cleanup): passed"),
            "full NFR-017 cleanup step did not pass: {}",
            outcome.stdout
        );
        assert!(
            outcome.stdout.contains("annotated tag created"),
            "{}",
            outcome.stdout
        );
        let target = resolve_tag(&repository, "v9.9.9").expect("release tag target");
        assert_eq!(target, expected);
    }

    fn add_documented_example_fixtures(repository: &Path, model: &Path, package: &[u8]) {
        let model_target = repository.join("examples/switch-transition/switch.semantic-ir.json");
        std::fs::create_dir_all(model_target.parent().expect("model parent"))
            .expect("switch model directory");
        std::fs::copy(model, &model_target).expect("copy switch model");

        let config_example = repository.join("examples/config_version_fixtures.rs");
        std::fs::write(
            config_example,
            r#"fn main() {
    let root = std::env::args_os().nth(1).expect("output directory");
    for case in ["healthy-parent", "violating-parent", "dangling-parent", "incomplete-population", "cycle"] {
        std::fs::create_dir_all(std::path::Path::new(&root).join(case)).expect("case directory");
    }
}
"#,
        )
        .expect("config fixture example");

        let request_script = repository.join("examples/config-version/requests.sh");
        std::fs::create_dir_all(request_script.parent().expect("requests parent"))
            .expect("requests directory");
        std::fs::write(
            &request_script,
            "#!/bin/sh\nset -eu\nprintf '{}\\n' > \"$1/run.json\"\nprintf '{}\\n' > \"$1/compile.json\"\n",
        )
        .expect("requests fixture");

        let package_fixture = repository.join("examples/checked-package.json");
        std::fs::write(&package_fixture, package).expect("checked package fixture");
        std::fs::write(
            repository.join("examples/emit_checked_v2.rs"),
            "fn main() { print!(\"{}\", include_str!(\"checked-package.json\")); }\n",
        )
        .expect("emit fixture example");
        std::fs::create_dir_all(repository.join("tests")).expect("tests directory");
        std::fs::write(
            repository.join("tests/it.rs"),
            "#[test]\nfn walkthrough_requests_reproduce_the_documented_exit_codes() {}\n",
        )
        .expect("walkthrough test fixture");
    }

    #[test]
    fn release_errors_display_the_text_the_string_errors_carried() {
        let launch = || GitLaunchError(std::io::Error::other("boom"));
        assert_eq!(
            ReleaseError::TagLookup {
                tag: "v1".into(),
                source: launch()
            }
            .to_string(),
            "cannot resolve tag v1: cannot launch git: boom"
        );
        assert_eq!(
            ReleaseError::TagMissing("v1".into()).to_string(),
            "tag v1 does not exist"
        );
        assert_eq!(
            ReleaseError::TagEmpty("v1".into()).to_string(),
            "tag v1 resolved to no commit"
        );
        assert_eq!(
            ReleaseError::RevisionLookup {
                revision: "HEAD^{commit}".into(),
                source: launch()
            }
            .to_string(),
            "cannot resolve HEAD^{commit}: cannot launch git: boom"
        );
        assert_eq!(
            ReleaseError::RevisionRejected {
                revision: "HEAD^{commit}".into(),
                stderr: "bad".into()
            }
            .to_string(),
            "cannot resolve HEAD^{commit}: bad"
        );
        assert_eq!(
            ReleaseError::RevisionEmpty("HEAD^{commit}".into()).to_string(),
            "HEAD^{commit} resolved to no commit"
        );
    }
}

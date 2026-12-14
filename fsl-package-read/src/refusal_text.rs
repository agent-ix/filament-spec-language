// SPDX-License-Identifier: AGPL-3.0-or-later
//! Words for Contract IR's checked-package refusals, read stages and read
//! limits, so a message names what went wrong rather than printing those
//! types' `Debug` forms.

use filament_contract_model::{CheckedPackageLimit, CheckedPackageRefusal, PackageReadStage};

/// The serde spelling of a native refusal's cause, when it has one and that
/// spelling is a string.
pub fn checked_package_cause_spelling(refusal: &CheckedPackageRefusal) -> Option<String> {
    match serde_json::to_value(refusal.cause?) {
        Ok(serde_json::Value::String(spelling)) => Some(spelling),
        _ => None,
    }
}

/// What the native reader found wrong with the package, in words, followed by
/// the native cause spelling when it has one.
pub fn checked_package_refusal_text(
    refusal: &CheckedPackageRefusal,
    cause: Option<&str>,
) -> String {
    use filament_contract_model::CheckedPackageRefusalCode as Code;
    let mut reason = match refusal.code {
        Code::UnknownContractVersion => match refusal.contract_version.as_deref() {
            Some(version) => format!("the contract version `{version}` is not one this reader knows"),
            None => "the contract version is not one this reader knows".to_owned(),
        },
        Code::MalformedWire => "the package is not a readable checked-package document".to_owned(),
        Code::DuplicateMember => "an object repeats a member name".to_owned(),
        Code::UnknownMember => "an object carries a member the package format does not have".to_owned(),
        Code::NoncanonicalWire => {
            "the package bytes are not canonical JSON; write the package exactly as `fsl compile` wrote it".to_owned()
        }
        Code::UnknownRequiredCapability => "the package requires a capability this reader does not hold".to_owned(),
        Code::InvalidSemanticGraph => "a semantic graph identity, reference, form or source correspondence is invalid".to_owned(),
        Code::InvalidSourceMap => "the package's source map is invalid or incomplete".to_owned(),
        Code::UnsupportedNodeTag => "the package's semantic graph holds a node kind this reader does not know".to_owned(),
        Code::UnsupportedConstruct => "a relationship end asks for a traversal its bounds cannot express".to_owned(),
        Code::MissingDeclaration => "a frame entry names no declared dependency of its frame node".to_owned(),
        Code::InvalidModelBinding => "a frame entry names a declared dependency its member does not admit".to_owned(),
        Code::InvalidPackage => "a package member fails validation".to_owned(),
        Code::IllTyped => "an operation in the package is applied to a value of the wrong type".to_owned(),
        Code::AmbiguousDeclaration => "two declarations have one qualified name, or a model member name resolves to two members".to_owned(),
        Code::MissingImport => "a domain package the package selects was not supplied".to_owned(),
        Code::UnknownProfile => "a temporal clause names an unknown profile".to_owned(),
        Code::WrongSnapshot => "a decision reads a fact its owner does not observe".to_owned(),
        Code::InvalidTimedModel => "a schedulability task set violates its policy premises".to_owned(),
    };
    if let Some(cause) = cause {
        reason.push_str(&format!(" (cause {cause})"));
    }
    if let Some(pointer) = &refusal.document_pointer {
        reason.push_str(&format!(" at document member {}", pointer.as_str()));
    }
    reason
}

/// The word for a native package-read ceiling.
pub fn checked_package_limit_text(limit: CheckedPackageLimit) -> &'static str {
    use filament_contract_model::CheckedPackageLimit as Limit;
    match limit {
        Limit::Bytes => "bytes",
        Limit::Nodes => "nodes",
        Limit::Edges => "edges",
        Limit::Occurrences => "occurrences",
        Limit::Diagnostics => "diagnostics",
        Limit::Work => "work",
    }
}

/// The words for the native read stage a host allocation failed in.
pub fn package_read_stage_text(stage: PackageReadStage) -> &'static str {
    use filament_contract_model::PackageReadStage as Stage;
    match stage {
        Stage::Envelope => "bytes",
        Stage::Canonical => "canonical comparison",
        Stage::WireDecode => "wire decode",
        Stage::WireChecks => "wire checks",
        Stage::NodeIndex => "node index",
        Stage::Lock => "lock and dependencies",
        Stage::ModelDocument => "model document",
        Stage::Graph => "semantic graph",
        Stage::SourceMap => "source map",
        Stage::Equivalence => "equivalence occurrences",
        Stage::Extension => "extension regions",
        Stage::Capabilities => "capability report",
        Stage::Diagnostics => "diagnostics",
        Stage::OperationEffects => "operation effects",
        Stage::OperationBodies => "operation bodies",
        Stage::CheckedTermData => "checked term data",
        Stage::TypeInvariantForms => "type invariant forms",
        Stage::Retained => "retained structures",
    }
}

/// The word for the budget resource a budgeted read ran out of.
fn package_read_resource_text(
    resource: filament_contract_model::PackageReadResource,
) -> &'static str {
    use filament_contract_model::PackageReadResource as Resource;
    match resource {
        Resource::Work => "work",
        Resource::ReadStorage => "read storage",
    }
}

/// The document member a read stopped at, when it names one.
fn at_member(path: Option<&filament_contract_model::JsonPointer>) -> String {
    path.map_or_else(String::new, |pointer| {
        format!(" at document member {}", pointer.as_str())
    })
}

/// A read ceiling the reader reached before a conclusion, in words: the
/// ceiling, where it stopped, its bound and the count reached.
pub fn checked_package_incomplete_text(
    incomplete: &filament_contract_model::CheckedPackageIncomplete,
) -> String {
    format!(
        "the package read exhausted its {} limit{} (bound {}, consumed {})",
        checked_package_limit_text(incomplete.limit_kind),
        at_member(incomplete.path.as_ref()),
        incomplete.limit,
        incomplete.consumed
    )
}

/// A budgeted read that stopped at its first unpaid charge, in words: the
/// resource, where it stopped, the unpaid charge, the bound and the count
/// the charge would have reached.
pub fn checked_package_budget_incomplete_text(
    incomplete: &filament_contract_model::CheckedPackageBudgetIncomplete,
) -> String {
    format!(
        "the package read exhausted its {} budget{} at a charge of {} (bound {}, consumed {})",
        package_read_resource_text(incomplete.denied.resource),
        at_member(incomplete.path.as_ref()),
        incomplete.denied.amount,
        incomplete.limit,
        incomplete.consumed
    )
}

/// The input position a native charge was made at, in words.
fn native_join_source_text(source: filament_contract_model::NativeJoinLocusSource) -> String {
    use filament_contract_model::NativeJoinLocusSource as Source;
    match source {
        Source::Package => "the package-wide projection".to_owned(),
        Source::MonitorSeed(index) => format!("monitor seed {index}"),
        Source::ReachedRow(index) => format!("reached input row {index}"),
        Source::GraphNode(index) => format!("semantic graph node {index}"),
        Source::SelectedDeclaration(index) => format!("model declaration {index}"),
        Source::IdentityDeclaration(index) => format!("identity declaration row {index}"),
        Source::TupleRow(index) => format!("tuple row {index}"),
        Source::ModelTupleRow(index) => format!("model tuple row {index}"),
        Source::ModelUnionRow(index) => format!("model union row {index}"),
        Source::SourceUnitRow(index) => format!("source unit row {index}"),
        Source::AdapterRow(index) => format!("adapter row {index}"),
        Source::AuthorityRow => "the authority row".to_owned(),
        Source::PreparationSelection(index) => format!("selection comparison {index}"),
        Source::PreparationOutput(index) => format!("preparation output {index}"),
        Source::MonitorAuthority => "the monitor authority inspection".to_owned(),
        Source::PackageRead(stage, index) => format!(
            "the package read's {} stage, index {index}",
            package_read_stage_text(stage)
        ),
    }
}

/// The outcome a read was building when its budget ran out, in words.
fn pending_outcome_text(pending: filament_contract_model::CheckedPackagePendingOutcome) -> String {
    use filament_contract_model::CheckedPackagePendingOutcome as Pending;
    match pending {
        Pending::Refused(code) => match serde_json::to_value(code) {
            Ok(serde_json::Value::String(spelling)) => format!("a `{spelling}` refusal"),
            _ => "a refusal".to_owned(),
        },
        Pending::Incomplete(limit) => {
            format!(
                "an incomplete outcome at its {} limit",
                checked_package_limit_text(limit)
            )
        }
    }
}

/// A budgeted read whose budget could not pay for its own diagnostic, in
/// words: the resource, its bound, the unpaid charge, the native form and
/// input position of the charge, and the outcome being built, if any.
pub fn checked_package_read_exhausted_text(
    exhausted: &filament_contract_model::CheckedPackageReadExhausted,
) -> String {
    let mut text = format!(
        "the package read exhausted its {} budget (bound {}) at a charge of {} it could not pay, \
         in `{}` at {}",
        package_read_resource_text(exhausted.denied.resource),
        exhausted.configured_bound,
        exhausted.denied.amount,
        exhausted.locus.form,
        native_join_source_text(exhausted.locus.source)
    );
    if let Some(pending) = exhausted.pending {
        text.push_str(&format!(
            ", while building {}",
            pending_outcome_text(pending)
        ));
    }
    text
}

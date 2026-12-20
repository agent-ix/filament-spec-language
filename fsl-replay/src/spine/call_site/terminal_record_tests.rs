// SPDX-License-Identifier: AGPL-3.0-or-later
//! How a call-site refusal settles a terminal record.

use super::CallSiteRefusal;
use crate::proof_result::*;
use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::trace;

/// FR-121-AC-17 (ADR-013 C-09): a call-site refusal before any backend
/// run settles `Declined` with cause `InvalidInput` and its own code;
/// `CallSiteRefusal::Fault` settles `Failed`.
#[trace("TC-516", "FR-121-AC-17")]
#[test]
fn a_call_site_refusal_settles_declined_with_its_code_and_a_fault_failed() {
    use filament_semantic_value::catalog::InternalFault;
    use fsl_replay_base::test_support::fixture_identifier;
    use fsl_foundation::QualifiedName;

    let compile = CallSiteRefusal::Compile {
        code: Code::StaleDependency,
        message: "refused".to_owned(),
        cause: None,
        selection: None,
        region: None,
    };
    assert!(matches!(
        TerminalValue::from(&compile),
        TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            code: DeclineCode::Fsl(Code::StaleDependency),
        }
    ));
    let unknown = CallSiteRefusal::UnknownFunction {
        selection: QualifiedName::new(vec![fixture_identifier("f")]).unwrap(),
        package: fsl_semantics::library::LibraryName::new("fixture").unwrap(),
    };
    let settled = TerminalValue::from(&unknown);
    assert!(matches!(
        settled,
        TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            code: DeclineCode::Fsl(Code::MissingDeclaration),
        }
    ));
    assert_eq!(settled.category(), Category::Refusal);

    let fault = CallSiteRefusal::Fault(InternalFault::new("call_site", "broken"));
    assert!(matches!(TerminalValue::from(&fault), TerminalValue::Failed));
}

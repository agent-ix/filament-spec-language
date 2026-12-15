// SPDX-License-Identifier: AGPL-3.0-or-later
//! A provider receives the authored domain independently of enumeration support.
use super::*;
use filament_exact::{CollectionKind, CollectionType, ValueType};
use fsl_analyze::provider::ProviderVerdict;

#[derive(Clone, Copy, Debug)]
enum Domain {
    Sequence,
    Recursive,
}

impl ExternalProvider for Domain {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let [item] = request.items() else {
            panic!("expected only P");
        };
        let selection = request.induction_selection(item.index()).unwrap();
        let obligation = selection.obligation();
        let package: Value = serde_json::from_slice(request.package().bytes()).unwrap();
        let graph = fsl_replay::WireGraph::of_package_value(&package).unwrap();
        let declaration = |name: &str| {
            let node = package["semantic_graph"]["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .find(|n| n["declaration"]["qualified_name"] == json!([name]))
                .unwrap_or_else(|| panic!("missing declaration {name}"));
            graph.key_of_value(&node["node_id"]).unwrap()
        };
        assert_eq!(obligation.property(), &declaration("P"));
        assert_eq!(obligation.base(), &declaration("B"));
        assert_eq!(obligation.step(), &declaration("S"));
        assert_eq!(obligation.order(), &declaration("O"));
        let expected = match self {
            Self::Sequence => ValueType::collection(CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Integer,
                None,
            )),
            Self::Recursive => ValueType::Composite(declaration("Link")),
        };
        assert_eq!(obligation.domain(), &expected);
        Ok(vec![ProviderAnswer::new(
            item.index(),
            item.kind(),
            ProviderVerdict::Unknown,
        )
        .unwrap()])
    }
}

fn exercise_domain(domain: Domain) {
    let (declaration, ty) = match domain {
        Domain::Sequence => ("", "Sequence<Integer>"),
        Domain::Recursive => (
            "record Link { head: Int[0,9]; tail: Option<Link>; }",
            "Link",
        ),
    };
    let source = format!(
        "{declaration}
predicate P using values(n: {ty}): Boolean {{ 1 = 1 }}
predicate B using values(b: {ty}): Boolean {{ true }}
predicate S using values(x: {ty}, y: {ty}): Boolean {{ false }}
function O using values(x: {ty}): Integer pure {{ 0 }}
induction ByRank of P {{ base B; step S; order O; }}
"
    );
    let (case, inputs) = paths_for_source(&source, json!([{"claim":"P","kind":"value-validity"}]));
    for input in inputs {
        let refused = prove(&case, &input, vec![]);
        let record = &refused["items"][0]["record"];
        assert_eq!(record["result"], "unsupported", "{refused}");
        assert_eq!(record["diagnostic"]["detail"]["kind"], "induction");

        let routed = prove(&case, &input, vec![induction_engine(Box::new(domain))]);
        let record = &routed["items"][0]["record"];
        assert_eq!(record["backend"], BACKEND, "{routed}");
        assert_eq!(record["result"], "inconclusive", "{routed}");
    }
}

#[test]
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
fn unbounded_sequence_negotiates_induction_without_enumeration() {
    exercise_domain(Domain::Sequence);
}

#[test]
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
fn recursive_record_negotiates_induction_without_enumeration() {
    exercise_domain(Domain::Recursive);
}

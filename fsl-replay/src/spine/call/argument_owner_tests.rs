// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retained canonical forms belong to the native argument owner, not Value Drop.

use super::ReadArguments;
use ix_trace_rs::trace;
use serde_json::Value;
use std::collections::BTreeMap;

#[test]
#[trace("FR-356-AC-14")]
fn retained_canonical_arguments_release_on_success_and_later_refusal() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            for refuse in [false, true] {
                let result = (|| -> Result<(), &'static str> {
                    let mut form = Value::Bool(true);
                    for _ in 0..100_000 {
                        form = Value::Array(vec![form]);
                    }
                    let read = ReadArguments {
                        arguments: Vec::new(),
                        canonical: BTreeMap::from([("first".to_owned(), form)]),
                    };
                    let mut form = &read.canonical["first"];
                    let mut depth = 0;
                    while let Value::Array(children) = form {
                        assert_eq!(children.len(), 1);
                        form = &children[0];
                        depth += 1;
                    }
                    assert_eq!(depth, 100_000);
                    assert_eq!(form, &Value::Bool(true));
                    if refuse {
                        Err("later argument refused")
                    } else {
                        Ok(())
                    }
                })();
                assert_eq!(result.is_err(), refuse);
            }
        })
        .expect("small-stack worker starts")
        .join()
        .expect("the actual retained owner releases forms on both exits");
}

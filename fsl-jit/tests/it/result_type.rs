// SPDX-License-Identifier: AGPL-3.0-or-later
//! A function whose body proves a narrower integer range than its declared
//! result type still prepares and runs like the interpreter (QSL-4195).

use ix_trace_rs::trace;

use crate::common::{int, interpreted, jitted, package_of, prepare, unsupported_names, UNLIMITED};

#[trace("FR-560-AC-2")]
#[test]
fn body_range_inside_declared_result_range_prepares() {
    let package = package_of(
        "function constant using v(n: Int[0, 9]): Int[0, 9] pure { 3 }\n\
         function through using v(n: Int[0, 9]): Int[0, 9] pure { constant(n) }\n",
    );
    let prepared = prepare(&package, &["constant", "through"]);
    assert!(unsupported_names(&prepared).is_empty());
    let arguments = [int(4)];
    for name in ["constant", "through"] {
        let expected = interpreted(&package, name, &arguments, UNLIMITED);
        let actual = jitted(&prepared, name, &arguments, UNLIMITED);
        assert_eq!(actual.result, expected.result);
        assert_eq!(actual.charges, expected.charges);
    }
}

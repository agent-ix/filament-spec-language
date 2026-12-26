// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-032: one catalog of authored case inputs; expected results stay in tests.

#[derive(Clone, Copy)]
pub(crate) struct Row {
    pub key: &'static str,
    pub version: i64,
    pub parent: Option<&'static str>,
}

const ROOT: Row = Row {
    key: "root",
    version: 1,
    parent: None,
};
const CHILD: Row = Row {
    key: "child",
    version: 2,
    parent: Some("root"),
};
const HEALTHY: &[Row] = &[ROOT, CHILD];

#[derive(Clone, Copy)]
pub(crate) struct Clause {
    pub name: &'static str,
}

const PARENT: Clause = Clause {
    name: "ParentOrder",
};
const NO_CYCLE: Clause = Clause { name: "NoCycle" };
const SAME_IDENTITY: Clause = Clause {
    name: "SameIdentity",
};
const ADVANCES: Clause = Clause {
    name: "VersionAdvances",
};
const VALUE_LIMIT: Clause = Clause {
    name: "ValueLimitProbe",
};

#[derive(Clone, Copy)]
pub(crate) enum Input {
    Current {
        rows: &'static [Row],
        self_key: &'static str,
        other: Option<&'static str>,
    },
    Update {
        pre: &'static [Row],
        post: &'static [Row],
        result: bool,
    },
}

#[derive(Clone, Copy)]
pub(crate) struct CaseSpec {
    pub id: &'static str,
    pub clause: Clause,
    pub input: Input,
    pub complete: bool,
    pub include_model: bool,
    pub integer_bits: Option<u64>,
}

const PARENT_CASE: CaseSpec = CaseSpec {
    id: "healthy-parent",
    clause: PARENT,
    input: Input::Current {
        rows: HEALTHY,
        self_key: "child",
        other: None,
    },
    complete: true,
    include_model: true,
    integer_bits: None,
};

// Defining a case adds it to both the enum and generated list; the test oracle's
// exhaustive match must then be extended independently.
macro_rules! cases {
    ($($name:ident => $spec:expr),+ $(,)?) => {
        /// Explicit authored scenarios; expected results live in the integration test.
        #[derive(Clone, Copy, Debug)]
        pub enum Case { $(#[doc = "One case of the catalog."] $name),+ }

        /// Every declared case, in deterministic generation order.
        pub const CASES: &[Case] = &[$(Case::$name),+];

        impl Case {
            pub(crate) fn spec(self) -> CaseSpec {
                match self { $(Self::$name => $spec),+ }
            }

            /// Stable case-specific identity and output directory.
            pub fn id(self) -> &'static str { self.spec().id }
        }
    };
}

cases! {
    Healthy => PARENT_CASE,
    Violating => CaseSpec {
        id: "violating-parent",
        input: Input::Current {
            rows: &[Row { version: 3, ..ROOT }, CHILD], self_key: "child", other: None,
        },
        ..PARENT_CASE
    },
    Absent => CaseSpec {
        id: "absent-parent",
        input: Input::Current { rows: &[ROOT], self_key: "root", other: None },
        ..PARENT_CASE
    },
    Cycle => CaseSpec {
        id: "cycle", clause: NO_CYCLE,
        input: Input::Current {
            rows: &[Row { parent: Some("child"), ..ROOT }, CHILD],
            self_key: "child", other: None,
        },
        ..PARENT_CASE
    },
    SelfLoop => CaseSpec {
        id: "self-loop", clause: NO_CYCLE,
        input: Input::Current {
            rows: &[Row { parent: Some("child"), ..CHILD }], self_key: "child", other: None,
        },
        ..PARENT_CASE
    },
    Distinct => CaseSpec {
        id: "distinct-identities", clause: SAME_IDENTITY,
        input: Input::Current {
            rows: &[Row { version: 2, ..ROOT }, Row { parent: None, ..CHILD }],
            self_key: "child", other: Some("root"),
        },
        ..PARENT_CASE
    },
    Dangling => CaseSpec {
        id: "dangling-parent",
        input: Input::Current {
            rows: &[ROOT, Row { parent: Some("missing"), ..CHILD }],
            self_key: "child", other: None,
        },
        ..PARENT_CASE
    },
    Incomplete => CaseSpec {
        id: "incomplete-population", complete: false,
        input: Input::Current {
            rows: &[ROOT, Row { parent: Some("missing"), ..CHILD }],
            self_key: "child", other: None,
        },
        ..PARENT_CASE
    },
    MissingModel => CaseSpec { id: "missing-model", include_model: false, ..PARENT_CASE },
    ValueLimit => CaseSpec {
        id: "value-limit-stop",
        clause: VALUE_LIMIT,
        input: Input::Current {
            rows: &[ROOT],
            self_key: "root",
            other: None,
        },
        // The generic integer function keeps static range analysis unbounded;
        // its 65535 + 1 result exceeds this 16-bit runtime value limit. The
        // model's Int[0, 1000] declaration still fits during compilation.
        integer_bits: Some(16),
        ..PARENT_CASE
    },
    Unchanged => CaseSpec {
        id: "unchanged-version", clause: ADVANCES,
        input: Input::Update { pre: HEALTHY, post: HEALTHY, result: false },
        ..PARENT_CASE
    },
    Advanced => CaseSpec {
        id: "advanced-version", clause: ADVANCES,
        input: Input::Update { pre: HEALTHY, post: &[ROOT, Row { version: 3, ..CHILD }], result: true },
        ..PARENT_CASE
    },
    Changed => CaseSpec {
        id: "changed-version", clause: ADVANCES,
        input: Input::Update { pre: HEALTHY, post: &[ROOT, Row { version: 4, ..CHILD }], result: true },
        ..PARENT_CASE
    },
    ForbiddenParent => CaseSpec {
        id: "forbidden-parent-change", clause: ADVANCES,
        input: Input::Update { pre: HEALTHY, post: &[ROOT, Row { parent: None, ..CHILD }], result: true },
        ..PARENT_CASE
    },
    // FR-108's FSpec FR-180-AC-4 boundary cases: 0, 1000 (in range) and
    // -1, 1001 (out of range) against ConfigVersion's own `Int[0, 1000]`
    // bound.
    BoundaryZero => CaseSpec {
        id: "boundary-zero",
        input: Input::Current {
            rows: &[Row { version: 0, ..ROOT }, Row { version: 1, ..CHILD }],
            self_key: "child", other: None,
        },
        ..PARENT_CASE
    },
    BoundaryMax => CaseSpec {
        id: "boundary-max",
        input: Input::Current {
            rows: &[Row { version: 999, ..ROOT }, Row { version: 1000, ..CHILD }],
            self_key: "child", other: None,
        },
        ..PARENT_CASE
    },
    BelowRange => CaseSpec {
        id: "below-range",
        input: Input::Current {
            rows: &[Row { version: -1, ..ROOT }, CHILD],
            self_key: "child", other: None,
        },
        ..PARENT_CASE
    },
    AboveRange => CaseSpec {
        id: "above-range",
        input: Input::Current {
            rows: &[ROOT, Row { version: 1001, ..CHILD }],
            self_key: "child", other: None,
        },
        ..PARENT_CASE
    },
}

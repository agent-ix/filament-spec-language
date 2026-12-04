# Exact remaining normative input deficit

The native query result has an implementation-layout dependency in its required usage.state_bytes member.

At selected observation 1e4c2d27729ca86d614c00e9961ffb6734f23855, src/authority/query.rs:1562 joined_state_bytes charges size_of::<Joined<'_>>() plus five original string/byte lengths for each member. At1582 participation_state_bytes charges size_of::<Participation>() plus those same lengths. Both charges accumulate into the externally observable native Usage and UsageWire.state_bytes; therefore these sizes influence complete native bytes, Evaluation::identity and output_bytes.

Neither Joined nor Participation declares repr(C) or an explicit wire/layout size. Their default Rust layout contains pointers, Identity, Vec and Boolean fields. The source/guide/raw constructor contracts do not declare a target ABI or native Rust type-layout oracle. The sizes cannot be replaced with normative logical constants on the evidence presently supplied.

The exact missing independent reference inputs are J = size_of::<authority::query::Joined<'_>>() and P = size_of::<authority::query::Participation>() for the intended qualification artifact target/compiler graph, established without observing product query Evaluation output. A target/compiler-specific independent ABI/layout proof can supply them; product output must not be copied as a golden. Merely knowing usize width does not specify default Rust struct layout across compiler implementations.

A direct expression for the unresolved field can nevertheless be independently proved. The five per-row lengths in both charge functions are: member identity 15 bytes (member:refund:N), record observation identity 75 bytes (sha256-jcs: plus64hex), effect kind36bytes (ix://agent-ix/commerce/type/Shipment), effect identity variable length, relationship identity21bytes (relationship:refund:N). The corresponding lengths must be counted from the actual ASCII raw strings and preserved preimages, not assumed from this prose; no numeric result is published here.

This deficit prevents completing every required native expected member under the current independent arithmetic evidence. It does not prevent authoring component Documents, whose own deterministic envelope algorithms do not depend on these native structure sizes. No count-only expected or fake all-zero usage is supplied.

---
id: TC-185
title: "The replay request carries O-26 and independent function identities"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-071
    type: verifies
---
# TC-185: The replay request carries O-26 and independent function identities

## Description

Verify that the typed replay request carries exactly the ADR-013 O-26
members (the O-25 packet plus the FR-070 envelope's state environment,
evaluation bounds, and S1-to-S4 stage limits), plus the conditional function
invocation and independently selected observation identities, and
that a construct → serialize → read round trip preserves the package
reference, replay members, byte provision and limits exactly. A wrong
implementation this test would catch: a request builder that fills a
missing stage limit with a hard-coded default instead of requiring it from
the proving run, so two requests built from different proving runs with
different stage limits would silently converge on the same request identity.
Scope: FR-071-AC-1, FR-071-AC-14, FR-071-AC-15, FR-071-AC-33.

## Test Procedure

1. Build a replay request from a packet and an envelope whose S1-to-S4
   stage limits differ from FSL's own compiled-in defaults.
2. Inspect the request type's public fields/accessors and confirm each maps
   to a named ADR-013 O-26 member, with none unaccounted for.
3. Serialize the request and read it back.
4. Compare every member (package reference, `ReplaySource`, `QualifiedName`,
   arguments keyed by parameter node id, profile selections, proof bounds
   and domains, trace position, `backend`, state environment, evaluation
   bounds, stage limits, byte provision) field by field against the values
   from step 1.
5. Build a second request identical to the first except for one stage
   limit, and confirm the two requests' identities (RFC 8785 encoding of
   the request-identity members) differ.
6. Build a request with the replay target `function`, one with
   `frame_operation` (`Config::ConfigVersion`, `attemptUpdate`) and one with
   `state_clause` (`VersionAdvances`), and round-trip each; then read the
   wire forms with no target, with both `function` and `frame_operation`,
   with both `function` and `state_clause`, and with the frame request carrying
   `arguments`, each once more with a byte-provision entry removed.
7. Round-trip a `function` request carrying its function's `declaration`
   occurrence key and one carrying an `expression` occurrence key at
   ordinal 1; read the same request with `occurrence_key` removed, then once
   more with a byte-provision entry removed.
8. Read a function `Witness` and `Input` source carrying the same four-label
   `source.invocation` and product `invocation`. Mutate each label to malformed
   shape, remove each reference in turn, and substitute a well-shaped product
   reference from another revision. Read a function `ClaimFree` source with
   only product `invocation`; confirm an added source invocation member is
   forbidden. Supply a well-shaped observation identity. For each
   `Witness` and `Input` request, supply an invocation document whose own
   `identity` contains only the source reference's `authority` and `identity`,
   and the document's `pre` snapshot matching the observation. Execute the
   request, then omit each document in turn. Separately add each revision
   label, both labels together, or an unrelated member to the invocation
   document's `identity`. Try an observation that differs from the snapshot.
   For each selected invocation and snapshot key, supply identical bytes
   through the source and document provisions. Then add trailing whitespace
   to just one copy and repeat with the two copies exchanged.
   Execute the `ClaimFree` request with the well-shaped observation.
   Confirm that analyzer and benchmark builders with no independent
   observation do not copy invocation labels into observation. Repeat the
   absent and forbidden-reference cases for frame-operation and state-clause
   targets.

## Expected Results

- Step 2 finds no request member outside the named O-26 set.
- The stage limits from step 1 are exactly the ones read back in step 4,
  not FSL's defaults.
- Every member from step 4 matches byte-for-byte.
- The two requests in step 5 have distinct identities.
- Step 6: all three round-trip with their one target unchanged; the reader
  refuses `invalid_runtime_input`/`missing-member` at `/replay`,
  `invalid_runtime_input`/`invalid-value` at `/replay/frame_operation`, the
  same at `/replay/state_clause`, and
  `invalid_runtime_input`/`unknown-member` at `/replay/arguments`, the same
  with the provision entry removed (FR-071-AC-14).
- Step 7: both round-trip with the key unchanged; the request without
  `occurrence_key` refuses `invalid_runtime_input`/`missing-member` at
  `/replay/occurrence_key`, the same with the provision entry removed
  (FR-071-AC-15).
- Step 8: function `Witness`/`Input` sources compare both exact invocation
  references before evaluation; missing and malformed values refuse at their
  respective source or product pointer, and a well-shaped mismatch refuses
  `invalid_runtime_input`/`invalid-value` at `/replay/invocation`.
  Matching documents admit the observation for both `Witness` and `Input`.
  Either missing document, or a `ClaimFree` source, gives `SourceUnavailable`.
  Extra invocation identity members or a mismatched observation give
  `Invalid`. Both causes refuse `invalid_runtime_input`/`invalid-value` at
  `/replay/observation` before recompilation or evaluation. Identical copies
  select one artifact. Different bytes for the same selected key refuse
  `identity_content_conflict`/`invalid-value` at `/replay/observation`
  in either order, even when the JSON values are equal. Analyzer and
  benchmark requests lacking an independent observation leave it absent
  and refuse at decode. A function `ClaimFree` request refuses its
  source invocation as `unknown-member`. Non-function requests carry neither
  invocation reference nor observation and refuse each as `unknown-member`.

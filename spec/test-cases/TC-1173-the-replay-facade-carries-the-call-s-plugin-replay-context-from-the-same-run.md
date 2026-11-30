---
id: TC-1173
title: "The replay facade carries the call's plugin replay context from the same run"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-404
    type: verifies
---
# TC-1173: The replay facade carries the call's plugin replay context from the same run

## Description

Verify that `run_with_replay_context` returns, with the outcome and members
of `run_with_requirements`, a replay context built from the same compile and
limits, that the context builds requests only for the call's own items and
only with the run's opaque token while carrying the package's identity and
version separately, and that a consumer obtains it through the `fsl_replay`
root alone. Scope: FR-404-AC-1 to FR-404-AC-11.

## Test Procedure

Test layer: integration tests in `fsl-replay/tests`, beside
`call_requirements_facade.rs` and `call_requirements_root_only.rs` (TC-1089).
The facade calls under test reach only the `fsl_replay` root. The independent
oracle (a `PluginReplayContext` built by `PluginReplayContext::new` from a
separate `parse`, `select`, `check` and `package` of the same inputs, and the
items `items_from_requirements` writes) is read through `fsl_replay::spine`
inside the test, as `call_requirements_facade.rs` reads the spine's graph;
consumer code does not. Fixtures R and R2 and the plugin `acme` are those of
FR-404. A replay request names its member by the run's opaque token and the
member's request index unless a step says otherwise; the request's
`package_id` remains the package identity and version.

1. Run `q` with `x = 3` over R under `CallerLimits::default()`; run
   `run_with_requirements` with `CallerLimits::default().spine` and
   `compile_package` over the same inputs and compare.
2. Build the oracle context over R. Call the run's `request` for `q`'s member
   and the oracle's `request` for that member's occurrence key, each with
   `x = 9`; compare; `replay` the run's request under
   `CallerLimits::default().replay` and settle it.
3. Run `r` with `x = 0` over R; build, replay and settle the request for its
   member with `x = 0`. Run `q` with `x = 3` under call accounting
   `work_units = 0` and build the request for its member with `x = 9`.
4. Call step 1's context's `request` with the run's token and `r`'s
   member's request index, and with request index 99; settle each refusal.
5. Run `q` with `x = 3` over R and over R2; verify the package identity and
   version are equal, the checked-package values differ, the run tokens
   differ and the members' occurrence keys are equal. Call R's context's
   `request` with R2's `q` member's replay pairing key and settle the refusal;
   build each run's request for its own `q` member.
6. Run `q` with `x = 3` over R under the FR-404-AC-6 `CallerLimits` and read
   the request's `stage_limits` and `accounting_limits`; run it under
   `s1.tokens` 1, and run `run_with_requirements` over the same inputs with
   `SpineLimits::default()`.
7. With two proof bounds at one `DomainKey`, call step 1's context's
   `request` with R2's `q` run token, with the run's token and `r`'s member's
   index, and with `q`'s member.
8. Run `nope`, `q` with a Boolean `x`, a source that does not parse, and a
   cancelled handle; run `run_with_requirements` over the same inputs with
   `CallerLimits::default().spine`.
9. In a root-only test (like `call_requirements_root_only.rs`), run step 1,
   build step 2's request and settle a step 4 refusal naming only `fsl_replay`
   root paths and `fsl_route::items_from_requirements`; run FR-060's T12-A
   rule over that test. Add ten `compile_fail` doctests, one for each
   FR-404-AC-9 case: a `CallReplayContext` struct literal,
   `CallReplayContext::new()`,
   `CallReplayContext::default()`,
   `serde_json::from_str::<CallReplayContext>("{}")`,
   a `ReplayRunToken` struct literal, `ReplayRunToken::new()`,
   `ReplayRunToken::default()`,
   `serde_json::from_str::<ReplayRunToken>("{}")`,
   `let _: &PluginReplayContext = &*context;` and
   `let _: &PluginReplayContext = context.as_ref();`.
10. Retain R's `q` replay pairing key from step 1, then drop that run's
    `CallReplayContext`. Start another run with identical inputs and submit
    the retained key to its context.
11. Through a test-only allocator injection seam, configure a bounded token
    domain containing one token. Run `q` over R once to consume it, then call
    `run_with_replay_context` again with valid inputs. The test allocator
    SHALL use the same non-reuse behavior as production and report exhaustion
    without issuing a previously used token.

Tag the tests `#[trace("TC-1173", "<AC id>")]`.

## Expected Results

1. Outcome `completed` `4`, one member; the context's `package_id` equals the
   result's; `package_id`, outcome and members equal `run_with_requirements`';
   the `package_id` equals `compile_package`'s.
2. The two requests are equal member by member; `package_id` is the run's,
   `selected_function` is `q`, `occurrence_key` is the member's; `replay`
   settles `inconclusive` with cause `Verdicts` (`violation`/`success`) and
   evaluated value `true`; the item settles `inconclusive` with cause `replay-parity`,
   naming `acme`.
3. `r` returns `undefined`, one member and a context; its request names `r`
   and the `process-provider` identity of the member's node and occurrence;
   it settles `refuted`, naming `acme`. The `work_units = 0` call is
   `incomplete` on `work_units`, and its request equals step 2's.
4. `NotACallItem` (`missing_declaration`/`missing-name`) with the index
   retained, twice, each settling `failed` naming `acme`.
5. The same package identity and version, different checked-package values,
   distinct run tokens and equal occurrence keys; `ForeignRun`
   (`invalid-request`) retaining both run tokens, with no request, settling
   `failed` naming `acme`; each own request carries its run's package identity
   and version and source identity.
6. `stage_limits` holds `s1.tokens` 200000 and `library.definitions` 9000;
   `accounting_limits` has `work_units` 5000; `s1.tokens` 1 refuses `Compile`
   at the S1 token limit with no context, while `run_with_requirements` with
   the default limits completes.
7. `ForeignRun` for R2's token; `NotACallItem` for the run's token with `r`'s
   member index; `DuplicateBoundKey`
   (`invalid_runtime_input`/`duplicate-member`).
8. `MissingDeclaration`, `WrongValueKind` at position 0, `Compile`,
   `Cancelled`, each equal to `run_with_requirements`' refusal, with no context
   and no members.
9. The root-only test compiles and passes; T12-A reports no call site; each
   of the ten doctests fails to compile.
10. The later run has a different token despite the identical inputs,
    package identity, checked-package value and request index. Its context
    returns `ForeignRun`, retains the old and current tokens, and builds no
    request for the retained key.
11. The second call returns `RunRefusal::RunTokenExhausted` with stage `call`,
    code `run-token-exhausted` and category `refusal`, before parsing or
    compiling; it returns no context or `CallRequirements`. The bounded
    allocator issues no duplicate token.

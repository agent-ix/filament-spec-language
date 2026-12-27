---
id: SR-474
title: "Risk and complexity review for QSL-4075 native explorer"
type: SpecReview
analysis: risk-complexity
scope: "FR-1070, NFR-147, ADR-046 and research-QSL-4075-packed-native-cpu-explorer.md"
review_set: subset
---
## Summary

Reviewer judgment: technical risk is high because generated state packing, search parity, and refusal completeness are novel and performance-sensitive. Volatility is medium: the FSL semantics are stable contracts, but the useful support subset and measured gain are unknown until prototyped.

### Review selection

- Scope: large (measured: one FR, one NFR, one ADR; novel compiler and engine boundary)
- Methods: base, failure-domain, integrity, dependency, risk-complexity, scope-boundary, ears-conformance
- Reason: the proposed technology and benefit are uncertain and need a risk-first implementation slice.
- Skipped: evidence: no code or measurements are claimed; criterion-strength and object-review are direct-only methods recorded separately.

## Findings

| ID | Severity | Summary | Refs |
|----|----------|---------|------|
| FND-001 | medium | Support-profile completeness, compile/code-size overhead, and actual successor-heavy gain remain unmeasured. Keep the proposed CPU safety/reachability slice small and require exact differential and replay evidence before expanding it. | FR-1070; NFR-147; ADR-046 |

## Risk Assessment

| Requirement | Technical risk | Volatility | Mitigation |
|-------------|----------------|------------|------------|
| FR-1070 | High: state layout, action lowering, and exact result parity | Medium: admitted FSL subset is not yet known | Publish finite support profile; stage by supported constructs; differential-test with EN-1 and replay each counterexample. |
| NFR-147 | High: benchmark noise, preparation cost, and workload dependence | Medium: measured value can vary by host/workload | Same-session paired A/B; report prepare and warm search separately; do not transfer Warpspec claims. |

The proposed `fsl-aot` and `fsl-jit` exclusions avoid adding a second ownership surface before the first measured prototype.

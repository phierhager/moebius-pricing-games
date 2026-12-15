# Release notes

## v0.2.1 — 2026-12-15

- Use OptimizationDynamics v0.2.0 for the shared Minty and Bregman results.
- Update the dependency lock and software citation metadata to the published release.

## v0.2.0 — 2026-12-15

- Synchronize the complete development snapshot, including the weighted
  Minty--Bregman lemma, the local weighted Minty obstruction, and finite
  random-matching convergence and continuum limits.
- Move reusable Minty and Bregman arguments into OptimizationDynamics and pin
  the exact library commit in the Lake manifest. Keep paper-facing compatibility
  imports and the auction specialization in the companion.
- Expand the manuscript axiom audit to 303 declarations, with only `propext`,
  `Classical.choice`, and `Quot.sound` permitted.
- Retain Lean 4.34.1, the public repository's Apache-2.0 license, and its pinned
  CI actions. The build treats warnings as errors and checks for proof placeholders.

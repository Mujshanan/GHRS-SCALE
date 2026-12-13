# GHRS-SCALE

Formal specification and Lean proofs for a fail-closed, resource-bounded certification and refinement controller for engineering design domains.

## Repository responsibilities

GHRS-SCALE owns the mathematical controller specification:

- `PASS`, `FAIL`, and `ABSTAIN` verdict semantics;
- sound enclosure contracts over continuous design regions;
- proof-carrying partition trees and exact domain coverage;
- fail-first refinement and finite resource budgets;
- sound aggregation of terminal dispositions;
- abstract execution traces and refinement invariants.

It does not own engineering solvers, evidence lifecycle management, or application orchestration.

## System boundaries

| Repository / component | Responsibility |
|---|---|
| GHRS-SCALE | Formal certification, gates, partition refinement, and proofs |
| CAL | Independent evidence verification and assurance lifecycle |
| CAL / ASTT | Assurance-state transitions, dependency tracking, and invalidation |
| CAL / CTR | Certified reuse, correction, reset, and refusal decisions |
| MovingSpace | Moving finite-element spaces, parametric FEM, and sensitivity research |
| Tessera | Agents, workflows, adapters, solver orchestration, and engineering UI |

CAL must independently validate evidence produced under GHRS-SCALE contracts. It must not trust a producer merely because it emits a certificate. ASTT and CTR are CAL modules, not separate repositories.

## Fail-closed semantics

- `PASS` requires sound evidence establishing every required constraint over the entire certified region.
- `FAIL` requires a valid violating witness or a separately justified whole-region violation certificate. A single point witness does not prove an entire box infeasible.
- `ABSTAIN` is mandatory when evidence is missing, invalid, out of scope, or budget-limited.
- Unresolved partition leaves cannot be silently discarded or interpreted as PASS.
- Every refinement must preserve exact coverage of the root domain.

The verdict precedence is `ABSTAIN > FAIL > PASS`. This is reporting precedence, not a statement that ABSTAIN means the design is unsafe.

## Formalization policy

1. No theorem is described as verified until the pinned Lean toolchain builds it.
2. No solver output or ML prediction is itself a proof of feasibility.
3. Every theorem must state its assumptions and scope explicitly.
4. The mathematical controller and runtime evidence verifier remain independently testable.
5. The dependency graph and toolchain are version-controlled.

## Build

Install Lean using the repository's `lean-toolchain`, then run:

```bash
lake update
lake exe cache get
lake build
```

Commit `lake-manifest.json` after dependency resolution so local builds and CI use the same dependency graph.

## Initial milestone

The initial commit establishes the repository boundary, pinned Lean/Mathlib configuration, core verdict vocabulary, and CI build workflow. The certification mathematics is added and compiler-checked incrementally. This repository does not yet claim a completed partition-tree or refinement proof.


## Agent execution contract v1

`GhrsScale.Core.AgentExecution` formalizes the role allow-list, retry cap,
resource-budget exhaustion, pre-stamp invariants, artifact-status policy, and
retraining isolation.

The runtime contract is fail-closed:

- exhausted split/probe/local budgets yield `ABSTAIN`;
- only transient I/O, runner timeout, or malformed proposer output may be
  retried, at most once and only while budget remains;
- deterministic engineering errors and terminal `ABSTAIN`/`FAIL` are not retried;
- invalid pre-stamp records are quarantined as `ABSTAIN` and
  `DRAFT_UNVERIFIED`;
- `ABSTAIN` and `FAIL` are never retraining eligible;
- `CERTIFIED` is limited to approved-template `PASS` in
  `certified_pilot`; EoR approval remains separate.

The Lean model checks policy structure. CAL must still validate actual SHA-256
digests, evidence bindings, authentication, and persistence at runtime.


### Mode/status precedence

The source contract states both that every SHADOW row is `SHADOW_ONLY` and
that ABSTAIN/FAIL rows are `DRAFT_UNVERIFIED`. Those statements conflict if
`artifact_status` is a single-valued field. The implementation gives the
mode-specific rule precedence: SHADOW rows remain `SHADOW_ONLY`; in
`certified_pilot`, ABSTAIN/FAIL rows are `DRAFT_UNVERIFIED`. Verdicts and
reason codes still route SHADOW ABSTAIN/FAIL rows to triage. A separate review
disposition can be added to the runtime record if the pilot requires both
statuses to be visible simultaneously.

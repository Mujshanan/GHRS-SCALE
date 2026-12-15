# GHRS-SCALE

Formal specification and Lean proofs for a fail-closed, resource-bounded certification and refinement controller for engineering design domains.

## Repository responsibilities

GHRS-SCALE owns the mathematical controller specification:

- `PASS`, `FAIL`, and `ABSTAIN` verdict semantics;
- sound enclosure contracts over continuous design regions;
- proof-carrying partition trees and exact domain coverage;
- fail-first refinement policy and finite resource budgets;
- sound aggregation of terminal dispositions;
- agent role, retry, pre-stamp, and artifact-state contracts.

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

## Provisional W-beam gate benchmark

`GhrsScale/Benchmarks/ProvisionalWBeam.lean` is a compiler-checked controller fixture named for the W18x50-labelled Tessera example. It deliberately uses dimensionless synthetic utilization inputs:

| Fixture | Synthetic utilization | Expected gate result |
|---|---:|---|
| Safe point | 0.80 | PASS |
| Failing point | 1.05 | FAIL |
| Unresolved / mixed region | interval overlaps 1.00 | ABSTAIN |

The Lean examples prove the enclosure implications and the PASS/FAIL/ABSTAIN behavior of proof-carrying partition trees, including retention of an unresolved leaf. A 12-point deterministic utilization sweep checks six PASS and six FAIL point classifications.

**These are formal controller regression fixtures, not beam-analysis results.** They do not calculate W18x50 section properties, run OpenSeesPy, evaluate AISC F2, model lateral restraint, or compare against experimental beam data. The provisional label does not imply that the section properties have been verified against a hash-pinned AISC Shapes Database.

## Agent execution contract

`GhrsScale/Core/AgentExecution.lean` formalizes role allow-lists, a maximum of one eligible retry, resource-budget exhaustion to ABSTAIN, pre-stamp record requirements, artifact-state restrictions, and retraining isolation.

The Lean model does not perform SHA-256 verification, authentication, evidence persistence, or runtime enforcement. Those remain CAL/runtime responsibilities. EoR approval remains a separate professional decision.

## Formalization policy

1. No theorem is described as verified until the pinned Lean toolchain builds it in CI.
2. No solver output or ML prediction is itself a proof of feasibility.
3. Every theorem must state its assumptions and scope explicitly.
4. The mathematical controller and runtime evidence verifier remain independently testable.
5. The dependency graph and toolchain are version-controlled.

## Build

Install Lean using the repository's `lean-toolchain`, then run:

```bash
lake exe cache get
lake build
```

The repository pins Lean 4.36.0 and the Mathlib dependency graph in `lake-manifest.json`.

## Current validation boundary

A successful Lean build establishes that the formal definitions and proof terms compile. It does not establish numerical accuracy, physical model validity, solver correctness, empirical false-PASS rates, or engineering approval. Those require an executed adapter benchmark with independently computed reference results and evidence recorded by CAL.

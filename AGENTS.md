# Agent Instructions (`consensus-timescales-lean`)

This repository is a **Tier 2** paper formalization for the
[Archive of Formalized Time Scales (AFTS)](https://timescales.org/tier2.html),
formalizing:

> Dylan Poulsen, Michael Defoort, and Mohamed Djemai,
> *Mean square consensus of double-integrator multi-agent systems under intermittent control:
> A stochastic time scale approach*,
> *Journal of the Franklin Institute*, Vol. 356 (2019), pp. 9076–9094.

It builds on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) (`v0.5.0`)
and [`drspoulsen/stochastic-timescales-lean`](https://github.com/drspoulsen/stochastic-timescales-lean).

## Rules

1. **Toolchain & Dependencies:** Match `lean-toolchain` (`v4.36.0`) and keep canonical Git
   dependencies on `timescales-lean/TimeScales` (`v0.5.0`) and `drspoulsen/stochastic-timescales-lean`.
2. **Reuse Core APIs:** Reuse `TimeScale`, `TimeScale.hilgerCylinderInv`, `StochTimeScale.sampleTimeScale`,
   `StochTimeScale.sampleHold_ode_discretization`, `StochTimeScale.abouKandil_perturbed_stein_iff`,
   `StochTimeScale.paper_theorem_2`, and `StochTimeScale.isIIDGraininess_infinitePi` directly.
3. **Mathematical Fidelity:** Never silently weaken theorem statements; document every printed
   typo, missing hypothesis, or numerical subtlety explicitly.
4. **Zero-Sorry & Standard Axioms Only:** Compile with 0 `sorry`, 0 `admit`, 0 custom `axiom`s,
   and only `[propext, Classical.choice, Quot.sound]`.

## Verification Commands

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

# Lean 4 formalization: discrete modified-gradient stability

[![arXiv](https://img.shields.io/badge/arXiv-2611.14756-b31b1b.svg)](https://arxiv.org/abs/2611.14756)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24118843.svg)](https://doi.org/10.5281/zenodo.24118843)
[![Lean build](https://github.com/magbenji/discrete-modified-gradient-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/magbenji/discrete-modified-gradient-lean/actions/workflows/lean_action_ci.yml)

Machine-checked proofs (Lean 4 + Mathlib) of the core results of the manuscript
*Stability of equilibria in discrete-time modified-gradient systems and the multivariate
breeder's equation* by B. J. Ridenhour
([arXiv:2611.14756](https://arxiv.org/abs/2611.14756); submitted for publication). Section, lemma and theorem numbers below
refer to the revised manuscript (arXiv v2). Every theorem below compiles with
no `sorry` and depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Version 1.1 follows the revised manuscript: the main statements use a **matrix step-size
condition** (`CurvBound`, `StepCurv`; names ending in `_mat`), the isotropic v1.0 statements are
kept as corollaries, and uniform asymptotic stability now has its standard meaning (see
*Stability* below).

| Paper | Lean name (matrix form) | Isotropic form (v1.0 hypotheses) | File |
|---|---|---|---|
| Lemma 4.1 (one-step ascent) | `ascent_mat`, `ascent_step_mat` | `ascent`, `ascent_step` | `DiscreteStability/Ascent.lean` |
| (C1) | `step_mono_mat` | `step_mono` | `Ascent.lean` |
| (C2) | `step_strict_mat` | `step_strict` | `Ascent.lean` |
| (C3) | `segment_ge_mat` | `segment_ge` | `Ascent.lean` |
| weighted decrease (used in Cor. 5.3) | `step_weighted_mat` | `step_weighted` | `Ascent.lean` |
| isotropic case `A = L·I`, `κ = L λₙ(P)` | `curvBound_of_lip`, `StepBound.stepCurv` | | `DiscreteStability/Basic.lean` |
| Theorem 5.1(i) (uniform stability) | `stable_mat` | `stable` | `DiscreteStability/Stability.lean` |
| Theorem 5.1(ii) (uniformly stable and attractive) | `stableAttractive_mat` | `stableAttractive` | `Stability.lean` |
| Corollary 5.3 (weighted condition) | `stableAttractive_weighted_mat` | `stableAttractive_weighted` | `Stability.lean` |
| Theorem 5.1(iii) (uniformly asymptotically stable) | `asympStable_uniform` | `asympStable_uniform_lip` | `Stability.lean` |
| Theorem 6.1 (basin of attraction) | `basin_mat` | `basin` | `DiscreteStability/Basin.lean` |

In v1.0, `asympStable` and `asympStable_weighted` concluded the property now called
`UniformlyStableAttractive`; they are renamed `stableAttractive` and `stableAttractive_weighted`
with unchanged statements.

### What is not formalized

* The worked examples (Examples 3.1, 5.4, 6.2, 7.1, 7.2), and with them the claims that the
  constants are sharp and that hypotheses cannot be omitted.
* The Gaussian-model proposition (`∇² ln W̄ ⪰ -P_z⁻¹`, hence `κ ≤ 1` under Lande's assumptions);
  it needs integration under the normal density and is proved only in the paper.
* That the set `E_c` of the paper has the properties assumed of `U` in `basin` (open, contains
  `x̄`, H5 on its frontier); this is shown in Ridenhour and Ridenhour (2018).
* The step from eigenvalues to the Lean hypotheses: the paper's `κ_k = λₙ(A^{1/2} P_k A^{1/2})`
  satisfies `StepCurv (P k) A (κ k)`, and `λ₁, λₙ` bound `P_k` as in `StepBound`; the Lean
  statements take these bounds as hypotheses.

## Dependency graph

An arrow from A to B means the proof of A cites B. The paper's results are highlighted, and
boxes are grouped by file. Definitions and hypotheses (`StepBound`, `LocalHyp`, `IsOrbit`, ...)
and Mathlib lemmas are left out.
The [interactive version](https://magbenji.github.io/discrete-modified-gradient-lean/) lets you
click a declaration to trace what it depends on and what depends on it, optionally shows the
definitions too, and lists every declaration with links to its source line.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/dependency-graph-dark.svg">
  <img alt="Dependency graph of the Lean declarations" src="docs/dependency-graph.svg">
</picture>

Lemma 4.1 (`ascent_mat`) underlies every result. The stability theorems go through the
trapping lemma `trap_mat`; Theorem 6.1 uses (C2) and (C3); Corollary 5.3 and Theorem 6.1 share
the convergence argument `tendsto_of_weighted_ascent`; the uniform result
`asympStable_uniform` adds its own counting argument. (C1) (`step_mono_mat`) is proved for
completeness but is not used by the other results.

Both versions are generated from the source by `python3 scripts/dependency_graph.py`
(requires Graphviz). It writes the static images and their Graphviz source
(`docs/dependency-graph.dot`) and the interactive page `docs/index.html`, which GitHub Pages
serves from the `docs/` folder.

## How the paper's hypotheses are encoded

* **Space.** A real inner product space `E` (for example `EuclideanSpace ℝ (Fin n)`).
  Theorem 5.1 and Corollary 5.3 assume `[FiniteDimensional ℝ E]` so that closed balls are compact.
  Theorem 6.1 needs no such assumption, because compactness of `closure U` is a hypothesis (H4).
* **Gradient.** `f : E → ℝ` with gradient `g : E → E`, written
  `HasFDerivAt f (innerSL ℝ (g z)) z` (that is, `Df(z) h = ⟪g z, h⟫`).
* **Lipschitz bound.** `‖g u - g v‖ ≤ L * ‖u - v‖` on the closed ball `B̄_{r₀}(x̄)`
  (Section 5, structure `LocalHyp`; still used for continuity of `g` and to bound the step
  length) or on `closure U` (isotropic Section 6).
* **Curvature matrix.** `CurvBound g A S`: `-⟪A (u - v), u - v⟫ ≤ ⟪g u - g v, u - v⟫` for
  `u, v ∈ S`; for `f ∈ C²` on a convex set this is `∇²f ⪰ -A`. An `L`-Lipschitz gradient gives
  it with `A = L • id` (`curvBound_of_lip`).
* **Matrix step condition.** `StepCurv (P k) A (κ k)`: `⟪A (P u), P u⟫ ≤ κ k * ⟪P u, u⟫`, i.e.
  `P_k A P_k ⪯ κ_k P_k`; for symmetric positive semidefinite `A`, `P_k` the least such `κ_k` is
  `λₙ(A^{1/2} P_k A^{1/2})`. With `A = L • id`, `κ_k = L hi k` (`StepBound.stepCurv`).
* **Step matrices.** `P k : E →L[ℝ] E` together with `StepBound (P k) (lo k) (hi k)`. This says
  `P k` is symmetric and `lo k ‖u‖² ≤ ⟪P k u, u⟫ ≤ hi k ‖u‖²` with `0 ≤ lo k ≤ hi k`. For a
  symmetric matrix this means exactly `lo k ≤ λ₁(P_k)` and `λₙ(P_k) ≤ hi k`. Taking
  `lo k = λ₁(P_k)` and `hi k = λₙ(P_k)` gives the paper's statements; any weaker pair of bounds
  also works.
* **Hypotheses H1–H3 and S1–S3.**
  * H1 is `IsolatedMax f x̄`.
  * H2 is `IsolatedCrit g x̄`.
  * H3_Δ is `Tendsto (fun N => ∑ k < N, lo k) atTop atTop`.
  * Uniform divergence is `∀ M, ∃ N, ∀ k₀, M ≤ ∑ j < N, lo (k₀ + j)`.
  * Matrix form: S1 is `κ k ≤ 2`, S2 is `κ k ≤ 2 - η` with `0 < η`, together with `hi k ≤ Λ`
    (only used to keep each step inside the ball).
  * Isotropic form: S1 is `L * Λ ≤ 2` and S2 is `L * Λ ≤ 2 - η`, with `hi k ≤ Λ`.
* **Iteration (Δ).** `IsOrbit P g k₀ x` means `x (k+1) = x k + P k (g (x k))` for all `k ≥ k₀`.
* **Stability.** `UniformlyStable` is uniform (Lyapunov) stability: `δ` does not depend on the
  starting index `k₀`. `UniformlyStableAttractive` adds attraction from a ball of radius
  independent of `k₀` (Hartman's "uniform asymptotic stability", used in v1.0 and in
  Ridenhour and Ridenhour 2018); the speed may depend on `k₀`. `UniformlyAsympStable` is the
  standard notion: it also asks for an attraction time `T(ε)` independent of `k₀`
  (`UniformlyAsympStable.stableAttractive` shows it is stronger).
* **Theorem 6.1.** It is stated for any open set `U ∋ x̄` with the properties of `E_c` that the
  proof uses:
  * `c < f` on `U`, and `f < f x̄` on `U \ {x̄}`;
  * H4: `closure U` is compact;
  * H5: `f = c` on `frontier U`;
  * H6: `g ≠ 0` on `closure U \ {x̄}`;
  * S3 (matrix form: `CurvBound g A (closure U)`, `κ k ≤ 2 - η`, and `g` continuous on
    `closure U`; isotropic form: `L`-Lipschitz on `closure U`, `L * Λ ≤ 2 - η`), and H3_Δ.

  The component `E_c` of the paper is one such set.

### Small differences from the written proofs

* **Theorem 5.1(i).** The paper picks `ρ` using `Γ(ρ) = max_{|x-x̄|≤ρ} |∇f|`. The Lean proof
  instead uses `ρ = r / (2 (1 + L Λ))` together with `|∇f(x)| ≤ L|x - x̄|`, which follows from
  `∇f(x̄) = 0` and the Lipschitz bound. This keeps every step inside `B_r(x̄)`.
* **Theorem 6.1.** The paper argues with `t* = sup T`, the last time the segment is still inside.
  The Lean proof uses the first exit time `s₀ = inf {s ∈ [0,1] : x + s d ∉ U}`. Lemma 4.1 is
  applied on `[0, s₀]`, so `ascent` is stated for a segment `[0, t]`.
* **Shared convergence argument.** The convergence step common to Theorem 5.1(ii),
  Corollary 5.3 and Theorem 6.1 is proved once, as `tendsto_of_weighted_ascent`.

## Checking that it compiles

You need `elan`, the Lean version manager. Install it once on macOS or Linux with:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Then restart the terminal. Alternatively, install the **Lean 4** extension in VS Code, which
offers to install elan for you.

Clone the repository and build:

```bash
git clone https://github.com/magbenji/discrete-modified-gradient-lean.git
cd discrete-modified-gradient-lean
lake exe cache get            # downloads prebuilt Mathlib (a few GB, a few minutes)
lake build                    # compiles the four files
```

`lake build` should end with `Build completed successfully`. Lean prints
`declaration uses 'sorry'` for any unfinished proof, and there are none.

To list the axioms each main theorem relies on, run:

```bash
lake env lean Axioms.lean
```

Each line should read `depends on axioms: [propext, Classical.choice, Quot.sound]`.

The first `lake` command downloads the exact Lean version pinned in `lean-toolchain`
(`v4.35.0`) and the Mathlib commit pinned in `lake-manifest.json`. If you skip
`lake exe cache get`, `lake build` compiles about 2,500 Mathlib files from source, which takes
roughly an hour.

To read the proofs interactively, open this folder in VS Code with the Lean 4 extension. Then
click inside any proof to see the goal state.

The GitHub Actions workflow in `.github/workflows/` runs the same build and axiom check on every
push; the badge at the top shows its latest result.

## Citation and license

If you use this code, please cite the paper (see `CITATION.cff`):

> B. J. Ridenhour, Stability of equilibria in discrete-time modified-gradient systems and the
> multivariate breeder's equation, arXiv:2611.14756 [math.DS], 2026.
> https://doi.org/10.48550/arXiv.2611.14756

To cite the code itself, use the Zenodo archive: https://doi.org/10.5281/zenodo.24118843 (all versions).
The revised paper cites version 1.1: https://doi.org/10.5281/zenodo.25342432.

The code is released under the
Apache License 2.0 (see `LICENSE`), the same license as Mathlib.

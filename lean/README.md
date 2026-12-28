<!-- LIVE-LINKS-START -->
**Checked by Lean 4, nanoda and Lake Comparator.**

Lean checks 20 declarations with no custom axioms or `sorry` in the proof library. Four are unconditional (Propositions 5.3 and 8.2 and the two spectral existence and uniqueness results). Lemma 2.1 assumes `LiuSunXiongInput` and `ConvexBoundaryGeometry`. The other 15 declarations assume all five inputs in `PublishedInputs`.

The library covers versions of all 14 numbered results, including the qualifications for Theorems 8.1, 9.1 and 10.1 described below. It also covers the rotated form of Theorem 5.1, Equation `(6.4)`, the two spectral parameter results and two statements from the introduction (`intro_shift_bound` and `intro_modulus_order`).

Lake Comparator compares twelve results against `RegistryChallenge`. Propositions 5.3 and 8.2 are unconditional. The other ten are proved given cited external inputs from Liu–Sun–Xiong, Klartag–Lehec and Klartag, Letwin, classical convex boundary geometry, and the Eldan and Song–Zhang localization results. These inputs are explicit hypotheses and are not proved here.

| Check | Scope |
| --- | --- |
| Lean 4 | The complete proof library (`LogConcaveEntropy278`, `ProjectionLoss`) and `#print axioms` for all 20 statements |
| nanoda | Independent kernel check of the exported proofs for all twelve compared results |
| Lake Comparator | All twelve compared results in `RegistryChallenge` against `RegistrySolution` |

Paper (version 1): https://doi.org/10.5281/zenodo.25681778
Lean source link (when available): https://github.com/david44hello/paper_isotropic_log_concave_projection_entropy/tree/main/lean
Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_isotropic_log_concave_projection_entropy/
<!-- LIVE-LINKS-END -->

# Rotated Cubes Attain Sharp Rates for Entropy Deficit Loss Under Projection and Entropy Gain Under Subgaussian Noise

Theorem numbers as in version 1 of the paper.

The library treats projection loss, noise gain and transport for isotropic log-concave sources. In Theorem 7.1, the same positive semidefinite matrix specifies the log moment-generating function bound for the independent noise, the spectral parameters in (7.1) and the Gaussian covariance in the rotated-cube lower example.

* **Theorem 8.1** states the displacement and Wasserstein bounds at finite cost. The trace-root estimate assumes a finite second moment of the target. The introductory result gives matching upper and lower orders at every nonnegative Wasserstein budget for isotropic log-concave pairs.
* **Theorem 9.1** explicitly requires a finite second moment for general target densities in the upper bound. With genuine finite displacement moments this follows by adding the displacement to the square-integrable source or its conditional mean. The explicit condition rules out default zero values of nonintegrable matrix entries. For two isotropic log-concave laws the rate uses the truncated spectrum while the constraint keeps the original matrix.
* **Theorem 10.1** bounds entropy gain for general target densities with finite first moment. The capped bound covers arbitrary isotropic target densities with finite second moment. The cap changes the rate parameter, leaving the budget at `w`.

In both parts of each of Theorems 9.1 and 10.1, a single lower example meets the constraints on both `Y − X` and `Y − E[X | Y]`. The coupling, entropy gain and budget are identical. Lean constructs a measurable conditional mean and proves the moment or subspace and norm bounds, including the essential supremum at infinity.

Corollary 5.2 deletes the last `k` coordinates. The library does not separately state (1.2) for an arbitrary plane, cube lower bounds when `k` does not divide `n`, or the necessity of order `√n` in the shift bound.

## What is proved outright (zero external mathematical hypotheses)

* **Proposition 8.2** (`ProjectionLoss.prop_8_2`, compared). Simultaneous sharpness across all `1 ≤ p ≤ ∞` via even isotropic log-concave laws: there exist absolute `a₀, c, C > 0` such that for every `n ≥ 1` and `0 < a < a₀`, there exist even isotropic log-concave `f, g` with `h(g) - h(f) ≥ c n a`, `W_p(f, g) < ∞`, and `Φ_p(n W_p(f, g)) ≤ C n a`.
* **Proposition 5.3** (`ProjectionLoss.prop_5_3`, compared). Sharpness on rotated variance-one cubes (`k ≥ 1`, `m ≥ 1`, `d = k(m - 1)`): `R = (√(m/12))ᵏ` and `D(Y, Z) - D(Y) = (k/2) log m + O(k)`.
* **Spectral parameter existence and uniqueness** (`ProjectionLoss.noiseSpecParam_existsUnique`, `ProjectionLoss.dispSpecParam_existsUnique`, library). Existence and uniqueness of `(s, L)` in `(7.1)` and in both the untruncated and truncated equations of `(9.1)` for `n ≥ 1` and PSD matrices.

## What is assumed (10 compared results and 6 companion results)

Fifteen of the sixteen conditional declarations take the full typed parameter `inp : ProjectionLoss.PublishedInputs` (zero custom axioms; all five fields are explicit Lean `Prop`/`Type` hypotheses), while Lemma 2.1 (`ProjectionLoss.lem_2_1`) takes `LiuSunXiongInput` and `ConvexBoundaryGeometry` alone. These five external published and classical inputs are assumed as hypotheses and are not proved here.

1. `LiuSunXiongInput` — Liu, Sun & Xiong (2026), `arXiv:2610.10152v2`, §3.2, `(3.14)–(3.20)` (concavity of the optimized Gaussian log-integral for `n ≥ 2`, even `q ≥ 2n + 20`, and finitely many unit normals positively spanning `ℝⁿ`).
2. `KlartagLehecInput` — Klartag & Lehec (2024), `arXiv:2412.15044`, `(3), (6)` with Klartag (2006), Lemma 2.7 (isotropic constant upper bound for every log-concave density on `ℝᵐ`, `m ≥ 1`).
3. `LetwinInput` — Letwin (2026), `arXiv:2607.24164`, Theorem 1.2 (`Var_g(Xᵀ B X) ≤ 8 ‖B‖_F²` for every `n ≥ 1`, every isotropic log-concave density `g`, and every symmetric `n × n` matrix `B`).
4. **`ConvexBoundaryGeometry`** supplies a finite measure `dS` carried by the boundary of each convex body in positive dimension, a measurable normal that is almost everywhere the unique outer supporting unit normal, and the divergence identity for continuously differentiable fields. The intended model uses Hausdorff surface measure, counting the endpoints in dimension one. Lean specifies its properties without defining the measure by that construction.

   * **Surface and normals.** See Böröczky, Lutwak, Yang and Zhang (2012), §2, Schneider (2014), §§2.2 and 4.2, and Evans and Gariepy (2015), §5.8.
   * **Change of variables.** The paper uses radial integration in Lemma 2.1 and an affine surface change of variables in Theorem 3.1. Lean assumes the general `radialShell` inequality and `affineSurfaceIntegral` identity as fields. It does not derive these from the area formula (Federer 1969, §3.2.20). The radial Jacobian is `r^{n−1} (ν(x) · x)`. The tangential factor for `x = a + A y` is `|det A| · ‖(Aᵀ)⁻¹ ν(y)‖`, using the normal of the transformed body at `y`.
5. **`StochasticLocalizationInput`** supplies an `EldanLocalizationSystem` for each centered, identity-covariance tilted body density in positive dimension.

   * **States.** The input specifies initial conditions, tilt and moment identities, and measurability of the listed processes. For each fixed point of the body, the density multiplier is jointly measurable in time and sample.
   * **Stops.** The measurable times `τ_k` are nondecreasing in `k`. Each finite `τ_k` lies strictly below their supremum. The squared parameter norm stays at most `k²` through `τ_k` and is at least `k²` at a finite stop. The covariance and inverse-covariance traces are bounded through each `τ_k`. For `b > n` and before the supremum, the inverse-covariance trace stays at most `b` through `σ_b` and is at least `b` at a finite `σ_b` there. Earlier equality is allowed.
   * **Expectations.** For each twice continuously differentiable test function, `ito_formula` assumes integrability and a stopped generator identity in expectation at `τ_k` or its minimum with `σ_b` for `b > n`. The paper argues local existence and derives the equations for `f`, `m`, `A` and `L` from the parameter dynamics. Lean assumes existence of the local states and uses the coefficients of (3.3)–(3.4) and the accompanying equations in this identity. No pathwise stochastic equation, filtration or Brownian driver is required. Lean proves nonexplosion in `LinearField.lean`.

   The sources are Eldan (2013), §2 and Lemma 2.1 (13) including boundary points, Song and Zhang (2026, v3), Definition 4.6, Lemmas 4.7–4.8, the proof of Lemma 4.12 on page 29 and Appendix A.1, Karatzas and Shreve (1991), Thm. 3.3.6, and Revuz and Yor (1999), Thm. IV.3.3.

The arguments listed below are proved in Lean from these inputs: `q → ∞` coercivity and one-sided quadratic Legendre bound (Lemma 2.1), nonexplosion, trace moments, peak bound, boundary mean ODE, stopped `R_t` and unstopped `J_t` Gronwall–Fatou estimates and weighted Cauchy–Schwarz (Theorem 3.1), fiber-pair body `𝒦`, Brunn–Minkowski moments and KL data processing (Theorem 4.1), `N`-copy tensorization (Theorem 5.1, Corollary 5.2, shift bound), finite Rademacher zonotope expansion, ellipsoid inclusion, and Cauchy–Binet determinant bound (Eq. `(6.4)`, Lemma 6.1, Theorem 6.2), dependent split and rotated-cube block allocation (Theorem 7.1, Corollary 7.2), `p`-cost envelopes (Theorem 8.1), diagonal proxy and chord-end monotone couplings (Theorem 9.1), and subspace-restricted `p`-cost envelopes with doubly truncated cube blocks (Theorem 10.1, introduction modulus summary).

## Comparison scope

The twelve targets in `RegistryChallenge.lean` are `thm_3_1`, `thm_4_1`, `thm_5_1_rotated`, `cor_5_2`, `prop_5_3`, `thm_6_2`, `thm_7_1`, `thm_8_1`, `prop_8_2`, `thm_9_1`, `thm_10_1` and `intro_modulus_order`.

The eight additional library statements are `lem_2_1`, `thm_5_1`, `intro_shift_bound`, `eq_noise_det`, `lem_6_1`, `noiseSpecParam_existsUnique`, `cor_7_2` and `dispSpecParam_existsUnique`. They supply intermediate estimates, the coordinate case, consequences and existence of parameters.

## Read and run

The [proof guide](WHAT_TO_READ.md) explains the definitions, inputs, and proof architecture. The [claim map](CLAIM_MAP.tsv) lists the 20 formalized statements and their Lean declarations. All 20 statements live in [Statements.lean](ProjectionLoss/Paper/Statements.lean).

Use a clean checkout with the pinned Lean and Mathlib `v4.37.1`. From this directory, run the verification script:

```sh
./scripts/check.sh
```

which verifies `FROZEN_STATEMENTS_SHA256SUMS`, fetches the Mathlib cache if needed, runs `lake build LogConcaveEntropy278 ProjectionLoss RegistryChallenge RegistrySolution`, prints the axiom list of all 20 statements via `lake env lean PrintAxioms.lean`, and runs `lake comparator --config=comparator.json` (expected closing line: `Your solution is okay!`).

Only `RegistryChallenge.lean` contains open proof slots (`sorry`); the proof library (`LogConcaveEntropy278` and `ProjectionLoss`) never imports it and compiles with zero `sorry`. `comparator.json` permits Lean's three standard axioms. The outside results remain explicit theorem hypotheses.

Copyright (C) Dave Goel 2026–now. Licensed under CC BY-NC-SA 4.0. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE) for the terms and credits for adapted material.

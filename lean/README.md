<!-- LIVE-LINKS-START -->
**Checked by Lean 4, nanoda and Lake Comparator.**

Lean checks 20 declarations with no custom axioms or `sorry` in the proof library. Four are unconditional (Propositions 5.3 and 8.2 and the two spectral existence and uniqueness results). Lemma 2.1 assumes `LiuSunXiongInput` and `ConvexBoundaryGeometry`. The other 15 declarations assume all five inputs in `PublishedInputs`.

The library covers versions of all 14 numbered results, including the qualifications for Theorems 8.1, 9.1 and 10.1 described below. It also covers the rotated form of Theorem 5.1, Equation `(6.4)`, the two spectral parameter results and two statements from the introduction (`intro_shift_bound` and `intro_modulus_order`).

Lake Comparator checks ten results against `RegistryChallenge`. Proposition 8.2 is unconditional. The other nine are proved given cited external inputs from Liu–Sun–Xiong, Klartag–Lehec and Klartag, Letwin, classical convex boundary geometry, and the Eldan and Song–Zhang localization results. These inputs are explicit hypotheses and are not proved here.

| Check | Scope |
| --- | --- |
| Lean 4 | The complete proof library (`LogConcaveEntropy278`, `ProjectionLoss`) and `#print axioms` for all 20 statements |
| nanoda | Independent kernel check of the exported proofs for all ten compared results |
| Lake Comparator | All ten compared results in `RegistryChallenge` against `RegistrySolution` |

Paper (version 1): https://doi.org/10.5281/zenodo.25681778
Lean source link (when available): https://github.com/david44hello/paper_isotropic_log_concave_projection_entropy/tree/main/lean
Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_isotropic_log_concave_projection_entropy/
<!-- LIVE-LINKS-END -->

# Rotated Cubes Attain Sharp Rates for Entropy Deficit Loss Under Projection and Entropy Gain Under Subgaussian Noise

Theorem numbers as in version 1 of the paper.

This Lean 4 library formalizes versions of all 14 numbered results (with qualifications for Theorems 8.1, 9.1, and 10.1: finite transport cost in Theorem 8.1, explicit finite second moment for general targets in Theorem 9.1, and ordinary-displacement lower witnesses in Theorems 9.1 and 10.1) and selected statements from the introduction for isotropic log-concave densities on `ℝⁿ`, covering functional projection bounds, Gaussian entropy deficit loss, independent subgaussian noise entropy gain, directional Fisher information, uniform `Lᵖ` Wasserstein continuity of differential entropy, matrix-constrained displacement spectra, and fixed-subspace displacement bounds. (Three introductory remarks — `(1.2)` for an arbitrary `k`-plane, cube lower bounds for `n` not divisible by `k`, and the necessity of order `√n` in the shift bound — are not stated separately in Lean.)

## What is proved outright (zero external mathematical hypotheses)

* **Proposition 8.2** (`ProjectionLoss.prop_8_2`, compared). Simultaneous sharpness across all `1 ≤ p ≤ ∞` via even isotropic log-concave laws: there exist absolute `a₀, c, C > 0` such that for every `n ≥ 1` and `0 < a < a₀`, there exist even isotropic log-concave `f, g` with `h(g) - h(f) ≥ c n a`, `W_p(f, g) < ∞`, and `Φ_p(n W_p(f, g)) ≤ C n a`.
* **Proposition 5.3** (`ProjectionLoss.prop_5_3`, library). Sharpness on rotated variance-one cubes (`k ≥ 1`, `m ≥ 1`, `d = k(m - 1)`): `R = (√(m/12))ᵏ` and `D(Y, Z) - D(Y) = (k/2) log m + O(k)`.
* **Spectral parameter existence and uniqueness** (`ProjectionLoss.noiseSpecParam_existsUnique`, `ProjectionLoss.dispSpecParam_existsUnique`, library). Existence and uniqueness of `(s, L)` in `(7.1)` and in both the untruncated and truncated equations of `(9.1)` for `n ≥ 1` and PSD matrices.

## What is assumed (9 compared results + 7 companion results)

Fifteen of the sixteen conditional declarations take the full typed parameter `inp : ProjectionLoss.PublishedInputs` (zero custom axioms; all five fields are explicit Lean `Prop`/`Type` hypotheses), while Lemma 2.1 (`ProjectionLoss.lem_2_1`) takes `LiuSunXiongInput` and `ConvexBoundaryGeometry` alone. These five external published and classical inputs are assumed as hypotheses and are not proved here.

1. `LiuSunXiongInput` — Liu, Sun & Xiong (2026), `arXiv:2610.10152v2`, §3.2, `(3.14)–(3.20)` (concavity of the optimized Gaussian log-integral for `n ≥ 2`, even `q ≥ 2n + 20`, and finitely many unit normals positively spanning `ℝⁿ`).
2. `KlartagLehecInput` — Klartag & Lehec (2024), `arXiv:2412.15044`, `(3), (6)` with Klartag (2006), Lemma 2.7 (isotropic constant upper bound for every log-concave density on `ℝᵐ`, `m ≥ 1`).
3. `LetwinInput` — Letwin (2026), `arXiv:2607.24164`, Theorem 1.2 (`Var_g(Xᵀ B X) ≤ 8 ‖B‖_F²` for every `n ≥ 1`, every isotropic log-concave density `g`, and every symmetric `n × n` matrix `B`).
4. `ConvexBoundaryGeometry` — classical convex body boundary geometry (`(n-1)`-dimensional Hausdorff surface measure `dS` and almost-everywhere unique outer supporting unit normal `ν`, with counting measure on the two endpoints when `n = 1`): almost-everywhere normal uniqueness and Gauss map (Böröczky, Lutwak, Yang & Zhang 2012, *Adv. Math.* 231, §2, p. 4; Schneider, *Convex Bodies*, 2nd ed., 2014, §2.2 & §4.2), and Lipschitz boundary with the Gauss–Green divergence theorem for `C¹` vector fields (Evans & Gariepy 2015, §5.8). Lean also assumes, as two further fields, the affine surface-area pushforward (`affineSurfaceIntegral`) and the radial-shell lower bound (`radialShell`, the volume-element step in the proof of Lemma 2.1); on paper both follow from the rectifiable area formula (Federer, *Geometric Measure Theory*, 1969, §3.2.20) by Jacobian calculation and monotone convergence, and Lean does not derive them from the area formula.
5. `StochasticLocalizationInput` (`EldanLocalizationSystem`) — for each tilted body density with mean `0` and identity covariance (`n ≥ 1`), Lean takes as input a family of localization states `(θ_t, H_t, Z_t, f_t, m_t, A_t, L_t, S_t)` (with `θ_t, H_t, m_t, A_t, L_t, S_t` and `f_t · · x` for `x ∈ K` jointly measurable on `ℝ × Ω`, uniform trace bounds up to each `τ_k`, and integrability of the stopped terms inside `ito_formula`), with times `τ_k` and `σ_b` satisfying the displayed exit and hitting inequalities, tilt/moment identities, and the stopped expectation form of Itô's formula with the drift/diffusion coefficients of equations `(3.3)–(3.4)` of this paper (Eldan 2013, `arXiv:1203.0893`, §2 and Lemma 2.1 (13) covering fixed `x ∈ K` including boundary points; Song & Zhang 2026, `arXiv:2610.01447v3`, Def. 4.6, Lemmas 4.7–4.8, proof of Lemma 4.12 p. 29 for inverse-covariance coefficients in whitened coordinates, and App. A.1 for compact support; Karatzas & Shreve 1991, Thm. 3.3.6; Revuz & Yor 1999, Thm. IV.3.3). Lean takes these measurable-state and stopped-expectation consequences directly without demanding a pathwise SDE, Brownian motion, or filtration.

The arguments listed below are proved in Lean from these inputs: `q → ∞` coercivity and one-sided quadratic Legendre bound (Lemma 2.1), nonexplosion, trace moments, peak bound, boundary mean ODE, stopped `R_t` and unstopped `J_t` Gronwall–Fatou estimates and weighted Cauchy–Schwarz (Theorem 3.1), fiber-pair body `𝒦`, Brunn–Minkowski moments and KL data processing (Theorem 4.1), `N`-copy tensorization (Theorem 5.1, Corollary 5.2, shift bound), finite Rademacher zonotope expansion, ellipsoid inclusion, and Cauchy–Binet determinant bound (Eq. `(6.4)`, Lemma 6.1, Theorem 6.2), dependent split and rotated-cube block allocation (Theorem 7.1, Corollary 7.2), `p`-cost envelopes (Theorem 8.1), diagonal proxy and chord-end monotone couplings (Theorem 9.1), and subspace-restricted `p`-cost envelopes with doubly truncated cube blocks (Theorem 10.1, introduction modulus summary). Not included as separate Lean statements are the conditional-Jensen deduction from `Y - X` to `Y - E[X | Y]` in the lower bounds of Theorems 9.1 and 10.1 (where Lean proves the stricter ordinary-displacement lower witnesses and both upper bounds).

Compared targets in `RegistryChallenge.lean` (ten compared results: eight theorems, Corollary 5.2, and Proposition 8.2): `thm_3_1`, `thm_4_1`, `thm_5_1_rotated`, `cor_5_2`, `thm_6_2`, `thm_7_1`, `thm_8_1`, `prop_8_2`, `thm_9_1`, `thm_10_1`. The 10 companion declarations (`lem_2_1`, `thm_5_1`, `intro_shift_bound`, `prop_5_3`, `eq_noise_det`, `lem_6_1`, `noiseSpecParam_existsUnique`, `cor_7_2`, `dispSpecParam_existsUnique`, `intro_modulus_order`) are proved in `ProjectionLoss/Paper/Statements.lean` and listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Read and run

The [proof guide](WHAT_TO_READ.md) explains the definitions, inputs, and proof architecture. The [claim map](CLAIM_MAP.tsv) lists the 20 formalized statements and their Lean declarations. All 20 statements live in [Statements.lean](ProjectionLoss/Paper/Statements.lean).

Use a clean checkout with the pinned Lean and Mathlib `v4.37.1`. From this directory, run the verification script:

```sh
./scripts/check.sh
```

which verifies `FROZEN_STATEMENTS_SHA256SUMS`, fetches the Mathlib cache if needed, runs `lake build LogConcaveEntropy278 ProjectionLoss RegistryChallenge RegistrySolution`, prints the axiom list of all 20 statements via `lake env lean PrintAxioms.lean`, and runs `lake comparator --config=comparator.json` (expected closing line: `Your solution is okay!`).

Only `RegistryChallenge.lean` contains open proof slots (`sorry`); the proof library (`LogConcaveEntropy278` and `ProjectionLoss`) never imports it and compiles with zero `sorry`. `comparator.json` permits Lean's three standard axioms. The outside results remain explicit theorem hypotheses.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE). Third-party components under `LogConcaveEntropy278/Port/` and `ProjectionLoss/Brunn/` retain their respective licenses; see [NOTICE](../NOTICE), [THIRD_PARTY.md](THIRD_PARTY.md), and [licenses/](../licenses/).

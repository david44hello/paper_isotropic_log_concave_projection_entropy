# Reading the Proof of Sharp Projection Loss and Subgaussian Noise Entropy Bounds

Theorem numbers as in version 1 of the paper ([doi:10.5281/zenodo.25681778](https://doi.org/10.5281/zenodo.25681778)).

The complete set of 20 formalized statements lives in [ProjectionLoss/Paper/Statements.lean](ProjectionLoss/Paper/Statements.lean). The standalone comparison file [RegistryChallenge.lean](RegistryChallenge.lean) restates twelve results (eight numbered theorems, Corollary 5.2, Propositions 5.3 and 8.2 and the introductory Wasserstein modulus order) together with their definitions and the explicit input bundle `PublishedInputs`. [RegistrySolution.lean](RegistrySolution.lean) re-exports the compiled proof library `ProjectionLoss`. Every proof uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Definitions and conventions

Core definitions live in [ProjectionLoss/Defs/Basic.lean](ProjectionLoss/Defs/Basic.lean), building on the shared differential entropy and log-concave moment definitions in `LogConcaveEntropy278`:

* **Log-concave and isotropic laws.** `LogConcaveDensity f` requires a nonnegative upper semicontinuous probability density on `ℝⁿ` with `log f` concave on `{x | 0 < f x}`. `IsotropicLogConcave f` additionally requires zero mean and identity covariance. For general target laws in Theorems 8.1, 9.1, and 10.1, `HasDensityFiniteFirstMoment ν_Y` requires a probability measure `ν_Y ≪ volume` with finite first moment `E[|Y|] < ∞`, and `IsotropicTarget ν_Y` (used in the isotropic upper bound of Theorem 10.1) requires `ν_Y ≪ volume`, finite second moment, zero mean, and identity covariance without requiring log-concavity.
* **Entropy.** `diffEntropy f = -∫ f log f` is real-valued differential entropy in nats; `gaussDeficit f = (n/2) log(2πe) - diffEntropy f`; `extEntropy ν = InformationTheory.relDiffEntropy volume ν ∈ [-∞, +∞]` is the extended-real differential entropy used for general targets `ν_Y`.
* **Directional Fisher information (`Theorem 6.2`).** `subspaceFisher P_F g` is defined directly via one-dimensional directional derivatives along the projected basis vectors `P_F e_i ∈ F`:
  `∫ (∑_i (deriv (fun s => log (g (y + s • P_F e_i))) 0)²) g(y) dy`.
  This avoids any ambient-derivative fallback orthogonal to `F` and is proved integrable with exact almost-everywhere identification of the directional score in [HeatNoise.lean](ProjectionLoss/Proofs/HeatNoise.lean).
* **Two displacements.** The upper bounds in Theorems 8.1, 9.1 and 10.1 apply to `Y − X` and to `Y − M(Y)` for every version satisfying `IsCondMean π M`. The source density gives integrability of `X`. The lower examples of Theorems 9.1 and 10.1 each give a version on the same coupling as the ordinary displacement.
* **Second moment integrability in Theorems 8.1 `(8.3)` and 9.1.** In Lean's Bochner integral, a non-integrable integrand evaluates to `0`. In Theorem 8.1 `(8.3)`, finite second moment of `ν_Y` is already the paper's hypothesis; in Theorem 9.1 (general targets), `Integrable (fun y => euclidNormSq y) ν_Y` is added explicitly (following mathematically from finite second moments of `X` and `δ`), ensuring `dispSecondMoment` is genuinely integrable rather than a default value.

## Explicit external inputs (`ProjectionLoss/Inputs/Published.lean`)

Zero custom axioms are declared anywhere in the repository. Four declarations (`prop_5_3`, `prop_8_2`, `noiseSpecParam_existsUnique`, `dispSpecParam_existsUnique`) take no external hypotheses at all. Lemma 2.1 (`lem_2_1`) takes `LiuSunXiongInput` and `ConvexBoundaryGeometry` alone, and the remaining 15 declarations take all five explicit `Prop`/`Type` hypotheses bundled in `PublishedInputs`:

1. **`LiuSunXiongInput`** (Liu, Sun & Xiong 2026, `arXiv:2610.10152v2`, §3.2, `(3.14)–(3.20)`): concavity in `g ∈ ℝᵐ` of `inf_ξ log ∫ exp(-|x|²/2 - ξ·x - ∑ (e^{-g_i} u_i·x)_+^q) dx` for `n ≥ 2`, positively spanning unit normals `u_i`, and even `q ≥ 2n + 20`.
2. **`KlartagLehecInput`** (Klartag & Lehec 2024, `arXiv:2412.15044`, `(3), (6)` with Klartag 2006, Lemma 2.7): `exp(-h(g)) √(det Cov(g)) ≤ C₁ᵐ` for every log-concave density `g` on `ℝᵐ`.
3. **`LetwinInput`** (Letwin 2026, `arXiv:2607.24164`, Theorem 1.2): `Var_g(Xᵀ B X) ≤ 8 ‖B‖_F²` for every isotropic log-concave density `g` and symmetric matrix `B`.
4. **`ConvexBoundaryGeometry`** supplies a finite measure `dS` carried by the boundary of each convex body in positive dimension, a measurable normal that is almost everywhere the unique outer supporting unit normal, and the divergence identity for continuously differentiable fields. The intended model uses Hausdorff surface measure, counting the endpoints in dimension one. Lean specifies its properties without defining the measure by that construction.

   * **Surface and normals.** See Böröczky, Lutwak, Yang and Zhang (2012), §2, Schneider (2014), §§2.2 and 4.2, and Evans and Gariepy (2015), §5.8.
   * **Change of variables.** The paper uses radial integration in Lemma 2.1 and an affine surface change of variables in Theorem 3.1. Lean assumes the general `radialShell` inequality and `affineSurfaceIntegral` identity as fields. It does not derive these from the area formula (Federer 1969, §3.2.20). The radial Jacobian is `r^{n−1} (ν(x) · x)`. The tangential factor for `x = a + A y` is `|det A| · ‖(Aᵀ)⁻¹ ν(y)‖`, using the normal of the transformed body at `y`.
5. **`StochasticLocalizationInput`** supplies an `EldanLocalizationSystem` for each centered, identity-covariance tilted body density in positive dimension.

   * **States.** The input specifies initial conditions, tilt and moment identities, and measurability of the listed processes. For each fixed point of the body, the density multiplier is jointly measurable in time and sample.
   * **Stops.** The measurable times `τ_k` are nondecreasing in `k`. Each finite `τ_k` lies strictly below their supremum. The squared parameter norm stays at most `k²` through `τ_k` and is at least `k²` at a finite stop. The covariance and inverse-covariance traces are bounded through each `τ_k`. For `b > n` and before the supremum, the inverse-covariance trace stays at most `b` through `σ_b` and is at least `b` at a finite `σ_b` there. Earlier equality is allowed.
   * **Expectations.** For each twice continuously differentiable test function, `ito_formula` assumes integrability and a stopped generator identity in expectation at `τ_k` or its minimum with `σ_b` for `b > n`. The paper argues local existence and derives the equations for `f`, `m`, `A` and `L` from the parameter dynamics. Lean assumes existence of the local states and uses the coefficients of (3.3)–(3.4) and the accompanying equations in this identity. No pathwise stochastic equation, filtration or Brownian driver is required. Lean proves nonexplosion in `LinearField.lean`.

   The sources are Eldan (2013), §2 and Lemma 2.1 (13) including boundary points, Song and Zhang (2026, v3), Definition 4.6, Lemmas 4.7–4.8, the proof of Lemma 4.12 on page 29 and Appendix A.1, Karatzas and Shreve (1991), Thm. 3.3.6, and Revuz and Yor (1999), Thm. IV.3.3.

## From an ordinary displacement to a conditional one

[ConditionalDisplacement.lean](ProjectionLoss/Proofs/ConditionalDisplacement.lean) uses the finite second moments of both log-concave marginals of a lower example. It conditions the first coordinate on the sigma-algebra generated by the second, factors that expectation through the second coordinate and proves the defining set-integral identities for `M`. Thus `Y − M(Y)` agrees almost surely with the conditional expectation of `Y − X`.

* **Matrix budget.** Both displacements are square integrable. Products of coordinates are integrable, so the quadratic form of the second-moment matrix is the integral of a scalar square. For every direction the scalar projection commutes with conditioning and the square integral contracts. This gives the matrix order, including singular and zero budgets.
* **Fixed subspace.** The projection commutes with conditioning. Its fixed vectors therefore stay in the subspace almost surely. The proof maps vectors to Euclidean space before applying conditional contraction of the norm for every `1 ≤ p ≤ ∞`. This keeps the original budget, even at zero and in the capped regime.

[Statements.lean](ProjectionLoss/Paper/Statements.lean) applies these two facts to the two lower branches of each theorem without changing either density or the coupling. The introductory modulus theorem gives bounds of order `min(Φ_p(nw), n)` by a universal upper bound and a pair at each budget.

## Proof map by paper section

| Paper section | Primary Lean modules under `ProjectionLoss/Proofs/` | Main content |
| --- | --- | --- |
| Section 2 | `Boundary.lean` | `q → ∞` coercivity of `LiuSunXiongInput`, `n = 1` lift, polytope approximation, one-sided quadratic bound for translated optimized integrals, application of the assumed `radialShell` bound (`lem_2_1`). |
| Section 3 | `PeakAndThird.lean`, `LinearField.lean` | Peak bound `(3.2)` from `KlartagLehecInput`, third-moment matrix bound `(3.5)` from `LetwinInput`, nonexplosion, `T_t^p` moments, ODE `(3.6)`, stopped `R_t` and unstopped `J_t` bounds, affine normalization, weighted Cauchy–Schwarz (`thm_3_1`). |
| Section 4 | `FiberPairs.lean` | Fiber-pair convex body `𝒦 = {(y, u, z) : u ± z ∈ K_y}`, Brunn–Minkowski concavity of `w(y)^{1/k}` (via ported `BrunnMinkowski.Core`), KL data processing, residual covariance bound and isotropic volume ratio (`thm_4_1`). |
| Section 5 | `Profile.lean`, `Cor52AndShift.lean`, `CubeSharp.lean` | `N`-copy tensorization with shared exponential height (`thm_5_1`), arbitrary orthogonal frame (`thm_5_1_rotated`), deficit loss (`cor_5_2`), shift `L¹` continuity (`intro_shift_bound`), and rotated variance-one cube sharpness (`prop_5_3`). |
| Section 6 | `Envelope.lean`, `HeatNoise.lean` | Finite Rademacher zonotope expansion and ellipsoid inclusion, Cauchy–Binet determinant bound (`eq_noise_det`), logarithmic envelope (`lem_6_1`), subgaussian KL duality and directional score / Fisher bound (`thm_6_2`). |
| Section 7 | `SpecParamExist.lean`, `Spectrum.lean` | Existence/uniqueness of `(s, L)` (`noiseSpecParam_existsUnique`), dependent split `W = W₀ + W₁` and rotated-cube block allocation (`thm_7_1`, `cor_7_2`). |
| Section 8 | `Modulus.lean`, `TransportSharp.lean` | `p`-power supremum-convolution envelopes across `1 ≤ p ≤ ∞` and trace-root bound (`thm_8_1`), simultaneous even isotropic log-concave sharpness via convex `ℓ₁`-excess conditioning (`prop_8_2`). |
| Section 9 | `SpecParamExist.lean`, `Displacement.lean`, `ConditionalDisplacement.lean` | Existence/uniqueness of `(s, L)` (`dispSpecParam_existsUnique`), diagonal proxy `γ_i = (s/n) max(q_i, √q_i)`, isotropic truncation at `1`, and chord-end monotone cube-block couplings (`thm_9_1`). |
| Section 10 & §1 | `ConditionalDisplacement.lean`, `SubspaceRank.lean`, `SubspaceRank/{LinearAlg,UpperBound,UpperMain,BlockGeometry,BlockEmbed,LowerLarge,Ramp1D,LowerSmall}.lean` | Subspace-restricted `p`-cost zonoid bound, `L²` cap `2√k` for arbitrary `IsotropicTarget`, doubly truncated cube blocks under convex excess conditioning (`thm_10_1`), and introduction Wasserstein modulus summary (`intro_modulus_order`). |

## Non-vacuity and third-party notices

[ProjectionLoss/Examples/Witness.lean](ProjectionLoss/Examples/Witness.lean) verifies concrete non-degenerate witnesses (`isoCube n`, `isoCubeDensity n` — evenness only, while isotropy and log-concavity are proved in `ProjectionLoss/Proofs/BasicHelpers.lean`; no instance of `PublishedInputs` is constructed — identity projections and rotations, and `phiModulus` values). Adapted third-party components under `LogConcaveEntropy278/Port/` and `ProjectionLoss/Brunn/` are credited in [NOTICE](../NOTICE) and [THIRD_PARTY.md](THIRD_PARTY.md) with full license copies in [licenses/](../licenses/).

The header of `RegistryChallenge.lean` identifies the two unconditional results. Each of the other ten declarations, including `intro_modulus_order`, takes `PublishedInputs`. Read the theorem types for the full hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

Copyright (C) Dave Goel 2026–now. Licensed under CC BY-NC-SA 4.0. See [LICENSE](../LICENSE).

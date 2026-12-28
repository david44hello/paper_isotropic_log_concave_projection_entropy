-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Defs.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

/-!
# Published and Classical Inputs (Explicit Typed Hypotheses — Zero `axiom`)

Every external published theorem or classical calculus/SDE input used in the proof is
declared here as an explicit `Prop` or `Type` hypothesis with its exact source and scope:
1. `LiuSunXiongInput`: Liu, Sun & Xiong (2026), `arXiv:2610.10152v2`, §3.2, `(3.14)–(3.20)`.
2. `KlartagLehecInput`: Klartag & Lehec (2024), `arXiv:2412.15044`, `(3), (6)` with
   Klartag (2006), Lemma 2.7.
3. `LetwinInput`: Letwin (2026), `arXiv:2607.24164`, Theorem 1.2.
4. `ConvexBoundaryGeometry`: Classical convex body boundary geometry (`(n-1)`-dimensional
   Hausdorff surface measure and a.e. unique outer unit normal, counting measure on endpoints
   for `n = 1`): a.e. normal uniqueness and Gauss map (Böröczky, Lutwak, Yang & Zhang 2012,
   §2, p. 4; Schneider 2014, §2.2 & §4.2), Lipschitz boundary and `C¹` Gauss–Green divergence
   theorem (Evans & Gariepy 2015, §5.8), and affine surface pushforward & radial-shell coarea
   deduced from the rectifiable area formula (Federer 1969, §3.2.20).
5. `StochasticLocalizationInput` (`EldanLocalizationSystem`): For each tilted body density
   with mean `0` and identity covariance, a family of localization states
   `(θ_t, H_t, Z_t, f_t, m_t, A_t, L_t, S_t)` measurable on their pre-explosion domain, with
   times `τ_k` and `σ_b` satisfying the displayed exit and hitting inequalities, tilt/moment
   identities, and stopped `C²` Itô expectation identities (`ito_formula`) supplied by a local
   stochastic localization solution (drift/diffusion coefficients as in equations `(3.3)–(3.4)`
   of this paper: Eldan 2013, `arXiv:1203.0893`, §2 & Lemma 2.1 (13); Song & Zhang 2026,
   `arXiv:2610.01447v3`, Def. 4.6, Lemmas 4.7–4.8, proof of Lemma 4.12 p. 29, App. A.1;
   Karatzas & Shreve 1991, Thm. 3.3.6; Revuz & Yor 1999, Thm. IV.3.3). Lean takes these
   measurable-state and stopped-expectation consequences directly without demanding a pathwise
   SDE, Brownian motion, or filtration.
-/

/-- **Input 1 — Liu, Sun & Xiong v2** (`arXiv:2610.10152v2`, §3.2, `(3.14)–(3.20)`):
For `n ≥ 2`, finitely many unit normals `u_1, …, u_m` positively spanning `ℝ^n`, and even
`q ≥ 2n + 20`, the optimized log-integral
`g ↦ inf_{ξ ∈ ℝ^n} log ∫_{ℝ^n} exp(-|x|²/2 - ξ·x - ∑_i (e^{-g_i} u_i·x)_+^q) dx`
is concave in `g ∈ ℝ^m`. -/
def LiuSunXiongInput : Prop :=
  ∀ (n m q : ℕ), 2 ≤ n → 0 < m → Even q → 2 * n + 20 ≤ q →
    ∀ (u : Fin m → Vec n),
      (∀ i, euclidNorm (u i) = 1) →
      (∀ x : Vec n, x ≠ 0 → ∃ i, 0 < dot (u i) x) →
      ConcaveOn ℝ (Set.univ : Set (Vec m)) fun g =>
        ⨅ ξ : Vec n, Real.log (∫ x : Vec n,
          Real.exp (-(euclidNormSq x) / 2 - dot ξ x -
            ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q))

/-- **Input 2 — Klartag & Lehec (2024)** (`arXiv:2412.15044`, `(3), (6)`) with
**Klartag (2006)** (`perturb.pdf`, Lemma 2.7):
There exists an absolute constant `C₁ > 0` such that every full-dimensional log-concave
probability density `g` on `ℝ^m` (`m ≥ 1`) with covariance `C_g` satisfies
`exp(-h(g)) * √(det C_g) ≤ C₁^m`. -/
def KlartagLehecInput : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (m : ℕ), 0 < m → ∀ (g : Vec m → ℝ), LogConcaveDensity g →
      Real.exp (-diffEntropy g) * Real.sqrt (LogConcaveEntropy278.Affine.cov g).det ≤ C₁ ^ m

/-- **Input 3 — Letwin (2026)** (`arXiv:2607.24164`, Theorem 1.2, p. 3):
For every isotropic log-concave probability density `g` on `ℝ^n` (`n ≥ 1`) and every symmetric
`n × n` matrix `B`, `Var_g(Xᵀ B X) ≤ 8 ‖B‖_F²`. -/
def LetwinInput : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (g : Vec n → ℝ), IsotropicLogConcave g →
    ∀ (B : Matrix (Fin n) (Fin n) ℝ), B.transpose = B →
      let q : Vec n → ℝ := fun x => quadForm B x
      let mq : ℝ := ∫ x, q x * g x
      (∫ x, (q x - mq) ^ 2 * g x) ≤ 8 * frobNormSq B

/-- **Input 4 — Classical Convex Body Boundary Geometry**:
Every convex body `K ⊂ ℝ^n` (`n ≥ 1`) carries `(n-1)`-dimensional Hausdorff surface measure
`dS_K` supported on `∂K` (counting measure on the two endpoints when `n = 1`) and a measurable
outer unit normal `ν_K : Vec n → Vec n` satisfying:
1. `dS_K`-a.e. regular supporting unit normal (Böröczky, Lutwak, Yang & Zhang 2012, §2, p. 4;
   Schneider, *Convex Bodies*, 2nd ed., 2014, §2.2 & §4.2);
2. Gauss–Green divergence theorem on `K` for `C¹` vector fields on a neighborhood of `K`
   (Evans & Gariepy 2015, §5.8);
3. Radial-shell coarea lower bound for `0 ∈ int K`, deduced from the rectifiable area formula
   (Federer, *GMT*, 1969, §3.2.20) via `(x, r) ↦ r x` with Jacobian `r^{n-1} (ν(x) · x)` and
   monotone convergence (ordinary FTC/substitution in `n = 1`). -/
structure ConvexBoundaryData {n : ℕ} (K : Set (Vec n)) where
  dS : Measure (Vec n)
  ν : Vec n → Vec n
  isFinite : IsFiniteMeasure dS
  measNu : Measurable ν
  supportFrontier : dS (frontier K)ᶜ = 0
  aeUnit : ∀ᵐ x ∂dS, euclidNorm (ν x) = 1
  aeSupporting : ∀ᵐ x ∂dS, ∀ y ∈ K, dot (ν x) y ≤ dot (ν x) x
  aeRegular : ∀ᵐ x ∂dS, ∀ u : Vec n, euclidNorm u = 1 →
    (∀ y ∈ K, dot u y ≤ dot u x) → u = ν x
  divTheorem : ∀ (W : Set (Vec n)) (F : Vec n → Vec n),
    IsOpen W → K ⊆ W → ContDiffOn ℝ 1 F W →
    (∫ x, dot (ν x) (F x) ∂dS) =
      ∫ x in K, ∑ i : Fin n, fderiv ℝ (fun z => F z i) x (Pi.single i 1)
  radialShell : (0 : Vec n) ∈ interior K →
    ∀ (ρ : Vec n → ℝ), Continuous ρ → (∀ x, 0 ≤ ρ x) →
    ∀ (r₀ : Vec n → ℝ), Measurable r₀ → (∀ x, 0 ≤ r₀ x ∧ r₀ x ≤ 1) →
    ∀ (S : Set (Vec n)), MeasurableSet S → S ⊆ K →
    (∀ x ∈ frontier K, ∀ r : ℝ, r₀ x < r → r ≤ 1 → r • x ∈ S) →
    (∫ x, dot (ν x) x * (∫ r in Set.Ioc (r₀ x) 1, ρ (r • x) * r ^ (n - 1)) ∂dS) ≤
      ∫ x in S, ρ x

/-- Classical assignment of boundary data to every convex body `K ⊂ ℝ^n` (`n ≥ 1`),
together with the general affine pushforward of `(n-1)`-dimensional surface measure deduced
from the rectifiable area formula (Federer, *GMT*, 1969, §3.2.20): under `x = a + A y`
(`det A ≠ 0`) mapping `K' = {y | a + A y ∈ K}` onto `K`,
`∫_K φ(x) dS_K(x) = ∫_{K'} φ(a + A y) · |det A| · ‖(Aᵀ)⁻¹ ν_{K'}(y)‖ dS_{K'}(y)`. -/
structure ConvexBoundaryGeometry : Type 1 where
  data : ∀ {n : ℕ}, 0 < n → ∀ {K : Set (Vec n)}, IsConvexBody K → ConvexBoundaryData K
  affineSurfaceIntegral : ∀ {n : ℕ} (hn : 0 < n) {K K' : Set (Vec n)}
    (hK : IsConvexBody K) (hK' : IsConvexBody K')
    (a : Vec n) (A : Matrix (Fin n) (Fin n) ℝ),
    A.det ≠ 0 → K' = {y | a + A.mulVec y ∈ K} →
    let B := data hn hK
    let B' := data hn hK'
    ∀ (φ : Vec n → ℝ≥0∞), Measurable φ →
      (∫⁻ x, φ x ∂B.dS) =
        ∫⁻ y, φ (a + A.mulVec y) *
          ENNReal.ofReal (|A.det| * euclidNorm ((A.transpose)⁻¹.mulVec (B'.ν y))) ∂B'.dS

/-- Finite-dimensional normed state space for Eldan's stochastic localization process at a fixed
point `x ∈ K`: `(θ_t, H_t, m_t, A_t, L_t, f_t(x))`, using plain function types
`Fin n → Fin n → ℝ` (definitionally equal to `Matrix (Fin n) (Fin n) ℝ`) so Lean's standard
`NormedAddCommGroup` and `NormedSpace ℝ` instances apply uniformly. -/
abbrev EldanState (n : ℕ) :=
  Vec n × (Fin n → Fin n → ℝ) × Vec n ×
    (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × ℝ

/-- Real-valued stopped time `min(t, τ(ω))` for `t ≥ 0` and an extended nonnegative random time
`τ : Ω → ℝ≥0∞`. -/
def stopTime {Ω : Type} (t : ℝ) (τ : Ω → ℝ≥0∞) (ω : Ω) : ℝ :=
  if τ ω ≤ ENNReal.ofReal t then (τ ω).toReal else t

/-- **Input 5 — Measurable Localization States and Stopped `C²` Itô Expectation Identities**
(Eldan 2013, `arXiv:1203.0893`, §2 & Lemma 2.1 (13); Song & Zhang 2026, `arXiv:2610.01447v3`,
Def. 4.6, Lemmas 4.7–4.8, proof of Lemma 4.12 p. 29, App. A.1; Karatzas & Shreve 1991,
Thm. 3.3.6; Revuz & Yor 1999, Thm. IV.3.3):

Given a centered isotropic tilted probability density `ρ` on a convex body `K ⊂ ℝ^n` (`n ≥ 1`),
this structure packages a family of measurable localization states
`(θ_t, H_t, Z_t, f_t, m_t, A_t, L_t, S_t)` together with parameter-ball exit times `τ_k`
(increasing to `τ_exp = ⨆ k, τ_k`) and trace hitting times `σ_b` for `{tr L_t ≥ b}`,
satisfying the tilt, moment, exit, and stopped expectation identities supplied by a local
stochastic localization solution (without demanding a pathwise SDE, Brownian motion, or
filtration inside Lean).

The `ito_formula` field supplies the drift and diffusion coefficients in equations `(3.3)–(3.4)`
of this paper for `(θ_t, H_t, m_t, A_t, L_t, f_t(x))` (evaluated at any `x ∈ K`, including
boundary points via Eldan Lemma 2.1 (13) and Song–Zhang App. A.1, with inverse-covariance
coefficients from Song–Zhang proof of Lemma 4.12 p. 29) together with the stopped expectation
form of multidimensional `C²` Itô's formula for an arbitrary `C²` function
`Φ : EldanState n → ℝ` stopped at `τ = τ_k k` or `τ = min (τ_k k) (σ_b b_lvl)`. Nonexplosion
(`τ_exp = ∞` a.s.), the moment bounds on `T_t^p`, the peak bound on `f_t(x)`, the boundary mean
ODE `(3.6)`, the drift bounds and Gronwall–Fatou estimates on `R_t` and `J_t`, and the final
weighted Cauchy–Schwarz inequality with constant `93` are ALL proved in Lean in
`ProjectionLoss/Proofs/LinearField.lean`. -/
structure EldanLocalizationSystem {n : ℕ} (K : Set (Vec n))
    (P : Matrix (Fin n) (Fin n) ℝ) (b : Vec n) (Z : ℝ) (ρ : Vec n → ℝ) where
  Ω : Type
  instMeas : MeasurableSpace Ω
  prob : Measure Ω
  isProb : IsProbabilityMeasure prob
  -- Parameter-ball exit times `τ_k` (increasing to explosion time `τ_exp = ⨆ k, τ_k`)
  -- and trace hitting times `σ_b` for `{tr L_t ≥ b}`:
  τ_k : ℕ → Ω → ℝ≥0∞
  σ_b : ℝ → Ω → ℝ≥0∞
  meas_τ_k : ∀ k, Measurable (τ_k k)
  meas_σ_b : ∀ b_lvl, Measurable (σ_b b_lvl)
  τ_k_mono : ∀ k ω, τ_k k ω ≤ τ_k (k + 1) ω
  τ_k_lt_exp : ∀ k ω, τ_k k ω < ∞ → τ_k k ω < ⨆ j, τ_k j ω
  -- State processes `(θ_t, H_t, Z_t, f_t, m_t, A_t, L_t, S_t)`:
  θ_t : ℝ → Ω → Vec n
  H_t : ℝ → Ω → Matrix (Fin n) (Fin n) ℝ
  Z_t : ℝ → Ω → ℝ
  f_t : ℝ → Ω → Vec n → ℝ
  m_t : ℝ → Ω → Vec n
  A_t : ℝ → Ω → Matrix (Fin n) (Fin n) ℝ
  L_t : ℝ → Ω → Matrix (Fin n) (Fin n) ℝ
  S_t : ℝ → Ω → Fin n → Matrix (Fin n) (Fin n) ℝ
  -- Initial conditions at `t = 0`:
  θ_zero : ∀ ω, θ_t 0 ω = 0
  H_zero : ∀ ω, H_t 0 ω = 0
  f_zero : ∀ ω x, f_t 0 ω x = 1
  m_zero : ∀ ω, m_t 0 ω = 0
  A_zero : ∀ ω, A_t 0 ω = 1
  L_zero : ∀ ω, L_t 0 ω = 1
  -- Local realization properties strictly before explosion `ENNReal.ofReal t < ⨆ j, τ_k j ω`:
  H_psd : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω → (H_t t ω).PosSemidef
  A_posDef : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω → (A_t t ω).PosDef
  L_eq_inv : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω → L_t t ω = (A_t t ω)⁻¹
  tiltedDensity : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω →
    IsTiltedBodyDensity K (P + H_t t ω) (b - θ_t t ω) (Z_t t ω)
      (fun x => f_t t ω x * ρ x)
  tiltedExt_eq : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω → ∀ x ∈ K,
    tiltedExt (P + H_t t ω) (b - θ_t t ω) (Z_t t ω) x = f_t t ω x * tiltedExt P b Z x
  mean_eq : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω →
    LogConcaveEntropy278.Affine.mean (fun x => f_t t ω x * ρ x) = m_t t ω
  cov_eq : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω →
    LogConcaveEntropy278.Affine.cov (fun x => f_t t ω x * ρ x) = A_t t ω
  S_symm : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω →
    ∀ i, (S_t t ω i).transpose = S_t t ω i
  S_eq : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω →
    ∀ i j k,
      S_t t ω i j k = ∫ x,
        ((CFC.sqrt (A_t t ω))⁻¹.mulVec (x - m_t t ω) i) *
        ((CFC.sqrt (A_t t ω))⁻¹.mulVec (x - m_t t ω) j) *
        ((CFC.sqrt (A_t t ω))⁻¹.mulVec (x - m_t t ω) k) *
        (f_t t ω x * ρ x)
  -- Compact-exit and hitting-time characterizations (by path continuity):
  τ_k_exit : ∀ k, ∀ t ≥ 0, ∀ ω, τ_k k ω ≤ ENNReal.ofReal t →
    (k : ℝ) ^ 2 ≤
      euclidNormSq (θ_t (τ_k k ω).toReal ω) + frobNormSq (H_t (τ_k k ω).toReal ω)
  τ_k_bounded : ∀ k, ∃ B_k : ℝ, ∀ s ≥ 0, ∀ ω, ENNReal.ofReal s ≤ τ_k k ω →
    euclidNormSq (θ_t s ω) + frobNormSq (H_t s ω) ≤ (k : ℝ) ^ 2 ∧
    (L_t s ω).trace ≤ B_k ∧ (A_t s ω).trace ≤ B_k
  σ_b_le : ∀ b_lvl, (n : ℝ) < b_lvl → ∀ s ≥ 0, ∀ ω,
    ENNReal.ofReal s ≤ σ_b b_lvl ω → ENNReal.ofReal s < ⨆ j, τ_k j ω →
    (L_t s ω).trace ≤ b_lvl
  σ_b_hit : ∀ b_lvl, (n : ℝ) < b_lvl → ∀ t ≥ 0, ∀ ω,
    σ_b b_lvl ω ≤ ENNReal.ofReal t → σ_b b_lvl ω < ⨆ j, τ_k j ω →
    b_lvl ≤ (L_t (σ_b b_lvl ω).toReal ω).trace
  -- Joint measurability of the processes (and stopped versions):
  meas_θ : Measurable (fun p : ℝ × Ω => θ_t p.1 p.2)
  meas_H : Measurable (fun p : ℝ × Ω => H_t p.1 p.2)
  meas_f : ∀ t ≥ 0, Measurable (fun p : Ω × Vec n => f_t t p.1 p.2)
  meas_f_time : ∀ x ∈ K, Measurable (fun p : ℝ × Ω => f_t p.1 p.2 x)
  meas_m : Measurable (fun p : ℝ × Ω => m_t p.1 p.2)
  meas_A : Measurable (fun p : ℝ × Ω => A_t p.1 p.2)
  meas_L : Measurable (fun p : ℝ × Ω => L_t p.1 p.2)
  meas_S : Measurable (fun p : ℝ × Ω => S_t p.1 p.2)
  -- Generic classical multidimensional Itô's formula for ANY `C²` function `Φ : EldanState n → ℝ`
  -- applied to Eldan's local semimartingale `(3.3)–(3.4)` stopped at `τ = τ_k k` or
  -- `τ = min (τ_k k) (σ_b b_lvl)`:
  ito_formula :
    ∀ (x : Vec n), x ∈ K →
    ∀ (τ : Ω → ℝ≥0∞),
      ((∃ k, τ = τ_k k) ∨ (∃ k b_lvl, (n : ℝ) < b_lvl ∧ τ = fun ω => min (τ_k k ω) (σ_b b_lvl ω))) →
    ∀ (Φ : EldanState n → ℝ)
      (DΦ : EldanState n → EldanState n →L[ℝ] ℝ)
      (D2Φ : EldanState n → EldanState n →L[ℝ] (EldanState n →L[ℝ] ℝ)),
      (∀ z, HasFDerivAt Φ (DΦ z) z) →
      (∀ z, HasFDerivAt DΦ (D2Φ z) z) →
      (∀ v w, Continuous (fun z => D2Φ z v w)) →
      ∀ t ≥ 0,
        let state : ℝ → Ω → EldanState n := fun s ω =>
          (θ_t s ω, H_t s ω, m_t s ω, A_t s ω, L_t s ω, f_t s ω x)
        let drift : ℝ → Ω → EldanState n := fun s ω =>
          let L := L_t s ω
          let A := A_t s ω
          let Lsq := CFC.sqrt L
          (L.mulVec (m_t s ω),
           L,
           0,
           -A,
           Lsq * ((1 : Matrix (Fin n) (Fin n) ℝ) + ∑ i : Fin n, S_t s ω i * S_t s ω i) * Lsq,
           0)
        let diff : ℝ → Ω → Fin n → EldanState n := fun s ω i =>
          let Lsq := CFC.sqrt (L_t s ω)
          let Asq := CFC.sqrt (A_t s ω)
          (Lsq.mulVec (Pi.single i 1),
           0,
           Asq.mulVec (Pi.single i 1),
           Asq * S_t s ω i * Asq,
           -(Lsq * S_t s ω i * Lsq),
           f_t s ω x * (Lsq.mulVec (x - m_t s ω) i))
        let gen : ℝ → Ω → ℝ := fun s ω =>
          if ENNReal.ofReal s < τ ω then
            DΦ (state s ω) (drift s ω) +
              (1 / 2 : ℝ) * ∑ i : Fin n, D2Φ (state s ω) (diff s ω i) (diff s ω i)
          else 0
        Integrable (fun ω => Φ (state (stopTime t τ ω) ω)) prob ∧
        (∀ s ∈ Set.Icc 0 t, Integrable (fun ω => gen s ω) prob) ∧
        Integrable (fun s => ∫ ω, gen s ω ∂prob) (volume.restrict (Set.Ioc 0 t)) ∧
        (∫ ω, Φ (state (stopTime t τ ω) ω) ∂prob) =
          (∫ ω, Φ (state 0 ω) ∂prob) +
            ∫ s in Set.Ioc 0 t, (∫ ω, gen s ω ∂prob)

def StochasticLocalizationInput : Prop :=
  ∀ {n : ℕ}, 0 < n →
    ∀ {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ},
      IsTiltedBodyDensity K P b Z ρ →
      LogConcaveEntropy278.Affine.mean ρ = 0 →
      LogConcaveEntropy278.Affine.cov ρ = 1 →
      Nonempty (EldanLocalizationSystem K P b Z ρ)

/-- Bundle of the five external published and classical inputs used in §§2–3 (and hence
downstream in §§4–10): Liu–Sun–Xiong v2, Klartag–Lehec / Klartag, Letwin, classical convex
boundary calculus (`ConvexBoundaryGeometry`), and local Eldan / Song–Zhang v3 stochastic
localization SDEs with `C²` Itô's formula (`StochasticLocalizationInput`). -/
structure PublishedInputs : Type 1 where
  lsx : LiuSunXiongInput
  kl : KlartagLehecInput
  letwin : LetwinInput
  boundary : ConvexBoundaryGeometry
  localization : StochasticLocalizationInput

end ProjectionLoss

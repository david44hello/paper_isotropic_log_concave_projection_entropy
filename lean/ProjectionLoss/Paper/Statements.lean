-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Defs.Basic
public import ProjectionLoss.Inputs.Published
public import ProjectionLoss.Proofs.Boundary
public import ProjectionLoss.Proofs.LinearField
public import ProjectionLoss.Proofs.FiberPairs
public import ProjectionLoss.Proofs.Profile
public import ProjectionLoss.Proofs.Cor52AndShift
public import ProjectionLoss.Proofs.CubeSharp
public import ProjectionLoss.Proofs.Envelope
public import ProjectionLoss.Proofs.HeatNoise
public import ProjectionLoss.Proofs.Spectrum
public import ProjectionLoss.Proofs.Modulus
public import ProjectionLoss.Proofs.TransportSharp
public import ProjectionLoss.Proofs.SpecParamExist
public import ProjectionLoss.Proofs.Displacement
public import ProjectionLoss.Proofs.ConditionalDisplacement
public import ProjectionLoss.Proofs.SubspaceRank

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

/-!
# Complete Theorem Statements (Version 1)

Every numbered lemma, theorem, corollary, and proposition of the paper, plus the
introductory shift inequality, Equation `(6.4)`, spectral-parameter existence/uniqueness,
and uniform Wasserstein modulus summary.
All constants `c, C, a₀ > 0` are universal (quantified outside all dimensions,
densities, matrices, exponents, and budgets).
-/

/-- **Lemma 2.1 (`lem:boundary`)**: Constant-vector boundary estimate for a quadratic-linear
tilted probability density on a convex body `K ⊂ ℝ^n` (`n ≥ 1`). -/
theorem lem_2_1
    (hlsx : LiuSunXiongInput) (hbdy : ConvexBoundaryGeometry)
    {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (v : Vec n) :
    let B := hbdy.data hn hρ.body
    let a := LogConcaveEntropy278.Affine.mean ρ
    let C := LogConcaveEntropy278.Affine.cov ρ
    (∫ x, (dot (B.ν x) v) ^ 2 / dot (B.ν x) (x - a) * tiltedExt P b Z x ∂B.dS) ≤
      quadForm (C⁻¹ - P) v :=
  lem_2_1_proved hlsx hbdy hn hρ v

/-- **Theorem 3.1 (`th:linear`)**: Centered linear-field boundary estimate on a convex body
`K ⊂ ℝ^n` (`n ≥ 1`) with quadratic-linear tilted density `ρ`. -/
theorem thm_3_1
    (inp : PublishedInputs)
    {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    let B := inp.boundary.data hn hρ.body
    let a := LogConcaveEntropy278.Affine.mean ρ
    let C := LogConcaveEntropy278.Affine.cov ρ
    (∫ x, (dot (B.ν x) (M.mulVec (x - a))) ^ 2 / dot (B.ν x) (x - a) *
        tiltedExt P b Z x ∂B.dS) ≤
      93 * frobNormSq ((CFC.sqrt C)⁻¹ * M * CFC.sqrt C) :=
  thm_3_1_of_lem_2_1 (fun hlsx hbdy {_} hn' {_ _ _ _ _} hρ' v => lem_2_1 hlsx hbdy hn' hρ' v)
    inp hn hρ M

/-- **Theorem 4.1 (`th:pairs`)**: Residual covariance determinant bound from fiber volume moment
`M₁`, and in particular the projection-to-volume ratio `|B| / |K| ≤ (C √(n/k))^k` for an
isotropic convex body `K ⊂ ℝ^d × ℝ^k`. -/
theorem thm_4_1 (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (d k : ℕ), 1 ≤ k →
        ∀ (K : Set (Vec d × Vec k)), IsConvexBody (coordSplit d k ⁻¹' K) →
        ∀ (b : Vec d) (Z_B : ℝ) (pB : Vec d → ℝ),
          IsBaseTilt (baseProj K) b Z_B pB →
          let M₁ := fiberMoment K pB 1
          let p := fiberJointDensity K pB M₁
          let Sig := schurResidualCov p
          (Sig.det) ^ ((1 : ℝ) / (2 * (k : ℝ))) ≤
            C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ)) * M₁ ^ ((1 : ℝ) / (k : ℝ))) ∧
      (∀ (d k : ℕ), 1 ≤ k →
        ∀ (K : Set (Vec d × Vec k)), IsConvexBody (coordSplit d k ⁻¹' K) →
        IsotropicLogConcave (LogConcaveEntropy278.uniform volume (coordSplit d k ⁻¹' K)) →
        volume.real (baseProj K) / volume.real (coordSplit d k ⁻¹' K) ≤
          (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :=
  thm_4_1_of_thm_3_1 (fun inp' {_} hn' {_ _ _ _ _} hρ' M => thm_3_1 inp' hn' hρ' M) inp

/-- **Theorem 5.1 (`th:profile`)**: Functional projection (shadow) bound
`∫_{ℝ^d} sup_{z ∈ ℝ^k} f(y, z) dy ≤ (C √(n/k))^k` for any isotropic log-concave density
(upper semicontinuous representative) and any orthogonal projection deleting `k` dimensions. -/
theorem thm_5_1 (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d k : ℕ), 1 ≤ k →
        ∀ (f : Vec d × Vec k → ℝ), IsotropicLogConcave (f ∘ coordSplit d k) →
          shadowIntegral f ≤ (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k := by
  obtain ⟨C₄, hC₄, h4, _⟩ := thm_4_1 inp
  exact thm_5_1_of_thm_4_1 hC₄ h4

/-- **Theorem 5.1 (arbitrary orthogonal frame)**: Shadow bound along any orthogonal rotation `Q`,
matching the abstract and introduction statement for any codimension-`k` orthogonal projection. -/
theorem thm_5_1_rotated (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d k : ℕ), 1 ≤ k →
        ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
        ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
          shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
            (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k := by
  obtain ⟨C, hC, h5⟩ := thm_5_1 inp
  exact ⟨C, hC, fun d k hk f hf Q hQ => thm_5_1_rotated_of_profile h5 hk hf hQ⟩

/-- **Corollary 5.2 (`cor:loss`)**: For an isotropic log-concave density in dimension `n = d + k`,
deleting the last `k ≥ 1` coordinates reduces the Gaussian entropy deficit by an amount
between zero and `(k/2) log(n/k) + Ck`. -/
theorem cor_5_2 (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d k : ℕ), 1 ≤ k →
        ∀ (f : Vec d × Vec k → ℝ), IsotropicLogConcave (f ∘ coordSplit d k) →
          0 ≤ gaussDeficit (f ∘ coordSplit d k) - gaussDeficit (marginalFst f) ∧
          gaussDeficit (f ∘ coordSplit d k) - gaussDeficit (marginalFst f) ≤
            (k : ℝ) / 2 * Real.log (((d + k : ℕ) : ℝ) / (k : ℝ)) + C * (k : ℝ) := by
  obtain ⟨C, hC, h5⟩ := thm_5_1 inp
  exact cor_5_2_of_profile hC h5

/-- **Introduction shift bound** (Section 1, after `(1.2)`): For any isotropic log-concave density
`f` on `ℝ^n` and any unit vector `v`, `∫ |f(x + t v) - f(x)| dx ≤ C √n |t|`. -/
theorem intro_shift_bound (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (v : Vec n), euclidNorm v = 1 →
        ∀ (t : ℝ),
          (∫ x : Vec n, |f (x + t • v) - f x|) ≤ C * Real.sqrt (n : ℝ) * |t| := by
  obtain ⟨C, hC, h5⟩ := thm_5_1 inp
  exact intro_shift_bound_of_profile hC h5

/-- **Proposition 5.3 (`prop:cube`)**: Sharpness on rotated variance-one cubes.
For `n = k m` (`d = k(m - 1)`, `d + k = k m`), there is an orthogonal rotation deleting `k`
coordinates with `R = (√(m/12))^k` and `D(Y, Z) - D(Y) = (k/2) log m + O(k)`.
Uses ZERO external inputs (only Lean's three standard axioms). -/
theorem prop_5_3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k m : ℕ), 1 ≤ k → 1 ≤ m →
        let d := k * (m - 1)
        ∃ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q ∧
          let f : Vec d × Vec k → ℝ :=
            fun z => rotateDensity Q (isoCubeDensity (d + k)) (coordJoin z.1 z.2)
          shadowIntegral f = (Real.sqrt ((m : ℝ) / 12)) ^ k ∧
          |(gaussDeficit (f ∘ coordSplit d k) - gaussDeficit (marginalFst f)) -
              (k : ℝ) / 2 * Real.log (m : ℝ)| ≤ C * (k : ℝ) :=
  prop_5_3_proved

/-- **Equation `(6.4)` (`eq:noise-det`)**: Determinant envelope bound
`∫ Q_Γ(y) dy ≤ √(e^s det(I + (C₂² n / s) Γ))` for isotropic log-concave `f` in dimension
`n ≥ 1`, every `s > 0` and positive definite `Γ`. -/
theorem eq_noise_det (inp : PublishedInputs) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef →
        ∀ (s : ℝ), 0 < s →
          (∫ y : Vec n, envelopeQ f Γ y) ≤
            Real.sqrt (Real.exp s *
              ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det) := by
  obtain ⟨C₀, hC₀, h5rot⟩ := thm_5_1_rotated inp
  exact eq_noise_det_of_profile hC₀ h5rot

/-- **Lemma 6.1 (`lem:envelope`)**: Logarithmic integral bound
`log ∫ Q_Γ(y) dy ≤ C √(n tr Γ)` for the Gaussian supremum-convolution envelope of an
isotropic log-concave `f` in dimension `n ≥ 1`, with positive definite `Γ`. -/
theorem lem_6_1 (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef →
          Real.log (∫ y : Vec n, envelopeQ f Γ y) ≤ C * Real.sqrt ((n : ℝ) * Γ.trace) := by
  obtain ⟨C₀, hC₀, h5rot⟩ := thm_5_1_rotated inp
  exact lem_6_1_of_profile hC₀ h5rot

/-- **Theorem 6.2 (`th:heat`)**. Given `PublishedInputs`, for isotropic log-concave
sources in dimension `n ≥ 1`, bound the gain from independent noise with log-MGF at most
`uᵀΓu/2` by (6.5) and the directional Fisher information after Gaussian convolution
with covariance `t P_F` (`k ≥ 1`, `t > 0`) by (6.6). -/
theorem thm_6_2 (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (μ : Measure (Vec n)) (Γ : Matrix (Fin n) (Fin n) ℝ),
          IsSubgaussianNoise μ Γ →
          0 ≤ diffEntropy (convolveNoise μ f) - diffEntropy f ∧
          diffEntropy (convolveNoise μ f) - diffEntropy f ≤
            C * Real.sqrt ((n : ℝ) * Γ.trace)) ∧
      (∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (t : ℝ), 0 < t →
          let g := convolveNoise (gaussLaw (t • P_F)) f
          t * subspaceFisher P_F g ≤ 2 * (diffEntropy g - diffEntropy f) ∧
          2 * (diffEntropy g - diffEntropy f) ≤
            C * Real.sqrt ((n : ℝ) * (k : ℝ) * t)) := by
  obtain ⟨C_env, hC_env, henv⟩ := lem_6_1 inp
  exact thm_6_2_of_envelope hC_env henv

/-- **Spectral parameter existence for `(7.1)`**: For every `Γ ⪰ 0`, there is a unique pair
`(s, L)` satisfying `IsNoiseSpecParam Γ hΓ s L`. Uses ZERO external inputs. -/
theorem noiseSpecParam_existsUnique {n : ℕ} (hn : 1 ≤ n)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (hΓ : Γ.PosSemidef) :
    ∃! p : ℝ × ℝ, IsNoiseSpecParam Γ hΓ p.1 p.2 :=
  existsUnique_noiseSpecParam hn Γ hΓ

/-- **Theorem 7.1 (`th:spectrum`)**. Given `PublishedInputs`, take `n ≥ 1`, `Γ ⪰ 0` and
`(s,L)` solving (7.1) for Γ. Adding independent noise with log-MGF bounded by `uᵀΓu/2`
to an isotropic log-concave source increases entropy by at most `L + C s`. With Gaussian
noise `N(0,Γ)` a rotated variance-one cube gains at least `max {c L, L - C s}`. -/
theorem thm_7_1 (inp : PublishedInputs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (Γ : Matrix (Fin n) (Fin n) ℝ) (hΓ : Γ.PosSemidef) (s L : ℝ),
          IsNoiseSpecParam Γ hΓ s L →
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (μ : Measure (Vec n)), IsSubgaussianNoise μ Γ →
              diffEntropy (convolveNoise μ f) - diffEntropy f ≤ L + C * s) ∧
          (∃ (Q : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q ∧
            let X := rotateDensity Q (isoCubeDensity n)
            max (c * L) (L - C * s) ≤
              diffEntropy (convolveNoise (gaussLaw Γ) X) - diffEntropy X) := by
  obtain ⟨C₆, hC₆, hheat, _⟩ := thm_6_2 inp
  obtain ⟨C₂, hC₂, hdet⟩ := eq_noise_det inp
  exact thm_7_1_of_heat_and_det hC₆ hC₂ hheat hdet

/-- **Corollary 7.2 (`cor:ranknoise`)**: Fixed-rank noise `Γ = t P_F` (`t > 0`, `dim F = k ≥ 1`):
over isotropic log-concave sources with independent noise satisfying the log-MGF bound
for this same `Γ`, the largest entropy gain is comparable to `k log(1 + √(n t / k))`, and equals
`(k/2) log(n t / k) + O(k)` when `n t / k ≥ 1`, realized on Gaussian noise and rotated cubes. -/
theorem cor_7_2 (inp : PublishedInputs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (t : ℝ), 0 < t →
          let Γ := t • P_F
          let target := (k : ℝ) * Real.log (1 + Real.sqrt ((n : ℝ) * t / (k : ℝ)))
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (μ : Measure (Vec n)), IsSubgaussianNoise μ Γ →
              diffEntropy (convolveNoise μ f) - diffEntropy f ≤ C * target ∧
              ((n : ℝ) * t / (k : ℝ) ≥ 1 →
                diffEntropy (convolveNoise μ f) - diffEntropy f ≤
                  (k : ℝ) / 2 * Real.log ((n : ℝ) * t / (k : ℝ)) + C * (k : ℝ))) ∧
          (∃ (Q : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q ∧
            let X := rotateDensity Q (isoCubeDensity n)
            let gain := diffEntropy (convolveNoise (gaussLaw Γ) X) - diffEntropy X
            c * target ≤ gain ∧
            ((n : ℝ) * t / (k : ℝ) ≥ 1 →
              (k : ℝ) / 2 * Real.log ((n : ℝ) * t / (k : ℝ)) - C * (k : ℝ) ≤ gain)) := by
  obtain ⟨c, C, hc, hC, h7⟩ := thm_7_1 inp
  exact cor_7_2_of_thm_7_1 hc hC h7

/-- **Theorem 8.1 (`th:modulus`)**: Uniform sharp modulus of continuity of differential entropy
in every Wasserstein distance `1 ≤ p ≤ ∞` (`(8.2)`, `(8.3)`, `(8.4)`), for both conditional
and unconditioned displacements `δ = Y - E[X|Y]` and `δ = Y - X`. -/
theorem thm_8_1 (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
        ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
        ∀ (p : ℝ≥0∞), 1 ≤ p →
          (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
            let δ : Vec n × Vec n → Vec n := fun z => z.2 - μ_X z.2
            lpDispNorm p π δ ≠ ∞ →
            extEntropy ν_Y ≤
              ((diffEntropy f + C * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal)) ∧
          (let δ : Vec n × Vec n → Vec n := fun z => z.2 - z.1;
            lpDispNorm p π δ ≠ ∞ →
            extEntropy ν_Y ≤
              ((diffEntropy f + C * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal))) ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
          Integrable (fun y => euclidNormSq y) ν_Y →
        ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
          (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
            let Sig := dispSecondMoment π (fun z => z.2 - μ_X z.2)
            extEntropy ν_Y ≤
              ((diffEntropy f +
                C * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal)) ∧
          (let Sig := dispSecondMoment π (fun z => z.2 - z.1);
            extEntropy ν_Y ≤
              ((diffEntropy f +
                C * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal))) ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
        ∀ (p : ℝ≥0∞), 1 ≤ p →
          wassersteinDist p f g ≠ ∞ →
          |diffEntropy g - diffEntropy f| ≤
            C * phiModulus p ((n : ℝ) * (wassersteinDist p f g).toReal)) := by
  obtain ⟨C_prof, hC_prof, h5rot⟩ := thm_5_1_rotated inp
  obtain ⟨C_env, hC_env, henv⟩ := lem_6_1 inp
  exact thm_8_1_of_profile_and_envelope hC_prof hC_env h5rot henv

/-- **Proposition 8.2 (`prop:transport-sharp`)**: Simultaneous sharpness across all `1 ≤ p ≤ ∞`
using even isotropic log-concave laws.
Uses ZERO external inputs (only Lean's three standard axioms). -/
theorem prop_8_2 :
    ∃ a₀ c C : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℝ), 0 < a → a < a₀ →
        ∃ (f g : Vec n → ℝ),
          IsotropicLogConcave f ∧ IsEvenDensity f ∧
          IsotropicLogConcave g ∧ IsEvenDensity g ∧
          c * (n : ℝ) * a ≤ diffEntropy g - diffEntropy f ∧
          ∀ (p : ℝ≥0∞), 1 ≤ p →
            wassersteinDist p f g ≠ ∞ ∧
            phiModulus p ((n : ℝ) * (wassersteinDist p f g).toReal) ≤ C * (n : ℝ) * a :=
  prop_8_2_proved

/-- **Spectral parameter existence for `(9.1)`**: For every `Σ ⪰ 0`, there is a unique pair
`(s, L)` satisfying `IsDispSpecParam Σ hΣ s L` (and similarly for `IsDispSpecParamTrunc`).
Uses ZERO external inputs. -/
theorem dispSpecParam_existsUnique {n : ℕ} (hn : 1 ≤ n)
    (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosSemidef) :
    (∃! p : ℝ × ℝ, IsDispSpecParam Sig hSig p.1 p.2) ∧
    (∃! p : ℝ × ℝ, IsDispSpecParamTrunc Sig hSig p.1 p.2) :=
  ⟨existsUnique_dispSpecParam hn Sig hSig, existsUnique_dispSpecParamTrunc hn Sig hSig⟩

/-- **Theorem 9.1 (`th:disp`)**. Given `PublishedInputs`, an isotropic log-concave source
and `Σ ⪰ 0`, use (9.1) for general target densities with finite second moment, and its
truncation for isotropic log-concave targets. Each lower example meets the same matrix
budget for both displacements on one coupling. -/
theorem thm_9_1 (inp : PublishedInputs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosSemidef) (s L : ℝ),
          IsDispSpecParam Sig hSig s L →
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
              Integrable (fun y => euclidNormSq y) ν_Y →
            ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
              (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
                LoewnerLE (dispSecondMoment π (fun z => z.2 - μ_X z.2)) Sig →
                extEntropy ν_Y ≤ ((diffEntropy f + L + C * s : ℝ) : EReal)) ∧
              (LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig →
                extEntropy ν_Y ≤ ((diffEntropy f + L + C * s : ℝ) : EReal))) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ LogConcaveDensity g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            Integrable (fun z => euclidNormSq (z.2 - z.1)) π ∧
            LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig ∧
            (∃ M : Vec n → Vec n, IsCondMean π M ∧
              Integrable (fun z => euclidNormSq (z.2 - M z.2)) π ∧
              LoewnerLE (dispSecondMoment π (fun z => z.2 - M z.2)) Sig) ∧
            max (c * (s + L)) (L - C * s) ≤ diffEntropy g - diffEntropy f)) ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosSemidef) (s L : ℝ),
          IsDispSpecParamTrunc Sig hSig s L →
          (∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
            ∀ (π : Measure (Vec n × Vec n)),
              IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) →
              (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
                LoewnerLE (dispSecondMoment π (fun z => z.2 - μ_X z.2)) Sig →
                diffEntropy g - diffEntropy f ≤ L + C * s) ∧
              (LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig →
                diffEntropy g - diffEntropy f ≤ L + C * s)) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ IsotropicLogConcave g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            Integrable (fun z => euclidNormSq (z.2 - z.1)) π ∧
            LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig ∧
            (∃ M : Vec n → Vec n, IsCondMean π M ∧
              Integrable (fun z => euclidNormSq (z.2 - M z.2)) π ∧
              LoewnerLE (dispSecondMoment π (fun z => z.2 - M z.2)) Sig) ∧
            max (c * (s + L)) (L - C * s) ≤ diffEntropy g - diffEntropy f)) := by
  obtain ⟨C₂, hC₂, hdet⟩ := eq_noise_det inp
  obtain ⟨c, C, hc, hC, hgen, hiso⟩ := thm_9_1_of_det hC₂ hdet
  refine ⟨c, C, hc, hC, ?_, ?_⟩
  · intro n hn S hS s L hspec
    obtain ⟨upper, f, g, π, hf, hg, hπ, hbudget, hgain⟩ := hgen n hn S hS s L hspec
    obtain ⟨hint, hcond⟩ := ConditionalDisplacement.matrix hf.logLaw hg hπ hbudget
    exact ⟨upper, f, g, π, hf, hg, hπ, hint, hbudget, hcond, hgain⟩
  · intro n hn S hS s L hspec
    obtain ⟨upper, f, g, π, hf, hg, hπ, hbudget, hgain⟩ := hiso n hn S hS s L hspec
    obtain ⟨hint, hcond⟩ := ConditionalDisplacement.matrix hf.logLaw hg.logLaw hπ hbudget
    exact ⟨upper, f, g, π, hf, hg, hπ, hint, hbudget, hcond, hgain⟩

/-- **Theorem 10.1 (`th:rank`)**. Given `PublishedInputs`, take an isotropic log-concave
source, a fixed rank-`k` projection, `1 ≤ p ≤ ∞` and `w ≥ 0`. The upper bounds cover
target densities with finite first moment and, for the capped rate, arbitrary isotropic
target densities with finite second moment. In each case one even pair and one coupling
satisfy the range and budget constraints for both displacements. -/
theorem thm_10_1 (inp : PublishedInputs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
          let t := Real.sqrt ((n : ℝ) * (k : ℝ)) * w
          let k32 := (k : ℝ) ^ ((3 : ℝ) / 2)
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
            ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
              (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
                (∀ᵐ z ∂π, InRange P_F (z.2 - μ_X z.2)) →
                lpDispNorm p π (fun z => z.2 - μ_X z.2) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal))) ∧
              ((∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) →
                lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal)))) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ IsEvenDensity f ∧
            LogConcaveDensity g ∧ IsEvenDensity g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
            lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
            (∃ M : Vec n → Vec n, IsCondMean π M ∧
              (∀ᵐ z ∂π, InRange P_F (z.2 - M z.2)) ∧
              lpDispNorm p π (fun z => z.2 - M z.2) ≤ ENNReal.ofReal w) ∧
            (t ≤ k32 → c * phiModulus p t ≤ diffEntropy g - diffEntropy f) ∧
            (k32 ≤ t →
              max (c * (k : ℝ)) ((k : ℝ) * Real.log (t / k32) - C * (k : ℝ)) ≤
                diffEntropy g - diffEntropy f))) ∧
      (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
          let t := Real.sqrt ((n : ℝ) * (k : ℝ)) * min w (Real.sqrt (k : ℝ))
          let k32 := (k : ℝ) ^ ((3 : ℝ) / 2)
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (ν_Y : Measure (Vec n)), IsotropicTarget ν_Y →
            ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
              (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
                (∀ᵐ z ∂π, InRange P_F (z.2 - μ_X z.2)) →
                lpDispNorm p π (fun z => z.2 - μ_X z.2) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal))) ∧
              ((∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) →
                lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal)))) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ IsEvenDensity f ∧
            IsotropicLogConcave g ∧ IsEvenDensity g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
            lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
            (∃ M : Vec n → Vec n, IsCondMean π M ∧
              (∀ᵐ z ∂π, InRange P_F (z.2 - M z.2)) ∧
              lpDispNorm p π (fun z => z.2 - M z.2) ≤ ENNReal.ofReal w) ∧
            (t ≤ k32 → c * phiModulus p t ≤ diffEntropy g - diffEntropy f) ∧
            (k32 ≤ t →
              max (c * (k : ℝ)) ((k : ℝ) * Real.log (t / k32) - C * (k : ℝ)) ≤
                diffEntropy g - diffEntropy f))) := by
  obtain ⟨C₀, hC₀, hprof⟩ := thm_5_1_rotated inp
  obtain ⟨c, C, hc, hC, hgen, hiso⟩ := thm_10_1_of_profile hC₀ hprof
  refine ⟨c, C, hc, hC, ?_, ?_⟩
  · intro n k hk hkn P hP p hp w hw
    obtain ⟨upper, f, g, π, hf, hfe, hg, hge, hπ, hF, hcost, hgain⟩ :=
      hgen n k hk hkn P hP p hp w hw
    have hcond := ConditionalDisplacement.subspace hf.logLaw hg hπ hp hF hcost
    exact ⟨upper, f, g, π, hf, hfe, hg, hge, hπ, hF, hcost, hcond, hgain⟩
  · intro n k hk hkn P hP p hp w hw
    obtain ⟨upper, f, g, π, hf, hfe, hg, hge, hπ, hF, hcost, hgain⟩ :=
      hiso n k hk hkn P hP p hp w hw
    have hcond := ConditionalDisplacement.subspace hf.logLaw hg.logLaw hπ hp hF hcost
    exact ⟨upper, f, g, π, hf, hfe, hg, hge, hπ, hF, hcost, hcond, hgain⟩

/-- **Introduction Wasserstein modulus summary** (Section 1):
Uniformly in `n ≥ 1`, `1 ≤ p ≤ ∞`, `w ≥ 0`, the sharp order of `sup |h(X) - h(Y)|` over
isotropic log-concave pairs with `W_p(X, Y) ≤ w` is `min(Φ_p(n w), n)`. -/
theorem intro_modulus_order (inp : PublishedInputs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
        let target := min (phiModulus p ((n : ℝ) * w)) (n : ℝ)
        (∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
          wassersteinDist p f g ≤ ENNReal.ofReal w →
          |diffEntropy g - diffEntropy f| ≤ C * target) ∧
        (∃ (f g : Vec n → ℝ), IsotropicLogConcave f ∧ IsotropicLogConcave g ∧
          wassersteinDist p f g ≤ ENNReal.ofReal w ∧
          c * target ≤ |diffEntropy g - diffEntropy f|) := by
  obtain ⟨C₀, hC₀, hprof⟩ := thm_5_1_rotated inp
  exact intro_modulus_order_of_profile hC₀ hprof

end ProjectionLoss

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers
public import ProjectionLoss.Proofs.Envelope
public import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Pi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder BigOperators

namespace ProjectionLoss

/-!
# Section 6: Theorem 6.2 (`thm_6_2`) — Entropy Gain under Subgaussian and Subspace Gaussian Noise

We prove `thm_6_2_of_envelope` directly from Lemma 6.1 (`henv`) and the existing
`LogConcaveEntropy278` noise/tilt/Gibbs machinery:
1. Subgaussian noise finite second moments and `Γ + ε • 1` regularization.
2. Pushforward representation `gaussLaw Γ = (Measure.pi (N(0,1))).map ((CFC.sqrt Γ).mulVec)`
   and `IsSubgaussianNoise (gaussLaw Γ) Γ`.
3. Hahn–Banach hypograph Jensen inequality for `log f` under the explicit conditional law
   `p_y(w) = f(y - w) / g(y)`.
4. Gibbs comparison against `envelopeQ f Γ` (`(6.7)`) and linear-tilt Donsker–Varadhan bound
   on each conditional law via `LogConcaveEntropy278.sq_integral_mul_le_of_subgaussian`.
5. Score identity along `F` via 1D Gaussian translation differentiation under the integral sign,
   yielding `t * subspaceFisher P_F g ≤ 2 * (diffEntropy g - diffEntropy f)`.
-/

/-! ## Section 1: Subgaussian noise moments and Gaussian law properties -/

/-- Elementary bound `t^2 ≤ 2 * (exp t + exp (-t))` for all `t : ℝ`. -/
private theorem sq_le_two_mul_exp_add_exp_neg (t : ℝ) :
    t ^ 2 ≤ 2 * (Real.exp t + Real.exp (-t)) := by
  have hpos : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * Real.exp x := fun x hx => by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  rcases le_total 0 t with ht | ht
  · linarith [hpos t ht, Real.exp_pos (-t)]
  · have h := hpos (-t) (neg_nonneg.mpr ht)
    rw [neg_sq] at h
    linarith [Real.exp_pos t]

/-- Every subgaussian noise law has finite coordinate second moments. -/
theorem IsSubgaussianNoise.integrable_sq {n : ℕ} {μ : Measure (Vec n)}
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ) (i : Fin n) :
    Integrable (fun w : Vec n => w i ^ 2) μ := by
  have h1 := hμ.mgfInt (Pi.single i 1)
  have h2 := hμ.mgfInt (-(Pi.single i 1))
  have hdom : Integrable (fun w : Vec n => 2 * (Real.exp (w i) + Real.exp (-w i))) μ := by
    have he1 : (fun w : Vec n => Real.exp (dot (Pi.single i 1) w)) = fun w => Real.exp (w i) := by
      funext w; congr 1
      simp only [dot]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    have he2 : (fun w : Vec n => Real.exp (dot (-(Pi.single i 1)) w)) = fun w => Real.exp (-w i) := by
      funext w; congr 1
      simp only [dot, Pi.neg_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [he1] at h1
    rw [he2] at h2
    exact (h1.add h2).const_mul 2
  refine hdom.mono' (continuous_apply i |>.pow 2).aestronglyMeasurable (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_two_mul_exp_add_exp_neg (w i)

/-- Every subgaussian noise law has finite coordinate first moments. -/
theorem IsSubgaussianNoise.integrable_coord {n : ℕ} {μ : Measure (Vec n)}
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ) (i : Fin n) :
    Integrable (fun w : Vec n => w i) μ := by
  have := hμ.prob
  refine ((hμ.integrable_sq i).add (integrable_const (1 : ℝ))).mono'
    (continuous_apply i).aestronglyMeasurable (.of_forall fun w => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|w i| - 1), sq_abs (w i), abs_nonneg (w i)]

/-- Adding `ε • 1` (`ε > 0`) to a PSD matrix yields a `PosDef` matrix while preserving
`IsSubgaussianNoise`. -/
theorem IsSubgaussianNoise.add_eps {n : ℕ} {μ : Measure (Vec n)}
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ) {ε : ℝ} (hε : 0 < ε) :
    (Γ + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
      IsSubgaussianNoise μ (Γ + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hpd : (Γ + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hμ.psd.isHermitian.add (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one]), fun x hx => ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ star x ⬝ᵥ Γ.mulVec x :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hμ.psd).2 x
    have h2 : 0 < star x ⬝ᵥ x := by
      have hne : ∃ i, x i ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      obtain ⟨i, hi⟩ := hne
      simp only [star_trivial, dotProduct]
      calc 0 < x i * x i := mul_self_pos.mpr hi
        _ ≤ ∑ j : Fin n, x j * x j :=
            Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    linarith [mul_pos hε h2]
  refine ⟨hpd, hμ.prob, hpd.posSemidef, hμ.mgfInt, fun u => ?_⟩
  refine (hμ.mgfBound u).trans ?_
  have hq : quadForm (Γ + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) u =
      quadForm Γ u + ε * euclidNormSq u := by
    simp only [quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [dot_comm, dot_add_left, dot_comm (Γ.mulVec u), dot_smul_left, dot_self]
  rw [hq]
  linarith [mul_nonneg hε.le (euclidNormSq_nonneg u)]

/-- Pushforward representation of `gaussLaw Γ` as the image of i.i.d. standard 1D Gaussians
under `(CFC.sqrt Γ).mulVec`. -/
theorem gaussLaw_eq_map_pi {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) :
    gaussLaw Γ =
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1 : Measure ℝ)).map
        (fun z : Vec n => (CFC.sqrt Γ).mulVec z) := by
  unfold gaussLaw
  rw [ProbabilityTheory.multivariateGaussian, ← ProbabilityTheory.map_pi_eq_stdGaussian]
  have h1 : Measurable (fromEuclid (n := n)) :=
    (fromEuclid (n := n)).toContinuousLinearEquiv.continuous.measurable
  have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      (0 : EuclideanSpace ℝ (Fin n)) + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Γ) x) := by
    fun_prop
  have h3 : Measurable (MeasurableEquiv.toLp 2 (Vec n)) :=
    (MeasurableEquiv.toLp 2 (Vec n)).measurable
  rw [Measure.map_map h1 h2]
  have h2' : (Measure.pi fun _ : Fin n => (gaussianReal 0 1 : Measure ℝ)).map
      (WithLp.toLp 2) =
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1 : Measure ℝ)).map
        ⇑(MeasurableEquiv.toLp 2 (Vec n)) := rfl
  rw [h2', Measure.map_map (h1.comp h2) h3]
  congr 1
  funext z
  simp only [Function.comp_apply, zero_add]
  funext i
  simp [fromEuclid, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Every centered multivariate Gaussian law with PSD covariance `Γ` is subgaussian with proxy `Γ`. -/
theorem isSubgaussianNoise_gaussLaw {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosSemidef) :
    IsSubgaussianNoise (gaussLaw Γ) Γ := by
  have hmap := gaussLaw_eq_map_pi Γ
  have hmeas_L : Measurable (fun z : Vec n => (CFC.sqrt Γ).mulVec z) :=
    (CFC.sqrt Γ).mulVecLin.continuous_of_finiteDimensional.measurable
  have hprob : IsProbabilityMeasure (gaussLaw Γ) := by
    rw [hmap]
    exact ⟨by rw [Measure.map_apply hmeas_L MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsqrt_symm : (CFC.sqrt Γ).transpose = CFC.sqrt Γ := by
    have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Γ)).isHermitian.eq
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hsqrt_sq : CFC.sqrt Γ * CFC.sqrt Γ = Γ := CFC.sqrt_mul_sqrt_self Γ hΓ.nonneg
  have hexp_pull : ∀ (u z : Vec n),
      Real.exp (dot u ((CFC.sqrt Γ).mulVec z)) =
        ∏ i : Fin n, Real.exp (((CFC.sqrt Γ).mulVec u i) * z i) := fun u z => by
    rw [← Real.exp_sum]
    congr 1
    rw [dot_comm, dot_mulVec_transpose, hsqrt_symm, dot_comm]
    rfl
  have hcont_exp : ∀ u : Vec n, Continuous (fun w : Vec n => Real.exp (dot u w)) := fun u => by
    unfold dot; fun_prop
  refine ⟨hprob, hΓ, fun u => ?_, fun u => ?_⟩
  · rw [hmap, integrable_map_measure (hcont_exp u).aestronglyMeasurable hmeas_L.aemeasurable]
    have hcomp : ((fun w : Vec n => Real.exp (dot u w)) ∘ fun z : Vec n => (CFC.sqrt Γ).mulVec z) =
        fun z => ∏ i : Fin n, Real.exp (((CFC.sqrt Γ).mulVec u i) * z i) :=
      funext (hexp_pull u)
    rw [hcomp]
    exact Integrable.fintype_prod (f := fun (i : Fin n) (t : ℝ) =>
      Real.exp (((CFC.sqrt Γ).mulVec u i) * t))
      (fun i => ProbabilityTheory.integrable_exp_mul_gaussianReal _)
  · rw [hmap, integral_map hmeas_L.aemeasurable (hcont_exp u).aestronglyMeasurable]
    have hcomp : (fun z : Vec n => Real.exp (dot u ((CFC.sqrt Γ).mulVec z))) =
        fun z => ∏ i : Fin n, Real.exp (((CFC.sqrt Γ).mulVec u i) * z i) :=
      funext (hexp_pull u)
    rw [hcomp, integral_fintype_prod_eq_prod (f := fun (i : Fin n) (t : ℝ) =>
      Real.exp (((CFC.sqrt Γ).mulVec u i) * t))]
    have hmgf1 : ∀ c : ℝ, (∫ t : ℝ, Real.exp (c * t) ∂gaussianReal 0 1) = Real.exp (c ^ 2 / 2) := by
      intro c
      have h := congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) c
      simpa [ProbabilityTheory.mgf] using h
    simp_rw [hmgf1, ← Real.exp_sum, Real.log_exp]
    have hsum : (∑ i : Fin n, ((CFC.sqrt Γ).mulVec u i) ^ 2 / 2) = quadForm Γ u / 2 := by
      rw [← Finset.sum_div]
      congr 1
      change euclidNormSq ((CFC.sqrt Γ).mulVec u) = quadForm Γ u
      rw [← dot_self, dot_mulVec_transpose, hsqrt_symm, Matrix.mulVec_mulVec, hsqrt_sq, quadForm]
    rw [hsum]

/-- Every orthogonal projection matrix is positive semidefinite. -/
theorem IsOrthProj.posSemidef {n k : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P k) :
    P.PosSemidef := by
  have heq : P = P.conjTranspose * P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP.1, hP.2.1]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- Square root of `t • P_F` (`t ≥ 0`) for an orthogonal projection `P_F` is `√t • P_F`. -/
theorem IsOrthProj.sqrt_smul {n k : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P k)
    {t : ℝ} (ht : 0 ≤ t) :
    CFC.sqrt (t • P) = Real.sqrt t • P := by
  have h1 : (Real.sqrt t • P) * (Real.sqrt t • P) = t • P := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ht, hP.2.1]
  have hnn : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ Real.sqrt t • P :=
    Matrix.nonneg_iff_posSemidef.mpr (hP.posSemidef.smul (Real.sqrt_nonneg t))
  rw [← h1, ← sq]
  exact CFC.sqrt_sq (Real.sqrt t • P) hnn

/-! ## Section 2: Hahn–Banach hypograph Jensen inequality for log-concave densities -/

/-- If `ν` is a probability measure and `Z` is integrable taking values a.e. in a closed convex
subset `H` of a finite-dimensional real normed space `E`, then `∫ Z ∂ν ∈ H`. -/
theorem integral_mem_closed_convex {Ω E : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Set E} (hHcvx : Convex ℝ H) (hHcl : IsClosed H)
    {Z : Ω → E} (hZ_int : Integrable Z ν) (hZ_mem : ∀ᵐ ω ∂ν, Z ω ∈ H) :
    (∫ ω, Z ω ∂ν) ∈ H := by
  by_contra hnot
  obtain ⟨L, c, hLH, hcZ⟩ := geometric_hahn_banach_closed_point hHcvx hHcl hnot
  have hL_eq : L (∫ ω, Z ω ∂ν) = ∫ ω, L (Z ω) ∂ν :=
    L.integral_comp_comm hZ_int |>.symm
  have hle : (∫ ω, L (Z ω) ∂ν) ≤ c := by
    calc (∫ ω, L (Z ω) ∂ν)
        ≤ ∫ _ω, c ∂ν :=
          integral_mono_ae (L.integrable_comp hZ_int) (integrable_const c)
            (hZ_mem.mono fun ω hω => (hLH _ hω).le)
      _ = c := by rw [integral_const, probReal_univ, one_smul]
  linarith [hL_eq, hle, hcZ]

/-- Jensen's inequality for `log f` where `f` is a `LogConcaveDensity`: for any probability
measure `ν` on `Vec n` with `f(X) > 0` `ν`-a.e., `X` integrable, and `log(f(X))` integrable,
we have `0 < f(∫ X dν)` and `∫ log(f(X)) dν ≤ log(f(∫ X dν))`. -/
theorem jensen_log_concave_density {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → Vec n} (hX_int : Integrable X ν)
    (hpos : ∀ᵐ ω ∂ν, 0 < f (X ω))
    (hlog_int : Integrable (fun ω => Real.log (f (X ω))) ν) :
    0 < f (∫ ω, X ω ∂ν) ∧ (∫ ω, Real.log (f (X ω)) ∂ν) ≤ Real.log (f (∫ ω, X ω ∂ν)) := by
  -- The hypograph `H = {(x, r) | exp r ≤ f x}` is closed and convex!
  let H : Set (Vec n × ℝ) := {p | Real.exp p.2 ≤ f p.1}
  have hH_closed : IsClosed H := by
    rw [← isOpen_compl_iff]
    have hcompl : Hᶜ = {p : Vec n × ℝ | f p.1 < Real.exp p.2} := by ext p; simp [H]
    rw [hcompl, isOpen_iff_mem_nhds]
    intro p hp
    have hp' : f p.1 < Real.exp p.2 := hp
    have hmid : f p.1 < (f p.1 + Real.exp p.2) / 2 := by linarith
    have h1 : ∀ᶠ q : Vec n × ℝ in 𝓝 p, f q.1 < (f p.1 + Real.exp p.2) / 2 :=
      continuous_fst.continuousAt.eventually (hf.upper p.1 _ hmid)
    have h2 : ∀ᶠ q : Vec n × ℝ in 𝓝 p, (f p.1 + Real.exp p.2) / 2 < Real.exp q.2 :=
      (Real.continuous_exp.comp continuous_snd).continuousAt.eventually
        (isOpen_Ioi.mem_nhds (by change (f p.1 + Real.exp p.2) / 2 < Real.exp p.2; linarith))
    filter_upwards [h1, h2] with q hq1 hq2
    exact lt_trans hq1 hq2
  have hH_cvx : Convex ℝ H := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have h1_pos : 0 < f p₁.1 := lt_of_lt_of_le (Real.exp_pos p₁.2) hp₁
    have h2_pos : 0 < f p₂.1 := lt_of_lt_of_le (Real.exp_pos p₂.2) hp₂
    have hpos_ab : 0 < f (a • p₁.1 + b • p₂.1) := hf.concave.1 h1_pos h2_pos ha hb hab
    have hlog := hf.concave.2 h1_pos h2_pos ha hb hab
    have hl1 : p₁.2 ≤ Real.log (f p₁.1) := by
      have := Real.log_le_log (Real.exp_pos p₁.2) hp₁; rwa [Real.log_exp] at this
    have hl2 : p₂.2 ≤ Real.log (f p₂.1) := by
      have := Real.log_le_log (Real.exp_pos p₂.2) hp₂; rwa [Real.log_exp] at this
    simp only [smul_eq_mul] at hlog
    have hle : a * p₁.2 + b * p₂.2 ≤ Real.log (f (a • p₁.1 + b • p₂.1)) := by
      calc a * p₁.2 + b * p₂.2 ≤ a * Real.log (f p₁.1) + b * Real.log (f p₂.1) :=
            add_le_add (mul_le_mul_of_nonneg_left hl1 ha) (mul_le_mul_of_nonneg_left hl2 hb)
        _ ≤ Real.log (f (a • p₁.1 + b • p₂.1)) := hlog
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_log hpos_ab] at hexp
  let Z : Ω → Vec n × ℝ := fun ω => (X ω, Real.log (f (X ω)))
  have hZ_int : Integrable Z ν := hX_int.prodMk hlog_int
  have hZ_mem : ∀ᵐ ω ∂ν, Z ω ∈ H := hpos.mono fun ω hω => by
    change Real.exp (Real.log (f (X ω))) ≤ f (X ω)
    rw [Real.exp_log hω]
  have hmem := integral_mem_closed_convex hH_cvx hH_closed hZ_int hZ_mem
  have hint_Z : (∫ ω, Z ω ∂ν) = (∫ ω, X ω ∂ν, ∫ ω, Real.log (f (X ω)) ∂ν) :=
    Prod.ext ((ContinuousLinearMap.fst ℝ (Vec n) ℝ).integral_comp_comm hZ_int).symm
      ((ContinuousLinearMap.snd ℝ (Vec n) ℝ).integral_comp_comm hZ_int).symm
  rw [hint_Z] at hmem
  have hmem' : Real.exp (∫ ω, Real.log (f (X ω)) ∂ν) ≤ f (∫ ω, X ω ∂ν) := hmem
  have hpos_m : 0 < f (∫ ω, X ω ∂ν) := lt_of_lt_of_le (Real.exp_pos _) hmem'
  refine ⟨hpos_m, ?_⟩
  have hlog_m := Real.log_le_log (Real.exp_pos _) hmem'
  rwa [Real.log_exp] at hlog_m

/-! ## Section 3: Explicit conditional law, envelope comparison, and Donsker–Varadhan tilt -/

/-- Explicit conditional density of noise `W` given observation `Y = y` relative to `μ`:
`p_y(w) = f(y - w) / g(y)`. -/
def condNoiseDensity {n : ℕ} (μ : Measure (Vec n)) (f : Vec n → ℝ) (y w : Vec n) : ℝ :=
  f (y - w) / convolveNoise μ f y

/-- Explicit conditional mean `E[W | Y = y]` coordinatewise. -/
def condNoiseMean {n : ℕ} (μ : Measure (Vec n)) (f : Vec n → ℝ) (y : Vec n) : Vec n :=
  fun i => ∫ w, w i * condNoiseDensity μ f y w ∂μ

/-- Helper: shear measure-preserving map `(w, y) ↦ (w, y - w)` on `μ.prod volume`. -/
private theorem measurePreserving_noiseShear' {n : ℕ} (μ : Measure (Vec n))
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Vec n × Vec n => (z.1, z.2 - z.1))
      (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).skew_product (g := fun w y => y - w)
    (measurable_snd.sub measurable_fst)
    (.of_forall fun w => (measurePreserving_sub_right volume w).map_eq)

/-- Joint integrability of `w i ^ 2 * f (y - w)` and `w i * f (y - w)` on `μ.prod volume`. -/
private theorem integrable_noiseJoint_mul_sq {n : ℕ} {μ : Measure (Vec n)}
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ)
    {f : Vec n → ℝ} (hf : LogConcaveDensity f) (i : Fin n) :
    Integrable (fun z : Vec n × Vec n => z.1 i ^ 2 * LogConcaveEntropy278.noiseJoint f z)
      (μ.prod volume) := by
  have := hμ.prob
  have hb : Integrable (fun z : Vec n × Vec n => z.1 i ^ 2 * f z.2) (μ.prod volume) :=
    (hμ.integrable_sq i).mul_prod hf.law.integrable
  exact (measurePreserving_noiseShear' μ).integrable_comp_of_integrable hb

private theorem integrable_noiseJoint_mul_coord {n : ℕ} {μ : Measure (Vec n)}
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ)
    {f : Vec n → ℝ} (hf : LogConcaveDensity f) (i : Fin n) :
    Integrable (fun z : Vec n × Vec n => z.1 i * LogConcaveEntropy278.noiseJoint f z)
      (μ.prod volume) := by
  have := hμ.prob
  have hb : Integrable (fun z : Vec n × Vec n => z.1 i * f z.2) (μ.prod volume) :=
    (hμ.integrable_coord i).mul_prod hf.law.integrable
  exact (measurePreserving_noiseShear' μ).integrable_comp_of_integrable hb

/-- **Inequality B (Donsker–Varadhan / linear tilt on every conditional law)**:
For any subgaussian noise `(μ, Γ)`, for a.e. `y` with `g y > 0`, and EVERY `u : Vec n`,
`(dot u (condNoiseMean μ f y))^2 ≤ 2 * quadForm Γ u * kl μ (condNoiseDensity μ f y) 1`. -/
theorem condNoiseMean_dot_sq_le_two_kl {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {μ : Measure (Vec n)} {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ) :
    ∀ᵐ y : Vec n, 0 < convolveNoise μ f y →
      LogConcaveEntropy278.Law μ (condNoiseDensity μ f y) ∧
      (∀ u : Vec n, (dot u (condNoiseMean μ f y)) ^ 2 ≤
        2 * quadForm Γ u * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) := by
  have := hμ.prob
  have hp := LogConcaveEntropy278.law_noiseJoint μ hf.law
  have hint_all_coord : ∀ᵐ y : Vec n, ∀ i : Fin n,
      Integrable (fun w : Vec n => w i * LogConcaveEntropy278.noiseJoint f (w, y)) μ :=
    ae_all_iff.mpr fun i => (integrable_noiseJoint_mul_coord hμ hf i).prod_left_ae
  filter_upwards [hp.integrable.prod_left_ae, hp.logInt.prod_left_ae, hint_all_coord]
    with y hy_int hy_log hy_coord hy_pos
  have hlaw_p : LogConcaveEntropy278.Law μ (condNoiseDensity μ f y) := by
    refine ⟨fun w => div_nonneg (hf.nonneg _) hy_pos.le, hy_int.div_const _, ?_, ?_⟩
    · change (∫ w, f (y - w) / convolveNoise μ f y ∂μ) = 1
      rw [integral_div]
      exact div_self hy_pos.ne'
    · have heq : (fun w => condNoiseDensity μ f y w * Real.log (condNoiseDensity μ f y w)) =
          fun w => (convolveNoise μ f y)⁻¹ * (LogConcaveEntropy278.noiseJoint f (w, y) *
            Real.log (LogConcaveEntropy278.noiseJoint f (w, y))) -
            (Real.log (convolveNoise μ f y) / convolveNoise μ f y) *
              LogConcaveEntropy278.noiseJoint f (w, y) := by
        funext w
        simp only [condNoiseDensity, LogConcaveEntropy278.noiseJoint]
        rcases (hf.nonneg (y - w)).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [Real.log_div hpos.ne' hy_pos.ne']
          ring
      rw [heq]
      exact (hy_log.const_mul _).sub (hy_int.const_mul _)
  refine ⟨hlaw_p, fun u => ?_⟩
  have hlaw_1 : LogConcaveEntropy278.Law μ (fun _ : Vec n => (1 : ℝ)) :=
    ⟨fun _ => zero_le_one, integrable_const 1, by simp, by simp⟩
  have ht_int : Integrable (fun w => condNoiseDensity μ f y w * dot u w) μ := by
    have heq : (fun w => condNoiseDensity μ f y w * dot u w) =
        fun w => ∑ i : Fin n, (u i / convolveNoise μ f y) *
          (w i * LogConcaveEntropy278.noiseJoint f (w, y)) := by
      funext w
      simp only [condNoiseDensity, dot, LogConcaveEntropy278.noiseJoint, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ => (hy_coord i).const_mul _
  have hv_nn : 0 ≤ quadForm Γ u := by
    simpa [quadForm, dot, dotProduct] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hμ.psd).2 u
  have hsq := LogConcaveEntropy278.sq_integral_mul_le_of_subgaussian hlaw_p hlaw_1
    (.of_forall fun _ _ => zero_lt_one)
    (by simp)
    ht_int hv_nn
    (fun s => by
      have h1 := hμ.mgfInt (s • u)
      refine h1.congr (.of_forall fun w => ?_)
      simp only [one_mul, dot_smul_left])
    (fun s => by
      have h1 := hμ.mgfBound (s • u)
      have hq : quadForm Γ (s • u) = quadForm Γ u * s ^ 2 := by
        simp only [quadForm, Matrix.mulVec_smul, dot_smul_left, dot_smul_right]; ring
      have heq : (∫ w, 1 * Real.exp (s * dot u w) ∂μ) = ∫ w, Real.exp (dot (s • u) w) ∂μ := by
        congr 1; funext w; simp [dot_smul_left]
      rw [heq]
      linarith [h1, hq])
  have hmean_eq : (∫ w, condNoiseDensity μ f y w * dot u w ∂μ) = dot u (condNoiseMean μ f y) := by
    have heq : (fun w => condNoiseDensity μ f y w * dot u w) =
        fun w => ∑ i : Fin n, u i * (w i * condNoiseDensity μ f y w) := by
      funext w
      simp only [dot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, integral_finsetSum _ fun i _ => by
      have h1 : Integrable (fun w => w i * condNoiseDensity μ f y w) μ := by
        refine ((hy_coord i).div_const (convolveNoise μ f y)).congr (.of_forall fun w => ?_)
        simp [condNoiseDensity, LogConcaveEntropy278.noiseJoint, mul_div_assoc]
      exact h1.const_mul (u i)]
    simp only [integral_const_mul, dot, condNoiseMean]
  rwa [hmean_eq] at hsq

/-- Helper: `∫ y, g y * kl μ (condNoiseDensity μ f y) 1 = diffEntropy g - diffEntropy f`. -/
theorem integral_mul_cond_kl_eq_entropy_sub {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {μ : Measure (Vec n)} {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ) :
    Integrable (fun y : Vec n =>
      convolveNoise μ f y * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) volume ∧
    (∫ y : Vec n, convolveNoise μ f y *
        LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) =
      diffEntropy (convolveNoise μ f) - diffEntropy f := by
  have := hμ.prob
  obtain ⟨_, _, hM⟩ := hf.mode
  have hg := LogConcaveEntropy278.law_noiseOutput μ hf.law hM hf.moments hμ.integrable_sq
  have hg_nn : ∀ y : Vec n, 0 ≤ convolveNoise μ f y := hg.nonneg
  have hkl_int := LogConcaveEntropy278.integrable_mul_log_div_noiseOutput μ hf.law hf.upper.measurable hg
  have hkl_eq := LogConcaveEntropy278.kl_noise_eq_entropy_sub_of_finiteSecondMoments μ hf.law
    hf.upper.measurable hM hf.moments hμ.integrable_sq
  have hfn_ae : (fun y : Vec n =>
      convolveNoise μ f y * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) =ᵐ[volume]
      fun y : Vec n => ∫ w, LogConcaveEntropy278.noiseJoint f (w, y) *
        Real.log (LogConcaveEntropy278.noiseJoint f (w, y) / convolveNoise μ f y) ∂μ := by
    filter_upwards [hkl_int.prod_left_ae, (LogConcaveEntropy278.law_noiseJoint μ hf.law).integrable.prod_left_ae]
      with y hy_kl hy_j
    rcases (hg_nn y).eq_or_lt with hg0 | hgpos
    · rw [← hg0, zero_mul]
      have hz := (integral_eq_zero_iff_of_nonneg (fun w => hf.nonneg (y - w)) hy_j).mp hg0.symm
      symm
      refine integral_eq_zero_of_ae (hz.mono fun w hw => ?_)
      simp [LogConcaveEntropy278.noiseJoint, hw]
    · simp only [LogConcaveEntropy278.kl, div_one, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun w => ?_)
      simp only [condNoiseDensity, LogConcaveEntropy278.noiseJoint]
      field_simp [hgpos.ne']
  have hint : Integrable (fun y : Vec n =>
      convolveNoise μ f y * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) volume :=
    hkl_int.integral_prod_right.congr hfn_ae.symm
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae hfn_ae]
  change (∫ y : Vec n, ∫ w : Vec n, LogConcaveEntropy278.noiseJoint f (w, y) *
      Real.log (LogConcaveEntropy278.noiseJoint f (w, y) / LogConcaveEntropy278.noiseOutput μ f y) ∂μ) = _
  rw [← integral_prod_symm _ hkl_int]
  exact hkl_eq

/-- For `Γ.PosDef`, the integrated conditional quadratic form is at most `2 * (h(g) - h(f))`. -/
theorem integral_condQuad_le_two_entropy_sub {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {μ : Measure (Vec n)} {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ)
    (hΓ : Γ.PosDef) :
    Integrable (fun y : Vec n =>
      quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y) volume ∧
    (∫ y : Vec n, quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y) ≤
      2 * (diffEntropy (convolveNoise μ f) - diffEntropy f) := by
  have := hμ.prob
  obtain ⟨_, _, hM⟩ := hf.mode
  have hg := LogConcaveEntropy278.law_noiseOutput μ hf.law hM hf.moments hμ.integrable_sq
  have hg_nn : ∀ y : Vec n, 0 ≤ convolveNoise μ f y := hg.nonneg
  have ⟨hkl_int, hkl_val⟩ := integral_mul_cond_kl_eq_entropy_sub hf hμ
  have hΓinv_pd := hΓ.inv
  have hΓinv_symm : Γ⁻¹.transpose = Γ⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓinv_pd.isHermitian.eq
  have hΓ_mul_inv : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv Γ (isUnit_iff_ne_zero.mpr hΓ.det_pos.ne')
  have hq_nn : ∀ z : Vec n, 0 ≤ quadForm Γ⁻¹ z := fun z => by
    simpa [quadForm, dot, dotProduct] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓinv_pd.posSemidef).2 z
  -- Pointwise a.e. bound `quadForm Γ⁻¹ (m_W y) * g y ≤ 2 * g y * kl μ p_y 1`:
  have hae_le : ∀ᵐ y : Vec n,
      quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y ≤
        2 * (convolveNoise μ f y * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) := by
    filter_upwards [condNoiseMean_dot_sq_le_two_kl hf hμ] with y hy
    rcases (hg_nn y).eq_or_lt with hg0 | hgpos
    · rw [← hg0]; simp
    · obtain ⟨hlaw_p, hbound⟩ := hy hgpos
      let m := condNoiseMean μ f y
      let u := Γ⁻¹.mulVec m
      have hdot_eq : dot u m = quadForm Γ⁻¹ m := by
        rw [dot_comm]; rfl
      have hq_eq : quadForm Γ u = quadForm Γ⁻¹ m := by
        simp only [quadForm, u, Matrix.mulVec_mulVec, hΓ_mul_inv, Matrix.one_mulVec, dot_comm]
      have h1 := hbound u
      rw [hdot_eq, hq_eq] at h1
      have hkl_nn : 0 ≤ LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1) :=
        LogConcaveEntropy278.kl_nonneg hlaw_p (integrable_const 1) (by simp)
          (.of_forall fun _ => zero_le_one) (.of_forall fun _ _ => zero_lt_one) (by simp)
      have hq_le : quadForm Γ⁻¹ m ≤
          2 * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1) := by
        rcases (hq_nn m).eq_or_lt with h0 | hpos
        · rw [← h0]; linarith
        · have h1' : quadForm Γ⁻¹ m * quadForm Γ⁻¹ m ≤
              (2 * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) * quadForm Γ⁻¹ m := by
            nlinarith
          exact le_of_mul_le_mul_right h1' hpos
      have hmul := mul_le_mul_of_nonneg_right hq_le hgpos.le
      linarith
  -- Measurability of `condNoiseMean`:
  have hmeas_g : Measurable (convolveNoise μ f) :=
    ((hf.upper.measurable.comp (measurable_snd.sub measurable_fst)).stronglyMeasurable.integral_prod_left'
      (μ := μ)).measurable
  have hmeas_m : ∀ i : Fin n, Measurable (fun y : Vec n => condNoiseMean μ f y i) := fun i => by
    have hm1 : Measurable (fun z : Vec n × Vec n => z.1 i) := by fun_prop
    have hm2 : Measurable (fun z : Vec n × Vec n => f (z.2 - z.1) / convolveNoise μ f z.2) :=
      (hf.upper.measurable.comp (measurable_snd.sub measurable_fst)).div (hmeas_g.comp measurable_snd)
    have h1 : Measurable (fun z : Vec n × Vec n => z.1 i * (f (z.2 - z.1) / convolveNoise μ f z.2)) :=
      hm1.mul hm2
    exact (h1.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hmeas_q : Measurable (fun y : Vec n => quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y) := by
    have hq_m : Measurable (fun y : Vec n => quadForm Γ⁻¹ (condNoiseMean μ f y)) := by
      simp only [quadForm, dot, Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun i _ =>
        (hmeas_m i).mul (Finset.measurable_sum _ fun j _ => measurable_const.mul (hmeas_m j))
    exact hq_m.mul hmeas_g
  have hint_q : Integrable (fun y : Vec n =>
      quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y) volume := by
    refine (hkl_int.const_mul 2).mono' hmeas_q.aestronglyMeasurable ?_
    filter_upwards [hae_le] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (hq_nn _) (hg_nn y))]
    exact hy
  refine ⟨hint_q, ?_⟩
  calc (∫ y : Vec n, quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y)
      ≤ ∫ y : Vec n, 2 * (convolveNoise μ f y *
          LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) :=
        integral_mono_ae hint_q (hkl_int.const_mul 2) hae_le
    _ = 2 * (diffEntropy (convolveNoise μ f) - diffEntropy f) := by
        rw [integral_const_mul, hkl_val]

/-- **Inequality A (Equation `(6.7)`)**:
For any `LogConcaveDensity f`, `IsSubgaussianNoise μ Γ` with `Γ.PosDef`,
`diffEntropy g - diffEntropy f ≤ Real.log (∫ y, envelopeQ f Γ y) + (1/4) * ∫ quadForm Γ⁻¹ (m_W y) * g y`. -/
theorem entropy_sub_le_envelope_add_condQuad {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {μ : Measure (Vec n)} {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ)
    (hΓ : Γ.PosDef) :
    diffEntropy (convolveNoise μ f) - diffEntropy f ≤
      Real.log (∫ y : Vec n, envelopeQ f Γ y) +
        (1 / 4 : ℝ) * ∫ y : Vec n, quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y := by
  have := hμ.prob
  obtain ⟨_, _, hM⟩ := hf.mode
  have hg := LogConcaveEntropy278.law_noiseOutput μ hf.law hM hf.moments hμ.integrable_sq
  have hg_nn : ∀ y : Vec n, 0 ≤ convolveNoise μ f y := hg.nonneg
  have hp := LogConcaveEntropy278.law_noiseJoint μ hf.law
  have ⟨hq_int, _⟩ := integral_condQuad_le_two_entropy_sub hf hμ hΓ
  have hΓinv := hΓ.inv
  have hq_nn : ∀ z : Vec n, 0 ≤ quadForm Γ⁻¹ z := fun z => by
    simpa [quadForm, dot, dotProduct] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓinv.posSemidef).2 z
  -- Upper bound `envelopeQ f Γ y ≤ M`:
  have henv_le_M : ∀ y : Vec n, envelopeQ f Γ y ≤ f (hf.mode.choose) := fun y =>
    ciSup_le fun x => by
      have hexp : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [hq_nn (y - x)])
      exact (mul_le_mul_of_nonneg_left hexp (hf.nonneg x)).trans (by rw [mul_one]; exact hf.mode.choose_spec.2 x)
  have hM_pos : 0 < f (hf.mode.choose) := hf.mode.choose_spec.1
  have henv_nn : ∀ y : Vec n, 0 ≤ envelopeQ f Γ y := fun y => by
    have hbdd : BddAbove (Set.range fun x : Vec n => f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)) :=
      ⟨f (hf.mode.choose), Set.forall_mem_range.mpr fun x => by
        have hexp : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hq_nn (y - x)])
        exact (mul_le_mul_of_nonneg_left hexp (hf.nonneg x)).trans (by rw [mul_one]; exact hf.mode.choose_spec.2 x)⟩
    have h0 : 0 ≤ f y * Real.exp (-(quadForm Γ⁻¹ (y - y)) / 4) :=
      mul_nonneg (hf.nonneg y) (Real.exp_pos _).le
    exact h0.trans (le_ciSup hbdd y)
  -- Pointwise a.e. lower bound on `g y * log (envelopeQ f Γ y)` via Jensen for `log f`:
  have hint_all_coord : ∀ᵐ y : Vec n, ∀ i : Fin n,
      Integrable (fun w : Vec n => w i * LogConcaveEntropy278.noiseJoint f (w, y)) μ :=
    ae_all_iff.mpr fun i => (integrable_noiseJoint_mul_coord hμ hf i).prod_left_ae
  have hlower_ae : ∀ᵐ y : Vec n,
      (0 < convolveNoise μ f y → 0 < envelopeQ f Γ y) ∧
      (∫ w, LogConcaveEntropy278.noiseJoint f (w, y) * Real.log (LogConcaveEntropy278.noiseJoint f (w, y)) ∂μ) -
        (1 / 4 : ℝ) * (quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y) ≤
      convolveNoise μ f y * Real.log (envelopeQ f Γ y) := by
    filter_upwards [hp.integrable.prod_left_ae, hp.logInt.prod_left_ae, hint_all_coord]
      with y hy_int hy_log hy_coord
    rcases (hg_nn y).eq_or_lt with hg0 | hgpos
    · refine ⟨fun h => (h.ne hg0).elim, ?_⟩
      rw [← hg0, zero_mul, mul_zero, mul_zero, sub_zero]
      have hz := (integral_eq_zero_iff_of_nonneg (fun w => hf.nonneg (y - w)) hy_int).mp hg0.symm
      have hint0 : (∫ w, LogConcaveEntropy278.noiseJoint f (w, y) *
          Real.log (LogConcaveEntropy278.noiseJoint f (w, y)) ∂μ) = 0 :=
        integral_eq_zero_of_ae (hz.mono fun w hw => by simp [LogConcaveEntropy278.noiseJoint, hw])
      rw [hint0]
    · -- Construct probability measure `ν_y = densityMeasure μ p_y`:
      have hlaw_p : LogConcaveEntropy278.Law μ (condNoiseDensity μ f y) := by
        refine ⟨fun w => div_nonneg (hf.nonneg _) hgpos.le, hy_int.div_const _, ?_, ?_⟩
        · change (∫ w, f (y - w) / convolveNoise μ f y ∂μ) = 1
          rw [integral_div]; exact div_self hgpos.ne'
        · have heq : (fun w => condNoiseDensity μ f y w * Real.log (condNoiseDensity μ f y w)) =
              fun w => (convolveNoise μ f y)⁻¹ * (LogConcaveEntropy278.noiseJoint f (w, y) *
                Real.log (LogConcaveEntropy278.noiseJoint f (w, y))) -
                (Real.log (convolveNoise μ f y) / convolveNoise μ f y) *
                  LogConcaveEntropy278.noiseJoint f (w, y) := by
            funext w
            simp only [condNoiseDensity, LogConcaveEntropy278.noiseJoint]
            rcases (hf.nonneg (y - w)).eq_or_lt with h0 | hpos
            · simp [← h0]
            · rw [Real.log_div hpos.ne' hgpos.ne']; ring
          rw [heq]; exact (hy_log.const_mul _).sub (hy_int.const_mul _)
      let ν := LogConcaveEntropy278.densityMeasure μ (condNoiseDensity μ f y)
      have : IsProbabilityMeasure ν := hlaw_p.prob
      -- `X(w) = y - w` is `ν`-integrable with `∫ X dν = y - condNoiseMean μ f y`:
      have hW_int : Integrable (fun w : Vec n => w) ν := by
        rw [integrable_pi_iff]
        intro i
        rw [hlaw_p.integrable_iff]
        refine ((hy_coord i).div_const (convolveNoise μ f y)).congr (.of_forall fun w => ?_)
        simp only [condNoiseDensity, LogConcaveEntropy278.noiseJoint]
        ring
      have hX_int : Integrable (fun w : Vec n => y - w) ν := (integrable_const y).sub hW_int
      have hX_mean : (∫ w, (y - w) ∂ν) = y - condNoiseMean μ f y := by
        rw [integral_sub (integrable_const y) hW_int, integral_const, probReal_univ, one_smul]
        congr 1
        funext i
        rw [eval_integral (fun j => (integrable_pi_iff.mp hW_int) j) i, hlaw_p.integral]
        rfl
      have hX_pos : ∀ᵐ w ∂ν, 0 < f (y - w) := by
        rw [LogConcaveEntropy278.ae_densityMeasure_iff hlaw_p.integrable.aemeasurable]
        refine .of_forall fun w hw => ?_
        by_contra hle; push Not at hle
        have h0 : f (y - w) = 0 := le_antisymm hle (hf.nonneg _)
        simp [condNoiseDensity, h0] at hw
      have hlog_int : Integrable (fun w => Real.log (f (y - w))) ν := by
        rw [hlaw_p.integrable_iff]
        refine (hy_log.div_const (convolveNoise μ f y)).congr (.of_forall fun w => ?_)
        simp only [condNoiseDensity, LogConcaveEntropy278.noiseJoint]; ring
      obtain ⟨hfm_pos, hjensen⟩ := jensen_log_concave_density hf hX_int hX_pos hlog_int
      rw [hX_mean] at hfm_pos hjensen
      -- Test `envelopeQ f Γ y` at `x = y - condNoiseMean μ f y`:
      have hbdd : BddAbove (Set.range fun x : Vec n => f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)) :=
        ⟨f (hf.mode.choose), Set.forall_mem_range.mpr fun x => by
          have hexp : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [hq_nn (y - x)])
          exact (mul_le_mul_of_nonneg_left hexp (hf.nonneg x)).trans (by rw [mul_one]; exact hf.mode.choose_spec.2 x)⟩
      have htest := le_ciSup hbdd (y - condNoiseMean μ f y)
      rw [sub_sub_cancel] at htest
      have htest_pos : 0 < f (y - condNoiseMean μ f y) *
          Real.exp (-(quadForm Γ⁻¹ (condNoiseMean μ f y)) / 4) :=
        mul_pos hfm_pos (Real.exp_pos _)
      have henv_pos : 0 < envelopeQ f Γ y := lt_of_lt_of_le htest_pos htest
      refine ⟨fun _ => henv_pos, ?_⟩
      have hlog_test : Real.log (f (y - condNoiseMean μ f y)) +
          -(quadForm Γ⁻¹ (condNoiseMean μ f y) / 4) ≤ Real.log (envelopeQ f Γ y) := by
        have h := Real.log_le_log htest_pos htest
        rw [Real.log_mul hfm_pos.ne' (Real.exp_ne_zero _), Real.log_exp, neg_div] at h
        exact h
      have hjensen_eq : (∫ w, Real.log (f (y - w)) ∂ν) =
          (convolveNoise μ f y)⁻¹ * ∫ w, LogConcaveEntropy278.noiseJoint f (w, y) *
            Real.log (LogConcaveEntropy278.noiseJoint f (w, y)) ∂μ := by
        rw [hlaw_p.integral, ← integral_const_mul]
        congr 1; funext w
        simp only [condNoiseDensity, LogConcaveEntropy278.noiseJoint]
        ring
      rw [hjensen_eq] at hjensen
      have hlog_ub : Real.log (f (y - condNoiseMean μ f y)) ≤
          Real.log (envelopeQ f Γ y) + quadForm Γ⁻¹ (condNoiseMean μ f y) / 4 := by
        linarith [hlog_test]
      have hmul := mul_le_mul_of_nonneg_left (hjensen.trans hlog_ub) hgpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hgpos.ne', one_mul] at hmul
      linarith
  -- Deduce integrability of `g y * log (envelopeQ f Γ y)` by sandwiching between two integrable functions!
  have hcross_int : Integrable (fun y : Vec n => convolveNoise μ f y * Real.log (envelopeQ f Γ y)) volume := by
    have hlow_int : Integrable (fun y : Vec n =>
        (∫ w, LogConcaveEntropy278.noiseJoint f (w, y) * Real.log (LogConcaveEntropy278.noiseJoint f (w, y)) ∂μ) -
          (1 / 4 : ℝ) * (quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y)) volume :=
      hp.logInt.integral_prod_right.sub (hq_int.const_mul _)
    have hhi_int : Integrable (fun y : Vec n => convolveNoise μ f y * max (Real.log (f (hf.mode.choose))) 0) volume :=
      hg.integrable.mul_const _
    have haesm : AEStronglyMeasurable (fun y : Vec n => convolveNoise μ f y * Real.log (envelopeQ f Γ y)) volume :=
      hg.integrable.aestronglyMeasurable.mul
        (measurable_envelopeQ hf hΓ).log.aestronglyMeasurable
    refine (hhi_int.norm.add hlow_int.norm).mono' haesm ?_
    filter_upwards [hlower_ae] with y ⟨hpos_y, hlow_y⟩
    have hhi_y : convolveNoise μ f y * Real.log (envelopeQ f Γ y) ≤
        convolveNoise μ f y * max (Real.log (f (hf.mode.choose))) 0 := by
      rcases (hg_nn y).eq_or_lt with hg0 | hgpos
      · rw [← hg0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left
          ((Real.log_le_log (hpos_y hgpos) (henv_le_M y)).trans (le_max_left _ _)) hgpos.le
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [le_abs_self (convolveNoise μ f y * max (Real.log (f (hf.mode.choose))) 0),
      neg_abs_le ((∫ w, LogConcaveEntropy278.noiseJoint f (w, y) * Real.log (LogConcaveEntropy278.noiseJoint f (w, y)) ∂μ) -
        (1 / 4 : ℝ) * (quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y)),
      abs_nonneg (convolveNoise μ f y * max (Real.log (f (hf.mode.choose))) 0),
      abs_nonneg ((∫ w, LogConcaveEntropy278.noiseJoint f (w, y) * Real.log (LogConcaveEntropy278.noiseJoint f (w, y)) ∂μ) -
        (1 / 4 : ℝ) * (quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y))]
  -- Apply `entropy_le_log_integral_sub_integral`!
  have hgibbs : diffEntropy (convolveNoise μ f) ≤
      Real.log (∫ y : Vec n, envelopeQ f Γ y) -
        ∫ y : Vec n, convolveNoise μ f y * Real.log (envelopeQ f Γ y) :=
    LogConcaveEntropy278.entropy_le_log_integral_sub_integral hg
      (lt_of_lt_of_le zero_lt_one (one_le_integral_envelopeQ hf hΓ))
      (.of_forall henv_nn)
      (hlower_ae.mono fun _ h => h.1)
      hcross_int
  have hlow_int : Integrable (fun y : Vec n =>
      (∫ w, LogConcaveEntropy278.noiseJoint f (w, y) * Real.log (LogConcaveEntropy278.noiseJoint f (w, y)) ∂μ) -
        (1 / 4 : ℝ) * (quadForm Γ⁻¹ (condNoiseMean μ f y) * convolveNoise μ f y)) volume :=
    hp.logInt.integral_prod_right.sub (hq_int.const_mul _)
  have hint_lower := integral_mono_ae hlow_int hcross_int (hlower_ae.mono fun _ h => h.2)
  rw [integral_sub hp.logInt.integral_prod_right (hq_int.const_mul _),
    integral_const_mul, ← integral_prod_symm _ hp.logInt] at hint_lower
  have hent_j : (∫ z, LogConcaveEntropy278.noiseJoint f z * Real.log (LogConcaveEntropy278.noiseJoint f z)
      ∂μ.prod volume) = -diffEntropy f := by
    have h := LogConcaveEntropy278.entropy_noiseJoint μ hf.law
    unfold diffEntropy LogConcaveEntropy278.entropy at h ⊢
    linarith
  rw [hent_j] at hint_lower
  linarith [hgibbs, hint_lower]

/-! ## Section 4: Subspace Gaussian directional derivative and Fisher information bound -/

/-- A.e. version: `P_F *ᵥ condNoiseMean (gaussLaw (t • P_F)) f y = condNoiseMean ... y` for a.e. `y`. -/
theorem condNoiseMean_inRange_orthProj_ae {n k : ℕ} {P_F : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsOrthProj P_F k) {t : ℝ} (ht : 0 < t)
    {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    ∀ᵐ y : Vec n, P_F.mulVec (condNoiseMean (gaussLaw (t • P_F)) f y) =
      condNoiseMean (gaussLaw (t • P_F)) f y := by
  let μ := gaussLaw (t • P_F)
  have hμ := isSubgaussianNoise_gaussLaw (hP.posSemidef.smul ht.le)
  have := hμ.prob
  have hμ_ae : ∀ᵐ w ∂μ, P_F.mulVec w = w := by
    dsimp only [μ]
    rw [gaussLaw_eq_map_pi, hP.sqrt_smul ht.le]
    have hmeas : Measurable (fun z : Vec n => (Real.sqrt t • P_F).mulVec z) :=
      (Real.sqrt t • P_F).mulVecLin.continuous_of_finiteDimensional.measurable
    have hcl : IsClosed {w : Vec n | P_F.mulVec w = w} :=
      isClosed_eq P_F.mulVecLin.continuous_of_finiteDimensional continuous_id
    rw [ae_map_iff hmeas.aemeasurable hcl.measurableSet]
    refine .of_forall fun z => ?_
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP.2.1]
  have hint_all_coord : ∀ᵐ y : Vec n, ∀ j : Fin n,
      Integrable (fun w : Vec n => w j * LogConcaveEntropy278.noiseJoint f (w, y)) μ :=
    ae_all_iff.mpr fun j => (integrable_noiseJoint_mul_coord hμ hf j).prod_left_ae
  filter_upwards [hint_all_coord] with y hy_coord
  have hi : ∀ j : Fin n, Integrable (fun w : Vec n => w j * condNoiseDensity μ f y w) μ := fun j => by
    refine ((hy_coord j).div_const (convolveNoise μ f y)).congr (.of_forall fun w => ?_)
    simp [condNoiseDensity, LogConcaveEntropy278.noiseJoint, mul_div_assoc]
  funext i
  simp only [Matrix.mulVec, dotProduct, condNoiseMean]
  have h1 : (∑ j : Fin n, P_F i j * ∫ w, w j * condNoiseDensity μ f y w ∂μ) =
      ∫ w, (∑ j : Fin n, P_F i j * w j) * condNoiseDensity μ f y w ∂μ := by
    simp_rw [← integral_const_mul, ← integral_finsetSum _ fun j _ => (hi j).const_mul (P_F i j)]
    congr 1; funext w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  refine integral_congr_ae (hμ_ae.mono fun w hw => ?_)
  dsimp only
  have hwi : (∑ j : Fin n, P_F i j * w j) = w i := congrFun hw i
  rw [hwi]

/-- Directional derivative of `s ↦ convolveNoise (gaussLaw (t • P_F)) f (y + s • u)` at `s = 0`
for any `u ∈ Range P_F`, `t > 0`, and `y : Vec n`. -/
theorem hasDerivAt_convolveNoise_gaussLaw_orthProj {n k : ℕ} {P_F : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsOrthProj P_F k) {t : ℝ} (ht : 0 < t)
    {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {u : Vec n} (hu : P_F.mulVec u = u) (y : Vec n) :
    HasDerivAt (fun s : ℝ => convolveNoise (gaussLaw (t • P_F)) f (y + s • u))
      (-(1 / t) * ∫ w, dot u w * f (y - w) ∂gaussLaw (t • P_F)) 0 := by
  let μ := gaussLaw (t • P_F)
  have hmap : μ = (Measure.pi fun _ : Fin n => (gaussianReal 0 1 : Measure ℝ)).map
      (fun z : Vec n => (Real.sqrt t • P_F).mulVec z) := by
    dsimp only [μ]
    rw [gaussLaw_eq_map_pi, hP.sqrt_smul ht.le]
  have hmeas_L : Measurable (fun z : Vec n => (Real.sqrt t • P_F).mulVec z) :=
    (Real.sqrt t • P_F).mulVecLin.continuous_of_finiteDimensional.measurable
  let φ : Vec n → ℝ := fun z => ∏ i : Fin n, gaussianPDFReal 0 1 (z i)
  have hφ_eq : ∀ z : Vec n, φ z = (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-euclidNormSq z / 2) :=
    fun z => by
      simpa only [φ, Fintype.card_fin, euclidNormSq] using
        TauCeti.Probability.prod_gaussianPDFReal_zero_one (Fin n) z
  have hφ_nn : ∀ z : Vec n, 0 ≤ φ z := fun z =>
    Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (z i)
  have hpi_dens := TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin n)
  have hmeas_φ : Measurable (fun z : Vec n => ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (z i))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_fun_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (continuous_apply i).measurable)
  have hconv_eq : ∀ s : ℝ, convolveNoise μ f (y + s • u) =
      ∫ z : Vec n, f (y - (Real.sqrt t • P_F).mulVec z) * φ (z + (s / Real.sqrt t) • u) := by
    intro s
    have h1 : convolveNoise μ f (y + s • u) =
        ∫ z : Vec n, f (y + s • u - (Real.sqrt t • P_F).mulVec z) * φ z := by
      change (∫ w, f (y + s • u - w) ∂μ) = _
      have hm_s : Measurable (fun w : Vec n => f (y + s • u - w)) :=
        hf.upper.measurable.comp (measurable_const.sub measurable_id)
      rw [hmap, integral_map hmeas_L.aemeasurable hm_s.aestronglyMeasurable, hpi_dens]
      rw [integral_withDensity_eq_integral_toReal_smul hmeas_φ
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      change (ENNReal.ofReal (φ z)).toReal • f (y + s • u - (Real.sqrt t • P_F).mulVec z) = _
      rw [ENNReal.toReal_ofReal (hφ_nn z), smul_eq_mul, mul_comm]
    rw [h1]
    rw [← integral_add_right_eq_self
      (fun z : Vec n => f (y + s • u - (Real.sqrt t • P_F).mulVec z) * φ z)
      ((s / Real.sqrt t) • u)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    congr 1; congr 1
    simp only [Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hu, smul_smul,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne']
    abel
  have hderiv_val : (-(1 / t) * ∫ w, dot u w * f (y - w) ∂μ) =
      ∫ z : Vec n, f (y - (Real.sqrt t • P_F).mulVec z) *
        (-(dot u z / Real.sqrt t) * φ z) := by
    have h1 : (∫ w, dot u w * f (y - w) ∂μ) =
        ∫ z : Vec n, dot u ((Real.sqrt t • P_F).mulVec z) *
          f (y - (Real.sqrt t • P_F).mulVec z) * φ z := by
      have hm_dot : Measurable (fun w : Vec n => dot u w) := by unfold dot; fun_prop
      have hm : Measurable (fun w : Vec n => dot u w * f (y - w)) :=
        hm_dot.mul (hf.upper.measurable.comp (measurable_const.sub measurable_id))
      rw [hmap, integral_map hmeas_L.aemeasurable hm.aestronglyMeasurable, hpi_dens,
        integral_withDensity_eq_integral_toReal_smul hmeas_φ
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      change (ENNReal.ofReal (φ z)).toReal • (dot u ((Real.sqrt t • P_F).mulVec z) *
        f (y - (Real.sqrt t • P_F).mulVec z)) = _
      rw [ENNReal.toReal_ofReal (hφ_nn z), smul_eq_mul]
      ring
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    have hdot_u : dot u ((Real.sqrt t • P_F).mulVec z) = Real.sqrt t * dot u z := by
      rw [Matrix.smul_mulVec, dot_smul_right, dot_comm, dot_mulVec_transpose, hP.1, hu, dot_comm]
    rw [hdot_u]
    have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [ht.ne', hsqt_ne]
    rw [Real.sq_sqrt ht.le]
  have hconv_fun : (fun s : ℝ => convolveNoise (gaussLaw (t • P_F)) f (y + s • u)) =
      fun s => ∫ z : Vec n, f (y - (Real.sqrt t • P_F).mulVec z) * φ (z + (s / Real.sqrt t) • u) :=
    funext hconv_eq
  rw [hconv_fun, hderiv_val]
  let F : ℝ → Vec n → ℝ := fun s z =>
    f (y - (Real.sqrt t • P_F).mulVec z) * φ (z + (s / Real.sqrt t) • u)
  let F' : ℝ → Vec n → ℝ := fun s z =>
    f (y - (Real.sqrt t • P_F).mulVec z) *
      (-(dot u (z + (s / Real.sqrt t) • u) / Real.sqrt t) * φ (z + (s / Real.sqrt t) • u))
  obtain ⟨x₀, _, hM⟩ := hf.mode
  let M := f x₀
  have hM_nn : 0 ≤ M := hf.nonneg x₀
  have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  -- Pointwise derivative of `s ↦ F s z`:
  have hdiff : ∀ z : Vec n, ∀ s : ℝ, HasDerivAt (fun r => F r z) (F' s z) s := fun z s => by
    dsimp only [F, F']
    apply HasDerivAt.const_mul
    have harg : HasDerivAt (fun r : ℝ => -euclidNormSq (z + (r / Real.sqrt t) • u) / 2)
        (-(dot u (z + (s / Real.sqrt t) • u) / Real.sqrt t)) s := by
      have hsq_deriv : HasDerivAt (fun r : ℝ => euclidNormSq (z + (r / Real.sqrt t) • u))
          (2 * dot u (z + (s / Real.sqrt t) • u) / Real.sqrt t) s := by
        have hsum : (fun r : ℝ => euclidNormSq (z + (r / Real.sqrt t) • u)) =
            fun r => ∑ i : Fin n, (z i + (r / Real.sqrt t) * u i) ^ 2 := by
          funext r; simp [euclidNormSq]
        rw [hsum]
        have hterm : ∀ i : Fin n, HasDerivAt (fun r : ℝ => (z i + (r / Real.sqrt t) * u i) ^ 2)
            (2 * (z i + (s / Real.sqrt t) * u i) * (u i / Real.sqrt t)) s := fun i => by
          have hlin : HasDerivAt (fun r : ℝ => z i + (r / Real.sqrt t) * u i) (u i / Real.sqrt t) s := by
            have h1 := ((hasDerivAt_id s).div_const (Real.sqrt t)).mul_const (u i)
            simpa [div_eq_mul_inv, mul_comm] using h1.const_add (z i)
          convert hlin.pow 2 using 1
          ring
        have htot := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
        convert htot using 1
        simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      convert (hsq_deriv.neg).div_const 2 using 1
      ring
    have hφ_deriv : HasDerivAt (fun r : ℝ => (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-euclidNormSq (z + (r / Real.sqrt t) • u) / 2))
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (Real.exp (-euclidNormSq (z + (s / Real.sqrt t) • u) / 2) *
            (-(dot u (z + (s / Real.sqrt t) • u) / Real.sqrt t)))) s :=
      (harg.exp).const_mul _
    have hfun : (fun r : ℝ => φ (z + (r / Real.sqrt t) • u)) =
        fun r => (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          Real.exp (-euclidNormSq (z + (r / Real.sqrt t) • u) / 2) :=
      funext fun r => hφ_eq _
    rw [hfun]
    convert hφ_deriv using 1
    rw [hφ_eq]; ring
  -- Dominating integrable bound on `|F' s z|` for `s ∈ Metric.ball 0 1` (`|s| < 1`):
  let c₀ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (euclidNormSq u / (2 * t))
  let C_dom : ℝ := M * c₀ * (euclidNorm u / Real.sqrt t + euclidNormSq u / t)
  let bound : Vec n → ℝ := fun z =>
    M * c₀ * ((euclidNorm u / Real.sqrt t) * (1 + euclidNormSq z) + euclidNormSq u / t) *
      Real.exp (-euclidNormSq z / 4)
  have hbound_int : Integrable bound volume := by
    -- `Real.exp (-euclidNormSq z / 4) = ∏ i, Real.exp (-z i ^ 2 / 4)`, and `(1 + ∑ z_i^2) * ∏ exp(-z_i^2 / 4)` is integrable!
    have hexp_int : ∀ a : ℝ, 0 < a → Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) volume := fun a ha =>
      integrable_exp_neg_mul_sq ha
    have hsq_exp_int : ∀ a : ℝ, 0 < a → Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) volume := fun a ha => by
      refine (hexp_int (a / 2) (half_pos ha)).const_mul (2 / a) |>.mono'
        (by fun_prop) (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)]
      have h1 : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      have h2 : x ^ 2 * Real.exp (-(a / 2) * x ^ 2) ≤ 2 / a := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / a)
        have hcancel : 2 / a * (a / 2 * x ^ 2) = x ^ 2 := by field_simp [ha.ne']
        linarith
      have hsplit : x ^ 2 * Real.exp (-a * x ^ 2) =
          (x ^ 2 * Real.exp (-(a / 2) * x ^ 2)) * Real.exp (-(a / 2) * x ^ 2) := by
        have : -a * x ^ 2 = -(a / 2) * x ^ 2 + -(a / 2) * x ^ 2 := by ring
        rw [this, Real.exp_add]; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have hprod0 : Integrable (fun z : Vec n => Real.exp (-euclidNormSq z / 4)) volume := by
      have heq : (fun z : Vec n => Real.exp (-euclidNormSq z / 4)) =
          fun z => ∏ i : Fin n, Real.exp (-(1 / 4 : ℝ) * z i ^ 2) := by
        funext z
        rw [← Real.exp_sum]
        congr 1
        simp only [euclidNormSq, ← Finset.mul_sum]; ring
      rw [heq]
      exact Integrable.fintype_prod (f := fun (_ : Fin n) (x : ℝ) => Real.exp (-(1 / 4 : ℝ) * x ^ 2))
        (fun _ => hexp_int (1 / 4) (by norm_num))
    have hprod2 : Integrable (fun z : Vec n => euclidNormSq z * Real.exp (-euclidNormSq z / 4)) volume := by
      have heq : (fun z : Vec n => euclidNormSq z * Real.exp (-euclidNormSq z / 4)) =
          fun z => ∑ j : Fin n, ∏ i : Fin n,
            (if i = j then z i ^ 2 * Real.exp (-(1 / 4 : ℝ) * z i ^ 2)
             else Real.exp (-(1 / 4 : ℝ) * z i ^ 2)) := by
        funext z
        simp only [euclidNormSq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hexp : Real.exp (-(∑ i : Fin n, z i ^ 2) / 4) =
            ∏ i : Fin n, Real.exp (-(1 / 4 : ℝ) * z i ^ 2) := by
          rw [← Real.exp_sum]; congr 1; rw [← Finset.mul_sum]; ring
        rw [hexp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [(Finset.mem_erase.mp hi).1]
      rw [heq]
      refine integrable_finsetSum _ fun j _ =>
        Integrable.fintype_prod (f := fun (i : Fin n) (x : ℝ) =>
          if i = j then x ^ 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)
          else Real.exp (-(1 / 4 : ℝ) * x ^ 2)) (fun i => ?_)
      by_cases hij : i = j
      · subst hij; simpa using hsq_exp_int (1 / 4) (by norm_num)
      · simpa [hij] using hexp_int (1 / 4) (by norm_num)
    have heq_b : bound = fun z =>
        (M * c₀ * (euclidNorm u / Real.sqrt t + euclidNormSq u / t)) * Real.exp (-euclidNormSq z / 4) +
        (M * c₀ * (euclidNorm u / Real.sqrt t)) * (euclidNormSq z * Real.exp (-euclidNormSq z / 4)) := by
      funext z; dsimp only [bound]; ring
    rw [heq_b]
    exact (hprod0.const_mul _).add (hprod2.const_mul _)
  have hbound_ae : ∀ z : Vec n, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖F' s z‖ ≤ bound z := by
    intro z s hs
    have hs_abs : |s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have h1 : 0 ≤ f (y - (Real.sqrt t • P_F).mulVec z) := hf.nonneg _
    have h2 : f (y - (Real.sqrt t • P_F).mulVec z) ≤ M := hM _
    -- Bound `euclidNormSq (z + (s / √t) • u) ≥ euclidNormSq z / 2 - euclidNormSq u / t`:
    have hsq_ge : euclidNormSq z / 2 - euclidNormSq u / t ≤
        euclidNormSq (z + (s / Real.sqrt t) • u) := by
      have hterm : ∀ i : Fin n, z i ^ 2 / 2 - u i ^ 2 / t ≤
          (z i + (s / Real.sqrt t) * u i) ^ 2 := fun i => by
        have hsq_s : (s / Real.sqrt t) ^ 2 ≤ 1 / t := by
          rw [div_pow, Real.sq_sqrt ht.le]
          apply div_le_div_of_nonneg_right _ ht.le
          have : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
          nlinarith [abs_nonneg s]
        have hcs : (z i + (s / Real.sqrt t) * u i) ^ 2 ≥ z i ^ 2 / 2 - ((s / Real.sqrt t) * u i) ^ 2 := by
          nlinarith [sq_nonneg (z i + 2 * ((s / Real.sqrt t) * u i))]
        have hmul : ((s / Real.sqrt t) * u i) ^ 2 ≤ u i ^ 2 / t := by
          calc ((s / Real.sqrt t) * u i) ^ 2
              = (s / Real.sqrt t) ^ 2 * u i ^ 2 := mul_pow _ _ 2
            _ ≤ (1 / t) * u i ^ 2 := mul_le_mul_of_nonneg_right hsq_s (sq_nonneg _)
            _ = u i ^ 2 / t := by ring
        linarith
      simp only [euclidNormSq]
      calc (∑ i : Fin n, z i ^ 2) / 2 - (∑ i : Fin n, u i ^ 2) / t
          = ∑ i : Fin n, (z i ^ 2 / 2 - u i ^ 2 / t) := by
            rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
        _ ≤ ∑ i : Fin n, (z i + (s / Real.sqrt t) * u i) ^ 2 :=
            Finset.sum_le_sum fun i _ => hterm i
    have hφ_le : φ (z + (s / Real.sqrt t) • u) ≤ c₀ * Real.exp (-euclidNormSq z / 4) := by
      rw [hφ_eq]
      dsimp only [c₀]
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
      apply Real.exp_le_exp.mpr
      have hrew : euclidNormSq u / (2 * t) + -euclidNormSq z / 4 =
          -(euclidNormSq z / 2 - euclidNormSq u / t) / 2 := by ring
      rw [hrew]
      linarith
    -- Bound `|dot u (z + (s / √t) • u) / √t| ≤ (euclidNorm u / √t) * (1 + euclidNormSq z) + euclidNormSq u / t`:
    have hdot_le : |dot u (z + (s / Real.sqrt t) • u) / Real.sqrt t| ≤
        (euclidNorm u / Real.sqrt t) * (1 + euclidNormSq z) + euclidNormSq u / t := by
      have hlin : dot u (z + (s / Real.sqrt t) • u) =
          dot u z + (s / Real.sqrt t) * euclidNormSq u := by
        rw [dot_comm, dot_add_left, dot_smul_left, dot_self, dot_comm]
      rw [hlin, abs_div, abs_of_pos hsqt_pos]
      have htri := abs_add_le (dot u z) ((s / Real.sqrt t) * euclidNormSq u)
      have h1' : |dot u z| ≤ euclidNorm u * (1 + euclidNormSq z) := by
        have hcs := dot_sq_le_mul u z
        have habs : |dot u z| ≤ euclidNorm u * euclidNorm z := by
          rw [← Real.sqrt_sq_eq_abs, euclidNorm, euclidNorm, ← Real.sqrt_mul (euclidNormSq_nonneg u)]
          exact Real.sqrt_le_sqrt hcs
        have hz_le : euclidNorm z ≤ 1 + euclidNormSq z := by
          nlinarith [sq_nonneg (euclidNorm z - 1), euclidNorm_sq z, euclidNorm_nonneg z]
        exact habs.trans (mul_le_mul_of_nonneg_left hz_le (euclidNorm_nonneg u))
      have h2' : |(s / Real.sqrt t) * euclidNormSq u| ≤ euclidNormSq u / Real.sqrt t := by
        rw [abs_mul, abs_div, abs_of_pos hsqt_pos, abs_of_nonneg (euclidNormSq_nonneg u)]
        have : |s| / Real.sqrt t ≤ 1 / Real.sqrt t := div_le_div_of_nonneg_right hs_abs.le hsqt_pos.le
        calc |s| / Real.sqrt t * euclidNormSq u ≤ 1 / Real.sqrt t * euclidNormSq u :=
              mul_le_mul_of_nonneg_right this (euclidNormSq_nonneg u)
          _ = euclidNormSq u / Real.sqrt t := by ring
      have h3 : (|dot u z| + |(s / Real.sqrt t) * euclidNormSq u|) / Real.sqrt t ≤
          (euclidNorm u * (1 + euclidNormSq z) + euclidNormSq u / Real.sqrt t) / Real.sqrt t :=
        div_le_div_of_nonneg_right (add_le_add h1' h2') hsqt_pos.le
      have h4 : (euclidNorm u * (1 + euclidNormSq z) + euclidNormSq u / Real.sqrt t) / Real.sqrt t =
          (euclidNorm u / Real.sqrt t) * (1 + euclidNormSq z) + euclidNormSq u / t := by
        rw [add_div, mul_div_right_comm, div_div, Real.mul_self_sqrt ht.le]
      exact (div_le_div_of_nonneg_right htri hsqt_pos.le).trans (h3.trans (le_of_eq h4))
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg h1, abs_of_nonneg (hφ_nn _)]
    have hdot_rhs_nn : 0 ≤ (euclidNorm u / Real.sqrt t) * (1 + euclidNormSq z) + euclidNormSq u / t :=
      add_nonneg (mul_nonneg (div_nonneg (euclidNorm_nonneg u) hsqt_pos.le) (by linarith [euclidNormSq_nonneg z]))
        (div_nonneg (euclidNormSq_nonneg u) ht.le)
    have hmul1 : f (y - (Real.sqrt t • P_F).mulVec z) *
        (|dot u (z + (s / Real.sqrt t) • u) / Real.sqrt t| * φ (z + (s / Real.sqrt t) • u)) ≤
        M * (((euclidNorm u / Real.sqrt t) * (1 + euclidNormSq z) + euclidNormSq u / t) *
          (c₀ * Real.exp (-euclidNormSq z / 4))) := by
      refine mul_le_mul h2 (mul_le_mul hdot_le hφ_le (hφ_nn _) hdot_rhs_nn)
        (mul_nonneg (abs_nonneg _) (hφ_nn _)) hM_nn
    refine hmul1.trans (le_of_eq ?_); ring
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s =>
    ((hf.upper.measurable.comp (measurable_const.sub hmeas_L)).mul
      (Finset.measurable_prod _ fun i _ =>
        (measurable_gaussianPDFReal 0 1).comp
          ((continuous_apply i).measurable.comp (measurable_id.add measurable_const)))).aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    have hdom0 : Integrable (fun z : Vec n => M * φ z) volume := by
      have heq : (fun z : Vec n => φ z) = fun z => ∏ i : Fin n, gaussianPDFReal 0 1 (z i) := rfl
      rw [show (fun z => M * φ z) = fun z => M * ∏ i : Fin n, gaussianPDFReal 0 1 (z i) from rfl]
      exact (Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 1)).const_mul M
    refine hdom0.mono' (hF_meas 0) (.of_forall fun z => ?_)
    dsimp only [F]
    simp only [zero_div, zero_smul, add_zero]
    rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg _) (hφ_nn z))]
    exact mul_le_mul_of_nonneg_right (hM _) (hφ_nn z)
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
    have hm1 : Measurable (fun z : Vec n => f (y - (Real.sqrt t • P_F).mulVec z)) :=
      hf.upper.measurable.comp (measurable_const.sub hmeas_L)
    have hm2 : Measurable (fun z : Vec n => -(dot u (z + (0 / Real.sqrt t) • u) / Real.sqrt t)) := by
      simp only [zero_div, zero_smul, add_zero, dot]
      exact ((Finset.measurable_sum _ fun i _ => measurable_const.mul (continuous_apply i).measurable).div_const _).neg
    have hm3 : Measurable (fun z : Vec n => φ (z + (0 / Real.sqrt t) • u)) := by
      simp only [zero_div, zero_smul, add_zero]
      exact Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (continuous_apply i).measurable
    exact (hm1.mul (hm2.mul hm3)).aestronglyMeasurable
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (.of_forall hF_meas) hF0_int hF'0_meas
    (.of_forall hbound_ae) hbound_int (.of_forall fun z s _ => hdiff z s)
  have hF'0_eq : (∫ z : Vec n, F' 0 z) =
      ∫ z : Vec n, f (y - (Real.sqrt t • P_F).mulVec z) * (-(dot u z / Real.sqrt t) * φ z) := by
    congr 1; funext z; simp [F']
  rw [← hF'0_eq]
  exact hres.2

/-- **Directional Fisher information bound**:
For any `LogConcaveDensity f`, orthogonal projection `P_F` of rank `k`, and `t > 0`,
`t * subspaceFisher P_F (convolveNoise (gaussLaw (t • P_F)) f) ≤ 2 * (diffEntropy g - diffEntropy f)`. -/
theorem subspaceFisher_le_entropy_gain {n k : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {P_F : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P_F k) {t : ℝ} (ht : 0 < t) :
    let g := convolveNoise (gaussLaw (t • P_F)) f
    t * subspaceFisher P_F g ≤ 2 * (diffEntropy g - diffEntropy f) := by
  intro g
  let μ := gaussLaw (t • P_F)
  have hμ := isSubgaussianNoise_gaussLaw (hP.posSemidef.smul ht.le)
  have := hμ.prob
  obtain ⟨_, _, hM⟩ := hf.mode
  have hg := LogConcaveEntropy278.law_noiseOutput μ hf.law hM hf.moments hμ.integrable_sq
  have hg_nn : ∀ y : Vec n, 0 ≤ g y := hg.nonneg
  have ⟨hkl_int, hkl_val⟩ := integral_mul_cond_kl_eq_entropy_sub hf hμ
  -- Step 1: Bound `euclidNormSq (m_W y) * g y ≤ 2 * t * (g y * kl μ p_y 1)` a.e.
  have hmW_le_kl : ∀ᵐ y : Vec n,
      euclidNormSq (condNoiseMean μ f y) * g y ≤
        2 * t * (g y * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) := by
    filter_upwards [condNoiseMean_dot_sq_le_two_kl hf hμ,
      condNoiseMean_inRange_orthProj_ae hP ht hf] with y hy hinR
    rcases (hg_nn y).eq_or_lt with hg0 | hgpos
    · rw [← hg0]; simp
    · obtain ⟨hlaw_p, hbound⟩ := hy hgpos
      let m := condNoiseMean μ f y
      have h1 := hbound m
      have hdot : dot m m = euclidNormSq m := dot_self m
      have hq : quadForm (t • P_F) m = t * euclidNormSq m := by
        simp only [quadForm, Matrix.smul_mulVec, dot_smul_right]
        dsimp only [m]
        rw [hinR, dot_self]
      rw [hdot, hq] at h1
      have hkl_nn : 0 ≤ LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1) :=
        LogConcaveEntropy278.kl_nonneg hlaw_p (integrable_const 1) (by simp)
          (.of_forall fun _ => zero_le_one) (.of_forall fun _ _ => zero_lt_one) (by simp)
      have hm_le : euclidNormSq m ≤
          2 * t * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1) := by
        rcases (euclidNormSq_nonneg m).eq_or_lt with h0 | hpos
        · rw [← h0]; positivity
        · have h1' : euclidNormSq m * euclidNormSq m ≤
              (2 * t * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) * euclidNormSq m := by
            nlinarith
          exact le_of_mul_le_mul_right h1' hpos
      have hmul := mul_le_mul_of_nonneg_right hm_le hgpos.le
      linarith
  -- Step 2: Pointwise a.e. exact identification of the directional `F`-score with `-(1/t) • m_W y`:
  have hscore_eq : ∀ᵐ y : Vec n,
      euclidNormSq (fun i : Fin n =>
        deriv (fun s : ℝ => Real.log (g (y + s • P_F.mulVec (Pi.single i 1)))) 0) * g y =
        t⁻¹ ^ 2 * (euclidNormSq (condNoiseMean μ f y) * g y) := by
    have hint_all_coord : ∀ᵐ y : Vec n, ∀ j : Fin n,
        Integrable (fun w : Vec n => w j * LogConcaveEntropy278.noiseJoint f (w, y)) μ :=
      ae_all_iff.mpr fun j => (integrable_noiseJoint_mul_coord hμ hf j).prod_left_ae
    filter_upwards [condNoiseMean_inRange_orthProj_ae hP ht hf, hint_all_coord] with y hinR hy_coord
    rcases (hg_nn y).eq_or_lt with hg0 | hgpos
    · rw [← hg0]; simp
    · have hcoord_eq : (fun i : Fin n =>
          deriv (fun s : ℝ => Real.log (g (y + s • P_F.mulVec (Pi.single i 1)))) 0) =
          -(1 / t) • condNoiseMean μ f y := by
        funext i
        let u_i : Vec n := P_F.mulVec (Pi.single i 1)
        have hu_inR : P_F.mulVec u_i = u_i := by
          dsimp only [u_i]; rw [Matrix.mulVec_mulVec, hP.2.1]
        have hdir : HasDerivAt (fun s : ℝ => Real.log (g (y + s • u_i)))
            ((-(1 / t) * ∫ w, dot u_i w * f (y - w) ∂μ) / g y) 0 := by
          have hd := hasDerivAt_convolveNoise_gaussLaw_orthProj hP ht hf hu_inR y
          have hgne : convolveNoise (gaussLaw (t • P_F)) f (y + (0 : ℝ) • u_i) ≠ 0 := by
            simpa only [zero_smul, add_zero] using hgpos.ne'
          simpa only [zero_smul, add_zero] using hd.log hgne
        rw [hdir.deriv]
        have hrhs_eq : (-(1 / t) * ∫ w, dot u_i w * f (y - w) ∂μ) / g y =
            dot u_i (-(1 / t) • condNoiseMean μ f y) := by
          rw [dot_smul_right, mul_div_assoc]
          congr 1
          have hsum : (fun w : Vec n => dot u_i w * f (y - w)) =
              fun w => ∑ j : Fin n, u_i j * (w j * LogConcaveEntropy278.noiseJoint f (w, y)) := by
            funext w
            simp only [dot, LogConcaveEntropy278.noiseJoint, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsum, integral_finsetSum _ fun j _ => (hy_coord j).const_mul (u_i j),
            Finset.sum_div]
          simp only [dot, condNoiseMean, integral_const_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_div_assoc, ← integral_div]
          congr 1
          refine integral_congr_ae (.of_forall fun w => ?_)
          simp [condNoiseDensity, LogConcaveEntropy278.noiseJoint, mul_div_assoc, g, μ]
        rw [hrhs_eq]
        dsimp only [u_i]
        rw [dot_mulVec_transpose, hP.1, Matrix.mulVec_smul, hinR]
        simp only [dot, Pi.single_apply, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      rw [hcoord_eq]
      have hsmul : euclidNormSq (-(1 / t) • condNoiseMean μ f y) =
          t⁻¹ ^ 2 * euclidNormSq (condNoiseMean μ f y) := by
        simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
          neg_sq, one_div]
      rw [hsmul, mul_assoc]
  -- Step 3: Prove integrability directly from the `kl` dominance bound and integrate!
  have hdom_int : Integrable (fun y : Vec n =>
      t⁻¹ ^ 2 * (2 * t * (g y * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)))) volume :=
    (hkl_int.const_mul (2 * t)).const_mul (t⁻¹ ^ 2)
  have hmeas_mW : Measurable (fun y : Vec n => condNoiseMean μ f y) := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun y : Vec n => ∫ w, w i * condNoiseDensity μ f y w ∂μ)
    have hm_coord : Measurable (fun p : Vec n × Vec n => p.1 i) :=
      ((continuous_apply i).comp continuous_fst).measurable
    have hm_joint : Measurable (fun p : Vec n × Vec n => LogConcaveEntropy278.noiseJoint f p) :=
      hf.upper.measurable.comp (measurable_snd.sub measurable_fst)
    have hm_out : Measurable (fun y : Vec n => convolveNoise μ f y) :=
      hm_joint.stronglyMeasurable.integral_prod_left'.measurable
    have hm_integrand : Measurable (fun p : Vec n × Vec n =>
        p.1 i * (LogConcaveEntropy278.noiseJoint f p / convolveNoise μ f p.2)) :=
      hm_coord.mul (hm_joint.div (hm_out.comp measurable_snd))
    exact hm_integrand.stronglyMeasurable.integral_prod_left'.measurable
  have hmeas_rhs : Measurable (fun y : Vec n =>
      t⁻¹ ^ 2 * (euclidNormSq (condNoiseMean μ f y) * g y)) := by
    refine measurable_const.mul ((Finset.measurable_sum Finset.univ fun i _ =>
      ((continuous_apply i).measurable.comp hmeas_mW).pow_const 2).mul ?_)
    exact (hf.upper.measurable.comp (measurable_snd.sub measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable
  have hrhs_int : Integrable (fun y : Vec n =>
      t⁻¹ ^ 2 * (euclidNormSq (condNoiseMean μ f y) * g y)) volume := by
    refine hdom_int.mono' hmeas_rhs.aestronglyMeasurable ?_
    filter_upwards [hmW_le_kl] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (euclidNormSq_nonneg _) (hg_nn y)))]
    exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
  have hfisher_int : Integrable (fun y : Vec n =>
      euclidNormSq (fun i : Fin n =>
        deriv (fun s : ℝ => Real.log (g (y + s • P_F.mulVec (Pi.single i 1)))) 0) * g y) volume :=
    hrhs_int.congr (hscore_eq.mono fun _ h => h.symm)
  have hle_dom : (fun y : Vec n =>
      euclidNormSq (fun i : Fin n =>
        deriv (fun s : ℝ => Real.log (g (y + s • P_F.mulVec (Pi.single i 1)))) 0) * g y) ≤ᵐ[volume]
      fun y : Vec n =>
        t⁻¹ ^ 2 * (2 * t * (g y * LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1))) := by
    filter_upwards [hscore_eq, hmW_le_kl] with y h1 h2
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hint_mono := integral_mono_ae hfisher_int hdom_int hle_dom
  rw [integral_const_mul, integral_const_mul] at hint_mono
  have hkl_val' : (∫ y : Vec n, g y *
      LogConcaveEntropy278.kl μ (condNoiseDensity μ f y) (fun _ => 1)) =
      diffEntropy g - diffEntropy f := hkl_val
  rw [hkl_val'] at hint_mono
  have hmul := mul_le_mul_of_nonneg_left hint_mono ht.le
  change t * subspaceFisher P_F g ≤ _
  refine hmul.trans (le_of_eq ?_)
  field_simp [ht.ne']

/-! ## Section 5: Main Theorem 6.2 (`thm_6_2_of_envelope`) -/

/-- **Theorem 6.2 (`th:heat`)** from Lemma 6.1 (`henv`):
1. For any isotropic log-concave `f` on `ℝ^n` (`n ≥ 1`) and any independent subgaussian noise
   `(μ, Γ)` (`Γ ⪰ 0`), `0 ≤ h(X + W) - h(X) ≤ C √(n tr Γ)`.
2. For subspace Gaussian noise `gaussLaw (t • P_F)` (`t > 0`, `IsOrthProj P_F k`, `k ≥ 1`),
   `t * subspaceFisher P_F g ≤ 2 * (h(g) - h(f)) ≤ C √(n k t)`. -/
theorem thm_6_2_of_envelope {C_env : ℝ} (hC_env : 0 < C_env)
    (henv : ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef →
        Real.log (∫ y : Vec n, envelopeQ f Γ y) ≤ C_env * Real.sqrt ((n : ℝ) * Γ.trace)) :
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
  -- First prove the sharp bound `diffEntropy g - diffEntropy f ≤ 2 * C_env * √(n tr Γ)`:
  have hmain : ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (μ : Measure (Vec n)) (Γ : Matrix (Fin n) (Fin n) ℝ),
        IsSubgaussianNoise μ Γ →
        0 ≤ diffEntropy (convolveNoise μ f) - diffEntropy f ∧
        diffEntropy (convolveNoise μ f) - diffEntropy f ≤
          (2 * C_env) * Real.sqrt ((n : ℝ) * Γ.trace) := by
    intro n hn f hf μ Γ hμ
    have := hμ.prob
    obtain ⟨_, _, hM⟩ := hf.logLaw.mode
    have hnonneg : 0 ≤ diffEntropy (convolveNoise μ f) - diffEntropy f :=
      LogConcaveEntropy278.entropy_gain_noise_nonneg_of_finiteSecondMoments μ hf.logLaw.law
        hf.logLaw.upper.measurable hM hf.logLaw.moments hμ.integrable_sq
    refine ⟨hnonneg, ?_⟩
    -- For every `ε > 0`, apply `(6.7)` and Inequality B to `Γ_ε = Γ + ε • 1`:
    have heps : ∀ ε : ℝ, 0 < ε →
        diffEntropy (convolveNoise μ f) - diffEntropy f ≤
          (2 * C_env) * Real.sqrt ((n : ℝ) * (Γ.trace + ε * (n : ℝ))) := by
      intro ε hε
      obtain ⟨hpd, hsub⟩ := hμ.add_eps hε
      have hA := entropy_sub_le_envelope_add_condQuad hf.logLaw hsub hpd
      have ⟨_, hB⟩ := integral_condQuad_le_two_entropy_sub hf.logLaw hsub hpd
      have hE := henv n hn f hf (Γ + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) hpd
      have htr : (Γ + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = Γ.trace + ε * (n : ℝ) := by
        simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
      rw [htr] at hE
      linarith
    -- Pass to the limit `ε = 1 / (m + 1) → 0`:
    have htend : Tendsto (fun m : ℕ =>
        (2 * C_env) * Real.sqrt ((n : ℝ) * (Γ.trace + ((m : ℝ) + 1)⁻¹ * (n : ℝ))))
        atTop (𝓝 ((2 * C_env) * Real.sqrt ((n : ℝ) * Γ.trace))) := by
      have h0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 : Tendsto (fun m : ℕ => (n : ℝ) * (Γ.trace + ((m : ℝ) + 1)⁻¹ * (n : ℝ)))
          atTop (𝓝 ((n : ℝ) * Γ.trace)) := by
        simpa using ((h0.mul_const (n : ℝ)).const_add Γ.trace).const_mul (n : ℝ)
      exact (Real.continuous_sqrt.continuousAt.tendsto.comp h1).const_mul (2 * C_env)
    exact ge_of_tendsto htend (Eventually.of_forall fun m => heps (((m : ℝ) + 1)⁻¹) (by positivity))
  refine ⟨4 * C_env, by positivity, ?_, ?_⟩
  · intro n hn f hf μ Γ hμ
    obtain ⟨h0, hub⟩ := hmain n hn f hf μ Γ hμ
    refine ⟨h0, hub.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · intro n k hn hk f hf P_F hP t ht
    refine ⟨subspaceFisher_le_entropy_gain hf.logLaw hP ht, ?_⟩
    have hμ := isSubgaussianNoise_gaussLaw (hP.posSemidef.smul ht.le)
    have ⟨_, hub⟩ := hmain n hn f hf (gaussLaw (t • P_F)) (t • P_F) hμ
    have htr : (t • P_F).trace = t * (k : ℝ) := by
      rw [Matrix.trace_smul, smul_eq_mul, hP.2.2]
    rw [htr] at hub
    have heq : (n : ℝ) * (t * (k : ℝ)) = (n : ℝ) * (k : ℝ) * t := by ring
    rw [heq] at hub
    linarith

end ProjectionLoss

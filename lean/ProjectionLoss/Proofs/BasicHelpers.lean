-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Defs.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

/-! ## Elementary vector, matrix, and log-concave helpers -/

theorem dot_comm {n : ℕ} (x y : Vec n) : dot x y = dot y x := by
  simp only [dot, mul_comm]

theorem dot_self {n : ℕ} (x : Vec n) : dot x x = euclidNormSq x := by
  simp only [dot, euclidNormSq, sq]

theorem euclidNormSq_nonneg {n : ℕ} (x : Vec n) : 0 ≤ euclidNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem euclidNorm_nonneg {n : ℕ} (x : Vec n) : 0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

theorem euclidNorm_sq {n : ℕ} (x : Vec n) : euclidNorm x ^ 2 = euclidNormSq x :=
  Real.sq_sqrt (euclidNormSq_nonneg x)

theorem frobNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNormSq_eq_trace_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq A = (A * A.transpose).trace := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem dot_mulVec_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Vec n) :
    dot (A.mulVec x) y = dot x (A.transpose.mulVec y) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem dot_add_left {n : ℕ} (x y z : Vec n) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_sub_left {n : ℕ} (x y z : Vec n) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_smul_left {n : ℕ} (c : ℝ) (x y : Vec n) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dot_smul_right {n : ℕ} (c : ℝ) (x y : Vec n) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_sq_le_mul {n : ℕ} (x y : Vec n) :
    (dot x y) ^ 2 ≤ euclidNormSq x * euclidNormSq y := by
  simpa only [dot, euclidNormSq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-! ## LogConcaveDensity core properties (bridging to LogConcaveEntropy278) -/

namespace LogConcaveDensity

variable {n : ℕ} {f : Vec n → ℝ}

theorem mode (hf : LogConcaveDensity f) : ∃ z, 0 < f z ∧ ∀ x, f x ≤ f z :=
  LogConcaveEntropy278.exists_mode hf.nonneg hf.mass hf.upper hf.concave

theorem moments (hf : LogConcaveDensity f) : LogConcaveEntropy278.Affine.FiniteSecondMoments f := by
  obtain ⟨z, hz, hbound⟩ := hf.mode
  refine LogConcaveEntropy278.finiteSecondMoments_of_mode hf.nonneg hf.mass hf.upper hf.concave
    hz hbound ?_
  exact LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave (by positivity)

theorem law (hf : LogConcaveDensity f) : LogConcaveEntropy278.Law volume f := by
  obtain ⟨_, _, hb⟩ := hf.mode
  exact LogConcaveEntropy278.Affine.law_of_bounded_finiteSecondMoments
    hf.nonneg hf.mass hb hf.moments

theorem positive_covariance (hf : LogConcaveDensity f) :
    (LogConcaveEntropy278.Affine.cov f).PosDef :=
  LogConcaveEntropy278.Affine.cov_posDef hf.law hf.moments

theorem gaussian_bound (hf : LogConcaveDensity f) :
    diffEntropy f ≤ LogConcaveEntropy278.gaussianEntropy n +
      Real.log (LogConcaveEntropy278.Affine.cov f).det / 2 :=
  LogConcaveEntropy278.Affine.entropy_le_gaussian hf.law hf.moments

/-- Every log-concave probability density has exponential tail decay:
`∃ A > 0, c > 0, ∀ x, f x ≤ A * exp (-c * ‖x‖)`. -/
theorem exp_decay (hf : LogConcaveDensity f) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x : Vec n, f x ≤ A * Real.exp (-c * ‖x‖) := by
  obtain ⟨z, hz, hbound⟩ := hf.mode
  have hcomp : IsCompact {x | f z / Real.exp 1 ≤ f x} :=
    LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave (by positivity)
  obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
  set D : ℝ := max R 0 + ‖z‖ + 1
  have hD : 0 < D := by positivity
  refine ⟨f z * Real.exp 1, D⁻¹, by positivity, inv_pos.mpr hD, fun x => ?_⟩
  rcases (hf.nonneg x).eq_or_lt with hx0 | hxpos
  · rw [← hx0]; positivity
  · set t : ℝ := Real.log (f z) - Real.log (f x)
    have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hxpos (hbound x))
    have ht1 : 0 < 1 + t := by linarith
    set r : ℝ := (1 + t)⁻¹
    have hr0 : 0 ≤ r := (inv_pos.mpr ht1).le
    have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hrt : r * t ≤ 1 := by
      change (1 + t)⁻¹ * t ≤ 1
      rw [← div_eq_inv_mul, div_le_iff₀ ht1]; linarith
    have hsum : r + (1 - r) = 1 := by ring
    have hypos : 0 < f (r • x + (1 - r) • z) :=
      hf.concave.1 hxpos hz hr0 (sub_nonneg.mpr hr1) hsum
    have hlog := hf.concave.2 hxpos hz hr0 (sub_nonneg.mpr hr1) hsum
    simp only [smul_eq_mul] at hlog
    have hlog' : Real.log (f z) - 1 ≤ Real.log (f (r • x + (1 - r) • z)) := by
      dsimp only [t] at hrt
      linarith
    have hlev : f z / Real.exp 1 ≤ f (r • x + (1 - r) • z) := by
      have := Real.exp_le_exp.mpr hlog'
      rwa [Real.exp_sub, Real.exp_log hz, Real.exp_log hypos] at this
    have hnorm_y : ‖r • x + (1 - r) • z‖ ≤ max R 0 := (hR _ hlev).trans (le_max_left R 0)
    have hnorm_x : r * ‖x‖ ≤ max R 0 + ‖z‖ := by
      have htri := norm_sub_le (r • x + (1 - r) • z) ((1 - r) • z)
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr0,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr1)] at htri
      have hzle : (1 - r) * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) (by linarith)
      linarith
    have hx_le : ‖x‖ ≤ D * (1 + t) := by
      have h1 : ‖x‖ ≤ (max R 0 + ‖z‖) * (1 + t) := by
        have := mul_le_mul_of_nonneg_right hnorm_x ht1.le
        rwa [mul_comm r ‖x‖, mul_assoc, inv_mul_cancel₀ ht1.ne', mul_one] at this
      have h2 : max R 0 + ‖z‖ ≤ D := by dsimp [D]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 ht1.le)
    have hlog_fx : Real.log (f x) ≤ Real.log (f z) + 1 - D⁻¹ * ‖x‖ := by
      have hdiv : D⁻¹ * ‖x‖ ≤ 1 + t := by
        rw [← div_eq_inv_mul, div_le_iff₀ hD]; linarith
      dsimp only [t] at hdiv
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_fx
    rw [Real.exp_log hxpos, show Real.log (f z) + 1 - D⁻¹ * ‖x‖ =
      (Real.log (f z) + 1) + (-D⁻¹ * ‖x‖) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hz] at hexp
    exact hexp

end LogConcaveDensity

theorem IsotropicLogConcave.toIsotropic {n : ℕ} {f : Vec n → ℝ}
    (hf : IsotropicLogConcave f) : LogConcaveEntropy278.Isotropic f where
  toLaw := hf.logLaw.law
  moments := hf.logLaw.moments
  centered := hf.centered
  normalized := hf.normalized

/-! ## Orthogonal matrices and rotated densities -/

namespace IsOrthogonalMatrix

variable {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}

theorem mul_transpose (hQ : IsOrthogonalMatrix Q) : Q * Q.transpose = 1 :=
  mul_eq_one_comm.mp hQ

theorem det_sq (hQ : IsOrthogonalMatrix Q) : Q.det ^ 2 = 1 := by
  have h := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  exact h

theorem abs_det (hQ : IsOrthogonalMatrix Q) : |Q.det| = 1 := by
  have h := hQ.det_sq
  have h2 : |Q.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, h, one_pow]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp h2

theorem det_ne_zero (hQ : IsOrthogonalMatrix Q) : Q.det ≠ 0 := by
  intro hz
  have := hQ.det_sq
  rw [hz, zero_pow (by norm_num)] at this
  exact zero_ne_one this

/-- Linear equivalence `x ↦ Q x` associated to an orthogonal matrix `Q`. -/
def toLinearEquiv (hQ : IsOrthogonalMatrix Q) : Vec n ≃ₗ[ℝ] Vec n where
  toFun := Q.mulVec
  invFun := Q.transpose.mulVec
  map_add' := Q.mulVec_add
  map_smul' := Q.mulVec_smul
  left_inv x := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  right_inv x := by rw [Matrix.mulVec_mulVec, hQ.mul_transpose, Matrix.one_mulVec]

theorem mat_toLinearEquiv (hQ : IsOrthogonalMatrix Q) :
    LogConcaveEntropy278.Affine.mat hQ.toLinearEquiv = Q := by
  ext i j
  simp only [LogConcaveEntropy278.Affine.mat, LinearMap.toMatrix'_apply, toLinearEquiv]
  change (Q.mulVec (Pi.single j 1)) i = Q i j
  simp [Matrix.mulVec_single]

theorem rotateDensity_eq_transform (hQ : IsOrthogonalMatrix Q) (f : Vec n → ℝ) :
    rotateDensity Q f = LogConcaveEntropy278.Affine.transform hQ.toLinearEquiv 0 f := by
  funext y
  simp only [rotateDensity, LogConcaveEntropy278.Affine.transform, sub_zero,
    ← LogConcaveEntropy278.Affine.mat_det, hQ.mat_toLinearEquiv, hQ.abs_det, div_one]
  rfl

theorem rotateDensity_logConcave (hQ : IsOrthogonalMatrix Q) {f : Vec n → ℝ}
    (hf : LogConcaveDensity f) : LogConcaveDensity (rotateDensity Q f) := by
  have hcont : Continuous (fun y : Vec n => Q.transpose.mulVec y) :=
    Q.transpose.mulVecLin.continuous_of_finiteDimensional
  refine ⟨fun y => hf.nonneg _, ?_,
    fun x y hy => hcont.continuousAt.eventually (hf.upper (Q.transpose.mulVec x) y hy), ?_⟩
  · rw [hQ.rotateDensity_eq_transform]
    exact (LogConcaveEntropy278.Affine.integral_transform hQ.toLinearEquiv 0 f).trans hf.mass
  · refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      change 0 < f (Q.transpose.mulVec (a • x + b • y))
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact hf.concave.1 hx hy ha hb hab
    · intro x hx y hy a b ha hb hab
      change a • Real.log (f (Q.transpose.mulVec x)) + b • Real.log (f (Q.transpose.mulVec y)) ≤
        Real.log (f (Q.transpose.mulVec (a • x + b • y)))
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact hf.concave.2 hx hy ha hb hab

theorem rotateDensity_isotropic (hQ : IsOrthogonalMatrix Q) {f : Vec n → ℝ}
    (hf : IsotropicLogConcave f) : IsotropicLogConcave (rotateDensity Q f) := by
  refine ⟨hQ.rotateDensity_logConcave hf.logLaw, ?_, ?_⟩
  · rw [hQ.rotateDensity_eq_transform,
      LogConcaveEntropy278.Affine.mean_transform hQ.toLinearEquiv 0 hf.logLaw.law hf.logLaw.moments,
      hf.centered, map_zero, add_zero]
  · rw [hQ.rotateDensity_eq_transform,
      LogConcaveEntropy278.Affine.cov_transform hQ.toLinearEquiv 0 hf.logLaw.law hf.logLaw.moments,
      hQ.mat_toLinearEquiv, hf.normalized, Matrix.mul_one, hQ.mul_transpose]

theorem rotateDensity_diffEntropy (hQ : IsOrthogonalMatrix Q) {f : Vec n → ℝ}
    (hf : LogConcaveDensity f) :
    diffEntropy (rotateDensity Q f) = diffEntropy f := by
  rw [diffEntropy, hQ.rotateDensity_eq_transform,
    LogConcaveEntropy278.Affine.entropy_transform hQ.toLinearEquiv 0 hf.law,
    ← LogConcaveEntropy278.Affine.mat_det, hQ.mat_toLinearEquiv, hQ.abs_det, Real.log_one, add_zero]
  rfl

theorem rotateDensity_gaussDeficit (hQ : IsOrthogonalMatrix Q) {f : Vec n → ℝ}
    (hf : LogConcaveDensity f) :
    gaussDeficit (rotateDensity Q f) = gaussDeficit f := by
  simp only [gaussDeficit, hQ.rotateDensity_diffEntropy hf]

end IsOrthogonalMatrix

/-! ## Coordinate join / split identities -/

theorem coordSplit_coordJoin {d k : ℕ} (y : Vec d) (z : Vec k) :
    coordSplit d k (coordJoin y z) = (y, z) := by
  ext i
  · change Fin.append y z (finSumFinEquiv (Sum.inl i)) = y i
    simp [finSumFinEquiv]
  · change Fin.append y z (finSumFinEquiv (Sum.inr i)) = z i
    simp [finSumFinEquiv]

theorem coordJoin_coordSplit {d k : ℕ} (x : Vec (d + k)) :
    coordJoin (coordSplit d k x).1 (coordSplit d k x).2 = x := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [coordJoin, Fin.append_left]
    change x (finSumFinEquiv (Sum.inl a)) = x (Fin.castAdd k a)
    simp [finSumFinEquiv]
  · rw [coordJoin, Fin.append_right]
    change x (finSumFinEquiv (Sum.inr b)) = x (Fin.natAdd d b)
    simp [finSumFinEquiv]

/-! ## Isotropic cube density properties -/

theorem isoCube_volume (n : ℕ) :
    volume (isoCube n) = ENNReal.ofReal ((2 * Real.sqrt 3) ^ n) := by
  rw [isoCube, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

theorem isoCube_closed (n : ℕ) : IsClosed (isoCube n) :=
  isClosed_set_pi fun _ _ => isClosed_Icc

theorem isoCubeDensity_logConcave (n : ℕ) : LogConcaveDensity (isoCubeDensity n) := by
  have hc : (0 : ℝ) < (2 * Real.sqrt 3)⁻¹ ^ n := by positivity
  refine ⟨fun x => by unfold isoCubeDensity; split_ifs <;> positivity, ?_, ?_, ?_⟩
  · have heq : isoCubeDensity n = (isoCube n).indicator (fun _ => (2 * Real.sqrt 3)⁻¹ ^ n) := by
      funext x
      simp [isoCubeDensity, Set.indicator]
    rw [heq, integral_indicator (isoCube_closed n).measurableSet,
      setIntegral_const, smul_eq_mul, Measure.real, isoCube_volume,
      ENNReal.toReal_ofReal (by positivity), inv_pow, mul_inv_cancel₀ (by positivity)]
  · intro x y hy
    have hpos : isoCubeDensity n x < y := hy
    by_cases hx : x ∈ isoCube n
    · have hval : (2 * Real.sqrt 3)⁻¹ ^ n < y := by
        simpa [isoCubeDensity, hx] using hpos
      refine Filter.Eventually.of_forall fun z => ?_
      change isoCubeDensity n z < y
      unfold isoCubeDensity
      by_cases hz : z ∈ isoCube n
      · simp only [hz, ↓reduceIte]; exact hval
      · simp only [hz, ↓reduceIte]; exact lt_trans hc hval
    · have h0 : 0 < y := by simpa [isoCubeDensity, hx] using hpos
      filter_upwards [(isoCube_closed n).isOpen_compl.mem_nhds hx] with z hz
      have hnz : z ∉ isoCube n := hz
      simpa [isoCubeDensity, hnz] using h0
  · have hset : {x | 0 < isoCubeDensity n x} = isoCube n := by
      ext x
      simp only [Set.mem_ofPred_eq, isoCubeDensity]
      by_cases hx : x ∈ isoCube n <;> simp [hx]
    rw [hset]
    refine ⟨convex_pi fun _ _ => convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hmem : a • x + b • y ∈ isoCube n :=
      (convex_pi fun _ _ => convex_Icc _ _) hx hy ha hb hab
    simp only [isoCubeDensity, hx, hy, hmem, ↓reduceIte, smul_eq_mul]
    rw [← add_mul, hab, one_mul]

theorem isoCubeDensity_isotropic (n : ℕ) : IsotropicLogConcave (isoCubeDensity n) := by
  have hlog := isoCubeDensity_logConcave n
  let g1 : ℝ → ℝ := (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => (2 * Real.sqrt 3)⁻¹)
  have hprod : ∀ x : Vec n, isoCubeDensity n x = ∏ k : Fin n, g1 (x k) := by
    intro x
    unfold isoCubeDensity
    by_cases hx : x ∈ isoCube n
    · simp only [hx, ↓reduceIte]
      have hmem : ∀ k : Fin n, x k ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) :=
        fun k => hx k (Set.mem_univ k)
      simp only [g1, Set.indicator_of_mem (hmem _), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · simp only [hx, ↓reduceIte]
      have hex : ∃ k : Fin n, x k ∉ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) := by
        by_contra hall
        push Not at hall
        exact hx fun k _ => hall k
      obtain ⟨k, hk⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)
  have hg1_int : (∫ t : ℝ, g1 t) = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity),
      mul_inv_cancel₀ (by positivity)]
  have hg1_mean : (∫ t : ℝ, t * g1 t) = 0 := by
    have h1 : (fun t : ℝ => t * g1 t) =
        (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun t => t * (2 * Real.sqrt 3)⁻¹) := by
      funext t; by_cases ht : t ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) <;> simp [g1, ht]
    rw [h1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg 3])]
    rw [intervalIntegral.integral_mul_const]
    simp [integral_id]
  have hg1_var : (∫ t : ℝ, t ^ 2 * g1 t) = 1 := by
    have h1 : (fun t : ℝ => t ^ 2 * g1 t) =
        (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun t => t ^ 2 * (2 * Real.sqrt 3)⁻¹) := by
      funext t; by_cases ht : t ∈ Set.Icc (-Real.sqrt 3) (Real.sqrt 3) <;> simp [g1, ht]
    rw [h1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg 3]),
      intervalIntegral.integral_mul_const, integral_pow]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      rw [pow_succ, hsq]
    have hneg3 : (-Real.sqrt 3) ^ 3 = -(3 * Real.sqrt 3) := by
      rw [neg_pow, hcube]
      norm_num
    have hpos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    norm_num only [Nat.cast_ofNat]
    rw [hcube, hneg3]
    field_simp [hpos]
    norm_num
  have hmean : LogConcaveEntropy278.Affine.mean (isoCubeDensity n) = 0 := by
    funext i
    change (∫ x : Vec n, x i * isoCubeDensity n x) = 0
    let fk : Fin n → ℝ → ℝ := fun k t => if k = i then t * g1 t else g1 t
    have hfn : (fun x : Vec n => x i * isoCubeDensity n x) = fun x => ∏ k : Fin n, fk k (x k) := by
      funext x
      rw [hprod x,
        ← Finset.mul_prod_erase Finset.univ (fun k => g1 (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k => fk k (x k)) (Finset.mem_univ i)]
      simp only [fk, ↓reduceIte, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hne]
    rw [hfn]
    change (∫ x : Fin n → ℝ, ∏ k : Fin n, fk k (x k) ∂Measure.pi (fun _ => volume)) = 0
    rw [integral_fintype_prod_eq_prod (f := fk)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [fk, hg1_mean])
  refine ⟨hlog, hmean, ?_⟩
  ext i j
  simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hmean, sub_zero]
  by_cases hij : i = j
  · subst hij
    change (∫ x : Vec n, x i * x i * isoCubeDensity n x) = (1 : Matrix (Fin n) (Fin n) ℝ) i i
    rw [Matrix.one_apply_eq i]
    let fk : Fin n → ℝ → ℝ := fun k t => if k = i then t ^ 2 * g1 t else g1 t
    have hfn : (fun x : Vec n => x i * x i * isoCubeDensity n x) =
        fun x => ∏ k : Fin n, fk k (x k) := by
      funext x
      rw [hprod x, ← sq,
        ← Finset.mul_prod_erase Finset.univ (fun k => g1 (x k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k => fk k (x k)) (Finset.mem_univ i)]
      simp only [fk, ↓reduceIte, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hne]
    rw [hfn]
    change (∫ x : Fin n → ℝ, ∏ k : Fin n, fk k (x k) ∂Measure.pi (fun _ => volume)) = 1
    rw [integral_fintype_prod_eq_prod (f := fk)]
    rw [Finset.prod_eq_single i]
    · simp [fk, hg1_var]
    · intro k _ hki; simp [fk, hki, hg1_int]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · change (∫ x : Vec n, x i * x j * isoCubeDensity n x) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [Matrix.one_apply_ne hij]
    let fk : Fin n → ℝ → ℝ := fun k t =>
      if k = i then t * g1 t else if k = j then t * g1 t else g1 t
    have hfn : (fun x : Vec n => x i * x j * isoCubeDensity n x) =
        fun x => ∏ k : Fin n, fk k (x k) := by
      funext x
      rw [hprod x]
      have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hi_mem,
        ← Finset.mul_prod_erase _ _ hj_mem]
      have hrhs :
          (∏ k : Fin n, fk k (x k)) =
          (x i * g1 (x i)) * ((x j * g1 (x j)) *
            ∏ k ∈ (Finset.univ.erase i).erase j, g1 (x k)) := by
        rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
        simp only [fk, ↓reduceIte, Ne.symm hij]
        congr 2
        refine Finset.prod_congr rfl fun k hk => ?_
        have h1 : k ≠ j := (Finset.mem_erase.mp hk).1
        have h2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [h1, h2]
      rw [hrhs]
      ring
    rw [hfn]
    change (∫ x : Fin n → ℝ, ∏ k : Fin n, fk k (x k) ∂Measure.pi (fun _ => volume)) = 0
    rw [integral_fintype_prod_eq_prod (f := fk)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [fk, hg1_mean])

theorem isoCubeDensity_diffEntropy (n : ℕ) :
    diffEntropy (isoCubeDensity n) = (n : ℝ) * Real.log (2 * Real.sqrt 3) := by
  have heq : (fun x : Vec n => isoCubeDensity n x * Real.log (isoCubeDensity n x)) =
      (isoCube n).indicator (fun _ => (2 * Real.sqrt 3)⁻¹ ^ n *
        Real.log ((2 * Real.sqrt 3)⁻¹ ^ n)) := by
    funext x
    unfold isoCubeDensity
    by_cases hx : x ∈ isoCube n <;> simp [hx]
  rw [diffEntropy, LogConcaveEntropy278.entropy, heq,
    integral_indicator (isoCube_closed n).measurableSet, setIntegral_const, smul_eq_mul,
    Measure.real, isoCube_volume, ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul,
    Real.log_inv, Real.log_pow]
  ring

/-! ## Shadow profile and marginal regularity -/

/-- `t ↦ exp (-a * |t|)` is integrable on `ℝ` for every `a > 0`. -/
theorem integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|)) volume := by
  have h1 := (integrableOn_exp_mul_Ioi (show -a < 0 by linarith) 0).integrable_indicator
    measurableSet_Ioi
  have h2 := (integrableOn_exp_mul_Iic ha 0).integrable_indicator measurableSet_Iic
  refine (h1.add h2).congr (.of_forall fun t => ?_)
  simp only [Pi.add_apply]
  by_cases ht : 0 < t
  · have hmem : t ∈ Set.Ioi (0 : ℝ) := ht
    have hnot : t ∉ Set.Iic (0 : ℝ) := not_le.mpr ht
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero, abs_of_pos ht]
  · have hnot : t ∉ Set.Ioi (0 : ℝ) := ht
    have hmem : t ∈ Set.Iic (0 : ℝ) := not_lt.mp ht
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add, abs_of_nonpos hmem,
      mul_neg, neg_mul, neg_neg]

/-- `shadowProfile f` is upper semicontinuous (hence measurable) whenever `f ∘ coordSplit d k`
is a log-concave probability density. -/
theorem shadowProfile_upperSemicontinuous {d k : ℕ} {f : Vec d × Vec k → ℝ}
    (hf : LogConcaveDensity (f ∘ coordSplit d k)) :
    UpperSemicontinuous (shadowProfile f) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro t
  change IsClosed {y : Vec d | t ≤ shadowProfile f y}
  by_cases ht : t ≤ 0
  · have huniv : {y : Vec d | t ≤ shadowProfile f y} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨_, _, hb⟩ := hf.mode
      have hbdd : BddAbove (Set.range fun z : Vec k => f (y, z)) :=
        ⟨_, Set.forall_mem_range.mpr fun z => by
          simpa only [Function.comp_apply, coordSplit_coordJoin] using hb (coordJoin y z)⟩
      exact ht.trans ((hf.nonneg (coordJoin y 0)).trans (by
        have h0 : (f ∘ coordSplit d k) (coordJoin y 0) = f (y, 0) := by
          simp [coordSplit_coordJoin]
        rw [h0]
        exact le_ciSup hbdd 0))
    rw [huniv]
    exact isClosed_univ
  · push Not at ht
    have hcomp_split : IsCompact {x : Vec (d + k) | t ≤ (f ∘ coordSplit d k) x} :=
      LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave ht
    have hcomp_half : IsCompact {x : Vec (d + k) | t / 2 ≤ (f ∘ coordSplit d k) x} :=
      LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave (half_pos ht)
    have hcont_split : Continuous (coordSplit d k) := by
      refine Continuous.prodMk ?_ ?_ <;> exact continuous_pi fun i => continuous_apply _
    have hcont_join : Continuous (fun p : Vec d × Vec k => coordJoin p.1 p.2) := by
      refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [coordJoin, Fin.append_left]; exact (continuous_apply a).comp continuous_fst
      · simp only [coordJoin, Fin.append_right]; exact (continuous_apply b).comp continuous_snd
    have hcomp_f : IsCompact {p : Vec d × Vec k | t ≤ f p} := by
      have heq : {p : Vec d × Vec k | t ≤ f p} =
          coordSplit d k '' {x : Vec (d + k) | t ≤ (f ∘ coordSplit d k) x} := by
        ext ⟨y, z⟩
        constructor
        · intro h
          refine ⟨coordJoin y z, ?_, coordSplit_coordJoin y z⟩
          simpa only [Set.mem_ofPred_eq, Function.comp_apply, coordSplit_coordJoin] using h
        · rintro ⟨x, hx, hxy⟩
          rw [← hxy]; exact hx
      rw [heq]
      exact hcomp_split.image hcont_split
    have hcomp_f_half : IsCompact {p : Vec d × Vec k | t / 2 ≤ f p} := by
      have heq : {p : Vec d × Vec k | t / 2 ≤ f p} =
          coordSplit d k '' {x : Vec (d + k) | t / 2 ≤ (f ∘ coordSplit d k) x} := by
        ext ⟨y, z⟩
        constructor
        · intro h
          refine ⟨coordJoin y z, ?_, coordSplit_coordJoin y z⟩
          simpa only [Set.mem_ofPred_eq, Function.comp_apply, coordSplit_coordJoin] using h
        · rintro ⟨x, hx, hxy⟩
          rw [← hxy]; exact hx
      rw [heq]
      exact hcomp_half.image hcont_split
    have hEq : {y : Vec d | t ≤ shadowProfile f y} = Prod.fst '' {p : Vec d × Vec k | t ≤ f p} := by
      ext y
      constructor
      · intro hy
        obtain ⟨_, _, hb⟩ := hf.mode
        have hy' : t ≤ shadowProfile f y := hy
        have hslice_ne : {z : Vec k | t / 2 ≤ f (y, z)}.Nonempty := by
          have hlt : t / 2 < shadowProfile f y := by linarith
          obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup hlt
          exact ⟨z, hz.le⟩
        have hslice_comp : IsCompact {z : Vec k | t / 2 ≤ f (y, z)} := by
          have h1 : IsCompact (Prod.snd '' ({p : Vec d × Vec k | t / 2 ≤ f p} ∩ {p | p.1 = y})) :=
            (hcomp_f_half.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
          convert h1 using 1
          ext z
          simp
        have hu_y : UpperSemicontinuous (fun z : Vec k => f (y, z)) := by
          have hfu : UpperSemicontinuous f := by
            have heq_f : f = (f ∘ coordSplit d k) ∘ (fun p : Vec d × Vec k => coordJoin p.1 p.2) := by
              funext ⟨y', z'⟩; simp [coordSplit_coordJoin]
            rw [heq_f]
            exact fun p c hc => hcont_join.continuousAt.eventually (hf.upper _ c hc)
          exact fun z c hc => (continuous_const.prodMk continuous_id).continuousAt.eventually (hfu _ c hc)
        obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := UpperSemicontinuousOn.exists_isMaxOn hslice_ne hslice_comp
          (hu_y.upperSemicontinuousOn _)
        have hmax_all : ∀ z : Vec k, f (y, z) ≤ f (y, z₀) := fun z => by
          rcases le_total (t / 2) (f (y, z)) with hz | hz
          · exact hz₀_max hz
          · exact hz.trans hz₀_mem
        have hsup_le : shadowProfile f y ≤ f (y, z₀) := ciSup_le hmax_all
        exact ⟨(y, z₀), hy.trans hsup_le, rfl⟩
      · rintro ⟨⟨y', z⟩, hz, rfl⟩
        obtain ⟨_, _, hb⟩ := hf.mode
        have hbdd : BddAbove (Set.range fun z' : Vec k => f (y', z')) :=
          ⟨_, Set.forall_mem_range.mpr fun z' => by
            simpa only [Function.comp_apply, coordSplit_coordJoin] using hb (coordJoin y' z')⟩
        exact hz.trans (le_ciSup hbdd z)
    rw [hEq]
    exact (hcomp_f.image continuous_fst).isClosed

/-- `shadowProfile f` is integrable whenever `f ∘ coordSplit d k` is a log-concave density. -/
theorem integrable_shadowProfile {d k : ℕ} {f : Vec d × Vec k → ℝ}
    (hf : LogConcaveDensity (f ∘ coordSplit d k)) :
    Integrable (shadowProfile f) volume := by
  obtain ⟨A, c, hA, hc, hdec⟩ := hf.exp_decay
  have hdom : ∀ y : Vec d, shadowProfile f y ≤
      A * ∏ i : Fin d, Real.exp (-(c / (max d 1 : ℝ)) * |y i|) := by
    intro y
    refine ciSup_le fun z => ?_
    have h1 := hdec (coordJoin y z)
    simp only [Function.comp_apply, coordSplit_coordJoin] at h1
    have hnorm_ge : ∀ i : Fin d, |y i| ≤ ‖coordJoin y z‖ := fun i => by
      have hi := norm_le_pi_norm (coordJoin y z) (Fin.castAdd k i)
      simpa only [coordJoin, Fin.append_left, Real.norm_eq_abs] using hi
    have hsum_le : (∑ i : Fin d, |y i|) ≤ (max d 1 : ℝ) * ‖coordJoin y z‖ := by
      calc (∑ i : Fin d, |y i|)
          ≤ ∑ _i : Fin d, ‖coordJoin y z‖ := Finset.sum_le_sum fun i _ => hnorm_ge i
        _ = (d : ℝ) * ‖coordJoin y z‖ := by simp
        _ ≤ (max d 1 : ℝ) * ‖coordJoin y z‖ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left d 1) (norm_nonneg _)
    have hexp_le : Real.exp (-c * ‖coordJoin y z‖) ≤
        ∏ i : Fin d, Real.exp (-(c / (max d 1 : ℝ)) * |y i|) := by
      rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr; rw [← Finset.mul_sum]
      have hdpos : (0 : ℝ) < (max d 1 : ℝ) := by positivity
      have hdiv : (∑ i : Fin d, |y i|) / (max d 1 : ℝ) ≤ ‖coordJoin y z‖ :=
        (div_le_iff₀ hdpos).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv hc.le
      have heq : -(c / (max d 1 : ℝ)) * ∑ i : Fin d, |y i| =
          -(c * ((∑ i : Fin d, |y i|) / (max d 1 : ℝ))) := by ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_le hA.le)
  have hint_prod : Integrable (fun y : Vec d =>
      A * ∏ i : Fin d, Real.exp (-(c / (max d 1 : ℝ)) * |y i|)) volume :=
    (Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) =>
      Real.exp (-(c / (max d 1 : ℝ)) * |t|)) (fun _ => integrable_exp_neg_abs (by positivity))).const_mul A
  refine hint_prod.mono' (shadowProfile_upperSemicontinuous hf).measurable.aestronglyMeasurable
    (.of_forall fun y => ?_)
  obtain ⟨_, _, hb⟩ := hf.mode
  have hbdd : BddAbove (Set.range fun z : Vec k => f (y, z)) :=
    ⟨_, Set.forall_mem_range.mpr fun z => by
      simpa only [Function.comp_apply, coordSplit_coordJoin] using hb (coordJoin y z)⟩
  have hnn : 0 ≤ shadowProfile f y := by
    have h0 : 0 ≤ f (y, 0) := by
      have := hf.nonneg (coordJoin y 0)
      simpa only [Function.comp_apply, coordSplit_coordJoin] using this
    exact h0.trans (le_ciSup hbdd 0)
  rw [Real.norm_of_nonneg hnn]
  exact hdom y

/-- Marginal laws `marginalFst f` and `z ↦ ∫ y, f (y, z)` satisfy `LogConcaveEntropy278.Law`. -/
theorem law_marginalFst {d k : ℕ} {f : Vec d × Vec k → ℝ}
    (hf : LogConcaveDensity (f ∘ coordSplit d k)) :
    LogConcaveEntropy278.Law volume (marginalFst f) := by
  have hp : LogConcaveEntropy278.Law (volume.prod volume) f :=
    (LogConcaveEntropy278.law_split_iff f).mp hf.law
  have hm := LogConcaveEntropy278.jointMoments_iff.mpr hf.moments
  obtain ⟨h2, _, _⟩ := hm.fst hp (.of_forall fun _ => rfl)
  obtain ⟨A, c, hA, hc, hdec⟩ := hf.exp_decay
  have hint_z : Integrable (fun z : Vec k =>
      A * ∏ j : Fin k, Real.exp (-(c / (max k 1 : ℝ)) * |z j|)) volume :=
    (Integrable.fintype_prod (f := fun (_ : Fin k) (t : ℝ) =>
      Real.exp (-(c / (max k 1 : ℝ)) * |t|)) (fun _ => integrable_exp_neg_abs (by positivity))).const_mul A
  have hbdd : ∀ y : Vec d, marginalFst f y ≤
      ∫ z : Vec k, A * ∏ j : Fin k, Real.exp (-(c / (max k 1 : ℝ)) * |z j|) := by
    intro y
    by_cases hi : Integrable (fun z : Vec k => f (y, z)) volume
    · refine integral_mono hi hint_z fun z => ?_
      have h1 := hdec (coordJoin y z)
      simp only [Function.comp_apply, coordSplit_coordJoin] at h1
      have hnorm_ge : ∀ j : Fin k, |z j| ≤ ‖coordJoin y z‖ := fun j => by
        have hj := norm_le_pi_norm (coordJoin y z) (Fin.natAdd d j)
        simpa only [coordJoin, Fin.append_right, Real.norm_eq_abs] using hj
      have hsum_le : (∑ j : Fin k, |z j|) ≤ (max k 1 : ℝ) * ‖coordJoin y z‖ := by
        calc (∑ j : Fin k, |z j|)
            ≤ ∑ _j : Fin k, ‖coordJoin y z‖ := Finset.sum_le_sum fun j _ => hnorm_ge j
          _ = (k : ℝ) * ‖coordJoin y z‖ := by simp
          _ ≤ (max k 1 : ℝ) * ‖coordJoin y z‖ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left k 1) (norm_nonneg _)
      have hexp_le : Real.exp (-c * ‖coordJoin y z‖) ≤
          ∏ j : Fin k, Real.exp (-(c / (max k 1 : ℝ)) * |z j|) := by
        rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr; rw [← Finset.mul_sum]
        have hkpos : (0 : ℝ) < (max k 1 : ℝ) := by positivity
        have hdiv : (∑ j : Fin k, |z j|) / (max k 1 : ℝ) ≤ ‖coordJoin y z‖ :=
          (div_le_iff₀ hkpos).mpr (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hdiv hc.le
        have heq : -(c / (max k 1 : ℝ)) * ∑ j : Fin k, |z j| =
            -(c * ((∑ j : Fin k, |z j|) / (max k 1 : ℝ))) := by ring
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_le hA.le)
    · rw [marginalFst, integral_undef hi]
      exact integral_nonneg fun z => by positivity
  refine LogConcaveEntropy278.Affine.law_of_bounded_finiteSecondMoments
    (fun y => integral_nonneg fun z => hp.nonneg (y, z)) ?_ hbdd h2
  change (∫ y : Vec d, ∫ z : Vec k, f (y, z)) = 1
  rw [← integral_prod _ hp.integrable, hp.mass]

theorem law_marginalSnd {d k : ℕ} {f : Vec d × Vec k → ℝ}
    (hf : LogConcaveDensity (f ∘ coordSplit d k)) :
    LogConcaveEntropy278.Law volume (fun z : Vec k => ∫ y : Vec d, f (y, z)) := by
  have hp : LogConcaveEntropy278.Law (volume.prod volume) f :=
    (LogConcaveEntropy278.law_split_iff f).mp hf.law
  have hm := LogConcaveEntropy278.jointMoments_iff.mpr hf.moments
  obtain ⟨h2, _, _⟩ := hm.snd hp (.of_forall fun _ => rfl)
  obtain ⟨A, c, hA, hc, hdec⟩ := hf.exp_decay
  have hint_y : Integrable (fun y : Vec d =>
      A * ∏ i : Fin d, Real.exp (-(c / (max d 1 : ℝ)) * |y i|)) volume :=
    (Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) =>
      Real.exp (-(c / (max d 1 : ℝ)) * |t|)) (fun _ => integrable_exp_neg_abs (by positivity))).const_mul A
  have hbdd : ∀ z : Vec k, (∫ y : Vec d, f (y, z)) ≤
      ∫ y : Vec d, A * ∏ i : Fin d, Real.exp (-(c / (max d 1 : ℝ)) * |y i|) := by
    intro z
    by_cases hi : Integrable (fun y : Vec d => f (y, z)) volume
    · refine integral_mono hi hint_y fun y => ?_
      have h1 := hdec (coordJoin y z)
      simp only [Function.comp_apply, coordSplit_coordJoin] at h1
      have hnorm_ge : ∀ i : Fin d, |y i| ≤ ‖coordJoin y z‖ := fun i => by
        have hi' := norm_le_pi_norm (coordJoin y z) (Fin.castAdd k i)
        simpa only [coordJoin, Fin.append_left, Real.norm_eq_abs] using hi'
      have hsum_le : (∑ i : Fin d, |y i|) ≤ (max d 1 : ℝ) * ‖coordJoin y z‖ := by
        calc (∑ i : Fin d, |y i|)
            ≤ ∑ _i : Fin d, ‖coordJoin y z‖ := Finset.sum_le_sum fun i _ => hnorm_ge i
          _ = (d : ℝ) * ‖coordJoin y z‖ := by simp
          _ ≤ (max d 1 : ℝ) * ‖coordJoin y z‖ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left d 1) (norm_nonneg _)
      have hexp_le : Real.exp (-c * ‖coordJoin y z‖) ≤
          ∏ i : Fin d, Real.exp (-(c / (max d 1 : ℝ)) * |y i|) := by
        rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr; rw [← Finset.mul_sum]
        have hdpos : (0 : ℝ) < (max d 1 : ℝ) := by positivity
        have hdiv : (∑ i : Fin d, |y i|) / (max d 1 : ℝ) ≤ ‖coordJoin y z‖ :=
          (div_le_iff₀ hdpos).mpr (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hdiv hc.le
        have heq : -(c / (max d 1 : ℝ)) * ∑ i : Fin d, |y i| =
            -(c * ((∑ i : Fin d, |y i|) / (max d 1 : ℝ))) := by ring
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_le hA.le)
    · rw [integral_undef hi]
      exact integral_nonneg fun y => by positivity
  refine LogConcaveEntropy278.Affine.law_of_bounded_finiteSecondMoments
    (fun z => integral_nonneg fun y => hp.nonneg (y, z)) ?_ hbdd h2
  rw [← integral_prod_symm _ hp.integrable, hp.mass]

end ProjectionLoss

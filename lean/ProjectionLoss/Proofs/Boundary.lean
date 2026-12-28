-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers
public import ProjectionLoss.Inputs.Published

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

/-!
# Lemma 2.1 (`lem_2_1`): Constant-Vector Boundary Estimate

Proved from `LiuSunXiongInput` and `ConvexBoundaryGeometry` (complete proof, standard Lean axioms only).
-/

/-! ## Section 1: Euclidean, Matrix, and Gaussian Integrability Helpers -/

private theorem abs_apply_le_euclidNorm {n : ℕ} (x : Vec n) (i : Fin n) :
    |x i| ≤ euclidNorm x := by
  rw [euclidNorm, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem norm_le_euclidNorm {n : ℕ} (x : Vec n) : ‖x‖ ≤ euclidNorm x := by
  rw [pi_norm_le_iff_of_nonneg (euclidNorm_nonneg x)]
  intro i
  simpa only [Real.norm_eq_abs] using abs_apply_le_euclidNorm x i

private theorem euclidNormSq_le_mul_norm_sq {n : ℕ} (x : Vec n) :
    euclidNormSq x ≤ (n : ℝ) * ‖x‖ ^ 2 := by
  calc euclidNormSq x
      = ∑ i : Fin n, |x i| ^ 2 := Finset.sum_congr rfl fun i _ => (sq_abs (x i)).symm
    _ ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) 2
    _ = (n : ℝ) * ‖x‖ ^ 2 := by simp

private theorem euclidNorm_le_sum_abs {n : ℕ} (x : Vec n) :
    euclidNorm x ≤ ∑ i : Fin n, |x i| := by
  have hnn : 0 ≤ ∑ i : Fin n, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [euclidNorm, Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  have hsq : ∀ (s : Finset (Fin n)), (∑ i ∈ s, |x i| ^ 2) ≤ (∑ i ∈ s, |x i|) ^ 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_sq]
      have h1 : 0 ≤ 2 * |x a| * ∑ i ∈ s, |x i| :=
        mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith
  simpa only [euclidNormSq, sq_abs] using hsq Finset.univ

private theorem abs_dot_le {n : ℕ} (x y : Vec n) :
    |dot x y| ≤ euclidNorm x * euclidNorm y := by
  have h := dot_sq_le_mul x y
  rw [← euclidNorm_sq x, ← euclidNorm_sq y, ← mul_pow, ← sq_abs] at h
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y))).mp h

private theorem dot_le_euclidNorm_mul {n : ℕ} (x y : Vec n) :
    dot x y ≤ euclidNorm x * euclidNorm y :=
  (le_abs_self _).trans (abs_dot_le x y)

private theorem euclidNorm_add_le {n : ℕ} (x y : Vec n) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  have hnn : 0 ≤ euclidNorm x + euclidNorm y :=
    add_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y)
  rw [euclidNorm, Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  have hexp : euclidNormSq (x + y) = euclidNormSq x + 2 * dot x y + euclidNormSq y := by
    simp only [euclidNormSq, dot, Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  rw [hexp, add_sq, euclidNorm_sq, euclidNorm_sq]
  linarith [dot_le_euclidNorm_mul x y]

private theorem euclidNorm_smul {n : ℕ} (c : ℝ) (x : Vec n) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  rw [euclidNorm, euclidNorm]
  have h : euclidNormSq (c • x) = c ^ 2 * euclidNormSq x := by
    simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem euclidNorm_neg {n : ℕ} (x : Vec n) : euclidNorm (-x) = euclidNorm x := by
  simpa using euclidNorm_smul (-1 : ℝ) x

private theorem euclidNorm_sub_comm {n : ℕ} (x y : Vec n) :
    euclidNorm (x - y) = euclidNorm (y - x) := by
  rw [← neg_sub, euclidNorm_neg]

private theorem euclidNorm_eq_zero {n : ℕ} {x : Vec n} : euclidNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi := abs_apply_le_euclidNorm x i
    rw [h] at hi
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  · rintro rfl
    simp [euclidNorm, euclidNormSq]

private theorem euclidNorm_pos {n : ℕ} {x : Vec n} : 0 < euclidNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, euclidNorm_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨euclidNorm_nonneg x, h⟩⟩

private theorem continuous_dot_left {n : ℕ} (y : Vec n) : Continuous (fun x : Vec n => dot x y) := by
  unfold dot
  fun_prop

private theorem continuous_dot_right {n : ℕ} (x : Vec n) : Continuous (fun y : Vec n => dot x y) := by
  unfold dot
  fun_prop

private theorem continuous_euclidNormSq {n : ℕ} : Continuous (euclidNormSq (n := n)) := by
  unfold euclidNormSq
  fun_prop

private theorem continuous_euclidNorm {n : ℕ} : Continuous (euclidNorm (n := n)) :=
  continuous_euclidNormSq.sqrt

private theorem continuous_quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadForm A) := by
  unfold quadForm dot Matrix.mulVec dotProduct
  fun_prop

private theorem isCompact_euclidBall {n : ℕ} (R : ℝ) :
    IsCompact {x : Vec n | euclidNorm x ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_euclidNorm continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨max R 0, fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_euclidNorm x).trans (hx.trans (le_max_left R 0))⟩

private theorem isCompact_euclidSphere {n : ℕ} :
    IsCompact {u : Vec n | euclidNorm u = 1} :=
  (isCompact_euclidBall 1).of_isClosed_subset
    (isClosed_eq continuous_euclidNorm continuous_const)
    (fun _ hu => le_of_eq hu)

private theorem quadForm_symm_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (x y : Vec n) :
    quadForm A (x + y) = quadForm A x + 2 * dot (A.mulVec x) y + quadForm A y := by
  simp only [quadForm, Matrix.mulVec_add, dot_add_left]
  have hcomm : dot y (A.mulVec x) = dot x (A.mulVec y) := by
    rw [dot_comm, dot_mulVec_transpose, hA]
  have h1 : dot x (A.mulVec x + A.mulVec y) = dot x (A.mulVec x) + dot x (A.mulVec y) := by
    rw [dot_comm, dot_add_left, dot_comm, dot_comm (A.mulVec y)]
  have h2 : dot y (A.mulVec x + A.mulVec y) = dot y (A.mulVec x) + dot y (A.mulVec y) := by
    rw [dot_comm, dot_add_left, dot_comm, dot_comm (A.mulVec y)]
  rw [h1, h2, ← hcomm, dot_comm (A.mulVec x) y]
  ring

private theorem quadForm_symm_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (x y : Vec n) :
    quadForm A (x - y) = quadForm A x - 2 * dot (A.mulVec x) y + quadForm A y := by
  have h := quadForm_symm_add hA x (-y)
  rw [sub_eq_add_neg, h]
  have hneg1 : dot (A.mulVec x) (-y) = -dot (A.mulVec x) y := by
    simpa using dot_smul_right (-1 : ℝ) (A.mulVec x) y
  have hneg2 : quadForm A (-y) = quadForm A y := by
    simp only [quadForm, Matrix.mulVec_neg]
    simpa [dot_smul_left, dot_smul_right] using
      (by rw [show -y = (-1 : ℝ) • y by simp, show -(A.mulVec y) = (-1 : ℝ) • A.mulVec y by simp,
        dot_smul_left, dot_smul_right]; ring : dot (-y) (-(A.mulVec y)) = dot y (A.mulVec y))
  rw [hneg1, hneg2]
  ring

private theorem quadForm_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Vec n) :
    quadForm A (c • x) = c ^ 2 * quadForm A x := by
  simp only [quadForm, Matrix.mulVec_smul, dot_smul_left, dot_smul_right]
  ring

private theorem quadForm_nonneg_of_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (x : Vec n) : 0 ≤ quadForm P x := by
  simpa only [quadForm, dot, star_trivial, dotProduct] using hP.dotProduct_mulVec_nonneg x

private theorem convexOn_quadForm_of_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) : ConvexOn ℝ Set.univ (quadForm P) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hsym : P.transpose = P := hP.isHermitian
  have hdiff : 0 ≤ a * b * quadForm P (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (quadForm_nonneg_of_posSemidef hP (x - y))
  have hexp : a * quadForm P x + b * quadForm P y - quadForm P (a • x + b • y) =
      a * b * quadForm P (x - y) := by
    rw [quadForm_symm_add hsym, quadForm_smul, quadForm_smul, quadForm_symm_sub hsym,
      Matrix.mulVec_smul, dot_smul_left, dot_smul_right]
    have ha1 : a - a ^ 2 = a * b := by nlinarith
    have hb1 : b - b ^ 2 = a * b := by nlinarith
    linear_combination ha1 * quadForm P x + hb1 * quadForm P y
  simp only [smul_eq_mul]
  linarith

/-- Explicit symmetric positive definite square root via spectral theorem. -/
private theorem exists_symm_sqrt_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ,
      S.transpose = S ∧ S * S = P ∧ S.det ≠ 0 ∧ S⁻¹.transpose = S⁻¹ ∧
      S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hP.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hP.isHermitian.eigenvalues
  have hd_pos : ∀ i, 0 < d i := hP.eigenvalues_pos
  have hU_mem := hP.isHermitian.eigenvectorUnitary.prop
  have hU_mul_t : U * U.transpose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hU_mem)
  have hUt_mul : U.transpose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
  have hspec : P = U * Matrix.diagonal d * U.transpose := by
    have h := hP.isHermitian.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, Matrix.mul_assoc] using h
  let S : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal (fun i => Real.sqrt (d i)) * U.transpose
  let T : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹) * U.transpose
  have hS_symm : S.transpose = S := by
    simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
  have hT_symm : T.transpose = T := by
    simp [T, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSS : S * S = P := by
    calc S * S
        = U * Matrix.diagonal (fun i => Real.sqrt (d i)) * (U.transpose * U) *
            Matrix.diagonal (fun i => Real.sqrt (d i)) * U.transpose := by
          simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (d i)) *
            Matrix.diagonal (fun i => Real.sqrt (d i))) * U.transpose := by
          simp only [hUt_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * U.transpose := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; funext i; exact Real.mul_self_sqrt (hd_pos i).le
      _ = P := hspec.symm
  have hST : S * T = 1 := by
    calc S * T
        = U * Matrix.diagonal (fun i => Real.sqrt (d i)) * (U.transpose * U) *
            Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹) * U.transpose := by
          simp only [S, T, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (d i)) *
            Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹)) * U.transpose := by
          simp only [hUt_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * 1 * U.transpose := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun i => Real.sqrt (d i) * (Real.sqrt (d i))⁻¹) = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne']
            · simp [hij]
          rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hU_mul_t]
  have hTS : T * S = 1 := mul_eq_one_comm.mp hST
  have hS_det : S.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hST
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hS_inv : S⁻¹ = T := by
    have h1 : S⁻¹ * (S * T) = S⁻¹ * 1 := by rw [hST]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det),
      Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  exact ⟨S, hS_symm, hSS, hS_det, hS_inv ▸ hT_symm, hS_inv ▸ hST, hS_inv ▸ hTS⟩

private theorem posDef_add_smul_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (P + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · have hPsym : P.transpose = P := hP.isHermitian
    change (P + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).transpose = P + ε • 1
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hPsym]
  · have h1 : star x ⬝ᵥ (P + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x =
        quadForm P x + ε * euclidNormSq x := by
      simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        quadForm, dot, euclidNormSq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum, sq]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    have hnn := quadForm_nonneg_of_posSemidef hP x
    have hpos : 0 < euclidNormSq x := by
      rw [← euclidNorm_sq]; exact pow_pos (euclidNorm_pos.mpr hx) 2
    nlinarith

/-- Gaussian integrability with linear-in-norm exponential tilt. -/
private theorem integrable_exp_neg_euclidNormSq_add {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun x : Vec n => Real.exp (-(euclidNormSq x) / 2 + R * euclidNorm x)) volume := by
  have h1d : ∀ c : ℝ, Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2 + c * t)) volume := by
    intro c
    have hbase : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - c) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right c
    refine (hbase.const_mul (Real.exp (c ^ 2 / 2))).congr (.of_forall fun t => ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1; ring
  have h1d_abs : Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2 + R * |t|)) volume := by
    refine ((h1d R).add (h1d (-R))).mono'
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-t ^ 2 / 2 + R * |t|))).aestronglyMeasurable
      (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only [Pi.add_apply]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-t ^ 2 / 2 + -R * t)]
    · rw [abs_of_nonpos ht]
      have : -t ^ 2 / 2 + R * -t = -t ^ 2 / 2 + -R * t := by ring
      rw [this]; linarith [Real.exp_pos (-t ^ 2 / 2 + R * t)]
  have hprod : Integrable (fun x : Vec n => ∏ j : Fin n, Real.exp (-(x j) ^ 2 / 2 + R * |x j|))
      volume :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) => Real.exp (-t ^ 2 / 2 + R * |t|))
      (fun _ => h1d_abs)
  have hcont : Continuous (fun x : Vec n => Real.exp (-(euclidNormSq x) / 2 + R * euclidNorm x)) :=
    Real.continuous_exp.comp
      ((continuous_euclidNormSq.neg.div_const 2).add (continuous_const.mul continuous_euclidNorm))
  refine hprod.mono' hcont.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsum : (∑ j : Fin n, (-(x j) ^ 2 / 2 + R * |x j|)) =
      -(euclidNormSq x) / 2 + R * ∑ j : Fin n, |x j| := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_neg_distrib,
      ← Finset.mul_sum, euclidNormSq]
  rw [hsum]
  linarith [mul_le_mul_of_nonneg_left (euclidNorm_le_sum_abs x) hR]

private theorem integrable_exp_neg_euclidNormSq_sub_dot {n : ℕ} (ξ : Vec n) :
    Integrable (fun x : Vec n => Real.exp (-(euclidNormSq x) / 2 - dot ξ x)) volume := by
  have hcont : Continuous (fun x : Vec n => Real.exp (-(euclidNormSq x) / 2 - dot ξ x)) :=
    Real.continuous_exp.comp ((continuous_euclidNormSq.neg.div_const 2).sub (continuous_dot_right ξ))
  refine (integrable_exp_neg_euclidNormSq_add (euclidNorm_nonneg ξ)).mono'
    hcont.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have h := abs_dot_le ξ x
  linarith [(neg_le_abs (dot ξ x))]

/-! ## Section 2: `IsTiltedBodyDensity` Properties and Translation Reduction -/

private theorem tiltedExt_pos {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Vec n) {Z : ℝ}
    (hZ : 0 < Z) (x : Vec n) : 0 < tiltedExt P b Z x := by
  unfold tiltedExt
  positivity

private theorem tiltedExt_continuous {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Vec n) (Z : ℝ) :
    Continuous (tiltedExt P b Z) := by
  unfold tiltedExt
  exact continuous_const.mul
    (Real.continuous_exp.comp (((continuous_quadForm P).neg.div_const 2).sub (continuous_dot_right b)))

private theorem isTiltedBodyDensity_logConcave {n : ℕ} {K : Set (Vec n)}
    {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ) : LogConcaveDensity ρ := by
  have hK_closed : IsClosed K := hρ.body.1.isClosed
  refine ⟨fun x => ?_, hρ.mass, ?_, ?_⟩
  · by_cases hx : x ∈ K
    · rw [hρ.onBody x hx]; exact (tiltedExt_pos P b hρ.posZ x).le
    · rw [hρ.offBody x hx]
  · intro x y hy
    by_cases hx : x ∈ K
    · have hval : tiltedExt P b Z x < y := by rwa [hρ.onBody x hx] at hy
      have hpos : 0 < y := (tiltedExt_pos P b hρ.posZ x).trans hval
      filter_upwards [(tiltedExt_continuous P b Z).continuousAt.eventually
        (isOpen_Iio.mem_nhds hval)] with z hz
      by_cases hzk : z ∈ K
      · rw [hρ.onBody z hzk]; exact hz
      · rw [hρ.offBody z hzk]; exact hpos
    · have hpos : 0 < y := by rwa [hρ.offBody x hx] at hy
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hx] with z hz
      rw [hρ.offBody z hz]; exact hpos
  · have hpos_set : {x : Vec n | 0 < ρ x} = K := by
      ext x
      simp only [Set.mem_ofPred_eq]
      by_cases hx : x ∈ K
      · simp [hx, hρ.onBody x hx, tiltedExt_pos P b hρ.posZ x]
      · simp [hx, hρ.offBody x hx]
    rw [hpos_set]
    refine ⟨hρ.body.2.1, fun x hx y hy a b_c ha hb hab => ?_⟩
    have hmem : a • x + b_c • y ∈ K := hρ.body.2.1 hx hy ha hb hab
    dsimp only
    rw [hρ.onBody x hx, hρ.onBody y hy, hρ.onBody _ hmem]
    have hlog : ∀ z : Vec n, Real.log (tiltedExt P b Z z) =
        -Real.log Z - quadForm P z / 2 - dot b z := fun z => by
      unfold tiltedExt
      rw [Real.log_mul (inv_ne_zero hρ.posZ.ne') (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp]
      ring
    rw [hlog, hlog, hlog]
    have hq := (convexOn_quadForm_of_posSemidef hρ.psd).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hdot : dot b (a • x + b_c • y) = a * dot b x + b_c * dot b y := by
      rw [dot_comm, dot_add_left, dot_smul_left, dot_smul_left, dot_comm x, dot_comm y]
    simp only [smul_eq_mul] at hq ⊢
    rw [hdot]
    have hZ : a * (-Real.log Z) + b_c * (-Real.log Z) = -Real.log Z := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- If a tilted body density has mean `0`, then `0 ∈ interior K`. -/
private theorem zero_mem_interior_of_mean_zero {n : ℕ} {K : Set (Vec n)}
    {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (hmean : LogConcaveEntropy278.Affine.mean ρ = 0) :
    (0 : Vec n) ∈ interior K := by
  by_contra h0
  have hconv_int : Convex ℝ (interior K) := hρ.body.2.1.interior
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hconv_int isOpen_interior h0
  rw [map_zero] at hf
  -- `f y ≥ 0` for all `y ∈ K` (since `K ⊆ closure (interior K)` by convexity + nonempty interior).
  obtain ⟨x₀, hx₀⟩ := hρ.body.2.2
  have hf_nonneg_K : ∀ y ∈ K, 0 ≤ f y := by
    intro y hy
    have ht : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < f ((1 - t) • y + t • x₀) := by
      intro t ht
      have hmem : (1 - t) • y + t • x₀ ∈ interior K := by
        have := hρ.body.2.1.add_smul_sub_mem_interior hy hx₀ ht
        have heq : y + t • (x₀ - y) = (1 - t) • y + t • x₀ := by
          ext i; simp; ring
        rwa [heq] at this
      exact hf _ hmem
    have hlim : Tendsto (fun t : ℝ => f ((1 - t) • y + t • x₀)) (𝓝[>] 0) (𝓝 (f y)) := by
      have hc : Continuous (fun t : ℝ => f ((1 - t) • y + t • x₀)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with t hto
    exact (ht t ⟨hto.1, hto.2.le⟩).le
  -- `∫ x, f x * ρ x = 0` because `mean ρ = 0`.
  have hlaw := (isTiltedBodyDensity_logConcave hρ).law
  have hmom := (isTiltedBodyDensity_logConcave hρ).moments
  have hfx_eq : ∀ x : Vec n, f x = ∑ i : Fin n, f (Pi.single i 1) * x i := by
    intro x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hf_int : Integrable (fun x => f x * ρ x) volume := by
    have heq : (fun x => f x * ρ x) = fun x => ∑ i : Fin n, f (Pi.single i 1) * (x i * ρ x) := by
      funext x; rw [hfx_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ =>
      (LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i).const_mul _
  have hf_zero : (∫ x, f x * ρ x) = 0 := by
    have heq : (fun x => f x * ρ x) = fun x => ∑ i : Fin n, f (Pi.single i 1) * (x i * ρ x) := by
      funext x; rw [hfx_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, integral_finsetSum _ fun i _ =>
      (LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul]
    have hi : (∫ x, x i * ρ x) = 0 := congrFun hmean i
    rw [hi, mul_zero]
  -- On a small ball around `x₀ ∈ interior K`, `f x * ρ x` is bounded below by a positive constant.
  have hpos0 : 0 < f x₀ * tiltedExt P b Z x₀ :=
    mul_pos (hf x₀ hx₀) (tiltedExt_pos P b hρ.posZ x₀)
  have hcont_prod : Continuous (fun x => f x * tiltedExt P b Z x) :=
    f.continuous.mul (tiltedExt_continuous P b Z)
  have hnhds : {x | f x₀ * tiltedExt P b Z x₀ / 2 < f x * tiltedExt P b Z x} ∩ interior K ∈ 𝓝 x₀ :=
    Filter.inter_mem
      (hcont_prod.continuousAt.eventually (isOpen_Ioi.mem_nhds (half_lt_self hpos0)))
      (isOpen_interior.mem_nhds hx₀)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hnonneg_all : ∀ x, 0 ≤ f x * ρ x := fun x => by
    by_cases hx : x ∈ K
    · exact mul_nonneg (hf_nonneg_K x hx) (hρ.onBody x hx ▸ (tiltedExt_pos P b hρ.posZ x).le)
    · rw [hρ.offBody x hx, mul_zero]
  set c := f x₀ * tiltedExt P b Z x₀ / 2
  have hc_pos : 0 < c := half_pos hpos0
  have hlow : c * volume.real (Metric.ball x₀ r) ≤ ∫ x, f x * ρ x := by
    have h1 : c * volume.real (Metric.ball x₀ r) =
        ∫ _x in Metric.ball x₀ r, c := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    have h2 : (∫ _x in Metric.ball x₀ r, c) ≤ ∫ x in Metric.ball x₀ r, f x * ρ x := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        hf_int.integrableOn measurableSet_ball fun x hx => ?_
      obtain ⟨hfx, hxint⟩ := hball hx
      rw [hρ.onBody x (interior_subset hxint)]
      exact hfx.le
    exact h2.trans (setIntegral_le_integral hf_int (.of_forall hnonneg_all))
  have hvol_pos : 0 < volume.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  linarith [mul_pos hc_pos hvol_pos]

/-- Translation invariance of Lemma 2.1: reduces arbitrary `K, P, b, Z, ρ` to `mean ρ = 0`. -/
private theorem lem_2_1_translate_reduction
    (hbdy : ConvexBoundaryGeometry)
    {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (v : Vec n)
    (hcentered : ∀ {K' : Set (Vec n)} {b' : Vec n} {Z' : ℝ} {ρ' : Vec n → ℝ}
      (hρ' : IsTiltedBodyDensity K' P b' Z' ρ'),
      LogConcaveEntropy278.Affine.mean ρ' = 0 →
      let B' := hbdy.data hn hρ'.body
      let C' := LogConcaveEntropy278.Affine.cov ρ'
      (∫ y, (dot (B'.ν y) v) ^ 2 / dot (B'.ν y) y * tiltedExt P b' Z' y ∂B'.dS) ≤
        quadForm (C'⁻¹ - P) v) :
    let B := hbdy.data hn hρ.body
    let a := LogConcaveEntropy278.Affine.mean ρ
    let C := LogConcaveEntropy278.Affine.cov ρ
    (∫ x, (dot (B.ν x) v) ^ 2 / dot (B.ν x) (x - a) * tiltedExt P b Z x ∂B.dS) ≤
      quadForm (C⁻¹ - P) v := by
  set a := LogConcaveEntropy278.Affine.mean ρ
  set K' : Set (Vec n) := {y : Vec n | a + y ∈ K}
  set b' : Vec n := b + P.mulVec a
  set Z' : ℝ := Z * Real.exp (quadForm P a / 2 + dot b a)
  set ρ' : Vec n → ℝ := fun y => ρ (a + y)
  have hsym : P.transpose = P := hρ.psd.isHermitian
  have htilted_eq : ∀ y : Vec n, tiltedExt P b' Z' y = tiltedExt P b Z (a + y) := by
    intro y
    simp only [tiltedExt, b', Z']
    rw [mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    rw [quadForm_symm_add hsym a y]
    have hdot1 : dot b (a + y) = dot b a + dot b y := by
      rw [dot_comm, dot_add_left, dot_comm a, dot_comm y]
    have hdot2 : dot (b + P.mulVec a) y = dot b y + dot (P.mulVec a) y := dot_add_left _ _ _
    rw [hdot1, hdot2]
    ring
  have htr : ρ' = LogConcaveEntropy278.Affine.transform (LinearEquiv.refl ℝ (Vec n)) (-a) ρ := by
    funext y
    simp only [ρ', LogConcaveEntropy278.Affine.transform_refl, sub_neg_eq_add, add_comm]
  have hK'_body : IsConvexBody K' := by
    let hhomeo := Homeomorph.addLeft a
    have hK'_eq : K' = hhomeo ⁻¹' K := by ext y; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hK'_eq]; exact hhomeo.isClosedEmbedding.isCompact_preimage hρ.body.1
    · intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
      change a + (c₁ • x + c₂ • y) ∈ K
      have hlin : a + (c₁ • x + c₂ • y) = c₁ • (a + x) + c₂ • (a + y) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a i + (c₁ * x i + c₂ * y i) = (c₁ + c₂) * a i + (c₁ * x i + c₂ * y i) := by
              rw [hsum, one_mul]
          _ = c₁ * (a i + x i) + c₂ * (a i + y i) := by ring
      rw [hlin]
      exact hρ.body.2.1 hx hy hc₁ hc₂ hsum
    · obtain ⟨x₀, hx₀⟩ := hρ.body.2.2
      refine ⟨x₀ - a, ?_⟩
      rw [hK'_eq, ← hhomeo.preimage_interior]
      change a + (x₀ - a) ∈ interior K
      simpa using hx₀
  have hρ' : IsTiltedBodyDensity K' P b' Z' ρ' := by
    refine ⟨hK'_body, hρ.psd, mul_pos hρ.posZ (Real.exp_pos _), ?_, ?_, ?_⟩
    · intro y hy; rw [htilted_eq y]; exact hρ.onBody (a + y) hy
    · intro y hy; exact hρ.offBody (a + y) hy
    · rw [htr, LogConcaveEntropy278.Affine.integral_transform, hρ.mass]
  have hlaw := (isTiltedBodyDensity_logConcave hρ).law
  have hmom := (isTiltedBodyDensity_logConcave hρ).moments
  have hmean' : LogConcaveEntropy278.Affine.mean ρ' = 0 := by
    rw [htr, LogConcaveEntropy278.Affine.mean_transform _ _ hlaw hmom]
    change a + -a = 0
    simp
  have hcov' : LogConcaveEntropy278.Affine.cov ρ' = LogConcaveEntropy278.Affine.cov ρ := by
    rw [htr, LogConcaveEntropy278.Affine.cov_transform _ _ hlaw hmom,
      LogConcaveEntropy278.Affine.mat_refl, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  -- Relate `B.dS` and `B'.dS` via `hbdy.affineSurfaceIntegral` with `A = 1`.
  set B := hbdy.data hn hρ.body
  set B' := hbdy.data hn hρ'.body
  have hK'_aff : K' = {y | a + (1 : Matrix (Fin n) (Fin n) ℝ).mulVec y ∈ K} := by
    ext y; simp [K']
  have hdS_map : B.dS = B'.dS.map (fun y => a + y) := by
    have hmeas_add : Measurable (fun y : Vec n => a + y) := continuous_const.add continuous_id |>.measurable
    ext S hS
    rw [Measure.map_apply hmeas_add hS]
    have haff := hbdy.affineSurfaceIntegral hn hρ.body hρ'.body a 1
      (by simp) hK'_aff (S.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hS)
    rw [lintegral_indicator hS, lintegral_const, one_mul, Measure.restrict_apply_univ] at haff
    rw [haff]
    have hae : (fun y => S.indicator (fun _ => (1 : ℝ≥0∞)) (a + (1 : Matrix (Fin n) (Fin n) ℝ).mulVec y) *
          ENNReal.ofReal (|(1 : Matrix (Fin n) (Fin n) ℝ).det| *
            euclidNorm (((1 : Matrix (Fin n) (Fin n) ℝ).transpose)⁻¹.mulVec (B'.ν y))))
        =ᵐ[B'.dS] ((fun y => a + y) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
      have hinv1 : ((1 : Matrix (Fin n) (Fin n) ℝ).transpose)⁻¹ = 1 := by simp
      filter_upwards [B'.aeUnit] with y hy
      simp only [hinv1, Matrix.one_mulVec, Matrix.det_one, abs_one, hy,
        ENNReal.ofReal_one, mul_one, Set.indicator, Set.mem_preimage]
      rw [Matrix.one_mulVec]
      rfl
    rw [lintegral_congr_ae hae, lintegral_indicator (hmeas_add hS), lintegral_const, one_mul,
      Measure.restrict_apply_univ]
  have hnu_ae : ∀ᵐ y ∂B'.dS, B.ν (a + y) = B'.ν y := by
    have hmeas_add : Measurable (fun y : Vec n => a + y) := (continuous_const.add continuous_id).measurable
    have h1 : ∀ᵐ y ∂B'.dS, euclidNorm (B.ν (a + y)) = 1 := by
      have := B.aeUnit
      rw [hdS_map] at this
      exact ae_of_ae_map hmeas_add.aemeasurable this
    have h2 : ∀ᵐ y ∂B'.dS, ∀ z ∈ K, dot (B.ν (a + y)) z ≤ dot (B.ν (a + y)) (a + y) := by
      have := B.aeSupporting
      rw [hdS_map] at this
      exact ae_of_ae_map hmeas_add.aemeasurable this
    filter_upwards [h1, h2, B'.aeRegular] with y hy1 hy2 hreg
    refine hreg (B.ν (a + y)) hy1 fun w hw => ?_
    have hle := hy2 (a + w) hw
    have hL : dot (B.ν (a + y)) (a + w) = dot (B.ν (a + y)) a + dot (B.ν (a + y)) w := by
      rw [dot_comm, dot_add_left, dot_comm a, dot_comm w]
    have hR : dot (B.ν (a + y)) (a + y) = dot (B.ν (a + y)) a + dot (B.ν (a + y)) y := by
      rw [dot_comm, dot_add_left, dot_comm a, dot_comm y]
    linarith
  have hint_eq :
      (∫ x, (dot (B.ν x) v) ^ 2 / dot (B.ν x) (x - a) * tiltedExt P b Z x ∂B.dS) =
      ∫ y, (dot (B'.ν y) v) ^ 2 / dot (B'.ν y) y * tiltedExt P b' Z' y ∂B'.dS := by
    have hmeas_f : AEStronglyMeasurable
        (fun x => (dot (B.ν x) v) ^ 2 / dot (B.ν x) (x - a) * tiltedExt P b Z x) B.dS := by
      have h1 : Measurable (fun x => dot (B.ν x) v) := (continuous_dot_left v).measurable.comp B.measNu
      have h2 : Measurable (fun x => dot (B.ν x) (x - a)) := by
        unfold dot
        refine Finset.measurable_sum _ fun i _ => ?_
        exact ((continuous_apply i).measurable.comp B.measNu).mul
          ((continuous_apply i).measurable.comp (continuous_id.sub continuous_const).measurable)
      have h3 : Measurable (tiltedExt P b Z) := (tiltedExt_continuous P b Z).measurable
      exact (((h1.pow_const 2).div h2).mul h3).aestronglyMeasurable
    have hmeas_add : Measurable (fun y : Vec n => a + y) := (continuous_const.add continuous_id).measurable
    rw [hdS_map, integral_map hmeas_add.aemeasurable (hdS_map ▸ hmeas_f)]
    refine integral_congr_ae ?_
    filter_upwards [hnu_ae] with y hy
    rw [hy, add_sub_cancel_left, htilted_eq y]
  dsimp only
  rw [hint_eq, ← hcov']
  exact hcentered hρ' hmean'

/-! ## Section 3: Optimized Log-Integral and Concavity via Liu–Sun–Xiong -/

def optLogInt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (D : Set (Vec n)) : ℝ :=
  ⨅ ξ : Vec n, Real.log (∫ x in D, Real.exp (-(quadForm P x) / 2 - dot ξ x))

def lsxObj {n m : ℕ} (q : ℕ) (u : Fin m → Vec n) (g : Vec m) (ξ : Vec n) : ℝ :=
  Real.log (∫ x : Vec n,
    Real.exp (-(euclidNormSq x) / 2 - dot ξ x -
      ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q))

def lsxOpt {n m : ℕ} (q : ℕ) (u : Fin m → Vec n) (g : Vec m) : ℝ :=
  ⨅ ξ : Vec n, lsxObj q u g ξ

def polyBody {n m : ℕ} (u : Fin m → Vec n) (g : Vec m) : Set (Vec n) :=
  {x : Vec n | ∀ i : Fin m, dot (u i) x ≤ Real.exp (g i)}

def supportBody {n : ℕ} (g : Vec n → ℝ) : Set (Vec n) :=
  {x : Vec n | ∀ u : Vec n, euclidNorm u = 1 → dot u x ≤ Real.exp (g u)}

private theorem polyBody_isClosed {n m : ℕ} (u : Fin m → Vec n) (g : Vec m) :
    IsClosed (polyBody u g) := by
  have heq : polyBody u g = ⋂ i : Fin m, {x : Vec n | dot (u i) x ≤ Real.exp (g i)} := by
    ext x; simp [polyBody]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_le (continuous_dot_right (u i)) continuous_const

private theorem supportBody_isClosed {n : ℕ} (g : Vec n → ℝ) :
    IsClosed (supportBody g) := by
  have heq : supportBody g =
      ⋂ u : {u : Vec n // euclidNorm u = 1}, {x : Vec n | dot u.1 x ≤ Real.exp (g u.1)} := by
    ext x; simp [supportBody]
  rw [heq]
  exact isClosed_iInter fun u => isClosed_le (continuous_dot_right u.1) continuous_const

private theorem polyBody_isCompact {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    {u : Fin m → Vec n} (hu_span : ∀ x : Vec n, x ≠ 0 → ∃ i, 0 < dot (u i) x) (g : Vec m) :
    IsCompact (polyBody u g) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine Metric.isCompact_of_isClosed_isBounded (polyBody_isClosed u g) ?_
  -- `φ(y) = max_i dot (u i) y` is continuous and strictly positive on the compact unit sphere.
  let φ : Vec n → ℝ := fun y => Finset.univ.sup' Finset.univ_nonempty (fun i => dot (u i) y)
  have hφ_cont : Continuous φ := by
    have hsup : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        Continuous (fun y : Vec n => s.sup' hs (fun i => dot (u i) y)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using continuous_dot_right (u a)
      | cons a s ha hs' ih =>
        have heq : (fun y : Vec n => (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i => dot (u i) y)) =
            fun y => max (dot (u a) y) (s.sup' hs' (fun i => dot (u i) y)) := by
          funext y; exact Finset.sup'_cons hs' _
        rw [heq]
        exact (continuous_dot_right (u a)).max ih
    exact hsup Finset.univ Finset.univ_nonempty
  have hS_ne : {y : Vec n | euclidNorm y = 1}.Nonempty := by
    refine ⟨Pi.single ⟨0, hn⟩ 1, ?_⟩
    simp [euclidNorm, euclidNormSq, Pi.single_apply]
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := isCompact_euclidSphere.exists_isMinOn hS_ne hφ_cont.continuousOn
  have hy₀_ne : y₀ ≠ 0 := euclidNorm_pos.mp (by rw [hy₀_mem]; norm_num)
  obtain ⟨i₀, hi₀⟩ := hu_span y₀ hy₀_ne
  have hc_pos : 0 < φ y₀ := lt_of_lt_of_le hi₀ (Finset.le_sup' (f := fun i => dot (u i) y₀) (Finset.mem_univ i₀))
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => Real.exp (g i))
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos (g ⟨0, hm⟩))
    (Finset.le_sup' (f := fun i => Real.exp (g i)) (Finset.mem_univ ⟨0, hm⟩))
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M / φ y₀, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · subst hx0; simp; exact (div_pos hM_pos hc_pos).le
  · have hxn : 0 < euclidNorm x := euclidNorm_pos.mpr hx0
    set y : Vec n := (euclidNorm x)⁻¹ • x
    have hy_unit : euclidNorm y = 1 := by
      rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
    have hφy : φ y₀ ≤ φ y := hy₀_min hy_unit
    have hφ_le : φ y ≤ M / euclidNorm x := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      rw [dot_smul_right, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        ((hx i).trans (Finset.le_sup' (f := fun j => Real.exp (g j)) (Finset.mem_univ i))) hxn.le
    have hbound : euclidNorm x ≤ M / φ y₀ := by
      have h1 : φ y₀ * euclidNorm x ≤ M := (le_div_iff₀ hxn).mp (hφy.trans hφ_le)
      exact (le_div_iff₀ hc_pos).mpr (by linarith)
    exact (norm_le_euclidNorm x).trans hbound

private theorem zero_mem_interior_polyBody {n m : ℕ} (hm : 0 < m)
    {u : Fin m → Vec n} (hu_unit : ∀ i, euclidNorm (u i) = 1) (g : Vec m) :
    ∃ r > 0, {x : Vec n | euclidNorm x ≤ r} ⊆ polyBody u g ∧
      ∀ x, euclidNorm x ≤ r → ∀ i, Real.exp (-g i) * dot (u i) x ≤ 1 / 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set m_g : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => Real.exp (g i))
  have hm_pos : 0 < m_g := by
    rw [Finset.lt_inf'_iff]; intro i _; exact Real.exp_pos (g i)
  refine ⟨m_g / 2, half_pos hm_pos, fun x hx i => ?_, fun x hx i => ?_⟩
  · have hmi : m_g ≤ Real.exp (g i) := Finset.inf'_le _ (Finset.mem_univ i)
    calc dot (u i) x ≤ euclidNorm (u i) * euclidNorm x := dot_le_euclidNorm_mul _ _
      _ = euclidNorm x := by rw [hu_unit i, one_mul]
      _ ≤ m_g / 2 := hx
      _ ≤ Real.exp (g i) := by linarith
  · have hmi : m_g ≤ Real.exp (g i) := Finset.inf'_le _ (Finset.mem_univ i)
    have hdot : dot (u i) x ≤ m_g / 2 := by
      calc dot (u i) x ≤ euclidNorm (u i) * euclidNorm x := dot_le_euclidNorm_mul _ _
        _ = euclidNorm x := by rw [hu_unit i, one_mul]
        _ ≤ m_g / 2 := hx
    calc Real.exp (-g i) * dot (u i) x
        ≤ Real.exp (-g i) * (m_g / 2) := mul_le_mul_of_nonneg_left hdot (Real.exp_pos _).le
      _ ≤ Real.exp (-g i) * (Real.exp (g i) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = (Real.exp (-g i) * Real.exp (g i)) / 2 := by ring
      _ = 1 / 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Any hyperplane `{x | dot u x = c}` with `u ≠ 0` has Lebesgue measure zero. -/
private theorem volume_hyperplane_eq_zero {n : ℕ} {u : Vec n} (hu : u ≠ 0) (c : ℝ) :
    volume {x : Vec n | dot u x = c} = 0 := by
  let L : Vec n →ₗ[ℝ] ℝ :=
    { toFun := fun x => dot u x
      map_add' := fun x y => by rw [dot_comm, dot_add_left, dot_comm x, dot_comm y]
      map_smul' := fun r x => by simp [dot_smul_right] }
  let S : AffineSubspace ℝ (Vec n) :=
    { carrier := {x : Vec n | dot u x = c}
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        change dot u (r • (p₁ - p₂) + p₃) = c
        change L (r • (p₁ - p₂) + p₃) = c
        rw [map_add, map_smul, map_sub]
        have h1 : L p₁ = c := hp₁
        have h2 : L p₂ = c := hp₂
        have h3 : L p₃ = c := hp₃
        rw [h1, h2, h3]; simp }
  have hne_top : S ≠ ⊤ := by
    intro htop
    have h0 : (0 : Vec n) ∈ S := by rw [htop]; trivial
    have hu_mem : u ∈ S := by rw [htop]; trivial
    have h0' : dot u 0 = c := h0
    have hu' : dot u u = c := hu_mem
    have hzero : dot u 0 = 0 := by simp [dot]
    rw [hzero] at h0'
    rw [dot_self, ← euclidNorm_sq, ← h0'] at hu'
    exact hu (euclidNorm_eq_zero.mp (sq_eq_zero_iff.mp hu'))
  exact MeasureTheory.Measure.addHaar_affineSubspace volume S hne_top

/-- Uniform trivial lower bound on `∫ x in D, exp(-q(x)/2 - ξ·x)` when `D` is compact
and contains a closed Euclidean ball around `0` (using symmetry `e^{-t} + e^t ≥ 2`). -/
private theorem setIntegral_exp_pos_lower_bound {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {D : Set (Vec n)} (hD_comp : IsCompact D) {r : ℝ} (hr : 0 < r)
    (hball : {x : Vec n | euclidNorm x ≤ r} ⊆ D) :
    ∃ c > 0, ∀ ξ : Vec n,
      c ≤ ∫ x in D, Real.exp (-(quadForm P x) / 2 - dot ξ x) := by
  let B : Set (Vec n) := {x : Vec n | euclidNorm x ≤ r}
  have hB_comp : IsCompact B := isCompact_euclidBall r
  have hB_meas : MeasurableSet B := hB_comp.isClosed.measurableSet
  have hB_ne : B.Nonempty := ⟨0, by simp [B, euclidNorm, euclidNormSq]; exact hr.le⟩
  obtain ⟨x₀, _, hx₀_max⟩ := hB_comp.exists_isMaxOn hB_ne (continuous_quadForm P).continuousOn
  set M : ℝ := max (quadForm P x₀) 0
  have hvol_pos : 0 < volume.real B := by
    have hopen : Metric.ball (0 : Vec n) (r / (Real.sqrt n + 1)) ⊆ B := fun x hx => by
      rw [Metric.mem_ball, dist_zero_right] at hx
      change euclidNorm x ≤ r
      have h1 : euclidNorm x ≤ Real.sqrt n * ‖x‖ := by
        rw [euclidNorm, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg n)]
        exact Real.sqrt_le_sqrt (euclidNormSq_le_mul_norm_sq x)
      have h2 : Real.sqrt n * ‖x‖ ≤ (Real.sqrt n + 1) * (r / (Real.sqrt n + 1)) := by
        have hpos : 0 < Real.sqrt n + 1 := by positivity
        nlinarith [Real.sqrt_nonneg n, norm_nonneg x]
      have h3 : (Real.sqrt n + 1) * (r / (Real.sqrt n + 1)) = r :=
        mul_div_cancel₀ r (by positivity)
      linarith
    have hball_pos : 0 < volume (Metric.ball (0 : Vec n) (r / (Real.sqrt n + 1))) :=
      Metric.measure_ball_pos volume 0 (div_pos hr (by positivity))
    exact ENNReal.toReal_pos (lt_of_lt_of_le hball_pos (measure_mono hopen)).ne'
      hB_comp.measure_lt_top.ne
  refine ⟨Real.exp (-M / 2) * volume.real B, mul_pos (Real.exp_pos _) hvol_pos, fun ξ => ?_⟩
  have hcontD : Continuous (fun x : Vec n => Real.exp (-(quadForm P x) / 2 - dot ξ x)) :=
    Real.continuous_exp.comp (((continuous_quadForm P).neg.div_const 2).sub (continuous_dot_right ξ))
  have hIntD : IntegrableOn (fun x => Real.exp (-(quadForm P x) / 2 - dot ξ x)) D volume :=
    hcontD.continuousOn.integrableOn_compact hD_comp
  have hIntB : IntegrableOn (fun x => Real.exp (-(quadForm P x) / 2 - dot ξ x)) B volume :=
    hIntD.mono_set hball
  have h1 : (∫ x in B, Real.exp (-(quadForm P x) / 2 - dot ξ x)) ≤
      ∫ x in D, Real.exp (-(quadForm P x) / 2 - dot ξ x) :=
    setIntegral_mono_set hIntD (.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hball)
  have hInt_neg : IntegrableOn (fun x => Real.exp (-dot ξ x)) B volume :=
    (Real.continuous_exp.comp (continuous_dot_right ξ).neg).continuousOn.integrableOn_compact hB_comp
  have hInt_pos : IntegrableOn (fun x => Real.exp (dot ξ x)) B volume :=
    (Real.continuous_exp.comp (continuous_dot_right ξ)).continuousOn.integrableOn_compact hB_comp
  have hsym_eq : (∫ x in B, Real.exp (-dot ξ x)) = ∫ x in B, Real.exp (dot ξ x) := by
    rw [← integral_indicator hB_meas, ← integral_indicator hB_meas, ← integral_neg_eq_self]
    congr 1; funext x
    have hx : (-x) ∈ B ↔ x ∈ B := by simp [B, euclidNorm_neg]
    by_cases h : x ∈ B
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hx.mpr h)]
      congr 1; simp [dot]
    · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hx.mp h)]
  have havg : volume.real B ≤ ∫ x in B, Real.exp (-dot ξ x) := by
    have h2 : 2 * volume.real B ≤ (∫ x in B, Real.exp (-dot ξ x)) + (∫ x in B, Real.exp (dot ξ x)) := by
      rw [← integral_add hInt_neg hInt_pos]
      have hconst : 2 * volume.real B = ∫ _x in B, (2 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := hB_comp.measure_lt_top.ne))
        (hInt_neg.add hInt_pos) hB_meas fun x _ => ?_
      have ha := Real.add_one_le_exp (-dot ξ x)
      have hb := Real.add_one_le_exp (dot ξ x)
      linarith
    linarith
  have h2 : Real.exp (-M / 2) * ∫ x in B, Real.exp (-dot ξ x) ≤
      ∫ x in B, Real.exp (-(quadForm P x) / 2 - dot ξ x) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hInt_neg.const_mul _) hIntB hB_meas fun x hx => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hle : quadForm P x ≤ M := (hx₀_max hx).trans (le_max_left _ _)
    linarith
  exact (mul_le_mul_of_nonneg_left havg (Real.exp_pos _).le).trans (h2.trans h1)

private theorem bddBelow_optLogInt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {D : Set (Vec n)} (hD_comp : IsCompact D) {r : ℝ} (hr : 0 < r)
    (hball : {x : Vec n | euclidNorm x ≤ r} ⊆ D) :
    BddBelow (Set.range fun ξ : Vec n =>
      Real.log (∫ x in D, Real.exp (-(quadForm P x) / 2 - dot ξ x))) := by
  obtain ⟨c, hc, hlow⟩ := setIntegral_exp_pos_lower_bound (P := P) hD_comp hr hball
  refine ⟨Real.log c, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact Real.log_le_log hc (hlow ξ)

private theorem volume_real_euclidBall_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < volume.real {x : Vec n | euclidNorm x ≤ r} := by
  have hB_comp : IsCompact {x : Vec n | euclidNorm x ≤ r} := isCompact_euclidBall r
  have hopen : Metric.ball (0 : Vec n) (r / (Real.sqrt n + 1)) ⊆
      {x : Vec n | euclidNorm x ≤ r} := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right] at hx
    change euclidNorm x ≤ r
    have h1 : euclidNorm x ≤ Real.sqrt n * ‖x‖ := by
      rw [euclidNorm, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact Real.sqrt_le_sqrt (euclidNormSq_le_mul_norm_sq x)
    have h2 : Real.sqrt n * ‖x‖ ≤ (Real.sqrt n + 1) * (r / (Real.sqrt n + 1)) := by
      have hpos : 0 < Real.sqrt n + 1 := by positivity
      nlinarith [Real.sqrt_nonneg n, norm_nonneg x]
    have h3 : (Real.sqrt n + 1) * (r / (Real.sqrt n + 1)) = r :=
      mul_div_cancel₀ r (by positivity)
    linarith
  have hball_pos : 0 < volume (Metric.ball (0 : Vec n) (r / (Real.sqrt n + 1))) :=
    Metric.measure_ball_pos volume 0 (div_pos hr (by positivity))
  exact ENNReal.toReal_pos (lt_of_lt_of_le hball_pos (measure_mono hopen)).ne'
    hB_comp.measure_lt_top.ne

/-- Step 2b: Passing `q → ∞` for fixed positively spanning unit normals `u` and `g`, `P = 1`. -/
private theorem tendsto_lsxOpt_poly {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    {u : Fin m → Vec n} (hu_unit : ∀ i, euclidNorm (u i) = 1)
    (hu_span : ∀ x : Vec n, x ≠ 0 → ∃ i, 0 < dot (u i) x) (g : Vec m) :
    Tendsto (fun k : ℕ => lsxOpt (2 * n + 20 + 2 * k) u g) atTop
      (𝓝 (optLogInt 1 (polyBody u g))) := by
  let qseq : ℕ → ℕ := fun k => 2 * n + 20 + 2 * k
  let D : Set (Vec n) := polyBody u g
  have hD_comp : IsCompact D := polyBody_isCompact hn hm hu_span g
  have hD_meas : MeasurableSet D := hD_comp.isClosed.measurableSet
  obtain ⟨r, hr, hball, hhalf⟩ := zero_mem_interior_polyBody hm hu_unit g
  have hbdd_D : BddBelow (Set.range fun ξ : Vec n =>
      Real.log (∫ x in D, Real.exp (-(quadForm 1 x) / 2 - dot ξ x))) :=
    bddBelow_optLogInt hD_comp hr hball
  -- Helper: `quadForm 1 x = euclidNormSq x`.
  have hq1 : ∀ x : Vec n, quadForm (1 : Matrix (Fin n) (Fin n) ℝ) x = euclidNormSq x := fun x => by
    simp [quadForm, Matrix.one_mulVec, dot_self]
  -- Helper: LSX integrand is integrable.
  have hint_lsx : ∀ (q : ℕ) (ξ : Vec n), Integrable (fun x : Vec n =>
      Real.exp (-(euclidNormSq x) / 2 - dot ξ x -
        ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q)) volume := by
    intro q ξ
    have hsum_cont : Continuous (fun x : Vec n =>
        ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q) := by
      have hfin : ∀ s : Finset (Fin m), Continuous (fun x : Vec n =>
          ∑ i ∈ s, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons a s ha ih =>
          simp_rw [Finset.sum_cons]
          exact ((continuous_const.max (continuous_const.mul (continuous_dot_right (u a)))).pow q).add ih
      exact hfin Finset.univ
    have hcont : Continuous (fun x : Vec n =>
        Real.exp (-(euclidNormSq x) / 2 - dot ξ x -
          ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q)) :=
      Real.continuous_exp.comp
        (((continuous_euclidNormSq.neg.div_const 2).sub (continuous_dot_right ξ)).sub hsum_cont)
    refine (integrable_exp_neg_euclidNormSq_sub_dot ξ).mono' hcont.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hsum_nn : 0 ≤ ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q :=
      Finset.sum_nonneg fun i _ => pow_nonneg (le_max_left 0 _) q
    linarith
  -- Helper: positive integral on `D`.
  obtain ⟨cD, hcD, hD_low⟩ := setIntegral_exp_pos_lower_bound (P := 1) hD_comp hr hball
  -- Helper: uniform positive lower bound on LSX integrals (hence `BddBelow` for `lsxObj`).
  let B0 : Set (Vec n) := {x : Vec n | euclidNorm x ≤ r / 4}
  have hB0_comp : IsCompact B0 := isCompact_euclidBall (r / 4)
  have hB0_meas : MeasurableSet B0 := hB0_comp.isClosed.measurableSet
  have hV0_pos : 0 < volume.real B0 := volume_real_euclidBall_pos (by positivity)
  have hlsx_low_unif : ∀ (q : ℕ) (ξ : Vec n),
      Real.exp (-(r ^ 2) / 2 - (m : ℝ)) * volume.real B0 ≤
      ∫ x : Vec n, Real.exp (-(euclidNormSq x) / 2 - dot ξ x -
        ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q) := by
    intro q ξ
    have hInt_neg : IntegrableOn (fun x => Real.exp (-dot ξ x)) B0 volume :=
      (Real.continuous_exp.comp (continuous_dot_right ξ).neg).continuousOn.integrableOn_compact hB0_comp
    have hInt_pos : IntegrableOn (fun x => Real.exp (dot ξ x)) B0 volume :=
      (Real.continuous_exp.comp (continuous_dot_right ξ)).continuousOn.integrableOn_compact hB0_comp
    have hsym_eq : (∫ x in B0, Real.exp (-dot ξ x)) = ∫ x in B0, Real.exp (dot ξ x) := by
      rw [← integral_indicator hB0_meas, ← integral_indicator hB0_meas, ← integral_neg_eq_self]
      congr 1; funext x
      have hx : (-x) ∈ B0 ↔ x ∈ B0 := by simp [B0, euclidNorm_neg]
      by_cases h : x ∈ B0
      · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hx.mpr h)]
        congr 1; simp [dot]
      · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hx.mp h)]
    have havg : volume.real B0 ≤ ∫ x in B0, Real.exp (-dot ξ x) := by
      have h2 : 2 * volume.real B0 ≤ (∫ x in B0, Real.exp (-dot ξ x)) + (∫ x in B0, Real.exp (dot ξ x)) := by
        rw [← integral_add hInt_neg hInt_pos]
        rw [show 2 * volume.real B0 = ∫ _x in B0, (2 : ℝ) by rw [setIntegral_const, smul_eq_mul, mul_comm]]
        refine setIntegral_mono_on (integrableOn_const (hs := hB0_comp.measure_lt_top.ne))
          (hInt_neg.add hInt_pos) hB0_meas fun x _ => ?_
        linarith [Real.add_one_le_exp (-dot ξ x), Real.add_one_le_exp (dot ξ x)]
      linarith
    have hstep1 : Real.exp (-(r ^ 2) / 2 - (m : ℝ)) * ∫ x in B0, Real.exp (-dot ξ x) ≤
        ∫ x in B0, Real.exp (-(euclidNormSq x) / 2 - dot ξ x -
          ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hInt_neg.const_mul _) (hint_lsx q ξ).integrableOn hB0_meas fun x hx => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hxr : euclidNorm x ≤ r := le_trans hx (by linarith)
      have hsq : euclidNormSq x ≤ r ^ 2 := by
        rw [← euclidNorm_sq]; exact pow_le_pow_left₀ (euclidNorm_nonneg x) hxr 2
      have hsum : ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q ≤ (m : ℝ) := by
        calc ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q
            ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              have hle : max 0 (Real.exp (-g i) * dot (u i) x) ≤ 1 :=
                max_le zero_le_one ((hhalf x hxr i).trans (by norm_num))
              exact pow_le_one₀ (le_max_left 0 _) hle
          _ = (m : ℝ) := by simp
      linarith
    exact (mul_le_mul_of_nonneg_left havg (Real.exp_pos _).le).trans
      (hstep1.trans (setIntegral_le_integral (hint_lsx q ξ) (.of_forall fun _ => (Real.exp_pos _).le)))
  have hbdd_lsx : ∀ q, BddBelow (Set.range (lsxObj q u g)) := fun q => by
    refine ⟨Real.log (Real.exp (-(r ^ 2) / 2 - (m : ℝ)) * volume.real B0), ?_⟩
    rintro _ ⟨ξ, rfl⟩
    exact Real.log_le_log (mul_pos (Real.exp_pos _) hV0_pos) (hlsx_low_unif q ξ)
  -- Uniform coercivity bound in `ξ`:
  have hcoerc : ∀ (q : ℕ) (ξ : Vec n), ξ ≠ 0 →
      Real.log (volume.real B0) - r ^ 2 / 2 - (m : ℝ) + (r / 4) * euclidNorm ξ ≤
        lsxObj q u g ξ := by
    intro q ξ hξ
    have hξn : 0 < euclidNorm ξ := euclidNorm_pos.mpr hξ
    set e : Vec n := (euclidNorm ξ)⁻¹ • ξ
    have he_unit : euclidNorm e = 1 := by
      rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hξn), inv_mul_cancel₀ hξn.ne']
    let Bξ : Set (Vec n) := {x : Vec n | euclidNorm (x + (r / 2) • e) ≤ r / 4}
    have hBξ_eq : Bξ = (fun y => y + (-(r / 2) • e)) '' B0 := by
      ext x
      constructor
      · intro hx
        refine ⟨x + (r / 2) • e, hx, ?_⟩
        simp [add_assoc]
      · rintro ⟨y, hy, rfl⟩
        change euclidNorm (y + -(r / 2) • e + (r / 2) • e) ≤ r / 4
        simpa [B0, add_assoc] using hy
    have hBξ_meas : MeasurableSet Bξ :=
      (isClosed_le (continuous_euclidNorm.comp (continuous_id.add continuous_const)) continuous_const).measurableSet
    have hvol_Bξ : volume.real Bξ = volume.real B0 := by
      have hpre : Bξ = (fun x => x + (r / 2) • e) ⁻¹' B0 := rfl
      rw [hpre, Measure.real, Measure.real,
        (measurePreserving_add_right volume ((r / 2) • e)).measure_preimage hB0_meas.nullMeasurableSet]
    set val : ℝ := Real.exp (-(r ^ 2) / 2 - (m : ℝ) + (r / 4) * euclidNorm ξ)
    have hint_Bξ : val * volume.real B0 ≤
        ∫ x : Vec n, Real.exp (-(euclidNormSq x) / 2 - dot ξ x -
          ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q) := by
      rw [← hvol_Bξ, show val * volume.real Bξ = ∫ _x in Bξ, val by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      have hBξ_fin : volume Bξ ≠ ∞ := by
        have hpre : Bξ = (fun x => x + (r / 2) • e) ⁻¹' B0 := rfl
        rw [hpre, (measurePreserving_add_right volume ((r / 2) • e)).measure_preimage
          hB0_meas.nullMeasurableSet]
        exact hB0_comp.measure_lt_top.ne
      refine (setIntegral_mono_on (integrableOn_const (hs := hBξ_fin))
        (hint_lsx q ξ).integrableOn hBξ_meas fun x hx => ?_).trans
        (setIntegral_le_integral (hint_lsx q ξ) (.of_forall fun _ => (Real.exp_pos _).le))
      apply Real.exp_le_exp.mpr
      set y := x + (r / 2) • e
      have hy : euclidNorm y ≤ r / 4 := hx
      have hx_eq : x = y + (-(r / 2)) • e := by ext i; simp [y]
      have hxr : euclidNorm x ≤ r := by
        calc euclidNorm x = euclidNorm (y + (-(r / 2)) • e) := by rw [hx_eq]
          _ ≤ euclidNorm y + euclidNorm ((-(r / 2)) • e) := euclidNorm_add_le _ _
          _ = euclidNorm y + r / 2 := by
              rw [euclidNorm_smul, he_unit, mul_one, abs_neg, abs_of_pos (half_pos hr)]
          _ ≤ r / 4 + r / 2 := by linarith
          _ ≤ r := by linarith
      have hsq : euclidNormSq x ≤ r ^ 2 := by
        rw [← euclidNorm_sq]; exact pow_le_pow_left₀ (euclidNorm_nonneg x) hxr 2
      have hsum : ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q ≤ (m : ℝ) := by
        calc ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q
            ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              pow_le_one₀ (le_max_left 0 _) (max_le zero_le_one ((hhalf x hxr i).trans (by norm_num)))
          _ = (m : ℝ) := by simp
      have hdot_x : -dot ξ x ≥ (r / 4) * euclidNorm ξ := by
        have h1 : dot ξ x = dot ξ y - (r / 2) * euclidNorm ξ := by
          rw [hx_eq, dot_comm, dot_add_left, dot_comm y, dot_smul_left, dot_comm e,
            dot_smul_right, dot_self, ← euclidNorm_sq]
          field_simp [hξn.ne']
          ring
        have h2 : dot ξ y ≤ euclidNorm ξ * (r / 4) :=
          (dot_le_euclidNorm_mul ξ y).trans (mul_le_mul_of_nonneg_left hy (euclidNorm_nonneg ξ))
        linarith
      linarith
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hV0_pos) hint_Bξ
    rw [Real.log_mul (Real.exp_pos _).ne' hV0_pos.ne', Real.log_exp] at hlog
    change _ ≤ Real.log _
    linarith
  -- Dominated convergence for any converging sequence `(q_l → ∞, ξ_l → ξ_*)`:
  have hconv_seq : ∀ (qs : ℕ → ℕ) (ξs : ℕ → Vec n) (ξ_lim : Vec n),
      Tendsto qs atTop atTop → Tendsto ξs atTop (𝓝 ξ_lim) →
      Tendsto (fun l => lsxObj (qs l) u g (ξs l)) atTop
        (𝓝 (Real.log (∫ x in D, Real.exp (-(quadForm 1 x) / 2 - dot ξ_lim x)))) := by
    intro qs ξs ξ_lim hqs hξs
    -- Bound `euclidNorm (ξs l) ≤ R0` uniformly.
    have hbdd_ξ : ∃ R0 ≥ 0, ∀ l, euclidNorm (ξs l) ≤ R0 := by
      have hlim_n : Tendsto (fun l => euclidNorm (ξs l)) atTop (𝓝 (euclidNorm ξ_lim)) :=
        continuous_euclidNorm.continuousAt.tendsto.comp hξs
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_n) 1 zero_lt_one
      let R0 := max (euclidNorm ξ_lim + 1)
        ((Finset.range (N + 1)).sup' (by simp) (fun l => euclidNorm (ξs l)))
      refine ⟨R0, le_trans (by linarith [euclidNorm_nonneg ξ_lim]) (le_max_left _ _), fun l => ?_⟩
      by_cases hl : N ≤ l
      · have hdist := hN l hl
        rw [Real.dist_eq] at hdist
        have : euclidNorm (ξs l) ≤ euclidNorm ξ_lim + 1 := by linarith [(abs_lt.mp hdist).2]
        exact this.trans (le_max_left _ _)
      · push Not at hl
        exact (Finset.le_sup' (f := fun j => euclidNorm (ξs j))
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hl))).trans (le_max_right _ _)
    obtain ⟨R0, hR0_nn, hR0⟩ := hbdd_ξ
    -- Almost everywhere off the boundary hyperplanes `⋃ i, {x | dot (u i) x = exp (g i)}`:
    have hae_off : ∀ᵐ x ∂volume, ∀ i : Fin m, dot (u i) x ≠ Real.exp (g i) := by
      rw [ae_all_iff]
      intro i
      have hu_ne : u i ≠ 0 := euclidNorm_pos.mp (by rw [hu_unit i]; norm_num)
      have h0 : volume {x : Vec n | dot (u i) x = Real.exp (g i)} = 0 :=
        volume_hyperplane_eq_zero hu_ne (Real.exp (g i))
      exact measure_mono_null (fun x hx => by simpa using hx) h0
    have hint_lim : Tendsto (fun l => ∫ x : Vec n,
        Real.exp (-(euclidNormSq x) / 2 - dot (ξs l) x -
          ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ (qs l))) atTop
        (𝓝 (∫ x : Vec n, D.indicator (fun x => Real.exp (-(euclidNormSq x) / 2 - dot ξ_lim x)) x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => Real.exp (-(euclidNormSq x) / 2 + R0 * euclidNorm x)) ?_
        (integrable_exp_neg_euclidNormSq_add hR0_nn) ?_ ?_
      · intro l
        exact (hint_lsx (qs l) (ξs l)).aestronglyMeasurable
      · intro l
        refine .of_forall fun x => ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        have hsum_nn : 0 ≤ ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ (qs l) :=
          Finset.sum_nonneg fun i _ => pow_nonneg (le_max_left 0 _) _
        have hdot : -dot (ξs l) x ≤ R0 * euclidNorm x := by
          have h1 := abs_dot_le (ξs l) x
          have h2 : -dot (ξs l) x ≤ |dot (ξs l) x| := neg_le_abs _
          exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right (hR0 l) (euclidNorm_nonneg x)))
        linarith
      · filter_upwards [hae_off] with x hx_off
        by_cases hxD : x ∈ D
        · rw [Set.indicator_of_mem hxD]
          have hlt : ∀ i : Fin m, Real.exp (-g i) * dot (u i) x < 1 := fun i => by
            have hle : dot (u i) x ≤ Real.exp (g i) := hxD i
            have hne : dot (u i) x ≠ Real.exp (g i) := hx_off i
            have hstrict : dot (u i) x < Real.exp (g i) := lt_of_le_of_ne hle hne
            calc Real.exp (-g i) * dot (u i) x
                < Real.exp (-g i) * Real.exp (g i) :=
                  mul_lt_mul_of_pos_left hstrict (Real.exp_pos _)
              _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have hsum_lim : Tendsto (fun l =>
              ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ (qs l)) atTop (𝓝 0) := by
            have hfin : ∀ s : Finset (Fin m),
                Tendsto (fun l => ∑ i ∈ s, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ (qs l))
                  atTop (𝓝 0) := by
              intro s
              induction s using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih =>
                simp_rw [Finset.sum_cons]
                have ha_lim : Tendsto (fun l =>
                    (max 0 (Real.exp (-g a) * dot (u a) x)) ^ (qs l)) atTop (𝓝 0) :=
                  (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_left 0 _)
                    (max_lt zero_lt_one (hlt a))).comp hqs
                simpa using ha_lim.add ih
            exact hfin Finset.univ
          have hdot_lim : Tendsto (fun l => dot (ξs l) x) atTop (𝓝 (dot ξ_lim x)) :=
            (continuous_dot_left x).continuousAt.tendsto.comp hξs
          have hexp_lim : Tendsto (fun l =>
              -(euclidNormSq x) / 2 - dot (ξs l) x -
                ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ (qs l)) atTop
              (𝓝 (-(euclidNormSq x) / 2 - dot ξ_lim x - 0)) :=
            (tendsto_const_nhds.sub hdot_lim).sub hsum_lim
          simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hexp_lim
        · rw [Set.indicator_of_notMem hxD]
          have hex : ∃ i : Fin m, 1 < Real.exp (-g i) * dot (u i) x := by
            have : ∃ i, ¬ dot (u i) x ≤ Real.exp (g i) := by
              by_contra hall; push Not at hall; exact hxD hall
            obtain ⟨i, hi⟩ := this
            push Not at hi
            refine ⟨i, ?_⟩
            calc (1 : ℝ) = Real.exp (-g i) * Real.exp (g i) := by
                  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              _ < Real.exp (-g i) * dot (u i) x := mul_lt_mul_of_pos_left hi (Real.exp_pos _)
          obtain ⟨i₀, hi₀⟩ := hex
          have hbase : 1 < max 0 (Real.exp (-g i₀) * dot (u i₀) x) :=
            lt_of_lt_of_le hi₀ (le_max_right _ _)
          have hpow_top : Tendsto (fun l =>
              (max 0 (Real.exp (-g i₀) * dot (u i₀) x)) ^ (qs l)) atTop atTop :=
            (tendsto_pow_atTop_atTop_of_one_lt hbase).comp hqs
          have hsum_top : Tendsto (fun l =>
              ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ (qs l)) atTop atTop := by
            refine tendsto_atTop_mono (fun l => ?_) hpow_top
            exact Finset.single_le_sum
              (f := fun i : Fin m => (max (0 : ℝ) (Real.exp (-g i) * dot (u i) x)) ^ (qs l))
              (fun i _ => pow_nonneg (le_max_left (0 : ℝ) _) _) (Finset.mem_univ i₀)
          have hneg_bot : Tendsto (fun l =>
              -(euclidNormSq x) / 2 - dot (ξs l) x -
                ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ (qs l)) atTop atBot := by
            rw [tendsto_atBot]
            intro M
            have hdot_lim : Tendsto (fun l => dot (ξs l) x) atTop (𝓝 (dot ξ_lim x)) :=
              (continuous_dot_left x).continuousAt.tendsto.comp hξs
            obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hdot_lim) 1 zero_lt_one
            obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp
              (tendsto_atTop.mp hsum_top (-(euclidNormSq x) / 2 - dot ξ_lim x + 1 - M))
            refine Filter.eventually_atTop.mpr ⟨max N1 N2, fun l hl => ?_⟩
            have h1 := hN1 l (le_trans (le_max_left _ _) hl)
            rw [Real.dist_eq] at h1
            have h2 := hN2 l (le_trans (le_max_right _ _) hl)
            linarith [(abs_lt.mp h1).1]
          exact Real.tendsto_exp_atBot.comp hneg_bot
    rw [integral_indicator hD_meas] at hint_lim
    have hpos_lim : 0 < ∫ x in D, Real.exp (-(quadForm 1 x) / 2 - dot ξ_lim x) :=
      lt_of_lt_of_le hcD (hD_low ξ_lim)
    have heq_lim : (∫ x in D, Real.exp (-(euclidNormSq x) / 2 - dot ξ_lim x)) =
        ∫ x in D, Real.exp (-(quadForm 1 x) / 2 - dot ξ_lim x) := by
      simp_rw [hq1]
    rw [heq_lim] at hint_lim
    exact (Real.continuousAt_log hpos_lim.ne').tendsto.comp hint_lim
  -- Now prove `Tendsto (fun k => lsxOpt (qseq k) u g) atTop (𝓝 (optLogInt 1 D))` via upper + lower bounds.
  have hqseq_top : Tendsto qseq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; exact ⟨b, fun k hk => by dsimp [qseq]; omega⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound: pick `ξ₀` with `log I_D(ξ₀) < optLogInt 1 D + ε / 2`.
  have hlt_inf : optLogInt 1 D < optLogInt 1 D + ε / 2 := by linarith
  obtain ⟨ξ₀, hξ₀⟩ := exists_lt_of_ciInf_lt hlt_inf
  have hlim_ξ₀ := hconv_seq qseq (fun _ => ξ₀) ξ₀ hqseq_top tendsto_const_nhds
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_ξ₀) (ε / 2) (half_pos hε)
  have hupper : ∀ k ≥ N₁, lsxOpt (qseq k) u g < optLogInt 1 D + ε := fun k hk => by
    have h1 : lsxOpt (qseq k) u g ≤ lsxObj (qseq k) u g ξ₀ := ciInf_le (hbdd_lsx (qseq k)) ξ₀
    have h2 := hN₁ k hk
    rw [Real.dist_eq] at h2
    linarith [(abs_lt.mp h2).2]
  -- Lower bound: by contradiction via sequential compactness on the coercivity ball.
  have hlower : ∃ N₂, ∀ k ≥ N₂, optLogInt 1 D - ε < lsxOpt (qseq k) u g := by
    by_contra hnot
    push Not at hnot
    -- Build a strictly increasing subsequence `k_j` with `lsxOpt (qseq (k_j)) u g ≤ optLogInt 1 D - ε`.
    have hex_next : ∀ N : ℕ, ∃ k ≥ N, lsxOpt (qseq k) u g ≤ optLogInt 1 D - ε := hnot
    let kseq : ℕ → ℕ := fun j => Nat.rec (Classical.choose (hex_next 0))
      (fun _ prev => Classical.choose (hex_next (prev + 1))) j
    have hkseq_strict : StrictMono kseq := strictMono_nat_of_lt_succ fun j =>
      Nat.lt_of_succ_le (Classical.choose_spec (hex_next (kseq j + 1))).1
    have hkseq_le : ∀ j, lsxOpt (qseq (kseq j)) u g ≤ optLogInt 1 D - ε := fun j => by
      cases j with
      | zero => exact (Classical.choose_spec (hex_next 0)).2
      | succ j' => exact (Classical.choose_spec (hex_next (kseq j' + 1))).2
    -- Upper bound `G0 := ∫ x, exp(-|x|²/2)` for `lsxObj _ u g 0`.
    set G0 : ℝ := ∫ x : Vec n, Real.exp (-(euclidNormSq x) / 2)
    have hG0_pos : 0 < G0 := by
      have h1 : Real.exp (-(r ^ 2) / 2) * volume.real B0 ≤ G0 := by
        have hconst : Real.exp (-(r ^ 2) / 2) * volume.real B0 = ∫ _x in B0, Real.exp (-(r ^ 2) / 2) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        have hintG : Integrable (fun x : Vec n => Real.exp (-(euclidNormSq x) / 2)) volume := by
          simpa [dot] using integrable_exp_neg_euclidNormSq_sub_dot (0 : Vec n)
        refine (setIntegral_mono_on (integrableOn_const (hs := hB0_comp.measure_lt_top.ne))
          hintG.integrableOn hB0_meas fun x hx => ?_).trans
          (setIntegral_le_integral hintG (.of_forall fun _ => (Real.exp_pos _).le))
        apply Real.exp_le_exp.mpr
        have hxr : euclidNorm x ≤ r := le_trans hx (by linarith)
        have hsq : euclidNormSq x ≤ r ^ 2 := by
          rw [← euclidNorm_sq]; exact pow_le_pow_left₀ (euclidNorm_nonneg x) hxr 2
        linarith
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hV0_pos) h1
    have h0_le_G0 : ∀ q, lsxObj q u g 0 ≤ Real.log G0 := fun q => by
      apply Real.log_le_log (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hV0_pos) (hlsx_low_unif q 0))
      have hintG : Integrable (fun x : Vec n => Real.exp (-(euclidNormSq x) / 2)) volume := by
        simpa [dot] using integrable_exp_neg_euclidNormSq_sub_dot (0 : Vec n)
      refine integral_mono (hint_lsx q 0) hintG fun x => ?_
      apply Real.exp_le_exp.mpr
      have hdot0 : dot (0 : Vec n) x = 0 := by simp [dot]
      have hsum_nn : 0 ≤ ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q :=
        Finset.sum_nonneg fun i _ => pow_nonneg (le_max_left 0 _) _
      linarith
    -- For each `j`, pick `ξ_j` with `lsxObj (qseq (kseq j)) u g ξ_j < min (optLogInt 1 D - ε / 2) (Real.log G0 + 1)`.
    have hpick : ∀ j, ∃ ξ : Vec n,
        lsxObj (qseq (kseq j)) u g ξ < optLogInt 1 D - ε / 2 ∧
        lsxObj (qseq (kseq j)) u g ξ < Real.log G0 + 1 := fun j => by
      have hle1 : lsxOpt (qseq (kseq j)) u g ≤ optLogInt 1 D - ε := hkseq_le j
      have hle2 : lsxOpt (qseq (kseq j)) u g ≤ Real.log G0 :=
        (ciInf_le (hbdd_lsx (qseq (kseq j))) 0).trans (h0_le_G0 _)
      have hlt : lsxOpt (qseq (kseq j)) u g < min (optLogInt 1 D - ε / 2) (Real.log G0 + 1) :=
        lt_min (by linarith) (by linarith)
      obtain ⟨ξ, hξ⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨ξ, (lt_min_iff.mp hξ).1, (lt_min_iff.mp hξ).2⟩
    choose ξseq hξ_lt hξ_G0 using hpick
    -- Coercivity places every `ξseq j` in a fixed compact ball `K_R`.
    set R : ℝ := max 1 ((Real.log G0 + 1 - Real.log (volume.real B0) + r ^ 2 / 2 + (m : ℝ)) / (r / 4))
    have hξ_ball : ∀ j, ξseq j ∈ {ξ : Vec n | euclidNorm ξ ≤ R} := fun j => by
      change euclidNorm (ξseq j) ≤ R
      by_cases h0 : ξseq j = 0
      · rw [h0, euclidNorm_eq_zero.mpr rfl]; exact le_trans zero_le_one (le_max_left _ _)
      · have hc := hcoerc (qseq (kseq j)) (ξseq j) h0
        have hlt := hξ_G0 j
        have hr4 : 0 < r / 4 := by positivity
        have h1 : (r / 4) * euclidNorm (ξseq j) ≤
            Real.log G0 + 1 - Real.log (volume.real B0) + r ^ 2 / 2 + (m : ℝ) := by linarith
        exact ((le_div_iff₀ hr4).mpr (by linarith)).trans (le_max_right _ _)
    obtain ⟨ξ_lim, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_euclidBall R).tendsto_subseq hξ_ball
    have hq_sub : Tendsto (fun l => qseq (kseq (φ l))) atTop atTop :=
      hqseq_top.comp (hkseq_strict.tendsto_atTop.comp hφ_mono.tendsto_atTop)
    have hlim_sub := hconv_seq (fun l => qseq (kseq (φ l))) (fun l => ξseq (φ l)) ξ_lim hq_sub hφ_lim
    have hge : optLogInt 1 D ≤ Real.log (∫ x in D, Real.exp (-(quadForm 1 x) / 2 - dot ξ_lim x)) :=
      ciInf_le hbdd_D ξ_lim
    have hle_lim : Real.log (∫ x in D, Real.exp (-(quadForm 1 x) / 2 - dot ξ_lim x)) ≤
        optLogInt 1 D - ε / 2 :=
      le_of_tendsto hlim_sub (.of_forall fun l => (hξ_lt (φ l)).le)
    linarith
  obtain ⟨N₂, hN₂⟩ := hlower
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hupper k (le_trans (le_max_left _ _) hk)
  have h2 := hN₂ k (le_trans (le_max_right _ _) hk)
  exact ⟨by linarith, by linarith⟩

/-- Concavity of `optLogInt 1 (polyBody u ·)` for `n ≥ 2`. -/
private theorem concaveOn_optLogInt_poly_ge_two (hlsx : LiuSunXiongInput)
    {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {u : Fin m → Vec n} (hu_unit : ∀ i, euclidNorm (u i) = 1)
    (hu_span : ∀ x : Vec n, x ≠ 0 → ∃ i, 0 < dot (u i) x) :
    ConcaveOn ℝ (Set.univ : Set (Vec m)) (fun g => optLogInt 1 (polyBody u g)) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab => ?_⟩
  have hlim1 := tendsto_lsxOpt_poly (by omega) hm hu_unit hu_span g₁
  have hlim2 := tendsto_lsxOpt_poly (by omega) hm hu_unit hu_span g₂
  have hlim12 := tendsto_lsxOpt_poly (by omega) hm hu_unit hu_span (a • g₁ + b • g₂)
  have hlim_lhs : Tendsto (fun k : ℕ =>
      a * lsxOpt (2 * n + 20 + 2 * k) u g₁ + b * lsxOpt (2 * n + 20 + 2 * k) u g₂) atTop
      (𝓝 (a * optLogInt 1 (polyBody u g₁) + b * optLogInt 1 (polyBody u g₂))) :=
    (hlim1.const_mul a).add (hlim2.const_mul b)
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto hlim_lhs hlim12 (.of_forall fun k => ?_)
  have heven : Even (2 * n + 20 + 2 * k) := ⟨n + 10 + k, by ring⟩
  have hconc := hlsx n m (2 * n + 20 + 2 * k) hn hm heven (by omega) u hu_unit hu_span
  simpa only [lsxOpt, lsxObj, smul_eq_mul] using
    hconc.2 (Set.mem_univ g₁) (Set.mem_univ g₂) ha hb hab

/-- Step 2c: Concavity of `optLogInt 1 (polyBody u ·)` for all `n ≥ 1` (handling `n = 1` via product with `[-1, 1]`). -/
private theorem concaveOn_optLogInt_poly_id (hlsx : LiuSunXiongInput)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    {u : Fin m → Vec n} (hu_unit : ∀ i, euclidNorm (u i) = 1)
    (hu_span : ∀ x : Vec n, x ≠ 0 → ∃ i, 0 < dot (u i) x) :
    ConcaveOn ℝ (Set.univ : Set (Vec m)) (fun g => optLogInt 1 (polyBody u g)) := by
  by_cases hn2 : 2 ≤ n
  · exact concaveOn_optLogInt_poly_ge_two hlsx hn2 hm hu_unit hu_span
  · have hn1 : n = 1 := by omega
    subst hn1
    -- Embed `Vec 1` into `Vec 2` by taking product with `I = {y : Vec 1 | -1 ≤ y 0 ∧ y 0 ≤ 1}`.
    let u' : Fin (m + 2) → Vec 2 := fun j =>
      if h : j.val < m then
        coordJoin (u ⟨j.val, h⟩) (0 : Vec 1)
      else if j.val = m then
        coordJoin (0 : Vec 1) (fun _ : Fin 1 => (1 : ℝ))
      else
        coordJoin (0 : Vec 1) (fun _ : Fin 1 => (-1 : ℝ))
    have hcj0 : ∀ (a b : Vec 1), coordJoin a b 0 = a 0 := fun _ _ => rfl
    have hcj1 : ∀ (a b : Vec 1), coordJoin a b 1 = b 0 := fun _ _ => rfl
    have hu'_unit : ∀ j : Fin (m + 2), euclidNorm (u' j) = 1 := by
      intro j
      dsimp only [u']
      split_ifs with h1 h2
      · have hsq : euclidNormSq (coordJoin (u ⟨j.val, h1⟩) (0 : Vec 1)) =
            euclidNormSq (u ⟨j.val, h1⟩) := by
          simp [euclidNormSq, Fin.sum_univ_two, hcj0, hcj1]
        rw [euclidNorm, hsq, ← euclidNorm, hu_unit]
      · simp [euclidNorm, euclidNormSq, Fin.sum_univ_two, hcj0, hcj1]
      · simp [euclidNorm, euclidNormSq, Fin.sum_univ_two, hcj0, hcj1]
    have hu'_span : ∀ x : Vec 2, x ≠ 0 → ∃ j : Fin (m + 2), 0 < dot (u' j) x := by
      intro x hx
      by_cases hx1 : x 1 ≠ 0
      · rcases lt_or_gt_of_ne hx1 with hneg | hpos
        · refine ⟨⟨m + 1, by omega⟩, ?_⟩
          simp only [u', show ¬ (m + 1 < m) by omega, ↓reduceDIte, show ¬ (m + 1 = m) by omega,
            ↓reduceIte, dot, Fin.sum_univ_two, hcj0, hcj1]
          change (0 : ℝ) * x 0 + (-1 : ℝ) * x 1 > 0
          linarith
        · refine ⟨⟨m, by omega⟩, ?_⟩
          simp only [u', show ¬ (m < m) by omega, ↓reduceDIte, ↓reduceIte,
            dot, Fin.sum_univ_two, hcj0, hcj1]
          change (0 : ℝ) * x 0 + (1 : ℝ) * x 1 > 0
          linarith
      · push Not at hx1
        have hx0 : (fun _ : Fin 1 => x 0) ≠ 0 := by
          intro h0
          apply hx
          ext i; fin_cases i
          · exact congrFun h0 0
          · exact hx1
        obtain ⟨i, hi⟩ := hu_span (fun _ => x 0) hx0
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp only [u', i.isLt, ↓reduceDIte, dot, Fin.sum_univ_two, hcj0, hcj1]
        simpa [dot, Fin.sum_univ_one] using hi
    let liftG : Vec m → Vec (m + 2) := fun g j =>
      if h : j.val < m then g ⟨j.val, h⟩ else 0
    have hlift_lin : ∀ (a b : ℝ) (g₁ g₂ : Vec m),
        liftG (a • g₁ + b • g₂) = a • liftG g₁ + b • liftG g₂ := by
      intro a b g₁ g₂; ext j; simp only [liftG, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    let I1 : Set (Vec 1) := {y : Vec 1 | -1 ≤ y 0 ∧ y 0 ≤ 1}
    have hI1_comp : IsCompact I1 := by
      have heq : I1 = {y : Vec 1 | euclidNorm y ≤ 1} := by
        ext y
        simp only [I1, Set.mem_ofPred_eq, euclidNorm, euclidNormSq, Fin.sum_univ_one,
          Real.sqrt_sq_eq_abs, abs_le]
      rw [heq]; exact isCompact_euclidBall 1
    have hI1_ball : {y : Vec 1 | euclidNorm y ≤ 1} ⊆ I1 := fun y hy => by
      simp only [Set.mem_ofPred_eq, euclidNorm, euclidNormSq, Fin.sum_univ_one,
        Real.sqrt_sq_eq_abs, abs_le] at hy
      exact hy
    have hbdd_I1 : BddBelow (Set.range fun ξ₂ : Vec 1 =>
        Real.log (∫ y in I1, Real.exp (-(quadForm 1 y) / 2 - dot ξ₂ y))) :=
      bddBelow_optLogInt hI1_comp zero_lt_one hI1_ball
    -- Product factorization `optLogInt 1 (polyBody u' (liftG g)) = optLogInt 1 (polyBody u g) + optLogInt 1 I1`.
    have hprod_eq : ∀ g : Vec m,
        optLogInt 1 (polyBody u' (liftG g)) = optLogInt 1 (polyBody u g) + optLogInt 1 I1 := by
      intro g
      have hbody_eq : polyBody u' (liftG g) =
          (LogConcaveEntropy278.split 1 1) ⁻¹' (polyBody u g ×ˢ I1) := by
        ext x
        simp only [polyBody, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, I1]
        have hs0 : (LogConcaveEntropy278.split 1 1 x).1 0 = x 0 := rfl
        have hs1 : (LogConcaveEntropy278.split 1 1 x).2 0 = x 1 := rfl
        constructor
        · intro hx
          refine ⟨fun i => ?_, ?_, ?_⟩
          · have h := hx ⟨i.val, by omega⟩
            simp only [u', liftG, i.isLt, ↓reduceDIte, dot, Fin.sum_univ_two, hcj0, hcj1] at h
            simpa [dot, Fin.sum_univ_one, hs0] using h
          · have h := hx ⟨m + 1, by omega⟩
            simp only [u', liftG, show ¬ (m + 1 < m) by omega, ↓reduceDIte,
              show ¬ (m + 1 = m) by omega, ↓reduceIte, Real.exp_zero,
              dot, Fin.sum_univ_two, hcj0, hcj1] at h
            change -1 ≤ x 1
            have : (0 : ℝ) * x 0 + (-1 : ℝ) * x 1 ≤ 1 := h
            linarith
          · have h := hx ⟨m, by omega⟩
            simp only [u', liftG, show ¬ (m < m) by omega, ↓reduceDIte, ↓reduceIte, Real.exp_zero,
              dot, Fin.sum_univ_two, hcj0, hcj1] at h
            change x 1 ≤ 1
            have : (0 : ℝ) * x 0 + (1 : ℝ) * x 1 ≤ 1 := h
            linarith
        · rintro ⟨hx1, hx2l, hx2u⟩ j
          dsimp only [u', liftG]
          split_ifs with h1 h2
          · have hi := hx1 ⟨j.val, h1⟩
            simp only [dot, Fin.sum_univ_two, hcj0, hcj1]
            simpa [dot, Fin.sum_univ_one, hs0] using hi
          · simp only [Real.exp_zero, dot, Fin.sum_univ_two, hcj0, hcj1]
            change (0 : ℝ) * x 0 + (1 : ℝ) * x 1 ≤ 1
            linarith [hs1 ▸ hx2u]
          · simp only [Real.exp_zero, dot, Fin.sum_univ_two, hcj0, hcj1]
            change (0 : ℝ) * x 0 + (-1 : ℝ) * x 1 ≤ 1
            linarith [hs1 ▸ hx2l]
      have hD_comp : IsCompact (polyBody u g) := polyBody_isCompact le_rfl hm hu_span g
      obtain ⟨r, hr, hball, _⟩ := zero_mem_interior_polyBody hm hu_unit g
      have hbdd_D : BddBelow (Set.range fun ξ₁ : Vec 1 =>
          Real.log (∫ x in polyBody u g, Real.exp (-(quadForm 1 x) / 2 - dot ξ₁ x))) :=
        bddBelow_optLogInt hD_comp hr hball
      obtain ⟨cD, hcD, hD_low⟩ := setIntegral_exp_pos_lower_bound (P := 1) hD_comp hr hball
      obtain ⟨cI, hcI, hI_low⟩ := setIntegral_exp_pos_lower_bound (P := 1) hI1_comp zero_lt_one hI1_ball
      have hint_split : ∀ ξ : Vec 2,
          Real.log (∫ x in polyBody u' (liftG g), Real.exp (-(quadForm 1 x) / 2 - dot ξ x)) =
          Real.log (∫ x₁ in polyBody u g, Real.exp (-(quadForm 1 x₁) / 2 - dot (LogConcaveEntropy278.split 1 1 ξ).1 x₁)) +
          Real.log (∫ x₂ in I1, Real.exp (-(quadForm 1 x₂) / 2 - dot (LogConcaveEntropy278.split 1 1 ξ).2 x₂)) := by
        intro ξ
        set ξ₁ := (LogConcaveEntropy278.split 1 1 ξ).1
        set ξ₂ := (LogConcaveEntropy278.split 1 1 ξ).2
        have hmeas_D : MeasurableSet (polyBody u g) := hD_comp.isClosed.measurableSet
        have hmeas_I : MeasurableSet I1 := hI1_comp.isClosed.measurableSet
        have hmeas_P : MeasurableSet (polyBody u' (liftG g)) :=
          (polyBody_isClosed u' (liftG g)).measurableSet
        have hfn_eq : (polyBody u' (liftG g)).indicator
            (fun x : Vec 2 => Real.exp (-(quadForm 1 x) / 2 - dot ξ x)) =
            fun x : Vec 2 =>
              (polyBody u g).indicator (fun x₁ => Real.exp (-(quadForm 1 x₁) / 2 - dot ξ₁ x₁))
                (LogConcaveEntropy278.split 1 1 x).1 *
              I1.indicator (fun x₂ => Real.exp (-(quadForm 1 x₂) / 2 - dot ξ₂ x₂))
                (LogConcaveEntropy278.split 1 1 x).2 := by
          funext x
          rw [hbody_eq]
          by_cases hx : LogConcaveEntropy278.split 1 1 x ∈ polyBody u g ×ˢ I1
          · rw [Set.indicator_of_mem (show x ∈ (LogConcaveEntropy278.split 1 1) ⁻¹' (polyBody u g ×ˢ I1) from hx),
              Set.indicator_of_mem hx.1, Set.indicator_of_mem hx.2, ← Real.exp_add]
            congr 1
            simp only [quadForm, Matrix.one_mulVec, dot, Fin.sum_univ_two, Fin.sum_univ_one]
            change -(x 0 * x 0 + x 1 * x 1) / 2 - (ξ 0 * x 0 + ξ 1 * x 1) =
              -(x 0 * x 0) / 2 - ξ 0 * x 0 + (-(x 1 * x 1) / 2 - ξ 1 * x 1)
            ring
          · rw [Set.indicator_of_notMem (show x ∉ (LogConcaveEntropy278.split 1 1) ⁻¹' (polyBody u g ×ˢ I1) from hx)]
            by_cases h1 : (LogConcaveEntropy278.split 1 1 x).1 ∈ polyBody u g
            · have h2 : (LogConcaveEntropy278.split 1 1 x).2 ∉ I1 := fun h2 => hx ⟨h1, h2⟩
              rw [Set.indicator_of_notMem h2, mul_zero]
            · rw [Set.indicator_of_notMem h1, zero_mul]
        have hint_eq : (∫ x in polyBody u' (liftG g), Real.exp (-(quadForm 1 x) / 2 - dot ξ x)) =
            (∫ x₁ in polyBody u g, Real.exp (-(quadForm 1 x₁) / 2 - dot ξ₁ x₁)) *
            (∫ x₂ in I1, Real.exp (-(quadForm 1 x₂) / 2 - dot ξ₂ x₂)) := by
          rw [← integral_indicator hmeas_P, hfn_eq]
          have hsp := LogConcaveEntropy278.integral_split (n := 1) (k := 1)
            (fun p : Vec 1 × Vec 1 =>
              (polyBody u g).indicator (fun x₁ => Real.exp (-(quadForm 1 x₁) / 2 - dot ξ₁ x₁)) p.1 *
              I1.indicator (fun x₂ => Real.exp (-(quadForm 1 x₂) / 2 - dot ξ₂ x₂)) p.2)
          rw [hsp, integral_prod_mul, integral_indicator hmeas_D, integral_indicator hmeas_I]
        rw [hint_eq, Real.log_mul (lt_of_lt_of_le hcD (hD_low ξ₁)).ne' (lt_of_lt_of_le hcI (hI_low ξ₂)).ne']
      unfold optLogInt
      simp_rw [hint_split]
      apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨ξ₁, hξ₁⟩ := exists_lt_of_ciInf_lt (show (⨅ ξ : Vec 1,
            Real.log (∫ x in polyBody u g, Real.exp (-(quadForm 1 x) / 2 - dot ξ x))) <
            (⨅ ξ : Vec 1, Real.log (∫ x in polyBody u g, Real.exp (-(quadForm 1 x) / 2 - dot ξ x))) + ε / 2 by linarith)
        obtain ⟨ξ₂, hξ₂⟩ := exists_lt_of_ciInf_lt (show (⨅ ξ : Vec 1,
            Real.log (∫ x in I1, Real.exp (-(quadForm 1 x) / 2 - dot ξ x))) <
            (⨅ ξ : Vec 1, Real.log (∫ x in I1, Real.exp (-(quadForm 1 x) / 2 - dot ξ x))) + ε / 2 by linarith)
        have hbdd_sum : BddBelow (Set.range fun ξ : Vec 2 =>
            Real.log (∫ x₁ in polyBody u g, Real.exp (-(quadForm 1 x₁) / 2 - dot (LogConcaveEntropy278.split 1 1 ξ).1 x₁)) +
            Real.log (∫ x₂ in I1, Real.exp (-(quadForm 1 x₂) / 2 - dot (LogConcaveEntropy278.split 1 1 ξ).2 x₂))) := by
          obtain ⟨m1, hm1⟩ := hbdd_D
          obtain ⟨m2, hm2⟩ := hbdd_I1
          refine ⟨m1 + m2, ?_⟩
          rintro _ ⟨ξ, rfl⟩
          exact add_le_add (hm1 ⟨_, rfl⟩) (hm2 ⟨_, rfl⟩)
        have hle := ciInf_le hbdd_sum (coordJoin ξ₁ ξ₂)
        have hsp : LogConcaveEntropy278.split 1 1 (coordJoin ξ₁ ξ₂) = (ξ₁, ξ₂) := coordSplit_coordJoin ξ₁ ξ₂
        rw [hsp] at hle
        linarith
      · refine le_ciInf fun ξ => add_le_add (ciInf_le hbdd_D _) (ciInf_le hbdd_I1 _)
    have hconc2 := concaveOn_optLogInt_poly_ge_two hlsx le_rfl (by omega) hu'_unit hu'_span
    refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab => ?_⟩
    have h := hconc2.2 (Set.mem_univ (liftG g₁)) (Set.mem_univ (liftG g₂)) ha hb hab
    dsimp only at h ⊢
    rw [← hlift_lin, hprod_eq, hprod_eq, hprod_eq] at h
    simp only [smul_eq_mul] at h ⊢
    have hI : a * optLogInt 1 I1 + b * optLogInt 1 I1 = optLogInt 1 I1 := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- Step 2d (Part 1): Concavity of `optLogInt P (polyBody u ·)` for `P.PosDef`. -/
private theorem concaveOn_optLogInt_poly_posDef (hlsx : LiuSunXiongInput)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {u : Fin m → Vec n} (hu_unit : ∀ i, euclidNorm (u i) = 1)
    (hu_span : ∀ x : Vec n, x ≠ 0 → ∃ i, 0 < dot (u i) x) :
    ConcaveOn ℝ (Set.univ : Set (Vec m)) (fun g => optLogInt P (polyBody u g)) := by
  obtain ⟨S, hS_symm, hSS, hS_det, hSinv_symm, hSSinv, hSinvS⟩ := exists_symm_sqrt_of_posDef hP
  let w : Fin m → Vec n := fun i => S⁻¹.mulVec (u i)
  have hw_pos : ∀ i, 0 < euclidNorm (w i) := fun i => by
    rw [euclidNorm_pos]
    intro h0
    have h1 : u i = 0 := by
      have := congrArg S.mulVec h0
      rw [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have := hu_unit i
    rw [h1, euclidNorm_eq_zero.mpr rfl] at this
    norm_num at this
  let u' : Fin m → Vec n := fun i => (euclidNorm (w i))⁻¹ • w i
  have hu'_unit : ∀ i, euclidNorm (u' i) = 1 := fun i => by
    rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr (hw_pos i)), inv_mul_cancel₀ (hw_pos i).ne']
  have hu'_span : ∀ y : Vec n, y ≠ 0 → ∃ i, 0 < dot (u' i) y := fun y hy => by
    have hSy_ne : S⁻¹.mulVec y ≠ 0 := by
      intro h0
      apply hy
      have := congrArg S.mulVec h0
      rwa [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    obtain ⟨i, hi⟩ := hu_span (S⁻¹.mulVec y) hSy_ne
    refine ⟨i, ?_⟩
    rw [dot_smul_left]
    refine mul_pos (inv_pos.mpr (hw_pos i)) ?_
    simpa only [w, dot_mulVec_transpose, hSinv_symm] using hi
  let shift : Vec m := fun i => Real.log (euclidNorm (w i))
  let A : Vec n ≃ₗ[ℝ] Vec n :=
    { toFun := S.mulVec
      invFun := S⁻¹.mulVec
      map_add' := S.mulVec_add
      map_smul' := S.mulVec_smul
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec]
      right_inv := fun y => by rw [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec] }
  have hA_det : |(A : Vec n →ₗ[ℝ] Vec n).det| = |S.det| := by
    have hmat : LogConcaveEntropy278.Affine.mat A = S := by
      ext i j
      simp only [LogConcaveEntropy278.Affine.mat, LinearMap.toMatrix'_apply, A]
      change (S.mulVec (Pi.single j 1)) i = S i j
      simp [Matrix.mulVec_single]
    rw [← LogConcaveEntropy278.Affine.mat_det, hmat]
  have hopt_eq : ∀ g : Vec m,
      optLogInt P (polyBody u g) = optLogInt 1 (polyBody u' (g - shift)) - Real.log |S.det| := by
    intro g
    have hbody_eq : (fun x => S.mulVec x) ⁻¹' (polyBody u' (g - shift)) = polyBody u g := by
      ext x
      simp only [Set.mem_preimage, polyBody, Set.mem_ofPred_eq, Pi.sub_apply, shift, u', w]
      refine forall_congr' fun i => ?_
      rw [Real.exp_sub, Real.exp_log (hw_pos i), dot_smul_left, inv_mul_eq_div,
        div_le_div_iff_of_pos_right (hw_pos i), dot_mulVec_transpose, hSinv_symm,
        Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec]
    have hD_comp : IsCompact (polyBody u' (g - shift)) := polyBody_isCompact hn hm hu'_span _
    obtain ⟨r', hr', hball', _⟩ := zero_mem_interior_polyBody hm hu'_unit (g - shift)
    obtain ⟨c', hc', hlow'⟩ := setIntegral_exp_pos_lower_bound (P := 1) hD_comp hr' hball'
    have hbdd' : BddBelow (Set.range fun η : Vec n =>
        Real.log (∫ y in polyBody u' (g - shift), Real.exp (-(quadForm 1 y) / 2 - dot η y))) :=
      bddBelow_optLogInt hD_comp hr' hball'
    have hD_meas : MeasurableSet (polyBody u g) := (polyBody_isClosed u g).measurableSet
    have hD'_meas : MeasurableSet (polyBody u' (g - shift)) := (polyBody_isClosed u' _).measurableSet
    have hint_eq : ∀ ξ : Vec n,
        Real.log (∫ x in polyBody u g, Real.exp (-(quadForm P x) / 2 - dot ξ x)) =
        Real.log (∫ y in polyBody u' (g - shift),
          Real.exp (-(quadForm 1 y) / 2 - dot (S⁻¹.mulVec ξ) y)) - Real.log |S.det| := by
      intro ξ
      let F : Vec n → ℝ := (polyBody u g).indicator
        (fun x => Real.exp (-(quadForm P x) / 2 - dot ξ x))
      have htr_F : LogConcaveEntropy278.Affine.transform A 0 F =
          fun y => (polyBody u' (g - shift)).indicator
            (fun y => Real.exp (-(quadForm 1 y) / 2 - dot (S⁻¹.mulVec ξ) y)) y / |S.det| := by
        funext y
        simp only [LogConcaveEntropy278.Affine.transform, sub_zero, hA_det, F]
        have hmem : A.symm y ∈ polyBody u g ↔ y ∈ polyBody u' (g - shift) := by
          rw [← hbody_eq, Set.mem_preimage]
          change S.mulVec (S⁻¹.mulVec y) ∈ polyBody u' (g - shift) ↔ _
          rw [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
        by_cases hy : y ∈ polyBody u' (g - shift)
        · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
          congr 2
          have hq : quadForm P (A.symm y) = quadForm 1 y := by
            change dot (S⁻¹.mulVec y) (P.mulVec (S⁻¹.mulVec y)) = dot y ((1 : Matrix _ _ _).mulVec y)
            rw [← hSS, Matrix.mulVec_mulVec, Matrix.mul_assoc, hSSinv, Matrix.mul_one,
              dot_mulVec_transpose, hSinv_symm, Matrix.mulVec_mulVec, hSinvS]
          have hd : dot ξ (A.symm y) = dot (S⁻¹.mulVec ξ) y := by
            change dot ξ (S⁻¹.mulVec y) = dot (S⁻¹.mulVec ξ) y
            rw [dot_comm, dot_mulVec_transpose, hSinv_symm, dot_comm]
          rw [hq, hd]
        · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy, zero_div]
      have hI : (∫ x in polyBody u g, Real.exp (-(quadForm P x) / 2 - dot ξ x)) =
          (∫ y in polyBody u' (g - shift),
            Real.exp (-(quadForm 1 y) / 2 - dot (S⁻¹.mulVec ξ) y)) / |S.det| := by
        rw [← integral_indicator hD_meas, ← LogConcaveEntropy278.Affine.integral_transform A 0 F,
          htr_F, integral_div, integral_indicator hD'_meas]
      rw [hI, Real.log_div (lt_of_lt_of_le hc' (hlow' (S⁻¹.mulVec ξ))).ne' (abs_pos.mpr hS_det).ne']
    unfold optLogInt
    simp_rw [hint_eq]
    have hbij : Function.Bijective (fun ξ : Vec n => S⁻¹.mulVec ξ) :=
      A.symm.bijective
    have hinf_eq : (⨅ ξ : Vec n, (Real.log (∫ y in polyBody u' (g - shift),
          Real.exp (-(quadForm 1 y) / 2 - dot (S⁻¹.mulVec ξ) y)) - Real.log |S.det|)) =
        (⨅ η : Vec n, (Real.log (∫ y in polyBody u' (g - shift),
          Real.exp (-(quadForm 1 y) / 2 - dot η y)) - Real.log |S.det|)) :=
      hbij.surjective.iInf_comp (fun η => Real.log (∫ y in polyBody u' (g - shift),
        Real.exp (-(quadForm 1 y) / 2 - dot η y)) - Real.log |S.det|)
    rw [hinf_eq]
    apply le_antisymm
    · refine le_sub_iff_add_le.mpr (le_ciInf fun η => ?_)
      have hbdd_sub : BddBelow (Set.range fun η : Vec n =>
          Real.log (∫ y in polyBody u' (g - shift), Real.exp (-(quadForm 1 y) / 2 - dot η y)) -
            Real.log |S.det|) := by
        obtain ⟨m0, hm0⟩ := hbdd'
        exact ⟨m0 - Real.log |S.det|, by rintro _ ⟨η, rfl⟩; linarith [hm0 ⟨η, rfl⟩]⟩
      linarith [ciInf_le hbdd_sub η]
    · exact le_ciInf fun η => sub_le_sub_right (ciInf_le hbdd' η) _
  have hconc1 := concaveOn_optLogInt_poly_id hlsx hn hm hu'_unit hu'_span
  refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab => ?_⟩
  have h := hconc1.2 (Set.mem_univ (g₁ - shift)) (Set.mem_univ (g₂ - shift)) ha hb hab
  have hcomb : a • (g₁ - shift) + b • (g₂ - shift) = (a • g₁ + b • g₂) - shift := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (g₁ i - shift i) + b * (g₂ i - shift i)
        = a * g₁ i + b * g₂ i - (a + b) * shift i := by ring
      _ = a * g₁ i + b * g₂ i - shift i := by rw [hab, one_mul]
  rw [hcomb] at h
  dsimp only at h ⊢
  rw [hopt_eq g₁, hopt_eq g₂, hopt_eq (a • g₁ + b • g₂)]
  simp only [smul_eq_mul] at h ⊢
  have hdet : a * Real.log |S.det| + b * Real.log |S.det| = Real.log |S.det| := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Step 2d (Part 2): Concavity of `optLogInt P (polyBody u ·)` for `P.PosSemidef`. -/
private theorem concaveOn_optLogInt_poly (hlsx : LiuSunXiongInput)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    {u : Fin m → Vec n} (hu_unit : ∀ i, euclidNorm (u i) = 1)
    (hu_span : ∀ x : Vec n, x ≠ 0 → ∃ i, 0 < dot (u i) x) :
    ConcaveOn ℝ (Set.univ : Set (Vec m)) (fun g => optLogInt P (polyBody u g)) := by
  have hlim : ∀ g : Vec m,
      Tendsto (fun k : ℕ => optLogInt (P + ((k + 1 : ℝ)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)) (polyBody u g))
        atTop (𝓝 (optLogInt P (polyBody u g))) := by
    intro g
    let D := polyBody u g
    have hD_comp : IsCompact D := polyBody_isCompact hn hm hu_span g
    have hD_meas : MeasurableSet D := hD_comp.isClosed.measurableSet
    obtain ⟨r, hr, hball, _⟩ := zero_mem_interior_polyBody hm hu_unit g
    obtain ⟨M, hM⟩ := hD_comp.isBounded.exists_norm_le
    set Bsq : ℝ := (n : ℝ) * (max M 0) ^ 2
    have hBsq_le : ∀ x ∈ D, euclidNormSq x ≤ Bsq := fun x hx => by
      have hnx : ‖x‖ ≤ max M 0 := (hM x hx).trans (le_max_left M 0)
      exact (euclidNormSq_le_mul_norm_sq x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hnx 2) (Nat.cast_nonneg n))
    have hbdd_P : BddBelow (Set.range fun ξ : Vec n =>
        Real.log (∫ x in D, Real.exp (-(quadForm P x) / 2 - dot ξ x))) :=
      bddBelow_optLogInt hD_comp hr hball
    have hcmp : ∀ (k : ℕ),
        optLogInt P D - ((k + 1 : ℝ)⁻¹) * Bsq / 2 ≤
          optLogInt (P + ((k + 1 : ℝ)⁻¹) • 1) D ∧
        optLogInt (P + ((k + 1 : ℝ)⁻¹) • 1) D ≤ optLogInt P D := by
      intro k
      set ε : ℝ := (k + 1 : ℝ)⁻¹
      have hε : 0 < ε := by positivity
      have hbdd_Pe : BddBelow (Set.range fun ξ : Vec n =>
          Real.log (∫ x in D, Real.exp (-(quadForm (P + ε • 1) x) / 2 - dot ξ x))) :=
        bddBelow_optLogInt hD_comp hr hball
      obtain ⟨cPe, hcPe, hlow_Pe⟩ :=
        setIntegral_exp_pos_lower_bound (P := P + ε • 1) hD_comp hr hball
      obtain ⟨cP, hcP, hlow_P⟩ :=
        setIntegral_exp_pos_lower_bound (P := P) hD_comp hr hball
      have hpt : ∀ ξ : Vec n,
          Real.log (∫ x in D, Real.exp (-(quadForm P x) / 2 - dot ξ x)) - ε * Bsq / 2 ≤
            Real.log (∫ x in D, Real.exp (-(quadForm (P + ε • 1) x) / 2 - dot ξ x)) ∧
          Real.log (∫ x in D, Real.exp (-(quadForm (P + ε • 1) x) / 2 - dot ξ x)) ≤
            Real.log (∫ x in D, Real.exp (-(quadForm P x) / 2 - dot ξ x)) := by
        intro ξ
        have hintP : IntegrableOn (fun x => Real.exp (-(quadForm P x) / 2 - dot ξ x)) D volume :=
          (Real.continuous_exp.comp (((continuous_quadForm P).neg.div_const 2).sub (continuous_dot_right ξ))).continuousOn.integrableOn_compact hD_comp
        have hintPe : IntegrableOn (fun x => Real.exp (-(quadForm (P + ε • 1) x) / 2 - dot ξ x)) D volume :=
          (Real.continuous_exp.comp (((continuous_quadForm (P + ε • 1)).neg.div_const 2).sub (continuous_dot_right ξ))).continuousOn.integrableOn_compact hD_comp
        have hq_eq : ∀ x : Vec n, quadForm (P + ε • 1) x = quadForm P x + ε * euclidNormSq x := fun x => by
          simp only [quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dot_comm x, dot_add_left, dot_smul_left, dot_self]
        constructor
        · have h1 : Real.exp (-(ε * Bsq / 2)) * (∫ x in D, Real.exp (-(quadForm P x) / 2 - dot ξ x)) ≤
              ∫ x in D, Real.exp (-(quadForm (P + ε • 1) x) / 2 - dot ξ x) := by
            rw [← integral_const_mul]
            refine setIntegral_mono_on (hintP.const_mul _) hintPe hD_meas fun x hx => ?_
            rw [← Real.exp_add, hq_eq]
            apply Real.exp_le_exp.mpr
            nlinarith [hBsq_le x hx]
          have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (lt_of_lt_of_le hcP (hlow_P ξ))) h1
          rw [Real.log_mul (Real.exp_pos _).ne' (lt_of_lt_of_le hcP (hlow_P ξ)).ne', Real.log_exp] at hlog
          linarith
        · apply Real.log_le_log (lt_of_lt_of_le hcPe (hlow_Pe ξ))
          refine setIntegral_mono_on hintPe hintP hD_meas fun x _ => ?_
          rw [hq_eq]
          apply Real.exp_le_exp.mpr
          nlinarith [euclidNormSq_nonneg x]
      constructor
      · refine le_ciInf fun ξ => le_trans (sub_le_sub_right (ciInf_le hbdd_P ξ) _) (hpt ξ).1
      · refine le_ciInf fun ξ => le_trans (ciInf_le hbdd_Pe ξ) (hpt ξ).2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun k => (hcmp k).1) (fun k => (hcmp k).2)
    have h0 : Tendsto (fun k : ℕ => ((k + 1 : ℝ)⁻¹) * Bsq / 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (k + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (h1.mul_const Bsq).div_const 2
    simpa using tendsto_const_nhds.sub h0
  refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab => ?_⟩
  have hlim_lhs := ((hlim g₁).const_mul a).add ((hlim g₂).const_mul b)
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto hlim_lhs (hlim (a • g₁ + b • g₂)) (.of_forall fun k => ?_)
  have hPk : (P + ((k + 1 : ℝ)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    posDef_add_smul_one hP (by positivity)
  simpa only [smul_eq_mul] using
    (concaveOn_optLogInt_poly_posDef hlsx hn hm hPk hu_unit hu_span).2
      (Set.mem_univ g₁) (Set.mem_univ g₂) ha hb hab

/-- Step 2e: Midpoint concavity of `g ↦ optLogInt P (supportBody g)` for continuous `g` on the unit sphere. -/
private theorem optLogInt_midpoint_ge (hlsx : LiuSunXiongInput)
    {n : ℕ} (hn : 1 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    {g₁ g₂ : Vec n → ℝ}
    (hg₁ : ContinuousOn g₁ {u : Vec n | euclidNorm u = 1})
    (hg₂ : ContinuousOn g₂ {u : Vec n | euclidNorm u = 1}) :
    (1 / 2 : ℝ) * optLogInt P (supportBody g₁) + (1 / 2 : ℝ) * optLogInt P (supportBody g₂) ≤
      optLogInt P (supportBody (fun u => (1 / 2 : ℝ) * g₁ u + (1 / 2 : ℝ) * g₂ u)) := by
  let S : Set (Vec n) := {u : Vec n | euclidNorm u = 1}
  have hS_ne : S.Nonempty := ⟨Pi.single ⟨0, hn⟩ 1, by
    simp [S, euclidNorm, euclidNormSq, Pi.single_apply]⟩
  have : Nonempty S := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
  obtain ⟨denseSeq, hdense⟩ := TopologicalSpace.exists_dense_seq S
  -- Signed basis + first `N` points of `denseSeq`:
  let uN : ∀ N : ℕ, Fin (2 * n + N) → Vec n := fun N i =>
    if h1 : i.val < n then
      Pi.single ⟨i.val, h1⟩ 1
    else if h2 : i.val < 2 * n then
      -(Pi.single ⟨i.val - n, by omega⟩ 1)
    else
      (denseSeq (i.val - 2 * n)).1
  have huN_unit : ∀ N i, euclidNorm (uN N i) = 1 := fun N i => by
    dsimp only [uN]
    split_ifs with h1 h2
    · simp [euclidNorm, euclidNormSq, Pi.single_apply]
    · rw [euclidNorm_neg]; simp [euclidNorm, euclidNormSq, Pi.single_apply]
    · exact (denseSeq (i.val - 2 * n)).2
  have huN_span : ∀ N (x : Vec n), x ≠ 0 → ∃ i : Fin (2 * n + N), 0 < dot (uN N i) x := by
    intro N x hx
    have hex : ∃ j : Fin n, x j ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨j, hj⟩ := hex
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · refine ⟨⟨n + j.val, by omega⟩, ?_⟩
      simp only [uN, show ¬ (n + j.val < n) by omega, ↓reduceDIte, show n + j.val < 2 * n by omega,
        show n + j.val - n = j.val by omega, dot, Pi.neg_apply, Pi.single_apply]
      have hsum : (∑ k : Fin n, -(if k = j then (1 : ℝ) else 0) * x k) = -x j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum]; linarith
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      simp only [uN, j.isLt, ↓reduceDIte, dot, Pi.single_apply]
      have hsum : (∑ k : Fin n, (if k = j then (1 : ℝ) else 0) * x k) = x j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum]; exact hpos
  -- Show `optLogInt P (polyBody (uN N) (g ∘ uN N)) → optLogInt P (supportBody g)` for any continuous `g` on `S`.
  have hlim_g : ∀ (g : Vec n → ℝ), ContinuousOn g S →
      Tendsto (fun N : ℕ => optLogInt P (polyBody (uN N) (fun i => g (uN N i)))) atTop
        (𝓝 (optLogInt P (supportBody g))) := by
    intro g hg
    let D : Set (Vec n) := supportBody g
    let DN : ℕ → Set (Vec n) := fun N => polyBody (uN N) (fun i => g (uN N i))
    have hD_sub : ∀ N, D ⊆ DN N := fun N x hx i => hx (uN N i) (huN_unit N i)
    have hDN_anti : ∀ N, DN (N + 1) ⊆ DN N := fun N x hx i => by
      have hi := hx ⟨i.val, by omega⟩
      have heq : uN (N + 1) ⟨i.val, by omega⟩ = uN N i := rfl
      dsimp only [DN] at hi ⊢
      rwa [heq] at hi
    have hDN_sub0 : ∀ N, DN N ⊆ DN 0 := fun N => by
      induction N with
      | zero => exact Subset.rfl
      | succ N ih => exact (hDN_anti N).trans ih
    have hDN0_comp : IsCompact (DN 0) :=
      polyBody_isCompact hn (by omega) (huN_span 0) _
    have hD_comp : IsCompact D :=
      hDN0_comp.of_isClosed_subset (supportBody_isClosed g) (hD_sub 0)
    -- `D` contains a small Euclidean ball around `0`.
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_euclidSphere.exists_isMinOn hS_ne
      (Real.continuous_exp.comp_continuousOn hg)
    set rD : ℝ := Real.exp (g u₀) / 2
    have hrD : 0 < rD := half_pos (Real.exp_pos _)
    have hball_D : {x : Vec n | euclidNorm x ≤ rD} ⊆ D := fun x hx u hu => by
      calc dot u x ≤ euclidNorm u * euclidNorm x := dot_le_euclidNorm_mul u x
        _ = euclidNorm x := by rw [hu, one_mul]
        _ ≤ rD := hx
        _ ≤ Real.exp (g u₀) := by dsimp [rD]; linarith [Real.exp_pos (g u₀)]
        _ ≤ Real.exp (g u) := hu₀_min hu
    have hInter : (⋂ N, DN N) = D := by
      ext x
      simp only [Set.mem_iInter]
      constructor
      · intro hx u hu
        have hdense_u : (⟨u, hu⟩ : S) ∈ closure (Set.range denseSeq) := by
          rw [hdense.closure_eq]; trivial
        rw [mem_closure_iff_seq_limit] at hdense_u
        obtain ⟨yseq, hy_mem, hy_lim⟩ := hdense_u
        have hle_seq : ∀ k, dot (yseq k).1 x ≤ Real.exp (g (yseq k).1) := fun k => by
          obtain ⟨j, hj⟩ := hy_mem k
          have hmem := hx (j + 1) ⟨2 * n + j, by omega⟩
          have hu_eq : uN (j + 1) ⟨2 * n + j, by omega⟩ = (denseSeq j).1 := by
            simp only [uN, show ¬ (2 * n + j < n) by omega, show ¬ (2 * n + j < 2 * n) by omega,
              ↓reduceDIte, Nat.add_sub_cancel_left]
          dsimp only [DN] at hmem
          rw [hu_eq, hj] at hmem
          exact hmem
        have hlim_val : Tendsto (fun k => (yseq k).1) atTop (𝓝 u) :=
          continuous_subtypeVal.continuousAt.tendsto.comp hy_lim
        have hlim_lhs : Tendsto (fun k => dot (yseq k).1 x) atTop (𝓝 (dot u x)) :=
          (continuous_dot_left x).continuousAt.tendsto.comp hlim_val
        have hlim_rhs : Tendsto (fun k => Real.exp (g (yseq k).1)) atTop (𝓝 (Real.exp (g u))) := by
          have h1 : Tendsto (fun k => (yseq k).1) atTop (𝓝[S] u) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_val
              (.of_forall fun k => (yseq k).2)
          exact ((Real.continuous_exp.comp_continuousOn hg) u hu).tendsto.comp h1
        exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall hle_seq)
      · intro hx N; exact hD_sub N hx
    have hbdd_D : BddBelow (Set.range fun ξ : Vec n =>
        Real.log (∫ x in D, Real.exp (-(quadForm P x) / 2 - dot ξ x))) :=
      bddBelow_optLogInt hD_comp hrD hball_D
    obtain ⟨cD, hcD, hlow_D⟩ := setIntegral_exp_pos_lower_bound (P := P) hD_comp hrD hball_D
    have hlower_N : ∀ N, optLogInt P D ≤ optLogInt P (DN N) := fun N => by
      have hDN_comp : IsCompact (DN N) :=
        polyBody_isCompact hn (by omega) (huN_span N) _
      refine le_ciInf fun ξ => le_trans (ciInf_le hbdd_D ξ) ?_
      apply Real.log_le_log (lt_of_lt_of_le hcD (hlow_D ξ))
      have hintN : IntegrableOn (fun x => Real.exp (-(quadForm P x) / 2 - dot ξ x)) (DN N) volume :=
        (Real.continuous_exp.comp (((continuous_quadForm P).neg.div_const 2).sub (continuous_dot_right ξ))).continuousOn.integrableOn_compact hDN_comp
      exact setIntegral_mono_set hintN (.of_forall fun _ => (Real.exp_pos _).le)
        (.of_forall (hD_sub N))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ξ₀, hξ₀⟩ := exists_lt_of_ciInf_lt (show optLogInt P D < optLogInt P D + ε / 2 by linarith)
    have hint_lim : Tendsto (fun N => ∫ x in DN N, Real.exp (-(quadForm P x) / 2 - dot ξ₀ x))
        atTop (𝓝 (∫ x in D, Real.exp (-(quadForm P x) / 2 - dot ξ₀ x))) := by
      have hmeas_D : MeasurableSet D := hD_comp.isClosed.measurableSet
      have hmeas_0 : MeasurableSet (DN 0) := hDN0_comp.isClosed.measurableSet
      have hmeas_N : ∀ N, MeasurableSet (DN N) := fun N => (polyBody_isClosed _ _).measurableSet
      simp_rw [← integral_indicator (hmeas_N _)]
      rw [← integral_indicator hmeas_D]
      have hdom : Integrable ((DN 0).indicator (fun x => Real.exp (-(quadForm P x) / 2 - dot ξ₀ x))) volume := by
        rw [integrable_indicator_iff hmeas_0]
        exact (Real.continuous_exp.comp (((continuous_quadForm P).neg.div_const 2).sub (continuous_dot_right ξ₀))).continuousOn.integrableOn_compact hDN0_comp
      refine tendsto_integral_of_dominated_convergence
        ((DN 0).indicator (fun x => Real.exp (-(quadForm P x) / 2 - dot ξ₀ x))) ?_ hdom ?_ ?_
      · intro N
        exact ((Real.continuous_exp.comp (((continuous_quadForm P).neg.div_const 2).sub (continuous_dot_right ξ₀))).measurable.indicator
          (hmeas_N N)).aestronglyMeasurable
      · intro N
        refine .of_forall fun x => ?_
        by_cases hx : x ∈ DN N
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hDN_sub0 N hx),
            Real.norm_of_nonneg (Real.exp_pos _).le]
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
      · refine .of_forall fun x => ?_
        by_cases hx : x ∈ D
        · rw [Set.indicator_of_mem hx]
          exact tendsto_const_nhds.congr fun N => (Set.indicator_of_mem (hD_sub N hx) _).symm
        · rw [Set.indicator_of_notMem hx]
          have hnot_all : ¬ ∀ N, x ∈ DN N := by
            rw [← hInter, Set.mem_iInter] at hx; exact hx
          push Not at hnot_all
          obtain ⟨N₀, hN₀⟩ := hnot_all
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
          have hnotN : x ∉ DN N := by
            intro hmem
            have hsub : DN N ⊆ DN N₀ := by
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
              clear hN hmem
              induction k with
              | zero => exact Subset.rfl
              | succ k ih => exact (hDN_anti (N₀ + k)).trans ih
            exact hN₀ (hsub hmem)
          exact (Set.indicator_of_notMem hnotN _).symm
    have hlog_lim := (Real.continuousAt_log (lt_of_lt_of_le hcD (hlow_D ξ₀)).ne').tendsto.comp hint_lim
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlog_lim) (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN => ?_⟩
    have hlow := hlower_N N
    have hDN_comp : IsCompact (DN N) := polyBody_isCompact hn (by omega) (huN_span N) _
    have hbdd_N : BddBelow (Set.range fun ξ : Vec n =>
        Real.log (∫ x in DN N, Real.exp (-(quadForm P x) / 2 - dot ξ x))) :=
      bddBelow_optLogInt hDN_comp hrD (hball_D.trans (hD_sub N))
    have hup1 : optLogInt P (DN N) ≤
        Real.log (∫ x in DN N, Real.exp (-(quadForm P x) / 2 - dot ξ₀ x)) := ciInf_le hbdd_N ξ₀
    have hdist := hN₀ N hN
    dsimp only [Function.comp_apply] at hdist
    rw [Real.dist_eq] at hdist
    rw [Real.dist_eq, abs_lt]
    change -ε < optLogInt P (DN N) - optLogInt P D ∧ optLogInt P (DN N) - optLogInt P D < ε
    exact ⟨by linarith, by linarith [(abs_lt.mp hdist).2]⟩
  have hmid_cont : ContinuousOn (fun u => (1 / 2 : ℝ) * g₁ u + (1 / 2 : ℝ) * g₂ u) S :=
    (continuousOn_const.mul hg₁).add (continuousOn_const.mul hg₂)
  have h1 := hlim_g g₁ hg₁
  have h2 := hlim_g g₂ hg₂
  have h12 := hlim_g (fun u => (1 / 2 : ℝ) * g₁ u + (1 / 2 : ℝ) * g₂ u) hmid_cont
  refine le_of_tendsto_of_tendsto ((h1.const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ)))
    h12 (.of_forall fun N => ?_)
  have hconc := concaveOn_optLogInt_poly hlsx hn (by omega) hP (huN_unit N) (huN_span N)
  have h := hconc.2 (Set.mem_univ (fun i => g₁ (uN N i))) (Set.mem_univ (fun i => g₂ (uN N i)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • (fun i => g₁ (uN N i)) + (1 / 2 : ℝ) • (fun i => g₂ (uN N i)) =
      fun i => (1 / 2 : ℝ) * g₁ (uN N i) + (1 / 2 : ℝ) * g₂ (uN N i) := by
    ext i; simp [smul_eq_mul]
  rw [heq] at h
  simpa only [smul_eq_mul] using h

/-! ## Section 4: Cumulant Generating Function and Dual Quadratic Upper Bound -/

private theorem exp_ge_quadratic_sub_cube (u : ℝ) :
    1 + u + u ^ 2 / 2 - |u| ^ 3 / 6 ≤ Real.exp u := by
  let f₁ : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  have hf₁_deriv : ∀ t, HasDerivAt f₁ (Real.exp t - (1 + t)) t := fun t => by
    have ha : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
    exact (Real.hasDerivAt_exp t).sub (ha.add hb)
  have hf₁_mono : Monotone f₁ := by
    refine monotone_of_deriv_nonneg (fun t => (hf₁_deriv t).differentiableAt) fun t => ?_
    rw [(hf₁_deriv t).deriv]
    linarith [Real.add_one_le_exp t]
  have hf₁_zero : f₁ 0 = 0 := by simp [f₁]
  rcases le_total 0 u with hu | hu
  · have hge : 0 ≤ f₁ u := hf₁_zero ▸ hf₁_mono hu
    have hcube : 0 ≤ |u| ^ 3 / 6 := by positivity
    dsimp [f₁] at hge
    linarith
  · let f₂ : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
    have hf₂_deriv : ∀ t, HasDerivAt f₂ (f₁ t) t := fun t => by
      have ha : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      have hc : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (t ^ 2 / 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const 6) using 1; ring
      have h1 : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2 + x ^ 3 / 6) (1 + t + t ^ 2 / 2) t :=
        (ha.add hb).add hc
      exact (Real.hasDerivAt_exp t).sub h1
    have hf₂_anti : AntitoneOn f₂ (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun t _ => (hf₂_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hf₂_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [(hf₂_deriv t).deriv]
      have ht' : t ≤ 0 := interior_subset ht
      exact hf₁_zero ▸ hf₁_mono ht'
    have hge : f₂ 0 ≤ f₂ u := hf₂_anti hu (Set.mem_Iic.mpr le_rfl) hu
    have hf₂_zero : f₂ 0 = 0 := by simp [f₂]
    rw [hf₂_zero] at hge
    have habs : |u| ^ 3 = -u ^ 3 := by
      rw [abs_of_nonpos hu]; ring
    dsimp [f₂] at hge
    linarith

private theorem log_one_add_ge_sub_sq {s : ℝ} (hs : 0 ≤ s) :
    s - s ^ 2 / 2 ≤ Real.log (1 + s) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g ((1 + t)⁻¹ - (1 - t)) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpos.ne'
    have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      exact (hasDerivAt_id t).sub hb
    exact h1.sub h2
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    have hpos : 0 < 1 + t := by linarith
    rw [(hg_deriv t (interior_subset ht)).deriv]
    have heq : (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) := by
      field_simp [hpos.ne']; ring
    rw [heq]; positivity
  have h0 : g 0 ≤ g s := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  have hg0 : g 0 = 0 := by simp [g]
  dsimp [g] at h0 hg0
  linarith

private theorem posDef_quadForm_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    ∃ c₀ > 0, ∀ t : Vec n, c₀ * euclidNormSq t ≤ quadForm C t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let U : Matrix (Fin n) (Fin n) ℝ := (hC.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hC.isHermitian.eigenvalues
  have hd_pos : ∀ i, 0 < d i := hC.eigenvalues_pos
  have hU_mem := hC.isHermitian.eigenvectorUnitary.prop
  have hU_mul_t : U * U.transpose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hU_mem)
  have hspec : C = U * Matrix.diagonal d * U.transpose := by
    have h := hC.isHermitian.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, Matrix.mul_assoc] using h
  set c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hc₀ : 0 < c₀ := by
    rw [Finset.lt_inf'_iff]; intro i _; exact hd_pos i
  refine ⟨c₀, hc₀, fun t => ?_⟩
  set w : Vec n := U.transpose.mulVec t
  have hw_norm : euclidNormSq w = euclidNormSq t := by
    rw [← dot_self, ← dot_self]
    change dot (U.transpose.mulVec t) (U.transpose.mulVec t) = dot t t
    rw [dot_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hU_mul_t, Matrix.one_mulVec]
  have hq_eq : quadForm C t = ∑ i : Fin n, d i * w i ^ 2 := by
    change dot t (C.mulVec t) = _
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_comm, dot_mulVec_transpose, dot_comm]
    change dot w ((Matrix.diagonal d).mulVec w) = _
    simp [dot, Matrix.mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hq_eq, ← hw_norm, euclidNormSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (sq_nonneg _)

/-- Global upper bound `t · (δ v) - Λ(t) ≤ (1/2) δ² (vᵀ C⁻¹ v + ε)` for small `|δ|` and ALL `t`. -/
private theorem cgf_dual_upper_bound
    {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (hmean : LogConcaveEntropy278.Affine.mean ρ = 0)
    (v : Vec n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ → ∀ t : Vec n,
      dot t (δ • v) - Real.log (∫ x, Real.exp (dot t x) * ρ x) ≤
        (1 / 2 : ℝ) * δ ^ 2 * (quadForm (LogConcaveEntropy278.Affine.cov ρ)⁻¹ v + ε) := by
  set C := LogConcaveEntropy278.Affine.cov ρ
  have hlogc : LogConcaveDensity ρ := isTiltedBodyDensity_logConcave hρ
  have hC_pos : C.PosDef := hlogc.positive_covariance
  have hC_symm : C.transpose = C := hC_pos.isHermitian
  obtain ⟨S, hS_symm, hSS, hS_det, hSinv_symm, hSSinv, hSinvS⟩ := exists_symm_sqrt_of_posDef hC_pos
  have hC_det : C.det ≠ 0 := by
    rw [← hSS, Matrix.det_mul]; exact mul_ne_zero hS_det hS_det
  have hCCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC_det)
  have hCinvC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC_det)
  have hCinv_symm : C⁻¹.transpose = C⁻¹ := by
    have h1 : (C⁻¹).transpose = (C.transpose)⁻¹ := Matrix.transpose_nonsing_inv C
    rwa [hC_symm] at h1
  have hCinv_nn : ∀ z : Vec n, 0 ≤ quadForm C⁻¹ z := fun z => by
    have heq : quadForm C⁻¹ z = quadForm C (C⁻¹.mulVec z) := by
      simp only [quadForm]
      rw [Matrix.mulVec_mulVec, hCCinv, Matrix.one_mulVec, dot_comm]
    rw [heq]
    exact quadForm_nonneg_of_posSemidef hC_pos.posSemidef _
  obtain ⟨c₀, hc₀, hC_low⟩ := posDef_quadForm_lower_bound hn hC_pos
  -- Bound `euclidNorm x ≤ B` on the compact body `K`.
  obtain ⟨M_K, hM_K⟩ := hρ.body.1.isBounded.exists_norm_le
  set B : ℝ := Real.sqrt n * max M_K 0 + 1
  have hB_pos : 0 < B := by positivity
  have hK_euclid : ∀ x ∈ K, euclidNorm x ≤ B := fun x hx => by
    have hnx : ‖x‖ ≤ max M_K 0 := (hM_K x hx).trans (le_max_left M_K 0)
    have h1 : euclidNorm x ≤ Real.sqrt n * ‖x‖ := by
      rw [euclidNorm, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact Real.sqrt_le_sqrt (euclidNormSq_le_mul_norm_sq x)
    have h2 : Real.sqrt n * ‖x‖ ≤ Real.sqrt n * max M_K 0 :=
      mul_le_mul_of_nonneg_left hnx (Real.sqrt_nonneg n)
    linarith
  have hK_meas : MeasurableSet K := hρ.body.1.isClosed.measurableSet
  have hρ_int_cont : ∀ (f : Vec n → ℝ), Continuous f → Integrable (fun x => f x * ρ x) volume := by
    intro f hf
    have heq : (fun x => f x * ρ x) = K.indicator (fun x => f x * tiltedExt P b Z x) := by
      funext x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, hρ.onBody x hx]
      · rw [Set.indicator_of_notMem hx, hρ.offBody x hx, mul_zero]
    rw [heq, integrable_indicator_iff hK_meas]
    exact (hf.mul (tiltedExt_continuous P b Z)).continuousOn.integrableOn_compact hρ.body.1
  -- Positive MGF and its moment identities.
  have hM_pos : ∀ t : Vec n, 0 < ∫ x, Real.exp (dot t x) * ρ x := fun t => by
    have h1 : (∫ x, (1 + dot t x) * ρ x) ≤ ∫ x, Real.exp (dot t x) * ρ x := by
      refine integral_mono (hρ_int_cont (fun x => 1 + dot t x) (continuous_const.add (continuous_dot_right t)))
        (hρ_int_cont (fun x => Real.exp (dot t x)) (Real.continuous_exp.comp (continuous_dot_right t))) fun x =>
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (dot t x)]) (hlogc.nonneg x)
    have hmean_dot : (∫ x, dot t x * ρ x) = 0 := by
      have heq : (fun x => dot t x * ρ x) = fun x => ∑ i : Fin n, t i * (x i * ρ x) := by
        funext x; simp only [dot, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [heq, integral_finsetSum _ fun i _ => (hρ_int_cont _ (continuous_apply i)).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul]
      have hi : (∫ x, x i * ρ x) = 0 := congrFun hmean i
      rw [hi, mul_zero]
    have hadd : (∫ x, (1 + dot t x) * ρ x) = 1 := by
      have heq : (fun x => (1 + dot t x) * ρ x) = fun x => ρ x + dot t x * ρ x := by
        funext x; ring
      rw [heq, integral_add hlogc.law.integrable (hρ_int_cont _ (continuous_dot_right t)),
        hρ.mass, hmean_dot, add_zero]
    linarith
  have hvar_dot : ∀ t : Vec n, (∫ x, (dot t x) ^ 2 * ρ x) = quadForm C t := fun t => by
    have heq : (fun x => (dot t x) ^ 2 * ρ x) =
        fun x => ∑ i : Fin n, ∑ j : Fin n, (t i * t j) * (x i * x j * ρ x) := by
      funext x
      simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hij_int : ∀ i j : Fin n, Integrable (fun x => x i * x j * ρ x) volume := fun i j =>
      hρ_int_cont (fun x => x i * x j) ((continuous_apply i).mul (continuous_apply j))
    rw [heq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hij_int i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ => (hij_int _ j).const_mul _, integral_const_mul]
    simp only [quadForm, dot, Matrix.mulVec, dotProduct, C, LogConcaveEntropy278.Affine.cov,
      Matrix.of_apply, hmean, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Ray superlinearity: `s * Λ(u) ≤ Λ(s • u)` for `s ≥ 1`, via Young's inequality!
  have hΛ_ray : ∀ (s : ℝ), 1 ≤ s → ∀ u : Vec n,
      s * Real.log (∫ x, Real.exp (dot u x) * ρ x) ≤
        Real.log (∫ x, Real.exp (dot (s • u) x) * ρ x) := by
    intro s hs u
    have hs_pos : 0 < s := by linarith
    set m := ∫ x, Real.exp (dot u x) * ρ x
    have hm_pos : 0 < m := hM_pos u
    have hpt : ∀ x : Vec n,
        1 + s * (Real.exp (dot u x) / m - 1) ≤ (Real.exp (dot u x) / m) ^ s := by
      intro x
      set w := Real.exp (dot u x) / m
      have hw_pos : 0 < w := div_pos (Real.exp_pos _) hm_pos
      have hy := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 / s by positivity)
        (show 0 ≤ 1 - 1 / s by rw [sub_nonneg]; exact (div_le_one hs_pos).mpr hs)
        (Real.rpow_nonneg hw_pos.le s) zero_le_one (by ring)
      rw [← Real.rpow_mul hw_pos.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one,
        Real.one_rpow, mul_one, mul_one] at hy
      have hmul := mul_le_mul_of_nonneg_left hy hs_pos.le
      field_simp [hs_pos.ne'] at hmul
      linarith
    have hint1 : Integrable (fun x => (1 + s * (Real.exp (dot u x) / m - 1)) * ρ x) volume :=
      hρ_int_cont _ (continuous_const.add (continuous_const.mul
        (((Real.continuous_exp.comp (continuous_dot_right u)).div_const m).sub continuous_const)))
    have hint2 : Integrable (fun x => (Real.exp (dot u x) / m) ^ s * ρ x) volume := by
      have heq : (fun x => (Real.exp (dot u x) / m) ^ s * ρ x) =
          fun x => m ^ (-s) * (Real.exp (dot (s • u) x) * ρ x) := by
        funext x
        rw [Real.div_rpow (Real.exp_pos _).le hm_pos.le, ← Real.exp_mul, dot_smul_left,
          mul_comm (dot u x) s, div_eq_mul_inv, Real.rpow_neg hm_pos.le]
        ring
      rw [heq]
      exact (hρ_int_cont _ (Real.continuous_exp.comp (continuous_dot_right (s • u)))).const_mul _
    have hint_le := integral_mono hint1 hint2 fun x =>
      mul_le_mul_of_nonneg_right (hpt x) (hlogc.nonneg x)
    have hlhs : (∫ x, (1 + s * (Real.exp (dot u x) / m - 1)) * ρ x) = 1 := by
      have heq : (fun x => (1 + s * (Real.exp (dot u x) / m - 1)) * ρ x) =
          fun x => (1 - s) * ρ x + (s / m) * (Real.exp (dot u x) * ρ x) := by
        funext x; ring
      have hint_exp_u : Integrable (fun x => Real.exp (dot u x) * ρ x) volume :=
        hρ_int_cont (fun x => Real.exp (dot u x)) (Real.continuous_exp.comp (continuous_dot_right u))
      rw [heq, integral_add (hlogc.law.integrable.const_mul _) (hint_exp_u.const_mul _),
        integral_const_mul, integral_const_mul, hρ.mass]
      change (1 - s) * 1 + s / m * m = 1
      rw [div_mul_cancel₀ s hm_pos.ne']; ring
    have hrhs : (∫ x, (Real.exp (dot u x) / m) ^ s * ρ x) =
        m ^ (-s) * ∫ x, Real.exp (dot (s • u) x) * ρ x := by
      have heq : (fun x => (Real.exp (dot u x) / m) ^ s * ρ x) =
          fun x => m ^ (-s) * (Real.exp (dot (s • u) x) * ρ x) := by
        funext x
        rw [Real.div_rpow (Real.exp_pos _).le hm_pos.le, ← Real.exp_mul, dot_smul_left,
          mul_comm (dot u x) s, div_eq_mul_inv, Real.rpow_neg hm_pos.le]
        ring
      rw [heq, integral_const_mul]
    rw [hlhs, hrhs] at hint_le
    have hpow_le : m ^ s ≤ ∫ x, Real.exp (dot (s • u) x) * ρ x := by
      have hmul := mul_le_mul_of_nonneg_left hint_le (Real.rpow_pos_of_pos hm_pos s).le
      rw [mul_one, ← mul_assoc, ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      exact hmul
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hm_pos s) hpow_le
    rwa [Real.log_rpow hm_pos] at hlog
  -- Choose `η ∈ (0, 1/2)` so that `(1 - η)⁻¹ * quadForm C⁻¹ v ≤ quadForm C⁻¹ v + ε`.
  set qv : ℝ := quadForm C⁻¹ v
  have hqv_nn : 0 ≤ qv := hCinv_nn v
  set η : ℝ := min (1 / 4 : ℝ) (ε / (2 * (qv + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_lt : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1mη : 0 < 1 - η := by linarith
  have hη_bound : (1 - η)⁻¹ * qv ≤ qv + ε := by
    rw [inv_mul_eq_div, div_le_iff₀ h1mη]
    have h1 : η ≤ ε / (2 * (qv + 1)) := min_le_right _ _
    have h2 : η * (2 * (qv + 1)) ≤ ε := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (qv + 1))).mp h1
    nlinarith
  -- Choose `r > 0` so that `euclidNorm t ≤ r → ((1 - η) / 2) * quadForm C t ≤ Λ(t)`.
  set r : ℝ := min (1 / B) (min (3 * η / (2 * B)) (Real.sqrt (2 * η) / B))
  have hr_pos : 0 < r := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hΛ_quad : ∀ t : Vec n, euclidNorm t ≤ r →
      ((1 - η) / 2) * quadForm C t ≤ Real.log (∫ x, Real.exp (dot t x) * ρ x) := by
    intro t ht
    have hBr : B * r ≤ 1 := by
      have h1 : r ≤ 1 / B := min_le_left _ _
      have h2 : r * B ≤ 1 := (le_div_iff₀ hB_pos).mp h1
      linarith
    have hBt_le1 : B * euclidNorm t ≤ 1 :=
      (mul_le_mul_of_nonneg_left ht hB_pos.le).trans hBr
    have hterm1 : B * euclidNorm t / 6 ≤ η / 4 := by
      have h1 : r ≤ 3 * η / (2 * B) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : B * r ≤ 3 * η / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * B)).mp h1
        linarith
      nlinarith [mul_le_mul_of_nonneg_left ht hB_pos.le]
    have hterm2 : B ^ 2 * euclidNormSq t / 8 ≤ η / 4 := by
      have h1 : r ≤ Real.sqrt (2 * η) / B := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : B * r ≤ Real.sqrt (2 * η) := by
        have := (le_div_iff₀ hB_pos).mp h1
        linarith
      have h3 : (B * euclidNorm t) ^ 2 ≤ 2 * η := by
        calc (B * euclidNorm t) ^ 2 ≤ (B * r) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hB_pos.le (euclidNorm_nonneg t))
                (mul_le_mul_of_nonneg_left ht hB_pos.le) 2
          _ ≤ Real.sqrt (2 * η) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hB_pos.le hr_pos.le) h2 2
          _ = 2 * η := Real.sq_sqrt (by positivity)
      rw [mul_pow, euclidNorm_sq] at h3
      linarith
    -- Integrate `1 + (t·x) + (t·x)^2/2 - |t·x|^3/6 ≤ exp(t·x)` against `ρ`.
    have hint_poly : Integrable (fun x =>
        (1 + dot t x + (dot t x) ^ 2 / 2 - |dot t x| ^ 3 / 6) * ρ x) volume :=
      hρ_int_cont _ ((((continuous_const.add (continuous_dot_right t)).add
        (((continuous_dot_right t).pow 2).div_const 2)).sub
        ((((continuous_dot_right t).abs).pow 3).div_const 6)))
    have hM_ge : ∫ x, (1 + dot t x + (dot t x) ^ 2 / 2 - |dot t x| ^ 3 / 6) * ρ x ≤
        ∫ x, Real.exp (dot t x) * ρ x :=
      integral_mono hint_poly (hρ_int_cont _ (Real.continuous_exp.comp (continuous_dot_right t))) fun x =>
        mul_le_mul_of_nonneg_right (exp_ge_quadratic_sub_cube (dot t x)) (hlogc.nonneg x)
    have hmean_dot : (∫ x, dot t x * ρ x) = 0 := by
      have heq : (fun x => dot t x * ρ x) = fun x => ∑ i : Fin n, t i * (x i * ρ x) := by
        funext x; simp only [dot, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [heq, integral_finsetSum _ fun i _ => (hρ_int_cont _ (continuous_apply i)).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul]
      have hi : (∫ x, x i * ρ x) = 0 := congrFun hmean i
      rw [hi, mul_zero]
    have hcube_le : (∫ x, |dot t x| ^ 3 * ρ x) ≤ B * euclidNorm t * quadForm C t := by
      rw [← hvar_dot t, ← integral_const_mul]
      refine integral_mono (hρ_int_cont _ ((continuous_dot_right t).abs.pow 3))
        ((hρ_int_cont _ ((continuous_dot_right t).pow 2)).const_mul _) fun x => ?_
      by_cases hx : x ∈ K
      · have habs : |dot t x| ≤ B * euclidNorm t := by
          calc |dot t x| ≤ euclidNorm t * euclidNorm x := abs_dot_le t x
            _ ≤ euclidNorm t * B := mul_le_mul_of_nonneg_left (hK_euclid x hx) (euclidNorm_nonneg t)
            _ = B * euclidNorm t := mul_comm _ _
        have h3 : |dot t x| ^ 3 ≤ B * euclidNorm t * (dot t x) ^ 2 := by
          calc |dot t x| ^ 3 = |dot t x| * |dot t x| ^ 2 := by ring
            _ = |dot t x| * (dot t x) ^ 2 := by rw [sq_abs]
            _ ≤ B * euclidNorm t * (dot t x) ^ 2 :=
                mul_le_mul_of_nonneg_right habs (sq_nonneg _)
        have hnn := hlogc.nonneg x
        nlinarith
      · rw [hρ.offBody x hx, mul_zero, mul_zero, mul_zero]
    have hq_le_B : quadForm C t ≤ B ^ 2 * euclidNormSq t := by
      rw [← hvar_dot t]
      have h1 : (∫ x, (dot t x) ^ 2 * ρ x) ≤ ∫ x, (B ^ 2 * euclidNormSq t) * ρ x := by
        refine integral_mono (hρ_int_cont _ ((continuous_dot_right t).pow 2))
          (hlogc.law.integrable.const_mul _) fun x => ?_
        by_cases hx : x ∈ K
        · have hsq : (dot t x) ^ 2 ≤ B ^ 2 * euclidNormSq t := by
            calc (dot t x) ^ 2 ≤ euclidNormSq t * euclidNormSq x := dot_sq_le_mul t x
              _ ≤ euclidNormSq t * B ^ 2 := by
                  refine mul_le_mul_of_nonneg_left ?_ (euclidNormSq_nonneg t)
                  rw [← euclidNorm_sq]; exact pow_le_pow_left₀ (euclidNorm_nonneg x) (hK_euclid x hx) 2
              _ = B ^ 2 * euclidNormSq t := mul_comm _ _
          exact mul_le_mul_of_nonneg_right hsq (hlogc.nonneg x)
        · rw [hρ.offBody x hx, mul_zero, mul_zero]
      rwa [integral_const_mul, hρ.mass, mul_one] at h1
    have hsplit : (∫ x, (1 + dot t x + (dot t x) ^ 2 / 2 - |dot t x| ^ 3 / 6) * ρ x) =
        1 + quadForm C t / 2 - (∫ x, |dot t x| ^ 3 * ρ x) / 6 := by
      have h1 : Integrable (fun x => ρ x + dot t x * ρ x) volume :=
        hlogc.law.integrable.add (hρ_int_cont _ (continuous_dot_right t))
      have h2 : Integrable (fun x => (dot t x) ^ 2 * ρ x / 2) volume :=
        (hρ_int_cont _ ((continuous_dot_right t).pow 2)).div_const 2
      have h12 : Integrable (fun x => (ρ x + dot t x * ρ x) + (dot t x) ^ 2 * ρ x / 2) volume :=
        h1.add h2
      have h3 : Integrable (fun x => |dot t x| ^ 3 * ρ x / 6) volume :=
        (hρ_int_cont _ ((continuous_dot_right t).abs.pow 3)).div_const 6
      have heq : (fun x => (1 + dot t x + (dot t x) ^ 2 / 2 - |dot t x| ^ 3 / 6) * ρ x) =
          fun x => ((ρ x + dot t x * ρ x) + (dot t x) ^ 2 * ρ x / 2) - |dot t x| ^ 3 * ρ x / 6 := by
        funext x; ring
      rw [heq, integral_sub h12 h3, integral_add h1 h2,
        integral_add hlogc.law.integrable (hρ_int_cont _ (continuous_dot_right t)),
        integral_div, integral_div, hρ.mass, hmean_dot, hvar_dot t]
      ring
    set s : ℝ := (1 / 2 - B * euclidNorm t / 6) * quadForm C t
    have hq_nn : 0 ≤ quadForm C t := quadForm_nonneg_of_posSemidef hC_pos.posSemidef t
    have hs_nn : 0 ≤ s := mul_nonneg (by linarith) hq_nn
    have h1s_le : 1 + s ≤ ∫ x, Real.exp (dot t x) * ρ x := by
      rw [hsplit] at hM_ge
      dsimp [s]
      linarith
    have hlog_ge : s - s ^ 2 / 2 ≤ Real.log (∫ x, Real.exp (dot t x) * ρ x) :=
      (log_one_add_ge_sub_sq hs_nn).trans (Real.log_le_log (by linarith) h1s_le)
    have hs_sq_le : s ^ 2 / 2 ≤ (B ^ 2 * euclidNormSq t / 8) * quadForm C t := by
      have hs_le_half : s ≤ quadForm C t / 2 := by
        dsimp [s]; nlinarith [mul_nonneg hB_pos.le (euclidNorm_nonneg t)]
      calc s ^ 2 / 2 ≤ (quadForm C t / 2) ^ 2 / 2 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hs_nn hs_le_half 2) (by norm_num)
        _ = (quadForm C t / 8) * quadForm C t := by ring
        _ ≤ (B ^ 2 * euclidNormSq t / 8) * quadForm C t :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_le_B (by norm_num)) hq_nn
    have hcoeff : ((1 - η) / 2) * quadForm C t ≤ s - s ^ 2 / 2 := by
      have h1 : ((1 - η) / 2) * quadForm C t ≤
          (1 / 2 - B * euclidNorm t / 6) * quadForm C t - (B ^ 2 * euclidNormSq t / 8) * quadForm C t := by
        nlinarith
      have hs_eq : s = (1 / 2 - B * euclidNorm t / 6) * quadForm C t := rfl
      linarith
    exact hcoeff.trans hlog_ge
  -- Choose `δ₀ > 0` for the exterior region `euclidNorm t > r`.
  set δ₀ : ℝ := ((1 - η) / 2) * c₀ * r / (euclidNorm v + 1)
  have hδ₀_pos : 0 < δ₀ := div_pos (mul_pos (mul_pos (half_pos h1mη) hc₀) hr_pos)
    (by linarith [euclidNorm_nonneg v])
  refine ⟨δ₀, hδ₀_pos, fun δ hδ t => ?_⟩
  by_cases ht : euclidNorm t ≤ r
  · -- Interior region: complete the square in `t`.
    have hΛ := hΛ_quad t ht
    set z : Vec n := δ • v
    set w : Vec n := (1 - η)⁻¹ • (C⁻¹.mulVec z)
    have hsq_nn : 0 ≤ ((1 - η) / 2) * quadForm C (t - w) :=
      mul_nonneg (by positivity) (quadForm_nonneg_of_posSemidef hC_pos.posSemidef _)
    have hCw : C.mulVec w = (1 - η)⁻¹ • z := by
      simp only [w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCCinv, Matrix.one_mulVec]
    have hqw : quadForm C w = (1 - η)⁻¹ ^ 2 * quadForm C⁻¹ z := by
      simp only [quadForm, hCw, dot_smul_left, dot_smul_right, w, dot_comm (C⁻¹.mulVec z) z]
      ring
    have hdot_tw : dot (C.mulVec t) w = (1 - η)⁻¹ * dot t z := by
      rw [dot_mulVec_transpose, hC_symm, dot_comm, hCw, dot_smul_left, dot_comm]
    rw [quadForm_symm_sub hC_symm, hdot_tw, hqw] at hsq_nn
    have hcs_z : dot t z - ((1 - η) / 2) * quadForm C t ≤
        (1 / 2 : ℝ) * (1 - η)⁻¹ * quadForm C⁻¹ z := by
      have h1 : ((1 - η) / 2) * (2 * ((1 - η)⁻¹ * dot t z)) = dot t z := by
        field_simp [h1mη.ne']
      have h2 : ((1 - η) / 2) * ((1 - η)⁻¹ ^ 2 * quadForm C⁻¹ z) =
          (1 / 2 : ℝ) * (1 - η)⁻¹ * quadForm C⁻¹ z := by
        field_simp [h1mη.ne']
      linarith
    have hqz : quadForm C⁻¹ z = δ ^ 2 * qv := quadForm_smul C⁻¹ δ v
    rw [hqz] at hcs_z
    have hfin : (1 / 2 : ℝ) * (1 - η)⁻¹ * (δ ^ 2 * qv) ≤ (1 / 2 : ℝ) * δ ^ 2 * (qv + ε) := by
      have : (1 / 2 : ℝ) * (1 - η)⁻¹ * (δ ^ 2 * qv) = (1 / 2 : ℝ) * δ ^ 2 * ((1 - η)⁻¹ * qv) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hη_bound (by positivity)
    linarith
  · -- Exterior region: ray superlinearity `Λ(t) ≥ (|t|/r) Λ((r/|t|) t) ≥ ((1-η)/2) c₀ r |t|`.
    push Not at ht
    have ht_pos : 0 < euclidNorm t := lt_trans hr_pos ht
    set s : ℝ := euclidNorm t / r
    have hs_ge1 : 1 ≤ s := (one_le_div hr_pos).mpr ht.le
    set u : Vec n := s⁻¹ • t
    have hu_norm : euclidNorm u = r := by
      rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_eq_div,
        div_eq_iff (by linarith : s ≠ 0)]
      dsimp [s]; field_simp [hr_pos.ne']
    have ht_eq : t = s • u := by
      simp [u, smul_smul, mul_inv_cancel₀ (by linarith : s ≠ 0)]
    have hΛu : ((1 - η) / 2) * (c₀ * r ^ 2) ≤ Real.log (∫ x, Real.exp (dot u x) * ρ x) := by
      have h1 := hΛ_quad u (le_of_eq hu_norm)
      have h2 := hC_low u
      rw [← euclidNorm_sq, hu_norm] at h2
      nlinarith
    have hΛt : ((1 - η) / 2) * c₀ * r * euclidNorm t ≤ Real.log (∫ x, Real.exp (dot t x) * ρ x) := by
      have hray := hΛ_ray s hs_ge1 u
      rw [← ht_eq] at hray
      have hmul : s * (((1 - η) / 2) * (c₀ * r ^ 2)) = ((1 - η) / 2) * c₀ * r * euclidNorm t := by
        dsimp [s]; field_simp [hr_pos.ne']
      linarith [mul_le_mul_of_nonneg_left hΛu (by linarith : 0 ≤ s)]
    have hdot_le : dot t (δ • v) ≤ ((1 - η) / 2) * c₀ * r * euclidNorm t := by
      have h1 : dot t (δ • v) ≤ euclidNorm t * (|δ| * euclidNorm v) := by
        calc dot t (δ • v) ≤ euclidNorm t * euclidNorm (δ • v) := dot_le_euclidNorm_mul _ _
          _ = euclidNorm t * (|δ| * euclidNorm v) := by rw [euclidNorm_smul]
      have h2 : |δ| * euclidNorm v ≤ ((1 - η) / 2) * c₀ * r := by
        have h3 : δ₀ * (euclidNorm v + 1) = ((1 - η) / 2) * c₀ * r :=
          div_mul_cancel₀ _ (by linarith [euclidNorm_nonneg v])
        nlinarith [euclidNorm_nonneg v]
      nlinarith [euclidNorm_nonneg t]
    have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * δ ^ 2 * (qv + ε) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) (by linarith)
    linarith

/-! ## Section 5: Support Function, Opposite Translations, and Removed Shell Bound -/

def supportFn {n : ℕ} (K : Set (Vec n)) (u : Vec n) : ℝ :=
  sSup ((fun x => dot u x) '' K)

private theorem supportFn_bddAbove {n : ℕ} {K : Set (Vec n)} (hK : IsCompact K) (u : Vec n) :
    BddAbove ((fun x => dot u x) '' K) :=
  (hK.image (continuous_dot_right u)).bddAbove

private theorem dot_le_supportFn {n : ℕ} {K : Set (Vec n)} (hK : IsCompact K) (u : Vec n)
    {x : Vec n} (hx : x ∈ K) : dot u x ≤ supportFn K u :=
  le_csSup (supportFn_bddAbove hK u) ⟨x, hx, rfl⟩

private theorem supportFn_le_of_forall {n : ℕ} {K : Set (Vec n)} (hK_ne : K.Nonempty) (u : Vec n)
    {c : ℝ} (hc : ∀ x ∈ K, dot u x ≤ c) : supportFn K u ≤ c :=
  csSup_le (hK_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hc x hx)

private theorem supportFn_continuous {n : ℕ} {K : Set (Vec n)} (hK : IsCompact K)
    (hK_ne : K.Nonempty) : Continuous (supportFn K) := by
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  set B : ℝ := Real.sqrt n * max M 0 + 1
  have hK_euclid : ∀ x ∈ K, euclidNorm x ≤ B := fun x hx => by
    have hnx : ‖x‖ ≤ max M 0 := (hM x hx).trans (le_max_left M 0)
    have h1 : euclidNorm x ≤ Real.sqrt n * ‖x‖ := by
      rw [euclidNorm, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact Real.sqrt_le_sqrt (euclidNormSq_le_mul_norm_sq x)
    linarith [mul_le_mul_of_nonneg_left hnx (Real.sqrt_nonneg n)]
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (B * (Real.sqrt n + 1)), by positivity, fun w hw => ?_⟩
  have hdiff_norm : euclidNorm (w - u) ≤ Real.sqrt n * ‖w - u‖ := by
    rw [euclidNorm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact Real.sqrt_le_sqrt (euclidNormSq_le_mul_norm_sq _)
  have hBdiff : B * euclidNorm (w - u) < ε := by
    rw [dist_eq_norm] at hw
    have h1 : B * euclidNorm (w - u) ≤ B * (Real.sqrt n + 1) * ‖w - u‖ := by
      have hB : 0 < B := by positivity
      nlinarith [norm_nonneg (w - u)]
    have h2 : B * (Real.sqrt n + 1) * (ε / (B * (Real.sqrt n + 1))) = ε :=
      mul_div_cancel₀ ε (by positivity)
    have h3 : B * (Real.sqrt n + 1) * ‖w - u‖ < B * (Real.sqrt n + 1) * (ε / (B * (Real.sqrt n + 1))) :=
      mul_lt_mul_of_pos_left hw (by positivity)
    linarith
  rw [Real.dist_eq, abs_lt]
  have hle1 : supportFn K w - supportFn K u ≤ B * euclidNorm (w - u) := by
    have : supportFn K w ≤ supportFn K u + B * euclidNorm (w - u) := by
      refine supportFn_le_of_forall hK_ne w fun x hx => ?_
      have hdot : dot w x - dot u x = dot (w - u) x := (dot_sub_left w u x).symm
      have hbound : dot (w - u) x ≤ euclidNorm (w - u) * B :=
        (dot_le_euclidNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (hK_euclid x hx) (euclidNorm_nonneg _))
      linarith [dot_le_supportFn hK u hx]
    linarith
  have hle2 : supportFn K u - supportFn K w ≤ B * euclidNorm (w - u) := by
    have : supportFn K u ≤ supportFn K w + B * euclidNorm (w - u) := by
      refine supportFn_le_of_forall hK_ne u fun x hx => ?_
      have hdot : dot u x - dot w x = dot (u - w) x := (dot_sub_left u w x).symm
      have hbound : dot (u - w) x ≤ euclidNorm (w - u) * B := by
        rw [← euclidNorm_sub_comm u w]
        exact (dot_le_euclidNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (hK_euclid x hx) (euclidNorm_nonneg _))
      linarith [dot_le_supportFn hK w hx]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Bipolar characterization of a convex body `K`: `x ∈ K ↔ ∀ u, |u|=1 → u·x ≤ h_K(u)`. -/
private theorem mem_iff_forall_dot_le_supportFn {n : ℕ} {K : Set (Vec n)} (hK : IsConvexBody K)
    (x : Vec n) :
    x ∈ K ↔ ∀ u : Vec n, euclidNorm u = 1 → dot u x ≤ supportFn K u := by
  constructor
  · intro hx u _; exact dot_le_supportFn hK.1 u hx
  · intro hle
    by_contra hx
    obtain ⟨f, c, hfc, hcx⟩ := geometric_hahn_banach_closed_point hK.2.1 hK.1.isClosed hx
    let w : Vec n := fun i => f (Pi.single i 1)
    have hf_eq : ∀ y : Vec n, f y = dot w y := fun y => by
      have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy, map_sum]
      simp only [dot, w]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hw_ne : w ≠ 0 := by
      intro h0
      obtain ⟨x₀, hx₀⟩ := hK.2.2
      have h1 := hfc x₀ (interior_subset hx₀)
      rw [hf_eq x₀, h0, show dot (0 : Vec n) x₀ = 0 by simp [dot]] at h1
      rw [hf_eq x, h0, show dot (0 : Vec n) x = 0 by simp [dot]] at hcx
      linarith
    have hwn : 0 < euclidNorm w := euclidNorm_pos.mpr hw_ne
    set u : Vec n := (euclidNorm w)⁻¹ • w
    have hu_unit : euclidNorm u = 1 := by
      rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
    have hsup_le : supportFn K u ≤ c / euclidNorm w := by
      refine supportFn_le_of_forall ⟨hK.2.2.choose, interior_subset hK.2.2.choose_spec⟩ u fun y hy => ?_
      rw [dot_smul_left, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hf_eq y ▸ (hfc y hy).le) hwn.le
    have hdot_gt : c / euclidNorm w < dot u x := by
      rw [dot_smul_left, inv_mul_eq_div]
      exact div_lt_div_of_pos_right (hf_eq x ▸ hcx) hwn
    linarith [hle u hu_unit]

/-- Centered case of Lemma 2.1 (`mean ρ = 0`). -/
private theorem lem_2_1_centered
    (hlsx : LiuSunXiongInput) (hbdy : ConvexBoundaryGeometry)
    {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (hmean : LogConcaveEntropy278.Affine.mean ρ = 0)
    (v : Vec n) :
    let B := hbdy.data hn hρ.body
    let C := LogConcaveEntropy278.Affine.cov ρ
    (∫ x, (dot (B.ν x) v) ^ 2 / dot (B.ν x) x * tiltedExt P b Z x ∂B.dS) ≤
      quadForm (C⁻¹ - P) v := by
  set B := hbdy.data hn hρ.body
  set C := LogConcaveEntropy278.Affine.cov ρ
  have hlogc : LogConcaveDensity ρ := isTiltedBodyDensity_logConcave hρ
  have h0_int : (0 : Vec n) ∈ interior K := zero_mem_interior_of_mean_zero hρ hmean
  have hK_meas : MeasurableSet K := hρ.body.1.isClosed.measurableSet
  have hK_ne : K.Nonempty := ⟨0, interior_subset h0_int⟩
  have hP_symm : P.transpose = P := hρ.psd.isHermitian
  -- Inner Euclidean ball `B(0, r_in) ⊆ K`.
  obtain ⟨r0, hr0, hball0⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0_int)
  set r_in : ℝ := r0 / 2
  have hr_in : 0 < r_in := half_pos hr0
  have hball_in : {x : Vec n | euclidNorm x ≤ r_in} ⊆ K := fun x hx => by
    apply interior_subset
    apply hball0
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt ((norm_le_euclidNorm x).trans hx) (by dsimp [r_in]; linarith)
  have hh_ge : ∀ u : Vec n, euclidNorm u = 1 → r_in ≤ supportFn K u := fun u hu => by
    have hmem : r_in • u ∈ K := hball_in (by
      change euclidNorm (r_in • u) ≤ r_in
      rw [euclidNorm_smul, abs_of_pos hr_in, hu, mul_one])
    have hdot : dot u (r_in • u) = r_in := by
      rw [dot_smul_right, dot_self, ← euclidNorm_sq, hu]; ring
    linarith [dot_le_supportFn hρ.body.1 u hmem]
  have hh_cont : Continuous (supportFn K) := supportFn_continuous hρ.body.1 hK_ne
  -- Step A: `optLogInt P K = Real.log Z`.
  have hopt_K : optLogInt P K = Real.log Z := by
    have hbdd_K : BddBelow (Set.range fun ξ : Vec n =>
        Real.log (∫ x in K, Real.exp (-(quadForm P x) / 2 - dot ξ x))) :=
      bddBelow_optLogInt hρ.body.1 hr_in hball_in
    have hrewrite : ∀ ξ : Vec n,
        (∫ x in K, Real.exp (-(quadForm P x) / 2 - dot ξ x)) =
          Z * ∫ x, Real.exp (dot (b - ξ) x) * ρ x := fun ξ => by
      rw [← integral_const_mul, ← integral_indicator hK_meas]
      congr 1; funext x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, hρ.onBody x hx, tiltedExt]
        have hcancel : Z * (Real.exp (dot (b - ξ) x) * (Z⁻¹ * Real.exp (-(quadForm P x) / 2 - dot b x))) =
            Real.exp (dot (b - ξ) x) * ((Z * Z⁻¹) * Real.exp (-(quadForm P x) / 2 - dot b x)) := by ring
        rw [hcancel, mul_inv_cancel₀ hρ.posZ.ne', one_mul, ← Real.exp_add]
        congr 1; rw [dot_sub_left]; ring
      · rw [Set.indicator_of_notMem hx, hρ.offBody x hx, mul_zero, mul_zero]
    apply le_antisymm
    · refine (ciInf_le hbdd_K b).trans ?_
      rw [hrewrite b]
      have h0 : (fun x : Vec n => Real.exp (dot (b - b) x) * ρ x) = ρ := by
        funext x; simp [dot]
      rw [h0, hρ.mass, mul_one]
    · refine le_ciInf fun ξ => ?_
      rw [hrewrite ξ]
      have hρ_int_cont : ∀ (f : Vec n → ℝ), Continuous f → Integrable (fun x => f x * ρ x) volume := by
        intro f hf
        have heq : (fun x => f x * ρ x) = K.indicator (fun x => f x * tiltedExt P b Z x) := by
          funext x
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx, hρ.onBody x hx]
          · rw [Set.indicator_of_notMem hx, hρ.offBody x hx, mul_zero]
        rw [heq, integrable_indicator_iff hK_meas]
        exact (hf.mul (tiltedExt_continuous P b Z)).continuousOn.integrableOn_compact hρ.body.1
      have hge1 : 1 ≤ ∫ x, Real.exp (dot (b - ξ) x) * ρ x := by
        have h1 := integral_mono (hρ_int_cont (fun x => 1 + dot (b - ξ) x)
            (continuous_const.add (continuous_dot_right (b - ξ))))
          (hρ_int_cont (fun x => Real.exp (dot (b - ξ) x))
            (Real.continuous_exp.comp (continuous_dot_right (b - ξ)))) fun x =>
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (dot (b - ξ) x)]) (hlogc.nonneg x)
        have hmean_dot : (∫ x, dot (b - ξ) x * ρ x) = 0 := by
          have heq : (fun x => dot (b - ξ) x * ρ x) = fun x => ∑ i : Fin n, (b - ξ) i * (x i * ρ x) := by
            funext x; simp only [dot, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [heq, integral_finsetSum _ fun i _ => (hρ_int_cont _ (continuous_apply i)).const_mul _]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [integral_const_mul, show (∫ x, x i * ρ x) = 0 from congrFun hmean i, mul_zero]
        have heq : (fun x => (1 + dot (b - ξ) x) * ρ x) = fun x => ρ x + dot (b - ξ) x * ρ x := by
          funext x; ring
        rw [heq, integral_add hlogc.law.integrable (hρ_int_cont _ (continuous_dot_right (b - ξ))),
          hρ.mass, hmean_dot, add_zero] at h1
        exact h1
      exact Real.log_le_log hρ.posZ (by nlinarith [hρ.posZ])
  -- Step B: Exact formula for shifted body `K_shift z = {y | y + z ∈ K}`.
  let Kshift : Vec n → Set (Vec n) := fun z => {y : Vec n | y + z ∈ K}
  have hshift_formula : ∀ (z ξ : Vec n),
      let t := b + P.mulVec z - ξ
      Real.log (∫ y in Kshift z, Real.exp (-(quadForm P y) / 2 - dot ξ y)) =
        Real.log Z + dot b z + quadForm P z / 2 -
          (dot t z - Real.log (∫ x, Real.exp (dot t x) * ρ x)) := by
    intro z ξ
    set t := b + P.mulVec z - ξ
    have hKshift_meas : MeasurableSet (Kshift z) :=
      (continuous_id.add continuous_const).measurable hK_meas
    have hint_eq : (∫ y in Kshift z, Real.exp (-(quadForm P y) / 2 - dot ξ y)) =
        Z * Real.exp (dot b z + quadForm P z / 2 - dot t z) *
          (∫ x, Real.exp (dot t x) * ρ x) := by
      rw [← integral_indicator hKshift_meas]
      have htrans : (∫ y, (Kshift z).indicator (fun y => Real.exp (-(quadForm P y) / 2 - dot ξ y)) y) =
          ∫ x, K.indicator (fun x => Real.exp (-(quadForm P (x - z)) / 2 - dot ξ (x - z))) x := by
        rw [← integral_add_right_eq_self _ (-z)]
        congr 1; funext x
        have hmem : x + -z ∈ Kshift z ↔ x ∈ K := by simp [Kshift]
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx, ← sub_eq_add_neg]
        · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
      rw [htrans, ← integral_const_mul]
      congr 1; funext x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, hρ.onBody x hx, tiltedExt]
        have hcancel : Z * Real.exp (dot b z + quadForm P z / 2 - dot t z) *
            (Real.exp (dot t x) * (Z⁻¹ * Real.exp (-(quadForm P x) / 2 - dot b x))) =
            Real.exp (dot b z + quadForm P z / 2 - dot t z + dot t x - quadForm P x / 2 - dot b x) := by
          have : Z * Real.exp (dot b z + quadForm P z / 2 - dot t z) *
              (Real.exp (dot t x) * (Z⁻¹ * Real.exp (-(quadForm P x) / 2 - dot b x))) =
              (Z * Z⁻¹) * (Real.exp (dot b z + quadForm P z / 2 - dot t z) *
                Real.exp (dot t x) * Real.exp (-(quadForm P x) / 2 - dot b x)) := by ring
          rw [this, mul_inv_cancel₀ hρ.posZ.ne', one_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        rw [hcancel]
        congr 1
        rw [quadForm_symm_sub hP_symm x z]
        have h1 : dot ξ (x - z) = dot ξ x - dot ξ z := by
          rw [dot_comm, dot_sub_left, dot_comm x, dot_comm z]
        have h2 : dot t z = dot b z + quadForm P z - dot ξ z := by
          simp only [t, dot_sub_left, dot_add_left, quadForm, dot_comm z (P.mulVec z)]
        have h3 : dot t x = dot b x + dot (P.mulVec x) z - dot ξ x := by
          simp only [t, dot_sub_left, dot_add_left]
          have : dot (P.mulVec z) x = dot (P.mulVec x) z := by
            rw [dot_mulVec_transpose, hP_symm, dot_comm]
          rw [this]
        rw [h1, h2, h3]
        ring
      · rw [Set.indicator_of_notMem hx, hρ.offBody x hx, mul_zero, mul_zero]
    -- Show the MGF integral is positive so `log_mul` applies.
    have hM_pos : 0 < ∫ x, Real.exp (dot t x) * ρ x := by
      have hρ_int_cont : ∀ (f : Vec n → ℝ), Continuous f → Integrable (fun x => f x * ρ x) volume := by
        intro f hf
        have heq : (fun x => f x * ρ x) = K.indicator (fun x => f x * tiltedExt P b Z x) := by
          funext x
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx, hρ.onBody x hx]
          · rw [Set.indicator_of_notMem hx, hρ.offBody x hx, mul_zero]
        rw [heq, integrable_indicator_iff hK_meas]
        exact (hf.mul (tiltedExt_continuous P b Z)).continuousOn.integrableOn_compact hρ.body.1
      have h1 := integral_mono (hρ_int_cont (fun x => 1 + dot t x)
          (continuous_const.add (continuous_dot_right t)))
        (hρ_int_cont (fun x => Real.exp (dot t x)) (Real.continuous_exp.comp (continuous_dot_right t))) fun x =>
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (dot t x)]) (hlogc.nonneg x)
      have hmean_dot : (∫ x, dot t x * ρ x) = 0 := by
        have heq : (fun x => dot t x * ρ x) = fun x => ∑ i : Fin n, t i * (x i * ρ x) := by
          funext x; simp only [dot, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [heq, integral_finsetSum _ fun i _ => (hρ_int_cont _ (continuous_apply i)).const_mul _]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_const_mul, show (∫ x, x i * ρ x) = 0 from congrFun hmean i, mul_zero]
      have heq : (fun x => (1 + dot t x) * ρ x) = fun x => ρ x + dot t x * ρ x := by funext x; ring
      rw [heq, integral_add hlogc.law.integrable (hρ_int_cont _ (continuous_dot_right t)),
        hρ.mass, hmean_dot, add_zero] at h1
      linarith
    rw [hint_eq, Real.log_mul (mul_pos hρ.posZ (Real.exp_pos _)).ne' hM_pos.ne',
      Real.log_mul hρ.posZ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  -- Step C: Show `∫ x, ... ∂B.dS ≤ quadForm (C⁻¹ - P) v + ε` for every `ε > 0`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ₀, hδ₀, hcgf⟩ := cgf_dual_upper_bound hn hρ hmean v hε
  -- For `0 < δ < δ₁`, set up `g_plus, g_minus, g_δ` and `D_δ = supportBody g_δ`.
  set δ₁ : ℝ := min δ₀ (r_in / (2 * (euclidNorm v + 1)))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀ (div_pos hr_in (by linarith [euclidNorm_nonneg v]))
  have hq_diff : quadForm (C⁻¹ - P) v = quadForm C⁻¹ v - quadForm P v := by
    simp only [quadForm, Matrix.sub_mulVec]
    rw [dot_comm, dot_sub_left, dot_comm (C⁻¹.mulVec v), dot_comm (P.mulVec v)]
  -- Good set `G = {x | |ν x| = 1 ∧ h_K(ν x) ≤ ν x · x}` (measurable and full `B.dS`-measure).
  let G : Set (Vec n) := {x : Vec n | euclidNorm (B.ν x) = 1 ∧ supportFn K (B.ν x) ≤ dot (B.ν x) x}
  have hG_meas : MeasurableSet G := by
    have h1 : Measurable (fun x => euclidNorm (B.ν x)) := continuous_euclidNorm.measurable.comp B.measNu
    have h2 : Measurable (fun x => supportFn K (B.ν x)) := hh_cont.measurable.comp B.measNu
    have h3 : Measurable (fun x => dot (B.ν x) x) := by
      unfold dot
      refine Finset.measurable_sum _ fun i _ => ?_
      exact ((continuous_apply i).measurable.comp B.measNu).mul (continuous_apply i).measurable
    exact (measurableSet_eq_fun h1 measurable_const).inter (measurableSet_le h2 h3)
  have hG_ae : ∀ᵐ x ∂B.dS, x ∈ G := by
    filter_upwards [B.aeUnit, B.aeSupporting] with x hx1 hx2
    exact ⟨hx1, supportFn_le_of_forall hK_ne (B.ν x) hx2⟩
  have hfront_ae : ∀ᵐ x ∂B.dS, x ∈ frontier K := by
    rw [ae_iff]; exact B.supportFrontier
  let rδ : ℝ → Vec n → ℝ := fun δ x =>
    if x ∈ G then
      Real.sqrt (max 0 (1 - δ ^ 2 * (dot (B.ν x) v) ^ 2 / (dot (B.ν x) x) ^ 2))
    else 1
  -- For every `δ ∈ (0, δ₁)`, prove the radial-shell integral bound `≤ quadForm (C⁻¹ - P) v + ε`.
  have hshell_bound : ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      (2 / δ ^ 2) * ∫ x, dot (B.ν x) x *
        (∫ r in Set.Ioc (rδ δ x) 1, tiltedExt P b Z (r • x) * r ^ (n - 1)) ∂B.dS ≤
        quadForm (C⁻¹ - P) v + ε := by
    intro δ hδ_pos hδ_lt
    have hδ_lt0 : |δ| < δ₀ := by rw [abs_of_pos hδ_pos]; exact lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδv_lt : δ * euclidNorm v < r_in / 2 := by
      have h1 : δ < r_in / (2 * (euclidNorm v + 1)) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
      have h2 : δ * (euclidNorm v + 1) < r_in / 2 := by
        have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (euclidNorm v + 1) by linarith [euclidNorm_nonneg v])).mp h1
        linarith
      nlinarith [euclidNorm_nonneg v]
    let gPlus : Vec n → ℝ := fun u => Real.log (supportFn K u - δ * dot u v)
    let gMinus : Vec n → ℝ := fun u => Real.log (supportFn K u + δ * dot u v)
    let gMid : Vec n → ℝ := fun u => (1 / 2 : ℝ) * gPlus u + (1 / 2 : ℝ) * gMinus u
    let Dδ : Set (Vec n) := supportBody gMid
    have hpos_pm : ∀ u : Vec n, euclidNorm u = 1 →
        r_in / 2 < supportFn K u - δ * dot u v ∧ r_in / 2 < supportFn K u + δ * dot u v := by
      intro u hu
      have hhu : r_in ≤ supportFn K u := hh_ge u hu
      have hdot : |dot u v| ≤ euclidNorm v := by
        simpa [hu] using abs_dot_le u v
      have hmul : δ * |dot u v| < r_in / 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdot hδ_pos.le) hδv_lt
      have habs := abs_le.mp (le_refl |dot u v|)
      constructor <;> nlinarith [abs_le.mp hdot]
    have hgP_cont : ContinuousOn gPlus {u : Vec n | euclidNorm u = 1} := by
      refine ContinuousOn.log (hh_cont.continuousOn.sub
        (continuousOn_const.mul (continuous_dot_left v).continuousOn)) fun u hu => ?_
      linarith [(hpos_pm u hu).1]
    have hgM_cont : ContinuousOn gMinus {u : Vec n | euclidNorm u = 1} := by
      refine ContinuousOn.log (hh_cont.continuousOn.add
        (continuousOn_const.mul (continuous_dot_left v).continuousOn)) fun u hu => ?_
      linarith [(hpos_pm u hu).2]
    have hexp_mid : ∀ u : Vec n, euclidNorm u = 1 →
        Real.exp (gMid u) = Real.sqrt (supportFn K u ^ 2 - δ ^ 2 * (dot u v) ^ 2) := by
      intro u hu
      have hp1 : 0 < supportFn K u - δ * dot u v := lt_trans (half_pos hr_in) (hpos_pm u hu).1
      have hp2 : 0 < supportFn K u + δ * dot u v := lt_trans (half_pos hr_in) (hpos_pm u hu).2
      dsimp only [gMid, gPlus, gMinus]
      rw [Real.exp_add, show (1 / 2 : ℝ) * Real.log (supportFn K u - δ * dot u v) =
            Real.log (supportFn K u - δ * dot u v) * (1 / 2 : ℝ) by ring,
          show (1 / 2 : ℝ) * Real.log (supportFn K u + δ * dot u v) =
            Real.log (supportFn K u + δ * dot u v) * (1 / 2 : ℝ) by ring,
          ← Real.rpow_def_of_pos hp1, ← Real.rpow_def_of_pos hp2,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hp1.le]
      congr 1; ring
    -- Identify `supportBody gPlus = Kshift (δ • v)` and `supportBody gMinus = Kshift (-(δ • v))`.
    have hbody_P : supportBody gPlus = Kshift (δ • v) := by
      ext y
      simp only [supportBody, Kshift, Set.mem_ofPred_eq, mem_iff_forall_dot_le_supportFn hρ.body]
      refine forall_congr' fun u => forall_congr' fun hu => ?_
      have hp : 0 < supportFn K u - δ * dot u v := lt_trans (half_pos hr_in) (hpos_pm u hu).1
      rw [Real.exp_log hp]
      have hdot : dot u (y + δ • v) = dot u y + δ * dot u v := by
        rw [dot_comm, dot_add_left, dot_smul_left, dot_comm y, dot_comm v]
      rw [hdot]; constructor <;> intro h <;> linarith
    have hbody_M : supportBody gMinus = Kshift (-(δ • v)) := by
      ext y
      simp only [supportBody, Kshift, Set.mem_ofPred_eq, mem_iff_forall_dot_le_supportFn hρ.body]
      refine forall_congr' fun u => forall_congr' fun hu => ?_
      have hp : 0 < supportFn K u + δ * dot u v := lt_trans (half_pos hr_in) (hpos_pm u hu).2
      rw [Real.exp_log hp]
      have hdot : dot u (y + -(δ • v)) = dot u y - δ * dot u v := by
        rw [dot_comm, dot_add_left, ← neg_smul, dot_smul_left, dot_comm y, dot_comm v]; ring
      rw [hdot]; constructor <;> intro h <;> linarith
    -- `Dδ ⊆ K` and `Dδ` contains `B(0, r_in / 2)`.
    have hDδ_sub : Dδ ⊆ K := fun x hx => by
      rw [mem_iff_forall_dot_le_supportFn hρ.body]
      intro u hu
      have h1 := hx u hu
      rw [hexp_mid u hu] at h1
      have h2 : Real.sqrt (supportFn K u ^ 2 - δ ^ 2 * (dot u v) ^ 2) ≤ supportFn K u := by
        calc Real.sqrt (supportFn K u ^ 2 - δ ^ 2 * (dot u v) ^ 2)
            ≤ Real.sqrt (supportFn K u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (δ * dot u v)])
          _ = supportFn K u := Real.sqrt_sq (le_trans hr_in.le (hh_ge u hu))
      exact h1.trans h2
    have hDδ_ball : {x : Vec n | euclidNorm x ≤ r_in / 2} ⊆ Dδ := fun x hx u hu => by
      rw [hexp_mid u hu]
      have hp1 := (hpos_pm u hu).1
      have hp2 := (hpos_pm u hu).2
      have hsq : (r_in / 2) ^ 2 ≤ supportFn K u ^ 2 - δ ^ 2 * (dot u v) ^ 2 := by nlinarith
      calc dot u x ≤ euclidNorm u * euclidNorm x := dot_le_euclidNorm_mul u x
        _ = euclidNorm x := by rw [hu, one_mul]
        _ ≤ r_in / 2 := hx
        _ = Real.sqrt ((r_in / 2) ^ 2) := (Real.sqrt_sq (half_pos hr_in).le).symm
        _ ≤ Real.sqrt (supportFn K u ^ 2 - δ ^ 2 * (dot u v) ^ 2) := Real.sqrt_le_sqrt hsq
    have hDδ_comp : IsCompact Dδ :=
      hρ.body.1.of_isClosed_subset (supportBody_isClosed gMid) hDδ_sub
    -- Lower bound on `optLogInt P Dδ - optLogInt P K` from midpoint concavity + CGF bound.
    have hlow_P : optLogInt P K + δ * dot b v - (1 / 2 : ℝ) * δ ^ 2 * (quadForm (C⁻¹ - P) v + ε) ≤
        optLogInt P (Kshift (δ • v)) := by
      refine le_ciInf fun ξ => ?_
      rw [hshift_formula (δ • v) ξ, hopt_K]
      have hcg := hcgf δ hδ_lt0 (b + P.mulVec (δ • v) - ξ)
      rw [dot_smul_right, quadForm_smul, hq_diff]
      linarith
    have hlow_M : optLogInt P K - δ * dot b v - (1 / 2 : ℝ) * δ ^ 2 * (quadForm (C⁻¹ - P) v + ε) ≤
        optLogInt P (Kshift (-(δ • v))) := by
      refine le_ciInf fun ξ => ?_
      have hneg_eq : -(δ • v) = (-δ) • v := by ext i; simp
      rw [hneg_eq, hshift_formula ((-δ) • v) ξ, hopt_K]
      have hδ_neg : |-δ| < δ₀ := by rwa [abs_neg]
      have hcg := hcgf (-δ) hδ_neg (b + P.mulVec ((-δ) • v) - ξ)
      rw [dot_smul_right, quadForm_smul, hq_diff]
      have : (-δ) ^ 2 = δ ^ 2 := neg_sq δ
      rw [this] at hcg ⊢
      linarith
    have hmid := optLogInt_midpoint_ge hlsx hn hρ.psd hgP_cont hgM_cont
    rw [hbody_P, hbody_M] at hmid
    have hlow_Dδ : optLogInt P K - (1 / 2 : ℝ) * δ ^ 2 * (quadForm (C⁻¹ - P) v + ε) ≤
        optLogInt P Dδ := by
      change _ ≤ optLogInt P (supportBody gMid)
      linarith
    -- Upper bound on `optLogInt P Dδ - optLogInt P K` by testing `ξ = b`.
    have hbdd_Dδ : BddBelow (Set.range fun ξ : Vec n =>
        Real.log (∫ x in Dδ, Real.exp (-(quadForm P x) / 2 - dot ξ x))) :=
      bddBelow_optLogInt hDδ_comp (half_pos hr_in) hDδ_ball
    have hDδ_meas : MeasurableSet Dδ := hDδ_comp.isClosed.measurableSet
    have htest_b : optLogInt P Dδ ≤ Real.log (∫ x in Dδ, Real.exp (-(quadForm P x) / 2 - dot b x)) :=
      ciInf_le hbdd_Dδ b
    have hmass_split : (∫ x in Dδ, Real.exp (-(quadForm P x) / 2 - dot b x)) =
        Z * (1 - ∫ x in K \ Dδ, ρ x) := by
      have h1 : (∫ x in Dδ, Real.exp (-(quadForm P x) / 2 - dot b x)) = Z * ∫ x in Dδ, ρ x := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hDδ_meas fun x hx => ?_
        rw [hρ.onBody x (hDδ_sub hx), tiltedExt, ← mul_assoc, mul_inv_cancel₀ hρ.posZ.ne', one_mul]
      have h2 : (∫ x in Dδ, ρ x) + (∫ x in K \ Dδ, ρ x) = 1 := by
        rw [← setIntegral_union (disjoint_sdiff_self_right) (hK_meas.diff hDδ_meas)
          hlogc.law.integrable.integrableOn hlogc.law.integrable.integrableOn,
          Set.union_sdiff_cancel hDδ_sub]
        have hK_eq : (∫ x in K, ρ x) = ∫ x, ρ x := by
          rw [← integral_indicator hK_meas]
          congr 1; funext x
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, hρ.offBody x hx]
        rw [hK_eq, hρ.mass]
      rw [h1]; congr 1; linarith
    obtain ⟨cDδ, hcDδ, hlow_cDδ⟩ :=
      setIntegral_exp_pos_lower_bound (P := P) hDδ_comp (half_pos hr_in) hDδ_ball
    have h1m_pos : 0 < 1 - ∫ x in K \ Dδ, ρ x := by
      have hpos := lt_of_lt_of_le hcDδ (hlow_cDδ b)
      rw [hmass_split] at hpos
      exact (mul_pos_iff_of_pos_left hρ.posZ).mp hpos
    have hup_Dδ : optLogInt P Dδ - optLogInt P K ≤ -(∫ x in K \ Dδ, ρ x) := by
      rw [hopt_K]
      have h1 : optLogInt P Dδ ≤ Real.log Z + Real.log (1 - ∫ x in K \ Dδ, ρ x) := by
        calc optLogInt P Dδ ≤ Real.log (Z * (1 - ∫ x in K \ Dδ, ρ x)) := hmass_split ▸ htest_b
          _ = Real.log Z + Real.log (1 - ∫ x in K \ Dδ, ρ x) :=
              Real.log_mul hρ.posZ.ne' h1m_pos.ne'
      have h2 : Real.log (1 - ∫ x in K \ Dδ, ρ x) ≤ -(∫ x in K \ Dδ, ρ x) := by
        linarith [Real.log_le_sub_one_of_pos h1m_pos]
      linarith
    have hmass_bound : (∫ x in K \ Dδ, ρ x) ≤ (1 / 2 : ℝ) * δ ^ 2 * (quadForm (C⁻¹ - P) v + ε) := by
      linarith
    -- Apply `B.radialShell` with `S = K \ Dδ` and `r₀ = rδ δ`.
    have hrδ_meas : Measurable (rδ δ) := by
      have hnum : Measurable (fun x => dot (B.ν x) v) := (continuous_dot_left v).measurable.comp B.measNu
      have hden : Measurable (fun x => dot (B.ν x) x) := by
        unfold dot
        refine Finset.measurable_sum _ fun i _ => ?_
        exact ((continuous_apply i).measurable.comp B.measNu).mul (continuous_apply i).measurable
      have hinner : Measurable (fun x =>
          Real.sqrt (max 0 (1 - δ ^ 2 * (dot (B.ν x) v) ^ 2 / (dot (B.ν x) x) ^ 2))) :=
        Real.continuous_sqrt.measurable.comp
          (measurable_const.max (measurable_const.sub
            ((measurable_const.mul (hnum.pow_const 2)).div (hden.pow_const 2))))
      exact Measurable.ite hG_meas hinner measurable_const
    have hrδ_range : ∀ x, 0 ≤ rδ δ x ∧ rδ δ x ≤ 1 := fun x => by
      dsimp only [rδ]
      split_ifs
      · refine ⟨Real.sqrt_nonneg _, ?_⟩
        rw [Real.sqrt_le_one]
        exact max_le zero_le_one (by
          have hnn : 0 ≤ δ ^ 2 * (dot (B.ν x) v) ^ 2 / (dot (B.ν x) x) ^ 2 := by positivity
          linarith)
      · exact ⟨zero_le_one, le_rfl⟩
    have hshell_cond : ∀ x ∈ frontier K, ∀ r : ℝ, rδ δ x < r → r ≤ 1 → r • x ∈ K \ Dδ := by
      intro x hx_fr r hr_gt hr_le
      have hxK : x ∈ K := hρ.body.1.isClosed.closure_eq ▸ frontier_subset_closure hx_fr
      by_cases hxG : x ∈ G
      · have hr_pos : 0 < r := lt_of_le_of_lt (hrδ_range x).1 hr_gt
        have hrx_K : r • x ∈ K := by
          have hconv := hρ.body.2.1 hxK (interior_subset h0_int) hr_pos.le (sub_nonneg.mpr hr_le) (by ring)
          simpa using hconv
        refine ⟨hrx_K, fun hmem => ?_⟩
        have hu : euclidNorm (B.ν x) = 1 := hxG.1
        have hdot_eq : dot (B.ν x) x = supportFn K (B.ν x) :=
          le_antisymm (dot_le_supportFn hρ.body.1 (B.ν x) hxK) hxG.2
        have hh_pos : 0 < supportFn K (B.ν x) := lt_of_lt_of_le hr_in (hh_ge (B.ν x) hu)
        have hrad := hr_gt
        simp only [rδ, hxG, ↓reduceIte] at hrad
        have hr_sq : 1 - δ ^ 2 * (dot (B.ν x) v) ^ 2 / (supportFn K (B.ν x)) ^ 2 < r ^ 2 := by
          have h1 : Real.sqrt (max 0 (1 - δ ^ 2 * (dot (B.ν x) v) ^ 2 / (dot (B.ν x) x) ^ 2)) ^ 2 < r ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg (max 0 (1 - δ ^ 2 * (dot (B.ν x) v) ^ 2 / (dot (B.ν x) x) ^ 2))]) hrad
          rw [Real.sq_sqrt (le_max_left 0 _), hdot_eq] at h1
          exact lt_of_le_of_lt (le_max_right _ _) h1
        have hmul_sq : supportFn K (B.ν x) ^ 2 - δ ^ 2 * (dot (B.ν x) v) ^ 2 <
            (r * supportFn K (B.ν x)) ^ 2 := by
          have h2 := mul_lt_mul_of_pos_right hr_sq (pow_pos hh_pos 2)
          have hsimp : (1 - δ ^ 2 * (dot (B.ν x) v) ^ 2 / supportFn K (B.ν x) ^ 2) *
              supportFn K (B.ν x) ^ 2 =
              supportFn K (B.ν x) ^ 2 - δ ^ 2 * (dot (B.ν x) v) ^ 2 := by
            field_simp [hh_pos.ne']
          rw [hsimp] at h2
          linarith [show r ^ 2 * supportFn K (B.ν x) ^ 2 = (r * supportFn K (B.ν x)) ^ 2 by ring]
        have hlt_dot : Real.exp (gMid (B.ν x)) < dot (B.ν x) (r • x) := by
          rw [hexp_mid (B.ν x) hu, dot_smul_right, hdot_eq]
          rw [Real.sqrt_lt' (mul_pos hr_pos hh_pos)]
          exact hmul_sq
        linarith [hmem (B.ν x) hu]
      · simp only [rδ, hxG, ↓reduceIte] at hr_gt
        linarith
    have hrad := B.radialShell h0_int (tiltedExt P b Z) (tiltedExt_continuous P b Z)
      (fun x => (tiltedExt_pos P b hρ.posZ x).le) (rδ δ) hrδ_meas hrδ_range
      (K \ Dδ) (hK_meas.diff hDδ_meas) sdiff_subset hshell_cond
    have hset_eq : (∫ x in K \ Dδ, tiltedExt P b Z x) = ∫ x in K \ Dδ, ρ x :=
      setIntegral_congr_fun (hK_meas.diff hDδ_meas) fun x hx => (hρ.onBody x hx.1).symm
    rw [hset_eq] at hrad
    have hcomb := hrad.trans hmass_bound
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 / δ ^ 2)
    have hrhs_simp : (2 / δ ^ 2) * ((1 / 2 : ℝ) * δ ^ 2 * (quadForm (C⁻¹ - P) v + ε)) =
        quadForm (C⁻¹ - P) v + ε := by
      field_simp [hδ_pos.ne']
    linarith
  -- Step D: Pass `δ_k = δ₁ / (k + 2) ↓ 0` via Dominated Convergence on the finite measure `B.dS`!
  let δseq : ℕ → ℝ := fun k => δ₁ / ((k : ℝ) + 2)
  have hδseq_pos : ∀ k, 0 < δseq k := fun k => div_pos hδ₁_pos (by positivity)
  have hδseq_lt : ∀ k, δseq k < δ₁ := fun k => by
    dsimp [δseq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; nlinarith
  have hδseq_lim : Tendsto δseq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δseq, div_eq_mul_inv] using h1.const_mul δ₁
  -- Uniform bound on `tiltedExt P b Z` on compact `K`.
  obtain ⟨x_max, _, hx_max⟩ := hρ.body.1.exists_isMaxOn hK_ne (tiltedExt_continuous P b Z).continuousOn
  set M_ρ : ℝ := tiltedExt P b Z x_max
  have hM_ρ_pos : 0 < M_ρ := tiltedExt_pos P b hρ.posZ x_max
  let Fseq : ℕ → Vec n → ℝ := fun k x =>
    (2 / (δseq k) ^ 2) * (dot (B.ν x) x *
      ∫ r in Set.Ioc (rδ (δseq k) x) 1, tiltedExt P b Z (r • x) * r ^ (n - 1))
  let Flim : Vec n → ℝ := fun x =>
    (dot (B.ν x) v) ^ 2 / dot (B.ν x) x * tiltedExt P b Z x
  -- Measurability of `Fseq k` (via `MeasureTheory.StronglyMeasurable.integral_prod_right` / indicator).
  have hFseq_meas : ∀ k, AEStronglyMeasurable (Fseq k) B.dS := fun k => by
    have h1 : Measurable (fun x => dot (B.ν x) x) := by
      unfold dot
      refine Finset.measurable_sum _ fun i _ => ?_
      exact ((continuous_apply i).measurable.comp B.measNu).mul (continuous_apply i).measurable
    have hrδ_m : Measurable (rδ (δseq k)) := by
      have hnum : Measurable (fun x => dot (B.ν x) v) := (continuous_dot_left v).measurable.comp B.measNu
      have hinner : Measurable (fun x =>
          Real.sqrt (max 0 (1 - (δseq k) ^ 2 * (dot (B.ν x) v) ^ 2 / (dot (B.ν x) x) ^ 2))) :=
        Real.continuous_sqrt.measurable.comp
          (measurable_const.max (measurable_const.sub
            ((measurable_const.mul (hnum.pow_const 2)).div (h1.pow_const 2))))
      exact Measurable.ite hG_meas hinner measurable_const
    have hinner_m : StronglyMeasurable (fun x : Vec n =>
        ∫ r in Set.Ioc (rδ (δseq k) x) 1, tiltedExt P b Z (r • x) * r ^ (n - 1)) := by
      have hrew : (fun x : Vec n =>
          ∫ r in Set.Ioc (rδ (δseq k) x) 1, tiltedExt P b Z (r • x) * r ^ (n - 1)) =
          fun x : Vec n => ∫ r : ℝ,
            (if rδ (δseq k) x < r ∧ r ≤ 1 then tiltedExt P b Z (r • x) * r ^ (n - 1) else 0) := by
        funext x
        rw [← integral_indicator measurableSet_Ioc]
        congr 1; funext r; simp [Set.indicator, Set.mem_Ioc]
      rw [hrew]
      have hjoint : Measurable (fun p : Vec n × ℝ =>
          if rδ (δseq k) p.1 < p.2 ∧ p.2 ≤ 1 then tiltedExt P b Z (p.2 • p.1) * p.2 ^ (n - 1) else 0) := by
        have hcond : MeasurableSet {p : Vec n × ℝ | rδ (δseq k) p.1 < p.2 ∧ p.2 ≤ 1} :=
          (measurableSet_lt (hrδ_m.comp measurable_fst) measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const)
        have hval : Measurable (fun p : Vec n × ℝ => tiltedExt P b Z (p.2 • p.1) * p.2 ^ (n - 1)) :=
          ((tiltedExt_continuous P b Z).comp (continuous_snd.smul continuous_fst)).measurable.mul
            (measurable_snd.pow_const (n - 1))
        exact Measurable.ite hcond hval measurable_const
      exact hjoint.stronglyMeasurable.integral_prod_right
    exact ((stronglyMeasurable_const.mul (h1.stronglyMeasurable.mul hinner_m))).aestronglyMeasurable
  -- Constant dominating bound on `Fseq k` for `B.dS`-a.e. `x`:
  set Cdom : ℝ := 2 * M_ρ * euclidNormSq v / r_in
  have hFseq_dom : ∀ k, ∀ᵐ x ∂B.dS, ‖Fseq k x‖ ≤ Cdom := fun k => by
    filter_upwards [hG_ae, hfront_ae] with x hxG hxfr
    have hxK : x ∈ K := hρ.body.1.isClosed.closure_eq ▸ frontier_subset_closure hxfr
    have hu : euclidNorm (B.ν x) = 1 := hxG.1
    have hdot_eq : dot (B.ν x) x = supportFn K (B.ν x) :=
      le_antisymm (dot_le_supportFn hρ.body.1 (B.ν x) hxK) hxG.2
    have hdx_pos : 0 < dot (B.ν x) x := lt_of_lt_of_le hr_in (hdot_eq ▸ hh_ge (B.ν x) hu)
    have ha_lt : (δseq k) ^ 2 * (dot (B.ν x) v) ^ 2 / (dot (B.ν x) x) ^ 2 < 1 := by
      have h1 : |dot (B.ν x) v| ≤ euclidNorm v := by simpa [hu] using abs_dot_le (B.ν x) v
      have h2 : δseq k * euclidNorm v < r_in / 2 := by
        have hlt := lt_of_lt_of_le (hδseq_lt k) (min_le_right _ _)
        have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (euclidNorm v + 1) by linarith [euclidNorm_nonneg v])).mp hlt
        nlinarith [euclidNorm_nonneg v]
      have h3 : (δseq k * |dot (B.ν x) v|) ^ 2 < (dot (B.ν x) x) ^ 2 := by
        have h3a : δseq k * |dot (B.ν x) v| < r_in / 2 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (hδseq_pos k).le) h2
        have h3b : r_in ≤ dot (B.ν x) x := hdot_eq ▸ hh_ge (B.ν x) hu
        nlinarith [mul_nonneg (hδseq_pos k).le (abs_nonneg (dot (B.ν x) v))]
      rw [mul_pow, sq_abs] at h3
      exact (div_lt_one (pow_pos hdx_pos 2)).mpr h3
    set a := (δseq k) ^ 2 * (dot (B.ν x) v) ^ 2 / (dot (B.ν x) x) ^ 2
    have ha_nn : 0 ≤ a := by positivity
    have hrk_eq : rδ (δseq k) x = Real.sqrt (1 - a) := by
      simp only [rδ, hxG, ↓reduceIte, a]
      rw [max_eq_right (by linarith)]
    have hrk_nn : 0 ≤ rδ (δseq k) x := hrk_eq ▸ Real.sqrt_nonneg _
    have hrk_le1 : rδ (δseq k) x ≤ 1 := by
      rw [hrk_eq, Real.sqrt_le_one]; linarith
    have hint_nn : 0 ≤ ∫ r in Set.Ioc (rδ (δseq k) x) 1, tiltedExt P b Z (r • x) * r ^ (n - 1) :=
      setIntegral_nonneg measurableSet_Ioc fun r hr =>
        mul_nonneg (tiltedExt_pos P b hρ.posZ _).le (pow_nonneg (hrk_nn.trans hr.1.le) _)
    have hF_nn : 0 ≤ Fseq k x := mul_nonneg (by positivity) (mul_nonneg hdx_pos.le hint_nn)
    rw [Real.norm_of_nonneg hF_nn]
    have hint_le : (∫ r in Set.Ioc (rδ (δseq k) x) 1, tiltedExt P b Z (r • x) * r ^ (n - 1)) ≤
        M_ρ * (1 - rδ (δseq k) x) := by
      have hconst : M_ρ * (1 - rδ (δseq k) x) = ∫ _r in Set.Ioc (rδ (δseq k) x) 1, M_ρ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hrk_le1), mul_comm]
      rw [hconst]
      have hint_f : IntegrableOn (fun r : ℝ => tiltedExt P b Z (r • x) * r ^ (n - 1))
          (Set.Ioc (rδ (δseq k) x) 1) volume :=
        (((tiltedExt_continuous P b Z).comp (continuous_id.smul continuous_const)).mul
          (continuous_pow (n - 1))).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
      refine setIntegral_mono_on hint_f (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun r hr => ?_
      have hr0 : 0 ≤ r := hrk_nn.trans hr.1.le
      have hrxK : r • x ∈ K := by
        simpa using hρ.body.2.1 hxK (interior_subset h0_int) hr0 (sub_nonneg.mpr hr.2) (by ring)
      have h1 : tiltedExt P b Z (r • x) ≤ M_ρ := hx_max hrxK
      have h2 : r ^ (n - 1) ≤ 1 := pow_le_one₀ hr0 hr.2
      nlinarith [(tiltedExt_pos P b hρ.posZ (r • x)).le]
    have h1mr_le : 1 - rδ (δseq k) x ≤ a := by
      rw [hrk_eq]
      have hsq : (1 - Real.sqrt (1 - a)) * (1 + Real.sqrt (1 - a)) = a := by
        have h := Real.sq_sqrt (show 0 ≤ 1 - a by linarith)
        nlinarith
      have hge1 : 1 ≤ 1 + Real.sqrt (1 - a) := by linarith [Real.sqrt_nonneg (1 - a)]
      nlinarith [Real.sqrt_le_one.mpr (show 1 - a ≤ 1 by linarith)]
    have hbound1 : Fseq k x ≤ 2 * M_ρ * (dot (B.ν x) v) ^ 2 / dot (B.ν x) x := by
      have h1 : Fseq k x ≤ (2 / (δseq k) ^ 2) * (dot (B.ν x) x * (M_ρ * a)) := by
        dsimp only [Fseq]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hint_le.trans (mul_le_mul_of_nonneg_left h1mr_le hM_ρ_pos.le)) hdx_pos.le) (by positivity)
      have hsimp : (2 / (δseq k) ^ 2) * (dot (B.ν x) x * (M_ρ * a)) =
          2 * M_ρ * (dot (B.ν x) v) ^ 2 / dot (B.ν x) x := by
        dsimp only [a]; field_simp [(hδseq_pos k).ne', hdx_pos.ne']
      linarith
    have hbound2 : 2 * M_ρ * (dot (B.ν x) v) ^ 2 / dot (B.ν x) x ≤ Cdom := by
      have hcs : (dot (B.ν x) v) ^ 2 ≤ euclidNormSq v := by
        have h := dot_sq_le_mul (B.ν x) v
        rw [← euclidNorm_sq, hu, one_pow, one_mul] at h
        exact h
      have hdx_ge : r_in ≤ dot (B.ν x) x := hdot_eq ▸ hh_ge (B.ν x) hu
      calc 2 * M_ρ * (dot (B.ν x) v) ^ 2 / dot (B.ν x) x
          ≤ 2 * M_ρ * euclidNormSq v / dot (B.ν x) x :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (by positivity)) hdx_pos.le
        _ ≤ 2 * M_ρ * euclidNormSq v / r_in :=
            div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (by norm_num) hM_ρ_pos.le) (euclidNormSq_nonneg v)) hr_in hdx_ge
    exact hbound1.trans hbound2
  -- Pointwise convergence `Fseq k x → Flim x` for `B.dS`-a.e. `x`:
  have hFseq_lim : ∀ᵐ x ∂B.dS, Tendsto (fun k => Fseq k x) atTop (𝓝 (Flim x)) := by
    filter_upwards [hG_ae, hfront_ae] with x hxG hxfr
    have hxK : x ∈ K := hρ.body.1.isClosed.closure_eq ▸ frontier_subset_closure hxfr
    have hu : euclidNorm (B.ν x) = 1 := hxG.1
    have hdot_eq : dot (B.ν x) x = supportFn K (B.ν x) :=
      le_antisymm (dot_le_supportFn hρ.body.1 (B.ν x) hxK) hxG.2
    have hdx_pos : 0 < dot (B.ν x) x := lt_of_lt_of_le hr_in (hdot_eq ▸ hh_ge (B.ν x) hu)
    set cx : ℝ := (dot (B.ν x) v) ^ 2 / (dot (B.ν x) x) ^ 2
    by_cases hcx : cx = 0
    · have hdv : dot (B.ν x) v = 0 := by
        have h1 : (dot (B.ν x) v) ^ 2 = 0 := by
          dsimp [cx] at hcx; exact (div_eq_zero_iff.mp hcx).resolve_right (pow_ne_zero 2 hdx_pos.ne')
        exact sq_eq_zero_iff.mp h1
      have hFlim0 : Flim x = 0 := by simp [Flim, hdv]
      rw [hFlim0]
      refine tendsto_const_nhds.congr fun k => ?_
      have hr1 : rδ (δseq k) x = 1 := by
        simp [rδ, hxG, hdv]
      simp [Fseq, hr1]
    · have hcx_pos : 0 < cx := lt_of_le_of_ne (by positivity) (Ne.symm hcx)
      have ha_lt : ∀ k, (δseq k) ^ 2 * cx < 1 := fun k => by
        have h1 : |dot (B.ν x) v| ≤ euclidNorm v := by simpa [hu] using abs_dot_le (B.ν x) v
        have h2 : δseq k * euclidNorm v < r_in / 2 := by
          have hlt := lt_of_lt_of_le (hδseq_lt k) (min_le_right _ _)
          have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (euclidNorm v + 1) by linarith [euclidNorm_nonneg v])).mp hlt
          nlinarith [euclidNorm_nonneg v]
        have h3 : (δseq k * |dot (B.ν x) v|) ^ 2 < (dot (B.ν x) x) ^ 2 := by
          have h3a : δseq k * |dot (B.ν x) v| < r_in / 2 :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (hδseq_pos k).le) h2
          have h3b : r_in ≤ dot (B.ν x) x := hdot_eq ▸ hh_ge (B.ν x) hu
          nlinarith [mul_nonneg (hδseq_pos k).le (abs_nonneg (dot (B.ν x) v))]
        rw [mul_pow, sq_abs] at h3
        dsimp [cx]; rw [mul_div_assoc']; exact (div_lt_one (pow_pos hdx_pos 2)).mpr h3
      have hrk_eq : ∀ k, rδ (δseq k) x = Real.sqrt (1 - (δseq k) ^ 2 * cx) := fun k => by
        have hlt := ha_lt k
        simp only [rδ, hxG, ↓reduceIte, cx] at hlt ⊢
        rw [mul_div_assoc, max_eq_right (by linarith)]
      have hrk_lt1 : ∀ k, rδ (δseq k) x < 1 := fun k => by
        rw [hrk_eq k, Real.sqrt_lt' zero_lt_one, one_pow]
        linarith [mul_pos (pow_pos (hδseq_pos k) 2) hcx_pos]
      have hrk_lim : Tendsto (fun k => rδ (δseq k) x) atTop (𝓝 1) := by
        simp_rw [hrk_eq]
        have h1 : Tendsto (fun k => 1 - (δseq k) ^ 2 * cx) atTop (𝓝 1) := by
          have hsq : Tendsto (fun k => (δseq k) ^ 2 * cx) atTop (𝓝 0) := by
            simpa using (hδseq_lim.pow 2).mul_const cx
          simpa using tendsto_const_nhds.sub hsq
        simpa using h1.sqrt
      -- Limit of `(2 / δ_k^2) * (1 - r_k) → cx`.
      have hfac_lim : Tendsto (fun k => (2 / (δseq k) ^ 2) * (1 - rδ (δseq k) x)) atTop (𝓝 cx) := by
        have hrew : ∀ k, (2 / (δseq k) ^ 2) * (1 - rδ (δseq k) x) =
            2 * cx / (1 + rδ (δseq k) x) := fun k => by
          have hden : 1 + rδ (δseq k) x ≠ 0 := by linarith [Real.sqrt_nonneg (1 - (δseq k) ^ 2 * cx), hrk_eq k]
          have hsq : (1 - rδ (δseq k) x) * (1 + rδ (δseq k) x) = (δseq k) ^ 2 * cx := by
            rw [hrk_eq k]
            have h := Real.sq_sqrt (show 0 ≤ 1 - (δseq k) ^ 2 * cx by linarith [ha_lt k])
            nlinarith
          have h1 : 1 - rδ (δseq k) x = (δseq k) ^ 2 * cx / (1 + rδ (δseq k) x) :=
            eq_div_of_mul_eq hden hsq
          rw [h1]; field_simp [(hδseq_pos k).ne', hden]
        simp_rw [hrew]
        have hden_lim : Tendsto (fun k => 1 + rδ (δseq k) x) atTop (𝓝 2) := by
          simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hrk_lim
        simpa [Pi.div_def, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
          (tendsto_const_nhds (x := 2 * cx)).div hden_lim (by norm_num)
      -- Limit of `(∫ r in Ioc r_k 1, g_x r) / (1 - r_k) → tiltedExt P b Z x`.
      let gx : ℝ → ℝ := fun r => tiltedExt P b Z (r • x) * r ^ (n - 1)
      have hgx_cont : Continuous gx :=
        ((tiltedExt_continuous P b Z).comp (continuous_id.smul continuous_const)).mul (continuous_pow (n - 1))
      have hgx1 : gx 1 = tiltedExt P b Z x := by simp [gx]
      have havg_lim : Tendsto (fun k =>
          (∫ r in Set.Ioc (rδ (δseq k) x) 1, gx r) / (1 - rδ (δseq k) x))
          atTop (𝓝 (tiltedExt P b Z x)) := by
        rw [← hgx1, Metric.tendsto_atTop]
        intro η hη
        obtain ⟨ρ₀, hρ₀, hcont_ρ₀⟩ := Metric.continuousAt_iff.mp hgx_cont.continuousAt (η / 2) (half_pos hη)
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrk_lim) ρ₀ hρ₀
        refine ⟨N, fun k hk => ?_⟩
        have h1mr_pos : 0 < 1 - rδ (δseq k) x := sub_pos.mpr (hrk_lt1 k)
        have hdist_rk : 1 - rδ (δseq k) x < ρ₀ := by
          have hd := hN k hk
          rw [Real.dist_eq, abs_of_neg (by linarith : rδ (δseq k) x - 1 < 0)] at hd
          linarith
        have hclose : ∀ r ∈ Set.Ioc (rδ (δseq k) x) 1,
            gx 1 - η / 2 ≤ gx r ∧ gx r ≤ gx 1 + η / 2 := fun r hr => by
          have hr_dist : dist r 1 < ρ₀ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.2])]
            linarith [hr.1]
          have h := hcont_ρ₀ hr_dist
          rw [Real.dist_eq, abs_lt] at h
          exact ⟨by linarith, by linarith⟩
        have hint_gx : IntegrableOn gx (Set.Ioc (rδ (δseq k) x) 1) volume :=
          (hgx_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        have hvol_Ioc : (∫ _r in Set.Ioc (rδ (δseq k) x) 1, (1 : ℝ)) = 1 - rδ (δseq k) x := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal h1mr_pos.le]
        have hlo : (gx 1 - η / 2) * (1 - rδ (δseq k) x) ≤ ∫ r in Set.Ioc (rδ (δseq k) x) 1, gx r := by
          rw [show (gx 1 - η / 2) * (1 - rδ (δseq k) x) =
              ∫ _r in Set.Ioc (rδ (δseq k) x) 1, (gx 1 - η / 2) by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal h1mr_pos.le, mul_comm]]
          exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_gx
            measurableSet_Ioc fun r hr => (hclose r hr).1
        have hhi : (∫ r in Set.Ioc (rδ (δseq k) x) 1, gx r) ≤ (gx 1 + η / 2) * (1 - rδ (δseq k) x) := by
          rw [show (gx 1 + η / 2) * (1 - rδ (δseq k) x) =
              ∫ _r in Set.Ioc (rδ (δseq k) x) 1, (gx 1 + η / 2) by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal h1mr_pos.le, mul_comm]]
          exact setIntegral_mono_on hint_gx (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun r hr => (hclose r hr).2
        have hlo' : gx 1 - η / 2 ≤ (∫ r in Set.Ioc (rδ (δseq k) x) 1, gx r) / (1 - rδ (δseq k) x) :=
          (le_div_iff₀ h1mr_pos).mpr hlo
        have hhi' : (∫ r in Set.Ioc (rδ (δseq k) x) 1, gx r) / (1 - rδ (δseq k) x) ≤ gx 1 + η / 2 :=
          (div_le_iff₀ h1mr_pos).mpr hhi
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hprod_lim := (hfac_lim.const_mul (dot (B.ν x) x)).mul havg_lim
      have htarget : dot (B.ν x) x * cx * tiltedExt P b Z x = Flim x := by
        dsimp only [cx, Flim]; field_simp [hdx_pos.ne']
      rw [htarget] at hprod_lim
      refine hprod_lim.congr fun k => ?_
      have h1mr_ne : 1 - rδ (δseq k) x ≠ 0 := (sub_pos.mpr (hrk_lt1 k)).ne'
      dsimp only [Fseq, gx]
      field_simp [h1mr_ne]
  have : IsFiniteMeasure B.dS := B.isFinite
  have hdct : Tendsto (fun k => ∫ x, Fseq k x ∂B.dS) atTop (𝓝 (∫ x, Flim x ∂B.dS)) :=
    tendsto_integral_of_dominated_convergence (fun _ => Cdom) hFseq_meas (integrable_const Cdom)
      hFseq_dom hFseq_lim
  refine le_of_tendsto hdct (.of_forall fun k => ?_)
  have h1 := hshell_bound (δseq k) (hδseq_pos k) (hδseq_lt k)
  have heq : (∫ x, Fseq k x ∂B.dS) =
      (2 / (δseq k) ^ 2) * ∫ x, dot (B.ν x) x *
        (∫ r in Set.Ioc (rδ (δseq k) x) 1, tiltedExt P b Z (r • x) * r ^ (n - 1)) ∂B.dS := by
    dsimp only [Fseq]; rw [integral_const_mul]
  rw [heq]
  exact h1

/-! ## Section 6: Proof of Lemma 2.1 (`lem_2_1_proved`) -/

/-- **Lemma 2.1 (`lem:boundary`)**: Constant-vector boundary estimate for a quadratic-linear
tilted probability density on a convex body `K ⊂ ℝ^n` (`n ≥ 1`). -/
theorem lem_2_1_proved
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
  lem_2_1_translate_reduction hbdy hn hρ v fun hρ' hmean' =>
    lem_2_1_centered hlsx hbdy hn hρ' hmean' v

end ProjectionLoss

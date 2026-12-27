-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

/-!
# Theorem 9.1 (`thm_9_1`): Spectrum of the Displacement

Proves `thm_9_1_of_det`, establishing both upper and lower bounds for general targets and
isotropic log-concave targets from the determinant envelope bound `(6.4)`.
-/

/-! ## Section 1: Spectral Matrix Helpers, Envelope Regularity, and Conditional Jensen -/

section MatrixHelpers

variable {n : ℕ}

private theorem quadForm_eq_dotProduct_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) :
    quadForm A x = star x ⬝ᵥ A.mulVec x := by
  simp [quadForm, dot, dotProduct]

private theorem posSemidef_quadForm_nonneg {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (x : Vec n) : 0 ≤ quadForm A x := by
  rw [quadForm_eq_dotProduct_mulVec]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x

private theorem posDef_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : A⁻¹.PosDef := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hmul' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hsymm : A⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hA.isHermitian.eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x hx => ?_⟩
  have hy : A⁻¹.mulVec x ≠ 0 := by
    intro h0
    have := congrArg A.mulVec h0
    rw [Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hx this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy
  have hstep : star x ⬝ᵥ A⁻¹.mulVec x = star (A⁻¹.mulVec x) ⬝ᵥ A.mulVec (A⁻¹.mulVec x) := by
    rw [Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec]
    simp [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : A⁻¹ j i = A⁻¹ i j := by
      have := congrFun (congrFun hsymm.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij]; ring
  rw [hstep]
  exact hpos

/-- Eigenvector matrix `U` of a real Hermitian matrix `A`: `U` is orthogonal and
`A = U * diagonal λ * Uᵀ`. -/
private def eigMat {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

private theorem eigMat_orth {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    IsOrthogonalMatrix (eigMat hA) := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  simpa [IsOrthogonalMatrix, eigMat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem eigMat_mul_transpose {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    eigMat hA * (eigMat hA).transpose = 1 :=
  (eigMat_orth hA).mul_transpose

private theorem spectral_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A = eigMat hA * Matrix.diagonal hA.eigenvalues * (eigMat hA).transpose := by
  have h := hA.spectral_theorem
  simpa [eigMat, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h

private theorem conj_diagonal_posSemidef {U : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (U * Matrix.diagonal d * U.transpose).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · have hstep : star x ⬝ᵥ (U * Matrix.diagonal d * U.transpose).mulVec x =
        ∑ i : Fin n, d i * ((U.transpose.mulVec x) i) ^ 2 := by
      have h1 : (U * Matrix.diagonal d * U.transpose).mulVec x =
          U.mulVec ((Matrix.diagonal d).mulVec (U.transpose.mulVec x)) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1]
      change dot x (U.mulVec ((Matrix.diagonal d).mulVec (U.transpose.mulVec x))) = _
      rw [dot_comm, dot_mulVec_transpose, dot_comm]
      simp only [dot, Matrix.mulVec_diagonal, sq]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hstep]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _)

private theorem conj_diagonal_posDef {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsOrthogonalMatrix U)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (U * Matrix.diagonal d * U.transpose).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(conj_diagonal_posSemidef (fun i => (hd i).le)).isHermitian, fun x hx => ?_⟩
  have hstep : star x ⬝ᵥ (U * Matrix.diagonal d * U.transpose).mulVec x =
      ∑ i : Fin n, d i * ((U.transpose.mulVec x) i) ^ 2 := by
    have h1 : (U * Matrix.diagonal d * U.transpose).mulVec x =
        U.mulVec ((Matrix.diagonal d).mulVec (U.transpose.mulVec x)) := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]
    change dot x (U.mulVec ((Matrix.diagonal d).mulVec (U.transpose.mulVec x))) = _
    rw [dot_comm, dot_mulVec_transpose, dot_comm]
    simp only [dot, Matrix.mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hstep]
  have hy : U.transpose.mulVec x ≠ 0 := by
    intro h0
    have := congrArg U.mulVec h0
    rw [Matrix.mulVec_mulVec, hU.mul_transpose, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hx this
  obtain ⟨i, hi⟩ : ∃ i, (U.transpose.mulVec x) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hy (funext hall)
  calc 0 < d i * ((U.transpose.mulVec x) i) ^ 2 := mul_pos (hd i) (sq_pos_of_ne_zero hi)
    _ ≤ ∑ j : Fin n, d j * ((U.transpose.mulVec x) j) ^ 2 :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hd j).le (sq_nonneg _)) (Finset.mem_univ i)

private theorem conj_diagonal_inv {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsOrthogonalMatrix U)
    {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (U * Matrix.diagonal d * U.transpose)⁻¹ = U * Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose := by
  refine Matrix.inv_eq_right_inv ?_
  calc (U * Matrix.diagonal d * U.transpose) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose)
      = U * Matrix.diagonal d * (U.transpose * U) * Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose := by
          simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) * U.transpose := by
          rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = U * 1 * U.transpose := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hd i)]
          · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, hU.mul_transpose]

private theorem conj_diagonal_det {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsOrthogonalMatrix U)
    (d : Fin n → ℝ) :
    (U * Matrix.diagonal d * U.transpose).det = ∏ i : Fin n, d i := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  calc (U.det * ∏ i : Fin n, d i) * U.det
      = U.det ^ 2 * ∏ i : Fin n, d i := by ring
    _ = 1 * ∏ i : Fin n, d i := by rw [hU.det_sq]
    _ = ∏ i : Fin n, d i := one_mul _

private theorem quadForm_posDef_bounds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
      ∀ x : Vec n, l * euclidNormSq x ≤ quadForm A x ∧ quadForm A x ≤ u * euclidNormSq x := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, 1, zero_lt_one, zero_lt_one, fun x => by simp [quadForm, dot, euclidNormSq]⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let ev := hA.isHermitian.eigenvalues
    let l := Finset.univ.inf' hne ev
    let u := Finset.univ.sup' hne ev
    have hl : 0 < l := (Finset.lt_inf'_iff hne).mpr fun i _ => hA.eigenvalues_pos i
    have hu : 0 < u := lt_of_lt_of_le hl
      ((Finset.inf'_le ev (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩)).trans
        (Finset.le_sup' ev (Finset.mem_univ _)))
    refine ⟨l, u, hl, hu, fun x => ?_⟩
    let U := eigMat hA.isHermitian
    have hU := eigMat_orth hA.isHermitian
    have hspec := spectral_eq hA.isHermitian
    have hq : quadForm A x = ∑ i : Fin n, ev i * ((U.transpose.mulVec x) i) ^ 2 := by
      rw [hspec]
      change dot x ((U * Matrix.diagonal ev * U.transpose).mulVec x) = _
      have h1 : (U * Matrix.diagonal ev * U.transpose).mulVec x =
          U.mulVec ((Matrix.diagonal ev).mulVec (U.transpose.mulVec x)) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, dot_comm, dot_mulVec_transpose, dot_comm]
      simp only [dot, Matrix.mulVec_diagonal, sq]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hnorm : euclidNormSq (U.transpose.mulVec x) = euclidNormSq x := by
      rw [← dot_self, ← dot_self, dot_mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hU.mul_transpose, Matrix.one_mulVec]
    rw [hq, ← hnorm, euclidNormSq, Finset.mul_sum, Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ i)) (sq_nonneg _)
    · exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Finset.le_sup' ev (Finset.mem_univ i)) (sq_nonneg _)

private theorem trace_mul_posSemidef_nonneg {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let U := eigMat hA.isHermitian
  let ev := hA.isHermitian.eigenvalues
  rw [spectral_eq hA.isHermitian]
  have hcyc : (U * Matrix.diagonal ev * U.transpose * B).trace =
      (Matrix.diagonal ev * (U.transpose * B * U)).trace := by
    rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    refine mul_nonneg (hA.eigenvalues_nonneg i) ?_
    have hdiag : (U.transpose * B * U) i i = quadForm B (U.mulVec (Pi.single i 1)) := by
      rw [quadForm_eq_dotProduct_mulVec]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, star_trivial]
      have hl : (∑ j : Fin n, (∑ k : Fin n, U k i * B k j) * U j i) =
          ∑ j : Fin n, ∑ k : Fin n, U k i * (B k j * U j i) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      have hr : (∑ k : Fin n, U k i * ∑ j : Fin n, B k j * U j i) =
          ∑ k : Fin n, ∑ j : Fin n, U k i * (B k j * U j i) :=
        Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
      rw [hl, hr, Finset.sum_comm]
    change 0 ≤ (U.transpose * B * U) i i
    rw [hdiag]
    exact posSemidef_quadForm_nonneg hB _
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem trace_mul_le_of_loewner {A M S : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hMS : LoewnerLE M S) :
    (A * M).trace ≤ (A * S).trace := by
  have hsub := trace_mul_posSemidef_nonneg hA hMS
  rw [Matrix.mul_sub, Matrix.trace_sub] at hsub
  linarith

private theorem quadForm_posSemidef_add_le {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (u v : Vec n) :
    quadForm M (u + v) ≤ 2 * quadForm M u + 2 * quadForm M v := by
  have hsub := posSemidef_quadForm_nonneg hM (u - v)
  have hsymm : ∀ x y : Vec n, dot x (M.mulVec y) = dot y (M.mulVec x) := fun x y => by
    rw [dot_comm, dot_mulVec_transpose]
    have hMt : M.transpose = M := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
    rw [hMt, dot_comm]
  have h1 : quadForm M (u + v) = quadForm M u + 2 * dot u (M.mulVec v) + quadForm M v := by
    simp only [quadForm, Matrix.mulVec_add, dot_add_left]
    rw [dot_comm u, dot_add_left, dot_comm _ u, dot_comm _ u,
      dot_comm v, dot_add_left, dot_comm _ v, dot_comm _ v, hsymm v u]
    ring
  have h2 : quadForm M (u - v) = quadForm M u - 2 * dot u (M.mulVec v) + quadForm M v := by
    simp only [quadForm, Matrix.mulVec_sub, dot_sub_left]
    rw [dot_comm u, dot_sub_left, dot_comm _ u, dot_comm _ u,
      dot_comm v, dot_sub_left, dot_comm _ v, dot_comm _ v, hsymm v u]
    ring
  linarith

private theorem loewner_trunc_eight {M Sig : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hSig : Sig.PosSemidef)
    (hMSig : LoewnerLE M Sig) (hM4 : LoewnerLE M ((4 : ℝ) • 1)) :
    LoewnerLE M ((8 : ℝ) •
      (eigMat hSig.isHermitian *
        Matrix.diagonal (fun i => min (hSig.isHermitian.eigenvalues i) 1) *
        (eigMat hSig.isHermitian).transpose)) := by
  let U := eigMat hSig.isHermitian
  have hU := eigMat_orth hSig.isHermitian
  let ev := hSig.isHermitian.eigenvalues
  let SigT := U * Matrix.diagonal (fun i => min (ev i) 1) * U.transpose
  have hSigT_psd : SigT.PosSemidef :=
    conj_diagonal_posSemidef fun i => le_min (hSig.eigenvalues_nonneg i) zero_le_one
  rw [LoewnerLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(hSigT_psd.smul (by norm_num : (0 : ℝ) ≤ 8)).isHermitian.sub hM.isHermitian, fun v => ?_⟩
  change 0 ≤ star v ⬝ᵥ (((8 : ℝ) • SigT - M).mulVec v)
  rw [Matrix.sub_mulVec, dotProduct_sub, ← quadForm_eq_dotProduct_mulVec,
    ← quadForm_eq_dotProduct_mulVec]
  suffices h : quadForm M v ≤ quadForm ((8 : ℝ) • SigT) v by linarith
  let w : Vec n := U.transpose.mulVec v
  let w₀ : Vec n := fun i => if ev i ≤ 1 then w i else 0
  let w₁ : Vec n := fun i => if ev i ≤ 1 then 0 else w i
  let v₀ : Vec n := U.mulVec w₀
  let v₁ : Vec n := U.mulVec w₁
  have hv_split : v = v₀ + v₁ := by
    have hw : w = w₀ + w₁ := by
      funext i; by_cases h : ev i ≤ 1 <;> simp [w₀, w₁, h]
    calc v = U.mulVec w := by
            dsimp only [w]
            rw [Matrix.mulVec_mulVec, hU.mul_transpose, Matrix.one_mulVec]
      _ = U.mulVec (w₀ + w₁) := by rw [hw]
      _ = v₀ + v₁ := Matrix.mulVec_add U w₀ w₁
  have hqM : quadForm M v ≤ 2 * quadForm M v₀ + 2 * quadForm M v₁ := by
    rw [hv_split]; exact quadForm_posSemidef_add_le hM v₀ v₁
  have hq0 : quadForm M v₀ ≤ quadForm Sig v₀ := by
    have h := posSemidef_quadForm_nonneg hMSig v₀
    simp only [quadForm, Matrix.sub_mulVec, dot_comm v₀, dot_sub_left] at h
    rw [dot_comm _ v₀, dot_comm _ v₀] at h
    change 0 ≤ quadForm Sig v₀ - quadForm M v₀ at h
    linarith
  have hq1 : quadForm M v₁ ≤ quadForm ((4 : ℝ) • 1) v₁ := by
    have h := posSemidef_quadForm_nonneg hM4 v₁
    simp only [quadForm, Matrix.sub_mulVec, dot_comm v₁, dot_sub_left] at h
    rw [dot_comm _ v₁, dot_comm _ v₁] at h
    change 0 ≤ quadForm ((4 : ℝ) • 1) v₁ - quadForm M v₁ at h
    linarith
  have hSig_v0 : quadForm Sig v₀ = ∑ i : Fin n, if ev i ≤ 1 then ev i * (w i) ^ 2 else 0 := by
    rw [spectral_eq hSig.isHermitian]
    change dot v₀ ((U * Matrix.diagonal ev * U.transpose).mulVec v₀) = _
    have hUtv0 : U.transpose.mulVec v₀ = w₀ := by
      dsimp only [v₀]
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    have h1 : (U * Matrix.diagonal ev * U.transpose).mulVec v₀ =
        U.mulVec ((Matrix.diagonal ev).mulVec w₀) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUtv0]
    rw [h1, dot_comm, dot_mulVec_transpose, dot_comm, hUtv0]
    simp only [dot, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ev i ≤ 1
    · simp only [w₀, h, ↓reduceIte, sq]; ring
    · simp only [w₀, h, ↓reduceIte]; ring
  have h4_v1 : quadForm ((4 : ℝ) • 1) v₁ = ∑ i : Fin n, if ev i ≤ 1 then 0 else 4 * (w i) ^ 2 := by
    have hnorm : euclidNormSq v₁ = euclidNormSq w₁ := by
      rw [← dot_self, ← dot_self, show v₁ = U.mulVec w₁ from rfl, dot_mulVec_transpose,
        Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    have hq4 : quadForm ((4 : ℝ) • 1) v₁ = 4 * euclidNormSq v₁ := by
      simp only [quadForm, Matrix.smul_mulVec, Matrix.one_mulVec, dot_smul_right, dot_self]
    rw [hq4, hnorm, euclidNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ev i ≤ 1 <;> simp [w₁, h]
  have hSigT_v : quadForm ((8 : ℝ) • SigT) v =
      ∑ i : Fin n, 8 * min (ev i) 1 * (w i) ^ 2 := by
    have h1 : ((8 : ℝ) • SigT).mulVec v =
        (8 : ℝ) • U.mulVec ((Matrix.diagonal (fun i => min (ev i) 1)).mulVec w) := by
      simp only [SigT, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, w]
    simp only [quadForm, h1, dot_smul_right]
    rw [dot_comm, dot_mulVec_transpose, dot_comm]
    simp only [dot, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hSig_v0] at hq0
  rw [h4_v1] at hq1
  rw [hSigT_v]
  calc quadForm M v
      ≤ 2 * (∑ i : Fin n, if ev i ≤ 1 then ev i * (w i) ^ 2 else 0) +
        2 * (∑ i : Fin n, if ev i ≤ 1 then 0 else 4 * (w i) ^ 2) := by linarith
    _ = ∑ i : Fin n,
          (2 * (if ev i ≤ 1 then ev i * (w i) ^ 2 else 0) +
           2 * (if ev i ≤ 1 then 0 else 4 * (w i) ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ i : Fin n, 8 * min (ev i) 1 * (w i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : ev i ≤ 1
        · simp only [h, ↓reduceIte, mul_zero, add_zero, min_eq_left h]
          nlinarith [hSig.eigenvalues_nonneg i, sq_nonneg (w i)]
        · push Not at h
          simp only [not_le.mpr h, ↓reduceIte, mul_zero, zero_add, min_eq_right h.le]
          nlinarith [sq_nonneg (w i)]

end MatrixHelpers

/-! ## Regularity and Integrability of `envelopeQ` -/

section EnvelopeRegularity

variable {n : ℕ}

private theorem envelopeQ_bddAbove {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) (y : Vec n) :
    BddAbove (Set.range fun x : Vec n => f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)) := by
  obtain ⟨x₀, _, hmax⟩ := hf.mode
  refine ⟨f x₀, Set.forall_mem_range.mpr fun x => ?_⟩
  have hq : 0 ≤ quadForm Γ⁻¹ (y - x) := posSemidef_quadForm_nonneg (posDef_inv hΓ).posSemidef _
  have hexp : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  calc f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)
      ≤ f x * 1 := mul_le_mul_of_nonneg_left hexp (hf.nonneg x)
    _ = f x := mul_one _
    _ ≤ f x₀ := hmax x

private theorem envelopeQ_le_mode {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) {x₀ : Vec n} (hmax : ∀ x, f x ≤ f x₀)
    (y : Vec n) : envelopeQ f Γ y ≤ f x₀ := by
  refine ciSup_le fun x => ?_
  have hq : 0 ≤ quadForm Γ⁻¹ (y - x) := posSemidef_quadForm_nonneg (posDef_inv hΓ).posSemidef _
  have hexp : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  calc f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)
      ≤ f x * 1 := mul_le_mul_of_nonneg_left hexp (hf.nonneg x)
    _ = f x := mul_one _
    _ ≤ f x₀ := hmax x

private theorem envelopeQ_ge_point {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) (x y : Vec n) :
    f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ envelopeQ f Γ y :=
  le_ciSup (envelopeQ_bddAbove hf hΓ y) x

private theorem envelopeQ_ge_self {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) (y : Vec n) :
    f y ≤ envelopeQ f Γ y := by
  have h := envelopeQ_ge_point hf hΓ y y
  simpa [sub_self, quadForm, dot, Matrix.mulVec_zero] using h

private theorem envelopeQ_pos {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) (y : Vec n) :
    0 < envelopeQ f Γ y := by
  obtain ⟨x₀, hx₀, _⟩ := hf.mode
  exact lt_of_lt_of_le (mul_pos hx₀ (Real.exp_pos _)) (envelopeQ_ge_point hf hΓ x₀ y)

private theorem envelopeQ_upperSemicontinuous {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    UpperSemicontinuous (envelopeQ f Γ) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro t
  change IsClosed {y : Vec n | t ≤ envelopeQ f Γ y}
  by_cases ht : t ≤ 0
  · have huniv : {y : Vec n | t ≤ envelopeQ f Γ y} = Set.univ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ht.trans (envelopeQ_pos hf hΓ y).le
    rw [huniv]; exact isClosed_univ
  · push Not at ht
    have hcomp_half : IsCompact {x : Vec n | t / 2 ≤ f x} :=
      LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave (half_pos ht)
    have hcont_exp : Continuous (fun p : Vec n × Vec n =>
        Real.exp (-(quadForm Γ⁻¹ (p.1 - p.2)) / 4)) := by
      refine Real.continuous_exp.comp (Continuous.div_const (Continuous.neg ?_) 4)
      simp only [quadForm, dot, Matrix.mulVec, dotProduct]
      fun_prop
    have hEq : {y : Vec n | t ≤ envelopeQ f Γ y} =
        Prod.fst '' {p : Vec n × Vec n |
          p.2 ∈ {x : Vec n | t / 2 ≤ f x} ∧
          t ≤ f p.2 * Real.exp (-(quadForm Γ⁻¹ (p.1 - p.2)) / 4)} := by
      ext y
      constructor
      · intro hy
        have hlt : t / 2 < envelopeQ f Γ y := by linarith [show t ≤ envelopeQ f Γ y from hy]
        obtain ⟨x₁, hx₁⟩ := exists_lt_of_lt_ciSup hlt
        have hx₁_mem : t / 2 ≤ f x₁ := by
          have hq : 0 ≤ quadForm Γ⁻¹ (y - x₁) :=
            posSemidef_quadForm_nonneg (posDef_inv hΓ).posSemidef _
          have hexp : Real.exp (-(quadForm Γ⁻¹ (y - x₁)) / 4) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith)
          have := mul_le_mul_of_nonneg_left hexp (hf.nonneg x₁)
          linarith
        have hne : {x : Vec n | t / 2 ≤ f x}.Nonempty := ⟨x₁, hx₁_mem⟩
        have husc_y : UpperSemicontinuous (fun x : Vec n =>
            f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)) := by
          intro x c hc
          have h1 := hf.upper x
          -- Product of nonnegative USC function and positive continuous function is USC:
          set e := Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)
          have he : 0 < e := Real.exp_pos _
          have hcont_x : Continuous (fun z : Vec n => Real.exp (-(quadForm Γ⁻¹ (y - z)) / 4)) :=
            hcont_exp.comp (continuous_const.prodMk continuous_id)
          by_cases hfx : f x = 0
          · have hcpos : 0 < c := by simpa [hfx] using hc
            have hlt1 : f x < c / (2 * e) := by rw [hfx]; positivity
            have hnb1 := hf.upper x (c / (2 * e)) hlt1
            have hnb2 := hcont_x.continuousAt.eventually (Iio_mem_nhds (show e < 2 * e by linarith))
            filter_upwards [hnb1, hnb2] with z hz1 hz2
            exact lt_of_lt_of_le
              (mul_lt_mul_of_pos_right hz1 (Real.exp_pos _))
              ((mul_le_mul_of_nonneg_left hz2.le (by positivity)).trans
                (le_of_eq (div_mul_cancel₀ c (by positivity))))
          · have hfe : f x * e < c := hc
            obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, (f x + δ) * (e + δ) < c := by
              have hcont_p : Continuous (fun d : ℝ => (f x + d) * (e + d)) := by fun_prop
              have hnh := hcont_p.continuousAt.eventually
                (Iio_mem_nhds (show (f x + 0) * (e + 0) < c by simpa using hfe))
              rw [Metric.eventually_nhds_iff] at hnh
              obtain ⟨r, hr, hball⟩ := hnh
              refine ⟨r / 2, half_pos hr, hball ?_⟩
              simp [abs_of_pos hr, half_lt_self hr]
            have hnb1 := hf.upper x (f x + δ) (by linarith)
            have hnb2 := hcont_x.continuousAt.eventually (Iio_mem_nhds (show e < e + δ by linarith))
            filter_upwards [hnb1, hnb2] with z hz1 hz2
            exact lt_trans (mul_lt_mul'' hz1 hz2 (hf.nonneg z) (Real.exp_pos _).le) hδ
        obtain ⟨x_max, hx_mem, hx_max⟩ :=
          UpperSemicontinuousOn.exists_isMaxOn hne hcomp_half (husc_y.upperSemicontinuousOn _)
        have hall : ∀ x : Vec n,
            f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤
            f x_max * Real.exp (-(quadForm Γ⁻¹ (y - x_max)) / 4) := fun x => by
          by_cases hx : t / 2 ≤ f x
          · exact hx_max hx
          · push Not at hx
            have hq : 0 ≤ quadForm Γ⁻¹ (y - x) :=
              posSemidef_quadForm_nonneg (posDef_inv hΓ).posSemidef _
            have hexp : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith)
            have h1 : f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ t / 2 := by
              calc f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)
                  ≤ f x * 1 := mul_le_mul_of_nonneg_left hexp (hf.nonneg x)
                _ ≤ t / 2 := by linarith
            exact h1.trans (hx₁.le.trans (hx_max hx₁_mem))
        have hsup_le : envelopeQ f Γ y ≤ f x_max * Real.exp (-(quadForm Γ⁻¹ (y - x_max)) / 4) :=
          ciSup_le hall
        exact ⟨(y, x_max), ⟨hx_mem, hy.trans hsup_le⟩, rfl⟩
      · rintro ⟨⟨y', x⟩, ⟨_, htx⟩, rfl⟩
        exact htx.trans (envelopeQ_ge_point hf hΓ x y')
    rw [hEq]
    -- Show the set is closed and its second projection is compact, hence first projection is closed!
    have hclosed_prod : IsClosed {p : Vec n × Vec n |
        p.2 ∈ {x : Vec n | t / 2 ≤ f x} ∧
        t ≤ f p.2 * Real.exp (-(quadForm Γ⁻¹ (p.1 - p.2)) / 4)} := by
      have husc_prod : UpperSemicontinuous (fun p : Vec n × Vec n =>
          f p.2 * Real.exp (-(quadForm Γ⁻¹ (p.1 - p.2)) / 4)) := by
        intro p c hc
        set e := Real.exp (-(quadForm Γ⁻¹ (p.1 - p.2)) / 4)
        have he : 0 < e := Real.exp_pos _
        by_cases hfp : f p.2 = 0
        · have hcpos : 0 < c := by simpa [hfp] using hc
          have hnb1 := continuous_snd.continuousAt.eventually
            (hf.upper p.2 (c / (2 * e)) (show f p.2 < c / (2 * e) by rw [hfp]; positivity))
          have hnb2 := hcont_exp.continuousAt.eventually
            (Iio_mem_nhds (show e < 2 * e by linarith))
          filter_upwards [hnb1, hnb2] with q hq1 hq2
          exact lt_of_lt_of_le
            (mul_lt_mul_of_pos_right hq1 (Real.exp_pos _))
            ((mul_le_mul_of_nonneg_left hq2.le (by positivity)).trans
              (le_of_eq (div_mul_cancel₀ c (by positivity))))
        · have hfe : f p.2 * e < c := hc
          obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, (f p.2 + δ) * (e + δ) < c := by
            have hcont_d : Continuous (fun d : ℝ => (f p.2 + d) * (e + d)) := by fun_prop
            have hnh := hcont_d.continuousAt.eventually
              (Iio_mem_nhds (show (f p.2 + 0) * (e + 0) < c by simpa using hfe))
            rw [Metric.eventually_nhds_iff] at hnh
            obtain ⟨r, hr, hball⟩ := hnh
            refine ⟨r / 2, half_pos hr, hball ?_⟩
            simp [abs_of_pos hr, half_lt_self hr]
          have hnb1 := continuous_snd.continuousAt.eventually (hf.upper p.2 (f p.2 + δ) (by linarith))
          have hnb2 := hcont_exp.continuousAt.eventually (Iio_mem_nhds (show e < e + δ by linarith))
          filter_upwards [hnb1, hnb2] with q hq1 hq2
          exact lt_trans (mul_lt_mul'' hq1 hq2 (hf.nonneg q.2) (Real.exp_pos _).le) hδ
      exact (hcomp_half.isClosed.preimage continuous_snd).inter (husc_prod.isClosed_preimage t)
    -- `Prod.fst` is a closed map on `univ ×ˢ K` since `K` is compact:
    rw [← isSeqClosed_iff_isClosed]
    intro yseq y hmem htend
    choose xseq hxseq using fun k => hmem k
    have hx_in : ∀ k, (xseq k).2 ∈ {x : Vec n | t / 2 ≤ f x} := fun k => (hxseq k).1.1
    have hx_fst : ∀ k, (xseq k).1 = yseq k := fun k => (hxseq k).2
    obtain ⟨x_lim, hx_lim_mem, φ, hφ_mono, hx_tend⟩ :=
      hcomp_half.tendsto_subseq hx_in
    have hp_tend : Tendsto (fun k => xseq (φ k)) atTop (𝓝 (y, x_lim)) := by
      have h1 : Tendsto (fun k => (xseq (φ k)).1) atTop (𝓝 y) := by
        simp_rw [hx_fst]; exact htend.comp hφ_mono.tendsto_atTop
      exact h1.prodMk_nhds hx_tend
    have hp_mem : (y, x_lim) ∈ {p : Vec n × Vec n |
        p.2 ∈ {x : Vec n | t / 2 ≤ f x} ∧
        t ≤ f p.2 * Real.exp (-(quadForm Γ⁻¹ (p.1 - p.2)) / 4)} :=
      hclosed_prod.mem_of_tendsto hp_tend (Eventually.of_forall fun k => (hxseq (φ k)).1)
    exact ⟨(y, x_lim), hp_mem, rfl⟩

private theorem integrable_envelopeQ {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    Integrable (envelopeQ f Γ) volume := by
  obtain ⟨A, c, hA, hc, hdec⟩ := hf.exp_decay
  obtain ⟨x₀, hx₀, hmax⟩ := hf.mode
  obtain ⟨l, _, hl, _, hq_bounds⟩ := quadForm_posDef_bounds (posDef_inv hΓ)
  -- `‖z‖ ≤ √(euclidNormSq z)` (since `‖z‖ = max_i |z i|` on `Fin n → ℝ`)
  have hnorm_le_euclid : ∀ z : Vec n, ‖z‖ ^ 2 ≤ euclidNormSq z := fun z => by
    have h1 : ‖z‖ ≤ Real.sqrt (euclidNormSq z) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i))
    have h2 := mul_self_le_mul_self (norm_nonneg z) h1
    rwa [← sq, Real.mul_self_sqrt (euclidNormSq_nonneg z)] at h2
  -- Quadratic vs linear: `l/16 * r^2 - (c/2) * r ≥ -c^2 / l`
  let B : ℝ := max A (f x₀ * Real.exp (c ^ 2 / l))
  have hB : 0 < B := lt_of_lt_of_le hA (le_max_left _ _)
  have hdom : ∀ y : Vec n, envelopeQ f Γ y ≤
      B * ∏ i : Fin n, Real.exp (-(c / (2 * (max n 1 : ℝ))) * |y i|) := by
    intro y
    have hprod_ge : Real.exp (-(c / 2) * ‖y‖) ≤
        ∏ i : Fin n, Real.exp (-(c / (2 * (max n 1 : ℝ))) * |y i|) := by
      rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr; rw [← Finset.mul_sum]
      have hsum_le : (∑ i : Fin n, |y i|) ≤ (max n 1 : ℝ) * ‖y‖ := by
        calc (∑ i : Fin n, |y i|)
            ≤ ∑ _i : Fin n, ‖y‖ := Finset.sum_le_sum fun i _ => by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
          _ = (n : ℝ) * ‖y‖ := by simp
          _ ≤ (max n 1 : ℝ) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left n 1) (norm_nonneg y)
      have hnpos : (0 : ℝ) < (max n 1 : ℝ) := by positivity
      have hdiv : (∑ i : Fin n, |y i|) / (max n 1 : ℝ) ≤ ‖y‖ :=
        (div_le_iff₀ hnpos).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ c / 2)
      have heq : -(c / (2 * (max n 1 : ℝ))) * ∑ i : Fin n, |y i| =
          -(c / 2 * ((∑ i : Fin n, |y i|) / (max n 1 : ℝ))) := by ring
      linarith
    suffices h1 : envelopeQ f Γ y ≤ B * Real.exp (-(c / 2) * ‖y‖) by
      exact h1.trans (mul_le_mul_of_nonneg_left hprod_ge hB.le)
    refine ciSup_le fun x => ?_
    by_cases hxy : ‖y‖ / 2 ≤ ‖x‖
    · have hq : 0 ≤ quadForm Γ⁻¹ (y - x) := posSemidef_quadForm_nonneg (posDef_inv hΓ).posSemidef _
      have hexp1 : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      calc f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)
          ≤ f x * 1 := mul_le_mul_of_nonneg_left hexp1 (hf.nonneg x)
        _ = f x := mul_one _
        _ ≤ A * Real.exp (-c * ‖x‖) := hdec x
        _ ≤ B * Real.exp (-(c / 2) * ‖y‖) := by
            refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hB.le
            nlinarith
    · push Not at hxy
      have hdiff : ‖y‖ / 2 ≤ ‖y - x‖ := by
        have htri := norm_add_le (y - x) x
        rw [sub_add_cancel] at htri
        linarith
      have hq : l * (‖y‖ / 2) ^ 2 ≤ quadForm Γ⁻¹ (y - x) := by
        calc l * (‖y‖ / 2) ^ 2
            ≤ l * ‖y - x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiff 2) hl.le
          _ ≤ l * euclidNormSq (y - x) :=
              mul_le_mul_of_nonneg_left (hnorm_le_euclid (y - x)) hl.le
          _ ≤ quadForm Γ⁻¹ (y - x) := (hq_bounds (y - x)).1
      have hquad_lin : -(quadForm Γ⁻¹ (y - x)) / 4 ≤ c ^ 2 / l - (c / 2) * ‖y‖ := by
        have hsq : 0 ≤ (Real.sqrt l * ‖y‖ / 4 - c / Real.sqrt l) ^ 2 := sq_nonneg _
        have hsqrt : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
        have hsqrt_ne : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
        have hexpand : (Real.sqrt l * ‖y‖ / 4 - c / Real.sqrt l) ^ 2 =
            l * ‖y‖ ^ 2 / 16 - (c / 2) * ‖y‖ + c ^ 2 / l := by
          field_simp [hsqrt_ne]
          rw [show (Real.sqrt l) ^ 2 = l from hsqrt]
          ring
        rw [hexpand] at hsq
        linarith
      calc f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)
          ≤ f x₀ * Real.exp (c ^ 2 / l - (c / 2) * ‖y‖) :=
            mul_le_mul (hmax x) (Real.exp_le_exp.mpr hquad_lin) (Real.exp_pos _).le hx₀.le
        _ = (f x₀ * Real.exp (c ^ 2 / l)) * Real.exp (-(c / 2) * ‖y‖) := by
            rw [sub_eq_add_neg, Real.exp_add, mul_assoc, neg_mul]
        _ ≤ B * Real.exp (-(c / 2) * ‖y‖) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hint_prod : Integrable (fun y : Vec n =>
      B * ∏ i : Fin n, Real.exp (-(c / (2 * (max n 1 : ℝ))) * |y i|)) volume :=
    (Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) =>
      Real.exp (-(c / (2 * (max n 1 : ℝ))) * |t|))
      (fun _ => integrable_exp_neg_abs (by positivity))).const_mul B
  refine hint_prod.mono' (envelopeQ_upperSemicontinuous hf hΓ).measurable.aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (envelopeQ_pos hf hΓ y).le]
  exact hdom y

private theorem integral_envelopeQ_pos {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    0 < ∫ y : Vec n, envelopeQ f Γ y := by
  have h1 : (1 : ℝ) ≤ ∫ y : Vec n, envelopeQ f Γ y := by
    rw [← hf.mass]
    exact integral_mono hf.law.integrable (integrable_envelopeQ hf hΓ) (envelopeQ_ge_self hf hΓ)
  linarith

private theorem integrable_log_envelopeQ {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef)
    {ν : Measure (Vec n)} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun y : Vec n => euclidNormSq y) ν) :
    Integrable (fun y : Vec n => Real.log (envelopeQ f Γ y)) ν := by
  obtain ⟨x₀, hx₀, hmax⟩ := hf.mode
  obtain ⟨_, u, _, hu, hq_bounds⟩ := quadForm_posDef_bounds (posDef_inv hΓ)
  have hmeas : AEStronglyMeasurable (fun y => Real.log (envelopeQ f Γ y)) ν :=
    ((envelopeQ_upperSemicontinuous hf hΓ).measurable.log).aestronglyMeasurable
  have hdom_int : Integrable (fun y : Vec n =>
      |Real.log (f x₀)| + (u / 2) * euclidNormSq y + (u / 2) * euclidNormSq x₀) ν :=
    ((integrable_const _).add (hν2.const_mul (u / 2))).add (integrable_const _)
  refine hdom_int.mono' hmeas (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hup : Real.log (envelopeQ f Γ y) ≤ Real.log (f x₀) :=
    Real.log_le_log (envelopeQ_pos hf hΓ y) (envelopeQ_le_mode hf hΓ hmax y)
  have hlo : Real.log (f x₀) - quadForm Γ⁻¹ (y - x₀) / 4 ≤ Real.log (envelopeQ f Γ y) := by
    have hpt := envelopeQ_ge_point hf hΓ x₀ y
    have hlog := Real.log_le_log (mul_pos hx₀ (Real.exp_pos _)) hpt
    rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith
  have hq_le : quadForm Γ⁻¹ (y - x₀) / 4 ≤ (u / 2) * euclidNormSq y + (u / 2) * euclidNormSq x₀ := by
    have h1 := (hq_bounds (y - x₀)).2
    have h2 : euclidNormSq (y - x₀) ≤ 2 * euclidNormSq y + 2 * euclidNormSq x₀ := by
      simp only [euclidNormSq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (y i + x₀ i)]
    nlinarith
  have habs_le : -|Real.log (f x₀)| ≤ Real.log (f x₀) := neg_abs_le _
  have habs_ge : Real.log (f x₀) ≤ |Real.log (f x₀)| := le_abs_self _
  have hnn1 : 0 ≤ (u / 2) * euclidNormSq y := mul_nonneg (by positivity) (euclidNormSq_nonneg y)
  have hnn2 : 0 ≤ (u / 2) * euclidNormSq x₀ := mul_nonneg (by positivity) (euclidNormSq_nonneg x₀)
  constructor <;> linarith

end EnvelopeRegularity

/-! ## Conditional Jensen via Supporting Affine Minorants -/

section ConditionalJensen

variable {n : ℕ}

private theorem condMean_dot_eq {π : Measure (Vec n × Vec n)} {μ_X : Vec n → Vec n}
    (hμ : IsCondMean π μ_X)
    (hx_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i) π)
    (v : Vec n) {A : Set (Vec n)} (hA : MeasurableSet A) :
    (∫ z in Prod.snd ⁻¹' A, dot v z.1 ∂π) = ∫ z in Prod.snd ⁻¹' A, dot v (μ_X z.2) ∂π := by
  have hμ_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => μ_X z.2 i) π := fun i => by
    refine hμ.integrable.mono'
      ((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd)).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ => sq_nonneg (μ_X z.2 j)) (Finset.mem_univ i))
  simp only [dot]
  rw [integral_finsetSum _ fun i _ => ((hx_int i).const_mul (v i)).integrableOn,
    integral_finsetSum _ fun i _ => ((hμ_int i).const_mul (v i)).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, hμ.condEq i A hA]

/-- Finite-maximum conditional Jensen: for any finite family of affine functions `L_k(x) = α_k + v_k · x`,
if `L_k(z.1) ≤ g(z.1)` a.e. under `π`, then `∫ max_{k ≤ N} L_k(μ_X z.2) ∂π ≤ ∫ g(z.1) ∂π`. -/
private theorem condMean_finset_max_affine {π : Measure (Vec n × Vec n)} [IsProbabilityMeasure π]
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X)
    (hx_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i) π)
    {N : ℕ} (α : Fin (N + 1) → ℝ) (v : Fin (N + 1) → Vec n)
    {g : Vec n × Vec n → ℝ} (hg_int : Integrable g π)
    (hbound : ∀ k : Fin (N + 1), ∀ᵐ z ∂π, α k + dot (v k) z.1 ≤ g z) :
    (∫ z, Finset.univ.sup' Finset.univ_nonempty (fun k => α k + dot (v k) (μ_X z.2)) ∂π) ≤
      ∫ z, g z ∂π := by
  let L : Fin (N + 1) → Vec n → ℝ := fun k x => α k + dot (v k) x
  let M : Vec n → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty (fun k => L k x)
  have hL_cont : ∀ k, Continuous (L k) := fun k => by
    simp only [L, dot]; fun_prop
  have hL_meas : ∀ k, Measurable (fun y => L k (μ_X y)) := fun k =>
    (hL_cont k).measurable.comp hμ.measurable
  have hM_meas : Measurable (fun y => M (μ_X y)) := by
    have heq : (fun y => M (μ_X y)) = Finset.univ.sup' Finset.univ_nonempty (fun k y => L k (μ_X y)) := by
      funext y; simp [M, Finset.sup'_apply]
    rw [heq]
    exact Finset.measurable_sup' Finset.univ_nonempty fun k _ => hL_meas k
  -- Partition `Vec n` into measurable sets `A k` where `k` is the first index attaining `M`:
  let A : Fin (N + 1) → Set (Vec n) := fun k =>
    {y : Vec n | L k (μ_X y) = M (μ_X y) ∧ ∀ j : Fin (N + 1), j < k → L j (μ_X y) < M (μ_X y)}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k => by
    change MeasurableSet ({y : Vec n | L k (μ_X y) = M (μ_X y)} ∩
      {y : Vec n | ∀ j : Fin (N + 1), j < k → L j (μ_X y) < M (μ_X y)})
    refine (measurableSet_eq_fun (hL_meas k) hM_meas).inter ?_
    have : {y : Vec n | ∀ j : Fin (N + 1), j < k → L j (μ_X y) < M (μ_X y)} =
        ⋂ j : Fin (N + 1), ⋂ (_ : j < k), {y : Vec n | L j (μ_X y) < M (μ_X y)} := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hL_meas j) hM_meas
  have hA_disj : Pairwise (fun k₁ k₂ =>
      Disjoint ((Prod.snd : Vec n × Vec n → Vec n) ⁻¹' A k₁)
        ((Prod.snd : Vec n × Vec n → Vec n) ⁻¹' A k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro z hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hz₂.2 k₁ hlt).ne hz₁.1
    · exact (hz₁.2 k₂ hgt).ne hz₂.1
  have hA_cover : (⋃ k : Fin (N + 1), (Prod.snd : Vec n × Vec n → Vec n) ⁻¹' A k) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => L k (μ_X z.2))
    let S : Finset (Fin (N + 1)) := Finset.univ.filter (fun k => L k (μ_X z.2) = M (μ_X z.2))
    have hSne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩
    let kmin := S.min' hSne
    have hkmin_mem := Finset.mem_filter.mp (S.min'_mem hSne)
    refine ⟨kmin, hkmin_mem.2, fun j hj => ?_⟩
    have hle : L j (μ_X z.2) ≤ M (μ_X z.2) := Finset.le_sup' (fun k => L k (μ_X z.2)) (Finset.mem_univ j)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    exact (not_le_of_gt hj) (S.min'_le j hjS)
  have hμ_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => μ_X z.2 i) π := fun i => by
    refine hμ.integrable.mono'
      ((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd)).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ => sq_nonneg (μ_X z.2 j)) (Finset.mem_univ i))
  have hLμ_int : ∀ k, Integrable (fun z : Vec n × Vec n => L k (μ_X z.2)) π := fun k =>
    (integrable_const (α k)).add
      (integrable_finsetSum _ fun i _ => (hμ_int i).const_mul (v k i))
  have hLx_int : ∀ k, Integrable (fun z : Vec n × Vec n => L k z.1) π := fun k =>
    (integrable_const (α k)).add
      (integrable_finsetSum _ fun i _ => (hx_int i).const_mul (v k i))
  have hM_int : Integrable (fun z : Vec n × Vec n => M (μ_X z.2)) π := by
    have hdom : Integrable (fun z : Vec n × Vec n => ∑ k : Fin (N + 1), |L k (μ_X z.2)|) π :=
      integrable_finsetSum _ fun k _ => (hLμ_int k).abs
    refine hdom.mono' (hM_meas.comp measurable_snd).aestronglyMeasurable (.of_forall fun z => ?_)
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => L k (μ_X z.2))
    rw [Real.norm_eq_abs]
    change |M (μ_X z.2)| ≤ _
    rw [show M (μ_X z.2) = L k₀ (μ_X z.2) from hk₀]
    exact Finset.single_le_sum (f := fun k => |L k (μ_X z.2)|) (fun k _ => abs_nonneg _) (Finset.mem_univ k₀)
  have hsum_fn : ∀ (h : Vec n × Vec n → ℝ), Integrable h π →
      (∫ z, h z ∂π) = ∑ k : Fin (N + 1), ∫ z in Prod.snd ⁻¹' A k, h z ∂π := by
    intro h hh
    have hfin : ∀ S : Finset (Fin (N + 1)),
        (∫ z in (⋃ k ∈ S, (Prod.snd : Vec n × Vec n → Vec n) ⁻¹' A k), h z ∂π) =
          ∑ k ∈ S, ∫ z in Prod.snd ⁻¹' A k, h z ∂π := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
        have hdisj : Disjoint ((Prod.snd : Vec n × Vec n → Vec n) ⁻¹' A a)
            (⋃ k ∈ S, (Prod.snd : Vec n × Vec n → Vec n) ⁻¹' A k) := by
          rw [Set.disjoint_iUnion₂_right]
          intro k hk
          exact hA_disj fun heq => ha (heq ▸ hk)
        exact setIntegral_union hdisj
          (MeasurableSet.biUnion S.countable_toSet fun k _ => (hA_meas k).preimage measurable_snd)
          hh.integrableOn hh.integrableOn
    have hall := hfin Finset.univ
    simp only [Finset.mem_univ, Set.iUnion_true] at hall
    rw [← setIntegral_univ, ← hA_cover, hall]
  have hsum_lhs : (∫ z, M (μ_X z.2) ∂π) =
      ∑ k : Fin (N + 1), ∫ z in Prod.snd ⁻¹' A k, M (μ_X z.2) ∂π := hsum_fn _ hM_int
  have hsum_rhs : (∫ z, g z ∂π) =
      ∑ k : Fin (N + 1), ∫ z in Prod.snd ⁻¹' A k, g z ∂π := hsum_fn _ hg_int
  rw [hsum_lhs, hsum_rhs]
  refine Finset.sum_le_sum fun k _ => ?_
  have hpiece : (∫ z in Prod.snd ⁻¹' A k, M (μ_X z.2) ∂π) =
      ∫ z in Prod.snd ⁻¹' A k, L k (μ_X z.2) ∂π :=
    setIntegral_congr_fun ((hA_meas k).preimage measurable_snd) fun z hz => hz.1.symm
  rw [hpiece]
  have hcond : (∫ z in Prod.snd ⁻¹' A k, L k (μ_X z.2) ∂π) =
      ∫ z in Prod.snd ⁻¹' A k, L k z.1 ∂π := by
    simp only [L]
    have hdotμ : IntegrableOn (fun z : Vec n × Vec n => dot (v k) (μ_X z.2)) (Prod.snd ⁻¹' A k) π :=
      (integrable_finsetSum Finset.univ fun i _ => (hμ_int i).const_mul (v k i)).integrableOn
    have hdotx : IntegrableOn (fun z : Vec n × Vec n => dot (v k) z.1) (Prod.snd ⁻¹' A k) π :=
      (integrable_finsetSum Finset.univ fun i _ => (hx_int i).const_mul (v k i)).integrableOn
    rw [integral_add (integrable_const _).integrableOn hdotμ,
      integral_add (integrable_const _).integrableOn hdotx,
      condMean_dot_eq hμ hx_int (v k) (hA_meas k)]
  rw [hcond]
  exact setIntegral_mono_ae_restrict (hLx_int k).integrableOn hg_int.integrableOn
    (ae_restrict_of_ae (hbound k))

/-- Conditional Jensen for `(dot u ·)^2` (gives both `L²`-integrability of `μ_X` and
`E[(u · μ_X(Y))^2] ≤ E[(u · X)^2]`). -/
private theorem condMean_jensen_sq {π : Measure (Vec n × Vec n)} [IsProbabilityMeasure π]
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X)
    (hx_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i) π)
    (u : Vec n) (hsq_int : Integrable (fun z : Vec n × Vec n => (dot u z.1) ^ 2) π) :
    Integrable (fun z : Vec n × Vec n => (dot u (μ_X z.2)) ^ 2) π ∧
      (∫ z, (dot u (μ_X z.2)) ^ 2 ∂π) ≤ ∫ z, (dot u z.1) ^ 2 ∂π := by
  -- Use `t^2 = ⨆ q : ℚ, (2 * q * t - q^2)` via an enumeration `q : ℕ → ℚ` with `q 0 = 0`!
  let enumQ : ℕ → ℚ := fun k =>
    if k = 0 then 0 else Encodable.decode (α := ℚ) (k - 1) |>.getD 0
  have henum_surj : ∀ r : ℚ, ∃ k : ℕ, enumQ k = r := fun r => by
    refine ⟨Encodable.encode r + 1, ?_⟩
    simp [enumQ, Encodable.encodek]
  have henum0 : enumQ 0 = 0 := rfl
  let M : ℕ → Vec n → ℝ := fun N x =>
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) =>
      -(enumQ k : ℝ) ^ 2 + dot ((2 * (enumQ k : ℝ)) • u) x)
  have hM_nn : ∀ N x, 0 ≤ M N x := fun N x => by
    have h0 := Finset.le_sup' (fun k : Fin (N + 1) =>
      -(enumQ k : ℝ) ^ 2 + dot ((2 * (enumQ k : ℝ)) • u) x) (Finset.mem_univ (0 : Fin (N + 1)))
    have hval : -(enumQ (0 : Fin (N + 1)) : ℝ) ^ 2 + dot ((2 * (enumQ (0 : Fin (N + 1)) : ℝ)) • u) x = 0 := by
      simp [henum0, dot]
    exact hval.symm.le.trans h0
  have hM_mono : Monotone (fun N x => ENNReal.ofReal (M N x)) := by
    intro N₁ N₂ hN x
    apply ENNReal.ofReal_le_ofReal
    refine Finset.sup'_le _ _ fun k _ => ?_
    let k' : Fin (N₂ + 1) := ⟨k.val, by omega⟩
    exact Finset.le_sup' (fun j : Fin (N₂ + 1) =>
      -(enumQ j : ℝ) ^ 2 + dot ((2 * (enumQ j : ℝ)) • u) x) (Finset.mem_univ k')
  have hM_sup : ∀ x : Vec n, (⨆ N : ℕ, ENNReal.ofReal (M N x)) = ENNReal.ofReal ((dot u x) ^ 2) := by
    intro x
    apply le_antisymm
    · refine iSup_le fun N => ENNReal.ofReal_le_ofReal (Finset.sup'_le _ _ fun k _ => ?_)
      rw [dot_smul_left]
      nlinarith [sq_nonneg (dot u x - (enumQ k : ℝ))]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show dot u x - Real.sqrt (ε : ℝ) < dot u x + Real.sqrt (ε : ℝ) by
          linarith [Real.sqrt_pos.mpr hε'])
      obtain ⟨N, hN⟩ := henum_surj q
      have hdiff_sq : ((q : ℝ) - dot u x) ^ 2 ≤ (ε : ℝ) := by
        have habs : |(q : ℝ) - dot u x| ≤ Real.sqrt (ε : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        have hsq : |(q : ℝ) - dot u x| ^ 2 ≤ (Real.sqrt (ε : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs, Real.sq_sqrt hε'.le] at hsq
      have hle_M : (dot u x) ^ 2 - (ε : ℝ) ≤ M N x := by
        have hN_le : -(enumQ N : ℝ) ^ 2 + dot ((2 * (enumQ N : ℝ)) • u) x ≤ M N x :=
          Finset.le_sup' (fun k : Fin (N + 1) =>
            -(enumQ k : ℝ) ^ 2 + dot ((2 * (enumQ k : ℝ)) • u) x)
            (Finset.mem_univ (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)))
        rw [hN, dot_smul_left] at hN_le
        nlinarith [hdiff_sq]
      calc ENNReal.ofReal ((dot u x) ^ 2)
          = ENNReal.ofReal (((dot u x) ^ 2 - (ε : ℝ)) + (ε : ℝ)) := by ring_nf
        _ ≤ ENNReal.ofReal ((dot u x) ^ 2 - (ε : ℝ)) + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal (M N x) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]
            exact add_le_add (ENNReal.ofReal_le_ofReal hle_M) le_rfl
        _ ≤ (⨆ k : ℕ, ENNReal.ofReal (M k x)) + (ε : ℝ≥0∞) :=
            add_le_add (le_iSup (fun k => ENNReal.ofReal (M k x)) N) le_rfl
  have hM_meas : ∀ N, Measurable (fun z : Vec n × Vec n => ENNReal.ofReal (M N (μ_X z.2))) := fun N => by
    refine ENNReal.measurable_ofReal.comp ?_
    have heq : (fun z : Vec n × Vec n => M N (μ_X z.2)) =
        Finset.univ.sup' Finset.univ_nonempty (fun (k : Fin (N + 1)) (z : Vec n × Vec n) =>
          -(enumQ k : ℝ) ^ 2 + dot ((2 * (enumQ k : ℝ)) • u) (μ_X z.2)) := by
      funext z; simp [M, Finset.sup'_apply]
    rw [heq]
    refine Finset.measurable_sup' Finset.univ_nonempty fun k _ => ?_
    have hc : Continuous (fun x : Vec n => -(enumQ k : ℝ) ^ 2 + dot ((2 * (enumQ k : ℝ)) • u) x) := by
      simp only [dot]; fun_prop
    exact hc.measurable.comp (hμ.measurable.comp measurable_snd)
  have hM_bound : ∀ N, (∫⁻ z, ENNReal.ofReal (M N (μ_X z.2)) ∂π) ≤
      ENNReal.ofReal (∫ z, (dot u z.1) ^ 2 ∂π) := by
    intro N
    have hM_int : Integrable (fun z : Vec n × Vec n => M N (μ_X z.2)) π := by
      have hμ_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => μ_X z.2 i) π := fun i => by
        refine hμ.integrable.mono'
          ((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd)).aestronglyMeasurable
          (.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun j _ => sq_nonneg (μ_X z.2 j)) (Finset.mem_univ i))
      have hL_int : ∀ k : Fin (N + 1),
          Integrable (fun z : Vec n × Vec n => -(enumQ k : ℝ) ^ 2 + dot ((2 * (enumQ k : ℝ)) • u) (μ_X z.2)) π :=
        fun k => (integrable_const _).add
          (integrable_finsetSum _ fun i _ => (hμ_int i).const_mul _)
      refine (integrable_finsetSum Finset.univ fun k _ => (hL_int k).abs).mono' ?_ (.of_forall fun z => ?_)
      · have heq : (fun z : Vec n × Vec n => M N (μ_X z.2)) =
            Finset.univ.sup' Finset.univ_nonempty (fun (k : Fin (N + 1)) (z : Vec n × Vec n) =>
              -(enumQ k : ℝ) ^ 2 + dot ((2 * (enumQ k : ℝ)) • u) (μ_X z.2)) := by
          funext z; simp [M, Finset.sup'_apply]
        rw [heq]
        refine (Finset.measurable_sup' Finset.univ_nonempty fun k _ => ?_).aestronglyMeasurable
        have hc : Continuous (fun x : Vec n => -(enumQ k : ℝ) ^ 2 + dot ((2 * (enumQ k : ℝ)) • u) x) := by
          simp only [dot]; fun_prop
        exact hc.measurable.comp (hμ.measurable.comp measurable_snd)
      · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun k : Fin (N + 1) => -(enumQ k : ℝ) ^ 2 + dot ((2 * (enumQ k : ℝ)) • u) (μ_X z.2))
        rw [Real.norm_eq_abs]
        rw [show M N (μ_X z.2) = -(enumQ k₀ : ℝ) ^ 2 + dot ((2 * (enumQ k₀ : ℝ)) • u) (μ_X z.2) from hk₀]
        exact Finset.single_le_sum
          (f := fun k : Fin (N + 1) => |-(enumQ k : ℝ) ^ 2 + dot ((2 * (enumQ k : ℝ)) • u) (μ_X z.2)|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ k₀)
    rw [← ofReal_integral_eq_lintegral_ofReal hM_int (.of_forall fun z => hM_nn N (μ_X z.2))]
    apply ENNReal.ofReal_le_ofReal
    exact condMean_finset_max_affine hμ hx_int
      (fun k : Fin (N + 1) => -(enumQ k : ℝ) ^ 2)
      (fun k : Fin (N + 1) => (2 * (enumQ k : ℝ)) • u)
      hsq_int (fun k => .of_forall fun z => by
        rw [dot_smul_left]; nlinarith [sq_nonneg (dot u z.1 - (enumQ k : ℝ))])
  have hlint : (∫⁻ z, ENNReal.ofReal ((dot u (μ_X z.2)) ^ 2) ∂π) ≤
      ENNReal.ofReal (∫ z, (dot u z.1) ^ 2 ∂π) := by
    have hEq : (fun z : Vec n × Vec n => ENNReal.ofReal ((dot u (μ_X z.2)) ^ 2)) =
        fun z => ⨆ N : ℕ, ENNReal.ofReal (M N (μ_X z.2)) := by
      funext z; exact (hM_sup (μ_X z.2)).symm
    rw [hEq, lintegral_iSup hM_meas (fun N₁ N₂ hN z => hM_mono hN (μ_X z.2))]
    exact iSup_le hM_bound
  have hmeas_sq : AEStronglyMeasurable (fun z : Vec n × Vec n => (dot u (μ_X z.2)) ^ 2) π := by
    have hc : Continuous (fun x : Vec n => (dot u x) ^ 2) := by simp only [dot]; fun_prop
    exact (hc.measurable.comp (hμ.measurable.comp measurable_snd)).aestronglyMeasurable
  have hint_sq : Integrable (fun z : Vec n × Vec n => (dot u (μ_X z.2)) ^ 2) π := by
    refine ⟨hmeas_sq, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : (∫⁻ z, ‖(dot u (μ_X z.2)) ^ 2‖ₑ ∂π) =
        ∫⁻ z, ENNReal.ofReal ((dot u (μ_X z.2)) ^ 2) ∂π := by
      refine lintegral_congr fun z => ?_
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [h1]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hint_sq, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun z => sq_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z => sq_nonneg _)).mp hlint

/-- Conditional Jensen for `-log ∘ f`: for any log-concave density `f` and coupling `π` with
first marginal `f` and conditional mean `μ_X`, we have `∀ᵐ z ∂π, 0 < f (μ_X z.2)`,
`Integrable (fun z => Real.log (f (μ_X z.2))) π`, and
`∫ z, (-Real.log (f (μ_X z.2))) ∂π ≤ diffEntropy f`. -/
private theorem condMean_jensen_log {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X) :
    (∀ᵐ z ∂π, 0 < f (μ_X z.2)) ∧
    Integrable (fun z : Vec n × Vec n => Real.log (f (μ_X z.2))) π ∧
    (∫ z, (-Real.log (f (μ_X z.2))) ∂π) ≤ diffEntropy f := by
  have : IsProbabilityMeasure π := hπ.prob
  obtain ⟨x₀, hx₀_pos, hx₀_max⟩ := hf.mode
  have hlaw := hf.law
  have hmom := hf.moments
  -- First-marginal coordinate integrability and `0 < f z.1` a.e. under `π`:
  have hx_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i) π := fun i => by
    have h1 : Integrable (fun x : Vec n => x i) (LogConcaveEntropy278.densityMeasure volume f) :=
      hlaw.integrable_iff.mpr (LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i)
    rw [← hπ.fst] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hf_pos_ae : ∀ᵐ z ∂π, 0 < f z.1 := by
    have h1 : ∀ᵐ x ∂LogConcaveEntropy278.densityMeasure volume f, 0 < f x := by
      rw [LogConcaveEntropy278.densityMeasure, ae_withDensity_iff
        hf.upper.measurable.ennreal_ofReal]
      filter_upwards with x hx
      rcases (hf.nonneg x).eq_or_lt with h0 | hpos
      · exfalso; exact hx (by simp [← h0])
      · exact hpos
    rw [← hπ.fst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hlogf_int : Integrable (fun z : Vec n × Vec n => -Real.log (f z.1)) π := by
    have h1 : Integrable (fun x : Vec n => -Real.log (f x))
        (LogConcaveEntropy278.densityMeasure volume f) := by
      rw [hlaw.integrable_iff]
      refine hlaw.logInt.neg.congr (.of_forall fun x => ?_)
      simp only [Pi.neg_apply]; ring
    rw [← hπ.fst] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hlogf_val : (∫ z, (-Real.log (f z.1)) ∂π) = diffEntropy f := by
    have h1 : (∫ z, (-Real.log (f z.1)) ∂π) =
        ∫ x, (-Real.log (f x)) ∂LogConcaveEntropy278.densityMeasure volume f := by
      rw [← hπ.fst]
      exact (integral_map measurable_fst.aemeasurable
        (f := fun x : Vec n => -Real.log (f x))
        (hf.upper.measurable.log.neg).aestronglyMeasurable).symm
    rw [h1, hlaw.integral, diffEntropy, LogConcaveEntropy278.entropy, ← integral_neg]
    congr 1; funext x; ring
  -- Closed convex epigraph `E = {(x, t) | exp(-t) ≤ f x}`:
  let E : Set (Vec n × ℝ) := {p : Vec n × ℝ | Real.exp (-p.2) ≤ f p.1}
  have hE_closed : IsClosed E := by
    have hsub : IsClosed {p : Vec n × ℝ | (0 : ℝ) ≤ f p.1 - Real.exp (-p.2)} := by
      have husc : UpperSemicontinuous (fun p : Vec n × ℝ => f p.1 - Real.exp (-p.2)) := by
        intro p c hc
        have hcont : Continuous (fun q : Vec n × ℝ => Real.exp (-q.2)) :=
          Real.continuous_exp.comp continuous_snd.neg
        have hlt : f p.1 < c + Real.exp (-p.2) := by linarith
        set δ := (c + Real.exp (-p.2) - f p.1) / 2
        have hδ : 0 < δ := by positivity
        have h1 := continuous_fst.continuousAt.eventually
          (hf.upper p.1 (f p.1 + δ) (show f p.1 < f p.1 + δ by linarith))
        have h2 := hcont.continuousAt.eventually
          (Ioi_mem_nhds (show Real.exp (-p.2) - δ < Real.exp (-p.2) by linarith))
        filter_upwards [h1, h2] with q hq1 hq2
        have hq1' : f q.1 < f p.1 + δ := hq1
        have hq2' : Real.exp (-p.2) - δ < Real.exp (-q.2) := hq2
        change f q.1 - Real.exp (-q.2) < c
        dsimp only [δ] at hq1' hq2'
        linarith
      exact husc.isClosed_preimage 0
    convert hsub using 1
    ext p; simp [E, sub_nonneg]
  have hE_conv : Convex ℝ E := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change Real.exp (-(a • p₁ + b • p₂).2) ≤ f (a • p₁ + b • p₂).1
    have h1pos : 0 < f p₁.1 := lt_of_lt_of_le (Real.exp_pos _) hp₁
    have h2pos : 0 < f p₂.1 := lt_of_lt_of_le (Real.exp_pos _) hp₂
    have hlog1 : -p₁.2 ≤ Real.log (f p₁.1) := by
      have := Real.log_le_log (Real.exp_pos _) hp₁; rwa [Real.log_exp] at this
    have hlog2 : -p₂.2 ≤ Real.log (f p₂.1) := by
      have := Real.log_le_log (Real.exp_pos _) hp₂; rwa [Real.log_exp] at this
    have hpos : 0 < f (a • p₁.1 + b • p₂.1) := hf.concave.1 h1pos h2pos ha hb hab
    have hconc := hf.concave.2 h1pos h2pos ha hb hab
    simp only [smul_eq_mul] at hconc
    have hcomb : -(a * p₁.2 + b * p₂.2) ≤ Real.log (f (a • p₁.1 + b • p₂.1)) := by nlinarith
    have hexp := Real.exp_le_exp.mpr hcomb
    rwa [Real.exp_log hpos] at hexp
  -- Countable family of separating hyperplanes via rational closed balls disjoint from `E`:
  let QBall := (Fin n → ℚ) × ℚ × ℚ
  let toPt : QBall → Vec n × ℝ := fun q => (fun i => (q.1 i : ℝ), (q.2.1 : ℝ))
  let toRad : QBall → ℝ := fun q => (q.2.2 : ℝ)
  let valid : QBall → Prop := fun q => 0 < toRad q ∧ Disjoint (Metric.closedBall (toPt q) (toRad q)) E
  -- Extract a separating functional `(a, b, u)` for every valid rational ball:
  have hsep : ∀ q : QBall, valid q →
      ∃ (a : Vec n) (b u : ℝ),
        (∀ p ∈ Metric.closedBall (toPt q) (toRad q), dot a p.1 + b * p.2 < u) ∧
        (∀ p ∈ E, u < dot a p.1 + b * p.2) := by
    intro q ⟨_, hdisj⟩
    obtain ⟨φ, u, v, hlt, huv, hgt⟩ := geometric_hahn_banach_compact_closed
      (convex_closedBall (toPt q) (toRad q)) (isCompact_closedBall _ _) hE_conv hE_closed hdisj
    let a : Vec n := fun i => φ (Pi.single i 1, 0)
    let b : ℝ := φ (0, 1)
    have hφ : ∀ p : Vec n × ℝ, φ p = dot a p.1 + b * p.2 := fun p => by
      have hp : p = (∑ i : Fin n, p.1 i • (Pi.single i 1, (0 : ℝ))) + p.2 • ((0 : Vec n), (1 : ℝ)) := by
        apply Prod.ext
        · funext i
          simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero, Pi.single_apply,
            mul_ite, mul_one]
          rw [Finset.sum_ite_eq Finset.univ i]
          simp
        · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
            Finset.sum_const_zero, zero_add, mul_one]
      conv_lhs => rw [hp]
      rw [map_add, map_sum]
      simp only [map_smul, smul_eq_mul, dot, a, b]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      · ring
    refine ⟨a, b, u, fun p hp => ?_, fun p hp => ?_⟩
    · rw [← hφ p]; exact hlt p hp
    · rw [← hφ p]; exact huv.trans (hgt p hp)
  -- Enumerate `QBall` via `ℕ` (since `QBall` is countable and nonempty):
  have : Countable QBall := inferInstance
  obtain ⟨enum, henum_surj⟩ := exists_surjective_nat QBall
  classical
  let sepA : ℕ → Vec n := fun k =>
    if h : valid (enum k) then (hsep (enum k) h).choose else 0
  let sepB : ℕ → ℝ := fun k =>
    if h : valid (enum k) then (hsep (enum k) h).choose_spec.choose else 1
  let sepU : ℕ → ℝ := fun k =>
    if h : valid (enum k) then (hsep (enum k) h).choose_spec.choose_spec.choose else -Real.log (f x₀) - 1
  have hsep_E : ∀ k : ℕ, ∀ p ∈ E, sepU k ≤ dot (sepA k) p.1 + sepB k * p.2 := by
    intro k p hp
    by_cases h : valid (enum k)
    · simp only [sepA, sepB, sepU, h, ↓reduceDIte]
      exact ((hsep (enum k) h).choose_spec.choose_spec.choose_spec.2 p hp).le
    · simp only [sepA, sepB, sepU, h, ↓reduceDIte, dot, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, one_mul]
      have h1 : Real.exp (-p.2) ≤ f x₀ := hp.trans (hx₀_max p.1)
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      linarith
  have hsepB_nn : ∀ k : ℕ, 0 ≤ sepB k := by
    intro k
    by_contra hneg
    push Not at hneg
    let t := max (-Real.log (f x₀)) ((sepU k - dot (sepA k) x₀ - 1) / sepB k)
    have ht_E : (x₀, t) ∈ E := by
      change Real.exp (-t) ≤ f x₀
      have h1 : -t ≤ Real.log (f x₀) := by linarith [le_max_left (-Real.log (f x₀)) ((sepU k - dot (sepA k) x₀ - 1) / sepB k)]
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log hx₀_pos] at h2
    have hle := hsep_E k (x₀, t) ht_E
    have ht2 : (sepU k - dot (sepA k) x₀ - 1) / sepB k ≤ t := le_max_right _ _
    have hmul : sepB k * t ≤ sepU k - dot (sepA k) x₀ - 1 := by
      have := mul_le_mul_of_nonpos_left ht2 hneg.le
      rwa [mul_div_cancel₀ _ hneg.ne] at this
    linarith
  -- Every `p ∉ E` is strictly separated by some `k : ℕ`:
  have hcover : ∀ p : Vec n × ℝ, p ∉ E → ∃ k : ℕ, dot (sepA k) p.1 + sepB k * p.2 < sepU k := by
    intro p hp
    have hopen : IsOpen Eᶜ := hE_closed.isOpen_compl
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen p hp
    -- Pick rational center `q` within `ε/4` of `p` and rational radius `r ∈ (ε/4, ε/2)`:
    have hq_coord : ∀ i : Fin n, ∃ qi : ℚ, |(qi : ℝ) - p.1 i| < ε / 4 := fun i => by
      obtain ⟨qi, h1, h2⟩ := exists_rat_btwn (show p.1 i - ε / 4 < p.1 i + ε / 4 by linarith)
      exact ⟨qi, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q1 hq1 using hq_coord
    obtain ⟨q2, hq2_lo, hq2_hi⟩ := exists_rat_btwn (show p.2 - ε / 4 < p.2 + ε / 4 by linarith)
    obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    let qb : QBall := (q1, q2, r)
    have hdist_pq : dist p (toPt qb) < ε / 4 := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [dist_pi_lt_iff (by positivity)]
        intro i
        rw [Real.dist_eq, abs_sub_comm]
        exact hq1 i
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hvalid : valid qb := by
      refine ⟨by linarith, Set.disjoint_left.mpr fun z hz hze => ?_⟩
      have hdz : dist z p < ε := calc
        dist z p ≤ dist z (toPt qb) + dist (toPt qb) p := dist_triangle _ _ _
        _ ≤ toRad qb + dist p (toPt qb) := by
            rw [dist_comm (toPt qb) p]; exact add_le_add (Metric.mem_closedBall.mp hz) le_rfl
        _ < ε / 2 + ε / 4 := add_lt_add hr_hi hdist_pq
        _ < ε := by linarith
      exact hball hdz hze
    obtain ⟨k, hk⟩ := henum_surj qb
    refine ⟨k, ?_⟩
    have hvk : valid (enum k) := hk ▸ hvalid
    simp only [sepA, sepB, sepU, hvk, ↓reduceDIte]
    have hp_mem : p ∈ Metric.closedBall (toPt (enum k)) (toRad (enum k)) := by
      rw [hk, Metric.mem_closedBall]
      exact (hdist_pq.trans hr_lo).le
    exact (hsep (enum k) hvk).choose_spec.choose_spec.choose_spec.1 p hp_mem
  -- Step 1: For all `k` with `sepB k = 0`, `∀ᵐ z ∂π, sepU k ≤ dot (sepA k) (μ_X z.2)`:
  have hB0_ae : ∀ᵐ z ∂π, ∀ k : ℕ, sepB k = 0 → sepU k ≤ dot (sepA k) (μ_X z.2) := by
    rw [ae_all_iff]
    intro k
    by_cases hbk : sepB k = 0
    · have hzx : ∀ᵐ z ∂π, sepU k ≤ dot (sepA k) z.1 := by
        filter_upwards [hf_pos_ae] with z hz
        have hE_z : (z.1, -Real.log (f z.1)) ∈ E := by
          change Real.exp (- -Real.log (f z.1)) ≤ f z.1
          rw [neg_neg, Real.exp_log hz]
        have hle := hsep_E k _ hE_z
        simpa [hbk] using hle
      let Bset : Set (Vec n) := {y : Vec n | dot (sepA k) (μ_X y) < sepU k}
      have hBset_meas : MeasurableSet Bset := by
        have hc : Continuous (fun x : Vec n => dot (sepA k) x) := by simp only [dot]; fun_prop
        exact measurableSet_lt (hc.measurable.comp hμ.measurable) measurable_const
      have hBset_zero : π (Prod.snd ⁻¹' Bset) = 0 := by
        by_contra hne
        have hpos : 0 < π.real (Prod.snd ⁻¹' Bset) :=
          ENNReal.toReal_pos hne (measure_ne_top π _)
        have hμ_int_dot : Integrable (fun z : Vec n × Vec n => dot (sepA k) (μ_X z.2)) π := by
          have hμ_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => μ_X z.2 i) π := fun i => by
            refine hμ.integrable.mono'
              ((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd)).aestronglyMeasurable
              (.of_forall fun z => ?_)
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt
              (Finset.single_le_sum (fun j _ => sq_nonneg (μ_X z.2 j)) (Finset.mem_univ i))
          exact integrable_finsetSum _ fun i _ => (hμ_int i).const_mul (sepA k i)
        have hstrict : (∫ z in Prod.snd ⁻¹' Bset, dot (sepA k) (μ_X z.2) ∂π) <
            ∫ _z in Prod.snd ⁻¹' Bset, sepU k ∂π := by
          have hsub_pos : 0 < ∫ z in Prod.snd ⁻¹' Bset, (sepU k - dot (sepA k) (μ_X z.2)) ∂π := by
            have hnn : 0 ≤ᵐ[π.restrict (Prod.snd ⁻¹' Bset)] fun z => sepU k - dot (sepA k) (μ_X z.2) := by
              filter_upwards [ae_restrict_mem (hBset_meas.preimage measurable_snd)] with z hz
              exact (sub_pos.mpr hz).le
            have hint : IntegrableOn (fun z : Vec n × Vec n => sepU k - dot (sepA k) (μ_X z.2))
                (Prod.snd ⁻¹' Bset) π := ((integrable_const (sepU k)).sub hμ_int_dot).integrableOn
            refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (Ne.symm ?_)
            intro hzero
            have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
            have hcontr : ∀ᵐ z ∂π.restrict (Prod.snd ⁻¹' Bset), False := by
              filter_upwards [hae0, ae_restrict_mem (hBset_meas.preimage measurable_snd)] with z hz1 hz2
              have : sepU k - dot (sepA k) (μ_X z.2) = 0 := hz1
              exact (sub_pos.mpr hz2).ne' this
            have hm0 : (π.restrict (Prod.snd ⁻¹' Bset)) Set.univ = 0 := by
              simpa [ae_iff] using hcontr
            rw [Measure.restrict_apply_univ] at hm0
            exact hne hm0
          rw [integral_sub (integrable_const _).integrableOn hμ_int_dot.integrableOn] at hsub_pos
          linarith
        have hge : (∫ _z in Prod.snd ⁻¹' Bset, sepU k ∂π) ≤
            ∫ z in Prod.snd ⁻¹' Bset, dot (sepA k) z.1 ∂π :=
          setIntegral_mono_ae_restrict (integrable_const _).integrableOn
            (integrable_finsetSum _ fun i _ => (hx_int i).const_mul (sepA k i)).integrableOn
            (ae_restrict_of_ae hzx)
        rw [condMean_dot_eq hμ hx_int (sepA k) hBset_meas] at hge
        linarith
      have hae_compl : ∀ᵐ z ∂π, z ∉ Prod.snd ⁻¹' Bset := by
        rw [ae_iff]
        have hset : {z : Vec n × Vec n | ¬ z ∉ Prod.snd ⁻¹' Bset} = Prod.snd ⁻¹' Bset := by
          ext z; simp
        rw [hset]; exact hBset_zero
      filter_upwards [hae_compl] with z hz _
      exact not_lt.mp hz
    · exact .of_forall fun _ h => absurd h hbk
  -- Step 2: Build affine minorants `α_k + dot (v_k) x ≤ -log(f x)` for all `k` (using constant
  -- `-log(f x₀)` whenever `sepB k = 0`, and `(sepU k - dot (sepA k) x) / sepB k` whenever `sepB k > 0`):
  let α : ℕ → ℝ := fun k =>
    if sepB k = 0 then -Real.log (f x₀) else sepU k / sepB k
  let v : ℕ → Vec n := fun k =>
    if sepB k = 0 then 0 else (-(sepB k)⁻¹) • sepA k
  have haff_le : ∀ k : ℕ, ∀ x : Vec n, 0 < f x → α k + dot (v k) x ≤ -Real.log (f x) := by
    intro k x hx
    by_cases hbk : sepB k = 0
    · simp only [α, v, hbk, ↓reduceIte, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      linarith [Real.log_le_log hx (hx₀_max x)]
    · have hbpos : 0 < sepB k := lt_of_le_of_ne (hsepB_nn k) (Ne.symm hbk)
      have hE_x : (x, -Real.log (f x)) ∈ E := by
        change Real.exp (- -Real.log (f x)) ≤ f x
        rw [neg_neg, Real.exp_log hx]
      have hle := hsep_E k _ hE_x
      simp only [α, v, hbk, ↓reduceIte, dot_smul_left]
      have h1 : sepU k / sepB k + -(sepB k)⁻¹ * dot (sepA k) x =
          (sepU k - dot (sepA k) x) / sepB k := by field_simp [hbpos.ne']; ring
      rw [h1, div_le_iff₀ hbpos]
      linarith
  -- Include constant `-log(f x₀)` at index `0` by shifting:
  let α' : ℕ → ℝ := fun k => if k = 0 then -Real.log (f x₀) else α (k - 1)
  let v' : ℕ → Vec n := fun k => if k = 0 then 0 else v (k - 1)
  have haff'_le : ∀ k : ℕ, ∀ x : Vec n, 0 < f x → α' k + dot (v' k) x ≤ -Real.log (f x) := by
    intro k x hx
    cases k with
    | zero =>
      simp only [α', v', ↓reduceIte, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      linarith [Real.log_le_log hx (hx₀_max x)]
    | succ k => exact haff_le k x hx
  let C₀ : ℝ := Real.log (f x₀)
  let M : ℕ → Vec n → ℝ := fun N x =>
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) => α' k + dot (v' k) x + C₀)
  have hM_nn : ∀ N x, 0 ≤ M N x := fun N x => by
    have h0 := Finset.le_sup' (fun k : Fin (N + 1) => α' k + dot (v' k) x + C₀)
      (Finset.mem_univ (0 : Fin (N + 1)))
    have hval : α' (0 : Fin (N + 1)) + dot (v' (0 : Fin (N + 1))) x + C₀ = 0 := by
      simp [α', v', C₀, dot]
    exact hval.symm.le.trans h0
  have hM_mono : Monotone (fun N x => ENNReal.ofReal (M N x)) := by
    intro N₁ N₂ hN x
    apply ENNReal.ofReal_le_ofReal
    refine Finset.sup'_le _ _ fun k _ => ?_
    exact Finset.le_sup' (fun j : Fin (N₂ + 1) => α' j + dot (v' j) x + C₀)
      (Finset.mem_univ (⟨k.val, by omega⟩ : Fin (N₂ + 1)))
  have hM_meas : ∀ N, Measurable (fun z : Vec n × Vec n => ENNReal.ofReal (M N (μ_X z.2))) := fun N => by
    refine ENNReal.measurable_ofReal.comp ?_
    have heq : (fun z : Vec n × Vec n => M N (μ_X z.2)) =
        Finset.univ.sup' Finset.univ_nonempty (fun (k : Fin (N + 1)) (z : Vec n × Vec n) =>
          α' k + dot (v' k) (μ_X z.2) + C₀) := by
      funext z; simp [M, Finset.sup'_apply]
    rw [heq]
    refine Finset.measurable_sup' Finset.univ_nonempty fun k _ => ?_
    have hc : Continuous (fun x : Vec n => α' k + dot (v' k) x + C₀) := by simp only [dot]; fun_prop
    exact hc.measurable.comp (hμ.measurable.comp measurable_snd)
  have hM_bound : ∀ N, (∫⁻ z, ENNReal.ofReal (M N (μ_X z.2)) ∂π) ≤
      ENNReal.ofReal (diffEntropy f + C₀) := by
    intro N
    have hμ_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => μ_X z.2 i) π := fun i => by
      refine hμ.integrable.mono'
        ((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd)).aestronglyMeasurable
        (.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ => sq_nonneg (μ_X z.2 j)) (Finset.mem_univ i))
    have hL_int : ∀ k : Fin (N + 1),
        Integrable (fun z : Vec n × Vec n => α' k + dot (v' k) (μ_X z.2) + C₀) π := fun k =>
      ((integrable_const _).add (integrable_finsetSum _ fun i _ => (hμ_int i).const_mul _)).add
        (integrable_const _)
    have hM_int : Integrable (fun z : Vec n × Vec n => M N (μ_X z.2)) π := by
      refine (integrable_finsetSum Finset.univ fun k _ => (hL_int k).abs).mono' ?_ (.of_forall fun z => ?_)
      · have heq : (fun z : Vec n × Vec n => M N (μ_X z.2)) =
            Finset.univ.sup' Finset.univ_nonempty (fun (k : Fin (N + 1)) (z : Vec n × Vec n) =>
              α' k + dot (v' k) (μ_X z.2) + C₀) := by
          funext z; simp [M, Finset.sup'_apply]
        rw [heq]
        refine (Finset.measurable_sup' Finset.univ_nonempty fun k _ => ?_).aestronglyMeasurable
        have hc : Continuous (fun x : Vec n => α' k + dot (v' k) x + C₀) := by simp only [dot]; fun_prop
        exact hc.measurable.comp (hμ.measurable.comp measurable_snd)
      · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun k : Fin (N + 1) => α' k + dot (v' k) (μ_X z.2) + C₀)
        rw [Real.norm_eq_abs]
        rw [show M N (μ_X z.2) = α' k₀ + dot (v' k₀) (μ_X z.2) + C₀ from hk₀]
        exact Finset.single_le_sum
          (f := fun k : Fin (N + 1) => |α' k + dot (v' k) (μ_X z.2) + C₀|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ k₀)
    rw [← ofReal_integral_eq_lintegral_ofReal hM_int (.of_forall fun z => hM_nn N (μ_X z.2))]
    apply ENNReal.ofReal_le_ofReal
    have hg_int : Integrable (fun z : Vec n × Vec n => -Real.log (f z.1) + C₀) π :=
      hlogf_int.add (integrable_const C₀)
    have hjen := condMean_finset_max_affine hμ hx_int
      (fun k : Fin (N + 1) => α' k + C₀) (fun k : Fin (N + 1) => v' k) hg_int
      (fun k => by
        filter_upwards [hf_pos_ae] with z hz
        have := haff'_le k z.1 hz
        linarith)
    have hrhs : (∫ z, (-Real.log (f z.1) + C₀) ∂π) = diffEntropy f + C₀ := by
      rw [integral_add hlogf_int (integrable_const C₀), hlogf_val, integral_const, probReal_univ,
        one_smul]
    rw [hrhs] at hjen
    refine le_trans (le_of_eq ?_) hjen
    congr 1; funext z
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun k _ => by ring
  have hlint_sup : (∫⁻ z, (⨆ N : ℕ, ENNReal.ofReal (M N (μ_X z.2))) ∂π) ≤
      ENNReal.ofReal (diffEntropy f + C₀) := by
    rw [lintegral_iSup hM_meas (fun N₁ N₂ hN z => hM_mono hN (μ_X z.2))]
    exact iSup_le hM_bound
  -- Identify `⨆ N, ENNReal.ofReal (M N x)` on points satisfying all `sepB k = 0` constraints:
  have hsup_pos : ∀ x : Vec n, (∀ k : ℕ, sepB k = 0 → sepU k ≤ dot (sepA k) x) →
      0 < f x → (⨆ N : ℕ, ENNReal.ofReal (M N x)) = ENNReal.ofReal (-Real.log (f x) + C₀) := by
    intro x hxB0 hfxpos
    have hgt_any : ∀ t : ℝ, (x, t) ∉ E → ∃ N : ℕ, t + C₀ < M N x := by
      intro t ht
      obtain ⟨k, hk⟩ := hcover (x, t) ht
      have hbk : sepB k ≠ 0 := by
        intro h0
        have := hxB0 k h0
        rw [h0, zero_mul, add_zero] at hk
        linarith
      have hbpos : 0 < sepB k := lt_of_le_of_ne (hsepB_nn k) (Ne.symm hbk)
      have hlt_aff : t < α k + dot (v k) x := by
        simp only [α, v, hbk, ↓reduceIte, dot_smul_left]
        have h1 : sepU k / sepB k + -(sepB k)⁻¹ * dot (sepA k) x =
            (sepU k - dot (sepA k) x) / sepB k := by field_simp [hbpos.ne']; ring
        rw [h1, lt_div_iff₀ hbpos]
        linarith
      refine ⟨k + 1, ?_⟩
      have hle_M := Finset.le_sup' (fun j : Fin (k + 1 + 1) => α' j + dot (v' j) x + C₀)
        (Finset.mem_univ (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 1 + 1)))
      simp only [α', v', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hle_M
      change _ ≤ M (k + 1) x at hle_M
      linarith
    apply le_antisymm
    · refine iSup_le fun N => ENNReal.ofReal_le_ofReal (Finset.sup'_le _ _ fun k _ => ?_)
      linarith [haff'_le k x hfxpos]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      let t := -Real.log (f x) - (ε : ℝ)
      have ht_notE : (x, t) ∉ E := by
        change ¬ Real.exp (-t) ≤ f x
        push Not
        rw [show -t = Real.log (f x) + (ε : ℝ) by dsimp [t]; ring, Real.exp_add,
          Real.exp_log hfxpos]
        have h1 : 1 < Real.exp (ε : ℝ) := Real.one_lt_exp_iff.mpr hε'
        nlinarith
      obtain ⟨N, hN⟩ := hgt_any t ht_notE
      calc ENNReal.ofReal (-Real.log (f x) + C₀)
          = ENNReal.ofReal ((t + C₀) + (ε : ℝ)) := by dsimp [t]; ring_nf
        _ ≤ ENNReal.ofReal (t + C₀) + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal (M N x) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]
            exact add_le_add (ENNReal.ofReal_le_ofReal hN.le) le_rfl
        _ ≤ (⨆ k : ℕ, ENNReal.ofReal (M k x)) + (ε : ℝ≥0∞) :=
            add_le_add (le_iSup (fun k => ENNReal.ofReal (M k x)) N) le_rfl
  -- Prove the `f x = 0` top branch cleanly:
  have hsup_top : ∀ x : Vec n, (∀ k : ℕ, sepB k = 0 → sepU k ≤ dot (sepA k) x) →
      f x = 0 → (⨆ N : ℕ, ENNReal.ofReal (M N x)) = ⊤ := by
    intro x hxB0 hfx0
    rw [iSup_eq_top]
    intro b hb
    obtain ⟨r, hr⟩ : ∃ r : ℝ, b < ENNReal.ofReal r := by
      refine ⟨b.toReal + 1, ?_⟩
      calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
        _ < ENNReal.ofReal (b.toReal + 1) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := b)])).mpr
              (by linarith)
    let t := r - C₀
    have ht_notE : (x, t) ∉ E := by
      change ¬ Real.exp (-t) ≤ f x
      rw [hfx0]; push Not; exact Real.exp_pos _
    obtain ⟨k, hk⟩ := hcover (x, t) ht_notE
    have hbk : sepB k ≠ 0 := by
      intro h0
      have := hxB0 k h0
      rw [h0, zero_mul, add_zero] at hk
      linarith
    have hbpos : 0 < sepB k := lt_of_le_of_ne (hsepB_nn k) (Ne.symm hbk)
    have hlt_aff : t < α k + dot (v k) x := by
      simp only [α, v, hbk, ↓reduceIte, dot_smul_left]
      have h1 : sepU k / sepB k + -(sepB k)⁻¹ * dot (sepA k) x =
          (sepU k - dot (sepA k) x) / sepB k := by field_simp [hbpos.ne']; ring
      rw [h1, lt_div_iff₀ hbpos]
      linarith
    refine ⟨k + 1, lt_of_lt_of_le hr (ENNReal.ofReal_le_ofReal ?_)⟩
    have hle_M := Finset.le_sup' (fun j : Fin (k + 1 + 1) => α' j + dot (v' j) x + C₀)
      (Finset.mem_univ (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 1 + 1)))
    simp only [α', v', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hle_M
    change _ ≤ M (k + 1) x at hle_M
    dsimp [t] at hlt_aff
    linarith
  -- Step 3: Conclude `0 < f (μ_X z.2)` a.e. because the `lintegral` is `< ⊤`!
  have hfin_ae : ∀ᵐ z ∂π, (⨆ N : ℕ, ENNReal.ofReal (M N (μ_X z.2))) ≠ ⊤ :=
    ae_lt_top (Measurable.iSup hM_meas) (lt_of_le_of_lt hlint_sup ENNReal.ofReal_lt_top).ne |>.mono
      fun _ h => h.ne
  have hμ_pos_ae : ∀ᵐ z ∂π, 0 < f (μ_X z.2) := by
    filter_upwards [hB0_ae, hfin_ae] with z hzB0 hzfin
    rcases (hf.nonneg (μ_X z.2)).eq_or_lt with h0 | hpos
    · exfalso; exact hzfin (hsup_top (μ_X z.2) hzB0 h0.symm)
    · exact hpos
  -- Step 4: Conclude integrability and integral bound!
  have hlint_log : (∫⁻ z, ENNReal.ofReal (-Real.log (f (μ_X z.2)) + C₀) ∂π) ≤
      ENNReal.ofReal (diffEntropy f + C₀) := by
    refine le_trans (le_of_eq ?_) hlint_sup
    refine lintegral_congr_ae ?_
    filter_upwards [hB0_ae, hμ_pos_ae] with z hzB0 hzpos
    exact (hsup_pos (μ_X z.2) hzB0 hzpos).symm
  have hnonneg_ae : ∀ᵐ z ∂π, 0 ≤ -Real.log (f (μ_X z.2)) + C₀ := by
    filter_upwards [hμ_pos_ae] with z hz
    linarith [Real.log_le_log hz (hx₀_max (μ_X z.2))]
  have hmeas_shift : AEStronglyMeasurable (fun z : Vec n × Vec n => -Real.log (f (μ_X z.2)) + C₀) π :=
    (((hf.upper.measurable.comp (hμ.measurable.comp measurable_snd)).log.neg).add_const C₀).aestronglyMeasurable
  have hint_shift : Integrable (fun z : Vec n × Vec n => -Real.log (f (μ_X z.2)) + C₀) π := by
    refine ⟨hmeas_shift, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : (∫⁻ z, ‖-Real.log (f (μ_X z.2)) + C₀‖ₑ ∂π) =
        ∫⁻ z, ENNReal.ofReal (-Real.log (f (μ_X z.2)) + C₀) ∂π := by
      refine lintegral_congr_ae ?_
      filter_upwards [hnonneg_ae] with z hz
      rw [Real.eNorm_eq_ofReal hz]
    rw [h1]
    exact lt_of_le_of_lt hlint_log ENNReal.ofReal_lt_top
  have hint_neglog : Integrable (fun z : Vec n × Vec n => -Real.log (f (μ_X z.2))) π :=
    (hint_shift.sub (integrable_const C₀)).congr (.of_forall fun z => by simp)
  have hint_log : Integrable (fun z : Vec n × Vec n => Real.log (f (μ_X z.2))) π :=
    hint_neglog.neg.congr (.of_forall fun z => by simp)
  refine ⟨hμ_pos_ae, hint_log, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_shift hnonneg_ae] at hlint_log
  have hdiff_nn : 0 ≤ diffEntropy f + C₀ := by
    have hconst : (∫ _z : Vec n × Vec n, C₀ ∂π) = C₀ := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hlogf_val, ← hconst, ← integral_add hlogf_int (integrable_const C₀)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf_pos_ae] with z hz
    show 0 ≤ -Real.log (f z.1) + C₀
    linarith [Real.log_le_log hz (hx₀_max z.1)]
  have hle_shift := (ENNReal.ofReal_le_ofReal_iff hdiff_nn).mp hlint_log
  rw [integral_add hint_neglog (integrable_const C₀), integral_const, probReal_univ, one_smul] at hle_shift
  linarith

end ConditionalJensen

/-! ## Section 2: Transport-Test Inequality and Both Upper Bounds -/

section UpperBounds

variable {n : ℕ}

private theorem dispSecondMoment_integrable_mul {π : Measure (Vec n × Vec n)}
    {δ : Vec n × Vec n → Vec n}
    (hδ_meas : ∀ i : Fin n, AEStronglyMeasurable (fun z => δ z i) π)
    (hδ_sq : ∀ i : Fin n, Integrable (fun z => (δ z i) ^ 2) π) (i j : Fin n) :
    Integrable (fun z => δ z i * δ z j) π := by
  refine ((hδ_sq i).add (hδ_sq j)).mono' ((hδ_meas i).mul (hδ_meas j)) (.of_forall fun z => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  have h := two_mul_le_add_sq |δ z i| |δ z j|
  rw [sq_abs, sq_abs] at h
  nlinarith [mul_nonneg (abs_nonneg (δ z i)) (abs_nonneg (δ z j))]

private theorem dispSecondMoment_posSemidef {π : Measure (Vec n × Vec n)}
    {δ : Vec n × Vec n → Vec n}
    (hδ_meas : ∀ i : Fin n, AEStronglyMeasurable (fun z => δ z i) π)
    (hδ_sq : ∀ i : Fin n, Integrable (fun z => (δ z i) ^ 2) π) :
    (dispSecondMoment π δ).PosSemidef := by
  have hmul := dispSecondMoment_integrable_mul hδ_meas hδ_sq
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, dispSecondMoment, Matrix.of_apply, mul_comm]
  · rw [← quadForm_eq_dotProduct_mulVec]
    have hq : quadForm (dispSecondMoment π δ) v = ∫ z, (dot v (δ z)) ^ 2 ∂π := by
      simp only [quadForm, dot, Matrix.mulVec, dotProduct, dispSecondMoment, Matrix.of_apply,
        Finset.mul_sum]
      have hfn : (fun z : Vec n × Vec n => (∑ i : Fin n, v i * δ z i) ^ 2) =
          fun z => ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (δ z i * δ z j) := by
        funext z
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfn, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hmul i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hmul i j).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; ring
    rw [hq]
    exact integral_nonneg fun z => sq_nonneg _

private theorem integral_quadForm_eq_trace {π : Measure (Vec n × Vec n)}
    {δ : Vec n × Vec n → Vec n}
    (hδ_meas : ∀ i : Fin n, AEStronglyMeasurable (fun z => δ z i) π)
    (hδ_sq : ∀ i : Fin n, Integrable (fun z => (δ z i) ^ 2) π)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ z, quadForm A (δ z) ∂π) = (A * dispSecondMoment π δ).trace := by
  have hmul := dispSecondMoment_integrable_mul hδ_meas hδ_sq
  have hfn : (fun z : Vec n × Vec n => quadForm A (δ z)) =
      fun z => ∑ i : Fin n, ∑ j : Fin n, A i j * (δ z i * δ z j) := by
    funext z
    simp only [quadForm, dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hfn]
  have houter : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => ∑ j : Fin n, A i j * (δ z i * δ z j)) π :=
    fun i => integrable_finsetSum _ fun j _ => (hmul i j).const_mul (A i j)
  rw [integral_finsetSum _ (fun i _ => houter i)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dispSecondMoment, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hmul i j).const_mul (A i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  congr 1; congr 1; funext z; ring

/-- Transport-test upper bound for unconditioned displacement `δ = Y - X`. -/
private theorem transport_test_uncond {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec n)} (hν : HasDensityFiniteFirstMoment ν_Y)
    (hν2 : Integrable (fun y : Vec n => euclidNormSq y) ν_Y)
    {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    extEntropy ν_Y ≤
      ((diffEntropy f + Real.log (∫ y : Vec n, envelopeQ f Γ y) +
        (1 / 4 : ℝ) * (Γ⁻¹ * dispSecondMoment π (fun z => z.2 - z.1)).trace : ℝ) : EReal) := by
  have : IsProbabilityMeasure ν_Y := hν.prob
  have : IsProbabilityMeasure π := hπ.prob
  have hlaw := hf.logLaw.law
  have hmom := hf.logLaw.moments
  have hlogQ_int : Integrable (fun y : Vec n => Real.log (envelopeQ f Γ y)) ν_Y :=
    integrable_log_envelopeQ hf.logLaw hΓ hν2
  have hone := LogConcaveEntropy278.relDiffEntropy_le_log_mass_sub_integral
    (μ := volume) (P := ν_Y) (q := envelopeQ f Γ)
    (integral_envelopeQ_pos hf.logLaw hΓ)
    (.of_forall fun y => (envelopeQ_pos hf.logLaw hΓ y).le)
    (.of_forall fun y => envelopeQ_pos hf.logLaw hΓ y)
    hlogQ_int
  refine hone.trans ?_
  rw [EReal.coe_le_coe_iff]
  -- Bound `- ∫ y, log (envelopeQ f Γ y) ∂ν_Y ≤ diffEntropy f + (1/4) * tr(Γ⁻¹ M)`:
  have hlogQ_pi : (∫ y : Vec n, Real.log (envelopeQ f Γ y) ∂ν_Y) =
      ∫ z : Vec n × Vec n, Real.log (envelopeQ f Γ z.2) ∂π := by
    rw [← hπ.snd, integral_map measurable_snd.aemeasurable
      ((envelopeQ_upperSemicontinuous hf.logLaw hΓ).measurable.log).aestronglyMeasurable]
  have hlogQ_pi_int : Integrable (fun z : Vec n × Vec n => Real.log (envelopeQ f Γ z.2)) π := by
    rw [← hπ.snd] at hlogQ_int
    exact (integrable_map_measure hlogQ_int.aestronglyMeasurable measurable_snd.aemeasurable).mp hlogQ_int
  have hx_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (z.1 i) ^ 2) π := fun i => by
    have h1 : Integrable (fun x : Vec n => (x i) ^ 2) (LogConcaveEntropy278.densityMeasure volume f) :=
      hlaw.integrable_iff.mpr (hmom i)
    rw [← hπ.fst] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hy_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (z.2 i) ^ 2) π := fun i => by
    have h1 : Integrable (fun y : Vec n => (y i) ^ 2) ν_Y := by
      refine hν2.mono' ((continuous_apply i).pow 2).aestronglyMeasurable (.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    rw [← hπ.snd] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).mp h1
  have hδ_meas : ∀ i : Fin n, AEStronglyMeasurable (fun z : Vec n × Vec n => (z.2 - z.1) i) π :=
    fun i => (((continuous_apply i).comp continuous_snd).sub
      ((continuous_apply i).comp continuous_fst)).aestronglyMeasurable
  have hδ_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => ((z.2 - z.1) i) ^ 2) π := fun i => by
    refine (((hy_sq i).add (hx_sq i)).const_mul 2).mono' ((hδ_meas i).pow 2) (.of_forall fun z => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (z.2 i + z.1 i)]
  have hmul := dispSecondMoment_integrable_mul hδ_meas hδ_sq
  have hquad_int : Integrable (fun z : Vec n × Vec n => quadForm Γ⁻¹ (z.2 - z.1) / 4) π := by
    have hfn : (fun z : Vec n × Vec n => quadForm Γ⁻¹ (z.2 - z.1)) =
        fun z => ∑ i : Fin n, ∑ j : Fin n, Γ⁻¹ i j * ((z.2 - z.1) i * (z.2 - z.1) j) := by
      funext z
      simp only [quadForm, dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact (hfn ▸ integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hmul i j).const_mul _).div_const 4
  have hlogf_int : Integrable (fun z : Vec n × Vec n => Real.log (f z.1)) π := by
    have h1 : Integrable (fun x : Vec n => Real.log (f x))
        (LogConcaveEntropy278.densityMeasure volume f) := by
      rw [hlaw.integrable_iff]
      refine hlaw.logInt.congr (.of_forall fun x => mul_comm _ _)
    rw [← hπ.fst] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hlogf_val : (∫ z : Vec n × Vec n, Real.log (f z.1) ∂π) = -diffEntropy f := by
    have h1 : (∫ z : Vec n × Vec n, Real.log (f z.1) ∂π) =
        ∫ x : Vec n, Real.log (f x) ∂LogConcaveEntropy278.densityMeasure volume f := by
      rw [← hπ.fst, integral_map measurable_fst.aemeasurable
        (hf.logLaw.upper.measurable.log).aestronglyMeasurable]
    rw [h1, hlaw.integral, diffEntropy, LogConcaveEntropy278.entropy, neg_neg]
    congr 1; funext x; ring
  have hf_pos_ae : ∀ᵐ z ∂π, 0 < f z.1 := by
    have h1 : ∀ᵐ x ∂LogConcaveEntropy278.densityMeasure volume f, 0 < f x := by
      rw [LogConcaveEntropy278.densityMeasure, ae_withDensity_iff
        hf.logLaw.upper.measurable.ennreal_ofReal]
      filter_upwards with x hx
      rcases (hf.logLaw.nonneg x).eq_or_lt with h0 | hpos
      · exfalso; exact hx (by simp [← h0])
      · exact hpos
    rw [← hπ.fst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hmono : (∫ z : Vec n × Vec n, (Real.log (f z.1) - quadForm Γ⁻¹ (z.2 - z.1) / 4) ∂π) ≤
      ∫ z : Vec n × Vec n, Real.log (envelopeQ f Γ z.2) ∂π := by
    refine integral_mono_ae (hlogf_int.sub hquad_int) hlogQ_pi_int ?_
    filter_upwards [hf_pos_ae] with z hz
    have hpt := envelopeQ_ge_point hf.logLaw hΓ z.1 z.2
    have hlog := Real.log_le_log (mul_pos hz (Real.exp_pos _)) hpt
    rw [Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith
  rw [integral_sub hlogf_int hquad_int, hlogf_val, integral_div,
    integral_quadForm_eq_trace hδ_meas hδ_sq Γ⁻¹, ← hlogQ_pi] at hmono
  linarith

/-- Transport-test upper bound for conditional displacement `δ = Y - μ_X(Y)`. -/
private theorem transport_test_cond {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec n)} (hν : HasDensityFiniteFirstMoment ν_Y)
    (hν2 : Integrable (fun y : Vec n => euclidNormSq y) ν_Y)
    {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    extEntropy ν_Y ≤
      ((diffEntropy f + Real.log (∫ y : Vec n, envelopeQ f Γ y) +
        (1 / 4 : ℝ) * (Γ⁻¹ * dispSecondMoment π (fun z => z.2 - μ_X z.2)).trace : ℝ) : EReal) := by
  have : IsProbabilityMeasure ν_Y := hν.prob
  have : IsProbabilityMeasure π := hπ.prob
  have hlaw := hf.logLaw.law
  have hmom := hf.logLaw.moments
  have hlogQ_int : Integrable (fun y : Vec n => Real.log (envelopeQ f Γ y)) ν_Y :=
    integrable_log_envelopeQ hf.logLaw hΓ hν2
  have hone := LogConcaveEntropy278.relDiffEntropy_le_log_mass_sub_integral
    (μ := volume) (P := ν_Y) (q := envelopeQ f Γ)
    (integral_envelopeQ_pos hf.logLaw hΓ)
    (.of_forall fun y => (envelopeQ_pos hf.logLaw hΓ y).le)
    (.of_forall fun y => envelopeQ_pos hf.logLaw hΓ y)
    hlogQ_int
  refine hone.trans ?_
  rw [EReal.coe_le_coe_iff]
  have hlogQ_pi : (∫ y : Vec n, Real.log (envelopeQ f Γ y) ∂ν_Y) =
      ∫ z : Vec n × Vec n, Real.log (envelopeQ f Γ z.2) ∂π := by
    rw [← hπ.snd, integral_map measurable_snd.aemeasurable
      ((envelopeQ_upperSemicontinuous hf.logLaw hΓ).measurable.log).aestronglyMeasurable]
  have hlogQ_pi_int : Integrable (fun z : Vec n × Vec n => Real.log (envelopeQ f Γ z.2)) π := by
    rw [← hπ.snd] at hlogQ_int
    exact (integrable_map_measure hlogQ_int.aestronglyMeasurable measurable_snd.aemeasurable).mp hlogQ_int
  have hx_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i) π := fun i => by
    have h1 : Integrable (fun x : Vec n => x i) (LogConcaveEntropy278.densityMeasure volume f) :=
      hlaw.integrable_iff.mpr (LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i)
    rw [← hπ.fst] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hx_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (z.1 i) ^ 2) π := fun i => by
    have h1 : Integrable (fun x : Vec n => (x i) ^ 2) (LogConcaveEntropy278.densityMeasure volume f) :=
      hlaw.integrable_iff.mpr (hmom i)
    rw [← hπ.fst] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hy_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (z.2 i) ^ 2) π := fun i => by
    have h1 : Integrable (fun y : Vec n => (y i) ^ 2) ν_Y := by
      refine hν2.mono' ((continuous_apply i).pow 2).aestronglyMeasurable (.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    rw [← hπ.snd] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).mp h1
  have hμ_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (μ_X z.2 i) ^ 2) π := fun i => by
    have h := (condMean_jensen_sq hμ hx_int (Pi.single i 1) ?_).1
    · refine h.congr (.of_forall fun z => ?_)
      simp [dot, Pi.single_apply]
    · refine (hx_sq i).congr (.of_forall fun z => ?_)
      simp [dot, Pi.single_apply]
  have hδ_meas : ∀ i : Fin n, AEStronglyMeasurable (fun z : Vec n × Vec n => (z.2 - μ_X z.2) i) π :=
    fun i => (((continuous_apply i).measurable.comp measurable_snd).sub
      ((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd))).aestronglyMeasurable
  have hδ_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => ((z.2 - μ_X z.2) i) ^ 2) π := fun i => by
    refine (((hy_sq i).add (hμ_sq i)).const_mul 2).mono' ((hδ_meas i).pow 2) (.of_forall fun z => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (z.2 i + μ_X z.2 i)]
  have hmul := dispSecondMoment_integrable_mul hδ_meas hδ_sq
  have hquad_int : Integrable (fun z : Vec n × Vec n => quadForm Γ⁻¹ (z.2 - μ_X z.2) / 4) π := by
    have hfn : (fun z : Vec n × Vec n => quadForm Γ⁻¹ (z.2 - μ_X z.2)) =
        fun z => ∑ i : Fin n, ∑ j : Fin n, Γ⁻¹ i j * ((z.2 - μ_X z.2) i * (z.2 - μ_X z.2) j) := by
      funext z
      simp only [quadForm, dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact (hfn ▸ integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hmul i j).const_mul _).div_const 4
  obtain ⟨hμ_pos_ae, hlogμ_int, hlogμ_le⟩ := condMean_jensen_log hf.logLaw hπ hμ
  have hmono : (∫ z : Vec n × Vec n,
        (Real.log (f (μ_X z.2)) - quadForm Γ⁻¹ (z.2 - μ_X z.2) / 4) ∂π) ≤
      ∫ z : Vec n × Vec n, Real.log (envelopeQ f Γ z.2) ∂π := by
    refine integral_mono_ae (hlogμ_int.sub hquad_int) hlogQ_pi_int ?_
    filter_upwards [hμ_pos_ae] with z hz
    have hpt := envelopeQ_ge_point hf.logLaw hΓ (μ_X z.2) z.2
    have hlog := Real.log_le_log (mul_pos hz (Real.exp_pos _)) hpt
    rw [Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith
  rw [integral_sub hlogμ_int hquad_int, integral_div,
    integral_quadForm_eq_trace hδ_meas hδ_sq Γ⁻¹, ← hlogQ_pi] at hmono
  rw [integral_neg] at hlogμ_le
  linarith

/-- Core spectral upper bound given the transport-test inequality for a matrix `M ⪯ mult • Sig_eff`
with spectral parameters `(s, L)` for `Sig_eff`. -/
private theorem spectral_upper_of_transport_test
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hdet : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef → ∀ (s : ℝ), 0 < s →
        (∫ y : Vec n, envelopeQ f Γ y) ≤
          Real.sqrt (Real.exp s * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det))
    (hn : 1 ≤ n) {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec n)} {M : Matrix (Fin n) (Fin n) ℝ}
    (_hM_psd : M.PosSemidef)
    (htest : ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef →
      extEntropy ν_Y ≤
        ((diffEntropy f + Real.log (∫ y : Vec n, envelopeQ f Γ y) +
          (1 / 4 : ℝ) * (Γ⁻¹ * M).trace : ℝ) : EReal))
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : IsOrthogonalMatrix U)
    (ev : Fin n → ℝ) (hev_nn : ∀ i, 0 ≤ ev i)
    (mult : ℝ) (hmult : 0 < mult)
    (hM_le : LoewnerLE M (mult • (U * Matrix.diagonal ev * U.transpose)))
    {s L : ℝ}
    (hspec : (U * Matrix.diagonal ev * U.transpose = 0 ∧ s = 0 ∧ L = 0) ∨
      (0 < s ∧
        s = ∑ i : Fin n, min 1 (Real.sqrt ((n : ℝ) * ev i / s)) ∧
        L = (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + (n : ℝ) * ev i / s))) :
    extEntropy ν_Y ≤
      ((diffEntropy f + L +
        ((1 / 2 + mult / 4) + (1 / 2) * max (C₂ ^ 2) (Real.log (max 1 (C₂ ^ 2)))) * s : ℝ) : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases hspec with ⟨hS0, rfl, rfl⟩ | ⟨hs_pos, hs_eq, hL_eq⟩
  · -- Zero matrix case: `M ⪯ 0` and `M ⪰ 0` implies `M = 0`; take `Γ = ε • 1` and let `ε → 0⁺`:
    rw [hS0, smul_zero] at hM_le
    have hM_tr0 : ∀ ε : ℝ, 0 < ε → (((ε • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * M).trace) ≤ 0 := by
      intro ε hε
      have hΓ_pd : (ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hε
      have hle := trace_mul_le_of_loewner (posDef_inv hΓ_pd).posSemidef hM_le
      simpa using hle
    -- For every `ε > 0`, apply `htest` with `Γ = ε • 1` and `s_test = √ε`:
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        extEntropy ν_Y ≤ ((diffEntropy f + (1 / 2 + C₂ ^ 2 * (n : ℝ) ^ 2 / 2) * Real.sqrt ε : ℝ) : EReal) := by
      intro ε hε
      have hΓ_pd : (ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hε
      have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have h1 := htest (ε • 1) hΓ_pd
      have hdet_ε := hdet n hn f hf (ε • 1) hΓ_pd (Real.sqrt ε) hsε
      have hdet_val : ((1 : Matrix (Fin n) (Fin n) ℝ) +
          (C₂ ^ 2 * (n : ℝ) / Real.sqrt ε) • (ε • (1 : Matrix (Fin n) (Fin n) ℝ))).det =
          (1 + C₂ ^ 2 * (n : ℝ) * Real.sqrt ε) ^ n := by
        have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) +
            (C₂ ^ 2 * (n : ℝ) / Real.sqrt ε) • (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) =
            Matrix.diagonal (fun _ : Fin n => 1 + C₂ ^ 2 * (n : ℝ) * Real.sqrt ε) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
              Matrix.diagonal_apply_eq, mul_one]
            have : C₂ ^ 2 * (n : ℝ) / Real.sqrt ε * ε = C₂ ^ 2 * (n : ℝ) * Real.sqrt ε := by
              field_simp [hsε.ne']
              rw [Real.sq_sqrt hε.le]
            linarith
          · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
        rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hdet_val] at hdet_ε
      have hQpos : 0 < ∫ y : Vec n, envelopeQ f (ε • 1) y := integral_envelopeQ_pos hf.logLaw hΓ_pd
      have hlogQ : Real.log (∫ y : Vec n, envelopeQ f (ε • 1) y) ≤
          (1 / 2 + C₂ ^ 2 * (n : ℝ) ^ 2 / 2) * Real.sqrt ε := by
        have h2 := Real.log_le_log hQpos hdet_ε
        rw [Real.log_sqrt (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity),
          Real.log_exp, Real.log_pow] at h2
        have hlog1 : Real.log (1 + C₂ ^ 2 * (n : ℝ) * Real.sqrt ε) ≤ C₂ ^ 2 * (n : ℝ) * Real.sqrt ε := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + C₂ ^ 2 * (n : ℝ) * Real.sqrt ε by positivity)]
        have hmul_le : (n : ℝ) * Real.log (1 + C₂ ^ 2 * (n : ℝ) * Real.sqrt ε) ≤
            C₂ ^ 2 * (n : ℝ) ^ 2 * Real.sqrt ε := by
          have := mul_le_mul_of_nonneg_left hlog1 hn_pos.le
          linarith [show (n : ℝ) * (C₂ ^ 2 * (n : ℝ) * Real.sqrt ε) =
            C₂ ^ 2 * (n : ℝ) ^ 2 * Real.sqrt ε by ring]
        linarith
      refine h1.trans (EReal.coe_le_coe_iff.mpr ?_)
      linarith [hM_tr0 ε hε]
    -- Let `ε → 0⁺`:
    cases h : extEntropy ν_Y with
    | bot => exact bot_le
    | top =>
      have h1 := hfor_eps 1 zero_lt_one
      rw [h] at h1
      exact absurd h1 (by simp)
    | coe r =>
      simp only [add_zero, mul_zero, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      set K := 1 / 2 + C₂ ^ 2 * (n : ℝ) ^ 2 / 2
      have hK : 0 < K := by positivity
      have h1 := hfor_eps ((δ / K) ^ 2) (by positivity)
      rw [h, EReal.coe_le_coe_iff, Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hK.ne'] at h1
      exact h1
  · -- Nonzero case: choose `Γ_ε = U * diag(γ_i + ε) * Uᵀ` with `γ_i = (s/n) * max q_i (√q_i)`:
    let q : Fin n → ℝ := fun i => (n : ℝ) * ev i / s
    have hq_nn : ∀ i, 0 ≤ q i := fun i => div_nonneg (mul_nonneg hn_pos.le (hev_nn i)) hs_pos.le
    let γ : Fin n → ℝ := fun i => (s / (n : ℝ)) * max (q i) (Real.sqrt (q i))
    have hγ_nn : ∀ i, 0 ≤ γ i := fun i =>
      mul_nonneg (by positivity) (le_trans (Real.sqrt_nonneg _) (le_max_right _ _))
    -- For every `ε > 0`, `htest` + `hdet` yields an upper bound that converges as `ε → 0⁺`:
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        extEntropy ν_Y ≤
          ((diffEntropy f + s / 2 +
            (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (γ i + ε)) +
            (mult / 4 : ℝ) * s : ℝ) : EReal) := by
      intro ε hε
      let dε : Fin n → ℝ := fun i => γ i + ε
      have hdε_pos : ∀ i, 0 < dε i := fun i => by linarith [hγ_nn i]
      let Γε : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal dε * U.transpose
      have hΓε_pd : Γε.PosDef := conj_diagonal_posDef hU hdε_pos
      have h1 := htest Γε hΓε_pd
      have hdet_ε := hdet n hn f hf Γε hΓε_pd s hs_pos
      -- Compute `det(I + (C₂² n / s) • Γε)`:
      have hdet_eq : ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γε).det =
          ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * dε i) := by
        have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γε =
            U * Matrix.diagonal (fun i => 1 + (C₂ ^ 2 * (n : ℝ) / s) * dε i) * U.transpose := by
          have h1U : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * U.transpose := by
            rw [Matrix.diagonal_one, Matrix.mul_one, hU.mul_transpose]
          have hsmul : (C₂ ^ 2 * (n : ℝ) / s) • Γε =
              U * Matrix.diagonal (fun i => (C₂ ^ 2 * (n : ℝ) / s) * dε i) * U.transpose := by
            have hd : (C₂ ^ 2 * (n : ℝ) / s) • Matrix.diagonal dε =
                Matrix.diagonal (fun i => (C₂ ^ 2 * (n : ℝ) / s) * dε i) := by
              ext i j; by_cases hij : i = j <;> simp [hij]
            dsimp only [Γε]
            rw [← Matrix.smul_mul, ← Matrix.mul_smul, hd]
          rw [h1U, hsmul, ← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j
          by_cases hij : i = j <;> simp [hij]
        rw [hmat, conj_diagonal_det hU]
      have hQpos : 0 < ∫ y : Vec n, envelopeQ f Γε y := integral_envelopeQ_pos hf.logLaw hΓε_pd
      have hlogQ : Real.log (∫ y : Vec n, envelopeQ f Γε y) ≤
          s / 2 + (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * dε i) := by
        have h2 := Real.log_le_log hQpos hdet_ε
        rw [hdet_eq, Real.log_sqrt (by positivity),
          Real.log_mul (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr fun i _ => by positivity),
          Real.log_exp, Real.log_prod (fun i _ => by positivity)] at h2
        linarith
      -- Bound `(Γε⁻¹ * M).trace ≤ mult * s`:
      have htr : (Γε⁻¹ * M).trace ≤ mult * s := by
        have htr1 := trace_mul_le_of_loewner (posDef_inv hΓε_pd).posSemidef hM_le
        have hinv : Γε⁻¹ = U * Matrix.diagonal (fun i => (dε i)⁻¹) * U.transpose :=
          conj_diagonal_inv hU (fun i => (hdε_pos i).ne')
        have htr_val : (Γε⁻¹ * (mult • (U * Matrix.diagonal ev * U.transpose))).trace =
            mult * ∑ i : Fin n, ev i / dε i := by
          rw [hinv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          congr 1
          have hprod : (U * Matrix.diagonal (fun i => (dε i)⁻¹) * U.transpose) *
              (U * Matrix.diagonal ev * U.transpose) =
              U * Matrix.diagonal (fun i => ev i / dε i) * U.transpose := by
            calc (U * Matrix.diagonal (fun i => (dε i)⁻¹) * U.transpose) *
                    (U * Matrix.diagonal ev * U.transpose)
                = U * Matrix.diagonal (fun i => (dε i)⁻¹) * (U.transpose * U) *
                    Matrix.diagonal ev * U.transpose := by simp [Matrix.mul_assoc]
              _ = U * (Matrix.diagonal (fun i => (dε i)⁻¹) * Matrix.diagonal ev) * U.transpose := by
                    rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun i => ev i / dε i) * U.transpose := by
                    congr 2; rw [Matrix.diagonal_mul_diagonal]
                    ext i j; by_cases hij : i = j <;> simp [hij, div_eq_inv_mul]
          rw [hprod, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
        rw [htr_val] at htr1
        refine htr1.trans (mul_le_mul_of_nonneg_left ?_ hmult.le)
        rw [hs_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        rcases (hev_nn i).eq_or_lt with hev0 | hevpos
        · rw [← hev0, zero_div]
          exact le_min zero_le_one (Real.sqrt_nonneg _)
        · have hqi_pos : 0 < q i := div_pos (mul_pos hn_pos hevpos) hs_pos
          have hγi_pos : 0 < γ i :=
            mul_pos (by positivity) (lt_of_lt_of_le (Real.sqrt_pos.mpr hqi_pos) (le_max_right _ _))
          have hstep1 : ev i / dε i ≤ ev i / γ i :=
            div_le_div_of_nonneg_left hevpos.le hγi_pos (by dsimp [dε]; linarith)
          have hstep2 : ev i / γ i = min 1 (Real.sqrt (q i)) := by
            have hev_eq : ev i = (s / (n : ℝ)) * q i := by
              dsimp [q]; field_simp [hn_pos.ne', hs_pos.ne']
            rw [hev_eq]
            dsimp [γ]
            rw [mul_div_mul_left _ _ (by positivity)]
            by_cases hq1 : q i ≤ 1
            · have hsq1 : Real.sqrt (q i) ≤ 1 := Real.sqrt_le_one.mpr hq1
              have hq_le_sq : q i ≤ Real.sqrt (q i) := by
                have := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg (q i))
                rwa [Real.mul_self_sqrt (hq_nn i), mul_one] at this
              rw [max_eq_right hq_le_sq, min_eq_right hsq1,
                div_eq_iff (Real.sqrt_pos.mpr hqi_pos).ne', Real.mul_self_sqrt (hq_nn i)]
            · push Not at hq1
              have hsq1 : 1 ≤ Real.sqrt (q i) := Real.one_le_sqrt.mpr hq1.le
              have hsq_le_q : Real.sqrt (q i) ≤ q i := by
                have := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg (q i))
                rwa [Real.mul_self_sqrt (hq_nn i), mul_one] at this
              rw [max_eq_left hsq_le_q, min_eq_left hsq1, div_self hqi_pos.ne']
          linarith
      refine h1.trans (EReal.coe_le_coe_iff.mpr ?_)
      linarith
    -- Let `ε → 0⁺`:
    have hlim : extEntropy ν_Y ≤
        ((diffEntropy f + s / 2 +
          (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + C₂ ^ 2 * max (q i) (Real.sqrt (q i))) +
          (mult / 4 : ℝ) * s : ℝ) : EReal) := by
      cases h : extEntropy ν_Y with
      | bot => exact bot_le
      | top =>
        have h1 := hfor_eps 1 zero_lt_one
        rw [h] at h1
        exact absurd (top_le_iff.mp h1) (EReal.coe_ne_top _)
      | coe r =>
        rw [EReal.coe_le_coe_iff]
        have htend_sum : Tendsto (fun ε : ℝ =>
            ∑ i : Fin n, Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (γ i + ε)))
            (𝓝[>] (0 : ℝ))
            (𝓝 (∑ i : Fin n, Real.log (1 + C₂ ^ 2 * max (q i) (Real.sqrt (q i))))) := by
          have htend_each : ∀ i : Fin n, Tendsto (fun ε : ℝ =>
              Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (γ i + ε)))
              (𝓝[>] (0 : ℝ))
              (𝓝 (Real.log (1 + C₂ ^ 2 * max (q i) (Real.sqrt (q i))))) := fun i => by
            have hcont_i : ContinuousAt (fun ε : ℝ =>
                Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (γ i + ε))) 0 := by
              refine (Real.continuousAt_log ?_).comp (by fun_prop)
              have hpos : 0 < 1 + (C₂ ^ 2 * (n : ℝ) / s) * (γ i + 0) := by
                have := hγ_nn i; positivity
              exact hpos.ne'
            have hval_i : Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (γ i + 0)) =
                Real.log (1 + C₂ ^ 2 * max (q i) (Real.sqrt (q i))) := by
              congr 2; dsimp only [γ]; field_simp [hn_pos.ne', hs_pos.ne']; ring
            rw [← hval_i]
            exact hcont_i.tendsto.mono_left nhdsWithin_le_nhds
          have hfin : ∀ S : Finset (Fin n), Tendsto (fun ε : ℝ =>
              ∑ i ∈ S, Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (γ i + ε)))
              (𝓝[>] (0 : ℝ))
              (𝓝 (∑ i ∈ S, Real.log (1 + C₂ ^ 2 * max (q i) (Real.sqrt (q i))))) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (htend_each a).add ih
          exact hfin Finset.univ
        have htend : Tendsto (fun ε : ℝ =>
            diffEntropy f + s / 2 +
            (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (γ i + ε)) +
            (mult / 4 : ℝ) * s)
            (𝓝[>] (0 : ℝ))
            (𝓝 (diffEntropy f + s / 2 +
              (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + C₂ ^ 2 * max (q i) (Real.sqrt (q i))) +
              (mult / 4 : ℝ) * s)) :=
          ((tendsto_const_nhds.add (htend_sum.const_mul (1 / 2 : ℝ))).add tendsto_const_nhds)
        refine ge_of_tendsto htend ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have h1 := hfor_eps ε hε
        rw [h, EReal.coe_le_coe_iff] at h1
        exact h1
    -- Bound `(1/2) ∑ log(1 + C₂² max(q_i, √q_i)) ≤ L + (1/2) max(C₂², log(max 1 C₂²)) * s`:
    refine hlim.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hsum_bound : (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + C₂ ^ 2 * max (q i) (Real.sqrt (q i))) ≤
        L + (1 / 2 : ℝ) * max (C₂ ^ 2) (Real.log (max 1 (C₂ ^ 2))) * s := by
      have hrhs : L + (1 / 2 : ℝ) * max (C₂ ^ 2) (Real.log (max 1 (C₂ ^ 2))) * s =
          (1 / 2 : ℝ) * ∑ i : Fin n,
            (Real.log (1 + q i) + max (C₂ ^ 2) (Real.log (max 1 (C₂ ^ 2))) * min 1 (Real.sqrt (q i))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
        have hL' : L = (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + q i) := hL_eq
        have hs' : s = ∑ i : Fin n, min 1 (Real.sqrt (q i)) := hs_eq
        rw [← hL', ← hs']
        ring
      rw [hrhs]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      by_cases hq1 : q i < 1
      · have hsq1 : Real.sqrt (q i) ≤ 1 := Real.sqrt_le_one.mpr hq1.le
        have hq_le_sq : q i ≤ Real.sqrt (q i) := by
          have := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg (q i))
          rwa [Real.mul_self_sqrt (hq_nn i), mul_one] at this
        rw [max_eq_right hq_le_sq, min_eq_right hsq1]
        have hlog1 : Real.log (1 + C₂ ^ 2 * Real.sqrt (q i)) ≤ C₂ ^ 2 * Real.sqrt (q i) := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + C₂ ^ 2 * Real.sqrt (q i) by positivity)]
        have hlog_nn : 0 ≤ Real.log (1 + q i) := Real.log_nonneg (by linarith [hq_nn i])
        have hmax : C₂ ^ 2 * Real.sqrt (q i) ≤
            max (C₂ ^ 2) (Real.log (max 1 (C₂ ^ 2))) * Real.sqrt (q i) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
        linarith
      · push Not at hq1
        have hsq1 : 1 ≤ Real.sqrt (q i) := Real.one_le_sqrt.mpr hq1
        have hsq_le_q : Real.sqrt (q i) ≤ q i := by
          have := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg (q i))
          rwa [Real.mul_self_sqrt (hq_nn i), mul_one] at this
        rw [max_eq_left hsq_le_q, min_eq_left hsq1, mul_one]
        have hprod : 1 + C₂ ^ 2 * q i ≤ max 1 (C₂ ^ 2) * (1 + q i) := by
          have h1 : 1 ≤ max 1 (C₂ ^ 2) := le_max_left _ _
          have h2 : C₂ ^ 2 ≤ max 1 (C₂ ^ 2) := le_max_right _ _
          nlinarith [hq_nn i]
        have hlog2 := Real.log_le_log (by positivity) hprod
        rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne' (by positivity)] at hlog2
        have hmax : Real.log (max 1 (C₂ ^ 2)) ≤ max (C₂ ^ 2) (Real.log (max 1 (C₂ ^ 2))) :=
          le_max_right _ _
        linarith
    linarith

/-- Upper bound for general targets (`IsDispSpecParam`). -/
private theorem disp_upper_general_of_det
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hdet : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef → ∀ (s : ℝ), 0 < s →
        (∫ y : Vec n, envelopeQ f Γ y) ≤
          Real.sqrt (Real.exp s * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det))
    (hn : 1 ≤ n) (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosSemidef) (s L : ℝ)
    (hspec : IsDispSpecParam Sig hSig s L)
    (f : Vec n → ℝ) (hf : IsotropicLogConcave f)
    (ν_Y : Measure (Vec n)) (hν : HasDensityFiniteFirstMoment ν_Y)
    (hν2 : Integrable (fun y : Vec n => euclidNormSq y) ν_Y)
    (π : Measure (Vec n × Vec n)) (hπ : IsCoupling π f ν_Y) :
    let C_up := (5 / 2 : ℝ) + (1 / 2) * max (C₂ ^ 2) (Real.log (max 1 (C₂ ^ 2)))
    (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
      LoewnerLE (dispSecondMoment π (fun z => z.2 - μ_X z.2)) Sig →
      extEntropy ν_Y ≤ ((diffEntropy f + L + C_up * s : ℝ) : EReal)) ∧
    (LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig →
      extEntropy ν_Y ≤ ((diffEntropy f + L + C_up * s : ℝ) : EReal)) := by
  have : IsProbabilityMeasure π := hπ.prob
  have : IsProbabilityMeasure ν_Y := hν.prob
  have hlaw := hf.logLaw.law
  have hmom := hf.logLaw.moments
  let U := eigMat hSig.isHermitian
  have hU := eigMat_orth hSig.isHermitian
  let ev := hSig.isHermitian.eigenvalues
  have hSig_eq : U * Matrix.diagonal ev * U.transpose = Sig := (spectral_eq hSig.isHermitian).symm
  have hspec_or : (U * Matrix.diagonal ev * U.transpose = 0 ∧ s = 0 ∧ L = 0) ∨
      (0 < s ∧
        s = ∑ i : Fin n, min 1 (Real.sqrt ((n : ℝ) * ev i / s)) ∧
        L = (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + (n : ℝ) * ev i / s)) := by
    rw [hSig_eq]
    unfold IsDispSpecParam at hspec
    by_cases h0 : Sig = 0
    · simp only [h0, ↓reduceIte] at hspec; exact Or.inl ⟨h0, hspec.1, hspec.2⟩
    · simp only [h0, ↓reduceIte] at hspec; exact Or.inr hspec
  have hs_nn : 0 ≤ s := by
    rcases hspec_or with ⟨_, rfl, _⟩ | ⟨hs, _, _⟩
    · exact le_rfl
    · exact hs.le
  have hx_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i) π := fun i => by
    have h1 : Integrable (fun x : Vec n => x i) (LogConcaveEntropy278.densityMeasure volume f) :=
      hlaw.integrable_iff.mpr (LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i)
    rw [← hπ.fst] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hx_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (z.1 i) ^ 2) π := fun i => by
    have h1 : Integrable (fun x : Vec n => (x i) ^ 2) (LogConcaveEntropy278.densityMeasure volume f) :=
      hlaw.integrable_iff.mpr (hmom i)
    rw [← hπ.fst] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hy_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (z.2 i) ^ 2) π := fun i => by
    have h1 : Integrable (fun y : Vec n => (y i) ^ 2) ν_Y := by
      refine hν2.mono' ((continuous_apply i).pow 2).aestronglyMeasurable (.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    rw [← hπ.snd] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).mp h1
  constructor
  · intro μ_X hμ hle
    have hμ_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (μ_X z.2 i) ^ 2) π := fun i => by
      have h := (condMean_jensen_sq hμ hx_int (Pi.single i 1)
        ((hx_sq i).congr (.of_forall fun z => by simp [dot, Pi.single_apply]))).1
      exact h.congr (.of_forall fun z => by simp [dot, Pi.single_apply])
    have hδ_meas : ∀ i : Fin n, AEStronglyMeasurable (fun z : Vec n × Vec n => (z.2 - μ_X z.2) i) π :=
      fun i => (((continuous_apply i).measurable.comp measurable_snd).sub
        ((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd))).aestronglyMeasurable
    have hδ_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => ((z.2 - μ_X z.2) i) ^ 2) π := fun i => by
      refine (((hy_sq i).add (hμ_sq i)).const_mul 2).mono' ((hδ_meas i).pow 2) (.of_forall fun z => ?_)
      simp only [Pi.sub_apply, Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (z.2 i + μ_X z.2 i)]
    have hM_psd := dispSecondMoment_posSemidef hδ_meas hδ_sq
    have hM_le1 : LoewnerLE (dispSecondMoment π (fun z => z.2 - μ_X z.2))
        ((1 : ℝ) • (U * Matrix.diagonal ev * U.transpose)) := by
      rwa [one_smul, hSig_eq]
    have hbound := spectral_upper_of_transport_test hC₂ hdet hn hf hM_psd
      (fun Γ hΓ => transport_test_cond hf hν hν2 hπ hμ hΓ)
      U hU ev hSig.eigenvalues_nonneg 1 zero_lt_one hM_le1 hspec_or
    refine hbound.trans (EReal.coe_le_coe_iff.mpr ?_)
    nlinarith [hs_nn]
  · intro hle
    have hδ_meas : ∀ i : Fin n, AEStronglyMeasurable (fun z : Vec n × Vec n => (z.2 - z.1) i) π :=
      fun i => (((continuous_apply i).comp continuous_snd).sub
        ((continuous_apply i).comp continuous_fst)).aestronglyMeasurable
    have hδ_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => ((z.2 - z.1) i) ^ 2) π := fun i => by
      refine (((hy_sq i).add (hx_sq i)).const_mul 2).mono' ((hδ_meas i).pow 2) (.of_forall fun z => ?_)
      simp only [Pi.sub_apply, Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (z.2 i + z.1 i)]
    have hM_psd := dispSecondMoment_posSemidef hδ_meas hδ_sq
    have hM_le1 : LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1))
        ((1 : ℝ) • (U * Matrix.diagonal ev * U.transpose)) := by
      rwa [one_smul, hSig_eq]
    have hbound := spectral_upper_of_transport_test hC₂ hdet hn hf hM_psd
      (fun Γ hΓ => transport_test_uncond hf hν hν2 hπ hΓ)
      U hU ev hSig.eigenvalues_nonneg 1 zero_lt_one hM_le1 hspec_or
    refine hbound.trans (EReal.coe_le_coe_iff.mpr ?_)
    nlinarith [hs_nn]

/-- Upper bound for isotropic log-concave targets (`IsDispSpecParamTrunc`). -/
private theorem disp_upper_trunc_of_det
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hdet : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef → ∀ (s : ℝ), 0 < s →
        (∫ y : Vec n, envelopeQ f Γ y) ≤
          Real.sqrt (Real.exp s * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det))
    (hn : 1 ≤ n) (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosSemidef) (s L : ℝ)
    (hspec : IsDispSpecParamTrunc Sig hSig s L)
    (f g : Vec n → ℝ) (hf : IsotropicLogConcave f) (hg : IsotropicLogConcave g)
    (π : Measure (Vec n × Vec n))
    (hπ : IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g)) :
    let C_up := (5 / 2 : ℝ) + (1 / 2) * max (C₂ ^ 2) (Real.log (max 1 (C₂ ^ 2)))
    (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
      LoewnerLE (dispSecondMoment π (fun z => z.2 - μ_X z.2)) Sig →
      diffEntropy g - diffEntropy f ≤ L + C_up * s) ∧
    (LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig →
      diffEntropy g - diffEntropy f ≤ L + C_up * s) := by
  have : IsProbabilityMeasure π := hπ.prob
  have hlaw_f := hf.logLaw.law
  have hmom_f := hf.logLaw.moments
  have hlaw_g := hg.logLaw.law
  have hmom_g := hg.logLaw.moments
  let ν_Y := LogConcaveEntropy278.densityMeasure volume g
  have hν2 : Integrable (fun y : Vec n => euclidNormSq y) ν_Y := by
    rw [hlaw_g.integrable_iff]
    simp only [euclidNormSq, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => hmom_g i
  have hν : HasDensityFiniteFirstMoment ν_Y := by
    refine ⟨hlaw_g.prob, LogConcaveEntropy278.densityMeasure_ac volume g, ?_⟩
    have : IsProbabilityMeasure ν_Y := hlaw_g.prob
    refine (hν2.add (integrable_const (1 : ℝ))).mono'
      (by
        have hc : Continuous (fun y : Vec n => euclidNorm y) := by
          simp only [euclidNorm, euclidNormSq]; fun_prop
        exact hc.aestronglyMeasurable) (.of_forall fun y => ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (euclidNorm_nonneg y)]
    nlinarith [sq_nonneg (euclidNorm y - 1), euclidNorm_sq y]
  have hext_g : extEntropy ν_Y = ((diffEntropy g : ℝ) : EReal) := hlaw_g.relDiffEntropy_eq
  let U := eigMat hSig.isHermitian
  have hU := eigMat_orth hSig.isHermitian
  let ev := hSig.isHermitian.eigenvalues
  let evT : Fin n → ℝ := fun i => min (ev i) 1
  have hevT_nn : ∀ i, 0 ≤ evT i := fun i => le_min (hSig.eigenvalues_nonneg i) zero_le_one
  have hSigT_zero_iff : U * Matrix.diagonal evT * U.transpose = 0 ↔ Sig = 0 := by
    constructor
    · intro h0
      have hdiag0 : Matrix.diagonal evT = 0 := by
        have := congrArg (fun M => U.transpose * M * U) h0
        simp only [Matrix.mul_zero, Matrix.zero_mul] at this
        have hl : U.transpose * (U * Matrix.diagonal evT * U.transpose) * U = Matrix.diagonal evT := by
          calc U.transpose * (U * Matrix.diagonal evT * U.transpose) * U
              = (U.transpose * U) * Matrix.diagonal evT * (U.transpose * U) := by simp [Matrix.mul_assoc]
            _ = Matrix.diagonal evT := by rw [hU, Matrix.one_mul, Matrix.mul_one]
        rwa [hl] at this
      have hev0 : ∀ i, ev i = 0 := fun i => by
        have hti : evT i = 0 := by
          have := congrFun (congrFun hdiag0 i) i
          simpa using this
        have hnn := hSig.eigenvalues_nonneg i
        rcases le_total (ev i) 1 with h1 | h1
        · dsimp only [evT] at hti; rwa [min_eq_left h1] at hti
        · dsimp only [evT] at hti; rw [min_eq_right h1] at hti; norm_num at hti
      rw [spectral_eq hSig.isHermitian]
      have : Matrix.diagonal ev = 0 := by ext i j; by_cases hij : i = j <;> simp [hij, hev0]
      rw [this, Matrix.mul_zero, Matrix.zero_mul]
    · intro h0
      have hev0 : ∀ i, ev i = 0 := fun i => by
        have hspec : (0 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal ev * U.transpose :=
          h0 ▸ spectral_eq hSig.isHermitian
        have := congrArg (fun M => U.transpose * M * U) hspec.symm
        simp only [Matrix.mul_zero, Matrix.zero_mul] at this
        have hl : U.transpose * (U * Matrix.diagonal ev * U.transpose) * U = Matrix.diagonal ev := by
          calc U.transpose * (U * Matrix.diagonal ev * U.transpose) * U
              = (U.transpose * U) * Matrix.diagonal ev * (U.transpose * U) := by simp [Matrix.mul_assoc]
            _ = Matrix.diagonal ev := by rw [hU, Matrix.one_mul, Matrix.mul_one]
        rw [hl] at this
        have := congrFun (congrFun this i) i
        simpa using this
      have : Matrix.diagonal evT = 0 := by
        ext i j; by_cases hij : i = j <;> simp [hij, evT, hev0]
      rw [this, Matrix.mul_zero, Matrix.zero_mul]
  have hspec_or : (U * Matrix.diagonal evT * U.transpose = 0 ∧ s = 0 ∧ L = 0) ∨
      (0 < s ∧
        s = ∑ i : Fin n, min 1 (Real.sqrt ((n : ℝ) * evT i / s)) ∧
        L = (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + (n : ℝ) * evT i / s)) := by
    unfold IsDispSpecParamTrunc at hspec
    by_cases h0 : Sig = 0
    · simp only [h0, ↓reduceIte] at hspec
      exact Or.inl ⟨hSigT_zero_iff.mpr h0, hspec.1, hspec.2⟩
    · simp only [h0, ↓reduceIte] at hspec
      exact Or.inr hspec
  -- Isotropic second moment identities for `X` and `Y`:
  have hdot_sq_iso : ∀ {h : Vec n → ℝ}, IsotropicLogConcave h → ∀ u : Vec n,
      (∫ x : Vec n, (dot u x) ^ 2 ∂LogConcaveEntropy278.densityMeasure volume h) = euclidNormSq u := by
    intro h hh u
    rw [hh.logLaw.law.integral]
    have hfn : (fun x : Vec n => (dot u x) ^ 2 * h x) =
        fun x => ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (x i * x j * h x) := by
      funext x
      simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hfn, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (LogConcaveEntropy278.Affine.integrable_coord_mul hh.logLaw.law hh.logLaw.moments i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ =>
      (LogConcaveEntropy278.Affine.integrable_coord_mul hh.logLaw.law hh.logLaw.moments _ j).const_mul _,
      integral_const_mul]
    have hcov : ∀ i j, (∫ x, x i * x j * h x) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j => by
      have h1 := congrFun (congrFun hh.normalized i) j
      simpa only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hh.centered, sub_zero] using h1
    simp_rw [hcov]
    simp only [euclidNormSq, sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hx_int : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i) π := fun i => by
    have h1 : Integrable (fun x : Vec n => x i) (LogConcaveEntropy278.densityMeasure volume f) :=
      hlaw_f.integrable_iff.mpr (LogConcaveEntropy278.Affine.integrable_coord hlaw_f hmom_f i)
    rw [← hπ.fst] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hx_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (z.1 i) ^ 2) π := fun i => by
    have h1 : Integrable (fun x : Vec n => (x i) ^ 2) (LogConcaveEntropy278.densityMeasure volume f) :=
      hlaw_f.integrable_iff.mpr (hmom_f i)
    rw [← hπ.fst] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hy_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (z.2 i) ^ 2) π := fun i => by
    have h1 : Integrable (fun y : Vec n => (y i) ^ 2) (LogConcaveEntropy278.densityMeasure volume g) :=
      hlaw_g.integrable_iff.mpr (hmom_g i)
    rw [← hπ.snd] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).mp h1
  have hdotX_int : ∀ u : Vec n, Integrable (fun z : Vec n × Vec n => (dot u z.1) ^ 2) π := fun u => by
    have hc : Continuous (fun z : Vec n × Vec n => (dot u z.1) ^ 2) := by simp only [dot]; fun_prop
    refine ((integrable_finsetSum Finset.univ fun i _ => hx_sq i).const_mul (euclidNormSq u)).mono'
      hc.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact dot_sq_le_mul u z.1
  have hdotY_int : ∀ u : Vec n, Integrable (fun z : Vec n × Vec n => (dot u z.2) ^ 2) π := fun u => by
    have hc : Continuous (fun z : Vec n × Vec n => (dot u z.2) ^ 2) := by simp only [dot]; fun_prop
    refine ((integrable_finsetSum Finset.univ fun i _ => hy_sq i).const_mul (euclidNormSq u)).mono'
      hc.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact dot_sq_le_mul u z.2
  have hdotX_val : ∀ u : Vec n, (∫ z : Vec n × Vec n, (dot u z.1) ^ 2 ∂π) = euclidNormSq u := fun u => by
    have hc : Continuous (fun x : Vec n => (dot u x) ^ 2) := by simp only [dot]; fun_prop
    rw [← hdot_sq_iso hf u, ← hπ.fst, integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
  have hdotY_val : ∀ u : Vec n, (∫ z : Vec n × Vec n, (dot u z.2) ^ 2 ∂π) = euclidNormSq u := fun u => by
    have hc : Continuous (fun y : Vec n => (dot u y) ^ 2) := by simp only [dot]; fun_prop
    rw [← hdot_sq_iso hg u, ← hπ.snd, integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable]
  constructor
  · intro μ_X hμ hle
    have hμ_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (μ_X z.2 i) ^ 2) π := fun i => by
      have h := (condMean_jensen_sq hμ hx_int (Pi.single i 1)
        ((hx_sq i).congr (.of_forall fun z => by simp [dot, Pi.single_apply]))).1
      exact h.congr (.of_forall fun z => by simp [dot, Pi.single_apply])
    have hδ_meas : ∀ i : Fin n, AEStronglyMeasurable (fun z : Vec n × Vec n => (z.2 - μ_X z.2) i) π :=
      fun i => (((continuous_apply i).measurable.comp measurable_snd).sub
        ((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd))).aestronglyMeasurable
    have hδ_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => ((z.2 - μ_X z.2) i) ^ 2) π := fun i => by
      refine (((hy_sq i).add (hμ_sq i)).const_mul 2).mono' ((hδ_meas i).pow 2) (.of_forall fun z => ?_)
      simp only [Pi.sub_apply, Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (z.2 i + μ_X z.2 i)]
    have hM_psd := dispSecondMoment_posSemidef hδ_meas hδ_sq
    have hM4 : LoewnerLE (dispSecondMoment π (fun z => z.2 - μ_X z.2)) ((4 : ℝ) • 1) := by
      rw [LoewnerLE, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(Matrix.PosDef.one.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 4)).isHermitian.sub
        hM_psd.isHermitian, fun u => ?_⟩
      change 0 ≤ star u ⬝ᵥ (((4 : ℝ) • 1 - dispSecondMoment π (fun z => z.2 - μ_X z.2)).mulVec u)
      rw [Matrix.sub_mulVec, dotProduct_sub, ← quadForm_eq_dotProduct_mulVec,
        ← quadForm_eq_dotProduct_mulVec]
      have hq4 : quadForm ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) u = 4 * euclidNormSq u := by
        simp [quadForm, Matrix.smul_mulVec, Matrix.one_mulVec, dot_smul_right, dot_self]
      have hqM : quadForm (dispSecondMoment π (fun z => z.2 - μ_X z.2)) u =
          ∫ z, (dot u (z.2 - μ_X z.2)) ^ 2 ∂π := by
        have hmul := dispSecondMoment_integrable_mul hδ_meas hδ_sq
        simp only [quadForm, dot, Matrix.mulVec, dotProduct, dispSecondMoment, Matrix.of_apply,
          Finset.mul_sum]
        have hfn : (fun z : Vec n × Vec n => (∑ i : Fin n, u i * (z.2 - μ_X z.2) i) ^ 2) =
            fun z => ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * ((z.2 - μ_X z.2) i * (z.2 - μ_X z.2) j) := by
          funext z; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfn, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (hmul i j).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hmul i j).const_mul _]
        refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
      obtain ⟨hμ_dot_int, hμ_dot_le⟩ := condMean_jensen_sq hμ hx_int u (hdotX_int u)
      have hδ_dot_int : Integrable (fun z : Vec n × Vec n => (dot u (z.2 - μ_X z.2)) ^ 2) π := by
        refine (((hdotY_int u).add hμ_dot_int).const_mul 2).mono' ?_ (.of_forall fun z => ?_)
        · have hc : Continuous (fun x : Vec n => dot u x) := by simp only [dot]; fun_prop
          exact ((hc.measurable.comp (measurable_snd.sub (hμ.measurable.comp measurable_snd))).pow_const 2).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (sq_nonneg _), dot_comm, dot_sub_left, dot_comm _ u, dot_comm _ u]
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg (dot u z.2 + dot u (μ_X z.2))]
      have hineq : (∫ z, (dot u (z.2 - μ_X z.2)) ^ 2 ∂π) ≤
          ∫ z, 2 * ((dot u z.2) ^ 2 + (dot u (μ_X z.2)) ^ 2) ∂π := by
        refine integral_mono hδ_dot_int (((hdotY_int u).add hμ_dot_int).const_mul 2) fun z => ?_
        rw [dot_comm, dot_sub_left, dot_comm _ u, dot_comm _ u]
        nlinarith [sq_nonneg (dot u z.2 + dot u (μ_X z.2))]
      rw [integral_const_mul, integral_add (hdotY_int u) hμ_dot_int, hdotY_val u] at hineq
      rw [hdotX_val u] at hμ_dot_le
      linarith
    have hM8 := loewner_trunc_eight hM_psd hSig hle hM4
    have hbound := spectral_upper_of_transport_test hC₂ hdet hn hf hM_psd
      (fun Γ hΓ => transport_test_cond hf hν hν2 hπ hμ hΓ)
      U hU evT hevT_nn 8 (by norm_num) hM8 hspec_or
    rw [hext_g, EReal.coe_le_coe_iff] at hbound
    norm_num at hbound
    linarith
  · intro hle
    have hδ_meas : ∀ i : Fin n, AEStronglyMeasurable (fun z : Vec n × Vec n => (z.2 - z.1) i) π :=
      fun i => (((continuous_apply i).comp continuous_snd).sub
        ((continuous_apply i).comp continuous_fst)).aestronglyMeasurable
    have hδ_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => ((z.2 - z.1) i) ^ 2) π := fun i => by
      refine (((hy_sq i).add (hx_sq i)).const_mul 2).mono' ((hδ_meas i).pow 2) (.of_forall fun z => ?_)
      simp only [Pi.sub_apply, Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (z.2 i + z.1 i)]
    have hM_psd := dispSecondMoment_posSemidef hδ_meas hδ_sq
    have hM4 : LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) ((4 : ℝ) • 1) := by
      rw [LoewnerLE, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(Matrix.PosDef.one.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 4)).isHermitian.sub
        hM_psd.isHermitian, fun u => ?_⟩
      change 0 ≤ star u ⬝ᵥ (((4 : ℝ) • 1 - dispSecondMoment π (fun z => z.2 - z.1)).mulVec u)
      rw [Matrix.sub_mulVec, dotProduct_sub, ← quadForm_eq_dotProduct_mulVec,
        ← quadForm_eq_dotProduct_mulVec]
      have hq4 : quadForm ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) u = 4 * euclidNormSq u := by
        simp [quadForm, Matrix.smul_mulVec, Matrix.one_mulVec, dot_smul_right, dot_self]
      have hqM : quadForm (dispSecondMoment π (fun z => z.2 - z.1)) u =
          ∫ z, (dot u (z.2 - z.1)) ^ 2 ∂π := by
        have hmul := dispSecondMoment_integrable_mul hδ_meas hδ_sq
        simp only [quadForm, dot, Matrix.mulVec, dotProduct, dispSecondMoment, Matrix.of_apply,
          Finset.mul_sum]
        have hfn : (fun z : Vec n × Vec n => (∑ i : Fin n, u i * (z.2 - z.1) i) ^ 2) =
            fun z => ∑ i : Fin n, ∑ j : Fin n, (u i * u j) * ((z.2 - z.1) i * (z.2 - z.1) j) := by
          funext z; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfn, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (hmul i j).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hmul i j).const_mul _]
        refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
      have hδ_dot_int : Integrable (fun z : Vec n × Vec n => (dot u (z.2 - z.1)) ^ 2) π := by
        have hc : Continuous (fun z : Vec n × Vec n => (dot u (z.2 - z.1)) ^ 2) := by
          simp only [dot, Pi.sub_apply]; fun_prop
        refine (((hdotY_int u).add (hdotX_int u)).const_mul 2).mono'
          hc.aestronglyMeasurable (.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), dot_comm, dot_sub_left, dot_comm _ u, dot_comm _ u]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (dot u z.2 + dot u z.1)]
      have hineq : (∫ z, (dot u (z.2 - z.1)) ^ 2 ∂π) ≤
          ∫ z, 2 * ((dot u z.2) ^ 2 + (dot u z.1) ^ 2) ∂π := by
        refine integral_mono hδ_dot_int (((hdotY_int u).add (hdotX_int u)).const_mul 2) fun z => ?_
        rw [dot_comm, dot_sub_left, dot_comm _ u, dot_comm _ u]
        nlinarith [sq_nonneg (dot u z.2 + dot u z.1)]
      rw [integral_const_mul, integral_add (hdotY_int u) (hdotX_int u), hdotY_val u, hdotX_val u] at hineq
      linarith
    have hM8 := loewner_trunc_eight hM_psd hSig hle hM4
    have hbound := spectral_upper_of_transport_test hC₂ hdet hn hf hM_psd
      (fun Γ hΓ => transport_test_uncond hf hν hν2 hπ hΓ)
      U hU evT hevT_nn 8 (by norm_num) hM8 hspec_or
    rw [hext_g, EReal.coe_le_coe_iff] at hbound
    norm_num at hbound
    linarith

end UpperBounds

/-! ## Section 3: 1D Trapezoid Convolution, Monotone Transport, and Cube Chord Moments -/

section Trapezoid1D

/-- 1D trapezoid density: convolution of `Unif[-ℓ/2, ℓ/2]` and `Unif[-a, a]`. -/
private def trapDens (ℓ a z : ℝ) : ℝ :=
  (2 * a * ℓ)⁻¹ * max 0 (min a (z + ℓ / 2) - max (-a) (z - ℓ / 2))

/-- Explicit C¹ CDF of `trapDens ℓ a`. -/
private def trapCDF (ℓ a z : ℝ) : ℝ :=
  let M := max (ℓ / 2) a
  let r := min (ℓ / 2) a
  if z ≤ -(M + r) then 0
  else if z ≤ -(M - r) then (M + r + z) ^ 2 / (8 * M * r)
  else if z ≤ M - r then 1 / 2 + z / (2 * M)
  else if z ≤ M + r then 1 - (M + r - z) ^ 2 / (8 * M * r)
  else 1

/-- Explicit odd increasing quantile transport map from `Unif[-ℓ/2, ℓ/2]` to `trapDens ℓ a`. -/
private def trapMap (ℓ a u : ℝ) : ℝ :=
  let M := max (ℓ / 2) a
  let r := min (ℓ / 2) a
  let p := |u| / ℓ
  let q :=
    if p ≤ (M - r) / (2 * M) then 2 * M * p
    else M + r - 2 * Real.sqrt (M * r * max 0 (1 - 2 * p))
  if 0 ≤ u then q else -q

/-- Entropy gain function `ψ(v) = log max(1, v) + (1/2) min(v, 1/v)` for `v > 0`. -/
private def trapGain (v : ℝ) : ℝ :=
  Real.log (max 1 v) + (1 / 2 : ℝ) * min v v⁻¹

private theorem trapDens_eq_piecewise {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) (z : ℝ) :
    let M := max (ℓ / 2) a
    let r := min (ℓ / 2) a
    trapDens ℓ a z =
      if |z| ≤ M - r then (2 * M)⁻¹
      else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r)
      else 0 := by
  intro M r
  have hM : 0 < M := lt_of_lt_of_le ha (le_max_right _ _)
  have hr : 0 < r := lt_min (half_pos hℓ) ha
  have hMr : 4 * M * r = 2 * a * ℓ := by
    dsimp only [M, r]
    rcases le_total (ℓ / 2) a with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]; ring
  have hsum : M + r = ℓ / 2 + a := by
    dsimp only [M, r]
    rcases le_total (ℓ / 2) a with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  have hsub : M - r = |ℓ / 2 - a| := by
    dsimp only [M, r]
    rcases le_total (ℓ / 2) a with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
  have hmin_eq : min a (z + ℓ / 2) - max (-a) (z - ℓ / 2) = min (2 * r) (M + r - |z|) := by
    rw [hsum]
    have h2r : 2 * r = min ℓ (2 * a) := by
      dsimp only [r]
      rcases le_total (ℓ / 2) a with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h, min_eq_right (by linarith)]
    rw [h2r]
    rcases le_total z 0 with hz | hz
    · rw [abs_of_nonpos hz]; simp only [min_def, max_def]; split_ifs <;> linarith
    · rw [abs_of_nonneg hz]; simp only [min_def, max_def]; split_ifs <;> linarith
  unfold trapDens
  rw [hmin_eq, ← hMr]
  split_ifs with h1 h2
  · have hle : 2 * r ≤ M + r - |z| := by linarith
    rw [min_eq_left hle, max_eq_right (by linarith)]
    field_simp [hM.ne', hr.ne']; norm_num
  · have hle : M + r - |z| ≤ 2 * r := by linarith
    have hnn : 0 ≤ M + r - |z| := by linarith
    rw [min_eq_right hle, max_eq_right hnn, div_eq_inv_mul]
  · have hle : M + r - |z| ≤ 2 * r := by linarith
    have hnp : M + r - |z| ≤ 0 := by linarith
    rw [min_eq_right hle, max_eq_left hnp, mul_zero]

private theorem trapDens_nonneg {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) (z : ℝ) :
    0 ≤ trapDens ℓ a z := by
  unfold trapDens; positivity

private theorem trapDens_continuous {ℓ a : ℝ} : Continuous (trapDens ℓ a) := by
  unfold trapDens; fun_prop

private theorem trapDens_even (ℓ a z : ℝ) : trapDens ℓ a (-z) = trapDens ℓ a z := by
  unfold trapDens
  congr 2
  have h1 : min a (-z + ℓ / 2) = -max (-a) (z - ℓ / 2) := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have h2 : max (-a) (-z - ℓ / 2) = -min a (z + ℓ / 2) := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  rw [h1, h2]; ring

private theorem hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hl : HasDerivWithinAt f f' (Set.Iic x) x)
    (hr : HasDerivWithinAt f f' (Set.Ici x) x) :
    HasDerivAt f f' x := by
  rw [hasDerivAt_iff_tendsto_slope]
  rw [hasDerivWithinAt_iff_tendsto_slope] at hl hr
  rw [Metric.tendsto_nhds] at hl hr ⊢
  intro ε hε
  have h1 := hl ε hε
  have h2 := hr ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1 h2 ⊢
  obtain ⟨δ₁, hδ₁, h1'⟩ := h1
  obtain ⟨δ₂, hδ₂, h2'⟩ := h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hne => ?_⟩
  rcases le_total y x with hle | hle
  · exact h1' (lt_of_lt_of_le hy (min_le_left _ _)) ⟨hle, hne⟩
  · exact h2' (lt_of_lt_of_le hy (min_le_right _ _)) ⟨hle, hne⟩

private theorem trapDens_hasDerivAt_trapCDF {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) (z : ℝ) :
    HasDerivAt (trapCDF ℓ a) (trapDens ℓ a z) z := by
  set M := max (ℓ / 2) a
  set r := min (ℓ / 2) a
  have hM : 0 < M := lt_of_lt_of_le ha (le_max_right _ _)
  have hr : 0 < r := lt_min (half_pos hℓ) ha
  have hrM : r ≤ M := (min_le_left _ _).trans (le_max_left _ _)
  have h1 : -(M + r) < -(M - r) := by linarith
  have h2 : -(M - r) ≤ M - r := by linarith
  have h3 : M - r < M + r := by linarith
  rw [trapDens_eq_piecewise hℓ ha z]
  let f0 : ℝ → ℝ := fun _ => 0
  let f1 : ℝ → ℝ := fun u => (M + r + u) ^ 2 / (8 * M * r)
  let f2 : ℝ → ℝ := fun u => 1 / 2 + u / (2 * M)
  let f3 : ℝ → ℝ := fun u => 1 - (M + r - u) ^ 2 / (8 * M * r)
  let f4 : ℝ → ℝ := fun _ => 1
  have hd0 : ∀ u, HasDerivAt f0 0 u := fun u => hasDerivAt_const u 0
  have hd1 : ∀ u, HasDerivAt f1 ((M + r + u) / (4 * M * r)) u := fun u => by
    have hlin : HasDerivAt (fun x : ℝ => M + r + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add (M + r)
    have hsq := (hlin.pow 2).div_const (8 * M * r)
    refine hsq.congr_deriv ?_
    field_simp [hM.ne', hr.ne']; ring
  have hd2 : ∀ u, HasDerivAt f2 (2 * M)⁻¹ u := fun u => by
    have := ((hasDerivAt_id u).div_const (2 * M)).const_add (1 / 2 : ℝ)
    exact this.congr_deriv (by simp [one_div])
  have hd3 : ∀ u, HasDerivAt f3 ((M + r - u) / (4 * M * r)) u := fun u => by
    have hlin : HasDerivAt (fun x : ℝ => M + r - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (M + r)
    have hsq := ((hlin.pow 2).div_const (8 * M * r)).const_sub 1
    refine hsq.congr_deriv ?_
    field_simp [hM.ne', hr.ne']; ring
  have hd4 : ∀ u, HasDerivAt f4 0 u := fun u => hasDerivAt_const u 1
  -- Auxiliary: agreement of `trapCDF` with `f_i` on each closed region:
  have hcdf_eq : ∀ u, trapCDF ℓ a u =
      if u ≤ -(M + r) then f0 u
      else if u ≤ -(M - r) then f1 u
      else if u ≤ M - r then f2 u
      else if u ≤ M + r then f3 u
      else f4 u := fun _ => rfl
  -- Boundary value equalities:
  have hb1 : f0 (-(M + r)) = f1 (-(M + r)) := by simp [f0, f1]
  have hb2 : f1 (-(M - r)) = f2 (-(M - r)) := by
    simp only [f1, f2]; field_simp [hM.ne', hr.ne']; ring
  have hb3 : f2 (M - r) = f3 (M - r) := by
    simp only [f2, f3]; field_simp [hM.ne', hr.ne']; ring
  have hb4 : f3 (M + r) = f4 (M + r) := by simp [f3, f4]
  have hL : ∀ u ≤ -(M + r), trapCDF ℓ a u = f0 u := fun u hu => by rw [hcdf_eq, if_pos hu]
  have hR1 : ∀ u, -(M + r) ≤ u → u ≤ -(M - r) → trapCDF ℓ a u = f1 u := fun u hu1 hu2 => by
    rw [hcdf_eq]
    by_cases h0 : u ≤ -(M + r)
    · have : u = -(M + r) := le_antisymm h0 hu1
      rw [if_pos h0, this, hb1]
    · rw [if_neg h0, if_pos hu2]
  have hR2 : ∀ u, -(M - r) ≤ u → u ≤ M - r → trapCDF ℓ a u = f2 u := fun u hu1 hu2 => by
    rw [hcdf_eq]
    by_cases h0 : u ≤ -(M + r)
    · exfalso; linarith
    · by_cases h01 : u ≤ -(M - r)
      · have : u = -(M - r) := le_antisymm h01 hu1
        rw [if_neg h0, if_pos h01, this, hb2]
      · rw [if_neg h0, if_neg h01, if_pos hu2]
  have hR3 : ∀ u, M - r ≤ u → u ≤ M + r → trapCDF ℓ a u = f3 u := fun u hu1 hu2 => by
    rw [hcdf_eq]
    by_cases h0 : u ≤ -(M + r)
    · exfalso; linarith
    · by_cases h01 : u ≤ -(M - r)
      · have : u = -(M - r) := le_antisymm h01 (by linarith)
        have hMr0 : M - r = 0 := by linarith
        rw [if_neg h0, if_pos h01, this, hb2, show -(M - r) = M - r by linarith, hb3]
      · by_cases h02 : u ≤ M - r
        · have : u = M - r := le_antisymm h02 hu1
          rw [if_neg h0, if_neg h01, if_pos h02, this, hb3]
        · rw [if_neg h0, if_neg h01, if_neg h02, if_pos hu2]
  have hR4 : ∀ u, M + r ≤ u → trapCDF ℓ a u = f4 u := fun u hu => by
    rw [hcdf_eq]
    by_cases h0 : u ≤ -(M + r)
    · exfalso; linarith
    · by_cases h01 : u ≤ -(M - r)
      · exfalso; linarith
      · by_cases h02 : u ≤ M - r
        · exfalso; linarith
        · by_cases h03 : u ≤ M + r
          · have : u = M + r := le_antisymm h03 hu
            rw [if_neg h0, if_neg h01, if_neg h02, if_pos h03, this, hb4]
          · rw [if_neg h0, if_neg h01, if_neg h02, if_neg h03]
  -- Left and right derivatives by cases on where `z` sits:
  apply hasDerivAt_of_Iic_Ici
  · -- Left derivative (`Iic z`):
    by_cases hz1 : z ≤ -(M + r)
    · have hval : (if |z| ≤ M - r then (2 * M)⁻¹ else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r) else 0) = 0 := by
        have habs : |z| = -z := abs_of_nonpos (by linarith)
        rw [habs]
        by_cases ha1 : -z ≤ M - r
        · exfalso; linarith
        · by_cases ha2 : -z ≤ M + r
          · have : z = -(M + r) := by linarith
            rw [if_neg ha1, if_pos ha2, this]; ring
          · rw [if_neg ha1, if_neg ha2]
      rw [hval]
      exact (hd0 z).hasDerivWithinAt.congr (fun u hu => hL u (hu.trans hz1)) (hL z hz1)
    · push Not at hz1
      by_cases hz2 : z ≤ -(M - r)
      · have hval : (if |z| ≤ M - r then (2 * M)⁻¹ else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r) else 0) =
            (M + r + z) / (4 * M * r) := by
          have habs : |z| = -z := abs_of_nonpos (by linarith)
          rw [habs]
          by_cases ha1 : -z ≤ M - r
          · have : z = -(M - r) := by linarith
            rw [if_pos ha1, this]; field_simp [hM.ne', hr.ne']; ring
          · rw [if_neg ha1, if_pos (by linarith)]; ring
        rw [hval]
        refine (hd1 z).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hR1 z hz1.le hz2)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz1), self_mem_nhdsWithin] with u hu1 hu2
        exact hR1 u hu1.le (hu2.trans hz2)
      · push Not at hz2
        by_cases hz3 : z ≤ M - r
        · have hval : (if |z| ≤ M - r then (2 * M)⁻¹ else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r) else 0) =
              (2 * M)⁻¹ := by
            rw [if_pos (abs_le.mpr ⟨by linarith, hz3⟩)]
          rw [hval]
          refine (hd2 z).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hR2 z hz2.le hz3)
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz2), self_mem_nhdsWithin] with u hu1 hu2
          exact hR2 u hu1.le (hu2.trans hz3)
        · push Not at hz3
          by_cases hz4 : z ≤ M + r
          · have hval : (if |z| ≤ M - r then (2 * M)⁻¹ else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r) else 0) =
                (M + r - z) / (4 * M * r) := by
              have habs : |z| = z := abs_of_nonneg (by linarith)
              rw [habs, if_neg (not_le.mpr hz3), if_pos hz4]
            rw [hval]
            refine (hd3 z).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hR3 z hz3.le hz4)
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz3), self_mem_nhdsWithin] with u hu1 hu2
            exact hR3 u hu1.le (hu2.trans hz4)
          · push Not at hz4
            have hval : (if |z| ≤ M - r then (2 * M)⁻¹ else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r) else 0) = 0 := by
              have habs : |z| = z := abs_of_nonneg (by linarith)
              rw [habs, if_neg (by linarith), if_neg (by linarith)]
            rw [hval]
            refine (hd4 z).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hR4 z hz4.le)
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz4)] with u hu1
            exact hR4 u hu1.le
  · -- Right derivative (`Ici z`):
    by_cases hz1 : z < -(M + r)
    · have hval : (if |z| ≤ M - r then (2 * M)⁻¹ else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r) else 0) = 0 := by
        have habs : |z| = -z := abs_of_nonpos (by linarith)
        rw [habs, if_neg (by linarith), if_neg (by linarith)]
      rw [hval]
      refine (hd0 z).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hL z hz1.le)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hz1)] with u hu1
      exact hL u hu1.le
    · push Not at hz1
      by_cases hz2 : z < -(M - r)
      · have hval : (if |z| ≤ M - r then (2 * M)⁻¹ else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r) else 0) =
            (M + r + z) / (4 * M * r) := by
          have habs : |z| = -z := abs_of_nonpos (by linarith)
          rw [habs, if_neg (by linarith), if_pos (by linarith)]; ring
        rw [hval]
        refine (hd1 z).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hR1 z hz1 hz2.le)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hz2), self_mem_nhdsWithin] with u hu1 hu2
        exact hR1 u (hz1.trans hu2) hu1.le
      · push Not at hz2
        by_cases hz3 : z < M - r
        · have hval : (if |z| ≤ M - r then (2 * M)⁻¹ else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r) else 0) =
              (2 * M)⁻¹ := by
            rw [if_pos (abs_le.mpr ⟨hz2, hz3.le⟩)]
          rw [hval]
          refine (hd2 z).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hR2 z hz2 hz3.le)
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hz3), self_mem_nhdsWithin] with u hu1 hu2
          exact hR2 u (hz2.trans hu2) hu1.le
        · push Not at hz3
          by_cases hz4 : z < M + r
          · have hval : (if |z| ≤ M - r then (2 * M)⁻¹ else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r) else 0) =
                (M + r - z) / (4 * M * r) := by
              have habs : |z| = z := abs_of_nonneg (by linarith)
              rw [habs]
              by_cases ha1 : z ≤ M - r
              · have : z = M - r := le_antisymm ha1 hz3
                rw [if_pos ha1, this]; field_simp [hM.ne', hr.ne']; ring
              · rw [if_neg ha1, if_pos hz4.le]
            rw [hval]
            refine (hd3 z).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hR3 z hz3 hz4.le)
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hz4), self_mem_nhdsWithin] with u hu1 hu2
            exact hR3 u (hz3.trans hu2) hu1.le
          · push Not at hz4
            have hval : (if |z| ≤ M - r then (2 * M)⁻¹ else if |z| ≤ M + r then (M + r - |z|) / (4 * M * r) else 0) = 0 := by
              have habs : |z| = z := abs_of_nonneg (by linarith)
              rw [habs]
              by_cases ha1 : z ≤ M - r
              · exfalso; linarith
              · by_cases ha2 : z ≤ M + r
                · have : z = M + r := le_antisymm ha2 hz4
                  rw [if_neg ha1, if_pos ha2, this]; ring
                · rw [if_neg ha1, if_neg ha2]
            rw [hval]
            exact (hd4 z).hasDerivWithinAt.congr (fun u hu => hR4 u (hz4.trans hu)) (hR4 z hz4)

private theorem trapDens_support {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) {z : ℝ}
    (hz : max (ℓ / 2) a + min (ℓ / 2) a ≤ |z|) : trapDens ℓ a z = 0 := by
  rw [trapDens_eq_piecewise hℓ ha z]
  have hr : 0 < min (ℓ / 2) a := lt_min (half_pos hℓ) ha
  split_ifs with h1 h2
  · exfalso; linarith
  · have : |z| = max (ℓ / 2) a + min (ℓ / 2) a := le_antisymm h2 hz
    rw [this, sub_self, zero_div]
  · rfl

private theorem trapDens_integrable {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    Integrable (trapDens ℓ a) volume := by
  set R := max (ℓ / 2) a + min (ℓ / 2) a
  have heq : trapDens ℓ a = (Set.Icc (-R) R).indicator (trapDens ℓ a) := by
    funext z
    by_cases hz : z ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      apply trapDens_support hℓ ha
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with h | h
      · rw [abs_of_neg (by linarith [show 0 < R by positivity])]; linarith
      · rw [abs_of_pos (by linarith [show 0 < R by positivity])]; linarith
  rw [heq]
  exact (trapDens_continuous.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc

private theorem trapDens_setIntegral_Iic {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) (z : ℝ) :
    (∫ u in Set.Iic z, trapDens ℓ a u) = trapCDF ℓ a z := by
  set M := max (ℓ / 2) a
  set r := min (ℓ / 2) a
  set R := M + r
  have hR : 0 < R := by
    have : 0 < M := lt_of_lt_of_le ha (le_max_right _ _)
    have : 0 < r := lt_min (half_pos hℓ) ha
    linarith
  have hftc : ∀ x : ℝ, (∫ u in (-R)..x, trapDens ℓ a u) = trapCDF ℓ a x := fun x => by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => trapDens_hasDerivAt_trapCDF hℓ ha u)
      (trapDens_continuous.intervalIntegrable (-R) x)
    have h0 : trapCDF ℓ a (-R) = 0 := by simp [trapCDF, R, M, r]
    linarith
  by_cases hz : z ≤ -R
  · have hzero : (∫ u in Set.Iic z, trapDens ℓ a u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      apply trapDens_support hℓ ha
      have hu' : u ≤ -R := hu.trans hz
      rw [abs_of_nonpos (by linarith)]; linarith
    rw [hzero]
    unfold trapCDF; dsimp only
    rw [if_pos hz]
  · push Not at hz
    have hdisj : Disjoint (Set.Iic (-R)) (Set.Ioc (-R) z) := Set.Iic_disjoint_Ioc le_rfl
    have hunion : Set.Iic (-R) ∪ Set.Ioc (-R) z = Set.Iic z := Set.Iic_union_Ioc_eq_Iic hz.le
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
      (trapDens_integrable hℓ ha).integrableOn (trapDens_integrable hℓ ha).integrableOn]
    have hleft : (∫ u in Set.Iic (-R), trapDens ℓ a u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      apply trapDens_support hℓ ha
      rw [abs_of_nonpos (by linarith [Set.mem_Iic.mp hu])]; linarith [Set.mem_Iic.mp hu]
    rw [hleft, zero_add, ← intervalIntegral.integral_of_le hz.le, hftc z]

private theorem trapDens_integral_eq_one {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    (∫ u : ℝ, trapDens ℓ a u) = 1 := by
  set M := max (ℓ / 2) a
  set r := min (ℓ / 2) a
  set R := M + r
  have hR : 0 < R := by
    have : 0 < M := lt_of_lt_of_le ha (le_max_right _ _)
    have : 0 < r := lt_min (half_pos hℓ) ha
    linarith
  have hsplit : (∫ u : ℝ, trapDens ℓ a u) =
      (∫ u in Set.Iic R, trapDens ℓ a u) + ∫ u in Set.Ioi R, trapDens ℓ a u := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (trapDens_integrable hℓ ha).integrableOn (trapDens_integrable hℓ ha).integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  have hright : (∫ u in Set.Ioi R, trapDens ℓ a u) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    apply trapDens_support hℓ ha
    rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hu])]; linarith [Set.mem_Ioi.mp hu]
  rw [hsplit, hright, add_zero, trapDens_setIntegral_Iic hℓ ha R]
  have hr : 0 < r := lt_min (half_pos hℓ) ha
  have hM : 0 < M := lt_of_lt_of_le ha (le_max_right _ _)
  unfold trapCDF; dsimp only
  rw [if_neg (by linarith : ¬ R ≤ -(M + r)), if_neg (by linarith : ¬ R ≤ -(M - r)),
    if_neg (by linarith : ¬ R ≤ M - r), if_pos (le_refl R)]
  simp [R, M, r]

private theorem trapDens_law {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    LogConcaveEntropy278.Law volume (trapDens ℓ a) := by
  refine ⟨trapDens_nonneg hℓ ha, trapDens_integrable hℓ ha, trapDens_integral_eq_one hℓ ha, ?_⟩
  set R := max (ℓ / 2) a + min (ℓ / 2) a
  have hcont : Continuous (fun u => trapDens ℓ a u * Real.log (trapDens ℓ a u)) :=
    Real.continuous_mul_log.comp trapDens_continuous
  have heq : (fun u => trapDens ℓ a u * Real.log (trapDens ℓ a u)) =
      (Set.Icc (-R) R).indicator (fun u => trapDens ℓ a u * Real.log (trapDens ℓ a u)) := by
    funext z
    by_cases hz : z ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have h0 : trapDens ℓ a z = 0 := by
        apply trapDens_support hℓ ha
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
        rcases hz with h | h
        · rw [abs_of_neg (by linarith [show 0 < R by positivity])]; linarith
        · rw [abs_of_pos (by linarith [show 0 < R by positivity])]; linarith
      simp [h0]
  rw [heq]
  exact (hcont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc

/-- Exact differential entropy of `trapDens ℓ a`: `log ℓ + trapGain (2a / ℓ)`. -/
private theorem trapDens_entropy {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    LogConcaveEntropy278.entropy volume (trapDens ℓ a) =
      Real.log ℓ + trapGain (2 * a / ℓ) := by
  set M := max (ℓ / 2) a
  set r := min (ℓ / 2) a
  have hM : 0 < M := lt_of_lt_of_le ha (le_max_right _ _)
  have hr : 0 < r := lt_min (half_pos hℓ) ha
  have hrM : r ≤ M := (min_le_left _ _).trans (le_max_left _ _)
  have hR : 0 < M + r := by linarith
  -- Compute `∫_{- (M+r)}^{M+r} g(u) log g(u) du = 2 ∫_0^{M+r} g(u) log g(u) du`:
  have hint_full : (∫ u : ℝ, trapDens ℓ a u * Real.log (trapDens ℓ a u)) =
      2 * ∫ u in (0 : ℝ)..(M + r), trapDens ℓ a u * Real.log (trapDens ℓ a u) := by
    have heven : ∀ u, trapDens ℓ a (-u) * Real.log (trapDens ℓ a (-u)) =
        trapDens ℓ a u * Real.log (trapDens ℓ a u) := fun u => by rw [trapDens_even]
    have hcont : Continuous (fun u => trapDens ℓ a u * Real.log (trapDens ℓ a u)) :=
      Real.continuous_mul_log.comp trapDens_continuous
    have hsupp : (∫ u : ℝ, trapDens ℓ a u * Real.log (trapDens ℓ a u)) =
        ∫ u in (-(M + r))..(M + r), trapDens ℓ a u * Real.log (trapDens ℓ a u) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
      congr 1; funext z
      by_cases hz : z ∈ Set.Icc (-(M + r)) (M + r)
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        have h0 : trapDens ℓ a z = 0 := by
          apply trapDens_support hℓ ha
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
          rcases hz with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [h0]
    rw [hsupp, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-(M + r)) 0) (hcont.intervalIntegrable 0 (M + r))]
    have hneg : (∫ u in (-(M + r))..(0 : ℝ), trapDens ℓ a u * Real.log (trapDens ℓ a u)) =
        ∫ u in (0 : ℝ)..(M + r), trapDens ℓ a u * Real.log (trapDens ℓ a u) := by
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun u => trapDens ℓ a u * Real.log (trapDens ℓ a u)) (a := -(M + r)) (b := 0)
      simp only [neg_zero, neg_neg] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr fun u _ => (heven u).symm
    linarith
  -- Split `∫_0^{M+r} = ∫_0^{M-r} + ∫_{M-r}^{M+r}`:
  have hcont : Continuous (fun u => trapDens ℓ a u * Real.log (trapDens ℓ a u)) :=
    Real.continuous_mul_log.comp trapDens_continuous
  have hsplit : (∫ u in (0 : ℝ)..(M + r), trapDens ℓ a u * Real.log (trapDens ℓ a u)) =
      (∫ u in (0 : ℝ)..(M - r), trapDens ℓ a u * Real.log (trapDens ℓ a u)) +
      (∫ u in (M - r)..(M + r), trapDens ℓ a u * Real.log (trapDens ℓ a u)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (M - r)) (hcont.intervalIntegrable (M - r) (M + r))).symm
  -- Piece 1: plateau `[0, M - r]` where `trapDens = (2 M)⁻¹`:
  have hp1 : (∫ u in (0 : ℝ)..(M - r), trapDens ℓ a u * Real.log (trapDens ℓ a u)) =
      -(M - r) / (2 * M) * Real.log (2 * M) := by
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) (M - r),
        trapDens ℓ a u * Real.log (trapDens ℓ a u) = -(2 * M)⁻¹ * Real.log (2 * M) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hd : trapDens ℓ a u = (2 * M)⁻¹ := by
        rw [trapDens_eq_piecewise hℓ ha u, if_pos (by rw [abs_of_nonneg hu.1]; exact hu.2)]
      rw [hd, Real.log_inv]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    field_simp [hM.ne']
  -- Piece 2: ramp `[M - r, M + r]` where `trapDens u = (M + r - u) / (4 M r)`:
  have hp2 : (∫ u in (M - r)..(M + r), trapDens ℓ a u * Real.log (trapDens ℓ a u)) =
      -(r / (4 * M)) - (r / (2 * M)) * Real.log (2 * M) := by
    -- Substitute `t = M + r - u ∈ [0, 2 r]` and use antiderivative of `t * log(t / (4 M r))`:
    have hcongr : ∀ u ∈ Set.uIcc (M - r) (M + r),
        trapDens ℓ a u * Real.log (trapDens ℓ a u) =
        ((M + r - u) / (4 * M * r)) * Real.log ((M + r - u) / (4 * M * r)) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hd : trapDens ℓ a u = (M + r - u) / (4 * M * r) := by
        rw [trapDens_eq_piecewise hℓ ha u, abs_of_nonneg (by linarith [hu.1])]
        split_ifs with h1 h2
        · have : u = M - r := le_antisymm h1 hu.1
          rw [this]; field_simp [hM.ne', hr.ne']; ring
        · rfl
        · exfalso; exact h2 hu.2
      rw [hd]
    rw [intervalIntegral.integral_congr hcongr]
    -- Substitute `u = (M + r) - t`, i.e., `u ↦ (M + r) - u`:
    have hsub : (∫ u in (M - r)..(M + r),
          ((M + r - u) / (4 * M * r)) * Real.log ((M + r - u) / (4 * M * r))) =
        ∫ t in (0 : ℝ)..(2 * r), (t / (4 * M * r)) * Real.log (t / (4 * M * r)) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (f := fun t : ℝ => (t / (4 * M * r)) * Real.log (t / (4 * M * r)))
        (a := M - r) (b := M + r) (d := M + r)
      simpa [show M + r - (M + r) = 0 by ring, show M + r - (M - r) = 2 * r by ring] using h1
    rw [hsub]
    -- Use explicit continuous antiderivative `F(t) = t^2 / (8 M r) * (log(t / (4 M r)) - 1/2)`:
    let F : ℝ → ℝ := fun t => (t ^ 2 / (8 * M * r)) * Real.log (t / (4 * M * r)) - t ^ 2 / (16 * M * r)
    have hF_cont : ContinuousOn F (Set.Icc 0 (2 * r)) := by
      refine ContinuousOn.sub ?_ (by fun_prop)
      -- `t ↦ (t^2 / (8 M r)) * log (t / (4 M r))` is continuous everywhere since `t * log t` is continuous:
      have heq : (fun t : ℝ => (t ^ 2 / (8 * M * r)) * Real.log (t / (4 * M * r))) =
          fun t => (t / 2) * ((t / (4 * M * r)) * Real.log (t / (4 * M * r))) := by
        funext t; field_simp [hM.ne', hr.ne']; ring
      rw [heq]
      exact ((continuous_id.div_const 2).mul
        (Real.continuous_mul_log.comp (continuous_id.div_const (4 * M * r)))).continuousOn
    have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * r),
        HasDerivAt F ((t / (4 * M * r)) * Real.log (t / (4 * M * r))) t := by
      intro t ht
      have htpos : 0 < t := ht.1
      have hdiv_pos : 0 < t / (4 * M * r) := by positivity
      have hd_a : HasDerivAt (fun x : ℝ => x ^ 2 / (8 * M * r)) (t / (4 * M * r)) t := by
        have := ((hasDerivAt_pow 2 t).div_const (8 * M * r))
        refine this.congr_deriv ?_; field_simp [hM.ne', hr.ne']; ring
      have hd_b : HasDerivAt (fun x : ℝ => Real.log (x / (4 * M * r))) t⁻¹ t := by
        have := ((hasDerivAt_id t).div_const (4 * M * r)).log hdiv_pos.ne'
        refine this.congr_deriv ?_; simp only [id_eq]; field_simp [hM.ne', hr.ne', htpos.ne']
      have hd_c : HasDerivAt (fun x : ℝ => x ^ 2 / (16 * M * r)) (t / (8 * M * r)) t := by
        have := (hasDerivAt_pow 2 t).div_const (16 * M * r)
        refine this.congr_deriv ?_; field_simp [hM.ne', hr.ne']; ring
      have hprod := (hd_a.mul hd_b).sub hd_c
      refine hprod.congr_deriv ?_
      field_simp [hM.ne', hr.ne', htpos.ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hF_cont hF_deriv
      ((Real.continuous_mul_log.comp (continuous_id.div_const (4 * M * r))).intervalIntegrable 0 (2 * r))
    rw [hftc]
    have hF0 : F 0 = 0 := by simp [F]
    have hF2r : F (2 * r) = -(r / (4 * M)) - (r / (2 * M)) * Real.log (2 * M) := by
      simp only [F]
      have hratio : 2 * r / (4 * M * r) = (2 * M)⁻¹ := by field_simp [hM.ne', hr.ne']; ring
      rw [hratio, Real.log_inv]
      field_simp [hM.ne', hr.ne']; ring
    rw [hF0, hF2r, sub_zero]
  -- Combine everything:
  rw [LogConcaveEntropy278.entropy, hint_full, hsplit, hp1, hp2]
  have h1 : -(2 * (-(M - r) / (2 * M) * Real.log (2 * M) +
      (-(r / (4 * M)) - r / (2 * M) * Real.log (2 * M)))) =
      Real.log (2 * M) + r / (2 * M) := by
    field_simp [hM.ne']; ring
  rw [h1]
  unfold trapGain
  have h2M : 2 * M / ℓ = max 1 (2 * a / ℓ) := by
    dsimp only [M]
    rcases le_total (ℓ / 2) a with h | h
    · rw [max_eq_right h, max_eq_right (by rw [le_div_iff₀ hℓ]; linarith)]
    · rw [max_eq_left h, max_eq_left (by rw [div_le_iff₀ hℓ]; linarith)]
      field_simp [hℓ.ne']
  have hrM_eq : r / M = min (2 * a / ℓ) (2 * a / ℓ)⁻¹ := by
    dsimp only [M, r]
    rcases le_total (ℓ / 2) a with h | h
    · rw [max_eq_right h, min_eq_left h, min_eq_right]
      · field_simp [hℓ.ne', ha.ne']
      · have h1 : 1 ≤ 2 * a / ℓ := by rw [le_div_iff₀ hℓ]; linarith
        exact (inv_le_one_of_one_le₀ h1).trans h1
    · rw [max_eq_left h, min_eq_right h, min_eq_left]
      · field_simp [hℓ.ne', ha.ne']
      · have h1 : 2 * a / ℓ ≤ 1 := by rw [div_le_iff₀ hℓ]; linarith
        exact h1.trans (one_le_inv₀ (by positivity) |>.mpr h1)
  have hlog : Real.log (2 * M) = Real.log ℓ + Real.log (2 * M / ℓ) := by
    rw [Real.log_div (by positivity) hℓ.ne']; ring
  rw [hlog, h2M, ← hrM_eq]
  ring

private theorem trapGain_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ trapGain v := by
  unfold trapGain
  have h1 : 0 ≤ Real.log (max 1 v) := Real.log_nonneg (le_max_left _ _)
  have h2 : 0 ≤ min v v⁻¹ := le_min hv.le (inv_pos.mpr hv).le
  linarith

private theorem trapGain_mono : MonotoneOn trapGain (Set.Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ h12
  have hv₁' : 0 < v₁ := hv₁
  have hv₂' : 0 < v₂ := hv₂
  unfold trapGain
  have h_ge1 : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      Real.log x + (1 / 2 : ℝ) * x⁻¹ ≤ Real.log y + (1 / 2 : ℝ) * y⁻¹ := by
    intro x y hx hxy
    have hxpos : 0 < x := by linarith
    have hypos : 0 < y := by linarith
    -- `log(y/x) ≥ 1 - x/y = (y - x)/y ≥ (y - x)/(2 x y) = (1/2)(1/x - 1/y)` since `2 x ≥ 2 ≥ 1`!
    have hlog : 1 - x / y ≤ Real.log (y / x) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hxpos hypos)
      rw [Real.log_div hxpos.ne' hypos.ne'] at h
      rw [Real.log_div hypos.ne' hxpos.ne']
      linarith
    have halg : (1 / 2 : ℝ) * (x⁻¹ - y⁻¹) ≤ 1 - x / y := by
      have h1 : 1 - x / y = (y - x) / y := by field_simp [hypos.ne']
      have h2 : (1 / 2 : ℝ) * (x⁻¹ - y⁻¹) = (y - x) / (2 * x * y) := by
        field_simp [hxpos.ne', hypos.ne']
      rw [h1, h2]
      have hnum : 0 ≤ y - x := sub_nonneg.mpr hxy
      have hden : y ≤ 2 * x * y := by nlinarith
      exact div_le_div_of_nonneg_left hnum hypos hden
    rw [Real.log_div hypos.ne' hxpos.ne'] at hlog
    linarith
  rcases le_total v₁ 1 with h1 | h1 <;> rcases le_total v₂ 1 with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2,
      min_eq_left (h1.trans (one_le_inv₀ hv₁' |>.mpr h1)),
      min_eq_left (h2.trans (one_le_inv₀ hv₂' |>.mpr h2))]
    linarith
  · rw [max_eq_left h1, max_eq_right h2,
      min_eq_left (h1.trans (one_le_inv₀ hv₁' |>.mpr h1)),
      min_eq_right ((inv_le_one_of_one_le₀ h2).trans h2), Real.log_one, zero_add]
    have hmid : (1 / 2 : ℝ) * v₁ ≤ Real.log 1 + (1 / 2 : ℝ) * (1 : ℝ)⁻¹ := by
      rw [Real.log_one]; linarith
    exact hmid.trans (h_ge1 1 v₂ le_rfl h2)
  · have hv1 : v₁ = 1 := by linarith
    have hv2 : v₂ = 1 := by linarith
    subst hv1; subst hv2; exact le_rfl
  · rw [max_eq_right h1, max_eq_right h2,
      min_eq_right ((inv_le_one_of_one_le₀ h1).trans h1),
      min_eq_right ((inv_le_one_of_one_le₀ h2).trans h2)]
    exact h_ge1 v₁ v₂ h1 h12

private theorem trapGain_ge_log {v : ℝ} (hv : 0 < v) : Real.log v ≤ trapGain v := by
  unfold trapGain
  have h1 : Real.log v ≤ Real.log (max 1 v) := Real.log_le_log hv (le_max_right _ _)
  have h2 : 0 ≤ min v v⁻¹ := le_min hv.le (inv_pos.mpr hv).le
  linarith

private theorem trapGain_ge_quarter_log_one_add {v : ℝ} (hv : 0 < v) :
    (1 / 4 : ℝ) * Real.log (1 + v) ≤ trapGain v := by
  unfold trapGain
  by_cases hv1 : v ≤ 1
  · rw [max_eq_left hv1, Real.log_one, zero_add,
      min_eq_left (hv1.trans (one_le_inv₀ hv |>.mpr hv1))]
    have hlog : Real.log (1 + v) ≤ v := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + v by linarith)]
    linarith
  · push Not at hv1
    rw [max_eq_right hv1.le, min_eq_right ((inv_le_one_of_one_le₀ hv1.le).trans hv1.le)]
    have hlog2 : Real.log (1 + v) ≤ Real.log 2 + Real.log v := by
      rw [← Real.log_mul (by norm_num) hv.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    by_cases hv2 : v ≤ 2
    · have hinv : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * v⁻¹ := by
        have h1 : (2 : ℝ)⁻¹ ≤ v⁻¹ := inv_anti₀ hv hv2
        linarith
      have hlogv_nn : 0 ≤ Real.log v := Real.log_nonneg hv1.le
      linarith
    · push Not at hv2
      have hlogv_ge : Real.log 2 ≤ Real.log v := Real.log_le_log (by norm_num) hv2.le
      have hinv_nn : 0 ≤ (1 / 2 : ℝ) * v⁻¹ := by positivity
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith

/-! ### Properties of `trapMap` (measurability, oddness, displacement cost, pushforward) -/

private theorem trapMap_measurable {ℓ a : ℝ} : Measurable (trapMap ℓ a) := by
  unfold trapMap
  refine Measurable.ite measurableSet_Ici ?_ (Measurable.neg ?_) <;>
    refine Measurable.ite ?_ (by fun_prop) (by fun_prop) <;>
    exact measurableSet_le (measurable_abs.div_const ℓ) measurable_const

private theorem trapMap_neg {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) (u : ℝ) :
    trapMap ℓ a (-u) = -trapMap ℓ a u := by
  unfold trapMap
  have hM : 0 < max (ℓ / 2) a := lt_of_lt_of_le ha (le_max_right _ _)
  have hr : 0 < min (ℓ / 2) a := lt_min (half_pos hℓ) ha
  have hrM : min (ℓ / 2) a ≤ max (ℓ / 2) a := (min_le_left _ _).trans (le_max_left _ _)
  by_cases hu : u = 0
  · subst hu
    have h0 : (0 : ℝ) ≤ (max (ℓ / 2) a - min (ℓ / 2) a) / (2 * max (ℓ / 2) a) :=
      div_nonneg (by linarith) (by positivity)
    simp [h0]
  · rcases lt_or_gt_of_ne hu with hlt | hgt
    · have h1 : ¬ 0 ≤ u := not_le.mpr hlt
      have h2 : 0 ≤ -u := by linarith
      simp [h1, h2, abs_neg]
    · have h1 : 0 ≤ u := hgt.le
      have h2 : ¬ 0 ≤ -u := by linarith
      simp [h1, h2, abs_neg]

private theorem trapMap_disp_bound {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a)
    {u : ℝ} (hu : u ∈ Set.Icc (-(ℓ / 2)) (ℓ / 2)) :
    |trapMap ℓ a u - u| ≤ a := by
  -- By oddness, reduce to `0 ≤ u ≤ ℓ / 2`:
  suffices hpos : ∀ t : ℝ, 0 ≤ t → t ≤ ℓ / 2 → 0 ≤ trapMap ℓ a t - t ∧ trapMap ℓ a t - t ≤ a by
    rcases le_total 0 u with hu0 | hu0
    · obtain ⟨h1, h2⟩ := hpos u hu0 hu.2
      rw [abs_of_nonneg h1]; exact h2
    · obtain ⟨h1, h2⟩ := hpos (-u) (by linarith) (by linarith [hu.1])
      rw [trapMap_neg hℓ ha u] at h1 h2
      rw [abs_le]; constructor <;> linarith
  intro t ht0 ht1
  set M := max (ℓ / 2) a
  set r := min (ℓ / 2) a
  have hM : 0 < M := lt_of_lt_of_le ha (le_max_right _ _)
  have hr : 0 < r := lt_min (half_pos hℓ) ha
  have hsum : M + r = ℓ / 2 + a := by
    dsimp only [M, r]
    rcases le_total (ℓ / 2) a with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  have hMr : M * r = (ℓ / 2) * a := by
    dsimp only [M, r]
    rcases le_total (ℓ / 2) a with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  unfold trapMap
  simp only [ht0, ↓reduceIte, abs_of_nonneg ht0]
  have hp_le : t / ℓ ≤ 1 / 2 := by rw [div_le_div_iff₀ hℓ (by norm_num)]; linarith
  have h12p : 0 ≤ 1 - 2 * (t / ℓ) := by linarith
  split_ifs with hp
  · -- Plateau branch `2 M (t / ℓ)`:
    have h2M_ge : ℓ ≤ 2 * M := by
      have : ℓ / 2 ≤ M := le_max_left _ _; linarith
    have h0 : 0 ≤ 2 * M * (t / ℓ) - t := by
      have : t = ℓ * (t / ℓ) := by field_simp [hℓ.ne']
      nlinarith [div_nonneg ht0 hℓ.le]
    have ha_le : 2 * M * (t / ℓ) - t ≤ a := by
      have : 2 * M * (t / ℓ) - t = (2 * M - ℓ) * (t / ℓ) := by field_simp [hℓ.ne']
      rw [this]
      rcases le_total (ℓ / 2) a with h | h
      · have hM' : M = a := max_eq_right h
        rw [hM']
        nlinarith [hp_le]
      · have hM' : M = ℓ / 2 := max_eq_left h
        rw [hM']; linarith
    exact ⟨h0, ha_le⟩
  · -- Ramp branch `M + r - 2 √(M r (1 - 2 t / ℓ))`:
    rw [max_eq_right h12p, hsum, hMr]
    have hrad : (ℓ / 2) * a * (1 - 2 * (t / ℓ)) = a * (ℓ / 2 - t) := by
      field_simp [hℓ.ne']
    rw [hrad]
    have hsq_eq : ℓ / 2 + a - 2 * Real.sqrt (a * (ℓ / 2 - t)) - t =
        (Real.sqrt a - Real.sqrt (ℓ / 2 - t)) ^ 2 := by
      rw [sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt (by linarith : 0 ≤ ℓ / 2 - t),
        Real.sqrt_mul ha.le]
      ring
    rw [hsq_eq]
    refine ⟨sq_nonneg _, ?_⟩
    push Not at hp
    have hlt : ℓ / 2 - t ≤ a := by
      rcases le_total (ℓ / 2) a with h | h
      · linarith
      · have hM' : max (ℓ / 2) a = ℓ / 2 := max_eq_left h
        have hr' : min (ℓ / 2) a = a := min_eq_right h
        rw [hM', hr'] at hp
        have : (ℓ / 2 - a) / (2 * (ℓ / 2)) = (ℓ / 2 - a) / ℓ := by ring
        rw [this, div_lt_div_iff_of_pos_right hℓ] at hp
        linarith
    have hsqrt_le : Real.sqrt (ℓ / 2 - t) ≤ Real.sqrt a := Real.sqrt_le_sqrt hlt
    have habs : |Real.sqrt a - Real.sqrt (ℓ / 2 - t)| ≤ Real.sqrt a := by
      rw [abs_of_nonneg (sub_nonneg.mpr hsqrt_le)]
      linarith [Real.sqrt_nonneg (ℓ / 2 - t)]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs, Real.sq_sqrt ha.le] at hpow

private theorem trapMap_eq_id_middle {ℓ a : ℝ} (hℓ : 0 < ℓ) (_ha : 0 < a) (hle : 2 * a ≤ ℓ)
    {u : ℝ} (hu : |u| ≤ ℓ / 2 - a) : trapMap ℓ a u = u := by
  have hM : max (ℓ / 2) a = ℓ / 2 := max_eq_left (by linarith)
  have hr : min (ℓ / 2) a = a := min_eq_right (by linarith)
  unfold trapMap
  rw [hM, hr]
  have hp : |u| / ℓ ≤ (ℓ / 2 - a) / (2 * (ℓ / 2)) := by
    rw [show 2 * (ℓ / 2) = ℓ by ring]
    exact div_le_div_of_nonneg_right hu hℓ.le
  simp only [hp, ↓reduceIte]
  have hval : 2 * (ℓ / 2) * (|u| / ℓ) = |u| := by field_simp [hℓ.ne']
  rw [hval]
  split_ifs with h0
  · exact abs_of_nonneg h0
  · rw [abs_of_neg (not_le.mp h0), neg_neg]

private theorem trapMap_mean_disp_zero {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    (∫ u in Set.Icc (-(ℓ / 2)) (ℓ / 2), (trapMap ℓ a u - u)) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have h1 := intervalIntegral.integral_comp_neg
    (f := fun u : ℝ => trapMap ℓ a u - u) (a := -(ℓ / 2)) (b := ℓ / 2)
  simp only [neg_neg] at h1
  have hodd : ∀ u : ℝ, trapMap ℓ a (-u) - -u = -(trapMap ℓ a u - u) := fun u => by
    rw [trapMap_neg hℓ ha u]; ring
  simp_rw [hodd, intervalIntegral.integral_neg] at h1
  linarith

private theorem trapMap_sq_disp_le {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    ℓ⁻¹ * (∫ u in Set.Icc (-(ℓ / 2)) (ℓ / 2), (trapMap ℓ a u - u) ^ 2) ≤
      min (a ^ 2) (2 * a ^ 3 / ℓ) := by
  have hint_sq : IntegrableOn (fun u : ℝ => (trapMap ℓ a u - u) ^ 2) (Set.Icc (-(ℓ / 2)) (ℓ / 2)) volume := by
    refine (integrableOn_const (C := a ^ 2)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).mono'
      (((trapMap_measurable.sub measurable_id).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (trapMap_disp_bound hℓ ha hu) 2
  -- First bound `≤ a^2`:
  have hb1 : ℓ⁻¹ * (∫ u in Set.Icc (-(ℓ / 2)) (ℓ / 2), (trapMap ℓ a u - u) ^ 2) ≤ a ^ 2 := by
    have hle : (∫ u in Set.Icc (-(ℓ / 2)) (ℓ / 2), (trapMap ℓ a u - u) ^ 2) ≤
        ∫ _u in Set.Icc (-(ℓ / 2)) (ℓ / 2), a ^ 2 := by
      refine setIntegral_mono_on hint_sq
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
        measurableSet_Icc fun u hu => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (trapMap_disp_bound hℓ ha hu) 2
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      show ℓ / 2 - -(ℓ / 2) = ℓ by ring, ENNReal.toReal_ofReal hℓ.le] at hle
    calc ℓ⁻¹ * (∫ u in Set.Icc (-(ℓ / 2)) (ℓ / 2), (trapMap ℓ a u - u) ^ 2)
        ≤ ℓ⁻¹ * (ℓ * a ^ 2) := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hℓ).le
      _ = a ^ 2 := by field_simp [hℓ.ne']
  -- Second bound `≤ 2 a^3 / ℓ`:
  have hb2 : ℓ⁻¹ * (∫ u in Set.Icc (-(ℓ / 2)) (ℓ / 2), (trapMap ℓ a u - u) ^ 2) ≤ 2 * a ^ 3 / ℓ := by
    by_cases h2a : ℓ ≤ 2 * a
    · calc ℓ⁻¹ * (∫ u in Set.Icc (-(ℓ / 2)) (ℓ / 2), (trapMap ℓ a u - u) ^ 2)
          ≤ a ^ 2 := hb1
        _ ≤ 2 * a ^ 3 / ℓ := by
            rw [le_div_iff₀ hℓ]; nlinarith [sq_nonneg a]
    · push Not at h2a
      -- Split `Icc (-ℓ/2) (ℓ/2)` into outer intervals of total length `2a` and middle where disp = 0:
      let S_out : Set ℝ := Set.Icc (-(ℓ / 2)) (-(ℓ / 2 - a)) ∪ Set.Icc (ℓ / 2 - a) (ℓ / 2)
      have hS_sub : S_out ⊆ Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
        intro u hu; rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have hS_meas : MeasurableSet S_out := measurableSet_Icc.union measurableSet_Icc
      have heq : (∫ u in Set.Icc (-(ℓ / 2)) (ℓ / 2), (trapMap ℓ a u - u) ^ 2) =
          ∫ u in S_out, (trapMap ℓ a u - u) ^ 2 := by
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator hS_meas]
        congr 1; funext u
        by_cases hu : u ∈ S_out
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hS_sub hu)]
        · rw [Set.indicator_of_notMem hu]
          by_cases hu' : u ∈ Set.Icc (-(ℓ / 2)) (ℓ / 2)
          · rw [Set.indicator_of_mem hu']
            have hmid : |u| ≤ ℓ / 2 - a := by
              rw [abs_le]
              simp only [S_out, Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hu
              constructor
              · rcases hu.1 with h | h
                · exfalso; linarith [hu'.1]
                · linarith
              · rcases hu.2 with h | h
                · linarith
                · exfalso; linarith [hu'.2]
            rw [trapMap_eq_id_middle hℓ ha h2a.le hmid, sub_self, zero_pow (by norm_num)]
          · rw [Set.indicator_of_notMem hu']
      rw [heq]
      have hdisj : Disjoint (Set.Icc (-(ℓ / 2)) (-(ℓ / 2 - a))) (Set.Icc (ℓ / 2 - a) (ℓ / 2)) := by
        rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, h2.1]
      rw [setIntegral_union hdisj measurableSet_Icc
        (hint_sq.mono_set (Set.subset_union_left.trans hS_sub))
        (hint_sq.mono_set (Set.subset_union_right.trans hS_sub))]
      have hleft : (∫ u in Set.Icc (-(ℓ / 2)) (-(ℓ / 2 - a)), (trapMap ℓ a u - u) ^ 2) ≤ a * a ^ 2 := by
        calc (∫ u in Set.Icc (-(ℓ / 2)) (-(ℓ / 2 - a)), (trapMap ℓ a u - u) ^ 2)
            ≤ ∫ _u in Set.Icc (-(ℓ / 2)) (-(ℓ / 2 - a)), a ^ 2 := by
              refine setIntegral_mono_on (hint_sq.mono_set (Set.subset_union_left.trans hS_sub))
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
                measurableSet_Icc fun u hu => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (trapMap_disp_bound hℓ ha (hS_sub (Or.inl hu))) 2
          _ = a * a ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                show -(ℓ / 2 - a) - -(ℓ / 2) = a by ring, ENNReal.toReal_ofReal ha.le]
      have hright : (∫ u in Set.Icc (ℓ / 2 - a) (ℓ / 2), (trapMap ℓ a u - u) ^ 2) ≤ a * a ^ 2 := by
        calc (∫ u in Set.Icc (ℓ / 2 - a) (ℓ / 2), (trapMap ℓ a u - u) ^ 2)
            ≤ ∫ _u in Set.Icc (ℓ / 2 - a) (ℓ / 2), a ^ 2 := by
              refine setIntegral_mono_on (hint_sq.mono_set (Set.subset_union_right.trans hS_sub))
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
                measurableSet_Icc fun u hu => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (trapMap_disp_bound hℓ ha (hS_sub (Or.inr hu))) 2
          _ = a * a ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                show ℓ / 2 - (ℓ / 2 - a) = a by ring, ENNReal.toReal_ofReal ha.le]
      calc ℓ⁻¹ * ((∫ u in Set.Icc (-(ℓ / 2)) (-(ℓ / 2 - a)), (trapMap ℓ a u - u) ^ 2) +
            ∫ u in Set.Icc (ℓ / 2 - a) (ℓ / 2), (trapMap ℓ a u - u) ^ 2)
          ≤ ℓ⁻¹ * (a * a ^ 2 + a * a ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hleft hright) (inv_pos.mpr hℓ).le
        _ = 2 * a ^ 3 / ℓ := by ring
  exact le_min hb1 hb2

/-- Quantile-CDF Galois connection on `(-ℓ/2, ℓ/2)`:
`trapMap ℓ a u ≤ z ↔ u ≤ ℓ * (trapCDF ℓ a z - 1 / 2)`. -/
private theorem trapMap_le_iff {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a)
    {u z : ℝ} (hu : u ∈ Set.Ioo (-(ℓ / 2)) (ℓ / 2)) :
    trapMap ℓ a u ≤ z ↔ u ≤ ℓ * (trapCDF ℓ a z - 1 / 2) := by
  set M := max (ℓ / 2) a
  set r := min (ℓ / 2) a
  have hM : 0 < M := lt_of_lt_of_le ha (le_max_right _ _)
  have hr : 0 < r := lt_min (half_pos hℓ) ha
  have hrM : r ≤ M := (min_le_left _ _).trans (le_max_left _ _)
  -- First prove the positive-half formula: for `p ∈ [0, 1/2)` and `w ∈ [0, M+r]`,
  -- `q(p) ≤ w ↔ p ≤ trapCDF ℓ a w - 1/2`!
  let q : ℝ → ℝ := fun p =>
    if p ≤ (M - r) / (2 * M) then 2 * M * p
    else M + r - 2 * Real.sqrt (M * r * max 0 (1 - 2 * p))
  have hq_nonneg : ∀ p, 0 ≤ p → p < 1 / 2 → 0 ≤ q p ∧ q p < M + r := by
    intro p hp0 hp1
    dsimp only [q]
    split_ifs with h
    · constructor
      · positivity
      · have : 2 * M * p ≤ M - r := (le_div_iff₀ (by positivity)).mp h |> fun h' => by linarith
        linarith
    · rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * p)]
      have h12p_pos : 0 < 1 - 2 * p := by linarith
      have hrad_pos : 0 < M * r * (1 - 2 * p) := by positivity
      constructor
      · push Not at h
        have h12 : 1 - 2 * p < r / M := by
          have : (M - r) / (2 * M) * (2 * M) < p * (2 * M) :=
            mul_lt_mul_of_pos_right h (by positivity)
          rw [div_mul_cancel₀ _ (by positivity)] at this
          rw [lt_div_iff₀ hM]; linarith
        have hsq : 4 * (M * r * (1 - 2 * p)) ≤ (M + r) ^ 2 := by
          have hle_r2 : M * r * (1 - 2 * p) ≤ r ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left h12.le (mul_nonneg hM.le hr.le)
            have h2 : M * r * (r / M) = r ^ 2 := by field_simp [hM.ne']
            linarith
          nlinarith [sq_nonneg (M - r)]
        have hroot := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num,
          Real.sqrt_sq (by linarith)] at hroot
        linarith
      · linarith [Real.sqrt_pos.mpr hrad_pos]
  have hq_iff : ∀ p w : ℝ, 0 ≤ p → p < 1 / 2 → 0 ≤ w →
      (q p ≤ w ↔ p ≤ trapCDF ℓ a w - 1 / 2) := by
    intro p w hp0 hp1 hw0
    have hnot1 : ¬ w ≤ -(M + r) := by linarith
    have hcdf_eq2 : ∀ w, 0 ≤ w → w ≤ M - r → trapCDF ℓ a w - 1 / 2 = w / (2 * M) := fun w hw0 hw3 => by
      unfold trapCDF; dsimp only
      rw [if_neg (by linarith : ¬ w ≤ -(M + r))]
      by_cases h2 : w ≤ -(M - r)
      · have hMr0 : M = r := by linarith
        have hwz : w = 0 := by linarith
        rw [if_pos h2, hwz]
        simp only [add_zero, zero_div]
        have h1 : (M + r) ^ 2 / (8 * M * r) - 1 / 2 = 0 := by
          rw [hMr0]; field_simp [hr.ne']; ring
        simpa [M, r] using h1
      · rw [if_neg h2, if_pos hw3]; ring
    have hcdf_eq3 : ∀ w, 0 ≤ w → M - r < w → w ≤ M + r →
        trapCDF ℓ a w - 1 / 2 = 1 / 2 - (M + r - w) ^ 2 / (8 * M * r) := fun w hw0 hw3 hw4 => by
      unfold trapCDF; dsimp only
      rw [if_neg (by linarith : ¬ w ≤ -(M + r)), if_neg (by linarith : ¬ w ≤ -(M - r)),
        if_neg (not_le.mpr hw3), if_pos hw4]
      ring
    have hcdf_eq4 : ∀ w, M + r < w → trapCDF ℓ a w - 1 / 2 = 1 / 2 := fun w hw4 => by
      unfold trapCDF; dsimp only
      rw [if_neg (by linarith : ¬ w ≤ -(M + r)), if_neg (by linarith : ¬ w ≤ -(M - r)),
        if_neg (by linarith : ¬ w ≤ M - r), if_neg (not_le.mpr hw4)]
      ring
    by_cases hw3 : w ≤ M - r
    · rw [hcdf_eq2 w hw0 hw3]
      dsimp only [q]
      split_ifs with hp
      · rw [le_div_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
      · push Not at hp
        have hgt1 : M - r < M + r - 2 * Real.sqrt (M * r * max 0 (1 - 2 * p)) := by
          rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * p)]
          have h12p_pos : 0 < 1 - 2 * p := by linarith
          have h12 : 1 - 2 * p < r / M := by
            have : (M - r) / (2 * M) * (2 * M) < p * (2 * M) :=
              mul_lt_mul_of_pos_right hp (by positivity)
            rw [div_mul_cancel₀ _ (by positivity)] at this
            rw [lt_div_iff₀ hM]; linarith
          have hsq : M * r * (1 - 2 * p) < r ^ 2 := by
            have h1 := mul_lt_mul_of_pos_left h12 (mul_pos hM hr)
            have h2 : M * r * (r / M) = r ^ 2 := by field_simp [hM.ne']
            linarith
          have hroot : Real.sqrt (M * r * (1 - 2 * p)) < r := by
            calc Real.sqrt (M * r * (1 - 2 * p)) < Real.sqrt (r ^ 2) :=
                  Real.sqrt_lt_sqrt (by positivity) hsq
              _ = r := Real.sqrt_sq hr.le
          linarith
        have hgt2 : w / (2 * M) < p :=
          lt_of_le_of_lt (div_le_div_of_nonneg_right hw3 (by positivity)) hp
        constructor <;> intro h <;> linarith
    · push Not at hw3
      by_cases hw4 : w ≤ M + r
      · rw [hcdf_eq3 w hw0 hw3 hw4]
        dsimp only [q]
        split_ifs with hp
        · have hle1 : 2 * M * p ≤ w := by
            have : 2 * M * p ≤ M - r := by
              have := (le_div_iff₀ (by positivity)).mp hp; linarith
            linarith
          have hle2 : p ≤ 1 / 2 - (M + r - w) ^ 2 / (8 * M * r) := by
            have h1 : (M + r - w) ^ 2 ≤ (2 * r) ^ 2 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 2
            have h2 : (M + r - w) ^ 2 / (8 * M * r) ≤ r / (2 * M) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
            have h3 : (M - r) / (2 * M) = 1 / 2 - r / (2 * M) := by field_simp [hM.ne']
            linarith
          exact ⟨fun _ => hle2, fun _ => hle1⟩
        · rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * p)]
          have h12p_nn : 0 ≤ 1 - 2 * p := by linarith
          constructor
          · intro h
            have h1 : M + r - w ≤ 2 * Real.sqrt (M * r * (1 - 2 * p)) := by linarith
            have hsq := pow_le_pow_left₀ (by linarith) h1 2
            rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
            have hdiv : (M + r - w) ^ 2 / (8 * M * r) ≤ (1 - 2 * p) / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          · intro h
            have hsq : (M + r - w) ^ 2 ≤ 4 * (M * r * (1 - 2 * p)) := by
              have h1 : (M + r - w) ^ 2 / (8 * M * r) ≤ (1 - 2 * p) / 2 := by linarith
              rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h1; linarith
            have hroot := Real.sqrt_le_sqrt hsq
            rw [Real.sqrt_sq (by linarith), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
              show Real.sqrt 4 = 2 by norm_num] at hroot
            linarith
      · push Not at hw4
        rw [hcdf_eq4 w hw4]
        exact ⟨fun _ => hp1.le, fun _ => (hq_nonneg p hp0 hp1).2.le.trans hw4.le⟩
  -- Symmetry of `trapCDF`: `trapCDF ℓ a (-z) = 1 - trapCDF ℓ a z`:
  have hcdf_symm : ∀ w : ℝ, trapCDF ℓ a (-w) = 1 - trapCDF ℓ a w := fun w => by
    have h1 : (∫ t in Set.Iic (-w), trapDens ℓ a t) + ∫ t in Set.Iic w, trapDens ℓ a t = 1 := by
      have hIoi : (∫ t in Set.Iic (-w), trapDens ℓ a t) = ∫ t in Set.Ioi w, trapDens ℓ a t := by
        rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioi]
        have hneg_mp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
          Measure.measurePreserving_neg volume
        rw [← hneg_mp.integral_comp']
        have h2 : (∫ t : ℝ, (Set.Iic (-w)).indicator (trapDens ℓ a) ((MeasurableEquiv.neg ℝ) t)) =
            ∫ t : ℝ, (Set.Ici w).indicator (trapDens ℓ a) t := by
          congr 1; funext t
          change (Set.Iic (-w)).indicator (trapDens ℓ a) (-t) = _
          by_cases ht : w ≤ t
          · have ht' : -t ≤ -w := by linarith
            simp [Set.mem_Ici, Set.mem_Iic, ht, ht', trapDens_even]
          · have ht' : ¬ -t ≤ -w := by linarith
            simp [Set.mem_Ici, Set.mem_Iic, ht, ht']
        rw [h2, integral_indicator measurableSet_Ici, integral_indicator measurableSet_Ioi,
          integral_Ici_eq_integral_Ioi]
      rw [hIoi, add_comm, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (trapDens_integrable hℓ ha).integrableOn (trapDens_integrable hℓ ha).integrableOn,
        Set.Iic_union_Ioi, setIntegral_univ, trapDens_integral_eq_one hℓ ha]
    rw [trapDens_setIntegral_Iic hℓ ha (-w), trapDens_setIntegral_Iic hℓ ha w] at h1
    linarith
  have hcdf_bounds : ∀ w : ℝ, 0 ≤ trapCDF ℓ a w ∧ trapCDF ℓ a w ≤ 1 := fun w => by
    rw [← trapDens_setIntegral_Iic hℓ ha w]
    refine ⟨setIntegral_nonneg measurableSet_Iic fun t _ => trapDens_nonneg hℓ ha t, ?_⟩
    rw [← trapDens_integral_eq_one hℓ ha]
    exact setIntegral_le_integral (trapDens_integrable hℓ ha)
      (.of_forall fun t => trapDens_nonneg hℓ ha t)
  -- Split by signs of `u` and `z`:
  have hcdf_half : trapCDF ℓ a 0 = 1 / 2 := by
    have := hcdf_symm 0; simp at this; linarith
  have hcdf_mono : Monotone (trapCDF ℓ a) := fun x y hxy => by
    rw [← trapDens_setIntegral_Iic hℓ ha x, ← trapDens_setIntegral_Iic hℓ ha y]
    exact setIntegral_mono_set (trapDens_integrable hℓ ha).integrableOn
      (.of_forall fun t => trapDens_nonneg hℓ ha t) (Eventually.of_forall (Set.Iic_subset_Iic.mpr hxy))
  have hp_lt : |u| / ℓ < 1 / 2 := by
    rw [div_lt_div_iff₀ hℓ (by norm_num)]
    have : |u| < ℓ / 2 := abs_lt.mpr ⟨hu.1, hu.2⟩
    linarith
  rcases le_total 0 u with hu0 | hu0 <;> rcases le_total 0 z with hz0 | hz0
  · -- `u ≥ 0, z ≥ 0`:
    have hmap : trapMap ℓ a u = q (u / ℓ) := by
      unfold trapMap; dsimp only [q]
      rw [if_pos hu0, abs_of_nonneg hu0]
    rw [hmap, hq_iff (u / ℓ) z (div_nonneg hu0 hℓ.le) (by rwa [abs_of_nonneg hu0] at hp_lt) hz0,
      div_le_iff₀ hℓ, mul_comm]
  · -- `u ≥ 0, z ≤ 0`:
    have hmap : trapMap ℓ a u = q (u / ℓ) := by
      unfold trapMap; dsimp only [q]
      rw [if_pos hu0, abs_of_nonneg hu0]
    have hq0 : 0 ≤ q (u / ℓ) := (hq_nonneg _ (div_nonneg hu0 hℓ.le) (by rwa [abs_of_nonneg hu0] at hp_lt)).1
    have hcdf_le : trapCDF ℓ a z ≤ 1 / 2 := hcdf_half ▸ hcdf_mono hz0
    constructor
    · intro hle
      have hz_eq : z = 0 := le_antisymm hz0 (hq0.trans (hmap ▸ hle))
      have hq_eq : q (u / ℓ) = 0 := le_antisymm (hz_eq ▸ hmap ▸ hle) hq0
      have hu_eq : u = 0 := by
        have hle0 := (hq_iff (u / ℓ) 0 (div_nonneg hu0 hℓ.le) (by rwa [abs_of_nonneg hu0] at hp_lt) le_rfl).mp hq_eq.le
        rw [hcdf_half, sub_self, div_le_iff₀ hℓ, zero_mul] at hle0
        exact le_antisymm hle0 hu0
      rw [hz_eq, hu_eq, hcdf_half]; simp
    · intro hle
      have hu_eq : u = 0 := le_antisymm (hle.trans (mul_nonpos_of_nonneg_of_nonpos hℓ.le (by linarith))) hu0
      have hcdf_eq : trapCDF ℓ a z = 1 / 2 := by
        rw [hu_eq] at hle
        have : 0 ≤ trapCDF ℓ a z - 1 / 2 := nonneg_of_mul_nonneg_right hle hℓ
        linarith
      have hq_eq : q (u / ℓ) = 0 := by
        rw [hu_eq, zero_div]; dsimp only [q]
        rw [if_pos (div_nonneg (by linarith) (by positivity))]; simp
      -- Since `trapCDF z = 1/2 = trapCDF 0` and `trapDens > 0` on `(-R, R)`, actually `z = 0`!
      have hz_eq : z = 0 := by
        by_contra hne
        have hzlt : z < 0 := lt_of_le_of_ne hz0 hne
        -- `∫_z^0 trapDens = 0` contradicts `trapDens > 0` at `max (-(M+r)/2) (z/2)`!
        have hzero : (∫ t in Set.Ioc z 0, trapDens ℓ a t) = 0 := by
          have h1 : (∫ t in Set.Iic z, trapDens ℓ a t) + ∫ t in Set.Ioc z 0, trapDens ℓ a t =
              ∫ t in Set.Iic 0, trapDens ℓ a t := by
            rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              (trapDens_integrable hℓ ha).integrableOn (trapDens_integrable hℓ ha).integrableOn,
              Set.Iic_union_Ioc_eq_Iic hz0]
          rw [trapDens_setIntegral_Iic hℓ ha z, trapDens_setIntegral_Iic hℓ ha 0,
            hcdf_eq, hcdf_half] at h1
          linarith
        have hpos_int : 0 < ∫ t in Set.Ioc z 0, trapDens ℓ a t := by
          set c := max (-(M + r) / 2) (z / 2)
          have hc1 : z < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
          have hc2 : c < 0 := max_lt (by linarith) (by linarith)
          have hc_pos : 0 < trapDens ℓ a c := by
            rw [trapDens_eq_piecewise hℓ ha c]
            have habs : |c| < M + r := by
              rw [abs_of_neg hc2]; linarith [le_max_left (-(M + r) / 2) (z / 2)]
            split_ifs with h1 h2
            · positivity
            · exact div_pos (by linarith) (by positivity)
            · exfalso; exact h2 habs.le
          have hcont_c : ContinuousAt (trapDens ℓ a) c := (trapDens_continuous (ℓ := ℓ) (a := a)).continuousAt
          obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont_c (trapDens ℓ a c / 2) (half_pos hc_pos)
          let η := min (δ / 2) (min (c - z) (-c) / 2)
          have hηpos : 0 < η := lt_min (half_pos hδpos) (half_pos (lt_min (by linarith) (by linarith)))
          have hsub : Set.Ioc (c - η) (c + η) ⊆ Set.Ioc z 0 := fun t ht =>
            ⟨by linarith [ht.1, min_le_right (δ / 2) (min (c - z) (-c) / 2), min_le_left (c - z) (-c)],
             by linarith [ht.2, min_le_right (δ / 2) (min (c - z) (-c) / 2), min_le_right (c - z) (-c)]⟩
          calc 0 < (trapDens ℓ a c / 2) * (2 * η) := by positivity
            _ = ∫ _t in Set.Ioc (c - η) (c + η), (trapDens ℓ a c / 2) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                  show c + η - (c - η) = 2 * η by ring, ENNReal.toReal_ofReal (by positivity), mul_comm]
            _ ≤ ∫ t in Set.Ioc (c - η) (c + η), trapDens ℓ a t := by
                refine setIntegral_mono_on
                  (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
                  (trapDens_integrable hℓ ha).integrableOn measurableSet_Ioc fun t ht => ?_
                have hdt : dist t c < δ := by
                  rw [Real.dist_eq, abs_lt]
                  have hηδ : η ≤ δ / 2 := min_le_left _ _
                  constructor <;> linarith [ht.1, ht.2]
                have := hδ hdt
                rw [Real.dist_eq, abs_lt] at this
                linarith
            _ ≤ ∫ t in Set.Ioc z 0, trapDens ℓ a t :=
                setIntegral_mono_set (trapDens_integrable hℓ ha).integrableOn
                  (.of_forall fun t => trapDens_nonneg hℓ ha t) (Eventually.of_forall hsub)
        linarith
      rw [hmap, hq_eq, hz_eq]
  · -- `u ≤ 0, z ≥ 0`: both sides are True!
    have hmap_le : trapMap ℓ a u ≤ 0 := by
      rcases hu0.eq_or_lt with rfl | hlt
      · have h0 : (0 : ℝ) ≤ (M - r) / (2 * M) := div_nonneg (by linarith) (by positivity)
        simp [trapMap, M, r, h0]
      · have h1 : ¬ 0 ≤ u := not_le.mpr hlt
        simp only [trapMap, h1, ↓reduceIte]
        have := (hq_nonneg (|u| / ℓ) (div_nonneg (abs_nonneg u) hℓ.le) hp_lt).1
        linarith
    have hcdf_ge : 1 / 2 ≤ trapCDF ℓ a z := hcdf_half ▸ hcdf_mono hz0
    exact ⟨fun _ => hu0.trans (mul_nonneg hℓ.le (by linarith)), fun _ => hmap_le.trans hz0⟩
  · -- `u ≤ 0, z ≤ 0`: use oddness `trapMap (-u) = -trapMap u` and `trapCDF (-z) = 1 - trapCDF z`!
    rcases hu0.eq_or_lt with rfl | hult
    · -- `u = 0, z ≤ 0`:
      have hmap0 : trapMap ℓ a 0 = 0 := by
        have h0 : (0 : ℝ) ≤ (M - r) / (2 * M) := div_nonneg (by linarith) (by positivity)
        simp [trapMap, M, r, h0]
      rw [hmap0]
      constructor
      · intro h0z
        have hz0' : z = 0 := le_antisymm hz0 h0z
        rw [hz0', hcdf_half]; simp
      · intro hle
        have hcdf_eq : trapCDF ℓ a z = 1 / 2 :=
          le_antisymm (hcdf_half ▸ hcdf_mono hz0) (by linarith [nonneg_of_mul_nonneg_right hle hℓ])
        -- Same positivity on `(z, 0]` forces `z = 0`:
        by_contra hne
        push Not at hne
        have hzero : (∫ t in Set.Ioc z 0, trapDens ℓ a t) = 0 := by
          have h1 : (∫ t in Set.Iic z, trapDens ℓ a t) + ∫ t in Set.Ioc z 0, trapDens ℓ a t =
              ∫ t in Set.Iic 0, trapDens ℓ a t := by
            rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              (trapDens_integrable hℓ ha).integrableOn (trapDens_integrable hℓ ha).integrableOn,
              Set.Iic_union_Ioc_eq_Iic hz0]
          rw [trapDens_setIntegral_Iic hℓ ha z, trapDens_setIntegral_Iic hℓ ha 0,
            hcdf_eq, hcdf_half] at h1
          linarith
        have hpos_int : 0 < ∫ t in Set.Ioc z 0, trapDens ℓ a t := by
          set c := max (-(M + r) / 2) (z / 2)
          have hc1 : z < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
          have hc2 : c < 0 := max_lt (by linarith) (by linarith)
          have hc_pos : 0 < trapDens ℓ a c := by
            rw [trapDens_eq_piecewise hℓ ha c]
            have habs : |c| < M + r := by
              rw [abs_of_neg hc2]; linarith [le_max_left (-(M + r) / 2) (z / 2)]
            split_ifs with h1 h2
            · positivity
            · exact div_pos (by linarith) (by positivity)
            · exfalso; exact h2 habs.le
          have hcont_c : ContinuousAt (trapDens ℓ a) c := (trapDens_continuous (ℓ := ℓ) (a := a)).continuousAt
          obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont_c (trapDens ℓ a c / 2) (half_pos hc_pos)
          let η := min (δ / 2) (min (c - z) (-c) / 2)
          have hηpos : 0 < η := lt_min (half_pos hδpos) (half_pos (lt_min (by linarith) (by linarith)))
          have hsub : Set.Ioc (c - η) (c + η) ⊆ Set.Ioc z 0 := fun t ht =>
            ⟨by linarith [ht.1, min_le_right (δ / 2) (min (c - z) (-c) / 2), min_le_left (c - z) (-c)],
             by linarith [ht.2, min_le_right (δ / 2) (min (c - z) (-c) / 2), min_le_right (c - z) (-c)]⟩
          calc 0 < (trapDens ℓ a c / 2) * (2 * η) := by positivity
            _ = ∫ _t in Set.Ioc (c - η) (c + η), (trapDens ℓ a c / 2) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                  show c + η - (c - η) = 2 * η by ring, ENNReal.toReal_ofReal (by positivity), mul_comm]
            _ ≤ ∫ t in Set.Ioc (c - η) (c + η), trapDens ℓ a t := by
                refine setIntegral_mono_on
                  (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
                  (trapDens_integrable hℓ ha).integrableOn measurableSet_Ioc fun t ht => ?_
                have hdt : dist t c < δ := by
                  rw [Real.dist_eq, abs_lt]
                  have hηδ : η ≤ δ / 2 := min_le_left _ _
                  constructor <;> linarith [ht.1, ht.2]
                have := hδ hdt
                rw [Real.dist_eq, abs_lt] at this
                linarith
            _ ≤ ∫ t in Set.Ioc z 0, trapDens ℓ a t :=
                setIntegral_mono_set (trapDens_integrable hℓ ha).integrableOn
                  (.of_forall fun t => trapDens_nonneg hℓ ha t) (Eventually.of_forall hsub)
        linarith
    · -- `u < 0, z ≤ 0`: `trapMap u = -q((-u)/ℓ) ≤ z ↔ -z ≤ q((-u)/ℓ)`!
      -- Use strict monotonicity of `q` on `[0, 1/2)` (follows from `hq_iff` + strict monotonicity of `trapCDF` on `[0, M+r]`):
      have hmap : trapMap ℓ a u = -q ((-u) / ℓ) := by
        unfold trapMap; dsimp only [q]
        rw [if_neg (not_le.mpr hult), abs_of_neg hult]
      rw [hmap, neg_le]
      -- Equivalently `¬ (q((-u)/ℓ) < -z)`:
      have hp_pos : 0 < (-u) / ℓ := div_pos (by linarith) hℓ
      have hp_lt' : (-u) / ℓ < 1 / 2 := by rwa [abs_of_neg hult] at hp_lt
      have hcdf_neg : trapCDF ℓ a (-z) - 1 / 2 = -(trapCDF ℓ a z - 1 / 2) := by
        rw [hcdf_symm z]; ring
      -- Directly check the reverse inequality `-z ≤ q p ↔ trapCDF (-z) - 1/2 ≤ p`:
      suffices hge_iff : ∀ p w : ℝ, 0 < p → p < 1 / 2 → 0 ≤ w →
          (w ≤ q p ↔ trapCDF ℓ a w - 1 / 2 ≤ p) by
        rw [hge_iff ((-u) / ℓ) (-z) hp_pos hp_lt' (by linarith), hcdf_neg, le_div_iff₀ hℓ]
        constructor <;> intro h <;> linarith
      intro p w hp0 hp1 hw0
      -- `w ≤ q p ↔ ∀ w' < w, q p ≤ w' → False`? Even simpler: `trapCDF` is strictly increasing on `[0, M+r]`!
      by_cases hwR : M + r ≤ w
      · have hcdf1 : trapCDF ℓ a w - 1 / 2 = 1 / 2 := by
          have : trapCDF ℓ a w = 1 := by
            rw [← trapDens_setIntegral_Iic hℓ ha w]
            have hge := setIntegral_mono_set (trapDens_integrable hℓ ha).integrableOn
              (.of_forall fun t => trapDens_nonneg hℓ ha t) (Eventually.of_forall (Set.Iic_subset_Iic.mpr hwR))
            have hR1 : (∫ t in Set.Iic (M + r), trapDens ℓ a t) = 1 := by
              rw [trapDens_setIntegral_Iic hℓ ha (M + r)]
              unfold trapCDF; dsimp only
              rw [if_neg (by linarith : ¬ M + r ≤ -(M + r)), if_neg (by linarith : ¬ M + r ≤ -(M - r)),
                if_neg (by linarith : ¬ M + r ≤ M - r), if_pos (le_refl (M + r))]
              simp [M, r]
            exact le_antisymm (by rw [← trapDens_integral_eq_one hℓ ha]; exact setIntegral_le_integral (trapDens_integrable hℓ ha) (.of_forall fun t => trapDens_nonneg hℓ ha t))
              (hR1 ▸ hge)
          linarith
        rw [hcdf1]
        have hlt := (hq_nonneg p hp0.le hp1).2
        exact ⟨fun h => absurd (lt_of_lt_of_le hlt hwR) (not_lt.mpr h), fun h => absurd hp1 (not_lt.mpr h)⟩
      · push Not at hwR
        -- On `[0, M + r)`, `trapCDF` is strictly increasing (since `trapDens > 0` on `(-R, R)`),
        -- so `w ≤ q p ↔ trapCDF w ≤ trapCDF (q p)` and `trapCDF (q p) - 1/2 = p`!
        have hstrict : ∀ x y : ℝ, 0 ≤ x → x < y → y < M + r → trapCDF ℓ a x < trapCDF ℓ a y := by
          intro x y hx0 hxy hyR
          rw [← trapDens_setIntegral_Iic hℓ ha x, ← trapDens_setIntegral_Iic hℓ ha y]
          have hsplit : (∫ t in Set.Iic y, trapDens ℓ a t) =
              (∫ t in Set.Iic x, trapDens ℓ a t) + ∫ t in Set.Ioc x y, trapDens ℓ a t := by
            rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              (trapDens_integrable hℓ ha).integrableOn (trapDens_integrable hℓ ha).integrableOn,
              Set.Iic_union_Ioc_eq_Iic hxy.le]
          rw [hsplit]
          suffices hpos : 0 < ∫ t in Set.Ioc x y, trapDens ℓ a t by linarith
          set m := (x + y) / 2
          have hm0 : 0 ≤ m := by dsimp [m]; linarith
          have hmR : m < M + r := by dsimp [m]; linarith
          have hm_pos : 0 < trapDens ℓ a m := by
            rw [trapDens_eq_piecewise hℓ ha m, abs_of_nonneg hm0]
            split_ifs with h1 h2
            · positivity
            · exact div_pos (by linarith) (by positivity)
            · exfalso; exact h2 hmR.le
          have hcont_m : ContinuousAt (trapDens ℓ a) m := (trapDens_continuous (ℓ := ℓ) (a := a)).continuousAt
          obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont_m (trapDens ℓ a m / 2) (half_pos hm_pos)
          let η := min (δ / 2) ((y - x) / 4)
          have hηpos : 0 < η := lt_min (half_pos hδpos) (by linarith)
          have hsub : Set.Ioc (m - η) (m + η) ⊆ Set.Ioc x y := fun t ht =>
            ⟨by dsimp only [m] at ht ⊢; linarith [ht.1, min_le_right (δ / 2) ((y - x) / 4)],
             by dsimp only [m] at ht ⊢; linarith [ht.2, min_le_right (δ / 2) ((y - x) / 4)]⟩
          calc 0 < (trapDens ℓ a m / 2) * (2 * η) := by positivity
            _ = ∫ _t in Set.Ioc (m - η) (m + η), (trapDens ℓ a m / 2) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                  show m + η - (m - η) = 2 * η by ring, ENNReal.toReal_ofReal (by positivity), mul_comm]
            _ ≤ ∫ t in Set.Ioc (m - η) (m + η), trapDens ℓ a t := by
                refine setIntegral_mono_on
                  (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
                  (trapDens_integrable hℓ ha).integrableOn measurableSet_Ioc fun t ht => ?_
                have hdt : dist t m < δ := by
                  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left (δ / 2) ((y - x) / 4)]
                have := hδ hdt
                rw [Real.dist_eq, abs_lt] at this
                linarith
            _ ≤ ∫ t in Set.Ioc x y, trapDens ℓ a t :=
                setIntegral_mono_set (trapDens_integrable hℓ ha).integrableOn
                  (.of_forall fun t => trapDens_nonneg hℓ ha t) (Eventually.of_forall hsub)
        -- And `trapCDF ℓ a (q p) - 1/2 = p`:
        have hinv : trapCDF ℓ a (q p) - 1 / 2 = p := by
          have h1 := (hq_iff p (q p) hp0.le hp1 (hq_nonneg p hp0.le hp1).1).mp le_rfl
          apply le_antisymm _ h1
          by_contra hgt
          push Not at hgt
          -- For small `ε > 0`, `q p - ε < q p` contradicts `hq_iff`:
          have hqpos : 0 < q p := by
            rcases (hq_nonneg p hp0.le hp1).1.eq_or_lt with h0 | hpos
            · exfalso; rw [← h0, hcdf_half, sub_self] at h1; linarith
            · exact hpos
          have hcont_cdf : Continuous (trapCDF ℓ a) :=
            continuous_iff_continuousAt.mpr fun t => (trapDens_hasDerivAt_trapCDF hℓ ha t).continuousAt
          have hnh := hcont_cdf.continuousAt (x := q p) |>.eventually
            (Ioi_mem_nhds (show p + 1 / 2 < trapCDF ℓ a (q p) by linarith))
          obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hnh
          let w' := q p - min (δ / 2) (q p / 2)
          have hw'0 : 0 ≤ w' := by dsimp [w']; linarith [min_le_right (δ / 2) (q p / 2)]
          have hw'lt : w' < q p := by dsimp [w']; linarith [lt_min (half_pos hδpos) (half_pos hqpos)]
          have hdist : dist w' (q p) < δ := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp [w']
            linarith [min_le_left (δ / 2) (q p / 2)]
          have hcdf' : p < trapCDF ℓ a w' - 1 / 2 := by linarith [hδ hdist]
          have hle' := (hq_iff p w' hp0.le hp1 hw'0).mpr hcdf'.le
          linarith
        constructor
        · intro hwq
          have := hcdf_mono hwq; linarith
        · intro hcdf_le
          by_contra hlt
          push Not at hlt
          have := hstrict (q p) w (hq_nonneg p hp0.le hp1).1 hlt hwR
          linarith

/-- `trapMap ℓ a` pushes `Unif[-ℓ/2, ℓ/2]` forward to `trapDens ℓ a`. -/
private theorem trapMap_pushforward {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) :
    let unifℓ : ℝ → ℝ := (Set.Icc (-(ℓ / 2)) (ℓ / 2)).indicator (fun _ => ℓ⁻¹)
    (LogConcaveEntropy278.densityMeasure volume unifℓ).map (trapMap ℓ a) =
      LogConcaveEntropy278.densityMeasure volume (trapDens ℓ a) := by
  intro unifℓ
  have hunif_law : LogConcaveEntropy278.Law volume unifℓ := by
    refine ⟨fun u => by unfold unifℓ; by_cases h : u ∈ Set.Icc (-(ℓ / 2)) (ℓ / 2) <;> simp [h, hℓ.le],
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc,
      ?_, ?_⟩
    · rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Icc, show ℓ / 2 - -(ℓ / 2) = ℓ by ring, ENNReal.toReal_ofReal hℓ.le,
        mul_inv_cancel₀ hℓ.ne']
    · have heq : (fun u => unifℓ u * Real.log (unifℓ u)) =
          (Set.Icc (-(ℓ / 2)) (ℓ / 2)).indicator (fun _ => ℓ⁻¹ * Real.log ℓ⁻¹) := by
        funext u; unfold unifℓ; by_cases h : u ∈ Set.Icc (-(ℓ / 2)) (ℓ / 2) <;> simp [h]
      rw [heq]
      exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc
  have : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume unifℓ) := hunif_law.prob
  have : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume (trapDens ℓ a)) :=
    (trapDens_law hℓ ha).prob
  have : IsProbabilityMeasure ((LogConcaveEntropy278.densityMeasure volume unifℓ).map (trapMap ℓ a)) :=
    ⟨by rw [Measure.map_apply trapMap_measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun z => ?_
  rw [Measure.map_apply trapMap_measurable measurableSet_Iic,
    LogConcaveEntropy278.densityMeasure, LogConcaveEntropy278.densityMeasure,
    withDensity_apply _ (measurableSet_Iic.preimage trapMap_measurable),
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (trapDens_integrable hℓ ha).integrableOn
      (.of_forall fun u => trapDens_nonneg hℓ ha u),
    trapDens_setIntegral_Iic hℓ ha z]
  -- Evaluate LHS using `trapMap_le_iff` on `Ioo (-ℓ/2) (ℓ/2)` (which agrees a.e. with `Icc`):
  rw [← ofReal_integral_eq_lintegral_ofReal hunif_law.integrable.integrableOn
    (.of_forall fun u => hunif_law.nonneg u)]
  congr 1
  have hcdf_bounds : 0 ≤ trapCDF ℓ a z ∧ trapCDF ℓ a z ≤ 1 := by
    rw [← trapDens_setIntegral_Iic hℓ ha z]
    refine ⟨setIntegral_nonneg measurableSet_Iic fun t _ => trapDens_nonneg hℓ ha t, ?_⟩
    rw [← trapDens_integral_eq_one hℓ ha]
    exact setIntegral_le_integral (trapDens_integrable hℓ ha)
      (.of_forall fun t => trapDens_nonneg hℓ ha t)
  set c := ℓ * (trapCDF ℓ a z - 1 / 2)
  have hc_lo : -(ℓ / 2) ≤ c := by dsimp [c]; nlinarith [hcdf_bounds.1]
  have hc_hi : c ≤ ℓ / 2 := by dsimp [c]; nlinarith [hcdf_bounds.2]
  have hae_eq : (trapMap ℓ a ⁻¹' Set.Iic z).indicator unifℓ =ᵐ[volume]
      (Set.Ioo (-(ℓ / 2)) c).indicator (fun _ => ℓ⁻¹) := by
    have hnull : volume ({-(ℓ / 2), ℓ / 2, c} : Set ℝ) = 0 :=
      Set.Countable.measure_zero (Set.to_countable _) volume
    have hae_not : ∀ᵐ u : ℝ, u ≠ -(ℓ / 2) ∧ u ≠ ℓ / 2 ∧ u ≠ c := by
      have h1 : ∀ᵐ u : ℝ, u ∉ ({-(ℓ / 2), ℓ / 2, c} : Set ℝ) := by
        rw [ae_iff]
        have : {u : ℝ | ¬ u ∉ ({-(ℓ / 2), ℓ / 2, c} : Set ℝ)} = {-(ℓ / 2), ℓ / 2, c} := by
          ext u; simp only [Set.mem_setOf_eq, not_not]
        rw [this]; exact hnull
      filter_upwards [h1] with u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
      exact hu
    filter_upwards [hae_not] with u ⟨h1, h2, h3⟩
    by_cases hu : u ∈ Set.Ioo (-(ℓ / 2)) (ℓ / 2)
    · have hiff := trapMap_le_iff hℓ ha hu (z := z)
      have hu_icc : u ∈ Set.Icc (-(ℓ / 2)) (ℓ / 2) := ⟨hu.1.le, hu.2.le⟩
      by_cases huc : u < c
      · have hle : trapMap ℓ a u ≤ z := hiff.mpr huc.le
        simp [Set.indicator_of_mem (show u ∈ trapMap ℓ a ⁻¹' Set.Iic z from hle),
          Set.indicator_of_mem (show u ∈ Set.Ioo (-(ℓ / 2)) c from ⟨hu.1, huc⟩),
          unifℓ, Set.indicator_of_mem hu_icc]
      · have hgt : c < u := lt_of_le_of_ne (not_lt.mp huc) h3.symm
        have hnot : ¬ trapMap ℓ a u ≤ z := fun h => not_lt.mpr (hiff.mp h) hgt
        simp [Set.indicator_of_notMem (show u ∉ trapMap ℓ a ⁻¹' Set.Iic z from hnot),
          Set.indicator_of_notMem (show u ∉ Set.Ioo (-(ℓ / 2)) c from fun h => huc h.2)]
    · have hnot_icc : u ∉ Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
        intro hmem; apply hu
        exact ⟨lt_of_le_of_ne hmem.1 h1.symm, lt_of_le_of_ne hmem.2 h2⟩
      have hnot_ioo : u ∉ Set.Ioo (-(ℓ / 2)) c := fun h => hu ⟨h.1, h.2.trans_le hc_hi⟩
      rw [Set.indicator_of_notMem hnot_ioo]
      by_cases hpre : u ∈ trapMap ℓ a ⁻¹' Set.Iic z
      · rw [Set.indicator_of_mem hpre]; simp [unifℓ, hnot_icc]
      · rw [Set.indicator_of_notMem hpre]
  rw [← integral_indicator (measurableSet_Iic.preimage trapMap_measurable),
    integral_congr_ae hae_eq, integral_indicator measurableSet_Ioo,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith)]
  dsimp only [c]
  field_simp [hℓ.ne']; ring

end Trapezoid1D

/-! ### Cube Chord Moments on `[0, 1]^m` (`m ≥ 1`) -/

section CubeChordMoments

private def unitCube (m : ℕ) : Set (Vec m) :=
  Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

private theorem unitCube_measurableSet (m : ℕ) : MeasurableSet (unitCube m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private theorem unitCube_volume (m : ℕ) : volume (unitCube m) = 1 := by
  rw [unitCube, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

/-- Coordinate range gap `1 - (max_i u_i - min_i u_i)` on `[0, 1]^m` (`m ≥ 1`). -/
private def rangeGap {m : ℕ} (hm : 1 ≤ m) (u : Vec m) : ℝ :=
  1 - (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ u - Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ u)

private theorem continuous_finset_sup' {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty) :
    Continuous (fun u : Vec m => S.sup' hS u) := by
  induction S using Finset.cons_induction with
  | empty => exact absurd rfl hS.ne_empty
  | cons a s ha ih =>
    by_cases hs : s.Nonempty
    · simp_rw [Finset.sup'_cons hs]
      exact (continuous_apply a).sup (ih hs)
    · have hEq : (fun u : Vec m => (Finset.cons a s ha).sup' hS u) = fun u => u a := by
        funext u
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun b hb => ?_
          rcases Finset.mem_cons.mp hb with rfl | hbs
          · exact le_rfl
          · exact absurd ⟨b, hbs⟩ hs
        · exact Finset.le_sup' u (Finset.mem_cons_self a s)
      rw [hEq]
      exact continuous_apply a

private theorem continuous_finset_inf' {m : ℕ} (S : Finset (Fin m)) (hS : S.Nonempty) :
    Continuous (fun u : Vec m => S.inf' hS u) := by
  induction S using Finset.cons_induction with
  | empty => exact absurd rfl hS.ne_empty
  | cons a s ha ih =>
    by_cases hs : s.Nonempty
    · simp_rw [Finset.inf'_cons hs]
      exact (continuous_apply a).inf (ih hs)
    · have hEq : (fun u : Vec m => (Finset.cons a s ha).inf' hS u) = fun u => u a := by
        funext u
        apply le_antisymm
        · exact Finset.inf'_le u (Finset.mem_cons_self a s)
        · refine Finset.le_inf' _ _ fun b hb => ?_
          rcases Finset.mem_cons.mp hb with rfl | hbs
          · exact le_rfl
          · exact absurd ⟨b, hbs⟩ hs
      rw [hEq]
      exact continuous_apply a

private theorem rangeGap_continuous {m : ℕ} (hm : 1 ≤ m) : Continuous (rangeGap hm) := by
  unfold rangeGap
  exact continuous_const.sub ((continuous_finset_sup' Finset.univ _).sub (continuous_finset_inf' Finset.univ _))

private theorem piFinSuccAbove_symm_same {k : ℕ} (i : Fin (k + 1)) (t : ℝ) (y : Fin k → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).symm (t, y) i = t :=
  Fin.insertNth_apply_same (α := fun _ : Fin (k + 1) => ℝ) i t y

private theorem piFinSuccAbove_symm_succAbove {k : ℕ} (i : Fin (k + 1)) (t : ℝ) (y : Fin k → ℝ)
    (j : Fin k) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).symm (t, y) (i.succAbove j) = y j :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin (k + 1) => ℝ) i t y j

/-- Measure of a coordinate hyperplane `{u : Vec m | u i = u j}` (`i ≠ j`) is zero. -/
private theorem volume_eq_coord_zero {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    volume {u : Vec m | u i = u j} = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by have := i.isLt; omega⟩
  let S : Set (Vec (k + 1)) := {u | u i = u j}
  have hS : MeasurableSet S := measurableSet_eq_fun (continuous_apply i).measurable (continuous_apply j).measurable
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hSimg : MeasurableSet (e '' S) := e.measurableSet_image.mpr hS
  have hpre : volume S = (volume.prod volume) (e '' S) := by
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable hSimg, Set.preimage_image_eq _ e.injective]
  rw [hpre, Measure.prod_apply_symm hSimg]
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hzero : ∀ y : Fin k → ℝ, volume ((fun t => (t, y)) ⁻¹' (e '' S)) = 0 := fun y => by
    have hslice : (fun t : ℝ => (t, y)) ⁻¹' (e '' S) = {y j'} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_singleton_iff, S]
      constructor
      · rintro ⟨u, hu, heq⟩
        have hu' : u i = u (i.succAbove j') := hu
        have h1 : u i = t := congrArg Prod.fst heq
        have h2 : u (i.succAbove j') = y j' := congrArg (fun p => p.2 j') heq
        linarith
      · intro ht
        refine ⟨e.symm (t, y), ?_, e.apply_symm_apply _⟩
        change e.symm (t, y) i = e.symm (t, y) (i.succAbove j')
        have h1 : e.symm (t, y) i = t := piFinSuccAbove_symm_same i t y
        have h2 : e.symm (t, y) (i.succAbove j') = y j' := piFinSuccAbove_symm_succAbove i t y j'
        rw [h1, h2, ht]
    rw [hslice, Real.volume_singleton]
  simp [hzero]

/-- Mean of `max_i u_i` on `[0, 1]^m` is `m / (m + 1)`. -/
private theorem integral_unitCube_sup {m : ℕ} (hm : 1 ≤ m) :
    (∫ u in unitCube m, Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ u) = (m : ℝ) / ((m : ℝ) + 1) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let R : Fin m → Set (Vec m) := fun i => unitCube m ∩ {u | ∀ j : Fin m, u j ≤ u i}
  have hR_meas : ∀ i, MeasurableSet (R i) := fun i => by
    refine (unitCube_measurableSet m).inter ?_
    have : {u : Vec m | ∀ j : Fin m, u j ≤ u i} = ⋂ j : Fin m, {u | u j ≤ u i} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (continuous_apply j).measurable (continuous_apply i).measurable
  have hR_cover : (⋃ i : Fin m, R i) = unitCube m := by
    ext u; simp only [Set.mem_iUnion, R, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, hu, _⟩; exact hu
    · intro hu
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne u
      exact ⟨i, hu, fun j => by rw [← hi]; exact Finset.le_sup' u (Finset.mem_univ j)⟩
  have hR_disj : ∀ i j : Fin m, i ≠ j → volume (R i ∩ R j) = 0 := fun i j hij =>
    measure_mono_null (fun u hu => le_antisymm (hu.2.2 i) (hu.1.2 j)) (volume_eq_coord_zero hij)
  have hint : IntegrableOn (fun u : Vec m => Finset.univ.sup' hne u) (unitCube m) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (by rw [unitCube_volume]; norm_num)).mono'
      (continuous_finset_sup' Finset.univ hne).aestronglyMeasurable
      (ae_restrict_of_forall_mem (unitCube_measurableSet m) fun u hu => ?_)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne u
    rw [hi₀, Real.norm_of_nonneg (hu i₀ (Set.mem_univ _)).1]
    exact (hu i₀ (Set.mem_univ _)).2
  -- Integral over `unitCube m` = sum of integrals over `R i`:
  have hsum : (∫ u in unitCube m, Finset.univ.sup' hne u) =
      ∑ i : Fin m, ∫ u in R i, u i := by
    -- Prove by `Finset.induction_on` on `S ⊆ Finset.univ` using `setIntegral_union_ae`:
    have hfin : ∀ S : Finset (Fin m),
        (∫ u in (⋃ i ∈ S, R i), Finset.univ.sup' hne u) =
          ∑ i ∈ S, ∫ u in R i, Finset.univ.sup' hne u := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
        have hdisj_ae : AEDisjoint volume (R a) (⋃ i ∈ S, R i) := by
          rw [AEDisjoint, Set.inter_iUnion₂]
          exact measure_biUnion_null_iff S.countable_toSet |>.mpr fun i hi =>
            hR_disj a i fun heq => ha (heq ▸ hi)
        exact setIntegral_union₀ hdisj_ae
          (MeasurableSet.biUnion S.countable_toSet fun i _ => hR_meas i).nullMeasurableSet
          (hint.mono_set Set.inter_subset_left)
          (hint.mono_set (Set.iUnion₂_subset fun i _ => Set.inter_subset_left))
    have hall := hfin Finset.univ
    simp only [Finset.mem_univ, Set.iUnion_true] at hall
    rw [← hR_cover, hall]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine setIntegral_congr_fun (hR_meas i) fun u hu => ?_
    exact le_antisymm (Finset.sup'_le _ _ fun j _ => hu.2 j) (Finset.le_sup' u (Finset.mem_univ i))
  have heach : ∀ i : Fin m, (∫ u in R i, u i) = 1 / ((m : ℝ) + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    intro i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
    have h1 : (∫ u in R i, u i) =
        ∫ p : ℝ × (Fin k → ℝ), (e '' R i).indicator (fun q => q.1) p ∂volume.prod volume := by
      rw [← integral_indicator (hR_meas i)]
      symm
      rw [← hmp.integral_comp']
      congr 1; funext u
      have heu : e u ∈ e '' R i ↔ u ∈ R i := e.injective.mem_set_image
      by_cases hu : u ∈ R i
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (heu.mpr hu)]; rfl
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt heu.mp hu)]
    rw [h1]
    have himage : e '' R i = {p : ℝ × (Fin k → ℝ) |
        p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)} := by
      ext ⟨t, y⟩
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · rintro ⟨u, ⟨hu_cube, hu_max⟩, heq⟩
        have h1' : u i = t := congrArg Prod.fst heq
        have h2' : ∀ j : Fin k, u (i.succAbove j) = y j := fun j => congrArg (fun p => p.2 j) heq
        refine ⟨h1' ▸ hu_cube i (Set.mem_univ _), fun j => ?_⟩
        rw [← h2' j, ← h1']
        exact ⟨(hu_cube _ (Set.mem_univ _)).1, hu_max _⟩
      · rintro ⟨ht, hy⟩
        refine ⟨e.symm (t, y), ⟨?_, ?_⟩, e.apply_symm_apply _⟩
        · intro j _
          by_cases hji : j = i
          · subst hji
            have h1' : e.symm (t, y) j = t := piFinSuccAbove_symm_same j t y
            rwa [h1']
          · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
            have h2' : e.symm (t, y) (i.succAbove j') = y j' := piFinSuccAbove_symm_succAbove i t y j'
            rw [h2']
            exact ⟨(hy j').1, (hy j').2.trans ht.2⟩
        · intro j
          have hi' : e.symm (t, y) i = t := piFinSuccAbove_symm_same i t y
          by_cases hji : j = i
          · subst hji; exact le_rfl
          · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
            have h2' : e.symm (t, y) (i.succAbove j') = y j' := piFinSuccAbove_symm_succAbove i t y j'
            rw [h2', hi']
            exact (hy j').2
    rw [himage]
    have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        ({p : ℝ × (Fin k → ℝ) |
          p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)}).indicator
          (fun q => q.1) p) (volume.prod volume) := by
      have hsub : {p : ℝ × (Fin k → ℝ) |
          p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)} ⊆
          Set.Icc (0 : ℝ) 1 ×ˢ unitCube k := by
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        exact ⟨ht, fun j _ => ⟨(hy j (Set.mem_univ _)).1, (hy j (Set.mem_univ _)).2.trans ht.2⟩⟩
      have hdom : Integrable ((Set.Icc (0 : ℝ) 1 ×ˢ unitCube k).indicator (fun _ => (1 : ℝ)))
          (volume.prod volume) := by
        refine (integrableOn_const (by rw [Measure.prod_prod, Real.volume_Icc, unitCube_volume]; norm_num)).integrable_indicator
          (measurableSet_Icc.prod (unitCube_measurableSet k))
      have hset_m : MeasurableSet {p : ℝ × (Fin k → ℝ) |
          p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)} := by
        change MeasurableSet ((Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1) ∩
          {p : ℝ × (Fin k → ℝ) | p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)})
        refine (measurableSet_Icc.preimage measurable_fst).inter ?_
        have : {p : ℝ × (Fin k → ℝ) | p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)} =
            ⋂ j : Fin k, ({p : ℝ × (Fin k → ℝ) | 0 ≤ p.2 j} ∩ {p : ℝ × (Fin k → ℝ) | p.2 j ≤ p.1}) := by
          ext p; simp [Pi.le_def, forall_and]
        rw [this]
        exact MeasurableSet.iInter fun j =>
          (measurableSet_le (f := fun _ : ℝ × (Fin k → ℝ) => (0 : ℝ)) (g := fun p => p.2 j)
            measurable_const (by fun_prop)).inter
          (measurableSet_le (f := fun p : ℝ × (Fin k → ℝ) => p.2 j) (g := fun p => p.1)
            (by fun_prop) measurable_fst)
      refine hdom.mono' (continuous_fst.measurable.indicator hset_m).aestronglyMeasurable (.of_forall fun p => ?_)
      by_cases hp : p ∈ {p : ℝ × (Fin k → ℝ) |
          p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)}
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hsub hp), Real.norm_of_nonneg hp.1.1]
        exact hp.1.2
      · rw [Set.indicator_of_notMem hp, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) p
    rw [integral_prod _ hprod_int]
    have hinner : (fun t : ℝ => ∫ y : Fin k → ℝ,
        ({p : ℝ × (Fin k → ℝ) |
          p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)}).indicator
          (fun q => q.1) (t, y)) =
        (Set.Icc (0 : ℝ) 1).indicator (fun t => t ^ (k + 1)) := by
      funext t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        have heq_y : (fun y : Fin k → ℝ =>
            ({p : ℝ × (Fin k → ℝ) |
              p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)}).indicator
              (fun q => q.1) (t, y)) =
            (Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) t)).indicator (fun _ => t) := by
          funext y
          by_cases hy : y ∈ Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) t)
          · rw [Set.indicator_of_mem hy,
              Set.indicator_of_mem (show (t, y) ∈ {p : ℝ × (Fin k → ℝ) |
                p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)} from ⟨ht, hy⟩)]
          · rw [Set.indicator_of_notMem hy,
              Set.indicator_of_notMem (show (t, y) ∉ {p : ℝ × (Fin k → ℝ) |
                p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)} from fun h => hy h.2)]
        rw [heq_y, integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
          setIntegral_const, smul_eq_mul, Measure.real, MeasureTheory.volume_pi_pi]
        simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow ht.1, ENNReal.toReal_ofReal (pow_nonneg ht.1 _)]
        rw [← pow_succ]
      · rw [Set.indicator_of_notMem ht]
        have hzero : ∀ y : Fin k → ℝ,
            ({p : ℝ × (Fin k → ℝ) |
              p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)}).indicator
              (fun q => q.1) (t, y) = 0 := fun y =>
          Set.indicator_of_notMem (show (t, y) ∉ {p : ℝ × (Fin k → ℝ) |
            p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) p.1)} from fun h => ht h.1) _
        simp_rw [hzero]; simp
    rw [hinner, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    have hpow1 : (1 : ℝ) ^ (k + 1 + 1) = 1 := one_pow _
    have hpow0 : (0 : ℝ) ^ (k + 1 + 1) = 0 := zero_pow (by omega)
    rw [hpow1, hpow0, sub_zero]
  rw [hsum]
  simp [heach, div_eq_mul_inv]

/-- Mean of `rangeGap hm` on `[0, 1]^m` is `2 / (m + 1)`. -/
private theorem integral_unitCube_rangeGap {m : ℕ} (hm : 1 ≤ m) :
    (∫ u in unitCube m, rangeGap hm u) = 2 / ((m : ℝ) + 1) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hsup := integral_unitCube_sup hm
  have hint_sup : IntegrableOn (fun u : Vec m => Finset.univ.sup' hne u) (unitCube m) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (by rw [unitCube_volume]; norm_num)).mono'
      (continuous_finset_sup' Finset.univ hne).aestronglyMeasurable
      (ae_restrict_of_forall_mem (unitCube_measurableSet m) fun u hu => ?_)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne u
    rw [hi₀, Real.norm_of_nonneg (hu i₀ (Set.mem_univ _)).1]
    exact (hu i₀ (Set.mem_univ _)).2
  have hint_inf : IntegrableOn (fun u : Vec m => Finset.univ.inf' hne u) (unitCube m) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (by rw [unitCube_volume]; norm_num)).mono'
      (continuous_finset_inf' Finset.univ hne).aestronglyMeasurable
      (ae_restrict_of_forall_mem (unitCube_measurableSet m) fun u hu => ?_)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne u
    rw [hi₀, Real.norm_of_nonneg (hu i₀ (Set.mem_univ _)).1]
    exact (hu i₀ (Set.mem_univ _)).2
  -- By symmetry `u ↦ (fun _ => 1) - u` on `unitCube m`, `∫ inf' u = 1 - m / (m + 1)`:
  have hinf : (∫ u in unitCube m, Finset.univ.inf' hne u) = 1 - (m : ℝ) / ((m : ℝ) + 1) := by
    let e_φ : Vec m ≃ᵐ Vec m :=
      (MeasurableEquiv.addRight (fun _ : Fin m => (-1 : ℝ))).trans (MeasurableEquiv.neg (Vec m))
    have hφ_apply : ∀ u : Vec m, ∀ i : Fin m, e_φ u i = 1 - u i := fun u i => by
      simp [e_φ]; ring
    have hmp : MeasurePreserving e_φ volume volume :=
      (Measure.measurePreserving_neg volume).comp (measurePreserving_add_right volume _)
    have hmem : ∀ u, e_φ u ∈ unitCube m ↔ u ∈ unitCube m := fun u => by
      simp only [unitCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, hφ_apply]
      constructor <;> intro h i <;> have := h i <;> constructor <;> linarith
    have hinf_eq : ∀ u : Vec m, Finset.univ.inf' hne (e_φ u) = 1 - Finset.univ.sup' hne u := fun u => by
      apply le_antisymm
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne u
        rw [hi₀]
        have h1 : Finset.univ.inf' hne (e_φ u) ≤ e_φ u i₀ := Finset.inf'_le (e_φ u) (Finset.mem_univ i₀)
        rwa [hφ_apply] at h1
      · refine Finset.le_inf' hne (e_φ u) fun i _ => ?_
        have := Finset.le_sup' u (Finset.mem_univ i)
        rw [hφ_apply]; linarith
    have hch : (∫ u in unitCube m, Finset.univ.inf' hne u) =
        ∫ u in unitCube m, (1 - Finset.univ.sup' hne u) := by
      rw [← integral_indicator (unitCube_measurableSet m),
        ← integral_indicator (unitCube_measurableSet m),
        ← hmp.integral_comp' (g := (unitCube m).indicator (fun u => Finset.univ.inf' hne u))]
      congr 1; funext u
      by_cases hu : u ∈ unitCube m
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((hmem u).mpr hu), hinf_eq]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt (hmem u).mp hu)]
    rw [hch, integral_sub (integrableOn_const (by rw [unitCube_volume]; norm_num)) hint_sup,
      setIntegral_const, Measure.real, unitCube_volume, ENNReal.toReal_one, one_smul, hsup]
  have hdiff_int : IntegrableOn (fun u : Vec m => Finset.univ.sup' hne u - Finset.univ.inf' hne u)
      (unitCube m) volume := hint_sup.sub hint_inf
  have hrg : (∫ u in unitCube m, rangeGap hm u) =
      ∫ u in unitCube m, (1 - (Finset.univ.sup' hne u - Finset.univ.inf' hne u)) := rfl
  rw [hrg, integral_sub (integrableOn_const (by rw [unitCube_volume]; norm_num)) hdiff_int,
    integral_sub hint_sup hint_inf, setIntegral_const, Measure.real, unitCube_volume,
    ENNReal.toReal_one, one_smul, hsup, hinf]
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm0]; ring

/-- Mean of `(rangeGap hm)⁻¹` on `[0, 1]^m` is `m` (and it is integrable on `unitCube m`). -/
private theorem integral_unitCube_rangeGap_inv {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun u : Vec m => (rangeGap hm u)⁻¹) (unitCube m) volume ∧
      (∫ u in unitCube m, (rangeGap hm u)⁻¹) = (m : ℝ) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  by_cases hm1 : m = 1
  · subst hm1
    have h1 : ∀ u : Vec 1, (rangeGap hm u)⁻¹ = 1 := fun u => by
      have : Finset.univ.sup' hne u = u 0 := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun j _ => by fin_cases j; exact le_rfl
        · exact Finset.le_sup' u (Finset.mem_univ 0)
      have h2 : Finset.univ.inf' hne u = u 0 := by
        apply le_antisymm
        · exact Finset.inf'_le u (Finset.mem_univ 0)
        · exact Finset.le_inf' _ _ fun j _ => by fin_cases j; exact le_rfl
      simp [rangeGap]
    simp_rw [h1]
    refine ⟨integrableOn_const (by rw [unitCube_volume]; norm_num), ?_⟩
    rw [setIntegral_const, Measure.real, unitCube_volume, ENNReal.toReal_one, one_smul, Nat.cast_one]
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 2 := ⟨m - 2, by omega⟩
    let Pairs : Finset (Fin (m' + 2) × Fin (m' + 2)) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hPairs_card : Pairs.card = (m' + 2) * (m' + 1) := by
      have h1 : Pairs = Finset.univ.offDiag := by ext ⟨i, j⟩; simp [Pairs]
      rw [h1, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      zify [show m' + 2 ≤ (m' + 2) * (m' + 2) by nlinarith]
      ring
    let R : Fin (m' + 2) × Fin (m' + 2) → Set (Vec (m' + 2)) := fun p =>
      unitCube (m' + 2) ∩ {u | ∀ k : Fin (m' + 2), u p.1 ≤ u k ∧ u k ≤ u p.2}
    have hR_meas : ∀ p, MeasurableSet (R p) := fun p => by
      refine (unitCube_measurableSet (m' + 2)).inter ?_
      have : {u : Vec (m' + 2) | ∀ k : Fin (m' + 2), u p.1 ≤ u k ∧ u k ≤ u p.2} =
          ⋂ k : Fin (m' + 2), ({u | u p.1 ≤ u k} ∩ {u | u k ≤ u p.2}) := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun k =>
        (measurableSet_le (continuous_apply p.1).measurable (continuous_apply k).measurable).inter
        (measurableSet_le (continuous_apply k).measurable (continuous_apply p.2).measurable)
    have hR_cover : ∀ᵐ u ∂volume.restrict (unitCube (m' + 2)), u ∈ ⋃ p ∈ Pairs, R p := by
      have hnull_diag : volume (⋃ p ∈ Pairs, {u : Vec (m' + 2) | u p.1 = u p.2}) = 0 :=
        measure_biUnion_null_iff Pairs.countable_toSet |>.mpr fun p hp =>
          volume_eq_coord_zero (Finset.mem_filter.mp hp).2
      have hnot : ∀ᵐ u : Vec (m' + 2), ∀ p ∈ Pairs, u p.1 ≠ u p.2 := by
        have : ∀ᵐ u : Vec (m' + 2), u ∉ ⋃ p ∈ Pairs, {u : Vec (m' + 2) | u p.1 = u p.2} := by
          rw [ae_iff]
          have hset : {u : Vec (m' + 2) | ¬ u ∉ ⋃ p ∈ Pairs, {u : Vec (m' + 2) | u p.1 = u p.2}} =
              ⋃ p ∈ Pairs, {u : Vec (m' + 2) | u p.1 = u p.2} := by ext u; simp only [Set.mem_setOf_eq, not_not]
          rw [hset]; exact hnull_diag
        filter_upwards [this] with u hu p hp heq
        exact hu (Set.mem_biUnion hp heq)
      filter_upwards [ae_restrict_mem (unitCube_measurableSet (m' + 2)), ae_restrict_of_ae hnot] with u hu hne_u
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne u
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne u
      have hij : i ≠ j := by
        intro heq
        subst heq
        have hconst : ∀ k : Fin (m' + 2), u k = u i := fun k =>
          le_antisymm (hj ▸ Finset.le_sup' u (Finset.mem_univ k))
            (hi ▸ Finset.inf'_le u (Finset.mem_univ k))
        have h01 : (⟨0, by omega⟩ : Fin (m' + 2)) ≠ ⟨1, by omega⟩ := by intro h; simp at h
        exact hne_u (⟨0, by omega⟩, ⟨1, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩)
          ((hconst _).trans (hconst _).symm)
      exact Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        hu, fun k => ⟨hi ▸ Finset.inf'_le u (Finset.mem_univ k),
          hj ▸ Finset.le_sup' u (Finset.mem_univ k)⟩⟩
    have hR_disj : ∀ p q : Fin (m' + 2) × Fin (m' + 2), p ∈ Pairs → q ∈ Pairs → p ≠ q →
        volume (R p ∩ R q) = 0 := fun p q _ _ hpq => by
      by_cases h1 : p.1 ≠ q.1
      · exact measure_mono_null
          (fun u hu => le_antisymm (hu.1.2 q.1).1 (hu.2.2 p.1).1) (volume_eq_coord_zero h1)
      · push Not at h1
        have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
        exact measure_mono_null
          (fun u hu => le_antisymm (hu.2.2 p.2).2 (hu.1.2 q.2).2) (volume_eq_coord_zero h2)
    have hlint_each : ∀ p ∈ Pairs,
        (∫⁻ u in R p, ENNReal.ofReal (rangeGap hm u)⁻¹) = ENNReal.ofReal (1 / ((m' : ℝ) + 1)) := by
      intro ⟨i, j⟩ hp
      have hij : i ≠ j := (Finset.mem_filter.mp hp).2
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
      let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) => ℝ) i
      let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) j'
      let e : Vec (m' + 2) ≃ᵐ ℝ × ℝ × (Fin m' → ℝ) :=
        e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)
      have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) :=
        ((MeasurePreserving.id volume).prod
          (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) j')).comp
          (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 2) => ℝ) i)
      have hgap_R : ∀ u ∈ R (i, i.succAbove j'),
          rangeGap hm u = 1 - (u (i.succAbove j') - u i) := fun u hu => by
        have hsup : Finset.univ.sup' hne u = u (i.succAbove j') :=
          le_antisymm (Finset.sup'_le _ _ fun k _ => (hu.2 k).2) (Finset.le_sup' u (Finset.mem_univ _))
        have hinf : Finset.univ.inf' hne u = u i :=
          le_antisymm (Finset.inf'_le u (Finset.mem_univ _)) (Finset.le_inf' _ _ fun k _ => (hu.2 k).1)
        unfold rangeGap; rw [hsup, hinf]
      have hl1 : (∫⁻ u in R (i, i.succAbove j'), ENNReal.ofReal (rangeGap hm u)⁻¹) =
          ∫⁻ q : ℝ × ℝ × (Fin m' → ℝ),
            (e '' R (i, i.succAbove j')).indicator
              (fun q => ENNReal.ofReal (1 - (q.2.1 - q.1))⁻¹) q ∂volume.prod (volume.prod volume) := by
        rw [← lintegral_indicator (hR_meas _), ← hmp.lintegral_comp_emb e.measurableEmbedding]
        refine lintegral_congr fun u => ?_
        have heu : e u ∈ e '' R (i, i.succAbove j') ↔ u ∈ R (i, i.succAbove j') :=
          e.injective.mem_set_image
        by_cases hu : u ∈ R (i, i.succAbove j')
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (heu.mpr hu), hgap_R u hu]
          have h1 : (e u).1 = u i := rfl
          have h2 : (e u).2.1 = u (i.succAbove j') := rfl
          rw [h1, h2]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt heu.mp hu)]
      rw [hl1]
      have himg : e '' R (i, i.succAbove j') =
          {q : ℝ × ℝ × (Fin m' → ℝ) |
            0 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
            q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)} := by
        ext ⟨a, b, w⟩
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
        constructor
        · rintro ⟨u, ⟨hu_c, hu_b⟩, heq⟩
          have ha' : u i = a := congrArg Prod.fst heq
          have hb' : u (i.succAbove j') = b := congrArg (fun p => p.2.1) heq
          have hw' : ∀ k : Fin m', u (i.succAbove (j'.succAbove k)) = w k := fun k =>
            congrArg (fun p => p.2.2 k) heq
          refine ⟨ha' ▸ (hu_c i (Set.mem_univ _)).1,
            by rw [← ha', ← hb']; exact (hu_b (i.succAbove j')).1,
            hb' ▸ (hu_c (i.succAbove j') (Set.mem_univ _)).2, fun k => ?_⟩
          rw [← ha', ← hb', ← hw' k]
          exact hu_b _
        · rintro ⟨ha0, hab, hb1, hw⟩
          have h_i : e.symm (a, b, w) i = a := piFinSuccAbove_symm_same i a (e2.symm (b, w))
          have h_j : e.symm (a, b, w) (i.succAbove j') = b := by
            change e1.symm (a, e2.symm (b, w)) (i.succAbove j') = b
            rw [piFinSuccAbove_symm_succAbove]
            exact piFinSuccAbove_symm_same j' b w
          have h_w : ∀ k'' : Fin m', e.symm (a, b, w) (i.succAbove (j'.succAbove k'')) = w k'' := fun k'' => by
            change e1.symm (a, e2.symm (b, w)) (i.succAbove (j'.succAbove k'')) = w k''
            rw [piFinSuccAbove_symm_succAbove]
            exact piFinSuccAbove_symm_succAbove j' b w k''
          refine ⟨e.symm (a, b, w), ⟨?_, ?_⟩, e.apply_symm_apply _⟩
          · intro k _
            by_cases hki : k = i
            · subst hki; rw [h_i]; exact ⟨ha0, hab.trans hb1⟩
            · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
              by_cases hkj : k' = j'
              · subst hkj; rw [h_j]; exact ⟨ha0.trans hab, hb1⟩
              · obtain ⟨k'', rfl⟩ := Fin.exists_succAbove_eq hkj
                rw [h_w k'']; exact ⟨ha0.trans (hw k'').1, (hw k'').2.trans hb1⟩
          · intro k
            rw [h_i, h_j]
            by_cases hki : k = i
            · subst hki; rw [h_i]; exact ⟨le_rfl, hab⟩
            · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
              by_cases hkj : k' = j'
              · subst hkj; rw [h_j]; exact ⟨hab, le_rfl⟩
              · obtain ⟨k'', rfl⟩ := Fin.exists_succAbove_eq hkj
                rw [h_w k'']; exact hw k''
      rw [himg]
      have hset_m : MeasurableSet {q : ℝ × ℝ × (Fin m' → ℝ) |
          0 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
          q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)} := by
        change MeasurableSet ({q : ℝ × ℝ × (Fin m' → ℝ) | 0 ≤ q.1} ∩
          ({q | q.1 ≤ q.2.1} ∩ ({q | q.2.1 ≤ 1} ∩
            {q | q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)})))
        refine (measurableSet_le measurable_const measurable_fst).inter
          ((measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)).inter
          ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).inter ?_))
        have : {q : ℝ × ℝ × (Fin m' → ℝ) |
            q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)} =
            ⋂ k : Fin m', ({q : ℝ × ℝ × (Fin m' → ℝ) | q.1 ≤ q.2.2 k} ∩
              {q : ℝ × ℝ × (Fin m' → ℝ) | q.2.2 k ≤ q.2.1}) := by
          ext q; simp [Pi.le_def, forall_and]
        rw [this]
        exact MeasurableSet.iInter fun k =>
          (measurableSet_le (f := fun q : ℝ × ℝ × (Fin m' → ℝ) => q.1) (g := fun q => q.2.2 k)
            measurable_fst (by fun_prop)).inter
          (measurableSet_le (f := fun q : ℝ × ℝ × (Fin m' → ℝ) => q.2.2 k) (g := fun q => q.2.1)
            (by fun_prop) (by fun_prop))
      have hmeas_ind : Measurable (fun q : ℝ × ℝ × (Fin m' → ℝ) =>
          ({q : ℝ × ℝ × (Fin m' → ℝ) |
            0 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
            q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)}).indicator
            (fun q => ENNReal.ofReal (1 - (q.2.1 - q.1))⁻¹) q) :=
        (ENNReal.measurable_ofReal.comp ((measurable_const.sub
          ((measurable_fst.comp measurable_snd).sub measurable_fst)).inv)).indicator hset_m
      rw [lintegral_prod _ hmeas_ind.aemeasurable]
      have hinner_ab : ∀ a : ℝ,
          (∫⁻ p : ℝ × (Fin m' → ℝ),
            ({q : ℝ × ℝ × (Fin m' → ℝ) |
              0 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
              q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)}).indicator
              (fun q => ENNReal.ofReal (1 - (q.2.1 - q.1))⁻¹) (a, p) ∂volume.prod volume) =
          ∫⁻ b : ℝ, ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}).indicator
            (fun p => ENNReal.ofReal ((p.2 - p.1) ^ m' * (1 - (p.2 - p.1))⁻¹)) (a, b) := by
        intro a
        rw [lintegral_prod (f := fun p : ℝ × (Fin m' → ℝ) =>
          ({q : ℝ × ℝ × (Fin m' → ℝ) |
            0 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
            q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)}).indicator
            (fun q => ENNReal.ofReal (1 - (q.2.1 - q.1))⁻¹) (a, p))
          (hmeas_ind.comp (measurable_const.prodMk measurable_id)).aemeasurable]
        refine lintegral_congr fun b => ?_
        by_cases hab : 0 ≤ a ∧ a ≤ b ∧ b ≤ 1
        · rw [Set.indicator_of_mem (show (a, b) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} from hab)]
          have heq_w : (fun w : Fin m' → ℝ =>
              ({q : ℝ × ℝ × (Fin m' → ℝ) |
                0 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
                q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)}).indicator
                (fun q => ENNReal.ofReal (1 - (q.2.1 - q.1))⁻¹) (a, b, w)) =
              (Set.pi Set.univ (fun _ : Fin m' => Set.Icc a b)).indicator
                (fun _ => ENNReal.ofReal (1 - (b - a))⁻¹) := by
            funext w
            by_cases hw : w ∈ Set.pi Set.univ (fun _ : Fin m' => Set.Icc a b)
            · rw [Set.indicator_of_mem hw,
                Set.indicator_of_mem (show (a, b, w) ∈ {q : ℝ × ℝ × (Fin m' → ℝ) |
                  0 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
                  q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)} from ⟨hab.1, hab.2.1, hab.2.2, hw⟩)]
            · rw [Set.indicator_of_notMem hw,
                Set.indicator_of_notMem (show (a, b, w) ∉ {q : ℝ × ℝ × (Fin m' → ℝ) |
                  0 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
                  q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)} from fun h => hw h.2.2.2)]
          rw [heq_w, lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
            lintegral_const, Measure.restrict_apply_univ, MeasureTheory.volume_pi_pi]
          simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (sub_nonneg.mpr hab.2.1)]
          rw [mul_comm, ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hab.2.1) _)]
        · rw [Set.indicator_of_notMem (show (a, b) ∉ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} from hab)]
          have h0 : ∀ w : Fin m' → ℝ,
              ({q : ℝ × ℝ × (Fin m' → ℝ) |
                0 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
                q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)}).indicator
                (fun q => ENNReal.ofReal (1 - (q.2.1 - q.1))⁻¹) (a, b, w) = 0 := fun w =>
            Set.indicator_of_notMem (show (a, b, w) ∉ {q : ℝ × ℝ × (Fin m' → ℝ) |
              0 ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
              q.2.2 ∈ Set.pi Set.univ (fun _ => Set.Icc q.1 q.2.1)} from fun h => hab ⟨h.1, h.2.1, h.2.2.1⟩) _
          simp_rw [h0]
          simp
      simp_rw [hinner_ab]
      have hshear : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).skew_product (g := fun a r => a + r)
          (measurable_fst.add measurable_snd)
          (.of_forall fun a => (measurePreserving_add_left volume a).map_eq)
      have h2d_m : Measurable (fun p : ℝ × ℝ =>
          ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}).indicator
            (fun p => ENNReal.ofReal ((p.2 - p.1) ^ m' * (1 - (p.2 - p.1))⁻¹)) p) :=
        (ENNReal.measurable_ofReal.comp (((measurable_snd.sub measurable_fst).pow_const _).mul
          ((measurable_const.sub (measurable_snd.sub measurable_fst)).inv))).indicator
          ((measurableSet_le measurable_const measurable_fst).inter
            ((measurableSet_le measurable_fst measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const)))
      rw [← lintegral_prod _ h2d_m.aemeasurable, ← hshear.lintegral_comp h2d_m]
      rw [lintegral_prod_symm (f := fun p : ℝ × ℝ =>
        ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}).indicator
          (fun p => ENNReal.ofReal ((p.2 - p.1) ^ m' * (1 - (p.2 - p.1))⁻¹)) (p.1, p.1 + p.2))
        (h2d_m.comp hshear.measurable).aemeasurable]
      have houter : ∀ r : ℝ,
          (∫⁻ a : ℝ, ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}).indicator
            (fun p => ENNReal.ofReal ((p.2 - p.1) ^ m' * (1 - (p.2 - p.1))⁻¹)) (a, a + r)) =
          if r ∈ Set.Ioo (0 : ℝ) 1 then ENNReal.ofReal (r ^ m')
          else if r = 0 then ENNReal.ofReal ((0 : ℝ) ^ m')
          else 0 := by
        intro r
        by_cases hr1 : r ∈ Set.Ioo (0 : ℝ) 1
        · rw [if_pos hr1]
          have heq_a : (fun a : ℝ => ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}).indicator
              (fun p => ENNReal.ofReal ((p.2 - p.1) ^ m' * (1 - (p.2 - p.1))⁻¹)) (a, a + r)) =
              (Set.Icc (0 : ℝ) (1 - r)).indicator (fun _ => ENNReal.ofReal (r ^ m' * (1 - r)⁻¹)) := by
            funext a
            have hiff : (0 ≤ a ∧ a ≤ a + r ∧ a + r ≤ 1) ↔ a ∈ Set.Icc (0 : ℝ) (1 - r) :=
              ⟨fun h => ⟨h.1, by linarith⟩, fun h => ⟨h.1, by linarith [hr1.1], by linarith [h.2]⟩⟩
            by_cases ha : a ∈ Set.Icc (0 : ℝ) (1 - r)
            · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hiff.mpr ha)]
              simp [add_sub_cancel_left]
            · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (mt hiff.mp ha)]
          have hnn_term : 0 ≤ r ^ m' * (1 - r)⁻¹ :=
            mul_nonneg (pow_nonneg hr1.1.le _) (inv_nonneg.mpr (by linarith [hr1.2]))
          rw [heq_a, lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
            Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hnn_term]
          congr 1
          have h1r : 1 - r ≠ 0 := by linarith [hr1.2]
          field_simp [h1r]
        · rw [if_neg hr1]
          by_cases hr0 : r = 0
          · subst hr0
            rw [if_pos rfl]
            have heq_a : (fun a : ℝ => ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}).indicator
                (fun p => ENNReal.ofReal ((p.2 - p.1) ^ m' * (1 - (p.2 - p.1))⁻¹)) (a, a + 0)) =
                (Set.Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ((0 : ℝ) ^ m')) := by
              funext a
              by_cases ha : a ∈ Set.Icc (0 : ℝ) 1
              · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (show (a, a + 0) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} from
                  ⟨ha.1, by linarith, by linarith [ha.2]⟩)]
                simp
              · rw [Set.indicator_of_notMem ha,
                  Set.indicator_of_notMem (show (a, a + 0) ∉ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} from
                    fun h => ha ⟨h.1, by linarith [h.2.2]⟩)]
            rw [heq_a, lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
              Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
          · rw [if_neg hr0]
            have h0 : ∀ᵐ a : ℝ, ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}).indicator
                (fun p => ENNReal.ofReal ((p.2 - p.1) ^ m' * (1 - (p.2 - p.1))⁻¹)) (a, a + r) = 0 := by
              rcases lt_or_gt_of_ne hr0 with hlt | hgt
              · exact .of_forall fun a => Set.indicator_of_notMem
                  (show (a, a + r) ∉ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} from fun h => by linarith [h.2.1]) _
              · have hr_ge1 : 1 ≤ r := by
                  by_contra hlt1; exact hr1 ⟨hgt, not_le.mp hlt1⟩
                have hne0 : ∀ᵐ a : ℝ, a ≠ 0 := by rw [ae_iff]; simp
                filter_upwards [hne0] with a ha0
                exact Set.indicator_of_notMem
                  (show (a, a + r) ∉ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} from fun h => by
                    have : a = 0 := by linarith [h.1, h.2.2]
                    exact ha0 this) _
            exact lintegral_eq_zero_iff (by fun_prop) |>.mpr h0
      simp_rw [houter]
      have hae_r : (fun r : ℝ =>
          if r ∈ Set.Ioo (0 : ℝ) 1 then ENNReal.ofReal (r ^ m')
          else if r = 0 then ENNReal.ofReal ((0 : ℝ) ^ m')
          else 0) =ᵐ[volume]
          (Set.Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ m')) := by
        have hne0 : ∀ᵐ r : ℝ, r ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne0] with r hr0
        by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
        · simp [hr]
        · simp [hr, hr0]
      rw [lintegral_congr_ae hae_r, lintegral_indicator measurableSet_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal
          ((continuous_pow m').continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => pow_nonneg hr.1.le _),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      congr 1; norm_num
    have hlint_total : (∫⁻ u in unitCube (m' + 2), ENNReal.ofReal (rangeGap hm u)⁻¹) =
        ENNReal.ofReal ((m' + 2 : ℕ) : ℝ) := by
      have hfin : ∀ S : Finset (Fin (m' + 2) × Fin (m' + 2)), S ⊆ Pairs →
          (∫⁻ u in (⋃ p ∈ S, R p), ENNReal.ofReal (rangeGap hm u)⁻¹) =
            ∑ p ∈ S, ∫⁻ u in R p, ENNReal.ofReal (rangeGap hm u)⁻¹ := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
            ← ih (Finset.subset_insert a S |>.trans hS)]
          have hdisj_ae : AEDisjoint volume (R a) (⋃ p ∈ S, R p) := by
            rw [AEDisjoint, Set.inter_iUnion₂]
            exact measure_biUnion_null_iff S.countable_toSet |>.mpr fun p hp =>
              hR_disj a p (hS (Finset.mem_insert_self a S))
                (hS (Finset.mem_insert_of_mem hp)) (fun heq => ha (heq ▸ hp))
          rw [Measure.restrict_union₀ hdisj_ae
            (MeasurableSet.biUnion S.countable_toSet fun p _ => hR_meas p).nullMeasurableSet,
            lintegral_add_measure]
      have hcov_eq : (∫⁻ u in unitCube (m' + 2), ENNReal.ofReal (rangeGap hm u)⁻¹) =
          ∫⁻ u in (⋃ p ∈ Pairs, R p), ENNReal.ofReal (rangeGap hm u)⁻¹ := by
        have hsub : (⋃ p ∈ Pairs, R p) ⊆ unitCube (m' + 2) := Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
        have hmeas_u : MeasurableSet (⋃ p ∈ Pairs, R p) :=
          MeasurableSet.biUnion Pairs.countable_toSet fun p _ => hR_meas p
        rw [← lintegral_indicator (unitCube_measurableSet (m' + 2)), ← lintegral_indicator hmeas_u]
        refine lintegral_congr_ae ?_
        have h1 : ∀ᵐ u : Vec (m' + 2), u ∈ unitCube (m' + 2) → u ∈ ⋃ p ∈ Pairs, R p :=
          (ae_restrict_iff' (unitCube_measurableSet (m' + 2))).mp hR_cover
        filter_upwards [h1] with u hu
        by_cases huc : u ∈ unitCube (m' + 2)
        · rw [Set.indicator_of_mem huc, Set.indicator_of_mem (hu huc)]
        · rw [Set.indicator_of_notMem huc, Set.indicator_of_notMem (fun h => huc (hsub h))]
      rw [hcov_eq, hfin Pairs Finset.Subset.rfl]
      have hsum_val : (∑ p ∈ Pairs, ∫⁻ u in R p, ENNReal.ofReal (rangeGap hm u)⁻¹) =
          ∑ _p ∈ Pairs, ENNReal.ofReal (1 / ((m' : ℝ) + 1)) :=
        Finset.sum_congr rfl fun p hp => hlint_each p hp
      rw [hsum_val, Finset.sum_const, hPairs_card, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hm1_ne : (m' : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hm1_ne]
    have hnn : ∀ u ∈ unitCube (m' + 2), 0 ≤ (rangeGap hm u)⁻¹ := fun u hu => by
      apply inv_nonneg.mpr
      unfold rangeGap
      have hsup : Finset.univ.sup' hne u ≤ 1 := Finset.sup'_le _ _ fun i _ => (hu i (Set.mem_univ _)).2
      have hinf : 0 ≤ Finset.univ.inf' hne u := Finset.le_inf' _ _ fun i _ => (hu i (Set.mem_univ _)).1
      linarith
    have hint : IntegrableOn (fun u : Vec (m' + 2) => (rangeGap hm u)⁻¹) (unitCube (m' + 2)) volume := by
      refine ⟨((rangeGap_continuous hm).measurable.inv).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have h1 : (∫⁻ u in unitCube (m' + 2), ‖(rangeGap hm u)⁻¹‖ₑ) =
          ∫⁻ u in unitCube (m' + 2), ENNReal.ofReal (rangeGap hm u)⁻¹ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (unitCube_measurableSet (m' + 2))] with u hu
        rw [Real.eNorm_eq_ofReal (hnn u hu)]
      rw [h1, hlint_total]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem (unitCube_measurableSet (m' + 2)) hnn)] at hlint_total
    exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg (unitCube_measurableSet (m' + 2)) hnn)
      (Nat.cast_nonneg _)).mp hlint_total

end CubeChordMoments

/-! ## Section 4: Single-Block Diagonal Construction on `Vec m` (`m ≥ 1`) -/

section SingleBlock

/-- Householder orthogonal matrix whose last row is a given unit vector `v` (`Qᵀ e_{n-1} = v`). -/
private theorem exists_orth_last_row_disp {n : ℕ} (hn : 1 ≤ n) (v : Vec n) (hv : euclidNorm v = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsOrthogonalMatrix Q ∧
      Q.transpose.mulVec (Pi.single ⟨n - 1, by omega⟩ 1) = v := by
  let idx : Fin n := ⟨n - 1, by omega⟩
  let e : Vec n := Pi.single idx 1
  have hv2 : euclidNormSq v = 1 := by rw [← euclidNorm_sq, hv, one_pow]
  have he2 : euclidNormSq e = 1 := by
    simp only [euclidNormSq, e]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ idx) h
  by_cases hve : v = e
  · refine ⟨1, by simp [IsOrthogonalMatrix], ?_⟩
    rw [Matrix.transpose_one, Matrix.one_mulVec, hve]
  · let w : Vec n := v - e
    have hw_sq : euclidNormSq w = 2 * (1 - dot v e) := by
      have h1 : euclidNormSq w = euclidNormSq v - 2 * dot v e + euclidNormSq e := by
        simp only [w, euclidNormSq, dot, Pi.sub_apply, sub_sq, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum]
        have hmid : (∑ i : Fin n, 2 * v i * e i) = ∑ i : Fin n, 2 * (v i * e i) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hmid]
      linarith [h1, hv2, he2]
    have hw_pos : 0 < euclidNormSq w := by
      have hne : ∃ i, w i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hve; funext i; exact sub_eq_zero.mp (hall i)
      obtain ⟨i, hi⟩ := hne
      calc 0 < (w i) ^ 2 := sq_pos_of_ne_zero hi
        _ ≤ ∑ j : Fin n, (w j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    have hwe : dot w e = -(1 - dot v e) := by
      have : dot w e = dot v e - dot e e := dot_sub_left v e e
      rw [dot_self, he2] at this
      linarith
    let c : ℝ := 2 / euclidNormSq w
    let Q : Matrix (Fin n) (Fin n) ℝ :=
      1 - Matrix.of fun i j => c * (w i * w j)
    have hQsymm : Q.transpose = Q := by
      ext i j
      simp only [Q, Matrix.sub_apply, Matrix.one_apply,
        Matrix.transpose_apply, Matrix.of_apply, mul_comm (w j) (w i)]
      by_cases h : i = j <;> simp [h, eq_comm]
    refine ⟨Q, ?_, ?_⟩
    · rw [IsOrthogonalMatrix, hQsymm]
      ext i j
      simp only [Matrix.mul_apply, Q, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      have hsum : (∑ k : Fin n,
          ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
          ((if k = j then (1 : ℝ) else 0) - c * (w k * w j))) =
          (if i = j then (1 : ℝ) else 0) - 2 * c * (w i * w j) +
            c ^ 2 * (w i * w j) * euclidNormSq w := by
        have hstep : ∀ k : Fin n,
            ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
            ((if k = j then (1 : ℝ) else 0) - c * (w k * w j)) =
            (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
            (if i = k then c * (w k * w j) else 0) -
            (if k = j then c * (w i * w k) else 0) +
            c ^ 2 * (w i * w j) * (w k) ^ 2 := fun k => by
          by_cases hik : i = k <;> by_cases hkj : k = j
          · simp [hik, hkj]; ring
          · simp [hik, hkj]; ring
          · subst hkj; simp [hik]; ring
          · simp [hik, hkj]; ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [Finset.sum_ite_eq Finset.univ i, Finset.sum_ite_eq Finset.univ i,
          Finset.sum_ite_eq' Finset.univ j, ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte, euclidNormSq]
        ring
      rw [hsum]
      have hc : c ^ 2 * euclidNormSq w = 2 * c := by
        dsimp [c]; field_simp [hw_pos.ne']
      have hcancel : -2 * c * (w i * w j) + c ^ 2 * (w i * w j) * euclidNormSq w = 0 := by
        have := congrArg (fun t => t * (w i * w j)) hc
        linarith
      linarith
    · rw [hQsymm]
      funext i
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      have hsum : (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) =
          e i - c * w i * dot w e := by
        have hstep : ∀ j : Fin n,
            ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j =
            (if i = j then e j else 0) - (c * w i) * (w j * e j) := fun j => by
          by_cases hij : i = j <;> simp [hij] <;> ring
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i, ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte, dot]
      change (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) = v i
      rw [hsum]
      have hce : c * dot w e = -1 := by
        dsimp [c]
        rw [hw_sq, hwe]
        have hne : 1 - dot v e ≠ 0 := by linarith
        field_simp [hne]
      have : e i - c * w i * dot w e = e i - (c * dot w e) * w i := by ring
      rw [this, hce]
      simp [w]

/-- Geometry of a rotated variance-one cube block of dimension `d + 1` with unit diagonal in the
last coordinate. -/
private structure Blk (d : ℕ) where
  Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  hQ : IsOrthogonalMatrix Q
  hQlast : Q.transpose.mulVec (Pi.single (M := fun _ : Fin (d + 1) => ℝ) ⟨d, by omega⟩ 1) =
    fun _ => (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹

namespace Blk

private def lastIdx {d : ℕ} : Fin (d + 1) := ⟨d, by omega⟩

private def eLast {d : ℕ} : Vec (d + 1) := Pi.single (M := fun _ : Fin (d + 1) => ℝ) (lastIdx (d := d)) 1

private def eDiag {d : ℕ} : Vec (d + 1) := fun _ => (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹

private def cVol {d : ℕ} : ℝ := (2 * Real.sqrt 3)⁻¹ ^ (d + 1)

private theorem hne {d : ℕ} : (Finset.univ : Finset (Fin (d + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩

private def f {d : ℕ} (B : Blk d) : Vec (d + 1) → ℝ := rotateDensity B.Q (isoCubeDensity (d + 1))

private def u {d : ℕ} (B : Blk d) (y : Vec d) : Vec (d + 1) := B.Q.transpose.mulVec (coordJoin y (0 : Vec 1))

private def L {d : ℕ} (B : Blk d) (y : Vec d) : ℝ :=
  Real.sqrt ((d + 1 : ℕ) : ℝ) * (-Real.sqrt 3 - Finset.univ.inf' (hne (d := d)) ((u B) y))

private def U {d : ℕ} (B : Blk d) (y : Vec d) : ℝ :=
  Real.sqrt ((d + 1 : ℕ) : ℝ) * (Real.sqrt 3 - Finset.univ.sup' (hne (d := d)) ((u B) y))

private def ℓ {d : ℕ} (B : Blk d) (y : Vec d) : ℝ := (U B) y - (L B) y

private def c {d : ℕ} (B : Blk d) (y : Vec d) : ℝ := ((L B) y + (U B) y) / 2

private def g0 {d : ℕ} (B : Blk d) (a : ℝ) (x : Vec (d + 1)) : ℝ :=
  let p := coordSplit d 1 x
  cVol (d := d) * (2 * a)⁻¹ * max 0 (min a (p.2 0 - (L B) p.1) - max (-a) (p.2 0 - (U B) p.1))

private def Φ0 {d : ℕ} (B : Blk d) (a : ℝ) (x : Vec (d + 1)) : Vec (d + 1) :=
  let p := coordSplit d 1 x
  if 0 < (ℓ B) p.1 then coordJoin p.1 (fun _ => (c B) p.1 + trapMap ((ℓ B) p.1) a (p.2 0 - (c B) p.1)) else x

private def sp1 {d : ℕ} : Vec (d + 1) ≃ᵐ Vec d × ℝ :=
  (LogConcaveEntropy278.split d 1).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Vec d)) (MeasurableEquiv.funUnique (Fin 1) ℝ))

private def scaleCube {d : ℕ} : Vec (d + 1) ≃ₗ[ℝ] Vec (d + 1) :=
  LinearEquiv.smulOfNeZero ℝ (Vec (d + 1)) (2 * Real.sqrt 3) (by positivity)

private def Acube {d : ℕ} (B : Blk d) : Vec (d + 1) ≃ₗ[ℝ] Vec (d + 1) :=
  (scaleCube (d := d)).trans (IsOrthogonalMatrix.toLinearEquiv B.hQ)

private def bcube {d : ℕ} (B : Blk d) : Vec (d + 1) := B.Q.mulVec (fun _ => -Real.sqrt 3)

private theorem exists_blk (d : ℕ) : Nonempty (Blk d) := by
  have hm_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have he_norm : euclidNorm (eDiag (d := d)) = 1 := by
    rw [euclidNorm, euclidNormSq]
    simp only [eDiag, inv_pow, Real.sq_sqrt hm_pos.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne', Real.sqrt_one]
  obtain ⟨Q, hQ, hQl⟩ := exists_orth_last_row_disp (by omega : 1 ≤ d + 1) (eDiag (d := d)) he_norm
  have hlast : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ := by ext; simp
  rw [hlast] at hQl
  exact ⟨⟨Q, hQ, hQl⟩⟩

private theorem f_iso {d : ℕ} (B : Blk d) : IsotropicLogConcave (f B) :=
  IsOrthogonalMatrix.rotateDensity_isotropic B.hQ (isoCubeDensity_isotropic (d + 1))

private theorem sp1_mp {d : ℕ} : MeasurePreserving (sp1 (d := d)) volume (volume.prod volume) :=
  ((MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)).comp
    (LogConcaveEntropy278.split_preserving d 1)

private theorem sp1_symm_eq {d : ℕ} (y : Vec d) (t : ℝ) :
    (sp1 (d := d)).symm (y, t) = coordJoin y (fun _ => t) := by
  apply (sp1 (d := d)).injective
  rw [(sp1 (d := d)).apply_symm_apply]
  have h1 : (LogConcaveEntropy278.split d 1) (coordJoin y (fun _ => t)) = (y, fun _ => t) :=
    coordSplit_coordJoin y (fun _ => t)
  apply Prod.ext
  · change y = (LogConcaveEntropy278.split d 1 (coordJoin y (fun _ => t))).1; rw [h1]
  · change t = (LogConcaveEntropy278.split d 1 (coordJoin y (fun _ => t))).2 0; rw [h1]

private theorem u_lin {d : ℕ} (B : Blk d) (y₁ y₂ : Vec d) (α β : ℝ) :
    (u B) (α • y₁ + β • y₂) = α • (u B) y₁ + β • (u B) y₂ := by
  dsimp only [u]
  have hjoin : coordJoin (α • y₁ + β • y₂) (0 : Vec 1) =
      α • coordJoin y₁ (0 : Vec 1) + β • coordJoin y₂ (0 : Vec 1) := by
    funext i
    refine Fin.addCases (fun c => ?_) (fun c => ?_) i
    · simp [coordJoin, Fin.append_left]
    · simp [coordJoin, Fin.append_right]
  rw [hjoin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

private theorem u_cont {d : ℕ} (B : Blk d) : Continuous (u B) := by
  have hjoin_cont : Continuous (fun y : Vec d => coordJoin y (0 : Vec 1)) := by
    refine continuous_pi fun i => Fin.addCases (fun c => ?_) (fun c => ?_) i
    · simp only [coordJoin, Fin.append_left]; exact continuous_apply c
    · simp only [coordJoin, Fin.append_right]; exact continuous_const
  exact B.Q.transpose.mulVecLin.continuous_of_finiteDimensional.comp hjoin_cont

private theorem L_cont {d : ℕ} (B : Blk d) : Continuous (L B) :=
  continuous_const.mul (continuous_const.sub ((continuous_finset_inf' Finset.univ hne).comp (u_cont B)))

private theorem U_cont {d : ℕ} (B : Blk d) : Continuous (U B) :=
  continuous_const.mul (continuous_const.sub ((continuous_finset_sup' Finset.univ hne).comp (u_cont B)))

private theorem ℓ_cont {d : ℕ} (B : Blk d) : Continuous (ℓ B) := (U_cont B).sub (L_cont B)

private theorem c_cont {d : ℕ} (B : Blk d) : Continuous (c B) := ((L_cont B).add (U_cont B)).div_const 2

private theorem coord_split_vec {d : ℕ} (B : Blk d) (y : Vec d) (t : ℝ) :
    B.Q.transpose.mulVec (coordJoin y (fun _ => t)) = (u B) y + t • eDiag (d := d) := by
  have hjoin : coordJoin y (fun _ => t) = coordJoin y (0 : Vec 1) + t • eLast (d := d) := by
    funext i
    refine Fin.addCases (fun c => ?_) (fun c => ?_) i
    · have hne_i : Fin.castAdd 1 c ≠ lastIdx (d := d) := by
        intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
      simp [coordJoin, Fin.append_left, eLast, hne_i]
    · fin_cases c
      have heq_i : Fin.natAdd d (⟨0, Nat.zero_lt_one⟩ : Fin 1) = lastIdx (d := d) := by ext; simp [lastIdx]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordJoin, Fin.append_right,
        Pi.zero_apply, zero_add, eLast]
      rw [heq_i, Pi.single_eq_same, mul_one]
  rw [hjoin, Matrix.mulVec_add, Matrix.mulVec_smul, eLast, lastIdx, B.hQlast]
  rfl

private theorem fiber_mem {d : ℕ} (B : Blk d) (y : Vec d) (t : ℝ) :
    B.Q.transpose.mulVec (coordJoin y (fun _ => t)) ∈ isoCube (d + 1) ↔
      (L B) y ≤ t ∧ t ≤ (U B) y := by
  have hsqrtm_pos : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [(coord_split_vec B) y t, isoCube, Set.mem_pi]
  simp only [Set.mem_univ, true_implies, Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eDiag]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne ((u B) y)
      dsimp only [L]; rw [hj₀]
      have hmul := mul_le_mul_of_nonneg_left (h j₀).1 hsqrtm_pos.le
      rw [mul_add, ← mul_assoc, mul_comm (Real.sqrt _) t, mul_assoc,
        mul_inv_cancel₀ hsqrtm_pos.ne', mul_one] at hmul
      linarith
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne ((u B) y)
      dsimp only [U]; rw [hj₀]
      have hmul := mul_le_mul_of_nonneg_left (h j₀).2 hsqrtm_pos.le
      rw [mul_add, ← mul_assoc, mul_comm (Real.sqrt _) t, mul_assoc,
        mul_inv_cancel₀ hsqrtm_pos.ne', mul_one] at hmul
      linarith
  · rintro ⟨hL, hU⟩ j
    have hinf : Finset.univ.inf' hne ((u B) y) ≤ (u B) y j := Finset.inf'_le ((u B) y) (Finset.mem_univ j)
    have hsup : (u B) y j ≤ Finset.univ.sup' hne ((u B) y) := Finset.le_sup' ((u B) y) (Finset.mem_univ j)
    dsimp only [L, U] at hL hU
    have h1 : -Real.sqrt 3 ≤ (u B) y j + t * (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ := by
      have hstep := mul_le_mul_of_nonneg_right
        (show Real.sqrt ((d + 1 : ℕ) : ℝ) * (-Real.sqrt 3 - (u B) y j) ≤ t by nlinarith)
        (inv_pos.mpr hsqrtm_pos).le
      rw [mul_comm (Real.sqrt _), mul_assoc, mul_inv_cancel₀ hsqrtm_pos.ne', mul_one] at hstep
      linarith
    have h2 : (u B) y j + t * (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ ≤ Real.sqrt 3 := by
      have hstep := mul_le_mul_of_nonneg_right
        (show t ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) * (Real.sqrt 3 - (u B) y j) by nlinarith)
        (inv_pos.mpr hsqrtm_pos).le
      rw [mul_comm (Real.sqrt _), mul_assoc, mul_inv_cancel₀ hsqrtm_pos.ne', mul_one] at hstep
      linarith
    exact ⟨h1, h2⟩

private theorem f_fiber {d : ℕ} (B : Blk d) (y : Vec d) (t : ℝ) :
    (f B) (coordJoin y (fun _ => t)) = (Set.Icc ((L B) y) ((U B) y)).indicator (fun _ => cVol (d := d)) t := by
  dsimp only [f, rotateDensity, isoCubeDensity, cVol]
  by_cases h : t ∈ Set.Icc ((L B) y) ((U B) y)
  · rw [Set.indicator_of_mem h, if_pos (((fiber_mem B) y t).mpr h)]
  · rw [Set.indicator_of_notMem h, if_neg (mt ((fiber_mem B) y t).mp h)]

private theorem g0_fiber {d : ℕ} (B : Blk d) {a : ℝ} (ha : 0 < a) (y : Vec d) (t : ℝ) :
    (g0 B) a (coordJoin y (fun _ => t)) =
      if 0 < (ℓ B) y then (cVol (d := d) * (ℓ B) y) * trapDens ((ℓ B) y) a (t - (c B) y) else 0 := by
  dsimp only [g0]
  rw [coordSplit_coordJoin]
  have hL : t - (L B) y = (t - (c B) y) + (ℓ B) y / 2 := by dsimp [c, ℓ]; ring
  have hU : t - (U B) y = (t - (c B) y) - (ℓ B) y / 2 := by dsimp [c, ℓ]; ring
  split_ifs with hℓ
  · unfold trapDens; rw [hL, hU]; field_simp [hℓ.ne', ha.ne']
  · push Not at hℓ
    have hnp : min a (t - (L B) y) - max (-a) (t - (U B) y) ≤ 0 := by
      have h1 : min a (t - (L B) y) ≤ t - (L B) y := min_le_right _ _
      have h2 : t - (U B) y ≤ max (-a) (t - (U B) y) := le_max_right _ _
      dsimp only [ℓ] at hℓ
      linarith
    rw [max_eq_left hnp, mul_zero]

private theorem g0_conv {d : ℕ} (B : Blk d) {a : ℝ} (ha : 0 < a) (x : Vec (d + 1)) :
    (g0 B) a x = (2 * a)⁻¹ * ∫ w in Set.Icc (-a) a, (f B) (x - w • eLast (d := d)) := by
  set y := (coordSplit d 1 x).1
  set t := (coordSplit d 1 x).2 0
  have hx_eq : x = coordJoin y (fun _ => t) := by
    have h1 : (coordSplit d 1 x).2 = fun _ : Fin 1 => t := by funext i; fin_cases i; rfl
    rw [← coordJoin_coordSplit (d := d) (k := 1) x, h1]
  have hshift : ∀ w : ℝ, x - w • eLast (d := d) = coordJoin y (fun _ => t - w) := fun w => by
    rw [hx_eq]
    funext i
    refine Fin.addCases (fun c => ?_) (fun c => ?_) i
    · have hne_i : Fin.castAdd 1 c ≠ lastIdx (d := d) := by
        intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
      simp [coordJoin, Fin.append_left, eLast, hne_i]
    · fin_cases c
      have heq_i : Fin.natAdd d (⟨0, Nat.zero_lt_one⟩ : Fin 1) = lastIdx (d := d) := by ext; simp [lastIdx]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordJoin, Fin.append_right, eLast]
      rw [heq_i, Pi.single_eq_same, mul_one]
  have hfn : (fun w : ℝ => (f B) (x - w • eLast (d := d))) =
      (Set.Icc (t - (U B) y) (t - (L B) y)).indicator (fun _ => cVol (d := d)) := by
    funext w
    rw [hshift w, (f_fiber B)]
    have hiff : t - w ∈ Set.Icc ((L B) y) ((U B) y) ↔ w ∈ Set.Icc (t - (U B) y) (t - (L B) y) := by
      simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hw : w ∈ Set.Icc (t - (U B) y) (t - (L B) y)
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hiff.mpr hw)]
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hiff.mp hw)]
  rw [hfn, setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real]
  have hinter : Set.Icc (-a) a ∩ Set.Icc (t - (U B) y) (t - (L B) y) =
      Set.Icc (max (-a) (t - (U B) y)) (min a (t - (L B) y)) := Set.Icc_inter_Icc
  rw [hinter, Real.volume_Icc]
  by_cases hle : max (-a) (t - (U B) y) ≤ min a (t - (L B) y)
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    dsimp only [g0, y, t]
    rw [max_eq_right (sub_nonneg.mpr hle)]; ring
  · push Not at hle
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.toReal_zero, zero_mul, mul_zero]
    dsimp only [g0, y, t]
    rw [max_eq_left (by linarith), mul_zero]

private theorem g0_cont {d : ℕ} (B : Blk d) (a : ℝ) : Continuous ((g0 B) a) := by
  have hsp : Continuous (coordSplit d 1) := by
    refine Continuous.prodMk ?_ ?_ <;> exact continuous_pi fun i => continuous_apply _
  have hy_c : Continuous (fun x : Vec (d + 1) => (coordSplit d 1 x).1) := continuous_fst.comp hsp
  have ht_c : Continuous (fun x : Vec (d + 1) => (coordSplit d 1 x).2 0) :=
    (continuous_apply 0).comp (continuous_snd.comp hsp)
  exact continuous_const.mul (continuous_const.max
    ((continuous_const.min (ht_c.sub ((L_cont B).comp hy_c))).sub
      (continuous_const.max (ht_c.sub ((U_cont B).comp hy_c)))))

private theorem conv_fubini {d : ℕ} (B : Blk d) {a : ℝ} (ha : 0 < a) (φ : Vec (d + 1) → ℝ)
    (hprod_int : Integrable (fun p : ℝ × Vec (d + 1) =>
      (Set.Icc (-a) a).indicator (fun w => φ p.2 * (f B) (p.2 - w • eLast (d := d))) p.1)
      (volume.prod volume)) :
    (∫ x : Vec (d + 1), φ x * (g0 B) a x) =
      (2 * a)⁻¹ * ∫ w in Set.Icc (-a) a, ∫ x : Vec (d + 1), φ (x + w • eLast (d := d)) * (f B) x := by
  have hfn : (fun x : Vec (d + 1) => φ x * (g0 B) a x) =
      fun x => (2 * a)⁻¹ * ∫ w : ℝ, (Set.Icc (-a) a).indicator
        (fun w => φ x * (f B) (x - w • eLast (d := d))) w := by
    funext x
    rw [(g0_conv B) ha x, ← mul_assoc, mul_comm (φ x), mul_assoc, ← integral_const_mul,
      ← integral_indicator measurableSet_Icc]
  rw [hfn, integral_const_mul, ← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
  congr 1
  rw [← integral_indicator measurableSet_Icc]
  congr 1; funext w
  by_cases hw : w ∈ Set.Icc (-a) a
  · rw [Set.indicator_of_mem hw]
    have h1 : (fun x : Vec (d + 1) => (Set.Icc (-a) a).indicator
        (fun w => φ x * (f B) (x - w • eLast (d := d))) w) =
        fun x => φ x * (f B) (x - w • eLast (d := d)) := by
      funext x; rw [Set.indicator_of_mem hw]
    rw [h1, ← integral_add_right_eq_self (fun x => φ x * (f B) (x - w • eLast (d := d)))
      (w • eLast (d := d))]
    congr 1; funext x; rw [add_sub_cancel_right]
  · rw [Set.indicator_of_notMem hw]
    have h0 : ∀ x : Vec (d + 1), (Set.Icc (-a) a).indicator
        (fun w => φ x * (f B) (x - w • eLast (d := d))) w = 0 := fun x => Set.indicator_of_notMem hw _
    simp_rw [h0]; simp

private theorem shear_mp {d : ℕ} :
    MeasurePreserving (fun p : ℝ × Vec (d + 1) => (p.1, p.2 - p.1 • eLast (d := d)))
      (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id volume).skew_product (g := fun w x => x - w • eLast (d := d))
    (measurable_snd.sub (measurable_fst.smul measurable_const))
    (.of_forall fun w => (measurePreserving_sub_right volume (w • eLast (d := d))).map_eq)

private theorem log_concave_two {x y α β : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    α * Real.log x + β * Real.log y ≤ Real.log (α * x + β * y) := by
  have hxy : 0 < α * x + β * y := by
    rcases hα.eq_or_lt with rfl | hαp
    · rw [zero_add] at hab; rw [hab]; linarith
    · nlinarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hxy)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hxy)
  rw [Real.log_div hx.ne' hxy.ne'] at h1
  rw [Real.log_div hy.ne' hxy.ne'] at h2
  have hcomb : α * (x / (α * x + β * y) - 1) + β * (y / (α * x + β * y) - 1) = 0 := by
    field_simp [hxy.ne']; nlinarith [hab]
  have h1' := mul_le_mul_of_nonneg_left h1 hα
  have h2' := mul_le_mul_of_nonneg_left h2 hβ
  have hlogsum : α * Real.log (α * x + β * y) + β * Real.log (α * x + β * y) =
      Real.log (α * x + β * y) := by rw [← add_mul, hab, one_mul]
  linarith

private theorem g0_logConcave {d : ℕ} (B : Blk d) {a : ℝ} (ha : 0 < a) : LogConcaveDensity ((g0 B) a) := by
  have hf_law := (f_iso B).logLaw.law
  have hsqrtm_pos : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hmass : (∫ x : Vec (d + 1), (g0 B) a x) = 1 := by
    have hprod_int : Integrable (fun p : ℝ × Vec (d + 1) =>
        (Set.Icc (-a) a).indicator (fun w => (1 : ℝ) * (f B) (p.2 - w • eLast (d := d))) p.1)
        (volume.prod volume) := by
      have hbase : Integrable (fun p : ℝ × Vec (d + 1) =>
          (Set.Icc (-a) a).indicator (fun _ => (1 : ℝ)) p.1 * (f B) p.2) (volume.prod volume) :=
        ((integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
          measurableSet_Icc).mul_prod hf_law.integrable
      refine ((shear_mp (d := d)).integrable_comp_of_integrable hbase).congr (.of_forall fun ⟨w, x⟩ => ?_)
      by_cases hw : w ∈ Set.Icc (-a) a <;> simp [hw]
    have h1 := (conv_fubini B) ha (fun _ => 1) hprod_int
    simp only [one_mul, hf_law.mass, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      sub_neg_eq_add, ← two_mul, mul_one] at h1
    rw [ENNReal.toReal_ofReal (by positivity), inv_mul_cancel₀ (by positivity)] at h1
    exact h1
  refine ⟨fun x => by dsimp only [g0, cVol]; positivity, hmass, ((g0_cont B) a).upperSemicontinuous, ?_⟩
  let D : Vec (d + 1) → ℝ := fun x =>
    let p := coordSplit d 1 x
    min a (p.2 0 - (L B) p.1) - max (-a) (p.2 0 - (U B) p.1)
  have hD_conc : ∀ (x₁ x₂ : Vec (d + 1)) (α β : ℝ), 0 ≤ α → 0 ≤ β → α + β = 1 →
      α * D x₁ + β * D x₂ ≤ D (α • x₁ + β • x₂) := by
    intro x₁ x₂ α β hα hβ hab
    have hsp1 : (coordSplit d 1 (α • x₁ + β • x₂)).1 =
        α • (coordSplit d 1 x₁).1 + β • (coordSplit d 1 x₂).1 := by
      funext i; change (α • x₁ + β • x₂) (finSumFinEquiv (Sum.inl i)) = _; rfl
    have hsp2 : (coordSplit d 1 (α • x₁ + β • x₂)).2 0 =
        α * (coordSplit d 1 x₁).2 0 + β * (coordSplit d 1 x₂).2 0 := by
      change (α • x₁ + β • x₂) (finSumFinEquiv (Sum.inr 0)) = _; rfl
    have hL_conv : (L B) (α • (coordSplit d 1 x₁).1 + β • (coordSplit d 1 x₂).1) ≤
        α * (L B) (coordSplit d 1 x₁).1 + β * (L B) (coordSplit d 1 x₂).1 := by
      dsimp only [L]; rw [(u_lin B)]
      have hinf_conc : α * Finset.univ.inf' hne ((u B) (coordSplit d 1 x₁).1) +
          β * Finset.univ.inf' hne ((u B) (coordSplit d 1 x₂).1) ≤
          Finset.univ.inf' hne (α • (u B) (coordSplit d 1 x₁).1 + β • (u B) (coordSplit d 1 x₂).1) := by
        refine Finset.le_inf' hne _ fun j _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [Finset.inf'_le ((u B) (coordSplit d 1 x₁).1) (Finset.mem_univ j),
          Finset.inf'_le ((u B) (coordSplit d 1 x₂).1) (Finset.mem_univ j)]
      have hstep : -Real.sqrt 3 - Finset.univ.inf' hne (α • (u B) (coordSplit d 1 x₁).1 + β • (u B) (coordSplit d 1 x₂).1) ≤
          α * (-Real.sqrt 3 - Finset.univ.inf' hne ((u B) (coordSplit d 1 x₁).1)) +
          β * (-Real.sqrt 3 - Finset.univ.inf' hne ((u B) (coordSplit d 1 x₂).1)) := by
        have h1 : α * (-Real.sqrt 3) + β * (-Real.sqrt 3) = -Real.sqrt 3 := by rw [← add_mul, hab, one_mul]
        linarith [hinf_conc, h1]
      have hmul := mul_le_mul_of_nonneg_left hstep hsqrtm_pos.le
      linarith
    have hU_conc : α * (U B) (coordSplit d 1 x₁).1 + β * (U B) (coordSplit d 1 x₂).1 ≤
        (U B) (α • (coordSplit d 1 x₁).1 + β • (coordSplit d 1 x₂).1) := by
      dsimp only [U]; rw [(u_lin B)]
      have hsup_conv : Finset.univ.sup' hne (α • (u B) (coordSplit d 1 x₁).1 + β • (u B) (coordSplit d 1 x₂).1) ≤
          α * Finset.univ.sup' hne ((u B) (coordSplit d 1 x₁).1) +
          β * Finset.univ.sup' hne ((u B) (coordSplit d 1 x₂).1) := by
        refine Finset.sup'_le hne _ fun j _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [Finset.le_sup' ((u B) (coordSplit d 1 x₁).1) (Finset.mem_univ j),
          Finset.le_sup' ((u B) (coordSplit d 1 x₂).1) (Finset.mem_univ j)]
      have hstep : α * (Real.sqrt 3 - Finset.univ.sup' hne ((u B) (coordSplit d 1 x₁).1)) +
          β * (Real.sqrt 3 - Finset.univ.sup' hne ((u B) (coordSplit d 1 x₂).1)) ≤
          Real.sqrt 3 - Finset.univ.sup' hne (α • (u B) (coordSplit d 1 x₁).1 + β • (u B) (coordSplit d 1 x₂).1) := by
        have h1 : α * Real.sqrt 3 + β * Real.sqrt 3 = Real.sqrt 3 := by rw [← add_mul, hab, one_mul]
        linarith [hsup_conv, h1]
      have hmul := mul_le_mul_of_nonneg_left hstep hsqrtm_pos.le
      linarith
    dsimp only [D]; rw [hsp1, hsp2]
    have hmin_le : α * min a ((coordSplit d 1 x₁).2 0 - (L B) (coordSplit d 1 x₁).1) +
        β * min a ((coordSplit d 1 x₂).2 0 - (L B) (coordSplit d 1 x₂).1) ≤
        min a (α * (coordSplit d 1 x₁).2 0 + β * (coordSplit d 1 x₂).2 0 -
          (L B) (α • (coordSplit d 1 x₁).1 + β • (coordSplit d 1 x₂).1)) :=
      le_min (by nlinarith [min_le_left a ((coordSplit d 1 x₁).2 0 - (L B) (coordSplit d 1 x₁).1),
          min_le_left a ((coordSplit d 1 x₂).2 0 - (L B) (coordSplit d 1 x₂).1)])
        (by nlinarith [min_le_right a ((coordSplit d 1 x₁).2 0 - (L B) (coordSplit d 1 x₁).1),
          min_le_right a ((coordSplit d 1 x₂).2 0 - (L B) (coordSplit d 1 x₂).1), hL_conv])
    have hmax_ge : max (-a) (α * (coordSplit d 1 x₁).2 0 + β * (coordSplit d 1 x₂).2 0 -
          (U B) (α • (coordSplit d 1 x₁).1 + β • (coordSplit d 1 x₂).1)) ≤
        α * max (-a) ((coordSplit d 1 x₁).2 0 - (U B) (coordSplit d 1 x₁).1) +
        β * max (-a) ((coordSplit d 1 x₂).2 0 - (U B) (coordSplit d 1 x₂).1) :=
      max_le (by nlinarith [le_max_left (-a) ((coordSplit d 1 x₁).2 0 - (U B) (coordSplit d 1 x₁).1),
          le_max_left (-a) ((coordSplit d 1 x₂).2 0 - (U B) (coordSplit d 1 x₂).1)])
        (by nlinarith [le_max_right (-a) ((coordSplit d 1 x₁).2 0 - (U B) (coordSplit d 1 x₁).1),
          le_max_right (-a) ((coordSplit d 1 x₂).2 0 - (U B) (coordSplit d 1 x₂).1), hU_conc])
    linarith
  have hg0_pos_iff : ∀ x, 0 < (g0 B) a x ↔ 0 < D x := fun x => by
    dsimp only [g0, D, cVol]
    constructor
    · intro h
      have h1 : 0 < max 0 (min a ((coordSplit d 1 x).2 0 - (L B) (coordSplit d 1 x).1) -
          max (-a) ((coordSplit d 1 x).2 0 - (U B) (coordSplit d 1 x).1)) :=
        pos_of_mul_pos_right h (by positivity)
      rwa [lt_max_iff, lt_self_iff_false, false_or] at h1
    · intro h; rw [max_eq_right h.le]; positivity
  refine ⟨?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ α β hα hβ hab
    have h1 := (hg0_pos_iff x₁).mp hx₁
    have h2 := (hg0_pos_iff x₂).mp hx₂
    have h3 : 0 < α * D x₁ + β * D x₂ := by
      rcases hα.eq_or_lt with rfl | hαp
      · rw [zero_add] at hab; rw [hab]; linarith
      · nlinarith
    exact (hg0_pos_iff _).mpr (lt_of_lt_of_le h3 (hD_conc x₁ x₂ α β hα hβ hab))
  · intro x₁ hx₁ x₂ hx₂ α β hα hβ hab
    have h1 := (hg0_pos_iff x₁).mp hx₁
    have h2 := (hg0_pos_iff x₂).mp hx₂
    have h12 : 0 < α * D x₁ + β * D x₂ := by
      rcases hα.eq_or_lt with rfl | hαp
      · rw [zero_add] at hab; rw [hab]; linarith
      · nlinarith
    have hcomb_ge : α * (g0 B) a x₁ + β * (g0 B) a x₂ ≤ (g0 B) a (α • x₁ + β • x₂) := by
      have hD := hD_conc x₁ x₂ α β hα hβ hab
      have hpos3 : 0 < D (α • x₁ + β • x₂) := lt_of_lt_of_le h12 hD
      change α * (cVol (d := d) * (2 * a)⁻¹ * max 0 (D x₁)) +
          β * (cVol (d := d) * (2 * a)⁻¹ * max 0 (D x₂)) ≤
        cVol (d := d) * (2 * a)⁻¹ * max 0 (D (α • x₁ + β • x₂))
      rw [max_eq_right h1.le, max_eq_right h2.le, max_eq_right hpos3.le]
      have hscale : 0 < cVol (d := d) * (2 * a)⁻¹ := by dsimp [cVol]; positivity
      nlinarith
    have hlog_conc : α * Real.log ((g0 B) a x₁) + β * Real.log ((g0 B) a x₂) ≤
        Real.log (α * (g0 B) a x₁ + β * (g0 B) a x₂) :=
      log_concave_two hx₁ hx₂ hα hβ hab
    exact hlog_conc.trans (Real.log_le_log (by
      rcases hα.eq_or_lt with rfl | hαp
      · rw [zero_add] at hab; rw [hab]; linarith [show 0 < (g0 B) a x₂ from hx₂]
      · nlinarith [show 0 < (g0 B) a x₁ from hx₁, show 0 < (g0 B) a x₂ from hx₂]) hcomb_ge)

private theorem g0_mean_cov {d : ℕ} (B : Blk d) {a : ℝ} (ha : 0 < a) :
    LogConcaveEntropy278.Affine.mean ((g0 B) a) = 0 ∧
    ∀ i j : Fin (d + 1),
      LogConcaveEntropy278.Affine.cov ((g0 B) a) i j =
        if i = j then (1 : ℝ) + (if i = lastIdx (d := d) then a ^ 2 / 3 else 0) else 0 := by
  have hf_iso := (f_iso B)
  have hf_law := hf_iso.logLaw.law
  have hmean : LogConcaveEntropy278.Affine.mean ((g0 B) a) = 0 := by
    funext i
    change (∫ x : Vec (d + 1), x i * (g0 B) a x) = 0
    have hprod_int : Integrable (fun p : ℝ × Vec (d + 1) =>
        (Set.Icc (-a) a).indicator (fun w => p.2 i * (f B) (p.2 - w • eLast (d := d))) p.1)
        (volume.prod volume) := by
      have hfx : Integrable (fun x : Vec (d + 1) => (|x i| + a) * (f B) x) volume := by
        have h1 := (LogConcaveEntropy278.Affine.integrable_coord hf_law hf_iso.logLaw.moments i).abs
        have h2 := hf_law.integrable.const_mul a
        refine (h1.add h2).congr (.of_forall fun x => ?_)
        simp only [Pi.add_apply, abs_mul, abs_of_nonneg (hf_law.nonneg x)]; ring
      have hbase : Integrable (fun p : ℝ × Vec (d + 1) =>
          (Set.Icc (-a) a).indicator (fun _ => (1 : ℝ)) p.1 * ((|p.2 i| + a) * (f B) p.2))
          (volume.prod volume) :=
        ((integrableOn_const (C := (1 : ℝ))
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
          measurableSet_Icc).mul_prod hfx
      refine ((shear_mp (d := d)).integrable_comp_of_integrable hbase).mono' ?_ (.of_forall fun ⟨w, x⟩ => ?_)
      · have hm : Measurable (fun p : ℝ × Vec (d + 1) =>
            (Set.Icc (-a) a).indicator (fun w => p.2 i * (f B) (p.2 - w • eLast (d := d))) p.1) := by
          have heq : (fun p : ℝ × Vec (d + 1) =>
              (Set.Icc (-a) a).indicator (fun w => p.2 i * (f B) (p.2 - w • eLast (d := d))) p.1) =
              (Prod.fst ⁻¹' Set.Icc (-a) a).indicator
                (fun p : ℝ × Vec (d + 1) => p.2 i * (f B) (p.2 - p.1 • eLast (d := d))) := by
            funext ⟨w, x⟩; by_cases hw : w ∈ Set.Icc (-a) a <;> simp [hw]
          rw [heq]
          exact ((show Measurable (fun p : ℝ × Vec (d + 1) => p.2 i) by fun_prop).mul
            (hf_iso.logLaw.upper.measurable.comp
              (measurable_snd.sub (measurable_fst.smul measurable_const)))).indicator
            (measurableSet_Icc.preimage measurable_fst)
        exact hm.aestronglyMeasurable
      · simp only [Function.comp_apply]
        by_cases hw : w ∈ Set.Icc (-a) a
        · simp only [Set.indicator_of_mem hw, one_mul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hf_law.nonneg _)]
          apply mul_le_mul_of_nonneg_right _ (hf_law.nonneg _)
          have htri := abs_add_le (x i - w * eLast (d := d) i) (w * eLast (d := d) i)
          rw [sub_add_cancel] at htri
          have hw_le : |w * eLast (d := d) i| ≤ a := by
            rw [abs_mul]; have h1 : |w| ≤ a := abs_le.mpr hw
            by_cases hi : i = lastIdx (d := d)
            · subst hi; simp [eLast, h1]
            · simp [eLast, Pi.single_eq_of_ne hi, ha.le]
          change |x i| ≤ |(x - w • eLast (d := d)) i| + a
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        · simp [Set.indicator_of_notMem hw]
    rw [(conv_fubini B) ha (fun x => x i) hprod_int]
    have hinner : ∀ w : ℝ, (∫ x : Vec (d + 1), (x + w • eLast (d := d)) i * (f B) x) =
        w * eLast (d := d) i := fun w => by
      have hfn : (fun x : Vec (d + 1) => (x + w • eLast (d := d)) i * (f B) x) =
          fun x => x i * (f B) x + (w * eLast (d := d) i) * (f B) x := by
        funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfn, integral_add (LogConcaveEntropy278.Affine.integrable_coord hf_law hf_iso.logLaw.moments i)
        (hf_law.integrable.const_mul _),
        show (∫ x : Vec (d + 1), x i * (f B) x) = 0 from congrFun hf_iso.centered i,
        zero_add, integral_const_mul, hf_law.mass, mul_one]
    simp_rw [hinner]
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    simp [integral_id]
  refine ⟨hmean, fun i j => ?_⟩
  simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hmean, sub_zero]
  have hprod_int : Integrable (fun p : ℝ × Vec (d + 1) =>
      (Set.Icc (-a) a).indicator (fun w => p.2 i * p.2 j * (f B) (p.2 - w • eLast (d := d))) p.1)
      (volume.prod volume) := by
    have hfx : Integrable (fun x : Vec (d + 1) => (2 * (x i ^ 2 + x j ^ 2) + 4 * a ^ 2) * (f B) x) volume := by
      have h1 := ((hf_iso.logLaw.moments i).add (hf_iso.logLaw.moments j)).const_mul 2
      have h2 := hf_law.integrable.const_mul (4 * a ^ 2)
      exact (h1.add h2).congr (.of_forall fun x => by simp only [Pi.add_apply]; ring)
    have hbase : Integrable (fun p : ℝ × Vec (d + 1) =>
        (Set.Icc (-a) a).indicator (fun _ => (1 : ℝ)) p.1 * ((2 * (p.2 i ^ 2 + p.2 j ^ 2) + 4 * a ^ 2) * (f B) p.2))
        (volume.prod volume) :=
      ((integrableOn_const (C := (1 : ℝ))
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Icc).mul_prod hfx
    refine ((shear_mp (d := d)).integrable_comp_of_integrable hbase).mono' ?_ (.of_forall fun ⟨w, x⟩ => ?_)
    · have hm : Measurable (fun p : ℝ × Vec (d + 1) =>
          (Set.Icc (-a) a).indicator (fun w => p.2 i * p.2 j * (f B) (p.2 - w • eLast (d := d))) p.1) := by
        have heq : (fun p : ℝ × Vec (d + 1) =>
            (Set.Icc (-a) a).indicator (fun w => p.2 i * p.2 j * (f B) (p.2 - w • eLast (d := d))) p.1) =
            (Prod.fst ⁻¹' Set.Icc (-a) a).indicator
              (fun p : ℝ × Vec (d + 1) => p.2 i * p.2 j * (f B) (p.2 - p.1 • eLast (d := d))) := by
          funext ⟨w, x⟩; by_cases hw : w ∈ Set.Icc (-a) a <;> simp [hw]
        rw [heq]
        exact (((show Measurable (fun p : ℝ × Vec (d + 1) => p.2 i) by fun_prop).mul
          (show Measurable (fun p : ℝ × Vec (d + 1) => p.2 j) by fun_prop)).mul
          (hf_iso.logLaw.upper.measurable.comp
            (measurable_snd.sub (measurable_fst.smul measurable_const)))).indicator
          (measurableSet_Icc.preimage measurable_fst)
      exact hm.aestronglyMeasurable
    · simp only [Function.comp_apply]
      by_cases hw : w ∈ Set.Icc (-a) a
      · simp only [Set.indicator_of_mem hw, one_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hf_law.nonneg _)]
        apply mul_le_mul_of_nonneg_right _ (hf_law.nonneg _)
        have hab : |x i| * |x j| ≤ x i ^ 2 + x j ^ 2 := by
          have := two_mul_le_add_sq |x i| |x j|; rw [sq_abs, sq_abs] at this
          nlinarith [mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j))]
        have hsq_b : ∀ k : Fin (d + 1), x k ^ 2 ≤ 2 * (x k - w * eLast (d := d) k) ^ 2 + 2 * a ^ 2 := fun k => by
          have hw2 : (w * eLast (d := d) k) ^ 2 ≤ a ^ 2 := by
            by_cases hk : k = lastIdx (d := d)
            · subst hk; simp only [eLast, Pi.single_eq_same, mul_one]
              have := pow_le_pow_left₀ (abs_nonneg w) (abs_le.mpr hw) 2; rwa [sq_abs] at this
            · simp [eLast, Pi.single_eq_of_ne hk, sq_nonneg a]
          nlinarith [sq_nonneg (x k - 2 * (w * eLast (d := d) k))]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hsq_b i, hsq_b j]
      · simp [Set.indicator_of_notMem hw]
  rw [(conv_fubini B) ha (fun x => x i * x j) hprod_int]
  have hinner : ∀ w : ℝ,
      (∫ x : Vec (d + 1), (x + w • eLast (d := d)) i * (x + w • eLast (d := d)) j * (f B) x) =
      (if i = j then (1 : ℝ) else 0) + w ^ 2 * (eLast (d := d) i * eLast (d := d) j) := fun w => by
    have h1 := LogConcaveEntropy278.Affine.integrable_coord_mul hf_law hf_iso.logLaw.moments i j
    have h2 := (LogConcaveEntropy278.Affine.integrable_coord hf_law hf_iso.logLaw.moments i).const_mul (w * eLast (d := d) j)
    have h3 := (LogConcaveEntropy278.Affine.integrable_coord hf_law hf_iso.logLaw.moments j).const_mul (w * eLast (d := d) i)
    have h4 := hf_law.integrable.const_mul (w ^ 2 * (eLast (d := d) i * eLast (d := d) j))
    have hfn : (fun x : Vec (d + 1) => (x + w • eLast (d := d)) i * (x + w • eLast (d := d)) j * (f B) x) =
        fun x => ((x i * x j * (f B) x + (w * eLast (d := d) j) * (x i * (f B) x)) +
          (w * eLast (d := d) i) * (x j * (f B) x)) +
          (w ^ 2 * (eLast (d := d) i * eLast (d := d) j)) * (f B) x := by
      funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h12 : Integrable (fun x : Vec (d + 1) => x i * x j * (f B) x + (w * eLast (d := d) j) * (x i * (f B) x)) volume :=
      h1.add h2
    have h123 : Integrable (fun x : Vec (d + 1) =>
        (x i * x j * (f B) x + (w * eLast (d := d) j) * (x i * (f B) x)) +
        (w * eLast (d := d) i) * (x j * (f B) x)) volume := h12.add h3
    rw [hfn, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      show (∫ x : Vec (d + 1), x i * (f B) x) = 0 from congrFun hf_iso.centered i,
      show (∫ x : Vec (d + 1), x j * (f B) x) = 0 from congrFun hf_iso.centered j, hf_law.mass]
    have hcov_f : (∫ x : Vec (d + 1), x i * x j * (f B) x) = if i = j then 1 else 0 := by
      have h := congrFun (congrFun hf_iso.normalized i) j
      simpa only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hf_iso.centered, sub_zero, Matrix.one_apply] using h
    rw [hcov_f]; ring
  simp_rw [hinner]
  have hc_int : IntegrableOn (fun _ : ℝ => if i = j then (1 : ℝ) else 0) (Set.Icc (-a) a) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hsq_int : IntegrableOn (fun w : ℝ => w ^ 2 * (eLast (d := d) i * eLast (d := d) j)) (Set.Icc (-a) a) volume :=
    ((continuous_pow 2).mul continuous_const).continuousOn.integrableOn_Icc
  rw [integral_add hc_int hsq_int,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
    ENNReal.toReal_ofReal (by positivity), integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_pow]
  have hw2_int : (a ^ (2 + 1) - (-a) ^ (2 + 1)) / ((2 : ℕ) + 1 : ℝ) = 2 * a ^ 3 / 3 := by
    norm_num; ring
  rw [hw2_int]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = lastIdx (d := d)
    · subst hi; simp only [↓reduceIte, eLast, Pi.single_eq_same, mul_one]; field_simp [ha.ne']
    · simp only [↓reduceIte, hi, eLast, Pi.single_eq_of_ne hi, mul_zero, zero_mul, add_zero]
      field_simp [ha.ne']
  · simp only [hij, ↓reduceIte, mul_zero, zero_add]
    have hprod0 : eLast (d := d) i * eLast (d := d) j = 0 := by
      by_cases hi : i = lastIdx (d := d)
      · subst hi; simp [eLast, Pi.single_eq_of_ne (Ne.symm hij)]
      · simp [eLast, Pi.single_eq_of_ne hi]
    rw [hprod0]; simp

private theorem Φ0_measurable {d : ℕ} (B : Blk d) (a : ℝ) : Measurable ((Φ0 B) a) := by
  have hsp : Measurable (coordSplit d 1) := (LogConcaveEntropy278.split d 1).measurable
  have hy_m : Measurable (fun x : Vec (d + 1) => (coordSplit d 1 x).1) := measurable_fst.comp hsp
  have ht_m : Measurable (fun x : Vec (d + 1) => (coordSplit d 1 x).2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp hsp)
  have hℓ_m : Measurable (fun x => (ℓ B) (coordSplit d 1 x).1) := (ℓ_cont B).measurable.comp hy_m
  have hc_m : Measurable (fun x => (c B) (coordSplit d 1 x).1) := (c_cont B).measurable.comp hy_m
  have htrap_m : Measurable (fun x : Vec (d + 1) =>
      trapMap ((ℓ B) (coordSplit d 1 x).1) a ((coordSplit d 1 x).2 0 - (c B) (coordSplit d 1 x).1)) := by
    unfold trapMap
    refine Measurable.ite (measurableSet_le measurable_const (ht_m.sub hc_m)) ?_ (Measurable.neg ?_) <;>
      refine Measurable.ite ?_ (by fun_prop) (by fun_prop) <;>
      exact measurableSet_le (by fun_prop) (by fun_prop)
  have hjoin_m : Measurable (fun x : Vec (d + 1) =>
      coordJoin (coordSplit d 1 x).1 (fun _ : Fin 1 => (c B) (coordSplit d 1 x).1 +
        trapMap ((ℓ B) (coordSplit d 1 x).1) a ((coordSplit d 1 x).2 0 - (c B) (coordSplit d 1 x).1))) := by
    refine measurable_pi_iff.mpr fun i => Fin.addCases (fun c => ?_) (fun c => ?_) i
    · simp only [coordJoin, Fin.append_left]; exact (measurable_pi_apply c).comp hy_m
    · simp only [coordJoin, Fin.append_right]; exact hc_m.add htrap_m
  exact Measurable.ite (measurableSet_lt measurable_const hℓ_m) hjoin_m measurable_id

private theorem Φ0_only_last {d : ℕ} (B : Blk d) (a : ℝ) (x : Vec (d + 1)) (i : Fin (d + 1)) (hi : i ≠ lastIdx (d := d)) :
    (Φ0 B) a x i = x i := by
  dsimp only [Φ0]
  split_ifs with hℓ
  · revert hi
    refine Fin.addCases (fun c _ => ?_) (fun c hi => ?_) i
    · rw [coordJoin, Fin.append_left]
      change x (finSumFinEquiv (Sum.inl c)) = x (Fin.castAdd 1 c)
      simp [finSumFinEquiv]
    · fin_cases c; exfalso; apply hi; ext; simp [lastIdx]
  · rfl

private theorem Φ0_pushforward {d : ℕ} (B : Blk d) {a : ℝ} (ha : 0 < a) :
    (LogConcaveEntropy278.densityMeasure volume (f B)).map ((Φ0 B) a) =
      LogConcaveEntropy278.densityMeasure volume ((g0 B) a) := by
  have hf_iso := (f_iso B)
  ext S hS
  rw [Measure.map_apply ((Φ0_measurable B) a) hS, LogConcaveEntropy278.densityMeasure,
    LogConcaveEntropy278.densityMeasure, withDensity_apply _ (((Φ0_measurable B) a) hS),
    withDensity_apply _ hS, ← lintegral_indicator (((Φ0_measurable B) a) hS), ← lintegral_indicator hS,
    ← (sp1_mp (d := d)).symm.lintegral_comp_emb (sp1 (d := d)).symm.measurableEmbedding,
    ← (sp1_mp (d := d)).symm.lintegral_comp_emb (sp1 (d := d)).symm.measurableEmbedding]
  have hm1 : Measurable (fun p : Vec d × ℝ =>
      ((Φ0 B) a ⁻¹' S).indicator (fun x => ENNReal.ofReal ((f B) x)) ((sp1 (d := d)).symm p)) :=
    ((ENNReal.measurable_ofReal.comp hf_iso.logLaw.upper.measurable).indicator (((Φ0_measurable B) a) hS)).comp
      (sp1 (d := d)).symm.measurable
  have hm2 : Measurable (fun p : Vec d × ℝ =>
      S.indicator (fun x => ENNReal.ofReal ((g0 B) a x)) ((sp1 (d := d)).symm p)) :=
    ((ENNReal.measurable_ofReal.comp ((g0_cont B) a).measurable).indicator hS).comp
      (sp1 (d := d)).symm.measurable
  rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
  refine lintegral_congr fun y => ?_
  simp_rw [sp1_symm_eq]
  by_cases hℓ : 0 < (ℓ B) y
  · set ℓv := (ℓ B) y
    set cv := (c B) y
    let S_y : Set ℝ := {u : ℝ | coordJoin y (fun _ : Fin 1 => cv + u) ∈ S}
    have hSy_m : MeasurableSet S_y := by
      have hc_j : Continuous (fun u : ℝ => coordJoin y (fun _ : Fin 1 => cv + u)) := by
        refine continuous_pi fun i => Fin.addCases (fun k => ?_) (fun k => ?_) i
        · simp only [coordJoin, Fin.append_left]; exact continuous_const
        · simp only [coordJoin, Fin.append_right]; exact continuous_const.add continuous_id
      exact hc_j.measurable hS
    have hpush_y := congrArg (fun μ : Measure ℝ => μ S_y) (trapMap_pushforward hℓ ha)
    simp only [Measure.map_apply trapMap_measurable hSy_m, LogConcaveEntropy278.densityMeasure,
      withDensity_apply _ (trapMap_measurable hSy_m), withDensity_apply _ hSy_m,
      ← lintegral_indicator (trapMap_measurable hSy_m), ← lintegral_indicator hSy_m] at hpush_y
    have hlhs : (∫⁻ t : ℝ, ((Φ0 B) a ⁻¹' S).indicator (fun x => ENNReal.ofReal ((f B) x)) (coordJoin y (fun _ => t))) =
        ENNReal.ofReal (cVol (d := d) * ℓv) * ∫⁻ u : ℝ, (trapMap ℓv a ⁻¹' S_y).indicator
          (fun u => ENNReal.ofReal ((Set.Icc (-(ℓv / 2)) (ℓv / 2)).indicator (fun _ => ℓv⁻¹) u)) u := by
      have hm_lhs : Measurable (fun u : ℝ => (trapMap ℓv a ⁻¹' S_y).indicator
          (fun u => ENNReal.ofReal ((Set.Icc (-(ℓv / 2)) (ℓv / 2)).indicator (fun _ => ℓv⁻¹) u)) u) :=
        (ENNReal.measurable_ofReal.comp (measurable_const.indicator measurableSet_Icc)).indicator
          (trapMap_measurable hSy_m)
      rw [← (measurePreserving_add_left volume cv).lintegral_comp_emb (MeasurableEquiv.addLeft cv).measurableEmbedding,
        ← lintegral_const_mul _ hm_lhs]
      refine lintegral_congr fun u => ?_
      have hmem_iff : coordJoin y (fun _ : Fin 1 => cv + u) ∈ (Φ0 B) a ⁻¹' S ↔ u ∈ trapMap ℓv a ⁻¹' S_y := by
        change (Φ0 B) a (coordJoin y (fun _ : Fin 1 => cv + u)) ∈ S ↔ coordJoin y (fun _ : Fin 1 => cv + trapMap ℓv a u) ∈ S
        dsimp only [Φ0]
        rw [coordSplit_coordJoin, if_pos hℓ]
        simp only [cv, ℓv, add_sub_cancel_left]
      have hu_iff : cv + u ∈ Set.Icc ((L B) y) ((U B) y) ↔ u ∈ Set.Icc (-(ℓv / 2)) (ℓv / 2) := by
        simp only [Set.mem_Icc, cv, ℓv, c, ℓ]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      change ((Φ0 B) a ⁻¹' S).indicator (fun x => ENNReal.ofReal ((f B) x)) (coordJoin y (fun _ : Fin 1 => cv + u)) = _
      by_cases hu : u ∈ trapMap ℓv a ⁻¹' S_y
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem_iff.mpr hu), (f_fiber B)]
        by_cases hi : u ∈ Set.Icc (-(ℓv / 2)) (ℓv / 2)
        · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (hu_iff.mpr hi),
            ← ENNReal.ofReal_mul (by dsimp [cVol]; positivity)]
          congr 1; field_simp [hℓ.ne']
        · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem (mt hu_iff.mp hi), ENNReal.ofReal_zero, mul_zero]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem_iff.mp hu), mul_zero]
    have hrhs : (∫⁻ t : ℝ, S.indicator (fun x => ENNReal.ofReal ((g0 B) a x)) (coordJoin y (fun _ => t))) =
        ENNReal.ofReal (cVol (d := d) * ℓv) * ∫⁻ u : ℝ, S_y.indicator
          (fun u => ENNReal.ofReal (trapDens ℓv a u)) u := by
      have hm_rhs : Measurable (fun u : ℝ => S_y.indicator (fun u => ENNReal.ofReal (trapDens ℓv a u)) u) :=
        (ENNReal.measurable_ofReal.comp trapDens_continuous.measurable).indicator hSy_m
      rw [← (measurePreserving_add_left volume cv).lintegral_comp_emb (MeasurableEquiv.addLeft cv).measurableEmbedding,
        ← lintegral_const_mul _ hm_rhs]
      refine lintegral_congr fun u => ?_
      change S.indicator (fun x => ENNReal.ofReal ((g0 B) a x)) (coordJoin y (fun _ : Fin 1 => cv + u)) = _
      by_cases hu : u ∈ S_y
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show coordJoin y (fun _ : Fin 1 => cv + u) ∈ S from hu),
          (g0_fiber B) ha, if_pos hℓ, add_sub_cancel_left, ← ENNReal.ofReal_mul (by dsimp [cVol]; positivity)]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show coordJoin y (fun _ : Fin 1 => cv + u) ∉ S from hu), mul_zero]
    rw [hlhs, hrhs, hpush_y]
  · have hrhs0 : (∫⁻ t : ℝ, S.indicator (fun x => ENNReal.ofReal ((g0 B) a x)) (coordJoin y (fun _ => t))) = 0 := by
      have h0 : ∀ t : ℝ, S.indicator (fun x => ENNReal.ofReal ((g0 B) a x)) (coordJoin y (fun _ => t)) = 0 := fun t => by
        by_cases ht : coordJoin y (fun _ : Fin 1 => t) ∈ S
        · rw [Set.indicator_of_mem ht, (g0_fiber B) ha, if_neg hℓ, ENNReal.ofReal_zero]
        · rw [Set.indicator_of_notMem ht]
      simp_rw [h0]; simp
    have hlhs0 : (∫⁻ t : ℝ, ((Φ0 B) a ⁻¹' S).indicator (fun x => ENNReal.ofReal ((f B) x)) (coordJoin y (fun _ => t))) = 0 := by
      have hnull : ∀ᵐ t : ℝ, t ≠ (L B) y := by rw [ae_iff]; simp
      have h_aem : AEMeasurable (fun t : ℝ => ((Φ0 B) a ⁻¹' S).indicator
          (fun x => ENNReal.ofReal ((f B) x)) (coordJoin y (fun _ : Fin 1 => t))) volume :=
        (hm1.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
          (.of_forall fun t => by
            change ((Φ0 B) a ⁻¹' S).indicator (fun x => ENNReal.ofReal ((f B) x)) ((sp1 (d := d)).symm (y, t)) = _
            rw [sp1_symm_eq])
      refine (lintegral_eq_zero_iff' h_aem).mpr ?_
      · filter_upwards [hnull] with t ht
        change ((Φ0 B) a ⁻¹' S).indicator (fun x => ENNReal.ofReal ((f B) x)) (coordJoin y (fun _ => t)) = 0
        by_cases hmem : coordJoin y (fun _ => t) ∈ (Φ0 B) a ⁻¹' S
        · rw [Set.indicator_of_mem hmem, (f_fiber B)]
          have hnot : t ∉ Set.Icc ((L B) y) ((U B) y) := fun ⟨h1, h2⟩ => by
            push Not at hℓ; dsimp only [ℓ] at hℓ
            exact ht (by linarith)
          rw [Set.indicator_of_notMem hnot, ENNReal.ofReal_zero]
        · rw [Set.indicator_of_notMem hmem]
    rw [hlhs0, hrhs0]

private theorem Acube_apply {d : ℕ} (B : Blk d) (u : Vec (d + 1)) :
    B.Q.transpose.mulVec ((Acube B) u + (bcube B)) = fun j => 2 * Real.sqrt 3 * u j - Real.sqrt 3 := by
  have h1 : (Acube B) u + (bcube B) = B.Q.mulVec (fun k => 2 * Real.sqrt 3 * u k - Real.sqrt 3) := by
    change B.Q.mulVec ((2 * Real.sqrt 3) • u) + B.Q.mulVec (fun _ => -Real.sqrt 3) = _
    rw [← Matrix.mulVec_add]; congr 1
  rw [h1, Matrix.mulVec_mulVec, B.hQ, Matrix.one_mulVec]

private theorem Acube_det {d : ℕ} (B : Blk d) :
    |((Acube B) : Vec (d + 1) →ₗ[ℝ] Vec (d + 1)).det| = (2 * Real.sqrt 3) ^ (d + 1) := by
  have h1 : ((Acube B) : Vec (d + 1) →ₗ[ℝ] Vec (d + 1)) =
      (B.hQ.toLinearEquiv : Vec (d + 1) →ₗ[ℝ] Vec (d + 1)).comp
        (scaleCube (d := d) : Vec (d + 1) →ₗ[ℝ] Vec (d + 1)) := rfl
  rw [h1, LinearMap.det_comp, abs_mul, ← LogConcaveEntropy278.Affine.mat_det, B.hQ.mat_toLinearEquiv,
    B.hQ.abs_det, one_mul]
  have h2 : (scaleCube (d := d) : Vec (d + 1) →ₗ[ℝ] Vec (d + 1)).det = (2 * Real.sqrt 3) ^ (d + 1) := by
    change ((2 * Real.sqrt 3) • (LinearMap.id : Vec (d + 1) →ₗ[ℝ] Vec (d + 1))).det = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  rw [h2, abs_of_pos (by positivity)]

private theorem ℓ_on_cube {d : ℕ} (B : Blk d) (w : Vec (d + 1)) :
    (ℓ B) (coordSplit d 1 ((Acube B) w + (bcube B))).1 =
      2 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)) * rangeGap (by omega : 1 ≤ d + 1) w := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set x := (Acube B) w + (bcube B)
  set y := (coordSplit d 1 x).1
  set t := (coordSplit d 1 x).2 0
  have hx_join : x = coordJoin y (fun _ => t) := by
    have h1 : (coordSplit d 1 x).2 = fun _ : Fin 1 => t := by funext i; fin_cases i; rfl
    rw [← coordJoin_coordSplit (d := d) (k := 1) x, h1]
  have hqt : B.Q.transpose.mulVec x = (u B) y + t • eDiag (d := d) := by
    rw [hx_join]; exact (coord_split_vec B) y t
  have hrel : ∀ j : Fin (d + 1),
      (u B) y j = 2 * Real.sqrt 3 * w j - Real.sqrt 3 - t * (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ := fun j => by
    have h1 := congrFun hqt j
    have h2 := congrFun ((Acube_apply B) w) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eDiag] at h1
    linarith
  have hsup_eq : Finset.univ.sup' hne ((u B) y) =
      2 * Real.sqrt 3 * Finset.univ.sup' hne w - Real.sqrt 3 - t * (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ := by
    apply le_antisymm
    · refine Finset.sup'_le hne _ fun j _ => ?_
      rw [hrel j]; nlinarith [Finset.le_sup' w (Finset.mem_univ j), hsqrt3_pos]
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne w
      rw [hj₀, ← hrel j₀]; exact Finset.le_sup' ((u B) y) (Finset.mem_univ j₀)
  have hinf_eq : Finset.univ.inf' hne ((u B) y) =
      2 * Real.sqrt 3 * Finset.univ.inf' hne w - Real.sqrt 3 - t * (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ := by
    apply le_antisymm
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne w
      rw [hj₀, ← hrel j₀]; exact Finset.inf'_le ((u B) y) (Finset.mem_univ j₀)
    · refine Finset.le_inf' hne _ fun j _ => ?_
      rw [hrel j]; nlinarith [Finset.inf'_le w (Finset.mem_univ j), hsqrt3_pos]
  dsimp only [ℓ, U, L, rangeGap]
  rw [hsup_eq, hinf_eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; ring

private theorem f_on_cube {d : ℕ} (B : Blk d) (u : Vec (d + 1)) :
    (f B) ((Acube B) u + (bcube B)) = (unitCube (d + 1)).indicator (fun _ => cVol (d := d)) u := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  dsimp only [f, rotateDensity, isoCubeDensity, cVol]
  have hiff : B.Q.transpose.mulVec ((Acube B) u + (bcube B)) ∈ isoCube (d + 1) ↔ u ∈ unitCube (d + 1) := by
    rw [(Acube_apply B) u, isoCube, unitCube, Set.mem_pi, Set.mem_pi]
    simp only [Set.mem_univ, true_implies, Set.mem_Icc]
    constructor <;> intro h j <;> have hj := h j <;> constructor <;> nlinarith [hsqrt3_pos]
  by_cases hu : u ∈ unitCube (d + 1)
  · rw [Set.indicator_of_mem hu, if_pos (hiff.mpr hu)]
  · rw [Set.indicator_of_notMem hu, if_neg (mt hiff.mp hu)]

private theorem exp_of_ℓ {d : ℕ} (B : Blk d) (ψ : ℝ → ℝ) :
    (∫ x : Vec (d + 1), ψ ((ℓ B) (coordSplit d 1 x).1) * (f B) x) =
      ∫ u in unitCube (d + 1), ψ (2 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)) *
        rangeGap (by omega : 1 ≤ d + 1) u) := by
  have h1 := LogConcaveEntropy278.Affine.integral_transform (Acube B) (bcube B)
    (fun u => ψ ((ℓ B) (coordSplit d 1 ((Acube B) u + (bcube B))).1) *
      (unitCube (d + 1)).indicator (fun _ => (1 : ℝ)) u)
  have h2 : LogConcaveEntropy278.Affine.transform (Acube B) (bcube B)
      (fun u => ψ ((ℓ B) (coordSplit d 1 ((Acube B) u + (bcube B))).1) *
        (unitCube (d + 1)).indicator (fun _ => (1 : ℝ)) u) =
      fun x => ψ ((ℓ B) (coordSplit d 1 x).1) * (f B) x := by
    funext x
    simp only [LogConcaveEntropy278.Affine.transform, (Acube_det B), (Acube B).apply_symm_apply, sub_add_cancel]
    have hfu := (f_on_cube B) ((Acube B).symm (x - (bcube B)))
    rw [(Acube B).apply_symm_apply, sub_add_cancel] at hfu
    rw [hfu]
    by_cases hu : (Acube B).symm (x - (bcube B)) ∈ unitCube (d + 1)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      dsimp only [cVol]; rw [inv_pow, div_eq_mul_inv, mul_one]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]; simp
  rw [h2] at h1
  rw [h1, ← integral_indicator (unitCube_measurableSet (d + 1))]
  congr 1; funext u
  rw [(ℓ_on_cube B) u]
  by_cases hu : u ∈ unitCube (d + 1) <;> simp [hu]

private theorem chord_moments {d : ℕ} (B : Blk d) :
    (∫ x : Vec (d + 1), (ℓ B) (coordSplit d 1 x).1 * (f B) x) =
      4 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)) / (((d + 1 : ℕ) : ℝ) + 1) ∧
    (∫ x : Vec (d + 1), (ℓ B) (coordSplit d 1 x).1 * (f B) x) ≤
      4 * Real.sqrt (3 / ((d + 1 : ℕ) : ℝ)) ∧
    Integrable (fun x : Vec (d + 1) => ((ℓ B) (coordSplit d 1 x).1)⁻¹ * (f B) x) volume ∧
    (∫ x : Vec (d + 1), ((ℓ B) (coordSplit d 1 x).1)⁻¹ * (f B) x) =
      Real.sqrt (((d + 1 : ℕ) : ℝ) / 12) := by
  have hm_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hsqrtm_pos : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hE_ℓ : (∫ x : Vec (d + 1), (ℓ B) (coordSplit d 1 x).1 * (f B) x) =
      4 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)) / (((d + 1 : ℕ) : ℝ) + 1) := by
    have h1 := exp_of_ℓ B id
    simp only [id_eq] at h1
    rw [h1, integral_const_mul, integral_unitCube_rangeGap (by omega : 1 ≤ d + 1)]; ring
  have hE_ℓ_le : (∫ x : Vec (d + 1), (ℓ B) (coordSplit d 1 x).1 * (f B) x) ≤
      4 * Real.sqrt (3 / ((d + 1 : ℕ) : ℝ)) := by
    rw [hE_ℓ, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 : Real.sqrt ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) ≤ (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hsqrtm_pos,
        Real.mul_self_sqrt hm_pos.le]
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.sqrt 3)
    simpa only [div_eq_mul_inv, mul_assoc] using hmul
  have hE_ℓ_inv_int : Integrable (fun x : Vec (d + 1) => ((ℓ B) (coordSplit d 1 x).1)⁻¹ * (f B) x) volume := by
    have hbase : Integrable (fun u : Vec (d + 1) =>
        (2 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)) * rangeGap (by omega : 1 ≤ d + 1) u)⁻¹ *
        (unitCube (d + 1)).indicator (fun _ => (1 : ℝ)) u) volume := by
      have hrg_int : IntegrableOn (fun u : Vec (d + 1) => (rangeGap (by omega : 1 ≤ d + 1) u)⁻¹)
          (unitCube (d + 1)) volume := (integral_unitCube_rangeGap_inv (by omega : 1 ≤ d + 1)).1
      have h1 : Integrable ((unitCube (d + 1)).indicator
          (fun u : Vec (d + 1) => (2 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)))⁻¹ *
            (rangeGap (by omega : 1 ≤ d + 1) u)⁻¹)) volume :=
        IntegrableOn.integrable_indicator (hrg_int.const_mul _) (unitCube_measurableSet (d + 1))
      refine h1.congr (.of_forall fun u => ?_)
      dsimp only
      by_cases hu : u ∈ unitCube (d + 1)
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_one, ← mul_inv]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
    refine ((LogConcaveEntropy278.Affine.integrable_transform_iff (Acube B) (bcube B) _).mpr hbase).congr
      (.of_forall fun x => ?_)
    simp only [LogConcaveEntropy278.Affine.transform, (Acube_det B)]
    have hℓ_u := (ℓ_on_cube B) ((Acube B).symm (x - (bcube B)))
    have hfu := (f_on_cube B) ((Acube B).symm (x - (bcube B)))
    rw [(Acube B).apply_symm_apply, sub_add_cancel] at hℓ_u hfu
    rw [← hℓ_u, hfu]
    by_cases hu : (Acube B).symm (x - (bcube B)) ∈ unitCube (d + 1)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]; dsimp only [cVol]; rw [inv_pow, div_eq_mul_inv, mul_one]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]; simp
  have hE_ℓ_inv : (∫ x : Vec (d + 1), ((ℓ B) (coordSplit d 1 x).1)⁻¹ * (f B) x) =
      Real.sqrt (((d + 1 : ℕ) : ℝ) / 12) := by
    rw [(exp_of_ℓ B) (fun r => r⁻¹)]
    have hfn : (fun u : Vec (d + 1) => (2 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)) *
        rangeGap (by omega : 1 ≤ d + 1) u)⁻¹) =
        fun u => (2 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)))⁻¹ * (rangeGap (by omega : 1 ≤ d + 1) u)⁻¹ := by
      funext u; rw [mul_inv]
    rw [hfn, integral_const_mul, (integral_unitCube_rangeGap_inv (by omega : 1 ≤ d + 1)).2]
    have h12 : 2 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)) = Real.sqrt (12 * ((d + 1 : ℕ) : ℝ)) := by
      rw [show (12 : ℝ) * ((d + 1 : ℕ) : ℝ) = 4 * (3 * ((d + 1 : ℕ) : ℝ)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    rw [h12, Real.sqrt_div hm_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
    have hsq : Real.sqrt ((d + 1 : ℕ) : ℝ) ^ 2 = ((d + 1 : ℕ) : ℝ) := Real.sq_sqrt hm_pos.le
    have h12pos : Real.sqrt 12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrtm_pos.ne', h12pos]; linarith [hsq]
  exact ⟨hE_ℓ, hE_ℓ_le, hE_ℓ_inv_int, hE_ℓ_inv⟩

private theorem Φ0_disp_moments {d : ℕ} (B : Blk d) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Vec (d + 1) => ((Φ0 B) a x (lastIdx (d := d)) - x (lastIdx (d := d))) * (f B) x) volume ∧
    (∫ x : Vec (d + 1), ((Φ0 B) a x (lastIdx (d := d)) - x (lastIdx (d := d))) * (f B) x) = 0 ∧
    Integrable (fun x : Vec (d + 1) => ((Φ0 B) a x (lastIdx (d := d)) - x (lastIdx (d := d))) ^ 2 * (f B) x) volume ∧
    (∫ x : Vec (d + 1), ((Φ0 B) a x (lastIdx (d := d)) - x (lastIdx (d := d))) ^ 2 * (f B) x) ≤
      min (a ^ 2) (2 * a ^ 3 * Real.sqrt (((d + 1 : ℕ) : ℝ) / 12)) := by
  have hf_iso := (f_iso B)
  have hf_law := hf_iso.logLaw.law
  obtain ⟨_, _, hE_ℓ_inv_int, hE_ℓ_inv⟩ := (chord_moments B)
  have hΦ0_disp_le : ∀ x : Vec (d + 1), (f B) x ≠ 0 → |(Φ0 B) a x (lastIdx (d := d)) - x (lastIdx (d := d))| ≤ a := by
    intro x hfx
    set y := (coordSplit d 1 x).1
    set t := (coordSplit d 1 x).2 0
    have hx_last : x (lastIdx (d := d)) = t := by
      change x ⟨d, by omega⟩ = x (finSumFinEquiv (Sum.inr 0)); congr 1
    have hx_join : x = coordJoin y (fun _ => t) := by
      have h1 : (coordSplit d 1 x).2 = fun _ : Fin 1 => t := by funext i; fin_cases i; rfl
      rw [← coordJoin_coordSplit (d := d) (k := 1) x, h1]
    have ht_mem : t ∈ Set.Icc ((L B) y) ((U B) y) := by
      rw [hx_join, (f_fiber B)] at hfx; by_contra hnot; exact hfx (Set.indicator_of_notMem hnot _)
    dsimp only [Φ0]
    split_ifs with hℓ
    · have hΦ_last : coordJoin y (fun _ => (c B) y + trapMap ((ℓ B) y) a (t - (c B) y)) (lastIdx (d := d)) =
          (c B) y + trapMap ((ℓ B) y) a (t - (c B) y) := by
        have heq : lastIdx (d := d) = Fin.natAdd d (0 : Fin 1) := by ext; simp [lastIdx]
        rw [heq, coordJoin, Fin.append_right]
      rw [hΦ_last, hx_last, show (c B) y + trapMap ((ℓ B) y) a (t - (c B) y) - t =
        trapMap ((ℓ B) y) a (t - (c B) y) - (t - (c B) y) by ring]
      refine trapMap_disp_bound hℓ ha ?_
      simp only [Set.mem_Icc, c, ℓ] at ht_mem ⊢; constructor <;> linarith [ht_mem.1, ht_mem.2]
    · rw [sub_self, abs_zero]; exact ha.le
  have hΦ0_disp_int : Integrable (fun x : Vec (d + 1) =>
      ((Φ0 B) a x (lastIdx (d := d)) - x (lastIdx (d := d))) * (f B) x) volume := by
    refine (hf_law.integrable.const_mul a).mono'
      ((((measurable_pi_apply _).comp ((Φ0_measurable B) a)).sub (measurable_pi_apply _)).mul
        hf_iso.logLaw.upper.measurable).aestronglyMeasurable (.of_forall fun x => ?_)
    by_cases hfx : (f B) x = 0
    · simp [hfx]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_law.nonneg x)]
      exact mul_le_mul_of_nonneg_right (hΦ0_disp_le x hfx) (hf_law.nonneg x)
  have hΦ0_disp_sq_int : Integrable (fun x : Vec (d + 1) =>
      ((Φ0 B) a x (lastIdx (d := d)) - x (lastIdx (d := d))) ^ 2 * (f B) x) volume := by
    refine (hf_law.integrable.const_mul (a ^ 2)).mono'
      (((((measurable_pi_apply _).comp ((Φ0_measurable B) a)).sub (measurable_pi_apply _)).pow_const 2).mul
        hf_iso.logLaw.upper.measurable).aestronglyMeasurable (.of_forall fun x => ?_)
    by_cases hfx : (f B) x = 0
    · simp [hfx]
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_law.nonneg x)), ← sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hΦ0_disp_le x hfx) 2) (hf_law.nonneg x)
  have hΦ0_mean0 : (∫ x : Vec (d + 1), ((Φ0 B) a x (lastIdx (d := d)) - x (lastIdx (d := d))) * (f B) x) = 0 := by
    rw [← (sp1_mp (d := d)).symm.integral_comp']
    have hint_p : Integrable (fun p : Vec d × ℝ =>
        ((Φ0 B) a ((sp1 (d := d)).symm p) (lastIdx (d := d)) - ((sp1 (d := d)).symm p) (lastIdx (d := d))) *
        (f B) ((sp1 (d := d)).symm p)) (volume.prod volume) :=
      (sp1_mp (d := d)).symm.integrable_comp_of_integrable hΦ0_disp_int
    rw [integral_prod _ hint_p]
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    simp_rw [sp1_symm_eq]
    by_cases hℓ : 0 < (ℓ B) y
    · have hfn : (fun t : ℝ => ((Φ0 B) a (coordJoin y (fun _ : Fin 1 => t)) (lastIdx (d := d)) -
          coordJoin y (fun _ : Fin 1 => t) (lastIdx (d := d))) * (f B) (coordJoin y (fun _ : Fin 1 => t))) =
          fun t => cVol (d := d) * (Set.Icc ((L B) y) ((U B) y)).indicator
            (fun t => trapMap ((ℓ B) y) a (t - (c B) y) - (t - (c B) y)) t := by
        funext t
        have heq_last : lastIdx (d := d) = Fin.natAdd d (0 : Fin 1) := by ext; simp [lastIdx]
        have hx_l : coordJoin y (fun _ => t) (lastIdx (d := d)) = t := by
          rw [heq_last, coordJoin, Fin.append_right]
        have hΦ_l : (Φ0 B) a (coordJoin y (fun _ => t)) (lastIdx (d := d)) =
            (c B) y + trapMap ((ℓ B) y) a (t - (c B) y) := by
          dsimp only [Φ0]; rw [coordSplit_coordJoin, if_pos hℓ, heq_last, coordJoin, Fin.append_right]
        rw [hΦ_l, hx_l, (f_fiber B)]
        by_cases ht : t ∈ Set.Icc ((L B) y) ((U B) y)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]; ring
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; ring
      rw [hfn, integral_const_mul,
        ← integral_add_right_eq_self (fun t => (Set.Icc ((L B) y) ((U B) y)).indicator
          (fun t => trapMap ((ℓ B) y) a (t - (c B) y) - (t - (c B) y)) t) ((c B) y)]
      have hsh : (fun u : ℝ => (Set.Icc ((L B) y) ((U B) y)).indicator
          (fun t => trapMap ((ℓ B) y) a (t - (c B) y) - (t - (c B) y)) (u + (c B) y)) =
          (Set.Icc (-((ℓ B) y / 2)) ((ℓ B) y / 2)).indicator (fun u => trapMap ((ℓ B) y) a u - u) := by
        funext u
        have hiff : u + (c B) y ∈ Set.Icc ((L B) y) ((U B) y) ↔ u ∈ Set.Icc (-((ℓ B) y / 2)) ((ℓ B) y / 2) := by
          simp only [Set.mem_Icc, c, ℓ]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases hu : u ∈ Set.Icc (-((ℓ B) y / 2)) ((ℓ B) y / 2)
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mpr hu), add_sub_cancel_right]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hiff.mp hu)]
      rw [hsh, integral_indicator measurableSet_Icc, trapMap_mean_disp_zero hℓ ha, mul_zero]; rfl
    · have h0 : ∀ t : ℝ, ((Φ0 B) a (coordJoin y (fun _ => t)) (lastIdx (d := d)) -
          coordJoin y (fun _ => t) (lastIdx (d := d))) * (f B) (coordJoin y (fun _ => t)) = 0 := fun t => by
        dsimp only [Φ0]; rw [coordSplit_coordJoin, if_neg hℓ, sub_self, zero_mul]
      simp_rw [h0]; simp
  have hΦ0_var_le : (∫ x : Vec (d + 1), ((Φ0 B) a x (lastIdx (d := d)) - x (lastIdx (d := d))) ^ 2 * (f B) x) ≤
      min (a ^ 2) (2 * a ^ 3 * Real.sqrt (((d + 1 : ℕ) : ℝ) / 12)) := by
    refine le_min ?_ ?_
    · calc (∫ x : Vec (d + 1), ((Φ0 B) a x (lastIdx (d := d)) - x (lastIdx (d := d))) ^ 2 * (f B) x)
          ≤ ∫ x : Vec (d + 1), a ^ 2 * (f B) x := by
            refine integral_mono hΦ0_disp_sq_int (hf_law.integrable.const_mul (a ^ 2)) fun x => ?_
            by_cases hfx : (f B) x = 0
            · simp [hfx]
            · rw [← sq_abs]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hΦ0_disp_le x hfx) 2) (hf_law.nonneg x)
        _ = a ^ 2 := by rw [integral_const_mul, hf_law.mass, mul_one]
    · rw [← hE_ℓ_inv, ← integral_const_mul,
        ← (sp1_mp (d := d)).symm.integral_comp', ← (sp1_mp (d := d)).symm.integral_comp']
      have hint1 : Integrable (fun p : Vec d × ℝ =>
          ((Φ0 B) a ((sp1 (d := d)).symm p) (lastIdx (d := d)) - ((sp1 (d := d)).symm p) (lastIdx (d := d))) ^ 2 *
          (f B) ((sp1 (d := d)).symm p)) (volume.prod volume) :=
        (sp1_mp (d := d)).symm.integrable_comp_of_integrable hΦ0_disp_sq_int
      have hint2 : Integrable (fun p : Vec d × ℝ =>
          (2 * a ^ 3) * (((ℓ B) (coordSplit d 1 ((sp1 (d := d)).symm p)).1)⁻¹ *
          (f B) ((sp1 (d := d)).symm p))) (volume.prod volume) :=
        (sp1_mp (d := d)).symm.integrable_comp_of_integrable (hE_ℓ_inv_int.const_mul (2 * a ^ 3))
      rw [integral_prod _ hint1, integral_prod _ hint2]
      refine integral_mono hint1.integral_prod_left hint2.integral_prod_left fun y => ?_
      simp_rw [sp1_symm_eq]
      by_cases hℓ : 0 < (ℓ B) y
      · have hfn1 : (fun t : ℝ => ((Φ0 B) a (coordJoin y (fun _ => t)) (lastIdx (d := d)) -
            coordJoin y (fun _ => t) (lastIdx (d := d))) ^ 2 * (f B) (coordJoin y (fun _ => t))) =
            fun t => cVol (d := d) * (Set.Icc ((L B) y) ((U B) y)).indicator
              (fun t => (trapMap ((ℓ B) y) a (t - (c B) y) - (t - (c B) y)) ^ 2) t := by
          funext t
          have heq_last : lastIdx (d := d) = Fin.natAdd d (0 : Fin 1) := by ext; simp [lastIdx]
          have hx_l : coordJoin y (fun _ => t) (lastIdx (d := d)) = t := by
            rw [heq_last, coordJoin, Fin.append_right]
          have hΦ_l : (Φ0 B) a (coordJoin y (fun _ => t)) (lastIdx (d := d)) =
              (c B) y + trapMap ((ℓ B) y) a (t - (c B) y) := by
            dsimp only [Φ0]; rw [coordSplit_coordJoin, if_pos hℓ, heq_last, coordJoin, Fin.append_right]
          rw [hΦ_l, hx_l, (f_fiber B)]
          by_cases ht : t ∈ Set.Icc ((L B) y) ((U B) y)
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]; ring
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; ring
        have hfn2 : (fun t : ℝ => (2 * a ^ 3) * (((ℓ B) (coordSplit d 1 (coordJoin y (fun _ => t))).1)⁻¹ *
            (f B) (coordJoin y (fun _ => t)))) =
            (Set.Icc ((L B) y) ((U B) y)).indicator (fun _ => 2 * a ^ 3 * ((ℓ B) y)⁻¹ * cVol (d := d)) := by
          funext t; rw [coordSplit_coordJoin, (f_fiber B)]
          by_cases ht : t ∈ Set.Icc ((L B) y) ((U B) y)
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]; ring
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; ring
        rw [hfn1, hfn2, integral_const_mul,
          ← integral_add_right_eq_self (fun t => (Set.Icc ((L B) y) ((U B) y)).indicator
            (fun t => (trapMap ((ℓ B) y) a (t - (c B) y) - (t - (c B) y)) ^ 2) t) ((c B) y)]
        have hsh : (fun u : ℝ => (Set.Icc ((L B) y) ((U B) y)).indicator
            (fun t => (trapMap ((ℓ B) y) a (t - (c B) y) - (t - (c B) y)) ^ 2) (u + (c B) y)) =
            (Set.Icc (-((ℓ B) y / 2)) ((ℓ B) y / 2)).indicator (fun u => (trapMap ((ℓ B) y) a u - u) ^ 2) := by
          funext u
          have hiff : u + (c B) y ∈ Set.Icc ((L B) y) ((U B) y) ↔ u ∈ Set.Icc (-((ℓ B) y / 2)) ((ℓ B) y / 2) := by
            simp only [Set.mem_Icc, c, ℓ]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          by_cases hu : u ∈ Set.Icc (-((ℓ B) y / 2)) ((ℓ B) y / 2)
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mpr hu), add_sub_cancel_right]
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hiff.mp hu)]
        rw [hsh, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
          setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
        change _ ≤ (ENNReal.ofReal ((ℓ B) y)).toReal * _
        rw [ENNReal.toReal_ofReal hℓ.le]
        have hsq := (trapMap_sq_disp_le hℓ ha).trans (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_left hsq hℓ.le
        rw [mul_inv_cancel_left₀ hℓ.ne'] at hmul
        have hC_pos : 0 < cVol (d := d) := by dsimp [cVol]; positivity
        have hmul2 := mul_le_mul_of_nonneg_left hmul hC_pos.le
        have hrhs_eq : (ℓ B) y * (2 * a ^ 3 * ((ℓ B) y)⁻¹ * cVol (d := d)) =
            cVol (d := d) * ((ℓ B) y * (2 * a ^ 3 / (ℓ B) y)) := by field_simp [hℓ.ne']
        rw [hrhs_eq]; exact hmul2
      · have h0 : ∀ t : ℝ, ((Φ0 B) a (coordJoin y (fun _ => t)) (lastIdx (d := d)) -
            coordJoin y (fun _ => t) (lastIdx (d := d))) ^ 2 * (f B) (coordJoin y (fun _ => t)) = 0 := fun t => by
          dsimp only [Φ0]; rw [coordSplit_coordJoin, if_neg hℓ, sub_self, zero_pow (by norm_num), zero_mul]
        simp_rw [h0]; rw [integral_zero]
        refine integral_nonneg fun t => ?_
        rw [coordSplit_coordJoin, (f_fiber B)]
        by_cases ht : t ∈ Set.Icc ((L B) y) ((U B) y)
        · push Not at hℓ; dsimp only [ℓ] at hℓ
          have heq0 : (ℓ B) y = 0 := by dsimp [ℓ]; linarith [ht.1, ht.2]
          simp [heq0]
        · rw [Set.indicator_of_notMem ht]; simp
  exact ⟨hΦ0_disp_int, hΦ0_mean0, hΦ0_disp_sq_int, hΦ0_var_le⟩

private theorem ℓ_pos_ae {d : ℕ} (B : Blk d) :
    ∀ᵐ x ∂LogConcaveEntropy278.densityMeasure volume (f B), 0 < (ℓ B) (coordSplit d 1 x).1 := by
  have hf_iso := (f_iso B)
  have hnull_0 : ∀ i : Fin (d + 1), volume {u : Vec (d + 1) | u i = 0} = 0 := fun i => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i
    have hS : MeasurableSet {u : Vec (d + 1) | u i = 0} :=
      measurableSet_eq_fun (continuous_apply i).measurable measurable_const
    have hpre : volume {u : Vec (d + 1) | u i = 0} = (volume.prod volume) (e '' {u | u i = 0}) := by
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable (e.measurableSet_image.mpr hS),
        Set.preimage_image_eq _ e.injective]
    rw [hpre, Measure.prod_apply_symm (e.measurableSet_image.mpr hS)]
    have h0 : ∀ y : Fin d → ℝ, volume ((fun t : ℝ => (t, y)) ⁻¹' (e '' {u | u i = 0})) = 0 := fun y => by
      have hslice : (fun t : ℝ => (t, y)) ⁻¹' (e '' {u | u i = 0}) = {0} := by
        ext t; simp only [Set.mem_preimage, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨u, hu, heq⟩; have : u i = t := congrArg Prod.fst heq; have hu' : u i = 0 := hu; linarith
        · rintro rfl; exact ⟨e.symm (0, y), piFinSuccAbove_symm_same i 0 y, e.apply_symm_apply _⟩
      rw [hslice, Real.volume_singleton]
    simp [h0]
  have hzero_vol : volume {x : Vec (d + 1) | (f B) x ≠ 0 ∧ (ℓ B) (coordSplit d 1 x).1 ≤ 0} = 0 := by
    have hsub : {x : Vec (d + 1) | (f B) x ≠ 0 ∧ (ℓ B) (coordSplit d 1 x).1 ≤ 0} ⊆
        (LogConcaveEntropy278.Affine.inverse (Acube B) (bcube B)) ⁻¹'
          (⋃ i : Fin (d + 1), {u : Vec (d + 1) | u i = 0}) := by
      intro x ⟨hfx, hℓle⟩
      set u := LogConcaveEntropy278.Affine.inverse (Acube B) (bcube B) x
      have hxu : (Acube B) u + (bcube B) = x := by simp [u, LogConcaveEntropy278.Affine.inverse_apply]
      have hu_mem : u ∈ unitCube (d + 1) := by
        rw [← hxu, (f_on_cube B) u] at hfx; by_contra hnot; exact hfx (Set.indicator_of_notMem hnot _)
      have hrg_le : rangeGap (by omega : 1 ≤ d + 1) u ≤ 0 := by
        rw [← hxu, (ℓ_on_cube B) u] at hℓle; exact nonpos_of_mul_nonpos_right hℓle (by positivity)
      have hinf0 : Finset.univ.inf' hne u = 0 := by
        have hsup1 : Finset.univ.sup' hne u ≤ 1 := Finset.sup'_le _ _ fun j _ => (hu_mem j (Set.mem_univ _)).2
        have hinf_nn : 0 ≤ Finset.univ.inf' hne u := Finset.le_inf' _ _ fun j _ => (hu_mem j (Set.mem_univ _)).1
        dsimp only [rangeGap] at hrg_le; linarith
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne u
      exact Set.mem_iUnion.mpr ⟨i₀, by change u i₀ = 0; linarith⟩
    refine measure_mono_null hsub ?_
    have hnull_u : volume (⋃ i : Fin (d + 1), {u : Vec (d + 1) | u i = 0}) = 0 := measure_iUnion_null hnull_0
    have hinv := congrArg (fun μ => μ (⋃ i : Fin (d + 1), {u : Vec (d + 1) | u i = 0}))
      (LogConcaveEntropy278.Affine.map_inverse_volume (Acube B) (bcube B))
    rw [Measure.map_apply (LogConcaveEntropy278.Affine.inverse (Acube B) (bcube B)).measurable
      (MeasurableSet.iUnion fun i => measurableSet_eq_fun (continuous_apply i).measurable measurable_const)] at hinv
    simp only [Measure.smul_apply, hnull_u, smul_zero] at hinv
    exact hinv
  rw [LogConcaveEntropy278.densityMeasure, ae_withDensity_iff hf_iso.logLaw.upper.measurable.ennreal_ofReal]
  have hnot : ∀ᵐ x : Vec (d + 1), ¬ ((f B) x ≠ 0 ∧ (ℓ B) (coordSplit d 1 x).1 ≤ 0) := by
    rw [ae_iff]
    have : {x : Vec (d + 1) | ¬ ¬ ((f B) x ≠ 0 ∧ (ℓ B) (coordSplit d 1 x).1 ≤ 0)} =
        {x : Vec (d + 1) | (f B) x ≠ 0 ∧ (ℓ B) (coordSplit d 1 x).1 ≤ 0} := by ext x; simp only [Set.mem_ofPred_eq, not_not]
    rw [this]; exact hzero_vol
  filter_upwards [hnot] with x hx hfx_ne
  exact not_le.mp fun hle => hx ⟨fun h => hfx_ne (by simp [h]), hle⟩

private theorem trapGain_integrable {d : ℕ} (B : Blk d) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Vec (d + 1) => trapGain (2 * a / (ℓ B) (coordSplit d 1 x).1) * (f B) x) volume := by
  have hf_iso := (f_iso B)
  have hf_law := hf_iso.logLaw.law
  obtain ⟨_, _, hE_ℓ_inv_int, _⟩ := (chord_moments B)
  have hdom : Integrable (fun x : Vec (d + 1) =>
      (2 * a) * (((ℓ B) (coordSplit d 1 x).1)⁻¹ * (f B) x) + (1 : ℝ) * (f B) x) volume :=
    (hE_ℓ_inv_int.const_mul (2 * a)).add (hf_law.integrable.const_mul 1)
  have hℓ_m : Measurable (fun x : Vec (d + 1) => (ℓ B) (coordSplit d 1 x).1) :=
    (ℓ_cont B).measurable.comp (measurable_fst.comp (LogConcaveEntropy278.split d 1).measurable)
  have htg_m : Measurable trapGain := by
    unfold trapGain
    exact ((measurable_const.max measurable_id).log).add
      (measurable_const.mul (measurable_id.min measurable_id.inv))
  refine hdom.mono' ((htg_m.comp (measurable_const.div hℓ_m)).mul hf_iso.logLaw.upper.measurable).aestronglyMeasurable
    (.of_forall fun x => ?_)
  by_cases hfx : (f B) x = 0
  · simp [hfx]
  · set y := (coordSplit d 1 x).1
    set t := (coordSplit d 1 x).2 0
    have hx_join : x = coordJoin y (fun _ => t) := by
      have h1 : (coordSplit d 1 x).2 = fun _ : Fin 1 => t := by funext i; fin_cases i; rfl
      rw [← coordJoin_coordSplit (d := d) (k := 1) x, h1]
    have ht : t ∈ Set.Icc ((L B) y) ((U B) y) := by
      rw [hx_join, (f_fiber B)] at hfx; by_contra hnot; exact hfx (Set.indicator_of_notMem hnot _)
    have hℓ_nn : 0 ≤ (ℓ B) y := by dsimp [ℓ]; linarith [ht.1, ht.2]
    rcases hℓ_nn.eq_or_lt with h0 | hp
    · simp [← h0, trapGain, hf_law.nonneg x]
    · have hv : 0 < 2 * a / (ℓ B) y := div_pos (by positivity) hp
      rw [Real.norm_of_nonneg (mul_nonneg (trapGain_nonneg hv) (hf_law.nonneg x))]
      have htg_le : trapGain (2 * a / (ℓ B) y) ≤ 2 * a / (ℓ B) y + 1 := by
        unfold trapGain
        have hlog := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 (2 * a / (ℓ B) y)))
        have hmax_le : max 1 (2 * a / (ℓ B) y) ≤ 1 + 2 * a / (ℓ B) y := max_le (by linarith) (by linarith)
        have hmin_le : min (2 * a / (ℓ B) y) (2 * a / (ℓ B) y)⁻¹ ≤ 1 := by
          rcases le_total (2 * a / (ℓ B) y) 1 with h1 | h1
          · exact (min_le_left _ _).trans h1
          · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h1)
        linarith
      have hmul := mul_le_mul_of_nonneg_right htg_le (hf_law.nonneg x)
      have heq1 : (2 * a / (ℓ B) y + 1) * (f B) x = 2 * a * (((ℓ B) y)⁻¹ * (f B) x) + 1 * (f B) x := by ring
      linarith

private theorem g0_entropy_gain {d : ℕ} (B : Blk d) {a : ℝ} (ha : 0 < a) :
    (1 / (32 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) ≤
      diffEntropy ((g0 B) a) - diffEntropy (f B) ∧
    Real.log (a * Real.sqrt ((d + 1 : ℕ) : ℝ)) - Real.log (2 * Real.sqrt 3) ≤
      diffEntropy ((g0 B) a) - diffEntropy (f B) := by
  have hf_iso := (f_iso B)
  have hf_law := hf_iso.logLaw.law
  have hg0_lc := (g0_logConcave B) ha
  have hC_pos : 0 < cVol (d := d) := by dsimp [cVol]; positivity
  have hsqrtm_pos : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hE_ℓ, hE_ℓ_le, _, _⟩ := (chord_moments B)
  have htg_int := (trapGain_integrable B) ha
  have hEnt0_eq : diffEntropy ((g0 B) a) - diffEntropy (f B) =
      ∫ x : Vec (d + 1), trapGain (2 * a / (ℓ B) (coordSplit d 1 x).1) * (f B) x := by
    have hdiff : diffEntropy ((g0 B) a) - diffEntropy (f B) =
        ∫ x : Vec (d + 1), ((f B) x * Real.log ((f B) x) - (g0 B) a x * Real.log ((g0 B) a x)) := by
      rw [diffEntropy, diffEntropy, LogConcaveEntropy278.entropy, LogConcaveEntropy278.entropy,
        integral_sub hf_law.logInt hg0_lc.law.logInt]; ring
    have hdiff_int : Integrable (fun x : Vec (d + 1) =>
        (f B) x * Real.log ((f B) x) - (g0 B) a x * Real.log ((g0 B) a x)) volume :=
      hf_law.logInt.sub hg0_lc.law.logInt
    have hcomp_diff : Integrable (fun p : Vec d × ℝ =>
        (f B) ((sp1 (d := d)).symm p) * Real.log ((f B) ((sp1 (d := d)).symm p)) -
        (g0 B) a ((sp1 (d := d)).symm p) * Real.log ((g0 B) a ((sp1 (d := d)).symm p)))
        (volume.prod volume) :=
      (sp1_mp (d := d)).symm.integrable_comp_of_integrable hdiff_int
    have hcomp_tg : Integrable (fun p : Vec d × ℝ =>
        trapGain (2 * a / (ℓ B) (coordSplit d 1 ((sp1 (d := d)).symm p)).1) *
        (f B) ((sp1 (d := d)).symm p)) (volume.prod volume) :=
      (sp1_mp (d := d)).symm.integrable_comp_of_integrable htg_int
    rw [hdiff, ← (sp1_mp (d := d)).symm.integral_comp', ← (sp1_mp (d := d)).symm.integral_comp',
      integral_prod _ hcomp_diff, integral_prod _ hcomp_tg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp_rw [sp1_symm_eq]
    by_cases hℓ : 0 < (ℓ B) y
    · set ℓv := (ℓ B) y; set cv := (c B) y
      have hlaw_t := trapDens_law hℓ ha
      have hfl_eq : (fun t : ℝ => (f B) (coordJoin y (fun _ => t)) * Real.log ((f B) (coordJoin y (fun _ => t)))) =
          (Set.Icc ((L B) y) ((U B) y)).indicator (fun _ => cVol (d := d) * Real.log (cVol (d := d))) := by
        funext t; rw [(f_fiber B)]; by_cases ht : t ∈ Set.Icc ((L B) y) ((U B) y) <;> simp [ht]
      have hfl_int : Integrable (fun t : ℝ => (f B) (coordJoin y (fun _ => t)) * Real.log ((f B) (coordJoin y (fun _ => t)))) volume :=
        hfl_eq ▸ (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hgl_eq : (fun t : ℝ => (g0 B) a (coordJoin y (fun _ => t)) * Real.log ((g0 B) a (coordJoin y (fun _ => t)))) =
          fun t => (cVol (d := d) * ℓv) * (trapDens ℓv a (t - cv) * Real.log (trapDens ℓv a (t - cv))) +
            ((cVol (d := d) * ℓv) * Real.log (cVol (d := d) * ℓv)) * trapDens ℓv a (t - cv) := by
        funext t; rw [(g0_fiber B) ha, if_pos hℓ]
        rcases (trapDens_nonneg hℓ ha (t - cv)).eq_or_lt with h0 | hp
        · rw [← h0]; simp
        · rw [Real.log_mul (by positivity) hp.ne']; ring
      have hgl_int : Integrable (fun t : ℝ => (g0 B) a (coordJoin y (fun _ => t)) * Real.log ((g0 B) a (coordJoin y (fun _ => t)))) volume :=
        hgl_eq ▸ ((hlaw_t.logInt.const_mul _).comp_sub_right cv).add ((hlaw_t.integrable.const_mul _).comp_sub_right cv)
      rw [integral_sub hfl_int hgl_int, hfl_eq, hgl_eq,
        integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
      change (ENNReal.ofReal ℓv).toReal * _ - _ = _
      rw [ENNReal.toReal_ofReal hℓ.le,
        integral_add ((hlaw_t.logInt.const_mul _).comp_sub_right cv) ((hlaw_t.integrable.const_mul _).comp_sub_right cv),
        integral_sub_right_eq_self (fun u => (cVol (d := d) * ℓv) * (trapDens ℓv a u * Real.log (trapDens ℓv a u))) cv,
        integral_sub_right_eq_self (fun u => ((cVol (d := d) * ℓv) * Real.log (cVol (d := d) * ℓv)) * trapDens ℓv a u) cv,
        integral_const_mul, integral_const_mul, hlaw_t.mass, mul_one]
      have htermR : (∫ t : ℝ, trapGain (2 * a / (ℓ B) (coordSplit d 1 (coordJoin y (fun _ => t))).1) *
          (f B) (coordJoin y (fun _ => t))) = cVol (d := d) * ℓv * trapGain (2 * a / ℓv) := by
        have heq : (fun t : ℝ => trapGain (2 * a / (ℓ B) (coordSplit d 1 (coordJoin y (fun _ => t))).1) *
            (f B) (coordJoin y (fun _ => t))) =
            (Set.Icc ((L B) y) ((U B) y)).indicator (fun _ => trapGain (2 * a / ℓv) * cVol (d := d)) := by
          funext t; rw [coordSplit_coordJoin, (f_fiber B)]
          by_cases ht : t ∈ Set.Icc ((L B) y) ((U B) y) <;> simp [ht, ℓv]
        rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Icc]
        change (ENNReal.ofReal ℓv).toReal * _ = _
        rw [ENNReal.toReal_ofReal hℓ.le]; ring
      rw [htermR]
      have hent := trapDens_entropy hℓ ha
      rw [LogConcaveEntropy278.entropy] at hent
      have hint_eq : (∫ x : ℝ, trapDens ℓv a x * Real.log (trapDens ℓv a x)) =
          -(Real.log ℓv + trapGain (2 * a / ℓv)) := by linarith
      have hlogmul := Real.log_mul hC_pos.ne' hℓ.ne'
      change ℓv * (cVol (d := d) * Real.log (cVol (d := d))) - _ = _
      rw [hlogmul, hint_eq]; ring
    · have hnull : ∀ᵐ t : ℝ, t ≠ (L B) y := by rw [ae_iff]; simp
      have hl0 : (∫ t : ℝ, ((f B) (coordJoin y (fun _ => t)) * Real.log ((f B) (coordJoin y (fun _ => t))) -
          (g0 B) a (coordJoin y (fun _ => t)) * Real.log ((g0 B) a (coordJoin y (fun _ => t))))) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hnull] with t ht
        rw [(f_fiber B), (g0_fiber B) ha, if_neg hℓ]
        have hnot : t ∉ Set.Icc ((L B) y) ((U B) y) := fun ⟨h1, h2⟩ => by
          push Not at hℓ; dsimp only [ℓ] at hℓ; exact ht (by linarith)
        rw [Set.indicator_of_notMem hnot]; simp
      have hr0 : (∫ t : ℝ, trapGain (2 * a / (ℓ B) (coordSplit d 1 (coordJoin y (fun _ => t))).1) *
          (f B) (coordJoin y (fun _ => t))) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hnull] with t ht
        rw [(f_fiber B)]
        have hnot : t ∉ Set.Icc ((L B) y) ((U B) y) := fun ⟨h1, h2⟩ => by
          push Not at hℓ; dsimp only [ℓ] at hℓ; exact ht (by linarith)
        rw [Set.indicator_of_notMem hnot]; simp
      rw [hl0, hr0]
  set E := ∫ x : Vec (d + 1), (ℓ B) (coordSplit d 1 x).1 * (f B) x
  have hE_pos : 0 < E := by rw [hE_ℓ]; positivity
  have hℓ_m : Measurable (fun x : Vec (d + 1) => (ℓ B) (coordSplit d 1 x).1) :=
    (ℓ_cont B).measurable.comp (measurable_fst.comp (LogConcaveEntropy278.split d 1).measurable)
  have hℓ_int : Integrable (fun x : Vec (d + 1) => (ℓ B) (coordSplit d 1 x).1 * (f B) x) volume := by
    refine (hf_law.integrable.const_mul (2 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)))).mono'
      (hℓ_m.mul hf_iso.logLaw.upper.measurable).aestronglyMeasurable (.of_forall fun x => ?_)
    by_cases hfx : (f B) x = 0
    · simp [hfx]
    · set u := LogConcaveEntropy278.Affine.inverse (Acube B) (bcube B) x
      have hxu : (Acube B) u + (bcube B) = x := by simp [u, LogConcaveEntropy278.Affine.inverse_apply]
      have hu_mem : u ∈ unitCube (d + 1) := by
        rw [← hxu, (f_on_cube B) u] at hfx; by_contra hnot; exact hfx (Set.indicator_of_notMem hnot _)
      have hrg0 : 0 ≤ rangeGap (by omega : 1 ≤ d + 1) u := by
        dsimp only [rangeGap]
        linarith [Finset.sup'_le hne u fun j _ => (hu_mem j (Set.mem_univ _)).2,
          Finset.le_inf' hne u fun j _ => (hu_mem j (Set.mem_univ _)).1]
      have hrg1 : rangeGap (by omega : 1 ≤ d + 1) u ≤ 1 := by
        dsimp only [rangeGap]
        linarith [(Finset.inf'_le u (Finset.mem_univ 0)).trans (Finset.le_sup' u (Finset.mem_univ 0))]
      rw [← hxu, (ℓ_on_cube B) u, Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_law.nonneg _))]
      exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 < 2 * Real.sqrt (3 * ((d + 1 : ℕ) : ℝ)) by positivity])
        (hf_law.nonneg _)
  constructor
  · -- Lower bound 1 via Markov `μf {ℓ ≤ 2 E} ≥ 1/2`:
    let μf := LogConcaveEntropy278.densityMeasure volume (f B)
    have : IsProbabilityMeasure μf := hf_law.prob
    let Good : Set (Vec (d + 1)) := {x | 0 < (ℓ B) (coordSplit d 1 x).1 ∧ (ℓ B) (coordSplit d 1 x).1 ≤ 2 * E}
    have hGood_m : MeasurableSet Good :=
      (measurableSet_lt measurable_const hℓ_m).inter (measurableSet_le hℓ_m measurable_const)
    have hℓ_int_μf : Integrable (fun x : Vec (d + 1) => (ℓ B) (coordSplit d 1 x).1) μf :=
      hf_law.integrable_iff.mpr hℓ_int
    have hGood_mass : (1 / 2 : ℝ) ≤ μf.real Good := by
      have hbad_le : (2 * E) * μf.real {x | 2 * E < (ℓ B) (coordSplit d 1 x).1} ≤ E := by
        have h1 : (∫ x in {x | 2 * E < (ℓ B) (coordSplit d 1 x).1}, (2 * E : ℝ) ∂μf) ≤
            ∫ x in {x | 2 * E < (ℓ B) (coordSplit d 1 x).1}, (ℓ B) (coordSplit d 1 x).1 ∂μf :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top μf _)) hℓ_int_μf.integrableOn
            (measurableSet_lt measurable_const hℓ_m) fun x hx => hx.le
        have h2 : (∫ x in {x | 2 * E < (ℓ B) (coordSplit d 1 x).1}, (ℓ B) (coordSplit d 1 x).1 ∂μf) ≤ E := by
          rw [show E = ∫ x, (ℓ B) (coordSplit d 1 x).1 ∂μf from (hf_law.integral _).symm]
          exact setIntegral_le_integral hℓ_int_μf ((ℓ_pos_ae B).mono fun _ h => h.le)
        rw [setIntegral_const, smul_eq_mul, mul_comm] at h1; exact h1.trans h2
      have hbad_half : μf.real {x | 2 * E < (ℓ B) (coordSplit d 1 x).1} ≤ 1 / 2 := by nlinarith
      have hcompl : μf.real Good + μf.real {x | 2 * E < (ℓ B) (coordSplit d 1 x).1} = 1 := by
        have hdisj : Disjoint Good {x | 2 * E < (ℓ B) (coordSplit d 1 x).1} := by
          rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, show 2 * E < (ℓ B) (coordSplit d 1 x).1 from hx2]
        have hunion_ae : μf (Good ∪ {x | 2 * E < (ℓ B) (coordSplit d 1 x).1}) = 1 := by
          rw [← measure_univ (μ := μf)]
          refine measure_congr ?_
          filter_upwards [(ℓ_pos_ae B)] with x hx
          simp only [Set.mem_union, Set.mem_univ, iff_true, Good, Set.mem_ofPred_eq]
          rcases le_or_gt ((ℓ B) (coordSplit d 1 x).1) (2 * E) with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr h
        have hadd := measureReal_union hdisj (measurableSet_lt measurable_const hℓ_m)
          (measure_ne_top μf _) (measure_ne_top μf _)
        rw [← hadd, Measure.real, hunion_ae, ENNReal.toReal_one]
      linarith
    rw [hEnt0_eq, ← hf_law.integral]
    have htg_int_μf : Integrable (fun x => trapGain (2 * a / (ℓ B) (coordSplit d 1 x).1)) μf :=
      hf_law.integrable_iff.mpr htg_int
    set v0 := a * Real.sqrt ((d + 1 : ℕ) : ℝ) / (4 * Real.sqrt 3)
    have hv0_pos : 0 < v0 := by positivity
    have hstep1 : trapGain v0 * μf.real Good ≤ ∫ x, trapGain (2 * a / (ℓ B) (coordSplit d 1 x).1) ∂μf := by
      calc trapGain v0 * μf.real Good
          = ∫ _x in Good, trapGain v0 ∂μf := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Good, trapGain (2 * a / (ℓ B) (coordSplit d 1 x).1) ∂μf := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top μf _)) htg_int_μf.integrableOn
              hGood_m fun x hx => trapGain_mono hv0_pos (div_pos (by positivity) hx.1) ?_
            have h2E : (ℓ B) (coordSplit d 1 x).1 ≤ 2 * (4 * Real.sqrt (3 / ((d + 1 : ℕ) : ℝ))) :=
              hx.2.trans (mul_le_mul_of_nonneg_left hE_ℓ_le (by norm_num))
            calc v0 = 2 * a / (2 * (4 * Real.sqrt (3 / ((d + 1 : ℕ) : ℝ)))) := by
                    dsimp only [v0]; rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
                    field_simp [hsqrt3_pos.ne', hsqrtm_pos.ne']
              _ ≤ 2 * a / (ℓ B) (coordSplit d 1 x).1 := div_le_div_of_nonneg_left (by positivity) hx.1 h2E
        _ ≤ ∫ x, trapGain (2 * a / (ℓ B) (coordSplit d 1 x).1) ∂μf :=
            setIntegral_le_integral htg_int_μf ((ℓ_pos_ae B).mono fun x hx => trapGain_nonneg (div_pos (by positivity) hx))
    have hconc_log : (1 / (4 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) ≤
        Real.log (1 + v0) := by
      set β := (1 : ℝ) / (4 * Real.sqrt 3)
      have hβ1 : β ≤ 1 := by
        dsimp only [β]; rw [div_le_one (by positivity)]
        linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3)]
      have hcomb : 1 + v0 = (1 - β) * 1 + β * (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
        dsimp only [v0, β]; ring
      rw [hcomb]
      have h1 := log_concave_two (x := 1) (y := 1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ))
        (α := 1 - β) (β := β)
        (show (0 : ℝ) < 1 by norm_num) (show 0 < 1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ) by positivity)
        (sub_nonneg.mpr hβ1) (by positivity) (by ring)
      simp only [Real.log_one, mul_zero, zero_add] at h1
      exact h1
    have hq := trapGain_ge_quarter_log_one_add hv0_pos
    have hfinal : (1 / (32 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) ≤
        trapGain v0 * (1 / 2 : ℝ) := by
      have h1 : (1 / (16 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) ≤ trapGain v0 := by
        have hstep : (1 / 4 : ℝ) * ((1 / (4 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ))) =
            (1 / (16 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) := by ring
        linarith [hconc_log, hq, hstep]
      have h2 : (1 / (32 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) =
          ((1 / (16 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ))) * (1 / 2 : ℝ) := by ring
      linarith
    exact hfinal.trans ((mul_le_mul_of_nonneg_left hGood_mass (trapGain_nonneg hv0_pos)).trans hstep1)
  · -- Lower bound 2 via `log(ℓ/E) ≤ ℓ/E - 1`:
    rw [hEnt0_eq]
    have hlow_int : Integrable (fun x : Vec (d + 1) =>
        (Real.log (2 * a / E) - ((ℓ B) (coordSplit d 1 x).1 / E - 1)) * (f B) x) volume :=
      ((hf_law.integrable.const_mul (Real.log (2 * a / E) + 1)).sub (hℓ_int.const_mul E⁻¹)).congr
        (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    have hmono : (∫ x : Vec (d + 1), (Real.log (2 * a / E) - ((ℓ B) (coordSplit d 1 x).1 / E - 1)) * (f B) x) ≤
        ∫ x : Vec (d + 1), trapGain (2 * a / (ℓ B) (coordSplit d 1 x).1) * (f B) x := by
      refine integral_mono_ae hlow_int htg_int ?_
      have hae : ∀ᵐ x : Vec (d + 1), (f B) x ≠ 0 → 0 < (ℓ B) (coordSplit d 1 x).1 := by
        have h1 := (ℓ_pos_ae B)
        rw [LogConcaveEntropy278.densityMeasure, ae_withDensity_iff hf_iso.logLaw.upper.measurable.ennreal_ofReal] at h1
        filter_upwards [h1] with x hx hfx
        exact hx (fun h0 => hfx (le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (hf_law.nonneg x)))
      filter_upwards [hae] with x hx
      by_cases hfx : (f B) x = 0
      · simp [hfx]
      · have hℓp : 0 < (ℓ B) (coordSplit d 1 x).1 := hx hfx
        apply mul_le_mul_of_nonneg_right _ (hf_law.nonneg x)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hℓp hE_pos)
        have h2 : Real.log (2 * a / E) - Real.log ((ℓ B) (coordSplit d 1 x).1 / E) =
            Real.log (2 * a / (ℓ B) (coordSplit d 1 x).1) := by
          rw [Real.log_div (by positivity) hE_pos.ne', Real.log_div hℓp.ne' hE_pos.ne',
            Real.log_div (by positivity) hℓp.ne']; ring
        linarith [trapGain_ge_log (div_pos (by positivity : 0 < 2 * a) hℓp)]
    have hlow_val : (∫ x : Vec (d + 1), (Real.log (2 * a / E) - ((ℓ B) (coordSplit d 1 x).1 / E - 1)) * (f B) x) =
        Real.log (2 * a / E) := by
      have hfn : (fun x : Vec (d + 1) => (Real.log (2 * a / E) - ((ℓ B) (coordSplit d 1 x).1 / E - 1)) * (f B) x) =
          fun x => (Real.log (2 * a / E) + 1) * (f B) x - E⁻¹ * ((ℓ B) (coordSplit d 1 x).1 * (f B) x) := by
        funext x; ring
      rw [hfn, integral_sub (hf_law.integrable.const_mul _) (hℓ_int.const_mul _),
        integral_const_mul, integral_const_mul, hf_law.mass, mul_one]
      change Real.log (2 * a / E) + 1 - E⁻¹ * E = Real.log (2 * a / E)
      rw [inv_mul_cancel₀ hE_pos.ne']; ring
    rw [hlow_val] at hmono
    have hlog_ge : Real.log (a * Real.sqrt ((d + 1 : ℕ) : ℝ)) - Real.log (2 * Real.sqrt 3) ≤
        Real.log (2 * a / E) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have h1 : a * Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 3) =
          2 * a / (4 * Real.sqrt (3 / ((d + 1 : ℕ) : ℝ))) := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp [hsqrt3_pos.ne', hsqrtm_pos.ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) hE_pos hE_ℓ_le
    exact hlog_ge.trans hmono

end Blk

/-- Single-block lower bound construction on `Vec m` (`m ≥ 1`, `a > 0`):
produces an isotropic log-concave `f`, a log-concave target `g` (also isotropic when `iso = true`
and `a ≤ 1 / 64`), and a measurable deterministic transport map `Φ : Vec m → Vec m` pushing `f`
forward to `g`, moving ONLY the last coordinate `⟨m - 1, _⟩` with mean `0`, variance bounded by
`(9.2)` (plus the rescaling term when `iso = true`), and entropy gain bounded below by `(9.3)`. -/
private theorem single_block_construction {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a)
    (iso : Bool) (ha_iso : iso = true → a ≤ 1 / 64) :
    ∃ (f g : Vec m → ℝ) (Φ : Vec m → Vec m),
      IsotropicLogConcave f ∧
      LogConcaveDensity g ∧
      (iso = true → IsotropicLogConcave g) ∧
      Measurable Φ ∧
      (LogConcaveEntropy278.densityMeasure volume f).map Φ =
        LogConcaveEntropy278.densityMeasure volume g ∧
      (∀ x : Vec m, ∀ i : Fin m, i ≠ ⟨m - 1, by omega⟩ → Φ x i = x i) ∧
      Integrable (fun x : Vec m => (Φ x ⟨m - 1, by omega⟩ - x ⟨m - 1, by omega⟩) * f x) volume ∧
      (∫ x : Vec m, (Φ x ⟨m - 1, by omega⟩ - x ⟨m - 1, by omega⟩) * f x) = 0 ∧
      Integrable (fun x : Vec m => (Φ x ⟨m - 1, by omega⟩ - x ⟨m - 1, by omega⟩) ^ 2 * f x) volume ∧
      (∫ x : Vec m, (Φ x ⟨m - 1, by omega⟩ - x ⟨m - 1, by omega⟩) ^ 2 * f x) ≤
        (if iso then
          2 * min (a ^ 2) (2 * a ^ 3 * Real.sqrt ((m : ℝ) / 12)) + a ^ 4 / 18
        else
          min (a ^ 2) (2 * a ^ 3 * Real.sqrt ((m : ℝ) / 12))) ∧
      max ((1 / (64 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt (m : ℝ)))
          (Real.log (a * Real.sqrt (m : ℝ)) - (Real.log (2 * Real.sqrt 3) + 1)) ≤
        diffEntropy g - diffEntropy f := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, by omega⟩
  obtain ⟨B⟩ := Blk.exists_blk d
  have hlast_eq : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = Blk.lastIdx (d := d) := by ext; simp [Blk.lastIdx]
  rw [hlast_eq]
  have hf_iso := (Blk.f_iso B)
  have hf_law := hf_iso.logLaw.law
  have hg0_lc := (Blk.g0_logConcave B) ha
  obtain ⟨hg0_mean, hg0_cov⟩ := (Blk.g0_mean_cov B) ha
  obtain ⟨hΦ0_disp_int, hΦ0_mean0, hΦ0_disp_sq_int, hΦ0_var_le⟩ := (Blk.Φ0_disp_moments B) ha
  obtain ⟨hEnt0_bound1, hEnt0_bound2⟩ := (Blk.g0_entropy_gain B) ha
  have hsqrtm_pos : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  cases iso with
  | false =>
    refine ⟨(Blk.f B), (Blk.g0 B) a, (Blk.Φ0 B) a, hf_iso, hg0_lc, fun h => absurd h (by decide),
      (Blk.Φ0_measurable B) a, (Blk.Φ0_pushforward B) ha, (Blk.Φ0_only_last B) a, hΦ0_disp_int, hΦ0_mean0,
      hΦ0_disp_sq_int, by simpa using hΦ0_var_le, ?_⟩
    refine max_le ?_ ?_
    · have hlog_nn : 0 ≤ Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) :=
        Real.log_nonneg (by linarith [mul_pos ha hsqrtm_pos])
      have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hc_le : 1 / (64 * Real.sqrt 3) ≤ 1 / (32 * Real.sqrt 3) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      exact (mul_le_mul_of_nonneg_right hc_le hlog_nn).trans hEnt0_bound1
    · linarith [hEnt0_bound2]
  | true =>
    have ha_small : a ≤ 1 / 64 := ha_iso rfl
    let α : ℝ := Real.sqrt (1 + a ^ 2 / 3)
    have hα_ge1 : 1 ≤ α := Real.one_le_sqrt.mpr (by linarith [sq_nonneg a])
    have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
    have hα_sq : α ^ 2 = 1 + a ^ 2 / 3 := Real.sq_sqrt (by positivity)
    let scaleLast : Vec (d + 1) ≃ₗ[ℝ] Vec (d + 1) :=
      { toFun := fun x i => if i = Blk.lastIdx (d := d) then α⁻¹ * x i else x i
        invFun := fun x i => if i = Blk.lastIdx (d := d) then α * x i else x i
        map_add' := fun x y => by funext i; by_cases h : i = Blk.lastIdx (d := d) <;> simp [h, mul_add]
        map_smul' := fun c x => by funext i; by_cases h : i = Blk.lastIdx (d := d) <;> simp [h]; ring
        left_inv := fun x => by funext i; by_cases h : i = Blk.lastIdx (d := d) <;> simp [h, mul_inv_cancel_left₀ hα_pos.ne']
        right_inv := fun x => by funext i; by_cases h : i = Blk.lastIdx (d := d) <;> simp [h, inv_mul_cancel_left₀ hα_pos.ne'] }
    have hmat_scale : LogConcaveEntropy278.Affine.mat scaleLast =
        Matrix.diagonal (fun i : Fin (d + 1) => if i = Blk.lastIdx (d := d) then α⁻¹ else 1) := by
      ext i j
      simp only [LogConcaveEntropy278.Affine.mat, LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
      change (if i = Blk.lastIdx (d := d) then α⁻¹ * Pi.single (M := fun _ : Fin (d + 1) => ℝ) j 1 i
        else Pi.single (M := fun _ : Fin (d + 1) => ℝ) j 1 i) = _
      by_cases hij : i = j
      · subst hij; by_cases hi : i = Blk.lastIdx (d := d) <;> simp [hi]
      · by_cases hi : i = Blk.lastIdx (d := d)
        · rw [if_pos hi, if_neg hij, Pi.single_eq_of_ne hij, mul_zero]
        · rw [if_neg hi, if_neg hij, Pi.single_eq_of_ne hij]
    have hdet_scale : (scaleLast : Vec (d + 1) →ₗ[ℝ] Vec (d + 1)).det = α⁻¹ := by
      rw [← LogConcaveEntropy278.Affine.mat_det, hmat_scale, Matrix.det_diagonal]
      rw [Finset.prod_eq_single (Blk.lastIdx (d := d))]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    let g1 : Vec (d + 1) → ℝ := LogConcaveEntropy278.Affine.transform scaleLast 0 ((Blk.g0 B) a)
    let Φ1 : Vec (d + 1) → Vec (d + 1) := fun x => scaleLast ((Blk.Φ0 B) a x)
    have hg1_lc : LogConcaveDensity g1 := by
      have hcont_inv : Continuous (fun y : Vec (d + 1) => scaleLast.symm y) :=
        scaleLast.symm.toContinuousLinearEquiv.continuous
      refine ⟨fun y => div_nonneg (hg0_lc.nonneg _) (abs_nonneg _),
        (LogConcaveEntropy278.Affine.integral_transform scaleLast 0 ((Blk.g0 B) a)).trans hg0_lc.mass, ?_, ?_⟩
      · exact ((((Blk.g0_cont B) a).comp (hcont_inv.comp (continuous_id.sub continuous_const))).div_const _).upperSemicontinuous
      · have hdet_pos : 0 < |(scaleLast : Vec (d + 1) →ₗ[ℝ] Vec (d + 1)).det| :=
          abs_pos.mpr (by rw [hdet_scale]; exact (inv_pos.mpr hα_pos).ne')
        refine ⟨?_, ?_⟩
        · intro x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hsum
          change 0 < (Blk.g0 B) a (scaleLast.symm (c₁ • x₁ + c₂ • x₂ - 0)) / _
          rw [sub_zero, map_add, map_smul, map_smul]
          refine div_pos (hg0_lc.concave.1 ?_ ?_ hc₁ hc₂ hsum) hdet_pos
          · have h1 : 0 < (Blk.g0 B) a (scaleLast.symm (x₁ - 0)) / _ := hx₁
            rw [sub_zero] at h1; exact (div_pos_iff_of_pos_right hdet_pos).mp h1
          · have h2 : 0 < (Blk.g0 B) a (scaleLast.symm (x₂ - 0)) / _ := hx₂
            rw [sub_zero] at h2; exact (div_pos_iff_of_pos_right hdet_pos).mp h2
        · intro x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hsum
          have h1 : 0 < (Blk.g0 B) a (scaleLast.symm x₁) := by
            have hx1 : 0 < (Blk.g0 B) a (scaleLast.symm (x₁ - 0)) / _ := hx₁
            rw [sub_zero] at hx1; exact (div_pos_iff_of_pos_right hdet_pos).mp hx1
          have h2 : 0 < (Blk.g0 B) a (scaleLast.symm x₂) := by
            have hx2 : 0 < (Blk.g0 B) a (scaleLast.symm (x₂ - 0)) / _ := hx₂
            rw [sub_zero] at hx2; exact (div_pos_iff_of_pos_right hdet_pos).mp hx2
          have h12 : 0 < (Blk.g0 B) a (scaleLast.symm (c₁ • x₁ + c₂ • x₂)) := by
            rw [map_add, map_smul, map_smul]; exact hg0_lc.concave.1 h1 h2 hc₁ hc₂ hsum
          have hconc := hg0_lc.concave.2 h1 h2 hc₁ hc₂ hsum
          simp only [smul_eq_mul] at hconc ⊢
          change c₁ * Real.log ((Blk.g0 B) a (scaleLast.symm (x₁ - 0)) / _) +
              c₂ * Real.log ((Blk.g0 B) a (scaleLast.symm (x₂ - 0)) / _) ≤
            Real.log ((Blk.g0 B) a (scaleLast.symm (c₁ • x₁ + c₂ • x₂ - 0)) / _)
          rw [sub_zero, sub_zero, sub_zero, Real.log_div h1.ne' hdet_pos.ne',
            Real.log_div h2.ne' hdet_pos.ne', Real.log_div h12.ne' hdet_pos.ne',
            map_add, map_smul, map_smul]
          have hdet_sum : c₁ * Real.log |(scaleLast : Vec (d + 1) →ₗ[ℝ] Vec (d + 1)).det| +
              c₂ * Real.log |(scaleLast : Vec (d + 1) →ₗ[ℝ] Vec (d + 1)).det| =
              Real.log |(scaleLast : Vec (d + 1) →ₗ[ℝ] Vec (d + 1)).det| := by
            rw [← add_mul, hsum, one_mul]
          linarith [hconc, hdet_sum]
    have hg1_iso : IsotropicLogConcave g1 := by
      refine ⟨hg1_lc, ?_, ?_⟩
      · rw [LogConcaveEntropy278.Affine.mean_transform scaleLast 0 hg0_lc.law hg0_lc.moments,
          hg0_mean, map_zero, add_zero]
      · rw [LogConcaveEntropy278.Affine.cov_transform scaleLast 0 hg0_lc.law hg0_lc.moments,
          hmat_scale, Matrix.diagonal_transpose]
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, hg0_cov i j]
            by_cases hij : i = j
            · subst hij
              by_cases hi : i = Blk.lastIdx (d := d)
              · subst hi; simp only [↓reduceIte]; rw [← hα_sq]; field_simp [hα_pos.ne']
              · simp [hi]
            · simp [hij]
          · intro k _ hki; simp [hki.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    have hΦ1_meas : Measurable Φ1 :=
      scaleLast.toContinuousLinearEquiv.continuous.measurable.comp ((Blk.Φ0_measurable B) a)
    have hΦ1_push : (LogConcaveEntropy278.densityMeasure volume (Blk.f B)).map Φ1 =
        LogConcaveEntropy278.densityMeasure volume g1 := by
      have h1 : Φ1 = (fun x => scaleLast x + 0) ∘ (Blk.Φ0 B) a := by funext x; simp [Φ1]
      have hm_scale : Measurable (fun x : Vec (d + 1) => scaleLast x + 0) :=
        scaleLast.toContinuousLinearEquiv.continuous.measurable.add_const 0
      rw [h1, ← Measure.map_map hm_scale ((Blk.Φ0_measurable B) a), (Blk.Φ0_pushforward B) ha]
      exact LogConcaveEntropy278.Affine.map_withDensity scaleLast 0 hg0_lc.law
    have hΦ1_only_last : ∀ x : Vec (d + 1), ∀ i : Fin (d + 1), i ≠ Blk.lastIdx (d := d) → Φ1 x i = x i := fun x i hi => by
      change (if i = Blk.lastIdx (d := d) then α⁻¹ * (Blk.Φ0 B) a x i else (Blk.Φ0 B) a x i) = x i
      rw [if_neg hi, (Blk.Φ0_only_last B) a x i hi]
    have hΦ1_last_eq : ∀ x : Vec (d + 1),
        Φ1 x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d)) =
          α⁻¹ * ((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) +
          (α⁻¹ - 1) * x (Blk.lastIdx (d := d)) := fun x => by
      change (if Blk.lastIdx (d := d) = Blk.lastIdx (d := d) then α⁻¹ * (Blk.Φ0 B) a x (Blk.lastIdx (d := d))
        else (Blk.Φ0 B) a x (Blk.lastIdx (d := d))) - x (Blk.lastIdx (d := d)) = _
      rw [if_pos rfl]; ring
    have hΦ1_disp_int : Integrable (fun x : Vec (d + 1) =>
        (Φ1 x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) * (Blk.f B) x) volume := by
      have h1 := hΦ0_disp_int.const_mul α⁻¹
      have h2 := (LogConcaveEntropy278.Affine.integrable_coord hf_law hf_iso.logLaw.moments
        (Blk.lastIdx (d := d))).const_mul (α⁻¹ - 1)
      exact (h1.add h2).congr (.of_forall fun x => by simp only [Pi.add_apply]; rw [hΦ1_last_eq]; ring)
    have hΦ1_mean0 : (∫ x : Vec (d + 1),
        (Φ1 x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) * (Blk.f B) x) = 0 := by
      have hfn : (fun x : Vec (d + 1) => (Φ1 x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) * (Blk.f B) x) =
          fun x => α⁻¹ * (((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) * (Blk.f B) x) +
            (α⁻¹ - 1) * (x (Blk.lastIdx (d := d)) * (Blk.f B) x) := by
        funext x; rw [hΦ1_last_eq]; ring
      rw [hfn, integral_add (hΦ0_disp_int.const_mul _)
        ((LogConcaveEntropy278.Affine.integrable_coord hf_law hf_iso.logLaw.moments _).const_mul _),
        integral_const_mul, integral_const_mul, hΦ0_mean0,
        show (∫ x : Vec (d + 1), x (Blk.lastIdx (d := d)) * (Blk.f B) x) = 0 from congrFun hf_iso.centered _]
      ring
    have hαinv : α⁻¹ ^ 2 ≤ 1 := by
      have h1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα_ge1
      have h2 : 0 ≤ α⁻¹ := (inv_pos.mpr hα_pos).le
      nlinarith
    have hΦ1_disp_sq_int : Integrable (fun x : Vec (d + 1) =>
        (Φ1 x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) ^ 2 * (Blk.f B) x) volume := by
      have hdom : Integrable (fun x : Vec (d + 1) =>
          2 * (((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) ^ 2 * (Blk.f B) x) +
          (2 * (α⁻¹ - 1) ^ 2) * (x (Blk.lastIdx (d := d)) ^ 2 * (Blk.f B) x)) volume :=
        (hΦ0_disp_sq_int.const_mul 2).add ((hf_iso.logLaw.moments _).const_mul _)
      refine hdom.mono' (((((measurable_pi_apply _).comp hΦ1_meas).sub (measurable_pi_apply _)).pow_const 2).mul
        hf_iso.logLaw.upper.measurable).aestronglyMeasurable (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_law.nonneg x)), hΦ1_last_eq]
      have hpt : (α⁻¹ * ((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) +
          (α⁻¹ - 1) * x (Blk.lastIdx (d := d))) ^ 2 ≤
          2 * ((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) ^ 2 +
          2 * (α⁻¹ - 1) ^ 2 * x (Blk.lastIdx (d := d)) ^ 2 := by
        have h1 := add_sq_le (a := α⁻¹ * ((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))))
          (b := (α⁻¹ - 1) * x (Blk.lastIdx (d := d)))
        nlinarith [sq_nonneg ((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))), hαinv]
      linarith [mul_le_mul_of_nonneg_right hpt (hf_law.nonneg x)]
    have hΦ1_var_le : (∫ x : Vec (d + 1),
        (Φ1 x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) ^ 2 * (Blk.f B) x) ≤
        2 * min (a ^ 2) (2 * a ^ 3 * Real.sqrt (((d + 1 : ℕ) : ℝ) / 12)) + a ^ 4 / 18 := by
      have h1 : (∫ x : Vec (d + 1), (Φ1 x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) ^ 2 * (Blk.f B) x) ≤
          ∫ x : Vec (d + 1), (2 * (((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) ^ 2 * (Blk.f B) x) +
            (2 * (α⁻¹ - 1) ^ 2) * (x (Blk.lastIdx (d := d)) ^ 2 * (Blk.f B) x)) := by
        refine integral_mono hΦ1_disp_sq_int
          ((hΦ0_disp_sq_int.const_mul 2).add ((hf_iso.logLaw.moments _).const_mul _)) fun x => ?_
        rw [hΦ1_last_eq]
        have hpt : (α⁻¹ * ((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) +
            (α⁻¹ - 1) * x (Blk.lastIdx (d := d))) ^ 2 ≤
            2 * ((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))) ^ 2 +
            2 * (α⁻¹ - 1) ^ 2 * x (Blk.lastIdx (d := d)) ^ 2 := by
          have h1' := add_sq_le (a := α⁻¹ * ((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))))
            (b := (α⁻¹ - 1) * x (Blk.lastIdx (d := d)))
          nlinarith [sq_nonneg ((Blk.Φ0 B) a x (Blk.lastIdx (d := d)) - x (Blk.lastIdx (d := d))), hαinv]
        linarith [mul_le_mul_of_nonneg_right hpt (hf_law.nonneg x)]
      rw [integral_add (hΦ0_disp_sq_int.const_mul 2) ((hf_iso.logLaw.moments _).const_mul _),
        integral_const_mul, integral_const_mul] at h1
      have hvar_f : (∫ x : Vec (d + 1), x (Blk.lastIdx (d := d)) ^ 2 * (Blk.f B) x) = 1 := by
        have h := congrFun (congrFun hf_iso.normalized (Blk.lastIdx (d := d))) (Blk.lastIdx (d := d))
        simpa only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hf_iso.centered, sub_zero,
          Matrix.one_apply_eq, sq] using h
      rw [hvar_f, mul_one] at h1
      have hα_diff : 1 - α⁻¹ ≤ a ^ 2 / 6 := by
        have hident : 1 - α⁻¹ = (α ^ 2 - 1) / (α * (α + 1)) := by
          field_simp [hα_pos.ne', show α + 1 ≠ 0 by linarith]; ring
        rw [hident, hα_sq, add_sub_cancel_left]
        have hstep := div_le_div_of_nonneg_left (show 0 ≤ a ^ 2 / 3 by positivity)
          (show (0 : ℝ) < 2 by norm_num) (by nlinarith : 2 ≤ α * (α + 1))
        linarith
      have hα_sq_le : 2 * (α⁻¹ - 1) ^ 2 ≤ a ^ 4 / 18 := by
        have hpow := pow_le_pow_left₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀ hα_ge1)) hα_diff 2
        nlinarith
      linarith [hΦ0_var_le]
    have hEnt1_eq : diffEntropy g1 = diffEntropy ((Blk.g0 B) a) - (1 / 2 : ℝ) * Real.log (1 + a ^ 2 / 3) := by
      rw [diffEntropy, diffEntropy, LogConcaveEntropy278.Affine.entropy_transform scaleLast 0 hg0_lc.law,
        hdet_scale, abs_of_pos (inv_pos.mpr hα_pos), Real.log_inv, Real.log_sqrt (by positivity)]; ring
    have hEnt1_loss : (1 / 2 : ℝ) * Real.log (1 + a ^ 2 / 3) ≤ a ^ 2 / 6 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + a ^ 2 / 3 by positivity)]
    refine ⟨(Blk.f B), g1, Φ1, hf_iso, hg1_lc, fun _ => hg1_iso, hΦ1_meas, hΦ1_push,
      hΦ1_only_last, hΦ1_disp_int, hΦ1_mean0, hΦ1_disp_sq_int, by simpa using hΦ1_var_le, ?_⟩
    rw [hEnt1_eq]
    refine max_le ?_ ?_
    · have hlog_ge : a / 2 ≤ Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
        have h1 : 1 ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d + 1))
        have h2 : 1 + a ≤ 1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ) := by nlinarith
        have h3 : a / 2 ≤ Real.log (1 + a) := by
          have hinv := Real.log_le_sub_one_of_pos (show 0 < (1 + a)⁻¹ by positivity)
          rw [Real.log_inv] at hinv
          have h4 : 1 - (1 + a)⁻¹ = a / (1 + a) := by field_simp [show 1 + a ≠ 0 by linarith]; ring
          have h5 : a / 2 ≤ a / (1 + a) := div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)
          linarith
        exact h3.trans (Real.log_le_log (by linarith) h2)
      have ha2_le : a ^ 2 / 6 ≤ (1 / (64 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
        have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have hcoef : a / 6 ≤ 1 / (128 * Real.sqrt 3) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        have hmul := mul_le_mul_of_nonneg_left hcoef ha.le
        have hstep2 : (1 / (64 * Real.sqrt 3)) * (a / 2) = a * (1 / (128 * Real.sqrt 3)) := by ring
        have hstep3 := mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ 1 / (64 * Real.sqrt 3) by positivity)
        linarith
      have hsplit : (1 / (32 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) =
          (1 / (64 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) +
          (1 / (64 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt ((d + 1 : ℕ) : ℝ)) := by ring
      linarith [hEnt0_bound1, hEnt1_loss, ha2_le]
    · have ha2_le1 : a ^ 2 / 6 ≤ 1 := by nlinarith
      linarith [hEnt0_bound2, hEnt1_loss]

end SingleBlock

/-! ## Section 5: Product Assembly, Permutation & Rotation, Spectral Allocation, and `thm_9_1_of_det` -/

section ProductAndAssembly

/-- Product of two nonnegative upper semicontinuous functions on a product topological space
is upper semicontinuous. -/
private theorem upperSemicontinuous_mul_nonneg {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → ℝ} {g : Y → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hfu : UpperSemicontinuous f) (hgu : UpperSemicontinuous g) :
    UpperSemicontinuous (fun p : X × Y => f p.1 * g p.2) := by
  intro p c hc
  have hlt : f p.1 * g p.2 < c := hc
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, (f p.1 + δ) * (g p.2 + δ) < c := by
    have hcont : Continuous (fun d : ℝ => (f p.1 + d) * (g p.2 + d)) := by fun_prop
    have hnh := hcont.continuousAt.eventually
      (Iio_mem_nhds (show (f p.1 + 0) * (g p.2 + 0) < c by simpa using hlt))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnh
    refine ⟨r / 2, half_pos hr, hball ?_⟩
    simp [abs_of_pos hr, half_lt_self hr]
  have h1 := continuous_fst.continuousAt.eventually
    (hfu p.1 (f p.1 + δ) (show f p.1 < f p.1 + δ by linarith))
  have h2 := continuous_snd.continuousAt.eventually
    (hgu p.2 (g p.2 + δ) (show g p.2 < g p.2 + δ by linarith))
  filter_upwards [h1, h2] with q hq1 hq2
  exact lt_trans (mul_lt_mul'' hq1 hq2 (hf0 q.1) (hg0 q.2)) hδ

private theorem prod_logConcave {m n : ℕ} {f₁ : Vec m → ℝ} {f₂ : Vec n → ℝ}
    (hf₁ : LogConcaveDensity f₁) (hf₂ : LogConcaveDensity f₂) :
    LogConcaveDensity (fun x : Vec (m + n) =>
      f₁ (coordSplit m n x).1 * f₂ (coordSplit m n x).2) := by
  have hsp_cont : Continuous (coordSplit m n) :=
    (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  have hlaw : LogConcaveEntropy278.Law volume
      (fun x : Vec (m + n) => f₁ (coordSplit m n x).1 * f₂ (coordSplit m n x).2) :=
    (LogConcaveEntropy278.law_split_iff (fun p : Vec m × Vec n => f₁ p.1 * f₂ p.2)).mpr
      (hf₁.law.prod hf₂.law)
  refine ⟨fun x => mul_nonneg (hf₁.nonneg _) (hf₂.nonneg _), hlaw.mass, ?_, ?_⟩
  · have hu := upperSemicontinuous_mul_nonneg hf₁.nonneg hf₂.nonneg hf₁.upper hf₂.upper
    exact fun x c hc => hsp_cont.continuousAt.eventually (hu (coordSplit m n x) c hc)
  · have hsp_lin : ∀ (x y : Vec (m + n)) (a b : ℝ),
        (coordSplit m n (a • x + b • y)).1 = a • (coordSplit m n x).1 + b • (coordSplit m n y).1 ∧
        (coordSplit m n (a • x + b • y)).2 = a • (coordSplit m n x).2 + b • (coordSplit m n y).2 := by
      intro x y a b
      constructor <;> (funext i; rfl)
    have hpos_iff : ∀ x : Vec (m + n),
        0 < f₁ (coordSplit m n x).1 * f₂ (coordSplit m n x).2 ↔
          0 < f₁ (coordSplit m n x).1 ∧ 0 < f₂ (coordSplit m n x).2 := fun x => by
      constructor
      · intro h
        exact ⟨lt_of_le_of_ne (hf₁.nonneg _) (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl 0 h),
               lt_of_le_of_ne (hf₂.nonneg _) (fun h0 => by rw [← h0, mul_zero] at h; exact lt_irrefl 0 h)⟩
      · rintro ⟨h1, h2⟩; exact mul_pos h1 h2
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      obtain ⟨hx1, hx2⟩ := (hpos_iff x).mp hx
      obtain ⟨hy1, hy2⟩ := (hpos_iff y).mp hy
      obtain ⟨h1, h2⟩ := hsp_lin x y a b
      exact (hpos_iff _).mpr ⟨h1 ▸ hf₁.concave.1 hx1 hy1 ha hb hab, h2 ▸ hf₂.concave.1 hx2 hy2 ha hb hab⟩
    · intro x hx y hy a b ha hb hab
      obtain ⟨hx1, hx2⟩ := (hpos_iff x).mp hx
      obtain ⟨hy1, hy2⟩ := (hpos_iff y).mp hy
      obtain ⟨h1, h2⟩ := hsp_lin x y a b
      have hxy1 : 0 < f₁ (a • (coordSplit m n x).1 + b • (coordSplit m n y).1) :=
        hf₁.concave.1 hx1 hy1 ha hb hab
      have hxy2 : 0 < f₂ (a • (coordSplit m n x).2 + b • (coordSplit m n y).2) :=
        hf₂.concave.1 hx2 hy2 ha hb hab
      have hc1 := hf₁.concave.2 hx1 hy1 ha hb hab
      have hc2 := hf₂.concave.2 hx2 hy2 ha hb hab
      simp only [smul_eq_mul] at hc1 hc2 ⊢
      change a * Real.log (f₁ (coordSplit m n x).1 * f₂ (coordSplit m n x).2) +
          b * Real.log (f₁ (coordSplit m n y).1 * f₂ (coordSplit m n y).2) ≤
        Real.log (f₁ (coordSplit m n (a • x + b • y)).1 * f₂ (coordSplit m n (a • x + b • y)).2)
      rw [h1, h2, Real.log_mul hx1.ne' hx2.ne', Real.log_mul hy1.ne' hy2.ne', Real.log_mul hxy1.ne' hxy2.ne']
      linarith

private theorem prod_isotropic {m n : ℕ} {f₁ : Vec m → ℝ} {f₂ : Vec n → ℝ}
    (hf₁ : IsotropicLogConcave f₁) (hf₂ : IsotropicLogConcave f₂) :
    IsotropicLogConcave (fun x : Vec (m + n) =>
      f₁ (coordSplit m n x).1 * f₂ (coordSplit m n x).2) := by
  let p : Vec m × Vec n → ℝ := fun z => f₁ z.1 * f₂ z.2
  have hlc := prod_logConcave hf₁.logLaw hf₂.logLaw
  refine ⟨hlc, ?_, ?_⟩
  · funext i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
    change LogConcaveEntropy278.Affine.mean (p ∘ LogConcaveEntropy278.split m n) (finSumFinEquiv j) = 0
    rw [LogConcaveEntropy278.mean_split_apply, LogConcaveEntropy278.mean_prod hf₁.logLaw.law hf₂.logLaw.law]
    cases j with
    | inl a => simp [hf₁.centered]
    | inr b => simp [hf₂.centered]
  · ext i j
    obtain ⟨i', rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
    obtain ⟨j', rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective j
    have hcov := congrFun (congrFun (LogConcaveEntropy278.cov_split p) i') j'
    simp only [Matrix.submatrix_apply] at hcov
    change LogConcaveEntropy278.Affine.cov (p ∘ LogConcaveEntropy278.split m n)
        (finSumFinEquiv i') (finSumFinEquiv j') = _
    rw [hcov, LogConcaveEntropy278.cov_prod hf₁.logLaw.law hf₂.logLaw.law hf₁.logLaw.moments hf₂.logLaw.moments,
      hf₁.normalized, hf₂.normalized]
    rcases i' with a | a <;> rcases j' with b | b
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp
      · have hne : finSumFinEquiv (Sum.inl a : Fin m ⊕ Fin n) ≠ finSumFinEquiv (Sum.inl b) :=
          fun heq => h (Sum.inl.inj (finSumFinEquiv.injective heq))
        simp [h, hne]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.one_apply]
      have hne : finSumFinEquiv (Sum.inl a : Fin m ⊕ Fin n) ≠ finSumFinEquiv (Sum.inr b) :=
        fun heq => Sum.inl_ne_inr (finSumFinEquiv.injective heq)
      rw [if_neg hne]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.one_apply]
      have hne : finSumFinEquiv (Sum.inr a : Fin m ⊕ Fin n) ≠ finSumFinEquiv (Sum.inl b) :=
        fun heq => Sum.inr_ne_inl (finSumFinEquiv.injective heq)
      rw [if_neg hne]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp
      · have hne : finSumFinEquiv (Sum.inr a : Fin m ⊕ Fin n) ≠ finSumFinEquiv (Sum.inr b) :=
          fun heq => h (Sum.inr.inj (finSumFinEquiv.injective heq))
        simp [h, hne]

private theorem prod_diffEntropy {m n : ℕ} {f₁ : Vec m → ℝ} {f₂ : Vec n → ℝ}
    (hf₁ : LogConcaveDensity f₁) (hf₂ : LogConcaveDensity f₂) :
    diffEntropy (fun x : Vec (m + n) => f₁ (coordSplit m n x).1 * f₂ (coordSplit m n x).2) =
      diffEntropy f₁ + diffEntropy f₂ := by
  let p : Vec m × Vec n → ℝ := fun z => f₁ z.1 * f₂ z.2
  change LogConcaveEntropy278.entropy volume (p ∘ LogConcaveEntropy278.split m n) = _
  rw [LogConcaveEntropy278.entropy_split, LogConcaveEntropy278.entropy_prod hf₁.law hf₂.law]
  rfl

/-- Combine two independent block transport maps on `Vec m` and `Vec n'` into `Vec (m + n')`. -/
private theorem combine_two_blocks {m n' : ℕ} {iso : Bool}
    {f₁ g₁ : Vec m → ℝ} {Φ₁ : Vec m → Vec m} {v₁ : Fin m → ℝ}
    (hf₁ : IsotropicLogConcave f₁) (hg₁ : LogConcaveDensity g₁)
    (hg₁_iso : iso = true → IsotropicLogConcave g₁)
    (hΦ₁_m : Measurable Φ₁)
    (hΦ₁_push : (LogConcaveEntropy278.densityMeasure volume f₁).map Φ₁ =
      LogConcaveEntropy278.densityMeasure volume g₁)
    (hΦ₁_mean : ∀ i : Fin m, Integrable (fun x => (Φ₁ x i - x i) * f₁ x) volume ∧
      (∫ x, (Φ₁ x i - x i) * f₁ x) = 0)
    (hΦ₁_cov : ∀ i j : Fin m, Integrable (fun x => (Φ₁ x i - x i) * (Φ₁ x j - x j) * f₁ x) volume ∧
      (∫ x, (Φ₁ x i - x i) * (Φ₁ x j - x j) * f₁ x) = if i = j then v₁ i else 0)
    {f₂ g₂ : Vec n' → ℝ} {Φ₂ : Vec n' → Vec n'} {v₂ : Fin n' → ℝ}
    (hf₂ : IsotropicLogConcave f₂) (hg₂ : LogConcaveDensity g₂)
    (hg₂_iso : iso = true → IsotropicLogConcave g₂)
    (hΦ₂_m : Measurable Φ₂)
    (hΦ₂_push : (LogConcaveEntropy278.densityMeasure volume f₂).map Φ₂ =
      LogConcaveEntropy278.densityMeasure volume g₂)
    (hΦ₂_mean : ∀ i : Fin n', Integrable (fun x => (Φ₂ x i - x i) * f₂ x) volume ∧
      (∫ x, (Φ₂ x i - x i) * f₂ x) = 0)
    (hΦ₂_cov : ∀ i j : Fin n', Integrable (fun x => (Φ₂ x i - x i) * (Φ₂ x j - x j) * f₂ x) volume ∧
      (∫ x, (Φ₂ x i - x i) * (Φ₂ x j - x j) * f₂ x) = if i = j then v₂ i else 0) :
    let f : Vec (m + n') → ℝ := fun x => f₁ (coordSplit m n' x).1 * f₂ (coordSplit m n' x).2
    let g : Vec (m + n') → ℝ := fun x => g₁ (coordSplit m n' x).1 * g₂ (coordSplit m n' x).2
    let Φ : Vec (m + n') → Vec (m + n') := fun x => coordJoin (Φ₁ (coordSplit m n' x).1) (Φ₂ (coordSplit m n' x).2)
    let v : Fin (m + n') → ℝ := Fin.addCases v₁ v₂
    IsotropicLogConcave f ∧
    LogConcaveDensity g ∧
    (iso = true → IsotropicLogConcave g) ∧
    Measurable Φ ∧
    (LogConcaveEntropy278.densityMeasure volume f).map Φ = LogConcaveEntropy278.densityMeasure volume g ∧
    diffEntropy g - diffEntropy f = (diffEntropy g₁ - diffEntropy f₁) + (diffEntropy g₂ - diffEntropy f₂) ∧
    (∀ i : Fin (m + n'), Integrable (fun x => (Φ x i - x i) * f x) volume ∧
      (∫ x, (Φ x i - x i) * f x) = 0) ∧
    (∀ i j : Fin (m + n'), Integrable (fun x => (Φ x i - x i) * (Φ x j - x j) * f x) volume ∧
      (∫ x, (Φ x i - x i) * (Φ x j - x j) * f x) = if i = j then v i else 0) := by
  intro f g Φ v
  have hf : IsotropicLogConcave f := prod_isotropic hf₁ hf₂
  have hg : LogConcaveDensity g := prod_logConcave hg₁ hg₂
  have hg_iso : iso = true → IsotropicLogConcave g := fun h => prod_isotropic (hg₁_iso h) (hg₂_iso h)
  have hsp_m : Measurable (coordSplit m n') := (LogConcaveEntropy278.split m n').measurable
  have hjoin_m : Measurable (fun p : Vec m × Vec n' => coordJoin p.1 p.2) := by
    refine measurable_pi_iff.mpr fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [coordJoin, Fin.append_left]; exact (measurable_pi_apply a).comp measurable_fst
    · simp only [coordJoin, Fin.append_right]; exact (measurable_pi_apply b).comp measurable_snd
  have hΦ_m : Measurable Φ :=
    hjoin_m.comp ((hΦ₁_m.comp (measurable_fst.comp hsp_m)).prodMk (hΦ₂_m.comp (measurable_snd.comp hsp_m)))
  -- Pushforward via `split m n'` + `Measure.map_prod_map`:
  have hΦ_push : (LogConcaveEntropy278.densityMeasure volume f).map Φ =
      LogConcaveEntropy278.densityMeasure volume g := by
    have hsplit_symm : ∀ p : Vec m × Vec n', (LogConcaveEntropy278.split m n').symm p = coordJoin p.1 p.2 := fun p => by
      apply (LogConcaveEntropy278.split m n').injective
      rw [(LogConcaveEntropy278.split m n').apply_symm_apply]
      exact (coordSplit_coordJoin p.1 p.2).symm
    have hdens_split : ∀ {h₁ : Vec m → ℝ} {h₂ : Vec n' → ℝ},
        LogConcaveDensity h₁ → LogConcaveDensity h₂ →
        (LogConcaveEntropy278.densityMeasure volume (fun x => h₁ (coordSplit m n' x).1 * h₂ (coordSplit m n' x).2)).map
          (LogConcaveEntropy278.split m n') =
          (LogConcaveEntropy278.densityMeasure volume h₁).prod (LogConcaveEntropy278.densityMeasure volume h₂) := by
      intro h₁ h₂ hh₁ hh₂
      have : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume h₁) := hh₁.law.prob
      have : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume h₂) := hh₂.law.prob
      ext S hS
      rw [Measure.map_apply (LogConcaveEntropy278.split m n').measurable hS,
        LogConcaveEntropy278.densityMeasure, withDensity_apply _ ((LogConcaveEntropy278.split m n').measurable hS),
        ← lintegral_indicator ((LogConcaveEntropy278.split m n').measurable hS),
        ← (LogConcaveEntropy278.split_preserving m n').symm.lintegral_comp_emb
          (LogConcaveEntropy278.split m n').symm.measurableEmbedding]
      have heq_l : (∫⁻ p : Vec m × Vec n', (LogConcaveEntropy278.split m n' ⁻¹' S).indicator
          (fun x => ENNReal.ofReal (h₁ (coordSplit m n' x).1 * h₂ (coordSplit m n' x).2))
          ((LogConcaveEntropy278.split m n').symm p) ∂volume.prod volume) =
          ∫⁻ p : Vec m × Vec n', S.indicator (fun p => ENNReal.ofReal (h₁ p.1) * ENNReal.ofReal (h₂ p.2)) p
            ∂volume.prod volume := by
        refine lintegral_congr fun p => ?_
        have hmem : (LogConcaveEntropy278.split m n').symm p ∈ LogConcaveEntropy278.split m n' ⁻¹' S ↔ p ∈ S := by
          simp
        by_cases hp : p ∈ S
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.mpr hp)]
          have hsp_p : coordSplit m n' ((LogConcaveEntropy278.split m n').symm p) = p :=
            (LogConcaveEntropy278.split m n').apply_symm_apply p
          rw [hsp_p, ENNReal.ofReal_mul (hh₁.nonneg _)]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hmem.mp hp)]
      rw [heq_l, Measure.prod_apply hS]
      have hm_ind : Measurable (S.indicator (fun p : Vec m × Vec n' => ENNReal.ofReal (h₁ p.1) * ENNReal.ofReal (h₂ p.2))) :=
        ((ENNReal.measurable_ofReal.comp (hh₁.upper.measurable.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp (hh₂.upper.measurable.comp measurable_snd))).indicator hS
      have hSy : ∀ y : Vec m, MeasurableSet (Prod.mk y ⁻¹' S) := fun y =>
        hS.preimage (measurable_const.prodMk measurable_id)
      have hm_slice : Measurable (fun y : Vec m =>
          LogConcaveEntropy278.densityMeasure volume h₂ (Prod.mk y ⁻¹' S)) := by
        have heq : (fun y : Vec m => LogConcaveEntropy278.densityMeasure volume h₂ (Prod.mk y ⁻¹' S)) =
            fun y => ∫⁻ z : Vec n', S.indicator (fun p : Vec m × Vec n' => ENNReal.ofReal (h₂ p.2)) (y, z) := by
          funext y
          rw [LogConcaveEntropy278.densityMeasure, withDensity_apply _ (hSy y),
            ← lintegral_indicator (hSy y)]
          refine lintegral_congr fun z => ?_
          by_cases hz : (y, z) ∈ S
          · rw [Set.indicator_of_mem (show z ∈ Prod.mk y ⁻¹' S from hz), Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem (show z ∉ Prod.mk y ⁻¹' S from hz), Set.indicator_of_notMem hz]
        rw [heq]
        exact ((ENNReal.measurable_ofReal.comp (hh₂.upper.measurable.comp measurable_snd)).indicator hS).lintegral_prod_right'
      rw [lintegral_prod _ hm_ind.aemeasurable, LogConcaveEntropy278.densityMeasure,
        lintegral_withDensity_eq_lintegral_mul _ hh₁.upper.measurable.ennreal_ofReal hm_slice]
      refine lintegral_congr fun y => ?_
      simp only [Pi.mul_apply]
      rw [LogConcaveEntropy278.densityMeasure, withDensity_apply _ (hSy y),
        ← lintegral_indicator (hSy y),
        ← lintegral_const_mul _ (hh₂.upper.measurable.ennreal_ofReal.indicator (hSy y))]
      refine lintegral_congr fun z => ?_
      by_cases hz : (y, z) ∈ S
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ Prod.mk y ⁻¹' S from hz)]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ Prod.mk y ⁻¹' S from hz), mul_zero]
    have hΦ_comp : Φ = (LogConcaveEntropy278.split m n').symm ∘ (Prod.map Φ₁ Φ₂) ∘ (LogConcaveEntropy278.split m n') := by
      funext x; simp only [Function.comp_apply, Prod.map, hsplit_symm]; rfl
    have : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume f₁) := hf₁.logLaw.law.prob
    have : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume f₂) := hf₂.logLaw.law.prob
    rw [hΦ_comp, ← Measure.map_map (LogConcaveEntropy278.split m n').symm.measurable
        ((hΦ₁_m.prodMap hΦ₂_m).comp (LogConcaveEntropy278.split m n').measurable),
      ← Measure.map_map (hΦ₁_m.prodMap hΦ₂_m) (LogConcaveEntropy278.split m n').measurable,
      hdens_split hf₁.logLaw hf₂.logLaw, ← Measure.map_prod_map _ _ hΦ₁_m hΦ₂_m, hΦ₁_push, hΦ₂_push,
      ← hdens_split hg₁ hg₂, Measure.map_map (LogConcaveEntropy278.split m n').symm.measurable
        (LogConcaveEntropy278.split m n').measurable]
    have hid : (LogConcaveEntropy278.split m n').symm ∘ (LogConcaveEntropy278.split m n') = id := by
      funext x; simp
    rw [hid, Measure.map_id]
  have hent : diffEntropy g - diffEntropy f = (diffEntropy g₁ - diffEntropy f₁) + (diffEntropy g₂ - diffEntropy f₂) := by
    rw [prod_diffEntropy hg₁ hg₂, prod_diffEntropy hf₁.logLaw hf₂.logLaw]; ring
  have hdisp_coord : ∀ (x : Vec (m + n')) (i : Fin (m + n')),
      Φ x i - x i = Fin.addCases
        (fun a => Φ₁ (coordSplit m n' x).1 a - (coordSplit m n' x).1 a)
        (fun b => Φ₂ (coordSplit m n' x).2 b - (coordSplit m n' x).2 b) i := by
    intro x i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Fin.addCases_left, Φ, coordJoin, Fin.append_left]
      congr 1
    · simp only [Fin.addCases_right, Φ, coordJoin, Fin.append_right]
      congr 1
  refine ⟨hf, hg, hg_iso, hΦ_m, hΦ_push, hent, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · have hfn : (fun x : Vec (m + n') => (Φ x (Fin.castAdd n' a) - x (Fin.castAdd n' a)) * f x) =
          (fun p : Vec m × Vec n' => ((Φ₁ p.1 a - p.1 a) * f₁ p.1) * f₂ p.2) ∘ LogConcaveEntropy278.split m n' := by
        funext x; rw [hdisp_coord, Fin.addCases_left]; dsimp only [f, Function.comp_apply, coordSplit]; ring
      rw [hfn, LogConcaveEntropy278.integrable_split_iff]
      refine ⟨(hΦ₁_mean a).1.mul_prod hf₂.logLaw.law.integrable, ?_⟩
      have hsp := LogConcaveEntropy278.integral_split (n := m) (k := n')
        (fun p : Vec m × Vec n' => ((Φ₁ p.1 a - p.1 a) * f₁ p.1) * f₂ p.2)
      change (∫ x : Vec (m + n'), ((Φ₁ (LogConcaveEntropy278.split m n' x).1 a -
        (LogConcaveEntropy278.split m n' x).1 a) * f₁ (LogConcaveEntropy278.split m n' x).1) *
        f₂ (LogConcaveEntropy278.split m n' x).2) = 0
      rw [hsp, integral_prod_mul (f := fun x : Vec m => (Φ₁ x a - x a) * f₁ x) (g := f₂),
        (hΦ₁_mean a).2, zero_mul]
    · have hfn : (fun x : Vec (m + n') => (Φ x (Fin.natAdd m b) - x (Fin.natAdd m b)) * f x) =
          (fun p : Vec m × Vec n' => f₁ p.1 * ((Φ₂ p.2 b - p.2 b) * f₂ p.2)) ∘ LogConcaveEntropy278.split m n' := by
        funext x; rw [hdisp_coord, Fin.addCases_right]; dsimp only [f, Function.comp_apply, coordSplit]; ring
      rw [hfn, LogConcaveEntropy278.integrable_split_iff]
      refine ⟨hf₁.logLaw.law.integrable.mul_prod (hΦ₂_mean b).1, ?_⟩
      have hsp := LogConcaveEntropy278.integral_split (n := m) (k := n')
        (fun p : Vec m × Vec n' => f₁ p.1 * ((Φ₂ p.2 b - p.2 b) * f₂ p.2))
      change (∫ x : Vec (m + n'), f₁ (LogConcaveEntropy278.split m n' x).1 *
        ((Φ₂ (LogConcaveEntropy278.split m n' x).2 b -
        (LogConcaveEntropy278.split m n' x).2 b) * f₂ (LogConcaveEntropy278.split m n' x).2)) = 0
      rw [hsp, integral_prod_mul (f := f₁) (g := fun y : Vec n' => (Φ₂ y b - y b) * f₂ y),
        (hΦ₂_mean b).2, mul_zero]
  · intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · have hfn : (fun x : Vec (m + n') => (Φ x (Fin.castAdd n' a) - x (Fin.castAdd n' a)) *
          (Φ x (Fin.castAdd n' b) - x (Fin.castAdd n' b)) * f x) =
          (fun p : Vec m × Vec n' => ((Φ₁ p.1 a - p.1 a) * (Φ₁ p.1 b - p.1 b) * f₁ p.1) * f₂ p.2) ∘
            LogConcaveEntropy278.split m n' := by
        funext x; rw [hdisp_coord, hdisp_coord, Fin.addCases_left, Fin.addCases_left]
        dsimp only [f, Function.comp_apply, coordSplit]; ring
      rw [hfn, LogConcaveEntropy278.integrable_split_iff]
      refine ⟨(hΦ₁_cov a b).1.mul_prod hf₂.logLaw.law.integrable, ?_⟩
      have hsp := LogConcaveEntropy278.integral_split (n := m) (k := n')
        (fun p : Vec m × Vec n' => ((Φ₁ p.1 a - p.1 a) * (Φ₁ p.1 b - p.1 b) * f₁ p.1) * f₂ p.2)
      change (∫ x : Vec (m + n'), ((Φ₁ (LogConcaveEntropy278.split m n' x).1 a -
        (LogConcaveEntropy278.split m n' x).1 a) *
        (Φ₁ (LogConcaveEntropy278.split m n' x).1 b - (LogConcaveEntropy278.split m n' x).1 b) *
        f₁ (LogConcaveEntropy278.split m n' x).1) * f₂ (LogConcaveEntropy278.split m n' x).2) = _
      rw [hsp, integral_prod_mul (f := fun x : Vec m => (Φ₁ x a - x a) * (Φ₁ x b - x b) * f₁ x) (g := f₂),
        (hΦ₁_cov a b).2, hf₂.logLaw.law.mass, mul_one]
      dsimp only [v]; rw [Fin.addCases_left]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : Fin.castAdd n' a ≠ Fin.castAdd n' b := fun h => hab (Fin.ext (by simpa [Fin.ext_iff] using h))
        simp [hab, hne]
    · have hfn : (fun x : Vec (m + n') => (Φ x (Fin.castAdd n' a) - x (Fin.castAdd n' a)) *
          (Φ x (Fin.natAdd m b) - x (Fin.natAdd m b)) * f x) =
          (fun p : Vec m × Vec n' => ((Φ₁ p.1 a - p.1 a) * f₁ p.1) * ((Φ₂ p.2 b - p.2 b) * f₂ p.2)) ∘
            LogConcaveEntropy278.split m n' := by
        funext x; rw [hdisp_coord, hdisp_coord, Fin.addCases_left, Fin.addCases_right]
        dsimp only [f, Function.comp_apply, coordSplit]; ring
      rw [hfn, LogConcaveEntropy278.integrable_split_iff]
      refine ⟨(hΦ₁_mean a).1.mul_prod (hΦ₂_mean b).1, ?_⟩
      have hsp := LogConcaveEntropy278.integral_split (n := m) (k := n')
        (fun p : Vec m × Vec n' => ((Φ₁ p.1 a - p.1 a) * f₁ p.1) * ((Φ₂ p.2 b - p.2 b) * f₂ p.2))
      change (∫ x : Vec (m + n'), ((Φ₁ (LogConcaveEntropy278.split m n' x).1 a -
        (LogConcaveEntropy278.split m n' x).1 a) * f₁ (LogConcaveEntropy278.split m n' x).1) *
        ((Φ₂ (LogConcaveEntropy278.split m n' x).2 b - (LogConcaveEntropy278.split m n' x).2 b) *
        f₂ (LogConcaveEntropy278.split m n' x).2)) = _
      rw [hsp, integral_prod_mul (f := fun x : Vec m => (Φ₁ x a - x a) * f₁ x)
          (g := fun y : Vec n' => (Φ₂ y b - y b) * f₂ y), (hΦ₁_mean a).2, zero_mul]
      have hne : Fin.castAdd n' a ≠ Fin.natAdd m b := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · have hfn : (fun x : Vec (m + n') => (Φ x (Fin.natAdd m a) - x (Fin.natAdd m a)) *
          (Φ x (Fin.castAdd n' b) - x (Fin.castAdd n' b)) * f x) =
          (fun p : Vec m × Vec n' => ((Φ₁ p.1 b - p.1 b) * f₁ p.1) * ((Φ₂ p.2 a - p.2 a) * f₂ p.2)) ∘
            LogConcaveEntropy278.split m n' := by
        funext x; rw [hdisp_coord, hdisp_coord, Fin.addCases_right, Fin.addCases_left]
        dsimp only [f, Function.comp_apply, coordSplit]; ring
      rw [hfn, LogConcaveEntropy278.integrable_split_iff]
      refine ⟨(hΦ₁_mean b).1.mul_prod (hΦ₂_mean a).1, ?_⟩
      have hsp := LogConcaveEntropy278.integral_split (n := m) (k := n')
        (fun p : Vec m × Vec n' => ((Φ₁ p.1 b - p.1 b) * f₁ p.1) * ((Φ₂ p.2 a - p.2 a) * f₂ p.2))
      change (∫ x : Vec (m + n'), ((Φ₁ (LogConcaveEntropy278.split m n' x).1 b -
        (LogConcaveEntropy278.split m n' x).1 b) * f₁ (LogConcaveEntropy278.split m n' x).1) *
        ((Φ₂ (LogConcaveEntropy278.split m n' x).2 a - (LogConcaveEntropy278.split m n' x).2 a) *
        f₂ (LogConcaveEntropy278.split m n' x).2)) = _
      rw [hsp, integral_prod_mul (f := fun x : Vec m => (Φ₁ x b - x b) * f₁ x)
          (g := fun y : Vec n' => (Φ₂ y a - y a) * f₂ y), (hΦ₁_mean b).2, zero_mul]
      have hne : Fin.natAdd m a ≠ Fin.castAdd n' b := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · have hfn : (fun x : Vec (m + n') => (Φ x (Fin.natAdd m a) - x (Fin.natAdd m a)) *
          (Φ x (Fin.natAdd m b) - x (Fin.natAdd m b)) * f x) =
          (fun p : Vec m × Vec n' => f₁ p.1 * ((Φ₂ p.2 a - p.2 a) * (Φ₂ p.2 b - p.2 b) * f₂ p.2)) ∘
            LogConcaveEntropy278.split m n' := by
        funext x; rw [hdisp_coord, hdisp_coord, Fin.addCases_right, Fin.addCases_right]
        dsimp only [f, Function.comp_apply, coordSplit]; ring
      rw [hfn, LogConcaveEntropy278.integrable_split_iff]
      refine ⟨hf₁.logLaw.law.integrable.mul_prod (hΦ₂_cov a b).1, ?_⟩
      have hsp := LogConcaveEntropy278.integral_split (n := m) (k := n')
        (fun p : Vec m × Vec n' => f₁ p.1 * ((Φ₂ p.2 a - p.2 a) * (Φ₂ p.2 b - p.2 b) * f₂ p.2))
      change (∫ x : Vec (m + n'), f₁ (LogConcaveEntropy278.split m n' x).1 *
        ((Φ₂ (LogConcaveEntropy278.split m n' x).2 a - (LogConcaveEntropy278.split m n' x).2 a) *
        (Φ₂ (LogConcaveEntropy278.split m n' x).2 b - (LogConcaveEntropy278.split m n' x).2 b) *
        f₂ (LogConcaveEntropy278.split m n' x).2)) = _
      rw [hsp, integral_prod_mul (f := f₁) (g := fun y : Vec n' => (Φ₂ y a - y a) * (Φ₂ y b - y b) * f₂ y),
        (hΦ₂_cov a b).2, hf₁.logLaw.law.mass, one_mul]
      dsimp only [v]; rw [Fin.addCases_right]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : Fin.natAdd m a ≠ Fin.natAdd m b := fun h => hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        simp [hab, hne]

private def blkCost (m : ℕ) (a : ℝ) (iso : Bool) : ℝ :=
  if iso then 2 * min (a ^ 2) (2 * a ^ 3 * Real.sqrt ((m : ℝ) / 12)) + a ^ 4 / 18
  else min (a ^ 2) (2 * a ^ 3 * Real.sqrt ((m : ℝ) / 12))

private def blkGain (m : ℕ) (a : ℝ) : ℝ :=
  max ((1 / (64 * Real.sqrt 3)) * Real.log (1 + a * Real.sqrt (m : ℝ)))
      (Real.log (a * Real.sqrt (m : ℝ)) - (Real.log (2 * Real.sqrt 3) + 1))

/-- Assemble a list of independent diagonal blocks `(m_j, a_j)` of total dimension `≤ n` into `Vec n`. -/
private theorem block_list_assembly (iso : Bool) :
    ∀ (blocks : List (ℕ × ℝ)) (n : ℕ),
      (∀ p ∈ blocks, 1 ≤ p.1 ∧ 0 < p.2 ∧ (iso = true → p.2 ≤ 1 / 64)) →
      (blocks.map Prod.fst).sum ≤ n →
      ∃ (f g : Vec n → ℝ) (Φ : Vec n → Vec n) (pos : Fin blocks.length ↪ Fin n) (v : Fin n → ℝ),
        IsotropicLogConcave f ∧
        LogConcaveDensity g ∧
        (iso = true → IsotropicLogConcave g) ∧
        Measurable Φ ∧
        (LogConcaveEntropy278.densityMeasure volume f).map Φ =
          LogConcaveEntropy278.densityMeasure volume g ∧
        (∀ i : Fin n, Integrable (fun x => (Φ x i - x i) * f x) volume ∧
          (∫ x, (Φ x i - x i) * f x) = 0) ∧
        (∀ i j : Fin n, Integrable (fun x => (Φ x i - x i) * (Φ x j - x j) * f x) volume ∧
          (∫ x, (Φ x i - x i) * (Φ x j - x j) * f x) = if i = j then v i else 0) ∧
        (∀ r : Fin n, r ∉ Set.range pos → v r = 0) ∧
        (∀ j : Fin blocks.length, v (pos j) ≤ blkCost (blocks.get j).1 (blocks.get j).2 iso) ∧
        (∑ j : Fin blocks.length, blkGain (blocks.get j).1 (blocks.get j).2) ≤
          diffEntropy g - diffEntropy f := by
  intro blocks
  induction blocks with
  | nil =>
    intro n _ _
    refine ⟨isoCubeDensity n, isoCubeDensity n, id, ⟨Fin.elim0, fun a => a.elim0⟩, fun _ => 0,
      isoCubeDensity_isotropic n, isoCubeDensity_logConcave n, fun _ => isoCubeDensity_isotropic n,
      measurable_id, by simp, fun i => ⟨by simpa using integrable_zero (Vec n) ℝ volume, by simp⟩,
      fun i j => ⟨by simpa using integrable_zero (Vec n) ℝ volume, by simp⟩,
      fun _ _ => rfl, fun j => j.elim0, by simp⟩
  | cons hd tl ih =>
    intro n hvalid hsum
    obtain ⟨hm, ha, ha_iso⟩ := hvalid hd (List.mem_cons_self ..)
    have hsum' : hd.1 + (tl.map Prod.fst).sum ≤ n := by simpa using hsum
    obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = hd.1 + n' := ⟨n - hd.1, by omega⟩
    have htl_sum : (tl.map Prod.fst).sum ≤ n' := by omega
    have htl_valid : ∀ p ∈ tl, 1 ≤ p.1 ∧ 0 < p.2 ∧ (iso = true → p.2 ≤ 1 / 64) :=
      fun p hp => hvalid p (List.mem_cons_of_mem hd hp)
    obtain ⟨f₁, g₁, Φ₁, hf₁, hg₁, hg₁_iso, hΦ₁_m, hΦ₁_push, hΦ₁_last, hΦ₁_d1, hΦ₁_m0, hΦ₁_d2, hΦ₁_var, hΦ₁_ent⟩ :=
      single_block_construction hm ha iso ha_iso
    obtain ⟨f₂, g₂, Φ₂, pos₂, v₂, hf₂, hg₂, hg₂_iso, hΦ₂_m, hΦ₂_push, hΦ₂_mean, hΦ₂_cov, hv₂_off, hv₂_on, hΦ₂_ent⟩ :=
      ih n' htl_valid htl_sum
    let last₁ : Fin hd.1 := ⟨hd.1 - 1, by omega⟩
    let v₁ : Fin hd.1 → ℝ := fun i =>
      if i = last₁ then ∫ x : Vec hd.1, (Φ₁ x last₁ - x last₁) ^ 2 * f₁ x else 0
    have hΦ₁_mean_all : ∀ i : Fin hd.1, Integrable (fun x => (Φ₁ x i - x i) * f₁ x) volume ∧
        (∫ x, (Φ₁ x i - x i) * f₁ x) = 0 := fun i => by
      by_cases hi : i = last₁
      · subst hi; exact ⟨hΦ₁_d1, hΦ₁_m0⟩
      · have h0 : (fun x : Vec hd.1 => (Φ₁ x i - x i) * f₁ x) = 0 := by
          funext x; rw [hΦ₁_last x i hi, sub_self, zero_mul]; rfl
        rw [h0]; exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    have hΦ₁_cov_all : ∀ i j : Fin hd.1, Integrable (fun x => (Φ₁ x i - x i) * (Φ₁ x j - x j) * f₁ x) volume ∧
        (∫ x, (Φ₁ x i - x i) * (Φ₁ x j - x j) * f₁ x) = if i = j then v₁ i else 0 := fun i j => by
      by_cases hi : i = last₁
      · subst hi
        by_cases hj : j = last₁
        · subst hj
          have hfn : (fun x : Vec hd.1 => (Φ₁ x last₁ - x last₁) * (Φ₁ x last₁ - x last₁) * f₁ x) =
              fun x => (Φ₁ x last₁ - x last₁) ^ 2 * f₁ x := by funext x; ring
          rw [hfn]; refine ⟨hΦ₁_d2, ?_⟩; dsimp only [v₁]; rw [if_pos rfl, if_pos rfl]
        · have h0 : (fun x : Vec hd.1 => (Φ₁ x last₁ - x last₁) * (Φ₁ x j - x j) * f₁ x) = 0 := by
            funext x; rw [hΦ₁_last x j hj, sub_self, mul_zero, zero_mul]; rfl
          rw [h0]; exact ⟨integrable_zero _ _ _, by simp [Ne.symm hj]⟩
      · have h0 : (fun x : Vec hd.1 => (Φ₁ x i - x i) * (Φ₁ x j - x j) * f₁ x) = 0 := by
          funext x; rw [hΦ₁_last x i hi, sub_self, zero_mul, zero_mul]; rfl
        rw [h0]; exact ⟨integrable_zero _ _ _, by simp [v₁, hi]⟩
    obtain ⟨hf, hg, hg_iso, hΦ_m, hΦ_push, hent, hmean, hcov⟩ :=
      combine_two_blocks hf₁ hg₁ hg₁_iso hΦ₁_m hΦ₁_push hΦ₁_mean_all hΦ₁_cov_all
        hf₂ hg₂ hg₂_iso hΦ₂_m hΦ₂_push hΦ₂_mean hΦ₂_cov
    let pos_fn : Fin (hd :: tl).length → Fin (hd.1 + n') :=
      Fin.cases (Fin.castAdd n' last₁) (fun j => Fin.natAdd hd.1 (pos₂ j))
    have hpos_inj : Function.Injective pos_fn := by
      intro a b hab
      refine Fin.cases (motive := fun a => pos_fn a = pos_fn b → a = b) ?_ (fun a' => ?_) a hab
      · refine Fin.cases (motive := fun b => pos_fn 0 = pos_fn b → 0 = b) (fun _ => rfl) (fun b' h => ?_) b
        exfalso; simp only [pos_fn, Fin.cases_zero, Fin.cases_succ] at h
        have := congrArg Fin.val h; simp at this; omega
      · refine Fin.cases (motive := fun b => pos_fn a'.succ = pos_fn b → a'.succ = b) (fun h => ?_) (fun b' h => ?_) b
        · exfalso; simp only [pos_fn, Fin.cases_zero, Fin.cases_succ] at h
          have := congrArg Fin.val h; simp at this; omega
        · simp only [pos_fn, Fin.cases_succ] at h
          have hval : pos₂ a' = pos₂ b' := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
          exact congrArg Fin.succ (pos₂.injective hval)
    let pos : Fin (hd :: tl).length ↪ Fin (hd.1 + n') := ⟨pos_fn, hpos_inj⟩
    refine ⟨_, _, _, pos, Fin.addCases v₁ v₂, hf, hg, hg_iso, hΦ_m, hΦ_push, hmean, hcov, ?_, ?_, ?_⟩
    · intro r hr
      refine Fin.addCases (motive := fun r => r ∉ Set.range pos → Fin.addCases (motive := fun _ => ℝ) v₁ v₂ r = (0 : ℝ))
        (fun a ha => ?_) (fun b hb => ?_) r hr
      · rw [Fin.addCases_left]
        dsimp only [v₁]
        rw [if_neg]
        intro heq; apply ha
        refine ⟨0, ?_⟩; subst heq; rfl
      · rw [Fin.addCases_right]
        refine hv₂_off b fun ⟨j, hj⟩ => hb ⟨j.succ, ?_⟩
        simp [pos, pos_fn, hj]
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [pos, pos_fn, Function.Embedding.coeFn_mk, Fin.cases_zero, Fin.addCases_left,
          List.get_eq_getElem, List.getElem_cons_zero, v₁, ↓reduceIte]
        exact hΦ₁_var
      · simp only [pos, pos_fn, Function.Embedding.coeFn_mk, Fin.cases_succ, Fin.addCases_right,
          List.get_eq_getElem, List.getElem_cons_succ]
        exact hv₂_on j'
    · change (∑ j : Fin (tl.length + 1), blkGain ((hd :: tl).get j).1 ((hd :: tl).get j).2) ≤ _
      rw [Fin.sum_univ_succ, hent]
      have h1 : blkGain ((hd :: tl).get 0).1 ((hd :: tl).get 0).2 ≤ diffEntropy g₁ - diffEntropy f₁ := hΦ₁_ent
      have h2 : (∑ j : Fin tl.length, blkGain ((hd :: tl).get j.succ).1 ((hd :: tl).get j.succ).2) ≤
          diffEntropy g₂ - diffEntropy f₂ := hΦ₂_ent
      linarith

/-- Any two embeddings `pos, target : Fin k ↪ Fin n` are intertwined by a permutation `σ : Equiv.Perm (Fin n)`
with `σ (pos j) = target j` for all `j : Fin k`. -/
private theorem exists_perm_of_embeddings {k n : ℕ} (pos target : Fin k ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin k, σ (pos j) = target j := by
  classical
  have hcard : (Finset.univ \ Finset.univ.image pos).card = (Finset.univ \ Finset.univ.image target).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ pos.injective, Finset.card_image_of_injective _ target.injective]
  have heq_card : Fintype.card {x : Fin n // x ∉ Set.range pos} =
      Fintype.card {x : Fin n // x ∉ Set.range target} := by
    have h1 : Fintype.card {x : Fin n // x ∉ Set.range pos} = (Finset.univ \ Finset.univ.image pos).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    have h2 : Fintype.card {x : Fin n // x ∉ Set.range target} = (Finset.univ \ Finset.univ.image target).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [h1, h2, hcard]
  obtain ⟨e_rest⟩ := Fintype.truncEquivOfCardEq heq_card |>.nonempty
  let f : Fin n → Fin n := fun x =>
    if h : ∃ j : Fin k, pos j = x then target h.choose
    else (e_rest ⟨x, fun ⟨j, hj⟩ => h ⟨j, hj⟩⟩).val
  have hf_pos : ∀ j : Fin k, f (pos j) = target j := fun j => by
    have hex : ∃ j' : Fin k, pos j' = pos j := ⟨j, rfl⟩
    dsimp only [f]; rw [dif_pos hex]
    congr 1; exact pos.injective hex.choose_spec
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    by_cases h1 : ∃ j : Fin k, pos j = x₁ <;> by_cases h2 : ∃ j : Fin k, pos j = x₂
    · simp only [f, dif_pos h1, dif_pos h2] at heq
      have hch := target.injective heq
      rw [← h1.choose_spec, ← h2.choose_spec, hch]
    · simp only [f, dif_pos h1, dif_neg h2] at heq
      exact absurd ⟨h1.choose, heq⟩ (e_rest ⟨x₂, fun ⟨j, hj⟩ => h2 ⟨j, hj⟩⟩).prop
    · simp only [f, dif_neg h1, dif_pos h2] at heq
      exact absurd ⟨h2.choose, heq.symm⟩ (e_rest ⟨x₁, fun ⟨j, hj⟩ => h1 ⟨j, hj⟩⟩).prop
    · simp only [f, dif_neg h1, dif_neg h2] at heq
      have hsub := e_rest.injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_pos⟩

/-- Rotate a diagonal-displacement coupling `(f₀, g₀, Φ₀)` by `R = U * P_σ` to align its
displacement directions with eigenvectors of `Sig`, yielding `LoewnerLE (dispSecondMoment π (Y - X)) Sig`. -/
private theorem rotate_diag_coupling {n : ℕ} {Sig : Matrix (Fin n) (Fin n) ℝ} (hSig : Sig.PosSemidef)
    {iso : Bool} {f₀ g₀ : Vec n → ℝ} {Φ₀ : Vec n → Vec n} {v : Fin n → ℝ}
    (hf₀ : IsotropicLogConcave f₀) (hg₀ : LogConcaveDensity g₀)
    (hg₀_iso : iso = true → IsotropicLogConcave g₀)
    (hΦ₀_m : Measurable Φ₀)
    (hΦ₀_push : (LogConcaveEntropy278.densityMeasure volume f₀).map Φ₀ =
      LogConcaveEntropy278.densityMeasure volume g₀)
    (hΦ₀_cov : ∀ i j : Fin n, Integrable (fun x => (Φ₀ x i - x i) * (Φ₀ x j - x j) * f₀ x) volume ∧
      (∫ x, (Φ₀ x i - x i) * (Φ₀ x j - x j) * f₀ x) = if i = j then v i else 0)
    (σ : Equiv.Perm (Fin n))
    (hv_le : ∀ r : Fin n, v (σ.symm r) ≤ hSig.isHermitian.eigenvalues r) :
    ∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
      IsotropicLogConcave f ∧
      LogConcaveDensity g ∧
      (iso = true → IsotropicLogConcave g) ∧
      IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
      LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig ∧
      diffEntropy g - diffEntropy f = diffEntropy g₀ - diffEntropy f₀ := by
  let U := eigMat hSig.isHermitian
  have hU := eigMat_orth hSig.isHermitian
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = σ j then 1 else 0
  have hP_orth : IsOrthogonalMatrix P := by
    rw [IsOrthogonalMatrix]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
    have hstep : ∀ k : Fin n, (if k = σ i then (1 : ℝ) else 0) * (if k = σ j then (1 : ℝ) else 0) =
        if k = σ i then (if σ i = σ j then (1 : ℝ) else 0) else 0 := fun k => by
      by_cases h1 : k = σ i <;> by_cases h2 : k = σ j
      · subst h1; simp [h2]
      · subst h1; simp [h2]
      · simp [h1]
      · simp [h1]
    simp_rw [hstep, Finset.sum_ite_eq' Finset.univ (σ i)]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h : i = j
    · subst h; simp
    · simp [h, σ.injective.ne h]
  let R : Matrix (Fin n) (Fin n) ℝ := U * P
  have hR_orth : IsOrthogonalMatrix R := by
    rw [IsOrthogonalMatrix]
    calc (U * P).transpose * (U * P)
        = P.transpose * (U.transpose * U) * P := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hP_orth]
  let f : Vec n → ℝ := rotateDensity R f₀
  let g : Vec n → ℝ := rotateDensity R g₀
  let Φ : Vec n → Vec n := fun y => R.mulVec (Φ₀ (R.transpose.mulVec y))
  have hR_cont : Continuous (fun x : Vec n => R.mulVec x) := R.mulVecLin.continuous_of_finiteDimensional
  have hRt_cont : Continuous (fun y : Vec n => R.transpose.mulVec y) :=
    R.transpose.mulVecLin.continuous_of_finiteDimensional
  have hΦ_m : Measurable Φ := hR_cont.measurable.comp (hΦ₀_m.comp hRt_cont.measurable)
  let μf := LogConcaveEntropy278.densityMeasure volume f
  let π : Measure (Vec n × Vec n) := μf.map (fun y => (y, Φ y))
  have hf_iso : IsotropicLogConcave f := hR_orth.rotateDensity_isotropic hf₀
  have hg_lc : LogConcaveDensity g := hR_orth.rotateDensity_logConcave hg₀
  have hg_iso : iso = true → IsotropicLogConcave g := fun h => hR_orth.rotateDensity_isotropic (hg₀_iso h)
  have hmap_rot : ∀ {h : Vec n → ℝ}, LogConcaveDensity h →
      (LogConcaveEntropy278.densityMeasure volume h).map R.mulVec =
        LogConcaveEntropy278.densityMeasure volume (rotateDensity R h) := fun hh => by
    have h1 := LogConcaveEntropy278.Affine.map_withDensity hR_orth.toLinearEquiv 0 hh.law
    simp only [add_zero] at h1
    rw [hR_orth.rotateDensity_eq_transform]
    exact h1
  have hm_pair : Measurable (fun y : Vec n => (y, Φ y)) := measurable_id.prodMk hΦ_m
  have hπ_prob : IsProbabilityMeasure π := by
    have : IsProbabilityMeasure μf := hf_iso.logLaw.law.prob
    exact ⟨by dsimp only [π]; rw [Measure.map_apply hm_pair MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hπ_fst : π.map Prod.fst = μf := by
    dsimp only [π]; rw [Measure.map_map measurable_fst hm_pair]
    exact Measure.map_id
  have hπ_snd : π.map Prod.snd = LogConcaveEntropy278.densityMeasure volume g := by
    dsimp only [π]; rw [Measure.map_map measurable_snd hm_pair]
    change μf.map Φ = _
    rw [show μf = (LogConcaveEntropy278.densityMeasure volume f₀).map R.mulVec from (hmap_rot hf₀.logLaw).symm,
      Measure.map_map hΦ_m hR_cont.measurable]
    have hcomp : Φ ∘ R.mulVec = R.mulVec ∘ Φ₀ := by
      funext x; simp only [Function.comp_apply, Φ, Matrix.mulVec_mulVec]
      rw [show R.transpose * R = 1 from hR_orth, Matrix.one_mulVec]
    rw [hcomp, ← Measure.map_map hR_cont.measurable hΦ₀_m, hΦ₀_push, hmap_rot hg₀]
  have hcoupl : IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) := ⟨hπ_prob, hπ_fst, hπ_snd⟩
  have hent : diffEntropy g - diffEntropy f = diffEntropy g₀ - diffEntropy f₀ := by
    rw [hR_orth.rotateDensity_diffEntropy hg₀, hR_orth.rotateDensity_diffEntropy hf₀.logLaw]
  -- Compute `dispSecondMoment π (z.2 - z.1) = U * diag (v ∘ σ.symm) * Uᵀ`:
  have hM_eq : dispSecondMoment π (fun z => z.2 - z.1) =
      U * Matrix.diagonal (fun r => v (σ.symm r)) * U.transpose := by
    ext i j
    simp only [dispSecondMoment, Matrix.of_apply]
    have hfn : (fun x : Vec n => (Φ (hR_orth.toLinearEquiv x) i - hR_orth.toLinearEquiv x i) *
        (Φ (hR_orth.toLinearEquiv x) j - hR_orth.toLinearEquiv x j) * f₀ x) =
        fun x => ∑ k : Fin n, ∑ l : Fin n,
          (R i k * R j l) * ((Φ₀ x k - x k) * (Φ₀ x l - x l) * f₀ x) := by
      funext x
      have h1 : ∀ r, Φ (hR_orth.toLinearEquiv x) r - hR_orth.toLinearEquiv x r =
          ∑ k : Fin n, R r k * (Φ₀ x k - x k) := fun r => by
        have hx_r : R.transpose.mulVec (R.mulVec x) = x := by
          rw [Matrix.mulVec_mulVec, hR_orth, Matrix.one_mulVec]
        change (R.mulVec (Φ₀ (R.transpose.mulVec (R.mulVec x)))) r - (R.mulVec x) r = _
        rw [hx_r]
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [h1 i, h1 j, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hint_map : (∫ z : Vec n × Vec n, (z.2 - z.1) i * (z.2 - z.1) j ∂π) =
        ∫ y : Vec n, (Φ y i - y i) * (Φ y j - y j) ∂μf := by
      have hc : Continuous (fun z : Vec n × Vec n => (z.2 - z.1) i * (z.2 - z.1) j) := by
        simp only [Pi.sub_apply]; fun_prop
      dsimp only [π]
      exact integral_map hm_pair.aemeasurable hc.aestronglyMeasurable
    rw [hint_map, hf_iso.logLaw.law.integral]
    dsimp only [f]
    rw [hR_orth.rotateDensity_eq_transform, LogConcaveEntropy278.Affine.integral_mul_transform]
    simp only [add_zero]
    rw [hfn, integral_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun l _ =>
      (hΦ₀_cov k l).1.const_mul _]
    have hlhs : (∑ k : Fin n, ∫ x : Vec n, ∑ l : Fin n,
        (R i k * R j l) * ((Φ₀ x k - x k) * (Φ₀ x l - x l) * f₀ x)) =
        ∑ k : Fin n, R i k * v k * R j k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum Finset.univ fun l _ => (hΦ₀_cov k l).1.const_mul _]
      simp_rw [integral_const_mul, (hΦ₀_cov k _).2, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ k]
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    rw [hlhs]
    -- Show `R i k = U i (σ k)`, so `∑ k, R i k * v k * R j k = ∑ r, U i r * v (σ.symm r) * U j r`:
    have hR_val : ∀ a k : Fin n, R a k = U a (σ k) := fun a k => by
      simp only [R, Matrix.mul_apply, P, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq' Finset.univ (σ k), Finset.mem_univ, ↓reduceIte]
    simp_rw [hR_val]
    have hsum_reidx : (∑ k : Fin n, U i (σ k) * v k * U j (σ k)) =
        ∑ r : Fin n, U i r * v (σ.symm r) * U j r := by
      refine Fintype.sum_equiv σ (fun k => U i (σ k) * v k * U j (σ k))
        (fun r => U i r * v (σ.symm r) * U j r) fun k => by simp
    rw [hsum_reidx]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ r]; simp only [Finset.mem_univ, ↓reduceIte]
  have hLoew : LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig := by
    rw [LoewnerLE, hM_eq, spectral_eq hSig.isHermitian]
    have hsub : U * Matrix.diagonal hSig.isHermitian.eigenvalues * U.transpose -
        U * Matrix.diagonal (fun r => v (σ.symm r)) * U.transpose =
        U * Matrix.diagonal (fun r => hSig.isHermitian.eigenvalues r - v (σ.symm r)) * U.transpose := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a b; by_cases h : a = b <;> simp [h]
    rw [hsub]
    exact conj_diagonal_posSemidef fun r => sub_nonneg.mpr (hv_le r)
  exact ⟨f, g, π, hf_iso, hg_lc, hg_iso, hcoupl, hLoew, hent⟩

/-- Unified simultaneous lower bound for BOTH non-isotropic (`iso = false`) and isotropic (`iso = true`)
cases of Theorem 9.1. -/
private theorem disp_lower_unified (iso : Bool) {n : ℕ} (hn : 1 ≤ n)
    (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosSemidef) (s L : ℝ)
    (hspec : if iso then IsDispSpecParamTrunc Sig hSig s L else IsDispSpecParam Sig hSig s L) :
    let c_low : ℝ := 1 / (64 * Real.sqrt 3) * (1 / 64) / (6 * Real.sqrt 2)
    let C_low : ℝ := (Real.log (2 * Real.sqrt 3) + 1) + Real.log (64 * Real.sqrt 2) + (1 / 2) * Real.log 2 + 1 / 2
    ∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
      IsotropicLogConcave f ∧
      LogConcaveDensity g ∧
      (iso = true → IsotropicLogConcave g) ∧
      IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
      LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig ∧
      max (c_low * (s + L)) (L - C_low * s) ≤ diffEntropy g - diffEntropy f := by
  intro c_low C_low
  by_cases hSig0 : Sig = 0
  · -- Zero matrix case: `s = 0, L = 0`, identity coupling on `isoCubeDensity n`:
    have hsL : s = 0 ∧ L = 0 := by
      cases iso
      · simp only [Bool.false_eq_true, ↓reduceIte, IsDispSpecParam, hSig0] at hspec; exact hspec
      · simp only [↓reduceIte, IsDispSpecParamTrunc, hSig0] at hspec; exact hspec
    rcases hsL with ⟨rfl, rfl⟩
    let f := isoCubeDensity n
    let μf := LogConcaveEntropy278.densityMeasure volume f
    let π := μf.map (fun x => (x, x))
    have : IsProbabilityMeasure μf := (isoCubeDensity_logConcave n).law.prob
    have hm_diag : Measurable (fun x : Vec n => (x, x)) := measurable_id.prodMk measurable_id
    have hπ_prob : IsProbabilityMeasure π :=
      ⟨by dsimp only [π]; rw [Measure.map_apply hm_diag MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hcoupl : IsCoupling π f μf :=
      ⟨hπ_prob,
       by dsimp only [π]; rw [Measure.map_map measurable_fst hm_diag]; exact Measure.map_id,
       by dsimp only [π]; rw [Measure.map_map measurable_snd hm_diag]; exact Measure.map_id⟩
    have hM0 : dispSecondMoment π (fun z => z.2 - z.1) = 0 := by
      ext i j
      simp only [dispSecondMoment, Matrix.of_apply, Matrix.zero_apply]
      have hc : Continuous (fun z : Vec n × Vec n => (z.2 - z.1) i * (z.2 - z.1) j) := by
        simp only [Pi.sub_apply]; fun_prop
      dsimp only [π]
      rw [integral_map hm_diag.aemeasurable hc.aestronglyMeasurable]
      simp
    refine ⟨f, f, π, isoCubeDensity_isotropic n, isoCubeDensity_logConcave n,
      fun _ => isoCubeDensity_isotropic n, hcoupl, ?_, by simp⟩
    rw [LoewnerLE, hSig0, hM0, sub_zero]
    exact Matrix.PosSemidef.zero
  · -- Nonzero case: extract `0 < s`, `s = ∑ min 1 (√q_i)`, `L = (1/2) ∑ log(1 + q_i)`:
    let ev : Fin n → ℝ := hSig.isHermitian.eigenvalues
    let μ : Fin n → ℝ := fun i => if iso then min (ev i) 1 else ev i
    have hμ_nn : ∀ i, 0 ≤ μ i := fun i => by
      dsimp only [μ]; cases iso
      · simpa using hSig.eigenvalues_nonneg i
      · simpa using le_min (hSig.eigenvalues_nonneg i) zero_le_one
    have hμ_le_ev : ∀ i, μ i ≤ ev i := fun i => by
      dsimp only [μ]; cases iso
      · simp
      · simpa using min_le_left (ev i) 1
    have hμ_le_one : iso = true → ∀ i, μ i ≤ 1 := fun hiso i => by
      simp [μ, hiso]
    have hspec_nz : 0 < s ∧
        s = ∑ i : Fin n, min 1 (Real.sqrt ((n : ℝ) * μ i / s)) ∧
        L = (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (1 + (n : ℝ) * μ i / s) := by
      cases iso
      · simp only [Bool.false_eq_true, ↓reduceIte, IsDispSpecParam, hSig0] at hspec
        simpa [μ, ev] using hspec
      · simp only [↓reduceIte, IsDispSpecParamTrunc, hSig0] at hspec
        simpa [μ, ev] using hspec
    obtain ⟨hs_pos, hs_eq, hL_eq⟩ := hspec_nz
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let q : Fin n → ℝ := fun i => (n : ℝ) * μ i / s
    have hq_nn : ∀ i, 0 ≤ q i := fun i => div_nonneg (mul_nonneg hn_pos.le (hμ_nn i)) hs_pos.le
    let b : Fin n → ℝ := fun i => ((n : ℝ) / s) * min 1 (Real.sqrt (q i))
    have hb_nn : ∀ i, 0 ≤ b i := fun i => mul_nonneg (by positivity) (le_min zero_le_one (Real.sqrt_nonneg _))
    have hb_sum : (∑ i : Fin n, b i) = (n : ℝ) := by
      dsimp only [b]; rw [← Finset.mul_sum, ← hs_eq]; field_simp [hs_pos.ne']
    -- Allocate index subset `I : Finset (Fin n)` and block sizes `m : Fin n → ℕ`:
    have halloc : ∃ (I : Finset (Fin n)) (m : Fin n → ℕ),
        (∀ i ∈ I, 0 < μ i ∧ 1 ≤ m i ∧ b i / 2 ≤ (m i : ℝ)) ∧
        (∑ i ∈ I, m i) ≤ n ∧
        (∀ i : Fin n, 1 ≤ q i → i ∈ I) ∧
        (1 / 2 : ℝ) * (∑ i : Fin n, Real.log (1 + Real.sqrt (q i))) ≤
          ∑ i ∈ I, Real.log (1 + Real.sqrt (q i)) := by
      by_cases hs_big : (n : ℝ) / 2 ≤ s
      · refine ⟨Finset.univ.filter (fun i => 0 < μ i), fun _ => 1, ?_, ?_, ?_, ?_⟩
        · intro i hi
          have hμp : 0 < μ i := (Finset.mem_filter.mp hi).2
          refine ⟨hμp, le_rfl, ?_⟩
          have h1 : b i ≤ (n : ℝ) / s := by
            dsimp only [b]; exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
          have h2 : (n : ℝ) / s ≤ 2 := by rw [div_le_iff₀ hs_pos]; linarith
          simp only [Nat.cast_one]; linarith
        · simp only [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_univ _).trans (by simp)
        · intro i hqi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hpos : 0 < (n : ℝ) * μ i / s := lt_of_lt_of_le zero_lt_one hqi
          have hmul : 0 < (n : ℝ) * μ i := (div_pos_iff_of_pos_right hs_pos).mp hpos
          exact pos_of_mul_pos_right hmul hn_pos.le
        · have hEq : (∑ i ∈ Finset.univ.filter (fun i => 0 < μ i), Real.log (1 + Real.sqrt (q i))) =
              ∑ i : Fin n, Real.log (1 + Real.sqrt (q i)) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
            have hμ0 : μ i = 0 := le_antisymm (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hμ_nn i)
            simp [q, hμ0]
          rw [hEq]
          have hnn : 0 ≤ ∑ i : Fin n, Real.log (1 + Real.sqrt (q i)) :=
            Finset.sum_nonneg fun i _ => Real.log_nonneg (by linarith [Real.sqrt_nonneg (q i)])
          linarith
      · push Not at hs_big
        -- Sort `Fin n` by `μ` descending via `Tuple.sort` on `fun i => -μ i`:
        let perm : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -μ i)
        have hperm_anti : ∀ a b : Fin n, a ≤ b → μ (perm b) ≤ μ (perm a) := fun a b hab => by
          have := Tuple.monotone_sort (fun i : Fin n => -μ i) hab
          simp only [Function.comp_apply] at this; linarith
        let k : ℕ := (n + 1) / 2
        have hk_le : k ≤ n := by dsimp [k]; omega
        let Top : Finset (Fin n) := Finset.univ.filter (fun i => (perm.symm i).val < k)
        let I : Finset (Fin n) := Top.filter (fun i => 0 < μ i)
        let m : Fin n → ℕ := fun i => Nat.ceil (b i / 2)
        have hTop_card : Top.card = k := by
          have h1 : Top = (Finset.univ.filter (fun j : Fin n => j.val < k)).image perm := by
            ext i; simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨perm.symm i, h, perm.apply_symm_apply i⟩,
              fun ⟨j, hj, heq⟩ => by rw [← heq, perm.symm_apply_apply]; exact hj⟩
          rw [h1, Finset.card_image_of_injective _ perm.injective]
          have h2 : (Finset.univ.filter (fun j : Fin n => j.val < k)).card = k := by
            have hbij : (Finset.univ.filter (fun j : Fin n => j.val < k)) =
                (Finset.univ : Finset (Fin k)).image (fun r => ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨r, hr⟩ => by rw [← hr]; exact r.isLt⟩
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
            simp
          exact h2
        refine ⟨I, m, ?_, ?_, ?_, ?_⟩
        · intro i hi
          have hμp : 0 < μ i := (Finset.mem_filter.mp hi).2
          have hbp : 0 < b i := by
            dsimp only [b]
            have hqp : 0 < q i := div_pos (mul_pos hn_pos hμp) hs_pos
            exact mul_pos (by positivity) (lt_min zero_lt_one (Real.sqrt_pos.mpr hqp))
          exact ⟨hμp, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (half_pos hbp)).ne', Nat.le_ceil _⟩
        · -- `∑ i ∈ I, m i ≤ n`:
          by_cases hIe : I = ∅
          · simp [hIe]
          · have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIe
            have hlt_real : ((∑ i ∈ I, m i : ℕ) : ℝ) < (n : ℝ) + 1 / 2 := by
              rw [Nat.cast_sum]
              have hlt1 : (∑ i ∈ I, (m i : ℝ)) < ∑ i ∈ I, (b i / 2 + 1) :=
                Finset.sum_lt_sum_of_nonempty hIne fun i _ => Nat.ceil_lt_add_one (div_nonneg (hb_nn i) (by norm_num))
              have hle2 : (∑ i ∈ I, (b i / 2 + 1)) ≤ (n : ℝ) / 2 + (k : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
                have hsum_le : (∑ i ∈ I, b i) ≤ (n : ℝ) := by
                  rw [← hb_sum]
                  exact Finset.sum_le_univ_sum_of_nonneg hb_nn
                have hcard_le : (I.card : ℝ) ≤ (k : ℝ) := by
                  have : I.card ≤ Top.card := Finset.card_le_card (Finset.filter_subset _ _)
                  rw [hTop_card] at this; exact_mod_cast this
                linarith
              have hk_bound : (n : ℝ) / 2 + (k : ℝ) ≤ (n : ℝ) + 1 / 2 := by
                have h2k : 2 * k ≤ n + 1 := by dsimp [k]; omega
                have h2k' : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h2k
                linarith
              linarith
            by_contra hgt; push Not at hgt
            have : (n : ℝ) + 1 ≤ ((∑ i ∈ I, m i : ℕ) : ℝ) := by exact_mod_cast hgt
            linarith
        · -- Every `i` with `1 ≤ q i` is in `I`:
          intro i hqi
          have hμp : 0 < μ i := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hs_pos).mp (lt_of_lt_of_le zero_lt_one hqi)) hn_pos.le
          refine Finset.mem_filter.mpr ⟨?_, hμp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; push Not at hge
          -- Then for all `r < k`, `μ (perm r) ≥ μ i`, so `q (perm r) ≥ 1`, giving `k` indices with `min 1 √q = 1`, contradicting `s < n/2 ≤ k`!
          have hge_s : (k : ℝ) ≤ s := by
            rw [hs_eq]
            have hsub : (∑ j ∈ Top, min 1 (Real.sqrt (q j))) ≤ ∑ j : Fin n, min 1 (Real.sqrt (q j)) :=
              Finset.sum_le_univ_sum_of_nonneg fun j => le_min zero_le_one (Real.sqrt_nonneg _)
            have htop_ge : (k : ℝ) ≤ ∑ j ∈ Top, min 1 (Real.sqrt (q j)) := by
              have hcard : (k : ℝ) = ∑ _j ∈ Top, (1 : ℝ) := by simp [hTop_card]
              rw [hcard]
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_lt : (perm.symm j).val < k := (Finset.mem_filter.mp hj).2
              have hle_ord : perm.symm j ≤ perm.symm i := Fin.le_iff_val_le_val.mpr (le_trans hj_lt.le hge)
              have hμ_ge : μ i ≤ μ j := by
                have := hperm_anti (perm.symm j) (perm.symm i) hle_ord
                simpa using this
              have hq_ge : 1 ≤ q j := hqi.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hμ_ge hn_pos.le) hs_pos.le)
              rw [min_eq_left (Real.one_le_sqrt.mpr hq_ge)]
            exact htop_ge.trans hsub
          have hk_ge : (n : ℝ) / 2 ≤ (k : ℝ) := by
            have h2k : n ≤ 2 * k := by dsimp [k]; omega
            have h2k' : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
            linarith
          linarith
        · -- `∑_{i ∈ I} log(1 + √q_i) ≥ (1/2) ∑_i log(1 + √q_i)`:
          have hI_eq_Top : (∑ i ∈ I, Real.log (1 + Real.sqrt (q i))) =
              ∑ i ∈ Top, Real.log (1 + Real.sqrt (q i)) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i hiT hiI => ?_
            have hμ0 : μ i = 0 := le_antisymm (not_lt.mp fun h => hiI (Finset.mem_filter.mpr ⟨hiT, h⟩)) (hμ_nn i)
            simp [q, hμ0]
          rw [hI_eq_Top]
          -- Compare `∑_{i ∉ Top}` with `∑_{i ∈ Top}` by pairing `j = k + r` with `r`:
          let g : Fin n → ℝ := fun i => Real.log (1 + Real.sqrt (q i))
          have hg_nn : ∀ i, 0 ≤ g i := fun i => Real.log_nonneg (by linarith [Real.sqrt_nonneg (q i)])
          have hg_anti : ∀ a b : Fin n, a ≤ b → g (perm b) ≤ g (perm a) := fun a b hab =>
            Real.log_le_log (by linarith [Real.sqrt_nonneg (q (perm b))])
              (by linarith [Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hperm_anti a b hab) hn_pos.le) hs_pos.le)])
          have hsplit : (∑ i : Fin n, g i) = (∑ i ∈ Top, g i) + ∑ i ∈ Finset.univ \ Top, g i :=
            (Finset.sum_sdiff (Finset.subset_univ Top)).symm.trans (add_comm _ _)
          have hcompl_le : (∑ i ∈ Finset.univ \ Top, g i) ≤ ∑ i ∈ Top, g i := by
            have hnk : n - k ≤ k := by dsimp [k]; omega
            let f_inj : Fin n → Fin n := fun i =>
              if h : k ≤ (perm.symm i).val then perm ⟨(perm.symm i).val - k, by omega⟩ else i
            have hf_mem : ∀ i ∈ Finset.univ \ Top, f_inj i ∈ Top := fun i hi => by
              have hnot : ¬ (perm.symm i).val < k := fun h =>
                (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hge : k ≤ (perm.symm i).val := not_lt.mp hnot
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp only [f_inj]; rw [dif_pos hge, perm.symm_apply_apply]
              have := (perm.symm i).isLt; dsimp only [k] at *; omega
            have hf_injOn : Set.InjOn f_inj (Finset.univ \ Top : Finset (Fin n)) := by
              intro i₁ hi₁ i₂ hi₂ heq
              have hge1 : k ≤ (perm.symm i₁).val := not_lt.mp fun h =>
                (Finset.mem_sdiff.mp hi₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hge2 : k ≤ (perm.symm i₂).val := not_lt.mp fun h =>
                (Finset.mem_sdiff.mp hi₂).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              dsimp only [f_inj] at heq; rw [dif_pos hge1, dif_pos hge2] at heq
              have hval : (perm.symm i₁).val - k = (perm.symm i₂).val - k :=
                congrArg Fin.val (perm.injective heq)
              exact perm.symm.injective (Fin.ext (by omega))
            have hf_le : ∀ i ∈ Finset.univ \ Top, g i ≤ g (f_inj i) := fun i hi => by
              have hge : k ≤ (perm.symm i).val := not_lt.mp fun h =>
                (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              dsimp only [f_inj]; rw [dif_pos hge]
              have h1 := hg_anti ⟨(perm.symm i).val - k, by omega⟩ (perm.symm i)
                (Fin.le_iff_val_le_val.mpr (Nat.sub_le _ _))
              simpa using h1
            calc (∑ i ∈ Finset.univ \ Top, g i)
                ≤ ∑ i ∈ Finset.univ \ Top, g (f_inj i) := Finset.sum_le_sum hf_le
              _ = ∑ j ∈ (Finset.univ \ Top).image f_inj, g j := (Finset.sum_image hf_injOn).symm
              _ ≤ ∑ j ∈ Top, g j :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.image_subset_iff.mpr hf_mem) (fun j _ _ => hg_nn j)
          linarith
    obtain ⟨I, m, hI_prop, hI_sum, hI_ge1, hI_half⟩ := halloc
    -- Build the list of blocks for `i ∈ I` with `η = 1 / 64`:
    let η : ℝ := 1 / 64
    let a_fn : Fin n → ℝ := fun i =>
      if q i < 1 then η * Real.sqrt (q i / (m i : ℝ)) else η * Real.sqrt (μ i)
    let Ilist : List (Fin n) := I.toList
    have hIlist_nodup : Ilist.Nodup := Finset.nodup_toList I
    have hIlist_mem : ∀ i, i ∈ Ilist ↔ i ∈ I := fun i => Finset.mem_toList
    let blocks : List (ℕ × ℝ) := Ilist.map (fun i => (m i, a_fn i))
    have hblocks_valid : ∀ p ∈ blocks, 1 ≤ p.1 ∧ 0 < p.2 ∧ (iso = true → p.2 ≤ 1 / 64) := by
      intro p hp
      obtain ⟨i, hi_l, rfl⟩ := List.mem_map.mp hp
      have hi : i ∈ I := (hIlist_mem i).mp hi_l
      obtain ⟨hμp, hm1, hbm⟩ := hI_prop i hi
      have hqp : 0 < q i := div_pos (mul_pos hn_pos hμp) hs_pos
      have hm_pos : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast hm1
      refine ⟨hm1, ?_, ?_⟩
      · dsimp only [a_fn]; split_ifs <;> positivity
      · intro hiso
        have hμ1 := hμ_le_one hiso i
        dsimp only [a_fn]
        split_ifs with hq1
        · have hdiv1 : q i / (m i : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (hq1.le.trans (by exact_mod_cast hm1))
          have hsq1 : Real.sqrt (q i / (m i : ℝ)) ≤ 1 := Real.sqrt_le_one.mpr hdiv1
          dsimp only [η]; nlinarith
        · have hsq1 : Real.sqrt (μ i) ≤ 1 := Real.sqrt_le_one.mpr hμ1
          dsimp only [η]; nlinarith
    have hsum_toList : ∀ {α : Type} [AddCommMonoid α] (S : Finset (Fin n)) (F : Fin n → α),
        (S.toList.map F).sum = ∑ i ∈ S, F i := fun S F => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hblocks_sum : (blocks.map Prod.fst).sum ≤ n := by
      have h1 : blocks.map Prod.fst = Ilist.map m := by simp [blocks]
      rw [h1]; dsimp only [Ilist]; rw [hsum_toList I m]; exact hI_sum
    obtain ⟨f₀, g₀, Φ₀, pos, v, hf₀, hg₀, hg₀_iso, hΦ₀_m, hΦ₀_push, _, hΦ₀_cov, hv_off, hv_on, hent₀⟩ :=
      block_list_assembly iso blocks n hblocks_valid hblocks_sum
    -- Target embedding `target : Fin blocks.length ↪ Fin n` sending `j ↦ Ilist[j]`:
    have hlen : blocks.length = Ilist.length := by simp [blocks]
    let target_fn : Fin blocks.length → Fin n := fun j => Ilist.get ⟨j.val, by omega⟩
    have htarget_inj : Function.Injective target_fn := fun j₁ j₂ heq => by
      have h1 := (List.nodup_iff_injective_get.mp hIlist_nodup) heq
      exact Fin.ext (by simpa [Fin.ext_iff] using h1)
    let target : Fin blocks.length ↪ Fin n := ⟨target_fn, htarget_inj⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_embeddings pos target
    -- Verify `v (σ.symm r) ≤ ev r` for all `r : Fin n`:
    have hv_le : ∀ r : Fin n, v (σ.symm r) ≤ ev r := fun r => by
      by_cases hr : ∃ j : Fin blocks.length, target j = r
      · obtain ⟨j, rfl⟩ := hr
        have hsym : σ.symm (target j) = pos j := by rw [← hσ j, σ.symm_apply_apply]
        rw [hsym]
        set i := target j
        have hi_mem : i ∈ I := (hIlist_mem i).mp (List.get_mem Ilist _)
        obtain ⟨hμp, hm1, hbm⟩ := hI_prop i hi_mem
        have hm_pos : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast hm1
        have hqp : 0 < q i := div_pos (mul_pos hn_pos hμp) hs_pos
        have hblk_j : blocks.get j = (m i, a_fn i) := by
          simp [blocks, target, target_fn, i]
        have hvj := hv_on j
        rw [hblk_j] at hvj
        refine hvj.trans ((?_: blkCost (m i) (a_fn i) iso ≤ μ i).trans (hμ_le_ev i))
        -- Prove `blkCost (m i) (a_fn i) iso ≤ μ i`:
        have hbase_cost : min (a_fn i ^ 2) (2 * a_fn i ^ 3 * Real.sqrt ((m i : ℝ) / 12)) ≤ (1 / 4 : ℝ) * μ i := by
          by_cases hq1 : q i < 1
          · refine (min_le_right _ _).trans ?_
            have ha_eq : a_fn i = η * Real.sqrt (q i / (m i : ℝ)) := if_pos hq1
            rw [ha_eq]
            have hbi : b i = ((n : ℝ) / s) * Real.sqrt (q i) := by
              dsimp only [b]; rw [min_eq_right (Real.sqrt_le_one.mpr hq1.le)]
            have hm_ge : ((n : ℝ) / (2 * s)) * Real.sqrt (q i) ≤ (m i : ℝ) := by
              have hbi2 : b i / 2 = ((n : ℝ) / (2 * s)) * Real.sqrt (q i) := by rw [hbi]; ring
              linarith
            have hq32 : q i * Real.sqrt (q i) / (m i : ℝ) ≤ 2 * μ i := by
              rw [div_le_iff₀ hm_pos]
              have h1 : q i * Real.sqrt (q i) = 2 * μ i * (((n : ℝ) / (2 * s)) * Real.sqrt (q i)) := by
                dsimp only [q]; field_simp [hs_pos.ne']
              rw [h1]; exact mul_le_mul_of_nonneg_left hm_ge (by positivity)
            have hcalc : 2 * (η * Real.sqrt (q i / (m i : ℝ))) ^ 3 * Real.sqrt ((m i : ℝ) / 12) =
                (2 / Real.sqrt 12) * η ^ 3 * (q i * Real.sqrt (q i) / (m i : ℝ)) := by
              have hpow3 : Real.sqrt (q i / (m i : ℝ)) ^ 3 =
                  (q i / (m i : ℝ)) * Real.sqrt (q i / (m i : ℝ)) := by
                rw [pow_succ, Real.sq_sqrt (by positivity)]
              rw [mul_pow, hpow3, Real.sqrt_div hqp.le, Real.sqrt_div hm_pos.le]
              have h12ne : Real.sqrt 12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
              have hsmne : Real.sqrt (m i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
              field_simp [hm_pos.ne', h12ne, hsmne]
            rw [hcalc]
            have hsqrt12 : (1 : ℝ) ≤ Real.sqrt 12 := Real.one_le_sqrt.mpr (by norm_num)
            have hcoef : (2 / Real.sqrt 12) * η ^ 3 ≤ 1 / 8 := by
              have h1 : 2 / Real.sqrt 12 ≤ 2 := div_le_self (by norm_num) hsqrt12
              have h2 : η ^ 3 ≤ 1 / 16 := by dsimp only [η]; norm_num
              calc (2 / Real.sqrt 12) * η ^ 3 ≤ 2 * (1 / 16) :=
                    mul_le_mul h1 h2 (by positivity) (by norm_num)
                _ = 1 / 8 := by norm_num
            calc (2 / Real.sqrt 12) * η ^ 3 * (q i * Real.sqrt (q i) / (m i : ℝ))
                ≤ (1 / 8) * (2 * μ i) := mul_le_mul hcoef hq32 (by positivity) (by norm_num)
              _ = (1 / 4 : ℝ) * μ i := by ring
          · refine (min_le_left _ _).trans ?_
            have ha_eq : a_fn i = η * Real.sqrt (μ i) := if_neg hq1
            rw [ha_eq, mul_pow, Real.sq_sqrt hμp.le]
            dsimp only [η]; nlinarith
        dsimp only [blkCost]
        cases hiso : iso
        · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
        · simp only [↓reduceIte]
          have ha4 : a_fn i ^ 4 ≤ 2 * η ^ 4 * μ i := by
            have hμ1 := hμ_le_one hiso i
            by_cases hq1 : q i < 1
            · have ha_eq : a_fn i = η * Real.sqrt (q i / (m i : ℝ)) := if_pos hq1
              rw [ha_eq, mul_pow, show (Real.sqrt (q i / (m i : ℝ))) ^ 4 = (q i / (m i : ℝ)) ^ 2 by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
              have hbi : b i = ((n : ℝ) / s) * Real.sqrt (q i) := by
                dsimp only [b]; rw [min_eq_right (Real.sqrt_le_one.mpr hq1.le)]
              have hm_ge : ((n : ℝ) / (2 * s)) * Real.sqrt (q i) ≤ (m i : ℝ) := by
                have hbi2 : b i / 2 = ((n : ℝ) / (2 * s)) * Real.sqrt (q i) := by rw [hbi]; ring
                linarith
              have hq32 : q i * Real.sqrt (q i) / (m i : ℝ) ≤ 2 * μ i := by
                rw [div_le_iff₀ hm_pos]
                have h1 : q i * Real.sqrt (q i) = 2 * μ i * (((n : ℝ) / (2 * s)) * Real.sqrt (q i)) := by
                  dsimp only [q]; field_simp [hs_pos.ne']
                rw [h1]; exact mul_le_mul_of_nonneg_left hm_ge (by positivity)
              have hle1 : (q i / (m i : ℝ)) ^ 2 ≤ q i * Real.sqrt (q i) / (m i : ℝ) := by
                rw [div_pow, div_le_div_iff₀ (pow_pos hm_pos 2) hm_pos]
                have hsq1 : Real.sqrt (q i) ≤ 1 := Real.sqrt_le_one.mpr hq1.le
                have hq_le_sq : q i ≤ Real.sqrt (q i) := by
                  have := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg (q i))
                  rwa [Real.mul_self_sqrt hqp.le, mul_one] at this
                have hm1' : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm1
                have h1 : q i ^ 2 ≤ q i * Real.sqrt (q i) := by nlinarith
                have hm_le_sq : (m i : ℝ) ≤ (m i : ℝ) ^ 2 := by nlinarith
                exact mul_le_mul h1 hm_le_sq hm_pos.le (by positivity)
              calc η ^ 4 * (q i / (m i : ℝ)) ^ 2
                  ≤ η ^ 4 * (2 * μ i) := mul_le_mul_of_nonneg_left (hle1.trans hq32) (by positivity)
                _ = 2 * η ^ 4 * μ i := by ring
            · have ha_eq : a_fn i = η * Real.sqrt (μ i) := if_neg hq1
              rw [ha_eq, mul_pow, show (Real.sqrt (μ i)) ^ 4 = (μ i) ^ 2 by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hμp.le]]
              have hμ2 : μ i ^ 2 ≤ 2 * μ i := by nlinarith
              calc η ^ 4 * μ i ^ 2
                  ≤ η ^ 4 * (2 * μ i) := mul_le_mul_of_nonneg_left hμ2 (by positivity)
                _ = 2 * η ^ 4 * μ i := by ring
          have h1 : a_fn i ^ 4 / 18 ≤ (1 / 2 : ℝ) * μ i := by
            have hη4_le : 2 * η ^ 4 / 18 ≤ 1 / 2 := by dsimp only [η]; norm_num
            calc a_fn i ^ 4 / 18 ≤ (2 * η ^ 4 * μ i) / 18 := div_le_div_of_nonneg_right ha4 (by norm_num)
              _ = (2 * η ^ 4 / 18) * μ i := by ring
              _ ≤ (1 / 2) * μ i := mul_le_mul_of_nonneg_right hη4_le hμp.le
          linarith
      · have hnot : σ.symm r ∉ Set.range pos := fun ⟨j, hj⟩ => hr ⟨j, by rw [← hσ j, hj, σ.apply_symm_apply]⟩
        rw [hv_off _ hnot]
        exact hSig.eigenvalues_nonneg r
    obtain ⟨f, g, π, hf_iso, hg_lc, hg_iso, hcoupl, hLoew, hent_eq⟩ :=
      rotate_diag_coupling hSig hf₀ hg₀ hg₀_iso hΦ₀_m hΦ₀_push hΦ₀_cov σ hv_le
    refine ⟨f, g, π, hf_iso, hg_lc, hg_iso, hcoupl, hLoew, ?_⟩
    rw [hent_eq]
    -- Convert `∑ j, blkGain (blocks.get j)` to `∑ i ∈ I, blkGain (m i) (a_fn i)`:
    have hsum_blk : (∑ j : Fin blocks.length, blkGain (blocks.get j).1 (blocks.get j).2) =
        ∑ i ∈ I, blkGain (m i) (a_fn i) := by
      have h1 : (∑ j : Fin blocks.length, blkGain (blocks.get j).1 (blocks.get j).2) =
          ∑ j : Fin Ilist.length, blkGain (m (Ilist.get j)) (a_fn (Ilist.get j)) := by
        refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
        simp [blocks]
      rw [h1, ← List.sum_ofFn]
      have h2 : List.ofFn (fun j : Fin Ilist.length => blkGain (m (Ilist.get j)) (a_fn (Ilist.get j))) =
          Ilist.map (fun i => blkGain (m i) (a_fn i)) := by
        conv_rhs => rw [← List.ofFn_get Ilist, List.map_ofFn]
        rfl
      rw [h2]; dsimp only [Ilist]; rw [hsum_toList I (fun i => blkGain (m i) (a_fn i))]
    rw [hsum_blk] at hent₀
    -- Key inequality for every `i ∈ I`: `η * √(q i / 2) ≤ a_fn i * √(m i)`:
    have ha_sqrtm : ∀ i ∈ I, η * Real.sqrt (q i / 2) ≤ a_fn i * Real.sqrt (m i : ℝ) := fun i hi => by
      obtain ⟨hμp, hm1, hbm⟩ := hI_prop i hi
      have hm_pos : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast hm1
      have hqp : 0 < q i := div_pos (mul_pos hn_pos hμp) hs_pos
      dsimp only [a_fn]
      split_ifs with hq1
      · conv_rhs => rw [mul_assoc, Real.sqrt_div hqp.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm_pos).ne']
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      · push Not at hq1
        have hbi : b i = (n : ℝ) / s := by
          dsimp only [b]; rw [min_eq_left (Real.one_le_sqrt.mpr hq1), mul_one]
        have hm_ge : (n : ℝ) / (2 * s) ≤ (m i : ℝ) := by
          have hbi2 : b i / 2 = (n : ℝ) / (2 * s) := by rw [hbi]; ring
          linarith
        rw [mul_assoc, ← Real.sqrt_mul hμp.le]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
        have h1 : q i / 2 = μ i * ((n : ℝ) / (2 * s)) := by dsimp only [q]; ring
        rw [h1]; exact mul_le_mul_of_nonneg_left hm_ge hμp.le
    refine (max_le ?_ ?_).trans hent₀
    · -- First lower bound `c_low * (s + L) ≤ ∑ i ∈ I, blkGain (m i) (a_fn i)`:
      have heach : ∀ i ∈ I,
          (1 / (64 * Real.sqrt 3)) * (η / Real.sqrt 2) * Real.log (1 + Real.sqrt (q i)) ≤
          blkGain (m i) (a_fn i) := fun i hi => by
        refine le_trans ?_ (le_max_left _ _)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hconc : (η / Real.sqrt 2) * Real.log (1 + Real.sqrt (q i)) ≤
            Real.log (1 + (η / Real.sqrt 2) * Real.sqrt (q i)) := by
          set β := η / Real.sqrt 2
          have hβ1 : β ≤ 1 := by
            dsimp only [β, η]; rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
            linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
          have hcomb : 1 + β * Real.sqrt (q i) = (1 - β) * 1 + β * (1 + Real.sqrt (q i)) := by ring
          rw [hcomb]
          have h1 := Blk.log_concave_two (x := 1) (y := 1 + Real.sqrt (q i)) (α := 1 - β) (β := β)
            zero_lt_one (by linarith [Real.sqrt_nonneg (q i)]) (sub_nonneg.mpr hβ1) (by positivity) (by ring)
          simp only [Real.log_one, mul_zero, zero_add] at h1
          exact h1
        have hmono : Real.log (1 + (η / Real.sqrt 2) * Real.sqrt (q i)) ≤
            Real.log (1 + a_fn i * Real.sqrt (m i : ℝ)) := by
          refine Real.log_le_log (by positivity) ?_
          have h1 := ha_sqrtm i hi
          rw [Real.sqrt_div (hq_nn i)] at h1
          have h2 : (η / Real.sqrt 2) * Real.sqrt (q i) = η * (Real.sqrt (q i) / Real.sqrt 2) := by ring
          linarith
        exact hconc.trans hmono
      have hsum_ge : (1 / (64 * Real.sqrt 3)) * (η / Real.sqrt 2) *
          (∑ i ∈ I, Real.log (1 + Real.sqrt (q i))) ≤ ∑ i ∈ I, blkGain (m i) (a_fn i) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum heach
      -- Compare `s + L ≤ 3 * ∑ i, log(1 + √q_i)`:
      have hsL_le : s + L ≤ 3 * ∑ i : Fin n, Real.log (1 + Real.sqrt (q i)) := by
        rw [hs_eq, hL_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h1 : min 1 (Real.sqrt (q i)) ≤ 2 * Real.log (1 + Real.sqrt (q i)) := by
          by_cases hsq1 : Real.sqrt (q i) ≤ 1
          · rw [min_eq_right hsq1]
            have hconc := Blk.log_concave_two (x := 1) (y := 2) (α := 1 - Real.sqrt (q i)) (β := Real.sqrt (q i))
              zero_lt_one (by norm_num) (sub_nonneg.mpr hsq1) (Real.sqrt_nonneg _) (by ring)
            have harg : (1 - Real.sqrt (q i)) * 1 + Real.sqrt (q i) * 2 = 1 + Real.sqrt (q i) := by ring
            rw [harg, Real.log_one, mul_zero, zero_add] at hconc
            nlinarith [Real.sqrt_nonneg (q i)]
          · push Not at hsq1
            rw [min_eq_left hsq1.le]
            have hge2 : Real.log 2 ≤ Real.log (1 + Real.sqrt (q i)) :=
              Real.log_le_log (by norm_num) (by linarith)
            linarith
        have h2 : (1 / 2 : ℝ) * Real.log (1 + q i) ≤ Real.log (1 + Real.sqrt (q i)) := by
          have hsq : 1 + q i ≤ (1 + Real.sqrt (q i)) ^ 2 := by
            rw [add_sq, one_pow, Real.sq_sqrt (hq_nn i)]; linarith [Real.sqrt_nonneg (q i)]
          have hlog := Real.log_le_log (by linarith [hq_nn i]) hsq
          rw [Real.log_pow] at hlog; norm_num at hlog; linarith
        linarith
      have hcoef_eq : c_low * (s + L) =
          (1 / (64 * Real.sqrt 3)) * (η / Real.sqrt 2) * ((1 / 2 : ℝ) * ((s + L) / 3)) := by
        dsimp only [c_low, η]; ring
      rw [hcoef_eq]
      have hstep1 : (s + L) / 3 ≤ ∑ i : Fin n, Real.log (1 + Real.sqrt (q i)) := by linarith
      have hstep2 : (1 / 2 : ℝ) * ((s + L) / 3) ≤ ∑ i ∈ I, Real.log (1 + Real.sqrt (q i)) :=
        (mul_le_mul_of_nonneg_left hstep1 (by norm_num)).trans hI_half
      exact (mul_le_mul_of_nonneg_left hstep2 (by positivity)).trans hsum_ge
    · -- Second lower bound `L - C_low * s ≤ ∑ i ∈ I, blkGain (m i) (a_fn i)`:
      let I₁ : Finset (Fin n) := Finset.univ.filter (fun i => 1 ≤ q i)
      have hI₁_sub : I₁ ⊆ I := fun i hi => hI_ge1 i (Finset.mem_filter.mp hi).2
      have hgain_nn : ∀ i ∈ I, 0 ≤ blkGain (m i) (a_fn i) := fun i hi => by
        obtain ⟨hμp, hm1, _⟩ := hI_prop i hi
        have hm_pos : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast hm1
        have ha_pos : 0 < a_fn i := by
          dsimp only [a_fn]; split_ifs <;> positivity
        refine le_trans ?_ (le_max_left _ _)
        exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [mul_pos ha_pos (Real.sqrt_pos.mpr hm_pos)]))
      have hsum_sub : (∑ i ∈ I₁, blkGain (m i) (a_fn i)) ≤ ∑ i ∈ I, blkGain (m i) (a_fn i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hI₁_sub fun i hi _ => hgain_nn i hi
      -- For `i ∈ I₁`: `blkGain (m i) (a_fn i) ≥ (1/2) log(1 + q i) - (C_low - 1/2)`:
      have hI₁_each : ∀ i ∈ I₁,
          (1 / 2 : ℝ) * Real.log (1 + q i) - (C_low - 1 / 2) ≤ blkGain (m i) (a_fn i) := fun i hi => by
        have hq1 : 1 ≤ q i := (Finset.mem_filter.mp hi).2
        have hqp : 0 < q i := lt_of_lt_of_le zero_lt_one hq1
        refine le_trans ?_ (le_max_right _ _)
        have hlog_ge : Real.log (η * Real.sqrt (q i / 2)) ≤ Real.log (a_fn i * Real.sqrt (m i : ℝ)) :=
          Real.log_le_log (by positivity) (ha_sqrtm i (hI₁_sub hi))
        have hlog_split : Real.log (η * Real.sqrt (q i / 2)) =
            (1 / 2 : ℝ) * Real.log (q i) - Real.log (64 * Real.sqrt 2) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
            Real.log_div hqp.ne' (by norm_num),
            Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
            Real.log_sqrt (by norm_num)]
          dsimp only [η]; rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring
        have hlog1q : (1 / 2 : ℝ) * Real.log (1 + q i) ≤ (1 / 2 : ℝ) * Real.log (q i) + (1 / 2 : ℝ) * Real.log 2 := by
          have h1 : 1 + q i ≤ 2 * q i := by linarith
          have h2 := Real.log_le_log (by linarith) h1
          rw [Real.log_mul (by norm_num) hqp.ne'] at h2; linarith
        dsimp only [C_low]; linarith
      have hcard_le_s : (I₁.card : ℝ) ≤ s := by
        rw [hs_eq]
        have h1 : (I₁.card : ℝ) = ∑ i ∈ I₁, min 1 (Real.sqrt (q i)) := by
          have hcongr : (∑ i ∈ I₁, (1 : ℝ)) = ∑ i ∈ I₁, min 1 (Real.sqrt (q i)) :=
            Finset.sum_congr rfl fun i hi =>
              (min_eq_left (Real.one_le_sqrt.mpr (Finset.mem_filter.mp hi).2)).symm
          rw [← hcongr]; simp
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg fun i => le_min zero_le_one (Real.sqrt_nonneg _)
      have homit_le : (1 / 2 : ℝ) * ∑ i ∈ Finset.univ \ I₁, Real.log (1 + q i) ≤ (1 / 2 : ℝ) * s := by
        rw [hs_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (Finset.sum_le_sum fun i hi => ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun i => le_min zero_le_one (Real.sqrt_nonneg _))
        have hq_lt : q i < 1 := not_le.mp fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hsq1 : Real.sqrt (q i) ≤ 1 := Real.sqrt_le_one.mpr hq_lt.le
        have hq_le_sq : q i ≤ Real.sqrt (q i) := by
          have := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg (q i))
          rwa [Real.mul_self_sqrt (hq_nn i), mul_one] at this
        rw [min_eq_right hsq1]
        exact (show Real.log (1 + q i) ≤ q i by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + q i by linarith [hq_nn i])]).trans hq_le_sq
      have hL_split : L = (1 / 2 : ℝ) * (∑ i ∈ I₁, Real.log (1 + q i)) +
          (1 / 2 : ℝ) * (∑ i ∈ Finset.univ \ I₁, Real.log (1 + q i)) := by
        rw [hL_eq, ← mul_add, add_comm (∑ i ∈ I₁, _), Finset.sum_sdiff (Finset.subset_univ I₁)]
      have hI₁_sum := Finset.sum_le_sum hI₁_each
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hI₁_sum
      have hC_pos : 0 ≤ C_low - 1 / 2 := by
        dsimp only [C_low]
        have h1 : 0 ≤ Real.log (2 * Real.sqrt 3) := Real.log_nonneg (by linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3)])
        have h2 : 0 ≤ Real.log (64 * Real.sqrt 2) := Real.log_nonneg (by linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)])
        have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith
      have hcard_mul := mul_le_mul_of_nonneg_right hcard_le_s hC_pos
      linarith

end ProductAndAssembly

/-! ## Main Theorem: Theorem 9.1 (`thm_9_1_of_det`) -/

/-- **Theorem 9.1 (`th:disp`)** proved from the Gaussian supremum-convolution determinant bound
Eq. `(6.4)`. -/
theorem thm_9_1_of_det
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hdet : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef → ∀ (s : ℝ), 0 < s →
        (∫ y : Vec n, envelopeQ f Γ y) ≤
          Real.sqrt (Real.exp s * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det)) :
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
            LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig ∧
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
            LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig ∧
            max (c * (s + L)) (L - C * s) ≤ diffEntropy g - diffEntropy f)) := by
  let c_low : ℝ := 1 / (64 * Real.sqrt 3) * (1 / 64) / (6 * Real.sqrt 2)
  let C_up : ℝ := (5 / 2 : ℝ) + (1 / 2) * max (C₂ ^ 2) (Real.log (max 1 (C₂ ^ 2)))
  let C_low : ℝ := (Real.log (2 * Real.sqrt 3) + 1) + Real.log (64 * Real.sqrt 2) + (1 / 2) * Real.log 2 + 1 / 2
  let C : ℝ := max C_up C_low
  have hc_pos : 0 < c_low := by dsimp only [c_low]; positivity
  have hCup_pos : 0 < C_up := by
    dsimp only [C_up]
    have : 0 ≤ max (C₂ ^ 2) (Real.log (max 1 (C₂ ^ 2))) := le_trans (sq_nonneg C₂) (le_max_left _ _)
    linarith
  have hC_pos : 0 < C := lt_of_lt_of_le hCup_pos (le_max_left _ _)
  have hCup_le : C_up ≤ C := le_max_left _ _
  have hClow_le : C_low ≤ C := le_max_right _ _
  dsimp only [C_up] at hCup_le
  dsimp only [C_low] at hClow_le
  refine ⟨c_low, C, hc_pos, hC_pos, ?_, ?_⟩
  · intro n hn Sig hSig s L hspec
    have hs_nn : 0 ≤ s := by
      unfold IsDispSpecParam at hspec
      split_ifs at hspec with h0
      · linarith [hspec.1]
      · exact hspec.1.le
    refine ⟨fun f hf ν_Y hν hν2 π hπ => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := disp_upper_general_of_det hC₂ hdet hn Sig hSig s L hspec f hf ν_Y hν hν2 π hπ
      refine ⟨fun μ_X hμ hle => (h1 μ_X hμ hle).trans (EReal.coe_le_coe_iff.mpr (by nlinarith [hCup_le, hs_nn])),
              fun hle => (h2 hle).trans (EReal.coe_le_coe_iff.mpr (by nlinarith [hCup_le, hs_nn]))⟩
    · obtain ⟨f, g, π, hf, hg, _, hcoupl, hLoew, hgain⟩ :=
        disp_lower_unified false hn Sig hSig s L (by simpa using hspec)
      refine ⟨f, g, π, hf, hg, hcoupl, hLoew, le_trans ?_ hgain⟩
      exact max_le_max le_rfl (by nlinarith [hClow_le, hs_nn])
  · intro n hn Sig hSig s L hspec
    have hs_nn : 0 ≤ s := by
      unfold IsDispSpecParamTrunc at hspec
      split_ifs at hspec with h0
      · linarith [hspec.1]
      · exact hspec.1.le
    refine ⟨fun f g hf hg π hπ => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := disp_upper_trunc_of_det hC₂ hdet hn Sig hSig s L hspec f g hf hg π hπ
      exact ⟨fun μ_X hμ hle => (h1 μ_X hμ hle).trans (by nlinarith [hCup_le, hs_nn]),
             fun hle => (h2 hle).trans (by nlinarith [hCup_le, hs_nn])⟩
    · obtain ⟨f, g, π, hf, hg, hg_iso, hcoupl, hLoew, hgain⟩ :=
        disp_lower_unified true hn Sig hSig s L (by simpa using hspec)
      refine ⟨f, g, π, hf, hg_iso rfl, hcoupl, hLoew, le_trans ?_ hgain⟩
      exact max_le_max le_rfl (by nlinarith [hClow_le, hs_nn])

end ProjectionLoss

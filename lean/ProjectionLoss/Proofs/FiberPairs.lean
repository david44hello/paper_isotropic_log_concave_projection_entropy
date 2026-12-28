-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers
public import ProjectionLoss.Proofs.PeakAndThird
public import ProjectionLoss.Inputs.Published

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Pointwise InnerProductSpace Matrix

namespace ProjectionLoss

/-!
# Theorem 4.1 (`th:pairs`): Two Points in the Same Fiber

Section 1: Matrix algebra helpers (Schur complement, Loewner determinant monotonicity,
AM-GM determinant-trace bound, Frobenius norm conjugation).
Section 2: Convex body fiber geometry, Brunn–Minkowski concavity of `w(y)^{1/k}`,
and fiber volume moment bounds `(4.2)`.
-/

/-! ## Section 1: Matrix algebra helpers -/

section MatrixHelpers

/-- For a real symmetric (`IsHermitian`) matrix, conjugate transpose equals transpose. -/
private theorem isHermitian_transpose_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : A.transpose = A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq

/-- Conjugation by `CFC.sqrt C` expresses `‖C^{-1/2} M C^{1/2}‖_F^2 = tr(C^{-1} M C Mᵀ)`. -/
theorem frobNormSq_conj_sqrt {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq ((CFC.sqrt C)⁻¹ * M * CFC.sqrt C) = (C⁻¹ * M * C * M.transpose).trace := by
  have hS_psd : (CFC.sqrt C).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)
  have hS_symm : (CFC.sqrt C).transpose = CFC.sqrt C := isHermitian_transpose_eq hS_psd.isHermitian
  have hSinv_symm : ((CFC.sqrt C)⁻¹).transpose = (CFC.sqrt C)⁻¹ :=
    isHermitian_transpose_eq hS_psd.isHermitian.inv
  have hSS : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hSinvSinv : (CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹ = C⁻¹ := by
    rw [← Matrix.mul_inv_rev, hSS]
  rw [frobNormSq_eq_trace_mul_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_symm, hSinv_symm]
  have h1 :
      (CFC.sqrt C)⁻¹ * M * CFC.sqrt C * (CFC.sqrt C * (M.transpose * (CFC.sqrt C)⁻¹)) =
      (CFC.sqrt C)⁻¹ * (M * C * M.transpose) * (CFC.sqrt C)⁻¹ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt C) (CFC.sqrt C), hSS]
  rw [h1, Matrix.trace_mul_cycle, hSinvSinv]
  simp only [Matrix.mul_assoc]

/-- Positive definite matrices are invertible: `A * A⁻¹ = 1` and `A⁻¹ * A = 1`. -/
theorem posDef_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

theorem posDef_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

/-- Congruence by an invertible matrix preserves `PosDef`. -/
theorem posDef_conj_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℝ} (hA : A.PosDef) (hU : U.det ≠ 0) :
    (U.transpose * A * U).PosDef := by
  have hsymm : (U.transpose * A * U).IsHermitian := by
    change (U.transpose * A * U)ᴴ = U.transpose * A * U
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, isHermitian_transpose_eq hA.isHermitian, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hUx : U.mulVec x ≠ 0 := by
    intro h0
    have hmul := congrArg U⁻¹.mulVec h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hx hmul
  have heq : star x ⬝ᵥ (U.transpose * A * U).mulVec x =
      star (U.mulVec x) ⬝ᵥ A.mulVec (U.mulVec x) := by
    simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [heq]
  exact hA.dotProduct_mulVec_pos hUx

/-- Congruence by any matrix preserves `PosSemidef`. -/
theorem posSemidef_conj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (B : Matrix κ ι ℝ) :
    (B * A * B.transpose).PosSemidef := by
  have hsymm : (B * A * B.transpose).IsHermitian := by
    change (B * A * B.transpose)ᴴ = B * A * B.transpose
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, isHermitian_transpose_eq hA.isHermitian, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x => ?_
  have heq : star x ⬝ᵥ (B * A * B.transpose).mulVec x =
      star (B.transpose.mulVec x) ⬝ᵥ A.mulVec (B.transpose.mulVec x) := by
    simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec]
    have hv : x ᵥ* B = B.transpose.mulVec x := by
      ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hv]
  rw [heq]
  exact hA.dotProduct_mulVec_nonneg (B.transpose.mulVec x)

/-- Spectral determinant-trace AM-GM inequality: for `H.PosDef` of size `k ≥ 1`,
`H.det ≤ (H.trace / k) ^ k`. -/
theorem posDef_det_le_trace_div_pow {k : ℕ} (hk : 1 ≤ k)
    {H : Matrix (Fin k) (Fin k) ℝ} (hH : H.PosDef) :
    H.det ≤ (H.trace / (k : ℝ)) ^ k := by
  have hHerm := hH.isHermitian
  have heig_pos : ∀ i : Fin k, 0 < hHerm.eigenvalues i := hH.eigenvalues_pos
  have hdet : H.det = ∏ i : Fin k, hHerm.eigenvalues i := hHerm.det_eq_prod_eigenvalues
  have htr : H.trace = ∑ i : Fin k, hHerm.eigenvalues i := hHerm.trace_eq_sum_eigenvalues
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have htr_pos : 0 < H.trace := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    rw [htr]
    exact Finset.sum_pos (fun i _ => heig_pos i) Finset.univ_nonempty
  set m : ℝ := H.trace / (k : ℝ)
  have hm : 0 < m := div_pos htr_pos hkpos
  have hlog : Real.log H.det ≤ (k : ℝ) * Real.log m := by
    have hsum_le : (∑ i : Fin k, Real.log (hHerm.eigenvalues i / m)) ≤ 0 := by
      calc (∑ i : Fin k, Real.log (hHerm.eigenvalues i / m))
          ≤ ∑ i : Fin k, (hHerm.eigenvalues i / m - 1) :=
            Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (div_pos (heig_pos i) hm)
        _ = (∑ i : Fin k, hHerm.eigenvalues i) / m - (k : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ = H.trace / m - (k : ℝ) := by rw [htr]
        _ = 0 := by dsimp [m]; field_simp [hkpos.ne', htr_pos.ne']; ring
    have hlog_det : Real.log H.det = ∑ i : Fin k, Real.log (hHerm.eigenvalues i) := by
      rw [hdet, Real.log_prod fun i _ => (heig_pos i).ne']
    have hsplit : (∑ i : Fin k, Real.log (hHerm.eigenvalues i / m)) =
        Real.log H.det - (k : ℝ) * Real.log m := by
      rw [hlog_det]
      have h1 : ∀ i : Fin k, Real.log (hHerm.eigenvalues i / m) =
          Real.log (hHerm.eigenvalues i) - Real.log m :=
        fun i => Real.log_div (heig_pos i).ne' hm.ne'
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log hH.det_pos, ← Real.log_pow, Real.exp_log (pow_pos hm k)] at hexp

/-- If `A.PosDef` and `(B - A).PosSemidef`, then `A.det ≤ B.det`. -/
theorem posDef_det_le_of_loewner {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    A.det ≤ B.det := by
  have hS_psd : (CFC.sqrt A).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
  have hS_det : (CFC.sqrt A).det = Real.sqrt A.det := by simpa using hA.posSemidef.det_sqrt
  have hS_ne : (CFC.sqrt A).det ≠ 0 := by rw [hS_det]; exact (Real.sqrt_pos.mpr hA.det_pos).ne'
  have hSinv_symm : ((CFC.sqrt A)⁻¹).transpose = (CFC.sqrt A)⁻¹ :=
    isHermitian_transpose_eq hS_psd.isHermitian.inv
  have hSS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSinv_mul : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS_ne)
  have hmul_Sinv : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS_ne)
  set D : Matrix (Fin k) (Fin k) ℝ := (CFC.sqrt A)⁻¹ * (B - A) * (CFC.sqrt A)⁻¹
  have hD_psd : D.PosSemidef := by
    have h1 := posSemidef_conj hBA (CFC.sqrt A)⁻¹
    rwa [hSinv_symm] at h1
  set H : Matrix (Fin k) (Fin k) ℝ := 1 + D
  have hH_eq : H = (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
    have h1 : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
      calc (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
          = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by rw [hSS]
        _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSinv_mul, hmul_Sinv, Matrix.one_mul]
    dsimp [H, D]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, add_sub_cancel]
  have hH_det : H.det = B.det / A.det := by
    rw [hH_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      hS_det]
    have hsq : Real.sqrt A.det ^ 2 = A.det := Real.sq_sqrt hA.det_pos.le
    field_simp [(Real.sqrt_pos.mpr hA.det_pos).ne', hA.det_pos.ne']
    rw [hsq, mul_comm]
  have hH_herm : H.IsHermitian := (Matrix.PosDef.one.posSemidef.add hD_psd).isHermitian
  have hH_ge1 : ∀ i : Fin k, 1 ≤ hH_herm.eigenvalues i := by
    intro i
    set v := hH_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hH_herm.eigenvectorBasis.orthonormal.1 i
    have hmul_v : H.mulVec v.ofLp = hH_herm.eigenvalues i • v.ofLp :=
      hH_herm.mulVec_eigenvectorBasis i
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa only [star_trivial] using h1
    have hD_nn : 0 ≤ v.ofLp ⬝ᵥ D.mulVec v.ofLp := by
      simpa [star_trivial] using hD_psd.dotProduct_mulVec_nonneg v.ofLp
    have hH_dot : v.ofLp ⬝ᵥ H.mulVec v.ofLp = hH_herm.eigenvalues i := by
      rw [hmul_v, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    have hH_split : v.ofLp ⬝ᵥ H.mulVec v.ofLp = 1 + v.ofLp ⬝ᵥ D.mulVec v.ofLp := by
      dsimp [H]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hv_dot]
    linarith
  have hH_det_ge1 : 1 ≤ H.det := by
    rw [hH_herm.det_eq_prod_eigenvalues]
    have : ∀ s : Finset (Fin k), 1 ≤ ∏ i ∈ s, hH_herm.eigenvalues i := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        exact one_le_mul_of_one_le_of_one_le (hH_ge1 a) ih
    exact this Finset.univ
  rw [hH_det, one_le_div hA.det_pos] at hH_det_ge1
  exact hH_det_ge1

/-- Positive trace of `A * B⁻¹` for `A.PosDef`, `B.PosDef` in dimension `k ≥ 1`. -/
theorem trace_mul_inv_pos {k : ℕ} (hk : 1 ≤ k) {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    0 < (A * B⁻¹).trace := by
  have hS_psd : (CFC.sqrt B).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)
  have hS_det : (CFC.sqrt B).det = Real.sqrt B.det := by simpa using hB.posSemidef.det_sqrt
  have hS_ne : (CFC.sqrt B).det ≠ 0 := by rw [hS_det]; exact (Real.sqrt_pos.mpr hB.det_pos).ne'
  have hSinv_ne : ((CFC.sqrt B)⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hS_ne
  have hSinv_symm : ((CFC.sqrt B)⁻¹).transpose = (CFC.sqrt B)⁻¹ :=
    isHermitian_transpose_eq hS_psd.isHermitian.inv
  have hM_pd : ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹).PosDef := by
    have := posDef_conj_of_det_ne_zero hA hSinv_ne
    rwa [hSinv_symm] at this
  have htr : (A * B⁻¹).trace = ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹).trace := by
    have hSinvSinv : (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
      rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    rw [Matrix.trace_mul_cycle, hSinvSinv, Matrix.trace_mul_comm]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [htr, hM_pd.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_pos (fun i _ => hM_pd.eigenvalues_pos i) Finset.univ_nonempty

/-- AM-GM determinant bound for `A + B`:
`√(det (A + B)) ≤ √(det B) * (1 + tr(A B⁻¹) / k)^(k / 2)`. -/
theorem sqrt_det_add_posDef_le {k : ℕ} (hk : 1 ≤ k) {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Real.sqrt (A + B).det ≤
      Real.sqrt B.det * (1 + (A * B⁻¹).trace / (k : ℝ)) ^ ((k : ℝ) / 2) := by
  have hS_psd : (CFC.sqrt B).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)
  have hS_det : (CFC.sqrt B).det = Real.sqrt B.det := by simpa using hB.posSemidef.det_sqrt
  have hS_ne : (CFC.sqrt B).det ≠ 0 := by rw [hS_det]; exact (Real.sqrt_pos.mpr hB.det_pos).ne'
  have hSinv_ne : ((CFC.sqrt B)⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hS_ne
  have hSinv_symm : ((CFC.sqrt B)⁻¹).transpose = (CFC.sqrt B)⁻¹ :=
    isHermitian_transpose_eq hS_psd.isHermitian.inv
  have hSS : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hSinv_mul : (CFC.sqrt B)⁻¹ * CFC.sqrt B = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS_ne)
  have hmul_Sinv : CFC.sqrt B * (CFC.sqrt B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS_ne)
  set M : Matrix (Fin k) (Fin k) ℝ := (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹
  have hM_pd : M.PosDef := by
    have := posDef_conj_of_det_ne_zero hA hSinv_ne
    rwa [hSinv_symm] at this
  set H : Matrix (Fin k) (Fin k) ℝ := 1 + M
  have hH_pd : H.PosDef := Matrix.PosDef.one.add hM_pd
  have hH_eq : H = (CFC.sqrt B)⁻¹ * (A + B) * (CFC.sqrt B)⁻¹ := by
    have h1 : (CFC.sqrt B)⁻¹ * B * (CFC.sqrt B)⁻¹ = 1 := by
      calc (CFC.sqrt B)⁻¹ * B * (CFC.sqrt B)⁻¹
          = (CFC.sqrt B)⁻¹ * (CFC.sqrt B * CFC.sqrt B) * (CFC.sqrt B)⁻¹ := by rw [hSS]
        _ = ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * (CFC.sqrt B * (CFC.sqrt B)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSinv_mul, hmul_Sinv, Matrix.one_mul]
    dsimp [H, M]
    rw [Matrix.mul_add, Matrix.add_mul, h1, add_comm]
  have hdet_eq : (A + B).det = B.det * H.det := by
    rw [hH_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      hS_det]
    have hsq : Real.sqrt B.det ^ 2 = B.det := Real.sq_sqrt hB.det_pos.le
    field_simp [(Real.sqrt_pos.mpr hB.det_pos).ne']
    rw [hsq]
  have hM_tr : M.trace = (A * B⁻¹).trace := by
    dsimp [M]
    have hSinvSinv : (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
      rw [← Matrix.mul_inv_rev, hSS]
    rw [Matrix.trace_mul_cycle, hSinvSinv, Matrix.trace_mul_comm]
  have hH_tr : H.trace / (k : ℝ) = 1 + (A * B⁻¹).trace / (k : ℝ) := by
    dsimp [H]
    rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, hM_tr, add_div,
      div_self (by positivity : (k : ℝ) ≠ 0)]
  have hH_le : H.det ≤ (1 + (A * B⁻¹).trace / (k : ℝ)) ^ k := by
    rw [← hH_tr]
    exact posDef_det_le_trace_div_pow hk hH_pd
  have hbase_nn : 0 ≤ 1 + (A * B⁻¹).trace / (k : ℝ) := by
    have := trace_mul_inv_pos hk hA hB
    positivity
  rw [hdet_eq, Real.sqrt_mul hB.det_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc Real.sqrt H.det
      ≤ Real.sqrt ((1 + (A * B⁻¹).trace / (k : ℝ)) ^ k) := Real.sqrt_le_sqrt hH_le
    _ = ((1 + (A * B⁻¹).trace / (k : ℝ)) ^ k) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    _ = (1 + (A * B⁻¹).trace / (k : ℝ)) ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
        ring_nf

/-- Block Schur complement properties for a positive definite block matrix
`C : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℝ`. -/
theorem posDef_schur_properties {d k : ℕ}
    {C : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℝ} (hC : C.PosDef) :
    let C₁₁ := C.toBlocks₁₁
    let C₁₂ := C.toBlocks₁₂
    let C₂₁ := C.toBlocks₂₁
    let C₂₂ := C.toBlocks₂₂
    let S := C₂₂ - C₂₁ * C₁₁⁻¹ * C₁₂
    C₁₁.PosDef ∧ C₂₂.PosDef ∧ S.PosDef ∧
      (C⁻¹).toBlocks₂₂ = S⁻¹ ∧
      ∀ (L : Matrix (Fin k) (Fin d) ℝ),
        ((C₂₂ - C₂₁ * L.transpose - L * C₁₂ + L * C₁₁ * L.transpose) - S).PosSemidef := by
  intro C₁₁ C₁₂ C₂₁ C₂₂ S
  have hC_symm : C.transpose = C := isHermitian_transpose_eq hC.isHermitian
  have hC₁₁ : C₁₁.PosDef := hC.submatrix Sum.inl_injective
  have hC₂₂ : C₂₂.PosDef := hC.submatrix Sum.inr_injective
  have hC₁₁_symm : C₁₁.transpose = C₁₁ := isHermitian_transpose_eq hC₁₁.isHermitian
  have hC₁₁inv_symm : (C₁₁⁻¹).transpose = C₁₁⁻¹ := isHermitian_transpose_eq hC₁₁.isHermitian.inv
  have hC₁₂_tr : C₁₂.transpose = C₂₁ := by
    ext i j
    have := congrFun (congrFun hC_symm (.inr i)) (.inl j)
    simpa [C₁₂, C₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using this
  have hC₂₁_tr : C₂₁.transpose = C₁₂ := by rw [← hC₁₂_tr, Matrix.transpose_transpose]
  have hC₁₁_mul_inv : C₁₁ * C₁₁⁻¹ = 1 := posDef_mul_inv hC₁₁
  have hC₁₁_inv_mul : C₁₁⁻¹ * C₁₁ = 1 := posDef_inv_mul hC₁₁
  have hC_blocks : C = Matrix.fromBlocks C₁₁ C₁₂ C₂₁ C₂₂ := (Matrix.fromBlocks_toBlocks C).symm
  let U : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℝ :=
    Matrix.fromBlocks 1 (-(C₁₁⁻¹ * C₁₂)) 0 1
  have hU_det : U.det = 1 := by
    dsimp [U]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hU_tr : U.transpose = Matrix.fromBlocks 1 0 (-(C₂₁ * C₁₁⁻¹)) 1 := by
    dsimp [U]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.transpose_mul, hC₁₂_tr, hC₁₁inv_symm]
  have hCU : C * U = Matrix.fromBlocks C₁₁ 0 C₂₁ S := by
    rw [hC_blocks]
    dsimp [U]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, ← Matrix.mul_assoc,
      hC₁₁_mul_inv, Matrix.one_mul]
    congr 1
    · abel
    · change -(C₂₁ * C₁₁⁻¹ * C₁₂) + C₂₂ = C₂₂ - C₂₁ * C₁₁⁻¹ * C₁₂; abel
  have hUtCU : U.transpose * C * U = Matrix.fromBlocks C₁₁ 0 0 S := by
    rw [Matrix.mul_assoc, hCU, hU_tr, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_zero,
      Matrix.neg_mul, Matrix.mul_assoc, hC₁₁_inv_mul, Matrix.mul_one, neg_add_cancel]
  have hBlock_pd : (Matrix.fromBlocks C₁₁ 0 0 S).PosDef := by
    rw [← hUtCU]
    exact posDef_conj_of_det_ne_zero hC (by rw [hU_det]; exact one_ne_zero)
  have hS_pd : S.PosDef := by
    have := hBlock_pd.submatrix Sum.inr_injective
    have heq : (Matrix.fromBlocks C₁₁ 0 0 S).submatrix Sum.inr Sum.inr = S := by
      ext i j; simp
    rwa [heq] at this
  have hS_mul_inv : S * S⁻¹ = 1 := posDef_mul_inv hS_pd
  let Dinv : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℝ := Matrix.fromBlocks C₁₁⁻¹ 0 0 S⁻¹
  let R : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℝ := U * Dinv * U.transpose
  have hUt_mul_CR : U.transpose * (C * R) = U.transpose := by
    have h1 : U.transpose * (C * R) = (U.transpose * C * U) * Dinv * U.transpose := by
      dsimp [R]; simp only [Matrix.mul_assoc]
    rw [h1, hUtCU]
    dsimp [Dinv]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hC₁₁_mul_inv, hS_mul_inv,
      Matrix.fromBlocks_one, Matrix.one_mul]
  have hUt_det : U.transpose.det ≠ 0 := by rw [Matrix.det_transpose, hU_det]; exact one_ne_zero
  have hCR : C * R = 1 := by
    have h := congrArg ((U.transpose)⁻¹ * ·) hUt_mul_CR
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hUt_det),
      Matrix.one_mul] at h
    exact h
  have hCinv : C⁻¹ = R := Matrix.inv_eq_right_inv hCR
  have hInv22 : (C⁻¹).toBlocks₂₂ = S⁻¹ := by
    rw [hCinv]
    dsimp [R, U, Dinv]
    rw [hU_tr, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext i j
    simp [Matrix.toBlocks₂₂]
  refine ⟨hC₁₁, hC₂₂, hS_pd, hInv22, fun L => ?_⟩
  have hdiff : (C₂₂ - C₂₁ * L.transpose - L * C₁₂ + L * C₁₁ * L.transpose) - S =
      (L - C₂₁ * C₁₁⁻¹) * C₁₁ * (L - C₂₁ * C₁₁⁻¹).transpose := by
    dsimp [S]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hC₁₁inv_symm, hC₂₁_tr,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc C₂₁ C₁₁⁻¹ C₁₁, hC₁₁_inv_mul, Matrix.mul_one,
      Matrix.mul_assoc L C₁₁ (C₁₁⁻¹ * C₁₂), ← Matrix.mul_assoc C₁₁ C₁₁⁻¹ C₁₂,
      hC₁₁_mul_inv, Matrix.one_mul, ← Matrix.mul_assoc C₂₁ C₁₁⁻¹ C₁₂]
    abel
  rw [hdiff]
  exact posSemidef_conj hC₁₁.posSemidef (L - C₂₁ * C₁₁⁻¹)

end MatrixHelpers

/-! ## Section 2: Convex body fiber geometry, Brunn–Minkowski, and moment bounds `(4.2)` -/

section FiberMoments

/-- `coordSplit d k` is a linear equivalence `Vec (d + k) ≃ₗ[ℝ] Vec d × Vec k`. -/
def coordSplitLinEquiv (d k : ℕ) : Vec (d + k) ≃ₗ[ℝ] Vec d × Vec k where
  toFun := coordSplit d k
  invFun p := coordJoin p.1 p.2
  map_add' x y := by ext i <;> rfl
  map_smul' c x := by ext i <;> rfl
  left_inv := coordJoin_coordSplit
  right_inv p := coordSplit_coordJoin p.1 p.2

theorem continuous_coordSplit (d k : ℕ) : Continuous (coordSplit d k) :=
  (coordSplitLinEquiv d k).toLinearMap.continuous_of_finiteDimensional

theorem continuous_coordJoin (d k : ℕ) :
    Continuous (fun p : Vec d × Vec k => coordJoin p.1 p.2) :=
  (coordSplitLinEquiv d k).symm.toLinearMap.continuous_of_finiteDimensional

theorem isHomeomorph_coordSplit (d k : ℕ) : IsHomeomorph (coordSplit d k) := by
  let e : Vec (d + k) ≃ₜ Vec d × Vec k :=
    (coordSplitLinEquiv d k).toContinuousLinearEquiv.toHomeomorph
  exact e.isHomeomorph

/-- If `coordSplit d k ⁻¹' K` is a convex body, then `K` is compact, convex, with nonempty
interior in `Vec d × Vec k`. -/
theorem prod_convexBody_of_preimage {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K)) :
    IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty := by
  let e : Vec (d + k) ≃ₜ Vec d × Vec k :=
    (coordSplitLinEquiv d k).toContinuousLinearEquiv.toHomeomorph
  have hEq : K = e '' (coordSplit d k ⁻¹' K) := by
    ext ⟨y, z⟩
    constructor
    · intro h
      refine ⟨coordJoin y z, ?_, coordSplit_coordJoin y z⟩
      simpa only [Set.mem_preimage, coordSplit_coordJoin] using h
    · rintro ⟨x, hx, hxy⟩
      rw [← hxy]; exact hx
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq]; exact hK.1.image e.continuous
  · rw [hEq]
    exact hK.2.1.linear_image (coordSplitLinEquiv d k).toLinearMap
  · obtain ⟨x₀, hx₀⟩ := hK.2.2
    refine ⟨e x₀, ?_⟩
    rw [hEq, ← e.image_interior]
    exact ⟨x₀, hx₀, rfl⟩

/-- The base projection `baseProj K` is a convex body in `Vec d`. -/
theorem isConvexBody_baseProj {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K)) :
    IsConvexBody (baseProj K) := by
  obtain ⟨hcomp, hconv, hint⟩ := prod_convexBody_of_preimage hK
  refine ⟨hcomp.image continuous_fst, hconv.linear_image (LinearMap.fst ℝ (Vec d) (Vec k)), ?_⟩
  obtain ⟨p, hp⟩ := hint
  refine ⟨p.1, mem_interior.mpr ⟨Prod.fst '' interior K,
    Set.image_mono interior_subset, isOpenMap_fst _ isOpen_interior, ⟨p, hp, rfl⟩⟩⟩

/-- For every `y`, the fiber slice `fiberSlice K y` is compact and convex. -/
theorem compact_convex_fiberSlice {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K)) (y : Vec d) :
    IsCompact (fiberSlice K y) ∧ Convex ℝ (fiberSlice K y) := by
  obtain ⟨hcomp, hconv, _⟩ := prod_convexBody_of_preimage hK
  refine ⟨?_, ?_⟩
  · have hclosed : IsClosed (fiberSlice K y) :=
      hcomp.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hsub : fiberSlice K y ⊆ Prod.snd '' K := fun z hz => ⟨(y, z), hz, rfl⟩
    exact (hcomp.image continuous_snd).of_isClosed_subset hclosed hsub
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have h := hconv hz₁ hz₂ ha hb hab
    have heq : a • (y, z₁) + b • (y, z₂) = (y, a • z₁ + b • z₂) := by
      ext <;> simp [← add_smul, hab]
    rwa [heq] at h

/-- `fiberVol K` is nonnegative and bounded by `volume.real (Prod.snd '' K)`. -/
theorem fiberVol_nonneg {d k : ℕ} (K : Set (Vec d × Vec k)) (y : Vec d) :
    0 ≤ fiberVol K y :=
  ENNReal.toReal_nonneg

theorem fiberVol_le_snd {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K)) (y : Vec d) :
    fiberVol K y ≤ volume.real (Prod.snd '' K) := by
  obtain ⟨hcomp, _, _⟩ := prod_convexBody_of_preimage hK
  have hfin : volume (Prod.snd '' K) ≠ ∞ := (hcomp.image continuous_snd).measure_lt_top.ne
  exact measureReal_mono (fun z hz => ⟨(y, z), hz, rfl⟩) hfin

/-- `fiberVol K y = ∫ z, K.indicator (1 : Vec d × Vec k → ℝ) (y, z)`. -/
theorem fiberVol_eq_integral {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K)) (y : Vec d) :
    fiberVol K y = ∫ z : Vec k, K.indicator (fun _ => (1 : ℝ)) (y, z) := by
  have hslice_m : MeasurableSet (fiberSlice K y) :=
    (compact_convex_fiberSlice hK y).1.isClosed.measurableSet
  have heq : (fun z : Vec k => K.indicator (fun _ => (1 : ℝ)) (y, z)) =
      (fiberSlice K y).indicator (fun _ => (1 : ℝ)) := by
    funext z; by_cases hz : (y, z) ∈ K <;> simp [fiberSlice, hz]
  rw [heq, integral_indicator_const _ hslice_m, smul_eq_mul, mul_one, fiberVol]

/-- `fiberVol K` is measurable. -/
theorem measurable_fiberVol {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K)) :
    Measurable (fiberVol K) := by
  obtain ⟨hcomp, _, _⟩ := prod_convexBody_of_preimage hK
  have hEq : fiberVol K = fun y => ∫ z : Vec k, K.indicator (fun _ => (1 : ℝ)) (y, z) :=
    funext (fiberVol_eq_integral hK)
  rw [hEq]
  exact ((measurable_const.indicator hcomp.isClosed.measurableSet).stronglyMeasurable.integral_prod_right').measurable

/-- Basic integrability and positivity of a base tilt density `pB`. -/
theorem isBaseTilt_props {d : ℕ} {B : Set (Vec d)} {b : Vec d} {Z_B : ℝ} {pB : Vec d → ℝ}
    (hB : IsConvexBody B) (hpB : IsBaseTilt B b Z_B pB) :
    (∀ y, 0 ≤ pB y) ∧ Measurable pB ∧ Integrable pB volume ∧
      ∃ M_pB : ℝ, ∀ y, pB y ≤ M_pB := by
  have hnn : ∀ y, 0 ≤ pB y := fun y => by
    by_cases hy : y ∈ B
    · rw [hpB.onBase y hy]; have := hpB.posZ; positivity
    · rw [hpB.offBase y hy]
  have hind : pB = B.indicator (fun y => Z_B⁻¹ * Real.exp (-dot b y)) := by
    funext y
    by_cases hy : y ∈ B
    · simp [Set.indicator_of_mem hy, hpB.onBase y hy]
    · simp [Set.indicator_of_notMem hy, hpB.offBase y hy]
  have hcont : Continuous (fun y : Vec d => Z_B⁻¹ * Real.exp (-dot b y)) := by
    unfold dot; fun_prop
  have hmeas : Measurable pB := by
    rw [hind]; exact hcont.measurable.indicator hB.1.isClosed.measurableSet
  have hint : Integrable pB volume := by
    rw [hind]
    exact (hcont.continuousOn.integrableOn_compact hB.1).integrable_indicator
      hB.1.isClosed.measurableSet
  obtain ⟨M, hM⟩ := hB.1.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨hnn, hmeas, hint, max M 0, fun y => ?_⟩
  by_cases hy : y ∈ B
  · rw [hpB.onBase y hy]
    have := hM y hy
    rw [Real.norm_of_nonneg (by have := hpB.posZ; positivity)] at this
    exact this.trans (le_max_left M 0)
  · rw [hpB.offBase y hy]; exact le_max_right M 0

/-- Every fiber moment integrand `w(y)^j * pB(y)` is integrable and every `fiberMoment K pB j`
is strictly positive. -/
theorem integrable_fiberMoment {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K))
    {b : Vec d} {Z_B : ℝ} {pB : Vec d → ℝ} (hpB : IsBaseTilt (baseProj K) b Z_B pB) (j : ℕ) :
    Integrable (fun y => (fiberVol K y) ^ j * pB y) volume := by
  obtain ⟨hnn, hmeas_p, hint_p, _⟩ := isBaseTilt_props (isConvexBody_baseProj hK) hpB
  refine (hint_p.const_mul ((volume.real (Prod.snd '' K)) ^ j)).mono'
    (((measurable_fiberVol hK).pow_const j).mul hmeas_p).aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (fiberVol_nonneg K y) j) (hnn y))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (fiberVol_nonneg K y) (fiberVol_le_snd hK y) j) (hnn y)

theorem fiberMoment_pos {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K))
    {b : Vec d} {Z_B : ℝ} {pB : Vec d → ℝ} (hpB : IsBaseTilt (baseProj K) b Z_B pB) (j : ℕ) :
    0 < fiberMoment K pB j := by
  obtain ⟨hcomp, _, ⟨⟨y₀, z₀⟩, hp₀⟩⟩ := prod_convexBody_of_preimage hK
  obtain ⟨hnn, _, _, _⟩ := isBaseTilt_props (isConvexBody_baseProj hK) hpB
  rw [mem_interior_iff_mem_nhds, nhds_prod_eq] at hp₀
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hp₀
  obtain ⟨U₀, hU₀_sub, hU₀_open, hy₀⟩ := mem_nhds_iff.mp hU
  obtain ⟨V₀, hV₀_sub, hV₀_open, hz₀⟩ := mem_nhds_iff.mp hV
  have hU_sub_B : U₀ ⊆ baseProj K := fun y hy =>
    ⟨(y, z₀), hUV (Set.mk_mem_prod (hU₀_sub hy) (hV₀_sub hz₀)), rfl⟩
  have hV_sub_slice : ∀ y ∈ U₀, V₀ ⊆ fiberSlice K y := fun y hy z hz =>
    hUV (Set.mk_mem_prod (hU₀_sub hy) (hV₀_sub hz))
  have hV_pos : 0 < volume.real V₀ := by
    have hne : volume V₀ ≠ 0 := (hV₀_open.measure_pos volume ⟨z₀, hz₀⟩).ne'
    have hlt : volume V₀ ≠ ∞ :=
      ne_top_of_le_ne_top (hcomp.image continuous_snd).measure_lt_top.ne
        (measure_mono fun z hz => ⟨(y₀, z), hV_sub_slice y₀ hy₀ hz, rfl⟩)
    exact ENNReal.toReal_pos hne hlt
  have hU_pos : 0 < volume.real U₀ := by
    have hne : volume U₀ ≠ 0 := (hU₀_open.measure_pos volume ⟨y₀, hy₀⟩).ne'
    have hlt : volume U₀ ≠ ∞ :=
      ne_top_of_le_ne_top (isConvexBody_baseProj hK).1.measure_lt_top.ne (measure_mono hU_sub_B)
    exact ENNReal.toReal_pos hne hlt
  -- Bound `pB` below on compact `baseProj K`
  have hcont_exp : ContinuousOn (fun y : Vec d => Z_B⁻¹ * Real.exp (-dot b y)) (baseProj K) :=
    (by unfold dot; fun_prop : Continuous (fun y : Vec d => Z_B⁻¹ * Real.exp (-dot b y))).continuousOn
  obtain ⟨ymin, hymin, hmin⟩ := (isConvexBody_baseProj hK).1.exists_isMinOn
    ⟨y₀, hU_sub_B hy₀⟩ hcont_exp
  set c_p : ℝ := Z_B⁻¹ * Real.exp (-dot b ymin)
  have hcp_pos : 0 < c_p := by have := hpB.posZ; positivity
  set c₀ : ℝ := (volume.real V₀) ^ j * c_p
  have hc₀_pos : 0 < c₀ := by positivity
  have hset_le : c₀ * volume.real U₀ ≤ ∫ y in U₀, (fiberVol K y) ^ j * pB y := by
    calc c₀ * volume.real U₀
        = ∫ _y in U₀, c₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in U₀, (fiberVol K y) ^ j * pB y := by
          refine setIntegral_mono_on
            (integrableOn_const (ne_top_of_le_ne_top (isConvexBody_baseProj hK).1.measure_lt_top.ne
              (measure_mono hU_sub_B)))
            (integrable_fiberMoment hK hpB j).integrableOn hU₀_open.measurableSet fun y hy => ?_
          have hw : volume.real V₀ ≤ fiberVol K y :=
            measureReal_mono (hV_sub_slice y hy)
              (compact_convex_fiberSlice hK y).1.measure_lt_top.ne
          have hp : c_p ≤ pB y := by
            rw [hpB.onBase y (hU_sub_B hy)]
            exact hmin (hU_sub_B hy)
          exact mul_le_mul (pow_le_pow_left₀ hV_pos.le hw j) hp hcp_pos.le
            (pow_nonneg (fiberVol_nonneg K y) j)
  have hfull_le : (∫ y in U₀, (fiberVol K y) ^ j * pB y) ≤ fiberMoment K pB j :=
    setIntegral_le_integral (integrable_fiberMoment hK hpB j)
      (.of_forall fun y => mul_nonneg (pow_nonneg (fiberVol_nonneg K y) j) (hnn y))
  exact lt_of_lt_of_le (mul_pos hc₀_pos hU_pos) (hset_le.trans hfull_le)

/-- **Brunn–Minkowski concavity**: `y ↦ w(y)^(1/k)` is concave on `baseProj K`. -/
theorem concaveOn_fiberVol_rpow {d k : ℕ} (hk : 1 ≤ k) {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K)) :
    ConcaveOn ℝ (baseProj K) (fun y => (fiberVol K y) ^ ((1 : ℝ) / (k : ℝ))) := by
  have hkpos : 0 < k := hk
  have hkreal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨_, hconvK, _⟩ := prod_convexBody_of_preimage hK
  refine ⟨(isConvexBody_baseProj hK).2.1, fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  -- Inclusion `a • K_{y₁} + b • K_{y₂} ⊆ K_{a • y₁ + b • y₂}`:
  have hsub : a • fiberSlice K y₁ + b • fiberSlice K y₂ ⊆ fiberSlice K (a • y₁ + b • y₂) := by
    rintro z ⟨_, ⟨z₁, hz₁, rfl⟩, _, ⟨z₂, hz₂, rfl⟩, rfl⟩
    exact hconvK hz₁ hz₂ ha hb hab
  have hcomp₁ := (compact_convex_fiberSlice hK y₁).1
  have hcomp₂ := (compact_convex_fiberSlice hK y₂).1
  have hcomp₃ := (compact_convex_fiberSlice hK (a • y₁ + b • y₂)).1
  have hfin₁ : volume (fiberSlice K y₁) ≠ ∞ := hcomp₁.measure_lt_top.ne
  have hfin₂ : volume (fiberSlice K y₂) ≠ ∞ := hcomp₂.measure_lt_top.ne
  have hfin₃ : volume (fiberSlice K (a • y₁ + b • y₂)) ≠ ∞ := hcomp₃.measure_lt_top.ne
  have hsmul_vol : ∀ (c : ℝ) (hc : 0 < c) (S : Set (Vec k)),
      volume (c • S) = ENNReal.ofReal (c ^ k) * volume S := fun c hc S => by
    rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hc k)]
  have hpow_rpow : ∀ (c : ℝ) (hc : 0 < c) (v : ℝ) (hv : 0 ≤ v),
      (c ^ k * v) ^ ((1 : ℝ) / (k : ℝ)) = c * v ^ ((1 : ℝ) / (k : ℝ)) := fun c hc v hv => by
    rw [Real.mul_rpow (pow_nonneg hc.le k) hv, ← Real.rpow_natCast, ← Real.rpow_mul hc.le,
      mul_one_div_cancel hkreal.ne', Real.rpow_one]
  by_cases h1 : volume (fiberSlice K y₁) = 0
  · by_cases h2 : volume (fiberSlice K y₂) = 0
    · simp only [fiberVol, Measure.real, h1, h2, ENNReal.toReal_zero,
        Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0), smul_eq_mul, mul_zero, add_zero]
      exact Real.rpow_nonneg (fiberVol_nonneg K _) _
    · -- `y₁ ∈ baseProj K` gives a point `z₁ ∈ K_{y₁}`; translate `b • K_{y₂}` by `a • z₁`!
      obtain ⟨⟨y₁', z₁⟩, hz₁, rfl⟩ := hy₁
      have hsub2 : (fun z => (a • z₁) + z) '' (b • fiberSlice K y₂) ⊆
          fiberSlice K (a • y₁' + b • y₂) := by
        rintro z ⟨_, ⟨z₂, hz₂, rfl⟩, rfl⟩
        exact hsub ⟨a • z₁, ⟨z₁, hz₁, rfl⟩, b • z₂, ⟨z₂, hz₂, rfl⟩, rfl⟩
      have hvol_tr : volume ((fun z => (a • z₁) + z) '' (b • fiberSlice K y₂)) =
          volume (b • fiberSlice K y₂) := by
        have hpre : (fun z => (a • z₁) + z) '' (b • fiberSlice K y₂) =
            (fun z => (-(a • z₁)) + z) ⁻¹' (b • fiberSlice K y₂) := by
          ext z
          simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨w, hw, h⟩ => by subst h; simpa using hw,
            fun hz => ⟨-(a • z₁) + z, hz, by abel⟩⟩
        rw [hpre, MeasureTheory.measure_preimage_add]
      have hmeas_le : volume (b • fiberSlice K y₂) ≤ volume (fiberSlice K (a • y₁' + b • y₂)) := by
        rw [← hvol_tr]
        exact measure_mono hsub2
      rw [hsmul_vol b hb_pos] at hmeas_le
      have hreal_le : b ^ k * fiberVol K y₂ ≤ fiberVol K (a • y₁' + b • y₂) := by
        have := ENNReal.toReal_mono hfin₃ hmeas_le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hb_pos.le k)] at this
      have hrpow := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hb_pos.le k) (fiberVol_nonneg K y₂))
        hreal_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rw [hpow_rpow b hb_pos (fiberVol K y₂) (fiberVol_nonneg K y₂)] at hrpow
      simpa only [fiberVol, Measure.real, h1, ENNReal.toReal_zero,
        Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0), smul_eq_mul, mul_zero, zero_add]
        using hrpow
  · by_cases h2 : volume (fiberSlice K y₂) = 0
    · obtain ⟨⟨y₂', z₂⟩, hz₂, rfl⟩ := hy₂
      have hsub1 : (fun z => (b • z₂) + z) '' (a • fiberSlice K y₁) ⊆
          fiberSlice K (a • y₁ + b • y₂') := by
        rintro z ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩
        change b • z₂ + a • z₁ ∈ fiberSlice K (a • y₁ + b • y₂')
        rw [show b • z₂ + a • z₁ = a • z₁ + b • z₂ by abel]
        exact hsub ⟨a • z₁, ⟨z₁, hz₁, rfl⟩, b • z₂, ⟨z₂, hz₂, rfl⟩, rfl⟩
      have hvol_tr : volume ((fun z => (b • z₂) + z) '' (a • fiberSlice K y₁)) =
          volume (a • fiberSlice K y₁) := by
        have hpre : (fun z => (b • z₂) + z) '' (a • fiberSlice K y₁) =
            (fun z => (-(b • z₂)) + z) ⁻¹' (a • fiberSlice K y₁) := by
          ext z
          simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨w, hw, h⟩ => by subst h; simpa using hw,
            fun hz => ⟨-(b • z₂) + z, hz, by abel⟩⟩
        rw [hpre, MeasureTheory.measure_preimage_add]
      have hmeas_le : volume (a • fiberSlice K y₁) ≤ volume (fiberSlice K (a • y₁ + b • y₂')) := by
        rw [← hvol_tr]
        exact measure_mono hsub1
      rw [hsmul_vol a ha_pos] at hmeas_le
      have hreal_le : a ^ k * fiberVol K y₁ ≤ fiberVol K (a • y₁ + b • y₂') := by
        have := ENNReal.toReal_mono hfin₃ hmeas_le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha_pos.le k)] at this
      have hrpow := Real.rpow_le_rpow (mul_nonneg (pow_nonneg ha_pos.le k) (fiberVol_nonneg K y₁))
        hreal_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rw [hpow_rpow a ha_pos (fiberVol K y₁) (fiberVol_nonneg K y₁)] at hrpow
      simpa only [fiberVol, Measure.real, h2, ENNReal.toReal_zero,
        Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0), smul_eq_mul, mul_zero, add_zero]
        using hrpow
    · -- Both slices have positive finite volume: apply `PDE.BrunnMinkowskiProof.brunn_minkowski_subset`!
      have hbm := PDE.BrunnMinkowskiProof.brunn_minkowski_subset hkpos
        (hcomp₁.isClosed.measurableSet.const_smul₀ a)
        (hcomp₂.isClosed.measurableSet.const_smul₀ b)
        (by rw [hsmul_vol a ha_pos]; exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos ha_pos k)).ne' h1)
        (by rw [hsmul_vol b hb_pos]; exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hb_pos k)).ne' h2)
        (by rw [hsmul_vol a ha_pos]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁)
        (by rw [hsmul_vol b hb_pos]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₂)
        hcomp₃.isClosed.measurableSet hsub
      rw [hsmul_vol a ha_pos, hsmul_vol b hb_pos] at hbm
      have htoReal := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin₃) hbm
      rw [ENNReal.toReal_add
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁))
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₂)),
        ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg ha_pos.le k),
        ENNReal.toReal_ofReal (pow_nonneg hb_pos.le k)] at htoReal
      change (a ^ k * fiberVol K y₁) ^ ((1 : ℝ) / (k : ℝ)) +
          (b ^ k * fiberVol K y₂) ^ ((1 : ℝ) / (k : ℝ)) ≤
          (fiberVol K (a • y₁ + b • y₂)) ^ ((1 : ℝ) / (k : ℝ)) at htoReal
      rw [hpow_rpow a ha_pos _ (fiberVol_nonneg K y₁),
        hpow_rpow b hb_pos _ (fiberVol_nonneg K y₂)] at htoReal
      simpa only [smul_eq_mul] using htoReal

/-- Jensen lower bound in `(4.2)`: `M₁² ≤ M₂`. -/
theorem fiberMoment_sq_le {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K))
    {b : Vec d} {Z_B : ℝ} {pB : Vec d → ℝ} (hpB : IsBaseTilt (baseProj K) b Z_B pB) :
    (fiberMoment K pB 1) ^ 2 ≤ fiberMoment K pB 2 := by
  obtain ⟨hnn, _, hint_p, _⟩ := isBaseTilt_props (isConvexBody_baseProj hK) hpB
  set M₁ := fiberMoment K pB 1
  have h0 : 0 ≤ ∫ y, (fiberVol K y - M₁) ^ 2 * pB y :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hnn y)
  have h1 : Integrable (fun y => (fiberVol K y) ^ 2 * pB y) volume :=
    integrable_fiberMoment hK hpB 2
  have h2 : Integrable (fun y => (2 * M₁) * ((fiberVol K y) ^ 1 * pB y)) volume :=
    (integrable_fiberMoment hK hpB 1).const_mul (2 * M₁)
  have h3 : Integrable (fun y => M₁ ^ 2 * pB y) volume := hint_p.const_mul (M₁ ^ 2)
  have hexp : (fun y => (fiberVol K y - M₁) ^ 2 * pB y) =
      fun y => (fiberVol K y) ^ 2 * pB y - (2 * M₁) * ((fiberVol K y) ^ 1 * pB y) +
        M₁ ^ 2 * pB y := by
    funext y; ring
  have h12 : Integrable (fun y => (fiberVol K y) ^ 2 * pB y -
      (2 * M₁) * ((fiberVol K y) ^ 1 * pB y)) volume := h1.sub h2
  rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
    integral_const_mul, hpB.mass] at h0
  change 0 ≤ fiberMoment K pB 2 - 2 * M₁ * M₁ + M₁ ^ 2 * 1 at h0
  linarith

/-- Elementary upper bound on `∫_0^∞ (m + 1) * t^m * exp(-a * t) dt ≤ ((m + 1) / (a / 2))^(m + 1)`
for `a > 0` and `m : ℕ`. -/
private theorem integral_pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), ((m + 1 : ℕ) : ℝ) * t ^ m * Real.exp (-a * t)) ≤
      (((m + 1 : ℕ) : ℝ) / (a / 2)) ^ (m + 1) := by
  set α : ℝ := a / 2
  have hα : 0 < α := half_pos ha
  have hpoint : ∀ t : ℝ, 0 ≤ t → t ^ m * Real.exp (-α * t) ≤ (((m + 1 : ℕ) : ℝ) / α) ^ m := by
    intro t ht
    cases m with
    | zero =>
      simp only [pow_zero, one_mul, Real.exp_le_one_iff]
      nlinarith
    | succ m' =>
      set M : ℝ := ((m' + 1 : ℕ) : ℝ)
      have hM : 0 < M := by positivity
      have hy : α * t / M ≤ Real.exp (α * t / M) := by
        linarith [Real.add_one_le_exp (α * t / M)]
      have hpow := pow_le_pow_left₀ (by positivity) hy (m' + 1)
      rw [← Real.exp_natCast_mul] at hpow
      have hmul : ((m' + 1 : ℕ) : ℝ) * (α * t / M) = α * t := by
        dsimp [M]; field_simp [hM.ne']
      rw [hmul, div_pow, mul_pow] at hpow
      have hexp_pos : 0 < Real.exp (α * t) := Real.exp_pos _
      have h1 : t ^ (m' + 1) * Real.exp (-α * t) ≤ (M / α) ^ (m' + 1) := by
        rw [show -α * t = -(α * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ hexp_pos, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα _)]
        have hMpow : 0 < M ^ (m' + 1) := pow_pos hM _
        rw [div_le_iff₀ hMpow] at hpow
        nlinarith [mul_comm (α ^ (m' + 1)) (t ^ (m' + 1)), mul_comm (M ^ (m' + 1)) (Real.exp (α * t))]
      refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      gcongr
      dsimp [M]; push_cast; linarith
  have hint_dom : IntegrableOn (fun t : ℝ =>
      (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / α) ^ m) * Real.exp (-α * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (show -α < 0 by linarith) 0).const_mul _
  have hint_lhs : IntegrableOn (fun t : ℝ => ((m + 1 : ℕ) : ℝ) * t ^ m * Real.exp (-a * t))
      (Set.Ioi 0) volume := by
    refine hint_dom.mono'
      (((measurable_const.mul (measurable_id.pow_const m)).mul
        ((measurable_const.mul measurable_id).exp)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_split : Real.exp (-a * t) = Real.exp (-α * t) * Real.exp (-α * t) := by
      rw [← Real.exp_add]; congr 1; dsimp [α]; ring
    rw [hexp_split]
    calc ((m + 1 : ℕ) : ℝ) * t ^ m * (Real.exp (-α * t) * Real.exp (-α * t))
        = ((m + 1 : ℕ) : ℝ) * (t ^ m * Real.exp (-α * t)) * Real.exp (-α * t) := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / α) ^ m * Real.exp (-α * t) := by
          gcongr; exact hpoint t ht0
  calc (∫ t in Set.Ioi (0 : ℝ), ((m + 1 : ℕ) : ℝ) * t ^ m * Real.exp (-a * t))
      ≤ ∫ t in Set.Ioi (0 : ℝ),
          (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / α) ^ m) * Real.exp (-α * t) := by
        refine setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioi fun t ht => ?_
        have hexp_split : Real.exp (-a * t) = Real.exp (-α * t) * Real.exp (-α * t) := by
          rw [← Real.exp_add]; congr 1; dsimp [α]; ring
        rw [hexp_split]
        calc ((m + 1 : ℕ) : ℝ) * t ^ m * (Real.exp (-α * t) * Real.exp (-α * t))
            = ((m + 1 : ℕ) : ℝ) * (t ^ m * Real.exp (-α * t)) * Real.exp (-α * t) := by ring
          _ ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / α) ^ m * Real.exp (-α * t) := by
              gcongr; exact hpoint t (Set.mem_Ioi.mp ht).le
    _ = (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / α) ^ m) * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t)) :=
        integral_const_mul _ _
    _ = (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / α) ^ m) * (-Real.exp (-α * 0) / (-α)) := by
        rw [integral_exp_mul_Ioi (show -α < 0 by linarith) 0]
    _ = (((m + 1 : ℕ) : ℝ) / α) ^ (m + 1) := by
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, pow_succ]
        field_simp [hα.ne']

/-- **Moment upper bounds `(4.2)`**: for every `j ≥ 1`,
`M_j ≤ (4 * e * j) ^ (j * k) * M₁ ^ j`. -/
theorem fiberMoment_upper {d k : ℕ} (hk : 1 ≤ k) {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K))
    {b : Vec d} {Z_B : ℝ} {pB : Vec d → ℝ} (hpB : IsBaseTilt (baseProj K) b Z_B pB)
    {j : ℕ} (hj : 1 ≤ j) :
    fiberMoment K pB j ≤ (4 * Real.exp 1 * (j : ℝ)) ^ (j * k) * (fiberMoment K pB 1) ^ j := by
  have hB := isConvexBody_baseProj hK
  obtain ⟨hnn_p, hmeas_p, hint_p, _⟩ := isBaseTilt_props hB hpB
  have hM₁_pos : 0 < fiberMoment K pB 1 := fiberMoment_pos hK hpB 1
  have hkreal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set s₀ : ℝ := (fiberMoment K pB 1) ^ ((1 : ℝ) / (k : ℝ))
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos hM₁_pos _
  have hs₀_pow : s₀ ^ k = fiberMoment K pB 1 := by
    dsimp [s₀]; rw [one_div]; exact Real.rpow_inv_natCast_pow hM₁_pos.le (by omega)
  let r : Vec d → ℝ := fun y => (fiberVol K y) ^ ((1 : ℝ) / (k : ℝ))
  have hr_conc : ConcaveOn ℝ (baseProj K) r := concaveOn_fiberVol_rpow hk hK
  have hr_meas : Measurable r := (measurable_fiberVol hK).pow_const _
  have hr_pow : ∀ y, r y ^ k = fiberVol K y := fun y => by
    dsimp [r]; rw [one_div]; exact Real.rpow_inv_natCast_pow (fiberVol_nonneg K y) (by omega)
  -- Tail probability `q(t) = ∫ {y | t * s₀ ≤ r y} pB y` for `t ≥ 0`:
  let q : ℝ → ℝ := fun t => ∫ y, (if t * s₀ ≤ r y then pB y else 0)
  have hq_meas_integrand : ∀ t, Measurable (fun y => if t * s₀ ≤ r y then pB y else 0) := fun t =>
    hmeas_p.ite (measurableSet_le measurable_const hr_meas) measurable_const
  have hq_int : ∀ t, Integrable (fun y => if t * s₀ ≤ r y then pB y else 0) volume := fun t =>
    hint_p.mono' (hq_meas_integrand t).aestronglyMeasurable (.of_forall fun y => by
      split_ifs <;> simp [Real.norm_of_nonneg (hnn_p y), hnn_p y])
  have hq_nonneg : ∀ t, 0 ≤ q t := fun t =>
    integral_nonneg fun y => by split_ifs; exacts [hnn_p y, le_rfl]
  have hq_le_one : ∀ t, q t ≤ 1 := fun t => by
    calc q t ≤ ∫ y, pB y := integral_mono (hq_int t) hint_p fun y => by
            split_ifs; exacts [le_rfl, hnn_p y]
      _ = 1 := hpB.mass
  have hq_zero : q 0 = 1 := by
    have heq : (fun y => if (0 : ℝ) * s₀ ≤ r y then pB y else 0) = pB := by
      funext y; rw [zero_mul, ite_eq_left_iff]; intro h
      exact absurd (Real.rpow_nonneg (fiberVol_nonneg K y) _) h
    dsimp [q]; rw [heq, hpB.mass]
  -- Markov at `t = e`: `q(e) ≤ exp(-k)`
  have hq_exp : q (Real.exp 1) ≤ Real.exp (-(k : ℝ)) := by
    have hmarkov : (Real.exp 1 * s₀) ^ k * q (Real.exp 1) ≤ fiberMoment K pB 1 := by
      rw [← integral_const_mul]
      refine integral_mono ((hq_int (Real.exp 1)).const_mul _) (integrable_fiberMoment hK hpB 1)
        fun y => ?_
      simp only [pow_one]
      split_ifs with h
      · refine mul_le_mul_of_nonneg_right ?_ (hnn_p y)
        rw [← hr_pow y]
        exact pow_le_pow_left₀ (by positivity) h k
      · rw [mul_zero]; exact mul_nonneg (fiberVol_nonneg K y) (hnn_p y)
    rw [mul_pow, hs₀_pow, ← Real.exp_natCast_mul, mul_one] at hmarkov
    have h1 : Real.exp (k : ℝ) * q (Real.exp 1) ≤ 1 := by
      nlinarith
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(k : ℝ))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at this
  -- Log-concavity of `q` via Prékopa–Leindler (`ennreal_vec d`):
  have hq_logconc : ∀ t₁ t₂ l : ℝ, 0 < l → l < 1 →
      (q t₁) ^ l * (q t₂) ^ (1 - l) ≤ q (l * t₁ + (1 - l) * t₂) := by
    classical
    intro t₁ t₂ l hl0 hl1
    let f₁ : Vec d → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (if y ∈ baseProj K ∧ t₁ * s₀ ≤ r y then pB y else 0)
    let f₂ : Vec d → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (if y ∈ baseProj K ∧ t₂ * s₀ ≤ r y then pB y else 0)
    let f₃ : Vec d → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (if y ∈ baseProj K ∧ (l * t₁ + (1 - l) * t₂) * s₀ ≤ r y then pB y else 0)
    have hmf : ∀ t : ℝ, Measurable (fun y : Vec d =>
        ENNReal.ofReal (if y ∈ baseProj K ∧ t * s₀ ≤ r y then pB y else 0)) := fun t =>
      (hmeas_p.ite (hB.1.isClosed.measurableSet.inter (measurableSet_le measurable_const hr_meas))
        measurable_const).ennreal_ofReal
    have hlint : ∀ t : ℝ, (∫⁻ y, ENNReal.ofReal
        (if y ∈ baseProj K ∧ t * s₀ ≤ r y then pB y else 0)) = ENNReal.ofReal (q t) := by
      intro t
      have heq_f : (fun y => if y ∈ baseProj K ∧ t * s₀ ≤ r y then pB y else 0) =
          fun y => if t * s₀ ≤ r y then pB y else 0 := by
        funext y
        by_cases hy : y ∈ baseProj K
        · simp [hy]
        · simp [hy, hpB.offBase y hy]
      simp_rw [congrFun heq_f]
      exact (ofReal_integral_eq_lintegral_ofReal (hq_int t)
        (.of_forall fun y => by
          change 0 ≤ if t * s₀ ≤ r y then pB y else 0
          split_ifs; exacts [hnn_p y, le_rfl])).symm
    have hpl := PDE.PrekopaLeindlerProof.ennreal_vec d hl0 hl1
      (hmf t₁) (hmf t₂) (hmf (l * t₁ + (1 - l) * t₂))
      fun y₁ y₂ => by
        by_cases h1 : y₁ ∈ baseProj K ∧ t₁ * s₀ ≤ r y₁
        · by_cases h2 : y₂ ∈ baseProj K ∧ t₂ * s₀ ≤ r y₂
          · have hy_mem : l • y₁ + (1 - l) • y₂ ∈ baseProj K :=
              hB.2.1 h1.1 h2.1 hl0.le (sub_nonneg.mpr hl1.le) (add_sub_cancel l 1)
            have hr_ge : (l * t₁ + (1 - l) * t₂) * s₀ ≤ r (l • y₁ + (1 - l) • y₂) := by
              have hconc := hr_conc.2 h1.1 h2.1 hl0.le (sub_nonneg.mpr hl1.le) (add_sub_cancel l 1)
              simp only [smul_eq_mul] at hconc
              nlinarith
            simp only [h1, h2, hy_mem, hr_ge, and_self, ↓reduceIte]
            rw [ENNReal.ofReal_rpow_of_nonneg (hnn_p y₁) hl0.le,
              ENNReal.ofReal_rpow_of_nonneg (hnn_p y₂) (sub_nonneg.mpr hl1.le),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (hnn_p y₁) _)]
            refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
            rw [hpB.onBase y₁ h1.1, hpB.onBase y₂ h2.1, hpB.onBase _ hy_mem]
            have hZ : 0 < Z_B := hpB.posZ
            rw [Real.mul_rpow (inv_pos.mpr hZ).le (Real.exp_pos _).le,
              Real.mul_rpow (inv_pos.mpr hZ).le (Real.exp_pos _).le,
              ← Real.exp_mul, ← Real.exp_mul]
            have hinv : (Z_B⁻¹) ^ l * (Z_B⁻¹) ^ (1 - l) = Z_B⁻¹ := by
              rw [← Real.rpow_add (inv_pos.mpr hZ), add_sub_cancel, Real.rpow_one]
            have hdot : dot b (l • y₁ + (1 - l) • y₂) =
                l * dot b y₁ + (1 - l) * dot b y₂ := by
              rw [dot_comm, dot_add_left, dot_smul_left, dot_smul_left, dot_comm y₁ b, dot_comm y₂ b]
            calc (Z_B⁻¹) ^ l * Real.exp (-dot b y₁ * l) *
                  ((Z_B⁻¹) ^ (1 - l) * Real.exp (-dot b y₂ * (1 - l)))
                = ((Z_B⁻¹) ^ l * (Z_B⁻¹) ^ (1 - l)) *
                    (Real.exp (-dot b y₁ * l) * Real.exp (-dot b y₂ * (1 - l))) := by ring
              _ = Z_B⁻¹ * Real.exp (-dot b (l • y₁ + (1 - l) • y₂)) := by
                  rw [hinv, ← Real.exp_add, hdot]; congr 2; ring
          · simp [h2, ENNReal.zero_rpow_of_pos (sub_pos.mpr hl1)]
        · simp [h1, ENNReal.zero_rpow_of_pos hl0]
    rw [hlint t₁, hlint t₂, hlint _,
      ENNReal.ofReal_rpow_of_nonneg (hq_nonneg t₁) hl0.le,
      ENNReal.ofReal_rpow_of_nonneg (hq_nonneg t₂) (sub_nonneg.mpr hl1.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hq_nonneg t₁) _)] at hpl
    exact (ENNReal.ofReal_le_ofReal_iff (hq_nonneg _)).mp hpl
  -- Tail bound for `t ≥ e`: `q(t) ≤ exp(-k * t / e)`
  have hq_tail : ∀ t : ℝ, Real.exp 1 ≤ t → q t ≤ Real.exp (-(k : ℝ) * t / Real.exp 1) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht_gt
    · have : -(k : ℝ) * Real.exp 1 / Real.exp 1 = -(k : ℝ) := by
        field_simp [(Real.exp_pos 1).ne']
      rw [this]; exact hq_exp
    · set l : ℝ := Real.exp 1 / t
      have hl0 : 0 < l := div_pos (Real.exp_pos 1) (lt_trans (Real.exp_pos 1) ht_gt)
      have hl1 : l < 1 := (div_lt_one (lt_trans (Real.exp_pos 1) ht_gt)).mpr ht_gt
      have hlc := hq_logconc t 0 l hl0 hl1
      rw [hq_zero, Real.one_rpow, mul_one, mul_zero, add_zero] at hlc
      have hlt_eq : l * t = Real.exp 1 := div_mul_cancel₀ _ (lt_trans (Real.exp_pos 1) ht_gt).ne'
      rw [hlt_eq] at hlc
      have hql : (q t) ^ l ≤ Real.exp (-(k : ℝ)) := hlc.trans hq_exp
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hq_nonneg t) l) hql (inv_pos.mpr hl0).le
      rw [← Real.rpow_mul (hq_nonneg t), mul_inv_cancel₀ hl0.ne', Real.rpow_one,
        ← Real.exp_mul] at hpow
      refine hpow.trans_eq (congrArg Real.exp ?_)
      dsimp [l]; field_simp [(Real.exp_pos 1).ne']
  -- Layer-cake identity: `M_j / M₁^j = ∫ t in Ioi 0, (jk) * t^(jk - 1) * q(t) dt`
  set N : ℕ := j * k
  have hN_pos : 1 ≤ N := Nat.mul_pos hj hk
  have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
  have hM1_pow : s₀ ^ N = (fiberMoment K pB 1) ^ j := by
    dsimp [N]; rw [mul_comm, pow_mul, hs₀_pow]
  have hlayer : ∀ x : ℝ, 0 ≤ x →
      x ^ N = ∫ t in Set.Ioi (0 : ℝ), (N : ℝ) * t ^ (N - 1) * (if t ≤ x then 1 else 0) := by
    intro x hx
    have hsplit : (Set.Ioi (0 : ℝ)) = Set.Ioc 0 x ∪ Set.Ioi x :=
      (Set.Ioc_union_Ioi_eq_Ioi hx).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) := Set.Ioc_disjoint_Ioi le_rfl
    have hint1 : IntegrableOn (fun t : ℝ => (N : ℝ) * t ^ (N - 1) * (if t ≤ x then 1 else 0))
        (Set.Ioc 0 x) volume := by
      have hc : Continuous (fun t : ℝ => (N : ℝ) * t ^ (N - 1)) :=
        continuous_const.mul (continuous_id.pow (N - 1))
      refine (hc.integrableOn_Ioc (a := (0 : ℝ)) (b := x)).congr_fun
        (fun t ht => by simp [ht.2]) measurableSet_Ioc
    have hint2 : IntegrableOn (fun t : ℝ => (N : ℝ) * t ^ (N - 1) * (if t ≤ x then 1 else 0))
        (Set.Ioi x) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi x)).congr_fun
        (fun t ht => by simp [not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    have hzero : (∫ t in Set.Ioi x, (N : ℝ) * t ^ (N - 1) * (if t ≤ x then 1 else 0)) = 0 := by
      have hcongr : (∫ t in Set.Ioi x, (N : ℝ) * t ^ (N - 1) * (if t ≤ x then 1 else 0)) =
          ∫ _t in Set.Ioi x, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht => by
          simp [not_le.mpr (Set.mem_Ioi.mp ht)]
      rw [hcongr, integral_zero]
    rw [hzero, add_zero]
    have hcongr1 : (∫ t in Set.Ioc 0 x, (N : ℝ) * t ^ (N - 1) * (if t ≤ x then 1 else 0)) =
        ∫ t in Set.Ioc 0 x, (N : ℝ) * t ^ (N - 1) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [ht.2]
    rw [hcongr1, ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_pow]
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN_eq
    rw [hN_eq, zero_pow (by omega), sub_zero, hcast, mul_div_cancel₀ _ (by positivity)]
  -- Express `M_j / M₁^j` as an `ℝ≥0∞` Tonelli integral over `(t, y)`:
  have htonelli : ENNReal.ofReal (fiberMoment K pB j / (fiberMoment K pB 1) ^ j) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((N : ℝ) * t ^ (N - 1) * q t) := by
    have hratio : fiberMoment K pB j / (fiberMoment K pB 1) ^ j =
        ∫ y, (r y / s₀) ^ N * pB y := by
      rw [fiberMoment, ← integral_div]
      congr 1; funext y
      rw [div_pow, hM1_pow, show r y ^ N = (fiberVol K y) ^ j by
        dsimp [N]; rw [mul_comm, pow_mul, hr_pow y]]
      ring
    rw [hratio, ofReal_integral_eq_lintegral_ofReal
      ((integrable_fiberMoment hK hpB j).div_const ((fiberMoment K pB 1) ^ j) |>.congr (.of_forall fun y => by
        rw [div_pow, hM1_pow, show r y ^ N = (fiberVol K y) ^ j by
          dsimp [N]; rw [mul_comm, pow_mul, hr_pow y]]; ring))
      (.of_forall fun y => mul_nonneg (pow_nonneg (div_nonneg (Real.rpow_nonneg (fiberVol_nonneg K y) _) hs₀_pos.le) _) (hnn_p y))]
    have hinner : ∀ y : Vec d, ENNReal.ofReal ((r y / s₀) ^ N * pB y) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((N : ℝ) * t ^ (N - 1) * (if t * s₀ ≤ r y then pB y else 0)) := by
      intro y
      have h0 : 0 ≤ r y / s₀ := div_nonneg (Real.rpow_nonneg (fiberVol_nonneg K y) _) hs₀_pos.le
      have hmul : (r y / s₀) ^ N * pB y =
          ∫ t in Set.Ioi (0 : ℝ), (N : ℝ) * t ^ (N - 1) * (if t * s₀ ≤ r y then pB y else 0) := by
        rw [hlayer (r y / s₀) h0, ← integral_mul_const]
        congr 1; funext t
        have hiff : t ≤ r y / s₀ ↔ t * s₀ ≤ r y := le_div_iff₀ hs₀_pos
        by_cases ht : t * s₀ ≤ r y
        · simp [hiff.mpr ht, ht]
        · simp [mt hiff.mp ht, ht]
      rw [hmul]
      refine ofReal_integral_eq_lintegral_ofReal ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr
        (.of_forall fun t ht => by
          have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
          have hpy : 0 ≤ pB y := hnn_p y
          change 0 ≤ (N : ℝ) * t ^ (N - 1) * (if t * s₀ ≤ r y then pB y else 0)
          split_ifs <;> positivity))
      -- Integrability in `t` on `Ioi 0`: supported on `Ioc 0 (r y / s₀)`
      have hsplit : (Set.Ioi (0 : ℝ)) = Set.Ioc 0 (r y / s₀) ∪ Set.Ioi (r y / s₀) :=
        (Set.Ioc_union_Ioi_eq_Ioi h0).symm
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · have hc : Continuous (fun t : ℝ => (N : ℝ) * t ^ (N - 1) * pB y) :=
          (continuous_const.mul (continuous_id.pow (N - 1))).mul continuous_const
        refine (hc.integrableOn_Ioc (a := (0 : ℝ)) (b := r y / s₀)).congr_fun
          (fun t ht => by
            have hle : t * s₀ ≤ r y := (le_div_iff₀ hs₀_pos).mp ht.2
            change (N : ℝ) * t ^ (N - 1) * pB y =
              (N : ℝ) * t ^ (N - 1) * (if t * s₀ ≤ r y then pB y else 0)
            rw [ite_eq_left_iff.mpr fun h => absurd hle h]) measurableSet_Ioc
      · refine integrableOn_zero.congr_fun (fun t ht => by
          have hlt : ¬ t * s₀ ≤ r y := not_le.mpr ((div_lt_iff₀ hs₀_pos).mp (Set.mem_Ioi.mp ht))
          change (0 : ℝ) = (N : ℝ) * t ^ (N - 1) * (if t * s₀ ≤ r y then pB y else 0)
          rw [ite_eq_right_iff.mpr fun h => absurd h hlt, mul_zero]) measurableSet_Ioi
    rw [show (∫⁻ y : Vec d, ENNReal.ofReal ((r y / s₀) ^ N * pB y)) =
        ∫⁻ y : Vec d, ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((N : ℝ) * t ^ (N - 1) * (if t * s₀ ≤ r y then pB y else 0)) from
      lintegral_congr hinner]
    have hm_pair : Measurable (fun p : Vec d × ℝ =>
        ENNReal.ofReal ((N : ℝ) * p.2 ^ (N - 1) * (if p.2 * s₀ ≤ r p.1 then pB p.1 else 0))) := by
      refine ((measurable_const.mul (measurable_snd.pow_const (N - 1))).mul ?_).ennreal_ofReal
      exact (hmeas_p.comp measurable_fst).ite
        (measurableSet_le (measurable_snd.mul measurable_const) (hr_meas.comp measurable_fst))
        measurable_const
    rw [lintegral_lintegral_swap hm_pair.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    have hmul_q : (N : ℝ) * t ^ (N - 1) * q t =
        ∫ y, (N : ℝ) * t ^ (N - 1) * (if t * s₀ ≤ r y then pB y else 0) := by
      rw [integral_const_mul]
    rw [hmul_q]
    exact (ofReal_integral_eq_lintegral_ofReal ((hq_int t).const_mul _)
      (.of_forall fun y => by
        change 0 ≤ (N : ℝ) * t ^ (N - 1) * (if t * s₀ ≤ r y then pB y else 0)
        have hpy : 0 ≤ pB y := hnn_p y
        split_ifs <;> positivity)).symm
  -- Split `Ioi 0 = Ioc 0 e ∪ Ioi e` and bound both pieces!
  have hbound_enn : ENNReal.ofReal (fiberMoment K pB j / (fiberMoment K pB 1) ^ j) ≤
      ENNReal.ofReal ((Real.exp 1) ^ N + (2 * Real.exp 1 * (j : ℝ)) ^ N) := by
    rw [htonelli]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (Real.exp 1) ∪ Set.Ioi (Real.exp 1) :=
      (Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le).symm
    rw [hsplit, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · -- Piece 1: `t ∈ Ioc 0 e`, `q t ≤ 1`
      calc (∫⁻ t in Set.Ioc 0 (Real.exp 1), ENNReal.ofReal ((N : ℝ) * t ^ (N - 1) * q t))
          ≤ ∫⁻ t in Set.Ioc 0 (Real.exp 1), ENNReal.ofReal ((N : ℝ) * t ^ (N - 1)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
            have ht0 : 0 ≤ t := ht.1.le
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hq_le_one t) (by positivity)
        _ = ENNReal.ofReal (∫ t in Set.Ioc 0 (Real.exp 1), (N : ℝ) * t ^ (N - 1)) := by
            have hc : Continuous (fun t : ℝ => (N : ℝ) * t ^ (N - 1)) :=
              continuous_const.mul (continuous_id.pow (N - 1))
            exact (ofReal_integral_eq_lintegral_ofReal
              (hc.integrableOn_Ioc (a := (0 : ℝ)) (b := Real.exp 1))
              ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => by
                have ht0 : 0 ≤ t := ht.1.le; positivity))).symm
        _ = ENNReal.ofReal ((Real.exp 1) ^ N) := by
            congr 1
            rw [← intervalIntegral.integral_of_le (Real.exp_pos 1).le,
              intervalIntegral.integral_const_mul, integral_pow]
            have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN_eq
            rw [hN_eq, zero_pow (by omega), sub_zero, hcast, mul_div_cancel₀ _ (by positivity)]
    · -- Piece 2: `t > e`, `q t ≤ exp(-k t / e)`
      set a : ℝ := (k : ℝ) / Real.exp 1
      have ha : 0 < a := div_pos hkreal (Real.exp_pos 1)
      calc (∫⁻ t in Set.Ioi (Real.exp 1), ENNReal.ofReal ((N : ℝ) * t ^ (N - 1) * q t))
          ≤ ∫⁻ t in Set.Ioi (Real.exp 1),
              ENNReal.ofReal ((N : ℝ) * t ^ (N - 1) * Real.exp (-a * t)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal ?_
            have ht_ge : Real.exp 1 ≤ t := (Set.mem_Ioi.mp ht).le
            have ht0 : 0 ≤ t := le_trans (Real.exp_pos 1).le ht_ge
            have hqt := hq_tail t ht_ge
            have ha_eq : -a * t = -(k : ℝ) * t / Real.exp 1 := by dsimp [a]; ring
            rw [ha_eq]
            exact mul_le_mul_of_nonneg_left hqt (by positivity)
        _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal ((N : ℝ) * t ^ (N - 1) * Real.exp (-a * t)) :=
            lintegral_mono_set (Set.Ioi_subset_Ioi (Real.exp_pos 1).le)
        _ = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), (N : ℝ) * t ^ (N - 1) * Real.exp (-a * t)) := by
            have hbound_int := integral_pow_mul_exp_neg_le ha (N - 1)
            rw [hN_eq] at hbound_int
            refine (ofReal_integral_eq_lintegral_ofReal ?_
              ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => by
                have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le; positivity))).symm
            -- Integrability on `Ioi 0` via the same domination as `integral_pow_mul_exp_neg_le`:
            set α := a / 2
            have hα : 0 < α := half_pos ha
            have hint_dom : IntegrableOn (fun t : ℝ =>
                ((N : ℝ) * ((N : ℝ) / α) ^ (N - 1)) * Real.exp (-α * t)) (Set.Ioi 0) volume :=
              (integrableOn_exp_mul_Ioi (show -α < 0 by linarith) 0).const_mul _
            refine hint_dom.mono'
              (((measurable_const.mul (measurable_id.pow_const (N - 1))).mul
                ((measurable_const.mul measurable_id).exp)).aestronglyMeasurable)
              ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
            have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
            rw [Real.norm_of_nonneg (by positivity)]
            have hexp_split : Real.exp (-a * t) = Real.exp (-α * t) * Real.exp (-α * t) := by
              rw [← Real.exp_add]; congr 1; dsimp [α]; ring
            rw [hexp_split]
            have hpt : t ^ (N - 1) * Real.exp (-α * t) ≤ ((N : ℝ) / α) ^ (N - 1) := by
              cases hNm : N - 1 with
              | zero =>
                simp only [pow_zero, one_mul, Real.exp_le_one_iff]; nlinarith
              | succ m' =>
                have hM : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
                have hy : α * t / ((m' + 1 : ℕ) : ℝ) ≤ Real.exp (α * t / ((m' + 1 : ℕ) : ℝ)) := by
                  linarith [Real.add_one_le_exp (α * t / ((m' + 1 : ℕ) : ℝ))]
                have hpow := pow_le_pow_left₀ (by positivity) hy (m' + 1)
                rw [← Real.exp_natCast_mul] at hpow
                have hmul : ((m' + 1 : ℕ) : ℝ) * (α * t / ((m' + 1 : ℕ) : ℝ)) = α * t := by
                  field_simp [hM.ne']
                rw [hmul, div_pow, mul_pow, div_le_iff₀ (pow_pos hM _)] at hpow
                have h1 : t ^ (m' + 1) * Real.exp (-α * t) ≤
                    (((m' + 1 : ℕ) : ℝ) / α) ^ (m' + 1) := by
                  rw [show -α * t = -(α * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
                    div_le_iff₀ (Real.exp_pos _), div_pow, div_mul_eq_mul_div,
                    le_div_iff₀ (pow_pos hα _)]
                  nlinarith [mul_comm (α ^ (m' + 1)) (t ^ (m' + 1)),
                    mul_comm (((m' + 1 : ℕ) : ℝ) ^ (m' + 1)) (Real.exp (α * t))]
                refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ _)
                gcongr
                have hle : m' + 1 ≤ N := by omega
                exact_mod_cast hle
            calc (N : ℝ) * t ^ (N - 1) * (Real.exp (-α * t) * Real.exp (-α * t))
                = (N : ℝ) * (t ^ (N - 1) * Real.exp (-α * t)) * Real.exp (-α * t) := by ring
              _ ≤ (N : ℝ) * ((N : ℝ) / α) ^ (N - 1) * Real.exp (-α * t) := by gcongr
        _ ≤ ENNReal.ofReal ((2 * Real.exp 1 * (j : ℝ)) ^ N) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hbound_int := integral_pow_mul_exp_neg_le ha (N - 1)
            rw [hN_eq] at hbound_int
            refine hbound_int.trans (le_of_eq ?_)
            congr 1
            dsimp [N, a]
            push_cast
            field_simp [hkreal.ne', (Real.exp_pos 1).ne']
  have hratio_le : fiberMoment K pB j / (fiberMoment K pB 1) ^ j ≤
      (Real.exp 1) ^ N + (2 * Real.exp 1 * (j : ℝ)) ^ N :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound_enn
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hcomb : (Real.exp 1) ^ N + (2 * Real.exp 1 * (j : ℝ)) ^ N ≤
      (4 * Real.exp 1 * (j : ℝ)) ^ N := by
    have h1 : (Real.exp 1) ^ N ≤ (2 * Real.exp 1 * (j : ℝ)) ^ N :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by nlinarith [Real.exp_pos 1]) N
    have h2 : 2 * (2 * Real.exp 1 * (j : ℝ)) ^ N ≤ (4 * Real.exp 1 * (j : ℝ)) ^ N := by
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN_pos
      calc 2 * (2 * Real.exp 1 * (j : ℝ)) ^ N
          ≤ 2 ^ N * (2 * Real.exp 1 * (j : ℝ)) ^ N := by gcongr
        _ = (2 * (2 * Real.exp 1 * (j : ℝ))) ^ N := (mul_pow _ _ _).symm
        _ = (4 * Real.exp 1 * (j : ℝ)) ^ N := by ring_nf
    linarith
  have hfinal := hratio_le.trans hcomb
  rwa [div_le_iff₀ (pow_pos hM₁_pos j)] at hfinal

end FiberMoments

/-! ## Section 3: Midpoint / half-difference body `𝒦`, tilted density `ρ`, and trace bound -/

section PairBody

/-- Dot product decomposes over `coordJoin`. -/
theorem dot_coordJoin {d k : ℕ} (y₁ y₂ : Vec d) (z₁ z₂ : Vec k) :
    dot (coordJoin y₁ z₁) (coordJoin y₂ z₂) = dot y₁ y₂ + dot z₁ z₂ := by
  simp only [dot, coordJoin, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- `coordJoin` is linear. -/
theorem coordJoin_add {d k : ℕ} (y₁ y₂ : Vec d) (z₁ z₂ : Vec k) :
    coordJoin (y₁ + y₂) (z₁ + z₂) = coordJoin y₁ z₁ + coordJoin y₂ z₂ := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [coordJoin]

theorem coordJoin_smul {d k : ℕ} (c : ℝ) (y : Vec d) (z : Vec k) :
    coordJoin (c • y) (c • z) = c • coordJoin y z := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [coordJoin]

theorem coordJoin_zero {d k : ℕ} : coordJoin (0 : Vec d) (0 : Vec k) = 0 := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [coordJoin]

theorem coordSplit_add {d k : ℕ} (x y : Vec (d + k)) :
    coordSplit d k (x + y) = ((coordSplit d k x).1 + (coordSplit d k y).1,
      (coordSplit d k x).2 + (coordSplit d k y).2) :=
  (coordSplitLinEquiv d k).map_add x y

theorem coordSplit_smul {d k : ℕ} (c : ℝ) (x : Vec (d + k)) :
    coordSplit d k (c • x) = (c • (coordSplit d k x).1, c • (coordSplit d k x).2) :=
  (coordSplitLinEquiv d k).map_smul c x

theorem coordSplit_sub {d k : ℕ} (x y : Vec (d + k)) :
    coordSplit d k (x - y) = ((coordSplit d k x).1 - (coordSplit d k y).1,
      (coordSplit d k x).2 - (coordSplit d k y).2) :=
  (coordSplitLinEquiv d k).map_sub x y

theorem coordSplit_zero {d k : ℕ} :
    coordSplit d k (0 : Vec (d + k)) = (0, 0) :=
  (coordSplitLinEquiv d k).map_zero

/-- Triple coordinate split `Vec ((d + k) + k) → (Vec d × Vec k) × Vec k` and inverse. -/
def tripleY {d k : ℕ} (x : Vec ((d + k) + k)) : Vec d :=
  (coordSplit d k (coordSplit (d + k) k x).1).1

def tripleU {d k : ℕ} (x : Vec ((d + k) + k)) : Vec k :=
  (coordSplit d k (coordSplit (d + k) k x).1).2

def tripleZ {d k : ℕ} (x : Vec ((d + k) + k)) : Vec k :=
  (coordSplit (d + k) k x).2

def tripleJoin {d k : ℕ} (y : Vec d) (u z : Vec k) : Vec ((d + k) + k) :=
  coordJoin (coordJoin y u) z

@[simp] theorem tripleY_join {d k : ℕ} (y : Vec d) (u z : Vec k) :
    tripleY (tripleJoin y u z) = y := by
  simp [tripleY, tripleJoin, coordSplit_coordJoin]

@[simp] theorem tripleU_join {d k : ℕ} (y : Vec d) (u z : Vec k) :
    tripleU (tripleJoin y u z) = u := by
  simp [tripleU, tripleJoin, coordSplit_coordJoin]

@[simp] theorem tripleZ_join {d k : ℕ} (y : Vec d) (u z : Vec k) :
    tripleZ (tripleJoin y u z) = z := by
  simp [tripleZ, tripleJoin, coordSplit_coordJoin]

@[simp] theorem tripleJoin_eta {d k : ℕ} (x : Vec ((d + k) + k)) :
    tripleJoin (tripleY x) (tripleU x) (tripleZ x) = x := by
  simp [tripleJoin, tripleY, tripleU, tripleZ, coordJoin_coordSplit]

theorem dot_tripleJoin {d k : ℕ} (y₁ y₂ : Vec d) (u₁ u₂ z₁ z₂ : Vec k) :
    dot (tripleJoin y₁ u₁ z₁) (tripleJoin y₂ u₂ z₂) =
      dot y₁ y₂ + dot u₁ u₂ + dot z₁ z₂ := by
  simp only [tripleJoin, dot_coordJoin]

theorem dot_triple {d k : ℕ} (x w : Vec ((d + k) + k)) :
    dot x w = dot (tripleY x) (tripleY w) + dot (tripleU x) (tripleU w) +
      dot (tripleZ x) (tripleZ w) := by
  conv_lhs => rw [← tripleJoin_eta x, ← tripleJoin_eta w]
  exact dot_tripleJoin _ _ _ _ _ _

theorem continuous_tripleY (d k : ℕ) : Continuous (tripleY (d := d) (k := k)) :=
  continuous_fst.comp ((continuous_coordSplit d k).comp (continuous_fst.comp (continuous_coordSplit (d + k) k)))

theorem continuous_tripleU (d k : ℕ) : Continuous (tripleU (d := d) (k := k)) :=
  continuous_snd.comp ((continuous_coordSplit d k).comp (continuous_fst.comp (continuous_coordSplit (d + k) k)))

theorem continuous_tripleZ (d k : ℕ) : Continuous (tripleZ (d := d) (k := k)) :=
  continuous_snd.comp (continuous_coordSplit (d + k) k)

@[simp] theorem tripleY_add {d k : ℕ} (x y : Vec ((d + k) + k)) :
    tripleY (x + y) = tripleY x + tripleY y := by
  simp [tripleY, coordSplit_add]

@[simp] theorem tripleU_add {d k : ℕ} (x y : Vec ((d + k) + k)) :
    tripleU (x + y) = tripleU x + tripleU y := by
  simp [tripleU, coordSplit_add]

@[simp] theorem tripleZ_add {d k : ℕ} (x y : Vec ((d + k) + k)) :
    tripleZ (x + y) = tripleZ x + tripleZ y := by
  simp [tripleZ, coordSplit_add]

@[simp] theorem tripleY_smul {d k : ℕ} (c : ℝ) (x : Vec ((d + k) + k)) :
    tripleY (c • x) = c • tripleY x := by
  simp [tripleY, coordSplit_smul]

@[simp] theorem tripleU_smul {d k : ℕ} (c : ℝ) (x : Vec ((d + k) + k)) :
    tripleU (c • x) = c • tripleU x := by
  simp [tripleU, coordSplit_smul]

@[simp] theorem tripleZ_smul {d k : ℕ} (c : ℝ) (x : Vec ((d + k) + k)) :
    tripleZ (c • x) = c • tripleZ x := by
  simp [tripleZ, coordSplit_smul]

@[simp] theorem tripleZ_sub {d k : ℕ} (x y : Vec ((d + k) + k)) :
    tripleZ (x - y) = tripleZ x - tripleZ y := by
  simp [tripleZ, coordSplit_sub]

@[simp] theorem tripleY_zero {d k : ℕ} : tripleY (0 : Vec ((d + k) + k)) = 0 := by
  simp [tripleY, coordSplit_zero]

@[simp] theorem tripleU_zero {d k : ℕ} : tripleU (0 : Vec ((d + k) + k)) = 0 := by
  simp [tripleU, coordSplit_zero]

@[simp] theorem tripleZ_zero {d k : ℕ} : tripleZ (0 : Vec ((d + k) + k)) = 0 := by
  simp [tripleZ, coordSplit_zero]

/-- Linear equivalence `(u, z) ↦ (u + z, u - z)` on `Vec (k + k)`, with `|det| = 2^k`. -/
def sumDiffEquiv (k : ℕ) : Vec (k + k) ≃ₗ[ℝ] Vec (k + k) where
  toFun x := coordJoin ((coordSplit k k x).1 + (coordSplit k k x).2)
    ((coordSplit k k x).1 - (coordSplit k k x).2)
  invFun w := coordJoin (((2 : ℝ)⁻¹) • ((coordSplit k k w).1 + (coordSplit k k w).2))
    (((2 : ℝ)⁻¹) • ((coordSplit k k w).1 - (coordSplit k k w).2))
  map_add' x y := by
    rw [coordSplit_add, ← coordJoin_add]
    congr 1 <;> (ext i; simp; ring)
  map_smul' c x := by
    rw [coordSplit_smul, ← coordJoin_smul]
    congr 1 <;> (ext i; simp; ring)
  left_inv x := by
    dsimp only
    conv_rhs => rw [← coordJoin_coordSplit x]
    rw [coordSplit_coordJoin]
    congr 1 <;> (ext i; simp; ring)
  right_inv w := by
    dsimp only
    conv_rhs => rw [← coordJoin_coordSplit w]
    rw [coordSplit_coordJoin]
    congr 1 <;> (ext i; simp; ring)

theorem abs_det_sumDiffEquiv (k : ℕ) :
    |(sumDiffEquiv k : Vec (k + k) →ₗ[ℝ] Vec (k + k)).det| = (2 : ℝ) ^ k := by
  -- Express `mat (sumDiffEquiv k)` in block form via `finSumFinEquiv`:
  let e : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
  let M : Matrix (Fin (k + k)) (Fin (k + k)) ℝ := LogConcaveEntropy278.Affine.mat (sumDiffEquiv k)
  have hdet_eq : (sumDiffEquiv k : Vec (k + k) →ₗ[ℝ] Vec (k + k)).det = M.det :=
    (LogConcaveEntropy278.Affine.mat_det (sumDiffEquiv k)).symm
  rw [hdet_eq]
  have hsub_det : M.det = (M.submatrix e e).det := by simp
  rw [hsub_det]
  have hM_blk : M.submatrix e e = Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 1 1 (-1) := by
    ext i j
    have hentry : ∀ (p q : Fin k ⊕ Fin k),
        M (e p) (e q) = (sumDiffEquiv k (Pi.single (M := fun _ => ℝ) (e q) 1)) (e p) := fun p q => by
      dsimp [M, LogConcaveEntropy278.Affine.mat]
    rw [Matrix.submatrix_apply, hentry]
    have hsplit_single_inl : ∀ a : Fin k,
        coordSplit k k (Pi.single (M := fun _ => ℝ) (e (.inl a)) (1 : ℝ)) =
          (Pi.single (M := fun _ => ℝ) a 1, 0) := fun a => by
      ext m
      · change Pi.single (M := fun _ => ℝ) (finSumFinEquiv (.inl a)) (1 : ℝ) (finSumFinEquiv (.inl m)) =
          Pi.single (M := fun _ => ℝ) a (1 : ℝ) m
        by_cases h : m = a
        · subst h; simp
        · rw [Pi.single_eq_of_ne (finSumFinEquiv.injective.ne (by simp [h])),
            Pi.single_eq_of_ne h]
      · change Pi.single (M := fun _ => ℝ) (finSumFinEquiv (.inl a)) (1 : ℝ) (finSumFinEquiv (.inr m)) = 0
        exact Pi.single_eq_of_ne (M := fun _ => ℝ) (finSumFinEquiv.injective.ne Sum.inr_ne_inl) (1 : ℝ)
    have hsplit_single_inr : ∀ a : Fin k,
        coordSplit k k (Pi.single (M := fun _ => ℝ) (e (.inr a)) (1 : ℝ)) =
          (0, Pi.single (M := fun _ => ℝ) a 1) := fun a => by
      ext m
      · change Pi.single (M := fun _ => ℝ) (finSumFinEquiv (.inr a)) (1 : ℝ) (finSumFinEquiv (.inl m)) = 0
        exact Pi.single_eq_of_ne (M := fun _ => ℝ) (finSumFinEquiv.injective.ne Sum.inl_ne_inr) (1 : ℝ)
      · change Pi.single (M := fun _ => ℝ) (finSumFinEquiv (.inr a)) (1 : ℝ) (finSumFinEquiv (.inr m)) =
          Pi.single (M := fun _ => ℝ) a (1 : ℝ) m
        by_cases h : m = a
        · subst h; simp
        · rw [Pi.single_eq_of_ne (finSumFinEquiv.injective.ne (by simp [h])),
            Pi.single_eq_of_ne h]
    have hjoin_inl : ∀ (u v : Vec k) (a : Fin k), coordJoin u v (e (.inl a)) = u a := fun u v a => by
      change Fin.append u v (Fin.castAdd k a) = u a; exact Fin.append_left u v a
    have hjoin_inr : ∀ (u v : Vec k) (a : Fin k), coordJoin u v (e (.inr a)) = v a := fun u v a => by
      change Fin.append u v (Fin.natAdd k a) = v a; exact Fin.append_right u v a
    rcases i with i | i <;> rcases j with j | j
    · simp only [sumDiffEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        hsplit_single_inl, hjoin_inl, add_zero, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases h : i = j <;> simp [h]
    · simp only [sumDiffEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        hsplit_single_inr, hjoin_inl, zero_add, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
      by_cases h : i = j <;> simp [h]
    · simp only [sumDiffEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        hsplit_single_inl, hjoin_inr, sub_zero, Matrix.fromBlocks_apply₂₁, Matrix.one_apply]
      by_cases h : i = j <;> simp [h]
    · simp only [sumDiffEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        hsplit_single_inr, hjoin_inr, zero_sub, Pi.neg_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, Matrix.one_apply]
      by_cases h : i = j <;> simp [h]
  rw [hM_blk]
  -- Factor `[[1, 1], [1, -1]] = [[1, 0], [1, 1]] * [[1, 1], [0, -2]]`:
  have hfac : Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 1 1 (-1) =
      Matrix.fromBlocks 1 0 1 1 * Matrix.fromBlocks 1 1 0 ((-2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_smul]
    have hD : (-1 : Matrix (Fin k) (Fin k) ℝ) = 1 + (-2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext i j
      by_cases h : i = j
      · subst h; simp; norm_num
      · simp [Matrix.one_apply_ne h]
    rw [hD, smul_zero, add_zero]
  rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
  simp only [mul_one, one_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Change of variables `(u, z) ↦ (u + z, u - z)` on `Vec k × Vec k` for Bochner integrals. -/
theorem integral_sum_diff {k : ℕ} (g : Vec k × Vec k → ℝ) :
    (∫ p : Vec k × Vec k, g (p.1 + p.2, p.1 - p.2) ∂volume.prod volume) =
      ((2 : ℝ) ^ k)⁻¹ * ∫ q : Vec k × Vec k, g q ∂volume.prod volume := by
  let f : Vec (k + k) → ℝ := g ∘ coordSplit k k
  have htr := LogConcaveEntropy278.Affine.integral_transform (sumDiffEquiv k).symm 0 f
  have hdet_symm : |((sumDiffEquiv k).symm : Vec (k + k) →ₗ[ℝ] Vec (k + k)).det| = ((2 : ℝ) ^ k)⁻¹ := by
    rw [LinearEquiv.det_coe_symm, abs_inv, abs_det_sumDiffEquiv]
  have hfn : (fun x : Vec (k + k) => LogConcaveEntropy278.Affine.transform (sumDiffEquiv k).symm 0 f x) =
      fun x => (2 : ℝ) ^ k * f (sumDiffEquiv k x) := by
    funext x
    simp only [LogConcaveEntropy278.Affine.transform, sub_zero, LinearEquiv.symm_symm, hdet_symm,
      div_inv_eq_mul, mul_comm]
  rw [hfn, integral_const_mul] at htr
  have h1 : (∫ x : Vec (k + k), f (sumDiffEquiv k x)) =
      ∫ p : Vec k × Vec k, g (p.1 + p.2, p.1 - p.2) ∂volume.prod volume := by
    rw [← LogConcaveEntropy278.integral_split (fun p : Vec k × Vec k => g (p.1 + p.2, p.1 - p.2))]
    congr 1; funext x
    simp only [f, Function.comp_apply, sumDiffEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, coordSplit_coordJoin]
    rfl
  have h2 : (∫ x : Vec (k + k), f x) = ∫ q : Vec k × Vec k, g q ∂volume.prod volume :=
    LogConcaveEntropy278.integral_split g
  rw [h1, h2] at htr
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  calc (∫ p : Vec k × Vec k, g (p.1 + p.2, p.1 - p.2) ∂volume.prod volume)
      = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * ∫ p : Vec k × Vec k, g (p.1 + p.2, p.1 - p.2) ∂volume.prod volume) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2k, one_mul]
    _ = ((2 : ℝ) ^ k)⁻¹ * ∫ q : Vec k × Vec k, g q ∂volume.prod volume := by rw [htr]

/-- Every convex body `K ⊂ ℝ^n` satisfies `K ⊆ closure (interior K)`. -/
theorem subset_closure_interior_of_convexBody {n : ℕ} {K : Set (Vec n)}
    (hK : IsConvexBody K) : K ⊆ closure (interior K) := by
  obtain ⟨x₀, hx₀⟩ := hK.2.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := 1 - min (1 / 2) (ε / (2 * (‖x - x₀‖ + 1)))
  have ht0 : 0 ≤ t := by
    have : min (1 / 2 : ℝ) (ε / (2 * (‖x - x₀‖ + 1))) ≤ 1 / 2 := min_le_left _ _
    linarith
  have ht1 : t < 1 := by
    have : 0 < min (1 / 2 : ℝ) (ε / (2 * (‖x - x₀‖ + 1))) := lt_min (by norm_num) (by positivity)
    linarith
  have hmem : x₀ + t • (x - x₀) ∈ interior K := by
    refine mem_interior.mpr ⟨Metric.ball (x₀ + t • (x - x₀)) ((1 - t) * r), ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (mul_pos (sub_pos.mpr ht1) hr)⟩
    intro p hp
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    let w : Vec n := x₀ + (1 - t)⁻¹ • (p - (x₀ + t • (x - x₀)))
    have hw : w ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
        Real.norm_of_nonneg h1t.le, inv_mul_lt_iff₀ h1t]
      rw [Metric.mem_ball, dist_eq_norm] at hp
      linarith
    have hp_eq : p = (1 - t) • w + t • x := by
      dsimp [w]
      rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
      module
    rw [hp_eq]
    exact hK.2.1 (hball hw) hx h1t.le ht0 (by ring)
  refine ⟨x₀ + t • (x - x₀), hmem, ?_⟩
  rw [dist_eq_norm, show x - (x₀ + t • (x - x₀)) = (1 - t) • (x - x₀) by module,
    norm_smul, Real.norm_of_nonneg (sub_pos.mpr ht1).le]
  have h1t : 1 - t ≤ ε / (2 * (‖x - x₀‖ + 1)) := by
    dsimp [t]; linarith [min_le_right (1 / 2 : ℝ) (ε / (2 * (‖x - x₀‖ + 1)))]
  calc (1 - t) * ‖x - x₀‖
      ≤ (ε / (2 * (‖x - x₀‖ + 1))) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right h1t (norm_nonneg _)
    _ < (ε / (2 * (‖x - x₀‖ + 1))) * (‖x - x₀‖ + 1) := by
        apply mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = ε / 2 := by field_simp [show ‖x - x₀‖ + 1 ≠ 0 by positivity]
    _ < ε := half_lt_self hε

/-- Hahn–Banach supporting vector: if `x ∉ interior K` for a convex body `K`, there is a
nonzero vector `v` with `∀ w ∈ interior K, dot v w < dot v x` and `∀ w ∈ K, dot v w ≤ dot v x`. -/
theorem exists_supporting_vec_of_not_mem_interior {n : ℕ} {K : Set (Vec n)}
    (hK : IsConvexBody K) {x : Vec n} (hx : x ∉ interior K) :
    ∃ v : Vec n, v ≠ 0 ∧ (∀ w ∈ interior K, dot v w < dot v x) ∧
      (∀ w ∈ K, dot v w ≤ dot v x) := by
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_point_open hK.2.1.interior isOpen_interior hx
  -- `hsep : ∀ y ∈ interior K, f x < f y`; negate to get `dot v w < dot v x`!
  let v : Vec n := fun i => -f (Pi.single i 1)
  have hdot : ∀ w : Vec n, dot v w = -f w := by
    intro w
    have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dot, v, mul_neg, Finset.sum_neg_distrib, mul_comm]
  have hlt : ∀ w ∈ interior K, dot v w < dot v x := fun w hw => by
    rw [hdot w, hdot x]; linarith [hsep w hw]
  have hv_ne : v ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := hK.2.2
    intro h0
    have := hlt w₀ hw₀
    simp [h0, dot] at this
  have hle : ∀ w ∈ K, dot v w ≤ dot v x := by
    intro w hw
    have hw_cl : w ∈ closure (interior K) := subset_closure_interior_of_convexBody hK hw
    have hcont : Continuous (fun z : Vec n => dot v z) := by unfold dot; fun_prop
    exact le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont w ε hε
      obtain ⟨u, hu_int, hu_dist⟩ := Metric.mem_closure_iff.mp hw_cl δ hδ
      have hdist := hball u (dist_comm w u ▸ hu_dist)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [hlt u hu_int]
  exact ⟨v, hv_ne, hlt, hle⟩

/-- Every tilted density on a convex body is a `LogConcaveDensity`. -/
theorem isTiltedBodyDensity_logConcave {n : ℕ} {K : Set (Vec n)}
    {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ) :
    LogConcaveDensity ρ := by
  have hcont : Continuous (tiltedExt P b Z) := by
    unfold tiltedExt quadForm dot Matrix.mulVec dotProduct
    fun_prop
  have hpos_ext : ∀ x, 0 < tiltedExt P b Z x := fun x => by
    unfold tiltedExt; have := hρ.posZ; positivity
  have hnn : ∀ x, 0 ≤ ρ x := fun x => by
    by_cases hx : x ∈ K
    · rw [hρ.onBody x hx]; exact (hpos_ext x).le
    · rw [hρ.offBody x hx]
  have hupper : UpperSemicontinuous ρ := by
    intro x c hc
    by_cases hx : x ∈ K
    · have hc' : tiltedExt P b Z x < c := by rwa [hρ.onBody x hx] at hc
      filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hc')] with z hz
      by_cases hzk : z ∈ K
      · rwa [hρ.onBody z hzk]
      · rw [hρ.offBody z hzk]; exact lt_trans (hpos_ext x) hc'
    · have hc0 : 0 < c := by rwa [hρ.offBody x hx] at hc
      filter_upwards [hρ.body.1.isClosed.isOpen_compl.mem_nhds hx] with z hz
      rw [hρ.offBody z hz]; exact hc0
  have hpos_set : {x | 0 < ρ x} = K := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hx : x ∈ K
    · simp [hx, hρ.onBody x hx, hpos_ext x]
    · simp [hx, hρ.offBody x hx]
  refine ⟨hnn, hρ.mass, hupper, ?_⟩
  rw [hpos_set]
  refine ⟨hρ.body.2.1, fun x hx y hy s t hs ht hst => ?_⟩
  have hmem : s • x + t • y ∈ K := hρ.body.2.1 hx hy hs ht hst
  dsimp only
  rw [hρ.onBody x hx, hρ.onBody y hy, hρ.onBody _ hmem]
  have hlog : ∀ w, Real.log (tiltedExt P b Z w) = -Real.log Z - quadForm P w / 2 - dot b w :=
    fun w => by
      unfold tiltedExt
      rw [Real.log_mul (inv_pos.mpr hρ.posZ).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      ring
  simp only [hlog, smul_eq_mul]
  have hdot : dot b (s • x + t • y) = s * dot b x + t * dot b y := by
    rw [dot_comm, dot_add_left, dot_smul_left, dot_smul_left, dot_comm x b, dot_comm y b]
  have hquad_conv : quadForm P (s • x + t • y) ≤ s * quadForm P x + t * quadForm P y := by
    have hPsymm : P.transpose = P := isHermitian_transpose_eq hρ.psd.isHermitian
    have hcross : dot x (P.mulVec y) = dot y (P.mulVec x) := by
      rw [dot_comm, dot_mulVec_transpose, hPsymm]
    have hexp_lhs : quadForm P (s • x + t • y) =
        s ^ 2 * quadForm P x + 2 * s * t * dot x (P.mulVec y) + t ^ 2 * quadForm P y := by
      unfold quadForm
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        dot_add_left, dot_comm, dot_add_left, dot_comm, dot_comm (t • y), dot_add_left,
        dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
        dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
        dot_comm (P.mulVec y) x, dot_comm (P.mulVec x) y, dot_comm (P.mulVec y) y, hcross]
      ring
    have hdiff_nn : 0 ≤ s * t * quadForm P (x - y) := by
      refine mul_nonneg (mul_nonneg hs ht) ?_
      change 0 ≤ (x - y) ⬝ᵥ P.mulVec (x - y)
      simpa only [star_trivial] using hρ.psd.dotProduct_mulVec_nonneg (x - y)
    have hquad_sub : quadForm P (x - y) =
        quadForm P x - 2 * dot x (P.mulVec y) + quadForm P y := by
      unfold quadForm
      rw [Matrix.mulVec_sub, dot_sub_left, dot_comm, dot_sub_left, dot_comm, dot_comm y,
        dot_sub_left, dot_comm (P.mulVec y) x, dot_comm (P.mulVec x) y, dot_comm (P.mulVec y) y,
        hcross]
      ring
    rw [hquad_sub] at hdiff_nn
    rw [hexp_lhs]
    have hs1 : s - s ^ 2 = s * t := by nlinarith
    have ht1 : t - t ^ 2 = s * t := by nlinarith
    have hlin : s * quadForm P x + t * quadForm P y -
        (s ^ 2 * quadForm P x + 2 * s * t * dot x (P.mulVec y) + t ^ 2 * quadForm P y) =
        s * t * (quadForm P x - 2 * dot x (P.mulVec y) + quadForm P y) := by
      linear_combination (quadForm P x) * hs1 + (quadForm P y) * ht1
    linarith
  rw [hdot]
  have hlogZ : -Real.log Z = s * (-Real.log Z) + t * (-Real.log Z) := by
    rw [← add_mul, hst, one_mul]
  linarith

/-- The mean of a tilted density on a convex body lies in `interior K`. -/
theorem mean_mem_interior_of_tilted {n : ℕ} {K : Set (Vec n)}
    {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ) :
    LogConcaveEntropy278.Affine.mean ρ ∈ interior K := by
  by_contra hnot
  set a := LogConcaveEntropy278.Affine.mean ρ
  obtain ⟨v, _, hlt, hle⟩ := exists_supporting_vec_of_not_mem_interior hρ.body hnot
  have hlog := isTiltedBodyDensity_logConcave hρ
  have hlaw := hlog.law
  have hmom := hlog.moments
  have hint_zero : (∫ x, dot v (a - x) * ρ x) = 0 := by
    have hfn : (fun x => dot v (a - x) * ρ x) =
        fun x => ∑ i : Fin n, (-v i) * ((x - a) i * ρ x) := by
      funext x
      simp only [dot, Pi.sub_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfn, integral_finsetSum _ fun i _ =>
      (LogConcaveEntropy278.Affine.integrable_centered_coord hlaw hmom i).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, LogConcaveEntropy278.Affine.integral_centered_coord hlaw hmom i, mul_zero]
  have hnn : ∀ x, 0 ≤ dot v (a - x) * ρ x := fun x => by
    by_cases hx : x ∈ K
    · have hsub : 0 ≤ dot v (a - x) := by
        rw [dot_comm, dot_sub_left, dot_comm a v, dot_comm x v]; linarith [hle x hx]
      exact mul_nonneg hsub (hlog.nonneg x)
    · rw [hρ.offBody x hx, mul_zero]
  have hint_fn : Integrable (fun x => dot v (a - x) * ρ x) volume := by
    have hfn : (fun x => dot v (a - x) * ρ x) =
        fun x => ∑ i : Fin n, (-v i) * ((x - a) i * ρ x) := by
      funext x
      simp only [dot, Pi.sub_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfn]
    exact integrable_finsetSum _ fun i _ =>
      (LogConcaveEntropy278.Affine.integrable_centered_coord hlaw hmom i).const_mul _
  -- Positive on a small ball inside `interior K`:
  obtain ⟨x₀, hx₀⟩ := hρ.body.2.2
  have hcont_g : Continuous (fun x => dot v (a - x) * tiltedExt P b Z x) := by
    unfold tiltedExt quadForm dot Matrix.mulVec dotProduct; fun_prop
  have hpos_x₀ : 0 < dot v (a - x₀) * tiltedExt P b Z x₀ := by
    have h1 : 0 < dot v (a - x₀) := by
      rw [dot_comm, dot_sub_left, dot_comm a v, dot_comm x₀ v]; linarith [hlt x₀ hx₀]
    have h2 : 0 < tiltedExt P b Z x₀ := by unfold tiltedExt; have := hρ.posZ; positivity
    exact mul_pos h1 h2
  set c := (dot v (a - x₀) * tiltedExt P b Z x₀) / 2
  have hc : 0 < c := half_pos hpos_x₀
  have hopen : IsOpen (interior K ∩ {x | c < dot v (a - x) * tiltedExt P b Z x}) :=
    isOpen_interior.inter (isOpen_lt continuous_const hcont_g)
  have hx₀_mem : x₀ ∈ interior K ∩ {x | c < dot v (a - x) * tiltedExt P b Z x} :=
    ⟨hx₀, half_lt_self hpos_x₀⟩
  set U := interior K ∩ {x | c < dot v (a - x) * tiltedExt P b Z x}
  have hU_pos : 0 < volume.real U := by
    have hne : volume U ≠ 0 := (hopen.measure_pos volume ⟨x₀, hx₀_mem⟩).ne'
    have hfin : volume U ≠ ∞ :=
      ne_top_of_le_ne_top hρ.body.1.measure_lt_top.ne
        (measure_mono (Set.inter_subset_left.trans interior_subset))
    exact ENNReal.toReal_pos hne hfin
  have hpos_int : c * volume.real U ≤ ∫ x, dot v (a - x) * ρ x := by
    calc c * volume.real U
        = ∫ _x in U, c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in U, dot v (a - x) * ρ x := by
          refine setIntegral_mono_on
            (integrableOn_const (ne_top_of_le_ne_top hρ.body.1.measure_lt_top.ne
              (measure_mono (Set.inter_subset_left.trans interior_subset))))
            hint_fn.integrableOn hopen.measurableSet fun x hx => ?_
          rw [hρ.onBody x (interior_subset hx.1)]
          exact hx.2.le
      _ ≤ ∫ x, dot v (a - x) * ρ x :=
          setIntegral_le_integral hint_fn (.of_forall hnn)
  linarith [mul_pos hc hU_pos]

/-- The midpoint / half-difference body `𝒦 = {(y, u, z) : (y, u + z) ∈ K ∧ (y, u - z) ∈ K}`. -/
def pairBody {d k : ℕ} (K : Set (Vec d × Vec k)) : Set (Vec ((d + k) + k)) :=
  {x | (tripleY x, tripleU x + tripleZ x) ∈ K ∧ (tripleY x, tripleU x - tripleZ x) ∈ K}

/-- The tilted density `ρ` on `pairBody K`, proportional to `exp(-b · y)`. -/
def pairDensity {d k : ℕ} (K : Set (Vec d × Vec k)) (b : Vec d) (Z_B M₂ : ℝ)
    (x : Vec ((d + k) + k)) : ℝ :=
  open Classical in
  if x ∈ pairBody K then tiltedExt 0 (tripleJoin b 0 0) (Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂) x else 0

/-- `pairBody K` is a convex body in `Vec ((d + k) + k)`. -/
theorem isConvexBody_pairBody {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K)) :
    IsConvexBody (pairBody K) := by
  obtain ⟨hcomp, hconv, ⟨⟨y₀, w₀⟩, hp₀⟩⟩ := prod_convexBody_of_preimage hK
  let fPlus : Vec ((d + k) + k) → Vec d × Vec k := fun x => (tripleY x, tripleU x + tripleZ x)
  let fMinus : Vec ((d + k) + k) → Vec d × Vec k := fun x => (tripleY x, tripleU x - tripleZ x)
  have hcontP : Continuous fPlus :=
    (continuous_tripleY d k).prodMk ((continuous_tripleU d k).add (continuous_tripleZ d k))
  have hcontM : Continuous fMinus :=
    (continuous_tripleY d k).prodMk ((continuous_tripleU d k).sub (continuous_tripleZ d k))
  have hclosed : IsClosed (pairBody K) :=
    (hcomp.isClosed.preimage hcontP).inter (hcomp.isClosed.preimage hcontM)
  have hbdd : Bornology.IsBounded (pairBody K) := by
    obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max R 0, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hP : ‖fPlus x‖ ≤ R := hR _ hx.1
    have hM : ‖fMinus x‖ ≤ R := hR _ hx.2
    have hy : ‖tripleY x‖ ≤ R := (le_max_left _ _).trans hP
    have hu_add : ‖tripleU x + tripleZ x‖ ≤ R := (le_max_right _ _).trans hP
    have hu_sub : ‖tripleU x - tripleZ x‖ ≤ R := (le_max_right _ _).trans hM
    have hu : ‖tripleU x‖ ≤ R := by
      have h1 : tripleU x = (2 : ℝ)⁻¹ • ((tripleU x + tripleZ x) + (tripleU x - tripleZ x)) := by
        ext i; simp; ring
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_add_le (tripleU x + tripleZ x) (tripleU x - tripleZ x)]
    have hz : ‖tripleZ x‖ ≤ R := by
      have h1 : tripleZ x = (2 : ℝ)⁻¹ • ((tripleU x + tripleZ x) - (tripleU x - tripleZ x)) := by
        ext i; simp; ring
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_sub_le (tripleU x + tripleZ x) (tripleU x - tripleZ x)]
    rw [pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i₁
      refine Fin.addCases ?_ ?_ i₁
      · intro iy
        have : x (Fin.castAdd k (Fin.castAdd k iy)) = tripleY x iy := by
          conv_lhs => rw [← tripleJoin_eta x]
          simp [tripleJoin, coordJoin]
        rw [this]
        exact (norm_le_pi_norm (tripleY x) iy).trans (hy.trans (le_max_left R 0))
      · intro iu
        have : x (Fin.castAdd k (Fin.natAdd d iu)) = tripleU x iu := by
          conv_lhs => rw [← tripleJoin_eta x]
          simp [tripleJoin, coordJoin]
        rw [this]
        exact (norm_le_pi_norm (tripleU x) iu).trans (hu.trans (le_max_left R 0))
    · intro iz
      have : x (Fin.natAdd (d + k) iz) = tripleZ x iz := by
        conv_lhs => rw [← tripleJoin_eta x]
        simp [tripleJoin, coordJoin]
      rw [this]
      exact (norm_le_pi_norm (tripleZ x) iz).trans (hz.trans (le_max_left R 0))
  refine ⟨Metric.isCompact_of_isClosed_isBounded hclosed hbdd, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have hlinP : fPlus (a • x₁ + b • x₂) = a • fPlus x₁ + b • fPlus x₂ := by
      ext i
      · simp [fPlus]
      · simp [fPlus]; ring
    have hlinM : fMinus (a • x₁ + b • x₂) = a • fMinus x₁ + b • fMinus x₂ := by
      ext i
      · simp [fMinus]
      · simp [fMinus]; ring
    exact ⟨by change fPlus (a • x₁ + b • x₂) ∈ K; rw [hlinP]; exact hconv hx₁.1 hx₂.1 ha hb hab,
      by change fMinus (a • x₁ + b • x₂) ∈ K; rw [hlinM]; exact hconv hx₁.2 hx₂.2 ha hb hab⟩
  · refine ⟨tripleJoin y₀ w₀ 0, mem_interior.mpr ⟨fPlus ⁻¹' interior K ∩ fMinus ⁻¹' interior K,
      fun x hx => ⟨interior_subset hx.1, interior_subset hx.2⟩,
      (isOpen_interior.preimage hcontP).inter (isOpen_interior.preimage hcontM), ?_⟩⟩
    simp [fPlus, fMinus, hp₀]

/-- Measure-preserving equivalence `Vec ((d + k) + k) ≃ᵐ Vec d × (Vec k × Vec k)`. -/
def tripleEquiv (d k : ℕ) : Vec ((d + k) + k) ≃ᵐ Vec d × (Vec k × Vec k) :=
  ((LogConcaveEntropy278.split (d + k) k).trans
    ((LogConcaveEntropy278.split d k).prodCongr (MeasurableEquiv.refl _))).trans
    MeasurableEquiv.prodAssoc

theorem tripleEquiv_apply {d k : ℕ} (x : Vec ((d + k) + k)) :
    tripleEquiv d k x = (tripleY x, (tripleU x, tripleZ x)) := rfl

theorem tripleEquiv_symm_apply {d k : ℕ} (t : Vec d × (Vec k × Vec k)) :
    (tripleEquiv d k).symm t = tripleJoin t.1 t.2.1 t.2.2 := by
  have h : tripleEquiv d k (tripleJoin t.1 t.2.1 t.2.2) = t := by
    rw [tripleEquiv_apply, tripleY_join, tripleU_join, tripleZ_join]
  exact ((tripleEquiv d k).symm_apply_eq).mpr h.symm

theorem tripleEquiv_preserving (d k : ℕ) :
    MeasurePreserving (tripleEquiv d k) volume (volume.prod (volume.prod volume)) :=
  ((MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Vec d))
    (volume : Measure (Vec k)) (volume : Measure (Vec k))).comp
    ((LogConcaveEntropy278.split_preserving d k).prod (MeasurePreserving.id volume))).comp
    (LogConcaveEntropy278.split_preserving (d + k) k)

/-- Integral over `Vec ((d + k) + k)` splits into iterated integral over `(y, (u, z))`. -/
theorem integral_triple {d k : ℕ} {f : Vec ((d + k) + k) → ℝ} (hi : Integrable f volume) :
    (∫ x : Vec ((d + k) + k), f x) =
      ∫ y : Vec d, ∫ p : Vec k × Vec k, f (tripleJoin y p.1 p.2) ∂volume.prod volume := by
  let g₂ : Vec d × (Vec k × Vec k) → ℝ := fun t => f (tripleJoin t.1 t.2.1 t.2.2)
  have hg2_eq : ∀ x, g₂ (tripleEquiv d k x) = f x := fun x => by
    dsimp [g₂]; rw [tripleEquiv_apply, tripleJoin_eta]
  have hmp := tripleEquiv_preserving d k
  have hg2 : Integrable g₂ (volume.prod (volume.prod volume)) :=
    (hmp.integrable_comp_emb (tripleEquiv d k).measurableEmbedding).mp
      (hi.congr (.of_forall fun x => (hg2_eq x).symm))
  calc (∫ x : Vec ((d + k) + k), f x)
      = ∫ x : Vec ((d + k) + k), g₂ (tripleEquiv d k x) :=
        integral_congr_ae (.of_forall fun x => (hg2_eq x).symm)
    _ = ∫ t : Vec d × (Vec k × Vec k), g₂ t ∂volume.prod (volume.prod volume) :=
        hmp.integral_comp (tripleEquiv d k).measurableEmbedding g₂
    _ = ∫ y : Vec d, ∫ p : Vec k × Vec k, g₂ (y, p) ∂volume.prod volume :=
        integral_prod _ hg2

/-- `pairDensity` is a tilted body density on `pairBody K` with `P = 0`, `b_ρ = (b, 0, 0)`,
and `Z_ρ = Z_B * 2^{-k} * M₂`. -/
theorem isTiltedBodyDensity_pairDensity {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K))
    {b : Vec d} {Z_B : ℝ} {pB : Vec d → ℝ} (hpB : IsBaseTilt (baseProj K) b Z_B pB) :
    let M₂ := fiberMoment K pB 2
    IsTiltedBodyDensity (pairBody K) 0 (tripleJoin b 0 0) (Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂)
      (pairDensity K b Z_B M₂) := by
  intro M₂
  have hbody := isConvexBody_pairBody hK
  have hM₂_pos : 0 < M₂ := fiberMoment_pos hK hpB 2
  have hZρ_pos : 0 < Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂ := by have := hpB.posZ; positivity
  refine ⟨hbody, Matrix.PosSemidef.zero, hZρ_pos,
    fun x hx => by unfold pairDensity; simp [hx],
    fun x hx => by unfold pairDensity; simp [hx], ?_⟩
  -- Compute `∫ x, pairDensity K b Z_B M₂ x = 1`:
  have hcont_ext : Continuous (tiltedExt (0 : Matrix (Fin ((d + k) + k)) (Fin ((d + k) + k)) ℝ)
      (tripleJoin b (0 : Vec k) (0 : Vec k)) (Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂)) := by
    unfold tiltedExt quadForm dot Matrix.mulVec dotProduct; fun_prop
  have hint_ρ : Integrable (pairDensity K b Z_B M₂) volume := by
    have hind : pairDensity K b Z_B M₂ =
        (pairBody K).indicator (tiltedExt 0 (tripleJoin b 0 0) (Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂)) := by
      funext x; unfold pairDensity; by_cases hx : x ∈ pairBody K <;> simp [hx]
    rw [hind]
    exact (hcont_ext.continuousOn.integrableOn_compact hbody.1).integrable_indicator
      hbody.1.isClosed.measurableSet
  rw [integral_triple hint_ρ]
  have hinner : ∀ y : Vec d,
      (∫ p : Vec k × Vec k, pairDensity K b Z_B M₂ (tripleJoin y p.1 p.2) ∂volume.prod volume) =
        M₂⁻¹ * ((fiberVol K y) ^ 2 * pB y) := by
    classical
    intro y
    have hdot_y : ∀ u z : Vec k, dot (tripleJoin b 0 0) (tripleJoin y u z) = dot b y := fun u z => by
      rw [dot_tripleJoin]; simp [dot]
    have hval : ∀ u z : Vec k,
        tiltedExt 0 (tripleJoin b 0 0) (Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂) (tripleJoin y u z) =
          (2 : ℝ) ^ k * M₂⁻¹ * (Z_B⁻¹ * Real.exp (-dot b y)) := fun u z => by
      unfold tiltedExt quadForm
      rw [Matrix.zero_mulVec, show dot (tripleJoin y u z) 0 = 0 by simp [dot],
        neg_zero, zero_div, zero_sub, hdot_y u z]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hpB.posZ.ne', hM₂_pos.ne', h2k]
    by_cases hy : y ∈ baseProj K
    · have hfn : (fun p : Vec k × Vec k => pairDensity K b Z_B M₂ (tripleJoin y p.1 p.2)) =
          fun p => (fun q : Vec k × Vec k =>
            if q.1 ∈ fiberSlice K y ∧ q.2 ∈ fiberSlice K y then
              (2 : ℝ) ^ k * M₂⁻¹ * pB y else 0) (p.1 + p.2, p.1 - p.2) := by
        funext ⟨u, z⟩
        unfold pairDensity pairBody
        simp only [Set.mem_ofPred_eq, tripleY_join, tripleU_join, tripleZ_join, hval,
          ← hpB.onBase y hy]
        rfl
      rw [hfn, integral_sum_diff (fun q : Vec k × Vec k =>
        if q.1 ∈ fiberSlice K y ∧ q.2 ∈ fiberSlice K y then (2 : ℝ) ^ k * M₂⁻¹ * pB y else 0)]
      have hprod_ind : (fun q : Vec k × Vec k =>
          if q.1 ∈ fiberSlice K y ∧ q.2 ∈ fiberSlice K y then
            (2 : ℝ) ^ k * M₂⁻¹ * pB y else 0) =
          fun q => ((2 : ℝ) ^ k * M₂⁻¹ * pB y) *
            ((fiberSlice K y).indicator (fun _ => (1 : ℝ)) q.1 *
             (fiberSlice K y).indicator (fun _ => (1 : ℝ)) q.2) := by
        funext ⟨w₁, w₂⟩
        by_cases h1 : w₁ ∈ fiberSlice K y <;> by_cases h2 : w₂ ∈ fiberSlice K y <;>
          simp [h1, h2]
      rw [hprod_ind, integral_const_mul, integral_prod_mul]
      have hslice_m : MeasurableSet (fiberSlice K y) :=
        (compact_convex_fiberSlice hK y).1.isClosed.measurableSet
      rw [integral_indicator_const _ hslice_m, smul_eq_mul, mul_one]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      change ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * M₂⁻¹ * pB y * (fiberVol K y * fiberVol K y)) = _
      rw [← sq]
      field_simp [h2k]
    · have hzero : (fun p : Vec k × Vec k => pairDensity K b Z_B M₂ (tripleJoin y p.1 p.2)) =
          fun _ => 0 := by
        funext ⟨u, z⟩
        have hnot : tripleJoin y u z ∉ pairBody K := by
          intro hmem
          exact hy ⟨(y, u + z), by simpa [pairBody] using hmem.1, rfl⟩
        unfold pairDensity; simp [hnot]
      rw [hzero, integral_zero, hpB.offBase y hy, mul_zero, mul_zero]
  simp_rw [hinner]
  rw [integral_const_mul]
  change M₂⁻¹ * M₂ = 1
  exact inv_mul_cancel₀ hM₂_pos.ne'

/-- **Normal identity on `∂𝒦`**: for `B.dS`-a.e. `x`, `tripleU (B.ν x) = tripleZ (B.ν x)`
or `tripleU (B.ν x) = -tripleZ (B.ν x)`. -/
theorem pair_normal_eq_or_neg {d k : ℕ} (_hk : 1 ≤ k) {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K))
    (B : ConvexBoundaryData (pairBody K)) :
    ∀ᵐ x ∂B.dS, tripleU (B.ν x) = tripleZ (B.ν x) ∨ tripleU (B.ν x) = -tripleZ (B.ν x) := by
  have hbody := isConvexBody_pairBody hK
  have hfront : ∀ᵐ x ∂B.dS, x ∈ frontier (pairBody K) := by
    rw [ae_iff]; exact B.supportFrontier
  filter_upwards [hfront, B.aeRegular] with x hx_front hreg
  have hx_mem : x ∈ pairBody K := by
    rw [hbody.1.isClosed.frontier_eq] at hx_front
    exact hx_front.1
  have hx_not_int : x ∉ interior (pairBody K) := by
    rw [hbody.1.isClosed.frontier_eq] at hx_front
    exact hx_front.2
  -- Either `coordJoin (tripleY x) (tripleU x + tripleZ x) ∉ interior (coordSplit d k ⁻¹' K)`
  -- or `coordJoin (tripleY x) (tripleU x - tripleZ x) ∉ interior (coordSplit d k ⁻¹' K)`:
  have hnot_both : coordJoin (tripleY x) (tripleU x + tripleZ x) ∉ interior (coordSplit d k ⁻¹' K) ∨
      coordJoin (tripleY x) (tripleU x - tripleZ x) ∉ interior (coordSplit d k ⁻¹' K) := by
    by_contra hboth
    push Not at hboth
    let fP : Vec ((d + k) + k) → Vec (d + k) := fun w => coordJoin (tripleY w) (tripleU w + tripleZ w)
    let fM : Vec ((d + k) + k) → Vec (d + k) := fun w => coordJoin (tripleY w) (tripleU w - tripleZ w)
    have hcontP : Continuous fP :=
      (continuous_coordJoin d k).comp ((continuous_tripleY d k).prodMk ((continuous_tripleU d k).add (continuous_tripleZ d k)))
    have hcontM : Continuous fM :=
      (continuous_coordJoin d k).comp ((continuous_tripleY d k).prodMk ((continuous_tripleU d k).sub (continuous_tripleZ d k)))
    have hsub : fP ⁻¹' interior (coordSplit d k ⁻¹' K) ∩ fM ⁻¹' interior (coordSplit d k ⁻¹' K) ⊆
        pairBody K := by
      intro w ⟨hwP, hwM⟩
      have h1 := interior_subset hwP
      have h2 := interior_subset hwM
      simp only [Set.mem_preimage, fP, fM, coordSplit_coordJoin] at h1 h2
      exact ⟨h1, h2⟩
    exact hx_not_int (mem_interior.mpr ⟨_, hsub,
      (isOpen_interior.preimage hcontP).inter (isOpen_interior.preimage hcontM), hboth⟩)
  -- Helper to normalize a nonzero vector and conclude via `hreg`:
  have hnorm_pos : ∀ w : Vec ((d + k) + k), w ≠ 0 → 0 < euclidNorm w := fun w hw => by
    apply Real.sqrt_pos.mpr
    have hex : ∃ i, w i ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg (w j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hnorm_smul : ∀ (w : Vec ((d + k) + k)) (hw : w ≠ 0),
      euclidNorm ((euclidNorm w)⁻¹ • w) = 1 := fun w hw => by
    have hp := hnorm_pos w hw
    have hsum : euclidNormSq ((euclidNorm w)⁻¹ • w) = ((euclidNorm w)⁻¹) ^ 2 * euclidNormSq w := by
      simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change Real.sqrt (euclidNormSq ((euclidNorm w)⁻¹ • w)) = 1
    rw [hsum, ← euclidNorm_sq w, inv_pow, inv_mul_cancel₀ (pow_pos hp 2).ne', Real.sqrt_one]
  rcases hnot_both with hP | hM
  · obtain ⟨v, hv_ne, _, hv_le⟩ := exists_supporting_vec_of_not_mem_interior hK hP
    let α := (coordSplit d k v).1
    let β := (coordSplit d k v).2
    let u_raw : Vec ((d + k) + k) := tripleJoin α β β
    have hu_ne : u_raw ≠ 0 := by
      intro h0
      apply hv_ne
      have hα : α = 0 := by have := congrArg tripleY h0; simpa [u_raw] using this
      have hβ : β = 0 := by have := congrArg tripleU h0; simpa [u_raw] using this
      rw [← coordJoin_coordSplit v]
      change coordJoin α β = 0
      rw [hα, hβ, coordJoin_zero]
    have hu_supp : ∀ w ∈ pairBody K, dot u_raw w ≤ dot u_raw x := by
      intro w hw
      have hdot_eq : ∀ q : Vec ((d + k) + k),
          dot u_raw q = dot v (coordJoin (tripleY q) (tripleU q + tripleZ q)) := fun q => by
        conv_rhs => rw [← coordJoin_coordSplit v]
        change dot (tripleJoin α β β) q = dot (coordJoin α β) (coordJoin (tripleY q) (tripleU q + tripleZ q))
        rw [dot_triple, tripleY_join, tripleU_join, tripleZ_join, dot_coordJoin,
          dot_comm β (tripleU q + tripleZ q), dot_add_left, dot_comm (tripleU q) β,
          dot_comm (tripleZ q) β]
        ring
      rw [hdot_eq w, hdot_eq x]
      exact hv_le _ (by simpa [Set.mem_preimage, coordSplit_coordJoin] using hw.1)
    let u := (euclidNorm u_raw)⁻¹ • u_raw
    have hu_eq : u = B.ν x := hreg u (hnorm_smul u_raw hu_ne) fun w hw => by
      dsimp [u]; rw [dot_smul_left, dot_smul_left]
      exact mul_le_mul_of_nonneg_left (hu_supp w hw) (inv_pos.mpr (hnorm_pos u_raw hu_ne)).le
    left
    rw [← hu_eq]
    simp [u, u_raw]
  · obtain ⟨v, hv_ne, _, hv_le⟩ := exists_supporting_vec_of_not_mem_interior hK hM
    let α := (coordSplit d k v).1
    let β := (coordSplit d k v).2
    let u_raw : Vec ((d + k) + k) := tripleJoin α β (-β)
    have hu_ne : u_raw ≠ 0 := by
      intro h0
      apply hv_ne
      have hα : α = 0 := by have := congrArg tripleY h0; simpa [u_raw] using this
      have hβ : β = 0 := by have := congrArg tripleU h0; simpa [u_raw] using this
      rw [← coordJoin_coordSplit v]
      change coordJoin α β = 0
      rw [hα, hβ, coordJoin_zero]
    have hu_supp : ∀ w ∈ pairBody K, dot u_raw w ≤ dot u_raw x := by
      intro w hw
      have hdot_eq : ∀ q : Vec ((d + k) + k),
          dot u_raw q = dot v (coordJoin (tripleY q) (tripleU q - tripleZ q)) := fun q => by
        conv_rhs => rw [← coordJoin_coordSplit v]
        change dot (tripleJoin α β (-β)) q = dot (coordJoin α β) (coordJoin (tripleY q) (tripleU q - tripleZ q))
        rw [dot_triple, tripleY_join, tripleU_join, tripleZ_join, dot_coordJoin,
          dot_comm β (tripleU q - tripleZ q), dot_sub_left, dot_comm (tripleU q) β,
          dot_comm (tripleZ q) β]
        have hneg : dot (-β) (tripleZ q) = -dot β (tripleZ q) := by
          simp [dot, Finset.sum_neg_distrib]
        rw [hneg]; ring
      rw [hdot_eq w, hdot_eq x]
      exact hv_le _ (by simpa [Set.mem_preimage, coordSplit_coordJoin] using hw.2)
    let u := (euclidNorm u_raw)⁻¹ • u_raw
    have hu_eq : u = B.ν x := hreg u (hnorm_smul u_raw hu_ne) fun w hw => by
      dsimp [u]; rw [dot_smul_left, dot_smul_left]
      exact mul_le_mul_of_nonneg_left (hu_supp w hw) (inv_pos.mpr (hnorm_pos u_raw hu_ne)).le
    right
    rw [← hu_eq]
    simp [u, u_raw]

/-- Reflection in `z`: `(y, u, z) ↦ (y, u, -z)` as an orthogonal linear equivalence. -/
def zReflectEquiv (d k : ℕ) : Vec ((d + k) + k) ≃ₗ[ℝ] Vec ((d + k) + k) where
  toFun x := tripleJoin (tripleY x) (tripleU x) (-tripleZ x)
  invFun x := tripleJoin (tripleY x) (tripleU x) (-tripleZ x)
  map_add' x y := by
    rw [tripleY_add, tripleU_add, tripleZ_add, neg_add]
    unfold tripleJoin
    rw [coordJoin_add, coordJoin_add]
  map_smul' c x := by
    rw [tripleY_smul, tripleU_smul, tripleZ_smul, ← smul_neg]
    unfold tripleJoin
    rw [coordJoin_smul, coordJoin_smul]
    rfl
  left_inv x := by simp [tripleJoin_eta]
  right_inv x := by simp [tripleJoin_eta]

theorem abs_det_zReflectEquiv (d k : ℕ) :
    |(zReflectEquiv d k : Vec ((d + k) + k) →ₗ[ℝ] Vec ((d + k) + k)).det| = 1 := by
  have hsq : (zReflectEquiv d k : Vec ((d + k) + k) →ₗ[ℝ] Vec ((d + k) + k)).comp
      (zReflectEquiv d k : Vec ((d + k) + k) →ₗ[ℝ] Vec ((d + k) + k)) = LinearMap.id :=
    LinearMap.ext fun x => (zReflectEquiv d k).left_inv x
  have hdet_sq : (zReflectEquiv d k : Vec ((d + k) + k) →ₗ[ℝ] Vec ((d + k) + k)).det ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hsq, LinearMap.det_id]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hdet_sq, one_pow])

/-- `pairDensity` is invariant under `z`-reflection, hence `mean ρ` has zero `z`-part and
`cov ρ` has zero `(yu, z)` and `(z, yu)` cross-covariances! -/
theorem pairDensity_z_symm {d k : ℕ} {K : Set (Vec d × Vec k)}
    (_hK : IsConvexBody (coordSplit d k ⁻¹' K))
    {b : Vec d} {Z_B : ℝ} {pB : Vec d → ℝ} (_hpB : IsBaseTilt (baseProj K) b Z_B pB) :
    let M₂ := fiberMoment K pB 2
    let ρ := pairDensity K b Z_B M₂
    (tripleZ (LogConcaveEntropy278.Affine.mean ρ) = 0) ∧
    (∀ (i : Fin (d + k)) (j : Fin k),
      LogConcaveEntropy278.Affine.cov ρ (Fin.castAdd k i) (Fin.natAdd (d + k) j) = 0 ∧
      LogConcaveEntropy278.Affine.cov ρ (Fin.natAdd (d + k) j) (Fin.castAdd k i) = 0) := by
  intro M₂ ρ
  have hinv : ∀ x, ρ (zReflectEquiv d k x) = ρ x := by
    classical
    intro x
    have hmem_iff : zReflectEquiv d k x ∈ pairBody K ↔ x ∈ pairBody K := by
      simp only [pairBody, Set.mem_ofPred_eq, zReflectEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, tripleY_join, tripleU_join, tripleZ_join, sub_neg_eq_add, ← sub_eq_add_neg,
        and_comm]
    have hdot : dot (tripleJoin b 0 0) (zReflectEquiv d k x) = dot (tripleJoin b 0 0) x := by
      rw [dot_triple, dot_triple]
      simp [zReflectEquiv, dot]
    unfold ρ pairDensity
    by_cases hx : x ∈ pairBody K
    · rw [ite_eq_left_iff.mpr (fun h => absurd (hmem_iff.mpr hx) h),
        ite_eq_left_iff.mpr (fun h => absurd hx h)]
      unfold tiltedExt quadForm
      simp only [Matrix.zero_mulVec]
      rw [show dot (zReflectEquiv d k x) 0 = 0 by simp [dot],
        show dot x 0 = 0 by simp [dot], hdot]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hmem_iff.mp h) hx),
        ite_eq_right_iff.mpr (fun h => absurd h hx)]
  have htr_id : ∀ f : Vec ((d + k) + k) → ℝ,
      (∫ x, f (zReflectEquiv d k x)) = ∫ x, f x := fun f => by
    have h := LogConcaveEntropy278.Affine.integral_transform (zReflectEquiv d k) 0 f
    have hfn : LogConcaveEntropy278.Affine.transform (zReflectEquiv d k) 0 f =
        fun x => f (zReflectEquiv d k x) := by
      funext x
      simp only [LogConcaveEntropy278.Affine.transform, sub_zero, abs_det_zReflectEquiv, div_one]
      rfl
    rwa [hfn] at h
  have hcoord_z : ∀ (w : Vec ((d + k) + k)) (j : Fin k),
      w (Fin.natAdd (d + k) j) = tripleZ w j := fun w j => by
    conv_lhs => rw [← tripleJoin_eta w]
    simp [tripleJoin, coordJoin]
  have hcoord_yu : ∀ (w : Vec ((d + k) + k)) (i : Fin (d + k)),
      (zReflectEquiv d k w) (Fin.castAdd k i) = w (Fin.castAdd k i) := fun w i => by
    conv_rhs => rw [← tripleJoin_eta w]
    simp [zReflectEquiv, tripleJoin, coordJoin]
  have hmean_z : tripleZ (LogConcaveEntropy278.Affine.mean ρ) = 0 := by
    ext j
    rw [← hcoord_z (LogConcaveEntropy278.Affine.mean ρ) j]
    change (∫ x, x (Fin.natAdd (d + k) j) * ρ x) = 0
    have hneg : (∫ x, x (Fin.natAdd (d + k) j) * ρ x) =
        -(∫ x, x (Fin.natAdd (d + k) j) * ρ x) := by
      conv_lhs => rw [← htr_id (fun x => x (Fin.natAdd (d + k) j) * ρ x)]
      rw [← integral_neg]
      congr 1; funext x
      rw [hinv x, hcoord_z (zReflectEquiv d k x) j]
      have hz : tripleZ (zReflectEquiv d k x) j = -x (Fin.natAdd (d + k) j) := by
        rw [hcoord_z x j]; simp [zReflectEquiv]
      rw [hz]; ring
    linarith
  refine ⟨hmean_z, fun i j => ?_⟩
  have hmz_j : LogConcaveEntropy278.Affine.mean ρ (Fin.natAdd (d + k) j) = 0 := by
    rw [hcoord_z (LogConcaveEntropy278.Affine.mean ρ) j, hmean_z]; rfl
  have hcross : LogConcaveEntropy278.Affine.cov ρ (Fin.castAdd k i) (Fin.natAdd (d + k) j) = 0 := by
    simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, Pi.sub_apply, hmz_j, sub_zero]
    have hneg : (∫ x, (x (Fin.castAdd k i) - LogConcaveEntropy278.Affine.mean ρ (Fin.castAdd k i)) *
          x (Fin.natAdd (d + k) j) * ρ x) =
        -(∫ x, (x (Fin.castAdd k i) - LogConcaveEntropy278.Affine.mean ρ (Fin.castAdd k i)) *
          x (Fin.natAdd (d + k) j) * ρ x) := by
      conv_lhs => rw [← htr_id (fun x =>
        (x (Fin.castAdd k i) - LogConcaveEntropy278.Affine.mean ρ (Fin.castAdd k i)) *
          x (Fin.natAdd (d + k) j) * ρ x)]
      rw [← integral_neg]
      congr 1; funext x
      rw [hinv x, hcoord_yu x i, hcoord_z (zReflectEquiv d k x) j]
      have hz : tripleZ (zReflectEquiv d k x) j = -x (Fin.natAdd (d + k) j) := by
        rw [hcoord_z x j]; simp [zReflectEquiv]
      rw [hz]; ring
    linarith
  refine ⟨hcross, ?_⟩
  rw [← hcross]
  simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply]
  congr 1; funext x; ring

/-- The linear matrix `M_of_T T` on `Vec ((d + k) + k)` mapping `(y, u, z) ↦ (0, T z, 0)`. -/
def pairFieldMat {d k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin ((d + k) + k)) (Fin ((d + k) + k)) ℝ :=
  Matrix.of fun i j =>
    Fin.addCases
      (fun i₁ => Fin.addCases (fun _ => 0)
        (fun iu => Fin.addCases (fun _ => 0) (fun jz => T iu jz) j) i₁)
      (fun _ => 0) i

theorem pairFieldMat_mulVec {d k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) (x : Vec ((d + k) + k)) :
    (pairFieldMat T).mulVec x = tripleJoin 0 (T.mulVec (tripleZ x)) 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, pairFieldMat, Matrix.of_apply]
  refine Fin.addCases ?_ ?_ i
  · intro i₁
    refine Fin.addCases ?_ ?_ i₁
    · intro iy; simp [tripleJoin, coordJoin]
    · intro iu
      simp only [Fin.addCases_left, Fin.addCases_right, tripleJoin, coordJoin, Fin.append_left,
        Fin.append_right]
      rw [Fin.sum_univ_add (f := fun j => Fin.addCases (fun _ => (0 : ℝ)) (fun jz => T iu jz) j * x j)]
      simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun jz _ => ?_
      have hz : x (Fin.natAdd (d + k) jz) = tripleZ x jz := by
        conv_lhs => rw [← tripleJoin_eta x]
        simp [tripleJoin, coordJoin]
      rw [hz]
  · intro iz; simp [tripleJoin, coordJoin]

/-- Reindexing commutes with matrix inversion. -/
private theorem submatrix_inv_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℝ) (hM : M.det ≠ 0) :
    (M.submatrix e e)⁻¹ = (M⁻¹).submatrix e e := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [Equiv.sum_comp e (fun b => M (e i) b * M⁻¹ b (e j))]
  have hmul : (M * M⁻¹) (e i) (e j) = (1 : Matrix β β ℝ) (e i) (e j) := by
    rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)]
  simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hmul

/-- **Trace bound `(4.3)`**: for `A = schur of (Y₀, U)` and `B₀ = cov Z₀` under `ρ`,
`tr(A B₀⁻¹) ≤ 93 * (d + 2k)`. -/
theorem pair_trace_bound
    (hthm31 : ∀ (inp : PublishedInputs) {n : ℕ} (hn : 1 ≤ n)
      {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
      (hρ : IsTiltedBodyDensity K P b Z ρ) (M : Matrix (Fin n) (Fin n) ℝ),
      let B := inp.boundary.data hn hρ.body
      let a := LogConcaveEntropy278.Affine.mean ρ
      let C := LogConcaveEntropy278.Affine.cov ρ
      (∫ x, (dot (B.ν x) (M.mulVec (x - a))) ^ 2 / dot (B.ν x) (x - a) *
          tiltedExt P b Z x ∂B.dS) ≤
        93 * frobNormSq ((CFC.sqrt C)⁻¹ * M * CFC.sqrt C))
    (inp : PublishedInputs) {d k : ℕ} (hk : 1 ≤ k) {K : Set (Vec d × Vec k)}
    (hK : IsConvexBody (coordSplit d k ⁻¹' K))
    {b : Vec d} {Z_B : ℝ} {pB : Vec d → ℝ} (hpB : IsBaseTilt (baseProj K) b Z_B pB) :
    let M₂ := fiberMoment K pB 2
    let ρ := pairDensity K b Z_B M₂
    let C := LogConcaveEntropy278.Affine.cov ρ
    let C_YU : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℝ :=
      C.submatrix (Fin.castAdd k ∘ finSumFinEquiv) (Fin.castAdd k ∘ finSumFinEquiv)
    let A : Matrix (Fin k) (Fin k) ℝ :=
      C_YU.toBlocks₂₂ - C_YU.toBlocks₂₁ * C_YU.toBlocks₁₁⁻¹ * C_YU.toBlocks₁₂
    let B₀ : Matrix (Fin k) (Fin k) ℝ := C.submatrix (Fin.natAdd (d + k)) (Fin.natAdd (d + k))
    A.PosDef ∧ B₀.PosDef ∧ (A * B₀⁻¹).trace ≤ 93 * ((d + k + k : ℕ) : ℝ) := by
  intro M₂ ρ C C_YU A B₀
  have hN : 1 ≤ (d + k) + k := by omega
  have hρ := isTiltedBodyDensity_pairDensity hK hpB
  have hlog := isTiltedBodyDensity_logConcave hρ
  have hC_pd : C.PosDef := hlog.positive_covariance
  have hsymm := pairDensity_z_symm hK hpB
  -- Block decomposition of `C`: `C.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks C₁₁ 0 0 B₀`
  let eN : Fin (d + k) ⊕ Fin k ≃ Fin ((d + k) + k) := finSumFinEquiv
  let C_blk : Matrix (Fin (d + k) ⊕ Fin k) (Fin (d + k) ⊕ Fin k) ℝ := C.submatrix eN eN
  let C₁₁ : Matrix (Fin (d + k)) (Fin (d + k)) ℝ := C.submatrix (Fin.castAdd k) (Fin.castAdd k)
  have hC_blk_pd : C_blk.PosDef := hC_pd.submatrix eN.injective
  have hC_blk_eq : C_blk = Matrix.fromBlocks C₁₁ 0 0 B₀ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [C_blk, C₁₁, eN, finSumFinEquiv]
    · simp only [C_blk, eN, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact (hsymm.2 i j).1
    · simp only [C_blk, eN, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact (hsymm.2 j i).2
    · simp [C_blk, B₀, eN, finSumFinEquiv]
  have hC₁₁_pd : C₁₁.PosDef := hC_pd.submatrix (Fin.castAdd_injective (d + k) k)
  have hB₀_pd : B₀.PosDef := hC_pd.submatrix (Fin.natAdd_injective k (d + k))
  have hC_YU_pd : C_YU.PosDef :=
    hC₁₁_pd.submatrix (finSumFinEquiv (m := d) (n := k)).injective
  obtain ⟨_, _, hA_pd, hCYU_inv22, _⟩ := posDef_schur_properties hC_YU_pd
  refine ⟨hA_pd, hB₀_pd, ?_⟩
  -- Identify the `(u, u)` block of `C⁻¹` with `A⁻¹`:
  have hCinv_uu : (C⁻¹).submatrix (Fin.castAdd k ∘ Fin.natAdd d) (Fin.castAdd k ∘ Fin.natAdd d) = A⁻¹ := by
    have h1 : C_blk⁻¹ = Matrix.fromBlocks C₁₁⁻¹ 0 0 B₀⁻¹ := by
      rw [hC_blk_eq]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.fromBlocks_multiply]
      simp [posDef_mul_inv hC₁₁_pd, posDef_mul_inv hB₀_pd, Matrix.fromBlocks_one]
    have h2 : (C⁻¹).submatrix (Fin.castAdd k) (Fin.castAdd k) = C₁₁⁻¹ := by
      have hsub := submatrix_inv_equiv eN C hC_pd.det_pos.ne'
      rw [h1] at hsub
      ext i j
      have := congrFun (congrFun hsub (.inl i)) (.inl j)
      simpa [eN, finSumFinEquiv] using this.symm
    have h3 : (C₁₁⁻¹).submatrix finSumFinEquiv finSumFinEquiv = C_YU⁻¹ := by
      exact (submatrix_inv_equiv (finSumFinEquiv (m := d) (n := k)) C₁₁ hC₁₁_pd.det_pos.ne').symm
    ext i j
    have hij := congrFun (congrFun hCYU_inv22 i) j
    rw [← h3] at hij
    change C⁻¹ (Fin.castAdd k (Fin.natAdd d i)) (Fin.castAdd k (Fin.natAdd d j)) = A⁻¹ i j
    have hlhs : ((C₁₁⁻¹).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ i j =
        C⁻¹ (Fin.castAdd k (Fin.natAdd d i)) (Fin.castAdd k (Fin.natAdd d j)) := by
      simp [Matrix.toBlocks₂₂, ← h2]
    rw [← hlhs]
    exact hij
  -- For any `T : Matrix (Fin k) (Fin k) ℝ`, compute `frobNormSq` term for `M = pairFieldMat T`:
  have hfrob_eq : ∀ T : Matrix (Fin k) (Fin k) ℝ,
      frobNormSq ((CFC.sqrt C)⁻¹ * pairFieldMat T * CFC.sqrt C) =
        (A⁻¹ * T * B₀ * T.transpose).trace := by
    intro T
    rw [frobNormSq_conj_sqrt hC_pd]
    -- Expand `((C⁻¹ * M) * (C * Mᵀ)).trace`:
    have hMCM : pairFieldMat T * C * (pairFieldMat T).transpose =
        Matrix.of fun i j =>
          Fin.addCases
            (fun i₁ => Fin.addCases (fun _ => 0)
              (fun iu => Fin.addCases
                (fun j₁ => Fin.addCases (fun _ => 0) (fun ju => (T * B₀ * T.transpose) iu ju) j₁)
                (fun _ => 0) j) i₁)
            (fun _ => 0) i := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, pairFieldMat, Matrix.of_apply]
      refine Fin.addCases ?_ ?_ i
      · intro i₁
        refine Fin.addCases ?_ ?_ i₁
        · intro iy; simp
        · intro iu
          refine Fin.addCases ?_ ?_ j
          · intro j₁
            refine Fin.addCases ?_ ?_ j₁
            · intro jy; simp
            · intro ju
              simp only [Fin.addCases_left, Fin.addCases_right]
              rw [Fin.sum_univ_add (f := fun x =>
                (∑ x_1, Fin.addCases (fun _ => (0 : ℝ)) (fun jz => T iu jz) x_1 * C x_1 x) *
                  Fin.addCases (fun _ => (0 : ℝ)) (fun jz => T ju jz) x)]
              simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero,
                zero_add]
              refine Finset.sum_congr rfl fun jz _ => ?_
              congr 1
              rw [Fin.sum_univ_add (f := fun x_1 =>
                Fin.addCases (fun _ => (0 : ℝ)) (fun jz' => T iu jz') x_1 * C x_1 (Fin.natAdd (d + k) jz))]
              simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
                zero_add, B₀, Matrix.submatrix_apply]
          · intro jz; simp
      · intro iz; simp
    rw [Matrix.mul_assoc C⁻¹ (pairFieldMat T) C, Matrix.mul_assoc C⁻¹ (pairFieldMat T * C), hMCM]
    have hrhs_eq : (A⁻¹ * T * B₀ * T.transpose).trace =
        (A⁻¹ * (T * B₀ * T.transpose)).trace := by
      simp only [Matrix.mul_assoc]
    rw [hrhs_eq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    have hlast : (∑ x : Fin k, ∑ x_1 : Fin ((d + k) + k),
        C⁻¹ (Fin.natAdd (d + k) x) x_1 *
          Fin.addCases (fun i₁ => Fin.addCases (fun _ => (0 : ℝ)) (fun _ => 0) i₁) (fun _ => 0) x_1) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x_1 _ => ?_
      refine Fin.addCases (fun i₁ => Fin.addCases (fun _ => by simp) (fun _ => by simp) i₁)
        (fun _ => by simp) x_1
    rw [hlast, add_zero, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    have hfirst : (∑ x : Fin d, ∑ x_1 : Fin ((d + k) + k),
        C⁻¹ (Fin.castAdd k (Fin.castAdd k x)) x_1 *
          Fin.addCases (fun i₁ => Fin.addCases (fun _ => (0 : ℝ)) (fun _ => 0) i₁) (fun _ => 0) x_1) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x_1 _ => ?_
      refine Fin.addCases (fun i₁ => Fin.addCases (fun _ => by simp) (fun _ => by simp) i₁)
        (fun _ => by simp) x_1
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun iu _ => ?_
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun ju _ => ?_
    have hinv_entry : C⁻¹ (Fin.castAdd k (Fin.natAdd d iu)) (Fin.castAdd k (Fin.natAdd d ju)) =
        A⁻¹ iu ju := by
      have := congrFun (congrFun hCinv_uu iu) ju
      simpa using this
    rw [hinv_entry]
  -- Now set up boundary data `B`, mean `a`, and the two divergence theorem integrals:
  set B := inp.boundary.data hN hρ.body
  set a := LogConcaveEntropy278.Affine.mean ρ
  set Z_ρ := Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂
  set b_ρ := tripleJoin b 0 0
  have ha_int : a ∈ interior (pairBody K) := mean_mem_interior_of_tilted hρ
  obtain ⟨r₀, hr₀, hball_a⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha_int)
  -- `B.dS`-a.e., `dot (B.ν x) (x - a) ≥ (r₀ / 2) > 0`:
  have hdenom_ge : ∀ᵐ x ∂B.dS, r₀ / 2 ≤ dot (B.ν x) (x - a) := by
    filter_upwards [B.aeUnit, B.aeSupporting] with x hunit hsupp
    have hnorm_le : ‖(r₀ / 2) • B.ν x‖ ≤ r₀ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (half_pos hr₀).le]
      have hnu_le : ‖B.ν x‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hsq : (B.ν x i) ^ 2 ≤ euclidNormSq (B.ν x) :=
          Finset.single_le_sum (fun j _ => sq_nonneg (B.ν x j)) (Finset.mem_univ i)
        rw [← euclidNorm_sq (B.ν x), hunit, one_pow] at hsq
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
      nlinarith
    have hmem : a + (r₀ / 2) • B.ν x ∈ pairBody K := by
      apply hball_a
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt hnorm_le (half_lt_self hr₀)
    have hs := hsupp _ hmem
    rw [dot_comm, dot_add_left, dot_smul_left, dot_comm a, dot_self, ← euclidNorm_sq,
      hunit, one_pow, mul_one] at hs
    rw [dot_comm, dot_sub_left, dot_comm x, dot_comm a]
    linarith
  -- Divergence identity 1: `∫ x, dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x ∂B.dS = d + k + k`:
  have hdiv1 : (∫ x, dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x ∂B.dS) =
      ((d + k + k : ℕ) : ℝ) := by
    let F₁ : Vec ((d + k) + k) → Vec ((d + k) + k) :=
      fun x => tiltedExt 0 b_ρ Z_ρ x • (x - a)
    have hF₁_cd : ContDiffOn ℝ 1 F₁ Set.univ := by
      have hc : ContDiff ℝ 1 F₁ := by
        unfold F₁ tiltedExt quadForm dot Matrix.mulVec dotProduct
        fun_prop
      exact hc.contDiffOn
    have hdiv := B.divTheorem Set.univ F₁ isOpen_univ (Set.subset_univ _) hF₁_cd
    have hlhs : (∫ x, dot (B.ν x) (F₁ x) ∂B.dS) =
        ∫ x, dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x ∂B.dS := by
      congr 1; funext x; dsimp [F₁]; rw [dot_smul_right, mul_comm]
    rw [hlhs] at hdiv
    rw [hdiv]
    -- Compute partial derivatives `fderiv ℝ (fun z => F₁ z i) x (Pi.single i 1)`:
    have hpart : ∀ x i, fderiv ℝ (fun z => F₁ z i) x (Pi.single i 1) =
        tiltedExt 0 b_ρ Z_ρ x * (1 - b_ρ i * (x i - a i)) := by
      intro x i
      have htilted_eq : ∀ z, tiltedExt 0 b_ρ Z_ρ z = Z_ρ⁻¹ * Real.exp (-dot b_ρ z) := fun z => by
        unfold tiltedExt quadForm; simp [dot]
      have hdot_d : HasFDerivAt (fun z : Vec ((d + k) + k) => -dot b_ρ z)
          (-(∑ j : Fin ((d + k) + k),
            b_ρ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j)) x := by
        have h1 : HasFDerivAt (fun z : Vec ((d + k) + k) => ∑ j, b_ρ j * z j)
            (∑ j : Fin ((d + k) + k),
              b_ρ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j) x :=
          HasFDerivAt.fun_sum fun j _ =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j).hasFDerivAt.const_mul (b_ρ j)
        exact h1.neg
      have he_d : HasFDerivAt (fun z => tiltedExt 0 b_ρ Z_ρ z)
          ((tiltedExt 0 b_ρ Z_ρ x) •
            (-(∑ j : Fin ((d + k) + k),
              b_ρ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j))) x := by
        have h2 := (hdot_d.exp.const_mul Z_ρ⁻¹).congr_of_eventuallyEq
          (.of_forall fun z => htilted_eq z)
        have hsmul : (Z_ρ⁻¹ • Real.exp (-dot b_ρ x) •
            (-(∑ j : Fin ((d + k) + k),
              b_ρ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j))) =
            (tiltedExt 0 b_ρ Z_ρ x) •
            (-(∑ j : Fin ((d + k) + k),
              b_ρ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j)) := by
          rw [smul_smul, ← htilted_eq x]
        rwa [hsmul] at h2
      have hxi_d : HasFDerivAt (fun z : Vec ((d + k) + k) => z i - a i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) i).hasFDerivAt.sub_const (a i)
      have hmul_d := he_d.mul hxi_d
      have hF₁i : (fun z => F₁ z i) = (fun z => tiltedExt 0 b_ρ Z_ρ z) * (fun z => z i - a i) := by
        funext z; simp [F₁]
      rw [hF₁i, hmul_d.fderiv]
      simp [Pi.single_apply, Finset.sum_ite_eq']
      ring
    simp_rw [hpart]
    have hsum_fn : ∀ x, (∑ i : Fin ((d + k) + k), tiltedExt 0 b_ρ Z_ρ x * (1 - b_ρ i * (x i - a i))) =
        (((d + k) + k : ℕ) : ℝ) * tiltedExt 0 b_ρ Z_ρ x -
          ∑ i : Fin ((d + k) + k), b_ρ i * ((x - a) i * tiltedExt 0 b_ρ Z_ρ x) := fun x => by
      have h1 : ∀ i, tiltedExt 0 b_ρ Z_ρ x * (1 - b_ρ i * (x i - a i)) =
          tiltedExt 0 b_ρ Z_ρ x - b_ρ i * ((x - a) i * tiltedExt 0 b_ρ Z_ρ x) := fun i => by
        simp only [Pi.sub_apply]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hsum_fn]
    -- Convert `∫ x in pairBody K, ... tiltedExt x` to `∫ x, ... ρ x`:
    have hset_eq : (∫ x in pairBody K,
        (((d + k) + k : ℕ) : ℝ) * tiltedExt 0 b_ρ Z_ρ x -
          ∑ i : Fin ((d + k) + k), b_ρ i * ((x - a) i * tiltedExt 0 b_ρ Z_ρ x)) =
        ∫ x, (((d + k) + k : ℕ) : ℝ) * ρ x -
          ∑ i : Fin ((d + k) + k), b_ρ i * ((x - a) i * ρ x) := by
      rw [← integral_indicator hρ.body.1.isClosed.measurableSet]
      congr 1; funext x
      by_cases hx : x ∈ pairBody K
      · have hon : ρ x = tiltedExt 0 b_ρ Z_ρ x := hρ.onBody x hx
        rw [Set.indicator_of_mem hx, hon]
      · have hoff : ρ x = 0 := hρ.offBody x hx
        rw [Set.indicator_of_notMem hx, hoff]; simp
    rw [hset_eq]
    have hlaw := hlog.law
    have hmom := hlog.moments
    have hint1 : Integrable (fun x => (((d + k) + k : ℕ) : ℝ) * ρ x) volume :=
      hlaw.integrable.const_mul _
    have hint2 : Integrable (fun x => ∑ i : Fin ((d + k) + k), b_ρ i * ((x - a) i * ρ x)) volume :=
      integrable_finsetSum _ fun i _ =>
        (LogConcaveEntropy278.Affine.integrable_centered_coord hlaw hmom i).const_mul _
    rw [integral_sub hint1 hint2, integral_const_mul, hlaw.mass, mul_one,
      integral_finsetSum _ fun i _ =>
        (LogConcaveEntropy278.Affine.integrable_centered_coord hlaw hmom i).const_mul _]
    have hzero : (∑ i : Fin ((d + k) + k), ∫ x, b_ρ i * ((x - a) i * ρ x)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [integral_const_mul, LogConcaveEntropy278.Affine.integral_centered_coord hlaw hmom i,
          mul_zero]
    rw [hzero, sub_zero]
  -- Now choose `T := A * B₀⁻¹` and apply Divergence identity 2 + Cauchy–Schwarz + `hthm31`!
  set T : Matrix (Fin k) (Fin k) ℝ := A * B₀⁻¹
  -- Divergence identity 2: `∫ x, dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x)) * tiltedExt x ∂B.dS = T.trace`
  have hdiv2 : (∫ x, dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x)) *
      tiltedExt 0 b_ρ Z_ρ x ∂B.dS) = T.trace := by
    let F₂ : Vec ((d + k) + k) → Vec ((d + k) + k) :=
      fun x => tiltedExt 0 b_ρ Z_ρ x • tripleJoin 0 0 (T.mulVec (tripleZ x))
    have hF₂_cd : ContDiffOn ℝ 1 F₂ Set.univ := by
      have hc : ContDiff ℝ 1 F₂ := by
        have hc1 : ContDiff ℝ 1 (tiltedExt 0 b_ρ Z_ρ) := by
          unfold tiltedExt quadForm dot Matrix.mulVec dotProduct; fun_prop
        have hc2 : ContDiff ℝ 1 (fun x : Vec ((d + k) + k) =>
            tripleJoin (0 : Vec d) (0 : Vec k) (T.mulVec (tripleZ x))) := by
          refine contDiff_pi.mpr fun i => ?_
          refine Fin.addCases ?_ ?_ i
          · intro i₁
            refine Fin.addCases ?_ ?_ i₁
            · intro iy
              simp only [tripleJoin, coordJoin, Fin.append_left, Pi.zero_apply]; exact contDiff_const
            · intro iu
              simp only [tripleJoin, coordJoin, Fin.append_left, Fin.append_right, Pi.zero_apply]
              exact contDiff_const
          · intro iz
            simp only [tripleJoin, coordJoin, Fin.append_right, Matrix.mulVec, dotProduct]
            have hzeq : (fun x : Vec ((d + k) + k) => ∑ j : Fin k, T iz j * tripleZ x j) =
                fun x => ∑ j : Fin k, T iz j * x (Fin.natAdd (d + k) j) := by
              funext x; refine Finset.sum_congr rfl fun j _ => ?_
              have hz : x (Fin.natAdd (d + k) j) = tripleZ x j := by
                conv_lhs => rw [← tripleJoin_eta x]; simp [tripleJoin, coordJoin]
              rw [hz]
            rw [hzeq]; fun_prop
        exact hc1.smul hc2
      exact hc.contDiffOn
    have hdiv := B.divTheorem Set.univ F₂ isOpen_univ (Set.subset_univ _) hF₂_cd
    have hlhs : (∫ x, dot (B.ν x) (F₂ x) ∂B.dS) =
        ∫ x, dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x)) * tiltedExt 0 b_ρ Z_ρ x ∂B.dS := by
      congr 1; funext x
      dsimp [F₂]
      rw [dot_smul_right, dot_triple, tripleY_join, tripleU_join, tripleZ_join]
      simp [dot, mul_comm]
    rw [hlhs] at hdiv
    rw [hdiv]
    have hpart_sum : ∀ x, (∑ i : Fin ((d + k) + k), fderiv ℝ (fun z => F₂ z i) x (Pi.single i 1)) =
        T.trace * tiltedExt 0 b_ρ Z_ρ x := by
      intro x
      rw [Fin.sum_univ_add]
      have hfirst : (∑ i : Fin (d + k),
          fderiv ℝ (fun z => F₂ z (Fin.castAdd k i)) x (Pi.single (Fin.castAdd k i) 1)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hzero_fn : (fun z => F₂ z (Fin.castAdd k i)) = fun _ => 0 := by
          funext z; dsimp [F₂]
          refine Fin.addCases ?_ ?_ i <;> intro a <;> simp [tripleJoin, coordJoin]
        rw [hzero_fn, fderiv_const_apply]
        rfl
      rw [hfirst, zero_add]
      have htilted_eq : ∀ z, tiltedExt 0 b_ρ Z_ρ z = Z_ρ⁻¹ * Real.exp (-dot b_ρ z) := fun z => by
        unfold tiltedExt quadForm; simp [dot]
      have hdot_d : HasFDerivAt (fun z : Vec ((d + k) + k) => -dot b_ρ z)
          (-(∑ j : Fin ((d + k) + k),
            b_ρ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j)) x :=
        (HasFDerivAt.fun_sum fun j _ =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j).hasFDerivAt.const_mul (b_ρ j)).neg
      have he_d : HasFDerivAt (fun z => tiltedExt 0 b_ρ Z_ρ z)
          ((tiltedExt 0 b_ρ Z_ρ x) •
            (-(∑ j : Fin ((d + k) + k),
              b_ρ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j))) x := by
        have h2 := (hdot_d.exp.const_mul Z_ρ⁻¹).congr_of_eventuallyEq
          (.of_forall fun z => htilted_eq z)
        have hsmul : (Z_ρ⁻¹ • Real.exp (-dot b_ρ x) •
            (-(∑ j : Fin ((d + k) + k),
              b_ρ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j))) =
            (tiltedExt 0 b_ρ Z_ρ x) •
            (-(∑ j : Fin ((d + k) + k),
              b_ρ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ) j)) := by
          rw [smul_smul, ← htilted_eq x]
        rwa [hsmul] at h2
      have hsecond : ∀ j : Fin k,
          fderiv ℝ (fun z => F₂ z (Fin.natAdd (d + k) j)) x (Pi.single (Fin.natAdd (d + k) j) 1) =
            T j j * tiltedExt 0 b_ρ Z_ρ x := by
        intro j
        have hlin_eq : ∀ z, F₂ z (Fin.natAdd (d + k) j) =
            tiltedExt 0 b_ρ Z_ρ z * ∑ m : Fin k, T j m * z (Fin.natAdd (d + k) m) := fun z => by
          dsimp [F₂]
          simp only [tripleJoin, coordJoin, Fin.append_right, Matrix.mulVec, dotProduct]
          rfl
        have hlin_d : HasFDerivAt (fun z : Vec ((d + k) + k) =>
              ∑ m : Fin k, T j m * z (Fin.natAdd (d + k) m))
            (∑ m : Fin k,
              T j m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ)
                (Fin.natAdd (d + k) m)) x :=
          HasFDerivAt.fun_sum fun m _ =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + k) + k) => ℝ)
              (Fin.natAdd (d + k) m)).hasFDerivAt.const_mul (T j m)
        have hmul_d := (he_d.mul hlin_d).congr_of_eventuallyEq (.of_forall fun z => hlin_eq z)
        rw [hmul_d.fderiv]
        have hb_zero : b_ρ (Fin.natAdd (d + k) j) = 0 := by
          simp [b_ρ, tripleJoin, coordJoin]
        simp [Pi.single_apply, Finset.sum_ite_eq', hb_zero, Fin.natAdd_inj]
        ring
      simp_rw [hsecond, ← Finset.sum_mul]
      rfl
    simp_rw [hpart_sum]
    have hset_eq : (∫ x in pairBody K, T.trace * tiltedExt 0 b_ρ Z_ρ x) =
        ∫ x, T.trace * ρ x := by
      rw [← integral_indicator hρ.body.1.isClosed.measurableSet]
      congr 1; funext x
      by_cases hx : x ∈ pairBody K
      · have hon : ρ x = tiltedExt 0 b_ρ Z_ρ x := hρ.onBody x hx
        rw [Set.indicator_of_mem hx, hon]
      · have hoff : ρ x = 0 := hρ.offBody x hx
        rw [Set.indicator_of_notMem hx, hoff, mul_zero]
    rw [hset_eq, integral_const_mul, hρ.mass, mul_one]
  -- Apply `hthm31` to `M = pairFieldMat T`!
  have h31 := hthm31 inp hN hρ (pairFieldMat T)
  dsimp only at h31
  rw [hfrob_eq T] at h31
  -- Notice `dot (B.ν x) ((pairFieldMat T).mulVec (x - a)) = dot (tripleU (B.ν x)) (T.mulVec (tripleZ x))`:
  have hfield_eq : ∀ x, dot (B.ν x) ((pairFieldMat T).mulVec (x - a)) =
      dot (tripleU (B.ν x)) (T.mulVec (tripleZ x)) := by
    intro x
    rw [pairFieldMat_mulVec, dot_triple, tripleY_join, tripleU_join, tripleZ_join,
      tripleZ_sub, hsymm.1, sub_zero]
    simp [dot]
  -- By `pair_normal_eq_or_neg`, `(dot (tripleZ (B.ν x)) (T z)) ^ 2 = (dot (tripleU (B.ν x)) (T z)) ^ 2` a.e.:
  have hsq_ae : (fun x => (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))) ^ 2 /
        dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x) =ᵐ[B.dS]
      fun x => (dot (B.ν x) ((pairFieldMat T).mulVec (x - a))) ^ 2 /
        dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x := by
    filter_upwards [pair_normal_eq_or_neg hk hK B] with x hx
    rw [hfield_eq x]
    rcases hx with heq | hneg
    · rw [heq]
    · rw [hneg]
      have hdn : dot (-tripleZ (B.ν x)) (T.mulVec (tripleZ x)) =
          -dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x)) := by
        simp [dot, Finset.sum_neg_distrib]
      rw [hdn, neg_sq]
  -- Integrability of the three boundary integrands on compact `frontier (pairBody K)` under finite `B.dS`:
  have : IsFiniteMeasure B.dS := B.isFinite
  have hZρ_pos : 0 < Z_ρ := hρ.posZ
  have hfront_ae : ∀ᵐ x ∂B.dS, x ∈ frontier (pairBody K) := by
    rw [ae_iff]; exact B.supportFrontier
  have hcont_tilted : Continuous (tiltedExt 0 b_ρ Z_ρ) := by
    unfold tiltedExt quadForm dot Matrix.mulVec dotProduct; fun_prop
  obtain ⟨M_ext, hM_ext⟩ := hρ.body.1.exists_bound_of_continuousOn hcont_tilted.continuousOn
  obtain ⟨R_K, hR_K⟩ := hρ.body.1.isBounded.exists_norm_le
  -- Bound `dot (B.ν x) (x - a) * tiltedExt x` and `(dot (tripleZ (B.ν x)) (T z))^2 / dot (B.ν x) (x - a) * tiltedExt x`
  have hmeas_ν : Measurable B.ν := B.measNu
  have hmeas_d : Measurable (fun x => dot (B.ν x) (x - a)) := by
    unfold dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hmeas_ν).mul ((measurable_pi_apply i).sub measurable_const)
  have hmeas_n : Measurable (fun x => dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))) := by
    unfold dot Matrix.mulVec dotProduct tripleZ coordSplit LogConcaveEntropy278.split
    refine Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply _).comp hmeas_ν).mul
        (Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply _))
  have hcs_I : Integrable (fun x => dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x) B.dS := by
    refine (integrable_const ((((d + k) + k : ℕ) : ℝ) * (max R_K 0 + ‖a‖) * max M_ext 0)).mono'
      (hmeas_d.mul hcont_tilted.measurable).aestronglyMeasurable ?_
    filter_upwards [hfront_ae, B.aeUnit] with x hx hunit
    have hxK : x ∈ pairBody K := by rw [hρ.body.1.isClosed.frontier_eq] at hx; exact hx.1
    have htilted_nn : 0 ≤ tiltedExt 0 b_ρ Z_ρ x := by unfold tiltedExt; positivity
    have htilted_le : tiltedExt 0 b_ρ Z_ρ x ≤ max M_ext 0 := by
      have := hM_ext x hxK; rw [Real.norm_of_nonneg htilted_nn] at this; exact this.trans (le_max_left _ _)
    have hnu_i : ∀ i, |B.ν x i| ≤ 1 := fun i => by
      have hsq : (B.ν x i) ^ 2 ≤ euclidNormSq (B.ν x) :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← euclidNorm_sq, hunit, one_pow] at hsq
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hdot_bd : |dot (B.ν x) (x - a)| ≤ (((d + k) + k : ℕ) : ℝ) * (max R_K 0 + ‖a‖) := by
      calc |dot (B.ν x) (x - a)|
          ≤ ∑ i : Fin ((d + k) + k), |B.ν x i * (x i - a i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin ((d + k) + k), (max R_K 0 + ‖a‖) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have hx_i : |x i - a i| ≤ max R_K 0 + ‖a‖ := by
              calc |x i - a i| ≤ |x i| + |a i| := abs_sub _ _
                _ ≤ ‖x‖ + ‖a‖ := add_le_add (norm_le_pi_norm x i) (norm_le_pi_norm a i)
                _ ≤ max R_K 0 + ‖a‖ := by gcongr; exact (hR_K x hxK).trans (le_max_left _ _)
            calc |B.ν x i| * |x i - a i| ≤ 1 * (max R_K 0 + ‖a‖) :=
                  mul_le_mul (hnu_i i) hx_i (abs_nonneg _) zero_le_one
              _ = max R_K 0 + ‖a‖ := one_mul _
        _ = (((d + k) + k : ℕ) : ℝ) * (max R_K 0 + ‖a‖) := by simp; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htilted_nn]
    exact mul_le_mul hdot_bd htilted_le htilted_nn (by positivity)
  have hcs_J : Integrable (fun x => (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))) ^ 2 /
      dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x) B.dS := by
    let C_T : ℝ := ∑ i : Fin k, ∑ j : Fin k, |T i j|
    let M_num : ℝ := (C_T * max R_K 0) ^ 2
    refine (integrable_const (M_num / (r₀ / 2) * max M_ext 0)).mono'
      (((hmeas_n.pow_const 2).div hmeas_d).mul hcont_tilted.measurable).aestronglyMeasurable ?_
    filter_upwards [hfront_ae, B.aeUnit, hdenom_ge] with x hx hunit hden
    have hxK : x ∈ pairBody K := by rw [hρ.body.1.isClosed.frontier_eq] at hx; exact hx.1
    have htilted_nn : 0 ≤ tiltedExt 0 b_ρ Z_ρ x := by unfold tiltedExt; positivity
    have htilted_le : tiltedExt 0 b_ρ Z_ρ x ≤ max M_ext 0 := by
      have := hM_ext x hxK; rw [Real.norm_of_nonneg htilted_nn] at this; exact this.trans (le_max_left _ _)
    have hden_pos : 0 < dot (B.ν x) (x - a) := lt_of_lt_of_le (half_pos hr₀) hden
    have hnu_i : ∀ i, |B.ν x i| ≤ 1 := fun i => by
      have hsq : (B.ν x i) ^ 2 ≤ euclidNormSq (B.ν x) :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← euclidNorm_sq, hunit, one_pow] at hsq
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hnum_bd : |dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))| ≤ C_T * max R_K 0 := by
      calc |dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))|
          ≤ ∑ i : Fin k, |tripleZ (B.ν x) i * (T.mulVec (tripleZ x)) i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin k, ∑ j : Fin k, |T i j| * max R_K 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have h1 : |tripleZ (B.ν x) i| ≤ 1 := hnu_i _
            have h2 : |(T.mulVec (tripleZ x)) i| ≤ ∑ j : Fin k, |T i j| * max R_K 0 := by
              simp only [Matrix.mulVec, dotProduct]
              calc |∑ j : Fin k, T i j * tripleZ x j|
                  ≤ ∑ j : Fin k, |T i j * tripleZ x j| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j : Fin k, |T i j| * max R_K 0 := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left
                      ((norm_le_pi_norm x _).trans ((hR_K x hxK).trans (le_max_left _ _)))
                      (abs_nonneg _)
            calc |tripleZ (B.ν x) i| * |(T.mulVec (tripleZ x)) i|
                ≤ 1 * ∑ j : Fin k, |T i j| * max R_K 0 :=
                  mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = ∑ j : Fin k, |T i j| * max R_K 0 := one_mul _
        _ = C_T * max R_K 0 := by
            dsimp [C_T]; simp_rw [← Finset.sum_mul]
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq_le : (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))) ^ 2 ≤ M_num := by
      dsimp [M_num]; rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hnum_bd 2
    exact mul_le_mul (div_le_div₀ (sq_nonneg _) hsq_le (half_pos hr₀) hden) htilted_le htilted_nn
      (by positivity)
  have hcs_K : Integrable (fun x => dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x)) *
      tiltedExt 0 b_ρ Z_ρ x) B.dS := by
    let C_T : ℝ := ∑ i : Fin k, ∑ j : Fin k, |T i j|
    refine (integrable_const (C_T * max R_K 0 * max M_ext 0)).mono'
      (hmeas_n.mul hcont_tilted.measurable).aestronglyMeasurable ?_
    filter_upwards [hfront_ae, B.aeUnit] with x hx hunit
    have hxK : x ∈ pairBody K := by rw [hρ.body.1.isClosed.frontier_eq] at hx; exact hx.1
    have htilted_nn : 0 ≤ tiltedExt 0 b_ρ Z_ρ x := by unfold tiltedExt; positivity
    have htilted_le : tiltedExt 0 b_ρ Z_ρ x ≤ max M_ext 0 := by
      have := hM_ext x hxK; rw [Real.norm_of_nonneg htilted_nn] at this; exact this.trans (le_max_left _ _)
    have hnu_i : ∀ i, |B.ν x i| ≤ 1 := fun i => by
      have hsq : (B.ν x i) ^ 2 ≤ euclidNormSq (B.ν x) :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← euclidNorm_sq, hunit, one_pow] at hsq
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hnum_bd : |dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))| ≤ C_T * max R_K 0 := by
      calc |dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))|
          ≤ ∑ i : Fin k, |tripleZ (B.ν x) i * (T.mulVec (tripleZ x)) i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin k, ∑ j : Fin k, |T i j| * max R_K 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have h1 : |tripleZ (B.ν x) i| ≤ 1 := hnu_i _
            have h2 : |(T.mulVec (tripleZ x)) i| ≤ ∑ j : Fin k, |T i j| * max R_K 0 := by
              simp only [Matrix.mulVec, dotProduct]
              calc |∑ j : Fin k, T i j * tripleZ x j|
                  ≤ ∑ j : Fin k, |T i j * tripleZ x j| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j : Fin k, |T i j| * max R_K 0 := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left
                      ((norm_le_pi_norm x _).trans ((hR_K x hxK).trans (le_max_left _ _)))
                      (abs_nonneg _)
            calc |tripleZ (B.ν x) i| * |(T.mulVec (tripleZ x)) i|
                ≤ 1 * ∑ j : Fin k, |T i j| * max R_K 0 :=
                  mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = ∑ j : Fin k, |T i j| * max R_K 0 := one_mul _
        _ = C_T * max R_K 0 := by dsimp [C_T]; simp_rw [← Finset.sum_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htilted_nn]
    exact mul_le_mul hnum_bd htilted_le htilted_nn (by positivity)
  -- Cauchy–Schwarz via quadratic discriminant `∀ t, 0 ≤ t² * I - 2 * t * K + J`:
  set I_val := ∫ x, dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x ∂B.dS
  set J_val := ∫ x, (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))) ^ 2 /
      dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x ∂B.dS
  set K_val := ∫ x, dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x)) * tiltedExt 0 b_ρ Z_ρ x ∂B.dS
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I_val - 2 * t * K_val + J_val := by
    intro t
    have hpt : ∀ᵐ x ∂B.dS, 0 ≤ t ^ 2 * (dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x) -
        2 * t * (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x)) * tiltedExt 0 b_ρ Z_ρ x) +
        (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))) ^ 2 /
          dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x := by
      filter_upwards [hdenom_ge] with x hden
      have hden_pos : 0 < dot (B.ν x) (x - a) := lt_of_lt_of_le (half_pos hr₀) hden
      have htilted_nn : 0 ≤ tiltedExt 0 b_ρ Z_ρ x := by unfold tiltedExt; positivity
      have heq : t ^ 2 * (dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x) -
          2 * t * (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x)) * tiltedExt 0 b_ρ Z_ρ x) +
          (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))) ^ 2 /
            dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x =
          (t * dot (B.ν x) (x - a) - dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))) ^ 2 /
            dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x := by
        field_simp [hden_pos.ne']; ring
      rw [heq]; positivity
    have hint_comb : 0 ≤ ∫ x, (t ^ 2 * (dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x) -
        2 * t * (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x)) * tiltedExt 0 b_ρ Z_ρ x) +
        (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x))) ^ 2 /
          dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x) ∂B.dS :=
      MeasureTheory.integral_nonneg_of_ae hpt
    have h12 : Integrable (fun x => t ^ 2 * (dot (B.ν x) (x - a) * tiltedExt 0 b_ρ Z_ρ x) -
        2 * t * (dot (tripleZ (B.ν x)) (T.mulVec (tripleZ x)) * tiltedExt 0 b_ρ Z_ρ x)) B.dS :=
      (hcs_I.const_mul (t ^ 2)).sub (hcs_K.const_mul (2 * t))
    rw [integral_add h12 hcs_J, integral_sub (hcs_I.const_mul _) (hcs_K.const_mul _),
      integral_const_mul, integral_const_mul] at hint_comb
    exact hint_comb
  have hI_pos : 0 < I_val := by rw [hdiv1]; positivity
  have hcs : K_val ^ 2 ≤ I_val * J_val := by
    have hq := hquad (K_val / I_val)
    have hsimp : (K_val / I_val) ^ 2 * I_val - 2 * (K_val / I_val) * K_val + J_val =
        J_val - K_val ^ 2 / I_val := by field_simp [hI_pos.ne']; ring
    rw [hsimp] at hq
    have : K_val ^ 2 / I_val ≤ J_val := by linarith
    rwa [div_le_iff₀ hI_pos, mul_comm] at this
  have hJ_le : J_val ≤ 93 * (A⁻¹ * T * B₀ * T.transpose).trace := by
    dsimp [J_val]
    rw [integral_congr_ae hsq_ae]
    exact h31
  -- Simplify `(A⁻¹ * T * B₀ * T.transpose).trace = T.trace` for `T = A * B₀⁻¹`:
  have hT_tr_eq : (A⁻¹ * T * B₀ * T.transpose).trace = T.trace := by
    have hA_symm : A.transpose = A := isHermitian_transpose_eq hA_pd.isHermitian
    have hB₀inv_symm : (B₀⁻¹).transpose = B₀⁻¹ := isHermitian_transpose_eq hB₀_pd.isHermitian.inv
    have hT_tr : T.transpose = B₀⁻¹ * A := by
      dsimp [T]; rw [Matrix.transpose_mul, hA_symm, hB₀inv_symm]
    rw [hT_tr]
    dsimp [T]
    have hsimp : A⁻¹ * (A * B₀⁻¹) * B₀ * (B₀⁻¹ * A) = B₀⁻¹ * A := by
      calc A⁻¹ * (A * B₀⁻¹) * B₀ * (B₀⁻¹ * A)
          = (A⁻¹ * A) * (B₀⁻¹ * B₀) * (B₀⁻¹ * A) := by simp only [Matrix.mul_assoc]
        _ = B₀⁻¹ * A := by rw [posDef_inv_mul hA_pd, posDef_inv_mul hB₀_pd, Matrix.one_mul, Matrix.one_mul]
    rw [hsimp, Matrix.trace_mul_comm]
  have hT_pos : 0 < T.trace := trace_mul_inv_pos hk hA_pd hB₀_pd
  rw [hdiv1, hdiv2] at hcs
  rw [hT_tr_eq] at hJ_le
  have hsq_le : T.trace ^ 2 ≤ ((d + k + k : ℕ) : ℝ) * (93 * T.trace) :=
    hcs.trans (mul_le_mul_of_nonneg_left hJ_le (by positivity))
  nlinarith

end PairBody

/-! ## Section 4: Peak bound on `Z₀`, data processing, and Theorem 4.1 (`thm_4_1_of_thm_3_1`) -/

section Theorem41

/-- Reverse Fatou: a parametric integral of a uniformly bounded, nonnegative, compactly supported
family of upper semicontinuous functions is upper semicontinuous. -/
theorem upperSemicontinuous_integral_of_compact_support {m k : ℕ}
    {S : Set (Vec m)} (hS : IsCompact S) {M : ℝ} (_hM : 0 ≤ M)
    {F : Vec m → Vec k → ℝ}
    (hnn : ∀ x y, 0 ≤ F x y)
    (hle : ∀ x y, F x y ≤ M)
    (hsupp : ∀ x ∉ S, ∀ y, F x y = 0)
    (husc : ∀ x, UpperSemicontinuous (F x))
    (hmeas : ∀ y, Measurable (fun x => F x y)) :
    UpperSemicontinuous (fun y : Vec k => ∫ x : Vec m, F x y) := by
  have hS_fin : volume S ≠ ∞ := hS.measure_lt_top.ne
  have hS_meas : MeasurableSet S := hS.isClosed.measurableSet
  have hint_F : ∀ y, Integrable (fun x => F x y) volume := fun y => by
    refine ((integrableOn_const hS_fin).integrable_indicator hS_meas).mono'
      (hmeas y).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hnn x y)]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hle x y
    · rw [Set.indicator_of_notMem hx, hsupp x hx y]
  have hint_eq : ∀ y, (∫ x : Vec m, F x y) = ∫ x in S, F x y := fun y => by
    rw [← integral_indicator hS_meas]
    congr 1; funext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hsupp x hx y]
  have hlint_sub : ∀ y,
      (∫⁻ x in S, ENNReal.ofReal (M - F x y)) =
        ENNReal.ofReal (M * volume.real S - ∫ x : Vec m, F x y) := fun y => by
    have hsub_int : IntegrableOn (fun x => M - F x y) S volume :=
      (integrableOn_const hS_fin).sub (hint_F y).integrableOn
    have h1 := ofReal_integral_eq_lintegral_ofReal hsub_int
      (.of_forall fun x => sub_nonneg.mpr (hle x y))
    rw [← h1, integral_sub (integrableOn_const hS_fin) (hint_F y).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm, ← hint_eq y]
  intro y₀ c hc
  by_contra hnot
  have hhex : ∀ n : ℕ, ∃ y : Vec k, y ∈ Metric.ball y₀ (1 / ((n : ℝ) + 1)) ∧
      c ≤ ∫ x : Vec m, F x y := by
    intro n
    by_contra hall
    push Not at hall
    apply hnot
    exact Filter.mem_of_superset (Metric.ball_mem_nhds y₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) hall
  choose u hu_ball hu_ge using hhex
  have hu_tendsto : Tendsto u atTop (𝓝 y₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have hlt := Metric.mem_ball.mp (hu_ball n)
    have hle_n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    exact lt_trans hlt (hle_n.trans_lt hN)
  -- Pointwise liminf inequality: `ENNReal.ofReal (M - F x y₀) ≤ liminf_n ENNReal.ofReal (M - F x (u n))`
  have hpt_liminf : ∀ x : Vec m,
      ENNReal.ofReal (M - F x y₀) ≤ liminf (fun n => ENNReal.ofReal (M - F x (u n))) atTop := by
    intro x
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hev : ∀ᶠ n in atTop, F x (u n) < F x y₀ + (ε : ℝ) :=
      hu_tendsto.eventually (husc x y₀ (F x y₀ + (ε : ℝ)) (by linarith))
    have hle_ev : ∀ᶠ n in atTop, ENNReal.ofReal (M - F x y₀ - (ε : ℝ)) ≤
        ENNReal.ofReal (M - F x (u n)) := by
      filter_upwards [hev] with n hn
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hlim : ENNReal.ofReal (M - F x y₀ - (ε : ℝ)) ≤
        liminf (fun n => ENNReal.ofReal (M - F x (u n))) atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault) hle_ev
    calc ENNReal.ofReal (M - F x y₀)
        = ENNReal.ofReal ((M - F x y₀ - (ε : ℝ)) + (ε : ℝ)) := by congr 1; ring
      _ ≤ ENNReal.ofReal (M - F x y₀ - (ε : ℝ)) + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add_le
      _ ≤ liminf (fun n => ENNReal.ofReal (M - F x (u n))) atTop + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]
          gcongr
  have hfatou : (∫⁻ x in S, ENNReal.ofReal (M - F x y₀)) ≤
      liminf (fun n => ∫⁻ x in S, ENNReal.ofReal (M - F x (u n))) atTop := by
    calc (∫⁻ x in S, ENNReal.ofReal (M - F x y₀))
        ≤ ∫⁻ x in S, liminf (fun n => ENNReal.ofReal (M - F x (u n))) atTop :=
          lintegral_mono hpt_liminf
      _ ≤ liminf (fun n => ∫⁻ x in S, ENNReal.ofReal (M - F x (u n))) atTop :=
          MeasureTheory.lintegral_liminf_le fun n =>
            (measurable_const.sub (hmeas (u n))).ennreal_ofReal
  simp_rw [hlint_sub] at hfatou
  have hupper_liminf : liminf (fun n => ENNReal.ofReal (M * volume.real S - ∫ x : Vec m, F x (u n))) atTop ≤
      ENNReal.ofReal (M * volume.real S - c) := by
    refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => ?_)
    exact ENNReal.ofReal_le_ofReal (by linarith [hu_ge n])
  have hcomb : ENNReal.ofReal (M * volume.real S - ∫ x : Vec m, F x y₀) ≤
      ENNReal.ofReal (M * volume.real S - c) := hfatou.trans hupper_liminf
  have hc_le_M : c ≤ M * volume.real S := by
    have h0 : (∫ x : Vec m, F x (u 0)) ≤ M * volume.real S := by
      rw [hint_eq (u 0)]
      calc (∫ x in S, F x (u 0))
          ≤ ∫ _x in S, M := setIntegral_mono_on (hint_F (u 0)).integrableOn
            (integrableOn_const hS_fin) hS_meas fun x _ => hle x (u 0)
        _ = M * volume.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (hu_ge 0).trans h0
  have hreal := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hc_le_M)).mp hcomb
  linarith

/-- **Peak bound on `Z₀`**: `√(det B₀) ≤ (C₀ * 32 * e²) ^ k * M₁`. -/
theorem pair_det_B0_bound (_hkl : KlartagLehecInput) {d k : ℕ} (hk : 1 ≤ k)
    {K : Set (Vec d × Vec k)} (hK : IsConvexBody (coordSplit d k ⁻¹' K))
    {b : Vec d} {Z_B : ℝ} {pB : Vec d → ℝ} (hpB : IsBaseTilt (baseProj K) b Z_B pB) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (C_KL : ℝ), (∀ (m : ℕ), 1 ≤ m → ∀ (g : Vec m → ℝ), LogConcaveDensity g →
          (⨆ x : Vec m, g x) * Real.sqrt (LogConcaveEntropy278.Affine.cov g).det ≤ C_KL ^ m) →
        0 < C_KL →
        let M₁ := fiberMoment K pB 1
        let M₂ := fiberMoment K pB 2
        let ρ := pairDensity K b Z_B M₂
        let B₀ : Matrix (Fin k) (Fin k) ℝ :=
          (LogConcaveEntropy278.Affine.cov ρ).submatrix (Fin.natAdd (d + k)) (Fin.natAdd (d + k))
        Real.sqrt B₀.det ≤ (C_KL * 32 * Real.exp 1 ^ 2) ^ k * M₁ := by
  refine ⟨1, zero_lt_one, fun C_KL hpeak hC_KL => ?_⟩
  intro M₁ M₂ ρ B₀
  have hρ := isTiltedBodyDensity_pairDensity hK hpB
  have hlog := isTiltedBodyDensity_logConcave hρ
  have hlaw := hlog.law
  have hsymm := pairDensity_z_symm hK hpB
  have hM₁_pos : 0 < M₁ := fiberMoment_pos hK hpB 1
  have hM₂_pos : 0 < M₂ := fiberMoment_pos hK hpB 2
  -- Define the `z`-marginal density `gZ z = ∫ w : Vec (d + k), ρ (coordJoin w z)`:
  let gZ : Vec k → ℝ := fun z => ∫ w : Vec (d + k), ρ (coordJoin w z)
  have hρ_split_int : Integrable (fun q : Vec (d + k) × Vec k => ρ (coordJoin q.1 q.2))
      (volume.prod volume) := by
    rw [← LogConcaveEntropy278.integrable_split_iff]
    exact hlaw.integrable.congr (.of_forall fun x => by
      change ρ x = ρ (coordJoin (coordSplit (d + k) k x).1 (coordSplit (d + k) k x).2)
      rw [coordJoin_coordSplit])
  have hgZ_nonneg : ∀ z, 0 ≤ gZ z := fun z => integral_nonneg fun w => hlog.nonneg _
  have hgZ_mass : (∫ z : Vec k, gZ z) = 1 := by
    change (∫ z : Vec k, ∫ w : Vec (d + k), ρ (coordJoin w z)) = 1
    rw [← integral_prod_symm _ hρ_split_int]
    have h1 := LogConcaveEntropy278.integral_split (fun q : Vec (d + k) × Vec k => ρ (coordJoin q.1 q.2))
    rw [← h1]
    have heq : (fun x : Vec ((d + k) + k) =>
        ρ (coordJoin ((LogConcaveEntropy278.split (d + k) k) x).1 ((LogConcaveEntropy278.split (d + k) k) x).2)) = ρ := by
      funext x; exact congrArg ρ (coordJoin_coordSplit x)
    rw [heq, hρ.mass]
  -- Upper semicontinuity of `gZ` by reverse Fatou on compact projection `S_yu` of `pairBody K`:
  have hgZ_upper : UpperSemicontinuous gZ := by
    let S_yu : Set (Vec (d + k)) := (fun x => (coordSplit (d + k) k x).1) '' pairBody K
    have hS_comp : IsCompact S_yu :=
      hρ.body.1.image (continuous_fst.comp (continuous_coordSplit (d + k) k))
    obtain ⟨x_mode, _, hM_mode⟩ := hlog.mode
    set M_ρ := ρ x_mode
    have hM_nn : 0 ≤ M_ρ := hlog.nonneg _
    have hle_M : ∀ w z, ρ (coordJoin w z) ≤ M_ρ := fun w z => hM_mode (coordJoin w z)
    refine upperSemicontinuous_integral_of_compact_support hS_comp hM_nn
      (fun w z => hlog.nonneg _) hle_M ?_ ?_ ?_
    · intro w hw z
      have hnot : coordJoin w z ∉ pairBody K := fun hmem =>
        hw ⟨coordJoin w z, hmem, by simp [coordSplit_coordJoin]⟩
      exact hρ.offBody _ hnot
    · intro w
      have hcont_z : Continuous (fun z : Vec k => coordJoin w z) :=
        (continuous_coordJoin (d + k) k).comp (continuous_const.prodMk continuous_id)
      exact fun z c hc => hcont_z.continuousAt.eventually (hlog.upper (coordJoin w z) c hc)
    · intro z
      have hcont_w : Continuous (fun w : Vec (d + k) => coordJoin w z) :=
        (continuous_coordJoin (d + k) k).comp (continuous_id.prodMk continuous_const)
      exact hlog.upper.measurable.comp hcont_w.measurable
  -- Log-concavity of `gZ` by Prékopa–Leindler (`ennreal_vec (d + k)`):
  have hgZ_conc : ConcaveOn ℝ {z | 0 < gZ z} (fun z => Real.log (gZ z)) := by
    have hpl_step : ∀ z₁ z₂ : Vec k, ∀ l : ℝ, 0 < l → l < 1 →
        (gZ z₁) ^ l * (gZ z₂) ^ (1 - l) ≤ gZ (l • z₁ + (1 - l) • z₂) := by
      intro z₁ z₂ l hl0 hl1
      have hmeas_w : ∀ z : Vec k, Measurable (fun w : Vec (d + k) => ENNReal.ofReal (ρ (coordJoin w z))) :=
        fun z => (hlog.upper.measurable.comp
          ((continuous_coordJoin (d + k) k).comp (continuous_id.prodMk continuous_const)).measurable).ennreal_ofReal
      have hint_w : ∀ z : Vec k, Integrable (fun w : Vec (d + k) => ρ (coordJoin w z)) volume := by
        intro z
        let S_yu : Set (Vec (d + k)) := (fun x => (coordSplit (d + k) k x).1) '' pairBody K
        have hS_comp : IsCompact S_yu :=
          hρ.body.1.image (continuous_fst.comp (continuous_coordSplit (d + k) k))
        obtain ⟨x₀, _, hmax⟩ := hlog.mode
        refine ((integrableOn_const (C := ρ x₀) hS_comp.measure_lt_top.ne).integrable_indicator
          hS_comp.isClosed.measurableSet).mono'
          (hlog.upper.measurable.comp
            ((continuous_coordJoin (d + k) k).comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
          (.of_forall fun w => ?_)
        rw [Real.norm_of_nonneg (hlog.nonneg _)]
        by_cases hw : w ∈ S_yu
        · rw [Set.indicator_of_mem hw]; exact hmax _
        · rw [Set.indicator_of_notMem hw, hρ.offBody _ (fun hm =>
            hw ⟨coordJoin w z, hm, by simp [coordSplit_coordJoin]⟩)]
      have hlint : ∀ z : Vec k, (∫⁻ w : Vec (d + k), ENNReal.ofReal (ρ (coordJoin w z))) =
          ENNReal.ofReal (gZ z) := fun z =>
        (ofReal_integral_eq_lintegral_ofReal (hint_w z) (.of_forall fun w => hlog.nonneg _)).symm
      have hpl := PDE.PrekopaLeindlerProof.ennreal_vec (d + k) hl0 hl1
        (hmeas_w z₁) (hmeas_w z₂) (hmeas_w (l • z₁ + (1 - l) • z₂)) fun w₁ w₂ => by
          dsimp only [ρ]
          rcases (hlog.nonneg (coordJoin w₁ z₁)).eq_or_lt with h1 | h1
          · rw [← h1, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hl0, zero_mul]; exact bot_le
          · rcases (hlog.nonneg (coordJoin w₂ z₂)).eq_or_lt with h2 | h2
            · rw [← h2, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (sub_pos.mpr hl1), mul_zero]
              exact bot_le
            · rw [ENNReal.ofReal_rpow_of_nonneg h1.le hl0.le,
                ENNReal.ofReal_rpow_of_nonneg h2.le (sub_nonneg.mpr hl1.le),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg h1.le _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hcomb_eq : l • coordJoin w₁ z₁ + (1 - l) • coordJoin w₂ z₂ =
                  coordJoin (l • w₁ + (1 - l) • w₂) (l • z₁ + (1 - l) • z₂) := by
                rw [← coordJoin_smul, ← coordJoin_smul, ← coordJoin_add]
              have hpos3 : 0 < pairDensity K b Z_B M₂ (coordJoin (l • w₁ + (1 - l) • w₂) (l • z₁ + (1 - l) • z₂)) := by
                rw [← hcomb_eq]
                exact hlog.concave.1 h1 h2 hl0.le (sub_nonneg.mpr hl1.le) (add_sub_cancel l 1)
              have hconc := hlog.concave.2 h1 h2 hl0.le (sub_nonneg.mpr hl1.le) (add_sub_cancel l 1)
              rw [hcomb_eq] at hconc
              simp only [smul_eq_mul] at hconc
              have hexp := Real.exp_le_exp.mpr hconc
              rw [Real.exp_add, mul_comm l, Real.exp_mul, mul_comm (1 - l), Real.exp_mul,
                Real.exp_log h1, Real.exp_log h2, Real.exp_log hpos3] at hexp
              exact hexp
      rw [hlint z₁, hlint z₂, hlint _,
        ENNReal.ofReal_rpow_of_nonneg (hgZ_nonneg z₁) hl0.le,
        ENNReal.ofReal_rpow_of_nonneg (hgZ_nonneg z₂) (sub_nonneg.mpr hl1.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hgZ_nonneg z₁) _)] at hpl
      exact (ENNReal.ofReal_le_ofReal_iff (hgZ_nonneg _)).mp hpl
    refine ⟨?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hz₂
      rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hz₁
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hz₁ a) (Real.rpow_pos_of_pos hz₂ (1 - a)))
        (hpl_step z₁ z₂ a ha_pos (by linarith))
    · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp
      rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hle := hpl_step z₁ z₂ a ha_pos (by linarith)
      have hpos_lhs : 0 < (gZ z₁) ^ a * (gZ z₂) ^ (1 - a) :=
        mul_pos (Real.rpow_pos_of_pos hz₁ a) (Real.rpow_pos_of_pos hz₂ (1 - a))
      have hlog_le := Real.log_le_log hpos_lhs hle
      rw [Real.log_mul (Real.rpow_pos_of_pos hz₁ a).ne' (Real.rpow_pos_of_pos hz₂ (1 - a)).ne',
        Real.log_rpow hz₁, Real.log_rpow hz₂] at hlog_le
      simpa only [smul_eq_mul] using hlog_le
  have hgZ_lc : LogConcaveDensity gZ := ⟨hgZ_nonneg, hgZ_mass, hgZ_upper, hgZ_conc⟩
  -- `gZ` is even, so `gZ z ≤ gZ 0` for all `z`:
  have hgZ_even : ∀ z : Vec k, gZ (-z) = gZ z := by
    intro z
    dsimp [gZ]
    congr 1; funext w
    have hrefl : coordJoin w (-z) = zReflectEquiv d k (coordJoin w z) := by
      simp [zReflectEquiv, tripleJoin, tripleY, tripleU, tripleZ, coordSplit_coordJoin,
        coordJoin_coordSplit]
    rw [hrefl]
    have hmem_iff : zReflectEquiv d k (coordJoin w z) ∈ pairBody K ↔ coordJoin w z ∈ pairBody K := by
      simp only [pairBody, Set.mem_ofPred_eq, zReflectEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, tripleY_join, tripleU_join, tripleZ_join, sub_neg_eq_add, ← sub_eq_add_neg,
        and_comm]
    have hdot : dot (tripleJoin b 0 0) (zReflectEquiv d k (coordJoin w z)) =
        dot (tripleJoin b 0 0) (coordJoin w z) := by
      rw [dot_triple, dot_triple]; simp [zReflectEquiv, dot]
    classical
    unfold ρ pairDensity
    by_cases hx : coordJoin w z ∈ pairBody K
    · rw [ite_eq_left_iff.mpr (fun h => absurd (hmem_iff.mpr hx) h),
        ite_eq_left_iff.mpr (fun h => absurd hx h)]
      unfold tiltedExt quadForm
      simp only [Matrix.zero_mulVec]
      rw [show dot (zReflectEquiv d k (coordJoin w z)) 0 = 0 by simp [dot],
        show dot (coordJoin w z) 0 = 0 by simp [dot], hdot]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hmem_iff.mp h) hx),
        ite_eq_right_iff.mpr (fun h => absurd h hx)]
  have hgZ_le_zero : ∀ z : Vec k, gZ z ≤ gZ 0 := fun z => by
    rcases (hgZ_nonneg z).eq_or_lt with hz0 | hz_pos
    · rw [← hz0]; exact hgZ_nonneg 0
    · have hneg_pos : 0 < gZ (-z) := by rw [hgZ_even]; exact hz_pos
      have h0_eq : (0 : Vec k) = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (-z) := by
        ext i; simp
      have h0_pos : 0 < gZ 0 := by
        rw [h0_eq]
        exact hgZ_conc.1 hz_pos hneg_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have hconc := hgZ_conc.2 hz_pos hneg_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      dsimp only at hconc
      rw [← h0_eq, hgZ_even] at hconc
      simp only [smul_eq_mul] at hconc
      have hlog_le : Real.log (gZ z) ≤ Real.log (gZ 0) := by linarith
      exact (Real.log_le_log_iff hz_pos h0_pos).mp hlog_le
  -- Compute `gZ 0 = 2^k * M₁ / M₂`:
  have hgZ_zero_val : gZ 0 = (2 : ℝ) ^ k * M₁ / M₂ := by
    have hsplit_0 : gZ 0 = ∫ y : Vec d, ∫ u : Vec k, ρ (tripleJoin y u 0) := by
      dsimp [gZ]
      have h1 := LogConcaveEntropy278.integral_split (fun p : Vec d × Vec k => ρ (tripleJoin p.1 p.2 0))
      have heq : (fun w : Vec (d + k) => ρ (coordJoin w 0)) =
          (fun p : Vec d × Vec k => ρ (tripleJoin p.1 p.2 0)) ∘ coordSplit d k := by
        funext w; simp [tripleJoin, coordJoin_coordSplit]
      change (∫ w : Vec (d + k), ρ (coordJoin w 0)) = _
      rw [heq]
      change (∫ w : Vec (d + k), (fun p : Vec d × Vec k => ρ (tripleJoin p.1 p.2 0)) (LogConcaveEntropy278.split d k w)) = _
      rw [h1]
      -- Integrability on `Vec d × Vec k`:
      let S_yu : Set (Vec (d + k)) := (fun x => (coordSplit (d + k) k x).1) '' pairBody K
      have hS_comp : IsCompact S_yu :=
        hρ.body.1.image (continuous_fst.comp (continuous_coordSplit (d + k) k))
      obtain ⟨x₀, _, hmax⟩ := hlog.mode
      have hint_w : Integrable (fun w : Vec (d + k) => ρ (coordJoin w 0)) volume := by
        refine ((integrableOn_const (C := ρ x₀) hS_comp.measure_lt_top.ne).integrable_indicator
          hS_comp.isClosed.measurableSet).mono'
          (hlog.upper.measurable.comp
            ((continuous_coordJoin (d + k) k).comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
          (.of_forall fun w => ?_)
        rw [Real.norm_of_nonneg (hlog.nonneg _)]
        by_cases hw : w ∈ S_yu
        · rw [Set.indicator_of_mem hw]; exact hmax _
        · rw [Set.indicator_of_notMem hw, hρ.offBody _ (fun hm =>
            hw ⟨coordJoin w 0, hm, by simp [coordSplit_coordJoin]⟩)]
      have hint_p : Integrable (fun p : Vec d × Vec k => ρ (tripleJoin p.1 p.2 0)) (volume.prod volume) := by
        rw [← LogConcaveEntropy278.integrable_split_iff]
        exact hint_w.congr (.of_forall fun w => by
          change ρ (coordJoin w 0) = ρ (tripleJoin (coordSplit d k w).1 (coordSplit d k w).2 0)
          simp [tripleJoin, coordJoin_coordSplit])
      exact integral_prod _ hint_p
    rw [hsplit_0]
    have hinner : ∀ y : Vec d, (∫ u : Vec k, ρ (tripleJoin y u 0)) =
        (2 : ℝ) ^ k / M₂ * (fiberVol K y * pB y) := by
      intro y
      have hdot_y : ∀ u : Vec k, dot (tripleJoin b 0 0) (tripleJoin y u 0) = dot b y := fun u => by
        rw [dot_tripleJoin]; simp [dot]
      have hval : ∀ u : Vec k,
          tiltedExt 0 (tripleJoin b 0 0) (Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂) (tripleJoin y u 0) =
            (2 : ℝ) ^ k / M₂ * (Z_B⁻¹ * Real.exp (-dot b y)) := fun u => by
        unfold tiltedExt quadForm
        rw [Matrix.zero_mulVec, show dot (tripleJoin y u 0) 0 = 0 by simp [dot],
          neg_zero, zero_div, zero_sub, hdot_y u]
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hpB.posZ.ne', hM₂_pos.ne', h2k]
      by_cases hy : y ∈ baseProj K
      · have hfn : (fun u : Vec k => ρ (tripleJoin y u 0)) =
            (fiberSlice K y).indicator (fun _ => (2 : ℝ) ^ k / M₂ * pB y) := by
          funext u
          by_cases hu : u ∈ fiberSlice K y
          · have hmem : tripleJoin y u 0 ∈ pairBody K := by
              have hu' : (y, u) ∈ K := hu
              simp [pairBody, hu']
            have hon : ρ (tripleJoin y u 0) =
                tiltedExt 0 (tripleJoin b 0 0) (Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂) (tripleJoin y u 0) :=
              hρ.onBody _ hmem
            rw [hon, Set.indicator_of_mem hu, hval u, hpB.onBase y hy]
          · have hnot : tripleJoin y u 0 ∉ pairBody K := by
              intro hmem; exact hu (by simpa [pairBody, fiberSlice] using hmem.1)
            have hoff : ρ (tripleJoin y u 0) = 0 := hρ.offBody _ hnot
            rw [hoff, Set.indicator_of_notMem hu]
        rw [hfn, integral_indicator_const _ (compact_convex_fiberSlice hK y).1.isClosed.measurableSet,
          smul_eq_mul]
        change fiberVol K y * ((2 : ℝ) ^ k / M₂ * pB y) = _
        ring
      · have hfn : (fun u : Vec k => ρ (tripleJoin y u 0)) = fun _ => 0 := by
          funext u
          have hnot : tripleJoin y u 0 ∉ pairBody K := fun hm =>
            hy ⟨(y, u), by simpa [pairBody] using hm.1, rfl⟩
          exact hρ.offBody _ hnot
        rw [hfn, integral_zero, hpB.offBase y hy, mul_zero, mul_zero]
    simp_rw [hinner]
    rw [integral_const_mul]
    have hM1 : (∫ y : Vec d, fiberVol K y * pB y) = M₁ := by
      dsimp [M₁, fiberMoment]; simp_rw [pow_one]
    rw [hM1]; ring
  -- Identify `cov gZ = B₀`:
  have hcov_gZ : LogConcaveEntropy278.Affine.cov gZ = B₀ := by
    have hmarg_int : ∀ φ : Vec k → ℝ, Integrable (fun x : Vec ((d + k) + k) => φ (tripleZ x) * ρ x) volume →
        (∫ z : Vec k, φ z * gZ z) = ∫ x : Vec ((d + k) + k), φ (tripleZ x) * ρ x := by
      intro φ hφ
      have hsplit_int : Integrable (fun q : Vec (d + k) × Vec k => φ q.2 * ρ (coordJoin q.1 q.2))
          (volume.prod volume) := by
        rw [← LogConcaveEntropy278.integrable_split_iff]
        exact hφ.congr (.of_forall fun x => by
          change φ (tripleZ x) * ρ x = φ (tripleZ x) * ρ (coordJoin (coordSplit (d + k) k x).1 (coordSplit (d + k) k x).2)
          rw [coordJoin_coordSplit])
      have h1 : (∫ x : Vec ((d + k) + k), φ (tripleZ x) * ρ x) =
          ∫ q : Vec (d + k) × Vec k, φ q.2 * ρ (coordJoin q.1 q.2) ∂volume.prod volume := by
        rw [← LogConcaveEntropy278.integral_split]
        congr 1; funext x
        change φ (tripleZ x) * ρ x = φ (tripleZ x) * ρ (coordJoin (coordSplit (d + k) k x).1 (coordSplit (d + k) k x).2)
        rw [coordJoin_coordSplit]
      rw [h1, integral_prod_symm _ hsplit_int]
      congr 1; funext z
      rw [← integral_const_mul]
    have hmean_gZ : LogConcaveEntropy278.Affine.mean gZ = 0 := by
      ext j
      change (∫ z : Vec k, z j * gZ z) = 0
      have hi : Integrable (fun x : Vec ((d + k) + k) => tripleZ x j * ρ x) volume := by
        have h1 := LogConcaveEntropy278.Affine.integrable_coord hlaw hlog.moments (Fin.natAdd (d + k) j)
        refine h1.congr (.of_forall fun x => ?_)
        have hx : x (Fin.natAdd (d + k) j) = tripleZ x j := by
          conv_lhs => rw [← tripleJoin_eta x]; simp [tripleJoin, coordJoin]
        dsimp only
        rw [hx]
      rw [hmarg_int (fun z => z j) hi]
      have hz_eq : (∫ x : Vec ((d + k) + k), tripleZ x j * ρ x) =
          LogConcaveEntropy278.Affine.mean ρ (Fin.natAdd (d + k) j) := rfl
      rw [hz_eq]
      have hmz : LogConcaveEntropy278.Affine.mean ρ (Fin.natAdd (d + k) j) =
          tripleZ (LogConcaveEntropy278.Affine.mean ρ) j := by
        conv_lhs => rw [← tripleJoin_eta (LogConcaveEntropy278.Affine.mean ρ)]
        simp [tripleJoin, coordJoin]
      rw [hmz, hsymm.1]; rfl
    ext i j
    simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, Pi.sub_apply, hmean_gZ,
      Pi.zero_apply, sub_zero, B₀, Matrix.submatrix_apply]
    have hmz_i : LogConcaveEntropy278.Affine.mean ρ (Fin.natAdd (d + k) i) = 0 := by
      have : LogConcaveEntropy278.Affine.mean ρ (Fin.natAdd (d + k) i) =
          tripleZ (LogConcaveEntropy278.Affine.mean ρ) i := by
        conv_lhs => rw [← tripleJoin_eta (LogConcaveEntropy278.Affine.mean ρ)]
        simp [tripleJoin, coordJoin]
      rw [this, hsymm.1]; rfl
    have hmz_j : LogConcaveEntropy278.Affine.mean ρ (Fin.natAdd (d + k) j) = 0 := by
      have : LogConcaveEntropy278.Affine.mean ρ (Fin.natAdd (d + k) j) =
          tripleZ (LogConcaveEntropy278.Affine.mean ρ) j := by
        conv_lhs => rw [← tripleJoin_eta (LogConcaveEntropy278.Affine.mean ρ)]
        simp [tripleJoin, coordJoin]
      rw [this, hsymm.1]; rfl
    simp only [hmz_i, hmz_j, sub_zero]
    have hi : Integrable (fun x : Vec ((d + k) + k) => (tripleZ x i * tripleZ x j) * ρ x) volume :=
      LogConcaveEntropy278.Affine.integrable_coord_mul hlaw hlog.moments
        (Fin.natAdd (d + k) i) (Fin.natAdd (d + k) j)
    exact hmarg_int (fun z => z i * z j) hi
  -- Apply `hpeak` to `gZ` and combine with `M₂ ≤ (8 e)^(2k) M₁^2`:
  have hp_gZ := hpeak k hk gZ hgZ_lc
  have hsup_eq : (⨆ z : Vec k, gZ z) = gZ 0 :=
    le_antisymm (ciSup_le hgZ_le_zero) (le_ciSup ⟨gZ 0, Set.forall_mem_range.mpr hgZ_le_zero⟩ 0)
  rw [hsup_eq, hgZ_zero_val, hcov_gZ] at hp_gZ
  have hM₂_le : M₂ ≤ (4 * Real.exp 1 * (2 : ℝ)) ^ (2 * k) * M₁ ^ 2 :=
    fiberMoment_upper hk hK hpB (j := 2) (by norm_num)
  have hB₀_det : Real.sqrt B₀.det ≤ C_KL ^ k * (M₂ / ((2 : ℝ) ^ k * M₁)) := by
    have hpos : 0 < (2 : ℝ) ^ k * M₁ / M₂ := by positivity
    rw [show (2 : ℝ) ^ k * M₁ / M₂ * Real.sqrt B₀.det =
        Real.sqrt B₀.det / (M₂ / ((2 : ℝ) ^ k * M₁)) by field_simp [hM₁_pos.ne', hM₂_pos.ne']] at hp_gZ
    rwa [div_le_iff₀ (by positivity)] at hp_gZ
  calc Real.sqrt B₀.det
      ≤ C_KL ^ k * (M₂ / ((2 : ℝ) ^ k * M₁)) := hB₀_det
    _ ≤ C_KL ^ k * (((4 * Real.exp 1 * (2 : ℝ)) ^ (2 * k) * M₁ ^ 2) / ((2 : ℝ) ^ k * M₁)) := by
        gcongr
    _ = (C_KL * 32 * Real.exp 1 ^ 2) ^ k * M₁ := by
        rw [show (4 * Real.exp 1 * (2 : ℝ)) ^ (2 * k) = (64 * Real.exp 1 ^ 2) ^ k by
          rw [pow_mul]; congr 1; ring]
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hsplit : (64 * Real.exp 1 ^ 2) ^ k = (2 : ℝ) ^ k * (32 * Real.exp 1 ^ 2) ^ k := by
          rw [← mul_pow]; congr 1; ring
        rw [hsplit]
        field_simp [h2k, hM₁_pos.ne']
        rw [mul_pow, mul_pow, mul_pow]
        ring

/-- **Data processing & entropy comparison**:
`√(det Σ) ≤ (C_KL * (12 e)³ * √(2πe)) ^ k * √(det (A + B₀))`. -/
theorem pair_det_sig_le_det_add {d k : ℕ} (hk : 1 ≤ k)
    {K : Set (Vec d × Vec k)} (hK : IsConvexBody (coordSplit d k ⁻¹' K))
    {b : Vec d} {Z_B : ℝ} {pB : Vec d → ℝ} (hpB : IsBaseTilt (baseProj K) b Z_B pB)
    {C_KL : ℝ} (hC_KL : 0 < C_KL)
    (hpeak : ∀ (m : ℕ), 1 ≤ m → ∀ (g : Vec m → ℝ), LogConcaveDensity g →
      (⨆ x : Vec m, g x) * Real.sqrt (LogConcaveEntropy278.Affine.cov g).det ≤ C_KL ^ m) :
    let M₁ := fiberMoment K pB 1
    let M₂ := fiberMoment K pB 2
    let p := fiberJointDensity K pB M₁
    let Sig := schurResidualCov p
    let ρ := pairDensity K b Z_B M₂
    let C := LogConcaveEntropy278.Affine.cov ρ
    let C_YU : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℝ :=
      C.submatrix (Fin.castAdd k ∘ finSumFinEquiv) (Fin.castAdd k ∘ finSumFinEquiv)
    let A : Matrix (Fin k) (Fin k) ℝ :=
      C_YU.toBlocks₂₂ - C_YU.toBlocks₂₁ * C_YU.toBlocks₁₁⁻¹ * C_YU.toBlocks₁₂
    let B₀ : Matrix (Fin k) (Fin k) ℝ := C.submatrix (Fin.natAdd (d + k)) (Fin.natAdd (d + k))
    Sig.PosDef ∧
      Real.sqrt Sig.det ≤
        (C_KL * (12 * Real.exp 1) ^ 3 * Real.sqrt (2 * Real.pi * Real.exp 1)) ^ k *
          Real.sqrt (A + B₀).det := by
  intro M₁ M₂ p Sig ρ C C_YU A B₀
  classical
  have hB := isConvexBody_baseProj hK
  obtain ⟨hcompK, hconvK, _⟩ := prod_convexBody_of_preimage hK
  obtain ⟨hnn_pB, hmeas_pB, hint_pB, M_pB, hle_pB⟩ := isBaseTilt_props hB hpB
  have hM₁_pos : 0 < M₁ := fiberMoment_pos hK hpB 1
  have hM₂_pos : 0 < M₂ := fiberMoment_pos hK hpB 2
  have hM₃_pos : 0 < fiberMoment K pB 3 := fiberMoment_pos hK hpB 3
  -- `p ∘ coordSplit d k` is a tilted body density on `coordSplit d k ⁻¹' K`!
  have hp_tilted : IsTiltedBodyDensity (coordSplit d k ⁻¹' K) 0 (coordJoin b 0) (Z_B * M₁)
      (p ∘ coordSplit d k) := by
    refine ⟨hK, Matrix.PosSemidef.zero, mul_pos hpB.posZ hM₁_pos, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : coordSplit d k x ∈ K := hx
      have hy : (coordSplit d k x).1 ∈ baseProj K := ⟨coordSplit d k x, hx', rfl⟩
      simp only [Function.comp_apply, p, fiberJointDensity]
      rw [ite_eq_left_iff.mpr (fun h => absurd hx' h), hpB.onBase _ hy]
      unfold tiltedExt quadForm
      rw [Matrix.zero_mulVec, show dot x 0 = 0 by simp [dot], neg_zero, zero_div, zero_sub]
      have hdot : dot (coordJoin b (0 : Vec k)) x = dot b (coordSplit d k x).1 := by
        conv_lhs => rw [← coordJoin_coordSplit x]
        rw [dot_coordJoin]; simp [dot]
      rw [hdot, mul_inv]; ring
    · intro x hx
      have hx' : coordSplit d k x ∉ K := hx
      simp only [Function.comp_apply, p, fiberJointDensity]
      exact ite_eq_right_iff.mpr (fun h => absurd h hx')
    · change (∫ x : Vec (d + k), p (LogConcaveEntropy278.split d k x)) = 1
      rw [LogConcaveEntropy278.integral_split p]
      have hint_p : Integrable p (volume.prod volume) := by
        have hcont_p : Continuous (fun q : Vec d × Vec k => M₁⁻¹ * (Z_B⁻¹ * Real.exp (-dot b q.1))) := by
          unfold dot; fun_prop
        have heq : p = K.indicator (fun q => M₁⁻¹ * (Z_B⁻¹ * Real.exp (-dot b q.1))) := by
          funext q; unfold p fiberJointDensity
          by_cases hq : q ∈ K
          · rw [ite_eq_left_iff.mpr (fun h => absurd hq h), Set.indicator_of_mem hq,
              hpB.onBase q.1 ⟨q, hq, rfl⟩]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hq), Set.indicator_of_notMem hq]
        rw [heq]
        exact (hcont_p.continuousOn.integrableOn_compact hcompK).integrable_indicator
          hcompK.isClosed.measurableSet
      rw [integral_prod _ hint_p]
      have hinner : ∀ y : Vec d, (∫ z : Vec k, p (y, z)) = M₁⁻¹ * (fiberVol K y * pB y) := fun y => by
        have heq : (fun z : Vec k => p (y, z)) = (fiberSlice K y).indicator (fun _ => M₁⁻¹ * pB y) := by
          funext z; unfold p fiberJointDensity fiberSlice
          by_cases hz : (y, z) ∈ K <;> simp [hz]
        rw [heq, integral_indicator_const _ (compact_convex_fiberSlice hK y).1.isClosed.measurableSet,
          smul_eq_mul]
        change fiberVol K y * (M₁⁻¹ * pB y) = _
        ring
      simp_rw [hinner]
      rw [integral_const_mul]
      have hM1 : (∫ y : Vec d, fiberVol K y * pB y) = M₁ := by
        dsimp [M₁, fiberMoment]; simp_rw [pow_one]
      rw [hM1, inv_mul_cancel₀ hM₁_pos.ne']
  have hp_lc : LogConcaveDensity (p ∘ coordSplit d k) := isTiltedBodyDensity_logConcave hp_tilted
  have hp_law : LogConcaveEntropy278.Law (volume.prod volume) p :=
    (LogConcaveEntropy278.law_split_iff p).mp hp_lc.law
  have hp_mom : LogConcaveEntropy278.JointMoments p :=
    LogConcaveEntropy278.jointMoments_iff.mpr hp_lc.moments
  have hCp_pd : (LogConcaveEntropy278.jointCov p).PosDef := hp_mom.posDef hp_law
  obtain ⟨hCp11_pd, _, hSig_pd, _, hSig_le⟩ := posDef_schur_properties hCp_pd
  have hSig_eq : Sig = (LogConcaveEntropy278.jointCov p).toBlocks₂₂ -
      (LogConcaveEntropy278.jointCov p).toBlocks₂₁ * (LogConcaveEntropy278.jointCov p).toBlocks₁₁⁻¹ *
      (LogConcaveEntropy278.jointCov p).toBlocks₁₂ := rfl
  rw [← hSig_eq] at hSig_pd hSig_le
  refine ⟨hSig_pd, ?_⟩
  -- Define `L := C_YU.toBlocks₂₁ * C_YU.toBlocks₁₁⁻¹` and `T(y, w) = w - L y`:
  let L : Matrix (Fin k) (Fin d) ℝ := C_YU.toBlocks₂₁ * C_YU.toBlocks₁₁⁻¹
  let T : Vec d × Vec k → Vec k := fun x => x.2 - L.mulVec x.1
  have hT_cont : Continuous T := by
    unfold T Matrix.mulVec dotProduct; fun_prop
  have hT_meas : Measurable T := hT_cont.measurable
  -- Define `p₀(y, w) = 1_K(y, w) * M₂⁻¹ * fiberVol K y * pB y` (law of `(Y₀, U + Z₀)` under `ρ`):
  let p₀ : Vec d × Vec k → ℝ := fun x => if x ∈ K then M₂⁻¹ * fiberVol K x.1 * pB x.1 else 0
  have hp₀_nn : ∀ x, 0 ≤ p₀ x := fun x => by
    dsimp [p₀]; split_ifs
    · exact mul_nonneg (mul_nonneg (inv_pos.mpr hM₂_pos).le (fiberVol_nonneg K x.1)) (hnn_pB x.1)
    · exact le_rfl
  have hp₀_meas : Measurable p₀ :=
    (((measurable_const.mul ((measurable_fiberVol hK).comp measurable_fst)).mul
      (hmeas_pB.comp measurable_fst))).ite hcompK.isClosed.measurableSet measurable_const
  have hp₀_bdd : ∀ x, p₀ x ≤ M₂⁻¹ * volume.real (Prod.snd '' K) * max M_pB 0 := fun x => by
    dsimp [p₀]; split_ifs
    · refine mul_le_mul (mul_le_mul_of_nonneg_left (fiberVol_le_snd hK x.1) (inv_pos.mpr hM₂_pos).le)
        ((hle_pB x.1).trans (le_max_left _ _)) (hnn_pB x.1)
        (mul_nonneg (inv_pos.mpr hM₂_pos).le ENNReal.toReal_nonneg)
    · exact mul_nonneg (mul_nonneg (inv_pos.mpr hM₂_pos).le ENNReal.toReal_nonneg) (le_max_right _ _)
  have hp₀_int : Integrable p₀ (volume.prod volume) := by
    refine ((integrableOn_const (C := M₂⁻¹ * volume.real (Prod.snd '' K) * max M_pB 0)
      hcompK.measure_lt_top.ne).integrable_indicator
      hcompK.isClosed.measurableSet).mono' hp₀_meas.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hp₀_nn x)]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact hp₀_bdd x
    · rw [Set.indicator_of_notMem hx]; dsimp [p₀]; simp [hx]
  have hp₀_mass : (∫ x, p₀ x ∂volume.prod volume) = 1 := by
    rw [integral_prod _ hp₀_int]
    have hinner : ∀ y : Vec d, (∫ w : Vec k, p₀ (y, w)) = M₂⁻¹ * ((fiberVol K y) ^ 2 * pB y) := fun y => by
      have heq : (fun w : Vec k => p₀ (y, w)) =
          (fiberSlice K y).indicator (fun _ => M₂⁻¹ * fiberVol K y * pB y) := by
        funext w; dsimp [p₀]; unfold fiberSlice
        by_cases hw : (y, w) ∈ K <;> simp [hw]
      rw [heq, integral_indicator_const _ (compact_convex_fiberSlice hK y).1.isClosed.measurableSet,
        smul_eq_mul]
      change fiberVol K y * (M₂⁻¹ * fiberVol K y * pB y) = _
      ring
    simp_rw [hinner]
    rw [integral_const_mul]
    change M₂⁻¹ * M₂ = 1
    exact inv_mul_cancel₀ hM₂_pos.ne'
  have hp₀_law : LogConcaveEntropy278.Law (volume.prod volume) p₀ := by
    obtain ⟨R_K, hR_K⟩ := hcompK.isBounded.exists_norm_le
    refine LogConcaveEntropy278.Affine.law_prod_of_ae_bounded_finiteSecondMoments
      hp₀_nn hp₀_mass (.of_forall hp₀_bdd) ?_ ?_
    · intro a
      refine (hp₀_int.const_mul ((max R_K 0) ^ 2)).mono'
        ((((measurable_pi_apply a).comp measurable_fst).pow_const 2).mul hp₀_meas).aestronglyMeasurable
        (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp₀_nn x))]
      by_cases hx : x ∈ K
      · refine mul_le_mul_of_nonneg_right ?_ (hp₀_nn x)
        have hcoord : |x.1 a| ≤ max R_K 0 :=
          (norm_le_pi_norm x.1 a).trans ((le_max_left _ _).trans ((hR_K x hx).trans (le_max_left _ _)))
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
      · have h0 : p₀ x = 0 := by dsimp [p₀]; simp [hx]
        rw [h0, mul_zero, mul_zero]
    · intro a
      refine (hp₀_int.const_mul ((max R_K 0) ^ 2)).mono'
        ((((measurable_pi_apply a).comp measurable_snd).pow_const 2).mul hp₀_meas).aestronglyMeasurable
        (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp₀_nn x))]
      by_cases hx : x ∈ K
      · refine mul_le_mul_of_nonneg_right ?_ (hp₀_nn x)
        have hcoord : |x.2 a| ≤ max R_K 0 :=
          (norm_le_pi_norm x.2 a).trans ((le_max_right _ _).trans ((hR_K x hx).trans (le_max_left _ _)))
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
      · have h0 : p₀ x = 0 := by dsimp [p₀]; simp [hx]
        rw [h0, mul_zero, mul_zero]
  -- Pushforward densities `q` and `q₀` under `T(y, w) = w - L y`:
  let q : Vec k → ℝ := fun r => ∫ y : Vec d, p (y, r + L.mulVec y)
  let q₀ : Vec k → ℝ := fun r => ∫ y : Vec d, p₀ (y, r + L.mulVec y)
  -- Helper: pushforward of ANY nonnegative integrable `g` on `Vec d × Vec k` under `T` has density `r ↦ ∫ y, g(y, r + L y)`!
  have hpush : ∀ (g : Vec d × Vec k → ℝ), (∀ x, 0 ≤ g x) → Integrable g (volume.prod volume) →
      (LogConcaveEntropy278.densityMeasure (volume.prod volume) g).map T =
        LogConcaveEntropy278.densityMeasure volume (fun r => ∫ y : Vec d, g (y, r + L.mulVec y)) := by
    intro g hg_nn hg_int
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply hT_meas hE,
      LogConcaveEntropy278.densityMeasure, LogConcaveEntropy278.densityMeasure,
      withDensity_apply _ (hT_meas hE), withDensity_apply _ hE]
    have hmeas_g : AEMeasurable (fun x : Vec d × Vec k =>
        (T ⁻¹' E).indicator (fun x => ENNReal.ofReal (g x)) x) (volume.prod volume) :=
      hg_int.aemeasurable.ennreal_ofReal.indicator (hT_meas hE)
    rw [← lintegral_indicator (hT_meas hE), lintegral_prod _ hmeas_g]
    have hshift : ∀ y : Vec d,
        (∫⁻ w : Vec k, (T ⁻¹' E).indicator (fun x => ENNReal.ofReal (g x)) (y, w)) =
        ∫⁻ r : Vec k, E.indicator (fun r => ENNReal.ofReal (g (y, r + L.mulVec y))) r := fun y => by
      rw [← MeasureTheory.lintegral_add_right_eq_self
        (fun r : Vec k => (T ⁻¹' E).indicator (fun x => ENNReal.ofReal (g x)) (y, r)) (L.mulVec y)]
      congr 1; funext r
      by_cases hr : r ∈ E
      · have hmem : (y, r + L.mulVec y) ∈ T ⁻¹' E := by simpa [T] using hr
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hr]
      · have hnot : (y, r + L.mulVec y) ∉ T ⁻¹' E := by simpa [T] using hr
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr]
    simp_rw [hshift]
    have hmeas_swap : AEMeasurable (fun q : Vec d × Vec k =>
        E.indicator (fun r => ENNReal.ofReal (g (q.1, r + L.mulVec q.1))) q.2) (volume.prod volume) := by
      let S_eq : Vec d × Vec k ≃ᵐ Vec d × Vec k :=
        { toFun := fun x => (x.1, x.2 + L.mulVec x.1)
          invFun := fun x => (x.1, x.2 - L.mulVec x.1)
          left_inv := fun ⟨y, r⟩ => by simp
          right_inv := fun ⟨y, w⟩ => by simp
          measurable_toFun := measurable_fst.prodMk (measurable_snd.add
            (by unfold Matrix.mulVec dotProduct; fun_prop : Continuous (fun x : Vec d × Vec k => L.mulVec x.1)).measurable)
          measurable_invFun := measurable_fst.prodMk (measurable_snd.sub
            (by unfold Matrix.mulVec dotProduct; fun_prop : Continuous (fun x : Vec d × Vec k => L.mulVec x.1)).measurable) }
      have hmp_S : MeasurePreserving S_eq (volume.prod volume) (volume.prod volume) := by
        refine ⟨S_eq.measurable, ?_⟩
        refine Measure.ext fun A hA => ?_
        rw [Measure.map_apply S_eq.measurable hA, Measure.prod_apply (S_eq.measurable hA),
          Measure.prod_apply hA]
        refine lintegral_congr fun y => ?_
        have hpre : Prod.mk y ⁻¹' (S_eq ⁻¹' A) = (fun r => r + L.mulVec y) ⁻¹' (Prod.mk y ⁻¹' A) := rfl
        rw [hpre, MeasureTheory.measure_preimage_add_right]
      have hg_comp : AEMeasurable (fun x : Vec d × Vec k => ENNReal.ofReal (g (S_eq x))) (volume.prod volume) :=
        hg_int.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving hmp_S.quasiMeasurePreserving
      have hpreE : MeasurableSet (Prod.snd ⁻¹' E : Set (Vec d × Vec k)) := measurable_snd hE
      have heq_ind : (fun q : Vec d × Vec k =>
          E.indicator (fun r => ENNReal.ofReal (g (q.1, r + L.mulVec q.1))) q.2) =
          (Prod.snd ⁻¹' E).indicator (fun x => ENNReal.ofReal (g (S_eq x))) := by
        funext ⟨y, r⟩; by_cases hr : r ∈ E <;> simp [S_eq, hr]
      rw [heq_ind]
      exact hg_comp.indicator hpreE
    rw [lintegral_lintegral_swap hmeas_swap]
    rw [← lintegral_indicator hE]
    -- Show `∫⁻ y, ofReal (g (y, r + L y)) = ofReal (∫ y, g (y, r + L y))` for a.e. `r`:
    have hg_shear_int : Integrable (fun x : Vec d × Vec k => g (x.1, x.2 + L.mulVec x.1))
        (volume.prod volume) := by
      let S_eq : Vec d × Vec k ≃ᵐ Vec d × Vec k :=
        { toFun := fun x => (x.1, x.2 + L.mulVec x.1)
          invFun := fun x => (x.1, x.2 - L.mulVec x.1)
          left_inv := fun ⟨y, r⟩ => by simp
          right_inv := fun ⟨y, w⟩ => by simp
          measurable_toFun := measurable_fst.prodMk (measurable_snd.add
            (by unfold Matrix.mulVec dotProduct; fun_prop : Continuous (fun x : Vec d × Vec k => L.mulVec x.1)).measurable)
          measurable_invFun := measurable_fst.prodMk (measurable_snd.sub
            (by unfold Matrix.mulVec dotProduct; fun_prop : Continuous (fun x : Vec d × Vec k => L.mulVec x.1)).measurable) }
      have hmp_S : MeasurePreserving S_eq (volume.prod volume) (volume.prod volume) := by
        refine ⟨S_eq.measurable, Measure.ext fun A hA => ?_⟩
        rw [Measure.map_apply S_eq.measurable hA, Measure.prod_apply (S_eq.measurable hA),
          Measure.prod_apply hA]
        refine lintegral_congr fun y => ?_
        have hpre : Prod.mk y ⁻¹' (S_eq ⁻¹' A) = (fun r => r + L.mulVec y) ⁻¹' (Prod.mk y ⁻¹' A) := rfl
        rw [hpre, MeasureTheory.measure_preimage_add_right]
      exact (hmp_S.integrable_comp_emb S_eq.measurableEmbedding).mpr hg_int
    refine lintegral_congr_ae ?_
    filter_upwards [hg_shear_int.prod_left_ae] with r hr
    by_cases hrE : r ∈ E
    · simp only [Set.indicator_of_mem hrE]
      exact (ofReal_integral_eq_lintegral_ofReal hr (.of_forall fun y => hg_nn _)).symm
    · simp [hrE]
  -- Helper: integral against `q` or `q₀`:
  have hpush_integral : ∀ (g : Vec d × Vec k → ℝ) (φ : Vec k → ℝ),
      (∀ x, 0 ≤ g x) → Integrable g (volume.prod volume) →
      Integrable (fun x : Vec d × Vec k => φ (T x) * g x) (volume.prod volume) →
      (∫ r : Vec k, φ r * (∫ y : Vec d, g (y, r + L.mulVec y))) =
        ∫ x : Vec d × Vec k, φ (T x) * g x ∂volume.prod volume := by
    intro g φ hg_nn hg_int hφg_int
    let S_eq : Vec d × Vec k ≃ᵐ Vec d × Vec k :=
      { toFun := fun x => (x.1, x.2 + L.mulVec x.1)
        invFun := fun x => (x.1, x.2 - L.mulVec x.1)
        left_inv := fun ⟨y, r⟩ => by simp
        right_inv := fun ⟨y, w⟩ => by simp
        measurable_toFun := measurable_fst.prodMk (measurable_snd.add
          (by unfold Matrix.mulVec dotProduct; fun_prop : Continuous (fun x : Vec d × Vec k => L.mulVec x.1)).measurable)
        measurable_invFun := measurable_fst.prodMk (measurable_snd.sub
          (by unfold Matrix.mulVec dotProduct; fun_prop : Continuous (fun x : Vec d × Vec k => L.mulVec x.1)).measurable) }
    have hmp_S : MeasurePreserving S_eq (volume.prod volume) (volume.prod volume) := by
      refine ⟨S_eq.measurable, Measure.ext fun A hA => ?_⟩
      rw [Measure.map_apply S_eq.measurable hA, Measure.prod_apply (S_eq.measurable hA),
        Measure.prod_apply hA]
      refine lintegral_congr fun y => ?_
      have hpre : Prod.mk y ⁻¹' (S_eq ⁻¹' A) = (fun r => r + L.mulVec y) ⁻¹' (Prod.mk y ⁻¹' A) := rfl
      rw [hpre, MeasureTheory.measure_preimage_add_right]
    have hcomp_int : Integrable (fun x : Vec d × Vec k => φ x.2 * g (x.1, x.2 + L.mulVec x.1))
        (volume.prod volume) := by
      have h1 := (hmp_S.integrable_comp_emb S_eq.measurableEmbedding).mpr hφg_int
      exact h1.congr (.of_forall fun ⟨y, r⟩ => by simp [S_eq, T])
    calc (∫ r : Vec k, φ r * (∫ y : Vec d, g (y, r + L.mulVec y)))
        = ∫ r : Vec k, ∫ y : Vec d, φ r * g (y, r + L.mulVec y) := by
          congr 1; funext r; rw [integral_const_mul]
      _ = ∫ x : Vec d × Vec k, φ x.2 * g (x.1, x.2 + L.mulVec x.1) ∂volume.prod volume :=
          (integral_prod_symm _ hcomp_int).symm
      _ = ∫ x : Vec d × Vec k, (fun w : Vec d × Vec k => φ (T w) * g w) (S_eq x) ∂volume.prod volume := by
          congr 1; funext ⟨y, r⟩; simp [S_eq, T]
      _ = ∫ x : Vec d × Vec k, φ (T x) * g x ∂volume.prod volume :=
          hmp_S.integral_comp S_eq.measurableEmbedding (fun w : Vec d × Vec k => φ (T w) * g w)
  -- Check `LogConcaveDensity q`:
  have hq_nonneg : ∀ r, 0 ≤ q r := fun r => integral_nonneg fun y => hp_law.nonneg _
  have hq_mass : (∫ r : Vec k, q r) = 1 := by
    have h1 := hpush_integral p (fun _ => 1) hp_law.nonneg hp_law.integrable
      (by simpa using hp_law.integrable)
    simpa [q, hp_law.mass] using h1
  have hq_upper : UpperSemicontinuous q := by
    obtain ⟨x_mode, _, hmax⟩ := hp_lc.mode
    set M_p := (p ∘ coordSplit d k) x_mode
    have hM_nn : 0 ≤ M_p := hp_lc.nonneg _
    refine upperSemicontinuous_integral_of_compact_support hB.1 hM_nn
      (fun y r => hp_law.nonneg _)
      (fun y r => by
        have := hmax (coordJoin y (r + L.mulVec y))
        simpa [Function.comp_apply, coordSplit_coordJoin] using this)
      (fun y hy r => by
        have hnot : (y, r + L.mulVec y) ∉ K := fun hm => hy ⟨_, hm, rfl⟩
        unfold p fiberJointDensity; simp [hnot])
      (fun y => by
        have hcont_r : Continuous (fun r : Vec k => coordJoin y (r + L.mulVec y)) :=
          (continuous_coordJoin d k).comp (continuous_const.prodMk (continuous_id.add continuous_const))
        intro r c hc
        have hc' : (p ∘ coordSplit d k) (coordJoin y (r + L.mulVec y)) < c := by
          simpa [Function.comp_apply, coordSplit_coordJoin] using hc
        filter_upwards [hcont_r.continuousAt.eventually (hp_lc.upper _ c hc')] with r' hr'
        simpa [Function.comp_apply, coordSplit_coordJoin] using hr')
      (fun r => by
        have hcont_y : Continuous (fun y : Vec d => coordJoin y (r + L.mulVec y)) := by
          refine (continuous_coordJoin d k).comp (continuous_id.prodMk (continuous_const.add ?_))
          unfold Matrix.mulVec dotProduct; fun_prop
        have hmeas_p : Measurable (fun y : Vec d => (p ∘ coordSplit d k) (coordJoin y (r + L.mulVec y))) :=
          hp_lc.upper.measurable.comp hcont_y.measurable
        simpa [Function.comp_apply, coordSplit_coordJoin] using hmeas_p)
  have hq_conc : ConcaveOn ℝ {r | 0 < q r} (fun r => Real.log (q r)) := by
    have hpl_step : ∀ r₁ r₂ : Vec k, ∀ l : ℝ, 0 < l → l < 1 →
        (q r₁) ^ l * (q r₂) ^ (1 - l) ≤ q (l • r₁ + (1 - l) • r₂) := by
      intro r₁ r₂ l hl0 hl1
      have hmeas_y : ∀ r : Vec k, Measurable (fun y : Vec d => ENNReal.ofReal (p (y, r + L.mulVec y))) :=
        fun r => by
          have hcont_y : Continuous (fun y : Vec d => coordJoin y (r + L.mulVec y)) := by
            refine (continuous_coordJoin d k).comp (continuous_id.prodMk (continuous_const.add ?_))
            unfold Matrix.mulVec dotProduct; fun_prop
          have h1 : Measurable (fun y : Vec d => ENNReal.ofReal ((p ∘ coordSplit d k) (coordJoin y (r + L.mulVec y)))) :=
            (hp_lc.upper.measurable.comp hcont_y.measurable).ennreal_ofReal
          have heq : (fun y : Vec d => ENNReal.ofReal ((p ∘ coordSplit d k) (coordJoin y (r + L.mulVec y)))) =
              fun y => ENNReal.ofReal (p (y, r + L.mulVec y)) := by
            funext y; simp [coordSplit_coordJoin]
          rwa [heq] at h1
      have hint_y : ∀ r : Vec k, Integrable (fun y : Vec d => p (y, r + L.mulVec y)) volume := by
        intro r
        obtain ⟨x_mode, _, hmax⟩ := hp_lc.mode
        have hcont_y : Continuous (fun y : Vec d => coordJoin y (r + L.mulVec y)) := by
          refine (continuous_coordJoin d k).comp (continuous_id.prodMk (continuous_const.add ?_))
          unfold Matrix.mulVec dotProduct; fun_prop
        have hm : Measurable (fun y : Vec d => p (y, r + L.mulVec y)) := by
          have h1 : Measurable (fun y : Vec d => (p ∘ coordSplit d k) (coordJoin y (r + L.mulVec y))) :=
            hp_lc.upper.measurable.comp hcont_y.measurable
          have heq : (fun y : Vec d => (p ∘ coordSplit d k) (coordJoin y (r + L.mulVec y))) =
              fun y => p (y, r + L.mulVec y) := by funext y; simp [coordSplit_coordJoin]
          rwa [heq] at h1
        refine ((integrableOn_const (C := (p ∘ coordSplit d k) x_mode) hB.1.measure_lt_top.ne).integrable_indicator
          hB.1.isClosed.measurableSet).mono' hm.aestronglyMeasurable (.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (hp_law.nonneg _)]
        by_cases hy : y ∈ baseProj K
        · rw [Set.indicator_of_mem hy]
          simpa [Function.comp_apply, coordSplit_coordJoin] using hmax (coordJoin y (r + L.mulVec y))
        · rw [Set.indicator_of_notMem hy]
          have hnot : (y, r + L.mulVec y) ∉ K := fun hm => hy ⟨_, hm, rfl⟩
          unfold p fiberJointDensity; simp [hnot]
      have hlint : ∀ r : Vec k, (∫⁻ y : Vec d, ENNReal.ofReal (p (y, r + L.mulVec y))) =
          ENNReal.ofReal (q r) := fun r =>
        (ofReal_integral_eq_lintegral_ofReal (hint_y r) (.of_forall fun y => hp_law.nonneg _)).symm
      have hpl := PDE.PrekopaLeindlerProof.ennreal_vec d hl0 hl1
        (hmeas_y r₁) (hmeas_y r₂) (hmeas_y (l • r₁ + (1 - l) • r₂)) fun y₁ y₂ => by
          rcases (hp_law.nonneg (y₁, r₁ + L.mulVec y₁)).eq_or_lt with h1 | h1
          · rw [← h1, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hl0, zero_mul]; exact bot_le
          · rcases (hp_law.nonneg (y₂, r₂ + L.mulVec y₂)).eq_or_lt with h2 | h2
            · rw [← h2, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (sub_pos.mpr hl1), mul_zero]
              exact bot_le
            · rw [ENNReal.ofReal_rpow_of_nonneg h1.le hl0.le,
                ENNReal.ofReal_rpow_of_nonneg h2.le (sub_nonneg.mpr hl1.le),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg h1.le _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hcomb : l • coordJoin y₁ (r₁ + L.mulVec y₁) + (1 - l) • coordJoin y₂ (r₂ + L.mulVec y₂) =
                  coordJoin (l • y₁ + (1 - l) • y₂) ((l • r₁ + (1 - l) • r₂) + L.mulVec (l • y₁ + (1 - l) • y₂)) := by
                rw [← coordJoin_smul, ← coordJoin_smul, ← coordJoin_add]
                congr 1
                rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; module
              have h1' : 0 < (p ∘ coordSplit d k) (coordJoin y₁ (r₁ + L.mulVec y₁)) := by
                simpa [Function.comp_apply, coordSplit_coordJoin] using h1
              have h2' : 0 < (p ∘ coordSplit d k) (coordJoin y₂ (r₂ + L.mulVec y₂)) := by
                simpa [Function.comp_apply, coordSplit_coordJoin] using h2
              have hpos3 := hp_lc.concave.1 h1' h2' hl0.le (sub_nonneg.mpr hl1.le) (add_sub_cancel l 1)
              have hconc := hp_lc.concave.2 h1' h2' hl0.le (sub_nonneg.mpr hl1.le) (add_sub_cancel l 1)
              rw [hcomb] at hpos3 hconc
              have hpos3' : 0 < p (l • y₁ + (1 - l) • y₂, l • r₁ + (1 - l) • r₂ + L.mulVec (l • y₁ + (1 - l) • y₂)) := by
                simpa [Function.comp_apply, coordSplit_coordJoin] using hpos3
              simp only [Function.comp_apply, coordSplit_coordJoin, smul_eq_mul] at hconc
              have hexp := Real.exp_le_exp.mpr hconc
              rw [Real.exp_add, mul_comm l, Real.exp_mul, mul_comm (1 - l), Real.exp_mul,
                Real.exp_log h1, Real.exp_log h2, Real.exp_log hpos3'] at hexp
              exact hexp
      rw [hlint r₁, hlint r₂, hlint _,
        ENNReal.ofReal_rpow_of_nonneg (hq_nonneg r₁) hl0.le,
        ENNReal.ofReal_rpow_of_nonneg (hq_nonneg r₂) (sub_nonneg.mpr hl1.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hq_nonneg r₁) _)] at hpl
      exact (ENNReal.ofReal_le_ofReal_iff (hq_nonneg _)).mp hpl
    refine ⟨?_, ?_⟩
    · intro r₁ hr₁ r₂ hr₂ a b ha hb hab
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hr₂
      rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hr₁
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hr₁ a) (Real.rpow_pos_of_pos hr₂ (1 - a)))
        (hpl_step r₁ r₂ a ha_pos (by linarith))
    · intro r₁ hr₁ r₂ hr₂ a b ha hb hab
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp
      rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hle := hpl_step r₁ r₂ a ha_pos (by linarith)
      have hpos_lhs : 0 < (q r₁) ^ a * (q r₂) ^ (1 - a) :=
        mul_pos (Real.rpow_pos_of_pos hr₁ a) (Real.rpow_pos_of_pos hr₂ (1 - a))
      have hlog_le := Real.log_le_log hpos_lhs hle
      rw [Real.log_mul (Real.rpow_pos_of_pos hr₁ a).ne' (Real.rpow_pos_of_pos hr₂ (1 - a)).ne',
        Real.log_rpow hr₁, Real.log_rpow hr₂] at hlog_le
      simpa only [smul_eq_mul] using hlog_le
  have hq_lc : LogConcaveDensity q := ⟨hq_nonneg, hq_mass, hq_upper, hq_conc⟩
  -- Compute `cov q` in terms of blocks of `jointCov p`, showing `Sig.det ≤ (cov q).det`:
  have hcov_q_ge : Sig.det ≤ (LogConcaveEntropy278.Affine.cov q).det := by
    have hcov_q_eq : LogConcaveEntropy278.Affine.cov q =
        (LogConcaveEntropy278.jointCov p).toBlocks₂₂ -
        (LogConcaveEntropy278.jointCov p).toBlocks₂₁ * L.transpose -
        L * (LogConcaveEntropy278.jointCov p).toBlocks₁₂ +
        L * (LogConcaveEntropy278.jointCov p).toBlocks₁₁ * L.transpose := by
      -- Helper for integrability of compactly supported continuous functions against `p`:
      have hint_p_cont : ∀ φ : Vec d × Vec k → ℝ, Continuous φ →
          Integrable (fun x => φ x * p x) (volume.prod volume) := fun φ hφ => by
        obtain ⟨Mφ, hMφ⟩ := hcompK.exists_bound_of_continuousOn hφ.continuousOn
        refine (hp_law.integrable.const_mul (max Mφ 0)).mono'
          (hφ.measurable.aestronglyMeasurable.mul hp_law.integrable.aestronglyMeasurable)
          (.of_forall fun x => ?_)
        by_cases hx : x ∈ K
        · rw [norm_mul, Real.norm_of_nonneg (hp_law.nonneg x)]
          exact mul_le_mul_of_nonneg_right ((hMφ x hx).trans (le_max_left _ _)) (hp_law.nonneg x)
        · have h0 : p x = 0 := by unfold p fiberJointDensity; simp [hx]
          rw [h0, mul_zero, norm_zero, mul_zero]
      -- Mean of `q`: `mean q i = jointMean p (.inr i) - (L *ᵥ (fun a => jointMean p (.inl a))) i`
      have hmean_q : ∀ i : Fin k, LogConcaveEntropy278.Affine.mean q i =
          LogConcaveEntropy278.jointMean p (.inr i) -
            ∑ a : Fin d, L i a * LogConcaveEntropy278.jointMean p (.inl a) := by
        intro i
        change (∫ r : Vec k, r i * q r) = _
        have h1 := hpush_integral p (fun r => r i) hp_law.nonneg hp_law.integrable
          (hint_p_cont (fun x => T x i) ((continuous_apply i).comp hT_cont))
        rw [h1]
        have hfn : (fun x : Vec d × Vec k => T x i * p x) =
            fun x => x.2 i * p x - ∑ a : Fin d, L i a * (x.1 a * p x) := by
          funext x; simp [T, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_mul, mul_assoc]
        rw [hfn, integral_sub (hint_p_cont (fun x => x.2 i) ((continuous_apply i).comp continuous_snd))
          (integrable_finsetSum _ fun a _ =>
            (hint_p_cont (fun x => x.1 a) ((continuous_apply a).comp continuous_fst)).const_mul _),
          integral_finsetSum _ fun a _ =>
            (hint_p_cont (fun x => x.1 a) ((continuous_apply a).comp continuous_fst)).const_mul _]
        simp_rw [integral_const_mul]
        rfl
      -- Centered residual under `p`: `T x - mean q = (x.2 - μ_Z) - L *ᵥ (x.1 - μ_Y)`:
      let μY : Vec d := fun a => LogConcaveEntropy278.jointMean p (.inl a)
      let μZ : Vec k := fun i => LogConcaveEntropy278.jointMean p (.inr i)
      have hcent_T : ∀ x i, T x i - LogConcaveEntropy278.Affine.mean q i =
          (x.2 i - μZ i) - ∑ a : Fin d, L i a * (x.1 a - μY a) := fun x i => by
        rw [hmean_q i]
        simp only [T, Pi.sub_apply, Matrix.mulVec, dotProduct, μY, μZ, mul_sub,
          Finset.sum_sub_distrib]
        ring
      ext i j
      change (∫ r : Vec k, (r i - LogConcaveEntropy278.Affine.mean q i) *
          (r j - LogConcaveEntropy278.Affine.mean q j) * q r) = _
      have h1 := hpush_integral p (fun r => (r i - LogConcaveEntropy278.Affine.mean q i) *
          (r j - LogConcaveEntropy278.Affine.mean q j)) hp_law.nonneg hp_law.integrable
        (hint_p_cont _ ((((continuous_apply i).comp hT_cont).sub continuous_const).mul
          (((continuous_apply j).comp hT_cont).sub continuous_const)))
      rw [h1]
      simp_rw [hcent_T]
      have hexp : (fun x : Vec d × Vec k =>
          ((x.2 i - μZ i) - ∑ a : Fin d, L i a * (x.1 a - μY a)) *
          ((x.2 j - μZ j) - ∑ b' : Fin d, L j b' * (x.1 b' - μY b')) * p x) =
          fun x => (x.2 i - μZ i) * (x.2 j - μZ j) * p x -
            (∑ b' : Fin d, L j b' * ((x.2 i - μZ i) * (x.1 b' - μY b') * p x)) -
            (∑ a : Fin d, L i a * ((x.1 a - μY a) * (x.2 j - μZ j) * p x)) +
            (∑ a : Fin d, ∑ b' : Fin d, (L i a * L j b') * ((x.1 a - μY a) * (x.1 b' - μY b') * p x)) := by
        funext x
        have h_alg : ∀ (A₁ B₁ C₁ D₁ P₁ : ℝ), (A₁ - C₁) * (B₁ - D₁) * P₁ =
            A₁ * B₁ * P₁ - A₁ * D₁ * P₁ - C₁ * B₁ * P₁ + C₁ * D₁ * P₁ := fun _ _ _ _ _ => by ring
        rw [h_alg]
        have h2 : (x.2 i - μZ i) * (∑ b' : Fin d, L j b' * (x.1 b' - μY b')) * p x =
            ∑ b' : Fin d, L j b' * ((x.2 i - μZ i) * (x.1 b' - μY b') * p x) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        have h3 : (∑ a : Fin d, L i a * (x.1 a - μY a)) * (x.2 j - μZ j) * p x =
            ∑ a : Fin d, L i a * ((x.1 a - μY a) * (x.2 j - μZ j) * p x) := by
          rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        have h4 : (∑ a : Fin d, L i a * (x.1 a - μY a)) * (∑ b' : Fin d, L j b' * (x.1 b' - μY b')) * p x =
            ∑ a : Fin d, ∑ b' : Fin d, (L i a * L j b') * ((x.1 a - μY a) * (x.1 b' - μY b') * p x) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => by ring
        rw [h2, h3, h4]
      have hI1 : Integrable (fun x : Vec d × Vec k => (x.2 i - μZ i) * (x.2 j - μZ j) * p x) (volume.prod volume) :=
        hint_p_cont _ ((((continuous_apply i).comp continuous_snd).sub continuous_const).mul
          (((continuous_apply j).comp continuous_snd).sub continuous_const))
      have hI2_each : ∀ b' : Fin d, Integrable (fun x : Vec d × Vec k =>
          L j b' * ((x.2 i - μZ i) * (x.1 b' - μY b') * p x)) (volume.prod volume) := fun b' =>
        (hint_p_cont _ ((((continuous_apply i).comp continuous_snd).sub continuous_const).mul
          (((continuous_apply b').comp continuous_fst).sub continuous_const))).const_mul (L j b')
      have hI3_each : ∀ a : Fin d, Integrable (fun x : Vec d × Vec k =>
          L i a * ((x.1 a - μY a) * (x.2 j - μZ j) * p x)) (volume.prod volume) := fun a =>
        (hint_p_cont _ ((((continuous_apply a).comp continuous_fst).sub continuous_const).mul
          (((continuous_apply j).comp continuous_snd).sub continuous_const))).const_mul (L i a)
      have hI4_each : ∀ a b' : Fin d, Integrable (fun x : Vec d × Vec k =>
          (L i a * L j b') * ((x.1 a - μY a) * (x.1 b' - μY b') * p x)) (volume.prod volume) := fun a b' =>
        (hint_p_cont _ ((((continuous_apply a).comp continuous_fst).sub continuous_const).mul
          (((continuous_apply b').comp continuous_fst).sub continuous_const))).const_mul (L i a * L j b')
      have hI2 : Integrable (fun x : Vec d × Vec k =>
          ∑ b' : Fin d, L j b' * ((x.2 i - μZ i) * (x.1 b' - μY b') * p x)) (volume.prod volume) :=
        integrable_finsetSum _ fun b' _ => hI2_each b'
      have hI3 : Integrable (fun x : Vec d × Vec k =>
          ∑ a : Fin d, L i a * ((x.1 a - μY a) * (x.2 j - μZ j) * p x)) (volume.prod volume) :=
        integrable_finsetSum _ fun a _ => hI3_each a
      have hI4 : Integrable (fun x : Vec d × Vec k =>
          ∑ a : Fin d, ∑ b' : Fin d, (L i a * L j b') * ((x.1 a - μY a) * (x.1 b' - μY b') * p x))
          (volume.prod volume) :=
        integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b' _ => hI4_each a b'
      have hI12 : Integrable (fun x : Vec d × Vec k =>
          (x.2 i - μZ i) * (x.2 j - μZ j) * p x -
          ∑ b' : Fin d, L j b' * ((x.2 i - μZ i) * (x.1 b' - μY b') * p x)) (volume.prod volume) := hI1.sub hI2
      have hI123 : Integrable (fun x : Vec d × Vec k =>
          ((x.2 i - μZ i) * (x.2 j - μZ j) * p x -
          ∑ b' : Fin d, L j b' * ((x.2 i - μZ i) * (x.1 b' - μY b') * p x)) -
          ∑ a : Fin d, L i a * ((x.1 a - μY a) * (x.2 j - μZ j) * p x)) (volume.prod volume) := hI12.sub hI3
      rw [hexp, integral_add hI123 hI4, integral_sub hI12 hI3, integral_sub hI1 hI2,
        integral_finsetSum _ (fun b' _ => hI2_each b'),
        integral_finsetSum _ (fun a _ => hI3_each a),
        integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b' _ => hI4_each a b')]
      simp_rw [integral_finsetSum _ (fun b' _ => hI4_each _ b'), integral_const_mul]
      -- Match each term with `Matrix.add_apply`, `Matrix.sub_apply`, `Matrix.mul_apply`:
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply,
        LogConcaveEntropy278.jointCov, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr]
      have hterm2 : (∑ b' : Fin d, L j b' * ∫ x : Vec d × Vec k, (x.2 i - μZ i) * (x.1 b' - μY b') * p x ∂volume.prod volume) =
          ∑ b' : Fin d, (∫ x : Vec d × Vec k, (x.2 i - LogConcaveEntropy278.jointMean p (.inr i)) *
            (x.1 b' - LogConcaveEntropy278.jointMean p (.inl b')) * p x ∂volume.prod volume) * L j b' :=
        Finset.sum_congr rfl fun b' _ => mul_comm _ _
      have hterm4 : (∑ a : Fin d, ∑ b' : Fin d, (L i a * L j b') *
            ∫ x : Vec d × Vec k, (x.1 a - μY a) * (x.1 b' - μY b') * p x ∂volume.prod volume) =
          ∑ b' : Fin d, (∑ a : Fin d, L i a *
            ∫ x : Vec d × Vec k, (x.1 a - LogConcaveEntropy278.jointMean p (.inl a)) *
              (x.1 b' - LogConcaveEntropy278.jointMean p (.inl b')) * p x ∂volume.prod volume) * L j b' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hterm2, hterm4]
    rw [hcov_q_eq]
    exact posDef_det_le_of_loewner hSig_pd (hSig_le L)
  -- Peak bound on `q`: `∀ r, q r ≤ C_KL ^ k / √(det Sig)`:
  have hq_peak : ∀ r : Vec k, q r ≤ C_KL ^ k / Real.sqrt Sig.det := by
    intro r
    have hpq := hpeak k hk q hq_lc
    have hle_sup : q r ≤ ⨆ r' : Vec k, q r' := by
      obtain ⟨_, _, hmax⟩ := hq_lc.mode
      exact le_ciSup ⟨_, Set.forall_mem_range.mpr hmax⟩ r
    have hdet_pos : 0 < Real.sqrt Sig.det := Real.sqrt_pos.mpr hSig_pd.det_pos
    have hsqrt_le : Real.sqrt Sig.det ≤ Real.sqrt (LogConcaveEntropy278.Affine.cov q).det :=
      Real.sqrt_le_sqrt hcov_q_ge
    rw [le_div_iff₀ hdet_pos]
    calc q r * Real.sqrt Sig.det
        ≤ (⨆ r' : Vec k, q r') * Real.sqrt (LogConcaveEntropy278.Affine.cov q).det :=
          mul_le_mul hle_sup hsqrt_le hdet_pos.le (le_trans (hq_nonneg r) hle_sup)
      _ ≤ C_KL ^ k := hpq
  -- Now establish `Law volume q₀`, `FiniteSecondMoments q₀`, and `cov q₀ = A + B₀`:
  have hq₀_nn : ∀ r, 0 ≤ q₀ r := fun r => integral_nonneg fun y => hp₀_nn _
  have hq₀_mass : (∫ r : Vec k, q₀ r) = 1 := by
    have h1 := hpush_integral p₀ (fun _ => 1) hp₀_nn hp₀_int (by simpa using hp₀_int)
    simpa [q₀, hp₀_mass] using h1
  have hq₀_supp : ∀ r ∉ T '' K, q₀ r = 0 := fun r hr => by
    dsimp [q₀]
    have h0 : (fun y : Vec d => p₀ (y, r + L.mulVec y)) = fun _ => 0 := by
      funext y
      have hnot : (y, r + L.mulVec y) ∉ K := fun hm => hr ⟨(y, r + L.mulVec y), hm, by simp [T]⟩
      dsimp [p₀]; simp [hnot]
    rw [h0, integral_zero]
  have hq₀_bdd : ∀ r, q₀ r ≤ M₂⁻¹ * volume.real (Prod.snd '' K) * max M_pB 0 * volume.real (baseProj K) := by
    intro r
    dsimp [q₀]
    have hsub : ∀ y, p₀ (y, r + L.mulVec y) ≤
        (baseProj K).indicator (fun _ => M₂⁻¹ * volume.real (Prod.snd '' K) * max M_pB 0) y := fun y => by
      by_cases hy : y ∈ baseProj K
      · rw [Set.indicator_of_mem hy]; exact hp₀_bdd _
      · rw [Set.indicator_of_notMem hy]
        have hnot : (y, r + L.mulVec y) ∉ K := fun hm => hy ⟨_, hm, rfl⟩
        dsimp [p₀]; simp [hnot]
    by_cases hi : Integrable (fun y : Vec d => p₀ (y, r + L.mulVec y)) volume
    · calc (∫ y : Vec d, p₀ (y, r + L.mulVec y))
          ≤ ∫ y : Vec d, (baseProj K).indicator
              (fun _ => M₂⁻¹ * volume.real (Prod.snd '' K) * max M_pB 0) y :=
            integral_mono hi
              ((integrableOn_const hB.1.measure_lt_top.ne).integrable_indicator hB.1.isClosed.measurableSet)
              hsub
        _ = M₂⁻¹ * volume.real (Prod.snd '' K) * max M_pB 0 * volume.real (baseProj K) := by
            rw [integral_indicator_const _ hB.1.isClosed.measurableSet, smul_eq_mul, mul_comm]
    · rw [integral_undef hi]
      exact mul_nonneg (mul_nonneg (mul_nonneg (inv_pos.mpr hM₂_pos).le ENNReal.toReal_nonneg)
        (le_max_right _ _)) ENNReal.toReal_nonneg
  have hq₀_int : Integrable q₀ volume := by
    refine Integrable.of_integral_ne_zero (by rw [hq₀_mass]; exact one_ne_zero)
  have hq₀_mom : LogConcaveEntropy278.Affine.FiniteSecondMoments q₀ := by
    have hTK_comp : IsCompact (T '' K) := hcompK.image hT_cont
    obtain ⟨R_T, hR_T⟩ := hTK_comp.isBounded.exists_norm_le
    intro i
    refine (hq₀_int.const_mul ((max R_T 0) ^ 2)).mono'
      (((measurable_pi_apply i).pow_const 2).aemeasurable.mul hq₀_int.aemeasurable).aestronglyMeasurable
      (.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq₀_nn r))]
    by_cases hr : r ∈ T '' K
    · refine mul_le_mul_of_nonneg_right ?_ (hq₀_nn r)
      have hcoord : |r i| ≤ max R_T 0 := (norm_le_pi_norm r i).trans ((hR_T r hr).trans (le_max_left _ _))
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
    · rw [hq₀_supp r hr, mul_zero, mul_zero]
  have hq₀_law : LogConcaveEntropy278.Law volume q₀ :=
    LogConcaveEntropy278.Affine.law_of_bounded_finiteSecondMoments hq₀_nn hq₀_mass hq₀_bdd hq₀_mom
  -- Compute `cov q₀ = A + B₀`:
  have hcov_q₀ : LogConcaveEntropy278.Affine.cov q₀ = A + B₀ := by
    have hρ := isTiltedBodyDensity_pairDensity hK hpB
    have hlog_ρ := isTiltedBodyDensity_logConcave hρ
    have hlaw_ρ := hlog_ρ.law
    have hsymm := pairDensity_z_symm hK hpB
    -- Bridge integral under `q₀` to integral under `ρ`:
    -- For continuous `φ : Vec k → ℝ`, `∫ r, φ r * q₀ r = ∫ x, φ (tripleU x + tripleZ x - L (tripleY x)) * ρ x`!
    have hbridge : ∀ φ : Vec k → ℝ, Continuous φ →
        (∫ r : Vec k, φ r * q₀ r) =
          ∫ x : Vec ((d + k) + k), φ (tripleU x + tripleZ x - L.mulVec (tripleY x)) * ρ x := by
      intro φ hφ
      have hint_φp₀ : Integrable (fun x : Vec d × Vec k => φ (T x) * p₀ x) (volume.prod volume) := by
        obtain ⟨Mφ, hMφ⟩ := (hcompK.image hT_cont).exists_bound_of_continuousOn hφ.continuousOn
        refine (hp₀_int.const_mul (max Mφ 0)).mono'
          ((hφ.comp hT_cont).measurable.mul hp₀_meas).aestronglyMeasurable (.of_forall fun x => ?_)
        by_cases hx : x ∈ K
        · rw [norm_mul, Real.norm_of_nonneg (hp₀_nn x)]
          exact mul_le_mul_of_nonneg_right ((hMφ (T x) ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (hp₀_nn x)
        · have h0 : p₀ x = 0 := by dsimp [p₀]; simp [hx]
          rw [h0, mul_zero, norm_zero, mul_zero]
      rw [hpush_integral p₀ φ hp₀_nn hp₀_int hint_φp₀]
      have hcont_uz : Continuous (fun x : Vec ((d + k) + k) =>
          φ (tripleU x + tripleZ x - L.mulVec (tripleY x))) := by
        refine hφ.comp (((continuous_tripleU d k).add (continuous_tripleZ d k)).sub ?_)
        have hLy : Continuous (fun y : Vec d => L.mulVec y) := by
          unfold Matrix.mulVec dotProduct; fun_prop
        exact hLy.comp (continuous_tripleY d k)
      have hint_φρ : Integrable (fun x : Vec ((d + k) + k) =>
          φ (tripleU x + tripleZ x - L.mulVec (tripleY x)) * ρ x) volume := by
        obtain ⟨Mφ, hMφ⟩ := hρ.body.1.exists_bound_of_continuousOn hcont_uz.continuousOn
        refine (hlaw_ρ.integrable.const_mul (max Mφ 0)).mono'
          (hcont_uz.measurable.mul hlog_ρ.upper.measurable).aestronglyMeasurable
          (.of_forall fun x => ?_)
        by_cases hx : x ∈ pairBody K
        · rw [norm_mul, Real.norm_of_nonneg (hlog_ρ.nonneg x)]
          exact mul_le_mul_of_nonneg_right ((hMφ x hx).trans (le_max_left _ _)) (hlog_ρ.nonneg x)
        · have hoff : ρ x = 0 := hρ.offBody x hx
          change ‖φ (tripleU x + tripleZ x - L.mulVec (tripleY x)) * ρ x‖ ≤ max Mφ 0 * ρ x
          rw [hoff, mul_zero, norm_zero, mul_zero]
      rw [integral_prod _ hint_φp₀, integral_triple hint_φρ]
      congr 1; funext y
      have hdot_y : ∀ u z : Vec k, dot (tripleJoin b 0 0) (tripleJoin y u z) = dot b y := fun u z => by
        rw [dot_tripleJoin]; simp [dot]
      have hval : ∀ u z : Vec k,
          tiltedExt 0 (tripleJoin b 0 0) (Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂) (tripleJoin y u z) =
            (2 : ℝ) ^ k * M₂⁻¹ * (Z_B⁻¹ * Real.exp (-dot b y)) := fun u z => by
        unfold tiltedExt quadForm
        rw [Matrix.zero_mulVec, show dot (tripleJoin y u z) 0 = 0 by simp [dot],
          neg_zero, zero_div, zero_sub, hdot_y u z]
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hpB.posZ.ne', hM₂_pos.ne', h2k]
      by_cases hy : y ∈ baseProj K
      · have hfn : (fun p : Vec k × Vec k =>
            φ (tripleU (tripleJoin y p.1 p.2) + tripleZ (tripleJoin y p.1 p.2) -
                L.mulVec (tripleY (tripleJoin y p.1 p.2))) * ρ (tripleJoin y p.1 p.2)) =
            fun p => (fun q : Vec k × Vec k =>
              if q.1 ∈ fiberSlice K y ∧ q.2 ∈ fiberSlice K y then
                φ (q.1 - L.mulVec y) * ((2 : ℝ) ^ k * M₂⁻¹ * pB y) else 0) (p.1 + p.2, p.1 - p.2) := by
          funext ⟨u, z⟩
          simp only [tripleY_join, tripleU_join, tripleZ_join]
          by_cases h1 : u + z ∈ fiberSlice K y ∧ u - z ∈ fiberSlice K y
          · have hmem : tripleJoin y u z ∈ pairBody K := by
              have h1a : (y, u + z) ∈ K := h1.1
              have h1b : (y, u - z) ∈ K := h1.2
              simp [pairBody, h1a, h1b]
            have hon : ρ (tripleJoin y u z) =
                tiltedExt 0 (tripleJoin b 0 0) (Z_B * ((2 : ℝ) ^ k)⁻¹ * M₂) (tripleJoin y u z) :=
              hρ.onBody _ hmem
            rw [hon, hval u z, ← hpB.onBase y hy, ite_eq_left_iff.mpr (fun h => absurd h1 h)]
          · have hnot : tripleJoin y u z ∉ pairBody K := fun hmem =>
              h1 ⟨by simpa [pairBody, fiberSlice] using hmem.1,
                by simpa [pairBody, fiberSlice] using hmem.2⟩
            have hoff : ρ (tripleJoin y u z) = 0 := hρ.offBody _ hnot
            rw [hoff, mul_zero, ite_eq_right_iff.mpr (fun h => absurd h h1)]
        rw [hfn, integral_sum_diff (fun q : Vec k × Vec k =>
          if q.1 ∈ fiberSlice K y ∧ q.2 ∈ fiberSlice K y then
            φ (q.1 - L.mulVec y) * ((2 : ℝ) ^ k * M₂⁻¹ * pB y) else 0)]
        have hprod_eq : (fun q : Vec k × Vec k =>
            if q.1 ∈ fiberSlice K y ∧ q.2 ∈ fiberSlice K y then
              φ (q.1 - L.mulVec y) * ((2 : ℝ) ^ k * M₂⁻¹ * pB y) else 0) =
            fun q => ((fiberSlice K y).indicator (fun w₁ => φ (w₁ - L.mulVec y) * ((2 : ℝ) ^ k * M₂⁻¹ * pB y)) q.1) *
              ((fiberSlice K y).indicator (fun _ => (1 : ℝ)) q.2) := by
          funext ⟨w₁, w₂⟩
          by_cases h1 : w₁ ∈ fiberSlice K y <;> by_cases h2 : w₂ ∈ fiberSlice K y <;> simp [h1, h2]
        rw [hprod_eq, integral_prod_mul,
          integral_indicator_const _ (compact_convex_fiberSlice hK y).1.isClosed.measurableSet,
          smul_eq_mul, mul_one]
        change (∫ w : Vec k, φ (w - L.mulVec y) * p₀ (y, w)) =
          ((2 : ℝ) ^ k)⁻¹ * ((∫ w₁ : Vec k, (fiberSlice K y).indicator
            (fun w₁ => φ (w₁ - L.mulVec y) * ((2 : ℝ) ^ k * M₂⁻¹ * pB y)) w₁) * fiberVol K y)
        rw [← integral_mul_const, ← integral_const_mul]
        congr 1; funext w
        dsimp [p₀]
        by_cases hw : w ∈ fiberSlice K y
        · have hw' : (y, w) ∈ K := hw
          rw [ite_eq_left_iff.mpr (fun h => absurd hw' h), Set.indicator_of_mem hw]
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2k]
        · have hw' : (y, w) ∉ K := hw
          rw [ite_eq_right_iff.mpr (fun h => absurd h hw'), Set.indicator_of_notMem hw]
          simp
      · have h0_l : (fun w : Vec k => φ (T (y, w)) * p₀ (y, w)) = fun _ => 0 := by
          funext w
          have hnot : (y, w) ∉ K := fun hm => hy ⟨_, hm, rfl⟩
          dsimp [p₀]; simp [hnot]
        have h0_r : (fun p : Vec k × Vec k =>
            φ (tripleU (tripleJoin y p.1 p.2) + tripleZ (tripleJoin y p.1 p.2) -
                L.mulVec (tripleY (tripleJoin y p.1 p.2))) * ρ (tripleJoin y p.1 p.2)) = fun _ => 0 := by
          funext ⟨u, z⟩
          have hnot : tripleJoin y u z ∉ pairBody K := fun hm =>
            hy ⟨(y, u + z), by simpa [pairBody] using hm.1, rfl⟩
          have hoff : ρ (tripleJoin y u z) = 0 := hρ.offBody _ hnot
          rw [hoff, mul_zero]
        rw [h0_l, h0_r, integral_zero, integral_zero]
    -- Now compute `mean q₀` and `cov q₀` via `hbridge`!
    set a := LogConcaveEntropy278.Affine.mean ρ
    have hmean_q₀ : ∀ i : Fin k, LogConcaveEntropy278.Affine.mean q₀ i =
        tripleU a i - (L.mulVec (tripleY a)) i := by
      intro i
      change (∫ r : Vec k, r i * q₀ r) = _
      rw [hbridge (fun r => r i) (continuous_apply i)]
      have hcoord_y : ∀ (w : Vec ((d + k) + k)) (m : Fin d),
          tripleY w m = w (Fin.castAdd k (Fin.castAdd k m)) := fun w m => by
        conv_rhs => rw [← tripleJoin_eta w]; simp [tripleJoin, coordJoin]
      have hcoord_u : ∀ (w : Vec ((d + k) + k)) (m : Fin k),
          tripleU w m = w (Fin.castAdd k (Fin.natAdd d m)) := fun w m => by
        conv_rhs => rw [← tripleJoin_eta w]; simp [tripleJoin, coordJoin]
      have hcoord_z : ∀ (w : Vec ((d + k) + k)) (m : Fin k),
          tripleZ w m = w (Fin.natAdd (d + k) m) := fun w m => by
        conv_rhs => rw [← tripleJoin_eta w]; simp [tripleJoin, coordJoin]
      have hfn : (fun x : Vec ((d + k) + k) =>
          (tripleU x + tripleZ x - L.mulVec (tripleY x)) i * ρ x) =
          fun x => (x (Fin.castAdd k (Fin.natAdd d i)) * ρ x + x (Fin.natAdd (d + k) i) * ρ x) -
            ∑ m : Fin d, L i m * (x (Fin.castAdd k (Fin.castAdd k m)) * ρ x) := by
        funext x
        simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, hcoord_y, hcoord_u,
          hcoord_z, sub_mul, add_mul, Finset.sum_mul, mul_assoc]
      have hadd_int : Integrable (fun x : Vec ((d + k) + k) =>
          x (Fin.castAdd k (Fin.natAdd d i)) * ρ x + x (Fin.natAdd (d + k) i) * ρ x) volume :=
        (LogConcaveEntropy278.Affine.integrable_coord hlaw_ρ hlog_ρ.moments _).add
          (LogConcaveEntropy278.Affine.integrable_coord hlaw_ρ hlog_ρ.moments _)
      rw [hfn, integral_sub hadd_int
          (integrable_finsetSum _ fun m _ =>
            (LogConcaveEntropy278.Affine.integrable_coord hlaw_ρ hlog_ρ.moments _).const_mul _),
        integral_add
          (LogConcaveEntropy278.Affine.integrable_coord hlaw_ρ hlog_ρ.moments _)
          (LogConcaveEntropy278.Affine.integrable_coord hlaw_ρ hlog_ρ.moments _),
        integral_finsetSum _ fun m _ =>
          (LogConcaveEntropy278.Affine.integrable_coord hlaw_ρ hlog_ρ.moments _).const_mul _]
      simp_rw [integral_const_mul]
      change (a (Fin.castAdd k (Fin.natAdd d i)) + a (Fin.natAdd (d + k) i)) -
        ∑ m : Fin d, L i m * a (Fin.castAdd k (Fin.castAdd k m)) = _
      rw [← hcoord_u a i, ← hcoord_z a i, hsymm.1]
      simp only [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, hcoord_y]
    -- Compute `cov q₀ i j`:
    have hC_YU_pd : C_YU.PosDef :=
      (hlog_ρ.positive_covariance.submatrix (Fin.castAdd_injective (d + k) k)).submatrix
        (finSumFinEquiv (m := d) (n := k)).injective
    have hC_YU_symm : C_YU.transpose = C_YU := isHermitian_transpose_eq hC_YU_pd.isHermitian
    have hC11_pd : C_YU.toBlocks₁₁.PosDef := (posDef_schur_properties hC_YU_pd).1
    have hC11inv_symm : (C_YU.toBlocks₁₁⁻¹).transpose = C_YU.toBlocks₁₁⁻¹ :=
      isHermitian_transpose_eq hC11_pd.isHermitian.inv
    have hC21_tr : C_YU.toBlocks₂₁.transpose = C_YU.toBlocks₁₂ := by
      ext m n
      have := congrFun (congrFun hC_YU_symm (.inl m)) (.inr n)
      simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using this
    have hL_alg : C_YU.toBlocks₂₂ - C_YU.toBlocks₂₁ * L.transpose - L * C_YU.toBlocks₁₂ +
        L * C_YU.toBlocks₁₁ * L.transpose = A := by
      dsimp [A, L]
      rw [Matrix.transpose_mul, hC11inv_symm, hC21_tr,
        Matrix.mul_assoc C_YU.toBlocks₂₁ C_YU.toBlocks₁₁⁻¹ C_YU.toBlocks₁₁,
        posDef_inv_mul hC11_pd, Matrix.mul_one, ← Matrix.mul_assoc C_YU.toBlocks₂₁ C_YU.toBlocks₁₁⁻¹ C_YU.toBlocks₁₂]
      abel
    ext i j
    change (∫ r : Vec k, (r i - LogConcaveEntropy278.Affine.mean q₀ i) *
        (r j - LogConcaveEntropy278.Affine.mean q₀ j) * q₀ r) = (A + B₀) i j
    rw [hbridge (fun r => (r i - LogConcaveEntropy278.Affine.mean q₀ i) *
        (r j - LogConcaveEntropy278.Affine.mean q₀ j))
      (((continuous_apply i).sub continuous_const).mul ((continuous_apply j).sub continuous_const))]
    have hcoord_y : ∀ (w : Vec ((d + k) + k)) (m : Fin d),
        tripleY w m = w (Fin.castAdd k (Fin.castAdd k m)) := fun w m => by
      conv_rhs => rw [← tripleJoin_eta w]; simp [tripleJoin, coordJoin]
    have hcoord_u : ∀ (w : Vec ((d + k) + k)) (m : Fin k),
        tripleU w m = w (Fin.castAdd k (Fin.natAdd d m)) := fun w m => by
      conv_rhs => rw [← tripleJoin_eta w]; simp [tripleJoin, coordJoin]
    have hcoord_z : ∀ (w : Vec ((d + k) + k)) (m : Fin k),
        tripleZ w m = w (Fin.natAdd (d + k) m) := fun w m => by
      conv_rhs => rw [← tripleJoin_eta w]; simp [tripleJoin, coordJoin]
    -- Write `(tripleU x + tripleZ x - L (tripleY x)) i - mean q₀ i` as `((x - a)_u - L (x - a)_y) + (x - a)_z`:
    let dU : Vec ((d + k) + k) → Fin k → ℝ := fun x m => (x - a) (Fin.castAdd k (Fin.natAdd d m))
    let dY : Vec ((d + k) + k) → Fin d → ℝ := fun x m => (x - a) (Fin.castAdd k (Fin.castAdd k m))
    let dZ : Vec ((d + k) + k) → Fin k → ℝ := fun x m => (x - a) (Fin.natAdd (d + k) m)
    have hres_eq : ∀ x m, (tripleU x + tripleZ x - L.mulVec (tripleY x)) m -
        LogConcaveEntropy278.Affine.mean q₀ m =
        (dU x m - ∑ r' : Fin d, L m r' * dY x r') + dZ x m := fun x m => by
      rw [hmean_q₀ m]
      have hza : a (Fin.natAdd (d + k) m) = 0 := by rw [← hcoord_z a m, hsymm.1]; rfl
      simp only [dU, dY, dZ, Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, hcoord_y,
        hcoord_u, hcoord_z, hza, sub_zero, mul_sub, Finset.sum_sub_distrib]
      ring
    simp_rw [hres_eq]
    have hC_int : ∀ p q : Fin ((d + k) + k),
        Integrable (fun x => (x - a) p * (x - a) q * ρ x) volume :=
      fun p q => LogConcaveEntropy278.Affine.integrable_shifted_mul hlaw_ρ hlog_ρ.moments a p q
    have hC_val : ∀ p q : Fin ((d + k) + k),
        (∫ x, (x - a) p * (x - a) q * ρ x) = C p q := fun _ _ => rfl
    -- Cross terms with `dZ` integrate to `0` by `hsymm.2`!
    have hcross_UZ : ∀ m n : Fin k, (∫ x, dU x m * dZ x n * ρ x) = 0 := fun m n =>
      (hC_val _ _).trans (hsymm.2 (Fin.natAdd d m) n).1
    have hcross_ZU : ∀ m n : Fin k, (∫ x, dZ x m * dU x n * ρ x) = 0 := fun m n =>
      (hC_val _ _).trans (hsymm.2 (Fin.natAdd d n) m).2
    have hcross_YZ : ∀ m : Fin d, ∀ n : Fin k, (∫ x, dY x m * dZ x n * ρ x) = 0 := fun m n =>
      (hC_val _ _).trans (hsymm.2 (Fin.castAdd k m) n).1
    have hcross_ZY : ∀ m : Fin k, ∀ n : Fin d, (∫ x, dZ x m * dY x n * ρ x) = 0 := fun m n =>
      (hC_val _ _).trans (hsymm.2 (Fin.castAdd k n) m).2
    -- Expand `((dU i - ∑ L i r' dY r') + dZ i) * ((dU j - ∑ L j s' dY s') + dZ j) * ρ`:
    let fA : Vec ((d + k) + k) → ℝ := fun x =>
      (dU x i - ∑ r' : Fin d, L i r' * dY x r') * (dU x j - ∑ s' : Fin d, L j s' * dY x s') * ρ x
    let fAZ : Vec ((d + k) + k) → ℝ := fun x =>
      (dU x i - ∑ r' : Fin d, L i r' * dY x r') * dZ x j * ρ x
    let fZA : Vec ((d + k) + k) → ℝ := fun x =>
      dZ x i * (dU x j - ∑ s' : Fin d, L j s' * dY x s') * ρ x
    let fZ : Vec ((d + k) + k) → ℝ := fun x => dZ x i * dZ x j * ρ x
    have hfA_eq_fn : fA = fun x => dU x i * dU x j * ρ x -
        (∑ s' : Fin d, L j s' * (dU x i * dY x s' * ρ x)) -
        (∑ r' : Fin d, L i r' * (dY x r' * dU x j * ρ x)) +
        (∑ r' : Fin d, ∑ s' : Fin d, (L i r' * L j s') * (dY x r' * dY x s' * ρ x)) := by
      funext x; dsimp [fA]
      have h_alg : ∀ (A₁ B₁ C₁ D₁ P₁ : ℝ), (A₁ - C₁) * (B₁ - D₁) * P₁ =
          A₁ * B₁ * P₁ - A₁ * D₁ * P₁ - C₁ * B₁ * P₁ + C₁ * D₁ * P₁ := fun _ _ _ _ _ => by ring
      rw [h_alg]
      have h1 : dU x i * (∑ s' : Fin d, L j s' * dY x s') * ρ x =
          ∑ s' : Fin d, L j s' * (dU x i * dY x s' * ρ x) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      have h2 : (∑ r' : Fin d, L i r' * dY x r') * dU x j * ρ x =
          ∑ r' : Fin d, L i r' * (dY x r' * dU x j * ρ x) := by
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      have h3 : (∑ r' : Fin d, L i r' * dY x r') * (∑ s' : Fin d, L j s' * dY x s') * ρ x =
          ∑ r' : Fin d, ∑ s' : Fin d, (L i r' * L j s') * (dY x r' * dY x s' * ρ x) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2, h3]
    have hfA_int : Integrable fA volume := by
      rw [hfA_eq_fn]
      exact (((hC_int _ _).sub (integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _)).sub
        (integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _)).add
        (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _)
    have hfAZ_int : Integrable fAZ volume := by
      have heq : fAZ = fun x => dU x i * dZ x j * ρ x -
          ∑ r' : Fin d, L i r' * (dY x r' * dZ x j * ρ x) := by
        funext x; dsimp [fAZ]; simp only [sub_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact (hC_int _ _).sub (integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _)
    have hfZA_int : Integrable fZA volume := by
      have heq : fZA = fun x => dZ x i * dU x j * ρ x -
          ∑ s' : Fin d, L j s' * (dZ x i * dY x s' * ρ x) := by
        funext x; dsimp [fZA]; simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact (hC_int _ _).sub (integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _)
    have hfZ_int : Integrable fZ volume := hC_int _ _
    have hsplit_all : (fun x => ((dU x i - ∑ r' : Fin d, L i r' * dY x r') + dZ x i) *
        ((dU x j - ∑ s' : Fin d, L j s' * dY x s') + dZ x j) * ρ x) =
        fun x => ((fA x + fAZ x) + fZA x) + fZ x := by
      funext x; dsimp [fA, fAZ, fZA, fZ]; ring
    have hf12 : Integrable (fun x => fA x + fAZ x) volume := hfA_int.add hfAZ_int
    have hf123 : Integrable (fun x => (fA x + fAZ x) + fZA x) volume := hf12.add hfZA_int
    rw [hsplit_all, integral_add hf123 hfZ_int, integral_add hf12 hfZA_int,
      integral_add hfA_int hfAZ_int]
    have hAZ_0 : (∫ x, fAZ x) = 0 := by
      have heq : fAZ = fun x => dU x i * dZ x j * ρ x -
          ∑ r' : Fin d, L i r' * (dY x r' * dZ x j * ρ x) := by
        funext x; dsimp [fAZ]; simp only [sub_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, integral_sub (hC_int _ _) (integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _),
        integral_finsetSum _ fun _ _ => (hC_int _ _).const_mul _, hcross_UZ]
      have hsum0 : (∑ r' : Fin d, ∫ x, L i r' * (dY x r' * dZ x j * ρ x)) = 0 :=
        Finset.sum_eq_zero fun r' _ => by rw [integral_const_mul, hcross_YZ, mul_zero]
      rw [hsum0, sub_self]
    have hZA_0 : (∫ x, fZA x) = 0 := by
      have heq : fZA = fun x => dZ x i * dU x j * ρ x -
          ∑ s' : Fin d, L j s' * (dZ x i * dY x s' * ρ x) := by
        funext x; dsimp [fZA]; simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, integral_sub (hC_int _ _) (integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _),
        integral_finsetSum _ fun _ _ => (hC_int _ _).const_mul _, hcross_ZU]
      have hsum0 : (∑ s' : Fin d, ∫ x, L j s' * (dZ x i * dY x s' * ρ x)) = 0 :=
        Finset.sum_eq_zero fun s' _ => by rw [integral_const_mul, hcross_ZY, mul_zero]
      rw [hsum0, sub_self]
    have hfZ_eq : (∫ x, fZ x) = B₀ i j := hC_val _ _
    have hfA_eq : (∫ x, fA x) = A i j := by
      rw [← hL_alg, hfA_eq_fn]
      have hA1 : Integrable (fun x => dU x i * dU x j * ρ x) volume := hC_int _ _
      have hA2 : Integrable (fun x => ∑ s' : Fin d, L j s' * (dU x i * dY x s' * ρ x)) volume :=
        integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _
      have hA3 : Integrable (fun x => ∑ r' : Fin d, L i r' * (dY x r' * dU x j * ρ x)) volume :=
        integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _
      have hA4 : Integrable (fun x =>
          ∑ r' : Fin d, ∑ s' : Fin d, (L i r' * L j s') * (dY x r' * dY x s' * ρ x)) volume :=
        integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _
      have hA12 : Integrable (fun x => dU x i * dU x j * ρ x -
          ∑ s' : Fin d, L j s' * (dU x i * dY x s' * ρ x)) volume := hA1.sub hA2
      have hA123 : Integrable (fun x => (dU x i * dU x j * ρ x -
          ∑ s' : Fin d, L j s' * (dU x i * dY x s' * ρ x)) -
          ∑ r' : Fin d, L i r' * (dY x r' * dU x j * ρ x)) volume := hA12.sub hA3
      rw [integral_add hA123 hA4, integral_sub hA12 hA3, integral_sub hA1 hA2,
        integral_finsetSum _ fun _ _ => (hC_int _ _).const_mul _,
        integral_finsetSum _ fun _ _ => (hC_int _ _).const_mul _,
        integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => (hC_int _ _).const_mul _]
      have hU_val : (∫ x, dU x i * dU x j * ρ x) =
          C (Fin.castAdd k (Fin.natAdd d i)) (Fin.castAdd k (Fin.natAdd d j)) := hC_val _ _
      have hS2 : (∑ s' : Fin d, ∫ x, L j s' * (dU x i * dY x s' * ρ x)) =
          ∑ s' : Fin d, C (Fin.castAdd k (Fin.natAdd d i)) (Fin.castAdd k (Fin.castAdd k s')) * L j s' :=
        Finset.sum_congr rfl fun s' _ => by rw [integral_const_mul, hC_val, mul_comm]
      have hS3 : (∑ r' : Fin d, ∫ x, L i r' * (dY x r' * dU x j * ρ x)) =
          ∑ r' : Fin d, L i r' * C (Fin.castAdd k (Fin.castAdd k r')) (Fin.castAdd k (Fin.natAdd d j)) :=
        Finset.sum_congr rfl fun r' _ => by rw [integral_const_mul, hC_val]
      have hS4 : (∑ r' : Fin d, ∫ x, ∑ s' : Fin d, (L i r' * L j s') * (dY x r' * dY x s' * ρ x)) =
          ∑ s' : Fin d, (∑ r' : Fin d, L i r' *
            C (Fin.castAdd k (Fin.castAdd k r')) (Fin.castAdd k (Fin.castAdd k s'))) * L j s' := by
        have hstep : (∑ r' : Fin d, ∫ x, ∑ s' : Fin d, (L i r' * L j s') * (dY x r' * dY x s' * ρ x)) =
            ∑ r' : Fin d, ∑ s' : Fin d, (L i r' * L j s') *
              C (Fin.castAdd k (Fin.castAdd k r')) (Fin.castAdd k (Fin.castAdd k s')) :=
          Finset.sum_congr rfl fun r' _ => by
            rw [integral_finsetSum _ fun _ _ => (hC_int _ _).const_mul _]
            exact Finset.sum_congr rfl fun s' _ => by rw [integral_const_mul, hC_val]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r' _ => by ring
      rw [hU_val, hS2, hS3, hS4]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply,
        C_YU, Matrix.submatrix_apply, Function.comp_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right]
    rw [hAZ_0, hZA_0, hfA_eq, hfZ_eq, add_zero, add_zero]
    rfl
  -- Now apply `LogConcaveEntropy278.neg_log_sub_log_integral_ratio_le_entropy_map`!
  have hs_ae : ∀ᵐ x ∂volume.prod volume, 0 < p₀ x → 0 < p x := .of_forall fun x hx => by
    have hxK : x ∈ K := by
      by_contra hnot; dsimp [p₀] at hx; simp [hnot] at hx
    have hpB_pos : 0 < pB x.1 := by
      rw [hpB.onBase x.1 ⟨x, hxK, rfl⟩]; have := hpB.posZ; positivity
    unfold p fiberJointDensity
    rw [ite_eq_left_iff.mpr (fun h => absurd hxK h)]
    exact mul_pos (inv_pos.mpr hM₁_pos) hpB_pos
  have hratio_eq : ∀ x : Vec d × Vec k, p₀ x * (p₀ x / p x) =
      if x ∈ K then (M₁ / M₂ ^ 2) * (fiberVol K x.1) ^ 2 * pB x.1 else 0 := fun x => by
    by_cases hx : x ∈ K
    · have hpB_pos : 0 < pB x.1 := by
        rw [hpB.onBase x.1 ⟨x, hx, rfl⟩]; have := hpB.posZ; positivity
      dsimp [p₀]; unfold p fiberJointDensity
      rw [ite_eq_left_iff.mpr (fun h => absurd hx h), ite_eq_left_iff.mpr (fun h => absurd hx h),
        ite_eq_left_iff.mpr (fun h => absurd hx h)]
      field_simp [hM₁_pos.ne', hM₂_pos.ne', hpB_pos.ne']
    · dsimp [p₀]; unfold p fiberJointDensity
      rw [ite_eq_right_iff.mpr (fun h => absurd h hx), ite_eq_right_iff.mpr (fun h => absurd h hx),
        ite_eq_right_iff.mpr (fun h => absurd h hx)]
      simp
  have hratio_int : Integrable (fun x : Vec d × Vec k => p₀ x * (p₀ x / p x)) (volume.prod volume) := by
    simp_rw [hratio_eq]
    refine ((integrableOn_const
      (C := (M₁ / M₂ ^ 2) * (volume.real (Prod.snd '' K)) ^ 2 * max M_pB 0)
      hcompK.measure_lt_top.ne).integrable_indicator
      hcompK.isClosed.measurableSet).mono'
      (((measurable_const.mul (((measurable_fiberVol hK).comp measurable_fst).pow_const 2)).mul
        (hmeas_pB.comp measurable_fst)).ite hcompK.isClosed.measurableSet measurable_const).aestronglyMeasurable
      (.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · rw [ite_eq_left_iff.mpr (fun h => absurd hx h), Set.indicator_of_mem hx,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hnn_pB x.1))]
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (fiberVol_nonneg K x.1) (fiberVol_le_snd hK x.1) 2) (by positivity))
        ((hle_pB x.1).trans (le_max_left _ _)) (hnn_pB x.1)
        (mul_nonneg (by positivity) (sq_nonneg _))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hx), Set.indicator_of_notMem hx, norm_zero]
  have hratio_val : (∫ x : Vec d × Vec k, p₀ x * (p₀ x / p x) ∂volume.prod volume) =
      M₁ * fiberMoment K pB 3 / M₂ ^ 2 := by
    have h1 : (∫ x : Vec d × Vec k, p₀ x * (p₀ x / p x) ∂volume.prod volume) =
        ∫ y : Vec d, ∫ w : Vec k, (if (y, w) ∈ K then (M₁ / M₂ ^ 2) * (fiberVol K y) ^ 2 * pB y else 0) := by
      rw [← integral_prod _ (hratio_int.congr (.of_forall hratio_eq))]
      exact integral_congr_ae (.of_forall hratio_eq)
    rw [h1]
    have hinner : ∀ y : Vec d,
        (∫ w : Vec k, (if (y, w) ∈ K then (M₁ / M₂ ^ 2) * (fiberVol K y) ^ 2 * pB y else 0)) =
          (M₁ / M₂ ^ 2) * ((fiberVol K y) ^ 3 * pB y) := fun y => by
      have heq : (fun w : Vec k => if (y, w) ∈ K then (M₁ / M₂ ^ 2) * (fiberVol K y) ^ 2 * pB y else 0) =
          (fiberSlice K y).indicator (fun _ => (M₁ / M₂ ^ 2) * (fiberVol K y) ^ 2 * pB y) := by
        funext w; unfold fiberSlice; by_cases hw : (y, w) ∈ K <;> simp [hw]
      rw [heq, integral_indicator_const _ (compact_convex_fiberSlice hK y).1.isClosed.measurableSet,
        smul_eq_mul]
      change fiberVol K y * ((M₁ / M₂ ^ 2) * (fiberVol K y) ^ 2 * pB y) = _
      ring
    simp_rw [hinner]
    rw [integral_const_mul]
    change (M₁ / M₂ ^ 2) * fiberMoment K pB 3 = _
    ring
  have hratio_bound : M₁ * fiberMoment K pB 3 / M₂ ^ 2 ≤ (12 * Real.exp 1) ^ (3 * k) := by
    have hM2_ge : M₁ ^ 2 ≤ M₂ := fiberMoment_sq_le hK hpB
    have hM3_le : fiberMoment K pB 3 ≤ (4 * Real.exp 1 * (3 : ℝ)) ^ (3 * k) * M₁ ^ 3 :=
      fiberMoment_upper hk hK hpB (j := 3) (by norm_num)
    have h1 : M₁ ^ 4 ≤ M₂ ^ 2 := by
      calc M₁ ^ 4 = (M₁ ^ 2) ^ 2 := by ring
        _ ≤ M₂ ^ 2 := pow_le_pow_left₀ (sq_nonneg M₁) hM2_ge 2
    calc M₁ * fiberMoment K pB 3 / M₂ ^ 2
        ≤ M₁ * ((4 * Real.exp 1 * (3 : ℝ)) ^ (3 * k) * M₁ ^ 3) / M₁ ^ 4 := by
          refine div_le_div₀ (by positivity) (by gcongr) (by positivity) h1
      _ = (12 * Real.exp 1) ^ (3 * k) := by
          have : (4 * Real.exp 1 * (3 : ℝ)) = 12 * Real.exp 1 := by ring
          rw [this]; field_simp [hM₁_pos.ne']
  -- Apply data processing + Gaussian entropy bound on `q₀`:
  have hdp := LogConcaveEntropy278.neg_log_sub_log_integral_ratio_le_entropy_map
    hp₀_law hp_law hq₀_law hq_lc.law hT_meas
    (hpush p₀ hp₀_nn hp₀_int) (hpush p hp_law.nonneg hp_law.integrable)
    hs_ae hratio_int (.of_forall fun r _ => hq_peak r)
  have hgauss := LogConcaveEntropy278.Affine.entropy_le_gaussian hq₀_law hq₀_mom
  rw [hcov_q₀] at hgauss
  rw [hratio_val] at hdp
  have hlog_comb : -Real.log (C_KL ^ k / Real.sqrt Sig.det) -
      Real.log (M₁ * fiberMoment K pB 3 / M₂ ^ 2) ≤
      LogConcaveEntropy278.gaussianEntropy k + Real.log (A + B₀).det / 2 :=
    hdp.trans hgauss
  have hAB_pos : 0 < (A + B₀).det := by
    have h1 := LogConcaveEntropy278.Affine.cov_posDef hq₀_law hq₀_mom
    rw [hcov_q₀] at h1
    exact h1.det_pos
  have hlog_ratio : Real.log (M₁ * fiberMoment K pB 3 / M₂ ^ 2) ≤
      (k : ℝ) * Real.log ((12 * Real.exp 1) ^ 3) := by
    calc Real.log (M₁ * fiberMoment K pB 3 / M₂ ^ 2)
        ≤ Real.log ((12 * Real.exp 1) ^ (3 * k)) :=
          Real.log_le_log (by positivity) hratio_bound
      _ = (k : ℝ) * Real.log ((12 * Real.exp 1) ^ 3) := by
          rw [pow_mul, Real.log_pow]
  have hlog_lhs : Real.log (Real.sqrt Sig.det) ≤
      Real.log ((C_KL * (12 * Real.exp 1) ^ 3 * Real.sqrt (2 * Real.pi * Real.exp 1)) ^ k *
        Real.sqrt (A + B₀).det) := by
    rw [Real.log_div (pow_pos hC_KL k).ne' (Real.sqrt_pos.mpr hSig_pd.det_pos).ne',
      Real.log_pow] at hlog_comb
    have hge : LogConcaveEntropy278.gaussianEntropy k =
        (k : ℝ) * Real.log (Real.sqrt (2 * Real.pi * Real.exp 1)) := by
      unfold LogConcaveEntropy278.gaussianEntropy
      rw [Real.log_sqrt (by positivity)]; ring
    rw [hge] at hlog_comb
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hAB_pos).ne',
      Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hC_KL.ne' (by positivity), Real.log_sqrt hAB_pos.le]
    linarith
  exact (Real.log_le_log_iff (Real.sqrt_pos.mpr hSig_pd.det_pos)
    (mul_pos (by positivity) (Real.sqrt_pos.mpr hAB_pos))).mp hlog_lhs

/-- **Theorem 4.1 (`th:pairs`)** proved from Theorem 3.1 (`hthm31`) and `PublishedInputs`. -/
theorem thm_4_1_of_thm_3_1
    (hthm31 : ∀ (inp : PublishedInputs) {n : ℕ} (hn : 1 ≤ n)
      {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
      (hρ : IsTiltedBodyDensity K P b Z ρ) (M : Matrix (Fin n) (Fin n) ℝ),
      let B := inp.boundary.data hn hρ.body
      let a := LogConcaveEntropy278.Affine.mean ρ
      let C := LogConcaveEntropy278.Affine.cov ρ
      (∫ x, (dot (B.ν x) (M.mulVec (x - a))) ^ 2 / dot (B.ν x) (x - a) *
          tiltedExt P b Z x ∂B.dS) ≤
        93 * frobNormSq ((CFC.sqrt C)⁻¹ * M * CFC.sqrt C))
    (inp : PublishedInputs) :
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
          (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) := by
  obtain ⟨C_KL, hC_KL, hpeak⟩ := peak_bound_of_kl inp.kl
  let C_const : ℝ :=
    (C_KL * (12 * Real.exp 1) ^ 3 * Real.sqrt (2 * Real.pi * Real.exp 1)) *
    (C_KL * 32 * Real.exp 1 ^ 2) * Real.sqrt 187
  have hC_pos : 0 < C_const := by positivity
  have hfirst : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (K : Set (Vec d × Vec k)), IsConvexBody (coordSplit d k ⁻¹' K) →
      ∀ (b : Vec d) (Z_B : ℝ) (pB : Vec d → ℝ),
        IsBaseTilt (baseProj K) b Z_B pB →
        let M₁ := fiberMoment K pB 1
        let p := fiberJointDensity K pB M₁
        let Sig := schurResidualCov p
        (Sig.det) ^ ((1 : ℝ) / (2 * (k : ℝ))) ≤
          C_const * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ)) * M₁ ^ ((1 : ℝ) / (k : ℝ)) := by
    intro d k hk K hK b Z_B pB hpB M₁ p Sig
    have hkreal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hM₁_pos : 0 < M₁ := fiberMoment_pos hK hpB 1
    obtain ⟨hA_pd, hB₀_pd, htr_le⟩ := pair_trace_bound hthm31 inp hk hK hpB
    obtain ⟨_, _, hB₀_bound⟩ := pair_det_B0_bound inp.kl hk hK hpB
    have hB₀_le := hB₀_bound C_KL hpeak hC_KL
    obtain ⟨hSig_pd, hSig_le⟩ := pair_det_sig_le_det_add hk hK hpB hC_KL hpeak
    have hadd_le := sqrt_det_add_posDef_le hk hA_pd hB₀_pd
    -- Bound `1 + tr(A B₀⁻¹) / k ≤ 187 * ((d + k) / k)`:
    set ρ := pairDensity K b Z_B (fiberMoment K pB 2)
    set C_ρ := LogConcaveEntropy278.Affine.cov ρ
    set C_YU : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℝ :=
      C_ρ.submatrix (Fin.castAdd k ∘ finSumFinEquiv) (Fin.castAdd k ∘ finSumFinEquiv)
    set A : Matrix (Fin k) (Fin k) ℝ :=
      C_YU.toBlocks₂₂ - C_YU.toBlocks₂₁ * C_YU.toBlocks₁₁⁻¹ * C_YU.toBlocks₁₂
    set B₀ : Matrix (Fin k) (Fin k) ℝ := C_ρ.submatrix (Fin.natAdd (d + k)) (Fin.natAdd (d + k))
    have hratio_ge1 : (1 : ℝ) ≤ ((d + k : ℕ) : ℝ) / (k : ℝ) := by
      rw [one_le_div hkreal]; exact_mod_cast Nat.le_add_left k d
    have htr_div : 1 + (A * B₀⁻¹).trace / (k : ℝ) ≤ 187 * (((d + k : ℕ) : ℝ) / (k : ℝ)) := by
      have hdk : ((d + k + k : ℕ) : ℝ) ≤ 2 * ((d + k : ℕ) : ℝ) := by
        push_cast; linarith
      calc 1 + (A * B₀⁻¹).trace / (k : ℝ)
          ≤ 1 + (93 * ((d + k + k : ℕ) : ℝ)) / (k : ℝ) := by gcongr
        _ ≤ 1 + (93 * (2 * ((d + k : ℕ) : ℝ))) / (k : ℝ) := by gcongr
        _ = 1 + 186 * (((d + k : ℕ) : ℝ) / (k : ℝ)) := by ring
        _ ≤ 187 * (((d + k : ℕ) : ℝ) / (k : ℝ)) := by linarith
    have hpow_tr : (1 + (A * B₀⁻¹).trace / (k : ℝ)) ^ ((k : ℝ) / 2) ≤
        (Real.sqrt 187 * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k := by
      have hbase_nn : 0 ≤ 1 + (A * B₀⁻¹).trace / (k : ℝ) := by
        have := trace_mul_inv_pos hk hA_pd hB₀_pd
        positivity
      calc (1 + (A * B₀⁻¹).trace / (k : ℝ)) ^ ((k : ℝ) / 2)
          ≤ (187 * (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ ((k : ℝ) / 2) :=
            Real.rpow_le_rpow hbase_nn htr_div (by positivity)
        _ = ((187 * (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ ((1 : ℝ) / 2)) ^ (k : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        _ = (Real.sqrt (187 * (((d + k : ℕ) : ℝ) / (k : ℝ)))) ^ k := by
            rw [← Real.sqrt_eq_rpow, Real.rpow_natCast]
        _ = (Real.sqrt 187 * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k := by
            rw [Real.sqrt_mul (by norm_num)]
    -- Chain all bounds for `√(det Sig)`:
    have hpow_nn : 0 ≤ (1 + (A * B₀⁻¹).trace / (k : ℝ)) ^ ((k : ℝ) / 2) :=
      Real.rpow_nonneg (by have := trace_mul_inv_pos hk hA_pd hB₀_pd; positivity) _
    have hsqrt_sig : Real.sqrt Sig.det ≤
        (C_const * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k * M₁ := by
      calc Real.sqrt Sig.det
          ≤ (C_KL * (12 * Real.exp 1) ^ 3 * Real.sqrt (2 * Real.pi * Real.exp 1)) ^ k *
              Real.sqrt (A + B₀).det := hSig_le
        _ ≤ (C_KL * (12 * Real.exp 1) ^ 3 * Real.sqrt (2 * Real.pi * Real.exp 1)) ^ k *
              (Real.sqrt B₀.det * (1 + (A * B₀⁻¹).trace / (k : ℝ)) ^ ((k : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hadd_le (by positivity)
        _ ≤ (C_KL * (12 * Real.exp 1) ^ 3 * Real.sqrt (2 * Real.pi * Real.exp 1)) ^ k *
              (((C_KL * 32 * Real.exp 1 ^ 2) ^ k * M₁) *
                (Real.sqrt 187 * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) := by
            gcongr
        _ = (C_const * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k * M₁ := by
            have hpow3 : ∀ x y z : ℝ, x ^ k * (y ^ k * M₁ * z ^ k) = (x * y * z) ^ k * M₁ :=
              fun x y z => by rw [mul_pow, mul_pow]; ring
            rw [hpow3]
            dsimp [C_const]; congr 2; ring
    -- Raise both sides to power `1 / k`:
    have hrpow := Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_sig (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hSig_pd.det_pos.le,
      show (1 : ℝ) / 2 * (1 / (k : ℝ)) = 1 / (2 * (k : ℝ)) by ring,
      Real.mul_rpow (by positivity) hM₁_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hkreal.ne', Real.rpow_one] at hrpow
    exact hrpow
  refine ⟨C_const, hC_pos, hfirst, ?_⟩
  -- Second clause: isotropic convex body `|B| / |K| ≤ (C √((d+k)/k))^k`:
  intro d k hk K hK hiso
  have hB := isConvexBody_baseProj hK
  have hB_pos : 0 < volume.real (baseProj K) := by
    have hne : volume (baseProj K) ≠ 0 := by
      obtain ⟨y₀, hy₀⟩ := hB.2.2
      exact (isOpen_interior.measure_pos volume ⟨y₀, hy₀⟩ |>.trans_le (measure_mono interior_subset)).ne'
    exact ENNReal.toReal_pos hne hB.1.measure_lt_top.ne
  have hK_pos : 0 < volume.real (coordSplit d k ⁻¹' K) := by
    have hne : volume (coordSplit d k ⁻¹' K) ≠ 0 := by
      obtain ⟨x₀, hx₀⟩ := hK.2.2
      exact (isOpen_interior.measure_pos volume ⟨x₀, hx₀⟩ |>.trans_le (measure_mono interior_subset)).ne'
    exact ENNReal.toReal_pos hne hK.1.measure_lt_top.ne
  let pB : Vec d → ℝ := (baseProj K).indicator (fun _ => (volume.real (baseProj K))⁻¹)
  have hpB : IsBaseTilt (baseProj K) 0 (volume.real (baseProj K)) pB := by
    refine ⟨hB_pos, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · simp [pB, hy, dot]
    · simp [pB, hy]
    · dsimp [pB]
      rw [integral_indicator_const _ hB.1.isClosed.measurableSet, smul_eq_mul,
        mul_inv_cancel₀ hB_pos.ne']
  have hM₁_eq : fiberMoment K pB 1 =
      volume.real (coordSplit d k ⁻¹' K) / volume.real (baseProj K) := by
    dsimp [fiberMoment]
    simp_rw [pow_one]
    have hfn : (fun y : Vec d => fiberVol K y * pB y) =
        fun y => (volume.real (baseProj K))⁻¹ * fiberVol K y := by
      funext y
      by_cases hy : y ∈ baseProj K
      · simp [pB, hy, mul_comm]
      · have hzero : fiberVol K y = 0 := by
          have hempty : fiberSlice K y = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
            hy ⟨(y, z), hz, rfl⟩
          simp [fiberVol, hempty]
        simp [pB, hy, hzero]
    rw [hfn, integral_const_mul]
    have hvol_eq : (∫ y : Vec d, fiberVol K y) = volume.real (coordSplit d k ⁻¹' K) := by
      have h1 : (∫ y : Vec d, fiberVol K y) =
          ∫ y : Vec d, ∫ z : Vec k, K.indicator (fun _ => (1 : ℝ)) (y, z) :=
        integral_congr_ae (.of_forall (fiberVol_eq_integral hK))
      rw [h1]
      obtain ⟨hcompK, _, _⟩ := prod_convexBody_of_preimage hK
      have hint_ind : Integrable (K.indicator (fun _ => (1 : ℝ))) (volume.prod volume) :=
        (integrableOn_const hcompK.measure_lt_top.ne).integrable_indicator hcompK.isClosed.measurableSet
      rw [← integral_prod _ hint_ind, integral_indicator_const _ hcompK.isClosed.measurableSet,
        smul_eq_mul, mul_one]
      have hmp := LogConcaveEntropy278.split_preserving d k
      have hmeas_eq : volume (coordSplit d k ⁻¹' K) = (volume.prod volume) K :=
        hmp.measure_preimage hcompK.isClosed.measurableSet.nullMeasurableSet
      simp [Measure.real, hmeas_eq]
    rw [hvol_eq, div_eq_inv_mul]
  -- Check `fiberJointDensity K pB (fiberMoment K pB 1) ∘ coordSplit d k = uniform volume (coordSplit d k ⁻¹' K)`:
  have hp_eq : fiberJointDensity K pB (fiberMoment K pB 1) ∘ coordSplit d k =
      LogConcaveEntropy278.uniform volume (coordSplit d k ⁻¹' K) := by
    funext x
    classical
    simp only [Function.comp_apply, fiberJointDensity, LogConcaveEntropy278.uniform, hM₁_eq]
    by_cases hx : x ∈ coordSplit d k ⁻¹' K
    · have hx' : coordSplit d k x ∈ K := hx
      have hy : (coordSplit d k x).1 ∈ baseProj K := ⟨coordSplit d k x, hx', rfl⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hx' h), Set.indicator_of_mem hx]
      simp only [pB, Set.indicator_of_mem hy]
      field_simp [hB_pos.ne', hK_pos.ne']
    · have hx' : coordSplit d k x ∉ K := hx
      rw [ite_eq_right_iff.mpr (fun h => absurd h hx'), Set.indicator_of_notMem hx]
  -- Hence `jointCov p = 1`, so `schurResidualCov p = 1` and `det = 1`:
  have hSig_one : schurResidualCov (fiberJointDensity K pB (fiberMoment K pB 1)) = 1 := by
    have hcov_one : LogConcaveEntropy278.jointCov (fiberJointDensity K pB (fiberMoment K pB 1)) = 1 := by
      have h1 : (LogConcaveEntropy278.Affine.cov
            (fiberJointDensity K pB (fiberMoment K pB 1) ∘ coordSplit d k)).submatrix
          finSumFinEquiv finSumFinEquiv =
          LogConcaveEntropy278.jointCov (fiberJointDensity K pB (fiberMoment K pB 1)) :=
        LogConcaveEntropy278.cov_split (p := fiberJointDensity K pB (fiberMoment K pB 1))
      rw [hp_eq, hiso.normalized] at h1
      rw [← h1]
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
    dsimp [schurResidualCov]
    rw [hcov_one]
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hbound := hfirst d k hk K hK 0 (volume.real (baseProj K)) pB hpB
  dsimp only at hbound
  rw [hSig_one, Matrix.det_one, Real.one_rpow, hM₁_eq] at hbound
  have hpow := pow_le_pow_left₀ zero_le_one hbound k
  rw [one_pow, mul_pow, one_div,
    Real.rpow_inv_natCast_pow (div_nonneg hK_pos.le hB_pos.le) (by omega)] at hpow
  have h1 : 1 ≤ (C_const * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k *
      (volume.real (coordSplit d k ⁻¹' K) / volume.real (baseProj K)) := hpow
  rw [div_le_iff₀ hK_pos]
  have h2 := mul_le_mul_of_nonneg_left h1 hB_pos.le
  have h3 : volume.real (baseProj K) *
      ((C_const * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k *
        (volume.real (coordSplit d k ⁻¹' K) / volume.real (baseProj K))) =
      (C_const * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k *
        volume.real (coordSplit d k ⁻¹' K) := by
    field_simp [hB_pos.ne']
  linarith

end Theorem41

end ProjectionLoss


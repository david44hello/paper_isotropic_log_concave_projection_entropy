-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Classical

namespace ProjectionLoss.SubspaceRank

/-! ## Elementary orthogonal matrix and projection helpers -/

theorem orth_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) : IsOrthogonalMatrix Q.transpose := by
  unfold IsOrthogonalMatrix
  rw [Matrix.transpose_transpose]
  exact hQ.mul_transpose

theorem orth_mul {n : ℕ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsOrthogonalMatrix Q₁) (h₂ : IsOrthogonalMatrix Q₂) :
    IsOrthogonalMatrix (Q₁ * Q₂) := by
  unfold IsOrthogonalMatrix
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁.transpose Q₁ Q₂,
    h₁, Matrix.one_mul, h₂]

theorem orth_dot_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) (x y : Vec n) :
    dot (Q.mulVec x) (Q.mulVec y) = dot x y := by
  rw [dot_mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

theorem orth_euclidNormSq_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) (x : Vec n) :
    euclidNormSq (Q.mulVec x) = euclidNormSq x := by
  rw [← dot_self, ← dot_self, orth_dot_mulVec hQ]

theorem orth_euclidNorm_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) (x : Vec n) :
    euclidNorm (Q.mulVec x) = euclidNorm x := by
  simp only [euclidNorm, orth_euclidNormSq_mulVec hQ]

theorem orth_measurePreserving {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) :
    MeasurePreserving Q.mulVec volume volume := by
  have h1 : Q.mulVec = (hQ.toLinearEquiv : Vec n → Vec n) := rfl
  rw [h1]
  refine ⟨hQ.toLinearEquiv.continuous_of_finiteDimensional.measurable, ?_⟩
  have hQt := orth_transpose hQ
  have hinv := LogConcaveEntropy278.Affine.map_inverse_volume hQt.toLinearEquiv 0
  have hfun : (LogConcaveEntropy278.Affine.inverse hQt.toLinearEquiv 0 : Vec n → Vec n) =
      (hQ.toLinearEquiv : Vec n → Vec n) := by
    funext x
    simp only [LogConcaveEntropy278.Affine.inverse_apply, sub_zero,
      IsOrthogonalMatrix.toLinearEquiv, LinearEquiv.coe_symm_mk, Matrix.transpose_transpose]
    rfl
  rw [hfun, ← LogConcaveEntropy278.Affine.mat_det, hQt.mat_toLinearEquiv,
    hQt.abs_det, ENNReal.ofReal_one, one_smul] at hinv
  exact hinv

theorem orth_even_rotateDensity {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {f : Vec n → ℝ} (hf : IsEvenDensity f) : IsEvenDensity (rotateDensity Q f) := by
  intro x
  simp only [rotateDensity, Matrix.mulVec_neg]
  exact hf (Q.transpose.mulVec x)

/-- Diagonal projection onto the last `k` coordinates of `Vec (d + k)`. -/
def diagLastProj (d k : ℕ) : Matrix (Fin (d + k)) (Fin (d + k)) ℝ :=
  Matrix.diagonal fun i => if d ≤ i.val then 1 else 0

theorem isOrthProj_diagLastProj (d k : ℕ) : IsOrthProj (diagLastProj d k) k := by
  refine ⟨Matrix.diagonal_transpose _, ?_, ?_⟩
  · rw [diagLastProj, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> ring
  · rw [diagLastProj, Matrix.trace_diagonal]
    have hcard : (Finset.univ.filter fun i : Fin (d + k) => d ≤ i.val).card = k := by
      have hbi : (Finset.univ.filter fun i : Fin (d + k) => d ≤ i.val) =
          Finset.univ.map ⟨Fin.natAdd d, Fin.natAdd_injective k d⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hi
          refine ⟨⟨i.val - d, by omega⟩, ?_⟩
          ext; simp [Fin.natAdd]; omega
        · rintro ⟨j, rfl⟩
          simp [Fin.natAdd]
      rw [hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_boole, hcard]

theorem inRange_diagLastProj_iff {d k : ℕ} (x : Vec (d + k)) :
    InRange (diagLastProj d k) x ↔ ∀ i : Fin d, x (Fin.castAdd k i) = 0 := by
  constructor
  · intro hx i
    have hi := congrFun hx (Fin.castAdd k i)
    simp only [diagLastProj, Matrix.mulVec_diagonal, Fin.val_castAdd,
      not_le.mpr i.isLt, ↓reduceIte, zero_mul] at hi
    exact hi.symm
  · intro hx
    funext i
    simp only [diagLastProj, Matrix.mulVec_diagonal]
    split_ifs with h
    · exact one_mul _
    · push Not at h
      have hcast : i = Fin.castAdd k ⟨i.val, h⟩ := by ext; simp
      rw [hcast, hx ⟨i.val, h⟩, mul_zero]

/-- Any rank-`k` orthogonal projection on `ℝ^(d + k)` is orthogonally conjugate to `diagLastProj d k`. -/
theorem exists_orth_diag_proj {d k : ℕ} {P : Matrix (Fin (d + k)) (Fin (d + k)) ℝ}
    (hP : IsOrthProj P k) :
    ∃ U : Matrix (Fin (d + k)) (Fin (d + k)) ℝ,
      IsOrthogonalMatrix U ∧ U * P * U.transpose = diagLastProj d k := by
  have hH : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP.1
  let ev := hH.eigenvalues
  let B := hH.eigenvectorBasis
  have hev01 : ∀ i : Fin (d + k), ev i = 0 ∨ ev i = 1 := by
    intro i
    have hv1 : P.mulVec (B i).ofLp = ev i • (B i).ofLp := hH.mulVec_eigenvectorBasis i
    have hv2 : (P * P).mulVec (B i).ofLp = (ev i * ev i) • (B i).ofLp := by
      rw [← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, hv1, smul_smul]
    rw [hP.2.1, hv1] at hv2
    have hne : (B i : EuclideanSpace ℝ (Fin (d + k))) ≠ 0 := by
      intro h0
      have hn := B.orthonormal.1 i
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    have hsub : (ev i * ev i - ev i) • (B i : EuclideanSpace ℝ (Fin (d + k))) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact WithLp.ofLp_injective 2 hv2.symm
    rcases smul_eq_zero.mp hsub with h | h
    · have hfac : ev i * (ev i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · exact absurd h hne
  have htrace : (∑ i : Fin (d + k), ev i) = (k : ℝ) := by
    have ht := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [← ht, hP.2.2]
  have hcard1 : (Finset.univ.filter fun i : Fin (d + k) => ev i = 1).card = k := by
    have hsum : (∑ i : Fin (d + k), ev i) =
        ((Finset.univ.filter fun i : Fin (d + k) => ev i = 1).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hev01 i with h0 | h1
      · simp [h0]
      · simp [h1]
    exact_mod_cast hsum.symm.trans htrace
  have hcard0 : (Finset.univ.filter fun i : Fin (d + k) => ev i ≠ 1).card = d := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (d + k))))
      (p := fun i => ev i = 1)
    rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot
    change k + (Finset.univ.filter fun i : Fin (d + k) => ev i ≠ 1).card = d + k at htot
    omega
  let e0 : Fin d ≃ {i : Fin (d + k) // ev i ≠ 1} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hcard0)).symm
  let e1 : Fin k ≃ {i : Fin (d + k) // ev i = 1} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hcard1)).symm
  let f_idx : Fin (d + k) → Fin (d + k) := fun r =>
    if hr : d ≤ r.val then (e1 ⟨r.val - d, by omega⟩).val
    else (e0 ⟨r.val, by omega⟩).val
  have hf_inj : Function.Injective f_idx := by
    intro r₁ r₂ h
    dsimp only [f_idx] at h
    split_ifs at h with h1 h2 h2
    · have heq := e1.injective (Subtype.ext h)
      have hval := congrArg Fin.val heq
      ext; dsimp at hval; omega
    · exfalso
      have ha := (e1 ⟨r₁.val - d, by omega⟩).2
      have hb := (e0 ⟨r₂.val, by omega⟩).2
      rw [h] at ha; exact hb ha
    · exfalso
      have ha := (e0 ⟨r₁.val, by omega⟩).2
      have hb := (e1 ⟨r₂.val - d, by omega⟩).2
      rw [h] at ha; exact ha hb
    · have heq := e0.injective (Subtype.ext h)
      have hval := congrArg Fin.val heq
      ext; dsimp at hval; exact hval
  have hB_dot : ∀ a b : Fin (d + k),
      (∑ c : Fin (d + k), (B a).ofLp c * (B b).ofLp c) = if a = b then 1 else 0 := by
    intro a b
    have h1 : (∑ c : Fin (d + k), (B a).ofLp c * (B b).ofLp c) = @inner ℝ _ _ (B b) (B a) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun c _ => by simp
    rw [h1, orthonormal_iff_ite.mp B.orthonormal]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]
  let U : Matrix (Fin (d + k)) (Fin (d + k)) ℝ := Matrix.of fun r c => (B (f_idx r)).ofLp c
  have hUU : U * U.transpose = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    rw [hB_dot (f_idx r) (f_idx s)]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : f_idx r ≠ f_idx s := fun h => hrs (hf_inj h)
      simp [hrs, hne]
  have hU_orth : IsOrthogonalMatrix U := mul_eq_one_comm.mp hUU
  refine ⟨U, hU_orth, ?_⟩
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, diagLastProj,
    Matrix.diagonal_apply]
  have hPcol : ∀ c : Fin (d + k),
      (∑ j : Fin (d + k), P c j * (B (f_idx s)).ofLp j) = ev (f_idx s) * (B (f_idx s)).ofLp c := by
    intro c
    have hmul := congrFun (hH.mulVec_eigenvectorBasis (f_idx s)) c
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hmul
  have hlhs : (∑ j : Fin (d + k),
      (∑ c : Fin (d + k), (B (f_idx r)).ofLp c * P c j) * (B (f_idx s)).ofLp j) =
      ev (f_idx s) * (∑ c : Fin (d + k), (B (f_idx r)).ofLp c * (B (f_idx s)).ofLp c) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hstep : ∀ c : Fin (d + k),
        (∑ j : Fin (d + k), (B (f_idx r)).ofLp c * (P c j * (B (f_idx s)).ofLp j)) =
        ev (f_idx s) * ((B (f_idx r)).ofLp c * (B (f_idx s)).ofLp c) := fun c => by
      rw [← Finset.mul_sum, hPcol c]; ring
    simp_rw [hstep, ← Finset.mul_sum]
  rw [hlhs, hB_dot (f_idx r) (f_idx s)]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, mul_one]
    dsimp only [f_idx]
    split_ifs with hr
    · exact (e1 ⟨r.val - d, by omega⟩).2
    · rcases hev01 (e0 ⟨r.val, by omega⟩).val with h0 | h1
      · exact h0
      · exact absurd h1 (e0 ⟨r.val, by omega⟩).2
  · have hne : f_idx r ≠ f_idx s := fun h => hrs (hf_inj h)
    simp [hrs, hne]

/-- Householder reflection sending the last standard basis vector `e_{d}` to a unit vector `v`. -/
theorem exists_orth_last_row {d : ℕ} (v : Vec (d + 1)) (hv : euclidNorm v = 1) :
    ∃ Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, IsOrthogonalMatrix Q ∧
      Q.transpose.mulVec (Pi.single ⟨d, by omega⟩ 1) = v := by
  let idx : Fin (d + 1) := ⟨d, by omega⟩
  let e : Vec (d + 1) := Pi.single idx 1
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
  · let w : Vec (d + 1) := v - e
    have hw_sq : euclidNormSq w = 2 * (1 - dot v e) := by
      have h1 : euclidNormSq w = euclidNormSq v - 2 * dot v e + euclidNormSq e := by
        simp only [w, euclidNormSq, dot, Pi.sub_apply, sub_sq, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum]
        have hmid : (∑ i : Fin (d + 1), 2 * v i * e i) = ∑ i : Fin (d + 1), 2 * (v i * e i) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hmid]
      linarith [h1, hv2, he2]
    have hw_pos : 0 < euclidNormSq w := by
      have hne : ∃ i, w i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hve; funext i; exact sub_eq_zero.mp (hall i)
      obtain ⟨i, hi⟩ := hne
      calc 0 < (w i) ^ 2 := sq_pos_of_ne_zero hi
        _ ≤ ∑ j : Fin (d + 1), (w j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    have hwe : dot w e = -(1 - dot v e) := by
      have : dot w e = dot v e - dot e e := dot_sub_left v e e
      rw [dot_self, he2] at this
      linarith
    let c : ℝ := 2 / euclidNormSq w
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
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
      have hsum : (∑ k : Fin (d + 1),
          ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
          ((if k = j then (1 : ℝ) else 0) - c * (w k * w j))) =
          (if i = j then (1 : ℝ) else 0) - 2 * c * (w i * w j) +
            c ^ 2 * (w i * w j) * euclidNormSq w := by
        have hstep : ∀ k : Fin (d + 1),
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
      have hc : c ^ 2 * euclidNormSq w = 2 * c := by dsimp [c]; field_simp [hw_pos.ne']
      have hcancel : -2 * c * (w i * w j) + c ^ 2 * (w i * w j) * euclidNormSq w = 0 := by
        have := congrArg (fun t => t * (w i * w j)) hc
        linarith
      linarith
    · rw [hQsymm]
      funext i
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      have hsum : (∑ j : Fin (d + 1), ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) =
          e i - c * w i * dot w e := by
        have hstep : ∀ j : Fin (d + 1),
            ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j =
            (if i = j then e j else 0) - (c * w i) * (w j * e j) := fun j => by
          by_cases hij : i = j <;> simp [hij] <;> ring
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i, ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte, dot]
      change (∑ j : Fin (d + 1), ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) = v i
      rw [hsum]
      have hce : c * dot w e = -1 := by
        dsimp [c]; rw [hw_sq, hwe]
        have hne : 1 - dot v e ≠ 0 := by linarith
        field_simp [hne]
      have : e i - c * w i * dot w e = e i - (c * dot w e) * w i := by ring
      rw [this, hce]; simp [w]

/-! ## Rademacher zonotope covering the Euclidean unit ball `B₂^k` -/

/-- Sign vector `ε ∈ {-1, 1}^k` indexed by `Fin k → Bool`. -/
def rademacherVec (k : ℕ) (ε : Fin k → Bool) : Vec k :=
  fun i => if ε i then 1 else -1

/-- Scaled Rademacher generator `(√3 / 2^k) • ε`. -/
def rademacherGen (k : ℕ) (ε : Fin k → Bool) : Vec k :=
  (Real.sqrt 3 / (2 : ℝ) ^ k) • rademacherVec k ε

theorem euclidNorm_rademacherVec (k : ℕ) (ε : Fin k → Bool) :
    euclidNorm (rademacherVec k ε) = Real.sqrt (k : ℝ) := by
  simp only [euclidNorm, euclidNormSq, rademacherVec]
  congr 1
  have h1 : ∀ i : Fin k, (if ε i then (1 : ℝ) else -1) ^ 2 = 1 := fun i => by
    cases ε i <;> norm_num
  simp [h1]

theorem euclidNorm_rademacherGen (k : ℕ) (ε : Fin k → Bool) :
    euclidNorm (rademacherGen k ε) = Real.sqrt 3 * Real.sqrt (k : ℝ) / (2 : ℝ) ^ k := by
  simp only [rademacherGen, euclidNorm, euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]
  have hnn : 0 ≤ Real.sqrt 3 / (2 : ℝ) ^ k := by positivity
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
  have hsum : (∑ i : Fin k, rademacherVec k ε i ^ 2) = (k : ℝ) := by
    have h1 : ∀ i : Fin k, rademacherVec k ε i ^ 2 = 1 := fun i => by
      simp only [rademacherVec]; cases ε i <;> norm_num
    simp [h1]
  rw [hsum]; ring

theorem sum_euclidNorm_rademacherGen (k : ℕ) :
    (∑ ε : Fin k → Bool, euclidNorm (rademacherGen k ε)) =
      Real.sqrt 3 * Real.sqrt (k : ℝ) := by
  simp_rw [euclidNorm_rademacherGen]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  field_simp [h2]

/-- Elementary finite-sum `L¹-L²-L⁴` inequality:
`(∑ x_i^2)^3 ≤ (∑ x_i)^2 * (∑ x_i^4)` for nonnegative `x_i`. -/
theorem sum_sq_cube_le_sum_sq_mul_sum_pow_four {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i ^ 2) ^ 3 ≤ (∑ i ∈ s, x i) ^ 2 * (∑ i ∈ s, x i ^ 4) := by
  have hcs1 : (∑ i ∈ s, x i ^ 2) ^ 2 ≤ (∑ i ∈ s, x i) * (∑ i ∈ s, x i ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (x i))
      (fun i => x i * Real.sqrt (x i))
    have hl : (∑ i ∈ s, Real.sqrt (x i) * (x i * Real.sqrt (x i))) = ∑ i ∈ s, x i ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        rw [mul_left_comm, Real.mul_self_sqrt (hx i hi), sq]
    have hr1 : (∑ i ∈ s, Real.sqrt (x i) ^ 2) = ∑ i ∈ s, x i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hx i hi)
    have hr2 : (∑ i ∈ s, (x i * Real.sqrt (x i)) ^ 2) = ∑ i ∈ s, x i ^ 3 :=
      Finset.sum_congr rfl fun i hi => by
        rw [mul_pow, Real.sq_sqrt (hx i hi)]; ring
    rwa [hl, hr1, hr2] at h
  have hcs2 : (∑ i ∈ s, x i ^ 3) ^ 2 ≤ (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => x i) (fun i => x i ^ 2)
    have hl : (∑ i ∈ s, x i * x i ^ 2) = ∑ i ∈ s, x i ^ 3 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hr2 : (∑ i ∈ s, (x i ^ 2) ^ 2) = ∑ i ∈ s, x i ^ 4 :=
      Finset.sum_congr rfl fun i _ => by ring
    rwa [hl, hr2] at h
  set S1 := ∑ i ∈ s, x i
  set S2 := ∑ i ∈ s, x i ^ 2
  set S3 := ∑ i ∈ s, x i ^ 3
  set S4 := ∑ i ∈ s, x i ^ 4
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg hx
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hS3 : 0 ≤ S3 := Finset.sum_nonneg fun i hi => pow_nonneg (hx i hi) 3
  have hS4 : 0 ≤ S4 := Finset.sum_nonneg fun i hi => pow_nonneg (hx i hi) 4
  rcases hS2.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg S1) hS4
  · have h4 : S2 ^ 4 ≤ S1 ^ 2 * (S2 * S4) := by
      calc S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
        _ ≤ (S1 * S3) ^ 2 := pow_le_pow_left₀ (sq_nonneg S2) hcs1 2
        _ = S1 ^ 2 * S3 ^ 2 := mul_pow S1 S3 2
        _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg S1)
    have h4' : S2 ^ 3 * S2 ≤ (S1 ^ 2 * S4) * S2 := by linarith
    exact le_of_mul_le_mul_right h4' hpos

/-- Helper: sign-flip invariance of `Fin k → Bool` sums. -/
private theorem sum_rademacher_flip (k : ℕ) (i : Fin k) (F : (Fin k → Bool) → ℝ) :
    (∑ ε : Fin k → Bool, F (Function.update ε i (!(ε i)))) = ∑ ε : Fin k → Bool, F ε := by
  let flip : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun ε => Function.update ε i (!(ε i))
      invFun := fun ε => Function.update ε i (!(ε i))
      left_inv := fun ε => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      right_inv := fun ε => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  exact Equiv.sum_comp flip F

/-- Orthogonality of Rademacher coordinates: `∑_ε ε_i ε_j = 2^k δ_{ij}`. -/
private theorem sum_rademacher_mul (k : ℕ) (i j : Fin k) :
    (∑ ε : Fin k → Bool, rademacherVec k ε i * rademacherVec k ε j) =
      if i = j then (2 : ℝ) ^ k else 0 := by
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ ε : Fin k → Bool, rademacherVec k ε i * rademacherVec k ε i = 1 := fun ε => by
      simp only [rademacherVec]; cases ε i <;> norm_num
    simp [h1]
  · simp only [hij, ↓reduceIte]
    have hflip := sum_rademacher_flip k i
      (fun ε => rademacherVec k ε i * rademacherVec k ε j)
    have hneg : ∀ ε : Fin k → Bool,
        rademacherVec k (Function.update ε i (!(ε i))) i *
        rademacherVec k (Function.update ε i (!(ε i))) j =
        -(rademacherVec k ε i * rademacherVec k ε j) := fun ε => by
      simp only [rademacherVec, Function.update_self, Function.update_of_ne (Ne.symm hij)]
      cases ε i <;> cases ε j <;> norm_num
    simp_rw [hneg, Finset.sum_neg_distrib] at hflip
    linarith

/-- Fourth-moment identity for Rademacher coordinates. -/
private theorem sum_rademacher_four (k : ℕ) (i j l m : Fin k) :
    (∑ ε : Fin k → Bool,
      rademacherVec k ε i * rademacherVec k ε j *
      rademacherVec k ε l * rademacherVec k ε m) =
      if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (2 : ℝ) ^ k else 0 := by
  by_cases hpair : (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l)
  · simp only [hpair, ↓reduceIte]
    have h1 : ∀ ε : Fin k → Bool,
        rademacherVec k ε i * rademacherVec k ε j *
        rademacherVec k ε l * rademacherVec k ε m = 1 := fun ε => by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [rademacherVec]; cases ε i <;> cases ε l <;> norm_num
      · simp only [rademacherVec]; cases ε i <;> cases ε j <;> norm_num
      · simp only [rademacherVec]; cases ε i <;> cases ε j <;> norm_num
    simp [h1]
  · simp only [hpair, ↓reduceIte]
    have hex_odd : ∃ a : Fin k,
        (if i = a then (1 : ℕ) else 0) + (if j = a then 1 else 0) +
        (if l = a then 1 else 0) + (if m = a then 1 else 0) = 1 ∨
        (if i = a then (1 : ℕ) else 0) + (if j = a then 1 else 0) +
        (if l = a then 1 else 0) + (if m = a then 1 else 0) = 3 := by
      by_cases hij : i = j
      · subst hij
        have hlm : l ≠ m := fun h => hpair (Or.inl ⟨rfl, h⟩)
        by_cases hil : i = l
        · subst hil
          exact ⟨m, Or.inl (by simp [hlm])⟩
        · exact ⟨l, Or.inl (by simp [hil, hlm.symm])⟩
      · by_cases hil : i = l
        · subst hil
          have hjm : j ≠ m := fun h => hpair (Or.inr (Or.inl ⟨rfl, h⟩))
          by_cases him : i = m
          · subst him
            exact ⟨j, Or.inl (by simp [hij])⟩
          · exact ⟨m, Or.inl (by simp [him, hjm])⟩
        · by_cases him : i = m
          · subst him
            have hjl : j ≠ l := fun h => hpair (Or.inr (Or.inr ⟨rfl, h⟩))
            exact ⟨j, Or.inl (by simp [hij, hjl.symm])⟩
          · exact ⟨i, Or.inl (by simp [Ne.symm hij, Ne.symm hil, Ne.symm him])⟩
    obtain ⟨a, ha⟩ := hex_odd
    have hflip := sum_rademacher_flip k a
      (fun ε => rademacherVec k ε i * rademacherVec k ε j *
        rademacherVec k ε l * rademacherVec k ε m)
    have hneg : ∀ ε : Fin k → Bool,
        rademacherVec k (Function.update ε a (!(ε a))) i *
        rademacherVec k (Function.update ε a (!(ε a))) j *
        rademacherVec k (Function.update ε a (!(ε a))) l *
        rademacherVec k (Function.update ε a (!(ε a))) m =
        -(rademacherVec k ε i * rademacherVec k ε j *
          rademacherVec k ε l * rademacherVec k ε m) := fun ε => by
      have hfac : ∀ idx : Fin k,
          rademacherVec k (Function.update ε a (!(ε a))) idx =
          (if idx = a then -1 else 1) * rademacherVec k ε idx := fun idx => by
        by_cases h : idx = a
        · subst h; simp only [rademacherVec, Function.update_self, ↓reduceIte]
          cases ε idx <;> norm_num
        · simp [rademacherVec, h]
      rw [hfac i, hfac j, hfac l, hfac m]
      have hprod : (if i = a then (-1 : ℝ) else 1) * (if j = a then -1 else 1) *
          (if l = a then -1 else 1) * (if m = a then -1 else 1) = -1 := by
        by_cases h1 : i = a <;> by_cases h2 : j = a <;> by_cases h3 : l = a <;> by_cases h4 : m = a
        all_goals simp only [h1, h2, h3, h4, ↓reduceIte] at ha ⊢
        all_goals first | (rcases ha with ha | ha <;> omega) | norm_num
      calc _ = ((if i = a then (-1 : ℝ) else 1) * (if j = a then -1 else 1) *
            (if l = a then -1 else 1) * (if m = a then -1 else 1)) *
            (rademacherVec k ε i * rademacherVec k ε j *
              rademacherVec k ε l * rademacherVec k ε m) := by ring
        _ = _ := by rw [hprod]; ring
    simp_rw [hneg, Finset.sum_neg_distrib] at hflip
    linarith

/-- Khintchine `L¹` lower bound for Rademacher sums:
`euclidNorm u ≤ ∑ ε, |dot u (rademacherGen k ε)|`. -/
theorem rademacher_khintchine {k : ℕ} (u : Vec k) :
    euclidNorm u ≤ ∑ ε : Fin k → Bool, |dot u (rademacherGen k ε)| := by
  have hM2 : (∑ ε : Fin k → Bool, |dot u (rademacherVec k ε)| ^ 2) =
      (2 : ℝ) ^ k * euclidNormSq u := by
    have hsq : ∀ ε, |dot u (rademacherVec k ε)| ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, u i * u j * (rademacherVec k ε i * rademacherVec k ε j) := by
      intro ε
      rw [sq_abs, dot, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin k,
        (∑ ε : Fin k → Bool, ∑ j : Fin k,
          u i * u j * (rademacherVec k ε i * rademacherVec k ε j)) =
        ∑ j : Fin k, u i * u j * (if i = j then (2 : ℝ) ^ k else 0) := fun i => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, sum_rademacher_mul]
    simp_rw [hinner]
    simp only [euclidNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hM4 : (∑ ε : Fin k → Bool, |dot u (rademacherVec k ε)| ^ 4) ≤
      3 * (2 : ℝ) ^ k * (euclidNormSq u) ^ 2 := by
    have h4 : ∀ ε, |dot u (rademacherVec k ε)| ^ 4 =
        ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, ∑ m : Fin k,
          (u i * u j * u l * u m) *
          (rademacherVec k ε i * rademacherVec k ε j *
            rademacherVec k ε l * rademacherVec k ε m) := by
      intro ε
      have habs4 : |dot u (rademacherVec k ε)| ^ 4 = (dot u (rademacherVec k ε)) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [habs4, dot]
      set a : Fin k → ℝ := fun i => u i * rademacherVec k ε i
      have hpow : (∑ i : Fin k, a i) ^ 4 =
          ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, ∑ m : Fin k, a i * a j * a l * a m := by
        have hsq : (∑ i : Fin k, a i) ^ 4 =
            (((∑ i : Fin k, a i) * (∑ j : Fin k, a j)) * (∑ l : Fin k, a l)) * (∑ m : Fin k, a m) := by
          ring
        rw [hsq]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
      rw [hpow]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by dsimp [a]; ring
    simp_rw [h4]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin k,
        (∑ ε : Fin k → Bool, ∑ j : Fin k, ∑ l : Fin k, ∑ m : Fin k,
          u i * u j * u l * u m *
            (rademacherVec k ε i * rademacherVec k ε j *
              rademacherVec k ε l * rademacherVec k ε m)) =
        ∑ j : Fin k, ∑ l : Fin k, ∑ m : Fin k,
          (u i * u j * u l * u m) *
          (if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (2 : ℝ) ^ k else 0) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, sum_rademacher_four]
    simp_rw [hswap]
    have hle_pt : ∀ i j l m : Fin k,
        u i * u j * u l * u m *
          (if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (2 : ℝ) ^ k else 0) ≤
        (2 : ℝ) ^ k *
          ((if i = j ∧ l = m then u i ^ 2 * u l ^ 2 else 0) +
           (if i = l ∧ j = m then u i ^ 2 * u j ^ 2 else 0) +
           (if i = m ∧ j = l then u i ^ 2 * u j ^ 2 else 0)) := by
      intro i j l m
      have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      by_cases h1 : i = j ∧ l = m
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [true_and, true_or, ↓reduceIte]
        have hnn1 : 0 ≤ (if i = l ∧ i = l then u i ^ 2 * u i ^ 2 else 0) := by split_ifs <;> positivity
        have hprod : u i * u i * u l * u l = u i ^ 2 * u l ^ 2 := by ring
        rw [hprod]
        nlinarith [sq_nonneg (u i), sq_nonneg (u l)]
      · by_cases h2 : i = l ∧ j = m
        · rcases h2 with ⟨rfl, rfl⟩
          simp only [h1, true_and, true_or, or_true, ↓reduceIte, zero_add]
          have hnn2 : 0 ≤ (if i = j ∧ j = i then u i ^ 2 * u j ^ 2 else 0) := by
            split_ifs <;> positivity
          have hprod : u i * u j * u i * u j = u i ^ 2 * u j ^ 2 := by ring
          rw [hprod]
          nlinarith [sq_nonneg (u i), sq_nonneg (u j)]
        · by_cases h3 : i = m ∧ j = l
          · rcases h3 with ⟨rfl, rfl⟩
            simp only [h1, true_and, or_true, ↓reduceIte, zero_add]
            have hprod : u i * u j * u j * u i = u i ^ 2 * u j ^ 2 := by ring
            rw [hprod]
            nlinarith [sq_nonneg (u i), sq_nonneg (u j)]
          · simp [h1, h2, h3]
    calc (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, ∑ m : Fin k,
          u i * u j * u l * u m *
            (if (i = j ∧ l = m) ∨ (i = l ∧ j = m) ∨ (i = m ∧ j = l) then (2 : ℝ) ^ k else 0))
        ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, ∑ m : Fin k,
            (2 : ℝ) ^ k *
              ((if i = j ∧ l = m then u i ^ 2 * u l ^ 2 else 0) +
               (if i = l ∧ j = m then u i ^ 2 * u j ^ 2 else 0) +
               (if i = m ∧ j = l then u i ^ 2 * u j ^ 2 else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => hle_pt i j l m
      _ = 3 * (2 : ℝ) ^ k * (euclidNormSq u) ^ 2 := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          have hA : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, ∑ m : Fin k,
              if i = j ∧ l = m then u i ^ 2 * u l ^ 2 else 0) = (euclidNormSq u) ^ 2 := by
            simp only [euclidNormSq, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_eq_single l]
              · simp; ring
              · intro m _ hml; simp [Ne.symm hml]
              · intro hl; exact absurd (Finset.mem_univ l) hl
            · intro j _ hji
              refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => ?_
              simp [Ne.symm hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have hB : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, ∑ m : Fin k,
              if i = l ∧ j = m then u i ^ 2 * u j ^ 2 else 0) = (euclidNormSq u) ^ 2 := by
            simp only [euclidNormSq, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp; ring
              · intro m _ hmj; simp [Ne.symm hmj]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro l _ hli
              refine Finset.sum_eq_zero fun m _ => ?_
              simp [Ne.symm hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have hC : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, ∑ m : Fin k,
              if i = m ∧ j = l then u i ^ 2 * u j ^ 2 else 0) = (euclidNormSq u) ^ 2 := by
            simp only [euclidNormSq, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single i]
              · simp; ring
              · intro m _ hmi; simp [Ne.symm hmi]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            · intro l _ hlj
              refine Finset.sum_eq_zero fun m _ => ?_
              simp [Ne.symm hlj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [hA, hB, hC]; ring
  have h124 := sum_sq_cube_le_sum_sq_mul_sum_pow_four Finset.univ
    (x := fun ε : Fin k → Bool => |dot u (rademacherVec k ε)|) (fun _ _ => abs_nonneg _)
  rw [hM2] at h124
  set S := ∑ ε : Fin k → Bool, |dot u (rademacherVec k ε)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgen : (∑ ε : Fin k → Bool, |dot u (rademacherGen k ε)|) =
      (Real.sqrt 3 / (2 : ℝ) ^ k) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [rademacherGen, dot_smul_right, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ Real.sqrt 3 / (2 : ℝ) ^ k by positivity)]
  rw [hgen]
  rcases (euclidNormSq_nonneg u).eq_or_lt with hu0 | hupos
  · rw [euclidNorm, ← hu0, Real.sqrt_zero]; positivity
  · have hcube : ((2 : ℝ) ^ k * euclidNormSq u) ^ 3 ≤
        S ^ 2 * (3 * (2 : ℝ) ^ k * (euclidNormSq u) ^ 2) :=
      h124.trans (mul_le_mul_of_nonneg_left hM4 (sq_nonneg S))
    have hfac : (0 : ℝ) < (2 : ℝ) ^ k * (euclidNormSq u) ^ 2 := by positivity
    have hsq_le : ((2 : ℝ) ^ k) ^ 2 * euclidNormSq u ≤ 3 * S ^ 2 := by
      have h1 : (((2 : ℝ) ^ k) ^ 2 * euclidNormSq u) * ((2 : ℝ) ^ k * (euclidNormSq u) ^ 2) ≤
          (3 * S ^ 2) * ((2 : ℝ) ^ k * (euclidNormSq u) ^ 2) := by linarith
      exact le_of_mul_le_mul_right h1 hfac
    have hgoal_sq : euclidNormSq u ≤ ((Real.sqrt 3 / (2 : ℝ) ^ k) * S) ^ 2 := by
      have h2k : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2 := by positivity
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      have hdiv : euclidNormSq u * ((2 : ℝ) ^ k) ^ 2 ≤ 3 * S ^ 2 := by linarith
      calc euclidNormSq u
          = (euclidNormSq u * ((2 : ℝ) ^ k) ^ 2) / ((2 : ℝ) ^ k) ^ 2 := by
              field_simp [h2k.ne']
        _ ≤ (3 * S ^ 2) / ((2 : ℝ) ^ k) ^ 2 :=
              div_le_div_of_nonneg_right hdiv h2k.le
        _ = 3 / ((2 : ℝ) ^ k) ^ 2 * S ^ 2 := by ring
    calc euclidNorm u = Real.sqrt (euclidNormSq u) := rfl
      _ ≤ Real.sqrt (((Real.sqrt 3 / (2 : ℝ) ^ k) * S) ^ 2) := Real.sqrt_le_sqrt hgoal_sq
      _ = (Real.sqrt 3 / (2 : ℝ) ^ k) * S := Real.sqrt_sq (by positivity)

/-- Every vector in the unit Euclidean ball `B₂^k` lies in the Rademacher zonotope
`∑_ε [-rademacherGen k ε, rademacherGen k ε]`. -/
theorem ball_subset_rademacher_zonotope {k : ℕ} (v : Vec k) (hv : euclidNorm v ≤ 1) :
    ∃ c : (Fin k → Bool) → ℝ, (∀ ε, c ε ∈ Set.Icc (-1 : ℝ) 1) ∧
      v = ∑ ε : Fin k → Bool, c ε • rademacherGen k ε := by
  let L : ((Fin k → Bool) → ℝ) →ₗ[ℝ] Vec k :=
    { toFun := fun c => ∑ ε, c ε • rademacherGen k ε
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let Z : Set (Vec k) := L '' Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  suffices hmem : v ∈ Z by
    obtain ⟨c, hc, rfl⟩ := hmem
    exact ⟨c, fun ε => hc ε (Set.mem_univ ε), rfl⟩
  have hZ_comp : IsCompact Z :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image L.continuous_of_finiteDimensional
  have hZ_conv : Convex ℝ Z := (convex_pi fun _ _ => convex_Icc (-1 : ℝ) 1).linear_image L
  by_contra hv_not
  obtain ⟨f, α, hfv, hfZ⟩ := geometric_hahn_banach_point_closed hZ_conv hZ_comp.isClosed hv_not
  let u : Vec k := fun i => f (Pi.single i 1)
  have hf_eq : ∀ x : Vec k, f x = dot u x := by
    intro x
    have hx : x = ∑ i : Fin k, x i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dot, u, mul_comm]
  -- Pick `z₀ = ∑ ε, (-sign(dot u (rademacherGen k ε))) • rademacherGen k ε ∈ Z` so `f z₀ = -∑ |dot u ...|`.
  let c₀ : (Fin k → Bool) → ℝ := fun ε =>
    if 0 ≤ dot u (rademacherGen k ε) then -1 else 1
  have hz₀_mem : L c₀ ∈ Z := by
    refine ⟨c₀, fun ε _ => ?_, rfl⟩
    dsimp only [c₀]; split_ifs <;> norm_num
  have hfz₀ : f (L c₀) = -(∑ ε, |dot u (rademacherGen k ε)|) := by
    change f (∑ ε, c₀ ε • rademacherGen k ε) = _
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [map_smul, smul_eq_mul, hf_eq]
    dsimp only [c₀]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · push Not at h; rw [one_mul, abs_of_neg h]; ring
  have h1 : f v < f (L c₀) := lt_trans hfv (hfZ _ hz₀_mem)
  rw [hfz₀, hf_eq v] at h1
  have hcs : -euclidNorm u ≤ dot u v := by
    have hsq := dot_sq_le_mul u v
    have hvsq : euclidNormSq v ≤ 1 := by
      rw [← euclidNorm_sq]; nlinarith [euclidNorm_nonneg v]
    have h2 : (dot u v) ^ 2 ≤ euclidNormSq u := by nlinarith [euclidNormSq_nonneg u]
    have habs : |dot u v| ≤ euclidNorm u := by
      calc |dot u v| = Real.sqrt ((dot u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (euclidNormSq u) := Real.sqrt_le_sqrt h2
        _ = euclidNorm u := rfl
    linarith [neg_abs_le (dot u v)]
  linarith [rademacher_khintchine u]

/-! ## Minkowski addition of line segments and one-segment volume formula -/

/-- Minkowski sum of `K` with the symmetric segment `[-w, w]`. -/
def segAdd {n : ℕ} (K : Set (Vec n)) (w : Vec n) : Set (Vec n) :=
  {y | ∃ x ∈ K, ∃ t ∈ Set.Icc (-1 : ℝ) 1, y = x + t • w}

/-- Iterated Minkowski sum of `K` with a list of symmetric segments `[-v, v]`. -/
def zonotopeAdd {n : ℕ} (K : Set (Vec n)) : List (Vec n) → Set (Vec n)
  | [] => K
  | w :: L => segAdd (zonotopeAdd K L) w

theorem segAdd_compact {n : ℕ} {K : Set (Vec n)} (hK : IsCompact K) (w : Vec n) :
    IsCompact (segAdd K w) := by
  have heq : segAdd K w = (fun p : Vec n × ℝ => p.1 + p.2 • w) '' (K ×ˢ Set.Icc (-1 : ℝ) 1) := by
    ext y
    simp only [segAdd, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩; exact ⟨x, t, ⟨hx, ht⟩, rfl⟩
    · rintro ⟨x, t, ⟨hx, ht⟩, rfl⟩; exact ⟨x, hx, t, ht, rfl⟩
  rw [heq]
  exact (hK.prod isCompact_Icc).image (continuous_fst.add (continuous_snd.smul continuous_const))

theorem segAdd_convex {n : ℕ} {K : Set (Vec n)} (hK : Convex ℝ K) (w : Vec n) :
    Convex ℝ (segAdd K w) := by
  rintro _ ⟨x₁, hx₁, t₁, ht₁, rfl⟩ _ ⟨x₂, hx₂, t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨a • x₁ + b • x₂, hK hx₁ hx₂ ha hb hab, a * t₁ + b * t₂,
    convex_Icc (-1 : ℝ) 1 ht₁ ht₂ ha hb hab, ?_⟩
  simp only [smul_add, add_smul, smul_smul]; abel

theorem zonotopeAdd_compact {n : ℕ} {K : Set (Vec n)} (hK : IsCompact K) (L : List (Vec n)) :
    IsCompact (zonotopeAdd K L) := by
  induction L with
  | nil => exact hK
  | cons w L ih => exact segAdd_compact ih w

theorem zonotopeAdd_convex {n : ℕ} {K : Set (Vec n)} (hK : Convex ℝ K) (L : List (Vec n)) :
    Convex ℝ (zonotopeAdd K L) := by
  induction L with
  | nil => exact hK
  | cons w L ih => exact segAdd_convex ih w

theorem segAdd_zero {n : ℕ} (K : Set (Vec n)) : segAdd K 0 = K := by
  ext y
  simp only [segAdd, Set.mem_ofPred_eq, smul_zero, add_zero]
  constructor
  · rintro ⟨x, hx, _, _, rfl⟩; exact hx
  · intro hy; exact ⟨y, hy, 0, by norm_num, rfl⟩

/-- 1D chord-thickening volume formula: for a compact convex set `I ⊆ ℝ` and `r ≥ 0`,
`volume (I + [-r, r]) = volume I + (if I.Nonempty then ENNReal.ofReal (2 * r) else 0)`. -/
private theorem volume_1d_thickening {I : Set ℝ} (hcomp : IsCompact I) (hconv : Convex ℝ I)
    {r : ℝ} (hr : 0 ≤ r) :
    volume {y : ℝ | ∃ z ∈ I, ∃ t ∈ Set.Icc (-1 : ℝ) 1, y = z + t * r} =
      volume I + if I.Nonempty then ENNReal.ofReal (2 * r) else 0 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp only [hne, ↓reduceIte]
    obtain ⟨a, ha_mem, ha_min⟩ := hcomp.exists_isMinOn hne continuousOn_id
    obtain ⟨b, hb_mem, hb_max⟩ := hcomp.exists_isMaxOn hne continuousOn_id
    have hab : a ≤ b := ha_min hb_mem
    have hI_eq : I = Set.Icc a b := by
      ext x
      constructor
      · intro hx; exact ⟨ha_min hx, hb_max hx⟩
      · intro hx; exact hconv.ordConnected.out ha_mem hb_mem hx
    have hthick : {y : ℝ | ∃ z ∈ I, ∃ t ∈ Set.Icc (-1 : ℝ) 1, y = z + t * r} =
        Set.Icc (a - r) (b + r) := by
      rw [hI_eq]
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨z, ⟨hza, hzb⟩, t, ⟨ht1, ht2⟩, rfl⟩
        constructor <;> nlinarith
      · rintro ⟨hy1, hy2⟩
        let z := max a (min b y)
        have hz : a ≤ z ∧ z ≤ b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
        refine ⟨z, hz, ?_⟩
        rcases hr.eq_or_lt with rfl | hrpos
        · refine ⟨0, by norm_num, ?_⟩
          have : z = y := by
            dsimp [z]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          linarith
        · refine ⟨(y - z) / r, ?_, by field_simp [hrpos.ne']; ring⟩
          rw [le_div_iff₀ hrpos, div_le_iff₀ hrpos]
          dsimp only [z]
          constructor
          · rcases le_total b y with hby | hyb
            · rw [min_eq_left hby, max_eq_right hab]; linarith
            · rw [min_eq_right hyb]
              rcases le_total a y with hay | hya
              · rw [max_eq_right hay]; linarith
              · rw [max_eq_left hya]; linarith
          · rcases le_total b y with hby | hyb
            · rw [min_eq_left hby, max_eq_right hab]; linarith
            · rw [min_eq_right hyb]
              rcases le_total a y with hay | hya
              · rw [max_eq_right hay]; linarith
              · rw [max_eq_left hya]; linarith
    rw [hthick, hI_eq, Real.volume_Icc, Real.volume_Icc,
      show b + r - (a - r) = (b - a) + 2 * r by ring,
      ENNReal.ofReal_add (sub_nonneg.mpr hab) (by positivity)]

/-- One-segment Minkowski sum volume formula in `Vec (d + 1)`:
for a compact convex set `K ⊂ Vec (d + 1)` and `w ≠ 0`, rotating `w / |w|` to the last axis
via `Q` gives
`volume (segAdd K w) = volume K + ENNReal.ofReal (2 * |w|) * volume (proj K)`. -/
theorem volume_segAdd_eq {d : ℕ} {K : Set (Vec (d + 1))}
    (hcomp : IsCompact K) (hconv : Convex ℝ K)
    {w : Vec (d + 1)} (hw : w ≠ 0)
    {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hQ : IsOrthogonalMatrix Q)
    (hQw : Q.transpose.mulVec (Pi.single ⟨d, by omega⟩ 1) = (euclidNorm w)⁻¹ • w) :
    volume (segAdd K w) =
      volume K + ENNReal.ofReal (2 * euclidNorm w) *
        volume (Prod.fst '' (coordSplit d 1 '' (Q.mulVec '' K))) := by
  have hw_pos : 0 < euclidNorm w := by
    rw [euclidNorm, Real.sqrt_pos]
    have hne : ∃ i, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    obtain ⟨i, hi⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i))
  have hQ_w : Q.mulVec w = euclidNorm w • Pi.single ⟨d, by omega⟩ 1 := by
    have h1 := congrArg Q.mulVec hQw
    rw [Matrix.mulVec_mulVec, hQ.mul_transpose, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (euclidNorm w • ·) h1.symm
    rwa [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul] at h2
  let φ : Vec (d + 1) → Vec d × Vec 1 := fun x => coordSplit d 1 (Q.mulVec x)
  let φ_inv : Vec d × Vec 1 → Vec (d + 1) := fun p => Q.transpose.mulVec (coordJoin p.1 p.2)
  have hφ_left : ∀ x, φ_inv (φ x) = x := fun x => by
    simp only [φ, φ_inv, coordJoin_coordSplit, Matrix.mulVec_mulVec]
    rw [hQ, Matrix.one_mulVec]
  have hφ_mp : MeasurePreserving φ volume (volume.prod volume) :=
    (LogConcaveEntropy278.split_preserving d 1).comp (orth_measurePreserving hQ)
  have hcont_Q : Continuous Q.mulVec := Q.mulVecLin.continuous_of_finiteDimensional
  have hcont_split : Continuous (coordSplit d 1) := by
    refine Continuous.prodMk ?_ ?_ <;> exact continuous_pi fun i => continuous_apply _
  have hcont_φ : Continuous φ := hcont_split.comp hcont_Q
  have hK_eq : volume K = (volume.prod volume) (φ '' K) := by
    have hpre : φ ⁻¹' (φ '' K) = K := Set.preimage_image_eq K (Function.LeftInverse.injective hφ_left)
    have hm : MeasurableSet (φ '' K) := (hcomp.image hcont_φ).isClosed.measurableSet
    rw [← hφ_mp.measure_preimage hm.nullMeasurableSet, hpre]
  have hS_eq : volume (segAdd K w) = (volume.prod volume) (φ '' segAdd K w) := by
    have hpre : φ ⁻¹' (φ '' segAdd K w) = segAdd K w :=
      Set.preimage_image_eq _ (Function.LeftInverse.injective hφ_left)
    have hm : MeasurableSet (φ '' segAdd K w) :=
      ((segAdd_compact hcomp w).image hcont_φ).isClosed.measurableSet
    rw [← hφ_mp.measure_preimage hm.nullMeasurableSet, hpre]
  rw [hK_eq, hS_eq]
  have hφ_img : Prod.fst '' (coordSplit d 1 '' (Q.mulVec '' K)) = Prod.fst '' (φ '' K) := by
    ext y; simp [φ]
  rw [hφ_img]
  set K' := φ '' K
  set S' := φ '' segAdd K w
  have hK'_comp : IsCompact K' := hcomp.image hcont_φ
  have hS'_comp : IsCompact S' := (segAdd_compact hcomp w).image hcont_φ
  have hφ_add : ∀ x₁ x₂, φ (x₁ + x₂) = φ x₁ + φ x₂ := fun x₁ x₂ => by
    ext i
    · change (Q.mulVec (x₁ + x₂)) (finSumFinEquiv (Sum.inl i)) =
        (Q.mulVec x₁) (finSumFinEquiv (Sum.inl i)) + (Q.mulVec x₂) (finSumFinEquiv (Sum.inl i))
      rw [Matrix.mulVec_add, Pi.add_apply]
    · change (Q.mulVec (x₁ + x₂)) (finSumFinEquiv (Sum.inr i)) =
        (Q.mulVec x₁) (finSumFinEquiv (Sum.inr i)) + (Q.mulVec x₂) (finSumFinEquiv (Sum.inr i))
      rw [Matrix.mulVec_add, Pi.add_apply]
  have hφ_smul : ∀ (t : ℝ) x, φ (t • x) = t • φ x := fun t x => by
    ext i
    · change (Q.mulVec (t • x)) (finSumFinEquiv (Sum.inl i)) =
        t * (Q.mulVec x) (finSumFinEquiv (Sum.inl i))
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    · change (Q.mulVec (t • x)) (finSumFinEquiv (Sum.inr i)) =
        t * (Q.mulVec x) (finSumFinEquiv (Sum.inr i))
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hφ_w : φ w = (0, fun _ => euclidNorm w) := by
    ext i
    · change (Q.mulVec w) (finSumFinEquiv (Sum.inl i)) = 0
      rw [hQ_w, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have hne : (Fin.castAdd 1 i : Fin (d + 1)) ≠ ⟨d, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [finSumFinEquiv, hne]
    · fin_cases i
      change (Q.mulVec w) (finSumFinEquiv (Sum.inr (0 : Fin 1))) = euclidNorm w
      rw [hQ_w, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have heq : finSumFinEquiv (Sum.inr (0 : Fin 1) : Fin d ⊕ Fin 1) = ⟨d, by omega⟩ := by
        ext; simp [finSumFinEquiv]
      simp [heq]
  have hK'_conv : Convex ℝ K' := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    exact ⟨a • x₁ + b • x₂, hconv hx₁ hx₂ ha hb hab, by rw [hφ_add, hφ_smul, hφ_smul]⟩
  rw [Measure.prod_apply hS'_comp.isClosed.measurableSet,
      Measure.prod_apply hK'_comp.isClosed.measurableSet]
  have hslice : ∀ y : Vec d,
      volume (Prod.mk y ⁻¹' S') =
        volume (Prod.mk y ⁻¹' K') +
          (if y ∈ Prod.fst '' K' then ENNReal.ofReal (2 * euclidNorm w) else 0) := by
    intro y
    let e1 := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp1 := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    let I : Set ℝ := {r | (y, fun _ : Fin 1 => r) ∈ K'}
    have hI_comp : IsCompact I := by
      have hcont_l : Continuous (fun r : ℝ => (y, fun _ : Fin 1 => r)) :=
        continuous_const.prodMk (continuous_pi fun _ => continuous_id)
      have hclosed : IsClosed I := hK'_comp.isClosed.preimage hcont_l
      obtain ⟨R, hR⟩ := hK'_comp.isBounded.exists_norm_le
      refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed,
        Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun r hr => ?_⟩⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := hR _ hr
      have h2 : ‖r‖ ≤ ‖(fun _ : Fin 1 => r)‖ := norm_le_pi_norm (fun _ : Fin 1 => r) 0
      exact h2.trans ((le_max_right _ _).trans h1)
    have hI_conv : Convex ℝ I := by
      intro r₁ hr₁ r₂ hr₂ a b ha hb hab
      have hcomb : (y, fun _ : Fin 1 => a • r₁ + b • r₂) =
          a • (y, fun _ : Fin 1 => r₁) + b • (y, fun _ : Fin 1 => r₂) := by
        ext i
        · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [← add_mul, hab, one_mul]
        · simp
      change (y, fun _ : Fin 1 => a • r₁ + b • r₂) ∈ K'
      rw [hcomb]
      exact hK'_conv hr₁ hr₂ ha hb hab
    have hpre_K : e1.symm ⁻¹' (Prod.mk y ⁻¹' K') = I := by ext r; rfl
    have hpre_S : e1.symm ⁻¹' (Prod.mk y ⁻¹' S') =
        {r : ℝ | ∃ z ∈ I, ∃ t ∈ Set.Icc (-1 : ℝ) 1, r = z + t * euclidNorm w} := by
      ext r
      simp only [Set.mem_preimage, S', Set.mem_image, segAdd, Set.mem_ofPred_eq, I, e1,
        MeasurableEquiv.funUnique_symm_apply]
      constructor
      · rintro ⟨_, ⟨x, hx, t, ht, rfl⟩, hxy⟩
        rw [hφ_add, hφ_smul, hφ_w] at hxy
        have h1 : (φ x).1 = y := by
          have := congrArg Prod.fst hxy
          simpa using this
        have h2 : (φ x).2 0 + t * euclidNorm w = r := by
          have := congrFun (congrArg Prod.snd hxy) 0
          simpa using this
        refine ⟨(φ x).2 0, ?_, t, ht, h2.symm⟩
        have hxeq : (y, fun _ : Fin 1 => (φ x).2 0) = φ x := by
          ext i
          · exact congrFun h1.symm i
          · fin_cases i; rfl
        rw [hxeq]; exact ⟨x, hx, rfl⟩
      · rintro ⟨z, ⟨x, hx, hxz⟩, t, ht, rfl⟩
        refine ⟨x + t • w, ⟨x, hx, t, ht, rfl⟩, ?_⟩
        rw [hφ_add, hφ_smul, hφ_w, hxz]
        ext i <;> simp
    have hK_meas : MeasurableSet (Prod.mk y ⁻¹' K') :=
      hK'_comp.isClosed.measurableSet.preimage (continuous_const.prodMk continuous_id).measurable
    have hS_meas : MeasurableSet (Prod.mk y ⁻¹' S') :=
      hS'_comp.isClosed.measurableSet.preimage (continuous_const.prodMk continuous_id).measurable
    have hS_vol : volume (Prod.mk y ⁻¹' S') = volume (e1.symm ⁻¹' (Prod.mk y ⁻¹' S')) :=
      (hmp1.measure_preimage hS_meas.nullMeasurableSet).symm
    have hK_vol : volume (Prod.mk y ⁻¹' K') = volume (e1.symm ⁻¹' (Prod.mk y ⁻¹' K')) :=
      (hmp1.measure_preimage hK_meas.nullMeasurableSet).symm
    rw [hS_vol, hK_vol, hpre_S, hpre_K, volume_1d_thickening hI_comp hI_conv hw_pos.le]
    congr 1
    have hiff : I.Nonempty ↔ y ∈ Prod.fst '' K' := by
      constructor
      · rintro ⟨r, hr⟩; exact ⟨(y, fun _ => r), hr, rfl⟩
      · rintro ⟨⟨y', z⟩, hz, rfl⟩
        refine ⟨z 0, ?_⟩
        have : (fun _ : Fin 1 => z 0) = z := by funext i; fin_cases i; rfl
        simpa only [I, Set.mem_ofPred_eq, this] using hz
    by_cases h : I.Nonempty
    · simp [h, hiff.mp h]
    · have h' : y ∉ Prod.fst '' K' := mt hiff.mpr h
      simp [h, h']
  simp_rw [hslice]
  have hK'_slice_meas : Measurable fun y : Vec d => volume (Prod.mk y ⁻¹' K') :=
    measurable_measure_prodMk_left hK'_comp.isClosed.measurableSet
  have hproj_meas : MeasurableSet (Prod.fst '' K') :=
    (hK'_comp.image continuous_fst).isClosed.measurableSet
  rw [lintegral_add_left hK'_slice_meas]
  congr 1
  have hind_eq : (fun y : Vec d =>
      if y ∈ Prod.fst '' K' then ENNReal.ofReal (2 * euclidNorm w) else 0) =
      (Prod.fst '' K').indicator (fun _ => ENNReal.ofReal (2 * euclidNorm w)) := by
    funext y; simp [Set.indicator]
  rw [hind_eq, lintegral_indicator hproj_meas, setLIntegral_const]

/-! ## `phiModulus` properties -/

theorem phiModulus_nonneg (p : ℝ≥0∞) (t : ℝ) : 0 ≤ phiModulus p t := by
  unfold phiModulus
  split_ifs with h1 h2 h3
  · exact le_rfl
  · linarith
  · exact Real.rpow_nonneg (by linarith) _
  · exact Real.rpow_nonneg (by linarith) _

theorem phiModulus_zero (p : ℝ≥0∞) : phiModulus p 0 = 0 := by
  simp [phiModulus]

theorem phiModulus_at_one (p : ℝ≥0∞) : phiModulus p 1 = 1 := by
  unfold phiModulus
  split_ifs with h1 h2 h3
  · linarith
  · rfl
  · simp
  · linarith

theorem phiModulus_exp_pos {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p ≠ ∞) :
    0 < (1 : ℝ) / (1 + 1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hfin
  positivity

theorem phiModulus_mono {p : ℝ≥0∞} (hp : 1 ≤ p) : Monotone (phiModulus p) := by
  intro s t hst
  rcases le_or_gt s 0 with hs0 | hspos
  · rw [show phiModulus p s = 0 by simp [phiModulus, hs0]]
    exact phiModulus_nonneg p t
  · have htpos : 0 < t := lt_of_lt_of_le hspos hst
    rcases le_or_gt s 1 with hs1 | hsgt
    · rcases le_or_gt t 1 with ht1 | htgt
      · simp only [phiModulus, not_le.mpr hspos, not_le.mpr htpos, hs1, ht1, ↓reduceIte]
        by_cases hpinf : p = ∞
        · simp [hpinf, hst]
        · simp only [hpinf, ↓reduceIte]
          exact Real.rpow_le_rpow hspos.le hst (phiModulus_exp_pos hp hpinf).le
      · have hs_le_one : phiModulus p s ≤ 1 := by
          simp only [phiModulus, not_le.mpr hspos, hs1, ↓reduceIte]
          by_cases hpinf : p = ∞
          · simp [hpinf, hs1]
          · simp only [hpinf, ↓reduceIte]
            exact Real.rpow_le_one hspos.le hs1 (phiModulus_exp_pos hp hpinf).le
        have h1_le_t : 1 ≤ phiModulus p t := by
          simp only [phiModulus, not_le.mpr htpos, not_le.mpr htgt, ↓reduceIte]
          exact Real.one_le_rpow htgt.le (by norm_num)
        exact hs_le_one.trans h1_le_t
    · have htgt : 1 < t := lt_of_lt_of_le hsgt hst
      simp only [phiModulus, not_le.mpr hspos, not_le.mpr htpos, not_le.mpr hsgt, not_le.mpr htgt,
        ↓reduceIte]
      exact Real.rpow_le_rpow hspos.le hst (by norm_num)

theorem phiModulus_continuousOn {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ContinuousOn (phiModulus p) (Set.Ici 0) := by
  have h1 : ContinuousOn (phiModulus p) (Set.Icc 0 1) := by
    by_cases hpinf : p = ∞
    · refine continuousOn_id.congr fun t ht => ?_
      unfold phiModulus
      rcases ht.1.eq_or_lt with rfl | hpos
      · simp
      · simp [not_le.mpr hpos, ht.2, hpinf]
    · have hexp : 0 < (1 : ℝ) / (1 + 1 / p.toReal) := phiModulus_exp_pos hp hpinf
      refine (continuous_id.rpow_const fun _ => Or.inr hexp.le).continuousOn.congr fun t ht => ?_
      unfold phiModulus
      rcases ht.1.eq_or_lt with rfl | hpos
      · simp only [le_refl, ↓reduceIte, id_eq]
        rw [Real.zero_rpow hexp.ne']
      · simp [not_le.mpr hpos, ht.2, hpinf]
  have h2 : ContinuousOn (phiModulus p) (Set.Ici 1) := by
    refine (continuous_id.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousOn.congr
      fun t ht => ?_
    unfold phiModulus
    rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | hgt
    · split_ifs with ha hb hc
      · linarith
      · simp
      · simp
      · linarith
    · have ha : ¬ t ≤ 0 := by linarith
      have hb : ¬ t ≤ 1 := not_le.mpr hgt
      simp [ha, hb]
  have hunion : Set.Icc (0 : ℝ) 1 ∪ Set.Ici 1 = Set.Ici 0 := Set.Icc_union_Ici_eq_Ici zero_le_one
  rw [← hunion]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici

theorem phiModulus_k32 {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0∞) :
    phiModulus p ((k : ℝ) ^ ((3 : ℝ) / 2)) = (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases hk1.eq_or_lt with hk_eq | hk_gt
  · rw [← hk_eq, Real.one_rpow, phiModulus_at_one]
  · have hgt : 1 < (k : ℝ) ^ ((3 : ℝ) / 2) := Real.one_lt_rpow hk_gt (by norm_num)
    unfold phiModulus
    have h1 : ¬ (k : ℝ) ^ ((3 : ℝ) / 2) ≤ 0 := by linarith
    have h2 : ¬ (k : ℝ) ^ ((3 : ℝ) / 2) ≤ 1 := not_le.mpr hgt
    simp only [h1, h2, ↓reduceIte]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ k)]
    norm_num

theorem phiModulus_min_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p) (w : ℝ) :
    phiModulus p ((n : ℝ) * min w (Real.sqrt (n : ℝ))) =
      min (phiModulus p ((n : ℝ) * w)) (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn32 : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
    norm_num
  rcases le_total w (Real.sqrt (n : ℝ)) with hle | hge
  · rw [min_eq_left hle]
    have hle32 : (n : ℝ) * w ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← hn32]; exact mul_le_mul_of_nonneg_left hle hn_pos.le
    have hphi_le : phiModulus p ((n : ℝ) * w) ≤ (n : ℝ) := by
      calc phiModulus p ((n : ℝ) * w)
          ≤ phiModulus p ((n : ℝ) ^ ((3 : ℝ) / 2)) := phiModulus_mono hp hle32
        _ = (n : ℝ) := phiModulus_k32 hn p
    rw [min_eq_left hphi_le]
  · rw [min_eq_right hge, hn32, phiModulus_k32 hn p]
    have hge32 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) * w := by
      rw [← hn32]; exact mul_le_mul_of_nonneg_left hge hn_pos.le
    have hphi_ge : (n : ℝ) ≤ phiModulus p ((n : ℝ) * w) := by
      calc (n : ℝ) = phiModulus p ((n : ℝ) ^ ((3 : ℝ) / 2)) := (phiModulus_k32 hn p).symm
        _ ≤ phiModulus p ((n : ℝ) * w) := phiModulus_mono hp hge32
    rw [min_eq_right hphi_ge]

end ProjectionLoss.SubspaceRank

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder BigOperators Pointwise

namespace ProjectionLoss

/-!
# Section 6: Cost-Envelope Volume Expansion, Equation `(6.4)`, and Lemma 6.1

We prove:
1. Exact Minkowski volume expansion for adding a segment `[-w, w]` and a finite zonotope to any
   compact convex set `K ⊂ ℝ^n` (`volume_add_segment`, `volume_add_zonotope`).
2. Rademacher Khintchine `L¹–L²` inequality and exact inclusion of any PSD ellipsoid
   `E = D^{1/2} B_2^n` inside the scaled Rademacher zonotope (`diagEllipsoid_subset_radZonotope`),
   yielding the general Minkowski ellipsoid volume expansion (`volume_add_diagEllipsoid_le`).
3. Exact Cauchy–Binet second-moment identity for Rademacher parallelepiped volumes
   (`rademacher_parVol_sq_avg`).
4. Layer-cake integration of projected superlevels and general radial/ellipsoidal cost-envelope
   bounds, culminating in **`eq_noise_det_of_profile`** (`(6.4)`) and **`lem_6_1_of_profile`**
   (Lemma 6.1).
-/

/-! ## Section 1: Matrix, orthogonal, and parallelepiped volume helpers -/

/-- Orthogonal matrices preserve dot products. -/
theorem IsOrthogonalMatrix.dot_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) (x y : Vec n) :
    dot (Q.mulVec x) (Q.mulVec y) = dot x y := by
  rw [dot_mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- Orthogonal matrices preserve squared Euclidean norms. -/
theorem IsOrthogonalMatrix.euclidNormSq_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) (x : Vec n) :
    euclidNormSq (Q.mulVec x) = euclidNormSq x := by
  rw [← dot_self, ← dot_self, hQ.dot_mulVec]

/-- Orthogonal matrices preserve Euclidean norms. -/
theorem IsOrthogonalMatrix.euclidNorm_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) (x : Vec n) :
    euclidNorm (Q.mulVec x) = euclidNorm x := by
  simp only [euclidNorm, hQ.euclidNormSq_mulVec]

/-- Transpose of an orthogonal matrix is orthogonal. -/
theorem IsOrthogonalMatrix.transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) : IsOrthogonalMatrix Q.transpose := by
  rw [IsOrthogonalMatrix, Matrix.transpose_transpose]
  exact hQ.mul_transpose

/-- Product of orthogonal matrices is orthogonal. -/
theorem IsOrthogonalMatrix.mul {n : ℕ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsOrthogonalMatrix Q₁) (h₂ : IsOrthogonalMatrix Q₂) :
    IsOrthogonalMatrix (Q₁ * Q₂) := by
  rw [IsOrthogonalMatrix, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁.transpose,
    h₁, Matrix.one_mul, h₂]

/-- Orthogonal linear map preserves Lebesgue volume of any set. -/
theorem IsOrthogonalMatrix.volume_image {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) (K : Set (Vec n)) :
    volume (Q.mulVec '' K) = volume K := by
  have heq : (Q.mulVec '' K) = (hQ.toLinearEquiv : Vec n →ₗ[ℝ] Vec n) '' K := rfl
  rw [heq, Measure.addHaar_image_linearMap volume (hQ.toLinearEquiv : Vec n →ₗ[ℝ] Vec n) K]
  have hdet : |(hQ.toLinearEquiv : Vec n →ₗ[ℝ] Vec n).det| = 1 := by
    rw [← LogConcaveEntropy278.Affine.mat_det, hQ.mat_toLinearEquiv, hQ.abs_det]
  rw [hdet, ENNReal.ofReal_one, one_mul]

/-- Householder construction: given a nonzero vector `u ∈ ℝ^{n+1}`, there exists an orthogonal
matrix `Q` such that `Qᵀ e_n = ‖u‖⁻¹ • u`. -/
theorem exists_orth_last_row_unit {n : ℕ} (v : Vec (n + 1)) (hv : euclidNorm v = 1) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsOrthogonalMatrix Q ∧
      Q.transpose.mulVec (Pi.single (Fin.last n) 1) = v := by
  let idx : Fin (n + 1) := Fin.last n
  let e : Vec (n + 1) := Pi.single idx 1
  have hv2 : euclidNormSq v = 1 := by
    rw [← euclidNorm_sq, hv, one_pow]
  have he2 : euclidNormSq e = 1 := by
    simp only [euclidNormSq, e]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ idx) h
  by_cases hve : v = e
  · refine ⟨1, by simp [IsOrthogonalMatrix], ?_⟩
    rw [Matrix.transpose_one, Matrix.one_mulVec, hve]
  · let w : Vec (n + 1) := v - e
    have hw_sq : euclidNormSq w = 2 * (1 - dot v e) := by
      have h1 : euclidNormSq w = euclidNormSq v - 2 * dot v e + euclidNormSq e := by
        simp only [w, euclidNormSq, dot, Pi.sub_apply, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith [h1, hv2, he2]
    have hw_pos : 0 < euclidNormSq w := by
      have hne : ∃ i, w i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hve; funext i; exact sub_eq_zero.mp (hall i)
      obtain ⟨i, hi⟩ := hne
      calc 0 < (w i) ^ 2 := sq_pos_of_ne_zero hi
        _ ≤ ∑ j : Fin (n + 1), (w j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    have hwe : dot w e = -(1 - dot v e) := by
      have : dot w e = dot v e - dot e e := dot_sub_left v e e
      rw [dot_self, he2] at this
      linarith
    let c : ℝ := 2 / euclidNormSq w
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      1 - Matrix.of fun i j => c * (w i * w j)
    have hQsymm : Q.transpose = Q := by
      ext i j
      simp only [Q, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_apply, Matrix.one_apply,
        Matrix.transpose_apply, Matrix.of_apply, mul_comm (w j) (w i)]
      by_cases h : i = j <;> simp [h, eq_comm]
    refine ⟨Q, ?_, ?_⟩
    · rw [IsOrthogonalMatrix, hQsymm]
      ext i j
      simp only [Matrix.mul_apply, Q, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      have hsum : (∑ k : Fin (n + 1),
          ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
          ((if k = j then (1 : ℝ) else 0) - c * (w k * w j))) =
          (if i = j then (1 : ℝ) else 0) - 2 * c * (w i * w j) +
            c ^ 2 * (w i * w j) * euclidNormSq w := by
        have hstep : ∀ k : Fin (n + 1),
            ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
            ((if k = j then (1 : ℝ) else 0) - c * (w k * w j)) =
            (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
            (if i = k then c * (w k * w j) else 0) -
            (if k = j then c * (w i * w k) else 0) +
            c ^ 2 * (w i * w j) * (w k) ^ 2 := fun k => by
          by_cases hik : i = k <;> by_cases hkj : k = j
          · subst hik; subst hkj; simp; ring
          · subst hik; simp [hkj]; ring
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
      have hsum : (∑ j : Fin (n + 1), ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) =
          e i - c * w i * dot w e := by
        have hstep : ∀ j : Fin (n + 1),
            ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j =
            (if i = j then e j else 0) - (c * w i) * (w j * e j) := fun j => by
          by_cases hij : i = j <;> simp [hij] <;> ring
        simp_rw [hstep, Finset.sum_sub_distrib]
        rw [Finset.sum_ite_eq Finset.univ i, ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte, dot]
      rw [hsum]
      have hce : c * dot w e = -1 := by
        dsimp [c]
        rw [hw_sq, hwe]
        have hne : 1 - dot v e ≠ 0 := by linarith
        field_simp [hne]
      have : e i - c * w i * dot w e = e i - (c * dot w e) * w i := by ring
      rw [this, hce]
      simp [w]

/-- Column matrix `n × j` whose `r`-th column is `v r`. -/
def colMat {n j : ℕ} (v : Fin j → Vec n) : Matrix (Fin n) (Fin j) ℝ :=
  Matrix.of fun i r => v r i

/-- Gram matrix `j × j` with `(r, s)` entry `dot (v r) (v s)`. -/
def gramMat {n j : ℕ} (v : Fin j → Vec n) : Matrix (Fin j) (Fin j) ℝ :=
  (colMat v).transpose * colMat v

theorem gramMat_apply {n j : ℕ} (v : Fin j → Vec n) (r s : Fin j) :
    gramMat v r s = dot (v r) (v s) := by
  simp [gramMat, colMat, Matrix.mul_apply, dot]

theorem gramMat_posSemidef {n j : ℕ} (v : Fin j → Vec n) : (gramMat v).PosSemidef := by
  simpa only [gramMat, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (colMat v)

theorem gramMat_det_nonneg {n j : ℕ} (v : Fin j → Vec n) : 0 ≤ (gramMat v).det :=
  (gramMat_posSemidef v).det_nonneg

/-- `j`-dimensional parallelepiped volume `√(det (Vᵀ V))` of a `j`-tuple of vectors in `ℝ^n`. -/
def parVol {n j : ℕ} (v : Fin j → Vec n) : ℝ :=
  Real.sqrt (gramMat v).det

theorem parVol_nonneg {n j : ℕ} (v : Fin j → Vec n) : 0 ≤ parVol v :=
  Real.sqrt_nonneg _

theorem parVol_sq {n j : ℕ} (v : Fin j → Vec n) : parVol v ^ 2 = (gramMat v).det :=
  Real.sq_sqrt (gramMat_det_nonneg v)

theorem parVol_zero {n : ℕ} (v : Fin 0 → Vec n) : parVol v = 1 := by
  simp [parVol, gramMat]

theorem gramMat_orth {n j : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsOrthogonalMatrix Q)
    (v : Fin j → Vec n) :
    gramMat (fun r => Q.mulVec (v r)) = gramMat v := by
  ext r s
  rw [gramMat_apply, gramMat_apply, hQ.dot_mulVec]

theorem parVol_orth {n j : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsOrthogonalMatrix Q)
    (v : Fin j → Vec n) :
    parVol (fun r => Q.mulVec (v r)) = parVol v := by
  simp only [parVol, gramMat_orth hQ]

theorem parVol_perm {n j : ℕ} (v : Fin j → Vec n) (σ : Equiv.Perm (Fin j)) :
    parVol (v ∘ σ) = parVol v := by
  simp only [parVol]
  congr 1
  have hsub : gramMat (v ∘ σ) = ((gramMat v).submatrix σ id).submatrix id σ := by
    ext r s; simp [gramMat_apply]
  rw [hsub, Matrix.det_permute', Matrix.det_permute, ← mul_assoc]
  have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsq, one_mul]

theorem parVol_smul {n j : ℕ} (c : ℝ) (v : Fin j → Vec n) :
    parVol (fun r => c • v r) = |c| ^ j * parVol v := by
  have hG : gramMat (fun r => c • v r) = (c ^ 2) • gramMat v := by
    ext r s
    simp only [gramMat_apply, Matrix.smul_apply, smul_eq_mul, dot_smul_left, dot_smul_right]
    ring
  rw [parVol, hG, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity)]
  have h1 : Real.sqrt ((c ^ 2) ^ j) = |c| ^ j := by
    rw [← pow_mul, mul_comm 2 j, pow_mul, Real.sqrt_sq_eq_abs, abs_pow]
  rw [h1, parVol]

/-- If `v : Fin j → Vec n` is linearly dependent, then `parVol v = 0`. -/
theorem parVol_eq_zero_of_not_linearIndependent {n j : ℕ} {v : Fin j → Vec n}
    (hdep : ¬ LinearIndependent ℝ v) : parVol v = 0 := by
  rw [parVol, Real.sqrt_eq_zero (gramMat_det_nonneg v)]
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hsum, r₀, hr₀⟩ := hdep
  have hker : (gramMat v).mulVec c = 0 := by
    funext s
    have hdot : (gramMat v).mulVec c s = dot (v s) (∑ r, c r • v r) := by
      simp only [Matrix.mulVec, dotProduct, gramMat_apply, dot, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, hsum]
    simp [dot]
  by_contra hdet
  have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hker
  exact hr₀ (congrFun hc0 r₀)

theorem parVol_eq_zero_of_not_injective {n j : ℕ} {v : Fin j → Vec n}
    (hni : ¬ Function.Injective v) : parVol v = 0 :=
  parVol_eq_zero_of_not_linearIndependent fun hli => hni hli.injective

theorem parVol_eq_zero_of_exists_zero {n j : ℕ} {v : Fin j → Vec n} {r : Fin j}
    (hr : v r = 0) : parVol v = 0 :=
  parVol_eq_zero_of_not_linearIndependent fun hli => hli.ne_zero r hr

/-- Height-times-base formula for parallelepiped volume when appending a vector `u` along the
last coordinate of an orthogonal frame `Q`. -/
theorem parVol_snoc_orth {n j : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : IsOrthogonalMatrix Q) {u : Vec (n + 1)} (hu : u ≠ 0)
    (hQu : Q.transpose.mulVec (Pi.single (Fin.last n) 1) = (euclidNorm u)⁻¹ • u)
    (v : Fin j → Vec (n + 1)) :
    parVol (Fin.snoc v u) =
      euclidNorm u * parVol (fun r => (coordSplit n 1 (Q.mulVec (v r))).1) := by
  have hu_pos : 0 < euclidNorm u := by
    rw [euclidNorm, Real.sqrt_pos]
    have hne : ∃ i, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨i, hi⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i))
  have hQ_u : Q.mulVec u = euclidNorm u • Pi.single (Fin.last n) 1 := by
    have h1 := congrArg Q.mulVec hQu
    rw [Matrix.mulVec_mulVec, hQ.mul_transpose, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun x => euclidNorm u • x) h1
    rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul] at h2
    exact h2.symm
  rw [← parVol_orth hQ (Fin.snoc v u)]
  let v' : Fin j → Vec n := fun r => (coordSplit n 1 (Q.mulVec (v r))).1
  let c : Fin j → ℝ := fun r => Q.mulVec (v r) (Fin.last n)
  let G : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
    gramMat (fun r => Q.mulVec (Fin.snoc (α := fun _ => Vec (n + 1)) v u r))
  let D : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
    Matrix.of fun r s =>
      Fin.lastCases
        (Fin.lastCases (euclidNorm u ^ 2) (fun _ => 0) s)
        (fun r' => Fin.lastCases 0 (fun s' => gramMat v' r' s') s)
        r
  let E : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
    Matrix.of fun r s =>
      if r = s then 1
      else if r = Fin.last j then
        Fin.lastCases 0 (fun s' => c s' / euclidNorm u) s
      else 0
  have hG_eq : G = E.transpose * D * E := by
    have hDE : ∀ a b : Fin (j + 1), (D * E) a b =
        Fin.lastCases
          (Fin.lastCases (euclidNorm u ^ 2) (fun b' => euclidNorm u * c b') b)
          (fun a' => Fin.lastCases 0 (fun b' => gramMat v' a' b') b)
          a := by
      intro a b
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · have hzero : ∀ x : Fin j, D (Fin.last j) x.castSucc * E x.castSucc b = 0 := fun x => by
          simp [D]
        rw [Finset.sum_eq_zero fun x _ => hzero x, zero_add]
        refine Fin.lastCases ?_ (fun b' => ?_) b
        · simp [D, E]
        · have hne : (Fin.last j : Fin (j + 1)) ≠ b'.castSucc := (Fin.castSucc_ne_last b').symm
          simp only [D, E, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
            if_neg hne, ↓reduceIte]
          field_simp [hu_pos.ne']
      · have hlast : D a'.castSucc (Fin.last j) * E (Fin.last j) b = 0 := by
          simp [D]
        rw [hlast, add_zero]
        refine Fin.lastCases ?_ (fun b' => ?_) b
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : x.castSucc ≠ Fin.last j := Fin.castSucc_ne_last x
          simp [E, hne]
        · simp only [Fin.lastCases_castSucc]
          rw [Finset.sum_eq_single b']
          · simp [D, E]
          · intro x _ hxb
            have h1 : x.castSucc ≠ b'.castSucc := fun h => hxb (Fin.castSucc_injective j h)
            have h2 : x.castSucc ≠ Fin.last j := Fin.castSucc_ne_last x
            simp [E, h1, h2]
          · intro hb'; exact absurd (Finset.mem_univ b') hb'
    have hdot_split : ∀ x y : Vec (n + 1),
        dot x y = dot (coordSplit n 1 x).1 (coordSplit n 1 y).1 + x (Fin.last n) * y (Fin.last n) := by
      intro x y
      simp only [dot, Fin.sum_univ_castSucc]
      rfl
    ext r s
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp_rw [hDE]
    refine Fin.lastCases ?_ (fun r' => ?_) r <;> refine Fin.lastCases ?_ (fun s' => ?_) s
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, Finset.sum_const_zero, zero_add]
      simp only [G, gramMat_apply, Fin.snoc_last, hQ_u, Matrix.transpose_apply, E,
        Matrix.of_apply, ↓reduceIte, one_mul, dot_smul_left, dot_smul_right, dot]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [sq]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      have hzero : ∀ x : Fin j, E.transpose (Fin.last j) x.castSucc * gramMat v' x s' = 0 := fun x => by
        simp [E, Fin.castSucc_ne_last x]
      rw [Finset.sum_eq_zero fun x _ => hzero x, zero_add]
      simp only [G, gramMat_apply, Fin.snoc_last, Fin.snoc_castSucc, hQ_u, Matrix.transpose_apply,
        E, Matrix.of_apply, ↓reduceIte, one_mul, dot_smul_left, dot]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [c]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, Finset.sum_const_zero, zero_add]
      have hne : (Fin.last j : Fin (j + 1)) ≠ r'.castSucc := (Fin.castSucc_ne_last r').symm
      simp only [G, gramMat_apply, Fin.snoc_last, Fin.snoc_castSucc, hQ_u, Matrix.transpose_apply,
        E, Matrix.of_apply, ite_eq_right_iff.mpr (fun h => (hne h).elim), ↓reduceIte,
        Fin.lastCases_castSucc, dot_smul_right, dot]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, c]
        field_simp [hu_pos.ne']
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [Finset.sum_eq_single r']
      · have hne : (Fin.last j : Fin (j + 1)) ≠ r'.castSucc := (Fin.castSucc_ne_last r').symm
        simp only [G, gramMat_apply, Fin.snoc_castSucc, Matrix.transpose_apply, E, Matrix.of_apply,
          ↓reduceIte, one_mul, ite_eq_right_iff.mpr (fun h => (hne h).elim), Fin.lastCases_castSucc]
        rw [hdot_split]
        change dot (v' r') (v' s') + c r' * c s' =
          gramMat v' r' s' + c r' / euclidNorm u * (euclidNorm u * c s')
        rw [gramMat_apply]
        field_simp [hu_pos.ne']
      · intro x _ hxr
        have h1 : x.castSucc ≠ r'.castSucc := fun h => hxr (Fin.castSucc_injective j h)
        have h2 : x.castSucc ≠ Fin.last j := Fin.castSucc_ne_last x
        simp [E, h1, h2]
      · intro hr'; exact absurd (Finset.mem_univ r') hr'
  have hdetE : E.det = 1 := by
    rw [← Matrix.det_transpose]
    have htri : E.transpose.BlockTriangular id := by
      intro a b hab
      change b < a at hab
      have hne : b ≠ a := ne_of_lt hab
      have hnotlast : b ≠ Fin.last j := by
        intro hb; rw [hb] at hab; exact (Fin.le_last a).not_gt hab
      simp [E, hne, hnotlast]
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_eq_one fun a _ => by simp [E]
  have hdetD : D.det = euclidNorm u ^ 2 * (gramMat v').det := by
    rw [Matrix.det_succ_row D (Fin.last j), Fin.sum_univ_castSucc]
    have hzero : ∀ x : Fin j,
        (-1 : ℝ) ^ ((Fin.last j : ℕ) + (x.castSucc : ℕ)) *
          D (Fin.last j) x.castSucc * (D.submatrix (Fin.last j).succAbove x.castSucc.succAbove).det = 0 :=
      fun x => by simp [D]
    rw [Finset.sum_eq_zero fun x _ => hzero x, zero_add]
    have hsign : (-1 : ℝ) ^ ((Fin.last j : ℕ) + (Fin.last j : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hsub : D.submatrix (Fin.last j).succAbove (Fin.last j).succAbove = gramMat v' := by
      ext a b
      simp [D, Fin.succAbove_last]
    rw [hsign, one_mul, hsub]
    simp [D]
  have hdet_eq : (gramMat (fun r => Q.mulVec (Fin.snoc (α := fun _ => Vec (n + 1)) v u r))).det =
      euclidNorm u ^ 2 * (gramMat v').det := by
    change G.det = _
    rw [hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetE, hdetD, one_mul, mul_one]
  rw [parVol, hdet_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu_pos.le, parVol]

/-! ## Section 2: Orthogonal projection frames and projection volumes -/

/-- Projection of a set `K ⊂ Vec (d + j)` onto the first `d` coordinates in orthogonal frame `Q`. -/
def projSet {d j : ℕ} (Q : Matrix (Fin (d + j)) (Fin (d + j)) ℝ) (K : Set (Vec (d + j))) :
    Set (Vec d) :=
  Prod.fst '' (coordSplit d j '' (Q.mulVec '' K))

theorem mem_projSet_iff {d j : ℕ} {Q : Matrix (Fin (d + j)) (Fin (d + j)) ℝ}
    (hQ : IsOrthogonalMatrix Q) {K : Set (Vec (d + j))} {y : Vec d} :
    y ∈ projSet Q K ↔ ∃ z : Vec j, Q.transpose.mulVec (coordJoin y z) ∈ K := by
  constructor
  · rintro ⟨⟨y', z⟩, ⟨x, ⟨w, hw, rfl⟩, hsp⟩, rfl⟩
    refine ⟨z, ?_⟩
    have h1 : coordJoin y' z = Q.mulVec w := by
      have := congrArg (fun p : Vec d × Vec j => coordJoin p.1 p.2) hsp
      simpa only [coordJoin_coordSplit] using this.symm
    rw [h1, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    exact hw
  · rintro ⟨z, hz⟩
    refine ⟨(y, z), ⟨coordJoin y z, ⟨Q.transpose.mulVec (coordJoin y z), hz, ?_⟩,
      coordSplit_coordJoin y z⟩, rfl⟩
    rw [Matrix.mulVec_mulVec, hQ.mul_transpose, Matrix.one_mulVec]

theorem projSet_compact {d j : ℕ} (Q : Matrix (Fin (d + j)) (Fin (d + j)) ℝ)
    {K : Set (Vec (d + j))} (hK : IsCompact K) : IsCompact (projSet Q K) := by
  have h1 : Continuous Q.mulVec := Q.mulVecLin.continuous_of_finiteDimensional
  have h2 : Continuous (coordSplit d j) :=
    Continuous.prodMk (continuous_pi fun _ => continuous_apply _)
      (continuous_pi fun _ => continuous_apply _)
  exact ((hK.image h1).image h2).image continuous_fst

theorem projSet_convex {d j : ℕ} (Q : Matrix (Fin (d + j)) (Fin (d + j)) ℝ)
    {K : Set (Vec (d + j))} (hK : Convex ℝ K) : Convex ℝ (projSet Q K) := by
  let L : Vec (d + j) →ₗ[ℝ] Vec d :=
    { toFun := fun x => (coordSplit d j (Q.mulVec x)).1
      map_add' := fun x y => by
        funext i
        change (Q.mulVec (x + y)) (finSumFinEquiv (Sum.inl i)) =
          (Q.mulVec x) (finSumFinEquiv (Sum.inl i)) + (Q.mulVec y) (finSumFinEquiv (Sum.inl i))
        simp [Matrix.mulVec_add]
      map_smul' := fun c x => by
        funext i
        change (Q.mulVec (c • x)) (finSumFinEquiv (Sum.inl i)) =
          c * (Q.mulVec x) (finSumFinEquiv (Sum.inl i))
        simp [Matrix.mulVec_smul] }
  have heq : projSet Q K = L '' K := by
    ext y
    constructor
    · rintro ⟨⟨y', z⟩, ⟨x, ⟨w, hw, rfl⟩, hsp⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      change (coordSplit d j (Q.mulVec w)).1 = y'
      rw [hsp]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨coordSplit d j (Q.mulVec w), ⟨Q.mulVec w, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
  rw [heq]
  exact hK.linear_image L

/-- Given linearly independent `v : Fin j → Vec (d + j)`, there exists an orthogonal matrix `Q`
whose last `j` rows span `span ℝ (range v)`. -/
theorem exists_orth_last_span {d j : ℕ} {v : Fin j → Vec (d + j)}
    (hv : LinearIndependent ℝ v) :
    ∃ Q : Matrix (Fin (d + j)) (Fin (d + j)) ℝ, IsOrthogonalMatrix Q ∧
      ∀ x : Vec (d + j),
        (coordSplit d j (Q.mulVec x)).1 = 0 ↔ x ∈ Submodule.span ℝ (Set.range v) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + j))) :=
    Submodule.span ℝ (Set.range (fun r => toEuclid (v r)))
  have hliW : LinearIndependent ℝ (fun r => toEuclid (v r)) :=
    hv.map' toEuclid.toLinearMap toEuclid.ker
  have hrankW : Module.finrank ℝ W = j := by
    rw [finrank_span_eq_card hliW, Fintype.card_fin]
  have hrankWperp : Module.finrank ℝ Wᗮ = d := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [hrankW, finrank_euclideanSpace_fin] at hadd
    omega
  let b1 : OrthonormalBasis (Fin d) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hrankWperp)
  let b2 : OrthonormalBasis (Fin j) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hrankW)
  let rowVec : Fin (d + j) → EuclideanSpace ℝ (Fin (d + j)) :=
    Fin.append (fun a => (b1 a : EuclideanSpace ℝ (Fin (d + j))))
      (fun b => (b2 b : EuclideanSpace ℝ (Fin (d + j))))
  have horth : Orthonormal ℝ rowVec := by
    rw [orthonormal_iff_ite]
    intro i₁ i₂
    refine Fin.addCases (fun a₁ => ?_) (fun b₁ => ?_) i₁ <;>
      refine Fin.addCases (fun a₂ => ?_) (fun b₂ => ?_) i₂
    · simp only [rowVec, Fin.append_left]
      have h1 := orthonormal_iff_ite.mp b1.orthonormal a₁ a₂
      have hcoe : inner ℝ (b1 a₁ : EuclideanSpace ℝ (Fin (d + j))) (b1 a₂ : EuclideanSpace ℝ (Fin (d + j))) =
          inner ℝ (b1 a₁) (b1 a₂) := rfl
      rw [hcoe, h1]
      by_cases ha : a₁ = a₂
      · subst ha; simp
      · have hne : Fin.castAdd j a₁ ≠ Fin.castAdd j a₂ := fun h' => ha (Fin.castAdd_injective _ _ h')
        simp [ha, hne]
    · simp only [rowVec, Fin.append_left, Fin.append_right]
      have hne : Fin.castAdd j a₁ ≠ Fin.natAdd d b₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [if_neg hne]
      exact Submodule.inner_left_of_mem_orthogonal (b2 b₂).2 (b1 a₁).2
    · simp only [rowVec, Fin.append_left, Fin.append_right]
      have hne : Fin.natAdd d b₁ ≠ Fin.castAdd j a₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [if_neg hne]
      exact Submodule.inner_right_of_mem_orthogonal (b2 b₁).2 (b1 a₂).2
    · simp only [rowVec, Fin.append_right]
      have h2 := orthonormal_iff_ite.mp b2.orthonormal b₁ b₂
      have hcoe : inner ℝ (b2 b₁ : EuclideanSpace ℝ (Fin (d + j))) (b2 b₂ : EuclideanSpace ℝ (Fin (d + j))) =
          inner ℝ (b2 b₁) (b2 b₂) := rfl
      rw [hcoe, h2]
      by_cases hb : b₁ = b₂
      · subst hb; simp
      · have hne : Fin.natAdd d b₁ ≠ Fin.natAdd d b₂ := fun h' => hb (Fin.natAdd_injective _ _ h')
        simp [hb, hne]
  let Q : Matrix (Fin (d + j)) (Fin (d + j)) ℝ :=
    Matrix.of fun r c => fromEuclid (rowVec r) c
  have hQQ : Q * Q.transpose = 1 := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hinner : inner ℝ (rowVec r₁) (rowVec r₂) =
        ∑ c : Fin (d + j), fromEuclid (rowVec r₁) c * fromEuclid (rowVec r₂) c := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, RCLike.star_def, conj_trivial]
      refine Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [← hinner]
    exact orthonormal_iff_ite.mp horth r₁ r₂
  have hQ : IsOrthogonalMatrix Q := mul_eq_one_comm.mp hQQ
  refine ⟨Q, hQ, fun x => ?_⟩
  have hcoord : ∀ a : Fin d, (coordSplit d j (Q.mulVec x)).1 a = inner ℝ (rowVec (Fin.castAdd j a)) (toEuclid x) := by
    intro a
    change (Q.mulVec x) (finSumFinEquiv (Sum.inl a)) = _
    simp only [finSumFinEquiv_apply_left, Matrix.mulVec, dotProduct, Q, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, RCLike.star_def, conj_trivial]
    refine Finset.sum_congr rfl fun c _ => by simp [fromEuclid, toEuclid, mul_comm]
  constructor
  · intro h0
    have hmem_perp : toEuclid x ∈ Wᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu_eq : u = ∑ a : Fin d, b1.repr ⟨u, hu⟩ a • (b1 a : EuclideanSpace ℝ (Fin (d + j))) := by
        have h := congrArg Subtype.val (b1.sum_repr ⟨u, hu⟩)
        simpa [Submodule.coe_sum] using h.symm
      rw [hu_eq, sum_inner]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [inner_smul_left]
      have ha : inner ℝ (b1 a : EuclideanSpace ℝ (Fin (d + j))) (toEuclid x) = 0 := by
        have h1 := congrFun h0 a
        rw [hcoord a] at h1
        simpa only [rowVec, Fin.append_left, Pi.zero_apply] using h1
      rw [ha, mul_zero]
    rw [Submodule.orthogonal_orthogonal] at hmem_perp
    have hW_eq : W = (Submodule.span ℝ (Set.range v)).map toEuclid.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [hW_eq] at hmem_perp
    rcases hmem_perp with ⟨x', hx', hxx'⟩
    have := toEuclid.injective hxx'
    rwa [← this]
  · intro hx
    have htx : toEuclid x ∈ W := by
      have hW_eq : W = (Submodule.span ℝ (Set.range v)).map toEuclid.toLinearMap := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [hW_eq]
      exact ⟨x, hx, rfl⟩
    funext a
    rw [hcoord a]
    simp only [rowVec, Fin.append_left]
    exact Submodule.inner_left_of_mem_orthogonal htx (b1 a).2

/-- Two orthogonal matrices with the same kernel-of-first-`d`-coordinates define isometric
projections, hence equal `d`-dimensional projection volume. -/
theorem volume_projSet_eq_of_same_ker {d j : ℕ}
    {Q₁ Q₂ : Matrix (Fin (d + j)) (Fin (d + j)) ℝ}
    (hQ₁ : IsOrthogonalMatrix Q₁) (hQ₂ : IsOrthogonalMatrix Q₂)
    (hker : ∀ x : Vec (d + j),
      (coordSplit d j (Q₁.mulVec x)).1 = 0 ↔ (coordSplit d j (Q₂.mulVec x)).1 = 0)
    (K : Set (Vec (d + j))) :
    volume (projSet Q₁ K) = volume (projSet Q₂ K) := by
  let M : Matrix (Fin (d + j)) (Fin (d + j)) ℝ := Q₂ * Q₁.transpose
  have hM : IsOrthogonalMatrix M := hQ₂.mul hQ₁.transpose
  have hM_ker : ∀ z : Vec j, (coordSplit d j (M.mulVec (coordJoin (0 : Vec d) z))).1 = 0 := by
    intro z
    have h1 : (coordSplit d j (Q₁.mulVec (Q₁.transpose.mulVec (coordJoin (0 : Vec d) z)))).1 = 0 := by
      rw [Matrix.mulVec_mulVec, hQ₁.mul_transpose, Matrix.one_mulVec, coordSplit_coordJoin]
    have h2 := (hker _).mp h1
    rwa [Matrix.mulVec_mulVec] at h2
  have hMt_ker : ∀ z : Vec j, (coordSplit d j (M.transpose.mulVec (coordJoin (0 : Vec d) z))).1 = 0 := by
    intro z
    have h1 : (coordSplit d j (Q₂.mulVec (Q₂.transpose.mulVec (coordJoin (0 : Vec d) z)))).1 = 0 := by
      rw [Matrix.mulVec_mulVec, hQ₂.mul_transpose, Matrix.one_mulVec, coordSplit_coordJoin]
    have h2 := (hker _).mpr h1
    have hMt : M.transpose = Q₁ * Q₂.transpose := by
      simp [M, Matrix.transpose_mul]
    rw [hMt, ← Matrix.mulVec_mulVec]
    exact h2
  have hM_tr : ∀ (a : Fin d) (b : Fin j), M (Fin.castAdd j a) (Fin.natAdd d b) = 0 := by
    intro a b
    have h := congrFun (hM_ker (Pi.single b 1)) a
    have hjoin : coordJoin (0 : Vec d) (Pi.single b (1 : ℝ)) = Pi.single (Fin.natAdd d b) 1 := by
      funext i
      refine Fin.addCases (fun a' => ?_) (fun b' => ?_) i
      · simp [coordJoin, Fin.append_left, Pi.single_apply,
          show (Fin.castAdd j a' : Fin (d + j)) ≠ Fin.natAdd d b by
            intro hc; have := congrArg Fin.val hc; simp at this; omega]
      · simp [coordJoin, Fin.append_right, Pi.single_apply]
    rw [hjoin] at h
    change (M.mulVec (Pi.single (Fin.natAdd d b) 1)) (Fin.castAdd j a) = 0 at h
    simpa [Matrix.mulVec_single] using h
  have hM_bl : ∀ (b : Fin j) (a : Fin d), M (Fin.natAdd d b) (Fin.castAdd j a) = 0 := by
    intro b a
    have h := congrFun (hMt_ker (Pi.single b 1)) a
    have hjoin : coordJoin (0 : Vec d) (Pi.single b (1 : ℝ)) = Pi.single (Fin.natAdd d b) 1 := by
      funext i
      refine Fin.addCases (fun a' => ?_) (fun b' => ?_) i
      · simp [coordJoin, Fin.append_left, Pi.single_apply,
          show (Fin.castAdd j a' : Fin (d + j)) ≠ Fin.natAdd d b by
            intro hc; have := congrArg Fin.val hc; simp at this; omega]
      · simp [coordJoin, Fin.append_right, Pi.single_apply]
    rw [hjoin] at h
    change (M.transpose.mulVec (Pi.single (Fin.natAdd d b) 1)) (Fin.castAdd j a) = 0 at h
    simpa [Matrix.mulVec_single, Matrix.transpose_apply] using h
  let R : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a₁ a₂ => M (Fin.castAdd j a₁) (Fin.castAdd j a₂)
  have hR : IsOrthogonalMatrix R := by
    ext a₁ a₂
    have hMentry := congrFun (congrFun hM (Fin.castAdd j a₁)) (Fin.castAdd j a₂)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, R, Matrix.of_apply] at hMentry ⊢
    rw [Fin.sum_univ_add] at hMentry
    have h2 : (∑ b : Fin j, M (Fin.natAdd d b) (Fin.castAdd j a₁) * M (Fin.natAdd d b) (Fin.castAdd j a₂)) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [hM_bl b a₁, zero_mul]
    rw [h2, add_zero] at hMentry
    simpa [Fin.castAdd_inj] using hMentry
  have hM_top : ∀ u : Vec (d + j), (coordSplit d j (M.mulVec u)).1 = R.mulVec (coordSplit d j u).1 := by
    intro u
    funext a
    change (M.mulVec u) (finSumFinEquiv (Sum.inl a)) = _
    simp only [finSumFinEquiv_apply_left, Matrix.mulVec, dotProduct, R, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    have h2 : (∑ b : Fin j, M (Fin.castAdd j a) (Fin.natAdd d b) * u (Fin.natAdd d b)) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [hM_tr a b, zero_mul]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun a' _ => ?_
    change M (Fin.castAdd j a) (Fin.castAdd j a') * u (Fin.castAdd j a') =
      M (Fin.castAdd j a) (Fin.castAdd j a') * u (finSumFinEquiv (Sum.inl a'))
    simp [finSumFinEquiv]
  have himg : projSet Q₂ K = R.mulVec '' projSet Q₁ K := by
    ext y₂
    constructor
    · rw [mem_projSet_iff hQ₂]
      rintro ⟨z₂, hz₂⟩
      let u := Q₁.mulVec (Q₂.transpose.mulVec (coordJoin y₂ z₂))
      refine ⟨(coordSplit d j u).1, ?_, ?_⟩
      · rw [mem_projSet_iff hQ₁]
        refine ⟨(coordSplit d j u).2, ?_⟩
        rw [coordJoin_coordSplit]
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, hQ₁, Matrix.one_mulVec]
        exact hz₂
      · rw [← hM_top u]
        have huM : M.mulVec u = coordJoin y₂ z₂ := by
          dsimp only [u, M]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have hprod : Q₂ * Q₁.transpose * Q₁ * Q₂.transpose = 1 := by
            calc Q₂ * Q₁.transpose * Q₁ * Q₂.transpose
                = Q₂ * (Q₁.transpose * Q₁) * Q₂.transpose := by simp only [Matrix.mul_assoc]
              _ = Q₂ * Q₂.transpose := by rw [hQ₁, Matrix.mul_one]
              _ = 1 := hQ₂.mul_transpose
          rw [hprod, Matrix.one_mulVec]
        rw [huM, coordSplit_coordJoin]
    · rintro ⟨y₁, hy₁, rfl⟩
      rw [mem_projSet_iff hQ₁] at hy₁
      rcases hy₁ with ⟨z₁, hz₁⟩
      rw [mem_projSet_iff hQ₂]
      let u := coordJoin y₁ z₁
      have hMu : (coordSplit d j (M.mulVec u)).1 = R.mulVec y₁ := by
        rw [hM_top u, coordSplit_coordJoin]
      refine ⟨(coordSplit d j (M.mulVec u)).2, ?_⟩
      rw [← hMu, coordJoin_coordSplit]
      dsimp only [M]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ₂, Matrix.one_mul]
      exact hz₁
  rw [himg, hR.volume_image]

/-- Canonical orthogonal frame for a linearly independent `j`-tuple `v : Fin j → Vec (d + j)`. -/
def orthFrameOfSpan {d j : ℕ} {v : Fin j → Vec (d + j)} (hv : LinearIndependent ℝ v) :
    Matrix (Fin (d + j)) (Fin (d + j)) ℝ :=
  (exists_orth_last_span hv).choose

theorem orthFrameOfSpan_orth {d j : ℕ} {v : Fin j → Vec (d + j)} (hv : LinearIndependent ℝ v) :
    IsOrthogonalMatrix (orthFrameOfSpan hv) :=
  (exists_orth_last_span hv).choose_spec.1

theorem orthFrameOfSpan_ker {d j : ℕ} {v : Fin j → Vec (d + j)} (hv : LinearIndependent ℝ v)
    (x : Vec (d + j)) :
    (coordSplit d j ((orthFrameOfSpan hv).mulVec x)).1 = 0 ↔
      x ∈ Submodule.span ℝ (Set.range v) :=
  (exists_orth_last_span hv).choose_spec.2 x

/-- Orthogonal projection volume `|P_{(span v)⊥} K|_d` for `v : Fin j → Vec n` (`j ≤ n`).
Returns `0` when `v` is linearly dependent (where `parVol v = 0`). -/
def projVol {n j : ℕ} (hj : j ≤ n) (K : Set (Vec n)) (v : Fin j → Vec n) : ℝ :=
  open Classical in
  if hv : LinearIndependent ℝ v then
    let e : Fin ((n - j) + j) ≃ Fin n := finCongr (Nat.sub_add_cancel hj)
    let K' : Set (Vec ((n - j) + j)) := (fun x : Vec ((n - j) + j) => x ∘ e.symm) ⁻¹' K
    let v' : Fin j → Vec ((n - j) + j) := fun r => v r ∘ e
    have hv' : LinearIndependent ℝ v' := by
      let L : Vec n ≃ₗ[ℝ] Vec ((n - j) + j) := LinearEquiv.funCongrLeft ℝ ℝ e
      exact hv.map' L.toLinearMap L.ker
    volume.real (projSet (orthFrameOfSpan hv') K')
  else 0

theorem projVol_nonneg {n j : ℕ} (hj : j ≤ n) (K : Set (Vec n)) (v : Fin j → Vec n) :
    0 ≤ projVol hj K v := by
  unfold projVol
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `projVol` computed directly using ANY orthogonal matrix `Q` whose first `d` rows kill `span v`. -/
theorem projVol_eq_volume_real_projSet {d j : ℕ} (K : Set (Vec (d + j)))
    {v : Fin j → Vec (d + j)} (hv : LinearIndependent ℝ v)
    {Q : Matrix (Fin (d + j)) (Fin (d + j)) ℝ} (hQ : IsOrthogonalMatrix Q)
    (hker : ∀ x : Vec (d + j),
      (coordSplit d j (Q.mulVec x)).1 = 0 ↔ x ∈ Submodule.span ℝ (Set.range v)) :
    projVol (Nat.le_add_left j d) K v = volume.real (projSet Q K) := by
  unfold projVol
  rw [dif_pos hv]
  -- Here `(d + j) - j = d`, so `finCongr` is literally `Equiv.refl` after casting!
  have hsub : (d + j) - j = d := Nat.add_sub_cancel d j
  let e : Fin ((d + j) - j + j) ≃ Fin (d + j) := finCongr (Nat.sub_add_cancel (Nat.le_add_left j d))
  have he_eq : ∀ i, (e i : ℕ) = (i : ℕ) := fun i => rfl
  -- Transport `Q` along `e` to `Q_e` on `Fin ((d + j) - j + j)`:
  let Q_e : Matrix (Fin ((d + j) - j + j)) (Fin ((d + j) - j + j)) ℝ :=
    Matrix.of fun r c => Q (e r) (e c)
  have hQ_e : IsOrthogonalMatrix Q_e := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q_e, Matrix.of_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e (fun k => Q k (e r) * Q k (e c))]
    have h := congrFun (congrFun hQ (e r)) (e c)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hker_e : ∀ x : Vec ((d + j) - j + j),
      (coordSplit ((d + j) - j) j (Q_e.mulVec x)).1 = 0 ↔
        x ∈ Submodule.span ℝ (Set.range (fun r => v r ∘ e)) := by
    intro x
    let L : Vec ((d + j) - j + j) ≃ₗ[ℝ] Vec (d + j) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
    have hQx : Q_e.mulVec x = (Q.mulVec (L x)) ∘ e := by
      funext i
      change (∑ k : Fin ((d + j) - j + j), Q (e i) (e k) * x k) =
        ∑ k : Fin (d + j), Q (e i) k * x (e.symm k)
      rw [← Equiv.sum_comp e (fun k => Q (e i) k * x (e.symm k))]
      refine Finset.sum_congr rfl fun k _ => by simp
    have hsplit : (coordSplit ((d + j) - j) j (Q_e.mulVec x)).1 = 0 ↔
        (coordSplit d j (Q.mulVec (L x))).1 = 0 := by
      rw [hQx]
      constructor <;> intro h <;> funext a
      · have h0 := congrFun h (a.cast hsub.symm)
        have hidx : e (Fin.castAdd j (a.cast hsub.symm)) = Fin.castAdd j a := by
          ext; simp [he_eq]
        change (Q.mulVec (L x)) (e (Fin.castAdd j (a.cast hsub.symm))) = 0 at h0
        change (Q.mulVec (L x)) (Fin.castAdd j a) = 0
        rwa [hidx] at h0
      · have h0 := congrFun h (a.cast hsub)
        have hidx : e (Fin.castAdd j a) = Fin.castAdd j (a.cast hsub) := by
          ext; simp [he_eq]
        change (Q.mulVec (L x)) (Fin.castAdd j (a.cast hsub)) = 0 at h0
        change (Q.mulVec (L x)) (e (Fin.castAdd j a)) = 0
        rwa [hidx]
    rw [hsplit, hker (L x)]
    have hspan : (Submodule.span ℝ (Set.range (fun r => v r ∘ e))) =
        (Submodule.span ℝ (Set.range v)).map L.symm.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hspan]
    constructor
    · intro hLx; exact ⟨L x, hLx, L.symm_apply_apply x⟩
    · rintro ⟨w, hw, hwx⟩
      have hwx' : L.symm w = x := hwx
      rw [← hwx', L.apply_symm_apply]
      exact hw
  -- Now compare `orthFrameOfSpan` with `Q_e`:
  dsimp only
  have hv'_li : LinearIndependent ℝ (fun r : Fin j => v r ∘ e) := by
    let L : Vec (d + j) ≃ₗ[ℝ] Vec ((d + j) - j + j) := LinearEquiv.funCongrLeft ℝ ℝ e
    exact hv.map' L.toLinearMap L.ker
  have hvol1 : volume (projSet (orthFrameOfSpan hv'_li) ((fun x : Vec ((d + j) - j + j) => x ∘ e.symm) ⁻¹' K)) =
      volume (projSet Q_e ((fun x : Vec ((d + j) - j + j) => x ∘ e.symm) ⁻¹' K)) := by
    refine volume_projSet_eq_of_same_ker (orthFrameOfSpan_orth hv'_li) hQ_e ?_ _
    intro x
    rw [orthFrameOfSpan_ker hv'_li, hker_e]
  rw [Measure.real, hvol1, ← Measure.real]
  -- Finally identify `projSet Q_e (K')` with `projSet Q K` via `finCongr hsub`:
  let e_d : Fin ((d + j) - j) ≃ Fin d := finCongr hsub
  let e_j : Fin j ≃ Fin j := Equiv.refl _
  have himg : projSet Q K = (fun y : Vec ((d + j) - j) => y ∘ e_d.symm) ''
      projSet Q_e ((fun x : Vec ((d + j) - j + j) => x ∘ e.symm) ⁻¹' K) := by
    ext y
    rw [mem_projSet_iff hQ]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨y ∘ e_d, ?_, by funext a; simp⟩
      rw [mem_projSet_iff hQ_e]
      refine ⟨z, ?_⟩
      change (Q_e.transpose.mulVec (coordJoin (y ∘ e_d) z)) ∘ e.symm ∈ K
      have heq : (Q_e.transpose.mulVec (coordJoin (y ∘ e_d) z)) ∘ e.symm =
          Q.transpose.mulVec (coordJoin y z) := by
        funext i
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Q_e, Matrix.of_apply]
        rw [← Equiv.sum_comp e.symm (fun k => Q (e k) (e (e.symm i)) * coordJoin (y ∘ e_d) z k)]
        simp only [Equiv.apply_symm_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        refine Fin.addCases (fun a => ?_) (fun b => ?_) k
        · have he1 : e.symm (Fin.castAdd j a) = Fin.castAdd j (e_d.symm a) := by
            apply e.injective; ext; simp [he_eq, e_d]
          rw [he1, coordJoin, coordJoin, Fin.append_left, Fin.append_left]
          simp
        · have he2 : e.symm (Fin.natAdd d b) = Fin.natAdd ((d + j) - j) b := by
            apply e.injective; ext; simp [he_eq, hsub]
          rw [he2, coordJoin, coordJoin, Fin.append_right, Fin.append_right]
      rwa [heq]
    · rintro ⟨y', hy', rfl⟩
      rw [mem_projSet_iff hQ_e] at hy'
      rcases hy' with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have heq : Q.transpose.mulVec (coordJoin (y' ∘ e_d.symm) z) =
          (Q_e.transpose.mulVec (coordJoin y' z)) ∘ e.symm := by
        funext i
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Q_e, Matrix.of_apply]
        rw [← Equiv.sum_comp e.symm (fun k => Q (e k) (e (e.symm i)) * coordJoin y' z k)]
        simp only [Equiv.apply_symm_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        refine Fin.addCases (fun a => ?_) (fun b => ?_) k
        · have he1 : e.symm (Fin.castAdd j a) = Fin.castAdd j (e_d.symm a) := by
            apply e.injective; ext; simp [he_eq, e_d]
          rw [he1, coordJoin, coordJoin, Fin.append_left, Fin.append_left]
          rfl
        · have he2 : e.symm (Fin.natAdd d b) = Fin.natAdd ((d + j) - j) b := by
            apply e.injective; ext; simp [he_eq, hsub]
          rw [he2, coordJoin, coordJoin, Fin.append_right, Fin.append_right]
      rw [heq]
      exact hz
  rw [Measure.real, Measure.real, himg]
  congr 1
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_d) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_d
  have hfun : (fun y : Vec ((d + j) - j) => y ∘ e_d.symm) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_d) := by
    funext y a; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hfun]
  have heq_img : ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_d) ''
      projSet Q_e ((fun x : Vec ((d + j) - j + j) => x ∘ e.symm) ⁻¹' K) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_d).symm ⁻¹'
        projSet Q_e ((fun x : Vec ((d + j) - j + j) => x ∘ e.symm) ⁻¹' K) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_d).image_eq_preimage_symm _
  rw [heq_img]
  exact ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_d.symm).measure_preimage_emb
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_d.symm).measurableEmbedding _).symm

/-- `projVol` at `j = 0` is just `volume.real K`. -/
theorem projVol_zero {n : ℕ} (K : Set (Vec n)) (v : Fin 0 → Vec n) :
    projVol (Nat.zero_le n) K v = volume.real K := by
  have hli : LinearIndependent ℝ v := linearIndependent_empty_type
  have hQ : IsOrthogonalMatrix (1 : Matrix (Fin (n + 0)) (Fin (n + 0)) ℝ) := by
    simp [IsOrthogonalMatrix]
  have hker : ∀ x : Vec (n + 0),
      (coordSplit n 0 ((1 : Matrix (Fin (n + 0)) (Fin (n + 0)) ℝ).mulVec x)).1 = 0 ↔
        x ∈ Submodule.span ℝ (Set.range v) := by
    intro x
    have hspan : Submodule.span ℝ (Set.range v) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hspan, Submodule.mem_bot, Matrix.one_mulVec]
    constructor
    · intro h; funext i; exact congrFun h i
    · intro h; subst h; funext i; rfl
  have h1 := projVol_eq_volume_real_projSet (d := n) (j := 0) K hli hQ hker
  have hproj : projSet (1 : Matrix (Fin (n + 0)) (Fin (n + 0)) ℝ) K = K := by
    ext y
    rw [mem_projSet_iff hQ]
    simp only [Matrix.transpose_one, Matrix.one_mulVec]
    constructor
    · rintro ⟨z, hz⟩
      have : coordJoin y z = y := by
        funext i
        change Fin.append y z (Fin.castAdd 0 i) = y i
        rw [Fin.append_left]
      rwa [this] at hz
    · intro hy
      refine ⟨Fin.elim0, ?_⟩
      have : coordJoin y (Fin.elim0 : Vec 0) = y := by
        funext i
        change Fin.append y (Fin.elim0 : Vec 0) (Fin.castAdd 0 i) = y i
        rw [Fin.append_left]
      rwa [this]
  rw [hproj] at h1
  exact h1

/-- `projVol` is invariant under permuting the vectors `v`. -/
theorem projVol_perm {n j : ℕ} (hj : j ≤ n) (K : Set (Vec n)) (v : Fin j → Vec n)
    (σ : Equiv.Perm (Fin j)) :
    projVol hj K (v ∘ σ) = projVol hj K v := by
  by_cases hv : LinearIndependent ℝ v
  · have hvσ : LinearIndependent ℝ (v ∘ σ) := hv.comp σ σ.injective
    obtain ⟨d, rfl⟩ : ∃ d, d + j = n := ⟨n - j, Nat.sub_add_cancel hj⟩
    obtain ⟨Q, hQ, hker⟩ := exists_orth_last_span hv
    have hkerσ : ∀ x : Vec (d + j),
        (coordSplit d j (Q.mulVec x)).1 = 0 ↔ x ∈ Submodule.span ℝ (Set.range (v ∘ σ)) := by
      intro x
      rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
      exact hker x
    rw [projVol_eq_volume_real_projSet K hvσ hQ hkerσ,
      projVol_eq_volume_real_projSet K hv hQ hker]
  · have hvσ : ¬ LinearIndependent ℝ (v ∘ σ) := fun h => by
      have h' := h.comp σ.symm σ.symm.injective
      have heq : (v ∘ σ) ∘ σ.symm = v := by funext r; simp
      rw [heq] at h'
      exact hv h'
    unfold projVol
    rw [dif_neg hvσ, dif_neg hv]

/-- Compatibility of `projVol` when projecting onto `u⊥` first and then onto the span of `v'`. -/
theorem projVol_snoc_orth {n j : ℕ} (hj : j ≤ n) (K : Set (Vec (n + 1)))
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : IsOrthogonalMatrix Q)
    {u : Vec (n + 1)} (hu : u ≠ 0)
    (hQu : Q.transpose.mulVec (Pi.single (Fin.last n) 1) = (euclidNorm u)⁻¹ • u)
    (v : Fin j → Vec (n + 1)) :
    let v' : Fin j → Vec n := fun r => (coordSplit n 1 (Q.mulVec (v r))).1
    projVol (Nat.succ_le_succ hj) K (Fin.snoc v u) = projVol hj (projSet Q K) v' := by
  intro v'
  have hu_pos : 0 < euclidNorm u := by
    rw [euclidNorm, Real.sqrt_pos]
    have hne : ∃ i, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨i, hi⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i))
  have hQ_u : Q.mulVec u = euclidNorm u • Pi.single (Fin.last n) 1 := by
    have h1 := congrArg Q.mulVec hQu
    rw [Matrix.mulVec_mulVec, hQ.mul_transpose, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun x => euclidNorm u • x) h1
    rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul] at h2
    exact h2.symm
  -- Equivalence of linear independence of `Fin.snoc v u` and `v'`:
  have hli_iff : LinearIndependent ℝ (Fin.snoc v u) ↔ LinearIndependent ℝ v' := by
    rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
    constructor
    · intro h c hc
      let c_last : ℝ := -(euclidNorm u)⁻¹ * ∑ r : Fin j, c r * Q.mulVec (v r) (Fin.last n)
      let c' : Fin (j + 1) → ℝ := Fin.snoc c c_last
      have hsum0 : ∑ r : Fin (j + 1), c' r • Q.mulVec (Fin.snoc (α := fun _ => Vec (n + 1)) v u r) = 0 := by
        rw [Fin.sum_univ_castSucc]
        funext i
        simp only [Fin.snoc_castSucc, Fin.snoc_last, c', Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hQ_u]
        refine Fin.lastCases ?_ (fun a => ?_) i
        · simp only [Pi.single_eq_same, mul_one, c_last]
          have hmul : -(euclidNorm u)⁻¹ * (∑ r : Fin j, c r * Q.mulVec (v r) (Fin.last n)) *
              euclidNorm u = -(∑ r : Fin j, c r * Q.mulVec (v r) (Fin.last n)) := by
            field_simp [hu_pos.ne']
          linarith
        · have hne : a.castSucc ≠ Fin.last n := Fin.castSucc_ne_last a
          simp only [Pi.single_eq_of_ne hne, mul_zero, add_zero]
          have hca := congrFun hc a
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hca
          have hfa : finSumFinEquiv (Sum.inl a) = a.castSucc := by ext; simp
          have hca' : (∑ x : Fin j, c x * (Q.mulVec (v x)) (finSumFinEquiv (Sum.inl a))) = 0 := hca
          rwa [hfa] at hca'
      have hsum1 : Q.mulVec (∑ r : Fin (j + 1), c' r • Fin.snoc (α := fun _ => Vec (n + 1)) v u r) = 0 := by
        rw [Matrix.mulVec_sum]
        simpa only [Matrix.mulVec_smul] using hsum0
      have hsum2 : ∑ r : Fin (j + 1), c' r • Fin.snoc (α := fun _ => Vec (n + 1)) v u r = 0 := by
        have := congrArg Q.transpose.mulVec hsum1
        rwa [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      intro r
      simpa only [c', Fin.snoc_castSucc] using h c' hsum2 r.castSucc
    · intro h c hc
      have hQsum : ∑ r : Fin (j + 1), c r • Q.mulVec (Fin.snoc (α := fun _ => Vec (n + 1)) v u r) = 0 := by
        have := congrArg Q.mulVec hc
        rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at this
        simpa only [Matrix.mulVec_smul] using this
      rw [Fin.sum_univ_castSucc] at hQsum
      have hproj0 : ∑ r : Fin j, c r.castSucc • v' r = 0 := by
        funext a
        have ha := congrFun hQsum a.castSucc
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hQ_u, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last a),
          mul_zero, add_zero] at ha
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hfa : finSumFinEquiv (Sum.inl a) = a.castSucc := by ext; simp
        change (∑ x : Fin j, c x.castSucc * (Q.mulVec (v x)) (finSumFinEquiv (Sum.inl a))) = 0
        rwa [hfa]
      have hc_cast : ∀ r : Fin j, c r.castSucc = 0 := h (fun r => c r.castSucc) hproj0
      have hc_last : c (Fin.last j) = 0 := by
        have hlast := congrFun hQsum (Fin.last n)
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hQ_u, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_eq_same, mul_one] at hlast
        have hsumz : ∑ r : Fin j, c r.castSucc * Q.mulVec (v r) (Fin.last n) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hc_cast r, zero_mul]
        rw [hsumz, zero_add] at hlast
        exact (mul_eq_zero.mp hlast).resolve_right hu_pos.ne'
      intro r
      exact Fin.lastCases hc_last hc_cast r
  by_cases hv' : LinearIndependent ℝ v'
  · have hvu : LinearIndependent ℝ (Fin.snoc v u) := hli_iff.mpr hv'
    obtain ⟨d, hd⟩ : ∃ d, d + j = n := ⟨n - j, Nat.sub_add_cancel hj⟩
    subst hd
    obtain ⟨R, hR, hRker⟩ := exists_orth_last_span hv'
    -- Block-diagonal orthogonal matrix `R_ext = diag(R, 1)` on `Fin (d + j + 1) = Fin (d + (j + 1))`:
    let R_ext : Matrix (Fin (d + (j + 1))) (Fin (d + (j + 1))) ℝ :=
      Matrix.of fun r c =>
        Fin.lastCases
          (Fin.lastCases 1 (fun _ => 0) c)
          (fun r' => Fin.lastCases 0 (fun c' => R r' c') c)
          r
    have hR_ext : IsOrthogonalMatrix R_ext := by
      ext r c
      change (∑ k : Fin (d + j + 1), R_ext.transpose r k * R_ext k c) = (1 : Matrix _ _ ℝ) r c
      rw [Fin.sum_univ_castSucc (n := d + j)]
      refine Fin.lastCases (n := d + j) ?_ (fun r' => ?_) r <;>
        refine Fin.lastCases (n := d + j) ?_ (fun c' => ?_) c
      · simp [R_ext]
      · simp [R_ext, Matrix.one_apply, (Fin.castSucc_ne_last c').symm]
      · simp [R_ext, Matrix.one_apply, Fin.castSucc_ne_last r']
      · have h := congrFun (congrFun hR r') c'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
        simp only [R_ext, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_castSucc,
          Matrix.one_apply, Fin.castSucc_inj]
        have hl1 : Fin.lastCases (motive := fun _ => ℝ) 0 (fun r'_1 => R r'_1 r') (Fin.last (d + j)) = 0 :=
          Fin.lastCases_last
        have hl2 : Fin.lastCases (motive := fun _ => ℝ) 0 (fun r'_1 => R r'_1 c') (Fin.last (d + j)) = 0 :=
          Fin.lastCases_last
        erw [hl1, hl2]
        rw [mul_zero, add_zero]
        exact h
    let Q₂ : Matrix (Fin (d + (j + 1))) (Fin (d + (j + 1))) ℝ := R_ext * Q
    have hQ₂ : IsOrthogonalMatrix Q₂ := hR_ext.mul hQ
    have hRext_mul : ∀ x : Vec (d + j + 1),
        (coordSplit (d + j) 1 (R_ext.mulVec x)).1 = R.mulVec (coordSplit (d + j) 1 x).1 ∧
        (R_ext.mulVec x) (Fin.last (d + j)) = x (Fin.last (d + j)) := by
      intro x
      constructor
      · funext a
        change (R_ext.mulVec x) (finSumFinEquiv (m := d + j) (n := 1) (Sum.inl a)) = _
        have hcast : (finSumFinEquiv (m := d + j) (n := 1) (Sum.inl a)) = a.castSucc := by ext; simp
        rw [hcast]
        change (∑ k : Fin (d + j + 1), R_ext a.castSucc k * x k) = _
        rw [Fin.sum_univ_castSucc (n := d + j)]
        simp only [R_ext, Matrix.of_apply, Fin.lastCases_castSucc, Matrix.mulVec, dotProduct]
        have hl : Fin.lastCases (motive := fun _ => ℝ) 0 (fun c' => R a c') (Fin.last (d + j)) = 0 :=
          Fin.lastCases_last
        erw [hl]
        rw [zero_mul, add_zero]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hfb : (finSumFinEquiv (m := d + j) (n := 1) (Sum.inl b)) = b.castSucc := by ext; simp
        change R a b * x b.castSucc = R a b * x (finSumFinEquiv (m := d + j) (n := 1) (Sum.inl b))
        rw [hfb]
      · change (∑ k : Fin (d + j + 1), R_ext (Fin.last (d + j)) k * x k) = x (Fin.last (d + j))
        rw [Fin.sum_univ_castSucc (n := d + j)]
        simp [R_ext]
    have hker₂ : ∀ x : Vec (d + (j + 1)),
        (coordSplit d (j + 1) (Q₂.mulVec x)).1 = 0 ↔
          x ∈ Submodule.span ℝ (Set.range (Fin.snoc (α := fun _ => Vec (d + j + 1)) v u)) := by
      intro x
      have hcoord : (coordSplit d (j + 1) (Q₂.mulVec x)).1 =
          (coordSplit d j (R.mulVec (coordSplit (d + j) 1 (Q.mulVec x)).1)).1 := by
        funext a
        have h1 := congrFun (hRext_mul (Q.mulVec x)).1 (Fin.castAdd j a)
        simp only [Q₂, ← Matrix.mulVec_mulVec]
        have hidx : (finSumFinEquiv (m := d) (n := j + 1) (Sum.inl a)) =
            (finSumFinEquiv (m := d + j) (n := 1) (Sum.inl (Fin.castAdd j a))) := by ext; simp
        change (R_ext.mulVec (Q.mulVec x)) (finSumFinEquiv (m := d) (n := j + 1) (Sum.inl a)) =
          (R.mulVec (coordSplit (d + j) 1 (Q.mulVec x)).1) (finSumFinEquiv (m := d) (n := j) (Sum.inl a))
        rw [hidx]
        have hidx2 : (finSumFinEquiv (m := d) (n := j) (Sum.inl a)) = Fin.castAdd j a := by ext; simp
        rw [hidx2]
        exact h1
      rw [hcoord, hRker]
      constructor
      · intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
        rcases hmem with ⟨c, hc⟩
        let d_last : ℝ := (euclidNorm u)⁻¹ *
          ((Q.mulVec x) (Fin.last (d + j)) - ∑ r : Fin j, c r * Q.mulVec (v r) (Fin.last (d + j)))
        refine ⟨Fin.snoc (α := fun _ => ℝ) c d_last, ?_⟩
        apply hQ.toLinearEquiv.injective
        change Q.mulVec (∑ r : Fin (j + 1), Fin.snoc (α := fun _ => ℝ) c d_last r •
          Fin.snoc (α := fun _ => Vec (d + j + 1)) v u r) = Q.mulVec x
        rw [Matrix.mulVec_sum, Fin.sum_univ_castSucc]
        funext i
        simp only [Matrix.mulVec_smul, Fin.snoc_castSucc, Fin.snoc_last, hQ_u, Pi.add_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Fin.lastCases ?_ (fun a => ?_) i
        · simp only [Pi.single_eq_same, mul_one, d_last]
          field_simp [hu_pos.ne']
          ring
        · have hca := congrFun hc a
          simp only [Pi.single_eq_of_ne (Fin.castSucc_ne_last a), mul_zero, add_zero]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hca
          have hca' : (∑ r : Fin j, c r * (Q.mulVec (v r)) (finSumFinEquiv (Sum.inl a))) =
              (Q.mulVec x) (finSumFinEquiv (Sum.inl a)) := hca
          have hfa : (finSumFinEquiv (Sum.inl a) : Fin (d + j + 1)) = a.castSucc := by ext; simp
          rwa [hfa] at hca'
      · intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
        rcases hmem with ⟨c, hc⟩
        refine ⟨fun r => c r.castSucc, ?_⟩
        funext a
        have hQx := congrFun (congrArg Q.mulVec hc) a.castSucc
        rw [Matrix.mulVec_sum, Fin.sum_univ_castSucc] at hQx
        simp only [Matrix.mulVec_smul, Fin.snoc_castSucc, Fin.snoc_last, hQ_u, Pi.add_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last a), mul_zero, add_zero] at hQx
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hfa : (finSumFinEquiv (Sum.inl a) : Fin (d + j + 1)) = a.castSucc := by ext; simp
        change (∑ r : Fin j, c r.castSucc * (Q.mulVec (v r)) (finSumFinEquiv (Sum.inl a))) =
          (Q.mulVec x) (finSumFinEquiv (Sum.inl a))
        rwa [hfa]
    have hproj_eq : projSet Q₂ K = projSet R (projSet Q K) := by
      ext y
      constructor
      · rw [mem_projSet_iff hQ₂, mem_projSet_iff hR]
        rintro ⟨z, hz⟩
        let y' : Vec (d + j) := R.transpose.mulVec (coordJoin y (fun b : Fin j => z b.castSucc))
        refine ⟨fun b : Fin j => z b.castSucc, ?_⟩
        rw [mem_projSet_iff hQ]
        refine ⟨fun _ => z (Fin.last j), ?_⟩
        have heq : Q.transpose.mulVec (coordJoin (d := d + j) (k := 1) y' (fun _ => z (Fin.last j))) =
            Q₂.transpose.mulVec (coordJoin (d := d) (k := j + 1) y z) := by
          have h1 : Q₂.transpose = Q.transpose * R_ext.transpose := by
            simp [Q₂, Matrix.transpose_mul]
          rw [h1, ← Matrix.mulVec_mulVec]
          congr 1
          have hRext_t : R_ext.transpose.mulVec (coordJoin (d := d) (k := j + 1) y z) =
              coordJoin (d := d + j) (k := 1) y' (fun _ => z (Fin.last j)) := by
            apply hR_ext.toLinearEquiv.injective
            change R_ext.mulVec (R_ext.transpose.mulVec (coordJoin y z)) =
              R_ext.mulVec (coordJoin (d := d + j) (k := 1) y' (fun _ => z (Fin.last j)))
            rw [Matrix.mulVec_mulVec, hR_ext.mul_transpose, Matrix.one_mulVec]
            funext i
            refine Fin.lastCases (n := d + j) ?_ (fun a => ?_) i
            · rw [(hRext_mul _).2]
              have hl : (Fin.last (d + j) : Fin (d + (j + 1))) = Fin.natAdd d (Fin.last j) := by
                ext; simp
              have hl2 : (Fin.last (d + j) : Fin (d + j + 1)) = Fin.natAdd (d + j) 0 := by
                ext; simp
              have h1 : coordJoin (d := d) (k := j + 1) y z (Fin.last (d + j)) = z (Fin.last j) := by
                rw [hl, coordJoin, Fin.append_right]
              have h2 : coordJoin (d := d + j) (k := 1) y' (fun _ => z (Fin.last j)) (Fin.last (d + j)) =
                  z (Fin.last j) := by
                rw [hl2, coordJoin, Fin.append_right]
              rw [h1, h2]
            · have ha := congrFun (hRext_mul (coordJoin (d := d + j) (k := 1) y' (fun _ => z (Fin.last j)))).1 a
              have hsplit : (coordSplit (d + j) 1 (coordJoin (d := d + j) (k := 1) y' (fun _ => z (Fin.last j)))).1 = y' :=
                congrArg Prod.fst (coordSplit_coordJoin y' _)
              rw [hsplit] at ha
              have hRy' : R.mulVec y' = coordJoin y (fun b : Fin j => z b.castSucc) := by
                dsimp only [y']
                rw [Matrix.mulVec_mulVec, hR.mul_transpose, Matrix.one_mulVec]
              rw [hRy'] at ha
              have hfa : (finSumFinEquiv (m := d + j) (n := 1) (Sum.inl a)) = a.castSucc := by ext; simp
              have hca : (R_ext.mulVec (coordJoin (d := d + j) (k := 1) y' (fun _ => z (Fin.last j)))) a.castSucc =
                  coordJoin y (fun b : Fin j => z b.castSucc) a := by
                change (R_ext.mulVec (coordJoin (d := d + j) (k := 1) y' (fun _ => z (Fin.last j))))
                  (finSumFinEquiv (m := d + j) (n := 1) (Sum.inl a)) = _ at ha
                rwa [hfa] at ha
              rw [hca]
              refine Fin.addCases (fun a₁ => ?_) (fun b₁ => ?_) a
              · have hi : (Fin.castAdd j a₁).castSucc = Fin.castAdd (j + 1) a₁ := by ext; simp
                rw [hi, coordJoin, coordJoin, Fin.append_left, Fin.append_left]
              · have hi : (Fin.natAdd d b₁).castSucc = Fin.natAdd d b₁.castSucc := by ext; simp
                rw [hi, coordJoin, coordJoin, Fin.append_right, Fin.append_right]
          rw [hRext_t]
        rwa [heq]
      · rw [mem_projSet_iff hR, mem_projSet_iff hQ₂]
        rintro ⟨z₁, hz₁⟩
        rw [mem_projSet_iff hQ] at hz₁
        rcases hz₁ with ⟨z₂, hz₂⟩
        let z : Vec (j + 1) := Fin.snoc (α := fun _ => ℝ) z₁ (z₂ 0)
        refine ⟨z, ?_⟩
        have h1 : Q₂.transpose = Q.transpose * R_ext.transpose := by
          simp [Q₂, Matrix.transpose_mul]
        rw [h1, ← Matrix.mulVec_mulVec]
        have hRext_t : R_ext.transpose.mulVec (coordJoin (d := d) (k := j + 1) y z) =
            coordJoin (d := d + j) (k := 1) (R.transpose.mulVec (coordJoin (d := d) (k := j) y z₁)) z₂ := by
          apply hR_ext.toLinearEquiv.injective
          change R_ext.mulVec (R_ext.transpose.mulVec (coordJoin y z)) =
            R_ext.mulVec (coordJoin (d := d + j) (k := 1) (R.transpose.mulVec (coordJoin y z₁)) z₂)
          rw [Matrix.mulVec_mulVec, hR_ext.mul_transpose, Matrix.one_mulVec]
          funext i
          refine Fin.lastCases (n := d + j) ?_ (fun a => ?_) i
          · rw [(hRext_mul _).2]
            have hl : (Fin.last (d + j) : Fin (d + (j + 1))) = Fin.natAdd d (Fin.last j) := by
              ext; simp
            have hl2 : (Fin.last (d + j) : Fin (d + j + 1)) = Fin.natAdd (d + j) 0 := by
              ext; simp
            have h1 : coordJoin (d := d) (k := j + 1) y z (Fin.last (d + j)) = z (Fin.last j) := by
              rw [hl, coordJoin, Fin.append_right]
            have h2 : coordJoin (d := d + j) (k := 1) (R.transpose.mulVec (coordJoin y z₁)) z₂ (Fin.last (d + j)) =
                z₂ 0 := by
              rw [hl2, coordJoin, Fin.append_right]
            rw [h1, h2]; simp [z]
          · have ha := congrFun (hRext_mul (coordJoin (d := d + j) (k := 1)
              (R.transpose.mulVec (coordJoin y z₁)) z₂)).1 a
            have hsplit : (coordSplit (d + j) 1 (coordJoin (d := d + j) (k := 1)
                (R.transpose.mulVec (coordJoin y z₁)) z₂)).1 =
                R.transpose.mulVec (coordJoin y z₁) :=
              congrArg Prod.fst (coordSplit_coordJoin _ _)
            rw [hsplit, Matrix.mulVec_mulVec, hR.mul_transpose, Matrix.one_mulVec] at ha
            have hfa : (finSumFinEquiv (m := d + j) (n := 1) (Sum.inl a)) = a.castSucc := by ext; simp
            have hca : (R_ext.mulVec (coordJoin (d := d + j) (k := 1)
                (R.transpose.mulVec (coordJoin y z₁)) z₂)) a.castSucc =
                coordJoin y z₁ a := by
              change (R_ext.mulVec (coordJoin (d := d + j) (k := 1)
                (R.transpose.mulVec (coordJoin y z₁)) z₂)) (finSumFinEquiv (m := d + j) (n := 1) (Sum.inl a)) = _ at ha
              rwa [hfa] at ha
            rw [hca]
            refine Fin.addCases (fun a₁ => ?_) (fun b₁ => ?_) a
            · have hi : (Fin.castAdd j a₁).castSucc = Fin.castAdd (j + 1) a₁ := by ext; simp
              rw [hi, coordJoin, coordJoin, Fin.append_left, Fin.append_left]
            · have hi : (Fin.natAdd d b₁).castSucc = Fin.natAdd d b₁.castSucc := by ext; simp
              rw [hi, coordJoin, coordJoin, Fin.append_right, Fin.append_right]
              simp [z]
        rw [hRext_t]
        exact hz₂
    rw [projVol_eq_volume_real_projSet (d := d) (j := j + 1) K hvu hQ₂ hker₂,
      projVol_eq_volume_real_projSet (d := d) (j := j) (projSet Q K) hv' hR hRker, hproj_eq]
  · have hvu : ¬ LinearIndependent ℝ (Fin.snoc v u) := fun h => hv' (hli_iff.mp h)
    unfold projVol
    rw [dif_neg hvu, dif_neg hv']

/-! ## Section 3: Exact Minkowski volume expansion for segments and finite zonotopes -/

/-- Centered line segment `[-w, w] = {t • w | t ∈ [-1, 1]}`. -/
def segSet {n : ℕ} (w : Vec n) : Set (Vec n) :=
  {x | ∃ t ∈ Set.Icc (-1 : ℝ) 1, x = t • w}

theorem segSet_compact {n : ℕ} (w : Vec n) : IsCompact (segSet w) := by
  have heq : segSet w = (fun t : ℝ => t • w) '' Set.Icc (-1 : ℝ) 1 := by
    ext x; simp [segSet, eq_comm]
  rw [heq]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

theorem segSet_convex {n : ℕ} (w : Vec n) : Convex ℝ (segSet w) := by
  have heq : segSet w = (fun t : ℝ => t • w) '' Set.Icc (-1 : ℝ) 1 := by
    ext x; simp [segSet, eq_comm]
  rw [heq]
  let L : ℝ →ₗ[ℝ] Vec n :=
    { toFun := fun t => t • w
      map_add' := fun a b => add_smul a b w
      map_smul' := fun a b => by simp [smul_smul] }
  exact (convex_Icc (-1 : ℝ) 1).linear_image L

/-- Finite zonotope `∑_{a : Fin m} [-w a, w a]`. -/
def zonotope {n m : ℕ} (w : Fin m → Vec n) : Set (Vec n) :=
  {x | ∃ t : Fin m → ℝ, (∀ a, t a ∈ Set.Icc (-1 : ℝ) 1) ∧ x = ∑ a : Fin m, t a • w a}

theorem zonotope_compact {n m : ℕ} (w : Fin m → Vec n) : IsCompact (zonotope w) := by
  let box : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  let L : (Fin m → ℝ) → Vec n := fun t => ∑ a : Fin m, t a • w a
  have hcont : Continuous L := by fun_prop
  have heq : zonotope w = L '' box := by
    ext x
    simp only [zonotope, Set.mem_ofPred_eq, Set.mem_image, box, Set.mem_univ_pi, L]
    exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩, fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩⟩
  rw [heq]
  exact hbox.image hcont

theorem zonotope_convex {n m : ℕ} (w : Fin m → Vec n) : Convex ℝ (zonotope w) := by
  let box : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : Convex ℝ box := convex_pi fun _ _ => convex_Icc (-1 : ℝ) 1
  let L : (Fin m → ℝ) →ₗ[ℝ] Vec n :=
    { toFun := fun t => ∑ a : Fin m, t a • w a
      map_add' := fun t₁ t₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c t => by simp [Finset.smul_sum, smul_smul] }
  have heq : zonotope w = L '' box := by
    ext x
    simp only [zonotope, Set.mem_ofPred_eq, Set.mem_image, box, Set.mem_univ_pi]
    exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩, fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩⟩
  rw [heq]
  exact hbox.linear_image L

/-- Adding a segment `[-w, w]` to a compact convex set `K ⊂ ℝ^{n+1}` increases its volume by
`2 ‖w‖ |P_{w⊥} K|_n`. -/
theorem volume_add_segment {n : ℕ} {K : Set (Vec (n + 1))} (hKc : IsCompact K)
    (hKcv : Convex ℝ K) {w : Vec (n + 1)} (hw : w ≠ 0)
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : IsOrthogonalMatrix Q)
    (hQw : Q.transpose.mulVec (Pi.single (Fin.last n) 1) = (euclidNorm w)⁻¹ • w) :
    volume.real (K + segSet w) =
      volume.real K + 2 * euclidNorm w * volume.real (projSet Q K) := by
  have hw_pos : 0 < euclidNorm w := by
    rw [euclidNorm, Real.sqrt_pos]
    have hne : ∃ i, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    obtain ⟨i, hi⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun k _ => sq_nonneg (w k)) (Finset.mem_univ i))
  have hQ_w : Q.mulVec w = euclidNorm w • Pi.single (Fin.last n) 1 := by
    have h1 := congrArg Q.mulVec hQw
    rw [Matrix.mulVec_mulVec, hQ.mul_transpose, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun x => euclidNorm w • x) h1
    rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul] at h2
    exact h2.symm
  -- Work in rotated split coordinates `S ⊂ Vec n × ℝ`:
  let φ : Vec (n + 1) → Vec n × ℝ := fun x =>
    ((coordSplit n 1 (Q.mulVec x)).1, (Q.mulVec x) (Fin.last n))
  let φ_inv : Vec n × ℝ → Vec (n + 1) := fun p =>
    Q.transpose.mulVec (coordJoin p.1 (fun _ => p.2))
  have hφ_left : ∀ x, φ_inv (φ x) = x := fun x => by
    dsimp only [φ, φ_inv]
    have hjoin : coordJoin (coordSplit n 1 (Q.mulVec x)).1 (fun _ : Fin 1 => (Q.mulVec x) (Fin.last n)) =
        Q.mulVec x := by
      have h2 : (fun _ : Fin 1 => (Q.mulVec x) (Fin.last n)) = (coordSplit n 1 (Q.mulVec x)).2 := by
        funext b; fin_cases b
        change (Q.mulVec x) (Fin.last n) = (Q.mulVec x) (finSumFinEquiv (Sum.inr 0))
        have hl : finSumFinEquiv (Sum.inr (0 : Fin 1)) = Fin.last n := by ext; simp
        rw [hl]
      rw [h2, coordJoin_coordSplit]
    rw [hjoin, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hφ_right : ∀ p, φ (φ_inv p) = p := fun ⟨y, z⟩ => by
    ext a
    · simp only [φ, φ_inv, Matrix.mulVec_mulVec, hQ.mul_transpose, Matrix.one_mulVec,
        coordSplit_coordJoin]
    · simp only [φ, φ_inv, Matrix.mulVec_mulVec, hQ.mul_transpose, Matrix.one_mulVec]
      have hl : (Fin.last n : Fin (n + 1)) = Fin.natAdd n 0 := by ext; simp
      rw [hl, coordJoin, Fin.append_right]
  have hcont_Q : Continuous Q.mulVec := Q.mulVecLin.continuous_of_finiteDimensional
  have hmp_φ : MeasurePreserving φ volume (volume.prod volume) := by
    have h1 : MeasurePreserving Q.mulVec volume volume := by
      refine ⟨hcont_Q.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply hcont_Q.measurable hs]
      have heq : Q.mulVec ⁻¹' s = Q.transpose.mulVec '' s := by
        ext x
        constructor
        · intro hx; refine ⟨Q.mulVec x, hx, ?_⟩
          rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
        · rintro ⟨y, hy, rfl⟩
          simpa [Matrix.mulVec_mulVec, hQ.mul_transpose, Matrix.one_mulVec] using hy
      rw [heq, hQ.transpose.volume_image]
    have h2 := LogConcaveEntropy278.split_preserving n 1
    have h3 : MeasurePreserving (fun p : Vec n × Vec 1 => (p.1, p.2 0))
        (volume.prod volume) (volume.prod volume) :=
      MeasurePreserving.prod (MeasurePreserving.id volume)
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
    have hcomp : φ = (fun p : Vec n × Vec 1 => (p.1, p.2 0)) ∘ (LogConcaveEntropy278.split n 1) ∘ Q.mulVec := by
      funext x
      ext i
      · rfl
      · change (Q.mulVec x) (Fin.last n) = (Q.mulVec x) (finSumFinEquiv (Sum.inr 0))
        have hl : finSumFinEquiv (Sum.inr (0 : Fin 1)) = Fin.last n := by ext; simp
        rw [hl]
    rw [hcomp]
    exact h3.comp (h2.comp h1)
  have hcont_φ : Continuous φ := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_pi fun i => continuous_apply (finSumFinEquiv (Sum.inl i))).comp hcont_Q
    · exact (continuous_apply (Fin.last n)).comp hcont_Q
  have hcont_φinv : Continuous φ_inv := by
    refine Q.transpose.mulVecLin.continuous_of_finiteDimensional.comp ?_
    refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [coordJoin, Fin.append_left]; exact (continuous_apply a).comp continuous_fst
    · simp only [coordJoin, Fin.append_right]; exact continuous_snd
  let S : Set (Vec n × ℝ) := φ '' K
  let S' : Set (Vec n × ℝ) := φ '' (K + segSet w)
  have hS_comp : IsCompact S := hKc.image hcont_φ
  have hS'_comp : IsCompact S' := (hKc.add (segSet_compact w)).image hcont_φ
  have hvolK : volume K = (volume.prod volume) S := by
    have hpre : φ ⁻¹' S = K := by
      ext x; constructor
      · rintro ⟨y, hy, hyx⟩
        have := congrArg φ_inv hyx; rw [hφ_left, hφ_left] at this; rwa [← this]
      · intro hx; exact ⟨x, hx, rfl⟩
    rw [← hpre]
    exact (hmp_φ.measure_preimage hS_comp.measurableSet.nullMeasurableSet)
  have hvolK' : volume (K + segSet w) = (volume.prod volume) S' := by
    have hpre : φ ⁻¹' S' = K + segSet w := by
      ext x; constructor
      · rintro ⟨y, hy, hyx⟩
        have := congrArg φ_inv hyx; rw [hφ_left, hφ_left] at this; rwa [← this]
      · intro hx; exact ⟨x, hx, rfl⟩
    rw [← hpre]
    exact (hmp_φ.measure_preimage hS'_comp.measurableSet.nullMeasurableSet)
  -- Characterize the 1D fibers of `S` and `S'` over `y : Vec n`:
  have hS_cvx : Convex ℝ S := by
    let Lφ : Vec (n + 1) →ₗ[ℝ] Vec n × ℝ :=
      { toFun := φ
        map_add' := fun x y => by
          ext i
          · change (Q.mulVec (x + y)) (finSumFinEquiv (Sum.inl i)) =
              (Q.mulVec x) (finSumFinEquiv (Sum.inl i)) + (Q.mulVec y) (finSumFinEquiv (Sum.inl i))
            simp [Matrix.mulVec_add]
          · simp [φ, Matrix.mulVec_add]
        map_smul' := fun c x => by
          ext i
          · change (Q.mulVec (c • x)) (finSumFinEquiv (Sum.inl i)) =
              c * (Q.mulVec x) (finSumFinEquiv (Sum.inl i))
            simp [Matrix.mulVec_smul]
          · simp [φ, Matrix.mulVec_smul] }
    exact hKcv.linear_image Lφ
  have hfiber_S' : ∀ y : Vec n,
      {z : ℝ | (y, z) ∈ S'} =
        {z : ℝ | ∃ z₀ ∈ {z : ℝ | (y, z) ∈ S}, ∃ t ∈ Set.Icc (-euclidNorm w) (euclidNorm w), z = z₀ + t} := by
    intro y
    ext z
    simp only [Set.mem_ofPred_eq, S', S, Set.mem_image, Set.mem_add, segSet]
    constructor
    · rintro ⟨x, ⟨k, hk, s, ⟨t, ht, rfl⟩, rfl⟩, hxy⟩
      have hφ_add : φ (k + t • w) = ((φ k).1, (φ k).2 + t * euclidNorm w) := by
        ext i
        · change (Q.mulVec (k + t • w)) (finSumFinEquiv (Sum.inl i)) =
            (Q.mulVec k) (finSumFinEquiv (Sum.inl i))
          have hfi : finSumFinEquiv (Sum.inl i) = i.castSucc := by ext; simp
          rw [hfi, Matrix.mulVec_add, Matrix.mulVec_smul, hQ_w]
          simp [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
        · simp [φ, Matrix.mulVec_add, Matrix.mulVec_smul, hQ_w]
      rw [hφ_add] at hxy
      have h1 : (φ k).1 = y := congrArg Prod.fst hxy
      have h2 : (φ k).2 + t * euclidNorm w = z := congrArg Prod.snd hxy
      refine ⟨(φ k).2, ⟨k, hk, Prod.ext h1 rfl⟩, t * euclidNorm w, ?_, h2.symm⟩
      constructor <;> nlinarith [ht.1, ht.2, hw_pos]
    · rintro ⟨z₀, ⟨k, hk, hky⟩, r, hr, rfl⟩
      refine ⟨k + (r / euclidNorm w) • w, ⟨k, hk, (r / euclidNorm w) • w, ⟨r / euclidNorm w, ?_, rfl⟩, rfl⟩, ?_⟩
      · constructor
        · rw [le_div_iff₀ hw_pos]; linarith [hr.1]
        · rw [div_le_iff₀ hw_pos]; linarith [hr.2]
      · ext i
        · have h1 := congrFun (congrArg Prod.fst hky) i
          change (Q.mulVec (k + (r / euclidNorm w) • w)) (finSumFinEquiv (Sum.inl i)) = y i
          have hfi : finSumFinEquiv (Sum.inl i) = i.castSucc := by ext; simp
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hQ_w, Pi.add_apply, Pi.smul_apply,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul, hfi, Pi.single_eq_of_ne (Fin.castSucc_ne_last i),
            mul_zero, mul_zero, add_zero]
          have h1' : (Q.mulVec k) (finSumFinEquiv (Sum.inl i)) = y i := h1
          rwa [hfi] at h1'
        · have h2 : (Q.mulVec k) (Fin.last n) = z₀ := congrArg Prod.snd hky
          simp only [φ, Matrix.mulVec_add, Matrix.mulVec_smul, hQ_w, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Pi.single_eq_same, mul_one]
          rw [h2, div_mul_cancel₀ _ hw_pos.ne']
  have hproj_eq : Prod.fst '' S = projSet Q K := by
    ext y
    constructor
    · rintro ⟨⟨y', z⟩, ⟨k, hk, hky⟩, rfl⟩
      rw [mem_projSet_iff hQ]
      refine ⟨fun _ => z, ?_⟩
      have hinv := congrArg φ_inv hky
      rw [hφ_left] at hinv
      change φ_inv (y', z) ∈ K
      rw [← hinv]
      exact hk
    · rw [mem_projSet_iff hQ]
      rintro ⟨z, hz⟩
      refine ⟨(y, z 0), ⟨φ_inv (y, z 0), ?_, hφ_right (y, z 0)⟩, rfl⟩
      have hz0 : (fun _ : Fin 1 => z 0) = z := by funext b; fin_cases b; rfl
      simpa only [φ_inv, hz0] using hz
  classical
  have hfiber_vol : ∀ y : Vec n,
      volume {z : ℝ | (y, z) ∈ S'} =
        volume {z : ℝ | (y, z) ∈ S} +
          if y ∈ projSet Q K then ENNReal.ofReal (2 * euclidNorm w) else 0 := by
    intro y
    rw [hfiber_S' y]
    by_cases hy : y ∈ projSet Q K
    · rw [if_pos hy]
      rw [← hproj_eq] at hy
      rcases hy with ⟨⟨y', z₁⟩, hz₁, rfl⟩
      have hne : {z : ℝ | (y', z) ∈ S}.Nonempty := ⟨z₁, hz₁⟩
      have hcomp_y : IsCompact {z : ℝ | (y', z) ∈ S} := by
        have h1 : IsCompact (Prod.snd '' (S ∩ {p : Vec n × ℝ | p.1 = y'})) :=
          (hS_comp.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
        convert h1 using 1; ext z; simp
      have hcvx_y : Convex ℝ {z : ℝ | (y', z) ∈ S} := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        have h := hS_cvx hz₁ hz₂ ha hb hab
        have hy1 : a • y' + b • y' = y' := by rw [← add_smul, hab, one_smul]
        simpa [Prod.smul_mk, Prod.mk_add_mk, hy1] using h
      obtain ⟨a, ha_mem, ha_min⟩ := hcomp_y.exists_isMinOn hne continuousOn_id
      obtain ⟨b, hb_mem, hb_max⟩ := hcomp_y.exists_isMaxOn hne continuousOn_id
      have hab : a ≤ b := ha_min hb_mem
      have hIcc : {z : ℝ | (y', z) ∈ S} = Set.Icc a b := by
        ext z
        constructor
        · intro hz; exact ⟨ha_min hz, hb_max hz⟩
        · intro hz
          exact hcvx_y.ordConnected.out ha_mem hb_mem hz
      have hIcc' : {z : ℝ | ∃ z₀ ∈ {z : ℝ | (y', z) ∈ S},
          ∃ t ∈ Set.Icc (-euclidNorm w) (euclidNorm w), z = z₀ + t} =
          Set.Icc (a - euclidNorm w) (b + euclidNorm w) := by
        rw [hIcc]
        ext z
        constructor
        · rintro ⟨z₀, hz₀, t, ht, rfl⟩
          exact ⟨by linarith [hz₀.1, ht.1], by linarith [hz₀.2, ht.2]⟩
        · intro hz
          -- Clamp `z` into `[a, b]` to get `z₀`:
          let z₀ := max a (min b z)
          refine ⟨z₀, ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, z - z₀, ?_, by ring⟩
          constructor
          · dsimp only [z₀]
            rcases le_total b z with hbz | hzb
            · rw [min_eq_left hbz, max_eq_right hab]; linarith [hz.2, hw_pos]
            · rw [min_eq_right hzb]
              rcases le_total a z with haz | hza
              · rw [max_eq_right haz]; linarith [hw_pos]
              · rw [max_eq_left hza]; linarith [hz.1]
          · dsimp only [z₀]
            rcases le_total b z with hbz | hzb
            · rw [min_eq_left hbz, max_eq_right hab]; linarith [hz.2]
            · rw [min_eq_right hzb]
              rcases le_total a z with haz | hza
              · rw [max_eq_right haz]; linarith [hw_pos]
              · rw [max_eq_left hza]; linarith [hw_pos]
      rw [hIcc', hIcc, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hab) (by positivity)]
      congr 1; ring
    · rw [if_neg hy, add_zero]
      have hemp : {z : ℝ | (y, z) ∈ S} = ∅ := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        apply hy
        rw [← hproj_eq]
        exact ⟨(y, z), hz, rfl⟩
      rw [hemp]
      simp
  -- Integrate over `y : Vec n` via Tonelli (`Measure.prod_apply`):
  have hprod : volume (K + segSet w) = volume K + ENNReal.ofReal (2 * euclidNorm w) * volume (projSet Q K) := by
    rw [hvolK', hvolK, Measure.prod_apply hS'_comp.measurableSet, Measure.prod_apply hS_comp.measurableSet]
    have hpre1 : ∀ y, Prod.mk y ⁻¹' S' = {z : ℝ | (y, z) ∈ S'} := fun _ => rfl
    have hpre2 : ∀ y, Prod.mk y ⁻¹' S = {z : ℝ | (y, z) ∈ S} := fun _ => rfl
    simp_rw [hpre1, hpre2, hfiber_vol]
    have hm1 : Measurable (fun y : Vec n => volume {z : ℝ | (y, z) ∈ S}) :=
      measurable_measure_prodMk_left hS_comp.measurableSet
    rw [lintegral_add_left hm1]
    congr 1
    have hind : (fun y : Vec n => if y ∈ projSet Q K then ENNReal.ofReal (2 * euclidNorm w) else 0) =
        (projSet Q K).indicator (fun _ => ENNReal.ofReal (2 * euclidNorm w)) := by
      funext y; simp [Set.indicator]
    rw [hind, lintegral_indicator (projSet_compact Q hKc).measurableSet, lintegral_const,
      Measure.restrict_apply_univ]
  have hfinK : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hfinP : volume (projSet Q K) ≠ ⊤ := (projSet_compact Q hKc).measure_lt_top.ne
  rw [Measure.real, hprod, ENNReal.toReal_add hfinK (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinP),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- Exact Minkowski volume expansion for adding a finite zonotope `zonotope w` to any compact
convex set `K ⊂ ℝ^n`:
`|K + ∑_{a=1}^m [-w_a, w_a]|_n = ∑_{j=0}^n (2^j / j!) ∑_{a : Fin j → Fin m} parVol(w ∘ a) projVol(K, w ∘ a)`. -/
theorem volume_add_zonotope : ∀ (n m : ℕ) {K : Set (Vec n)},
    IsCompact K → Convex ℝ K → ∀ (w : Fin m → Vec n),
    volume.real (K + zonotope w) =
      ∑ j : Fin (n + 1), (2 : ℝ) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
        ∑ a : Fin j → Fin m, parVol (w ∘ a) * projVol (Nat.le_of_lt_succ j.isLt) K (w ∘ a) := by
  intro n
  induction n with
  | zero =>
    intro m K _ _ w
    -- In `Vec 0`, every element is `0`:
    have heq : K + zonotope w = K := by
      ext x
      constructor
      · rintro ⟨k, hk, z, _, rfl⟩
        have hkx : k + z = k := by funext i; exact Fin.elim0 i
        change k + z ∈ K
        rwa [hkx]
      · intro hx
        refine ⟨x, hx, 0, ⟨fun _ => 0, fun _ => by norm_num, ?_⟩, ?_⟩
        · funext i; exact Fin.elim0 i
        · funext i; exact Fin.elim0 i
    rw [heq, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    rw [parVol_zero, one_mul, projVol_zero]
  | succ n ihn =>
    intro m
    induction m with
    | zero =>
      intro K _ _ w
      have heq : K + zonotope w = K := by
        ext x
        constructor
        · rintro ⟨k, hk, z, ⟨t, _, rfl⟩, rfl⟩
          simpa using hk
        · intro hx
          exact ⟨x, hx, 0, ⟨Fin.elim0, fun a => Fin.elim0 a, by simp⟩, by simp⟩
      rw [heq, Fin.sum_univ_succ]
      have htail : (∑ j : Fin (n + 1), (2 : ℝ) ^ ((j.succ : Fin (n + 2)) : ℕ) /
          (Nat.factorial (j.succ : Fin (n + 2)) : ℝ) *
          ∑ a : Fin (j.succ : Fin (n + 2)) → Fin 0,
            parVol (w ∘ a) * projVol (Nat.le_of_lt_succ j.succ.isLt) K (w ∘ a)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        haveI : IsEmpty (Fin (j.succ : ℕ) → Fin 0) :=
          ⟨fun a => Fin.elim0 (a ⟨0, Nat.succ_pos _⟩)⟩
        simp
      rw [htail, add_zero]
      simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      change volume.real K = ∑ a : Fin 0 → Fin 0, parVol (w ∘ a) * projVol (Nat.zero_le _) K (w ∘ a)
      rw [Fintype.sum_unique, parVol_zero, one_mul, projVol_zero]
    | succ m ihm =>
      intro K hKc hKcv w
      let w' : Fin m → Vec (n + 1) := fun a => w a.castSucc
      let u : Vec (n + 1) := w (Fin.last m)
      have hsplit_zono : K + zonotope w = (K + zonotope w') + segSet u := by
        ext x
        simp only [Set.mem_add, zonotope, segSet, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨k, hk, z, ⟨t, ht, rfl⟩, rfl⟩
          refine ⟨k + ∑ a : Fin m, t a.castSucc • w' a,
            ⟨k, hk, ∑ a : Fin m, t a.castSucc • w' a, ⟨fun a => t a.castSucc, fun a => ht a.castSucc, rfl⟩, rfl⟩,
            t (Fin.last m) • u, ⟨t (Fin.last m), ht (Fin.last m), rfl⟩, ?_⟩
          rw [add_assoc, Fin.sum_univ_castSucc]
        · rintro ⟨y, ⟨k, hk, z₁, ⟨t₁, ht₁, rfl⟩, rfl⟩, s, ⟨t₂, ht₂, rfl⟩, rfl⟩
          refine ⟨k, hk, (∑ a : Fin m, t₁ a • w' a) + t₂ • u, ⟨Fin.snoc (α := fun _ => ℝ) t₁ t₂, ?_, ?_⟩, by rw [add_assoc]⟩
          · intro a
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · simpa using ht₂
            · simpa using ht₁ a'
          · rw [Fin.sum_univ_castSucc]; simp [w', u]
      rw [hsplit_zono]
      let K₁ := K + zonotope w'
      have hK₁c : IsCompact K₁ := hKc.add (zonotope_compact w')
      have hK₁cv : Convex ℝ K₁ := hKcv.add (zonotope_convex w')
      by_cases hu : u = 0
      · have hseg0 : K₁ + segSet u = K₁ := by
          ext x
          simp only [Set.mem_add, segSet, hu, smul_zero, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨k, hk, z, ⟨_, _, rfl⟩, rfl⟩; simpa using hk
          · intro hx; exact ⟨x, hx, 0, ⟨0, by norm_num, rfl⟩, by simp⟩
        rw [hseg0, ihm hKc hKcv w']
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        symm
        let emb : (Fin j → Fin m) ↪ (Fin j → Fin (m + 1)) :=
          ⟨fun b r => (b r).castSucc, fun b₁ b₂ h => funext fun r => Fin.castSucc_injective m (congrFun h r)⟩
        have hmap_eq : (∑ b : Fin j → Fin m, parVol (w' ∘ b) * projVol (Nat.le_of_lt_succ j.isLt) K (w' ∘ b)) =
            ∑ a ∈ Finset.univ.map emb, parVol (w ∘ a) * projVol (Nat.le_of_lt_succ j.isLt) K (w ∘ a) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun b _ => ?_
          have : w ∘ emb b = w' ∘ b := rfl
          rw [this]
        rw [hmap_eq]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
        have hhit : ∃ r : Fin j, a r = Fin.last m := by
          by_contra hno; push Not at hno
          apply ha
          rw [Finset.mem_map]
          refine ⟨fun r => ⟨(a r).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (a r).isLt)
            (fun heq => hno r (Fin.ext heq))⟩, Finset.mem_univ _, ?_⟩
          funext r; ext; rfl
        rcases hhit with ⟨r, hr⟩
        have hzr : (w ∘ a) r = 0 := by simp [hr, u, hu]
        rw [parVol_eq_zero_of_exists_zero hzr, zero_mul]
      · have hu_pos : 0 < euclidNorm u := by
          rw [euclidNorm, Real.sqrt_pos]
          have hne : ∃ i, u i ≠ 0 := by
            by_contra h; push Not at h; exact hu (funext h)
          obtain ⟨i, hi⟩ := hne
          exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
            (Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i))
        have hunit : euclidNorm ((euclidNorm u)⁻¹ • u) = 1 := by
          rw [euclidNorm]
          have hsq : euclidNormSq ((euclidNorm u)⁻¹ • u) = 1 := by
            simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
            rw [← euclidNormSq, ← euclidNorm_sq]
            field_simp [hu_pos.ne']
          rw [hsq, Real.sqrt_one]
        obtain ⟨Q, hQ, hQu⟩ := exists_orth_last_row_unit ((euclidNorm u)⁻¹ • u) hunit
        rw [volume_add_segment hK₁c hK₁cv hu hQ hQu, ihm hKc hKcv w']
        let v' : Fin m → Vec n := fun a => (coordSplit n 1 (Q.mulVec (w' a))).1
        have hproj_add : projSet Q K₁ = projSet Q K + zonotope v' := by
          ext y
          simp only [projSet, K₁, Set.mem_image, Set.mem_add, zonotope, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨y', z⟩, ⟨x, ⟨k_plus, ⟨k, hk, z₁, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩, hsp⟩, rfl⟩
            refine ⟨(coordSplit n 1 (Q.mulVec k)).1,
              ⟨coordSplit n 1 (Q.mulVec k), ⟨Q.mulVec k, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩,
              ∑ a : Fin m, t a • v' a, ⟨t, ht, rfl⟩, ?_⟩
            have hlin : (coordSplit n 1 (Q.mulVec (k + ∑ a : Fin m, t a • w' a))).1 =
                (coordSplit n 1 (Q.mulVec k)).1 + ∑ a : Fin m, t a • v' a := by
              funext i
              simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              change (Q.mulVec (k + ∑ a : Fin m, t a • w' a)) (finSumFinEquiv (Sum.inl i)) =
                (Q.mulVec k) (finSumFinEquiv (Sum.inl i)) +
                  ∑ a : Fin m, t a * (Q.mulVec (w' a)) (finSumFinEquiv (Sum.inl i))
              simp [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul]
            rw [← hlin, hsp]
          · rintro ⟨y₁, ⟨⟨y₁', z₁⟩, ⟨x₁, ⟨k, hk, rfl⟩, hsp₁⟩, rfl⟩, y₂, ⟨t, ht, rfl⟩, rfl⟩
            refine ⟨coordSplit n 1 (Q.mulVec (k + ∑ a : Fin m, t a • w' a)),
              ⟨Q.mulVec (k + ∑ a : Fin m, t a • w' a),
                ⟨k + ∑ a : Fin m, t a • w' a, ⟨k, hk, ∑ a : Fin m, t a • w' a, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩,
                rfl⟩, ?_⟩
            funext i
            have h1 := congrFun (congrArg Prod.fst hsp₁) i
            change (Q.mulVec (k + ∑ a : Fin m, t a • w' a)) (finSumFinEquiv (Sum.inl i)) =
              y₁' i + (∑ a : Fin m, t a • v' a) i
            have h1' : (Q.mulVec k) (finSumFinEquiv (Sum.inl i)) = y₁' i := h1
            rw [Matrix.mulVec_add, Matrix.mulVec_sum, Pi.add_apply, h1']
            congr 1
            simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, v']
            rfl
        rw [hproj_add, ihn m (projSet_compact Q hKc) (projSet_convex Q hKcv) v']
        -- Now match the two sums on the LHS with the sum on the RHS over `j : Fin (n + 2)`!
        rw [Fin.sum_univ_succ (n := n + 1) (f := fun j : Fin (n + 2) =>
          (2 : ℝ) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
            ∑ a : Fin j → Fin (m + 1), parVol (w ∘ a) * projVol _ K (w ∘ a))]
        rw [Fin.sum_univ_succ (n := n + 1) (f := fun j : Fin (n + 2) =>
          (2 : ℝ) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
            ∑ a : Fin j → Fin m, parVol (w' ∘ a) * projVol _ K (w' ∘ a))]
        rw [add_assoc, Finset.mul_sum (a := 2 * euclidNorm u)]
        congr 1
        · change (2 : ℝ) ^ (0 : ℕ) / (Nat.factorial 0 : ℝ) *
              ∑ a : Fin 0 → Fin m, parVol (w' ∘ a) * projVol (Nat.zero_le _) K (w' ∘ a) =
            (2 : ℝ) ^ (0 : ℕ) / (Nat.factorial 0 : ℝ) *
              ∑ a : Fin 0 → Fin (m + 1), parVol (w ∘ a) * projVol (Nat.zero_le _) K (w ∘ a)
          simp only [Fintype.sum_unique, parVol_zero, projVol_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        -- For each `j : Fin (n + 1)` (representing `j + 1` vectors), split `a : Fin (j + 1) → Fin (m + 1)`:
        let j1 : ℕ := (j : ℕ) + 1
        let f_term : (Fin j1 → Fin (m + 1)) → ℝ :=
          fun a => parVol (w ∘ a) * projVol (Nat.le_of_lt_succ j.succ.isLt) K (w ∘ a)
        -- Subset A: tuples avoiding `Fin.last m`
        let S_avoid : Finset (Fin j1 → Fin (m + 1)) :=
          Finset.univ.filter fun a => ∀ r : Fin j1, a r ≠ Fin.last m
        -- Subset B_r: tuples hitting `Fin.last m` ONLY at index `r : Fin j1`
        let S_one : Fin j1 → Finset (Fin j1 → Fin (m + 1)) := fun r =>
          Finset.univ.filter fun a => a r = Fin.last m ∧ ∀ r' : Fin j1, r' ≠ r → a r' ≠ Fin.last m
        -- Any tuple outside `S_avoid ∪ ⋃ r, S_one r` hits `Fin.last m` at ≥ 2 indices, so `f_term a = 0`!
        have hpart : (∑ a : Fin j1 → Fin (m + 1), f_term a) =
            (∑ a ∈ S_avoid, f_term a) + ∑ r : Fin j1, ∑ a ∈ S_one r, f_term a := by
          have hdisj_one : ∀ r₁ r₂ : Fin j1, r₁ ≠ r₂ → Disjoint (S_one r₁) (S_one r₂) := by
            intro r₁ r₂ hne
            rw [Finset.disjoint_left]
            intro a ha₁ ha₂
            exact ((Finset.mem_filter.mp ha₁).2.2 r₂ (Ne.symm hne)) (Finset.mem_filter.mp ha₂).2.1
          have hdisj_av : Disjoint S_avoid (Finset.univ.biUnion S_one) := by
            rw [Finset.disjoint_left]
            intro a ha₁ ha₂
            rcases Finset.mem_biUnion.mp ha₂ with ⟨r, _, hr⟩
            exact (Finset.mem_filter.mp ha₁).2 r (Finset.mem_filter.mp hr).2.1
          rw [← Finset.sum_biUnion (fun r₁ _ r₂ _ h => hdisj_one r₁ r₂ h),
            ← Finset.sum_union hdisj_av]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
          have hnot_av : ¬ ∀ r : Fin j1, a r ≠ Fin.last m := fun h =>
            ha (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          push Not at hnot_av
          rcases hnot_av with ⟨r₁, hr₁⟩
          have hnot_one : ¬ ∀ r' : Fin j1, r' ≠ r₁ → a r' ≠ Fin.last m := fun h =>
            ha (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨r₁, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁, h⟩⟩))
          push Not at hnot_one
          rcases hnot_one with ⟨r₂, hr₂ne, hr₂⟩
          have hni : ¬ Function.Injective (w ∘ a) := fun hinj =>
            hr₂ne (hinj (by simp [hr₁, hr₂]))
          simp [f_term, parVol_eq_zero_of_not_injective hni]
        -- Evaluate `∑ a ∈ S_avoid, f_term a`:
        have hsum_avoid : (∑ a ∈ S_avoid, f_term a) =
            ∑ b : Fin j1 → Fin m, parVol (w' ∘ b) * projVol (Nat.le_of_lt_succ j.succ.isLt) K (w' ∘ b) := by
          refine Finset.sum_bij (fun a ha => fun r =>
              ⟨(a r).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (a r).isLt)
                (fun h => (Finset.mem_filter.mp ha).2 r (Fin.ext h))⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a₁ _ a₂ _ h => funext fun r => Fin.ext (congrArg (fun x : Fin m => x.val) (congrFun h r)))
            (fun b _ => ⟨fun r => (b r).castSucc,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => Fin.castSucc_ne_last (b r)⟩,
              funext fun r => Fin.ext rfl⟩)
            (fun a ha => by
              have hcomp : w ∘ a = w' ∘ (fun r =>
                  ⟨(a r).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (a r).isLt)
                    (fun h => (Finset.mem_filter.mp ha).2 r (Fin.ext h))⟩) := by
                funext r; simp [w']
              simp [f_term, hcomp])
        -- Evaluate `∑ a ∈ S_one r, f_term a` for each `r : Fin j1`:
        have hsum_one : ∀ r : Fin j1, (∑ a ∈ S_one r, f_term a) =
            euclidNorm u * ∑ b : Fin j → Fin m,
              parVol (v' ∘ b) * projVol (Nat.le_of_lt_succ j.isLt) (projSet Q K) (v' ∘ b) := by
          intro r
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun a ha => fun s : Fin j =>
              ⟨(a (r.succAbove s)).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (a (r.succAbove s)).isLt)
                (fun h => (Finset.mem_filter.mp ha).2.2 (r.succAbove s) (Fin.succAbove_ne r s) (Fin.ext h))⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a₁ ha₁ a₂ ha₂ h => by
              funext k
              by_cases hkr : k = r
              · subst hkr
                rw [(Finset.mem_filter.mp ha₁).2.1, (Finset.mem_filter.mp ha₂).2.1]
              · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hkr
                exact Fin.ext (congrArg (fun x : Fin m => x.val) (congrFun h s)))
            (fun b _ => by
              let a : Fin j1 → Fin (m + 1) := Fin.insertNth r (Fin.last m) (fun s => (b s).castSucc)
              refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
              · simp [a]
              · intro r' hr'
                obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr'
                simp [a, Fin.castSucc_ne_last]
              · funext s; ext; simp [a])
            (fun a ha => by
              -- Permute `r` to `Fin.last j` via `σ : Equiv.Perm (Fin j1)`:
              let b : Fin j → Fin m := fun s =>
                ⟨(a (r.succAbove s)).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (a (r.succAbove s)).isLt)
                  (fun h => (Finset.mem_filter.mp ha).2.2 (r.succAbove s) (Fin.succAbove_ne r s) (Fin.ext h))⟩
              let σ : Equiv.Perm (Fin j1) := Equiv.ofBijective
                (Fin.snoc (α := fun _ => Fin j1) (fun s : Fin j => r.succAbove s) r)
                (by
                  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
                  intro x y
                  refine Fin.lastCases (n := (j : ℕ)) ?_ (fun x' => ?_) x <;>
                    refine Fin.lastCases (n := (j : ℕ)) ?_ (fun y' => ?_) y <;> intro hxy
                  · rfl
                  · rw [Fin.snoc_last, Fin.snoc_castSucc] at hxy
                    exact absurd hxy.symm (Fin.succAbove_ne r y')
                  · rw [Fin.snoc_last, Fin.snoc_castSucc] at hxy
                    exact absurd hxy (Fin.succAbove_ne r x')
                  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hxy
                    exact congrArg Fin.castSucc (Fin.succAbove_right_injective hxy))
              have hcomp : (w ∘ a) ∘ σ = Fin.snoc (α := fun _ => Vec (n + 1)) (w' ∘ b) u := by
                funext x
                refine Fin.lastCases (n := (j : ℕ)) ?_ (fun x' => ?_) x
                · simp [σ, (Finset.mem_filter.mp ha).2.1, u]
                · simp [σ, w', b]
              change parVol (w ∘ a) * projVol _ K (w ∘ a) =
                euclidNorm u * (parVol (v' ∘ b) * projVol _ (projSet Q K) (v' ∘ b))
              rw [← parVol_perm (w ∘ a) σ, ← projVol_perm _ K (w ∘ a) σ, hcomp,
                parVol_snoc_orth hQ hu hQu (w' ∘ b),
                projVol_snoc_orth (Nat.le_of_lt_succ j.isLt) K hQ hu hQu (w' ∘ b)]
              have hv'_eq : (fun s => (coordSplit n 1 (Q.mulVec ((w' ∘ b) s))).1) = v' ∘ b := rfl
              rw [hv'_eq]
              ring)
        -- Combine `hpart`, `hsum_avoid`, and `hsum_one`!
        rw [show (∑ a : Fin (j.succ : Fin (n + 2)) → Fin (m + 1),
            parVol (w ∘ a) * projVol _ K (w ∘ a)) = ∑ a : Fin j1 → Fin (m + 1), f_term a from rfl,
          hpart, hsum_avoid]
        simp_rw [hsum_one]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hfact : (Nat.factorial (j1) : ℝ) = (j1 : ℝ) * (Nat.factorial (j : ℕ) : ℝ) := by
          dsimp only [j1]
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hpow : (2 : ℝ) ^ j1 = 2 * (2 : ℝ) ^ (j : ℕ) := by
          dsimp only [j1]; rw [pow_succ']
        have hj1_ne : (j1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hfact_ne : (Nat.factorial (j : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        change (2 : ℝ) ^ j1 / (Nat.factorial j1 : ℝ) * _ +
            2 * euclidNorm u * ((2 : ℝ) ^ (j : ℕ) / (Nat.factorial (j : ℕ) : ℝ) * _) =
          (2 : ℝ) ^ j1 / (Nat.factorial j1 : ℝ) * _
        rw [mul_add]
        congr 1
        rw [hpow, hfact]
        field_simp [hj1_ne, hfact_ne]

/-! ## Section 4: Rademacher Khintchine, ellipsoid inclusion, and Cauchy–Binet average -/

/-- Sign map `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> norm_num [radSign]

@[simp] theorem radSign_not (b : Bool) : radSign (!b) = -radSign b := by
  cases b <;> norm_num [radSign]

/-- Rademacher linear form `S(ε) = ∑ i, a i * radSign (ε i)`. -/
def radSum {n : ℕ} (a : Fin n → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, a i * radSign (ε i)

/-- Exact second moment and fourth-moment Khintchine bound for Rademacher sums, proved by
induction on dimension `n`. -/
theorem rademacher_moments : ∀ (n : ℕ) (a : Fin n → ℝ),
    (∑ ε : Fin n → Bool, radSum a ε ^ 2) = (2 : ℝ) ^ n * euclidNormSq a ∧
    (∑ ε : Fin n → Bool, radSum a ε ^ 4) ≤ 3 * (2 : ℝ) ^ n * (euclidNormSq a) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro a
    simp [radSum, euclidNormSq]
  | succ n ih =>
    intro a
    let a' : Fin n → ℝ := fun i => a i.castSucc
    let c : ℝ := a (Fin.last n)
    obtain ⟨h2, h4⟩ := ih a'
    -- Split `ε : Fin (n + 1) → Bool` into `(ε' : Fin n → Bool, b : Bool)`:
    let e : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
      { toFun := fun ε => (fun i => ε i.castSucc, ε (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ε => by funext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
        right_inv := fun ⟨ε', b⟩ => by ext <;> simp }
    have hsplit : ∀ ε : Fin (n + 1) → Bool,
        radSum a ε = radSum a' (e ε).1 + c * radSign (e ε).2 := fun ε => by
      simp only [radSum, Fin.sum_univ_castSucc, a', c, e, Equiv.coe_fn_mk]
    have hnorm : euclidNormSq a = euclidNormSq a' + c ^ 2 := by
      simp only [euclidNormSq, Fin.sum_univ_castSucc, a', c]
    constructor
    · rw [← Equiv.sum_comp e.symm]
      have hsimp : ∀ p : (Fin n → Bool) × Bool,
          radSum a (e.symm p) ^ 2 = (radSum a' p.1 + c * radSign p.2) ^ 2 := fun p => by
        rw [hsplit (e.symm p), Equiv.apply_symm_apply]
      simp_rw [hsimp, Fintype.sum_prod_type, Fintype.sum_bool, radSign]
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
      have hexp : ∀ ε' : Fin n → Bool,
          (radSum a' ε' + c) ^ 2 + (radSum a' ε' + -c) ^ 2 = 2 * radSum a' ε' ^ 2 + 2 * c ^ 2 :=
        fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, h2, hnorm, pow_succ']
      ring
    · rw [← Equiv.sum_comp e.symm]
      have hsimp : ∀ p : (Fin n → Bool) × Bool,
          radSum a (e.symm p) ^ 4 = (radSum a' p.1 + c * radSign p.2) ^ 4 := fun p => by
        rw [hsplit (e.symm p), Equiv.apply_symm_apply]
      simp_rw [hsimp, Fintype.sum_prod_type, Fintype.sum_bool, radSign]
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
      have hexp : ∀ ε' : Fin n → Bool,
          (radSum a' ε' + c) ^ 4 + (radSum a' ε' + -c) ^ 4 =
            2 * radSum a' ε' ^ 4 + 12 * c ^ 2 * radSum a' ε' ^ 2 + 2 * c ^ 4 :=
        fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, h2, hnorm]
      rw [pow_succ' (2 : ℝ) n]
      have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      have hc4 : (0 : ℝ) ≤ c ^ 4 := Even.pow_nonneg (by decide) c
      calc 2 * (∑ ε' : Fin n → Bool, radSum a' ε' ^ 4) +
            12 * c ^ 2 * ((2 : ℝ) ^ n * euclidNormSq a') + 2 * ((2 : ℝ) ^ n * c ^ 4)
          ≤ 2 * (3 * (2 : ℝ) ^ n * euclidNormSq a' ^ 2) +
            12 * c ^ 2 * ((2 : ℝ) ^ n * euclidNormSq a') + 2 * ((2 : ℝ) ^ n * c ^ 4) := by linarith [h4]
        _ ≤ 3 * (2 * (2 : ℝ) ^ n) * (euclidNormSq a' + c ^ 2) ^ 2 := by
            have hdiff : 3 * (2 * (2 : ℝ) ^ n) * (euclidNormSq a' + c ^ 2) ^ 2 -
                (2 * (3 * (2 : ℝ) ^ n * euclidNormSq a' ^ 2) +
                  12 * c ^ 2 * ((2 : ℝ) ^ n * euclidNormSq a') + 2 * ((2 : ℝ) ^ n * c ^ 4)) =
                4 * ((2 : ℝ) ^ n * c ^ 4) := by ring
            linarith [mul_nonneg h2n hc4]

/-- Khintchine `L¹–L²` inequality for Rademacher sums with constant `√3`:
`‖a‖₂ ≤ √3 · (2⁻ⁿ ∑_ε |∑_i a_i ε_i|)`. -/
theorem rademacher_l1_ge {n : ℕ} (a : Fin n → ℝ) :
    euclidNorm a ≤ Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, |radSum a ε| := by
  obtain ⟨h2, h4⟩ := rademacher_moments n a
  set S1 := ∑ ε : Fin n → Bool, |radSum a ε|
  set S2 := ∑ ε : Fin n → Bool, radSum a ε ^ 2
  set S3 := ∑ ε : Fin n → Bool, |radSum a ε| ^ 3
  set S4 := ∑ ε : Fin n → Bool, radSum a ε ^ 4
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun _ _ => Even.pow_nonneg (by decide) _
  -- Cauchy–Schwarz #1: `S2^2 ≤ S1 * S3`
  have hcs1 : S2 ^ 2 ≤ S1 * S3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ε : Fin n → Bool => Real.sqrt |radSum a ε|)
      (fun ε : Fin n → Bool => |radSum a ε| * Real.sqrt |radSum a ε|)
    have hlhs : (∑ ε : Fin n → Bool, Real.sqrt |radSum a ε| * (|radSum a ε| * Real.sqrt |radSum a ε|)) = S2 := by
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hsq : Real.sqrt |radSum a ε| * Real.sqrt |radSum a ε| = |radSum a ε| :=
        Real.mul_self_sqrt (abs_nonneg _)
      calc Real.sqrt |radSum a ε| * (|radSum a ε| * Real.sqrt |radSum a ε|)
          = |radSum a ε| * (Real.sqrt |radSum a ε| * Real.sqrt |radSum a ε|) := by ring
        _ = |radSum a ε| * |radSum a ε| := by rw [hsq]
        _ = radSum a ε ^ 2 := by rw [← sq, sq_abs]
    have hrhs1 : (∑ ε : Fin n → Bool, Real.sqrt |radSum a ε| ^ 2) = S1 :=
      Finset.sum_congr rfl fun ε _ => Real.sq_sqrt (abs_nonneg _)
    have hrhs2 : (∑ ε : Fin n → Bool, (|radSum a ε| * Real.sqrt |radSum a ε|) ^ 2) = S3 := by
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rwa [hlhs, hrhs1, hrhs2] at h
  -- Cauchy–Schwarz #2: `S3^2 ≤ S2 * S4`
  have hcs2 : S3 ^ 2 ≤ S2 * S4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ε : Fin n → Bool => |radSum a ε|)
      (fun ε : Fin n → Bool => radSum a ε ^ 2)
    have hlhs : (∑ ε : Fin n → Bool, |radSum a ε| * radSum a ε ^ 2) = S3 := by
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [← sq_abs (radSum a ε)]; ring
    have hrhs1 : (∑ ε : Fin n → Bool, |radSum a ε| ^ 2) = S2 :=
      Finset.sum_congr rfl fun ε _ => sq_abs _
    have hrhs2 : (∑ ε : Fin n → Bool, (radSum a ε ^ 2) ^ 2) = S4 :=
      Finset.sum_congr rfl fun ε _ => by ring
    rwa [hlhs, hrhs1, hrhs2] at h
  -- Combine to get `S2^3 ≤ S1^2 * S4`:
  have h3 : S2 ^ 3 ≤ S1 ^ 2 * S4 := by
    rcases hS2_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow (by norm_num)]; exact mul_nonneg (sq_nonneg _) hS4_nn
    · have h4th : S2 ^ 4 ≤ S1 ^ 2 * S2 * S4 := by
        calc S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
          _ ≤ (S1 * S3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
          _ = S1 ^ 2 * S3 ^ 2 := by ring
          _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
          _ = S1 ^ 2 * S2 * S4 := by ring
      have h4th' : S2 ^ 3 * S2 ≤ (S1 ^ 2 * S4) * S2 := by linarith
      exact le_of_mul_le_mul_right h4th' hpos
  -- Plug in `h2` and `h4` to get `euclidNormSq a ≤ 3 * (2⁻ⁿ S1)^2`:
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq_le : euclidNormSq a ≤ (Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹ * S1) ^ 2 := by
    rcases (euclidNormSq_nonneg a).eq_or_lt with ha0 | hapos
    · rw [← ha0]; positivity
    · have h1 : ((2 : ℝ) ^ n * euclidNormSq a) ^ 3 ≤ S1 ^ 2 * (3 * (2 : ℝ) ^ n * (euclidNormSq a) ^ 2) := by
        calc ((2 : ℝ) ^ n * euclidNormSq a) ^ 3 = S2 ^ 3 := by rw [h2]
          _ ≤ S1 ^ 2 * S4 := h3
          _ ≤ S1 ^ 2 * (3 * (2 : ℝ) ^ n * (euclidNormSq a) ^ 2) :=
              mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      have hfac_pos : 0 < (2 : ℝ) ^ n * (euclidNormSq a) ^ 2 := by positivity
      have h2' : ((2 : ℝ) ^ (2 * n) * euclidNormSq a) * ((2 : ℝ) ^ n * (euclidNormSq a) ^ 2) ≤
          (3 * S1 ^ 2) * ((2 : ℝ) ^ n * (euclidNormSq a) ^ 2) := by
        have hl : ((2 : ℝ) ^ (2 * n) * euclidNormSq a) * ((2 : ℝ) ^ n * (euclidNormSq a) ^ 2) =
            ((2 : ℝ) ^ n * euclidNormSq a) ^ 3 := by
          rw [mul_pow, ← pow_mul, show 2 * n = n * 2 by ring]; ring
        linarith
      have h3' : (2 : ℝ) ^ (2 * n) * euclidNormSq a ≤ 3 * S1 ^ 2 :=
        le_of_mul_le_mul_right h2' hfac_pos
      have hrhs_eq : (Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹ * S1) ^ 2 = 3 * S1 ^ 2 / (2 : ℝ) ^ (2 * n) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), inv_pow, ← pow_mul, mul_comm n 2]
        ring
      rw [hrhs_eq, le_div_iff₀ (by positivity)]
      linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩

/-- Diagonal ellipsoid `E(lam) = {y | ∃ u, ‖u‖₂ ≤ 1 ∧ ∀ i, y i = √(lam i) * u i}` for `lam ≥ 0`. -/
def diagEllipsoid {n : ℕ} (lam : Fin n → ℝ) : Set (Vec n) :=
  {y | ∃ u : Vec n, euclidNormSq u ≤ 1 ∧ ∀ i : Fin n, y i = Real.sqrt (lam i) * u i}

/-- Rademacher corner vector `x(ε)_i = √(lam i) * radSign (ε i)`. -/
def radVec {n : ℕ} (lam : Fin n → ℝ) (ε : Fin n → Bool) : Vec n :=
  fun i => Real.sqrt (lam i) * radSign (ε i)

/-- Enumeration of `Fin n → Bool` by `Fin (2 ^ n)`. -/
def boolFunEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFin (Fin n → Bool)).symm.trans
    (Equiv.refl _) |>.symm |>.symm |> fun _ =>
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Scaled Rademacher zonotope containing `diagEllipsoid lam`:
`Z(lam) = ∑_ε (√3 / 2^n) [-radVec lam ε, radVec lam ε]`. -/
def radZonotope {n : ℕ} (lam : Fin n → ℝ) : Set (Vec n) :=
  zonotope (fun k : Fin (2 ^ n) =>
    (Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹) • radVec lam (boolFunEquiv n k))

/-- Every diagonal ellipsoid `diagEllipsoid lam` (`lam ≥ 0`) is contained in `radZonotope lam`. -/
theorem diagEllipsoid_subset_radZonotope {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    diagEllipsoid lam ⊆ radZonotope lam := by
  intro y hy
  by_contra hnot
  have hZ_comp : IsCompact (radZonotope lam) := zonotope_compact _
  have hZ_cvx : Convex ℝ (radZonotope lam) := zonotope_convex _
  obtain ⟨L, c, hLZ, hcy⟩ := geometric_hahn_banach_closed_point hZ_cvx hZ_comp.isClosed hnot
  -- Represent `L : StrongDual ℝ (Vec n)` by `v i = L (Pi.single i 1)`:
  let v : Vec n := fun i => L (Pi.single i 1)
  have hL_eq : ∀ x : Vec n, L x = dot v x := fun x => by
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dot, v, mul_comm]
  -- Upper bound `L y = dot v y ≤ ‖(√lam_i v_i)‖₂`:
  rcases hy with ⟨u, hu, rfl_y⟩
  let a : Fin n → ℝ := fun i => v i * Real.sqrt (lam i)
  have hLy_le : L y ≤ euclidNorm a := by
    rw [hL_eq]
    have hdot : dot v y = dot a u := by
      simp only [dot, a, rfl_y]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot]
    have hcs := dot_sq_le_mul a u
    have hle : (dot a u) ^ 2 ≤ euclidNormSq a := by
      calc (dot a u) ^ 2 ≤ euclidNormSq a * euclidNormSq u := hcs
        _ ≤ euclidNormSq a * 1 := mul_le_mul_of_nonneg_left hu (euclidNormSq_nonneg a)
        _ = euclidNormSq a := mul_one _
    exact le_trans (le_abs_self _) (by
      rw [euclidNorm, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hle)
  -- Construct `z ∈ radZonotope lam` with `L z = √3 * 2⁻ⁿ ∑_ε |radSum a ε| ≥ euclidNorm a`:
  let sgn : Fin (2 ^ n) → ℝ := fun k =>
    if 0 ≤ dot v (radVec lam (boolFunEquiv n k)) then 1 else -1
  let z : Vec n := ∑ k : Fin (2 ^ n),
    sgn k • ((Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹) • radVec lam (boolFunEquiv n k))
  have hz_mem : z ∈ radZonotope lam := by
    refine ⟨sgn, fun k => ?_, rfl⟩
    dsimp only [sgn]; split_ifs <;> norm_num
  have hLz : L z = Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, |radSum a ε| := by
    rw [hL_eq]
    dsimp only [z]
    have hdot_sum : dot v (∑ k : Fin (2 ^ n),
        sgn k • ((Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹) • radVec lam (boolFunEquiv n k))) =
        ∑ k : Fin (2 ^ n), (Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹) *
          |dot v (radVec lam (boolFunEquiv n k))| := by
      simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : (∑ i : Fin n, v i * (sgn k * (Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹ *
          radVec lam (boolFunEquiv n k) i))) =
          (Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹) * (sgn k * dot v (radVec lam (boolFunEquiv n k))) := by
        simp only [dot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hterm]
      congr 1
      change sgn k * dot v (radVec lam (boolFunEquiv n k)) = |dot v (radVec lam (boolFunEquiv n k))|
      dsimp only [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    rw [hdot_sum, ← Finset.mul_sum]
    congr 1
    rw [Equiv.sum_comp (boolFunEquiv n) (fun ε => |dot v (radVec lam ε)|)]
    refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1
    simp only [dot, radVec, radSum, a]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hge := rademacher_l1_ge a
  linarith [hLZ z hz_mem, hcy, hLy_le, hLz, hge]

/-- Elementary symmetric polynomial `e_j(lam) = ∑_{|I|=j} ∏_{i ∈ I} lam i`. -/
def elemSymm {n : ℕ} (j : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∏ i ∈ I, lam i

theorem elemSymm_zero {n : ℕ} (lam : Fin n → ℝ) : elemSymm 0 lam = 1 := by
  simp [elemSymm]

theorem elemSymm_nonneg {n : ℕ} (j : ℕ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    0 ≤ elemSymm j lam :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hlam i

/-- Product expansion `∏ i, (1 + c * lam i) = ∑_{j=0}^n c^j e_j(lam)`. -/
theorem prod_one_add_eq_sum_elemSymm {n : ℕ} (c : ℝ) (lam : Fin n → ℝ) :
    (∏ i : Fin n, (1 + c * lam i)) =
      ∑ j : Fin (n + 1), c ^ (j : ℕ) * elemSymm j lam := by
  have hcomm : (∏ i : Fin n, (1 + c * lam i)) = ∏ i : Fin n, (c * lam i + 1) :=
    Finset.prod_congr rfl fun i _ => add_comm _ _
  rw [hcomm, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  have hgroup : (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, c ^ s.card * ∏ x ∈ s, lam x) =
      ∑ j : Fin (n + 1), ∑ s ∈ Finset.powersetCard (j : ℕ) (Finset.univ : Finset (Fin n)),
        c ^ (j : ℕ) * ∏ x ∈ s, lam x := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun s _ => ⟨⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)⟩, s⟩)
      (fun s _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, rfl⟩⟩)
      (fun s₁ _ s₂ _ h => by simpa using congrArg Sigma.snd h)
      (fun ⟨j, s⟩ hs => ⟨s, Finset.mem_powerset.mpr (Finset.subset_univ s), by
        have hc := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hs).2).2
        exact Sigma.ext (Fin.ext hc) (heq_of_eq rfl)⟩)
      (fun s _ => rfl)
  rw [hgroup]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, elemSymm]

/-- Exact Cauchy–Binet second-moment average for Rademacher parallelepipeds:
`(2^n)⁻ʲ ∑_{ε : Fin j → (Fin n → Bool)} parVol(radVec lam ∘ ε)² = j! * e_j(lam)`. -/
theorem rademacher_parVol_sq_avg {n j : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (((2 : ℝ) ^ n)⁻¹) ^ j *
      ∑ ε : Fin j → (Fin n → Bool), parVol (fun r => radVec lam (ε r)) ^ 2 =
      (Nat.factorial j : ℝ) * elemSymm j lam := by
  -- Step 1: Expand `det(Wᵀ W)` for any matrix `W` via `Matrix.det_apply` and `Fintype.prod_sum`:
  have hdet_expand : ∀ ε : Fin j → (Fin n → Bool),
      parVol (fun r => radVec lam (ε r)) ^ 2 =
        ∑ f : Fin j → Fin n,
          if Function.Injective f then
            (∏ r : Fin j, lam (f r)) *
              ∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ∏ r : Fin j, radSign (ε r (f r)) * radSign (ε (σ r) (f r))
          else 0 := by
    intro ε
    rw [parVol_sq, Matrix.det_apply]
    let W : Fin n → Fin j → ℝ := fun i r => radVec lam (ε r) i
    have hG : ∀ r s : Fin j, gramMat (fun r => radVec lam (ε r)) r s =
        ∑ i : Fin n, W i r * W i s := fun r s => by
      rw [gramMat_apply, dot]
    simp_rw [hG, Units.smul_def, zsmul_eq_mul, Fintype.prod_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : Function.Injective f
    · rw [if_pos hf]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hprod : (∏ r : Fin j, W (f r) (σ r) * W (f r) r) =
          (∏ r : Fin j, lam (f r)) * ∏ r : Fin j, radSign (ε r (f r)) * radSign (ε (σ r) (f r)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        dsimp only [W, radVec]
        have hsq : Real.sqrt (lam (f r)) * Real.sqrt (lam (f r)) = lam (f r) :=
          Real.mul_self_sqrt (hlam (f r))
        calc Real.sqrt (lam (f r)) * radSign (ε (σ r) (f r)) *
              (Real.sqrt (lam (f r)) * radSign (ε r (f r)))
            = (Real.sqrt (lam (f r)) * Real.sqrt (lam (f r))) *
              (radSign (ε r (f r)) * radSign (ε (σ r) (f r))) := by ring
          _ = lam (f r) * (radSign (ε r (f r)) * radSign (ε (σ r) (f r))) := by rw [hsq]
      rw [hprod]; ring
    · rw [if_neg hf]
      have hfactor : (∑ σ : Equiv.Perm (Fin j),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin j, W (f r) (σ r) * W (f r) r) =
          (∏ r : Fin j, W (f r) r) * (Matrix.of fun r s => W (f r) s).transpose.det := by
        rw [Matrix.det_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.prod_mul_distrib, Units.smul_def, zsmul_eq_mul]
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        ring
      rw [hfactor, Matrix.det_transpose]
      have hpair : ∃ r₁ r₂ : Fin j, r₁ ≠ r₂ ∧ f r₁ = f r₂ := by
        by_contra h; push Not at h
        exact hf fun r₁ r₂ heq => by_contra fun hne => h r₁ r₂ hne heq
      rcases hpair with ⟨r₁, r₂, hne, hfeq⟩
      have hdet0 : (Matrix.of fun r s => W (f r) s).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by funext s; simp [hfeq])
      rw [hdet0, mul_zero]
  simp_rw [hdet_expand]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin j → Fin n,
      (∑ ε : Fin j → (Fin n → Bool),
        if Function.Injective f then
          (∏ r : Fin j, lam (f r)) *
            ∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ r : Fin j, radSign (ε r (f r)) * radSign (ε (σ r) (f r))
        else 0) =
      if Function.Injective f then ((2 : ℝ) ^ n) ^ j * ∏ r : Fin j, lam (f r) else 0 := by
    intro f
    by_cases hf : Function.Injective f
    · simp only [ite_eq_left_iff.mpr (fun h => (h hf).elim)]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum_sigma : (∑ σ : Equiv.Perm (Fin j),
          ∑ ε : Fin j → (Fin n → Bool), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ r : Fin j, radSign (ε r (f r)) * radSign (ε (σ r) (f r))) =
          ((2 : ℝ) ^ n) ^ j := by
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin j))]
        · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
          have h1 : ∀ ε : Fin j → (Fin n → Bool),
              (∏ r : Fin j, radSign (ε r (f r)) * radSign (ε r (f r))) = 1 := fun ε =>
            Finset.prod_eq_one fun r _ => by rw [← sq, radSign_sq]
          simp_rw [h1]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        · intro σ _ hσ
          have hr₀_ex : ∃ r₀ : Fin j, σ r₀ ≠ r₀ := by
            by_contra h; push Not at h
            exact hσ (Equiv.ext h)
          rcases hr₀_ex with ⟨r₀, hr₀⟩
          let flip : (Fin j → (Fin n → Bool)) → (Fin j → (Fin n → Bool)) := fun ε =>
            Function.update ε r₀ (Function.update (ε r₀) (f r₀) !(ε r₀ (f r₀)))
          have hflip_inv : Function.Involutive flip := fun ε => by
            funext r i
            dsimp only [flip]
            by_cases hr : r = r₀
            · subst hr
              simp only [Function.update_self]
              by_cases hi : i = f r
              · subst hi; simp
              · simp [hi]
            · simp [hr]
          have hflip_neg : ∀ ε : Fin j → (Fin n → Bool),
              (∏ r : Fin j, radSign (flip ε r (f r)) * radSign (flip ε (σ r) (f r))) =
                -(∏ r : Fin j, radSign (ε r (f r)) * radSign (ε (σ r) (f r))) := by
            intro ε
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
            have hfirst : radSign (flip ε r₀ (f r₀)) * radSign (flip ε (σ r₀) (f r₀)) =
                -(radSign (ε r₀ (f r₀)) * radSign (ε (σ r₀) (f r₀))) := by
              have h1 : flip ε r₀ (f r₀) = !(ε r₀ (f r₀)) := by simp [flip]
              have h2 : flip ε (σ r₀) (f r₀) = ε (σ r₀) (f r₀) := by simp [flip, hr₀]
              rw [h1, h2, radSign_not, neg_mul]
            have hrest : ∀ r ∈ Finset.univ.erase r₀,
                radSign (flip ε r (f r)) * radSign (flip ε (σ r) (f r)) =
                  radSign (ε r (f r)) * radSign (ε (σ r) (f r)) := fun r hr => by
              have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
              have h1 : flip ε r (f r) = ε r (f r) := by simp [flip, hne]
              have h2 : flip ε (σ r) (f r) = ε (σ r) (f r) := by
                by_cases hs : σ r = r₀
                · have hfne : f r ≠ f r₀ := fun h => hne (hf h)
                  simp [flip, hs, hfne]
                · simp [flip, hs]
              rw [h1, h2]
            rw [hfirst, Finset.prod_congr rfl hrest, neg_mul]
          let S := ∑ ε : Fin j → (Fin n → Bool),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ r : Fin j, radSign (ε r (f r)) * radSign (ε (σ r) (f r))
          have hS_neg : S = -S := by
            dsimp only [S]
            conv_lhs => rw [← Equiv.sum_comp hflip_inv.toPerm]
            simp only [Function.Involutive.coe_toPerm, hflip_neg, mul_neg, Finset.sum_neg_distrib]
          change S = 0
          linarith
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_sigma, mul_comm]
    · have h0 : ∀ ε : Fin j → (Fin n → Bool),
          (if Function.Injective f then
            (∏ r : Fin j, lam (f r)) *
              ∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ∏ r : Fin j, radSign (ε r (f r)) * radSign (ε (σ r) (f r))
          else 0) = 0 := fun _ => if_neg hf
      simp only [h0, Finset.sum_const_zero, if_neg hf]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  have hcancel : ∀ f : Fin j → Fin n,
      (((2 : ℝ) ^ n)⁻¹) ^ j * (if Function.Injective f then ((2 : ℝ) ^ n) ^ j * ∏ r : Fin j, lam (f r) else 0) =
      if Function.Injective f then ∏ r : Fin j, lam (f r) else 0 := fun f => by
    split_ifs
    · rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    · rw [mul_zero]
  simp_rw [hcancel]
  -- Step 3: Count injective `f : Fin j → Fin n` with image `I` (cardinality `j!`):
  rw [← Finset.sum_filter, elemSymm, Finset.mul_sum]
  have hcard : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (Nat.factorial j : ℝ) * ∏ i ∈ I, lam i =
        ∑ f ∈ (Finset.univ : Finset (Fin j → Fin n)).filter
          (fun f => Function.Injective f ∧ Finset.image f Finset.univ = I),
          ∏ r : Fin j, lam (f r) := by
    intro I hI
    have hIc : I.card = j := (Finset.mem_powersetCard.mp hI).2
    let eI : Fin j ≃o I := (I.orderIsoOfFin hIc)
    -- Bijection with `Equiv.Perm (Fin j)`:
    have hbij : (∑ f ∈ (Finset.univ : Finset (Fin j → Fin n)).filter
          (fun f => Function.Injective f ∧ Finset.image f Finset.univ = I),
          ∏ r : Fin j, lam (f r)) =
        ∑ σ : Equiv.Perm (Fin j), ∏ i ∈ I, lam i := by
      refine Finset.sum_bij
        (fun f hf =>
          have hfi := (Finset.mem_filter.mp hf).2.1
          have hfim := (Finset.mem_filter.mp hf).2.2
          Equiv.ofBijective (fun r => eI.symm ⟨f r, by rw [← hfim]; exact Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun r₁ r₂ h => hfi (by
                have := congrArg (fun x => (eI x : Fin n)) h
                simpa using this), rfl⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun f₁ hf₁ f₂ hf₂ h => by
          funext r
          have hr := congrArg (fun σ => (eI (σ r) : Fin n)) h
          simpa using hr)
        (fun σ _ => by
          refine ⟨fun r => (eI (σ r) : Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · intro r₁ r₂ h
            exact σ.injective (eI.injective (Subtype.ext h))
          · ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨r, rfl⟩; exact (eI (σ r)).2
            · intro hx; exact ⟨σ.symm (eI.symm ⟨x, hx⟩), by simp⟩
          · ext r; simp)
        (fun f hf => by
          have hfi := (Finset.mem_filter.mp hf).2.1
          have hfim := (Finset.mem_filter.mp hf).2.2
          rw [← hfim, Finset.prod_image (fun r₁ _ r₂ _ h => hfi h)])
    rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hcard]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · intro hf
      refine ⟨Finset.image f Finset.univ, ⟨Finset.subset_univ _, ?_⟩, hf, rfl⟩
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    · rintro ⟨_, _, hf, _⟩; exact hf
  · intro I₁ _ I₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    exact hne ((Finset.mem_filter.mp hf₁).2.2.symm.trans (Finset.mem_filter.mp hf₂).2.2)

/-- Positive scaling of all vectors in `v` preserves `projVol`. -/
theorem projVol_smul_pos {n j : ℕ} (hj : j ≤ n) (K : Set (Vec n)) {c : ℝ} (hc : 0 < c)
    (u : Fin j → Vec n) :
    projVol hj K (fun l => c • u l) = projVol hj K u := by
  have hli_iff : LinearIndependent ℝ (fun l => c • u l) ↔ LinearIndependent ℝ u := by
    let L : Vec n ≃ₗ[ℝ] Vec n := LinearEquiv.smulOfNeZero ℝ (Vec n) c hc.ne'
    constructor
    · intro h
      have h1 := h.map' L.symm.toLinearMap L.symm.ker
      have heq : (⇑L.symm.toLinearMap ∘ fun l => c • u l) = u := by
        funext l; change c⁻¹ • (c • u l) = u l
        rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      rwa [heq] at h1
    · intro h
      exact h.map' L.toLinearMap L.ker
  by_cases hu : LinearIndependent ℝ u
  · have hcu : LinearIndependent ℝ (fun l => c • u l) := hli_iff.mpr hu
    obtain ⟨d, rfl⟩ : ∃ d, d + j = n := ⟨n - j, Nat.sub_add_cancel hj⟩
    obtain ⟨Q, hQ, hker⟩ := exists_orth_last_span hu
    have hker_c : ∀ x : Vec (d + j),
        (coordSplit d j (Q.mulVec x)).1 = 0 ↔ x ∈ Submodule.span ℝ (Set.range (fun l => c • u l)) := by
      intro x; rw [hker x]
      have hspan : Submodule.span ℝ (Set.range (fun l => c • u l)) = Submodule.span ℝ (Set.range u) := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨l, rfl⟩)
        · rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
          have : u l = c⁻¹ • (c • u l) := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
          rw [this]; exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨l, rfl⟩)
      rw [hspan]
    rw [projVol_eq_volume_real_projSet K hcu hQ hker_c,
      projVol_eq_volume_real_projSet K hu hQ hker]
  · unfold projVol; rw [dif_neg (mt hli_iff.mp hu), dif_neg hu]

/-- `t ↦ ENNReal.ofReal (projVol hj {x | t ≤ g x} v)` is `AEMeasurable` on `(0, ∞)`. -/
theorem aemeasurable_projVol_superlevel {n j : ℕ} (hj : j ≤ n) {g : Vec n → ℝ}
    (hg : LogConcaveDensity g) (v : Fin j → Vec n) :
    AEMeasurable (fun t : ℝ => ENNReal.ofReal (projVol hj {x : Vec n | t ≤ g x} v))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  by_cases hv : LinearIndependent ℝ v
  · obtain ⟨d, rfl⟩ : ∃ d, d + j = n := ⟨n - j, Nat.sub_add_cancel hj⟩
    obtain ⟨Q, hQ, hker⟩ := exists_orth_last_span hv
    have hanti : Antitone (fun t : ℝ => volume (projSet Q {x : Vec (d + j) | t ≤ g x})) := by
      intro t₁ t₂ h12
      apply measure_mono
      intro y hy
      rw [mem_projSet_iff hQ] at hy ⊢
      rcases hy with ⟨z, hz⟩
      exact ⟨z, h12.trans hz⟩
    refine hanti.measurable.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    symm
    have hcomp : IsCompact {x : Vec (d + j) | t ≤ g x} :=
      LogConcaveEntropy278.compact_superlevel hg.nonneg hg.mass hg.upper hg.concave ht
    rw [projVol_eq_volume_real_projSet _ hv hQ hker, Measure.real,
      ENNReal.ofReal_toReal (projSet_compact Q hcomp).measure_lt_top.ne]
  · refine (measurable_const (a := (0 : ℝ≥0∞))).aemeasurable.congr ?_
    filter_upwards with t
    unfold projVol
    rw [dif_neg hv, ENNReal.ofReal_zero]

/-- **General Minkowski ellipsoid volume expansion** (Rademacher zonotope upper bound, `(6.3)`):
for any compact convex `K ⊂ ℝ^n`, any diagonal `lam ≥ 0`, and any `r ≥ 0`,
`|K + r E(lam)|_n ≤ ∑_{j=0}^n ((2√3 r)^j / j!) · 2^{-nj} ∑_{ε ∈ Ω^j} parVol(radVec lam ∘ ε) projVol(K, radVec lam ∘ ε)`. -/
theorem volume_add_diagEllipsoid_le {n : ℕ} {K : Set (Vec n)} (hKc : IsCompact K)
    (hKcv : Convex ℝ K) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (K + r • diagEllipsoid lam) ≤
      ∑ j : Fin (n + 1),
        (2 * Real.sqrt 3 * r) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
          ((((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
            ∑ ε : Fin j → (Fin n → Bool),
              parVol (fun l => radVec lam (ε l)) *
                projVol (Nat.le_of_lt_succ j.isLt) K (fun l => radVec lam (ε l))) := by
  let c : ℝ := r * (Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹)
  have hc_nn : 0 ≤ c := by positivity
  let w : Fin (2 ^ n) → Vec n := fun k => c • radVec lam (boolFunEquiv n k)
  have hsub : K + r • diagEllipsoid lam ⊆ K + zonotope w := by
    have h1 : r • diagEllipsoid lam ⊆ r • radZonotope lam :=
      Set.smul_set_mono (diagEllipsoid_subset_radZonotope hlam)
    have h2 : r • radZonotope lam = zonotope w := by
      ext x
      simp only [Set.mem_smul_set, radZonotope, zonotope, Set.mem_setOf_eq, w, c]
      constructor
      · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
        refine ⟨t, ht, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
      · rintro ⟨t, ht, rfl⟩
        refine ⟨∑ k, t k • ((Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹) • radVec lam (boolFunEquiv n k)),
          ⟨t, ht, rfl⟩, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
    rw [← h2]
    exact Set.add_subset_add_left h1
  have hfin : volume (K + zonotope w) ≠ ⊤ := (hKc.add (zonotope_compact w)).measure_lt_top.ne
  have hmono : volume.real (K + r • diagEllipsoid lam) ≤ volume.real (K + zonotope w) :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  refine hmono.trans (le_of_eq ?_)
  rw [volume_add_zonotope n (2 ^ n) hKc hKcv w]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Pull `c^j` out of `parVol (w ∘ a)` and remove scaling from `projVol K (w ∘ a)`:
  have hterm : ∀ a : Fin j → Fin (2 ^ n),
      parVol (w ∘ a) * projVol (Nat.le_of_lt_succ j.isLt) K (w ∘ a) =
        c ^ (j : ℕ) * (parVol (fun l => radVec lam (boolFunEquiv n (a l))) *
          projVol (Nat.le_of_lt_succ j.isLt) K (fun l => radVec lam (boolFunEquiv n (a l)))) := by
    intro a
    have hpv : parVol (w ∘ a) = c ^ (j : ℕ) * parVol (fun l => radVec lam (boolFunEquiv n (a l))) := by
      have := parVol_smul c (fun l => radVec lam (boolFunEquiv n (a l)))
      rwa [abs_of_nonneg hc_nn] at this
    rw [hpv]
    rcases hc_nn.eq_or_lt with hc0 | hcpos
    · rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
      · -- `j = 0`: both `projVol` are `volume.real K`
        obtain ⟨rfl⟩ : j = 0 := Fin.ext hj0
        simp [projVol_zero]
      · rw [← hc0, zero_pow hjpos.ne']; ring
    · have hproj : projVol (Nat.le_of_lt_succ j.isLt) K (w ∘ a) =
          projVol (Nat.le_of_lt_succ j.isLt) K (fun l => radVec lam (boolFunEquiv n (a l))) :=
        projVol_smul_pos (Nat.le_of_lt_succ j.isLt) K hcpos _
      rw [hproj]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  -- Reindex `a : Fin j → Fin (2 ^ n)` to `ε : Fin j → (Fin n → Bool)`:
  let e_pow : (Fin j → Fin (2 ^ n)) ≃ (Fin j → (Fin n → Bool)) :=
    Equiv.arrowCongr (Equiv.refl _) (boolFunEquiv n)
  rw [← Equiv.sum_comp e_pow.symm]
  have hsimp_sum : (∑ ε : Fin j → (Fin n → Bool),
      parVol (fun l => radVec lam (boolFunEquiv n (e_pow.symm ε l))) *
        projVol (Nat.le_of_lt_succ j.isLt) K (fun l => radVec lam (boolFunEquiv n (e_pow.symm ε l)))) =
      ∑ ε : Fin j → (Fin n → Bool),
        parVol (fun l => radVec lam (ε l)) *
          projVol (Nat.le_of_lt_succ j.isLt) K (fun l => radVec lam (ε l)) := by
    refine Finset.sum_congr rfl fun ε _ => ?_
    have heq : (fun l => radVec lam (boolFunEquiv n (e_pow.symm ε l))) = fun l => radVec lam (ε l) := by
      funext l; simp [e_pow]
    rw [heq]
  rw [hsimp_sum]
  dsimp only [c]
  rw [mul_pow, mul_pow]
  ring

/-! ## Section 5: Layer-cake integration, `envelopeQ` regularity, `(6.4)`, and Lemma 6.1 -/

/-- Layer-cake identity for projected superlevels of a log-concave density `f`. -/
theorem layer_cake_projSet {d j : ℕ} {f : Vec (d + j) → ℝ} (hf : LogConcaveDensity f)
    {Q : Matrix (Fin (d + j)) (Fin (d + j)) ℝ} (hQ : IsOrthogonalMatrix Q) :
    (∫⁻ t in Set.Ioi (0 : ℝ), volume (projSet Q {x : Vec (d + j) | t ≤ f x})) =
      ENNReal.ofReal (shadowIntegral (fun z : Vec d × Vec j => rotateDensity Q f (coordJoin z.1 z.2))) := by
  let g : Vec d × Vec j → ℝ := fun z => rotateDensity Q f (coordJoin z.1 z.2)
  have hg_lc : LogConcaveDensity (g ∘ coordSplit d j) := by
    have : g ∘ coordSplit d j = rotateDensity Q f := by
      funext x; simp only [Function.comp_apply, g, coordJoin_coordSplit]
    rw [this]
    exact hQ.rotateDensity_logConcave hf
  have hshad_int : Integrable (shadowProfile g) volume := integrable_shadowProfile hg_lc
  have hshad_nn : ∀ y : Vec d, 0 ≤ shadowProfile g y := fun y => by
    obtain ⟨_, _, hb⟩ := hg_lc.mode
    have hbdd : BddAbove (Set.range fun z : Vec j => g (y, z)) :=
      ⟨_, Set.forall_mem_range.mpr fun z => by
        simpa only [Function.comp_apply, coordSplit_coordJoin] using hb (coordJoin y z)⟩
    have h0 : 0 ≤ g (y, 0) := by
      have := hg_lc.nonneg (coordJoin y 0)
      simpa only [Function.comp_apply, coordSplit_coordJoin] using this
    exact h0.trans (le_ciSup hbdd 0)
  rw [shadowIntegral, ofReal_integral_eq_lintegral_ofReal hshad_int (.of_forall hshad_nn),
    lintegral_eq_lintegral_meas_le volume (.of_forall hshad_nn) hshad_int.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  congr 1
  ext y
  rw [mem_projSet_iff hQ]
  simp only [Set.mem_setOf_eq]
  -- Show `(∃ z, t ≤ g (y, z)) ↔ t ≤ shadowProfile g y` for `t > 0`!
  have htpos : 0 < t := ht
  obtain ⟨_, _, hb⟩ := hg_lc.mode
  have hbdd : BddAbove (Set.range fun z : Vec j => g (y, z)) :=
    ⟨_, Set.forall_mem_range.mpr fun z => by
      simpa only [Function.comp_apply, coordSplit_coordJoin] using hb (coordJoin y z)⟩
  constructor
  · rintro ⟨z, hz⟩
    exact hz.trans (le_ciSup hbdd z)
  · intro hy
    have hcomp_half : IsCompact {x : Vec (d + j) | t / 2 ≤ rotateDensity Q f x} :=
      LogConcaveEntropy278.compact_superlevel (hQ.rotateDensity_logConcave hf).nonneg
        (hQ.rotateDensity_logConcave hf).mass (hQ.rotateDensity_logConcave hf).upper
        (hQ.rotateDensity_logConcave hf).concave (half_pos htpos)
    have hslice_ne : {z : Vec j | t / 2 ≤ g (y, z)}.Nonempty := by
      have hlt : t / 2 < shadowProfile g y := lt_of_lt_of_le (half_lt_self htpos) hy
      obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup hlt
      exact ⟨z, hz.le⟩
    have hcont_j : Continuous (fun z : Vec j => coordJoin y z) := by
      refine continuous_pi fun i => Fin.addCases (fun _ => ?_) (fun b => ?_) i
      · simp only [coordJoin, Fin.append_left]; exact continuous_const
      · simp only [coordJoin, Fin.append_right]; exact continuous_apply b
    have hu_y : UpperSemicontinuous (fun z : Vec j => g (y, z)) :=
      fun z c hc => hcont_j.continuousAt.eventually ((hQ.rotateDensity_logConcave hf).upper _ c hc)
    have hslice_comp : IsCompact {z : Vec j | t / 2 ≤ g (y, z)} := by
      have hbd : Bornology.IsBounded {z : Vec j | t / 2 ≤ g (y, z)} := by
        obtain ⟨R, hR⟩ := hcomp_half.isBounded.exists_norm_le
        refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, fun z hz => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := hR _ hz
        rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h1)]
        intro b
        have hb' := norm_le_pi_norm (coordJoin y z) (Fin.natAdd d b)
        simpa only [coordJoin, Fin.append_right] using hb'.trans h1
      exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hu_y.isClosed_preimage _, hbd⟩
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := UpperSemicontinuousOn.exists_isMaxOn hslice_ne hslice_comp
      (hu_y.upperSemicontinuousOn _)
    have hmax_all : ∀ z : Vec j, g (y, z) ≤ g (y, z₀) := fun z => by
      rcases le_total (t / 2) (g (y, z)) with hz | hz
      · exact hz₀_max hz
      · exact hz.trans hz₀_mem
    exact ⟨z₀, hy.trans (ciSup_le hmax_all)⟩

/-- Layer-cake bound for `projVol` using the rotated shadow profile hypothesis `hprof`. -/
theorem lintegral_projVol_le {n j : ℕ} (hj : j ≤ n) {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k)
    (v : Fin j → Vec n) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (projVol hj {x : Vec n | t ≤ f x} v)) ≤
      ENNReal.ofReal (if j = 0 then 1 else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ j) := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl]
    have heq : ∀ t > (0 : ℝ),
        ENNReal.ofReal (projVol (Nat.zero_le n) {x : Vec n | t ≤ f x} v) =
          volume {x : Vec n | t ≤ f x} := fun t ht => by
      rw [projVol_zero, Measure.real, ENNReal.ofReal_toReal
        (LogConcaveEntropy278.compact_superlevel hf.logLaw.nonneg hf.logLaw.mass
          hf.logLaw.upper hf.logLaw.concave ht).measure_lt_top.ne]
    rw [setLIntegral_congr_fun measurableSet_Ioi heq,
      ← lintegral_eq_lintegral_meas_le volume (.of_forall hf.logLaw.nonneg)
        hf.logLaw.law.integrable.aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hf.logLaw.law.integrable (.of_forall hf.logLaw.nonneg),
      hf.logLaw.mass]
  · rw [if_neg hj0]
    by_cases hv : LinearIndependent ℝ v
    · obtain ⟨d, hd⟩ : ∃ d, d + j = n := ⟨n - j, Nat.sub_add_cancel hj⟩
      subst hd
      obtain ⟨Q, hQ, hker⟩ := exists_orth_last_span hv
      have h1 : ∀ t > (0 : ℝ),
          ENNReal.ofReal (projVol (Nat.le_add_left j d) {x | t ≤ f x} v) =
            volume (projSet Q {x | t ≤ f x}) := fun t ht => by
        rw [projVol_eq_volume_real_projSet _ hv hQ hker, Measure.real, ENNReal.ofReal_toReal]
        have hcomp := LogConcaveEntropy278.compact_superlevel hf.logLaw.nonneg hf.logLaw.mass
          hf.logLaw.upper hf.logLaw.concave ht
        exact (projSet_compact Q hcomp).measure_lt_top.ne
      rw [setLIntegral_congr_fun measurableSet_Ioi h1, layer_cake_projSet hf.logLaw hQ]
      exact ENNReal.ofReal_le_ofReal (hprof d j (Nat.pos_of_ne_zero hj0) f hf Q hQ)
    · have h0 : ∀ t > (0 : ℝ),
          ENNReal.ofReal (projVol hj {x | t ≤ f x} v) = 0 := fun t _ => by
        unfold projVol; rw [dif_neg hv, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]
      exact bot_le

/-- Spectral diagonalization helper: for any `Γ : Matrix (Fin n) (Fin n) ℝ` with `Γ.PosDef`,
there is an orthogonal `U` and strictly positive `lam : Fin n → ℝ` such that
`Uᵀ * Γ * U = Matrix.diagonal lam`. -/
theorem posDef_spectral_diag {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      IsOrthogonalMatrix U ∧ (∀ i, 0 < lam i) ∧
      U.transpose * Γ * U = Matrix.diagonal lam ∧
      U.transpose * Γ⁻¹ * U = Matrix.diagonal (fun i => (lam i)⁻¹) ∧
      Γ.trace = ∑ i : Fin n, lam i := by
  have hH : Γ.IsHermitian := hΓ.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hH.eigenvalues
  have hU : IsOrthogonalMatrix U := by
    change U.transpose * U = 1
    have hstar : star U = U.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U
    rw [← hstar]
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hdiag : U.transpose * Γ * U = Matrix.diagonal lam := by
    have hspec := hH.spectral_theorem
    have hstar : star U = U.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U
    have hΓeq : Γ = U * Matrix.diagonal lam * U.transpose := by
      have h1 := hspec
      rw [Unitary.conjStarAlgAut_apply] at h1
      have h2 : (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℝ) = lam := rfl
      rw [h2] at h1
      simpa only [U, hstar] using h1
    rw [hΓeq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  have hlam_pos : ∀ i, 0 < lam i := fun i => by
    have hev : U.mulVec (Pi.single i (1 : ℝ)) ≠ 0 := by
      intro h0
      have h1 := congrArg U.transpose.mulVec h0
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have hi1 : (1 : ℝ) = 0 := by simpa using congrFun h1 i
      exact one_ne_zero hi1
    have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hΓ).2 hev
    have heq : star (U.mulVec (Pi.single i (1 : ℝ))) ⬝ᵥ (Γ.mulVec (U.mulVec (Pi.single i (1 : ℝ)))) = lam i := by
      rw [star_trivial]
      change dot (U.mulVec (Pi.single i (1 : ℝ))) (Γ.mulVec (U.mulVec (Pi.single i (1 : ℝ)))) = lam i
      rw [dot_mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag, dot]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.mulVec_diagonal]
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [heq] at hq
  have hinv : U.transpose * Γ⁻¹ * U = Matrix.diagonal (fun i => (lam i)⁻¹) := by
    have hΓeq : Γ = U * Matrix.diagonal lam * U.transpose := by
      rw [← hdiag, Matrix.mul_assoc, Matrix.mul_assoc, hU.mul_transpose, Matrix.mul_one,
        ← Matrix.mul_assoc, hU.mul_transpose, Matrix.one_mul]
    have hD_inv : (Matrix.diagonal lam) * (Matrix.diagonal (fun i => (lam i)⁻¹)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [(hlam_pos i).ne']
      · simp [hij]
    have hΓ_inv : Γ * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * U.transpose) = 1 := by
      rw [hΓeq]
      calc U * Matrix.diagonal lam * U.transpose * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * U.transpose)
          = U * Matrix.diagonal lam * (U.transpose * U) * Matrix.diagonal (fun i => (lam i)⁻¹) * U.transpose := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * U.transpose := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * U.transpose := by rw [hD_inv, Matrix.mul_one]
        _ = 1 := hU.mul_transpose
    have hΓinv_eq : Γ⁻¹ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * U.transpose :=
      Matrix.inv_eq_right_inv hΓ_inv
    rw [hΓinv_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  have htr : Γ.trace = ∑ i : Fin n, lam i := by
    have h1 : (U.transpose * Γ * U).trace = Γ.trace := by
      rw [Matrix.trace_mul_cycle, hU.mul_transpose, Matrix.one_mul]
    rw [← h1, hdiag, Matrix.trace_diagonal]
  exact ⟨U, lam, hU, hlam_pos, hdiag, hinv, htr⟩

/-- `envelopeQ f Γ` is lower semicontinuous (hence Borel measurable) and unconditionally
integrable whenever `f` is a `LogConcaveDensity` and `Γ.PosDef`. -/
theorem measurable_envelopeQ {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    Measurable (envelopeQ f Γ) := by
  obtain ⟨_, _, hM⟩ := hf.mode
  have hΓinv : Γ⁻¹.PosDef := hΓ.inv
  have hq_nn : ∀ z : Vec n, 0 ≤ quadForm Γ⁻¹ z := fun z => by
    simpa [quadForm, dot, dotProduct] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓinv.posSemidef).2 z
  have hbdd : ∀ y : Vec n, BddAbove (Set.range fun x : Vec n =>
      f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)) := fun y =>
    ⟨_, Set.forall_mem_range.mpr fun x => by
      have hexp : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [hq_nn (y - x)])
      calc f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ f x * 1 :=
            mul_le_mul_of_nonneg_left hexp (hf.nonneg x)
        _ ≤ _ := by rw [mul_one]; exact hM x⟩
  have hlsc : LowerSemicontinuous (envelopeQ f Γ) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro c
    change IsOpen {y : Vec n | c < envelopeQ f Γ y}
    have heq : {y : Vec n | c < envelopeQ f Γ y} =
        ⋃ x : Vec n, {y : Vec n | c < f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, envelopeQ]
      exact ⟨exists_lt_of_lt_ciSup, fun ⟨x, hx⟩ => lt_of_lt_of_le hx (le_ciSup (hbdd y) x)⟩
    rw [heq]
    refine isOpen_iUnion fun x => ?_
    have hcont : Continuous (fun y : Vec n => f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)) := by
      have hq : Continuous (fun y : Vec n => quadForm Γ⁻¹ (y - x)) := by
        simp only [quadForm, dot]
        have hL : Continuous Γ⁻¹.mulVec := Γ⁻¹.mulVecLin.continuous_of_finiteDimensional
        fun_prop
      exact continuous_const.mul (Real.continuous_exp.comp (hq.neg.div_const 4))
    exact isOpen_lt continuous_const hcont
  exact hlsc.measurable

/-- Unconditional integrability of `envelopeQ f Γ` for any `LogConcaveDensity f` and `Γ.PosDef`. -/
theorem integrable_envelopeQ {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    Integrable (envelopeQ f Γ) volume := by
  obtain ⟨A, c, hA, hc, hdec⟩ := hf.exp_decay
  obtain ⟨U, lam, hU, hlam_pos, _, hinv, _⟩ := posDef_spectral_diag hΓ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Integrable.of_finite
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
    have hlmax_pos : 0 < lmax :=
      lt_of_lt_of_le (hlam_pos ⟨0, hn⟩) (Finset.le_sup' lam (Finset.mem_univ _))
    have hquad_ge : ∀ z : Vec n, lmax⁻¹ * euclidNormSq z ≤ quadForm Γ⁻¹ z := fun z => by
      let w := U.transpose.mulVec z
      have hzw : z = U.mulVec w := by
        dsimp only [w]; rw [Matrix.mulVec_mulVec, hU.mul_transpose, Matrix.one_mulVec]
      have hq_eq : quadForm Γ⁻¹ z = ∑ i : Fin n, (lam i)⁻¹ * (w i) ^ 2 := by
        rw [hzw, quadForm, dot_mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv]
        simp only [dot, Matrix.mulVec_diagonal, sq]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hn_eq : euclidNormSq z = euclidNormSq w := by
        rw [hzw, hU.euclidNormSq_mulVec]
      rw [hq_eq, hn_eq, euclidNormSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hle : lam i ≤ lmax := Finset.le_sup' lam (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (hlam_pos i) hle) (sq_nonneg _)
    have hnorm_le_sq : ∀ z : Vec n, ‖z‖ ^ 2 ≤ euclidNormSq z := fun z => by
      have hle : ∀ i : Fin n, |z i| ^ 2 ≤ euclidNormSq z := fun i => by
        rw [sq_abs]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖z i‖)
      have hpi : ‖z‖ = |z i₀| := by
        rw [Pi.norm_def]
        have hsup : Finset.univ.sup (fun i => ‖z i‖₊) = ‖z i₀‖₊ := by
          apply le_antisymm
          · exact Finset.sup_le fun i _ => by
              change ‖z i‖ ≤ ‖z i₀‖
              rw [← hi₀]; exact Finset.le_sup' (fun j => ‖z j‖) (Finset.mem_univ i)
          · exact Finset.le_sup (f := fun i => ‖z i‖₊) (Finset.mem_univ i₀)
        rw [hsup]; simp [Real.norm_eq_abs]
      rw [hpi]; exact hle i₀
    let α : ℝ := min (c / 2) (lmax⁻¹ / 16)
    have hα_pos : 0 < α := lt_min (by positivity) (div_pos (inv_pos.mpr hlmax_pos) (by norm_num))
    let B : ℝ := A + A * Real.exp (lmax⁻¹ / 16)
    have hB_pos : 0 < B := add_pos hA (mul_pos hA (Real.exp_pos _))
    have hdom : ∀ y : Vec n, envelopeQ f Γ y ≤
        B * ∏ i : Fin n, Real.exp (-(α / (n : ℝ)) * |y i|) := by
      intro y
      have hq_nn : ∀ z : Vec n, 0 ≤ quadForm Γ⁻¹ z := fun z =>
        le_trans (mul_nonneg (inv_nonneg.mpr hlmax_pos.le) (euclidNormSq_nonneg z)) (hquad_ge z)
      have hpoint : ∀ x : Vec n, f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤
          B * Real.exp (-α * ‖y‖) := fun x => by
        by_cases hx : ‖y‖ / 2 ≤ ‖x‖
        · have hexp1 : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [hq_nn (y - x)])
          have hfx := hdec x
          have h1 : -c * ‖x‖ ≤ -α * ‖y‖ := by
            have hα1 : α ≤ c / 2 := min_le_left _ _
            nlinarith [norm_nonneg y]
          calc f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)
              ≤ f x * 1 := mul_le_mul_of_nonneg_left hexp1 (hf.nonneg x)
            _ = f x := mul_one _
            _ ≤ A * Real.exp (-c * ‖x‖) := hfx
            _ ≤ A * Real.exp (-α * ‖y‖) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hA.le
            _ ≤ B * Real.exp (-α * ‖y‖) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                dsimp only [B]; linarith [mul_nonneg hA.le (Real.exp_pos (lmax⁻¹ / 16)).le]
        · push Not at hx
          have hyx : ‖y‖ / 2 ≤ ‖y - x‖ := by
            have := norm_add_le (y - x) x
            rw [sub_add_cancel] at this
            linarith
          have hfx : f x ≤ A := by
            have h1 := hdec x
            have h2 : Real.exp (-c * ‖x‖) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg x])
            calc f x ≤ A * Real.exp (-c * ‖x‖) := h1
              _ ≤ A * 1 := mul_le_mul_of_nonneg_left h2 hA.le
              _ = A := mul_one _
          have hq : lmax⁻¹ / 16 * ‖y‖ ^ 2 ≤ quadForm Γ⁻¹ (y - x) / 4 := by
            have h1 := hquad_ge (y - x)
            have h2 := hnorm_le_sq (y - x)
            have h3 : (‖y‖ / 2) ^ 2 ≤ ‖y - x‖ ^ 2 := by nlinarith [norm_nonneg y, norm_nonneg (y - x)]
            have h4 : lmax⁻¹ * (‖y‖ / 2) ^ 2 ≤ quadForm Γ⁻¹ (y - x) :=
              le_trans (mul_le_mul_of_nonneg_left (h3.trans h2) (inv_nonneg.mpr hlmax_pos.le)) h1
            linarith
          have hα2 : α ≤ lmax⁻¹ / 16 := min_le_right _ _
          have hexp_le : -(quadForm Γ⁻¹ (y - x)) / 4 ≤ lmax⁻¹ / 16 - α * ‖y‖ := by
            have hsq1 : ‖y‖ ≤ ‖y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖y‖ - 1)]
            nlinarith [norm_nonneg y]
          calc f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)
              ≤ A * Real.exp (lmax⁻¹ / 16 - α * ‖y‖) :=
                mul_le_mul hfx (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le hA.le
            _ = (A * Real.exp (lmax⁻¹ / 16)) * Real.exp (-α * ‖y‖) := by
                rw [show lmax⁻¹ / 16 - α * ‖y‖ = lmax⁻¹ / 16 + (-α * ‖y‖) by ring, Real.exp_add,
                  mul_assoc]
            _ ≤ B * Real.exp (-α * ‖y‖) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                dsimp only [B]; linarith
      have hsup_le : envelopeQ f Γ y ≤ B * Real.exp (-α * ‖y‖) := ciSup_le hpoint
      refine hsup_le.trans (mul_le_mul_of_nonneg_left ?_ hB_pos.le)
      rw [← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      have hsum_le : (∑ i : Fin n, |y i|) ≤ (n : ℝ) * ‖y‖ := by
        calc (∑ i : Fin n, |y i|) ≤ ∑ _i : Fin n, ‖y‖ :=
              Finset.sum_le_sum fun i _ => by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
          _ = (n : ℝ) * ‖y‖ := by simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hdiv : (∑ i : Fin n, |y i|) / (n : ℝ) ≤ ‖y‖ := (div_le_iff₀ hn_pos).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv hα_pos.le
      have heq : -(α / (n : ℝ)) * ∑ i : Fin n, |y i| = -(α * ((∑ i : Fin n, |y i|) / (n : ℝ))) := by ring
      linarith
    have hint_prod : Integrable (fun y : Vec n =>
        B * ∏ i : Fin n, Real.exp (-(α / (n : ℝ)) * |y i|)) volume :=
      (Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) =>
        Real.exp (-(α / (n : ℝ)) * |t|)) (fun _ => integrable_exp_neg_abs (div_pos hα_pos (Nat.cast_pos.mpr hn)))).const_mul B
    refine hint_prod.mono' (measurable_envelopeQ hf hΓ).aestronglyMeasurable (.of_forall fun y => ?_)
    have hnn : 0 ≤ envelopeQ f Γ y := by
      have h0 : 0 ≤ f y * Real.exp (-(quadForm Γ⁻¹ (y - y)) / 4) :=
        mul_nonneg (hf.nonneg y) (Real.exp_pos _).le
      obtain ⟨_, _, hM⟩ := hf.mode
      have hq_nn : ∀ z : Vec n, 0 ≤ quadForm Γ⁻¹ z := fun z =>
        le_trans (mul_nonneg (inv_nonneg.mpr hlmax_pos.le) (euclidNormSq_nonneg z)) (hquad_ge z)
      have hbdd : BddAbove (Set.range fun x : Vec n =>
          f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)) :=
        ⟨_, Set.forall_mem_range.mpr fun x => by
          have hexp : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [hq_nn (y - x)])
          exact (mul_le_mul_of_nonneg_left hexp (hf.nonneg x)).trans (by rw [mul_one]; exact hM x)⟩
      exact h0.trans (le_ciSup hbdd y)
    rw [Real.norm_of_nonneg hnn]
    exact hdom y

/-- Every point `y` satisfies `f y ≤ envelopeQ f Γ y`, so `1 ≤ ∫ y, envelopeQ f Γ y`. -/
theorem one_le_integral_envelopeQ {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    1 ≤ ∫ y : Vec n, envelopeQ f Γ y := by
  obtain ⟨_, _, hM⟩ := hf.mode
  have hΓinv := hΓ.inv
  have hq_nn : ∀ z : Vec n, 0 ≤ quadForm Γ⁻¹ z := fun z => by
    simpa [quadForm, dot, dotProduct] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓinv.posSemidef).2 z
  have hle : ∀ y : Vec n, f y ≤ envelopeQ f Γ y := fun y => by
    have hbdd : BddAbove (Set.range fun x : Vec n =>
        f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)) :=
      ⟨_, Set.forall_mem_range.mpr fun x => by
        have hexp : Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hq_nn (y - x)])
        exact (mul_le_mul_of_nonneg_left hexp (hf.nonneg x)).trans (by rw [mul_one]; exact hM x)⟩
    have h0 : f y * Real.exp (-(quadForm Γ⁻¹ (y - y)) / 4) = f y := by
      simp [quadForm, dot]
    rw [← h0]
    exact le_ciSup hbdd y
  rw [← hf.mass]
  exact integral_mono hf.law.integrable (integrable_envelopeQ hf hΓ) hle

/-- Moment bound for the Rayleigh radial variable `R` with density `(r / 2) exp(-r² / 4)` on `(0, ∞)`:
`∫_{r > 0} r^j * (r / 2) exp(-r² / 4) dr ≤ (4 √j)^j` (for `j ≥ 1`, and `= 1` for `j = 0`). -/
theorem rayleigh_moment_le (j : ℕ) :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ j * (r / 2 * Real.exp (-(r ^ 2) / 4)))) ≤
      ENNReal.ofReal (if j = 0 then 1 else (4 * Real.sqrt (j : ℝ)) ^ j) := by
  -- First compute `∫_{r > 0} (r / 2) exp(-a * r²) dr = (4 a)⁻¹` for `a > 0`:
  have hbase : ∀ a : ℝ, 0 < a →
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r / 2 * Real.exp (-a * r ^ 2))) =
        ENNReal.ofReal (1 / (4 * a)) := by
    intro a ha
    have hderiv : ∀ r : ℝ, HasDerivAt (fun x : ℝ => -(1 / (4 * a)) * Real.exp (-a * x ^ 2))
        (r / 2 * Real.exp (-a * r ^ 2)) r := fun r => by
      have h1 : HasDerivAt (fun x : ℝ => -a * x ^ 2) (-a * (2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).const_mul (-a)
      have h2 := (h1.exp).const_mul (-(1 / (4 * a)))
      convert h2 using 1
      field_simp [ha.ne']
      ring
    have htend : Tendsto (fun x : ℝ => -(1 / (4 * a)) * Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => -a * x ^ 2) atTop atBot := by
        have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) hsq
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa using h2.const_mul (-(1 / (4 * a)))
    have hint : IntegrableOn (fun r : ℝ => r / 2 * Real.exp (-a * r ^ 2)) (Set.Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
        (fun r _ => hderiv r) (fun r hr => mul_nonneg (div_nonneg hr.out.le (by norm_num)) (Real.exp_pos _).le) htend
    have hval := integral_Ioi_of_hasDerivAt_of_nonneg
      (hderiv 0).continuousAt.continuousWithinAt
      (fun r _ => hderiv r) (fun r hr => mul_nonneg (div_nonneg hr.out.le (by norm_num)) (Real.exp_pos _).le) htend
    have hnn : ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ r / 2 * Real.exp (-a * r ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (div_nonneg hr.le (by norm_num)) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]
    simp
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl]
    have h := hbase (1 / 4) (by norm_num)
    have heq : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 0 * (r / 2 * Real.exp (-(r ^ 2) / 4)))) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r / 2 * Real.exp (-(1 / 4) * r ^ 2)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      rw [pow_zero, one_mul]; congr 3; ring
    rw [heq, h]
    norm_num
  · rw [if_neg hj0]
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
    -- Pointwise bound: `r^j * exp(-r²/8) ≤ (2 √j)^j` for all `r ≥ 0`:
    have hpt : ∀ r > (0 : ℝ),
        r ^ j * (r / 2 * Real.exp (-(r ^ 2) / 4)) ≤
          (2 * Real.sqrt (j : ℝ)) ^ j * (r / 2 * Real.exp (-(1 / 8) * r ^ 2)) := by
      intro r hr
      have h1 : r ^ 2 / (4 * (j : ℝ)) ≤ Real.exp (r ^ 2 / (4 * (j : ℝ))) :=
        le_trans (by linarith) (Real.add_one_le_exp (r ^ 2 / (4 * (j : ℝ))))
      have h2 : r ^ 2 * Real.exp (-(r ^ 2 / (4 * (j : ℝ)))) ≤ 4 * (j : ℝ) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (j : ℝ))).mp h1
        linarith
      have h3 : (r ^ 2 * Real.exp (-(r ^ 2 / (4 * (j : ℝ))))) ^ j ≤ (4 * (j : ℝ)) ^ j :=
        pow_le_pow_left₀ (by positivity) h2 j
      rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul] at h3
      have hexp_simp : (j : ℝ) * -(r ^ 2 / (4 * (j : ℝ))) = -(r ^ 2) / 4 := by
        field_simp [hj_pos.ne']
      rw [hexp_simp] at h3
      have h4 : (r ^ j * Real.exp (-(r ^ 2) / 8)) ^ 2 ≤ ((2 * Real.sqrt (j : ℝ)) ^ j) ^ 2 := by
        have hl : (r ^ j * Real.exp (-(r ^ 2) / 8)) ^ 2 = r ^ (2 * j) * Real.exp (-(r ^ 2) / 4) := by
          rw [mul_pow, ← pow_mul, mul_comm j 2, ← Real.exp_nat_mul]
          congr 2; push_cast; ring
        have hr' : ((2 * Real.sqrt (j : ℝ)) ^ j) ^ 2 = (4 * (j : ℝ)) ^ j := by
          rw [← pow_mul, mul_comm j 2, pow_mul, mul_pow, Real.sq_sqrt hj_pos.le]
          norm_num
        rw [hl, hr']
        exact h3
      have h5 : r ^ j * Real.exp (-(r ^ 2) / 8) ≤ (2 * Real.sqrt (j : ℝ)) ^ j := by
        nlinarith [sq_nonneg (r ^ j * Real.exp (-(r ^ 2) / 8) - (2 * Real.sqrt (j : ℝ)) ^ j),
          show 0 ≤ r ^ j * Real.exp (-(r ^ 2) / 8) by positivity,
          show 0 ≤ (2 * Real.sqrt (j : ℝ)) ^ j by positivity]
      have hsplit : r ^ j * (r / 2 * Real.exp (-(r ^ 2) / 4)) =
          (r ^ j * Real.exp (-(r ^ 2) / 8)) * (r / 2 * Real.exp (-(1 / 8) * r ^ 2)) := by
        have : -(r ^ 2) / 4 = -(r ^ 2) / 8 + -(1 / 8) * r ^ 2 := by ring
        rw [this, Real.exp_add]; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right h5 (by positivity)
    calc (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ j * (r / 2 * Real.exp (-(r ^ 2) / 4))))
        ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((2 * Real.sqrt (j : ℝ)) ^ j) *
              ENNReal.ofReal (r / 2 * Real.exp (-(1 / 8) * r ^ 2)) := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun r hr => ?_)
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt r hr)
      _ = ENNReal.ofReal ((2 * Real.sqrt (j : ℝ)) ^ j) *
            ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r / 2 * Real.exp (-(1 / 8) * r ^ 2)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((2 * Real.sqrt (j : ℝ)) ^ j) * ENNReal.ofReal 2 := by
          rw [hbase (1 / 8) (by norm_num)]
          norm_num
      _ = ENNReal.ofReal ((2 * Real.sqrt (j : ℝ)) ^ j * 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((4 * Real.sqrt (j : ℝ)) ^ j) := by
          apply ENNReal.ofReal_le_ofReal
          have h2le : (2 : ℝ) ≤ 2 ^ j := by
            have := Nat.one_le_iff_ne_zero.mpr hj0
            calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) this
          calc (2 * Real.sqrt (j : ℝ)) ^ j * 2
              ≤ (2 * Real.sqrt (j : ℝ)) ^ j * 2 ^ j :=
                mul_le_mul_of_nonneg_left h2le (by positivity)
            _ = (4 * Real.sqrt (j : ℝ)) ^ j := by
                rw [← mul_pow]; congr 1; ring

/-- **Equation `(6.4)` (`eq_noise_det_of_profile`)**:
From the rotated shadow profile bound `hprof` with constant `C₀ > 0`, there is an explicit
universal constant `C₂ = 8 √3 C₀ > 0` such that for all `n ≥ 1`, isotropic log-concave `f`,
positive definite `Γ`, and `s > 0`,
`∫ Q_Γ(y) dy ≤ √(e^s det(I + (C₂² n / s) Γ))`. -/
theorem eq_noise_det_of_profile {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef →
        ∀ (s : ℝ), 0 < s →
          (∫ y : Vec n, envelopeQ f Γ y) ≤
            Real.sqrt (Real.exp s * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det) := by
  let C₂ : ℝ := 8 * Real.sqrt 3 * C₀
  refine ⟨C₂, by positivity, fun n hn f hf Γ hΓ s hs => ?_⟩
  -- Step 1: Diagonalize `Γ` via orthogonal `U`: `Uᵀ Γ U = diag lam`, `lam i > 0`.
  obtain ⟨U, lam, hU, hlam_pos, hdiag, hinv, _⟩ := posDef_spectral_diag hΓ
  let g : Vec n → ℝ := rotateDensity U.transpose f
  have hg_iso : IsotropicLogConcave g := hU.transpose.rotateDensity_isotropic hf
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  have hD_pd : D.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; by_cases h : i = j <;> simp [D, h, Ne.symm], fun x hx => ?_⟩
    have hne : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨i, hi⟩ := hne
    simp only [D, star_trivial, dotProduct, Matrix.mulVec_diagonal]
    calc (0 : ℝ) < x i * (lam i * x i) := by
          have : x i * (lam i * x i) = lam i * (x i) ^ 2 := by ring
          rw [this]; exact mul_pos (hlam_pos i) (sq_pos_of_ne_zero hi)
      _ ≤ ∑ j : Fin n, x j * (lam j * x j) :=
          Finset.single_le_sum (f := fun j => x j * (lam j * x j)) (fun j _ => by
            have : x j * (lam j * x j) = lam j * (x j) ^ 2 := by ring
            rw [this]; exact mul_nonneg (hlam_pos j).le (sq_nonneg _)) (Finset.mem_univ i)
  have hD_inv : D⁻¹ = Matrix.diagonal (fun i => (lam i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, (hlam_pos i).ne']
    · simp [D, hij]
  -- Change variables `y = U u` in `∫ envelopeQ f Γ y`:
  have hint_eq : (∫ y : Vec n, envelopeQ f Γ y) = ∫ u : Vec n, envelopeQ g D u := by
    have htr := LogConcaveEntropy278.Affine.integral_transform hU.transpose.toLinearEquiv 0
      (envelopeQ f Γ)
    rw [← htr]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [LogConcaveEntropy278.Affine.transform, sub_zero,
      ← LogConcaveEntropy278.Affine.mat_det, hU.transpose.mat_toLinearEquiv, hU.transpose.abs_det,
      div_one]
    have hsymm : hU.transpose.toLinearEquiv.symm u = U.mulVec u := by
      change U.transpose.transpose.mulVec u = U.mulVec u
      rw [Matrix.transpose_transpose]
    rw [hsymm]
    simp only [envelopeQ]
    have heq_range : (Set.range fun x : Vec n => f x * Real.exp (-(quadForm Γ⁻¹ (U.mulVec u - x)) / 4)) =
        Set.range fun v : Vec n => g v * Real.exp (-(quadForm D⁻¹ (u - v)) / 4) := by
      ext r
      simp only [Set.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨U.transpose.mulVec x, ?_⟩
        have hgv : g (U.transpose.mulVec x) = f x := by
          simp only [g, rotateDensity, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
            hU.mul_transpose, Matrix.one_mulVec]
        have hq : quadForm D⁻¹ (u - U.transpose.mulVec x) = quadForm Γ⁻¹ (U.mulVec u - x) := by
          have hsub : U.mulVec u - x = U.mulVec (u - U.transpose.mulVec x) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU.mul_transpose, Matrix.one_mulVec]
          rw [hsub, quadForm, quadForm, dot_mulVec_transpose, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, hinv, hD_inv]
        rw [hgv, hq]
      · rintro ⟨v, rfl⟩
        refine ⟨U.mulVec v, ?_⟩
        have hgv : g v = f (U.mulVec v) := by
          simp only [g, rotateDensity, Matrix.transpose_transpose]
        have hq : quadForm Γ⁻¹ (U.mulVec u - U.mulVec v) = quadForm D⁻¹ (u - v) := by
          rw [← Matrix.mulVec_sub, quadForm, quadForm, dot_mulVec_transpose, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, hinv, hD_inv]
        rw [hgv, hq]
    rw [iSup, iSup, heq_range]
  -- Also rewrite `det(1 + c • Γ) = ∏ i, (1 + c * lam i)`:
  have hdet_eq : ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det =
      ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i) := by
    have hconj : U.transpose * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ) * U =
        Matrix.diagonal (fun i => 1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul,
        hdiag]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hdet1 : (U.transpose * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ) * U).det =
        ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hsq : U.det * U.det = 1 := by simpa [sq] using hU.det_sq
      calc U.det * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det * U.det
          = (U.det * U.det) * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [← hdet1, hconj, Matrix.det_diagonal]
  rw [hint_eq, hdet_eq]
  -- Step 2: Layer-cake inequality `(6.2)` on `envelopeQ g D` via Rademacher zonotope `Z = radZonotope lam`!
  let Z : Set (Vec n) := radZonotope lam
  have hZ_comp : IsCompact Z := zonotope_compact _
  have hEZ : diagEllipsoid lam ⊆ Z := diagEllipsoid_subset_radZonotope (fun i => (hlam_pos i).le)
  let K : ℝ → Set (Vec n) := fun t => {x : Vec n | t ≤ g x}
  let Eset : Set (Vec n × ℝ × ℝ) :=
    {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 ∈ K p.2.1 + p.2.2 • Z}
  have hEset_meas : MeasurableSet Eset := by
    -- Express `Eset` as a countable union of compact sets `a = 1/(m+1) ≤ t ≤ M+1`, `1/(m+1) ≤ r ≤ m+1`:
    obtain ⟨_, _, hM⟩ := hg_iso.logLaw.mode
    have hU : Eset = ⋃ m : ℕ,
        {p : Vec n × ℝ × ℝ | ((m : ℝ) + 1)⁻¹ ≤ p.2.1 ∧ p.2.1 ≤ max (g 0) 0 + (m : ℝ) + 1 ∧
          ((m : ℝ) + 1)⁻¹ ≤ p.2.2 ∧ p.2.2 ≤ (m : ℝ) + 1 ∧ p.1 ∈ K p.2.1 + p.2.2 • Z} := by
      ext ⟨y, t, r⟩
      simp only [Eset, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨ht, hr, hmem⟩
        obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt ht
        obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt hr
        obtain ⟨m₃, hm₃⟩ := exists_nat_gt (max t r)
        let m := max m₁ (max m₂ m₃)
        refine ⟨m, ?_, ?_, ?_, ?_, hmem⟩
        · have hle : ((m : ℝ) + 1)⁻¹ ≤ 1 / ((m₁ : ℝ) + 1) := by
            rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)
          exact hle.trans hm₁.le
        · have ht_lt : t < (m : ℝ) := lt_of_le_of_lt (le_max_left t r)
            (lt_of_lt_of_le hm₃ (by exact_mod_cast le_trans (le_max_right m₂ m₃) (le_max_right m₁ _)))
          linarith [le_max_right (g 0) 0]
        · have hle : ((m : ℝ) + 1)⁻¹ ≤ 1 / ((m₂ : ℝ) + 1) := by
            rw [one_div]; exact inv_anti₀ (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_left _ _) (le_max_right _ _)) 1)
          exact hle.trans hm₂.le
        · have hr_lt : r < (m : ℝ) := lt_of_le_of_lt (le_max_right t r)
            (lt_of_lt_of_le hm₃ (by exact_mod_cast le_trans (le_max_right m₂ m₃) (le_max_right m₁ _)))
          linarith
      · rintro ⟨m, ht1, _, hr1, _, hmem⟩
        exact ⟨lt_of_lt_of_le (by positivity) ht1, lt_of_lt_of_le (by positivity) hr1, hmem⟩
    rw [hU]
    refine MeasurableSet.iUnion fun m => ?_
    let a : ℝ := ((m : ℝ) + 1)⁻¹
    let b : ℝ := max (g 0) 0 + (m : ℝ) + 1
    let R : ℝ := (m : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    have hKa_comp : IsCompact (K a) :=
      LogConcaveEntropy278.compact_superlevel hg_iso.logLaw.nonneg hg_iso.logLaw.mass
        hg_iso.logLaw.upper hg_iso.logLaw.concave ha_pos
    let S_box : Set ((Vec n × Vec n) × (ℝ × ℝ)) :=
      ((K a ×ˢ Z) ×ˢ (Set.Icc a b ×ˢ Set.Icc a R)) ∩
        {q : (Vec n × Vec n) × (ℝ × ℝ) | q.2.1 ≤ g q.1.1}
    have hS_closed : IsClosed {q : (Vec n × Vec n) × (ℝ × ℝ) | q.2.1 ≤ g q.1.1} := by
      rw [← isOpen_compl_iff]
      have hcompl : {q : (Vec n × Vec n) × (ℝ × ℝ) | q.2.1 ≤ g q.1.1}ᶜ =
          {q | g q.1.1 < q.2.1} := by ext q; simp
      rw [hcompl, isOpen_iff_mem_nhds]
      intro q hq
      have hq' : g q.1.1 < q.2.1 := hq
      have hmid : g q.1.1 < (g q.1.1 + q.2.1) / 2 := by linarith
      have hopen1 : ∀ᶠ x in 𝓝 q.1.1, g x < (g q.1.1 + q.2.1) / 2 :=
        hg_iso.logLaw.upper q.1.1 _ hmid
      have hopen2 : ∀ᶠ t in 𝓝 q.2.1, (g q.1.1 + q.2.1) / 2 < t :=
        isOpen_Ioi.mem_nhds (by change (g q.1.1 + q.2.1) / 2 < q.2.1; linarith)
      have h1 : ∀ᶠ p : (Vec n × Vec n) × (ℝ × ℝ) in 𝓝 q, g p.1.1 < (g q.1.1 + q.2.1) / 2 :=
        (continuous_fst.comp continuous_fst).continuousAt.eventually hopen1
      have h2 : ∀ᶠ p : (Vec n × Vec n) × (ℝ × ℝ) in 𝓝 q, (g q.1.1 + q.2.1) / 2 < p.2.1 :=
        (continuous_fst.comp continuous_snd).continuousAt.eventually hopen2
      filter_upwards [h1, h2] with p hp1 hp2
      exact lt_trans hp1 hp2
    have hS_comp : IsCompact S_box :=
      ((hKa_comp.prod hZ_comp).prod (isCompact_Icc.prod isCompact_Icc)).inter_right hS_closed
    let ψ : (Vec n × Vec n) × (ℝ × ℝ) → Vec n × ℝ × ℝ := fun q => (q.1.1 + q.2.2 • q.1.2, q.2.1, q.2.2)
    have hψ_cont : Continuous ψ :=
      Continuous.prodMk ((continuous_fst.comp continuous_fst).add
        ((continuous_snd.comp continuous_snd).smul (continuous_snd.comp continuous_fst)))
        (Continuous.prodMk (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
    have himg : ψ '' S_box =
        {p : Vec n × ℝ × ℝ | a ≤ p.2.1 ∧ p.2.1 ≤ b ∧ a ≤ p.2.2 ∧ p.2.2 ≤ R ∧ p.1 ∈ K p.2.1 + p.2.2 • Z} := by
      ext ⟨y, t, r⟩
      simp only [Set.mem_image, S_box, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_setOf_eq,
        ψ, Set.mem_add, Set.mem_smul_set, K]
      constructor
      · rintro ⟨⟨⟨x, z⟩, ⟨t', r'⟩⟩, ⟨⟨⟨_, hz⟩, ⟨ht', hr'⟩⟩, hgx⟩, hEq⟩
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg (fun p => p.2.1) hEq
        have h3 := congrArg (fun p => p.2.2) hEq
        subst h2; subst h3
        exact ⟨ht'.1, ht'.2, hr'.1, hr'.2, ⟨x, hgx, r' • z, ⟨z, hz, rfl⟩, h1⟩⟩
      · rintro ⟨ht1, ht2, hr1, hr2, ⟨x, hgx, _, ⟨z, hz, rfl⟩, hy⟩⟩
        exact ⟨⟨⟨x, z⟩, ⟨t, r⟩⟩, ⟨⟨⟨ht1.trans hgx, hz⟩, ⟨⟨ht1, ht2⟩, ⟨hr1, hr2⟩⟩⟩, hgx⟩,
          Prod.ext hy rfl⟩
    rw [← himg]
    exact (hS_comp.image hψ_cont).isClosed.measurableSet
  -- Pointwise layer-cake bound on `envelopeQ g D y`:
  have hpoint_layer : ∀ y : Vec n,
      ENNReal.ofReal (envelopeQ g D y) ≤
        ∫⁻ r in Set.Ioi (0 : ℝ),
          (∫⁻ t in Set.Ioi (0 : ℝ), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r)) *
            ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) := by
    intro y
    -- It suffices to show `ofReal (g x * exp(-quadForm D⁻¹ (y - x) / 4)) ≤ RHS` for every `x`:
    have hfor_x : ∀ x : Vec n,
        ENNReal.ofReal (g x * Real.exp (-(quadForm D⁻¹ (y - x)) / 4)) ≤
          ∫⁻ r in Set.Ioi (0 : ℝ),
            (∫⁻ t in Set.Ioi (0 : ℝ), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r)) *
              ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) := by
      intro x
      set r₀ : ℝ := Real.sqrt (quadForm D⁻¹ (y - x))
      have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
      have hr₀_sq : r₀ ^ 2 = quadForm D⁻¹ (y - x) := by
        refine Real.sq_sqrt ?_
        rw [hD_inv, quadForm, dot]
        refine Finset.sum_nonneg fun i _ => ?_
        simp only [Matrix.mulVec_diagonal]
        have : (y - x) i * ((lam i)⁻¹ * (y - x) i) = (lam i)⁻¹ * ((y - x) i) ^ 2 := by ring
        rw [this]
        exact mul_nonneg (inv_nonneg.mpr (hlam_pos i).le) (sq_nonneg _)
      -- Check `y - x ∈ r • Z` whenever `r > 0` and `r₀ ≤ r`:
      have hmem_E : ∀ r : ℝ, 0 < r → r₀ ≤ r → ∀ t : ℝ, 0 < t → t ≤ g x → (y, t, r) ∈ Eset := by
        intro r hr hrle t ht htg
        refine ⟨ht, hr, ?_⟩
        refine ⟨x, htg, y - x, ?_, by abel⟩
        refine Set.smul_set_mono hEZ ?_
        refine ⟨r⁻¹ • (y - x), ?_, by change r • (r⁻¹ • (y - x)) = y - x; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
        -- Show `r⁻¹ • (y - x) ∈ diagEllipsoid lam`:
        refine ⟨fun i => (r * Real.sqrt (lam i))⁻¹ * (y - x) i, ?_, fun i => ?_⟩
        · simp only [euclidNormSq]
          have hsum : (∑ i : Fin n, ((r * Real.sqrt (lam i))⁻¹ * (y - x) i) ^ 2) =
              r⁻¹ ^ 2 * quadForm D⁻¹ (y - x) := by
            rw [hD_inv, quadForm, dot, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.mulVec_diagonal, mul_pow, inv_pow, Real.sq_sqrt (hlam_pos i).le]
            ring
          rw [hsum, ← hr₀_sq, inv_pow, ← div_eq_inv_mul, div_le_one (sq_pos_of_pos hr)]
          exact pow_le_pow_left₀ hr₀_nn hrle 2
        · simp only [Pi.smul_apply, smul_eq_mul]
          have hsq := (Real.sqrt_pos.mpr (hlam_pos i)).ne'
          field_simp [hr.ne', hsq]
      -- Compute `∫_{r > r₀} (r/2) exp(-r²/4) dr = exp(-r₀²/4)`:
      have htail_r : (∫⁻ r in Set.Ioi r₀, ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4))) =
          ENNReal.ofReal (Real.exp (-(r₀ ^ 2) / 4)) := by
        have hderiv : ∀ r : ℝ, HasDerivAt (fun z : ℝ => -Real.exp (-(z ^ 2) / 4))
            (r / 2 * Real.exp (-(r ^ 2) / 4)) r := fun r => by
          have h1 : HasDerivAt (fun z : ℝ => -(z ^ 2) / 4) (-(2 * r) / 4) r := by
            have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
            exact (hsq.neg).div_const 4
          convert h1.exp.neg using 1
          ring
        have htend : Tendsto (fun z : ℝ => -Real.exp (-(z ^ 2) / 4)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun z : ℝ => -(z ^ 2) / 4) atTop atBot := by
            have hsq : Tendsto (fun z : ℝ => z ^ 2) atTop atTop :=
              tendsto_pow_atTop (by norm_num : 2 ≠ 0)
            have heq : (fun z : ℝ => -(z ^ 2) / 4) = fun z => (-(1 / 4 : ℝ)) * z ^ 2 := by
              funext z; ring
            rw [heq]
            exact Tendsto.const_mul_atTop_of_neg (by norm_num) hsq
          simpa using (Real.tendsto_exp_atBot.comp h1).neg
        have hint := integrableOn_Ioi_deriv_of_nonneg (a := r₀)
          (hderiv r₀).continuousAt.continuousWithinAt
          (fun r _ => hderiv r)
          (fun r hr => mul_nonneg (div_nonneg (hr₀_nn.trans hr.out.le) (by norm_num)) (Real.exp_pos _).le)
          htend
        have hval := integral_Ioi_of_hasDerivAt_of_nonneg (a := r₀)
          (hderiv r₀).continuousAt.continuousWithinAt
          (fun r _ => hderiv r)
          (fun r hr => mul_nonneg (div_nonneg (hr₀_nn.trans hr.out.le) (by norm_num)) (Real.exp_pos _).le)
          htend
        have hnn : ∀ᵐ r ∂volume.restrict (Set.Ioi r₀), 0 ≤ r / 2 * Real.exp (-(r ^ 2) / 4) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          exact mul_nonneg (div_nonneg (hr₀_nn.trans hr.le) (by norm_num)) (Real.exp_pos _).le
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]
        simp
      calc ENNReal.ofReal (g x * Real.exp (-(quadForm D⁻¹ (y - x)) / 4))
          = ENNReal.ofReal (g x) * ENNReal.ofReal (Real.exp (-(r₀ ^ 2) / 4)) := by
            rw [hr₀_sq, ENNReal.ofReal_mul (hg_iso.logLaw.nonneg x)]
        _ = ENNReal.ofReal (g x) * ∫⁻ r in Set.Ioi r₀, ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) := by
            rw [htail_r]
        _ = ∫⁻ r in Set.Ioi r₀, ENNReal.ofReal (g x) * ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ r in Set.Ioi r₀,
              (∫⁻ t in Set.Ioi (0 : ℝ), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r)) *
                ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) := by
            refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun r hr => ?_)
            gcongr
            have hrpos : 0 < r := lt_of_le_of_lt hr₀_nn hr
            calc ENNReal.ofReal (g x)
                = volume (Set.Ioc (0 : ℝ) (g x)) := by rw [Real.volume_Ioc, sub_zero]
              _ = ∫⁻ t in Set.Ioc (0 : ℝ) (g x), (1 : ℝ≥0∞) := by rw [setLIntegral_one]
              _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (g x), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r) := by
                  refine setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun t ht => ?_)
                  rw [Set.indicator_of_mem (hmem_E r hrpos hr.le t ht.1 ht.2)]
              _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r) :=
                  lintegral_mono_set Set.Ioc_subset_Ioi_self
        _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
              (∫⁻ t in Set.Ioi (0 : ℝ), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r)) *
                ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) :=
            lintegral_mono_set (Set.Ioi_subset_Ioi hr₀_nn)
    -- Take `⨆ x` on the LHS:
    rw [envelopeQ]
    -- `ENNReal.ofReal (⨆ x, F x) = ⨆ x, ENNReal.ofReal (F x)` (or `ENNReal.ofReal_le_iff_le_toReal`!):
    by_cases htop : (∫⁻ r in Set.Ioi (0 : ℝ),
        (∫⁻ t in Set.Ioi (0 : ℝ), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r)) *
          ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4))) = ⊤
    · rw [htop]; exact le_top
    · rw [ENNReal.ofReal_le_iff_le_toReal htop]
      refine ciSup_le fun x => ?_
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (hfor_x x)
  -- Step 3: Integrate over `y : Vec n` and swap integrals by Tonelli!
  have hmeas_ind : Measurable (fun p : Vec n × ℝ × ℝ => Eset.indicator (fun _ => (1 : ℝ≥0∞)) p) :=
    measurable_const.indicator hEset_meas
  have hmeas_inner : Measurable (fun p : Vec n × ℝ =>
      ∫⁻ t in Set.Ioi (0 : ℝ), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (p.1, t, p.2)) := by
    have hcomp : Measurable (fun q : (Vec n × ℝ) × ℝ =>
        Eset.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.1, q.2, q.1.2)) :=
      hmeas_ind.comp (Continuous.measurable (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk continuous_snd (continuous_snd.comp continuous_fst))))
    exact hcomp.lintegral_prod_right'
  have hnn_env : ∀ y : Vec n, 0 ≤ envelopeQ g D y := fun y => by
    obtain ⟨_, _, hM⟩ := hg_iso.logLaw.mode
    have hDinv_nn : ∀ z : Vec n, 0 ≤ quadForm D⁻¹ z := fun z => by
      rw [hD_inv, quadForm, dot]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [Matrix.mulVec_diagonal]
      have : z i * ((lam i)⁻¹ * z i) = (lam i)⁻¹ * (z i) ^ 2 := by ring
      rw [this]; exact mul_nonneg (inv_nonneg.mpr (hlam_pos i).le) (sq_nonneg _)
    have hbdd : BddAbove (Set.range fun x : Vec n => g x * Real.exp (-(quadForm D⁻¹ (y - x)) / 4)) :=
      ⟨_, Set.forall_mem_range.mpr fun x => by
        have hexp : Real.exp (-(quadForm D⁻¹ (y - x)) / 4) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hDinv_nn (y - x)])
        exact (mul_le_mul_of_nonneg_left hexp (hg_iso.logLaw.nonneg x)).trans (by rw [mul_one]; exact hM x)⟩
    have h0 : 0 ≤ g y * Real.exp (-(quadForm D⁻¹ (y - y)) / 4) :=
      mul_nonneg (hg_iso.logLaw.nonneg y) (Real.exp_pos _).le
    exact h0.trans (le_ciSup hbdd y)
  have htonelli : ENNReal.ofReal (∫ y : Vec n, envelopeQ g D y) ≤
      ∫⁻ r in Set.Ioi (0 : ℝ),
        (∫⁻ t in Set.Ioi (0 : ℝ), volume (K t + r • Z)) *
          ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_envelopeQ hg_iso.logLaw hD_pd)
      (.of_forall hnn_env)]
    calc (∫⁻ y : Vec n, ENNReal.ofReal (envelopeQ g D y))
        ≤ ∫⁻ y : Vec n, ∫⁻ r in Set.Ioi (0 : ℝ),
            (∫⁻ t in Set.Ioi (0 : ℝ), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r)) *
              ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) :=
          lintegral_mono hpoint_layer
      _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ y : Vec n,
            (∫⁻ t in Set.Ioi (0 : ℝ), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r)) *
              ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) := by
          refine lintegral_lintegral_swap ?_
          exact (hmeas_inner.mul (by fun_prop)).aemeasurable
      _ = ∫⁻ r in Set.Ioi (0 : ℝ),
            (∫⁻ y : Vec n, ∫⁻ t in Set.Ioi (0 : ℝ), Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r)) *
              ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
          exact lintegral_mul_const _ (hmeas_inner.comp (measurable_id.prodMk measurable_const))
      _ = ∫⁻ r in Set.Ioi (0 : ℝ),
            (∫⁻ t in Set.Ioi (0 : ℝ), volume (K t + r • Z)) *
              ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          congr 1
          have hswap2 : (∫⁻ y : Vec n, ∫⁻ t in Set.Ioi (0 : ℝ),
              Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r)) =
              ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y : Vec n,
                Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r) := by
            refine lintegral_lintegral_swap ?_
            exact (hmeas_ind.comp (Continuous.measurable (Continuous.prodMk continuous_fst
              (Continuous.prodMk continuous_snd continuous_const)))).aemeasurable
          rw [hswap2]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have hKt_comp : IsCompact (K t) :=
            LogConcaveEntropy278.compact_superlevel hg_iso.logLaw.nonneg hg_iso.logLaw.mass
              hg_iso.logLaw.upper hg_iso.logLaw.concave ht
          have hrZ_comp : IsCompact (r • Z) := hZ_comp.smul r
          have hmeas_sum : MeasurableSet (K t + r • Z) := (hKt_comp.add hrZ_comp).measurableSet
          have hind_eq : (fun y : Vec n => Eset.indicator (fun _ => (1 : ℝ≥0∞)) (y, t, r)) =
              (K t + r • Z).indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext y
            by_cases hy : y ∈ K t + r • Z
            · have hmem : (y, t, r) ∈ Eset := ⟨ht, hr, hy⟩
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
            · have hnot : (y, t, r) ∉ Eset := fun h => hy h.2.2
              rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
          rw [hind_eq, lintegral_indicator hmeas_sum, lintegral_const, one_mul,
            Measure.restrict_apply_univ]
  -- Step 4: Expand `volume (K t + r • Z)` via `volume_add_zonotope` (and integrate `t`, then `r`)!
  have hvol_expand : ∀ r > (0 : ℝ), ∀ t > (0 : ℝ),
      volume (K t + r • Z) =
        ∑ j : Fin (n + 1),
          ENNReal.ofReal ((2 * Real.sqrt 3 * r) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
            (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ)) *
            ∑ ε : Fin j → (Fin n → Bool),
              ENNReal.ofReal (parVol (fun l => radVec lam (ε l))) *
                ENNReal.ofReal (projVol (Nat.le_of_lt_succ j.isLt) (K t) (fun l => radVec lam (ε l))) := by
    intro r hr t ht
    have hKt_comp : IsCompact (K t) :=
      LogConcaveEntropy278.compact_superlevel hg_iso.logLaw.nonneg hg_iso.logLaw.mass
        hg_iso.logLaw.upper hg_iso.logLaw.concave ht
    have hKt_cvx : Convex ℝ (K t) := by
      intro x hx y hy a b ha hb hab
      have hx' : t ≤ g x := hx
      have hy' : t ≤ g y := hy
      have hx_pos : 0 < g x := lt_of_lt_of_le ht hx'
      have hy_pos : 0 < g y := lt_of_lt_of_le ht hy'
      have hpos : 0 < g (a • x + b • y) := hg_iso.logLaw.concave.1 hx_pos hy_pos ha hb hab
      have hlog := hg_iso.logLaw.concave.2 hx_pos hy_pos ha hb hab
      simp only [smul_eq_mul] at hlog
      have hlt1 : Real.log t ≤ Real.log (g x) := Real.log_le_log ht hx'
      have hlt2 : Real.log t ≤ Real.log (g y) := Real.log_le_log ht hy'
      have hcomb : Real.log t ≤ a * Real.log (g x) + b * Real.log (g y) := by
        have h1 := add_le_add (mul_le_mul_of_nonneg_left hlt1 ha) (mul_le_mul_of_nonneg_left hlt2 hb)
        rwa [← add_mul, hab, one_mul] at h1
      exact (Real.log_le_log_iff ht hpos).mp (hcomb.trans hlog)
    let c : ℝ := r * (Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹)
    have hc_pos : 0 < c := by positivity
    let w : Fin (2 ^ n) → Vec n := fun k => c • radVec lam (boolFunEquiv n k)
    have hrZ : r • Z = zonotope w := by
      ext x
      simp only [Set.mem_smul_set, Z, radZonotope, zonotope, Set.mem_setOf_eq, w, c]
      constructor
      · rintro ⟨z, ⟨t', ht', rfl⟩, rfl⟩
        refine ⟨t', ht', ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
      · rintro ⟨t', ht', rfl⟩
        refine ⟨∑ k, t' k • ((Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹) • radVec lam (boolFunEquiv n k)),
          ⟨t', ht', rfl⟩, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
    have hfin : volume (K t + r • Z) ≠ ⊤ := by
      rw [hrZ]; exact (hKt_comp.add (zonotope_compact w)).measure_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin, ← Measure.real, hrZ,
      volume_add_zonotope n (2 ^ n) hKt_comp hKt_cvx w]
    -- Rewrite the real sum to match the `ENNReal` sum!
    have hreal_eq : (∑ j : Fin (n + 1), (2 : ℝ) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
        ∑ a : Fin j → Fin (2 ^ n), parVol (w ∘ a) * projVol (Nat.le_of_lt_succ j.isLt) (K t) (w ∘ a)) =
        ∑ j : Fin (n + 1),
          ((2 * Real.sqrt 3 * r) ^ (j : ℕ) / (Nat.factorial j : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ)) *
            ∑ ε : Fin j → (Fin n → Bool),
              parVol (fun l => radVec lam (ε l)) *
                projVol (Nat.le_of_lt_succ j.isLt) (K t) (fun l => radVec lam (ε l)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : ∀ a : Fin j → Fin (2 ^ n),
          parVol (w ∘ a) * projVol (Nat.le_of_lt_succ j.isLt) (K t) (w ∘ a) =
            c ^ (j : ℕ) * (parVol (fun l => radVec lam (boolFunEquiv n (a l))) *
              projVol (Nat.le_of_lt_succ j.isLt) (K t) (fun l => radVec lam (boolFunEquiv n (a l)))) := by
        intro a
        have hpv : parVol (w ∘ a) = c ^ (j : ℕ) * parVol (fun l => radVec lam (boolFunEquiv n (a l))) := by
          have := parVol_smul c (fun l => radVec lam (boolFunEquiv n (a l)))
          rwa [abs_of_pos hc_pos] at this
        rw [hpv]
        have hproj : projVol (Nat.le_of_lt_succ j.isLt) (K t) (w ∘ a) =
            projVol (Nat.le_of_lt_succ j.isLt) (K t) (fun l => radVec lam (boolFunEquiv n (a l))) :=
          projVol_smul_pos (Nat.le_of_lt_succ j.isLt) (K t) hc_pos _
        rw [hproj]; ring
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      let e_pow : (Fin j → Fin (2 ^ n)) ≃ (Fin j → (Fin n → Bool)) :=
        Equiv.arrowCongr (Equiv.refl _) (boolFunEquiv n)
      rw [← Equiv.sum_comp e_pow.symm]
      have hsimp_sum : (∑ ε : Fin j → (Fin n → Bool),
          parVol (fun l => radVec lam (boolFunEquiv n (e_pow.symm ε l))) *
            projVol (Nat.le_of_lt_succ j.isLt) (K t) (fun l => radVec lam (boolFunEquiv n (e_pow.symm ε l)))) =
          ∑ ε : Fin j → (Fin n → Bool),
            parVol (fun l => radVec lam (ε l)) *
              projVol (Nat.le_of_lt_succ j.isLt) (K t) (fun l => radVec lam (ε l)) := by
        refine Finset.sum_congr rfl fun ε _ => ?_
        have heq : (fun l => radVec lam (boolFunEquiv n (e_pow.symm ε l))) = fun l => radVec lam (ε l) := by
          funext l; simp [e_pow]
        rw [heq]
      rw [hsimp_sum]
      dsimp only [c]
      rw [mul_pow, mul_pow]
      ring
    rw [hreal_eq, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (parVol_nonneg _) (projVol_nonneg _ _ _)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (parVol_nonneg _) (projVol_nonneg _ _ _))]
    congr 1
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [ENNReal.ofReal_mul (parVol_nonneg _)]
  -- Step 5: Integrate over `t`, apply `lintegral_projVol_le`, then integrate over `r` using `rayleigh_moment_le`!
  have h_t_int : ∀ r > (0 : ℝ),
      (∫⁻ t in Set.Ioi (0 : ℝ), volume (K t + r • Z)) ≤
        ∑ j : Fin (n + 1),
          ENNReal.ofReal ((2 * Real.sqrt 3 * r) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
            (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ)) *
            (∑ ε : Fin j → (Fin n → Bool), ENNReal.ofReal (parVol (fun l => radVec lam (ε l)))) *
            ENNReal.ofReal (if (j : ℕ) = 0 then 1 else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ)) := by
    intro r hr
    rw [setLIntegral_congr_fun measurableSet_Ioi (hvol_expand r hr)]
    have haemeas_proj : ∀ (j : Fin (n + 1)) (ε : Fin j → (Fin n → Bool)),
        AEMeasurable (fun t : ℝ =>
          ENNReal.ofReal (projVol (Nat.le_of_lt_succ j.isLt) (K t) (fun l => radVec lam (ε l))))
          (volume.restrict (Set.Ioi (0 : ℝ))) := fun j ε =>
      aemeasurable_projVol_superlevel (Nat.le_of_lt_succ j.isLt) hg_iso.logLaw _
    have hsum_j := lintegral_finsetSum' (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (s := (Finset.univ : Finset (Fin (n + 1))))
      (f := fun (j : Fin (n + 1)) (t : ℝ) =>
        ENNReal.ofReal ((2 * Real.sqrt 3 * r) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
          (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ)) *
          ∑ ε : Fin j → (Fin n → Bool),
            ENNReal.ofReal (parVol (fun l => radVec lam (ε l))) *
              ENNReal.ofReal (projVol (Nat.le_of_lt_succ j.isLt) (K t) (fun l => radVec lam (ε l))))
      (fun j _ => by
        have h1 : AEMeasurable (fun t : ℝ => ∑ ε : Fin j → (Fin n → Bool),
            ENNReal.ofReal (parVol (fun l => radVec lam (ε l))) *
              ENNReal.ofReal (projVol (Nat.le_of_lt_succ j.isLt) (K t) (fun l => radVec lam (ε l))))
            (volume.restrict (Set.Ioi (0 : ℝ))) :=
          Finset.aemeasurable_fun_sum _ fun ε _ => (haemeas_proj j ε).const_mul _
        exact h1.const_mul _)
    rw [hsum_j]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : AEMeasurable (fun t : ℝ => ∑ ε : Fin j → (Fin n → Bool),
        ENNReal.ofReal (parVol (fun l => radVec lam (ε l))) *
          ENNReal.ofReal (projVol (Nat.le_of_lt_succ j.isLt) (K t) (fun l => radVec lam (ε l))))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      Finset.aemeasurable_fun_sum _ fun ε _ => (haemeas_proj j ε).const_mul _
    rw [lintegral_const_mul'' _ h1,
      lintegral_finsetSum' _ fun ε _ => (haemeas_proj j ε).const_mul _]
    rw [mul_assoc (ENNReal.ofReal _), Finset.sum_mul]
    gcongr with ε
    rw [lintegral_const_mul'' _ (haemeas_proj j ε)]
    gcongr
    exact lintegral_projVol_le (Nat.le_of_lt_succ j.isLt) hg_iso hC₀ hprof _
  -- Now integrate over `r > 0`!
  have h_r_int : ENNReal.ofReal (∫ y : Vec n, envelopeQ g D y) ≤
      ∑ j : Fin (n + 1),
        ENNReal.ofReal ((2 * Real.sqrt 3) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
          (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
          (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) *
          (if (j : ℕ) = 0 then 1 else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ)) *
          (if (j : ℕ) = 0 then 1 else (4 * Real.sqrt (j : ℝ)) ^ (j : ℕ))) := by
    refine htonelli.trans ?_
    have hstep1 :
        (∫⁻ r in Set.Ioi (0 : ℝ),
          (∫⁻ t in Set.Ioi (0 : ℝ), volume (K t + r • Z)) *
            ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4))) ≤
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ∑ j : Fin (n + 1),
            ENNReal.ofReal ((2 * Real.sqrt 3) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
              (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
              (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) *
              (if (j : ℕ) = 0 then 1 else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ))) *
            ENNReal.ofReal (r ^ (j : ℕ) * (r / 2 * Real.exp (-(r ^ 2) / 4))) := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun r hr => ?_)
      calc (∫⁻ t in Set.Ioi (0 : ℝ), volume (K t + r • Z)) *
              ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4))
          ≤ (∑ j : Fin (n + 1),
              ENNReal.ofReal ((2 * Real.sqrt 3 * r) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
                (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ)) *
              (∑ ε : Fin j → (Fin n → Bool), ENNReal.ofReal (parVol (fun l => radVec lam (ε l)))) *
              ENNReal.ofReal (if (j : ℕ) = 0 then 1 else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ))) *
              ENNReal.ofReal (r / 2 * Real.exp (-(r ^ 2) / 4)) := by
            gcongr; exact h_t_int r hr
        _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsum_eq : (∑ ε : Fin j → (Fin n → Bool), ENNReal.ofReal (parVol (fun l => radVec lam (ε l)))) =
                ENNReal.ofReal (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) :=
              (ENNReal.ofReal_sum_of_nonneg fun _ _ => parVol_nonneg _).symm
            rw [hsum_eq]
            have hfac1 : 0 ≤ (2 * Real.sqrt 3 * r) ^ (j : ℕ) / (Nat.factorial j : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) :=
              mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)) hr.le) _)
                (Nat.cast_nonneg _)) (by positivity)
            have hfac2 : 0 ≤ ∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l)) :=
              Finset.sum_nonneg fun _ _ => parVol_nonneg _
            have hfac3 : 0 ≤ if (j : ℕ) = 0 then (1 : ℝ) else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ) := by
              split_ifs <;> positivity
            have hfac4 : 0 ≤ r / 2 * Real.exp (-(r ^ 2) / 4) :=
              mul_nonneg (div_nonneg hr.le (by norm_num)) (Real.exp_pos _).le
            have hfac5 : 0 ≤ (2 * Real.sqrt 3) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
                (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
                (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) *
                (if (j : ℕ) = 0 then (1 : ℝ) else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ)) :=
              mul_nonneg (mul_nonneg (by positivity) hfac2) hfac3
            rw [← ENNReal.ofReal_mul hfac1, ← ENNReal.ofReal_mul (mul_nonneg hfac1 hfac2),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hfac1 hfac2) hfac3),
              ← ENNReal.ofReal_mul hfac5]
            congr 1
            rw [mul_pow]
            ring
    refine hstep1.trans ?_
    have hmeas_r : ∀ j : Fin (n + 1), Measurable (fun r : ℝ =>
        ENNReal.ofReal (r ^ (j : ℕ) * (r / 2 * Real.exp (-(r ^ 2) / 4)))) := fun j =>
      ENNReal.measurable_ofReal.comp
        ((measurable_id.pow_const _).mul ((measurable_id.div_const 2).mul
          (Real.continuous_exp.measurable.comp ((measurable_id.pow_const 2).neg.div_const 4))))
    rw [lintegral_finsetSum _ fun j _ => (hmeas_r j).const_mul _]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [lintegral_const_mul _ (hmeas_r j)]
    have hfac5 : 0 ≤ (2 * Real.sqrt 3) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
        (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
        (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) *
        (if (j : ℕ) = 0 then (1 : ℝ) else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ)) := by
      refine mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => parVol_nonneg _)) ?_
      split_ifs <;> positivity
    rw [ENNReal.ofReal_mul hfac5]
    gcongr
    exact rayleigh_moment_le j
  -- Step 6: Convert from `ℝ≥0∞` to `ℝ`, apply Cauchy–Schwarz on `ε`, and then Cauchy–Schwarz on `j`!
  have hreal_bound : (∫ y : Vec n, envelopeQ g D y) ≤
      ∑ j : Fin (n + 1), (C₂ * Real.sqrt (n : ℝ)) ^ (j : ℕ) / Real.sqrt (Nat.factorial j : ℝ) *
        Real.sqrt (elemSymm j lam) := by
    have h_ofReal_sum : (∑ j : Fin (n + 1),
        ENNReal.ofReal ((2 * Real.sqrt 3) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
          (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
          (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) *
          (if (j : ℕ) = 0 then 1 else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ)) *
          (if (j : ℕ) = 0 then 1 else (4 * Real.sqrt (j : ℝ)) ^ (j : ℕ)))) =
        ENNReal.ofReal (∑ j : Fin (n + 1),
          (2 * Real.sqrt 3) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
          (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
          (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) *
          (if (j : ℕ) = 0 then 1 else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ)) *
          (if (j : ℕ) = 0 then 1 else (4 * Real.sqrt (j : ℝ)) ^ (j : ℕ))) :=
      (ENNReal.ofReal_sum_of_nonneg fun j _ => by
        refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => parVol_nonneg _)) ?_) ?_ <;> (split_ifs <;> positivity)).symm
    rw [h_ofReal_sum] at h_r_int
    have hsum_nn : 0 ≤ ∑ j : Fin (n + 1),
        (2 * Real.sqrt 3) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
        (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
        (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) *
        (if (j : ℕ) = 0 then 1 else (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ)) *
        (if (j : ℕ) = 0 then 1 else (4 * Real.sqrt (j : ℝ)) ^ (j : ℕ)) :=
      Finset.sum_nonneg fun j _ => by
        refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => parVol_nonneg _)) ?_) ?_ <;> (split_ifs <;> positivity)
    have hreal1 := (ENNReal.ofReal_le_ofReal_iff hsum_nn).mp h_r_int
    refine hreal1.trans (Finset.sum_le_sum fun j _ => ?_)
    -- Bound `(((2 : ℝ) ^ n)⁻¹)^j * ∑ ε, parVol (radVec lam ∘ ε) ≤ √(j! * e_j(lam))` by Cauchy–Schwarz!
    have hcs_eps : (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
        (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) ≤
        Real.sqrt ((Nat.factorial j : ℝ) * elemSymm j lam) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin j → (Fin n → Bool)))
        (fun _ => (1 : ℝ)) (fun ε => parVol (fun l => radVec lam (ε l)))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
        Nat.cast_ofNat] at hcs
      have havg := rademacher_parVol_sq_avg (j := (j : ℕ)) (fun i => (hlam_pos i).le)
      have hsq : ((((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
          ∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) ^ 2 ≤
          (Nat.factorial j : ℝ) * elemSymm j lam := by
        rw [← havg, mul_pow]
        have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (j : ℕ) := by positivity
        have h1 : ((((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ)) ^ 2 *
            (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) ^ 2 ≤
            ((((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ)) ^ 2 *
              (((2 : ℝ) ^ n) ^ (j : ℕ) * ∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        refine h1.trans (le_of_eq ?_)
        rw [sq, mul_assoc, ← mul_assoc ((((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ)) (((2 : ℝ) ^ n) ^ (j : ℕ)),
          inv_pow, inv_mul_cancel₀ hpos.ne', one_mul]
      exact Real.le_sqrt_of_sq_le hsq
    -- Simplify the `j`-th term using `hcs_eps` and `C₂ = 8 √3 C₀`:
    by_cases hj0 : (j : ℕ) = 0
    · simp only [hj0, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ↓reduceIte,
        mul_one, Real.sqrt_one, elemSymm_zero]
      have hcard : (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) = 1 := by
        obtain ⟨rfl⟩ : j = 0 := Fin.ext hj0
        change (∑ ε : Fin 0 → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) = 1
        rw [Fintype.sum_unique]
        exact parVol_zero _
      rw [hcard]
    · simp only [hj0, ↓reduceIte]
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have hfact_pos : (0 : ℝ) < (Nat.factorial j : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hprod_eq : (2 * Real.sqrt 3) ^ (j : ℕ) *
          (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ) *
          (4 * Real.sqrt (j : ℝ)) ^ (j : ℕ) = (C₂ * Real.sqrt (n : ℝ)) ^ (j : ℕ) := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        rw [Real.sqrt_div (Nat.cast_nonneg n)]
        dsimp only [C₂]
        have hsqj : Real.sqrt (j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hj_pos).ne'
        field_simp [hsqj]
        ring
      have hrearr :
          (2 * Real.sqrt 3) ^ (j : ℕ) / (Nat.factorial j : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
            (∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) *
            (C₀ * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ (j : ℕ) *
            (4 * Real.sqrt (j : ℝ)) ^ (j : ℕ) =
          (C₂ * Real.sqrt (n : ℝ)) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
            ((((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
              ∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l))) := by
        rw [← hprod_eq]; ring
      rw [hrearr]
      calc (C₂ * Real.sqrt (n : ℝ)) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
            ((((2 : ℝ) ^ n)⁻¹) ^ (j : ℕ) *
              ∑ ε : Fin j → (Fin n → Bool), parVol (fun l => radVec lam (ε l)))
          ≤ (C₂ * Real.sqrt (n : ℝ)) ^ (j : ℕ) / (Nat.factorial j : ℝ) *
              Real.sqrt ((Nat.factorial j : ℝ) * elemSymm j lam) :=
            mul_le_mul_of_nonneg_left hcs_eps (by positivity)
        _ = (C₂ * Real.sqrt (n : ℝ)) ^ (j : ℕ) / Real.sqrt (Nat.factorial j : ℝ) *
              Real.sqrt (elemSymm j lam) := by
            rw [Real.sqrt_mul hfact_pos.le]
            have hsq : Real.sqrt (Nat.factorial j : ℝ) * Real.sqrt (Nat.factorial j : ℝ) =
                (Nat.factorial j : ℝ) := Real.mul_self_sqrt hfact_pos.le
            have hne : Real.sqrt (Nat.factorial j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfact_pos).ne'
            field_simp [hne]
            rw [Real.sq_sqrt hfact_pos.le]
  -- Step 7: Final Cauchy–Schwarz over `j : Fin (n + 1)` with weights `√(s^j / j!)` and `√((C₂² n / s)^j e_j(lam))`:
  refine hreal_bound.trans ?_
  have hcs_j := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
    (fun j : Fin (n + 1) => Real.sqrt (s ^ (j : ℕ) / (Nat.factorial j : ℝ)))
    (fun j : Fin (n + 1) => Real.sqrt ((C₂ ^ 2 * (n : ℝ) / s) ^ (j : ℕ) * elemSymm j lam))
  have hlhs_j : (∑ j : Fin (n + 1),
      Real.sqrt (s ^ (j : ℕ) / (Nat.factorial j : ℝ)) *
        Real.sqrt ((C₂ ^ 2 * (n : ℝ) / s) ^ (j : ℕ) * elemSymm j lam)) =
      ∑ j : Fin (n + 1),
        (C₂ * Real.sqrt (n : ℝ)) ^ (j : ℕ) / Real.sqrt (Nat.factorial j : ℝ) *
          Real.sqrt (elemSymm j lam) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hej_nn : 0 ≤ elemSymm j lam := elemSymm_nonneg j (fun i => (hlam_pos i).le)
    rw [← Real.sqrt_mul (by positivity), ← mul_assoc, Real.sqrt_mul (by positivity)]
    congr 1
    have hmul : s ^ (j : ℕ) / (Nat.factorial j : ℝ) * (C₂ ^ 2 * (n : ℝ) / s) ^ (j : ℕ) =
        ((C₂ * Real.sqrt (n : ℝ)) ^ (j : ℕ)) ^ 2 / (Nat.factorial j : ℝ) := by
      have hrhs : ((C₂ * Real.sqrt (n : ℝ)) ^ (j : ℕ)) ^ 2 = (C₂ ^ 2 * (n : ℝ)) ^ (j : ℕ) := by
        rw [← pow_mul, mul_comm (j : ℕ) 2, pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [hrhs, div_pow]
      have hsj : s ^ (j : ℕ) ≠ 0 := (pow_pos hs _).ne'
      field_simp [hsj]
    rw [hmul, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hlhs_j] at hcs_j
  have hrhs1 : (∑ j : Fin (n + 1), Real.sqrt (s ^ (j : ℕ) / (Nat.factorial j : ℝ)) ^ 2) ≤ Real.exp s := by
    have heq : (∑ j : Fin (n + 1), Real.sqrt (s ^ (j : ℕ) / (Nat.factorial j : ℝ)) ^ 2) =
        ∑ j ∈ Finset.range (n + 1), s ^ j / (Nat.factorial j : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.sqrt (s ^ j / (Nat.factorial j : ℝ)) ^ 2)]
      exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (by positivity)
    rw [heq]
    exact Real.sum_le_exp_of_nonneg hs.le (n + 1)
  have hrhs2 : (∑ j : Fin (n + 1),
      Real.sqrt ((C₂ ^ 2 * (n : ℝ) / s) ^ (j : ℕ) * elemSymm j lam) ^ 2) =
      ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i) := by
    rw [prod_one_add_eq_sum_elemSymm]
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (by positivity)
      (elemSymm_nonneg j (fun i => (hlam_pos i).le)))
  rw [hrhs2] at hcs_j
  have hprod_nn : 0 ≤ ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i) :=
    Finset.prod_nonneg fun i _ => by
      have : 0 ≤ (C₂ ^ 2 * (n : ℝ) / s) * lam i := mul_nonneg (by positivity) (hlam_pos i).le
      linarith
  have hsq_final : (∑ j : Fin (n + 1),
      (C₂ * Real.sqrt (n : ℝ)) ^ (j : ℕ) / Real.sqrt (Nat.factorial j : ℝ) *
        Real.sqrt (elemSymm j lam)) ^ 2 ≤
      Real.exp s * ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i) :=
    hcs_j.trans (mul_le_mul_of_nonneg_right hrhs1 hprod_nn)
  exact Real.le_sqrt_of_sq_le hsq_final

/-- **Lemma 6.1 (`lem_6_1_of_profile`)**:
From the rotated shadow profile bound `hprof` with constant `C₀ > 0`, there is a universal
constant `C > 0` such that `log ∫ Q_Γ(y) dy ≤ C √(n tr Γ)` for `n ≥ 1`,
isotropic log-concave `f` and positive definite `Γ`. -/
theorem lem_6_1_of_profile {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef →
          Real.log (∫ y : Vec n, envelopeQ f Γ y) ≤ C * Real.sqrt ((n : ℝ) * Γ.trace) := by
  obtain ⟨C₂, hC₂, hdet⟩ := eq_noise_det_of_profile hC₀ hprof
  refine ⟨C₂, hC₂, fun n hn f hf Γ hΓ => ?_⟩
  obtain ⟨U, lam, hU, hlam_pos, hdiag, _, htr⟩ := posDef_spectral_diag hΓ
  have htr_pos : 0 < Γ.trace := by
    rw [htr]
    exact Finset.sum_pos (fun i _ => hlam_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set s : ℝ := C₂ * Real.sqrt ((n : ℝ) * Γ.trace)
  have hs_pos : 0 < s := by positivity
  have hbound := hdet n hn f hf Γ hΓ s hs_pos
  have hint_pos : 0 < ∫ y : Vec n, envelopeQ f Γ y :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_envelopeQ hf.logLaw hΓ)
  have hdet_eq : ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det =
      ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i) := by
    have hconj : U.transpose * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ) * U =
        Matrix.diagonal (fun i => 1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul,
        hdiag]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hdet1 : (U.transpose * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ) * U).det =
        ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hsq : U.det * U.det = 1 := by simpa [sq] using hU.det_sq
      calc U.det * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det * U.det
          = (U.det * U.det) * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [← hdet1, hconj, Matrix.det_diagonal]
  have hprod_pos : 0 < ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i) :=
    Finset.prod_pos fun i _ => by
      have : 0 < (C₂ ^ 2 * (n : ℝ) / s) * lam i := mul_pos (by positivity) (hlam_pos i)
      linarith
  have hrhs_pos : 0 < Real.exp s * ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i) :=
    mul_pos (Real.exp_pos s) hprod_pos
  rw [hdet_eq] at hbound
  calc Real.log (∫ y : Vec n, envelopeQ f Γ y)
      ≤ Real.log (Real.sqrt (Real.exp s * ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i))) :=
        Real.log_le_log hint_pos hbound
    _ = (Real.log (Real.exp s) + Real.log (∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i))) / 2 := by
        rw [Real.log_sqrt hrhs_pos.le, Real.log_mul (Real.exp_pos s).ne' hprod_pos.ne']
    _ = (s + ∑ i : Fin n, Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i)) / 2 := by
        rw [Real.log_exp, Real.log_prod fun i _ => by
          have : 0 < (C₂ ^ 2 * (n : ℝ) / s) * lam i := mul_pos (by positivity) (hlam_pos i)
          linarith]
    _ ≤ (s + ∑ i : Fin n, (C₂ ^ 2 * (n : ℝ) / s) * lam i) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        gcongr with i
        have hpos : 0 < 1 + (C₂ ^ 2 * (n : ℝ) / s) * lam i := by
          have : 0 < (C₂ ^ 2 * (n : ℝ) / s) * lam i := mul_pos (by positivity) (hlam_pos i)
          linarith
        linarith [Real.log_le_sub_one_of_pos hpos]
    _ = (s + (C₂ ^ 2 * (n : ℝ) / s) * Γ.trace) / 2 := by
        rw [← Finset.mul_sum, ← htr]
    _ = C₂ * Real.sqrt ((n : ℝ) * Γ.trace) := by
        have hsq : s ^ 2 = C₂ ^ 2 * ((n : ℝ) * Γ.trace) := by
          dsimp only [s]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hterm : (C₂ ^ 2 * (n : ℝ) / s) * Γ.trace = s := by
          field_simp [hs_pos.ne']
          linarith [hsq]
        rw [hterm]
        ring

end ProjectionLoss

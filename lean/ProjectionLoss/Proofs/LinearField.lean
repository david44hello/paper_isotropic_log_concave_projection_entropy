-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers
public import ProjectionLoss.Proofs.PeakAndThird
public import ProjectionLoss.Inputs.Published

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

namespace LinearField

/-! ## Section 1: Matrix, PosDef, `CFC.sqrt`, Trace, and Frobenius Helpers -/

theorem posSemidef_transpose_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    A.transpose = A := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

theorem posSemidef_quadForm_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (x : Vec n) : 0 ≤ quadForm A x := by
  simpa [quadForm, dot, dotProduct] using hA.dotProduct_mulVec_nonneg x

theorem frobNormSq_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq A.transpose = frobNormSq A := by
  simp only [frobNormSq, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobNormSq_eq_trace_transpose_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq A = (A.transpose * A).trace := by
  rw [← frobNormSq_transpose, frobNormSq_eq_trace_mul_transpose, Matrix.transpose_transpose]

theorem frobNormSq_eq_sum_col {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq A = ∑ j : Fin n, euclidNormSq (A.mulVec (Pi.single j 1)) := by
  simp only [frobNormSq, euclidNormSq, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_comm

theorem frobNormSq_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  simp only [frobNormSq, Matrix.mul_apply]
  calc ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, A i k * B k j) ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, A i k ^ 2) * (∑ k : Fin n, B k j ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
    _ = (∑ i : Fin n, ∑ k : Fin n, A i k ^ 2) * (∑ j : Fin n, ∑ k : Fin n, B k j ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin n, ∑ k : Fin n, A i k ^ 2) * (∑ k : Fin n, ∑ j : Fin n, B k j ^ 2) := by
        congr 1; exact Finset.sum_comm

theorem euclidNormSq_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) :
    euclidNormSq (A.mulVec x) ≤ frobNormSq A * euclidNormSq x := by
  simp only [euclidNormSq, frobNormSq, Matrix.mulVec, dotProduct]
  calc ∑ i : Fin n, (∑ j : Fin n, A i j * x j) ^ 2
      ≤ ∑ i : Fin n, (∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, x j ^ 2) :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
    _ = (∑ i : Fin n, ∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, x j ^ 2) := by
        rw [Finset.sum_mul]

theorem frob_inner_sq_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A.transpose * B).trace ^ 2 ≤ frobNormSq A * frobNormSq B := by
  have htr : (A.transpose * B).trace = ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type_right]
  have hfA : frobNormSq A = ∑ p : Fin n × Fin n, A p.1 p.2 ^ 2 := by
    simp only [frobNormSq]; rw [Fintype.sum_prod_type]
  have hfB : frobNormSq B = ∑ p : Fin n × Fin n, B p.1 p.2 ^ 2 := by
    simp only [frobNormSq]; rw [Fintype.sum_prod_type]
  rw [htr, hfA, hfB]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin n × Fin n => A p.1 p.2)
    (fun p : Fin n × Fin n => B p.1 p.2)

theorem neg_trace_mul_transpose_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    -(A * B.transpose).trace ≤ (1 / 2 : ℝ) * (frobNormSq A + frobNormSq B) := by
  have hnn : 0 ≤ frobNormSq (A + B) := frobNormSq_nonneg (A + B)
  have hexp : frobNormSq (A + B) = frobNormSq A + frobNormSq B + 2 * (A * B.transpose).trace := by
    simp only [frobNormSq, Matrix.add_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply]
    have h1 : ∀ i j : Fin n, (A i j + B i j) ^ 2 = A i j ^ 2 + B i j ^ 2 + 2 * (A i j * B i j) :=
      fun i j => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

theorem posSemidef_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    (CFC.sqrt A).PosSemidef :=
  Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)

theorem sqrt_transpose_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt A).transpose = CFC.sqrt A :=
  posSemidef_transpose_eq posSemidef_sqrt

theorem sqrt_mul_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.nonneg

theorem posDef_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hpsd : (CFC.sqrt A).PosSemidef := posSemidef_sqrt
  have hdet_pos : 0 < (CFC.sqrt A).det := by
    rw [hA.posSemidef.det_sqrt]
    simpa using Real.sqrt_pos.mpr hA.det_pos
  have hunit : IsUnit (CFC.sqrt A).det := hdet_pos.ne'.isUnit
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx => ?_
  have hnn : 0 ≤ dotProduct (star x) ((CFC.sqrt A).mulVec x) := hpsd.dotProduct_mulVec_nonneg x
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    have hsq_zero : (CFC.sqrt A).mulVec x = 0 := by
      have h1 : (CFC.sqrt (CFC.sqrt A)).mulVec x = 0 := by
        have hnorm : euclidNormSq ((CFC.sqrt (CFC.sqrt A)).mulVec x) = 0 := by
          have hsym := sqrt_transpose_eq (CFC.sqrt A)
          have hmul := sqrt_mul_sqrt hpsd
          calc euclidNormSq ((CFC.sqrt (CFC.sqrt A)).mulVec x)
              = dot ((CFC.sqrt (CFC.sqrt A)).mulVec x) ((CFC.sqrt (CFC.sqrt A)).mulVec x) :=
                (dot_self _).symm
            _ = dot x ((CFC.sqrt (CFC.sqrt A)).transpose.mulVec
                  ((CFC.sqrt (CFC.sqrt A)).mulVec x)) := dot_mulVec_transpose _ _ _
            _ = dot x ((CFC.sqrt A).mulVec x) := by rw [hsym, Matrix.mulVec_mulVec, hmul]
            _ = dotProduct (star x) ((CFC.sqrt A).mulVec x) := by simp [dot, dotProduct]
            _ = 0 := h0.symm
        ext i
        have hi : ((CFC.sqrt (CFC.sqrt A)).mulVec x i) ^ 2 = 0 := by
          have hle : ((CFC.sqrt (CFC.sqrt A)).mulVec x i) ^ 2 ≤
              euclidNormSq ((CFC.sqrt (CFC.sqrt A)).mulVec x) :=
            Finset.single_le_sum (f := fun j => ((CFC.sqrt (CFC.sqrt A)).mulVec x j) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          linarith [sq_nonneg ((CFC.sqrt (CFC.sqrt A)).mulVec x i)]
        exact sq_eq_zero_iff.mp hi
      calc (CFC.sqrt A).mulVec x
          = (CFC.sqrt (CFC.sqrt A) * CFC.sqrt (CFC.sqrt A)).mulVec x := by rw [sqrt_mul_sqrt hpsd]
        _ = (CFC.sqrt (CFC.sqrt A)).mulVec ((CFC.sqrt (CFC.sqrt A)).mulVec x) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h1, Matrix.mulVec_zero]
    have hx0 : x = 0 := by
      calc x = ((CFC.sqrt A)⁻¹ * CFC.sqrt A).mulVec x := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        _ = (CFC.sqrt A)⁻¹.mulVec ((CFC.sqrt A).mulVec x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsq_zero, Matrix.mulVec_zero]
    exact hx hx0
  · exact hpos

theorem sqrt_inv_eq_inv_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    CFC.sqrt A⁻¹ = (CFC.sqrt A)⁻¹ := by
  have hsq : (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hnn : 0 ≤ (CFC.sqrt A)⁻¹ := (posDef_sqrt hA).inv.posSemidef.nonneg
  exact (CFC.sqrt_eq_iff A⁻¹ (CFC.sqrt A)⁻¹ hA.inv.posSemidef.nonneg hnn).mpr hsq

theorem sqrt_inv_mul_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    CFC.sqrt A⁻¹ * CFC.sqrt A = 1 := by
  rw [sqrt_inv_eq_inv_sqrt hA]
  exact Matrix.nonsing_inv_mul _ (posDef_sqrt hA).det_pos.ne'.isUnit

theorem sqrt_mul_sqrt_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A⁻¹ = 1 := by
  rw [sqrt_inv_eq_inv_sqrt hA]
  exact Matrix.mul_nonsing_inv _ (posDef_sqrt hA).det_pos.ne'.isUnit

theorem frobNormSq_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    frobNormSq (CFC.sqrt A) = A.trace := by
  rw [frobNormSq_eq_trace_mul_transpose, sqrt_transpose_eq, sqrt_mul_sqrt hA]

theorem posSemidef_diag_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (i : Fin n) : 0 ≤ A i i := by
  have h := posSemidef_quadForm_nonneg hA (Pi.single i 1)
  simpa [quadForm, dot, Matrix.mulVec, dotProduct, Pi.single_apply] using h

theorem posSemidef_trace_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    0 ≤ A.trace :=
  Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hA i

theorem posSemidef_sq_entry_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (i j : Fin n) : A i j ^ 2 ≤ A i i * A j j := by
  have hsym := posSemidef_transpose_eq hA
  have hij : A j i = A i j := by
    have := congrFun (congrFun hsym i) j
    simpa [Matrix.transpose_apply] using this
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A i i + 2 * t * A i j + A j j := fun t => by
    have h := posSemidef_quadForm_nonneg hA (t • Pi.single i 1 + Pi.single j 1)
    have hmv : ∀ k : Fin n, A.mulVec (t • Pi.single i 1 + Pi.single j 1) k =
        t * A k i + A k j := fun k => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_add_distrib, mul_add]
      ring
    have hexp : quadForm A (t • Pi.single i 1 + Pi.single j 1) =
        t ^ 2 * A i i + 2 * t * A i j + A j j := by
      simp only [quadForm, dot, hmv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, mul_ite, ite_mul, mul_one, mul_zero,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hij]; ring
    linarith
  have hii := posSemidef_diag_nonneg hA i
  rcases hii.eq_or_lt with h0 | hpos
  · by_contra hlt
    push Not at hlt
    rw [← h0, zero_mul] at hlt
    have hne : A i j ≠ 0 := fun hz => by rw [hz, zero_pow (by norm_num)] at hlt; exact lt_irrefl _ hlt
    have hbig := hquad (-(A j j + 1) / (2 * A i j))
    rw [← h0, mul_zero, zero_add] at hbig
    have : 2 * (-(A j j + 1) / (2 * A i j)) * A i j = -(A j j + 1) := by field_simp [hne]
    linarith
  · have hopt := hquad (-A i j / A i i)
    have : (-A i j / A i i) ^ 2 * A i i + 2 * (-A i j / A i i) * A i j + A j j =
        A j j - A i j ^ 2 / A i i := by field_simp [hpos.ne']; ring
    rw [this] at hopt
    have := (div_le_iff₀ hpos).mp (by linarith : A i j ^ 2 / A i i ≤ A j j)
    linarith

theorem posSemidef_frobNormSq_le_trace_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : frobNormSq A ≤ A.trace ^ 2 := by
  calc frobNormSq A
      = ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, A i i * A j j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => posSemidef_sq_entry_le hA i j
    _ = (∑ i : Fin n, A i i) * (∑ j : Fin n, A j j) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = A.trace ^ 2 := by rw [sq]; rfl

theorem posDef_det_le_trace_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A.det ≤ A.trace ^ n := by
  have hdet := hA.isHermitian.det_eq_prod_eigenvalues
  have htr := hA.isHermitian.trace_eq_sum_eigenvalues
  rw [hdet, htr]
  have hprod_le : ∀ (s : Finset (Fin n)) (f g : Fin n → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
        (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
          (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
        ((hf a (Finset.mem_cons_self a s)).trans (hfg a (Finset.mem_cons_self a s)))
  calc ∏ i : Fin n, hA.isHermitian.eigenvalues i
      ≤ ∏ _i : Fin n, ∑ j : Fin n, hA.isHermitian.eigenvalues j :=
        hprod_le Finset.univ _ _ (fun i _ => (hA.eigenvalues_pos i).le) fun i _ =>
          Finset.single_le_sum (fun j _ => (hA.eigenvalues_pos j).le) (Finset.mem_univ i)
    _ = (∑ j : Fin n, hA.isHermitian.eigenvalues j) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem sum_frobNormSq_mul_le {n : ℕ} {S : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ u : Vec n, (∑ i : Fin n, euclidNormSq ((S i).mulVec u)) ≤ 8 * euclidNormSq u)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, frobNormSq (S i * X)) ≤ 8 * frobNormSq X := by
  simp_rw [frobNormSq_eq_sum_col, ← Matrix.mulVec_mulVec]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hS (X.mulVec (Pi.single j 1))

theorem sum_frobNormSq_mul_right_le {n : ℕ} {S : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hS_symm : ∀ i, (S i).transpose = S i)
    (hS : ∀ u : Vec n, (∑ i : Fin n, euclidNormSq ((S i).mulVec u)) ≤ 8 * euclidNormSq u)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, frobNormSq (X * S i)) ≤ 8 * frobNormSq X := by
  have htr : ∀ i, frobNormSq (X * S i) = frobNormSq (S i * X.transpose) := fun i => by
    rw [← frobNormSq_transpose (X * S i), Matrix.transpose_mul, hS_symm i]
  simp_rw [htr]
  rw [← frobNormSq_transpose X]
  exact sum_frobNormSq_mul_le hS X.transpose

/-! ## Section 2: `IsTiltedBodyDensity` Helpers & Whitening Boundary Invariance -/

theorem tiltedExt_pos {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Vec n) {Z : ℝ} (hZ : 0 < Z)
    (x : Vec n) : 0 < tiltedExt P b Z x := by
  unfold tiltedExt
  positivity

theorem tiltedExt_continuous {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Vec n) (Z : ℝ) :
    Continuous (tiltedExt P b Z) := by
  unfold tiltedExt quadForm dot Matrix.mulVec dotProduct
  fun_prop

theorem tiltedBody_toLogConcave {n : ℕ} {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ} (hρ : IsTiltedBodyDensity K P b Z ρ) :
    LogConcaveDensity ρ := by
  have hcont : Continuous (tiltedExt P b Z) := tiltedExt_continuous P b Z
  have hpos : ∀ x, 0 < tiltedExt P b Z x := tiltedExt_pos P b hρ.posZ
  have hclosed : IsClosed K := hρ.body.1.isClosed
  refine ⟨?_, hρ.mass, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ K
    · rw [hρ.onBody x hx]; exact (hpos x).le
    · rw [hρ.offBody x hx]
  · intro x y hy
    by_cases hx : x ∈ K
    · have hlt : tiltedExt P b Z x < y := by simpa only [hρ.onBody x hx] using hy
      filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hlt)] with z hz
      by_cases hzk : z ∈ K
      · rwa [hρ.onBody z hzk]
      · rw [hρ.offBody z hzk]; exact (hpos x).trans hlt
    · have hy0 : 0 < y := by simpa only [hρ.offBody x hx] using hy
      filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with z hz
      rw [hρ.offBody z hz]; exact hy0
  · have hsupp : {x | 0 < ρ x} = K := by
      ext x
      simp only [Set.mem_ofPred_eq]
      by_cases hx : x ∈ K
      · simp [hx, hρ.onBody x hx, hpos x]
      · simp [hx, hρ.offBody x hx]
    rw [hsupp]
    refine ⟨hρ.body.2.1, fun x hx y hy t₁ t₂ ht₁ ht₂ hsum => ?_⟩
    have hmem : t₁ • x + t₂ • y ∈ K := hρ.body.2.1 hx hy ht₁ ht₂ hsum
    dsimp only
    rw [hρ.onBody x hx, hρ.onBody y hy, hρ.onBody _ hmem]
    simp only [tiltedExt, Real.log_mul (inv_ne_zero hρ.posZ.ne') (Real.exp_pos _).ne',
      Real.log_exp, smul_eq_mul]
    have hsym := posSemidef_transpose_eq hρ.psd
    have hq_nn : 0 ≤ quadForm P (x - y) := posSemidef_quadForm_nonneg hρ.psd (x - y)
    have hq_id : t₁ * quadForm P x + t₂ * quadForm P y - quadForm P (t₁ • x + t₂ • y) =
        t₁ * t₂ * quadForm P (x - y) := by
      have hdot_sym : dot y (P.mulVec x) = dot x (P.mulVec y) := by
        rw [dot_comm, dot_mulVec_transpose, hsym, dot_comm]
      have hdot_add_r : ∀ u v w : Vec n, dot u (v + w) = dot u v + dot u w := fun u v w => by
        rw [dot_comm, dot_add_left, dot_comm v, dot_comm w]
      have hdot_sub_r : ∀ u v w : Vec n, dot u (v - w) = dot u v - dot u w := fun u v w => by
        rw [dot_comm, dot_sub_left, dot_comm v, dot_comm w]
      have h1 : quadForm P (t₁ • x + t₂ • y) =
          t₁ ^ 2 * quadForm P x + 2 * t₁ * t₂ * dot x (P.mulVec y) + t₂ ^ 2 * quadForm P y := by
        simp only [quadForm, Matrix.mulVec_add, Matrix.mulVec_smul, dot_add_left, hdot_add_r,
          dot_smul_left, dot_smul_right, hdot_sym]
        ring
      have h2 : quadForm P (x - y) =
          quadForm P x - 2 * dot x (P.mulVec y) + quadForm P y := by
        simp only [quadForm, Matrix.mulVec_sub, dot_sub_left, hdot_sub_r, hdot_sym]
        ring
      rw [h1, h2]
      have h1a : 1 - t₁ = t₂ := by linarith
      have h1b : 1 - t₂ = t₁ := by linarith
      calc t₁ * quadForm P x + t₂ * quadForm P y -
            (t₁ ^ 2 * quadForm P x + 2 * t₁ * t₂ * dot x (P.mulVec y) + t₂ ^ 2 * quadForm P y)
          = t₁ * (1 - t₁) * quadForm P x + t₂ * (1 - t₂) * quadForm P y -
            2 * t₁ * t₂ * dot x (P.mulVec y) := by ring
        _ = t₁ * t₂ * (quadForm P x - 2 * dot x (P.mulVec y) + quadForm P y) := by
            rw [h1a, h1b]; ring
    have hdot_lin : dot b (t₁ • x + t₂ • y) = t₁ * dot b x + t₂ * dot b y := by
      rw [dot_comm, dot_add_left, dot_smul_left, dot_smul_left, dot_comm x, dot_comm y]
    rw [hdot_lin]
    have hab_q : 0 ≤ t₁ * t₂ * quadForm P (x - y) := mul_nonneg (mul_nonneg ht₁ ht₂) hq_nn
    have hlogZ : t₁ * Real.log Z⁻¹ + t₂ * Real.log Z⁻¹ = Real.log Z⁻¹ := by
      rw [← add_mul, hsum, one_mul]
    linarith

theorem tiltedBody_mean_mem_interior {n : ℕ} {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ} (hρ : IsTiltedBodyDensity K P b Z ρ) :
    LogConcaveEntropy278.Affine.mean ρ ∈ interior K := by
  by_contra hnot
  have hlog := tiltedBody_toLogConcave hρ
  obtain ⟨f, hfu_lt⟩ := geometric_hahn_banach_open_point
    hρ.body.2.1.interior isOpen_interior hnot
  set u := f (LogConcaveEntropy278.Affine.mean ρ)
  have hfu_ge : u ≤ f (LogConcaveEntropy278.Affine.mean ρ) := le_rfl
  obtain ⟨y₀, hy₀⟩ := hρ.body.2.2
  have hfu_le_K : ∀ y ∈ K, f y ≤ u := fun y hy => by
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
    have hseq : ∀ k : ℕ, ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • y + (1 / ((k : ℝ) + 2)) • y₀ ∈
        interior K := fun k => by
      set t : ℝ := 1 / ((k : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : 0 ≤ 1 - t := by
        have : t ≤ 1 := by dsimp only [t]; rw [div_le_one (by positivity)]; linarith
        linarith
      rw [mem_interior]
      refine ⟨Metric.ball ((1 - t) • y + t • y₀) (t * r₀), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (mul_pos ht0 hr₀)⟩
      intro z hz
      set w : Vec n := y₀ + t⁻¹ • (z - ((1 - t) • y + t • y₀))
      have hw : w ∈ K := by
        apply interior_subset; apply hball₀
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
        have hz' : ‖z - ((1 - t) • y + t • y₀)‖ < t * r₀ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc t⁻¹ * ‖z - ((1 - t) • y + t • y₀)‖ < t⁻¹ * (t * r₀) :=
              mul_lt_mul_of_pos_left hz' (inv_pos.mpr ht0)
          _ = r₀ := by field_simp [ht0.ne']
      have hz_eq : z = (1 - t) • y + t • w := by
        ext i; simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [ht0.ne']; ring
      rw [hz_eq]
      exact hρ.body.2.1 hy hw ht1 ht0.le (by ring)
    have hlt : ∀ k : ℕ, f (((1 : ℝ) - 1 / ((k : ℝ) + 2)) • y + (1 / ((k : ℝ) + 2)) • y₀) ≤ u :=
      fun k => (hfu_lt _ (hseq k)).le
    have htend : Tendsto (fun k : ℕ =>
        f (((1 : ℝ) - 1 / ((k : ℝ) + 2)) • y + (1 / ((k : ℝ) + 2)) • y₀)) atTop (𝓝 (f y)) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun k => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      have hpt : Tendsto (fun k : ℕ =>
          ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • y + (1 / ((k : ℝ) + 2)) • y₀) atTop (𝓝 y) := by
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul (tendsto_const_nhds (x := y))
        have h2 := h0.smul (tendsto_const_nhds (x := y₀))
        simpa using h1.add h2
      exact f.continuous.continuousAt.tendsto.comp hpt
    exact le_of_tendsto htend (Eventually.of_forall hlt)
  -- Show `∫ (u - f y) * ρ y > 0`:
  have hball : ∃ r > 0, Metric.ball y₀ r ⊆ interior K :=
    Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  obtain ⟨r, hr, hsub⟩ := hball
  have hval_pos : 0 < (u - f y₀) * tiltedExt P b Z y₀ :=
    mul_pos (sub_pos.mpr (hfu_lt y₀ hy₀)) (tiltedExt_pos P b hρ.posZ y₀)
  have hcont_g : Continuous (fun y : Vec n => (u - f y) * tiltedExt P b Z y) :=
    (continuous_const.sub f.continuous).mul (tiltedExt_continuous P b Z)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const hcont_g) y₀ (show (u - f y₀) * tiltedExt P b Z y₀ / 2 <
      (u - f y₀) * tiltedExt P b Z y₀ by linarith)
  set ε : ℝ := min r δ
  have hε : 0 < ε := lt_min hr hδ
  have hball_sub : Metric.ball y₀ ε ⊆ interior K :=
    (Metric.ball_subset_ball (min_le_left r δ)).trans hsub
  have hball_val : ∀ y ∈ Metric.ball y₀ ε,
      (u - f y₀) * tiltedExt P b Z y₀ / 2 ≤ (u - f y) * ρ y := fun y hy => by
    have hyK : y ∈ K := interior_subset (hball_sub hy)
    rw [hρ.onBody y hyK]
    exact (hδ_ball ((Metric.ball_subset_ball (min_le_right r δ)) hy)).le
  have hf_lin : ∀ y : Vec n, f y = ∑ i : Fin n, f (Pi.single i 1) * y i := fun y => by
    have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hint_g : Integrable (fun y : Vec n => (u - f y) * ρ y) volume := by
    have h1 := hlog.law.integrable.const_mul u
    have h2 : Integrable (fun y : Vec n => f y * ρ y) volume := by
      have hfn : (fun y : Vec n => f y * ρ y) =
          fun y => ∑ i : Fin n, f (Pi.single i 1) * (y i * ρ y) := by
        funext y; rw [hf_lin y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfn]
      exact integrable_finsetSum _ fun i _ =>
        (LogConcaveEntropy278.Affine.integrable_coord hlog.law hlog.moments i).const_mul _
    refine (h1.sub h2).congr (.of_forall fun y => ?_)
    simp only [Pi.sub_apply]; ring
  have hnn_g : ∀ y : Vec n, 0 ≤ (u - f y) * ρ y := fun y => by
    by_cases hy : y ∈ K
    · exact mul_nonneg (sub_nonneg.mpr (hfu_le_K y hy)) (hlog.nonneg y)
    · rw [hρ.offBody y hy, mul_zero]
  have hint_pos : 0 < ∫ y : Vec n, (u - f y) * ρ y := by
    have hvol_pos : 0 < volume.real (Metric.ball y₀ ε) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨(Metric.measure_ball_pos volume y₀ hε), measure_ball_lt_top⟩
    have hlow : (u - f y₀) * tiltedExt P b Z y₀ / 2 * volume.real (Metric.ball y₀ ε) ≤
        ∫ y in Metric.ball y₀ ε, (u - f y) * ρ y := by
      calc (u - f y₀) * tiltedExt P b Z y₀ / 2 * volume.real (Metric.ball y₀ ε)
          = ∫ _y in Metric.ball y₀ ε, ((u - f y₀) * tiltedExt P b Z y₀ / 2) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Metric.ball y₀ ε, (u - f y) * ρ y :=
            setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne))
              hint_g.integrableOn Metric.isOpen_ball.measurableSet hball_val
    have hset_le : (∫ y in Metric.ball y₀ ε, (u - f y) * ρ y) ≤
        ∫ y : Vec n, (u - f y) * ρ y :=
      setIntegral_le_integral hint_g (.of_forall hnn_g)
    have hprod_pos : 0 < (u - f y₀) * tiltedExt P b Z y₀ / 2 * volume.real (Metric.ball y₀ ε) :=
      mul_pos (half_pos hval_pos) hvol_pos
    linarith
  have hint_eq : (∫ y : Vec n, (u - f y) * ρ y) = u - f (LogConcaveEntropy278.Affine.mean ρ) := by
    have hfn : (fun y : Vec n => (u - f y) * ρ y) =
        fun y => u * ρ y - ∑ i : Fin n, f (Pi.single i 1) * (y i * ρ y) := by
      funext y; rw [hf_lin y, sub_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfn, integral_sub (hlog.law.integrable.const_mul u)
      (integrable_finsetSum _ fun i _ =>
        (LogConcaveEntropy278.Affine.integrable_coord hlog.law hlog.moments i).const_mul _),
      integral_const_mul, hρ.mass, mul_one,
      integral_finsetSum _ fun i _ =>
        (LogConcaveEntropy278.Affine.integrable_coord hlog.law hlog.moments i).const_mul _]
    simp_rw [integral_const_mul]
    rw [hf_lin (LogConcaveEntropy278.Affine.mean ρ)]
    rfl
  linarith

theorem tiltedBody_ae_dot_nu_sub_mean_pos {n : ℕ} (_hn : 0 < n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ) (B : ConvexBoundaryData K) :
    ∃ δ > 0, ∀ᵐ x ∂B.dS, δ ≤ dot (B.ν x) (x - LogConcaveEntropy278.Affine.mean ρ) := by
  set a := LogConcaveEntropy278.Affine.mean ρ
  have ha : a ∈ interior K := tiltedBody_mean_mem_interior hρ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [B.aeUnit, B.aeSupporting] with x hunit hsupp
  have hmem : a + (r / 2) • B.ν x ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hr).le]
    have hnorm_le : ‖B.ν x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      have hsq : B.ν x i ^ 2 ≤ euclidNormSq (B.ν x) :=
        Finset.single_le_sum (fun j _ => sq_nonneg (B.ν x j)) (Finset.mem_univ i)
      have h1 : euclidNormSq (B.ν x) = 1 := by
        rw [← euclidNorm_sq, hunit, one_pow]
      rw [h1] at hsq
      nlinarith [sq_abs (B.ν x i), abs_nonneg (B.ν x i)]
    calc r / 2 * ‖B.ν x‖ ≤ r / 2 * 1 := mul_le_mul_of_nonneg_left hnorm_le (half_pos hr).le
      _ < r := by linarith
  have hle := hsupp (a + (r / 2) • B.ν x) hmem
  have h1 : dot (B.ν x) (a + (r / 2) • B.ν x) = dot (B.ν x) a + r / 2 := by
    rw [dot_comm, dot_add_left, dot_smul_left, dot_comm a, dot_self, ← euclidNorm_sq, hunit,
      one_pow, mul_one]
  have h2 : dot (B.ν x) (x - a) = dot (B.ν x) x - dot (B.ν x) a := by
    rw [dot_comm, dot_sub_left, dot_comm x, dot_comm a]
  linarith

theorem tiltedBody_boundary_quotient_integrable {n : ℕ} (hn : 0 < n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ) (B : ConvexBoundaryData K)
    (v : Vec n → Vec n) (hv_meas : Measurable v)
    (hv_bdd : ∃ C : ℝ, ∀ x ∈ K, euclidNormSq (v x) ≤ C) :
    Integrable (fun x =>
      (dot (B.ν x) (v x)) ^ 2 / dot (B.ν x) (x - LogConcaveEntropy278.Affine.mean ρ) *
        tiltedExt P b Z x) B.dS := by
  have : IsFiniteMeasure B.dS := B.isFinite
  obtain ⟨δ, hδ, hδ_ae⟩ := tiltedBody_ae_dot_nu_sub_mean_pos hn hρ B
  obtain ⟨C, hC⟩ := hv_bdd
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hcont_t := tiltedExt_continuous P b Z
  have hK_ne : K.Nonempty := hρ.body.2.2.mono interior_subset
  obtain ⟨x_max, _, hx_max⟩ := hρ.body.1.exists_isMaxOn hK_ne hcont_t.continuousOn
  set M_t := tiltedExt P b Z x_max
  have hMt : 0 ≤ M_t := (tiltedExt_pos P b hρ.posZ x_max).le
  have hmeas : Measurable (fun x =>
      (dot (B.ν x) (v x)) ^ 2 / dot (B.ν x) (x - LogConcaveEntropy278.Affine.mean ρ) *
        tiltedExt P b Z x) := by
    have hdot1 : Measurable (fun x => dot (B.ν x) (v x)) :=
      Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp B.measNu).mul ((measurable_pi_apply i).comp hv_meas)
    have hdot2 : Measurable (fun x => dot (B.ν x) (x - LogConcaveEntropy278.Affine.mean ρ)) :=
      Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp B.measNu).mul
          ((measurable_pi_apply i).comp (measurable_id.sub measurable_const))
    exact ((hdot1.pow_const 2).div hdot2).mul hcont_t.measurable
  refine (integrable_const (max C 0 / δ * M_t)).mono' hmeas.aestronglyMeasurable ?_
  have hK_ae : ∀ᵐ x ∂B.dS, x ∈ K := by
    have hfr : ∀ᵐ x ∂B.dS, x ∈ frontier K := mem_ae_iff.mpr B.supportFrontier
    filter_upwards [hfr] with x hx
    exact hρ.body.1.isClosed.frontier_subset hx
  filter_upwards [B.aeUnit, hδ_ae, hK_ae] with x hunit hden hxK
  have hden_pos : 0 < dot (B.ν x) (x - LogConcaveEntropy278.Affine.mean ρ) := hδ.trans_le hden
  have hnn : 0 ≤ (dot (B.ν x) (v x)) ^ 2 /
      dot (B.ν x) (x - LogConcaveEntropy278.Affine.mean ρ) * tiltedExt P b Z x :=
    mul_nonneg (div_nonneg (sq_nonneg _) hden_pos.le) (tiltedExt_pos P b hρ.posZ x).le
  rw [Real.norm_of_nonneg hnn]
  have hcs : (dot (B.ν x) (v x)) ^ 2 ≤ max C 0 := by
    have h1 := dot_sq_le_mul (B.ν x) (v x)
    rw [← euclidNorm_sq, hunit, one_pow, one_mul] at h1
    exact h1.trans ((hC x hxK).trans (le_max_left C 0))
  have hdiv : (dot (B.ν x) (v x)) ^ 2 / dot (B.ν x) (x - LogConcaveEntropy278.Affine.mean ρ) ≤
      max C 0 / δ :=
    div_le_div₀ hC0 hcs hδ hden
  exact mul_le_mul hdiv (hx_max hxK) (tiltedExt_pos P b hρ.posZ x).le (div_nonneg hC0 hδ.le)

/-- Whitening of a quadratic-linear tilted body density `ρ`: under `x = a + S y` (`S = C^{1/2}`),
`ρ'(y) = (det S) * ρ(a + S y)` is a centered isotropic tilted body density on `K' = {y | a + S y ∈ K}`. -/
structure WhitenData {n : ℕ} (K : Set (Vec n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (b : Vec n) (Z : ℝ) (ρ : Vec n → ℝ) where
  K' : Set (Vec n)
  P' : Matrix (Fin n) (Fin n) ℝ
  b' : Vec n
  Z' : ℝ
  ρ' : Vec n → ℝ
  K'_eq : K' = {y : Vec n |
    LogConcaveEntropy278.Affine.mean ρ + (CFC.sqrt (LogConcaveEntropy278.Affine.cov ρ)).mulVec y ∈ K}
  tilted : IsTiltedBodyDensity K' P' b' Z' ρ'
  mean_zero : LogConcaveEntropy278.Affine.mean ρ' = 0
  cov_one : LogConcaveEntropy278.Affine.cov ρ' = 1
  tiltedExt_eq : ∀ y : Vec n,
    tiltedExt P' b' Z' y =
      (CFC.sqrt (LogConcaveEntropy278.Affine.cov ρ)).det *
        tiltedExt P b Z
          (LogConcaveEntropy278.Affine.mean ρ +
            (CFC.sqrt (LogConcaveEntropy278.Affine.cov ρ)).mulVec y)
  rho_eq : ∀ y : Vec n,
    ρ' y =
      (CFC.sqrt (LogConcaveEntropy278.Affine.cov ρ)).det *
        ρ (LogConcaveEntropy278.Affine.mean ρ +
          (CFC.sqrt (LogConcaveEntropy278.Affine.cov ρ)).mulVec y)

def mkWhitenData {n : ℕ} {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ} (hρ : IsTiltedBodyDensity K P b Z ρ) :
    WhitenData K P b Z ρ := by
  have hlog := tiltedBody_toLogConcave hρ
  set a := LogConcaveEntropy278.Affine.mean ρ
  set C := LogConcaveEntropy278.Affine.cov ρ
  have hC : C.PosDef := hlog.positive_covariance
  set S := CFC.sqrt C
  have hS : S.PosDef := posDef_sqrt hC
  have hS_symm : S.transpose = S := posSemidef_transpose_eq hS.posSemidef
  have hS_det_pos : 0 < S.det := hS.det_pos
  have hS_unit : IsUnit S.det := hS_det_pos.ne'.isUnit
  let e : Vec n ≃ₗ[ℝ] Vec n :=
    { toFun := S⁻¹.mulVec
      invFun := S.mulVec
      map_add' := S⁻¹.mulVec_add
      map_smul' := S⁻¹.mulVec_smul
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_unit, Matrix.one_mulVec]
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_unit, Matrix.one_mulVec] }
  have he_mat : LogConcaveEntropy278.Affine.mat e = S⁻¹ := by
    ext i j
    simp only [LogConcaveEntropy278.Affine.mat, LinearMap.toMatrix'_apply, e]
    change (S⁻¹.mulVec (Pi.single j 1)) i = S⁻¹ i j
    simp [Matrix.mulVec_single]
  have he_det : |(e : Vec n →ₗ[ℝ] Vec n).det| = S.det⁻¹ := by
    rw [← LogConcaveEntropy278.Affine.mat_det, he_mat, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      abs_inv, abs_of_pos hS_det_pos]
  let K' : Set (Vec n) := {y : Vec n | a + S.mulVec y ∈ K}
  let P' : Matrix (Fin n) (Fin n) ℝ := S * P * S
  let b' : Vec n := S.mulVec (P.mulVec a + b)
  let Z' : ℝ := Z / (S.det * Real.exp (-(quadForm P a) / 2 - dot b a))
  let ρ' : Vec n → ℝ := LogConcaveEntropy278.Affine.transform e (-e a) ρ
  have hρ'_eq : ∀ y : Vec n, ρ' y = S.det * ρ (a + S.mulVec y) := fun y => by
    simp only [ρ', LogConcaveEntropy278.Affine.transform, he_det, div_inv_eq_mul, sub_neg_eq_add]
    have hsymm : e.symm (y + e a) = a + S.mulVec y := by
      change S.mulVec (y + S⁻¹.mulVec a) = a + S.mulVec y
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_unit,
        Matrix.one_mulVec, add_comm]
    rw [hsymm, mul_comm]
  have hK'_body : IsConvexBody K' := by
    let φ : Vec n ≃ₜ Vec n :=
      e.symm.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft a)
    have hpre : K' = φ ⁻¹' K := by ext y; rfl
    rw [hpre]
    refine ⟨φ.isCompact_preimage.mpr hρ.body.1, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ hsum
      change a + S.mulVec (t₁ • y₁ + t₂ • y₂) ∈ K
      have hlin : a + S.mulVec (t₁ • y₁ + t₂ • y₂) =
          t₁ • (a + S.mulVec y₁) + t₂ • (a + S.mulVec y₂) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_add]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have ha_eq : a i = t₁ * a i + t₂ * a i := by
          calc a i = (t₁ + t₂) * a i := by rw [hsum, one_mul]
            _ = t₁ * a i + t₂ * a i := add_mul t₁ t₂ (a i)
        linarith
      rw [hlin]
      exact hρ.body.2.1 hy₁ hy₂ ht₁ ht₂ hsum
    · rw [← φ.preimage_interior]
      obtain ⟨x₀, hx₀⟩ := hρ.body.2.2
      exact ⟨φ.symm x₀, by simp [hx₀]⟩
  have hP'_psd : P'.PosSemidef := by
    have hEq : P' = S.conjTranspose * P * S := by
      simp only [P', Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm]
    rw [hEq]
    exact hρ.psd.conjTranspose_mul_mul_same S
  have hZ'_pos : 0 < Z' := by
    dsimp only [Z']
    exact div_pos hρ.posZ (mul_pos hS_det_pos (Real.exp_pos _))
  have htilt_eq : ∀ y : Vec n, tiltedExt P' b' Z' y = S.det * tiltedExt P b Z (a + S.mulVec y) := by
    intro y
    have hPsym := posSemidef_transpose_eq hρ.psd
    have hq_exp : quadForm P (a + S.mulVec y) =
        quadForm P a + 2 * dot (S.mulVec (P.mulVec a)) y + quadForm P' y := by
      have hdot_add_r : ∀ u v w : Vec n, dot u (v + w) = dot u v + dot u w := fun u v w => by
        rw [dot_comm, dot_add_left, dot_comm v, dot_comm w]
      have h1 : quadForm P (a + S.mulVec y) =
          quadForm P a + 2 * dot (S.mulVec y) (P.mulVec a) + quadForm P (S.mulVec y) := by
        simp only [quadForm, Matrix.mulVec_add, dot_add_left, hdot_add_r]
        have hsym_ay : dot a (P.mulVec (S.mulVec y)) = dot (S.mulVec y) (P.mulVec a) := by
          rw [dot_comm, dot_mulVec_transpose, hPsym, dot_comm]
        rw [hsym_ay]; ring
      have h2 : dot (S.mulVec y) (P.mulVec a) = dot (S.mulVec (P.mulVec a)) y := by
        rw [dot_mulVec_transpose, hS_symm, dot_comm]
      have h3 : quadForm P (S.mulVec y) = quadForm P' y := by
        simp only [quadForm, P']
        rw [dot_mulVec_transpose, hS_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      rw [h1, h2, h3]
    have hdot_exp : dot b (a + S.mulVec y) = dot b a + dot (S.mulVec b) y := by
      rw [dot_comm, dot_add_left, dot_comm a, dot_mulVec_transpose, hS_symm, dot_comm y]
    have hb'_exp : dot b' y = dot (S.mulVec (P.mulVec a)) y + dot (S.mulVec b) y := by
      simp only [b', Matrix.mulVec_add, dot_add_left]
    simp only [tiltedExt, Z', inv_div]
    rw [hq_exp, hdot_exp, hb'_exp]
    have hexp_eq : Real.exp (-(quadForm P a) / 2 - dot b a) *
        Real.exp (-(quadForm P' y) / 2 - (dot (S.mulVec (P.mulVec a)) y + dot (S.mulVec b) y)) =
        Real.exp (-(quadForm P a + 2 * dot (S.mulVec (P.mulVec a)) y + quadForm P' y) / 2 -
          (dot b a + dot (S.mulVec b) y)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc S.det * Real.exp (-(quadForm P a) / 2 - dot b a) / Z *
          Real.exp (-(quadForm P' y) / 2 - (dot (S.mulVec (P.mulVec a)) y + dot (S.mulVec b) y))
        = S.det * (Z⁻¹ * (Real.exp (-(quadForm P a) / 2 - dot b a) *
          Real.exp (-(quadForm P' y) / 2 -
            (dot (S.mulVec (P.mulVec a)) y + dot (S.mulVec b) y)))) := by ring
      _ = S.det * (Z⁻¹ * Real.exp (-(quadForm P a + 2 * dot (S.mulVec (P.mulVec a)) y +
          quadForm P' y) / 2 - (dot b a + dot (S.mulVec b) y))) := by rw [hexp_eq]
  have htilted' : IsTiltedBodyDensity K' P' b' Z' ρ' := by
    refine ⟨hK'_body, hP'_psd, hZ'_pos, ?_, ?_, ?_⟩
    · intro y hy
      rw [hρ'_eq y, hρ.onBody _ hy, htilt_eq y]
    · intro y hy
      rw [hρ'_eq y, hρ.offBody _ hy, mul_zero]
    · exact (LogConcaveEntropy278.Affine.integral_transform e (-e a) ρ).trans hρ.mass
  have hmean' : LogConcaveEntropy278.Affine.mean ρ' = 0 := by
    rw [LogConcaveEntropy278.Affine.mean_transform e (-e a) hlog.law hlog.moments]
    exact add_neg_cancel _
  have hcov' : LogConcaveEntropy278.Affine.cov ρ' = 1 := by
    rw [LogConcaveEntropy278.Affine.cov_transform e (-e a) hlog.law hlog.moments, he_mat,
      Matrix.transpose_nonsing_inv, hS_symm]
    change S⁻¹ * C * S⁻¹ = 1
    rw [← sqrt_mul_sqrt hC.posSemidef]
    calc S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul _ hS_unit, Matrix.mul_nonsing_inv _ hS_unit]
      _ = 1 := mul_one 1
  exact ⟨K', P', b', Z', ρ', rfl, htilted', hmean', hcov', htilt_eq, hρ'_eq⟩

/-- Whitening invariance of the boundary quotient integral under `x = a + C^{1/2} y`. -/
theorem whitening_boundary_integral_eq
    (hbdy : ConvexBoundaryGeometry) {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ) (M : Matrix (Fin n) (Fin n) ℝ) :
    let W := mkWhitenData hρ
    let B := hbdy.data hn hρ.body
    let B' := hbdy.data hn W.tilted.body
    let a := LogConcaveEntropy278.Affine.mean ρ
    let C := LogConcaveEntropy278.Affine.cov ρ
    let M' := (CFC.sqrt C)⁻¹ * M * CFC.sqrt C
    (∫ x, (dot (B.ν x) (M.mulVec (x - a))) ^ 2 / dot (B.ν x) (x - a) *
        tiltedExt P b Z x ∂B.dS) =
      ∫ y, (dot (B'.ν y) (M'.mulVec y)) ^ 2 / dot (B'.ν y) y *
        tiltedExt W.P' W.b' W.Z' y ∂B'.dS := by
  intro W B B' a C M'
  have hlog := tiltedBody_toLogConcave hρ
  have hC : C.PosDef := hlog.positive_covariance
  set S := CFC.sqrt C
  have hS : S.PosDef := posDef_sqrt hC
  have hS_symm : S.transpose = S := posSemidef_transpose_eq hS.posSemidef
  have hS_det_pos : 0 < S.det := hS.det_pos
  have hS_unit : IsUnit S.det := hS_det_pos.ne'.isUnit
  have hSinv_symm : S⁻¹.transpose = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_symm]
  -- Define nonnegative real integrands on `K` and `K'`:
  let φ_r : Vec n → ℝ := fun x =>
    (dot (B.ν x) (M.mulVec (x - a))) ^ 2 / dot (B.ν x) (x - a) * tiltedExt P b Z x
  let ψ_r : Vec n → ℝ := fun y =>
    (dot (B'.ν y) (M'.mulVec y)) ^ 2 / dot (B'.ν y) y * tiltedExt W.P' W.b' W.Z' y
  -- Both `φ_r` and `ψ_r` are integrable and a.e. nonnegative:
  have hφ_int : Integrable φ_r B.dS := by
    refine tiltedBody_boundary_quotient_integrable hn hρ B (fun x => M.mulVec (x - a)) ?_ ?_
    · exact (M.mulVecLin.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)).measurable
    · obtain ⟨R, hR⟩ := hρ.body.1.isBounded.exists_norm_le
      refine ⟨frobNormSq M * ((n : ℝ) * (R + ‖a‖) ^ 2), fun x hx => ?_⟩
      refine (euclidNormSq_mulVec_le M (x - a)).trans
        (mul_le_mul_of_nonneg_left ?_ (frobNormSq_nonneg M))
      calc euclidNormSq (x - a)
          ≤ ∑ _i : Fin n, (R + ‖a‖) ^ 2 := Finset.sum_le_sum fun i _ => by
            have hxi : |(x - a) i| ≤ R + ‖a‖ := by
              have h1 : |(x - a) i| ≤ ‖x - a‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - a) i
              exact h1.trans ((norm_sub_le x a).trans (add_le_add (hR x hx) le_rfl))
            nlinarith [sq_abs ((x - a) i), abs_nonneg ((x - a) i),
              show (0 : ℝ) ≤ R + ‖a‖ by linarith [norm_nonneg x, hR x hx, norm_nonneg a]]
        _ = (n : ℝ) * (R + ‖a‖) ^ 2 := by simp
  have hψ_int : Integrable ψ_r B'.dS := by
    have hmean0 : ∀ y, y - LogConcaveEntropy278.Affine.mean W.ρ' = y := fun y => by
      rw [W.mean_zero, sub_zero]
    have hEq : ψ_r = fun y =>
        (dot (B'.ν y) (M'.mulVec (y - LogConcaveEntropy278.Affine.mean W.ρ'))) ^ 2 /
          dot (B'.ν y) (y - LogConcaveEntropy278.Affine.mean W.ρ') *
            tiltedExt W.P' W.b' W.Z' y := by
      funext y; simp only [ψ_r, hmean0]
    rw [hEq]
    refine tiltedBody_boundary_quotient_integrable hn W.tilted B' (fun y => M'.mulVec (y - 0))
      ?_ ?_ |>.congr (.of_forall fun y => by simp [W.mean_zero])
    · exact (M'.mulVecLin.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)).measurable
    · obtain ⟨R, hR⟩ := W.tilted.body.1.isBounded.exists_norm_le
      refine ⟨frobNormSq M' * ((n : ℝ) * R ^ 2), fun y hy => ?_⟩
      rw [sub_zero]
      refine (euclidNormSq_mulVec_le M' y).trans
        (mul_le_mul_of_nonneg_left ?_ (frobNormSq_nonneg M'))
      calc euclidNormSq y
          ≤ ∑ _i : Fin n, R ^ 2 := Finset.sum_le_sum fun i _ => by
            have hyi : |y i| ≤ R :=
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i : |y i| ≤ ‖y‖).trans (hR y hy)
            nlinarith [sq_abs (y i), abs_nonneg (y i),
              show (0 : ℝ) ≤ R by linarith [norm_nonneg y, hR y hy]]
        _ = (n : ℝ) * R ^ 2 := by simp
  have hφ_nn : ∀ᵐ x ∂B.dS, 0 ≤ φ_r x := by
    obtain ⟨δ, hδ, hδ_ae⟩ := tiltedBody_ae_dot_nu_sub_mean_pos hn hρ B
    filter_upwards [hδ_ae] with x hx
    exact mul_nonneg (div_nonneg (sq_nonneg _) (hδ.trans_le hx).le)
      (tiltedExt_pos P b hρ.posZ x).le
  have hψ_nn : ∀ᵐ y ∂B'.dS, 0 ≤ ψ_r y := by
    obtain ⟨δ, hδ, hδ_ae⟩ := tiltedBody_ae_dot_nu_sub_mean_pos hn W.tilted B'
    filter_upwards [hδ_ae] with y hy
    rw [W.mean_zero, sub_zero] at hy
    exact mul_nonneg (div_nonneg (sq_nonneg _) (hδ.trans_le hy).le)
      (tiltedExt_pos W.P' W.b' W.tilted.posZ y).le
  -- Prove the lintegrals of `ENNReal.ofReal ∘ φ_r` and `ENNReal.ofReal ∘ ψ_r` are equal!
  suffices hlint : (∫⁻ x, ENNReal.ofReal (φ_r x) ∂B.dS) = ∫⁻ y, ENNReal.ofReal (ψ_r y) ∂B'.dS by
    have h1 := ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn
    have h2 := ofReal_integral_eq_lintegral_ofReal hψ_int hψ_nn
    have hnn1 : 0 ≤ ∫ x, φ_r x ∂B.dS := integral_nonneg_of_ae hφ_nn
    have hnn2 : 0 ≤ ∫ y, ψ_r y ∂B'.dS := integral_nonneg_of_ae hψ_nn
    rw [← ENNReal.toReal_ofReal hnn1, ← ENNReal.toReal_ofReal hnn2, h1, h2, hlint]
  -- Step A: Transport `B.aeRegular` from `B.dS` to `B'.dS` via `affineSurfaceIntegral`:
  have hreg_pull : ∀ᵐ y ∂B'.dS, ∀ u : Vec n, euclidNorm u = 1 →
      (∀ z ∈ K, dot u z ≤ dot u (a + S.mulVec y)) → u = B.ν (a + S.mulVec y) := by
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null
      (mem_ae_iff.mp B.aeRegular)
    have hpush := hbdy.affineSurfaceIntegral hn hρ.body W.tilted.body a S hS_det_pos.ne' W.K'_eq
      (N.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hN_meas)
    have hlhs0 : (∫⁻ x, N.indicator (fun _ => (1 : ℝ≥0∞)) x ∂B.dS) = 0 := by
      rw [lintegral_indicator hN_meas, setLIntegral_one, hN_zero]
    rw [hlhs0] at hpush
    have hae0 := (lintegral_eq_zero_iff (by
      have hT_meas : Measurable (fun y : Vec n => a + S.mulVec y) :=
        (continuous_const.add S.mulVecLin.continuous_of_finiteDimensional).measurable
      have h1 : Measurable (fun y : Vec n => N.indicator (fun _ => (1 : ℝ≥0∞)) (a + S.mulVec y)) :=
        (measurable_const.indicator hN_meas).comp hT_meas
      have h2 : Measurable (fun y : Vec n =>
          ENNReal.ofReal (|S.det| * euclidNorm (S.transpose⁻¹.mulVec (B'.ν y)))) := by
        apply ENNReal.measurable_ofReal.comp
        apply measurable_const.mul
        apply Real.continuous_sqrt.measurable.comp
        exact Finset.measurable_sum _ fun i _ =>
          ((measurable_pi_apply i).comp
            (S.transpose⁻¹.mulVecLin.continuous_of_finiteDimensional.measurable.comp
              B'.measNu)).pow_const 2
      exact h1.mul h2)).mp hpush.symm
    filter_upwards [hae0, B'.aeUnit] with y hy0 hunit
    have hvec_ne : S.transpose⁻¹.mulVec (B'.ν y) ≠ 0 := by
      intro hz
      have hnu0 : B'.ν y = 0 := by
        calc B'.ν y = (S.transpose * S.transpose⁻¹).mulVec (B'.ν y) := by
              rw [hS_symm, Matrix.mul_nonsing_inv _ hS_unit, Matrix.one_mulVec]
          _ = S.transpose.mulVec (S.transpose⁻¹.mulVec (B'.ν y)) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hz, Matrix.mulVec_zero]
      have : euclidNorm (B'.ν y) = 0 := by simp [hnu0, euclidNorm, euclidNormSq]
      linarith
    have hnorm_pos : 0 < euclidNorm (S.transpose⁻¹.mulVec (B'.ν y)) := by
      apply Real.sqrt_pos.mpr
      by_contra hle
      push Not at hle
      have h0 : euclidNormSq (S.transpose⁻¹.mulVec (B'.ν y)) = 0 :=
        le_antisymm hle (euclidNormSq_nonneg _)
      apply hvec_ne; ext i
      have hi : (S.transpose⁻¹.mulVec (B'.ν y) i) ^ 2 ≤ 0 := by
        rw [← h0]; exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
    have hwt_pos : ENNReal.ofReal (|S.det| * euclidNorm (S.transpose⁻¹.mulVec (B'.ν y))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos (abs_pos.mpr hS_det_pos.ne') hnorm_pos)).ne'
    have hind0 : N.indicator (fun _ => (1 : ℝ≥0∞)) (a + S.mulVec y) = 0 := by
      rcases mul_eq_zero.mp hy0 with h | h
      · exact h
      · exact absurd h hwt_pos
    have hnotN : a + S.mulVec y ∉ N := fun hmem => by
      simp [Set.indicator_of_mem hmem] at hind0
    have hnotE : a + S.mulVec y ∉ {x | ¬ ∀ u : Vec n, euclidNorm u = 1 →
        (∀ z ∈ K, dot u z ≤ dot u x) → u = B.ν x} := fun hmem => hnotN (hN_sub hmem)
    simpa only [Set.mem_ofPred_eq, not_not] using hnotE
  -- Step B: Deduce a.e. normal formula `B.ν (a + S y) = c(y)⁻¹ • S⁻¹ (B'.ν y)`!
  have hnu_eq : ∀ᵐ y ∂B'.dS,
      0 < euclidNorm (S⁻¹.mulVec (B'.ν y)) ∧
      B.ν (a + S.mulVec y) =
        (euclidNorm (S⁻¹.mulVec (B'.ν y)))⁻¹ • S⁻¹.mulVec (B'.ν y) := by
    filter_upwards [hreg_pull, B'.aeUnit, B'.aeSupporting] with y hreg hunit hsupp
    set w := S⁻¹.mulVec (B'.ν y)
    have hw_ne : w ≠ 0 := by
      intro hz
      have hnu0 : B'.ν y = 0 := by
        calc B'.ν y = (S * S⁻¹).mulVec (B'.ν y) := by
              rw [Matrix.mul_nonsing_inv _ hS_unit, Matrix.one_mulVec]
          _ = S.mulVec w := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hz, Matrix.mulVec_zero]
      have : euclidNorm (B'.ν y) = 0 := by simp [hnu0, euclidNorm, euclidNormSq]
      linarith
    have hc_pos : 0 < euclidNorm w := by
      apply Real.sqrt_pos.mpr
      by_contra hle
      push Not at hle
      have h0 : euclidNormSq w = 0 := le_antisymm hle (euclidNormSq_nonneg _)
      apply hw_ne; ext i
      have hi : w i ^ 2 ≤ 0 := by
        rw [← h0]; exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
    refine ⟨hc_pos, ?_⟩
    symm
    apply hreg ((euclidNorm w)⁻¹ • w)
    · change Real.sqrt (euclidNormSq ((euclidNorm w)⁻¹ • w)) = 1
      have hsq : euclidNormSq ((euclidNorm w)⁻¹ • w) = 1 := by
        simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        change (euclidNorm w)⁻¹ ^ 2 * euclidNormSq w = 1
        rw [← euclidNorm_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc_pos.ne')]
      rw [hsq, Real.sqrt_one]
    · intro z hz
      rw [dot_smul_left, dot_smul_left]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc_pos.le)
      set yz := S⁻¹.mulVec (z - a)
      have hyz_mem : yz ∈ W.K' := by
        rw [W.K'_eq]; change a + S.mulVec (S⁻¹.mulVec (z - a)) ∈ K
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_unit, Matrix.one_mulVec,
          add_sub_cancel]
        exact hz
      have hle := hsupp yz hyz_mem
      have h1 : dot w z = dot (B'.ν y) yz + dot (B'.ν y) (S⁻¹.mulVec a) := by
        change dot (S⁻¹.mulVec (B'.ν y)) z = _
        rw [dot_mulVec_transpose, hSinv_symm]
        have hz_eq : S⁻¹.mulVec z = yz + S⁻¹.mulVec a := by
          simp only [yz, Matrix.mulVec_sub, sub_add_cancel]
        rw [hz_eq, dot_comm, dot_add_left, dot_comm yz, dot_comm (S⁻¹.mulVec a)]
      have h2 : dot w (a + S.mulVec y) = dot (B'.ν y) y + dot (B'.ν y) (S⁻¹.mulVec a) := by
        change dot (S⁻¹.mulVec (B'.ν y)) (a + S.mulVec y) = _
        rw [dot_mulVec_transpose, hSinv_symm, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hS_unit, Matrix.one_mulVec, dot_comm, dot_add_left,
          dot_comm y, dot_comm (S⁻¹.mulVec a), add_comm]
      linarith
  -- Step C: Apply `affineSurfaceIntegral` to `ENNReal.ofReal ∘ φ_r` and simplify a.e.!
  have hφ_meas : Measurable (fun x => ENNReal.ofReal (φ_r x)) := by
    apply ENNReal.measurable_ofReal.comp
    have hdot1 : Measurable (fun x => dot (B.ν x) (M.mulVec (x - a))) :=
      Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp B.measNu).mul
          ((measurable_pi_apply i).comp
            (M.mulVecLin.continuous_of_finiteDimensional.comp
              (continuous_id.sub continuous_const)).measurable)
    have hdot2 : Measurable (fun x => dot (B.ν x) (x - a)) :=
      Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp B.measNu).mul
          ((measurable_pi_apply i).comp (measurable_id.sub measurable_const))
    exact ((hdot1.pow_const 2).div hdot2).mul (tiltedExt_continuous P b Z).measurable
  rw [hbdy.affineSurfaceIntegral hn hρ.body W.tilted.body a S hS_det_pos.ne' W.K'_eq _ hφ_meas]
  refine lintegral_congr_ae ?_
  filter_upwards [hnu_eq, hψ_nn] with y ⟨hc_pos, hnu⟩ _
  set c := euclidNorm (S⁻¹.mulVec (B'.ν y))
  have hwt_nn : 0 ≤ |S.det| * euclidNorm (S.transpose⁻¹.mulVec (B'.ν y)) :=
    mul_nonneg (abs_nonneg _) (euclidNorm_nonneg _)
  rw [← ENNReal.ofReal_mul' hwt_nn]
  congr 1
  simp only [φ_r, ψ_r, add_sub_cancel_left, hnu, hS_symm, abs_of_pos hS_det_pos]
  have hnum : dot (c⁻¹ • S⁻¹.mulVec (B'.ν y)) (M.mulVec (S.mulVec y)) =
      c⁻¹ * dot (B'.ν y) (M'.mulVec y) := by
    rw [dot_smul_left, dot_mulVec_transpose, hSinv_symm, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  have hden : dot (c⁻¹ • S⁻¹.mulVec (B'.ν y)) (S.mulVec y) = c⁻¹ * dot (B'.ν y) y := by
    rw [dot_smul_left, dot_mulVec_transpose, hSinv_symm, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hS_unit, Matrix.one_mulVec]
  have htilt : tiltedExt P b Z (a + S.mulVec y) = S.det⁻¹ * tiltedExt W.P' W.b' W.Z' y := by
    rw [W.tiltedExt_eq y, inv_mul_cancel_left₀ hS_det_pos.ne']
  rw [hnum, hden, htilt]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hd_ne : S.det ≠ 0 := hS_det_pos.ne'
  change (c⁻¹ * dot (B'.ν y) (M'.mulVec y)) ^ 2 / (c⁻¹ * dot (B'.ν y) y) *
      (S.det⁻¹ * tiltedExt W.P' W.b' W.Z' y) * (S.det * c) =
    dot (B'.ν y) (M'.mulVec y) ^ 2 / dot (B'.ν y) y * tiltedExt W.P' W.b' W.Z' y
  field_simp [hc_ne, hd_ne]

/-! ## Section 3: Reusable Integral Gronwall Lemma -/

/-- Homogeneous integral Gronwall lemma: if `0 ≤ d(t) ≤ α ∫_0^t d(s) ds` on `[0, T]` with
`d` integrable on `(0, T]`, then `d = 0` on `[0, T]`. -/
theorem gronwall_zero {T α : ℝ} (_hT : 0 ≤ T) (hα : 0 ≤ α) {d : ℝ → ℝ}
    (hd_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ d t)
    (hd_int : IntegrableOn d (Set.Ioc 0 T) volume)
    (hd_le : ∀ t ∈ Set.Icc 0 T, d t ≤ α * ∫ s in Set.Ioc 0 t, d s) :
    ∀ t ∈ Set.Icc 0 T, d t = 0 := by
  set M : ℝ := ∫ s in Set.Ioc 0 T, d s
  have hM_nn : 0 ≤ M :=
    setIntegral_nonneg measurableSet_Ioc fun s hs => hd_nn s ⟨hs.1.le, hs.2⟩
  have hstep : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T,
      d t ≤ (α * M) * (α * t) ^ k / (Nat.factorial k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      refine (hd_le t ht).trans (mul_le_mul_of_nonneg_left ?_ hα)
      exact setIntegral_mono_set hd_int
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hd_nn s ⟨hs.1.le, hs.2⟩)
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))
    | succ k ih =>
      intro t ht
      have hint_d : IntegrableOn d (Set.Ioc 0 t) volume :=
        hd_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
      have hint_pow : IntegrableOn (fun s : ℝ => (α * M) * (α * s) ^ k / (Nat.factorial k : ℝ))
          (Set.Ioc 0 t) volume :=
        ((continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const _).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have hmono : (∫ s in Set.Ioc 0 t, d s) ≤
          ∫ s in Set.Ioc 0 t, (α * M) * (α * s) ^ k / (Nat.factorial k : ℝ) :=
        setIntegral_mono_on hint_d hint_pow measurableSet_Ioc fun s hs =>
          ih s ⟨hs.1.le, hs.2.trans ht.2⟩
      have hcalc : (∫ s in Set.Ioc 0 t, (α * M) * (α * s) ^ k / (Nat.factorial k : ℝ)) =
          (α * M) * α ^ k / (Nat.factorial k : ℝ) * (t ^ (k + 1) / ((k : ℝ) + 1)) := by
        rw [← intervalIntegral.integral_of_le ht.1]
        have hfn : (fun s : ℝ => (α * M) * (α * s) ^ k / (Nat.factorial k : ℝ)) =
            fun s => ((α * M) * α ^ k / (Nat.factorial k : ℝ)) * s ^ k := by
          funext s; rw [mul_pow]; ring
        rw [hfn, intervalIntegral.integral_const_mul, integral_pow]
        simp [zero_pow (Nat.succ_ne_zero k)]
      refine (hd_le t ht).trans ((mul_le_mul_of_nonneg_left hmono hα).trans ?_)
      rw [hcalc]
      refine le_of_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ]
      have hk1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk2 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1, hk2]; ring
  intro t ht
  apply le_antisymm _ (hd_nn t ht)
  have htend : Tendsto (fun k : ℕ => (α * M) * (α * t) ^ k / (Nat.factorial k : ℝ))
      atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial (α * t)).tendsto_atTop_zero
    have h1 := h0.const_mul (α * M)
    simp only [mul_zero] at h1
    refine h1.congr fun k => by ring
  exact ge_of_tendsto' htend fun k => hstep k t ht

/-- Comparison Gronwall lemma: if `φ` satisfies `φ(t) ≤ φ₀ + ∫_0^t (α φ(s) + g(s)) ds`
and a continuous upper bound `B` satisfies the exact integral equation
`B(t) = φ₀ + ∫_0^t (α B(s) + g(s)) ds` on `[0, T]`, then `φ(t) ≤ B(t)` on `[0, T]`. -/
theorem gronwall_compare {T α φ₀ : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α) {φ g B : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Ioc 0 T) volume)
    (hg_int : IntegrableOn g (Set.Ioc 0 T) volume)
    (hB_cont : Continuous B)
    (hφ_le : ∀ t ∈ Set.Icc 0 T, φ t ≤ φ₀ + ∫ s in Set.Ioc 0 t, (α * φ s + g s))
    (hB_eq : ∀ t ∈ Set.Icc 0 T, B t = φ₀ + ∫ s in Set.Ioc 0 t, (α * B s + g s)) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ B t := by
  let d : ℝ → ℝ := fun s => max 0 (φ s - B s)
  have hB_int : IntegrableOn B (Set.Ioc 0 T) volume :=
    hB_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hd_int : IntegrableOn d (Set.Ioc 0 T) volume :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).sup
      (hφ_int.sub hB_int)
  have hd_zero := gronwall_zero hT hα (d := d) (fun _ _ => le_max_left _ _) hd_int fun t ht => by
    have hφ_t : IntegrableOn φ (Set.Ioc 0 t) volume := hφ_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hB_t : IntegrableOn B (Set.Ioc 0 t) volume := hB_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hg_t : IntegrableOn g (Set.Ioc 0 t) volume := hg_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hd_t : IntegrableOn d (Set.Ioc 0 t) volume := hd_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hdiff : φ t - B t ≤ α * ∫ s in Set.Ioc 0 t, d s := by
      have h1 := hφ_le t ht
      have h2 := hB_eq t ht
      have hsub : (∫ s in Set.Ioc 0 t, (α * φ s + g s)) -
          (∫ s in Set.Ioc 0 t, (α * B s + g s)) =
          α * ∫ s in Set.Ioc 0 t, (φ s - B s) := by
        rw [← integral_sub (f := fun s => α * φ s + g s) (g := fun s => α * B s + g s)
          ((hφ_t.const_mul α).add hg_t) ((hB_t.const_mul α).add hg_t)]
        have hfn : (fun s => (α * φ s + g s) - (α * B s + g s)) = fun s => α * (φ s - B s) := by
          funext s; ring
        rw [hfn, integral_const_mul]
      have hmono : (∫ s in Set.Ioc 0 t, (φ s - B s)) ≤ ∫ s in Set.Ioc 0 t, d s :=
        setIntegral_mono_on (hφ_t.sub hB_t) hd_t measurableSet_Ioc fun s _ => le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left hmono hα
      linarith
    have hrhs_nn : 0 ≤ α * ∫ s in Set.Ioc 0 t, d s :=
      mul_nonneg hα (setIntegral_nonneg measurableSet_Ioc fun s _ => le_max_left _ _)
    exact max_le hrhs_nn hdiff
  intro t ht
  have h0 : max 0 (φ t - B t) = 0 := hd_zero t ht
  have hle : φ t - B t ≤ 0 := (le_max_right 0 (φ t - B t)).trans h0.le
  linarith

/-- Specialization of `gronwall_compare` to constant forcing `g(s) = c` and `α > 0`:
`B(t) = φ₀ e^{α t} + (c / α) (e^{α t} - 1)`. -/
theorem gronwall_exp_const {T α φ₀ c : ℝ} (hT : 0 ≤ T) (hα : 0 < α) {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Ioc 0 T) volume)
    (hφ_le : ∀ t ∈ Set.Icc 0 T, φ t ≤ φ₀ + ∫ s in Set.Ioc 0 t, (α * φ s + c)) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ φ₀ * Real.exp (α * t) + c / α * (Real.exp (α * t) - 1) := by
  let B : ℝ → ℝ := fun t => φ₀ * Real.exp (α * t) + c / α * (Real.exp (α * t) - 1)
  refine gronwall_compare hT hα.le hφ_int
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
    (by fun_prop) hφ_le ?_
  intro t ht
  rw [← intervalIntegral.integral_of_le ht.1]
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt B (α * B s + c) s := fun s _ => by
    have h1 : HasDerivAt (fun r => Real.exp (α * r)) (α * Real.exp (α * s)) s := by
      have := ((hasDerivAt_id s).const_mul α).exp
      simpa [mul_comm] using this
    have h2 : HasDerivAt B (φ₀ * (α * Real.exp (α * s)) + c / α * (α * Real.exp (α * s))) s := by
      exact (h1.const_mul φ₀).fun_add ((h1.sub_const 1).const_mul (c / α))
    refine h2.congr_deriv ?_
    dsimp only [B]
    field_simp [hα.ne']
    ring
  have hint : IntervalIntegrable (fun s => α * B s + c) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [B]

/-- Specialization of `gronwall_compare` to `α = 17`, `φ₀ = 0`, `g(s) = 2 * R₀ * exp(16 * s)`:
`B(t) = 2 * R₀ * (exp(17 * t) - exp(16 * t))`. -/
theorem gronwall_J_bound {T R₀ : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Ioc 0 T) volume)
    (hφ_le : ∀ t ∈ Set.Icc 0 T,
      φ t ≤ 0 + ∫ s in Set.Ioc 0 t, (17 * φ s + 2 * R₀ * Real.exp (16 * s))) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ 2 * R₀ * (Real.exp (17 * t) - Real.exp (16 * t)) := by
  let B : ℝ → ℝ := fun t => 2 * R₀ * (Real.exp (17 * t) - Real.exp (16 * t))
  refine gronwall_compare hT (by norm_num : (0 : ℝ) ≤ 17) hφ_int
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (by fun_prop) hφ_le ?_
  intro t ht
  rw [zero_add, ← intervalIntegral.integral_of_le ht.1]
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt B (17 * B s + 2 * R₀ * Real.exp (16 * s)) s := fun s _ => by
    have h17 : HasDerivAt (fun r => Real.exp (17 * r)) (17 * Real.exp (17 * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (17 : ℝ)).exp
    have h16 : HasDerivAt (fun r => Real.exp (16 * r)) (16 * Real.exp (16 * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (16 : ℝ)).exp
    have hB := (h17.sub h16).const_mul (2 * R₀)
    refine hB.congr_deriv ?_
    dsimp only [B]; ring
  have hint : IntervalIntegrable (fun s => 17 * B s + 2 * R₀ * Real.exp (16 * s)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [B]

/-! ## Section 4: `HasFDerivAt` Building Blocks on `EldanState n` -/

section StateDerivs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order Fréchet derivative of `z ↦ (ℓ z) ^ p` for `p : ℕ` (`1 ≤ p`). -/
theorem clm_pow_hasFDeriv2 (ℓ : E →L[ℝ] ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ (DΦ : E → E →L[ℝ] ℝ) (D2Φ : E → E →L[ℝ] (E →L[ℝ] ℝ)),
      (∀ z, HasFDerivAt (fun y => (ℓ y) ^ p) (DΦ z) z) ∧
      (∀ z, HasFDerivAt DΦ (D2Φ z) z) ∧
      (∀ v w, Continuous (fun z => D2Φ z v w)) ∧
      (∀ z v, DΦ z v = (p : ℝ) * (ℓ z) ^ (p - 1) * ℓ v) ∧
      (∀ z v, D2Φ z v v = (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (ℓ z) ^ (p - 2) * (ℓ v) ^ 2) := by
  let DΦ : E → E →L[ℝ] ℝ := fun z => ((p : ℝ) * (ℓ z) ^ (p - 1)) • ℓ
  by_cases hp1 : p = 1
  · subst hp1
    refine ⟨DΦ, fun _ => 0, ?_, ?_, fun _ _ => continuous_const, ?_, ?_⟩
    · intro z
      have hfn : (fun y : E => (ℓ y) ^ 1) = fun y => ℓ y := by funext y; simp
      rw [hfn]
      simpa [DΦ] using ℓ.hasFDerivAt (x := z)
    · intro z
      have hfn : DΦ = fun _ => ℓ := by funext y; simp [DΦ]
      rw [hfn]
      exact hasFDerivAt_const ℓ z
    · intro z v; simp [DΦ]
    · intro z v; simp
  · have hp2 : 2 ≤ p := by omega
    let D2Φ : E → E →L[ℝ] (E →L[ℝ] ℝ) := fun z =>
      (((p : ℝ) * ((p - 1 : ℕ) : ℝ) * (ℓ z) ^ (p - 2)) • ℓ).smulRight ℓ
    refine ⟨DΦ, D2Φ, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      have h1 : HasFDerivAt (fun y : E => ℓ y) ℓ z := ℓ.hasFDerivAt
      have h2 : HasDerivAt (fun r : ℝ => r ^ p) ((p : ℝ) * (ℓ z) ^ (p - 1)) (ℓ z) :=
        hasDerivAt_pow p (ℓ z)
      exact h2.comp_hasFDerivAt z h1
    · intro z
      have h1 : HasFDerivAt (fun y : E => ℓ y) ℓ z := ℓ.hasFDerivAt
      have h2 : HasDerivAt (fun r : ℝ => (p : ℝ) * r ^ (p - 1))
          ((p : ℝ) * (((p - 1 : ℕ) : ℝ) * (ℓ z) ^ (p - 1 - 1))) (ℓ z) :=
        (hasDerivAt_pow (p - 1) (ℓ z)).const_mul (p : ℝ)
      have h3 : HasFDerivAt (fun y : E => (p : ℝ) * (ℓ y) ^ (p - 1))
          (((p : ℝ) * ((p - 1 : ℕ) : ℝ) * (ℓ z) ^ (p - 2)) • ℓ) z := by
        have hcomp := h2.comp_hasFDerivAt z h1
        have heq : (p : ℝ) * (((p - 1 : ℕ) : ℝ) * (ℓ z) ^ (p - 1 - 1)) =
            (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (ℓ z) ^ (p - 2) := by
          have : p - 1 - 1 = p - 2 := by omega
          rw [this]; ring
        rwa [heq] at hcomp
      exact h3.smul_const ℓ
    · intro v w
      have hfn : (fun z => D2Φ z v w) =
          fun z => ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * (ℓ z) ^ (p - 2)) * (ℓ v * ℓ w) := by
        funext z; simp [D2Φ]; ring
      rw [hfn]
      exact (continuous_const.mul (ℓ.continuous.pow (p - 2))).mul continuous_const
    · intro z v; simp [DΦ]
    · intro z v; simp [D2Φ, sq]; ring

/-- Second-order Fréchet derivative of a product of two CLMs `z ↦ (ℓ₁ z) * (ℓ₂ z)`. -/
theorem clm_mul_hasFDeriv2 (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) :
    ∃ (DΦ : E → E →L[ℝ] ℝ) (D2Φ : E → E →L[ℝ] (E →L[ℝ] ℝ)),
      (∀ z, HasFDerivAt (fun y => ℓ₁ y * ℓ₂ y) (DΦ z) z) ∧
      (∀ z, HasFDerivAt DΦ (D2Φ z) z) ∧
      (∀ v w, Continuous (fun z => D2Φ z v w)) ∧
      (∀ z v, DΦ z v = ℓ₁ z * ℓ₂ v + ℓ₂ z * ℓ₁ v) ∧
      (∀ z v, D2Φ z v v = 2 * (ℓ₁ v * ℓ₂ v)) := by
  let DΦ : E → E →L[ℝ] ℝ := fun z => (ℓ₁ z) • ℓ₂ + (ℓ₂ z) • ℓ₁
  let D2Φ : E → E →L[ℝ] (E →L[ℝ] ℝ) := fun _ => ℓ₁.smulRight ℓ₂ + ℓ₂.smulRight ℓ₁
  refine ⟨DΦ, D2Φ, ?_, ?_, fun _ _ => by dsimp only [D2Φ]; exact continuous_const, ?_, ?_⟩
  · intro z
    exact ℓ₁.hasFDerivAt.mul ℓ₂.hasFDerivAt
  · intro z
    exact (ℓ₁.hasFDerivAt.smul_const ℓ₂).add (ℓ₂.hasFDerivAt.smul_const ℓ₁)
  · intro z v; simp [DΦ]
  · intro z v; simp [D2Φ]; ring

/-- Second-order Fréchet derivative of a product of three CLMs `z ↦ ℓ₁ z * ℓ₂ z * ℓ₃ z`. -/
theorem clm_mul3_hasFDeriv2 (ℓ₁ ℓ₂ ℓ₃ : E →L[ℝ] ℝ) :
    ∃ (DΦ : E → E →L[ℝ] ℝ) (D2Φ : E → E →L[ℝ] (E →L[ℝ] ℝ)),
      (∀ z, HasFDerivAt (fun y => ℓ₁ y * ℓ₂ y * ℓ₃ y) (DΦ z) z) ∧
      (∀ z, HasFDerivAt DΦ (D2Φ z) z) ∧
      (∀ z v, DΦ z v = ℓ₂ z * ℓ₃ z * ℓ₁ v + ℓ₁ z * ℓ₃ z * ℓ₂ v + ℓ₁ z * ℓ₂ z * ℓ₃ v) ∧
      (∀ z v, D2Φ z v v = 2 * (ℓ₃ z * ℓ₁ v * ℓ₂ v + ℓ₂ z * ℓ₁ v * ℓ₃ v + ℓ₁ z * ℓ₂ v * ℓ₃ v)) := by
  let DΦ : E → E →L[ℝ] ℝ := fun z =>
    (ℓ₂ z * ℓ₃ z) • ℓ₁ + (ℓ₁ z * ℓ₃ z) • ℓ₂ + (ℓ₁ z * ℓ₂ z) • ℓ₃
  let D2Φ : E → E →L[ℝ] (E →L[ℝ] ℝ) := fun z =>
    ((ℓ₂ z) • ℓ₃ + (ℓ₃ z) • ℓ₂).smulRight ℓ₁ +
    ((ℓ₁ z) • ℓ₃ + (ℓ₃ z) • ℓ₁).smulRight ℓ₂ +
    ((ℓ₁ z) • ℓ₂ + (ℓ₂ z) • ℓ₁).smulRight ℓ₃
  refine ⟨DΦ, D2Φ, ?_, ?_, ?_, ?_⟩
  · intro z
    have h12 := ℓ₁.hasFDerivAt.mul ℓ₂.hasFDerivAt (x := z)
    have h123 := h12.mul ℓ₃.hasFDerivAt
    convert h123 using 1
    ext v
    simp [DΦ]; ring
  · intro z
    have h23 := (ℓ₂.hasFDerivAt.mul ℓ₃.hasFDerivAt (x := z)).smul_const ℓ₁
    have h13 := (ℓ₁.hasFDerivAt.mul ℓ₃.hasFDerivAt (x := z)).smul_const ℓ₂
    have h12 := (ℓ₁.hasFDerivAt.mul ℓ₂.hasFDerivAt (x := z)).smul_const ℓ₃
    exact (h23.add h13).add h12
  · intro z v; simp [DΦ]
  · intro z v; simp [D2Φ]; ring

/-- Matrix-typed component accessors on `EldanState n` (definitionally identical to tuple
projections, so matrix dot-notation works cleanly). -/
abbrev stH {n : ℕ} (z : EldanState n) : Matrix (Fin n) (Fin n) ℝ := z.2.1
abbrev stA {n : ℕ} (z : EldanState n) : Matrix (Fin n) (Fin n) ℝ := z.2.2.2.1
abbrev stL {n : ℕ} (z : EldanState n) : Matrix (Fin n) (Fin n) ℝ := z.2.2.2.2.1

/-- Coordinate continuous linear functionals on `EldanState n`. -/
def clmθ {n : ℕ} (i : Fin n) : EldanState n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ _ _)

def clmH {n : ℕ} (i j : Fin n) : EldanState n →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def clmm {n : ℕ} (i : Fin n) : EldanState n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

def clmA {n : ℕ} (i j : Fin n) : EldanState n →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

def clmL {n : ℕ} (i j : Fin n) : EldanState n →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))

def clmf {n : ℕ} : EldanState n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

def clmTrL (n : ℕ) : EldanState n →L[ℝ] ℝ :=
  ∑ i : Fin n, clmL i i

def clmMm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : EldanState n →L[ℝ] ℝ :=
  ∑ j : Fin n, (M i j) • clmm j

@[simp] theorem clmθ_apply {n : ℕ} (i : Fin n) (z : EldanState n) : clmθ i z = z.1 i := rfl
@[simp] theorem clmH_apply {n : ℕ} (i j : Fin n) (z : EldanState n) : clmH i j z = z.2.1 i j := rfl
@[simp] theorem clmm_apply {n : ℕ} (i : Fin n) (z : EldanState n) : clmm i z = z.2.2.1 i := rfl
@[simp] theorem clmA_apply {n : ℕ} (i j : Fin n) (z : EldanState n) : clmA i j z = z.2.2.2.1 i j := rfl
@[simp] theorem clmL_apply {n : ℕ} (i j : Fin n) (z : EldanState n) : clmL i j z = z.2.2.2.2.1 i j := rfl
@[simp] theorem clmf_apply {n : ℕ} (z : EldanState n) : clmf z = z.2.2.2.2.2 := rfl

@[simp] theorem clmTrL_apply {n : ℕ} (z : EldanState n) :
    clmTrL n z = (stL z).trace := by
  simp [clmTrL, Matrix.trace, Matrix.diag]

@[simp] theorem clmMm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (z : EldanState n) :
    clmMm M i z = M.mulVec z.2.2.1 i := by
  simp [clmMm, Matrix.mulVec, dotProduct]

/-- Second-order Fréchet derivative of `Φ_param(z) = euclidNormSq z.1 + frobNormSq z.2.1`. -/
theorem hasFDeriv2_param (n : ℕ) :
    ∃ (DΦ : EldanState n → EldanState n →L[ℝ] ℝ)
      (D2Φ : EldanState n → EldanState n →L[ℝ] (EldanState n →L[ℝ] ℝ)),
      (∀ z, HasFDerivAt (fun y : EldanState n => euclidNormSq y.1 + frobNormSq (stH y)) (DΦ z) z) ∧
      (∀ z, HasFDerivAt DΦ (D2Φ z) z) ∧
      (∀ v w, Continuous (fun z => D2Φ z v w)) ∧
      (∀ z v, DΦ z v = 2 * dot z.1 v.1 + 2 * ∑ i, ∑ j, z.2.1 i j * v.2.1 i j) ∧
      (∀ z v, D2Φ z v v = 2 * (euclidNormSq v.1 + frobNormSq (stH v))) := by
  let DΦ : EldanState n → EldanState n →L[ℝ] ℝ := fun z =>
    (∑ i : Fin n, (2 * clmθ i z) • clmθ i) +
    (∑ i : Fin n, ∑ j : Fin n, (2 * clmH i j z) • clmH i j)
  let D2Φ : EldanState n → EldanState n →L[ℝ] (EldanState n →L[ℝ] ℝ) := fun _ =>
    (∑ i : Fin n, ((2 : ℝ) • clmθ i).smulRight (clmθ i)) +
    (∑ i : Fin n, ∑ j : Fin n, ((2 : ℝ) • clmH i j).smulRight (clmH i j))
  refine ⟨DΦ, D2Φ, ?_, ?_, fun _ _ => by dsimp only [D2Φ]; exact continuous_const, ?_, ?_⟩
  · intro z
    have h1 : HasFDerivAt (fun y : EldanState n => ∑ i : Fin n, (clmθ i y) ^ 2)
        (∑ i : Fin n, (2 * clmθ i z) • clmθ i) z := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have hsq := (clmθ i).hasFDerivAt.pow 2 (x := z)
      simpa [mul_comm, pow_one] using hsq
    have h2 : HasFDerivAt (fun y : EldanState n => ∑ i : Fin n, ∑ j : Fin n, (clmH i j y) ^ 2)
        (∑ i : Fin n, ∑ j : Fin n, (2 * clmH i j z) • clmH i j) z := by
      refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
      have hsq := (clmH i j).hasFDerivAt.pow 2 (x := z)
      simpa [mul_comm, pow_one] using hsq
    exact h1.fun_add h2
  · intro z
    have h1 : HasFDerivAt (fun y : EldanState n => ∑ i : Fin n, (2 * clmθ i y) • clmθ i)
        (∑ i : Fin n, ((2 : ℝ) • clmθ i).smulRight (clmθ i)) z :=
      HasFDerivAt.fun_sum fun i _ => ((clmθ i).hasFDerivAt.const_mul 2).smul_const (clmθ i)
    have h2 : HasFDerivAt
        (fun y : EldanState n => ∑ i : Fin n, ∑ j : Fin n, (2 * clmH i j y) • clmH i j)
        (∑ i : Fin n, ∑ j : Fin n, ((2 : ℝ) • clmH i j).smulRight (clmH i j)) z :=
      HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
        ((clmH i j).hasFDerivAt.const_mul 2).smul_const (clmH i j)
    exact h1.fun_add h2
  · intro z v
    simp only [DΦ, dot]
    simp [Finset.mul_sum, mul_assoc]
  · intro z v
    simp only [D2Φ, euclidNormSq, frobNormSq, sq]
    simp [Finset.mul_sum, mul_add, mul_assoc]

/-- Second-order Fréchet derivative of `Φ_R(z) = (stL z * M * stA z * Mᵀ).trace`. -/
theorem hasFDeriv2_R {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (DΦ : EldanState n → EldanState n →L[ℝ] ℝ)
      (D2Φ : EldanState n → EldanState n →L[ℝ] (EldanState n →L[ℝ] ℝ)),
      (∀ z, HasFDerivAt (fun y : EldanState n =>
        (stL y * M * stA y * M.transpose).trace) (DΦ z) z) ∧
      (∀ z, HasFDerivAt DΦ (D2Φ z) z) ∧
      (∀ v w, Continuous (fun z => D2Φ z v w)) ∧
      (∀ z v, DΦ z v =
        (stL v * M * stA z * M.transpose).trace +
        (stL z * M * stA v * M.transpose).trace) ∧
      (∀ z v, D2Φ z v v =
        2 * (stL v * M * stA v * M.transpose).trace) := by
  have hexp : ∀ (L A : Matrix (Fin n) (Fin n) ℝ),
      (L * M * A * M.transpose).trace =
        ∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (M j k * M i l) * (L i j * A k l) := fun L A => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  let DΦ : EldanState n → EldanState n →L[ℝ] ℝ := fun z =>
    ∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n,
      (M j k * M i l) • ((clmL i j z) • clmA k l + (clmA k l z) • clmL i j)
  let D2Φ : EldanState n → EldanState n →L[ℝ] (EldanState n →L[ℝ] ℝ) := fun _ =>
    ∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n,
      (M j k * M i l) • ((clmL i j).smulRight (clmA k l) + (clmA k l).smulRight (clmL i j))
  refine ⟨DΦ, D2Φ, ?_, ?_, fun _ _ => by dsimp only [D2Φ]; exact continuous_const, ?_, ?_⟩
  · intro z
    have hfn : (fun y : EldanState n => (stL y * M * stA y * M.transpose).trace) =
        fun y => ∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (M j k * M i l) * (clmL i j y * clmA k l y) := by
      funext y; exact hexp (stL y) (stA y)
    rw [hfn]
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun l _ =>
      HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun j _ => ?_
    exact ((clmL i j).hasFDerivAt.mul (clmA k l).hasFDerivAt).const_mul (M j k * M i l)
  · intro z
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun l _ =>
      HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun j _ => ?_
    exact (((clmL i j).hasFDerivAt.smul_const (clmA k l)).fun_add
      ((clmA k l).hasFDerivAt.smul_const (clmL i j))).const_smul (M j k * M i l)
  · intro z v
    rw [hexp (stL v) (stA z), hexp (stL z) (stA v)]
    simp only [DΦ, ← Finset.sum_add_distrib]
    simp [clmL_apply, clmA_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  · intro z v
    rw [hexp (stL v) (stA v)]
    simp only [D2Φ, Finset.mul_sum]
    simp [clmL_apply, clmA_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- Second-order Fréchet derivative of `Φ_J(z) = quadForm (stL z) (M.mulVec z.2.2.1)`. -/
theorem hasFDeriv2_J {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (DΦ : EldanState n → EldanState n →L[ℝ] ℝ)
      (D2Φ : EldanState n → EldanState n →L[ℝ] (EldanState n →L[ℝ] ℝ)),
      (∀ z, HasFDerivAt (fun y : EldanState n =>
        quadForm (stL y) (M.mulVec y.2.2.1)) (DΦ z) z) ∧
      (∀ z, HasFDerivAt DΦ (D2Φ z) z) ∧
      (∀ v w, Continuous (fun z => D2Φ z v w)) ∧
      (∀ z v, DΦ z v =
        dot (M.mulVec v.2.2.1) ((stL z).mulVec (M.mulVec z.2.2.1)) +
        dot (M.mulVec z.2.2.1) ((stL z).mulVec (M.mulVec v.2.2.1)) +
        dot (M.mulVec z.2.2.1) ((stL v).mulVec (M.mulVec z.2.2.1))) ∧
      (∀ z v, D2Φ z v v =
        2 * (dot (M.mulVec v.2.2.1) ((stL z).mulVec (M.mulVec v.2.2.1)) +
             dot (M.mulVec v.2.2.1) ((stL v).mulVec (M.mulVec z.2.2.1)) +
             dot (M.mulVec z.2.2.1) ((stL v).mulVec (M.mulVec v.2.2.1)))) := by
  have hexp : ∀ (L : Matrix (Fin n) (Fin n) ℝ) (u w : Vec n),
      dot u (L.mulVec w) = ∑ i : Fin n, ∑ j : Fin n, u i * w j * L i j := fun L u w => by
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let DΦ : EldanState n → EldanState n →L[ℝ] ℝ := fun z =>
    ∑ i : Fin n, ∑ j : Fin n,
      ((clmMm M j z * clmL i j z) • clmMm M i +
       (clmMm M i z * clmL i j z) • clmMm M j +
       (clmMm M i z * clmMm M j z) • clmL i j)
  let D2Φ : EldanState n → EldanState n →L[ℝ] (EldanState n →L[ℝ] ℝ) := fun z =>
    ∑ i : Fin n, ∑ j : Fin n,
      (((clmMm M j z) • clmL i j + (clmL i j z) • clmMm M j).smulRight (clmMm M i) +
       ((clmMm M i z) • clmL i j + (clmL i j z) • clmMm M i).smulRight (clmMm M j) +
       ((clmMm M i z) • clmMm M j + (clmMm M j z) • clmMm M i).smulRight (clmL i j))
  refine ⟨DΦ, D2Φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hfn : (fun y : EldanState n => quadForm (stL y) (M.mulVec y.2.2.1)) =
        fun y => ∑ i : Fin n, ∑ j : Fin n, clmMm M i y * clmMm M j y * clmL i j y := by
      funext y
      simp only [quadForm, clmMm_apply, clmL_apply]
      exact hexp (stL y) (M.mulVec y.2.2.1) (M.mulVec y.2.2.1)
    rw [hfn]
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    have h12 := (clmMm M i).hasFDerivAt.mul (clmMm M j).hasFDerivAt (x := z)
    have h123 := h12.mul (clmL i j).hasFDerivAt
    have hderiv_eq :
        ((clmMm M j z * clmL i j z) • clmMm M i +
         (clmMm M i z * clmL i j z) • clmMm M j +
         (clmMm M i z * clmMm M j z) • clmL i j) =
        ((⇑(clmMm M i) * ⇑(clmMm M j)) z • clmL i j +
         (clmL i j z) • ((clmMm M i z) • clmMm M j + (clmMm M j z) • clmMm M i)) := by
      apply ContinuousLinearMap.ext fun v => by simp; ring
    rw [hderiv_eq]
    exact h123
  · intro z
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    have h1 := ((clmMm M j).hasFDerivAt.mul (clmL i j).hasFDerivAt (x := z)).smul_const (clmMm M i)
    have h2 := ((clmMm M i).hasFDerivAt.mul (clmL i j).hasFDerivAt (x := z)).smul_const (clmMm M j)
    have h3 := ((clmMm M i).hasFDerivAt.mul (clmMm M j).hasFDerivAt (x := z)).smul_const (clmL i j)
    exact (h1.fun_add h2).fun_add h3
  · intro v w
    have hfn : (fun z => D2Φ z v w) = fun z =>
        ∑ i : Fin n, ∑ j : Fin n,
          (((clmMm M j z * clmL i j v + clmL i j z * clmMm M j v) * clmMm M i w) +
           ((clmMm M i z * clmL i j v + clmL i j z * clmMm M i v) * clmMm M j w) +
           ((clmMm M i z * clmMm M j v + clmMm M j z * clmMm M i v) * clmL i j w)) := by
      funext z
      simp [D2Φ]
    rw [hfn]
    fun_prop
  · intro z v
    rw [hexp (stL z) (M.mulVec v.2.2.1) (M.mulVec z.2.2.1),
        hexp (stL z) (M.mulVec z.2.2.1) (M.mulVec v.2.2.1),
        hexp (stL v) (M.mulVec z.2.2.1) (M.mulVec z.2.2.1)]
    simp only [DΦ, ← Finset.sum_add_distrib]
    simp [clmMm_apply, clmL_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro z v
    rw [hexp (stL z) (M.mulVec v.2.2.1) (M.mulVec v.2.2.1),
        hexp (stL v) (M.mulVec v.2.2.1) (M.mulVec z.2.2.1),
        hexp (stL v) (M.mulVec z.2.2.1) (M.mulVec v.2.2.1)]
    simp only [D2Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp [clmMm_apply, clmL_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end StateDerivs

/-! ## Section 5: Stopping Times, Third-Moment Bound, Trace Moments, and Nonexplosion -/

section LocalizationCore

theorem stopTime_nonneg {Ω : Type} {t : ℝ} (ht : 0 ≤ t) (τ : Ω → ℝ≥0∞) (ω : Ω) :
    0 ≤ stopTime t τ ω := by
  unfold stopTime
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact ht

theorem stopTime_le {Ω : Type} {t : ℝ} (ht : 0 ≤ t) (τ : Ω → ℝ≥0∞) (ω : Ω) :
    stopTime t τ ω ≤ t := by
  unfold stopTime
  split_ifs with h
  · exact (ENNReal.toReal_le_of_le_ofReal ht h)
  · exact le_rfl

theorem ofReal_stopTime {Ω : Type} {t : ℝ} (_ht : 0 ≤ t) (τ : Ω → ℝ≥0∞) (ω : Ω) :
    ENNReal.ofReal (stopTime t τ ω) = min (ENNReal.ofReal t) (τ ω) := by
  unfold stopTime
  split_ifs with h
  · have hfin : τ ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    rw [ENNReal.ofReal_toReal hfin, min_eq_right h]
  · rw [min_eq_left (le_of_not_ge h)]

theorem stopTime_eq_of_lt {Ω : Type} {t : ℝ} (τ : Ω → ℝ≥0∞) (ω : Ω)
    (h : ENNReal.ofReal t < τ ω) : stopTime t τ ω = t := by
  unfold stopTime
  simp only [not_le.mpr h, ↓reduceIte]

theorem stopTime_eq_toReal_of_le {Ω : Type} {t : ℝ} (τ : Ω → ℝ≥0∞) (ω : Ω)
    (h : τ ω ≤ ENNReal.ofReal t) : stopTime t τ ω = (τ ω).toReal := by
  unfold stopTime
  simp only [h, ↓reduceIte]

theorem measurable_stopTime {Ω : Type} [MeasurableSpace Ω] {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) :
    Measurable (fun p : ℝ × Ω => stopTime p.1 τ p.2) := by
  unfold stopTime
  refine Measurable.ite ?_ (ENNReal.measurable_toReal.comp (hτ.comp measurable_snd)) measurable_fst
  exact measurableSet_le (hτ.comp measurable_snd) (ENNReal.measurable_ofReal.comp measurable_fst)

/-- Admissible stopping time for `EldanLocalizationSystem.ito_formula`. -/
def IsAdmStop {n : ℕ} {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (sys : EldanLocalizationSystem K P b Z ρ) (τ : sys.Ω → ℝ≥0∞) : Prop :=
  (∃ k, τ = sys.τ_k k) ∨
  (∃ k b_lvl, (n : ℝ) < b_lvl ∧ τ = fun ω => min (sys.τ_k k ω) (sys.σ_b b_lvl ω))

theorem IsAdmStop.measurable {n : ℕ} {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    {sys : EldanLocalizationSystem K P b Z ρ} {τ : sys.Ω → ℝ≥0∞} (hτ : IsAdmStop sys τ) :
    let _ := sys.instMeas
    Measurable τ := by
  let _ := sys.instMeas
  rcases hτ with ⟨k, rfl⟩ | ⟨k, b_lvl, _, rfl⟩
  · exact sys.meas_τ_k k
  · exact (sys.meas_τ_k k).min (sys.meas_σ_b b_lvl)

theorem IsAdmStop.exists_le_tau_k {n : ℕ} {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    {sys : EldanLocalizationSystem K P b Z ρ} {τ : sys.Ω → ℝ≥0∞} (hτ : IsAdmStop sys τ) :
    ∃ k, ∀ ω, τ ω ≤ sys.τ_k k ω := by
  rcases hτ with ⟨k, rfl⟩ | ⟨k, _, _, rfl⟩
  · exact ⟨k, fun _ => le_rfl⟩
  · exact ⟨k, fun ω => min_le_left _ _⟩

theorem IsAdmStop.ofReal_le_lt_exp {n : ℕ} {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    {sys : EldanLocalizationSystem K P b Z ρ} {τ : sys.Ω → ℝ≥0∞} (hτ : IsAdmStop sys τ)
    {s : ℝ} {ω : sys.Ω} (h : ENNReal.ofReal s ≤ τ ω) :
    ENNReal.ofReal s < ⨆ j, sys.τ_k j ω := by
  obtain ⟨k, hk⟩ := hτ.exists_le_tau_k
  have hle : ENNReal.ofReal s ≤ sys.τ_k k ω := h.trans (hk ω)
  by_cases htop : sys.τ_k k ω = ∞
  · have hsup : (⨆ j, sys.τ_k j ω) = ∞ :=
      le_antisymm le_top (htop ▸ le_iSup (fun j => sys.τ_k j ω) k)
    rw [hsup]
    exact ENNReal.ofReal_lt_top
  · exact hle.trans_lt (sys.τ_k_lt_exp k ω (lt_top_iff_ne_top.mpr htop))

theorem IsAdmStop.ofReal_stopTime_lt_exp {n : ℕ} {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    {sys : EldanLocalizationSystem K P b Z ρ} {τ : sys.Ω → ℝ≥0∞} (hτ : IsAdmStop sys τ)
    {t : ℝ} (ht : 0 ≤ t) (ω : sys.Ω) :
    ENNReal.ofReal (stopTime t τ ω) < ⨆ j, sys.τ_k j ω :=
  hτ.ofReal_le_lt_exp (by rw [ofReal_stopTime ht]; exact min_le_right _ _)

theorem IsAdmStop.bounded {n : ℕ} {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ}
    {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    {sys : EldanLocalizationSystem K P b Z ρ} {τ : sys.Ω → ℝ≥0∞} (hτ : IsAdmStop sys τ) :
    ∃ k B_k, ∀ s ≥ 0, ∀ ω, ENNReal.ofReal s ≤ τ ω →
      euclidNormSq (sys.θ_t s ω) + frobNormSq (sys.H_t s ω) ≤ (k : ℝ) ^ 2 ∧
      (sys.L_t s ω).trace ≤ B_k ∧ (sys.A_t s ω).trace ≤ B_k := by
  obtain ⟨k, hk⟩ := hτ.exists_le_tau_k
  obtain ⟨B_k, hB⟩ := sys.τ_k_bounded k
  exact ⟨k, B_k, fun s hs ω hle => hB s hs ω (hle.trans (hk ω))⟩

theorem exists_body_radius {n : ℕ} {K : Set (Vec n)} (hK : IsConvexBody K) :
    ∃ R_K > 0, ∀ y ∈ K, euclidNormSq y ≤ R_K ^ 2 := by
  obtain ⟨R, hR⟩ := hK.1.isBounded.exists_norm_le
  set R_K := Real.sqrt (n : ℝ) * max R 1 + 1
  have hRK : 0 < R_K := by positivity
  refine ⟨R_K, hRK, fun y hy => ?_⟩
  have h1 : euclidNormSq y ≤ (n : ℝ) * (max R 1) ^ 2 := by
    calc euclidNormSq y = ∑ i : Fin n, y i ^ 2 := rfl
      _ ≤ ∑ _i : Fin n, (max R 1) ^ 2 := Finset.sum_le_sum fun i _ => by
          have hyi : |y i| ≤ max R 1 :=
            ((by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i : |y i| ≤ ‖y‖).trans
              (hR y hy)).trans (le_max_left R 1)
          have hm0 : (0 : ℝ) ≤ max R 1 := by positivity
          nlinarith [sq_abs (y i), abs_nonneg (y i)]
      _ = (n : ℝ) * (max R 1) ^ 2 := by simp
  have h2 : (n : ℝ) * (max R 1) ^ 2 ≤ R_K ^ 2 := by
    have hsq : (Real.sqrt (n : ℝ) * max R 1) ^ 2 = (n : ℝ) * (max R 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hnn : 0 ≤ Real.sqrt (n : ℝ) * max R 1 := by positivity
    dsimp only [R_K]
    nlinarith
  exact h1.trans h2

theorem tiltedBody_integrable_mul_continuous {n : ℕ} {K : Set (Vec n)}
    {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ) {φ : Vec n → ℝ} (hφ : Continuous φ) :
    Integrable (fun x => φ x * ρ x) volume := by
  have heq : (fun x => φ x * ρ x) = K.indicator (fun x => φ x * tiltedExt P b Z x) := by
    funext x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, hρ.onBody x hx]
    · rw [Set.indicator_of_notMem hx, hρ.offBody x hx, mul_zero]
  rw [heq, integrable_indicator_iff hρ.body.1.isClosed.measurableSet]
  exact (hφ.mul (tiltedExt_continuous P b Z)).continuousOn.integrableOn_compact hρ.body.1

/-- Equation `(3.5)` holds at every pre-explosion `(s, ω)` of Eldan's localization. -/
theorem third_moment_at_time (hlet : LetwinInput) {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (sys : EldanLocalizationSystem K P b Z ρ)
    {s : ℝ} (hs : 0 ≤ s) {ω : sys.Ω} (hω : ENNReal.ofReal s < ⨆ j, sys.τ_k j ω)
    (u : Vec n) :
    (∑ i : Fin n, euclidNormSq ((sys.S_t s ω i).mulVec u)) ≤ 8 * euclidNormSq u := by
  have hρ_s := sys.tiltedDensity s hs ω hω
  set W := mkWhitenData hρ_s
  have hg : IsotropicLogConcave W.ρ' :=
    ⟨tiltedBody_toLogConcave W.tilted, W.mean_zero, W.cov_one⟩
  have hA_eq : LogConcaveEntropy278.Affine.cov (fun x => sys.f_t s ω x * ρ x) = sys.A_t s ω :=
    sys.cov_eq s hs ω hω
  have hm_eq : LogConcaveEntropy278.Affine.mean (fun x => sys.f_t s ω x * ρ x) = sys.m_t s ω :=
    sys.mean_eq s hs ω hω
  have hA_pd : (sys.A_t s ω).PosDef := sys.A_posDef s hs ω hω
  set S := CFC.sqrt (sys.A_t s ω)
  have hS_pd : S.PosDef := posDef_sqrt hA_pd
  have hS_unit : IsUnit S.det := hS_pd.det_pos.ne'.isUnit
  have hS_eq : ∀ i j k, sys.S_t s ω i j k = ∫ y, y i * y j * y k * W.ρ' y := by
    intro i j k
    rw [sys.S_eq s hs ω hω i j k]
    let e : Vec n ≃ₗ[ℝ] Vec n :=
      { toFun := S⁻¹.mulVec
        invFun := S.mulVec
        map_add' := S⁻¹.mulVec_add
        map_smul' := S⁻¹.mulVec_smul
        left_inv := fun x => by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_unit, Matrix.one_mulVec]
        right_inv := fun x => by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_unit, Matrix.one_mulVec] }
    have hρ'_tr : W.ρ' = LogConcaveEntropy278.Affine.transform e (-e (sys.m_t s ω))
        (fun x => sys.f_t s ω x * ρ x) := by
      funext y
      rw [W.rho_eq y, hA_eq, hm_eq]
      have he_mat : LogConcaveEntropy278.Affine.mat e = S⁻¹ := by
        ext a c
        simp only [LogConcaveEntropy278.Affine.mat, LinearMap.toMatrix'_apply, e]
        change (S⁻¹.mulVec (Pi.single c 1)) a = S⁻¹ a c
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have he_det : |(e : Vec n →ₗ[ℝ] Vec n).det| = S.det⁻¹ := by
        rw [← LogConcaveEntropy278.Affine.mat_det, he_mat, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv', abs_inv, abs_of_pos hS_pd.det_pos]
      simp only [LogConcaveEntropy278.Affine.transform, he_det, div_inv_eq_mul, sub_neg_eq_add]
      have hsymm : e.symm (y + e (sys.m_t s ω)) = sys.m_t s ω + S.mulVec y := by
        change S.mulVec (y + S⁻¹.mulVec (sys.m_t s ω)) = sys.m_t s ω + S.mulVec y
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_unit,
          Matrix.one_mulVec, add_comm]
      rw [hsymm, mul_comm]
    rw [hρ'_tr, LogConcaveEntropy278.Affine.integral_mul_transform e (-e (sys.m_t s ω))
      (fun x => sys.f_t s ω x * ρ x) (fun y => y i * y j * y k)]
    congr 1; funext x
    have hx_eq : e x + -e (sys.m_t s ω) = S⁻¹.mulVec (x - sys.m_t s ω) := by
      change S⁻¹.mulVec x + -(S⁻¹.mulVec (sys.m_t s ω)) = S⁻¹.mulVec (x - sys.m_t s ω)
      rw [← sub_eq_add_neg, ← Matrix.mulVec_sub]
    rw [hx_eq]
  refine third_moment_op_le hlet hn hg (sys.S_t s ω) hS_eq ?_ ?_ u
  · intro i j k
    exact tiltedBody_integrable_mul_continuous W.tilted (by fun_prop)
  · intro B
    refine tiltedBody_integrable_mul_continuous W.tilted ?_
    unfold quadForm dot Matrix.mulVec dotProduct
    fun_prop

/-- Moment bound for stopped trace powers `𝔼[T_{t ∧ τ}^p] ≤ n^p exp((9p + 4p(p-1)) t)`. -/
theorem trace_moment_stopped (hlet : LetwinInput) {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (sys : EldanLocalizationSystem K P b Z ρ)
    {τ : sys.Ω → ℝ≥0∞} (hτ : IsAdmStop sys τ)
    {p : ℕ} (hp : 1 ≤ p) {T : ℝ} (hT : 0 ≤ T) :
    let _ := sys.instMeas
    (∫ ω, (sys.L_t (stopTime T τ ω) ω).trace ^ p ∂sys.prob) ≤
      (n : ℝ) ^ p * Real.exp (((9 * p + 4 * p * (p - 1) : ℕ) : ℝ) * T) := by
  let _ := sys.instMeas
  have : IsProbabilityMeasure sys.prob := sys.isProb
  obtain ⟨x₀, hx₀⟩ := hρ.body.2.2.mono interior_subset
  obtain ⟨DΦ, D2Φ, hD1, hD2, hD2c, hD1_eq, hD2_eq⟩ := clm_pow_hasFDeriv2 (clmTrL n) hp
  set α : ℝ := ((9 * p + 4 * p * (p - 1) : ℕ) : ℝ)
  have hα_pos : 0 < α := by
    have h9p : 0 < 9 * p + 4 * p * (p - 1) := by omega
    exact Nat.cast_pos.mpr h9p
  let φ : ℝ → ℝ := fun t => ∫ ω, (sys.L_t (stopTime t τ ω) ω).trace ^ p ∂sys.prob
  have hφ_int : IntegrableOn φ (Set.Ioc 0 T) volume := by
    obtain ⟨_, B_k, hBk⟩ := hτ.bounded
    have hmeas_2 : Measurable (fun q : ℝ × sys.Ω =>
        (sys.L_t (stopTime q.1 τ q.2) q.2).trace ^ p) := by
      have hst : Measurable (fun q : ℝ × sys.Ω => (stopTime q.1 τ q.2, q.2)) :=
        (measurable_stopTime hτ.measurable).prodMk measurable_snd
      have hL := sys.meas_L.comp hst
      have htr : Measurable (fun q : ℝ × sys.Ω => (sys.L_t (stopTime q.1 τ q.2) q.2).trace) :=
        Finset.measurable_sum _ fun i _ =>
          (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hL)
      exact htr.pow_const p
    have hmeas_φ : Measurable φ := hmeas_2.stronglyMeasurable.integral_prod_right'.measurable
    have hB_nn : 0 ≤ max B_k 0 := le_max_right _ _
    refine (integrableOn_const (C := (max B_k 0) ^ p)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono'
      hmeas_φ.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    have hnn : 0 ≤ φ s := integral_nonneg fun ω => by
      have hlt := hτ.ofReal_stopTime_lt_exp hs.1.le ω
      have hL : (sys.L_t (stopTime s τ ω) ω).PosDef := by
        rw [sys.L_eq_inv _ (stopTime_nonneg hs.1.le τ ω) ω hlt]
        exact (sys.A_posDef _ (stopTime_nonneg hs.1.le τ ω) ω hlt).inv
      exact pow_nonneg (posSemidef_trace_nonneg hL.posSemidef) p
    rw [Real.norm_of_nonneg hnn]
    have hle_ω : ∀ ω, (sys.L_t (stopTime s τ ω) ω).trace ^ p ≤ (max B_k 0) ^ p := fun ω => by
      have hlt := hτ.ofReal_stopTime_lt_exp hs.1.le ω
      have hL : (sys.L_t (stopTime s τ ω) ω).PosDef := by
        rw [sys.L_eq_inv _ (stopTime_nonneg hs.1.le τ ω) ω hlt]
        exact (sys.A_posDef _ (stopTime_nonneg hs.1.le τ ω) ω hlt).inv
      have hle_B : (sys.L_t (stopTime s τ ω) ω).trace ≤ max B_k 0 :=
        ((hBk _ (stopTime_nonneg hs.1.le τ ω) ω
          (by rw [ofReal_stopTime hs.1.le]; exact min_le_right _ _)).2.1).trans (le_max_left _ _)
      exact pow_le_pow_left₀ (posSemidef_trace_nonneg hL.posSemidef) hle_B p
    have hint_ω : Integrable (fun ω => (sys.L_t (stopTime s τ ω) ω).trace ^ p) sys.prob := by
      simpa only [clmTrL_apply] using
        (sys.ito_formula x₀ hx₀ τ hτ (fun y => (clmTrL n y) ^ p) DΦ D2Φ hD1 hD2 hD2c s hs.1.le).1
    calc φ s ≤ ∫ _ω, (max B_k 0) ^ p ∂sys.prob :=
          integral_mono hint_ω (integrable_const _) hle_ω
      _ = (max B_k 0) ^ p := by simp
  have hφ_le : ∀ t ∈ Set.Icc 0 T, φ t ≤ (n : ℝ) ^ p + ∫ s in Set.Ioc 0 t, (α * φ s + 0) := by
    intro t ht
    have hito := sys.ito_formula x₀ hx₀ τ hτ (fun y => (clmTrL n y) ^ p) DΦ D2Φ hD1 hD2 hD2c t ht.1
    obtain ⟨_, hgen_int_ω, hgen_int_s, heq⟩ := hito
    have h0_eq : (∫ ω, ((sys.L_t 0 ω).trace) ^ p ∂sys.prob) = (n : ℝ) ^ p := by
      have h1 : ∀ ω, (sys.L_t 0 ω).trace ^ p = (n : ℝ) ^ p := fun ω => by
        rw [sys.L_zero ω, Matrix.trace_one, Fintype.card_fin]
      simp_rw [h1]
      simp
    simp only [clmTrL_apply] at heq
    change φ t = (∫ ω, ((sys.L_t 0 ω).trace) ^ p ∂sys.prob) + _ at heq
    rw [h0_eq] at heq
    rw [heq]
    simp_rw [add_zero]
    refine add_le_add le_rfl ?_
    refine setIntegral_mono_on hgen_int_s
      ((hφ_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)).const_mul α) measurableSet_Ioc ?_
    intro s hs
    have hito_s := sys.ito_formula x₀ hx₀ τ hτ (fun y => (clmTrL n y) ^ p) DΦ D2Φ hD1 hD2 hD2c s hs.1.le
    rw [← integral_const_mul]
    have hito_s1 : Integrable (fun ω => (sys.L_t (stopTime s τ ω) ω).trace ^ p) sys.prob := by
      simpa only [clmTrL_apply] using hito_s.1
    refine integral_mono (hgen_int_ω s ⟨hs.1.le, hs.2⟩) (hito_s1.const_mul α) fun ω => ?_
    dsimp only
    by_cases hlt_τ : ENNReal.ofReal s < τ ω
    · simp only [hlt_τ, ↓reduceIte]
      have hst_eq : stopTime s τ ω = s := stopTime_eq_of_lt τ ω hlt_τ
      rw [hst_eq]
      have hlt_exp : ENNReal.ofReal s < ⨆ j, sys.τ_k j ω := hτ.ofReal_le_lt_exp hlt_τ.le
      have hA_pd := sys.A_posDef s hs.1.le ω hlt_exp
      have hL_pd : (sys.L_t s ω).PosDef := by
        rw [sys.L_eq_inv s hs.1.le ω hlt_exp]; exact hA_pd.inv
      set L := sys.L_t s ω
      set Lsq := CFC.sqrt L
      have hLsq_symm : Lsq.transpose = Lsq := sqrt_transpose_eq L
      have hLsq_sq : Lsq * Lsq = L := sqrt_mul_sqrt hL_pd.posSemidef
      have hT_nn : 0 ≤ L.trace := posSemidef_trace_nonneg hL_pd.posSemidef
      have hS_bound := third_moment_at_time hlet hn sys hs.1.le hlt_exp
      have hS_symm := sys.S_symm s hs.1.le ω hlt_exp
      -- Drift of trace `T`:
      have hdrift_le : (Lsq * ((1 : Matrix (Fin n) (Fin n) ℝ) +
          ∑ i : Fin n, sys.S_t s ω i * sys.S_t s ω i) * Lsq).trace ≤ 9 * L.trace := by
        have hsplit : Lsq * ((1 : Matrix (Fin n) (Fin n) ℝ) +
            ∑ i : Fin n, sys.S_t s ω i * sys.S_t s ω i) * Lsq =
            L + ∑ i : Fin n, Lsq * (sys.S_t s ω i * sys.S_t s ω i) * Lsq := by
          rw [mul_add, add_mul, mul_one, hLsq_sq, Finset.mul_sum, Finset.sum_mul]
        rw [hsplit, Matrix.trace_add, Matrix.trace_sum]
        have hterm : ∀ i : Fin n,
            (Lsq * (sys.S_t s ω i * sys.S_t s ω i) * Lsq).trace =
              frobNormSq (sys.S_t s ω i * Lsq) := fun i => by
          rw [frobNormSq_eq_trace_transpose_mul, Matrix.transpose_mul, hLsq_symm, hS_symm i]
          congr 1
          simp only [Matrix.mul_assoc]
        simp_rw [hterm]
        have hsum := sum_frobNormSq_mul_le hS_bound Lsq
        rw [frobNormSq_sqrt hL_pd.posSemidef] at hsum
        linarith
      -- Quadratic variation of trace `T`:
      have hqv_le : (∑ i : Fin n, (-(Lsq * sys.S_t s ω i * Lsq)).trace ^ 2) ≤
          8 * L.trace ^ 2 := by
        have hterm : ∀ i : Fin n,
            (-(Lsq * sys.S_t s ω i * Lsq)).trace ^ 2 ≤
              L.trace * frobNormSq (sys.S_t s ω i * Lsq) := fun i => by
          rw [Matrix.trace_neg, neg_sq]
          have heq_tr : (Lsq * sys.S_t s ω i * Lsq).trace =
              (Lsq.transpose * (sys.S_t s ω i * Lsq)).trace := by
            rw [hLsq_symm, Matrix.mul_assoc]
          rw [heq_tr]
          have hcs := frob_inner_sq_le Lsq (sys.S_t s ω i * Lsq)
          rwa [frobNormSq_sqrt hL_pd.posSemidef] at hcs
        calc ∑ i : Fin n, (-(Lsq * sys.S_t s ω i * Lsq)).trace ^ 2
            ≤ ∑ i : Fin n, L.trace * frobNormSq (sys.S_t s ω i * Lsq) :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = L.trace * ∑ i : Fin n, frobNormSq (sys.S_t s ω i * Lsq) := by
              rw [← Finset.mul_sum]
          _ ≤ L.trace * (8 * L.trace) := by
              have hsum := sum_frobNormSq_mul_le hS_bound Lsq
              rw [frobNormSq_sqrt hL_pd.posSemidef] at hsum
              exact mul_le_mul_of_nonneg_left hsum hT_nn
          _ = 8 * L.trace ^ 2 := by ring
      -- Combine in `DΦ + (1/2) ∑ D2Φ`:
      rw [hD1_eq]
      simp_rw [hD2_eq]
      simp only [clmTrL_apply]
      change (p : ℝ) * L.trace ^ (p - 1) *
          (Lsq * ((1 : Matrix (Fin n) (Fin n) ℝ) +
            ∑ i : Fin n, sys.S_t s ω i * sys.S_t s ω i) * Lsq).trace +
          (1 / 2 : ℝ) * ∑ i : Fin n,
            (p : ℝ) * ((p - 1 : ℕ) : ℝ) * L.trace ^ (p - 2) *
              (-(Lsq * sys.S_t s ω i * Lsq)).trace ^ 2 ≤ α * L.trace ^ p
      rw [← Finset.mul_sum]
      have h1 : (p : ℝ) * L.trace ^ (p - 1) *
          (Lsq * ((1 : Matrix (Fin n) (Fin n) ℝ) +
            ∑ i : Fin n, sys.S_t s ω i * sys.S_t s ω i) * Lsq).trace ≤
          9 * (p : ℝ) * L.trace ^ p := by
        have hpow1 : L.trace ^ (p - 1) * L.trace = L.trace ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp]
        calc (p : ℝ) * L.trace ^ (p - 1) * _
            ≤ (p : ℝ) * L.trace ^ (p - 1) * (9 * L.trace) :=
              mul_le_mul_of_nonneg_left hdrift_le (by positivity)
          _ = 9 * (p : ℝ) * (L.trace ^ (p - 1) * L.trace) := by ring
          _ = 9 * (p : ℝ) * L.trace ^ p := by rw [hpow1]
      have h2 : (1 / 2 : ℝ) * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * L.trace ^ (p - 2) *
          ∑ i : Fin n, (-(Lsq * sys.S_t s ω i * Lsq)).trace ^ 2) ≤
          4 * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * L.trace ^ p := by
        by_cases hp1 : p = 1
        · subst hp1; simp
        · have hp2 : 2 ≤ p := by omega
          have hpow2 : L.trace ^ (p - 2) * L.trace ^ 2 = L.trace ^ p := by
            rw [← pow_add, Nat.sub_add_cancel hp2]
          calc (1 / 2 : ℝ) * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * L.trace ^ (p - 2) *
                ∑ i : Fin n, (-(Lsq * sys.S_t s ω i * Lsq)).trace ^ 2)
              ≤ (1 / 2 : ℝ) * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * L.trace ^ (p - 2) *
                  (8 * L.trace ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hqv_le (by positivity)) (by norm_num)
            _ = 4 * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (L.trace ^ (p - 2) * L.trace ^ 2) := by ring
            _ = 4 * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * L.trace ^ p := by rw [hpow2]
      have hα_eq : α = 9 * (p : ℝ) + 4 * (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
        dsimp only [α]; push_cast; ring
      rw [hα_eq]
      linarith
    · simp only [hlt_τ, ↓reduceIte]
      have hlt_exp := hτ.ofReal_stopTime_lt_exp hs.1.le ω
      have hL_pd : (sys.L_t (stopTime s τ ω) ω).PosDef := by
        rw [sys.L_eq_inv _ (stopTime_nonneg hs.1.le τ ω) ω hlt_exp]
        exact (sys.A_posDef _ (stopTime_nonneg hs.1.le τ ω) ω hlt_exp).inv
      exact mul_nonneg hα_pos.le (pow_nonneg (posSemidef_trace_nonneg hL_pd.posSemidef) p)
  have hgron := gronwall_exp_const hT hα_pos hφ_int hφ_le T ⟨hT, le_rfl⟩
  simpa only [zero_div, zero_mul, add_zero] using hgron

/-- Parameter-norm moment bound stopped at `min (τ_k k) (σ_b b_lvl)`: independent of `k`! -/
theorem param_moment_stopped {n : ℕ}
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (sys : EldanLocalizationSystem K P b Z ρ)
    (k : ℕ) {b_lvl : ℝ} (hb : (n : ℝ) < b_lvl) {R_K : ℝ}
    (hRK_pos : 0 < R_K) (hRK : ∀ y ∈ K, euclidNormSq y ≤ R_K ^ 2)
    {T : ℝ} (hT : 0 ≤ T) :
    let _ := sys.instMeas
    let τ : sys.Ω → ℝ≥0∞ := fun ω => min (sys.τ_k k ω) (sys.σ_b b_lvl ω)
    (∫ ω, (euclidNormSq (sys.θ_t (stopTime T τ ω) ω) +
        frobNormSq (sys.H_t (stopTime T τ ω) ω)) ∂sys.prob) ≤
      (b_lvl ^ 2 * R_K ^ 2 + b_lvl ^ 2 + b_lvl) * (Real.exp T - 1) := by
  let _ := sys.instMeas
  have : IsProbabilityMeasure sys.prob := sys.isProb
  let τ : sys.Ω → ℝ≥0∞ := fun ω => min (sys.τ_k k ω) (sys.σ_b b_lvl ω)
  have hτ : IsAdmStop sys τ := Or.inr ⟨k, b_lvl, hb, rfl⟩
  have hb_nn : 0 ≤ b_lvl := (Nat.cast_nonneg n).trans hb.le
  obtain ⟨x₀, hx₀⟩ := hρ.body.2.2.mono interior_subset
  obtain ⟨DΦ, D2Φ, hD1, hD2, hD2c, hD1_eq, hD2_eq⟩ := hasFDeriv2_param n
  set C_b : ℝ := b_lvl ^ 2 * R_K ^ 2 + b_lvl ^ 2 + b_lvl
  have hCb_nn : 0 ≤ C_b := by positivity
  let φ : ℝ → ℝ := fun t => ∫ ω, (euclidNormSq (sys.θ_t (stopTime t τ ω) ω) +
    frobNormSq (sys.H_t (stopTime t τ ω) ω)) ∂sys.prob
  have hφ_int : IntegrableOn φ (Set.Ioc 0 T) volume := by
    have hmeas_2 : Measurable (fun q : ℝ × sys.Ω =>
        euclidNormSq (sys.θ_t (stopTime q.1 τ q.2) q.2) +
        frobNormSq (sys.H_t (stopTime q.1 τ q.2) q.2)) := by
      have hst : Measurable (fun q : ℝ × sys.Ω => (stopTime q.1 τ q.2, q.2)) :=
        (measurable_stopTime hτ.measurable).prodMk measurable_snd
      have hθ := sys.meas_θ.comp hst
      have hH := sys.meas_H.comp hst
      have hm1 : Measurable (fun q : ℝ × sys.Ω => euclidNormSq (sys.θ_t (stopTime q.1 τ q.2) q.2)) :=
        Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hθ).pow_const 2
      have hm2 : Measurable (fun q : ℝ × sys.Ω => frobNormSq (sys.H_t (stopTime q.1 τ q.2) q.2)) :=
        Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hH)).pow_const 2
      exact hm1.add hm2
    have hmeas_φ : Measurable φ := hmeas_2.stronglyMeasurable.integral_prod_right'.measurable
    refine (integrableOn_const (C := (k : ℝ) ^ 2)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono'
      hmeas_φ.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    have hnn : 0 ≤ φ s := integral_nonneg fun ω =>
      add_nonneg (euclidNormSq_nonneg _) (frobNormSq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    obtain ⟨_, hBk⟩ := sys.τ_k_bounded k
    have hito_s := sys.ito_formula x₀ hx₀ τ hτ
      (fun y => euclidNormSq y.1 + frobNormSq (stH y)) DΦ D2Φ hD1 hD2 hD2c s hs.1.le
    calc φ s ≤ ∫ _ω, (k : ℝ) ^ 2 ∂sys.prob :=
          integral_mono hito_s.1 (integrable_const _) fun ω =>
            (hBk _ (stopTime_nonneg hs.1.le τ ω) ω
              ((by rw [ofReal_stopTime hs.1.le]; exact min_le_right _ _ :
                ENNReal.ofReal (stopTime s τ ω) ≤ τ ω).trans (min_le_left _ _))).1
      _ = (k : ℝ) ^ 2 := by simp
  have hφ_le : ∀ t ∈ Set.Icc 0 T, φ t ≤ 0 + ∫ s in Set.Ioc 0 t, (1 * φ s + C_b) := by
    intro t ht
    have hito := sys.ito_formula x₀ hx₀ τ hτ
      (fun y => euclidNormSq y.1 + frobNormSq (stH y)) DΦ D2Φ hD1 hD2 hD2c t ht.1
    obtain ⟨_, hgen_int_ω, hgen_int_s, heq⟩ := hito
    have h0_eq : (∫ ω, (euclidNormSq (sys.θ_t 0 ω) + frobNormSq (sys.H_t 0 ω)) ∂sys.prob) = 0 := by
      have h1 : ∀ ω, euclidNormSq (sys.θ_t 0 ω) + frobNormSq (sys.H_t 0 ω) = 0 := fun ω => by
        rw [sys.θ_zero ω, sys.H_zero ω]
        simp [euclidNormSq, frobNormSq]
      simp_rw [h1]; simp
    change φ t = (∫ ω, (euclidNormSq (sys.θ_t 0 ω) + frobNormSq (sys.H_t 0 ω)) ∂sys.prob) + _ at heq
    rw [h0_eq] at heq
    rw [heq]
    refine add_le_add le_rfl ?_
    refine setIntegral_mono_on hgen_int_s
      (((hφ_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)).const_mul 1).add
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)))
      measurableSet_Ioc ?_
    intro s hs
    have hito_s := sys.ito_formula x₀ hx₀ τ hτ
      (fun y => euclidNormSq y.1 + frobNormSq (stH y)) DΦ D2Φ hD1 hD2 hD2c s hs.1.le
    have hrhs_eq : 1 * φ s + C_b =
        ∫ ω, (euclidNormSq (sys.θ_t (stopTime s τ ω) ω) +
          frobNormSq (sys.H_t (stopTime s τ ω) ω) + C_b) ∂sys.prob := by
      rw [one_mul, integral_add hito_s.1 (integrable_const C_b)]
      simp [φ]
    rw [hrhs_eq]
    refine integral_mono (hgen_int_ω s ⟨hs.1.le, hs.2⟩)
      (hito_s.1.add (integrable_const C_b)) fun ω => ?_
    dsimp only
    by_cases hlt_τ : ENNReal.ofReal s < τ ω
    · simp only [hlt_τ, ↓reduceIte, stopTime_eq_of_lt τ ω hlt_τ]
      have hlt_exp : ENNReal.ofReal s < ⨆ j, sys.τ_k j ω := hτ.ofReal_le_lt_exp hlt_τ.le
      have hA_pd := sys.A_posDef s hs.1.le ω hlt_exp
      have hL_pd : (sys.L_t s ω).PosDef := by
        rw [sys.L_eq_inv s hs.1.le ω hlt_exp]; exact hA_pd.inv
      have htr_le : (sys.L_t s ω).trace ≤ b_lvl :=
        sys.σ_b_le b_lvl hb s hs.1.le ω (hlt_τ.le.trans (min_le_right _ _)) hlt_exp
      have hfrob_L : frobNormSq (sys.L_t s ω) ≤ b_lvl ^ 2 := by
        calc frobNormSq (sys.L_t s ω) ≤ (sys.L_t s ω).trace ^ 2 :=
              posSemidef_frobNormSq_le_trace_sq hL_pd.posSemidef
          _ ≤ b_lvl ^ 2 := pow_le_pow_left₀ (posSemidef_trace_nonneg hL_pd.posSemidef) htr_le 2
      have hm_le : euclidNormSq (sys.m_t s ω) ≤ R_K ^ 2 := by
        rw [← sys.mean_eq s hs.1.le ω hlt_exp]
        exact hRK _ (interior_subset (tiltedBody_mean_mem_interior (sys.tiltedDensity s hs.1.le ω hlt_exp)))
      have hLm_le : euclidNormSq ((sys.L_t s ω).mulVec (sys.m_t s ω)) ≤ b_lvl ^ 2 * R_K ^ 2 :=
        (euclidNormSq_mulVec_le _ _).trans (mul_le_mul hfrob_L hm_le (euclidNormSq_nonneg _) (by positivity))
      rw [hD1_eq]
      simp_rw [hD2_eq]
      have hθ_term : 2 * dot (sys.θ_t s ω) ((sys.L_t s ω).mulVec (sys.m_t s ω)) ≤
          euclidNormSq (sys.θ_t s ω) + euclidNormSq ((sys.L_t s ω).mulVec (sys.m_t s ω)) := by
        have hnn : 0 ≤ euclidNormSq (sys.θ_t s ω - (sys.L_t s ω).mulVec (sys.m_t s ω)) :=
          euclidNormSq_nonneg _
        have hexp : euclidNormSq (sys.θ_t s ω - (sys.L_t s ω).mulVec (sys.m_t s ω)) =
            euclidNormSq (sys.θ_t s ω) + euclidNormSq ((sys.L_t s ω).mulVec (sys.m_t s ω)) -
              2 * dot (sys.θ_t s ω) ((sys.L_t s ω).mulVec (sys.m_t s ω)) := by
          simp only [euclidNormSq, dot, Pi.sub_apply]
          have h1 : ∀ i : Fin n, (sys.θ_t s ω i - (sys.L_t s ω).mulVec (sys.m_t s ω) i) ^ 2 =
              sys.θ_t s ω i ^ 2 + ((sys.L_t s ω).mulVec (sys.m_t s ω) i) ^ 2 -
                2 * (sys.θ_t s ω i * (sys.L_t s ω).mulVec (sys.m_t s ω) i) := fun i => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
      have hH_term : 2 * ∑ i : Fin n, ∑ j : Fin n, sys.H_t s ω i j * sys.L_t s ω i j ≤
          frobNormSq (sys.H_t s ω) + frobNormSq (sys.L_t s ω) := by
        have hnn : 0 ≤ frobNormSq (sys.H_t s ω - sys.L_t s ω) := frobNormSq_nonneg _
        have hexp : frobNormSq (sys.H_t s ω - sys.L_t s ω) =
            frobNormSq (sys.H_t s ω) + frobNormSq (sys.L_t s ω) -
              2 * ∑ i : Fin n, ∑ j : Fin n, sys.H_t s ω i j * sys.L_t s ω i j := by
          simp only [frobNormSq, Matrix.sub_apply]
          have h1 : ∀ i j : Fin n, (sys.H_t s ω i j - sys.L_t s ω i j) ^ 2 =
              sys.H_t s ω i j ^ 2 + sys.L_t s ω i j ^ 2 - 2 * (sys.H_t s ω i j * sys.L_t s ω i j) :=
            fun i j => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
      have hqv_eq : (1 / 2 : ℝ) * ∑ i : Fin n,
          2 * (euclidNormSq ((CFC.sqrt (sys.L_t s ω)).mulVec (Pi.single i 1)) +
            frobNormSq (0 : Matrix (Fin n) (Fin n) ℝ)) = (sys.L_t s ω).trace := by
        have hf0 : frobNormSq (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [frobNormSq]
        simp_rw [hf0, add_zero, ← Finset.mul_sum, ← frobNormSq_eq_sum_col,
          frobNormSq_sqrt hL_pd.posSemidef]
        ring
      dsimp only [stH]
      have hqv_eq' : (1 / 2 : ℝ) * ∑ i : Fin n,
          2 * (euclidNormSq ((CFC.sqrt (sys.L_t s ω)).mulVec (Pi.single i 1)) +
            frobNormSq (0 : Fin n → Fin n → ℝ)) = (sys.L_t s ω).trace := hqv_eq
      rw [hqv_eq']
      dsimp only [C_b]
      linarith
    · simp only [hlt_τ, ↓reduceIte]
      exact add_nonneg (add_nonneg (euclidNormSq_nonneg _) (frobNormSq_nonneg _)) hCb_nn
  have hgron := gronwall_exp_const hT zero_lt_one hφ_int hφ_le T ⟨hT, le_rfl⟩
  simpa only [zero_mul, zero_add, div_one, one_mul] using hgron

/-- Nonexplosion and vanishing tail of parameter-ball exit probabilities `{τ_k k ≤ t}`. -/
theorem nonexplosion_and_tail (hlet : LetwinInput) {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (sys : EldanLocalizationSystem K P b Z ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    let _ := sys.instMeas
    Tendsto (fun k => (sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal t}).toReal) atTop (𝓝 0) ∧
    (∀ᵐ ω ∂sys.prob, ENNReal.ofReal t < ⨆ j, sys.τ_k j ω) := by
  let _ := sys.instMeas
  have : IsProbabilityMeasure sys.prob := sys.isProb
  obtain ⟨R_K, hRK_pos, hRK⟩ := exists_body_radius hρ.body
  have hbound : ∀ (k : ℕ), 1 ≤ k → ∀ (b_lvl : ℝ), (n : ℝ) < b_lvl →
      (sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal t}).toReal ≤
        (n : ℝ) * Real.exp (9 * t) / b_lvl +
        (b_lvl ^ 2 * R_K ^ 2 + b_lvl ^ 2 + b_lvl) * (Real.exp t - 1) / (k : ℝ) ^ 2 := by
    intro k hk b_lvl hb
    have hb_pos : 0 < b_lvl := (Nat.cast_nonneg n).trans_lt hb
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let τ : sys.Ω → ℝ≥0∞ := fun ω => min (sys.τ_k k ω) (sys.σ_b b_lvl ω)
    have hτ : IsAdmStop sys τ := Or.inr ⟨k, b_lvl, hb, rfl⟩
    let Aset : Set sys.Ω := {ω | sys.τ_k k ω ≤ ENNReal.ofReal t ∧ sys.σ_b b_lvl ω < sys.τ_k k ω}
    let Bset : Set sys.Ω := {ω | sys.τ_k k ω ≤ ENNReal.ofReal t ∧ sys.τ_k k ω ≤ sys.σ_b b_lvl ω}
    have hsub : {ω | sys.τ_k k ω ≤ ENNReal.ofReal t} ⊆ Aset ∪ Bset := by
      intro ω hω
      rcases lt_or_ge (sys.σ_b b_lvl ω) (sys.τ_k k ω) with hlt | hle
      · exact Or.inl ⟨hω, hlt⟩
      · exact Or.inr ⟨hω, hle⟩
    have hA_meas : MeasurableSet Aset :=
      (measurableSet_le (sys.meas_τ_k k) measurable_const).inter
        (measurableSet_lt (sys.meas_σ_b b_lvl) (sys.meas_τ_k k))
    have hB_meas : MeasurableSet Bset :=
      (measurableSet_le (sys.meas_τ_k k) measurable_const).inter
        (measurableSet_le (sys.meas_τ_k k) (sys.meas_σ_b b_lvl))
    -- Markov bound on `Aset` using `trace_moment_stopped` for `p = 1`:
    have hA_bound : (sys.prob Aset).toReal ≤ (n : ℝ) * Real.exp (9 * t) / b_lvl := by
      have htr1 := trace_moment_stopped hlet hn hρ sys hτ (p := 1) le_rfl ht
      simp only [pow_one, mul_one, Nat.sub_self, mul_zero, add_zero, Nat.cast_ofNat] at htr1
      obtain ⟨x₀, hx₀⟩ := hρ.body.2.2.mono interior_subset
      obtain ⟨DΦ, D2Φ, hD1, hD2, hD2c, _, _⟩ := clm_pow_hasFDeriv2 (clmTrL n) (p := 1) le_rfl
      have hint_T : Integrable (fun ω => (sys.L_t (stopTime t τ ω) ω).trace) sys.prob := by
        have := (sys.ito_formula x₀ hx₀ τ hτ (fun y => (clmTrL n y) ^ 1) DΦ D2Φ hD1 hD2 hD2c t ht).1
        simpa only [clmTrL_apply, pow_one] using this
      have hT_nn : ∀ ω, 0 ≤ (sys.L_t (stopTime t τ ω) ω).trace := fun ω => by
        have hlt := hτ.ofReal_stopTime_lt_exp ht ω
        have hL : (sys.L_t (stopTime t τ ω) ω).PosDef := by
          rw [sys.L_eq_inv _ (stopTime_nonneg ht τ ω) ω hlt]
          exact (sys.A_posDef _ (stopTime_nonneg ht τ ω) ω hlt).inv
        exact posSemidef_trace_nonneg hL.posSemidef
      have hge : ∀ ω ∈ Aset, b_lvl ≤ (sys.L_t (stopTime t τ ω) ω).trace := fun ω ⟨h1, h2⟩ => by
        have hτ_eq : τ ω = sys.σ_b b_lvl ω := min_eq_right h2.le
        have hst_eq : stopTime t τ ω = (sys.σ_b b_lvl ω).toReal := by
          rw [stopTime_eq_toReal_of_le τ ω (hτ_eq ▸ h2.le.trans h1), hτ_eq]
        rw [hst_eq]
        exact sys.σ_b_hit b_lvl hb t ht ω (h2.le.trans h1)
          (h2.trans_le (le_iSup (fun j => sys.τ_k j ω) k))
      have hmarkov : b_lvl * (sys.prob Aset).toReal ≤
          ∫ ω, (sys.L_t (stopTime t τ ω) ω).trace ∂sys.prob := by
        calc b_lvl * (sys.prob Aset).toReal
            = ∫ _ω in Aset, b_lvl ∂sys.prob := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ ω in Aset, (sys.L_t (stopTime t τ ω) ω).trace ∂sys.prob :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                hint_T.integrableOn hA_meas hge
          _ ≤ ∫ ω, (sys.L_t (stopTime t τ ω) ω).trace ∂sys.prob :=
              setIntegral_le_integral hint_T (.of_forall hT_nn)
      exact (le_div_iff₀ hb_pos).mpr (by linarith)
    -- Markov bound on `Bset` using `param_moment_stopped`:
    have hB_bound : (sys.prob Bset).toReal ≤
        (b_lvl ^ 2 * R_K ^ 2 + b_lvl ^ 2 + b_lvl) * (Real.exp t - 1) / (k : ℝ) ^ 2 := by
      have hpm := param_moment_stopped hρ sys k hb hRK_pos hRK ht
      obtain ⟨x₀, hx₀⟩ := hρ.body.2.2.mono interior_subset
      obtain ⟨DΦ, D2Φ, hD1, hD2, hD2c, _, _⟩ := hasFDeriv2_param n
      have hint_P : Integrable (fun ω =>
          euclidNormSq (sys.θ_t (stopTime t τ ω) ω) +
          frobNormSq (sys.H_t (stopTime t τ ω) ω)) sys.prob :=
        (sys.ito_formula x₀ hx₀ τ hτ
          (fun y => euclidNormSq y.1 + frobNormSq (stH y)) DΦ D2Φ hD1 hD2 hD2c t ht).1
      have hge : ∀ ω ∈ Bset, (k : ℝ) ^ 2 ≤
          euclidNormSq (sys.θ_t (stopTime t τ ω) ω) +
          frobNormSq (sys.H_t (stopTime t τ ω) ω) := fun ω ⟨h1, h2⟩ => by
        have hτ_eq : τ ω = sys.τ_k k ω := min_eq_left h2
        have hst_eq : stopTime t τ ω = (sys.τ_k k ω).toReal := by
          rw [stopTime_eq_toReal_of_le τ ω (hτ_eq ▸ h1), hτ_eq]
        rw [hst_eq]
        exact sys.τ_k_exit k t ht ω h1
      have hmarkov : (k : ℝ) ^ 2 * (sys.prob Bset).toReal ≤
          ∫ ω, (euclidNormSq (sys.θ_t (stopTime t τ ω) ω) +
            frobNormSq (sys.H_t (stopTime t τ ω) ω)) ∂sys.prob := by
        calc (k : ℝ) ^ 2 * (sys.prob Bset).toReal
            = ∫ _ω in Bset, (k : ℝ) ^ 2 ∂sys.prob := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ ω in Bset, (euclidNormSq (sys.θ_t (stopTime t τ ω) ω) +
                frobNormSq (sys.H_t (stopTime t τ ω) ω)) ∂sys.prob :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                hint_P.integrableOn hB_meas hge
          _ ≤ ∫ ω, (euclidNormSq (sys.θ_t (stopTime t τ ω) ω) +
                frobNormSq (sys.H_t (stopTime t τ ω) ω)) ∂sys.prob :=
              setIntegral_le_integral hint_P
                (.of_forall fun ω => add_nonneg (euclidNormSq_nonneg _) (frobNormSq_nonneg _))
      exact (le_div_iff₀ (pow_pos hk_pos 2)).mpr (by linarith)
    have hunion : (sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal t}).toReal ≤
        (sys.prob Aset).toReal + (sys.prob Bset).toReal := by
      have h1 : sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal t} ≤ sys.prob Aset + sys.prob Bset :=
        (measure_mono hsub).trans (measure_union_le Aset Bset)
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    linarith
  -- Deduce `Tendsto (fun k => (prob {τ_k k ≤ ofReal t}).toReal) atTop (𝓝 0)`:
  have htend : Tendsto (fun k => (sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal t}).toReal)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set b_lvl : ℝ := max ((n : ℝ) + 1) (2 * ((n : ℝ) * Real.exp (9 * t)) / ε + 1)
    have hb : (n : ℝ) < b_lvl := by
      have : (n : ℝ) < (n : ℝ) + 1 := by linarith
      exact this.trans_le (le_max_left _ _)
    have hb_pos : 0 < b_lvl := (Nat.cast_nonneg n).trans_lt hb
    have hterm1 : (n : ℝ) * Real.exp (9 * t) / b_lvl < ε / 2 := by
      have h1 : 2 * ((n : ℝ) * Real.exp (9 * t)) / ε < b_lvl :=
        (lt_add_one _).trans_le (le_max_right _ _)
      rw [div_lt_iff₀ hb_pos]
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    set C_b : ℝ := (b_lvl ^ 2 * R_K ^ 2 + b_lvl ^ 2 + b_lvl) * (Real.exp t - 1)
    have hCb_nn : 0 ≤ C_b := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp ht))
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (2 * C_b / ε) + 1)
    refine ⟨max N 1, fun k hk => ?_⟩
    have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
    have hkN : N ≤ k := (le_max_left N 1).trans hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hterm2 : C_b / (k : ℝ) ^ 2 < ε / 2 := by
      have hk_gt : Real.sqrt (2 * C_b / ε) < (k : ℝ) := by
        have h1 : Real.sqrt (2 * C_b / ε) + 1 < (N : ℝ) := hN
        have h2 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
        linarith
      have hsq : 2 * C_b / ε < (k : ℝ) ^ 2 := by
        have hnn : 0 ≤ Real.sqrt (2 * C_b / ε) := Real.sqrt_nonneg _
        have hlt := mul_self_lt_mul_self hnn hk_gt
        rwa [Real.mul_self_sqrt (by positivity), ← sq] at hlt
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      rw [div_lt_iff₀ (pow_pos hk_pos 2)]
      have h3 := (div_lt_iff₀ hε).mp hsq
      linarith
    have hb_k := hbound k hk1 b_lvl hb
    linarith
  refine ⟨htend, ?_⟩
  -- Deduce nonexplosion `prob {⨆ j, τ_k j ≤ ofReal t} = 0`:
  rw [ae_iff]
  have hset_eq : {ω | ¬ ENNReal.ofReal t < ⨆ j, sys.τ_k j ω} =
      {ω | ⨆ j, sys.τ_k j ω ≤ ENNReal.ofReal t} := by
    ext ω; simp [not_lt]
  rw [hset_eq]
  have hle0 : (sys.prob {ω | ⨆ j, sys.τ_k j ω ≤ ENNReal.ofReal t}).toReal ≤ 0 := by
    refine ge_of_tendsto' htend fun k => ?_
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
    exact (le_iSup (fun j => sys.τ_k j ω) k).trans hω
  have hzero : (sys.prob {ω | ⨆ j, sys.τ_k j ω ≤ ENNReal.ofReal t}).toReal = 0 :=
    le_antisymm hle0 ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top _ _)

/-- Deterministic-time trace moment bound by Fatou's lemma as `k → ∞`. -/
theorem trace_moment_fatou (hlet : LetwinInput) {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (sys : EldanLocalizationSystem K P b Z ρ)
    {p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    let _ := sys.instMeas
    (∫⁻ ω, ENNReal.ofReal ((sys.L_t t ω).trace ^ p) ∂sys.prob) ≤
      ENNReal.ofReal ((n : ℝ) ^ p * Real.exp (((9 * p + 4 * p * (p - 1) : ℕ) : ℝ) * t)) := by
  let _ := sys.instMeas
  have : IsProbabilityMeasure sys.prob := sys.isProb
  have hne := (nonexplosion_and_tail hlet hn hρ sys ht).2
  let fseq : ℕ → sys.Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal ((sys.L_t (stopTime t (sys.τ_k k) ω) ω).trace ^ p)
  have hf_meas : ∀ k, Measurable (fseq k) := fun k => by
    apply ENNReal.measurable_ofReal.comp
    have hst : Measurable (fun ω => (stopTime t (sys.τ_k k) ω, ω)) :=
      ((measurable_stopTime (sys.meas_τ_k k)).comp
        (measurable_const.prodMk measurable_id)).prodMk measurable_id
    have hL := sys.meas_L.comp hst
    exact (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hL)).pow_const p
  have hliminf_eq : ∀ᵐ ω ∂sys.prob,
      liminf (fun k => fseq k ω) atTop = ENNReal.ofReal ((sys.L_t t ω).trace ^ p) := by
    filter_upwards [hne] with ω hω
    obtain ⟨k₀, hk₀⟩ := lt_iSup_iff.mp hω
    have hev : ∀ᶠ k in atTop, fseq k ω = ENNReal.ofReal ((sys.L_t t ω).trace ^ p) := by
      filter_upwards [eventually_ge_atTop k₀] with k hk
      have hmono : sys.τ_k k₀ ω ≤ sys.τ_k k ω := by
        induction hk with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (sys.τ_k_mono _ ω)
      simp only [fseq, stopTime_eq_of_lt (sys.τ_k k) ω (hk₀.trans_le hmono)]
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).liminf_eq
  calc ∫⁻ ω, ENNReal.ofReal ((sys.L_t t ω).trace ^ p) ∂sys.prob
      = ∫⁻ ω, liminf (fun k => fseq k ω) atTop ∂sys.prob :=
        lintegral_congr_ae (hliminf_eq.mono fun _ h => h.symm)
    _ ≤ liminf (fun k => ∫⁻ ω, fseq k ω ∂sys.prob) atTop :=
        lintegral_liminf_le hf_meas
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ p * Real.exp (((9 * p + 4 * p * (p - 1) : ℕ) : ℝ) * t)) := by
        refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun k => ?_))
        have hτ : IsAdmStop sys (sys.τ_k k) := Or.inl ⟨k, rfl⟩
        obtain ⟨x₀, hx₀⟩ := hρ.body.2.2.mono interior_subset
        obtain ⟨DΦ, D2Φ, hD1, hD2, hD2c, _, _⟩ := clm_pow_hasFDeriv2 (clmTrL n) hp
        have hint : Integrable (fun ω => (sys.L_t (stopTime t (sys.τ_k k) ω) ω).trace ^ p)
            sys.prob := by
          simpa only [clmTrL_apply] using
            (sys.ito_formula x₀ hx₀ (sys.τ_k k) hτ
              (fun y => (clmTrL n y) ^ p) DΦ D2Φ hD1 hD2 hD2c t ht).1
        have hnn : ∀ ω, 0 ≤ (sys.L_t (stopTime t (sys.τ_k k) ω) ω).trace ^ p := fun ω => by
          have hlt := hτ.ofReal_stopTime_lt_exp ht ω
          have hL : (sys.L_t (stopTime t (sys.τ_k k) ω) ω).PosDef := by
            rw [sys.L_eq_inv _ (stopTime_nonneg ht _ ω) ω hlt]
            exact (sys.A_posDef _ (stopTime_nonneg ht _ ω) ω hlt).inv
          exact pow_nonneg (posSemidef_trace_nonneg hL.posSemidef) p
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)]
        exact ENNReal.ofReal_le_ofReal (trace_moment_stopped hlet hn hρ sys hτ hp ht)

/-! ## Section 6: Peak Bound on `f_t(x)` and Boundary Mean Identities `(3.6)` -/

/-- Peak bound on `f_t(s, ω, x)`: `0 < f_t s ω x` and `(f_t s ω x)^2 ≤ C_f * (tr L_t)^n`
for all `x ∈ K` and all pre-explosion `(s, ω)`. -/
theorem exists_peak_bound_f_t (hkl : KlartagLehecInput) {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (sys : EldanLocalizationSystem K P b Z ρ) :
    ∃ C_f > 0, ∀ s ≥ 0, ∀ ω, ENNReal.ofReal s < ⨆ j, sys.τ_k j ω → ∀ x ∈ K,
      0 < sys.f_t s ω x ∧ (sys.f_t s ω x) ^ 2 ≤ C_f * (sys.L_t s ω).trace ^ n := by
  obtain ⟨C₀, hC₀, hpeak⟩ := peak_bound_of_kl hkl
  have hK_ne : K.Nonempty := hρ.body.2.2.mono interior_subset
  obtain ⟨x_min, hx_min_K, hx_min⟩ :=
    hρ.body.1.exists_isMinOn hK_ne (tiltedExt_continuous P b Z).continuousOn
  set c_ρ : ℝ := tiltedExt P b Z x_min
  have hc_ρ : 0 < c_ρ := tiltedExt_pos P b hρ.posZ x_min
  refine ⟨(C₀ ^ n / c_ρ) ^ 2, by positivity, fun s hs ω hω x hxK => ?_⟩
  have hρ_s := sys.tiltedDensity s hs ω hω
  have hlog_s := tiltedBody_toLogConcave hρ_s
  have hpos_f : 0 < sys.f_t s ω x := by
    have ht1 := sys.tiltedExt_eq s hs ω hω x hxK
    have hp1 : 0 < tiltedExt (P + sys.H_t s ω) (b - sys.θ_t s ω) (sys.Z_t s ω) x :=
      tiltedExt_pos _ _ hρ_s.posZ x
    have hp2 : 0 < tiltedExt P b Z x := tiltedExt_pos P b hρ.posZ x
    rw [ht1] at hp1
    exact pos_of_mul_pos_left hp1 hp2.le
  refine ⟨hpos_f, ?_⟩
  have hA_pd := sys.A_posDef s hs ω hω
  have hL_eq := sys.L_eq_inv s hs ω hω
  have hL_pd : (sys.L_t s ω).PosDef := by rw [hL_eq]; exact hA_pd.inv
  have hpk := hpeak n hn (fun y => sys.f_t s ω y * ρ y) hlog_s
  rw [sys.cov_eq s hs ω hω] at hpk
  obtain ⟨_, _, hmode_max⟩ := hlog_s.mode
  have hfx_le_sup : sys.f_t s ω x * c_ρ ≤ ⨆ y : Vec n, sys.f_t s ω y * ρ y := by
    have h1 : sys.f_t s ω x * c_ρ ≤ sys.f_t s ω x * ρ x := by
      rw [hρ.onBody x hxK]
      exact mul_le_mul_of_nonneg_left (hx_min hxK) hpos_f.le
    exact h1.trans (le_ciSup ⟨_, Set.forall_mem_range.mpr hmode_max⟩ x)
  have hprod : sys.f_t s ω x * c_ρ * Real.sqrt (sys.A_t s ω).det ≤ C₀ ^ n :=
    (mul_le_mul_of_nonneg_right hfx_le_sup (Real.sqrt_nonneg _)).trans hpk
  have hsq : (sys.f_t s ω x) ^ 2 * c_ρ ^ 2 * (sys.A_t s ω).det ≤ (C₀ ^ n) ^ 2 := by
    have h1 : (sys.f_t s ω x * c_ρ * Real.sqrt (sys.A_t s ω).det) ^ 2 ≤ (C₀ ^ n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hprod 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hA_pd.det_pos.le] at h1
    exact h1
  have hdet_inv : (sys.L_t s ω).det = (sys.A_t s ω).det⁻¹ := by
    rw [hL_eq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hdet_le : (sys.L_t s ω).det ≤ (sys.L_t s ω).trace ^ n := posDef_det_le_trace_pow hL_pd
  have hsq2 : (sys.f_t s ω x) ^ 2 ≤ (C₀ ^ n / c_ρ) ^ 2 * (sys.L_t s ω).det := by
    have hA_pos : 0 < (sys.A_t s ω).det := hA_pd.det_pos
    rw [hdet_inv, div_pow]
    have hdiv := div_le_div_of_nonneg_right hsq (mul_pos (pow_pos hc_ρ 2) hA_pos).le
    have hne1 : c_ρ ^ 2 ≠ 0 := (pow_pos hc_ρ 2).ne'
    have hne2 : (sys.A_t s ω).det ≠ 0 := hA_pos.ne'
    refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_))
    · field_simp [hne1, hne2]
    · field_simp [hne1, hne2]
  exact hsq2.trans (mul_le_mul_of_nonneg_left hdet_le (by positivity))

/-- `L^2`-Cauchy–Schwarz tail bound: if `E[g^2] ≤ M` and `g = 0` outside `S`, then
`∫ |g| ≤ √M * √(prob S)`. -/
theorem integral_indicator_le_sqrt_mul {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {S : Set Ω} (hS : MeasurableSet S)
    (hg_meas : AEStronglyMeasurable g μ) (hg2_int : Integrable (fun ω => g ω ^ 2) μ) :
    (∫ ω in S, |g ω| ∂μ) ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂μ) * Real.sqrt (μ S).toReal := by
  have hM_nn : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hS_nn : 0 ≤ (μ S).toReal := ENNReal.toReal_nonneg
  have hg_int : Integrable (fun ω => |g ω|) μ := by
    refine (hg2_int.add (integrable_const (1 : ℝ))).mono' hg_meas.norm (.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|g ω| - 1), sq_abs (g ω)]
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (μ S).toReal - 2 * t * (∫ ω in S, |g ω| ∂μ) +
      (∫ ω, g ω ^ 2 ∂μ) := fun t => by
    have h1 : 0 ≤ ∫ ω in S, (t - |g ω|) ^ 2 ∂μ :=
      setIntegral_nonneg hS fun ω _ => sq_nonneg _
    have h2 : (∫ ω in S, (t - |g ω|) ^ 2 ∂μ) =
        t ^ 2 * (μ S).toReal - 2 * t * (∫ ω in S, |g ω| ∂μ) + (∫ ω in S, g ω ^ 2 ∂μ) := by
      have hexp : (fun ω => (t - |g ω|) ^ 2) =
          fun ω => (t ^ 2 - (2 * t) * |g ω|) + g ω ^ 2 := by
        funext ω; rw [sub_sq, sq_abs]
      have hc_int : IntegrableOn (fun _ : Ω => t ^ 2) S μ :=
        integrableOn_const (measure_ne_top _ _)
      have hsub_int : IntegrableOn (fun ω => t ^ 2 - (2 * t) * |g ω|) S μ :=
        hc_int.sub (hg_int.integrableOn.const_mul (2 * t))
      rw [hexp, integral_add hsub_int hg2_int.integrableOn,
        integral_sub hc_int (hg_int.integrableOn.const_mul (2 * t)),
        setIntegral_const, smul_eq_mul, Measure.real, integral_const_mul]
      ring
    have h3 : (∫ ω in S, g ω ^ 2 ∂μ) ≤ ∫ ω, g ω ^ 2 ∂μ :=
      setIntegral_le_integral hg2_int (.of_forall fun ω => sq_nonneg _)
    linarith
  have hsq : (∫ ω in S, |g ω| ∂μ) ^ 2 ≤ (∫ ω, g ω ^ 2 ∂μ) * (μ S).toReal := by
    rcases hS_nn.eq_or_lt with h0 | hpos
    · have hS0 : μ S = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right (measure_ne_top _ _)
      rw [← h0, mul_zero, setIntegral_measure_zero _ hS0, zero_pow (by norm_num)]
    · have hopt := hquad ((∫ ω in S, |g ω| ∂μ) / (μ S).toReal)
      have : ((∫ ω in S, |g ω| ∂μ) / (μ S).toReal) ^ 2 * (μ S).toReal -
          2 * ((∫ ω in S, |g ω| ∂μ) / (μ S).toReal) * (∫ ω in S, |g ω| ∂μ) +
          (∫ ω, g ω ^ 2 ∂μ) =
          (∫ ω, g ω ^ 2 ∂μ) - (∫ ω in S, |g ω| ∂μ) ^ 2 / (μ S).toReal := by
        field_simp [hpos.ne']; ring
      rw [this] at hopt
      have := (div_le_iff₀ hpos).mp (by linarith :
        (∫ ω in S, |g ω| ∂μ) ^ 2 / (μ S).toReal ≤ ∫ ω, g ω ^ 2 ∂μ)
      linarith
  have hnn_lhs : 0 ≤ ∫ ω in S, |g ω| ∂μ := setIntegral_nonneg hS fun _ _ => abs_nonneg _
  rw [← Real.sqrt_mul hM_nn]
  exact Real.le_sqrt_of_sq_le hsq

/-- Equation `(3.6)`: `𝔼[f_t(x)] = 1` and `𝔼[f_t(x) m_t j] = (1 - e^{-t}) x j` for all `x ∈ K`,
`t ≥ 0`. -/
theorem boundary_mean_identities (hkl : KlartagLehecInput) (hlet : LetwinInput)
    {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (sys : EldanLocalizationSystem K P b Z ρ)
    {x : Vec n} (hx : x ∈ K) :
    let _ := sys.instMeas
    ∀ t ≥ 0,
      Integrable (fun ω => sys.f_t t ω x) sys.prob ∧
      (∀ j : Fin n, Integrable (fun ω => sys.f_t t ω x * sys.m_t t ω j) sys.prob) ∧
      (∫ ω, sys.f_t t ω x ∂sys.prob) = 1 ∧
      (∀ j : Fin n, (∫ ω, sys.f_t t ω x * sys.m_t t ω j ∂sys.prob) = (1 - Real.exp (-t)) * x j) := by
  let _ := sys.instMeas
  have : IsProbabilityMeasure sys.prob := sys.isProb
  obtain ⟨C_f, hCf_pos, hCf⟩ := exists_peak_bound_f_t hkl hn hρ sys
  obtain ⟨R_K, hRK_pos, hRK⟩ := exists_body_radius hρ.body
  set α_n : ℝ := ((9 * n + 4 * n * (n - 1) : ℕ) : ℝ)
  -- Helper: `L^2` integrability and bound on `f_t s ω x` and `f_t (stopTime s (τ_k k) ω) ω x`:
  have hf_sq_bound : ∀ s ≥ 0,
      Integrable (fun ω => sys.f_t s ω x ^ 2) sys.prob ∧
      (∫ ω, sys.f_t s ω x ^ 2 ∂sys.prob) ≤ C_f * ((n : ℝ) ^ n * Real.exp (α_n * s)) := by
    intro s hs
    have hne := (nonexplosion_and_tail hlet hn hρ sys hs).2
    have hT_fatou := trace_moment_fatou hlet hn hρ sys (p := n) hn hs
    have hT_int : Integrable (fun ω => (sys.L_t s ω).trace ^ n) sys.prob := by
      have hmeas_T : Measurable (fun ω => (sys.L_t s ω).trace ^ n) :=
        (Finset.measurable_sum _ fun i _ =>
          (measurable_pi_apply i).comp ((measurable_pi_apply i).comp
            (sys.meas_L.comp (measurable_const.prodMk measurable_id)))).pow_const n
      have hnn_T : ∀ᵐ ω ∂sys.prob, 0 ≤ (sys.L_t s ω).trace ^ n := by
        filter_upwards [hne] with ω hω
        have hL : (sys.L_t s ω).PosDef := by
          rw [sys.L_eq_inv s hs ω hω]; exact (sys.A_posDef s hs ω hω).inv
        exact pow_nonneg (posSemidef_trace_nonneg hL.posSemidef) n
      refine ⟨hmeas_T.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn_T]
      exact hT_fatou.trans_lt ENNReal.ofReal_lt_top
    have hT_le : (∫ ω, (sys.L_t s ω).trace ^ n ∂sys.prob) ≤
        (n : ℝ) ^ n * Real.exp (α_n * s) := by
      have hnn_T : ∀ᵐ ω ∂sys.prob, 0 ≤ (sys.L_t s ω).trace ^ n := by
        filter_upwards [hne] with ω hω
        have hL : (sys.L_t s ω).PosDef := by
          rw [sys.L_eq_inv s hs ω hω]; exact (sys.A_posDef s hs ω hω).inv
        exact pow_nonneg (posSemidef_trace_nonneg hL.posSemidef) n
      have h1 := ofReal_integral_eq_lintegral_ofReal hT_int hnn_T
      rw [← h1] at hT_fatou
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hT_fatou
    have hf_meas : Measurable (fun ω => sys.f_t s ω x ^ 2) :=
      ((sys.meas_f_time x hx).comp (measurable_const.prodMk measurable_id)).pow_const 2
    have hdom : ∀ᵐ ω ∂sys.prob, ‖sys.f_t s ω x ^ 2‖ ≤ C_f * (sys.L_t s ω).trace ^ n := by
      filter_upwards [hne] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hCf s hs ω hω x hx).2
    have hint : Integrable (fun ω => sys.f_t s ω x ^ 2) sys.prob :=
      (hT_int.const_mul C_f).mono' hf_meas.aestronglyMeasurable hdom
    refine ⟨hint, ?_⟩
    calc ∫ ω, sys.f_t s ω x ^ 2 ∂sys.prob
        ≤ ∫ ω, C_f * (sys.L_t s ω).trace ^ n ∂sys.prob :=
          integral_mono_ae hint (hT_int.const_mul C_f)
            (hdom.mono fun ω h => by rwa [Real.norm_of_nonneg (sq_nonneg _)] at h)
      _ = C_f * ∫ ω, (sys.L_t s ω).trace ^ n ∂sys.prob := integral_const_mul _ _
      _ ≤ C_f * ((n : ℝ) ^ n * Real.exp (α_n * s)) := mul_le_mul_of_nonneg_left hT_le hCf_pos.le
  have hf_stop_sq_bound : ∀ (k : ℕ), ∀ s ≥ 0,
      Integrable (fun ω => sys.f_t (stopTime s (sys.τ_k k) ω) ω x ^ 2) sys.prob ∧
      (∫ ω, sys.f_t (stopTime s (sys.τ_k k) ω) ω x ^ 2 ∂sys.prob) ≤
        C_f * ((n : ℝ) ^ n * Real.exp (α_n * s)) := by
    intro k s hs
    have hτ : IsAdmStop sys (sys.τ_k k) := Or.inl ⟨k, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hρ.body.2.2.mono interior_subset
    obtain ⟨DΦ, D2Φ, hD1, hD2, hD2c, _, _⟩ := clm_pow_hasFDeriv2 (clmTrL n) hn
    have hT_int : Integrable (fun ω => (sys.L_t (stopTime s (sys.τ_k k) ω) ω).trace ^ n) sys.prob := by
      simpa only [clmTrL_apply] using
        (sys.ito_formula x₀ hx₀ (sys.τ_k k) hτ (fun y => (clmTrL n y) ^ n) DΦ D2Φ hD1 hD2 hD2c s hs).1
    have hT_le := trace_moment_stopped hlet hn hρ sys hτ hn hs
    have hf_meas : Measurable (fun ω => sys.f_t (stopTime s (sys.τ_k k) ω) ω x ^ 2) := by
      have hst : Measurable (fun ω => (stopTime s (sys.τ_k k) ω, ω)) :=
        ((measurable_stopTime (sys.meas_τ_k k)).comp
          (measurable_const.prodMk measurable_id)).prodMk measurable_id
      exact ((sys.meas_f_time x hx).comp hst).pow_const 2
    have hdom : ∀ ω, ‖sys.f_t (stopTime s (sys.τ_k k) ω) ω x ^ 2‖ ≤
        C_f * (sys.L_t (stopTime s (sys.τ_k k) ω) ω).trace ^ n := fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hCf _ (stopTime_nonneg hs _ ω) ω (hτ.ofReal_stopTime_lt_exp hs ω) x hx).2
    have hint := (hT_int.const_mul C_f).mono' hf_meas.aestronglyMeasurable (.of_forall hdom)
    refine ⟨hint, ?_⟩
    calc ∫ ω, sys.f_t (stopTime s (sys.τ_k k) ω) ω x ^ 2 ∂sys.prob
        ≤ ∫ ω, C_f * (sys.L_t (stopTime s (sys.τ_k k) ω) ω).trace ^ n ∂sys.prob :=
          integral_mono hint (hT_int.const_mul C_f) fun ω => by
            simpa [Real.norm_of_nonneg (sq_nonneg _)] using hdom ω
      _ = C_f * ∫ ω, (sys.L_t (stopTime s (sys.τ_k k) ω) ω).trace ^ n ∂sys.prob :=
          integral_const_mul _ _
      _ ≤ C_f * ((n : ℝ) ^ n * Real.exp (α_n * s)) := mul_le_mul_of_nonneg_left hT_le hCf_pos.le
  -- Integrability of `f_t s ω x` and `f_t s ω x * m_t s ω j`:
  have hf_int : ∀ s ≥ 0, Integrable (fun ω => sys.f_t s ω x) sys.prob := fun s hs => by
    have hf_meas : Measurable (fun ω => sys.f_t s ω x) :=
      (sys.meas_f_time x hx).comp (measurable_const.prodMk measurable_id)
    refine ((hf_sq_bound s hs).1.add (integrable_const (1 : ℝ))).mono'
      hf_meas.aestronglyMeasurable (.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|sys.f_t s ω x| - 1), sq_abs (sys.f_t s ω x)]
  have hfm_int : ∀ s ≥ 0, ∀ j : Fin n,
      Integrable (fun ω => sys.f_t s ω x * sys.m_t s ω j) sys.prob := fun s hs j => by
    have hne := (nonexplosion_and_tail hlet hn hρ sys hs).2
    have hmeas : Measurable (fun ω => sys.f_t s ω x * sys.m_t s ω j) :=
      ((sys.meas_f_time x hx).comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_pi_apply j).comp (sys.meas_m.comp (measurable_const.prodMk measurable_id)))
    refine ((hf_int s hs).norm.const_mul R_K).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hne] with ω hω
    have hm_le : |sys.m_t s ω j| ≤ R_K := by
      have h1 : euclidNormSq (sys.m_t s ω) ≤ R_K ^ 2 := by
        rw [← sys.mean_eq s hs ω hω]
        exact hRK _ (interior_subset (tiltedBody_mean_mem_interior (sys.tiltedDensity s hs ω hω)))
      have h2 : sys.m_t s ω j ^ 2 ≤ R_K ^ 2 :=
        (Finset.single_le_sum (fun i _ => sq_nonneg (sys.m_t s ω i)) (Finset.mem_univ j)).trans h1
      nlinarith [sq_abs (sys.m_t s ω j), abs_nonneg (sys.m_t s ω j)]
    rw [norm_mul, Real.norm_eq_abs, mul_comm R_K]
    exact mul_le_mul_of_nonneg_left hm_le (abs_nonneg _)
  -- Step A: Prove `𝔼[f_t t ω x] = 1` for all `t ≥ 0`:
  have hexp_f : ∀ t ≥ 0, (∫ ω, sys.f_t t ω x ∂sys.prob) = 1 := by
    intro t ht
    have htail := (nonexplosion_and_tail hlet hn hρ sys ht).1
    have hseq : ∀ k : ℕ, (∫ ω, sys.f_t (stopTime t (sys.τ_k k) ω) ω x ∂sys.prob) = 1 := fun k => by
      have hτ : IsAdmStop sys (sys.τ_k k) := Or.inl ⟨k, rfl⟩
      have hito := sys.ito_formula x hx (sys.τ_k k) hτ (fun y => clmf y)
        (fun _ => clmf) (fun _ => 0) (fun z => clmf.hasFDerivAt) (fun z => hasFDerivAt_const _ z)
        (fun _ _ => continuous_const) t ht
      have h0 : (∫ ω, sys.f_t 0 ω x ∂sys.prob) = 1 := by
        simp_rw [sys.f_zero _ x]; simp
      have heq := hito.2.2.2
      dsimp only at heq
      simp [clmf_apply, h0] at heq
      exact heq
    -- Pass `k → ∞` via `L^2` Cauchy–Schwarz on `S_k = {τ_k k ≤ ofReal t}`:
    have htend_f : Tendsto (fun k => ∫ ω, sys.f_t (stopTime t (sys.τ_k k) ω) ω x ∂sys.prob)
        atTop (𝓝 (∫ ω, sys.f_t t ω x ∂sys.prob)) := by
      set M_f := C_f * ((n : ℝ) ^ n * Real.exp (α_n * t))
      have hMf_nn : 0 ≤ M_f := by positivity
      have hdiff : ∀ k : ℕ,
          |(∫ ω, sys.f_t (stopTime t (sys.τ_k k) ω) ω x ∂sys.prob) -
            (∫ ω, sys.f_t t ω x ∂sys.prob)| ≤
          2 * Real.sqrt M_f * Real.sqrt (sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal t}).toReal := by
        intro k
        have hτ : IsAdmStop sys (sys.τ_k k) := Or.inl ⟨k, rfl⟩
        have hf_k_int : Integrable (fun ω => sys.f_t (stopTime t (sys.τ_k k) ω) ω x) sys.prob :=
          (sys.ito_formula x hx (sys.τ_k k) hτ (fun y => clmf y) (fun _ => clmf) (fun _ => 0)
            (fun _ => clmf.hasFDerivAt) (fun _ => hasFDerivAt_const _ _) (fun _ _ => continuous_const) t ht).1
        let Sk : Set sys.Ω := {ω | sys.τ_k k ω ≤ ENNReal.ofReal t}
        have hSk_meas : MeasurableSet Sk := measurableSet_le (sys.meas_τ_k k) measurable_const
        rw [← integral_sub hf_k_int (hf_int t ht)]
        have h1 : |∫ ω, (sys.f_t (stopTime t (sys.τ_k k) ω) ω x - sys.f_t t ω x) ∂sys.prob| ≤
            ∫ ω in Sk, (|sys.f_t (stopTime t (sys.τ_k k) ω) ω x| + |sys.f_t t ω x|) ∂sys.prob := by
          calc |∫ ω, (sys.f_t (stopTime t (sys.τ_k k) ω) ω x - sys.f_t t ω x) ∂sys.prob|
              ≤ ∫ ω, |sys.f_t (stopTime t (sys.τ_k k) ω) ω x - sys.f_t t ω x| ∂sys.prob :=
                abs_integral_le_integral_abs
            _ = ∫ ω in Sk, |sys.f_t (stopTime t (sys.τ_k k) ω) ω x - sys.f_t t ω x| ∂sys.prob := by
                rw [← integral_indicator hSk_meas]
                congr 1; funext ω
                by_cases hω : ω ∈ Sk
                · rw [Set.indicator_of_mem hω]
                · rw [Set.indicator_of_notMem hω,
                    stopTime_eq_of_lt (sys.τ_k k) ω (lt_of_not_ge hω), sub_self, abs_zero]
            _ ≤ ∫ ω in Sk, (|sys.f_t (stopTime t (sys.τ_k k) ω) ω x| + |sys.f_t t ω x|) ∂sys.prob :=
                setIntegral_mono_on (hf_k_int.sub (hf_int t ht)).abs.integrableOn
                  (hf_k_int.abs.add (hf_int t ht).abs).integrableOn hSk_meas fun ω _ =>
                  abs_sub _ _
        rw [integral_add hf_k_int.abs.integrableOn (hf_int t ht).abs.integrableOn] at h1
        have hcs1 := integral_indicator_le_sqrt_mul hSk_meas hf_k_int.aestronglyMeasurable
          (hf_stop_sq_bound k t ht).1
        have hcs2 := integral_indicator_le_sqrt_mul hSk_meas (hf_int t ht).aestronglyMeasurable
          (hf_sq_bound t ht).1
        have hsq1 : Real.sqrt (∫ ω, sys.f_t (stopTime t (sys.τ_k k) ω) ω x ^ 2 ∂sys.prob) ≤
            Real.sqrt M_f := Real.sqrt_le_sqrt (hf_stop_sq_bound k t ht).2
        have hsq2 : Real.sqrt (∫ ω, sys.f_t t ω x ^ 2 ∂sys.prob) ≤ Real.sqrt M_f :=
          Real.sqrt_le_sqrt (hf_sq_bound t ht).2
        have hr_nn : 0 ≤ Real.sqrt (sys.prob Sk).toReal := Real.sqrt_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hsq1 hr_nn, mul_le_mul_of_nonneg_right hsq2 hr_nn]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) hdiff ?_
      have hsq0 : Tendsto (fun k => Real.sqrt (sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal t}).toReal)
          atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp htail
        simpa [Function.comp_def] using h
      simpa using hsq0.const_mul (2 * Real.sqrt M_f)
    exact tendsto_nhds_unique htend_f (by simpa only [hseq] using tendsto_const_nhds (x := (1 : ℝ)))
  -- Step B: Prove `𝔼[f_t t ω x * m_t t ω j] = (1 - e^{-t}) * x j` for all `j, t ≥ 0`:
  have hexp_fm : ∀ j : Fin n, ∀ t ≥ 0,
      (∫ ω, sys.f_t t ω x * sys.m_t t ω j ∂sys.prob) = (1 - Real.exp (-t)) * x j := by
    intro j T hT
    obtain ⟨DΦ, D2Φ, hD1, hD2, hD2c, hD1_eq, hD2_eq⟩ := clm_mul_hasFDeriv2 (clmf (n := n)) (clmm j)
    let u : ℝ → ℝ := fun t => ∫ ω, sys.f_t t ω x * sys.m_t t ω j ∂sys.prob
    -- Prove integral equation `u t = ∫ s in Ioc 0 t, (x j - u s)` for all `t ∈ [0, T]`:
    have hu_eq : ∀ t ∈ Set.Icc 0 T, u t = ∫ s in Set.Ioc 0 t, (x j - u s) := by
      intro t ht
      have hito_k : ∀ k : ℕ,
          (∫ ω, sys.f_t (stopTime t (sys.τ_k k) ω) ω x *
              sys.m_t (stopTime t (sys.τ_k k) ω) ω j ∂sys.prob) =
          ∫ s in Set.Ioc 0 t,
            ∫ ω, (if ENNReal.ofReal s < sys.τ_k k ω then
              sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) ∂sys.prob := by
        intro k
        have hτ : IsAdmStop sys (sys.τ_k k) := Or.inl ⟨k, rfl⟩
        have hito := sys.ito_formula x hx (sys.τ_k k) hτ
          (fun y => clmf y * clmm j y) DΦ D2Φ hD1 hD2 hD2c t ht.1
        have h0 : (∫ ω, sys.f_t 0 ω x * sys.m_t 0 ω j ∂sys.prob) = 0 := by
          have : ∀ ω, sys.f_t 0 ω x * sys.m_t 0 ω j = 0 := fun ω => by
            rw [sys.m_zero ω]; simp
          simp_rw [this]; simp
        have hgen_eq : ∀ s ∈ Set.Ioc 0 t, ∀ ω,
            (if ENNReal.ofReal s < sys.τ_k k ω then
              DΦ (sys.θ_t s ω, sys.H_t s ω, sys.m_t s ω, sys.A_t s ω, sys.L_t s ω, sys.f_t s ω x)
                ((sys.L_t s ω).mulVec (sys.m_t s ω), sys.L_t s ω, 0, -sys.A_t s ω,
                 CFC.sqrt (sys.L_t s ω) * ((1 : Matrix (Fin n) (Fin n) ℝ) +
                   ∑ i, sys.S_t s ω i * sys.S_t s ω i) *
                   CFC.sqrt (sys.L_t s ω), 0) +
              (1 / 2 : ℝ) * ∑ i : Fin n,
                D2Φ (sys.θ_t s ω, sys.H_t s ω, sys.m_t s ω, sys.A_t s ω, sys.L_t s ω, sys.f_t s ω x)
                  ((CFC.sqrt (sys.L_t s ω)).mulVec (Pi.single i 1), 0,
                   (CFC.sqrt (sys.A_t s ω)).mulVec (Pi.single i 1),
                   CFC.sqrt (sys.A_t s ω) * sys.S_t s ω i * CFC.sqrt (sys.A_t s ω),
                   -(CFC.sqrt (sys.L_t s ω) * sys.S_t s ω i * CFC.sqrt (sys.L_t s ω)),
                   sys.f_t s ω x * ((CFC.sqrt (sys.L_t s ω)).mulVec (x - sys.m_t s ω) i))
                  ((CFC.sqrt (sys.L_t s ω)).mulVec (Pi.single i 1), 0,
                   (CFC.sqrt (sys.A_t s ω)).mulVec (Pi.single i 1),
                   CFC.sqrt (sys.A_t s ω) * sys.S_t s ω i * CFC.sqrt (sys.A_t s ω),
                   -(CFC.sqrt (sys.L_t s ω) * sys.S_t s ω i * CFC.sqrt (sys.L_t s ω)),
                   sys.f_t s ω x * ((CFC.sqrt (sys.L_t s ω)).mulVec (x - sys.m_t s ω) i))
            else 0) =
            if ENNReal.ofReal s < sys.τ_k k ω then
              sys.f_t s ω x * (x j - sys.m_t s ω j) else 0 := by
          intro s hs ω
          by_cases hlt : ENNReal.ofReal s < sys.τ_k k ω
          · simp only [hlt, ↓reduceIte, hD1_eq, hD2_eq, clmf_apply, clmm_apply, Pi.zero_apply,
              mul_zero, add_zero, zero_add]
            rw [← Finset.mul_sum]
            have hlt_exp : ENNReal.ofReal s < ⨆ i, sys.τ_k i ω := hτ.ofReal_le_lt_exp hlt.le
            have hA_pd := sys.A_posDef s hs.1.le ω hlt_exp
            have hAL : CFC.sqrt (sys.A_t s ω) * CFC.sqrt (sys.L_t s ω) = 1 := by
              rw [sys.L_eq_inv s hs.1.le ω hlt_exp]
              exact sqrt_mul_sqrt_inv hA_pd
            have hsum_eq : (∑ i : Fin n,
                sys.f_t s ω x * (CFC.sqrt (sys.L_t s ω)).mulVec (x - sys.m_t s ω) i *
                  (CFC.sqrt (sys.A_t s ω)).mulVec (Pi.single i 1) j) =
                sys.f_t s ω x * (x j - sys.m_t s ω j) := by
              have hmv : ∀ i : Fin n,
                  (CFC.sqrt (sys.A_t s ω)).mulVec (Pi.single i 1) j =
                    CFC.sqrt (sys.A_t s ω) j i := fun i => by
                simp [Matrix.mulVec, dotProduct, Pi.single_apply]
              simp_rw [hmv]
              have h1 : (∑ i : Fin n,
                  sys.f_t s ω x * (CFC.sqrt (sys.L_t s ω)).mulVec (x - sys.m_t s ω) i *
                    CFC.sqrt (sys.A_t s ω) j i) =
                  sys.f_t s ω x * ((CFC.sqrt (sys.A_t s ω)).mulVec
                    ((CFC.sqrt (sys.L_t s ω)).mulVec (x - sys.m_t s ω)) j) := by
                simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
              rw [h1, Matrix.mulVec_mulVec, hAL, Matrix.one_mulVec, Pi.sub_apply]
            have h2 : (1 / 2 : ℝ) * (2 * ∑ i : Fin n,
                sys.f_t s ω x * (CFC.sqrt (sys.L_t s ω)).mulVec (x - sys.m_t s ω) i *
                  (CFC.sqrt (sys.A_t s ω)).mulVec (Pi.single i 1) j) =
                ∑ i : Fin n,
                  sys.f_t s ω x * (CFC.sqrt (sys.L_t s ω)).mulVec (x - sys.m_t s ω) i *
                    (CFC.sqrt (sys.A_t s ω)).mulVec (Pi.single i 1) j := by ring
            linarith
          · simp only [hlt, ↓reduceIte]
        have heq := hito.2.2.2
        simp only [clmf_apply, clmm_apply, h0, zero_add] at heq
        rw [heq]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        congr 1; funext ω; exact hgen_eq s hs ω
      -- Limit of LHS as `k → ∞` equals `u t`:
      have hlhs_tend : Tendsto (fun k : ℕ =>
          ∫ ω, sys.f_t (stopTime t (sys.τ_k k) ω) ω x *
            sys.m_t (stopTime t (sys.τ_k k) ω) ω j ∂sys.prob) atTop (𝓝 (u t)) := by
        set M_f := C_f * ((n : ℝ) ^ n * Real.exp (α_n * t))
        have htail := (nonexplosion_and_tail hlet hn hρ sys ht.1).1
        have hdiff : ∀ k : ℕ,
            |(∫ ω, sys.f_t (stopTime t (sys.τ_k k) ω) ω x *
                sys.m_t (stopTime t (sys.τ_k k) ω) ω j ∂sys.prob) - u t| ≤
            2 * R_K * Real.sqrt M_f *
              Real.sqrt (sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal t}).toReal := by
          intro k
          have hτ : IsAdmStop sys (sys.τ_k k) := Or.inl ⟨k, rfl⟩
          have hfm_k_int : Integrable (fun ω => sys.f_t (stopTime t (sys.τ_k k) ω) ω x *
              sys.m_t (stopTime t (sys.τ_k k) ω) ω j) sys.prob :=
            (sys.ito_formula x hx (sys.τ_k k) hτ (fun y => clmf y * clmm j y) DΦ D2Φ hD1 hD2 hD2c
              t ht.1).1
          let Sk : Set sys.Ω := {ω | sys.τ_k k ω ≤ ENNReal.ofReal t}
          have hSk_meas : MeasurableSet Sk := measurableSet_le (sys.meas_τ_k k) measurable_const
          have hne := (nonexplosion_and_tail hlet hn hρ sys ht.1).2
          have hf_k_int : Integrable (fun ω => sys.f_t (stopTime t (sys.τ_k k) ω) ω x) sys.prob :=
            (sys.ito_formula x hx (sys.τ_k k) hτ (fun y => clmf y) (fun _ => clmf) (fun _ => 0)
              (fun _ => clmf.hasFDerivAt) (fun _ => hasFDerivAt_const _ _) (fun _ _ => continuous_const) t ht.1).1
          rw [← integral_sub hfm_k_int (hfm_int t ht.1 j)]
          have h1 : |∫ ω, (sys.f_t (stopTime t (sys.τ_k k) ω) ω x *
              sys.m_t (stopTime t (sys.τ_k k) ω) ω j - sys.f_t t ω x * sys.m_t t ω j) ∂sys.prob| ≤
              R_K * (∫ ω in Sk, |sys.f_t (stopTime t (sys.τ_k k) ω) ω x| ∂sys.prob +
                ∫ ω in Sk, |sys.f_t t ω x| ∂sys.prob) := by
            calc |∫ ω, _ ∂sys.prob|
                ≤ ∫ ω, |sys.f_t (stopTime t (sys.τ_k k) ω) ω x *
                    sys.m_t (stopTime t (sys.τ_k k) ω) ω j -
                    sys.f_t t ω x * sys.m_t t ω j| ∂sys.prob := abs_integral_le_integral_abs
              _ = ∫ ω in Sk, |sys.f_t (stopTime t (sys.τ_k k) ω) ω x *
                    sys.m_t (stopTime t (sys.τ_k k) ω) ω j -
                    sys.f_t t ω x * sys.m_t t ω j| ∂sys.prob := by
                  rw [← integral_indicator hSk_meas]
                  congr 1; funext ω
                  by_cases hω : ω ∈ Sk
                  · rw [Set.indicator_of_mem hω]
                  · rw [Set.indicator_of_notMem hω,
                      stopTime_eq_of_lt (sys.τ_k k) ω (lt_of_not_ge hω), sub_self, abs_zero]
              _ ≤ ∫ ω in Sk, R_K * (|sys.f_t (stopTime t (sys.τ_k k) ω) ω x| +
                    |sys.f_t t ω x|) ∂sys.prob := by
                  refine setIntegral_mono_ae_restrict
                    (hfm_k_int.sub (hfm_int t ht.1 j)).abs.integrableOn
                    ((hf_k_int.abs.add (hf_int t ht.1).abs).const_mul R_K).integrableOn ?_
                  filter_upwards [ae_restrict_of_ae hne] with ω hω
                  have hm1 : |sys.m_t (stopTime t (sys.τ_k k) ω) ω j| ≤ R_K := by
                    have hlt := hτ.ofReal_stopTime_lt_exp ht.1 ω
                    have hsq : euclidNormSq (sys.m_t (stopTime t (sys.τ_k k) ω) ω) ≤ R_K ^ 2 := by
                      rw [← sys.mean_eq _ (stopTime_nonneg ht.1 _ ω) ω hlt]
                      exact hRK _ (interior_subset (tiltedBody_mean_mem_interior
                        (sys.tiltedDensity _ (stopTime_nonneg ht.1 _ ω) ω hlt)))
                    have hsqj : sys.m_t (stopTime t (sys.τ_k k) ω) ω j ^ 2 ≤ R_K ^ 2 :=
                      (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans hsq
                    nlinarith [sq_abs (sys.m_t (stopTime t (sys.τ_k k) ω) ω j),
                      abs_nonneg (sys.m_t (stopTime t (sys.τ_k k) ω) ω j)]
                  have hm2 : |sys.m_t t ω j| ≤ R_K := by
                    have hsq : euclidNormSq (sys.m_t t ω) ≤ R_K ^ 2 := by
                      rw [← sys.mean_eq t ht.1 ω hω]
                      exact hRK _ (interior_subset (tiltedBody_mean_mem_interior
                        (sys.tiltedDensity t ht.1 ω hω)))
                    have hsqj : sys.m_t t ω j ^ 2 ≤ R_K ^ 2 :=
                      (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans hsq
                    nlinarith [sq_abs (sys.m_t t ω j), abs_nonneg (sys.m_t t ω j)]
                  calc |sys.f_t (stopTime t (sys.τ_k k) ω) ω x *
                          sys.m_t (stopTime t (sys.τ_k k) ω) ω j -
                          sys.f_t t ω x * sys.m_t t ω j|
                      ≤ |sys.f_t (stopTime t (sys.τ_k k) ω) ω x *
                          sys.m_t (stopTime t (sys.τ_k k) ω) ω j| +
                        |sys.f_t t ω x * sys.m_t t ω j| := abs_sub _ _
                    _ = |sys.f_t (stopTime t (sys.τ_k k) ω) ω x| *
                          |sys.m_t (stopTime t (sys.τ_k k) ω) ω j| +
                        |sys.f_t t ω x| * |sys.m_t t ω j| := by rw [abs_mul, abs_mul]
                    _ ≤ |sys.f_t (stopTime t (sys.τ_k k) ω) ω x| * R_K +
                        |sys.f_t t ω x| * R_K :=
                        add_le_add (mul_le_mul_of_nonneg_left hm1 (abs_nonneg _))
                          (mul_le_mul_of_nonneg_left hm2 (abs_nonneg _))
                    _ = R_K * (|sys.f_t (stopTime t (sys.τ_k k) ω) ω x| + |sys.f_t t ω x|) := by ring
              _ = R_K * (∫ ω in Sk, |sys.f_t (stopTime t (sys.τ_k k) ω) ω x| ∂sys.prob +
                    ∫ ω in Sk, |sys.f_t t ω x| ∂sys.prob) := by
                  rw [integral_const_mul,
                    integral_add hf_k_int.abs.integrableOn (hf_int t ht.1).abs.integrableOn]
          have hcs1 := integral_indicator_le_sqrt_mul hSk_meas hf_k_int.aestronglyMeasurable
            (hf_stop_sq_bound k t ht.1).1
          have hcs2 := integral_indicator_le_sqrt_mul hSk_meas (hf_int t ht.1).aestronglyMeasurable
            (hf_sq_bound t ht.1).1
          have hsq1 : Real.sqrt (∫ ω, sys.f_t (stopTime t (sys.τ_k k) ω) ω x ^ 2 ∂sys.prob) ≤
              Real.sqrt M_f := Real.sqrt_le_sqrt (hf_stop_sq_bound k t ht.1).2
          have hsq2 : Real.sqrt (∫ ω, sys.f_t t ω x ^ 2 ∂sys.prob) ≤ Real.sqrt M_f :=
            Real.sqrt_le_sqrt (hf_sq_bound t ht.1).2
          have hr_nn : 0 ≤ Real.sqrt (sys.prob Sk).toReal := Real.sqrt_nonneg _
          have hsum_le : (∫ ω in Sk, |sys.f_t (stopTime t (sys.τ_k k) ω) ω x| ∂sys.prob) +
              (∫ ω in Sk, |sys.f_t t ω x| ∂sys.prob) ≤
              2 * Real.sqrt M_f * Real.sqrt (sys.prob Sk).toReal := by
            nlinarith [mul_le_mul_of_nonneg_right hsq1 hr_nn, mul_le_mul_of_nonneg_right hsq2 hr_nn]
          exact h1.trans ((mul_le_mul_of_nonneg_left hsum_le hRK_pos.le).trans (le_of_eq (by ring)))
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) hdiff ?_
        have hsq0 : Tendsto (fun k => Real.sqrt (sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal t}).toReal)
            atTop (𝓝 0) := by
          have h := (Real.continuous_sqrt.tendsto 0).comp htail
          simpa [Function.comp_def] using h
        simpa using hsq0.const_mul (2 * R_K * Real.sqrt M_f)
      -- Limit of RHS as `k → ∞` equals `∫ s in Ioc 0 t, (x j - u s)` by DCT:
      have hrhs_tend : Tendsto (fun k : ℕ =>
          ∫ s in Set.Ioc 0 t,
            ∫ ω, (if ENNReal.ofReal s < sys.τ_k k ω then
              sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) ∂sys.prob)
          atTop (𝓝 (∫ s in Set.Ioc 0 t, (x j - u s))) := by
        set M_T := C_f * ((n : ℝ) ^ n * Real.exp (α_n * T))
        have hdom_const : Integrable (fun _s : ℝ => 2 * R_K * Real.sqrt M_T)
            (volume.restrict (Set.Ioc 0 t)) :=
          integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
        have hxj_le : |x j| ≤ R_K := by
          have hsq : x j ^ 2 ≤ R_K ^ 2 :=
            (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)).trans (hRK x hx)
          nlinarith [sq_abs (x j), abs_nonneg (x j)]
        refine tendsto_integral_of_dominated_convergence
          (fun _s : ℝ => 2 * R_K * Real.sqrt M_T) ?_ hdom_const ?_ ?_
        · intro k
          have hmeas_2 : Measurable (fun q : ℝ × sys.Ω =>
              if ENNReal.ofReal q.1 < sys.τ_k k q.2 then
                sys.f_t q.1 q.2 x * (x j - sys.m_t q.1 q.2 j) else 0) := by
            refine Measurable.ite
              (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
                ((sys.meas_τ_k k).comp measurable_snd)) ?_ measurable_const
            exact (sys.meas_f_time x hx).mul
              (measurable_const.sub ((measurable_pi_apply j).comp sys.meas_m))
          exact hmeas_2.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
        · intro k
          refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
          have hsT : s ≤ T := hs.2.trans ht.2
          have hne_s := (nonexplosion_and_tail hlet hn hρ sys hs.1.le).2
          have hf_s_int := hf_int s hs.1.le
          have hfm_s_int := hfm_int s hs.1.le j
          have hprod_int : Integrable (fun ω => sys.f_t s ω x * (x j - sys.m_t s ω j)) sys.prob := by
            have hfn : (fun ω => sys.f_t s ω x * (x j - sys.m_t s ω j)) =
                fun ω => x j * sys.f_t s ω x - sys.f_t s ω x * sys.m_t s ω j := by
              funext ω; ring
            rw [hfn]
            exact (hf_s_int.const_mul _).sub hfm_s_int
          have hcs_univ := integral_indicator_le_sqrt_mul MeasurableSet.univ
            hf_s_int.aestronglyMeasurable (hf_sq_bound s hs.1.le).1
          simp only [Measure.restrict_univ, measure_univ, ENNReal.toReal_one, Real.sqrt_one,
            mul_one] at hcs_univ
          have hsq_le : Real.sqrt (∫ ω, sys.f_t s ω x ^ 2 ∂sys.prob) ≤ Real.sqrt M_T := by
            refine Real.sqrt_le_sqrt ((hf_sq_bound s hs.1.le).2.trans ?_)
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) hCf_pos.le
            exact mul_le_mul_of_nonneg_left hsT (Nat.cast_nonneg _)
          rw [Real.norm_eq_abs]
          calc |∫ ω, (if ENNReal.ofReal s < sys.τ_k k ω then
                  sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) ∂sys.prob|
              ≤ ∫ ω, |if ENNReal.ofReal s < sys.τ_k k ω then
                  sys.f_t s ω x * (x j - sys.m_t s ω j) else 0| ∂sys.prob :=
                abs_integral_le_integral_abs
            _ ≤ ∫ ω, 2 * R_K * |sys.f_t s ω x| ∂sys.prob := by
                have hind_int : Integrable (fun ω =>
                    if ENNReal.ofReal s < sys.τ_k k ω then
                      sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) sys.prob := by
                  have : (fun ω => if ENNReal.ofReal s < sys.τ_k k ω then
                      sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) =
                      {ω | ENNReal.ofReal s < sys.τ_k k ω}.indicator
                        (fun ω => sys.f_t s ω x * (x j - sys.m_t s ω j)) := by
                    funext ω; by_cases h : ENNReal.ofReal s < sys.τ_k k ω <;> simp [h]
                  rw [this]
                  exact hprod_int.indicator (measurableSet_lt measurable_const (sys.meas_τ_k k))
                refine integral_mono_ae hind_int.abs (hf_s_int.abs.const_mul (2 * R_K)) ?_
                filter_upwards [hne_s] with ω hω
                by_cases hlt : ENNReal.ofReal s < sys.τ_k k ω
                · simp only [hlt, ↓reduceIte, abs_mul]
                  have hm_le : |sys.m_t s ω j| ≤ R_K := by
                    have hsq : euclidNormSq (sys.m_t s ω) ≤ R_K ^ 2 := by
                      rw [← sys.mean_eq s hs.1.le ω hω]
                      exact hRK _ (interior_subset (tiltedBody_mean_mem_interior
                        (sys.tiltedDensity s hs.1.le ω hω)))
                    have hsqj : sys.m_t s ω j ^ 2 ≤ R_K ^ 2 :=
                      (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans hsq
                    nlinarith [sq_abs (sys.m_t s ω j), abs_nonneg (sys.m_t s ω j)]
                  have hxm : |x j - sys.m_t s ω j| ≤ 2 * R_K :=
                    (abs_sub _ _).trans (by linarith)
                  calc |sys.f_t s ω x| * |x j - sys.m_t s ω j|
                      ≤ |sys.f_t s ω x| * (2 * R_K) :=
                        mul_le_mul_of_nonneg_left hxm (abs_nonneg _)
                    _ = 2 * R_K * |sys.f_t s ω x| := by ring
                · simp only [hlt, ↓reduceIte, abs_zero]; positivity
            _ = 2 * R_K * ∫ ω, |sys.f_t s ω x| ∂sys.prob := integral_const_mul _ _
            _ ≤ 2 * R_K * Real.sqrt M_T :=
                mul_le_mul_of_nonneg_left (hcs_univ.trans hsq_le) (by positivity)
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
          have htail_s := (nonexplosion_and_tail hlet hn hρ sys hs.1.le).1
          have hne_s := (nonexplosion_and_tail hlet hn hρ sys hs.1.le).2
          have hf_s_int := hf_int s hs.1.le
          have hfm_s_int := hfm_int s hs.1.le j
          have hfull_eq : (∫ ω, sys.f_t s ω x * (x j - sys.m_t s ω j) ∂sys.prob) = x j - u s := by
            have hfn : (fun ω => sys.f_t s ω x * (x j - sys.m_t s ω j)) =
                fun ω => x j * sys.f_t s ω x - sys.f_t s ω x * sys.m_t s ω j := by
              funext ω; ring
            rw [hfn, integral_sub (hf_s_int.const_mul _) hfm_s_int, integral_const_mul,
              hexp_f s hs.1.le, mul_one]
          rw [← hfull_eq, tendsto_iff_norm_sub_tendsto_zero]
          set M_s := C_f * ((n : ℝ) ^ n * Real.exp (α_n * s))
          have hdiff_s : ∀ k : ℕ,
              |(∫ ω, (if ENNReal.ofReal s < sys.τ_k k ω then
                  sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) ∂sys.prob) -
                (∫ ω, sys.f_t s ω x * (x j - sys.m_t s ω j) ∂sys.prob)| ≤
              2 * R_K * Real.sqrt M_s *
                Real.sqrt (sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal s}).toReal := by
            intro k
            let Sk : Set sys.Ω := {ω | sys.τ_k k ω ≤ ENNReal.ofReal s}
            have hSk_meas : MeasurableSet Sk := measurableSet_le (sys.meas_τ_k k) measurable_const
            have hprod_int : Integrable (fun ω => sys.f_t s ω x * (x j - sys.m_t s ω j)) sys.prob := by
              have hfn : (fun ω => sys.f_t s ω x * (x j - sys.m_t s ω j)) =
                  fun ω => x j * sys.f_t s ω x - sys.f_t s ω x * sys.m_t s ω j := by
                funext ω; ring
              rw [hfn]; exact (hf_s_int.const_mul _).sub hfm_s_int
            have hind_int : Integrable (fun ω =>
                if ENNReal.ofReal s < sys.τ_k k ω then
                  sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) sys.prob := by
              have : (fun ω => if ENNReal.ofReal s < sys.τ_k k ω then
                  sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) =
                  {ω | ENNReal.ofReal s < sys.τ_k k ω}.indicator
                    (fun ω => sys.f_t s ω x * (x j - sys.m_t s ω j)) := by
                funext ω; by_cases h : ENNReal.ofReal s < sys.τ_k k ω <;> simp [h]
              rw [this]
              exact hprod_int.indicator (measurableSet_lt measurable_const (sys.meas_τ_k k))
            rw [← integral_sub hind_int hprod_int]
            have h1 : |∫ ω, ((if ENNReal.ofReal s < sys.τ_k k ω then
                  sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) -
                  sys.f_t s ω x * (x j - sys.m_t s ω j)) ∂sys.prob| ≤
                2 * R_K * ∫ ω in Sk, |sys.f_t s ω x| ∂sys.prob := by
              calc |∫ ω, _ ∂sys.prob|
                  ≤ ∫ ω, |(if ENNReal.ofReal s < sys.τ_k k ω then
                      sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) -
                      sys.f_t s ω x * (x j - sys.m_t s ω j)| ∂sys.prob :=
                    abs_integral_le_integral_abs
                _ = ∫ ω in Sk, |sys.f_t s ω x * (x j - sys.m_t s ω j)| ∂sys.prob := by
                    rw [← integral_indicator hSk_meas]
                    congr 1; funext ω
                    by_cases hω : ω ∈ Sk
                    · have hnot : ¬ ENNReal.ofReal s < sys.τ_k k ω := not_lt.mpr hω
                      simp only [Set.indicator_of_mem hω, hnot, ↓reduceIte, zero_sub, abs_neg]
                    · have hlt : ENNReal.ofReal s < sys.τ_k k ω := lt_of_not_ge hω
                      simp only [Set.indicator_of_notMem hω, hlt, ↓reduceIte, sub_self, abs_zero]
                _ ≤ ∫ ω in Sk, 2 * R_K * |sys.f_t s ω x| ∂sys.prob := by
                    refine setIntegral_mono_ae_restrict hprod_int.abs.integrableOn
                      (hf_s_int.abs.const_mul (2 * R_K)).integrableOn ?_
                    filter_upwards [ae_restrict_of_ae hne_s] with ω hω
                    rw [abs_mul]
                    have hm_le : |sys.m_t s ω j| ≤ R_K := by
                      have hsq : euclidNormSq (sys.m_t s ω) ≤ R_K ^ 2 := by
                        rw [← sys.mean_eq s hs.1.le ω hω]
                        exact hRK _ (interior_subset (tiltedBody_mean_mem_interior
                          (sys.tiltedDensity s hs.1.le ω hω)))
                      have hsqj : sys.m_t s ω j ^ 2 ≤ R_K ^ 2 :=
                        (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans hsq
                      nlinarith [sq_abs (sys.m_t s ω j), abs_nonneg (sys.m_t s ω j)]
                    have hxm : |x j - sys.m_t s ω j| ≤ 2 * R_K :=
                      (abs_sub _ _).trans (by linarith)
                    calc |sys.f_t s ω x| * |x j - sys.m_t s ω j|
                        ≤ |sys.f_t s ω x| * (2 * R_K) :=
                          mul_le_mul_of_nonneg_left hxm (abs_nonneg _)
                      _ = 2 * R_K * |sys.f_t s ω x| := by ring
                _ = 2 * R_K * ∫ ω in Sk, |sys.f_t s ω x| ∂sys.prob := integral_const_mul _ _
            have hcs := integral_indicator_le_sqrt_mul hSk_meas hf_s_int.aestronglyMeasurable
              (hf_sq_bound s hs.1.le).1
            have hsq_le : Real.sqrt (∫ ω, sys.f_t s ω x ^ 2 ∂sys.prob) ≤ Real.sqrt M_s :=
              Real.sqrt_le_sqrt (hf_sq_bound s hs.1.le).2
            calc |∫ ω, _ ∂sys.prob|
                ≤ 2 * R_K * ∫ ω in Sk, |sys.f_t s ω x| ∂sys.prob := h1
              _ ≤ 2 * R_K * (Real.sqrt (∫ ω, sys.f_t s ω x ^ 2 ∂sys.prob) *
                    Real.sqrt (sys.prob Sk).toReal) :=
                  mul_le_mul_of_nonneg_left hcs (by positivity)
              _ ≤ 2 * R_K * (Real.sqrt M_s * Real.sqrt (sys.prob Sk).toReal) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg _)) (by positivity)
              _ = 2 * R_K * Real.sqrt M_s * Real.sqrt (sys.prob Sk).toReal := by ring
          refine squeeze_zero (fun _ => norm_nonneg _) hdiff_s ?_
          have hsq0 : Tendsto (fun k =>
              Real.sqrt (sys.prob {ω | sys.τ_k k ω ≤ ENNReal.ofReal s}).toReal) atTop (𝓝 0) := by
            have h := (Real.continuous_sqrt.tendsto 0).comp htail_s
            simpa [Function.comp_def] using h
          simpa using hsq0.const_mul (2 * R_K * Real.sqrt M_s)
      have hlhs_eq : (fun k => ∫ ω, sys.f_t (stopTime t (sys.τ_k k) ω) ω x *
          sys.m_t (stopTime t (sys.τ_k k) ω) ω j ∂sys.prob) =
          fun k => ∫ s in Set.Ioc 0 t, ∫ ω, (if ENNReal.ofReal s < sys.τ_k k ω then
            sys.f_t s ω x * (x j - sys.m_t s ω j) else 0) ∂sys.prob := funext hito_k
      rw [hlhs_eq] at hlhs_tend
      exact tendsto_nhds_unique hlhs_tend hrhs_tend
    -- Solve `u t = ∫ s in Ioc 0 t, (x j - u s)` via `gronwall_zero` on `w t = |u t - (1 - e^{-t}) x j|`:
    have hu_int : IntegrableOn u (Set.Ioc 0 T) volume := by
      have hmeas_u : Measurable u :=
        ((sys.meas_f_time x hx).mul
          ((measurable_pi_apply j).comp sys.meas_m)).stronglyMeasurable.integral_prod_right'.measurable
      refine (integrableOn_const (C := R_K)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono'
        hmeas_u.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      have hne_s := (nonexplosion_and_tail hlet hn hρ sys hs.1.le).2
      rw [Real.norm_eq_abs]
      calc |u s| ≤ ∫ ω, |sys.f_t s ω x * sys.m_t s ω j| ∂sys.prob := abs_integral_le_integral_abs
        _ ≤ ∫ ω, R_K * sys.f_t s ω x ∂sys.prob := by
            refine integral_mono_ae (hfm_int s hs.1.le j).abs
              ((hf_int s hs.1.le).const_mul R_K) ?_
            filter_upwards [hne_s] with ω hω
            have hf_pos := (hCf s hs.1.le ω hω x hx).1
            have hm_le : |sys.m_t s ω j| ≤ R_K := by
              have hsq : euclidNormSq (sys.m_t s ω) ≤ R_K ^ 2 := by
                rw [← sys.mean_eq s hs.1.le ω hω]
                exact hRK _ (interior_subset (tiltedBody_mean_mem_interior
                  (sys.tiltedDensity s hs.1.le ω hω)))
              have hsqj : sys.m_t s ω j ^ 2 ≤ R_K ^ 2 :=
                (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans hsq
              nlinarith [sq_abs (sys.m_t s ω j), abs_nonneg (sys.m_t s ω j)]
            rw [abs_mul, abs_of_pos hf_pos, mul_comm R_K]
            exact mul_le_mul_of_nonneg_left hm_le hf_pos.le
        _ = R_K * ∫ ω, sys.f_t s ω x ∂sys.prob := integral_const_mul _ _
        _ = R_K := by rw [hexp_f s hs.1.le, mul_one]
    let v : ℝ → ℝ := fun t => (1 - Real.exp (-t)) * x j
    have hv_eq : ∀ t ∈ Set.Icc 0 T, v t = ∫ s in Set.Ioc 0 t, (x j - v s) := fun t ht => by
      rw [← intervalIntegral.integral_of_le ht.1]
      have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt v (x j - v s) s := fun s _ => by
        have h1 : HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_id s).neg.exp
        have h2 : HasDerivAt v (Real.exp (-s) * x j) s := by
          simpa using (h1.const_sub 1).mul_const (x j)
        refine h2.congr_deriv ?_
        dsimp only [v]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      simp [v]
    let d : ℝ → ℝ := fun s => |u s - v s|
    have hv_int : IntegrableOn v (Set.Ioc 0 T) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hd_int : IntegrableOn d (Set.Ioc 0 T) volume := (hu_int.sub hv_int).abs
    have hd_zero := gronwall_zero hT zero_le_one (d := d) (fun _ _ => abs_nonneg _) hd_int fun t ht => by
      rw [one_mul]
      have h1 := hu_eq t ht
      have h2 := hv_eq t ht
      have hsub : u t - v t = -(∫ s in Set.Ioc 0 t, (u s - v s)) := by
        have hu_t := hu_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
        have hv_t := hv_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)
        have hc_t : IntegrableOn (fun _ : ℝ => x j) (Set.Ioc 0 t) volume :=
          integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
        rw [h1, h2, ← integral_sub (f := fun s => x j - u s) (g := fun s => x j - v s)
          (hc_t.sub hu_t) (hc_t.sub hv_t)]
        have hfn : (fun s => (x j - u s) - (x j - v s)) = fun s => -(u s - v s) := by
          funext s; ring
        rw [hfn, integral_neg]
      dsimp only [d]
      rw [hsub, abs_neg]
      exact abs_integral_le_integral_abs
    have h0 : |u T - v T| = 0 := hd_zero T ⟨hT, le_rfl⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  intro _ t ht
  exact ⟨hf_int t ht, fun j => hfm_int t ht j, hexp_f t ht, fun j => hexp_fm j t ht⟩

/-! ## Section 7: Two Quadratic Estimates (`R_t` and `J_t`) -/

/-- Algebraic identity `tr(L M A Mᵀ) = ‖L^{1/2} M A^{1/2}‖_F²` for PSD matrices `L, A`. -/
theorem trace_L_M_A_Mt_eq_frob {n : ℕ} {L A : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) (hA : A.PosSemidef) (M : Matrix (Fin n) (Fin n) ℝ) :
    (L * M * A * M.transpose).trace = frobNormSq (CFC.sqrt L * M * CFC.sqrt A) := by
  rw [frobNormSq_eq_trace_mul_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    sqrt_transpose_eq, sqrt_transpose_eq]
  conv_lhs => rw [← sqrt_mul_sqrt hL, ← sqrt_mul_sqrt hA]
  have h1 : CFC.sqrt L * CFC.sqrt L * M * (CFC.sqrt A * CFC.sqrt A) * M.transpose =
      CFC.sqrt L * (CFC.sqrt L * M * (CFC.sqrt A * CFC.sqrt A) * M.transpose) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  congr 1
  simp only [Matrix.mul_assoc]

/-- Algebraic identity `tr(L^{1/2} S² L^{1/2} M A Mᵀ) = ‖S N‖_F²` for symmetric `S` and `N = L^{1/2} M A^{1/2}`. -/
theorem trace_S_sq_R_eq_frob {n : ℕ} {L A S : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hS : S.transpose = S) (M : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt L * (S * S) * CFC.sqrt L * M * A * M.transpose).trace =
      frobNormSq (S * (CFC.sqrt L * M * CFC.sqrt A)) := by
  rw [frobNormSq_eq_trace_mul_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, sqrt_transpose_eq, sqrt_transpose_eq, hS]
  conv_lhs => rw [← sqrt_mul_sqrt hA]
  have h1 : CFC.sqrt L * (S * S) * CFC.sqrt L * M * (CFC.sqrt A * CFC.sqrt A) * M.transpose =
      CFC.sqrt L * (S * (S * CFC.sqrt L * M * (CFC.sqrt A * CFC.sqrt A) * M.transpose)) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : S * (S * CFC.sqrt L * M * (CFC.sqrt A * CFC.sqrt A) * M.transpose) * CFC.sqrt L =
      S * (S * CFC.sqrt L * M * (CFC.sqrt A * CFC.sqrt A) * M.transpose * CFC.sqrt L) := by
    simp only [Matrix.mul_assoc]
  rw [h2, Matrix.trace_mul_comm]
  congr 1
  simp only [Matrix.mul_assoc]

/-- Algebraic identity for the mixed Itô term of `R`:
`tr((L^{1/2} S L^{1/2}) M (A^{1/2} S A^{1/2}) Mᵀ) = tr((S N) (N S)ᵀ)`. -/
theorem trace_mixed_R_eq {n : ℕ} (L A S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.transpose = S) :
    (CFC.sqrt L * S * CFC.sqrt L * M * (CFC.sqrt A * S * CFC.sqrt A) * M.transpose).trace =
      ((S * (CFC.sqrt L * M * CFC.sqrt A)) *
        ((CFC.sqrt L * M * CFC.sqrt A) * S).transpose).trace := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    sqrt_transpose_eq, sqrt_transpose_eq, hS]
  have h1 : CFC.sqrt L * S * CFC.sqrt L * M * (CFC.sqrt A * S * CFC.sqrt A) * M.transpose =
      CFC.sqrt L * (S * CFC.sqrt L * M * (CFC.sqrt A * S * CFC.sqrt A) * M.transpose) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  congr 1
  simp only [Matrix.mul_assoc]

/-- Stopped energy bound `𝔼[R_{t ∧ τ_k}] ≤ e^{16 t} ‖M‖_F²`. -/
theorem expect_R_stopped_le (hlet : LetwinInput) {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (sys : EldanLocalizationSystem K P b Z ρ)
    (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    let _ := sys.instMeas
    (∫ ω, (sys.L_t (stopTime T (sys.τ_k k) ω) ω * M *
        sys.A_t (stopTime T (sys.τ_k k) ω) ω * M.transpose).trace ∂sys.prob) ≤
      frobNormSq M * Real.exp (16 * T) := by
  let _ := sys.instMeas
  have : IsProbabilityMeasure sys.prob := sys.isProb
  have hτ : IsAdmStop sys (sys.τ_k k) := Or.inl ⟨k, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hρ.body.2.2.mono interior_subset
  obtain ⟨DΦ, D2Φ, hD1, hD2, hD2c, hD1_eq, hD2_eq⟩ := hasFDeriv2_R M
  have hR_eq_frob : ∀ s ≥ 0, ∀ ω, ENNReal.ofReal s < ⨆ j, sys.τ_k j ω →
      (sys.L_t s ω * M * sys.A_t s ω * M.transpose).trace =
        frobNormSq (CFC.sqrt (sys.L_t s ω) * M * CFC.sqrt (sys.A_t s ω)) := by
    intro s hs ω hω
    have hA_pd := sys.A_posDef s hs ω hω
    have hL_pd : (sys.L_t s ω).PosDef := by
      rw [sys.L_eq_inv s hs ω hω]; exact hA_pd.inv
    exact trace_L_M_A_Mt_eq_frob hL_pd.posSemidef hA_pd.posSemidef M
  let φ : ℝ → ℝ := fun t => ∫ ω, (sys.L_t (stopTime t (sys.τ_k k) ω) ω * M *
    sys.A_t (stopTime t (sys.τ_k k) ω) ω * M.transpose).trace ∂sys.prob
  have hφ_int : IntegrableOn φ (Set.Ioc 0 T) volume := by
    obtain ⟨B_k, hBk⟩ := sys.τ_k_bounded k
    have hmeas_2 : Measurable (fun q : ℝ × sys.Ω =>
        (sys.L_t (stopTime q.1 (sys.τ_k k) q.2) q.2 * M *
          sys.A_t (stopTime q.1 (sys.τ_k k) q.2) q.2 * M.transpose).trace) := by
      have hst : Measurable (fun q : ℝ × sys.Ω => (stopTime q.1 (sys.τ_k k) q.2, q.2)) :=
        (measurable_stopTime (sys.meas_τ_k k)).prodMk measurable_snd
      have hL := sys.meas_L.comp hst
      have hA := sys.meas_A.comp hst
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ =>
        (Finset.measurable_sum _ fun p _ => (Finset.measurable_sum _ fun j _ =>
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hL)).mul measurable_const).mul
          ((measurable_pi_apply l).comp ((measurable_pi_apply p).comp hA))).mul measurable_const
    have hmeas_φ : Measurable φ := hmeas_2.stronglyMeasurable.integral_prod_right'.measurable
    refine (integrableOn_const (C := (max B_k 0) ^ 2 * frobNormSq M)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono'
      hmeas_φ.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    have hito_s := sys.ito_formula x₀ hx₀ (sys.τ_k k) hτ
      (fun y => (stL y * M * stA y * M.transpose).trace) DΦ D2Φ hD1 hD2 hD2c s hs.1.le
    have hnn_ω : ∀ ω, 0 ≤ (sys.L_t (stopTime s (sys.τ_k k) ω) ω * M *
        sys.A_t (stopTime s (sys.τ_k k) ω) ω * M.transpose).trace := fun ω => by
      rw [hR_eq_frob _ (stopTime_nonneg hs.1.le _ ω) ω (hτ.ofReal_stopTime_lt_exp hs.1.le ω)]
      exact frobNormSq_nonneg _
    rw [Real.norm_of_nonneg (integral_nonneg hnn_ω)]
    calc φ s ≤ ∫ _ω, (max B_k 0) ^ 2 * frobNormSq M ∂sys.prob := by
          refine integral_mono hito_s.1 (integrable_const _) fun ω => ?_
          have hlt := hτ.ofReal_stopTime_lt_exp hs.1.le ω
          have hA_pd := sys.A_posDef _ (stopTime_nonneg hs.1.le _ ω) ω hlt
          have hL_pd : (sys.L_t (stopTime s (sys.τ_k k) ω) ω).PosDef := by
            rw [sys.L_eq_inv _ (stopTime_nonneg hs.1.le _ ω) ω hlt]; exact hA_pd.inv
          have hbd := hBk _ (stopTime_nonneg hs.1.le _ ω) ω
            (by rw [ofReal_stopTime hs.1.le]; exact min_le_right _ _)
          rw [hR_eq_frob _ (stopTime_nonneg hs.1.le _ ω) ω hlt]
          calc frobNormSq (CFC.sqrt (sys.L_t (stopTime s (sys.τ_k k) ω) ω) * M *
                CFC.sqrt (sys.A_t (stopTime s (sys.τ_k k) ω) ω))
              ≤ frobNormSq (CFC.sqrt (sys.L_t (stopTime s (sys.τ_k k) ω) ω) * M) *
                frobNormSq (CFC.sqrt (sys.A_t (stopTime s (sys.τ_k k) ω) ω)) :=
                frobNormSq_mul_le _ _
            _ ≤ (frobNormSq (CFC.sqrt (sys.L_t (stopTime s (sys.τ_k k) ω) ω)) * frobNormSq M) *
                frobNormSq (CFC.sqrt (sys.A_t (stopTime s (sys.τ_k k) ω) ω)) :=
                mul_le_mul_of_nonneg_right (frobNormSq_mul_le _ _) (frobNormSq_nonneg _)
            _ = (sys.L_t (stopTime s (sys.τ_k k) ω) ω).trace * frobNormSq M *
                (sys.A_t (stopTime s (sys.τ_k k) ω) ω).trace := by
                rw [frobNormSq_sqrt hL_pd.posSemidef, frobNormSq_sqrt hA_pd.posSemidef]
            _ ≤ max B_k 0 * frobNormSq M * max B_k 0 := by
                have hLle := hbd.2.1.trans (le_max_left B_k 0)
                have hAle := hbd.2.2.trans (le_max_left B_k 0)
                have hAnn := posSemidef_trace_nonneg hA_pd.posSemidef
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_right hLle (frobNormSq_nonneg M)) hAle hAnn
                  (mul_nonneg (le_max_right B_k 0) (frobNormSq_nonneg M))
            _ = (max B_k 0) ^ 2 * frobNormSq M := by ring
      _ = (max B_k 0) ^ 2 * frobNormSq M := by simp
  have hφ_le : ∀ t ∈ Set.Icc 0 T, φ t ≤ frobNormSq M + ∫ s in Set.Ioc 0 t, (16 * φ s + 0) := by
    intro t ht
    have hito := sys.ito_formula x₀ hx₀ (sys.τ_k k) hτ
      (fun y => (stL y * M * stA y * M.transpose).trace) DΦ D2Φ hD1 hD2 hD2c t ht.1
    obtain ⟨_, hgen_int_ω, hgen_int_s, heq⟩ := hito
    have h0_eq : (∫ ω, (sys.L_t 0 ω * M * sys.A_t 0 ω * M.transpose).trace ∂sys.prob) =
        frobNormSq M := by
      have h1 : ∀ ω, (sys.L_t 0 ω * M * sys.A_t 0 ω * M.transpose).trace = frobNormSq M := fun ω => by
        rw [sys.L_zero ω, sys.A_zero ω, Matrix.one_mul, Matrix.mul_one,
          frobNormSq_eq_trace_mul_transpose]
      simp_rw [h1]; simp
    change φ t = (∫ ω, (sys.L_t 0 ω * M * sys.A_t 0 ω * M.transpose).trace ∂sys.prob) + _ at heq
    rw [h0_eq] at heq
    rw [heq]
    simp_rw [add_zero]
    refine add_le_add le_rfl ?_
    refine setIntegral_mono_on hgen_int_s
      ((hφ_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)).const_mul 16) measurableSet_Ioc ?_
    intro s hs
    have hito_s := sys.ito_formula x₀ hx₀ (sys.τ_k k) hτ
      (fun y => (stL y * M * stA y * M.transpose).trace) DΦ D2Φ hD1 hD2 hD2c s hs.1.le
    rw [← integral_const_mul]
    refine integral_mono (hgen_int_ω s ⟨hs.1.le, hs.2⟩) (hito_s.1.const_mul 16) fun ω => ?_
    dsimp only
    by_cases hlt_τ : ENNReal.ofReal s < sys.τ_k k ω
    · simp only [hlt_τ, ↓reduceIte, stopTime_eq_of_lt (sys.τ_k k) ω hlt_τ]
      have hlt_exp := hτ.ofReal_le_lt_exp hlt_τ.le
      have hA_pd := sys.A_posDef s hs.1.le ω hlt_exp
      have hL_pd : (sys.L_t s ω).PosDef := by
        rw [sys.L_eq_inv s hs.1.le ω hlt_exp]; exact hA_pd.inv
      set L := sys.L_t s ω
      set A := sys.A_t s ω
      set Lsq := CFC.sqrt L
      set Asq := CFC.sqrt A
      set N := Lsq * M * Asq
      have hN_frob : (L * M * A * M.transpose).trace = frobNormSq N :=
        hR_eq_frob s hs.1.le ω hlt_exp
      have hS_bound := third_moment_at_time hlet hn sys hs.1.le hlt_exp
      have hS_symm := sys.S_symm s hs.1.le ω hlt_exp
      rw [hD1_eq]
      simp_rw [hD2_eq]
      dsimp only [stL, stA]
      -- Drift from `dL`: `≤ 9 * frobNormSq N`:
      have hterm_L : (Lsq * ((1 : Matrix (Fin n) (Fin n) ℝ) +
          ∑ i : Fin n, sys.S_t s ω i * sys.S_t s ω i) * Lsq * M * A * M.transpose).trace ≤
          9 * frobNormSq N := by
        have hsplit : Lsq * ((1 : Matrix (Fin n) (Fin n) ℝ) +
            ∑ i : Fin n, sys.S_t s ω i * sys.S_t s ω i) * Lsq * M * A * M.transpose =
            L * M * A * M.transpose +
              ∑ i : Fin n, Lsq * (sys.S_t s ω i * sys.S_t s ω i) * Lsq * M * A * M.transpose := by
          rw [mul_add, add_mul, mul_one, sqrt_mul_sqrt hL_pd.posSemidef, add_mul, add_mul, add_mul,
            Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        rw [hsplit, Matrix.trace_add, Matrix.trace_sum, hN_frob]
        have hti : ∀ i : Fin n,
            (Lsq * (sys.S_t s ω i * sys.S_t s ω i) * Lsq * M * A * M.transpose).trace =
              frobNormSq (sys.S_t s ω i * N) := fun i =>
          trace_S_sq_R_eq_frob hA_pd.posSemidef (hS_symm i) M
        simp_rw [hti]
        linarith [sum_frobNormSq_mul_le hS_bound N]
      -- Drift from `dA`: `= -frobNormSq N`:
      have hterm_A : (L * M * (-A) * M.transpose).trace = -frobNormSq N := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, hN_frob]
      -- Mixed second-order term: `≤ 8 * frobNormSq N`:
      have hterm_mix : (1 / 2 : ℝ) * ∑ i : Fin n,
          2 * (-(Lsq * sys.S_t s ω i * Lsq) * M * (Asq * sys.S_t s ω i * Asq) *
            M.transpose).trace ≤ 8 * frobNormSq N := by
        rw [← Finset.mul_sum, show ∀ r : ℝ, (1 / 2 : ℝ) * (2 * r) = r from fun _ => by ring]
        have hmi : ∀ i : Fin n,
            (-(Lsq * sys.S_t s ω i * Lsq) * M * (Asq * sys.S_t s ω i * Asq) * M.transpose).trace =
              -((sys.S_t s ω i * N) * (N * sys.S_t s ω i).transpose).trace := fun i => by
          rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg,
            trace_mixed_R_eq L A (sys.S_t s ω i) M (hS_symm i)]
        simp_rw [hmi]
        calc ∑ i : Fin n, -((sys.S_t s ω i * N) * (N * sys.S_t s ω i).transpose).trace
            ≤ ∑ i : Fin n, (1 / 2 : ℝ) * (frobNormSq (sys.S_t s ω i * N) +
                frobNormSq (N * sys.S_t s ω i)) :=
              Finset.sum_le_sum fun i _ => neg_trace_mul_transpose_le _ _
          _ = (1 / 2 : ℝ) * ((∑ i : Fin n, frobNormSq (sys.S_t s ω i * N)) +
                (∑ i : Fin n, frobNormSq (N * sys.S_t s ω i))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ (1 / 2 : ℝ) * (8 * frobNormSq N + 8 * frobNormSq N) := by
              have h1 := sum_frobNormSq_mul_le hS_bound N
              have h2 := sum_frobNormSq_mul_right_le hS_symm hS_bound N
              linarith
          _ = 8 * frobNormSq N := by ring
      rw [hN_frob]
      linarith
    · simp only [hlt_τ, ↓reduceIte]
      rw [hR_eq_frob _ (stopTime_nonneg hs.1.le _ ω) ω (hτ.ofReal_stopTime_lt_exp hs.1.le ω)]
      exact mul_nonneg (by norm_num) (frobNormSq_nonneg _)
  have hgron := gronwall_exp_const hT (by norm_num : (0 : ℝ) < 16) hφ_int hφ_le T ⟨hT, le_rfl⟩
  simpa only [zero_div, zero_mul, add_zero] using hgron

/-- Deterministic-time `J_t` lintegral bound by Gronwall + Fatou:
`∫⁻ J_t ≤ ENNReal.ofReal (2 ‖M‖_F² (e^{17 t} - e^{16 t}))`. -/
theorem lintegral_J_le (hlet : LetwinInput) {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (sys : EldanLocalizationSystem K P b Z ρ)
    (M : Matrix (Fin n) (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let _ := sys.instMeas
    (∫⁻ ω, ENNReal.ofReal (quadForm (sys.L_t T ω) (M.mulVec (sys.m_t T ω))) ∂sys.prob) ≤
      ENNReal.ofReal (2 * frobNormSq M * (Real.exp (17 * T) - Real.exp (16 * T))) := by
  let _ := sys.instMeas
  have : IsProbabilityMeasure sys.prob := sys.isProb
  obtain ⟨x₀, hx₀⟩ := hρ.body.2.2.mono interior_subset
  obtain ⟨R_K, hRK_pos, hRK⟩ := exists_body_radius hρ.body
  obtain ⟨DΦ, D2Φ, hD1, hD2, hD2c, hD1_eq, hD2_eq⟩ := hasFDeriv2_J M
  -- First prove the stopped bound for every `k`:
  have hstop : ∀ k : ℕ,
      (∫ ω, quadForm (sys.L_t (stopTime T (sys.τ_k k) ω) ω)
          (M.mulVec (sys.m_t (stopTime T (sys.τ_k k) ω) ω)) ∂sys.prob) ≤
        2 * frobNormSq M * (Real.exp (17 * T) - Real.exp (16 * T)) := by
    intro k
    have hτ : IsAdmStop sys (sys.τ_k k) := Or.inl ⟨k, rfl⟩
    let φ : ℝ → ℝ := fun t => ∫ ω, quadForm (sys.L_t (stopTime t (sys.τ_k k) ω) ω)
      (M.mulVec (sys.m_t (stopTime t (sys.τ_k k) ω) ω)) ∂sys.prob
    have hφ_int : IntegrableOn φ (Set.Ioc 0 T) volume := by
      obtain ⟨B_k, hBk⟩ := sys.τ_k_bounded k
      have hmeas_2 : Measurable (fun q : ℝ × sys.Ω =>
          quadForm (sys.L_t (stopTime q.1 (sys.τ_k k) q.2) q.2)
            (M.mulVec (sys.m_t (stopTime q.1 (sys.τ_k k) q.2) q.2))) := by
        have hst : Measurable (fun q : ℝ × sys.Ω => (stopTime q.1 (sys.τ_k k) q.2, q.2)) :=
          (measurable_stopTime (sys.meas_τ_k k)).prodMk measurable_snd
        have hL := sys.meas_L.comp hst
        have hm := sys.meas_m.comp hst
        have hMm : Measurable (fun q : ℝ × sys.Ω =>
            M.mulVec (sys.m_t (stopTime q.1 (sys.τ_k k) q.2) q.2)) :=
          M.mulVecLin.continuous_of_finiteDimensional.measurable.comp hm
        simp only [quadForm, dot, Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum _ fun i _ =>
          ((measurable_pi_apply i).comp hMm).mul (Finset.measurable_sum _ fun j _ =>
            ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hL)).mul
              ((measurable_pi_apply j).comp hMm))
      have hmeas_φ : Measurable φ := hmeas_2.stronglyMeasurable.integral_prod_right'.measurable
      refine (integrableOn_const (C := max B_k 0 * (frobNormSq M * R_K ^ 2))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono'
        hmeas_φ.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      have hito_s := sys.ito_formula x₀ hx₀ (sys.τ_k k) hτ
        (fun y => quadForm (stL y) (M.mulVec y.2.2.1)) DΦ D2Φ hD1 hD2 hD2c s hs.1.le
      have hnn_ω : ∀ ω, 0 ≤ quadForm (sys.L_t (stopTime s (sys.τ_k k) ω) ω)
          (M.mulVec (sys.m_t (stopTime s (sys.τ_k k) ω) ω)) := fun ω => by
        have hlt := hτ.ofReal_stopTime_lt_exp hs.1.le ω
        have hL : (sys.L_t (stopTime s (sys.τ_k k) ω) ω).PosDef := by
          rw [sys.L_eq_inv _ (stopTime_nonneg hs.1.le _ ω) ω hlt]
          exact (sys.A_posDef _ (stopTime_nonneg hs.1.le _ ω) ω hlt).inv
        exact posSemidef_quadForm_nonneg hL.posSemidef _
      rw [Real.norm_of_nonneg (integral_nonneg hnn_ω)]
      calc φ s ≤ ∫ _ω, max B_k 0 * (frobNormSq M * R_K ^ 2) ∂sys.prob := by
            refine integral_mono hito_s.1 (integrable_const _) fun ω => ?_
            have hlt := hτ.ofReal_stopTime_lt_exp hs.1.le ω
            have hA_pd := sys.A_posDef _ (stopTime_nonneg hs.1.le _ ω) ω hlt
            have hL_pd : (sys.L_t (stopTime s (sys.τ_k k) ω) ω).PosDef := by
              rw [sys.L_eq_inv _ (stopTime_nonneg hs.1.le _ ω) ω hlt]; exact hA_pd.inv
            set L := sys.L_t (stopTime s (sys.τ_k k) ω) ω
            set v := M.mulVec (sys.m_t (stopTime s (sys.τ_k k) ω) ω)
            have hqv : quadForm L v = euclidNormSq ((CFC.sqrt L).mulVec v) := by
              rw [← dot_self, dot_mulVec_transpose, sqrt_transpose_eq, Matrix.mulVec_mulVec,
                sqrt_mul_sqrt hL_pd.posSemidef]; rfl
            have hbd := hBk _ (stopTime_nonneg hs.1.le _ ω) ω
              (by rw [ofReal_stopTime hs.1.le]; exact min_le_right _ _)
            have hm_le : euclidNormSq (sys.m_t (stopTime s (sys.τ_k k) ω) ω) ≤ R_K ^ 2 := by
              rw [← sys.mean_eq _ (stopTime_nonneg hs.1.le _ ω) ω hlt]
              exact hRK _ (interior_subset (tiltedBody_mean_mem_interior
                (sys.tiltedDensity _ (stopTime_nonneg hs.1.le _ ω) ω hlt)))
            rw [hqv]
            calc euclidNormSq ((CFC.sqrt L).mulVec v)
                ≤ frobNormSq (CFC.sqrt L) * euclidNormSq v := euclidNormSq_mulVec_le _ _
              _ = L.trace * euclidNormSq v := by rw [frobNormSq_sqrt hL_pd.posSemidef]
              _ ≤ max B_k 0 * (frobNormSq M * R_K ^ 2) :=
                  mul_le_mul (hbd.2.1.trans (le_max_left B_k 0))
                    ((euclidNormSq_mulVec_le M _).trans
                      (mul_le_mul_of_nonneg_left hm_le (frobNormSq_nonneg M)))
                    (euclidNormSq_nonneg _) (le_max_right _ _)
        _ = max B_k 0 * (frobNormSq M * R_K ^ 2) := by simp
    have hφ_le : ∀ t ∈ Set.Icc 0 T,
        φ t ≤ 0 + ∫ s in Set.Ioc 0 t, (17 * φ s + 2 * frobNormSq M * Real.exp (16 * s)) := by
      intro t ht
      have hito := sys.ito_formula x₀ hx₀ (sys.τ_k k) hτ
        (fun y => quadForm (stL y) (M.mulVec y.2.2.1)) DΦ D2Φ hD1 hD2 hD2c t ht.1
      obtain ⟨_, hgen_int_ω, hgen_int_s, heq⟩ := hito
      have h0_eq : (∫ ω, quadForm (sys.L_t 0 ω) (M.mulVec (sys.m_t 0 ω)) ∂sys.prob) = 0 := by
        have h1 : ∀ ω, quadForm (sys.L_t 0 ω) (M.mulVec (sys.m_t 0 ω)) = 0 := fun ω => by
          rw [sys.m_zero ω, Matrix.mulVec_zero]; simp [quadForm, dot]
        simp_rw [h1]; simp
      change φ t = (∫ ω, quadForm (sys.L_t 0 ω) (M.mulVec (sys.m_t 0 ω)) ∂sys.prob) + _ at heq
      rw [h0_eq] at heq
      rw [heq]
      refine add_le_add le_rfl ?_
      refine setIntegral_mono_on hgen_int_s
        (((hφ_int.mono_set (Set.Ioc_subset_Ioc_right ht.2)).const_mul 17).add
          ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self))
        measurableSet_Ioc ?_
      intro s hs
      have hito_s := sys.ito_formula x₀ hx₀ (sys.τ_k k) hτ
        (fun y => quadForm (stL y) (M.mulVec y.2.2.1)) DΦ D2Φ hD1 hD2 hD2c s hs.1.le
      obtain ⟨DΦ_R, D2Φ_R, hDR1, hDR2, hDR2c, _, _⟩ := hasFDeriv2_R M
      have hR_int_s := (sys.ito_formula x₀ hx₀ (sys.τ_k k) hτ
        (fun y => (stL y * M * stA y * M.transpose).trace) DΦ_R D2Φ_R hDR1 hDR2 hDR2c s hs.1.le).1
      have hR_bound_s := expect_R_stopped_le hlet hn hρ sys M k hs.1.le
      have hpt : (∫ ω, (if ENNReal.ofReal s < sys.τ_k k ω then
            DΦ (sys.θ_t s ω, sys.H_t s ω, sys.m_t s ω, sys.A_t s ω, sys.L_t s ω, sys.f_t s ω x₀)
              ((sys.L_t s ω).mulVec (sys.m_t s ω), sys.L_t s ω, 0, -sys.A_t s ω,
               CFC.sqrt (sys.L_t s ω) * ((1 : Matrix (Fin n) (Fin n) ℝ) +
                 ∑ i, sys.S_t s ω i * sys.S_t s ω i) *
                 CFC.sqrt (sys.L_t s ω), 0) +
            (1 / 2 : ℝ) * ∑ i : Fin n,
              D2Φ (sys.θ_t s ω, sys.H_t s ω, sys.m_t s ω, sys.A_t s ω, sys.L_t s ω, sys.f_t s ω x₀)
                ((CFC.sqrt (sys.L_t s ω)).mulVec (Pi.single i 1), 0,
                 (CFC.sqrt (sys.A_t s ω)).mulVec (Pi.single i 1),
                 CFC.sqrt (sys.A_t s ω) * sys.S_t s ω i * CFC.sqrt (sys.A_t s ω),
                 -(CFC.sqrt (sys.L_t s ω) * sys.S_t s ω i * CFC.sqrt (sys.L_t s ω)),
                 sys.f_t s ω x₀ * ((CFC.sqrt (sys.L_t s ω)).mulVec (x₀ - sys.m_t s ω) i))
                ((CFC.sqrt (sys.L_t s ω)).mulVec (Pi.single i 1), 0,
                 (CFC.sqrt (sys.A_t s ω)).mulVec (Pi.single i 1),
                 CFC.sqrt (sys.A_t s ω) * sys.S_t s ω i * CFC.sqrt (sys.A_t s ω),
                 -(CFC.sqrt (sys.L_t s ω) * sys.S_t s ω i * CFC.sqrt (sys.L_t s ω)),
                 sys.f_t s ω x₀ * ((CFC.sqrt (sys.L_t s ω)).mulVec (x₀ - sys.m_t s ω) i))
          else 0) ∂sys.prob) ≤
          ∫ ω, (17 * quadForm (sys.L_t (stopTime s (sys.τ_k k) ω) ω)
              (M.mulVec (sys.m_t (stopTime s (sys.τ_k k) ω) ω)) +
            2 * (sys.L_t (stopTime s (sys.τ_k k) ω) ω * M *
              sys.A_t (stopTime s (sys.τ_k k) ω) ω * M.transpose).trace) ∂sys.prob := by
        refine integral_mono (hgen_int_ω s ⟨hs.1.le, hs.2⟩)
          ((hito_s.1.const_mul 17).add (hR_int_s.const_mul 2)) fun ω => ?_
        dsimp only
        by_cases hlt_τ : ENNReal.ofReal s < sys.τ_k k ω
        · simp only [hlt_τ, ↓reduceIte, stopTime_eq_of_lt (sys.τ_k k) ω hlt_τ]
          have hlt_exp := hτ.ofReal_le_lt_exp hlt_τ.le
          have hA_pd := sys.A_posDef s hs.1.le ω hlt_exp
          have hL_pd : (sys.L_t s ω).PosDef := by
            rw [sys.L_eq_inv s hs.1.le ω hlt_exp]; exact hA_pd.inv
          set L := sys.L_t s ω
          set A := sys.A_t s ω
          set Lsq := CFC.sqrt L
          set Asq := CFC.sqrt A
          set v := M.mulVec (sys.m_t s ω)
          set z := Lsq.mulVec v
          set N := Lsq * M * Asq
          have hLsq_symm : Lsq.transpose = Lsq := sqrt_transpose_eq L
          have hS_bound := third_moment_at_time hlet hn sys hs.1.le hlt_exp
          have hS_symm := sys.S_symm s hs.1.le ω hlt_exp
          have hJ_eq : quadForm L v = euclidNormSq z := by
            rw [← dot_self, dot_mulVec_transpose, hLsq_symm, Matrix.mulVec_mulVec,
              sqrt_mul_sqrt hL_pd.posSemidef]; rfl
          have hR_eq : (L * M * A * M.transpose).trace = frobNormSq N :=
            trace_L_M_A_Mt_eq_frob hL_pd.posSemidef hA_pd.posSemidef M
          rw [hD1_eq]
          simp_rw [hD2_eq]
          dsimp only [stL]
          rw [Matrix.mulVec_zero]
          have hdot0a : dot (0 : Vec n) (L.mulVec v) = 0 := by simp [dot]
          have hdot0b : dot v (L.mulVec (0 : Vec n)) = 0 := by simp [dot]
          rw [hdot0a, hdot0b, zero_add, zero_add]
          -- First-order drift: `dot v (drift_L v) = ‖z‖² + ∑ ‖S_i z‖²`:
          have h1_eq : dot v ((Lsq * ((1 : Matrix (Fin n) (Fin n) ℝ) +
              ∑ i : Fin n, sys.S_t s ω i * sys.S_t s ω i) * Lsq).mulVec v) =
              euclidNormSq z + ∑ i : Fin n, euclidNormSq ((sys.S_t s ω i).mulVec z) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_comm, dot_mulVec_transpose,
              hLsq_symm, dot_comm]
            change dot z (((1 : Matrix (Fin n) (Fin n) ℝ) +
              ∑ i : Fin n, sys.S_t s ω i * sys.S_t s ω i).mulVec z) = _
            rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, dot_comm, dot_add_left,
              dot_self, dot_comm _ z]
            congr 1
            have hsum_dot : dot z (∑ i : Fin n, (sys.S_t s ω i * sys.S_t s ω i).mulVec z) =
                ∑ i : Fin n, dot z ((sys.S_t s ω i * sys.S_t s ω i).mulVec z) := by
              simp only [dot, Finset.sum_apply, Finset.mul_sum]
              exact Finset.sum_comm
            rw [hsum_dot]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Matrix.mulVec_mulVec, dot_comm, dot_mulVec_transpose, hS_symm i, dot_self]
          -- Second-order sum: `∑_i (‖N e_i‖² - 2 ⟨S_i z, N e_i⟩)`:
          have h2_eq : (1 / 2 : ℝ) * ∑ i : Fin n,
              2 * (dot (M.mulVec (Asq.mulVec (Pi.single i 1)))
                    (L.mulVec (M.mulVec (Asq.mulVec (Pi.single i 1)))) +
                   dot (M.mulVec (Asq.mulVec (Pi.single i 1)))
                    ((-(Lsq * sys.S_t s ω i * Lsq)).mulVec v) +
                   dot v ((-(Lsq * sys.S_t s ω i * Lsq)).mulVec
                    (M.mulVec (Asq.mulVec (Pi.single i 1))))) =
              ∑ i : Fin n, (euclidNormSq (N.mulVec (Pi.single i 1)) -
                2 * dot ((sys.S_t s ω i).mulVec z) (N.mulVec (Pi.single i 1))) := by
            rw [← Finset.mul_sum, show ∀ r : ℝ, (1 / 2 : ℝ) * (2 * r) = r from fun _ => by ring]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hNe : Lsq.mulVec (M.mulVec (Asq.mulVec (Pi.single i 1))) =
                N.mulVec (Pi.single i 1) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            have hneg_dot : ∀ a b : Vec n, dot (-a) b = -dot a b := fun a b => by
              simp [dot, Finset.sum_neg_distrib]
            have ha : dot (M.mulVec (Asq.mulVec (Pi.single i 1)))
                (L.mulVec (M.mulVec (Asq.mulVec (Pi.single i 1)))) =
                euclidNormSq (N.mulVec (Pi.single i 1)) := by
              rw [← sqrt_mul_sqrt hL_pd.posSemidef, ← Matrix.mulVec_mulVec, dot_comm,
                dot_mulVec_transpose, hLsq_symm, hNe, dot_self]
            have hb : dot (M.mulVec (Asq.mulVec (Pi.single i 1)))
                ((-(Lsq * sys.S_t s ω i * Lsq)).mulVec v) =
                -dot ((sys.S_t s ω i).mulVec z) (N.mulVec (Pi.single i 1)) := by
              rw [Matrix.neg_mulVec, dot_comm, hneg_dot, ← Matrix.mulVec_mulVec,
                ← Matrix.mulVec_mulVec, dot_mulVec_transpose, hLsq_symm, hNe]
            have hc : dot v ((-(Lsq * sys.S_t s ω i * Lsq)).mulVec
                (M.mulVec (Asq.mulVec (Pi.single i 1)))) =
                -dot ((sys.S_t s ω i).mulVec z) (N.mulVec (Pi.single i 1)) := by
              rw [Matrix.neg_mulVec, dot_comm, hneg_dot, ← Matrix.mulVec_mulVec,
                ← Matrix.mulVec_mulVec, hNe, dot_mulVec_transpose, hLsq_symm,
                dot_mulVec_transpose, hS_symm i, dot_comm]
            rw [ha, hb, hc]; ring
          rw [h1_eq, h2_eq, hJ_eq, hR_eq]
          -- Combine: `‖z‖² + ∑ ‖S_i z - N e_i‖² ≤ ‖z‖² + 2 ∑ ‖S_i z‖² + 2 ∑ ‖N e_i‖² ≤ 17 ‖z‖² + 2 ‖N‖_F²`!
          have hsum_comb : (∑ i : Fin n, euclidNormSq ((sys.S_t s ω i).mulVec z)) +
              (∑ i : Fin n, (euclidNormSq (N.mulVec (Pi.single i 1)) -
                2 * dot ((sys.S_t s ω i).mulVec z) (N.mulVec (Pi.single i 1)))) ≤
              2 * (∑ i : Fin n, euclidNormSq ((sys.S_t s ω i).mulVec z)) +
              2 * (∑ i : Fin n, euclidNormSq (N.mulVec (Pi.single i 1))) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            have hnn : 0 ≤ euclidNormSq ((sys.S_t s ω i).mulVec z + N.mulVec (Pi.single i 1)) :=
              euclidNormSq_nonneg _
            have hexp : euclidNormSq ((sys.S_t s ω i).mulVec z + N.mulVec (Pi.single i 1)) =
                euclidNormSq ((sys.S_t s ω i).mulVec z) + euclidNormSq (N.mulVec (Pi.single i 1)) +
                2 * dot ((sys.S_t s ω i).mulVec z) (N.mulVec (Pi.single i 1)) := by
              simp only [euclidNormSq, dot, Pi.add_apply]
              have h1 : ∀ a : Fin n, ((sys.S_t s ω i).mulVec z a + N.mulVec (Pi.single i 1) a) ^ 2 =
                  ((sys.S_t s ω i).mulVec z a) ^ 2 + (N.mulVec (Pi.single i 1) a) ^ 2 +
                  2 * ((sys.S_t s ω i).mulVec z a * N.mulVec (Pi.single i 1) a) := fun _ => by ring
              simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            linarith
          have hSz := hS_bound z
          have hNe_sum : (∑ i : Fin n, euclidNormSq (N.mulVec (Pi.single i 1))) = frobNormSq N :=
            (frobNormSq_eq_sum_col N).symm
          rw [hNe_sum] at hsum_comb
          linarith
        · simp only [hlt_τ, ↓reduceIte]
          have hlt := hτ.ofReal_stopTime_lt_exp hs.1.le ω
          have hA_pd := sys.A_posDef _ (stopTime_nonneg hs.1.le _ ω) ω hlt
          have hL_pd : (sys.L_t (stopTime s (sys.τ_k k) ω) ω).PosDef := by
            rw [sys.L_eq_inv _ (stopTime_nonneg hs.1.le _ ω) ω hlt]; exact hA_pd.inv
          have hJnn : 0 ≤ quadForm (sys.L_t (stopTime s (sys.τ_k k) ω) ω)
              (M.mulVec (sys.m_t (stopTime s (sys.τ_k k) ω) ω)) :=
            posSemidef_quadForm_nonneg hL_pd.posSemidef _
          have hRnn : 0 ≤ (sys.L_t (stopTime s (sys.τ_k k) ω) ω * M *
              sys.A_t (stopTime s (sys.τ_k k) ω) ω * M.transpose).trace := by
            rw [trace_L_M_A_Mt_eq_frob hL_pd.posSemidef hA_pd.posSemidef M]
            exact frobNormSq_nonneg _
          linarith
      calc ∫ ω, _ ∂sys.prob
          ≤ ∫ ω, (17 * quadForm (sys.L_t (stopTime s (sys.τ_k k) ω) ω)
                (M.mulVec (sys.m_t (stopTime s (sys.τ_k k) ω) ω)) +
              2 * (sys.L_t (stopTime s (sys.τ_k k) ω) ω * M *
                sys.A_t (stopTime s (sys.τ_k k) ω) ω * M.transpose).trace) ∂sys.prob := hpt
        _ = 17 * φ s + 2 * ∫ ω, (sys.L_t (stopTime s (sys.τ_k k) ω) ω * M *
              sys.A_t (stopTime s (sys.τ_k k) ω) ω * M.transpose).trace ∂sys.prob := by
            rw [integral_add (hito_s.1.const_mul 17) (hR_int_s.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 17 * φ s + 2 * (frobNormSq M * Real.exp (16 * s)) := by linarith
        _ = 17 * φ s + 2 * frobNormSq M * Real.exp (16 * s) := by ring
    exact gronwall_J_bound hT hφ_int hφ_le T ⟨hT, le_rfl⟩
  -- Pass `k → ∞` via Fatou's lemma:
  have hne := (nonexplosion_and_tail hlet hn hρ sys hT).2
  let fseq : ℕ → sys.Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal (quadForm (sys.L_t (stopTime T (sys.τ_k k) ω) ω)
      (M.mulVec (sys.m_t (stopTime T (sys.τ_k k) ω) ω)))
  have hf_meas : ∀ k, Measurable (fseq k) := fun k => by
    apply ENNReal.measurable_ofReal.comp
    have hst : Measurable (fun ω => (stopTime T (sys.τ_k k) ω, ω)) :=
      ((measurable_stopTime (sys.meas_τ_k k)).comp
        (measurable_const.prodMk measurable_id)).prodMk measurable_id
    have hL := sys.meas_L.comp hst
    have hMm : Measurable (fun ω => M.mulVec (sys.m_t (stopTime T (sys.τ_k k) ω) ω)) :=
      M.mulVecLin.continuous_of_finiteDimensional.measurable.comp (sys.meas_m.comp hst)
    simp only [quadForm, dot, Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hMm).mul (Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hL)).mul
          ((measurable_pi_apply j).comp hMm))
  have hliminf_eq : ∀ᵐ ω ∂sys.prob,
      liminf (fun k => fseq k ω) atTop =
        ENNReal.ofReal (quadForm (sys.L_t T ω) (M.mulVec (sys.m_t T ω))) := by
    filter_upwards [hne] with ω hω
    obtain ⟨k₀, hk₀⟩ := lt_iSup_iff.mp hω
    have hev : ∀ᶠ k in atTop,
        fseq k ω = ENNReal.ofReal (quadForm (sys.L_t T ω) (M.mulVec (sys.m_t T ω))) := by
      filter_upwards [eventually_ge_atTop k₀] with k hk
      have hmono : sys.τ_k k₀ ω ≤ sys.τ_k k ω := by
        induction hk with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (sys.τ_k_mono _ ω)
      simp only [fseq, stopTime_eq_of_lt (sys.τ_k k) ω (hk₀.trans_le hmono)]
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).liminf_eq
  calc ∫⁻ ω, ENNReal.ofReal (quadForm (sys.L_t T ω) (M.mulVec (sys.m_t T ω))) ∂sys.prob
      = ∫⁻ ω, liminf (fun k => fseq k ω) atTop ∂sys.prob :=
        lintegral_congr_ae (hliminf_eq.mono fun _ h => h.symm)
    _ ≤ liminf (fun k => ∫⁻ ω, fseq k ω ∂sys.prob) atTop :=
        lintegral_liminf_le hf_meas
    _ ≤ ENNReal.ofReal (2 * frobNormSq M * (Real.exp (17 * T) - Real.exp (16 * T))) := by
        refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun k => ?_))
        have hτ : IsAdmStop sys (sys.τ_k k) := Or.inl ⟨k, rfl⟩
        have hint := (sys.ito_formula x₀ hx₀ (sys.τ_k k) hτ
          (fun y => quadForm (stL y) (M.mulVec y.2.2.1)) DΦ D2Φ hD1 hD2 hD2c T hT).1
        have hnn : ∀ ω, 0 ≤ quadForm (sys.L_t (stopTime T (sys.τ_k k) ω) ω)
            (M.mulVec (sys.m_t (stopTime T (sys.τ_k k) ω) ω)) := fun ω => by
          have hlt := hτ.ofReal_stopTime_lt_exp hT ω
          have hL : (sys.L_t (stopTime T (sys.τ_k k) ω) ω).PosDef := by
            rw [sys.L_eq_inv _ (stopTime_nonneg hT _ ω) ω hlt]
            exact (sys.A_posDef _ (stopTime_nonneg hT _ ω) ω hlt).inv
          exact posSemidef_quadForm_nonneg hL.posSemidef _
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)]
        exact ENNReal.ofReal_le_ofReal (hstop k)

end LocalizationCore

/-! ## Section 8: Weighted Cauchy–Schwarz, Boundary Averaging, and Theorem 3.1 -/

/-- Weighted Cauchy–Schwarz in `ℝ≥0∞`: if `a, d` are integrable with `d > 0` a.e. and `∫ d > 0`,
then `ofReal ((∫ a)^2 / (∫ d)) ≤ ∫⁻ ofReal (a^2 / d)`. -/
theorem weighted_cs_lintegral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {a d : Ω → ℝ} (ha : Integrable a μ) (hd : Integrable d μ)
    (hd_pos : ∀ᵐ ω ∂μ, 0 < d ω) (hd_int_pos : 0 < ∫ ω, d ω ∂μ) :
    ENNReal.ofReal ((∫ ω, a ω ∂μ) ^ 2 / (∫ ω, d ω ∂μ)) ≤
      ∫⁻ ω, ENNReal.ofReal (a ω ^ 2 / d ω) ∂μ := by
  by_cases htop : (∫⁻ ω, ENNReal.ofReal (a ω ^ 2 / d ω) ∂μ) = ∞
  · rw [htop]; exact le_top
  · have hmeas : AEStronglyMeasurable (fun ω => a ω ^ 2 / d ω) μ :=
      ((ha.aestronglyMeasurable.aemeasurable.pow_const 2).div
        hd.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hnn : ∀ᵐ ω ∂μ, 0 ≤ a ω ^ 2 / d ω :=
      hd_pos.mono fun ω h => div_nonneg (sq_nonneg _) h.le
    have hfin : Integrable (fun ω => a ω ^ 2 / d ω) μ := by
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn]
      exact lt_top_iff_ne_top.mpr htop
    set lam : ℝ := (∫ ω, a ω ∂μ) / (∫ ω, d ω ∂μ)
    have hpt : ∀ᵐ ω ∂μ, 2 * lam * a ω - lam ^ 2 * d ω ≤ a ω ^ 2 / d ω := by
      filter_upwards [hd_pos] with ω hω
      have hsq : 0 ≤ (a ω - lam * d ω) ^ 2 / d ω := div_nonneg (sq_nonneg _) hω.le
      have heq : (a ω - lam * d ω) ^ 2 / d ω =
          a ω ^ 2 / d ω - (2 * lam * a ω - lam ^ 2 * d ω) := by
        field_simp [hω.ne']; ring
      linarith
    have hint_le : (∫ ω, (2 * lam * a ω - lam ^ 2 * d ω) ∂μ) ≤
        ∫ ω, (a ω ^ 2 / d ω) ∂μ :=
      integral_mono_ae ((ha.const_mul (2 * lam)).sub (hd.const_mul (lam ^ 2))) hfin hpt
    have hlhs_eq : (∫ ω, (2 * lam * a ω - lam ^ 2 * d ω) ∂μ) =
        (∫ ω, a ω ∂μ) ^ 2 / (∫ ω, d ω ∂μ) := by
      rw [integral_sub (ha.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul]
      dsimp only [lam]
      field_simp [hd_int_pos.ne']
      ring
    rw [hlhs_eq] at hint_le
    rw [← ofReal_integral_eq_lintegral_ofReal hfin hnn]
    exact ENNReal.ofReal_le_ofReal hint_le

/-- Centered isotropic case of Theorem 3.1 (`a = 0`, `C = 1`). -/
theorem thm_3_1_isotropic
    (hlem21 : ∀ (_hlsx : LiuSunXiongInput) (hbdy : ConvexBoundaryGeometry)
      {n : ℕ} (hn : 1 ≤ n)
      {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
      (hρ : IsTiltedBodyDensity K P b Z ρ) (v : Vec n),
      let B := hbdy.data hn hρ.body
      let a := LogConcaveEntropy278.Affine.mean ρ
      let C := LogConcaveEntropy278.Affine.cov ρ
      (∫ x, (dot (B.ν x) v) ^ 2 / dot (B.ν x) (x - a) * tiltedExt P b Z x ∂B.dS) ≤
        quadForm (C⁻¹ - P) v)
    (inp : PublishedInputs)
    {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (hmean0 : LogConcaveEntropy278.Affine.mean ρ = 0)
    (hcov1 : LogConcaveEntropy278.Affine.cov ρ = 1)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    let B := inp.boundary.data hn hρ.body
    (∫ x, (dot (B.ν x) (M.mulVec x)) ^ 2 / dot (B.ν x) x *
        tiltedExt P b Z x ∂B.dS) ≤
      93 * frobNormSq M := by
  intro B
  have : IsFiniteMeasure B.dS := B.isFinite
  obtain ⟨sys⟩ := inp.localization hn hρ hmean0 hcov1
  let _ := sys.instMeas
  have : IsProbabilityMeasure sys.prob := sys.isProb
  set t : ℝ := Real.log (17 / 16)
  have ht_pos : 0 < t := Real.log_pos (by norm_num)
  have ht : 0 ≤ t := ht_pos.le
  have hexp_t : Real.exp t = 17 / 16 := Real.exp_log (by norm_num)
  have hexp_neg_t : Real.exp (-t) = 16 / 17 := by
    rw [Real.exp_neg, hexp_t]; norm_num
  have hne := (nonexplosion_and_tail inp.letwin hn hρ sys ht).2
  have hJ_bound := lintegral_J_le inp.letwin hn hρ sys M ht
  -- Joint measurability of the boundary integrand on `sys.Ω × Vec n`:
  let G : sys.Ω × Vec n → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (sys.f_t t p.1 p.2 *
      ((dot (B.ν p.2) (M.mulVec (sys.m_t t p.1))) ^ 2 /
        dot (B.ν p.2) (p.2 - sys.m_t t p.1)) *
      tiltedExt P b Z p.2)
  have hG_meas : Measurable G := by
    apply ENNReal.measurable_ofReal.comp
    have hf_m : Measurable (fun p : sys.Ω × Vec n => sys.f_t t p.1 p.2) := sys.meas_f t ht
    have hm_m : Measurable (fun p : sys.Ω × Vec n => sys.m_t t p.1) :=
      (sys.meas_m.comp (measurable_const.prodMk measurable_id)).comp measurable_fst
    have hnu_m : Measurable (fun p : sys.Ω × Vec n => B.ν p.2) := B.measNu.comp measurable_snd
    have hMm_m : Measurable (fun p : sys.Ω × Vec n => M.mulVec (sys.m_t t p.1)) :=
      M.mulVecLin.continuous_of_finiteDimensional.measurable.comp hm_m
    have hnum_m : Measurable (fun p : sys.Ω × Vec n => dot (B.ν p.2) (M.mulVec (sys.m_t t p.1))) :=
      Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp hnu_m).mul ((measurable_pi_apply i).comp hMm_m)
    have hden_m : Measurable (fun p : sys.Ω × Vec n => dot (B.ν p.2) (p.2 - sys.m_t t p.1)) :=
      Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp hnu_m).mul
          ((measurable_pi_apply i).comp (measurable_snd.sub hm_m))
    have htilt_m : Measurable (fun p : sys.Ω × Vec n => tiltedExt P b Z p.2) :=
      (tiltedExt_continuous P b Z).measurable.comp measurable_snd
    exact (hf_m.mul ((hnum_m.pow_const 2).div hden_m)).mul htilt_m
  -- Step A: Apply `hlem21` at `prob`-a.e. `ω` and integrate over `ω`:
  have hae_lem : ∀ᵐ ω ∂sys.prob,
      (∫⁻ x, G (ω, x) ∂B.dS) ≤
        ENNReal.ofReal (quadForm (sys.L_t t ω) (M.mulVec (sys.m_t t ω))) := by
    filter_upwards [hne] with ω hω
    have hρ_t := sys.tiltedDensity t ht ω hω
    have hlem := hlem21 inp.lsx inp.boundary hn hρ_t (M.mulVec (sys.m_t t ω))
    dsimp only at hlem
    rw [sys.mean_eq t ht ω hω, sys.cov_eq t ht ω hω, ← sys.L_eq_inv t ht ω hω] at hlem
    -- Discard `-(P + H_t) ⪯ 0`:
    have hPH_psd : (P + sys.H_t t ω).PosSemidef := hρ.psd.add (sys.H_psd t ht ω hω)
    have hquad_le : quadForm (sys.L_t t ω - (P + sys.H_t t ω)) (M.mulVec (sys.m_t t ω)) ≤
        quadForm (sys.L_t t ω) (M.mulVec (sys.m_t t ω)) := by
      have hsub : quadForm (sys.L_t t ω - (P + sys.H_t t ω)) (M.mulVec (sys.m_t t ω)) =
          quadForm (sys.L_t t ω) (M.mulVec (sys.m_t t ω)) -
            quadForm (P + sys.H_t t ω) (M.mulVec (sys.m_t t ω)) := by
        simp only [quadForm, Matrix.sub_mulVec, dot_comm _ (_ - _), dot_sub_left]
        rw [dot_comm _ (M.mulVec _), dot_comm _ (M.mulVec _)]
      rw [hsub]
      linarith [posSemidef_quadForm_nonneg hPH_psd (M.mulVec (sys.m_t t ω))]
    have hlem' : (∫ x, (dot (B.ν x) (M.mulVec (sys.m_t t ω))) ^ 2 /
        dot (B.ν x) (x - sys.m_t t ω) *
        tiltedExt (P + sys.H_t t ω) (b - sys.θ_t t ω) (sys.Z_t t ω) x ∂B.dS) ≤
        quadForm (sys.L_t t ω) (M.mulVec (sys.m_t t ω)) := hlem.trans hquad_le
    -- Convert Bochner integral to lintegral and rewrite `tiltedExt_t = f_t * tiltedExt` on `frontier K ⊆ K`:
    have hint_bdy : Integrable (fun x => (dot (B.ν x) (M.mulVec (sys.m_t t ω))) ^ 2 /
        dot (B.ν x) (x - sys.m_t t ω) *
        tiltedExt (P + sys.H_t t ω) (b - sys.θ_t t ω) (sys.Z_t t ω) x) B.dS := by
      have h1 := tiltedBody_boundary_quotient_integrable hn hρ_t B
        (fun _ => M.mulVec (sys.m_t t ω)) measurable_const
        ⟨euclidNormSq (M.mulVec (sys.m_t t ω)), fun _ _ => le_rfl⟩
      rwa [sys.mean_eq t ht ω hω] at h1
    have hnn_bdy : ∀ᵐ x ∂B.dS, 0 ≤ (dot (B.ν x) (M.mulVec (sys.m_t t ω))) ^ 2 /
        dot (B.ν x) (x - sys.m_t t ω) *
        tiltedExt (P + sys.H_t t ω) (b - sys.θ_t t ω) (sys.Z_t t ω) x := by
      obtain ⟨δ, hδ, hδ_ae⟩ := tiltedBody_ae_dot_nu_sub_mean_pos hn hρ_t B
      rw [sys.mean_eq t ht ω hω] at hδ_ae
      filter_upwards [hδ_ae] with x hx
      exact mul_nonneg (div_nonneg (sq_nonneg _) (hδ.trans_le hx).le)
        (tiltedExt_pos _ _ hρ_t.posZ x).le
    have hK_ae : ∀ᵐ x ∂B.dS, x ∈ K := by
      have hfr : ∀ᵐ x ∂B.dS, x ∈ frontier K := mem_ae_iff.mpr B.supportFrontier
      filter_upwards [hfr] with x hx
      exact hρ.body.1.isClosed.frontier_subset hx
    have hG_ae : ∀ᵐ x ∂B.dS, G (ω, x) = ENNReal.ofReal
        ((dot (B.ν x) (M.mulVec (sys.m_t t ω))) ^ 2 / dot (B.ν x) (x - sys.m_t t ω) *
          tiltedExt (P + sys.H_t t ω) (b - sys.θ_t t ω) (sys.Z_t t ω) x) := by
      filter_upwards [hK_ae] with x hxK
      simp only [G, sys.tiltedExt_eq t ht ω hω x hxK]
      congr 1; ring
    rw [lintegral_congr_ae hG_ae, ← ofReal_integral_eq_lintegral_ofReal hint_bdy hnn_bdy]
    exact ENNReal.ofReal_le_ofReal hlem'
  -- Step B: Swap integrals by Tonelli (`lintegral_lintegral_swap`):
  have htonelli : (∫⁻ x, ∫⁻ ω, G (ω, x) ∂sys.prob ∂B.dS) ≤
      ENNReal.ofReal (2 * frobNormSq M * (Real.exp (17 * t) - Real.exp (16 * t))) := by
    have hG_swap : AEMeasurable (Function.uncurry fun x ω => G (ω, x)) (B.dS.prod sys.prob) :=
      (hG_meas.comp measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hG_swap]
    exact (lintegral_mono_ae hae_lem).trans hJ_bound
  -- Step C: Lower bound inner `∫⁻ ω, G (ω, x) ∂sys.prob` for `B.dS`-a.e. `x` by weighted CS + `(3.6)`:
  obtain ⟨δ₀, hδ₀, hδ₀_ae⟩ := tiltedBody_ae_dot_nu_sub_mean_pos hn hρ B
  rw [hmean0] at hδ₀_ae
  have hK_ae : ∀ᵐ x ∂B.dS, x ∈ K := by
    have hfr : ∀ᵐ x ∂B.dS, x ∈ frontier K := mem_ae_iff.mpr B.supportFrontier
    filter_upwards [hfr] with x hx
    exact hρ.body.1.isClosed.frontier_subset hx
  have hpeak_ex := exists_peak_bound_f_t inp.kl hn hρ sys
  obtain ⟨C_f, _, hCf⟩ := hpeak_ex
  have hcs_ae : ∀ᵐ x ∂B.dS,
      ENNReal.ofReal ((1 - Real.exp (-t)) ^ 2 / Real.exp (-t)) *
        ENNReal.ofReal ((dot (B.ν x) (M.mulVec x)) ^ 2 / dot (B.ν x) x * tiltedExt P b Z x) ≤
      ∫⁻ ω, G (ω, x) ∂sys.prob := by
    filter_upwards [hK_ae, B.aeUnit, B.aeSupporting, hδ₀_ae] with x hxK hunit hsupp hden0
    rw [sub_zero] at hden0
    have hx_den_pos : 0 < dot (B.ν x) x := hδ₀.trans_le hden0
    have hbm := boundary_mean_identities inp.kl inp.letwin hn hρ sys hxK t ht
    obtain ⟨hf_int, hfm_int, hf_eq1, hfm_eq⟩ := hbm
    let a_fn : sys.Ω → ℝ := fun ω => sys.f_t t ω x * dot (B.ν x) (M.mulVec (sys.m_t t ω))
    let d_fn : sys.Ω → ℝ := fun ω => sys.f_t t ω x * dot (B.ν x) (x - sys.m_t t ω)
    have ha_int : Integrable a_fn sys.prob := by
      have hfn : a_fn = fun ω => ∑ i : Fin n, ∑ j : Fin n,
          (B.ν x i * M i j) * (sys.f_t t ω x * sys.m_t t ω j) := by
        funext ω
        simp only [a_fn, dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hfn]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hfm_int j).const_mul _
    have hd_int : Integrable d_fn sys.prob := by
      have hfn : d_fn = fun ω => dot (B.ν x) x * sys.f_t t ω x -
          ∑ i : Fin n, B.ν x i * (sys.f_t t ω x * sys.m_t t ω i) := by
        funext ω
        simp only [d_fn, dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfn]
      exact (hf_int.const_mul _).sub
        (integrable_finsetSum _ fun i _ => (hfm_int i).const_mul _)
    have ha_val : (∫ ω, a_fn ω ∂sys.prob) = (1 - Real.exp (-t)) * dot (B.ν x) (M.mulVec x) := by
      have hfn : a_fn = fun ω => ∑ i : Fin n, ∑ j : Fin n,
          (B.ν x i * M i j) * (sys.f_t t ω x * sys.m_t t ω j) := by
        funext ω
        simp only [a_fn, dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hfn, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hfm_int j).const_mul _]
      simp_rw [integral_finsetSum _ fun j _ => (hfm_int j).const_mul _,
        integral_const_mul, hfm_eq]
      simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hd_val : (∫ ω, d_fn ω ∂sys.prob) = Real.exp (-t) * dot (B.ν x) x := by
      have hfn : d_fn = fun ω => dot (B.ν x) x * sys.f_t t ω x -
          ∑ i : Fin n, B.ν x i * (sys.f_t t ω x * sys.m_t t ω i) := by
        funext ω
        simp only [d_fn, dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfn, integral_sub (hf_int.const_mul _)
        (integrable_finsetSum _ fun i _ => (hfm_int i).const_mul _),
        integral_const_mul, hf_eq1, mul_one,
        integral_finsetSum _ fun i _ => (hfm_int i).const_mul _]
      simp_rw [integral_const_mul, hfm_eq]
      have hsum_eq : (∑ i : Fin n, B.ν x i * ((1 - Real.exp (-t)) * x i)) =
          (1 - Real.exp (-t)) * dot (B.ν x) x := by
        simp only [dot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]; ring
    have hd_pos : ∀ᵐ ω ∂sys.prob, 0 < d_fn ω := by
      filter_upwards [hne] with ω hω
      have hf_pos := (hCf t ht ω hω x hxK).1
      have hm_int : sys.m_t t ω ∈ interior K := by
        rw [← sys.mean_eq t ht ω hω]
        exact tiltedBody_mean_mem_interior (sys.tiltedDensity t ht ω hω)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hm_int
      have hmem : sys.m_t t ω + (r / 2) • B.ν x ∈ K := by
        apply interior_subset; apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le]
        have hnorm_le : ‖B.ν x‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro i; rw [Real.norm_eq_abs]
          have hsq : B.ν x i ^ 2 ≤ euclidNormSq (B.ν x) :=
            Finset.single_le_sum (fun j _ => sq_nonneg (B.ν x j)) (Finset.mem_univ i)
          have h1 : euclidNormSq (B.ν x) = 1 := by rw [← euclidNorm_sq, hunit, one_pow]
          rw [h1] at hsq
          nlinarith [sq_abs (B.ν x i), abs_nonneg (B.ν x i)]
        calc r / 2 * ‖B.ν x‖ ≤ r / 2 * 1 := mul_le_mul_of_nonneg_left hnorm_le (half_pos hr).le
          _ < r := by linarith
      have hle := hsupp (sys.m_t t ω + (r / 2) • B.ν x) hmem
      have hdot_pos : 0 < dot (B.ν x) (x - sys.m_t t ω) := by
        have h1 : dot (B.ν x) (sys.m_t t ω + (r / 2) • B.ν x) =
            dot (B.ν x) (sys.m_t t ω) + r / 2 := by
          rw [dot_comm, dot_add_left, dot_smul_left, dot_comm (sys.m_t t ω), dot_self,
            ← euclidNorm_sq, hunit, one_pow, mul_one]
        have h2 : dot (B.ν x) (x - sys.m_t t ω) = dot (B.ν x) x - dot (B.ν x) (sys.m_t t ω) := by
          rw [dot_comm, dot_sub_left, dot_comm x, dot_comm (sys.m_t t ω)]
        linarith
      exact mul_pos hf_pos hdot_pos
    have hd_int_pos : 0 < ∫ ω, d_fn ω ∂sys.prob := by
      rw [hd_val]; exact mul_pos (Real.exp_pos _) hx_den_pos
    have hcs := weighted_cs_lintegral ha_int hd_int hd_pos hd_int_pos
    rw [ha_val, hd_val] at hcs
    have hratio : ((1 - Real.exp (-t)) * dot (B.ν x) (M.mulVec x)) ^ 2 /
        (Real.exp (-t) * dot (B.ν x) x) =
        ((1 - Real.exp (-t)) ^ 2 / Real.exp (-t)) *
          ((dot (B.ν x) (M.mulVec x)) ^ 2 / dot (B.ν x) x) := by
      rw [mul_pow]; ring
    rw [hratio] at hcs
    have htilt_pos : 0 < tiltedExt P b Z x := tiltedExt_pos P b hρ.posZ x
    have hG_eq : ∀ᵐ ω ∂sys.prob, G (ω, x) =
        ENNReal.ofReal (a_fn ω ^ 2 / d_fn ω) * ENNReal.ofReal (tiltedExt P b Z x) := by
      filter_upwards [hne] with ω hω
      have hf_pos := (hCf t ht ω hω x hxK).1
      simp only [G, a_fn, d_fn]
      rw [← ENNReal.ofReal_mul' htilt_pos.le]
      congr 1
      have hne_f : sys.f_t t ω x ≠ 0 := hf_pos.ne'
      field_simp [hne_f]
    have ha_div_d_aemeas : AEMeasurable (fun ω => ENNReal.ofReal (a_fn ω ^ 2 / d_fn ω)) sys.prob :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((ha_int.aestronglyMeasurable.aemeasurable.pow_const 2).div
          hd_int.aestronglyMeasurable.aemeasurable)
    rw [lintegral_congr_ae hG_eq, lintegral_mul_const'' _ ha_div_d_aemeas]
    have hcoef_nn : 0 ≤ (1 - Real.exp (-t)) ^ 2 / Real.exp (-t) :=
      div_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hq_nn : 0 ≤ (dot (B.ν x) (M.mulVec x)) ^ 2 / dot (B.ν x) x :=
      div_nonneg (sq_nonneg _) hx_den_pos.le
    calc ENNReal.ofReal ((1 - Real.exp (-t)) ^ 2 / Real.exp (-t)) *
          ENNReal.ofReal ((dot (B.ν x) (M.mulVec x)) ^ 2 / dot (B.ν x) x * tiltedExt P b Z x)
        = ENNReal.ofReal (((1 - Real.exp (-t)) ^ 2 / Real.exp (-t)) *
            ((dot (B.ν x) (M.mulVec x)) ^ 2 / dot (B.ν x) x)) *
          ENNReal.ofReal (tiltedExt P b Z x) := by
          rw [ENNReal.ofReal_mul hq_nn, ← mul_assoc, ← ENNReal.ofReal_mul hcoef_nn]
      _ ≤ (∫⁻ ω, ENNReal.ofReal (a_fn ω ^ 2 / d_fn ω) ∂sys.prob) *
          ENNReal.ofReal (tiltedExt P b Z x) := by
          gcongr
  -- Step D: Integrate `hcs_ae` over `x` wrt `B.dS`, combine with `htonelli`, and evaluate at `t = log(17/16)`:
  set c_t : ℝ := (1 - Real.exp (-t)) ^ 2 / Real.exp (-t)
  have hc_t_pos : 0 < c_t := by
    dsimp only [c_t]; rw [hexp_neg_t]; norm_num
  have hlint_ineq : ENNReal.ofReal c_t *
      (∫⁻ x, ENNReal.ofReal ((dot (B.ν x) (M.mulVec x)) ^ 2 / dot (B.ν x) x *
        tiltedExt P b Z x) ∂B.dS) ≤
      ENNReal.ofReal (2 * frobNormSq M * (Real.exp (17 * t) - Real.exp (16 * t))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (lintegral_mono_ae hcs_ae).trans htonelli
  have hnum_le : 2 * frobNormSq M * (Real.exp (17 * t) - Real.exp (16 * t)) / c_t ≤
      93 * frobNormSq M := by
    have h17 : Real.exp (17 * t) = (17 / 16 : ℝ) ^ 17 := by
      rw [show (17 : ℝ) * t = ((17 : ℕ) : ℝ) * t by norm_num, Real.exp_natCast_mul, hexp_t]
    have h16 : Real.exp (16 * t) = (17 / 16 : ℝ) ^ 16 := by
      rw [show (16 : ℝ) * t = ((16 : ℕ) : ℝ) * t by norm_num, Real.exp_natCast_mul, hexp_t]
    have hct : c_t = (1 / 17 : ℝ) ^ 2 / (16 / 17 : ℝ) := by
      dsimp only [c_t]; rw [hexp_neg_t]; norm_num
    rw [h17, h16, hct]
    have hconst : 2 * ((17 / 16 : ℝ) ^ 17 - (17 / 16 : ℝ) ^ 16) /
        ((1 / 17 : ℝ) ^ 2 / (16 / 17 : ℝ)) ≤ 93 := by norm_num
    have heq : 2 * frobNormSq M * ((17 / 16 : ℝ) ^ 17 - (17 / 16 : ℝ) ^ 16) /
        ((1 / 17 : ℝ) ^ 2 / (16 / 17 : ℝ)) =
        (2 * ((17 / 16 : ℝ) ^ 17 - (17 / 16 : ℝ) ^ 16) /
          ((1 / 17 : ℝ) ^ 2 / (16 / 17 : ℝ))) * frobNormSq M := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hconst (frobNormSq_nonneg M)
  -- Convert back to Bochner integral:
  have hint_lhs : Integrable (fun x => (dot (B.ν x) (M.mulVec x)) ^ 2 / dot (B.ν x) x *
      tiltedExt P b Z x) B.dS := by
    have h1 := tiltedBody_boundary_quotient_integrable hn hρ B (fun x => M.mulVec x)
      M.mulVecLin.continuous_of_finiteDimensional.measurable (by
        obtain ⟨R_K, _, hRK⟩ := exists_body_radius hρ.body
        exact ⟨frobNormSq M * R_K ^ 2, fun x hx =>
          (euclidNormSq_mulVec_le M x).trans (mul_le_mul_of_nonneg_left (hRK x hx)
            (frobNormSq_nonneg M))⟩)
    simpa only [hmean0, sub_zero] using h1
  have hnn_lhs : ∀ᵐ x ∂B.dS, 0 ≤ (dot (B.ν x) (M.mulVec x)) ^ 2 / dot (B.ν x) x *
      tiltedExt P b Z x := by
    filter_upwards [hδ₀_ae] with x hx
    rw [sub_zero] at hx
    exact mul_nonneg (div_nonneg (sq_nonneg _) (hδ₀.trans_le hx).le)
      (tiltedExt_pos P b hρ.posZ x).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs,
    ← ENNReal.ofReal_mul hc_t_pos.le] at hlint_ineq
  have hrhs_nn : 0 ≤ 2 * frobNormSq M * (Real.exp (17 * t) - Real.exp (16 * t)) :=
    mul_nonneg (mul_nonneg (by norm_num) (frobNormSq_nonneg M))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hlint_ineq
  exact ((le_div_iff₀' hc_t_pos).mpr hreal).trans hnum_le

end LinearField

/-- **Theorem 3.1 (`th:linear`)** proved from Lemma 2.1 and published inputs (Klartag–Lehec,
Letwin, classical boundary geometry, and local Eldan stochastic localization with Itô's formula). -/
theorem thm_3_1_of_lem_2_1
    (hlem21 : ∀ (_hlsx : LiuSunXiongInput) (hbdy : ConvexBoundaryGeometry)
      {n : ℕ} (hn : 1 ≤ n)
      {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
      (hρ : IsTiltedBodyDensity K P b Z ρ) (v : Vec n),
      let B := hbdy.data hn hρ.body
      let a := LogConcaveEntropy278.Affine.mean ρ
      let C := LogConcaveEntropy278.Affine.cov ρ
      (∫ x, (dot (B.ν x) v) ^ 2 / dot (B.ν x) (x - a) * tiltedExt P b Z x ∂B.dS) ≤
        quadForm (C⁻¹ - P) v)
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
      93 * frobNormSq ((CFC.sqrt C)⁻¹ * M * CFC.sqrt C) := by
  intro B a C
  rw [LinearField.whitening_boundary_integral_eq inp.boundary hn hρ M]
  exact LinearField.thm_3_1_isotropic hlem21 inp hn
    (LinearField.mkWhitenData hρ).tilted
    (LinearField.mkWhitenData hρ).mean_zero
    (LinearField.mkWhitenData hρ).cov_one
    ((CFC.sqrt C)⁻¹ * M * CFC.sqrt C)

end ProjectionLoss

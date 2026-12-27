-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ProjectionLoss

/-!
# Proposition 5.3 (`prop:cube`): Sharpness on Rotated Variance-One Cubes

We construct an explicit single-block Householder orthogonal matrix `blockDiagOrth r` on
`ℝ^{r+1}` sending the last basis vector `e_r` to the unit diagonal `u_{r+1} = (1/√(r+1), ..., 1/√(r+1))`,
compute the exact distribution of the rescaled coordinate range `R = max_i U_i - min_i U_i` on
`[0, 1]^{r+1}`, deduce the exact single-block shadow integral `√((r+1)/12)`, expected chord length
`4√(3(r+1))/(r+2)`, and marginal entropy, and assemble `k` disjoint blocks to prove
Proposition 5.3 (`prop_5_3_proved`) with zero external inputs.
-/

/-! ## Section 1: Single-block Householder orthogonal matrix deleting the unit diagonal -/

/-- Unit diagonal vector `(1/√(r+1), ..., 1/√(r+1))` in `ℝ^{r+1}`. -/
def unitDiag (r : ℕ) : Vec (r + 1) :=
  fun _ => (Real.sqrt ((r + 1 : ℕ) : ℝ))⁻¹

theorem euclidNormSq_unitDiag (r : ℕ) : euclidNormSq (unitDiag r) = 1 := by
  simp only [euclidNormSq, unitDiag, inv_pow, Real.sq_sqrt (Nat.cast_nonneg (r + 1)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos r)).ne'

theorem euclidNorm_unitDiag (r : ℕ) : euclidNorm (unitDiag r) = 1 := by
  rw [euclidNorm, euclidNormSq_unitDiag, Real.sqrt_one]

/-- Explicit Householder orthogonal matrix on `ℝ^{r+1}` sending the last standard basis vector
`e_r` to a given unit vector `v` (so `Qᵀ e_r = v`, and `Q` is symmetric orthogonal). -/
def householderToLast {r : ℕ} (v : Vec (r + 1)) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  open Classical in
  let e : Vec (r + 1) := Pi.single (Fin.last r) 1
  if v = e then 1
  else
    let w : Vec (r + 1) := v - e
    let c : ℝ := 2 / euclidNormSq w
    1 - Matrix.of fun i j => c * (w i * w j)

theorem householderToLast_transpose {r : ℕ} (v : Vec (r + 1)) :
    (householderToLast v).transpose = householderToLast v := by
  unfold householderToLast
  dsimp only
  split_ifs
  · exact Matrix.transpose_one
  · ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j <;> simp [h, eq_comm, mul_comm]

theorem householderToLast_isOrthogonal {r : ℕ} (v : Vec (r + 1)) :
    IsOrthogonalMatrix (householderToLast v) := by
  rw [IsOrthogonalMatrix, householderToLast_transpose]
  unfold householderToLast
  dsimp only
  split_ifs with hve
  · simp
  · set e : Vec (r + 1) := Pi.single (Fin.last r) 1
    set w : Vec (r + 1) := v - e
    set c : ℝ := 2 / euclidNormSq w
    have hw_pos : 0 < euclidNormSq w := by
      have hne : ∃ i, w i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hve; funext i; exact sub_eq_zero.mp (hall i)
      obtain ⟨i, hi⟩ := hne
      calc 0 < (w i) ^ 2 := sq_pos_of_ne_zero hi
        _ ≤ ∑ j : Fin (r + 1), (w j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    have hsum : (∑ k : Fin (r + 1),
        ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
        ((if k = j then (1 : ℝ) else 0) - c * (w k * w j))) =
        (if i = j then (1 : ℝ) else 0) - 2 * c * (w i * w j) +
          c ^ 2 * (w i * w j) * euclidNormSq w := by
      have hstep : ∀ k : Fin (r + 1),
          ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
          ((if k = j then (1 : ℝ) else 0) - c * (w k * w j)) =
          (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
          (if i = k then c * (w k * w j) else 0) -
          (if k = j then c * (w i * w k) else 0) +
          c ^ 2 * (w i * w j) * (w k) ^ 2 := fun k => by
        by_cases hik : i = k
        · subst hik; by_cases hkj : i = j <;> simp [hkj] <;> ring
        · by_cases hkj : k = j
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

theorem householderToLast_transpose_mulVec_last {r : ℕ} {v : Vec (r + 1)}
    (hv : euclidNorm v = 1) :
    (householderToLast v).transpose.mulVec (Pi.single (Fin.last r) 1) = v := by
  rw [householderToLast_transpose]
  unfold householderToLast
  dsimp only
  split_ifs with hve
  · rw [Matrix.one_mulVec, hve]
  · set e : Vec (r + 1) := Pi.single (Fin.last r) 1
    set w : Vec (r + 1) := v - e
    set c : ℝ := 2 / euclidNormSq w
    have hv2 : euclidNormSq v = 1 := by rw [← euclidNorm_sq, hv, one_pow]
    have he2 : euclidNormSq e = 1 := by
      simp only [euclidNormSq, e]
      rw [Finset.sum_eq_single (Fin.last r)]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hw_sq : euclidNormSq w = 2 * (1 - dot v e) := by
      have h1 : euclidNormSq w = euclidNormSq v - 2 * dot v e + euclidNormSq e := by
        simp only [w, euclidNormSq, dot, Pi.sub_apply]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith [h1, hv2, he2]
    have hw_pos : 0 < euclidNormSq w := by
      have hne : ∃ i, w i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hve; funext i; exact sub_eq_zero.mp (hall i)
      obtain ⟨i, hi⟩ := hne
      calc 0 < (w i) ^ 2 := sq_pos_of_ne_zero hi
        _ ≤ ∑ j : Fin (r + 1), (w j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    have hwe : dot w e = -(1 - dot v e) := by
      have : dot w e = dot v e - dot e e := dot_sub_left v e e
      rw [dot_self, he2] at this
      linarith
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    have hsum : (∑ j : Fin (r + 1), ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) =
        e i - c * w i * dot w e := by
      have hstep : ∀ j : Fin (r + 1),
          ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j =
          (if i = j then e j else 0) - (c * w i) * (w j * e j) := fun j => by
        by_cases hij : i = j <;> simp [hij] <;> ring
      simp_rw [hstep, Finset.sum_sub_distrib]
      rw [Finset.sum_ite_eq Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, dot]
    rw [hsum]
    have hce : c * dot w e = -1 := by
      dsimp [c]
      rw [hw_sq, hwe]
      have hne : 1 - dot v e ≠ 0 := by linarith
      field_simp [hne]
    have : e i - c * w i * dot w e = e i - (c * dot w e) * w i := by ring
    rw [this, hce]
    simp [w]

/-- Single-block orthogonal matrix `Q_{r+1}` deleting the unit diagonal `u_{r+1}`. -/
def blockDiagOrth (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  householderToLast (unitDiag r)

theorem blockDiagOrth_isOrthogonal (r : ℕ) : IsOrthogonalMatrix (blockDiagOrth r) :=
  householderToLast_isOrthogonal (unitDiag r)

theorem blockDiagOrth_transpose_mulVec_last (r : ℕ) :
    (blockDiagOrth r).transpose.mulVec (Pi.single (Fin.last r) 1) = unitDiag r :=
  householderToLast_transpose_mulVec_last (euclidNorm_unitDiag r)

/-! ## Section 2: Coordinate range `vecRange` and its distribution on `[0, 1]^{r+1}` -/

/-- The unit cube `[0, 1]^n` in `Vec n`. -/
def unitCube (n : ℕ) : Set (Vec n) :=
  Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

theorem unitCube_measurableSet (n : ℕ) : MeasurableSet (unitCube n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem unitCube_volume (n : ℕ) : volume (unitCube n) = 1 := by
  rw [unitCube, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

/-- Coordinate range `max_i x_i - min_i x_i` on `ℝ^{r+1}`. -/
def vecRange {r : ℕ} (x : Vec (r + 1)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x

/-- Rescaled coordinate range `vecRange x / (2√3)` matching `[0, 1]` on `isoCube (r + 1)`. -/
def rescaledRange {r : ℕ} (x : Vec (r + 1)) : ℝ :=
  vecRange x / (2 * Real.sqrt 3)

theorem vecRange_nonneg {r : ℕ} (x : Vec (r + 1)) : 0 ≤ vecRange x := by
  unfold vecRange
  have h0 : Finset.univ.inf' Finset.univ_nonempty x ≤ x 0 :=
    Finset.inf'_le x (Finset.mem_univ 0)
  have h1 : x 0 ≤ Finset.univ.sup' Finset.univ_nonempty x :=
    Finset.le_sup' x (Finset.mem_univ 0)
  linarith

theorem vecRange_zero (x : Vec 1) : vecRange x = 0 := by
  unfold vecRange
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = x 0 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      rw [Subsingleton.elim i 0]
    · exact Finset.le_sup' x (Finset.mem_univ 0)
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = x 0 := by
    apply le_antisymm
    · exact Finset.inf'_le x (Finset.mem_univ 0)
    · refine Finset.le_inf' _ _ fun i _ => ?_
      rw [Subsingleton.elim i 0]
  rw [hsup, hinf, sub_self]

theorem vecRange_le_one_of_mem_unitCube {r : ℕ} {U : Vec (r + 1)} (hU : U ∈ unitCube (r + 1)) :
    vecRange U ≤ 1 := by
  unfold vecRange
  have hsup : Finset.univ.sup' Finset.univ_nonempty U ≤ 1 :=
    Finset.sup'_le _ _ fun i _ => (hU i (Set.mem_univ i)).2
  have hinf : 0 ≤ Finset.univ.inf' Finset.univ_nonempty U :=
    Finset.le_inf' _ _ fun i _ => (hU i (Set.mem_univ i)).1
  linarith

theorem vecRange_add_const {r : ℕ} (x : Vec (r + 1)) (c : ℝ) :
    vecRange (fun i => x i + c) = vecRange x := by
  unfold vecRange
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i => x i + c) =
      Finset.univ.sup' Finset.univ_nonempty x + c := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i hi => add_le_add_left (Finset.le_sup' x hi) c
    · rw [← le_sub_iff_add_le]
      exact Finset.sup'_le _ _ fun i hi =>
        le_sub_iff_add_le.mpr (Finset.le_sup' (fun j => x j + c) hi)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i => x i + c) =
      Finset.univ.inf' Finset.univ_nonempty x + c := by
    apply le_antisymm
    · rw [← sub_le_iff_le_add]
      exact Finset.le_inf' _ _ fun i hi =>
        sub_le_iff_le_add.mpr (Finset.inf'_le (fun j => x j + c) hi)
    · exact Finset.le_inf' _ _ fun i hi => add_le_add_left (Finset.inf'_le x hi) c
  rw [hsup, hinf]; ring

theorem rescaledRange_affine_unitCube {r : ℕ} (U : Vec (r + 1)) :
    rescaledRange (fun i => -Real.sqrt 3 + 2 * Real.sqrt 3 * U i) = vecRange U := by
  unfold rescaledRange
  have h1 : (fun i => -Real.sqrt 3 + 2 * Real.sqrt 3 * U i) =
      (fun i => 2 * Real.sqrt 3 * U i + (-Real.sqrt 3)) := by funext i; ring
  rw [h1, vecRange_add_const]
  have hpos : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i => 2 * Real.sqrt 3 * U i) =
      2 * Real.sqrt 3 * Finset.univ.sup' Finset.univ_nonempty U := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i hi => mul_le_mul_of_nonneg_left (Finset.le_sup' U hi) hpos.le
    · rw [← le_div_iff₀' hpos]
      exact Finset.sup'_le _ _ fun i hi =>
        (le_div_iff₀' hpos).mpr (Finset.le_sup' (fun j => 2 * Real.sqrt 3 * U j) hi)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i => 2 * Real.sqrt 3 * U i) =
      2 * Real.sqrt 3 * Finset.univ.inf' Finset.univ_nonempty U := by
    apply le_antisymm
    · rw [← div_le_iff₀' hpos]
      exact Finset.le_inf' _ _ fun i hi =>
        (div_le_iff₀' hpos).mpr (Finset.inf'_le (fun j => 2 * Real.sqrt 3 * U j) hi)
    · exact Finset.le_inf' _ _ fun i hi => mul_le_mul_of_nonneg_left (Finset.inf'_le U hi) hpos.le
  unfold vecRange
  rw [hsup, hinf, ← mul_sub, mul_div_cancel_left₀ _ hpos.ne']

theorem continuous_vecRange {r : ℕ} : Continuous (vecRange (r := r)) := by
  unfold vecRange
  have hsup : ∀ (s : Finset (Fin (r + 1))) (hs : s.Nonempty),
      Continuous (fun x : Vec (r + 1) => s.sup' hs x) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | cons a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · simp_rw [Finset.sup'_cons hs]
        exact (continuous_apply a).sup (ih hs)
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        simpa using continuous_apply a
  have hinf : ∀ (s : Finset (Fin (r + 1))) (hs : s.Nonempty),
      Continuous (fun x : Vec (r + 1) => s.inf' hs x) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | cons a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · simp_rw [Finset.inf'_cons hs]
        exact (continuous_apply a).inf (ih hs)
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        simpa using continuous_apply a
  exact (hsup Finset.univ Finset.univ_nonempty).sub (hinf Finset.univ Finset.univ_nonempty)

theorem measurable_vecRange {r : ℕ} : Measurable (vecRange (r := r)) :=
  continuous_vecRange.measurable

theorem measurable_rescaledRange {r : ℕ} : Measurable (rescaledRange (r := r)) :=
  measurable_vecRange.div_const _

/-- Hyperplane `{U | U i = U j}` has Lebesgue measure zero when `i ≠ j`. -/
private theorem volume_coord_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    volume {U : Vec n | U i = U j} = 0 := by
  let L : Vec n →ₗ[ℝ] ℝ :=
    { toFun := fun U => U i - U j
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  have hker : {U : Vec n | U i = U j} = (LinearMap.ker L : Set (Vec n)) := by
    ext U; simp [L, sub_eq_zero]
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    have h0 : L (Pi.single i (1 : ℝ)) = 0 := hmem
    simp [L, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] at h0
  rw [hker]
  exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker L) hne

/-- Sector of `[0, 1]^{r+1}` where coordinate `i` is the strict minimum and `j` is the strict maximum. -/
private def rangeSector (r : ℕ) (i j : Fin (r + 1)) : Set (Vec (r + 1)) :=
  {U | U ∈ unitCube (r + 1) ∧ U i < U j ∧ ∀ k : Fin (r + 1), k ≠ i → k ≠ j → U i < U k ∧ U k < U j}

private theorem measurableSet_rangeSector (r : ℕ) (i j : Fin (r + 1)) :
    MeasurableSet (rangeSector r i j) := by
  have heq : rangeSector r i j =
      unitCube (r + 1) ∩ {U | U i < U j} ∩
      ⋂ (k : Fin (r + 1)), if k ≠ i ∧ k ≠ j then {U | U i < U k} ∩ {U | U k < U j} else Set.univ := by
    ext U
    simp only [rangeSector, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun k => ?_⟩
      split_ifs with hk
      · exact h3 k hk.1 hk.2
      · trivial
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun k hki hkj => ?_⟩
      have := h3 k
      simp [hki, hkj] at this
      exact this
  rw [heq]
  refine ((unitCube_measurableSet (r + 1)).inter
    (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))).inter ?_
  refine MeasurableSet.iInter fun k => ?_
  split_ifs
  · exact (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply k)).inter
      (measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply j))
  · exact MeasurableSet.univ

private theorem vecRange_eq_on_rangeSector {r : ℕ} {i j : Fin (r + 1)} {U : Vec (r + 1)}
    (hU : U ∈ rangeSector r i j) : vecRange U = U j - U i := by
  unfold vecRange
  have hsup : Finset.univ.sup' Finset.univ_nonempty U = U j := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ => ?_
      by_cases hkj : k = j
      · subst hkj; exact le_rfl
      · by_cases hki : k = i
        · subst hki; exact hU.2.1.le
        · exact (hU.2.2 k hki hkj).2.le
    · exact Finset.le_sup' U (Finset.mem_univ j)
  have hinf : Finset.univ.inf' Finset.univ_nonempty U = U i := by
    apply le_antisymm
    · exact Finset.inf'_le U (Finset.mem_univ i)
    · refine Finset.le_inf' _ _ fun k _ => ?_
      by_cases hki : k = i
      · subst hki; exact le_rfl
      · by_cases hkj : k = j
        · subst hkj; exact hU.2.1.le
        · exact (hU.2.2 k hki hkj).1.le
  rw [hsup, hinf]

/-- Coordinate equivalence isolating distinct indices `i ≠ j` from the remaining `r - 1` indices. -/
private def splitTwoEquiv {r : ℕ} (i j : Fin (r + 1)) (hij : i ≠ j) :
    (Unit ⊕ Unit) ⊕ {k : Fin (r + 1) // k ≠ i ∧ k ≠ j} ≃ Fin (r + 1) where
  toFun
    | Sum.inl (Sum.inl ()) => i
    | Sum.inl (Sum.inr ()) => j
    | Sum.inr k => k.1
  invFun k :=
    if h1 : k = i then Sum.inl (Sum.inl ())
    else if h2 : k = j then Sum.inl (Sum.inr ())
    else Sum.inr ⟨k, h1, h2⟩
  left_inv x := by
    rcases x with (⟨⟩ | ⟨⟩) | ⟨k, hki, hkj⟩
    · simp
    · simp [hij.symm]
    · simp [hki, hkj]
  right_inv k := by
    by_cases h1 : k = i
    · simp [h1]
    · by_cases h2 : k = j
      · subst h2; simp [h1]
      · simp [h1, h2]

private theorem card_ne_two {r : ℕ} (hr : 1 ≤ r) (i j : Fin (r + 1)) (hij : i ≠ j) :
    Fintype.card {k : Fin (r + 1) // k ≠ i ∧ k ≠ j} = r - 1 := by
  have hcard : Fintype.card ((Unit ⊕ Unit) ⊕ {k : Fin (r + 1) // k ≠ i ∧ k ≠ j}) =
      Fintype.card (Fin (r + 1)) := Fintype.card_congr (splitTwoEquiv i j hij)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hcard
  omega

/-- Exact sector `lintegral`: for any `i ≠ j` and measurable `φ : ℝ → ℝ≥0∞`,
`∫⁻ U in rangeSector r i j, φ (vecRange U) = ∫⁻ s in Ioo 0 1, φ s * ofReal (s^(r-1) * (1 - s))`. -/
private theorem lintegral_rangeSector {r : ℕ} (hr : 1 ≤ r) {i j : Fin (r + 1)} (hij : i ≠ j)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ U in rangeSector r i j, φ (vecRange U)) =
      ∫⁻ s in Set.Ioo (0 : ℝ) 1, φ s * ENNReal.ofReal (s ^ (r - 1) * (1 - s)) := by
  let R := {k : Fin (r + 1) // k ≠ i ∧ k ≠ j}
  let eSplit : Vec (r + 1) ≃ᵐ (ℝ × ℝ) × (R → ℝ) :=
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (r + 1) => ℝ) (splitTwoEquiv i j hij)).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Unit ⊕ Unit) ⊕ R => ℝ))).trans
      (MeasurableEquiv.prodCongr
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit => ℝ)).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique Unit ℝ)
            (MeasurableEquiv.funUnique Unit ℝ)))
        (MeasurableEquiv.refl (R → ℝ)))
  have heSplit_mp : MeasurePreserving eSplit volume ((volume.prod volume).prod volume) := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (r + 1) => ℝ) (splitTwoEquiv i j hij)).symm
        volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (r + 1) => ℝ)
        (splitTwoEquiv i j hij)).symm _
    have h2 : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Unit ⊕ Unit) ⊕ R => ℝ))
        volume (volume.prod volume) :=
      volume_measurePreserving_sumPiEquivProdPi _
    have h3 : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit => ℝ))
        volume (volume.prod volume) :=
      volume_measurePreserving_sumPiEquivProdPi _
    have h4 : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ) volume volume :=
      volume_preserving_funUnique Unit ℝ
    exact ((h4.prod h4).comp h3).prod (MeasurePreserving.id volume) |>.comp (h2.comp h1)
  have heSplit_apply : ∀ U : Vec (r + 1),
      eSplit U = ((U i, U j), fun k : R => U k.1) := fun U => by
    ext <;> rfl
  let S : Set ((ℝ × ℝ) × (R → ℝ)) :=
    {p | p.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1.1 < p.1.2 ∧
      p.2 ∈ Set.pi Set.univ (fun _ : R => Set.Ioo p.1.1 p.1.2)}
  have hpre : rangeSector r i j = eSplit ⁻¹' S := by
    ext U
    simp only [Set.mem_preimage, heSplit_apply, S, rangeSector, unitCube, Set.mem_ofPred_eq,
      Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨hcube, hij_lt, hrest⟩
      exact ⟨hcube i, hcube j, hij_lt, fun k => hrest k.1 k.2.1 k.2.2⟩
    · rintro ⟨hi, hj, hij_lt, hrest⟩
      refine ⟨fun k => ?_, hij_lt, fun k hki hkj => hrest ⟨k, hki, hkj⟩⟩
      by_cases h1 : k = i
      · subst h1; exact hi
      · by_cases h2 : k = j
        · subst h2; exact hj
        · have hk := hrest ⟨k, h1, h2⟩
          exact ⟨hi.1.trans hk.1.le, hk.2.le.trans hj.2⟩
  have hcongr : (∫⁻ U in rangeSector r i j, φ (vecRange U)) =
      ∫⁻ U in rangeSector r i j, φ (U j - U i) :=
    setLIntegral_congr_fun (measurableSet_rangeSector r i j)
      (fun U hU => by rw [vecRange_eq_on_rangeSector hU])
  rw [hcongr, ← lintegral_indicator (measurableSet_rangeSector r i j)]
  have hcomp : ∀ U : Vec (r + 1),
      (rangeSector r i j).indicator (fun U => φ (U j - U i)) U =
      S.indicator (fun q => φ (q.1.2 - q.1.1)) (eSplit U) := by
    intro U
    by_cases h : eSplit U ∈ S
    · have h' : U ∈ rangeSector r i j := by rw [hpre]; exact h
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h, heSplit_apply]
    · have h' : U ∉ rangeSector r i j := by rw [hpre]; exact h
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  simp_rw [hcomp]
  rw [heSplit_mp.lintegral_comp_emb eSplit.measurableEmbedding]
  have hS_meas : MeasurableSet S := by
    have hS_eq : S =
        ({p : (ℝ × ℝ) × (R → ℝ) | 0 ≤ p.1.1 ∧ p.1.1 ≤ 1} ∩
          {p | 0 ≤ p.1.2 ∧ p.1.2 ≤ 1} ∩ {p | p.1.1 < p.1.2}) ∩
        ⋂ (k : R), ({p | p.1.1 < p.2 k} ∩ {p | p.2 k < p.1.2}) := by
      ext ⟨⟨u, v⟩, w⟩
      simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi,
        Set.mem_univ, true_implies, Set.mem_Icc, Set.mem_Ioo]
      tauto
    rw [hS_eq]
    have hm1 : Measurable (fun p : (ℝ × ℝ) × (R → ℝ) => p.1.1) := measurable_fst.comp measurable_fst
    have hm2 : Measurable (fun p : (ℝ × ℝ) × (R → ℝ) => p.1.2) := measurable_snd.comp measurable_fst
    refine ((((measurableSet_le measurable_const hm1).inter
      (measurableSet_le hm1 measurable_const)).inter
      ((measurableSet_le measurable_const hm2).inter
      (measurableSet_le hm2 measurable_const))).inter
      (measurableSet_lt hm1 hm2)).inter ?_
    refine MeasurableSet.iInter fun k => ?_
    have hmk : Measurable (fun p : (ℝ × ℝ) × (R → ℝ) => p.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    exact (measurableSet_lt hm1 hmk).inter (measurableSet_lt hmk hm2)
  have hF_meas : Measurable (S.indicator fun q : (ℝ × ℝ) × (R → ℝ) => φ (q.1.2 - q.1.1)) :=
    (hφ.comp ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst))).indicator hS_meas
  rw [lintegral_prod _ hF_meas.aemeasurable]
  -- Evaluate the inner integral over `w : R → ℝ`
  have hinner : ∀ uv : ℝ × ℝ,
      (∫⁻ w : R → ℝ, S.indicator (fun q => φ (q.1.2 - q.1.1)) (uv, w)) =
      if uv.1 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.2 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.1 < uv.2 then
        φ (uv.2 - uv.1) * ENNReal.ofReal ((uv.2 - uv.1) ^ (r - 1))
      else 0 := by
    rintro ⟨u, v⟩
    by_cases huv : u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧ u < v
    · simp only [huv, and_self, ↓reduceIte]
      have hsec : ∀ w : R → ℝ, S.indicator (fun q => φ (q.1.2 - q.1.1)) ((u, v), w) =
          (Set.pi Set.univ (fun _ : R => Set.Ioo u v)).indicator (fun _ => φ (v - u)) w := fun w => by
        by_cases hw : w ∈ Set.pi Set.univ (fun _ : R => Set.Ioo u v)
        · have hS : ((u, v), w) ∈ S := ⟨huv.1, huv.2.1, huv.2.2, hw⟩
          rw [Set.indicator_of_mem hS, Set.indicator_of_mem hw]
        · have hS : ((u, v), w) ∉ S := fun h => hw h.2.2.2
          rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hw]
      simp_rw [hsec]
      rw [lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
        setLIntegral_const, MeasureTheory.volume_pi_pi]
      simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ]
      rw [show Fintype.card R = r - 1 from card_ne_two hr i j hij,
        ENNReal.ofReal_pow (sub_nonneg.mpr huv.2.2.le)]
    · simp only [huv, ↓reduceIte]
      have hsec : ∀ w : R → ℝ, S.indicator (fun q => φ (q.1.2 - q.1.1)) ((u, v), w) = 0 := fun w => by
        have hnot : ((u, v), w) ∉ S := fun h => huv ⟨h.1, h.2.1, h.2.2.1⟩
        exact Set.indicator_of_notMem hnot _
      simp_rw [hsec, lintegral_zero]
  simp_rw [hinner]
  -- Now integrate over `(u, v) : ℝ × ℝ`
  let G : ℝ × ℝ → ℝ≥0∞ := fun uv =>
    if uv.1 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.2 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.1 < uv.2 then
      φ (uv.2 - uv.1) * ENNReal.ofReal ((uv.2 - uv.1) ^ (r - 1))
    else 0
  have hG_meas : Measurable G := by
    have hset_eq : {uv : ℝ × ℝ | uv.1 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.2 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.1 < uv.2} =
        ((Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1) ∩ (Prod.snd ⁻¹' Set.Icc (0 : ℝ) 1)) ∩
          {uv : ℝ × ℝ | uv.1 < uv.2} := by
      ext ⟨u, v⟩; simp [and_assoc]
    have hset : MeasurableSet {uv : ℝ × ℝ | uv.1 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.2 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.1 < uv.2} := by
      rw [hset_eq]
      exact ((measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_Icc.preimage measurable_snd)).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have hfn : Measurable (fun uv : ℝ × ℝ => φ (uv.2 - uv.1) * ENNReal.ofReal ((uv.2 - uv.1) ^ (r - 1))) :=
      (hφ.comp (measurable_snd.sub measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp ((measurable_snd.sub measurable_fst).pow_const (r - 1)))
    exact Measurable.ite hset hfn measurable_const
  change (∫⁻ uv : ℝ × ℝ, G uv ∂volume.prod volume) = _
  rw [lintegral_prod _ hG_meas.aemeasurable]
  -- Substitute `v = s + u` in the inner integral
  have hshift : ∀ u : ℝ,
      (∫⁻ v : ℝ, G (u, v)) =
      ∫⁻ s : ℝ, (if u ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Ioc (0 : ℝ) 1 ∧ u + s ≤ 1 then
        φ s * ENNReal.ofReal (s ^ (r - 1)) else 0) := by
    intro u
    rw [← lintegral_add_right_eq_self (fun v => G (u, v)) u]
    congr 1; funext s
    dsimp only [G]
    by_cases h1 : u ∈ Set.Icc (0 : ℝ) 1 ∧ s + u ∈ Set.Icc (0 : ℝ) 1 ∧ u < s + u
    · have h2 : u ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Ioc (0 : ℝ) 1 ∧ u + s ≤ 1 := by
        rcases h1 with ⟨⟨hu0, hu1⟩, ⟨hsu0, hsu1⟩, hlt⟩
        exact ⟨⟨hu0, hu1⟩, ⟨by linarith, by linarith⟩, by linarith⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
        add_sub_cancel_right]
    · have h2 : ¬ (u ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Ioc (0 : ℝ) 1 ∧ u + s ≤ 1) := by
        rintro ⟨⟨hu0, hu1⟩, ⟨hs0, hs1⟩, hus1⟩
        exact h1 ⟨⟨hu0, hu1⟩, ⟨by linarith, by linarith⟩, by linarith⟩
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1), ite_eq_right_iff.mpr (fun hp => absurd hp h2)]
  simp_rw [hshift]
  -- Swap `u` and `s` via Tonelli
  let H : ℝ × ℝ → ℝ≥0∞ := fun us =>
    if us.1 ∈ Set.Icc (0 : ℝ) 1 ∧ us.2 ∈ Set.Ioc (0 : ℝ) 1 ∧ us.1 + us.2 ≤ 1 then
      φ us.2 * ENNReal.ofReal (us.2 ^ (r - 1))
    else 0
  have hH_meas : Measurable H := by
    have hset_eq : {us : ℝ × ℝ | us.1 ∈ Set.Icc (0 : ℝ) 1 ∧ us.2 ∈ Set.Ioc (0 : ℝ) 1 ∧ us.1 + us.2 ≤ 1} =
        ((Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1) ∩ (Prod.snd ⁻¹' Set.Ioc (0 : ℝ) 1)) ∩
          {us : ℝ × ℝ | us.1 + us.2 ≤ 1} := by
      ext ⟨u, s⟩; simp [and_assoc]
    have hset : MeasurableSet {us : ℝ × ℝ | us.1 ∈ Set.Icc (0 : ℝ) 1 ∧ us.2 ∈ Set.Ioc (0 : ℝ) 1 ∧ us.1 + us.2 ≤ 1} := by
      rw [hset_eq]
      exact ((measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_Ioc.preimage measurable_snd)).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
    have hfn : Measurable (fun us : ℝ × ℝ => φ us.2 * ENNReal.ofReal (us.2 ^ (r - 1))) :=
      (hφ.comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (r - 1)))
    exact Measurable.ite hset hfn measurable_const
  change (∫⁻ u : ℝ, ∫⁻ s : ℝ, H (u, s)) = _
  rw [← lintegral_prod _ hH_meas.aemeasurable, lintegral_prod_symm _ hH_meas.aemeasurable]
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← lintegral_indicator measurableSet_Ioc]
  congr 1; funext s
  by_cases hs : s ∈ Set.Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hs]
    have hsec : ∀ u : ℝ, H (u, s) =
        (Set.Icc (0 : ℝ) (1 - s)).indicator (fun _ => φ s * ENNReal.ofReal (s ^ (r - 1))) u := fun u => by
      dsimp only [H]
      by_cases hu : u ∈ Set.Icc (0 : ℝ) (1 - s)
      · have hcond : u ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Ioc (0 : ℝ) 1 ∧ u + s ≤ 1 :=
          ⟨⟨hu.1, by linarith [hu.2, hs.1]⟩, hs, by linarith [hu.2]⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn), Set.indicator_of_mem hu]
      · have hcond : ¬ (u ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Ioc (0 : ℝ) 1 ∧ u + s ≤ 1) := by
          rintro ⟨⟨hu0, _⟩, _, hus⟩
          exact hu ⟨hu0, by linarith⟩
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcond), Set.indicator_of_notMem hu]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
      mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.1.le (r - 1))]
  · rw [Set.indicator_of_notMem hs]
    have h0 : ∀ u : ℝ, H (u, s) = 0 := fun u => by
      dsimp only [H]
      exact ite_eq_right_iff.mpr fun h => absurd h.2.1 hs
    simp_rw [h0, lintegral_zero]

/-- **Master range distribution identity on `[0, 1]^{r+1}` (`r ≥ 1`)**:
For any measurable `φ : ℝ → ℝ≥0∞`,
`∫⁻ U in [0, 1]^{r+1}, φ (max U - min U) = (r+1) r ∫⁻ s in (0, 1), φ s * s^{r-1} (1 - s)`. -/
theorem lintegral_unitCube_vecRange {r : ℕ} (hr : 1 ≤ r) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ U in unitCube (r + 1), φ (vecRange U)) =
      (((r + 1) * r : ℕ) : ℝ≥0∞) *
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, φ s * ENNReal.ofReal (s ^ (r - 1) * (1 - s)) := by
  let off : Finset (Fin (r + 1) × Fin (r + 1)) := Finset.offDiag Finset.univ
  have hdisj : (off : Set (Fin (r + 1) × Fin (r + 1))).PairwiseDisjoint
      (fun p => rangeSector r p.1 p.2) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro U hUp hUq
    have h1 : p.1 = q.1 := by
      by_contra hne
      have hlt1 : U p.1 < U q.1 := by
        by_cases h : q.1 = p.2
        · rw [h]; exact hUp.2.1
        · exact (hUp.2.2 q.1 (Ne.symm hne) h).1
      have hlt2 : U q.1 < U p.1 := by
        by_cases h : p.1 = q.2
        · rw [h]; exact hUq.2.1
        · exact (hUq.2.2 p.1 hne h).1
      linarith
    have h2 : p.2 = q.2 := by
      by_contra hne
      have hlt1 : U q.2 < U p.2 := by
        by_cases h : q.2 = p.1
        · rw [h]; exact hUp.2.1
        · exact (hUp.2.2 q.2 h (Ne.symm hne)).2
      have hlt2 : U p.2 < U q.2 := by
        by_cases h : p.2 = q.1
        · rw [h]; exact hUq.2.1
        · exact (hUq.2.2 p.2 h hne).2
      linarith
    exact hpq (Prod.ext h1 h2)
  have hnull : volume (⋃ p ∈ off, {U : Vec (r + 1) | U p.1 = U p.2}) = 0 := by
    refine (measure_biUnion_null_iff off.countable_toSet).mpr fun p hp => ?_
    exact volume_coord_eq_zero (Finset.mem_offDiag.mp hp).2.2
  have hae : unitCube (r + 1) =ᵐ[volume] (⋃ p ∈ off, rangeSector r p.1 p.2 : Set (Vec (r + 1))) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null ?_ hnull
      intro U hU
      rcases hU with ⟨hmem, hnot_union⟩
      by_contra hnot_diag
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot_diag
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ U Finset.univ_nonempty
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ U Finset.univ_nonempty
      have hij : i ≠ j := by
        intro heq
        subst heq
        have h0 : (0 : Fin (r + 1)) ≠ Fin.last r := by
          intro h
          have := congrArg Fin.val h
          simp at this; omega
        have hne := hnot_diag (0, Fin.last r)
          (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, h0⟩)
        have hle1 : U 0 ≤ U i := hj 0 (Finset.mem_univ 0)
        have hle2 : U i ≤ U 0 := hi 0 (Finset.mem_univ 0)
        have hle3 : U (Fin.last r) ≤ U i := hj (Fin.last r) (Finset.mem_univ _)
        have hle4 : U i ≤ U (Fin.last r) := hi (Fin.last r) (Finset.mem_univ _)
        exact hne (by linarith)
      have hmem_off : (i, j) ∈ off :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
      refine hnot_union (Set.mem_biUnion hmem_off ⟨hmem, ?_, fun k hki hkj => ⟨?_, ?_⟩⟩)
      · exact lt_of_le_of_ne (hi j (Finset.mem_univ j)) (hnot_diag (i, j) hmem_off)
      · exact lt_of_le_of_ne (hi k (Finset.mem_univ k))
          (hnot_diag (i, k) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ k, Ne.symm hki⟩))
      · exact lt_of_le_of_ne (hj k (Finset.mem_univ k))
          (hnot_diag (k, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ k, Finset.mem_univ j, hkj⟩))
    · have hsub : (⋃ p ∈ off, rangeSector r p.1 p.2) ⊆ unitCube (r + 1) :=
        Set.iUnion₂_subset fun _ _ _ h => h.1
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  rw [setLIntegral_congr hae,
    lintegral_biUnion_finset hdisj (fun p _ => measurableSet_rangeSector r p.1 p.2)]
  have hsum : (∑ p ∈ off, ∫⁻ U in rangeSector r p.1 p.2, φ (vecRange U)) =
      ∑ _p ∈ off, ∫⁻ s in Set.Ioo (0 : ℝ) 1, φ s * ENNReal.ofReal (s ^ (r - 1) * (1 - s)) :=
    Finset.sum_congr rfl fun p hp => lintegral_rangeSector hr (Finset.mem_offDiag.mp hp).2.2 hφ
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : off.card = (r + 1) * r := by
    simp only [off, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    rw [Nat.mul_succ, Nat.add_sub_cancel]
  rw [hcard]

/-! ## Section 3: Exact `[0, 1]^{r+1}` range integrals and harmonic number bounds -/

/-- `m`-th harmonic number `H_m = ∑_{j=1}^m 1/j`. -/
def harmonic (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ)⁻¹

theorem harmonic_zero : harmonic 0 = 0 := by simp [harmonic]

theorem harmonic_one : harmonic 1 = 1 := by simp [harmonic]

theorem harmonic_succ (m : ℕ) : harmonic (m + 1) = harmonic m + ((m + 1 : ℕ) : ℝ)⁻¹ := by
  simp [harmonic, Finset.sum_range_succ]

theorem log_succ_le_harmonic (m : ℕ) : Real.log ((m + 1 : ℕ) : ℝ) ≤ harmonic m := by
  induction m with
  | zero => simp [harmonic_zero]
  | succ m ih =>
    rw [harmonic_succ]
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (m + 1))
    have hlog : Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
      have heq : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hm1.ne']; ring
      linarith
    rw [Real.log_div hm2.ne' hm1.ne'] at hlog
    linarith

theorem harmonic_le_one_add_log (m : ℕ) : harmonic (m + 1) ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => simp [harmonic_one]
  | succ m ih =>
    rw [harmonic_succ]
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (m + 1))
    have hlog : Real.log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤ -((m + 2 : ℕ) : ℝ)⁻¹ := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
      have heq : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -((m + 2 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hm2.ne']; ring
      linarith
    rw [Real.log_div hm1.ne' hm2.ne'] at hlog
    linarith

theorem harmonic_sub_log_nonneg {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ harmonic m - Real.log (m : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h1 := log_succ_le_harmonic r
  have h2 : harmonic r ≤ harmonic (r + 1) := by
    rw [harmonic_succ]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (r + 1))]
  linarith

theorem harmonic_sub_log_le_one {m : ℕ} (hm : 1 ≤ m) :
    harmonic m - Real.log (m : ℝ) ≤ 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  linarith [harmonic_le_one_add_log r]

/-- Elementary 1D power `lintegral` on `(0, 1)`: `∫⁻ s in (0, 1), s^k = 1 / (k + 1)`. -/
private theorem lintegral_Ioo_pow (k : ℕ) :
    (∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ k)) =
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) := by
  have hint : IntegrableOn (fun s : ℝ => s ^ k) (Set.Ioo (0 : ℝ) 1) volume :=
    (continuous_pow k).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun s : ℝ => s ^ k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact pow_nonneg hs.1.le k
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp [one_div]

/-- Elementary self-contained proof that `t * log t → 0` as `t → 0⁺`. -/
private theorem tendsto_mul_log_zero_right :
    Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, -2 * Real.sqrt t ≤ t * Real.log t ∧ t * Real.log t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht0 ht1
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos ht0.le (Real.log_nonpos ht0.le ht1.2.le)⟩
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hlog_inv : -Real.log t = 2 * Real.log (Real.sqrt t)⁻¹ := by
      rw [Real.log_inv, Real.log_sqrt ht0.le]; ring
    have hle : Real.log (Real.sqrt t)⁻¹ ≤ (Real.sqrt t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
    have h1 : -Real.log t ≤ 2 * (Real.sqrt t)⁻¹ := by linarith
    have h2 : t * (-Real.log t) ≤ t * (2 * (Real.sqrt t)⁻¹) :=
      mul_le_mul_of_nonneg_left h1 ht0.le
    have h3 : t * (2 * (Real.sqrt t)⁻¹) = 2 * Real.sqrt t := by
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
      field_simp [hsq_pos.ne']
      linarith
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun t : ℝ => -2 * Real.sqrt t) (h := fun _ => (0 : ℝ)) ?_ tendsto_const_nhds
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by simpa using Real.continuous_sqrt.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  simpa using hsqrt.const_mul (-2 : ℝ)

/-- Exact 1D `lintegral` `∫⁻ s in (0, 1), (-log(1 - s)) * s^k = H_{k+1} / (k + 1)`. -/
private theorem lintegral_Ioo_neg_log_one_sub_mul_pow (k : ℕ) :
    (∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (-Real.log (1 - s) * s ^ k)) =
      ENNReal.ofReal (harmonic (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
  let F : ℝ → ℝ := fun s =>
    (1 - s ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) * Real.log (1 - s) +
    (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ j ∈ Finset.range (k + 1), s ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  have hF0 : F 0 = 0 := by
    simp [F, zero_pow (Nat.succ_ne_zero _)]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos k)).ne'
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, s < 1 →
      HasDerivAt F (-Real.log (1 - s) * s ^ k) s := by
    intro s _ hs1
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.ne'
    have hd1 : HasDerivAt (fun t : ℝ => (1 - t ^ (k + 1)) / ((k + 1 : ℕ) : ℝ))
        (-(s ^ k)) s := by
      have hpow : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * s ^ k) s := by
        simpa using hasDerivAt_pow (k + 1) s
      have hsub := (hasDerivAt_const s (1 : ℝ)).sub hpow
      have hdiv := hsub.div_const ((k + 1 : ℕ) : ℝ)
      convert hdiv using 1
      field_simp [hk1]; ring
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - s)⁻¹) s := by
      have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
      convert hlin.log h1s using 1
      ring
    have hd_prod := hd1.mul hd2
    have hd_sum : HasDerivAt (fun t : ℝ =>
        ∑ j ∈ Finset.range (k + 1), t ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
        (∑ j ∈ Finset.range (k + 1), s ^ j) s := by
      exact HasDerivAt.fun_sum (u := Finset.range (k + 1))
        (A := fun j (t : ℝ) => t ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
        (A' := fun j => s ^ j) (x := s) fun j _ => by
          have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos j)).ne'
          have hpow : HasDerivAt (fun t : ℝ => t ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * s ^ j) s := by
            simpa using hasDerivAt_pow (j + 1) s
          convert hpow.div_const ((j + 1 : ℕ) : ℝ) using 1
          field_simp [hj]
    have hgeom : (∑ j ∈ Finset.range (k + 1), s ^ j) * (1 - s) = 1 - s ^ (k + 1) := by
      have := geom_sum_mul_neg s (k + 1)
      linarith
    convert hd_prod.add (hd_sum.const_mul (((k + 1 : ℕ) : ℝ)⁻¹)) using 1
    have hfrac : (1 - s ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) * -(1 - s)⁻¹ +
        ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), s ^ j = 0 := by
      rw [← hgeom]
      field_simp [hk1, h1s]
      ring
    linarith
  have hFTC : ∀ b : ℝ, 0 ≤ b → b < 1 →
      (∫⁻ s in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (-Real.log (1 - s) * s ^ k)) =
        ENNReal.ofReal (F b) := by
    intro b hb0 hb1
    have hcont : ContinuousOn (fun s : ℝ => -Real.log (1 - s) * s ^ k) (Set.Icc 0 b) := by
      refine ContinuousOn.mul ?_ (continuous_pow k).continuousOn
      refine ContinuousOn.neg (ContinuousOn.log ?_ ?_)
      · exact (continuous_const.sub continuous_id).continuousOn
      · intro s hs; exact sub_ne_zero.mpr (lt_of_le_of_lt hs.2 hb1).ne'
    have hint : IntegrableOn (fun s : ℝ => -Real.log (1 - s) * s ^ k) (Set.Ioo 0 b) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 b)] fun s : ℝ => -Real.log (1 - s) * s ^ k := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hlog : Real.log (1 - s) ≤ 0 := Real.log_nonpos (by linarith [hs.2, hb1]) (by linarith [hs.1])
      exact mul_nonneg (neg_nonneg.mpr hlog) (pow_nonneg hs.1.le k)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hb0]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [Set.uIcc_of_le hb0] at hs
        exact hderiv s ⟨hs.1, hs.2.trans hb1.le⟩ (lt_of_le_of_lt hs.2 hb1))
      (hcont.intervalIntegrable_of_Icc hb0)
    rw [hftc, hF0, sub_zero]
  let b : ℕ → ℝ := fun n => 1 - ((n + 2 : ℕ) : ℝ)⁻¹
  have hb_pos : ∀ n, 0 ≤ b n := fun n => by
    dsimp [b]
    have h1 : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n + 2 by omega))
    linarith
  have hb_lt : ∀ n, b n < 1 := fun n => by
    dsimp [b]
    have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    linarith
  have hb_mono : Monotone b := fun m n hmn => by
    dsimp [b]
    have hle : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ ((m + 2 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    linarith
  have hUnion : (⋃ n : ℕ, Set.Ioo (0 : ℝ) (b n)) = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨n, hs0, hsb⟩; exact ⟨hs0, lt_trans hsb (hb_lt n)⟩
    · rintro ⟨hs0, hs1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 - s)⁻¹
      refine ⟨n, hs0, ?_⟩
      dsimp [b]
      have hpos : 0 < 1 - s := sub_pos.mpr hs1
      have hlt : ((n + 2 : ℕ) : ℝ)⁻¹ < 1 - s := by
        rw [inv_lt_comm₀ (Nat.cast_pos.mpr (by omega)) hpos]
        have : (n : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show n < n + 2 by omega)
        linarith
      linarith
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (-Real.log (1 - s) * s ^ k)
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.mul (measurable_id.pow_const k))
  have hsup_eq : (Set.Ioo (0 : ℝ) 1).indicator f = fun s => ⨆ n : ℕ, (Set.Ioo (0 : ℝ) (b n)).indicator f s := by
    funext s
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      rw [← hUnion, Set.mem_iUnion] at hs
      obtain ⟨n₀, hn₀⟩ := hs
      apply le_antisymm
      · exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
      · refine iSup_le fun n => ?_
        by_cases h : s ∈ Set.Ioo (0 : ℝ) (b n)
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact bot_le
    · rw [Set.indicator_of_notMem hs]
      symm
      refine le_antisymm (iSup_le fun n => ?_) bot_le
      have hnot : s ∉ Set.Ioo (0 : ℝ) (b n) := fun h => hs ⟨h.1, lt_trans h.2 (hb_lt n)⟩
      rw [Set.indicator_of_notMem hnot]
  have hmono_ind : Monotone (fun n s => (Set.Ioo (0 : ℝ) (b n)).indicator f s) := by
    intro m n hmn s
    dsimp only
    by_cases h : s ∈ Set.Ioo (0 : ℝ) (b m)
    · have h' : s ∈ Set.Ioo (0 : ℝ) (b n) := ⟨h.1, h.2.trans_le (hb_mono hmn)⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · rw [Set.indicator_of_notMem h]; exact bot_le
  have hlim_lint : (∫⁻ s in Set.Ioo (0 : ℝ) 1, f s) = ⨆ n : ℕ, ENNReal.ofReal (F (b n)) := by
    rw [← lintegral_indicator measurableSet_Ioo, hsup_eq,
      lintegral_iSup (fun n => hf_meas.indicator measurableSet_Ioo) hmono_ind]
    congr 1; funext n
    rw [lintegral_indicator measurableSet_Ioo]
    exact hFTC (b n) (hb_pos n) (hb_lt n)
  have hb_tendsto : Tendsto b atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have h1sub_tendsto : Tendsto (fun n : ℕ => 1 - b n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => sub_pos.mpr (hb_lt n)⟩
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb_tendsto
  have hmul_log_zero : Tendsto (fun n : ℕ => (1 - b n) * Real.log (1 - b n)) atTop (𝓝 0) :=
    tendsto_mul_log_zero_right.comp h1sub_tendsto
  have hterm1 : Tendsto (fun n : ℕ => (1 - b n ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) * Real.log (1 - b n))
      atTop (𝓝 0) := by
    have hfactor : ∀ n : ℕ,
        (1 - b n ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) * Real.log (1 - b n) =
        ((∑ j ∈ Finset.range (k + 1), b n ^ j) / ((k + 1 : ℕ) : ℝ)) *
          ((1 - b n) * Real.log (1 - b n)) := fun n => by
      have hgeom : (∑ j ∈ Finset.range (k + 1), b n ^ j) * (1 - b n) = 1 - b n ^ (k + 1) := by
        have := geom_sum_mul_neg (b n) (k + 1); linarith
      rw [← hgeom]; ring
    simp_rw [hfactor]
    have hcont_sum : Continuous (fun x : ℝ => (∑ j ∈ Finset.range (k + 1), x ^ j) / ((k + 1 : ℕ) : ℝ)) := by
      fun_prop
    have hsum_t := (hcont_sum.tendsto 1).comp hb_tendsto
    simpa [Function.comp_def] using hsum_t.mul hmul_log_zero
  have hterm2 : Tendsto (fun n : ℕ =>
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), b n ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
      atTop (𝓝 (harmonic (k + 1) / ((k + 1 : ℕ) : ℝ))) := by
    have hcont_sum : Continuous (fun x : ℝ =>
        ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := by
      fun_prop
    have hlim := (hcont_sum.tendsto 1).comp hb_tendsto
    simpa [Function.comp_def, harmonic, one_div, div_eq_inv_mul] using hlim
  have hF_tendsto : Tendsto (fun n => F (b n)) atTop (𝓝 (harmonic (k + 1) / ((k + 1 : ℕ) : ℝ))) := by
    simpa [F] using hterm1.add hterm2
  have hF_mono : Monotone (fun n => ENNReal.ofReal (F (b n))) := fun m n hmn => by
    dsimp only
    rw [← hFTC (b m) (hb_pos m) (hb_lt m), ← hFTC (b n) (hb_pos n) (hb_lt n)]
    exact lintegral_mono_set (Set.Ioo_subset_Ioo_right (hb_mono hmn))
  have hofReal_tendsto : Tendsto (fun n => ENNReal.ofReal (F (b n))) atTop
      (𝓝 (ENNReal.ofReal (harmonic (k + 1) / ((k + 1 : ℕ) : ℝ)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hF_tendsto
  rw [hlim_lint]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hF_mono) hofReal_tendsto

/-- **Integral 1**: `∫⁻ U in [0, 1]^{r+1}, (1 - range U)⁻¹ = r + 1`. -/
theorem lintegral_unitCube_inv_one_sub_vecRange (r : ℕ) :
    (∫⁻ U in unitCube (r + 1), ENNReal.ofReal (1 - vecRange U)⁻¹) =
      ENNReal.ofReal ((r + 1 : ℕ) : ℝ) := by
  rcases r with _ | r'
  · have hcongr : (∫⁻ U in unitCube 1, ENNReal.ofReal (1 - vecRange U)⁻¹) =
        ∫⁻ _U in unitCube 1, 1 := by
      refine setLIntegral_congr_fun (unitCube_measurableSet 1) fun U _ => ?_
      simp [vecRange_zero]
    rw [hcongr, setLIntegral_const, unitCube_volume, mul_one]
    simp
  · set r := r' + 1
    have hr : 1 ≤ r := Nat.succ_pos r'
    rw [lintegral_unitCube_vecRange (φ := fun s => ENNReal.ofReal (1 - s)⁻¹) hr
      (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).inv))]
    have hcongr : (∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 - s)⁻¹ * ENNReal.ofReal (s ^ (r - 1) * (1 - s))) =
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ (r - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h1s.le)]
      congr 1
      field_simp [h1s.ne']
    rw [hcongr, lintegral_Ioo_pow (r - 1)]
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
    rw [hr1]
    have hcast : (((r + 1) * r : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((r + 1) * r : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    rw [hcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hrpos : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    push_cast
    field_simp [hrpos]

/-- **Integral 2**: `∫ U in [0, 1]^{r+1}, (1 - range U) = 2 / (r + 2)`. -/
theorem integral_unitCube_one_sub_vecRange (r : ℕ) :
    (∫ U in unitCube (r + 1), (1 - vecRange U)) = 2 / ((r + 2 : ℕ) : ℝ) := by
  have hint : IntegrableOn (fun U : Vec (r + 1) => 1 - vecRange U) (unitCube (r + 1)) volume := by
    have hcomp : IsCompact (unitCube (r + 1)) := isCompact_univ_pi fun _ => isCompact_Icc
    exact (continuous_const.sub continuous_vecRange).continuousOn.integrableOn_compact hcomp
  have hnn : 0 ≤ᵐ[volume.restrict (unitCube (r + 1))] fun U : Vec (r + 1) => 1 - vecRange U := by
    filter_upwards [ae_restrict_mem (unitCube_measurableSet (r + 1))] with U hU
    change 0 ≤ 1 - vecRange U
    linarith [vecRange_le_one_of_mem_unitCube hU]
  have hlint : (∫⁻ U in unitCube (r + 1), ENNReal.ofReal (1 - vecRange U)) =
      ENNReal.ofReal (2 / ((r + 2 : ℕ) : ℝ)) := by
    rcases r with _ | r'
    · have hcongr : (∫⁻ U in unitCube 1, ENNReal.ofReal (1 - vecRange U)) =
          ∫⁻ _U in unitCube 1, 1 := by
        refine setLIntegral_congr_fun (unitCube_measurableSet 1) fun U _ => ?_
        simp [vecRange_zero]
      rw [hcongr, setLIntegral_const, unitCube_volume, mul_one]
      norm_num
    · set r := r' + 1
      have hr : 1 ≤ r := Nat.succ_pos r'
      rw [lintegral_unitCube_vecRange (φ := fun s => ENNReal.ofReal (1 - s)) hr
        (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id))]
      have hcongr : (∫⁻ s in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (1 - s) * ENNReal.ofReal (s ^ (r - 1) * (1 - s))) =
          ENNReal.ofReal (2 / (((r + 1) * r * (r + 2) : ℕ) : ℝ)) := by
        have h1 : (∫⁻ s in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (1 - s) * ENNReal.ofReal (s ^ (r - 1) * (1 - s))) =
            ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ (r - 1) * (1 - s) ^ 2) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hs.2.le)]
          congr 1; ring
        rw [h1]
        have hint_s : IntegrableOn (fun s : ℝ => s ^ (r - 1) * (1 - s) ^ 2) (Set.Ioo 0 1) volume :=
          ((continuous_pow (r - 1)).mul ((continuous_const.sub continuous_id).pow 2)).continuousOn.integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self
        have hnn_s : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun s : ℝ => s ^ (r - 1) * (1 - s) ^ 2 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact mul_nonneg (pow_nonneg hs.1.le _) (sq_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_s hnn_s]
        congr 1
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        have hexp : (fun s : ℝ => s ^ (r - 1) * (1 - s) ^ 2) =
            fun s : ℝ => (s ^ (r - 1) - 2 * s ^ r) + s ^ (r + 1) := by
          funext s
          have hp1 : s ^ r = s ^ (r - 1) * s := by
            conv_lhs => rw [← Nat.sub_add_cancel hr]
            rw [pow_succ]
          have hp2 : s ^ (r + 1) = s ^ (r - 1) * s ^ 2 := by
            rw [pow_succ, hp1]; ring
          rw [hp1, hp2]; ring
        have hi1 : IntervalIntegrable (fun s : ℝ => s ^ (r - 1) - 2 * s ^ r) volume 0 1 :=
          (by fun_prop : Continuous fun s : ℝ => s ^ (r - 1) - 2 * s ^ r).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun s : ℝ => s ^ (r + 1)) volume 0 1 :=
          (by fun_prop : Continuous fun s : ℝ => s ^ (r + 1)).intervalIntegrable 0 1
        have hi3 : IntervalIntegrable (fun s : ℝ => s ^ (r - 1)) volume 0 1 :=
          (by fun_prop : Continuous fun s : ℝ => s ^ (r - 1)).intervalIntegrable 0 1
        have hi4 : IntervalIntegrable (fun s : ℝ => 2 * s ^ r) volume 0 1 :=
          (by fun_prop : Continuous fun s : ℝ => 2 * s ^ r).intervalIntegrable 0 1
        rw [hexp, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_sub hi3 hi4,
          intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
        have hrm1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hr
        have h0 : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
        have h1' : (r : ℝ) + 1 ≠ 0 := by positivity
        have h2' : (r : ℝ) + 2 ≠ 0 := by positivity
        push_cast
        simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
        rw [hrm1]
        field_simp [h0, h1', h2']
        ring
      rw [hcongr, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have h0 : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
      have h1' : (r : ℝ) + 1 ≠ 0 := by positivity
      have h2' : (r : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp [h0, h1', h2']
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [hlint] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae hnn) (by positivity)).mp h1

/-- **Integral 3 (lintegral)**: `∫⁻ U in [0, 1]^{r+1}, -log(1 - range U) = H_{r+1} - 1`. -/
theorem lintegral_unitCube_neg_log_one_sub_vecRange (r : ℕ) :
    (∫⁻ U in unitCube (r + 1), ENNReal.ofReal (-Real.log (1 - vecRange U))) =
      ENNReal.ofReal (harmonic (r + 1) - 1) := by
  rcases r with _ | r'
  · have hcongr : (∫⁻ U in unitCube 1, ENNReal.ofReal (-Real.log (1 - vecRange U))) =
        ∫⁻ _U in unitCube 1, 0 := by
      refine setLIntegral_congr_fun (unitCube_measurableSet 1) fun U _ => ?_
      simp [vecRange_zero]
    rw [hcongr, lintegral_zero, harmonic_one, sub_self, ENNReal.ofReal_zero]
  · set r := r' + 1
    have hr : 1 ≤ r := Nat.succ_pos r'
    rw [lintegral_unitCube_vecRange (φ := fun s => ENNReal.ofReal (-Real.log (1 - s))) hr
      (ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg))]
    let g1 : ℝ → ℝ := fun s => -Real.log (1 - s) * s ^ (r - 1)
    let g2 : ℝ → ℝ := fun s => -Real.log (1 - s) * s ^ r
    have hg1_lint := lintegral_Ioo_neg_log_one_sub_mul_pow (r - 1)
    have hg2_lint := lintegral_Ioo_neg_log_one_sub_mul_pow r
    have hnn1 : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [hs.2]) (by linarith [hs.1])))
        (pow_nonneg hs.1.le _)
    have hnn2 : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [hs.2]) (by linarith [hs.1])))
        (pow_nonneg hs.1.le _)
    have hmeas1 : Measurable g1 :=
      ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg).mul (measurable_id.pow_const _)
    have hmeas2 : Measurable g2 :=
      ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg).mul (measurable_id.pow_const _)
    have hint1 : IntegrableOn g1 (Set.Ioo 0 1) volume := by
      refine ⟨hmeas1.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn1, hg1_lint]
      exact ENNReal.ofReal_lt_top
    have hint2 : IntegrableOn g2 (Set.Ioo 0 1) volume := by
      refine ⟨hmeas2.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn2, hg2_lint]
      exact ENNReal.ofReal_lt_top
    have hint_diff : IntegrableOn (fun s => g1 s - g2 s) (Set.Ioo 0 1) volume := hint1.sub hint2
    have hnn_diff : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun s => g1 s - g2 s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hfactor : g1 s - g2 s = -Real.log (1 - s) * (s ^ (r - 1) * (1 - s)) := by
        dsimp [g1, g2]
        have hpow : s ^ r = s ^ (r - 1) * s := by
          conv_lhs => rw [← Nat.sub_add_cancel hr]
          rw [pow_succ]
        rw [hpow]; ring
      rw [hfactor]
      exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [hs.2]) (by linarith [hs.1])))
        (mul_nonneg (pow_nonneg hs.1.le _) (by linarith [hs.2]))
    have hcongr : (∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (-Real.log (1 - s)) * ENNReal.ofReal (s ^ (r - 1) * (1 - s))) =
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g1 s - g2 s) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hlog_nn : 0 ≤ -Real.log (1 - s) :=
        neg_nonneg.mpr (Real.log_nonpos (by linarith [hs.2]) (by linarith [hs.1]))
      rw [← ENNReal.ofReal_mul hlog_nn]
      congr 1
      dsimp [g1, g2]
      have hpow : s ^ r = s ^ (r - 1) * s := by
        conv_lhs => rw [← Nat.sub_add_cancel hr]
        rw [pow_succ]
      rw [hpow]; ring
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_diff hnn_diff,
      integral_sub hint1 hint2]
    have hi1 : (∫ s in Set.Ioo (0 : ℝ) 1, g1 s) = harmonic r / (r : ℝ) := by
      have h := ofReal_integral_eq_lintegral_ofReal hint1 hnn1
      rw [hg1_lint, Nat.sub_add_cancel hr] at h
      have hnn_h : 0 ≤ harmonic r / (r : ℝ) := by
        refine div_nonneg (Finset.sum_nonneg fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn1) hnn_h).mp h
    have hi2 : (∫ s in Set.Ioo (0 : ℝ) 1, g2 s) = harmonic (r + 1) / ((r + 1 : ℕ) : ℝ) := by
      have h := ofReal_integral_eq_lintegral_ofReal hint2 hnn2
      rw [hg2_lint] at h
      have hnn_h : 0 ≤ harmonic (r + 1) / ((r + 1 : ℕ) : ℝ) := by
        refine div_nonneg (Finset.sum_nonneg fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn2) hnn_h).mp h
    rw [hi1, hi2, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [harmonic_succ r]
    have hr0 : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos r)).ne'
    push_cast at hr1 ⊢
    field_simp [hr0, hr1]
    ring

/-- **Integral 3 (Bochner)**: `∫ U in [0, 1]^{r+1}, log(1 - range U) = 1 - H_{r+1}`. -/
theorem integral_unitCube_log_one_sub_vecRange (r : ℕ) :
    (∫ U in unitCube (r + 1), Real.log (1 - vecRange U)) = 1 - harmonic (r + 1) := by
  have hnn : 0 ≤ᵐ[volume.restrict (unitCube (r + 1))] fun U : Vec (r + 1) =>
      -Real.log (1 - vecRange U) := by
    filter_upwards [ae_restrict_mem (unitCube_measurableSet (r + 1))] with U hU
    change 0 ≤ -Real.log (1 - vecRange U)
    have hle1 : vecRange U ≤ 1 := vecRange_le_one_of_mem_unitCube hU
    have hge0 : 0 ≤ vecRange U := vecRange_nonneg U
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  have hmeas : Measurable (fun U : Vec (r + 1) => -Real.log (1 - vecRange U)) :=
    (Real.measurable_log.comp (measurable_const.sub measurable_vecRange)).neg
  have hint : IntegrableOn (fun U : Vec (r + 1) => -Real.log (1 - vecRange U))
      (unitCube (r + 1)) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_unitCube_neg_log_one_sub_vecRange r]
    exact ENNReal.ofReal_lt_top
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_unitCube_neg_log_one_sub_vecRange r] at h1
  have hhr : 0 ≤ harmonic (r + 1) - 1 := by
    have h1_le : (1 : ℝ) ≤ harmonic (r + 1) := by
      have : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
      calc (1 : ℝ) = ((0 + 1 : ℕ) : ℝ)⁻¹ := by norm_num
        _ ≤ ∑ j ∈ Finset.range (r + 1), ((j + 1 : ℕ) : ℝ)⁻¹ :=
            Finset.single_le_sum (f := fun j => ((j + 1 : ℕ) : ℝ)⁻¹)
              (fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _)) this
    linarith
  have hneg : (∫ U in unitCube (r + 1), -Real.log (1 - vecRange U)) = harmonic (r + 1) - 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hhr).mp h1
  rw [integral_neg] at hneg
  linarith

/-! ## Section 4: Single-block rotated cube geometry, shadow integral, chord length, and entropy -/

/-- Single-block rotated cube density on `Vec r × Vec 1` (dimension `m = r + 1`). -/
def blockRotDensity (r : ℕ) : Vec r × Vec 1 → ℝ :=
  fun z => rotateDensity (blockDiagOrth r) (isoCubeDensity (r + 1)) (coordJoin z.1 z.2)

/-- Unrotated cube coordinates `Qᵀ (coordJoin y t)` in one block. -/
def blockChordCoord (r : ℕ) (y : Vec r) (t : Vec 1) : Vec (r + 1) :=
  (blockDiagOrth r).transpose.mulVec (coordJoin y t)

/-- Base vector `v(y) = Qᵀ (coordJoin y 0)` orthogonal to the unit diagonal. -/
def blockBaseVec (r : ℕ) (y : Vec r) : Vec (r + 1) :=
  blockChordCoord r y 0

/-- Lower endpoint of the diagonal fiber interval `I_y`. -/
def blockChordLo (r : ℕ) (y : Vec r) : ℝ :=
  Real.sqrt ((r + 1 : ℕ) : ℝ) *
    (-Real.sqrt 3 - Finset.univ.inf' Finset.univ_nonempty (blockBaseVec r y))

/-- Upper endpoint of the diagonal fiber interval `I_y`. -/
def blockChordHi (r : ℕ) (y : Vec r) : ℝ :=
  Real.sqrt ((r + 1 : ℕ) : ℝ) *
    (Real.sqrt 3 - Finset.univ.sup' Finset.univ_nonempty (blockBaseVec r y))

/-- Conditional chord length `L(y) = max(0, hi(y) - lo(y)) = max(0, 2√(3(r+1))(1 - R(v(y))))`. -/
def blockChordLen (r : ℕ) (y : Vec r) : ℝ :=
  max 0 (blockChordHi r y - blockChordLo r y)

theorem blockRotDensity_comp_coordSplit (r : ℕ) :
    blockRotDensity r ∘ coordSplit r 1 =
      rotateDensity (blockDiagOrth r) (isoCubeDensity (r + 1)) := by
  funext x
  simp only [Function.comp_apply, blockRotDensity, coordJoin_coordSplit]

theorem blockRotDensity_logConcave (r : ℕ) :
    LogConcaveDensity (blockRotDensity r ∘ coordSplit r 1) := by
  rw [blockRotDensity_comp_coordSplit]
  exact (blockDiagOrth_isOrthogonal r).rotateDensity_logConcave (isoCubeDensity_logConcave (r + 1))

private theorem coordJoin_eq_add_single (r : ℕ) (y : Vec r) (t : Vec 1) :
    coordJoin y t = coordJoin y 0 + t 0 • Pi.single (Fin.last r) 1 := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have hne : Fin.castAdd 1 a ≠ Fin.last r := by
      intro h
      have := congrArg Fin.val h
      simp at this; omega
    simp [coordJoin, Fin.append_left, Pi.single_eq_of_ne hne]
  · obtain rfl : b = 0 := Subsingleton.elim b 0
    have heq : Fin.natAdd r (0 : Fin 1) = Fin.last r := by ext; simp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordJoin, Fin.append_right]
    rw [heq, Pi.single_eq_same]
    simp

theorem blockChordCoord_eq (r : ℕ) (y : Vec r) (t : Vec 1) :
    blockChordCoord r y t = fun i => blockBaseVec r y i + t 0 / Real.sqrt ((r + 1 : ℕ) : ℝ) := by
  unfold blockChordCoord blockBaseVec blockChordCoord
  rw [coordJoin_eq_add_single, Matrix.mulVec_add, Matrix.mulVec_smul,
    blockDiagOrth_transpose_mulVec_last]
  funext i
  simp [unitDiag, div_eq_mul_inv]

theorem rescaledRange_blockChordCoord (r : ℕ) (y : Vec r) (t : Vec 1) :
    rescaledRange (blockChordCoord r y t) = rescaledRange (blockBaseVec r y) := by
  rw [blockChordCoord_eq, rescaledRange, vecRange_add_const, rescaledRange]

theorem blockChordHi_sub_lo (r : ℕ) (y : Vec r) :
    blockChordHi r y - blockChordLo r y =
      2 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ)) * (1 - rescaledRange (blockBaseVec r y)) := by
  unfold blockChordHi blockChordLo rescaledRange vecRange
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h3]
  ring

theorem blockChordCoord_mem_isoCube_iff (r : ℕ) (y : Vec r) (t : Vec 1) :
    blockChordCoord r y t ∈ isoCube (r + 1) ↔ t 0 ∈ Set.Icc (blockChordLo r y) (blockChordHi r y) := by
  have hm_pos : (0 : ℝ) < Real.sqrt ((r + 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos r))
  rw [blockChordCoord_eq]
  simp only [isoCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
    blockChordLo, blockChordHi]
  constructor
  · intro h
    constructor
    · rw [mul_comm, ← le_div_iff₀ hm_pos]
      have h1 : ∀ i : Fin (r + 1), -Real.sqrt 3 - t 0 / Real.sqrt ((r + 1 : ℕ) : ℝ) ≤
          blockBaseVec r y i := fun i => by linarith [(h i).1]
      have hinf := Finset.le_inf' Finset.univ_nonempty (blockBaseVec r y)
        (fun i _ => h1 i)
      linarith
    · rw [mul_comm, ← div_le_iff₀ hm_pos]
      have h1 : ∀ i : Fin (r + 1), blockBaseVec r y i ≤
          Real.sqrt 3 - t 0 / Real.sqrt ((r + 1 : ℕ) : ℝ) := fun i => by linarith [(h i).2]
      have hsup := Finset.sup'_le Finset.univ_nonempty (blockBaseVec r y)
        (fun i _ => h1 i)
      linarith
  · rintro ⟨hlo, hhi⟩ i
    have hinf : Finset.univ.inf' Finset.univ_nonempty (blockBaseVec r y) ≤ blockBaseVec r y i :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hsup : blockBaseVec r y i ≤ Finset.univ.sup' Finset.univ_nonempty (blockBaseVec r y) :=
      Finset.le_sup' _ (Finset.mem_univ i)
    rw [mul_comm, ← le_div_iff₀ hm_pos] at hlo
    rw [mul_comm, ← div_le_iff₀ hm_pos] at hhi
    exact ⟨by linarith, by linarith⟩

theorem blockRotDensity_eq_ite (r : ℕ) (y : Vec r) (t : Vec 1) :
    blockRotDensity r (y, t) =
      if t 0 ∈ Set.Icc (blockChordLo r y) (blockChordHi r y) then
        (2 * Real.sqrt 3)⁻¹ ^ (r + 1)
      else 0 := by
  unfold blockRotDensity rotateDensity isoCubeDensity
  by_cases h : t 0 ∈ Set.Icc (blockChordLo r y) (blockChordHi r y)
  · have h' : (blockDiagOrth r).transpose.mulVec (coordJoin y t) ∈ isoCube (r + 1) :=
      (blockChordCoord_mem_isoCube_iff r y t).mpr h
    simp only [h', h, ↓reduceIte]
  · have h' : (blockDiagOrth r).transpose.mulVec (coordJoin y t) ∉ isoCube (r + 1) :=
      mt (blockChordCoord_mem_isoCube_iff r y t).mp h
    simp only [h', h, ↓reduceIte]

/-- Exact formula for the single-block marginal density: `g₁(y) = (2√3)^{-(r+1)} L(y)`. -/
theorem block_marginalFst_eq (r : ℕ) (y : Vec r) :
    marginalFst (blockRotDensity r) y = (2 * Real.sqrt 3)⁻¹ ^ (r + 1) * blockChordLen r y := by
  unfold marginalFst
  simp_rw [blockRotDensity_eq_ite]
  let c : ℝ := (2 * Real.sqrt 3)⁻¹ ^ (r + 1)
  have heq : ∀ t : Vec 1,
      (if t 0 ∈ Set.Icc (blockChordLo r y) (blockChordHi r y) then (2 * Real.sqrt 3)⁻¹ ^ (r + 1) else 0) =
      (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator (fun _ => c)
        ((MeasurableEquiv.funUnique (Fin 1) ℝ) t) := fun t => by
    change (if t 0 ∈ Set.Icc (blockChordLo r y) (blockChordHi r y) then c else 0) =
      (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator (fun _ => c) (t 0)
    by_cases h : t 0 ∈ Set.Icc (blockChordLo r y) (blockChordHi r y)
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), Set.indicator_of_mem h]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), Set.indicator_of_notMem h]
  simp_rw [heq]
  have hcomp_int : (∫ x : Vec 1,
      (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator (fun _ => c)
        ((MeasurableEquiv.funUnique (Fin 1) ℝ) x)) =
      ∫ s : ℝ, (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator (fun _ => c) s :=
    (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
      (fun s : ℝ => (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator (fun _ => c) s)
  rw [hcomp_int, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Icc, blockChordLen]
  rcases le_total (blockChordLo r y) (blockChordHi r y) with h | h
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr h), mul_comm]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), ENNReal.toReal_zero,
      max_eq_left (sub_nonpos.mpr h), mul_zero, zero_mul]

/-- The boundary `{y | blockChordLo r y = blockChordHi r y}` has Lebesgue measure zero. -/
private theorem volume_blockChordLo_eq_hi_zero (r : ℕ) :
    volume {y : Vec r | blockChordLo r y = blockChordHi r y} = 0 := by
  rcases r with _ | r'
  · have hempty : {y : Vec 0 | blockChordLo 0 y = blockChordHi 0 y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hsub := blockChordHi_sub_lo 0 y
      have h0 : rescaledRange (blockBaseVec 0 y) = 0 := by
        simp [rescaledRange, vecRange_zero]
      rw [h0, sub_zero, mul_one] at hsub
      have hpos : (0 : ℝ) < 2 * Real.sqrt (3 * ((0 + 1 : ℕ) : ℝ)) := by positivity
      linarith
    rw [hempty, measure_empty]
  · set r := r' + 1
    let off : Finset (Fin (r + 1) × Fin (r + 1)) := Finset.offDiag Finset.univ
    have hsub : {y : Vec r | blockChordLo r y = blockChordHi r y} ⊆
        ⋃ p ∈ off, {y : Vec r | blockBaseVec r y p.1 - blockBaseVec r y p.2 = 2 * Real.sqrt 3} := by
      intro y hy
      have hsub_eq := blockChordHi_sub_lo r y
      have h0 : blockChordHi r y - blockChordLo r y = 0 := sub_eq_zero.mpr hy.symm
      rw [h0] at hsub_eq
      have hpos : (0 : ℝ) < 2 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ)) := by positivity
      have hres : rescaledRange (blockBaseVec r y) = 1 := by
        have := (mul_eq_zero.mp hsub_eq.symm).resolve_left hpos.ne'
        linarith
      have hvr : vecRange (blockBaseVec r y) = 2 * Real.sqrt 3 := by
        unfold rescaledRange at hres
        have h3 : (2 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
        rwa [div_eq_one_iff_eq h3] at hres
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (blockBaseVec r y) Finset.univ_nonempty
      obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (blockBaseVec r y) Finset.univ_nonempty
      have hsup : Finset.univ.sup' Finset.univ_nonempty (blockBaseVec r y) = blockBaseVec r y i :=
        le_antisymm (Finset.sup'_le _ _ hi) (Finset.le_sup' _ (Finset.mem_univ i))
      have hinf : Finset.univ.inf' Finset.univ_nonempty (blockBaseVec r y) = blockBaseVec r y j :=
        le_antisymm (Finset.inf'_le _ (Finset.mem_univ j)) (Finset.le_inf' _ _ hj)
      have hdiff : blockBaseVec r y i - blockBaseVec r y j = 2 * Real.sqrt 3 := by
        unfold vecRange at hvr; rw [hsup, hinf] at hvr; exact hvr
      have hij : i ≠ j := by
        intro heq; subst heq; rw [sub_self] at hdiff
        have : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
        linarith
      exact Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, hdiff⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff off.countable_toSet).mpr fun p hp => ?_)
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    -- Show `{y | L y = 2√3}` is a translate of the kernel of a nonzero linear functional `L : Vec r →ₗ[ℝ] ℝ`
    let L : Vec r →ₗ[ℝ] ℝ :=
      { toFun := fun y => blockBaseVec r y p.1 - blockBaseVec r y p.2
        map_add' := fun y₁ y₂ => by
          have hc : coordJoin (y₁ + y₂) (0 : Vec 1) = coordJoin y₁ 0 + coordJoin y₂ 0 := by
            funext k; refine Fin.addCases (fun a => by simp [coordJoin]) (fun b => by simp [coordJoin]) k
          simp only [blockBaseVec, blockChordCoord, hc, Matrix.mulVec_add, Pi.add_apply]; ring
        map_smul' := fun c y => by
          have hc : coordJoin (c • y) (0 : Vec 1) = c • coordJoin y 0 := by
            funext k; refine Fin.addCases (fun a => by simp [coordJoin]) (fun b => by simp [coordJoin]) k
          simp only [blockBaseVec, blockChordCoord, hc, Matrix.mulVec_smul, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]; ring }
    -- Construct `y₀` with `L y₀ = 2`
    let w : Vec (r + 1) := Pi.single p.1 1 - Pi.single p.2 1
    let x : Vec (r + 1) := (blockDiagOrth r).mulVec w
    let y₀ : Vec r := (coordSplit r 1 x).1
    have hx_last : x (Fin.last r) = 0 := by
      have hdot : x (Fin.last r) = dot (Pi.single (Fin.last r) 1) x := by
        simp only [dot]
        rw [Finset.sum_eq_single (Fin.last r)]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdot, dot_comm, dot_mulVec_transpose, blockDiagOrth_transpose_mulVec_last]
      simp only [dot, unitDiag, w, Pi.sub_apply]
      have h1 : (∑ k : Fin (r + 1),
          ((Pi.single p.1 (1 : ℝ) : Vec (r + 1)) k - (Pi.single p.2 (1 : ℝ) : Vec (r + 1)) k) *
          (Real.sqrt ((r + 1 : ℕ) : ℝ))⁻¹) =
          ((∑ k : Fin (r + 1), (Pi.single p.1 (1 : ℝ) : Vec (r + 1)) k) -
            (∑ k : Fin (r + 1), (Pi.single p.2 (1 : ℝ) : Vec (r + 1)) k)) *
          (Real.sqrt ((r + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      rw [h1]
      simp
    have hx_join : coordJoin y₀ (0 : Vec 1) = x := by
      funext k
      refine Fin.addCases (fun a => ?_) (fun b => ?_) k
      · simp only [coordJoin, Fin.append_left, y₀]
        change x (finSumFinEquiv (Sum.inl a)) = x (Fin.castAdd 1 a)
        simp [finSumFinEquiv]
      · obtain rfl : b = 0 := Subsingleton.elim b 0
        have heq : Fin.natAdd r (0 : Fin 1) = Fin.last r := by ext; simp
        rw [coordJoin, Fin.append_right, heq, hx_last]; rfl
    have hLy₀ : L y₀ = 2 := by
      have hbase : blockBaseVec r y₀ = w := by
        unfold blockBaseVec blockChordCoord
        rw [hx_join]
        dsimp only [x]
        rw [Matrix.mulVec_mulVec, blockDiagOrth_isOrthogonal r, Matrix.one_mulVec]
      change blockBaseVec r y₀ p.1 - blockBaseVec r y₀ p.2 = 2
      rw [hbase]
      simp [w, Pi.single_eq_same, Pi.single_eq_of_ne hp_ne, Pi.single_eq_of_ne hp_ne.symm]
      norm_num
    have hker_ne : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have hmem : y₀ ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
      have : L y₀ = 0 := hmem
      linarith
    have hshift : {y : Vec r | L y = 2 * Real.sqrt 3} =
        (fun y : Vec r => y - Real.sqrt 3 • y₀) ⁻¹' (LinearMap.ker L : Set (Vec r)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        map_sub, map_smul, smul_eq_mul, hLy₀, sub_eq_zero]
      constructor <;> intro h <;> linarith
    have hker_zero : volume (LinearMap.ker L : Set (Vec r)) = 0 :=
      MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne
    change volume {y : Vec r | L y = 2 * Real.sqrt 3} = 0
    rw [hshift]
    have hmp : MeasurePreserving (fun y : Vec r => y + -(Real.sqrt 3 • y₀)) volume volume :=
      measurePreserving_add_right volume (-(Real.sqrt 3 • y₀))
    have hsub_eq : (fun y : Vec r => y - Real.sqrt 3 • y₀) =
        fun y : Vec r => y + -(Real.sqrt 3 • y₀) := by funext y; rw [sub_eq_add_neg]
    rw [hsub_eq, hmp.measure_preimage (LinearMap.ker L).isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet,
      hker_zero]

/-- Pointwise shadow profile formula for one rotated block (exact off the null boundary `lo = hi`). -/
theorem block_shadowProfile_eq_of_lt (r : ℕ) (y : Vec r) (h : blockChordLo r y < blockChordHi r y) :
    shadowProfile (blockRotDensity r) y = (2 * Real.sqrt 3)⁻¹ ^ (r + 1) := by
  unfold shadowProfile
  have hle : ∀ t : Vec 1, blockRotDensity r (y, t) ≤ (2 * Real.sqrt 3)⁻¹ ^ (r + 1) := fun t => by
    rw [blockRotDensity_eq_ite]; split_ifs
    · exact le_rfl
    · positivity
  have hbdd : BddAbove (Set.range fun t : Vec 1 => blockRotDensity r (y, t)) :=
    ⟨_, Set.forall_mem_range.mpr hle⟩
  apply le_antisymm (ciSup_le hle)
  have hval : blockRotDensity r (y, fun _ => blockChordLo r y) = (2 * Real.sqrt 3)⁻¹ ^ (r + 1) := by
    rw [blockRotDensity_eq_ite, ite_eq_left_iff.mpr (fun hn => absurd ⟨le_rfl, h.le⟩ hn)]
  rw [← hval]
  exact le_ciSup hbdd (fun _ => blockChordLo r y)

theorem block_shadowProfile_eq_of_gt (r : ℕ) (y : Vec r) (h : blockChordHi r y < blockChordLo r y) :
    shadowProfile (blockRotDensity r) y = 0 := by
  unfold shadowProfile
  have h0 : (fun t : Vec 1 => blockRotDensity r (y, t)) = fun _ => 0 := by
    funext t
    rw [blockRotDensity_eq_ite, ite_eq_right_iff.mpr]
    rintro ⟨h1, h2⟩; linarith
  rw [h0, ciSup_const]

theorem block_shadowProfile_eq_ae (r : ℕ) :
    (fun y : Vec r => shadowProfile (blockRotDensity r) y) =ᵐ[volume]
      fun y => if 0 < blockChordLen r y then (2 * Real.sqrt 3)⁻¹ ^ (r + 1) else 0 := by
  have hne : ∀ᵐ y : Vec r ∂volume, blockChordLo r y ≠ blockChordHi r y := by
    rw [ae_iff]
    simpa only [not_not] using volume_blockChordLo_eq_hi_zero r
  filter_upwards [hne] with y hy
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hpos : 0 < blockChordLen r y := by
      unfold blockChordLen; rw [max_eq_right (sub_nonneg.mpr hlt.le)]; linarith
    rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn), block_shadowProfile_eq_of_lt r y hlt]
  · have hzero : ¬ 0 < blockChordLen r y := by
      unfold blockChordLen; rw [max_eq_left (sub_nonpos.mpr hgt.le)]; exact lt_irrefl 0
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp hzero), block_shadowProfile_eq_of_gt r y hgt]

/-- **Master single-block change-of-variables bridge**:
For any measurable `φ : ℝ → ℝ≥0∞`,
`∫⁻ y, ∫⁻ t, f₁(y, t) * φ(rescaledRange(Qᵀ(y, t))) = ∫⁻ U in [0, 1]^{r+1}, φ(vecRange U)`. -/
theorem block_lintegral_range_eq (r : ℕ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ y : Vec r, ∫⁻ t : Vec 1,
      ENNReal.ofReal (blockRotDensity r (y, t)) *
        φ (rescaledRange (blockChordCoord r y t))) =
    ∫⁻ U in unitCube (r + 1), φ (vecRange U) := by
  have hcont_join : Continuous (fun p : Vec r × Vec 1 => coordJoin p.1 p.2) := by
    refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [coordJoin, Fin.append_left]; exact (continuous_apply a).comp continuous_fst
    · simp only [coordJoin, Fin.append_right]; exact (continuous_apply b).comp continuous_snd
  have hcont_coord : Continuous (fun p : Vec r × Vec 1 => blockChordCoord r p.1 p.2) :=
    (blockDiagOrth r).transpose.mulVecLin.continuous_of_finiteDimensional.comp hcont_join
  have hmeas_dens : Measurable (blockRotDensity r) := by
    have heq : blockRotDensity r =
        (isoCube (r + 1)).indicator (fun _ => (2 * Real.sqrt 3)⁻¹ ^ (r + 1)) ∘
          (fun p : Vec r × Vec 1 => blockChordCoord r p.1 p.2) := by
      funext ⟨y, t⟩; simp [blockRotDensity, rotateDensity, isoCubeDensity, blockChordCoord, Set.indicator]
    rw [heq]
    exact (measurable_const.indicator (isoCube_closed (r + 1)).measurableSet).comp hcont_coord.measurable
  have hmeas_int : Measurable (fun p : Vec r × Vec 1 =>
      ENNReal.ofReal (blockRotDensity r p) * φ (rescaledRange (blockChordCoord r p.1 p.2))) :=
    (ENNReal.measurable_ofReal.comp hmeas_dens).mul
      (hφ.comp (measurable_rescaledRange.comp hcont_coord.measurable))
  rw [← lintegral_prod _ hmeas_int.aemeasurable]
  -- Pull back along `coordSplit r 1`
  have hsplit := (LogConcaveEntropy278.split_preserving r 1).lintegral_comp_emb
    (LogConcaveEntropy278.split r 1).measurableEmbedding
    (fun p : Vec r × Vec 1 =>
      ENNReal.ofReal (blockRotDensity r p) * φ (rescaledRange (blockChordCoord r p.1 p.2)))
  rw [← hsplit]
  have hsimp : (fun x : Vec (r + 1) =>
      ENNReal.ofReal (blockRotDensity r (LogConcaveEntropy278.split r 1 x)) *
        φ (rescaledRange (blockChordCoord r (LogConcaveEntropy278.split r 1 x).1
          (LogConcaveEntropy278.split r 1 x).2))) =
      fun x : Vec (r + 1) =>
        ENNReal.ofReal (isoCubeDensity (r + 1) ((blockDiagOrth r).transpose.mulVec x)) *
          φ (rescaledRange ((blockDiagOrth r).transpose.mulVec x)) := by
    funext x
    change ENNReal.ofReal (blockRotDensity r (coordSplit r 1 x)) *
        φ (rescaledRange (blockChordCoord r (coordSplit r 1 x).1 (coordSplit r 1 x).2)) = _
    simp only [blockRotDensity, rotateDensity, blockChordCoord, coordJoin_coordSplit]
  rw [hsimp]
  -- Orthogonal change of variables `x ↦ Qᵀ x`
  let hQ := blockDiagOrth_isOrthogonal r
  let eQ : Vec (r + 1) ≃ᵐ Vec (r + 1) := LogConcaveEntropy278.Affine.inverse hQ.toLinearEquiv 0
  have heQ_apply : ∀ x : Vec (r + 1), eQ x = (blockDiagOrth r).transpose.mulVec x := fun x => by
    simp [eQ, LogConcaveEntropy278.Affine.inverse_apply, IsOrthogonalMatrix.toLinearEquiv]
  have heQ_mp : MeasurePreserving eQ volume volume := by
    refine ⟨eQ.measurable, ?_⟩
    rw [LogConcaveEntropy278.Affine.map_inverse_volume,
      ← LogConcaveEntropy278.Affine.mat_det, hQ.mat_toLinearEquiv, hQ.abs_det,
      ENNReal.ofReal_one, one_smul]
  have horth : (∫⁻ x : Vec (r + 1),
      ENNReal.ofReal (isoCubeDensity (r + 1) ((blockDiagOrth r).transpose.mulVec x)) *
        φ (rescaledRange ((blockDiagOrth r).transpose.mulVec x))) =
      ∫⁻ x : Vec (r + 1), ENNReal.ofReal (isoCubeDensity (r + 1) x) * φ (rescaledRange x) := by
    simp_rw [← heQ_apply]
    exact heQ_mp.lintegral_comp_emb eQ.measurableEmbedding
      (fun x : Vec (r + 1) => ENNReal.ofReal (isoCubeDensity (r + 1) x) * φ (rescaledRange x))
  rw [horth]
  -- Affine change of variables `x ↦ (x + √3) / (2√3)` from `isoCube (r + 1)` to `unitCube (r + 1)`
  let s : ℝ := 2 * Real.sqrt 3
  have hs_pos : 0 < s := by positivity
  let A : Vec (r + 1) ≃ₗ[ℝ] Vec (r + 1) :=
    { toFun := fun x => s • x
      invFun := fun x => s⁻¹ • x
      map_add' := fun x y => smul_add s x y
      map_smul' := fun c x => by simp [smul_comm s c]
      left_inv := fun x => by simp [hs_pos.ne']
      right_inv := fun x => by simp [hs_pos.ne'] }
  let b : Vec (r + 1) := fun _ => -Real.sqrt 3
  let eAff : Vec (r + 1) ≃ᵐ Vec (r + 1) := LogConcaveEntropy278.Affine.inverse A b
  have hA_det : |(A : Vec (r + 1) →ₗ[ℝ] Vec (r + 1)).det| = s ^ (r + 1) := by
    have hmat : LogConcaveEntropy278.Affine.mat A = Matrix.diagonal (fun _ : Fin (r + 1) => s) := by
      ext i j
      simp only [LogConcaveEntropy278.Affine.mat, LinearMap.toMatrix'_apply, A,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp [Pi.single_eq_same]
      · simp [h]
    rw [← LogConcaveEntropy278.Affine.mat_det, hmat, Matrix.det_diagonal, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, abs_of_pos (pow_pos hs_pos (r + 1))]
  have heAff_apply : ∀ x : Vec (r + 1),
      eAff x = fun i => (x i + Real.sqrt 3) / s := fun x => by
    funext i
    simp only [eAff, LogConcaveEntropy278.Affine.inverse_apply, A, b,
      LinearEquiv.coe_symm_mk, Pi.smul_apply, Pi.sub_apply, sub_neg_eq_add,
      smul_eq_mul, div_eq_inv_mul]
  have heAff_symm : ∀ U : Vec (r + 1),
      eAff.symm U = fun i => -Real.sqrt 3 + s * U i := fun U => by
    apply eAff.injective
    rw [eAff.apply_symm_apply]
    funext i
    rw [heAff_apply]
    field_simp [hs_pos.ne']
    ring
  have hmap_aff : Measure.map eAff volume = ENNReal.ofReal (s ^ (r + 1)) • volume := by
    rw [LogConcaveEntropy278.Affine.map_inverse_volume, hA_det]
  let G : Vec (r + 1) → ℝ≥0∞ := fun U =>
    (unitCube (r + 1)).indicator (fun U => ENNReal.ofReal (s⁻¹ ^ (r + 1)) * φ (vecRange U)) U
  have hG_meas : Measurable G :=
    (measurable_const.mul (hφ.comp measurable_vecRange)).indicator (unitCube_measurableSet (r + 1))
  have hcomp_aff : ∀ x : Vec (r + 1),
      ENNReal.ofReal (isoCubeDensity (r + 1) x) * φ (rescaledRange x) = G (eAff x) := fun x => by
    have hmem : x ∈ isoCube (r + 1) ↔ eAff x ∈ unitCube (r + 1) := by
      simp only [isoCube, unitCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, heAff_apply]
      refine forall_congr' fun i => ?_
      rw [le_div_iff₀ hs_pos, div_le_iff₀ hs_pos]
      dsimp only [s]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hrange : rescaledRange x = vecRange (eAff x) := by
      have hx : x = fun i => -Real.sqrt 3 + s * (eAff x) i := by
        rw [← heAff_symm, eAff.symm_apply_apply]
      conv_lhs => rw [hx]
      exact rescaledRange_affine_unitCube (eAff x)
    dsimp only [G, isoCubeDensity, Set.indicator]
    rw [hmem, hrange]
    split_ifs
    · rfl
    · simp
  simp_rw [hcomp_aff]
  rw [← lintegral_map hG_meas eAff.measurable, hmap_aff, lintegral_smul_measure]
  dsimp only [G]
  rw [lintegral_indicator (unitCube_measurableSet (r + 1)), smul_eq_mul,
    lintegral_const_mul _ (f := fun U => φ (vecRange U)) (hφ.comp measurable_vecRange), ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le (r + 1)),
    inv_pow, mul_inv_cancel₀ (pow_pos hs_pos (r + 1)).ne', ENNReal.ofReal_one, one_mul]

/-- **Single-block shadow integral**: `R₁ = √((r + 1) / 12)`. -/
theorem block_shadowIntegral (r : ℕ) :
    shadowIntegral (blockRotDensity r) = Real.sqrt (((r + 1 : ℕ) : ℝ) / 12) := by
  have hf_lc := blockRotDensity_logConcave r
  have hint : Integrable (shadowProfile (blockRotDensity r)) volume :=
    integrable_shadowProfile hf_lc
  have hnn : 0 ≤ᵐ[volume] shadowProfile (blockRotDensity r) := by
    filter_upwards [block_shadowProfile_eq_ae r] with y hy
    change 0 ≤ shadowProfile (blockRotDensity r) y
    rw [hy]
    split_ifs <;> positivity
  -- Compute `lintegral` via `block_lintegral_range_eq`
  have hlint : (∫⁻ y : Vec r, ENNReal.ofReal (shadowProfile (blockRotDensity r) y)) =
      ENNReal.ofReal (Real.sqrt (((r + 1 : ℕ) : ℝ) / 12)) := by
    have h_ae : (fun y : Vec r => ENNReal.ofReal (shadowProfile (blockRotDensity r) y)) =ᵐ[volume]
        fun y => ∫⁻ t : Vec 1, ENNReal.ofReal (blockRotDensity r (y, t)) *
          ENNReal.ofReal ((2 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ)) *
            (1 - rescaledRange (blockChordCoord r y t)))⁻¹) := by
      filter_upwards [block_shadowProfile_eq_ae r] with y hy
      rw [hy]
      simp_rw [rescaledRange_blockChordCoord, ← blockChordHi_sub_lo]
      by_cases hpos : 0 < blockChordLen r y
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn)]
        have hlen : blockChordHi r y - blockChordLo r y = blockChordLen r y := by
          unfold blockChordLen at hpos ⊢
          rcases le_total 0 (blockChordHi r y - blockChordLo r y) with h | h
          · rw [max_eq_right h]
          · rw [max_eq_left h] at hpos; exact absurd hpos (lt_irrefl 0)
        have hmeas_t : Measurable (fun t : Vec 1 => ENNReal.ofReal (blockRotDensity r (y, t))) := by
          have heq : (fun t : Vec 1 => blockRotDensity r (y, t)) =
              (fun t : Vec 1 => (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator
                (fun _ => (2 * Real.sqrt 3)⁻¹ ^ (r + 1)) (t 0)) := by
            funext t; rw [blockRotDensity_eq_ite]; simp [Set.indicator]
          exact ENNReal.measurable_ofReal.comp
            (heq ▸ (measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply 0))
        rw [hlen, lintegral_mul_const _ hmeas_t]
        have hmarg_lint : (∫⁻ t : Vec 1, ENNReal.ofReal (blockRotDensity r (y, t))) =
            ENNReal.ofReal ((2 * Real.sqrt 3)⁻¹ ^ (r + 1) * blockChordLen r y) := by
          have hint_t : Integrable (fun t : Vec 1 => blockRotDensity r (y, t)) volume := by
            have heq : (fun t : Vec 1 => blockRotDensity r (y, t)) =
                (fun s : ℝ => (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator
                  (fun _ => (2 * Real.sqrt 3)⁻¹ ^ (r + 1)) s) ∘
                  (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
              funext t; rw [blockRotDensity_eq_ite]; simp [MeasurableEquiv.funUnique, Set.indicator]
            rw [heq]
            refine (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_of_integrable ?_
            exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc
          have hnn_t : 0 ≤ᵐ[volume] fun t : Vec 1 => blockRotDensity r (y, t) :=
            .of_forall fun t => by
              change 0 ≤ blockRotDensity r (y, t); rw [blockRotDensity_eq_ite]; split_ifs <;> positivity
          rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t]
          exact congrArg ENNReal.ofReal (block_marginalFst_eq r y)
        rw [hmarg_lint, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hpos), ENNReal.ofReal_zero]
        have hlen0 : blockChordHi r y - blockChordLo r y ≤ 0 := by
          unfold blockChordLen at hpos
          by_contra hlt; push Not at hlt
          exact hpos (lt_of_lt_of_le hlt (le_max_right _ _))
        have hinv0 : ENNReal.ofReal (blockChordHi r y - blockChordLo r y)⁻¹ = 0 :=
          ENNReal.ofReal_of_nonpos (inv_nonpos.mpr hlen0)
        simp [hinv0]
    rw [lintegral_congr_ae h_ae]
    let C : ℝ := 2 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ))
    have hC_pos : 0 < C := by positivity
    rw [block_lintegral_range_eq r (φ := fun s => ENNReal.ofReal ((C * (1 - s))⁻¹))
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.sub measurable_id)).inv))]
    have hfactor : (∫⁻ U in unitCube (r + 1), ENNReal.ofReal ((C * (1 - vecRange U))⁻¹)) =
        ENNReal.ofReal C⁻¹ * ∫⁻ U in unitCube (r + 1), ENNReal.ofReal (1 - vecRange U)⁻¹ := by
      have hmeas_inv : Measurable (fun U : Vec (r + 1) => ENNReal.ofReal (1 - vecRange U)⁻¹) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_vecRange).inv)
      rw [← lintegral_const_mul _ hmeas_inv]
      refine setLIntegral_congr_fun (unitCube_measurableSet (r + 1)) fun U hU => ?_
      rw [mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le)]
    rw [hfactor, lintegral_unitCube_inv_one_sub_vecRange r,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le)]
    congr 1
    dsimp only [C]
    have h12 : Real.sqrt (((r + 1 : ℕ) : ℝ) / 12) =
        (2 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ)))⁻¹ * ((r + 1 : ℕ) : ℝ) := by
      have hm_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
      have hsq : Real.sqrt (3 * ((r + 1 : ℕ) : ℝ)) =
          Real.sqrt 3 * Real.sqrt ((r + 1 : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
      rw [hsq, Real.sqrt_div hm_pos.le,
        show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hmne : Real.sqrt ((r + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      field_simp [h3ne, hmne]
      rw [Real.sq_sqrt hm_pos.le]
    exact h12.symm
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [hlint] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (Real.sqrt_nonneg _)).mp h1

/-- **Expected conditional chord length in one block**: `𝔼[L] = 4√(3(r+1)) / (r + 2)`. -/
theorem block_expected_chordLen (r : ℕ) :
    (∫ y : Vec r, blockChordLen r y * marginalFst (blockRotDensity r) y) =
      4 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ)) / ((r + 2 : ℕ) : ℝ) := by
  let C : ℝ := 2 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ))
  have hC_pos : 0 < C := by positivity
  have hmeas_len : Measurable (blockChordLen r) := by
    have hcont_base : Continuous (blockBaseVec r) := by
      unfold blockBaseVec blockChordCoord
      have hj : Continuous (fun y : Vec r => coordJoin y (0 : Vec 1)) := by
        refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [coordJoin, Fin.append_left]; exact continuous_apply a
        · simp only [coordJoin, Fin.append_right]; exact continuous_const
      exact (blockDiagOrth r).transpose.mulVecLin.continuous_of_finiteDimensional.comp hj
    have hcont_len : Continuous (blockChordLen r) := by
      unfold blockChordLen
      simp_rw [blockChordHi_sub_lo]
      exact continuous_const.max (continuous_const.mul (continuous_const.sub
        ((continuous_vecRange.comp hcont_base).div_const _)))
    exact hcont_len.measurable
  have hmeas_marg : Measurable (marginalFst (blockRotDensity r)) := by
    have heq : marginalFst (blockRotDensity r) =
        fun y => (2 * Real.sqrt 3)⁻¹ ^ (r + 1) * blockChordLen r y :=
      funext (block_marginalFst_eq r)
    rw [heq]; exact measurable_const.mul hmeas_len
  have hnn : 0 ≤ᵐ[volume] fun y : Vec r => blockChordLen r y * marginalFst (blockRotDensity r) y :=
    .of_forall fun y => by
      change 0 ≤ blockChordLen r y * marginalFst (blockRotDensity r) y
      rw [block_marginalFst_eq]
      exact mul_nonneg (le_max_left 0 _) (mul_nonneg (by positivity) (le_max_left 0 _))
  have hlint : (∫⁻ y : Vec r, ENNReal.ofReal (blockChordLen r y * marginalFst (blockRotDensity r) y)) =
      ENNReal.ofReal (4 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ)) / ((r + 2 : ℕ) : ℝ)) := by
    have hinner : ∀ y : Vec r,
        ENNReal.ofReal (blockChordLen r y * marginalFst (blockRotDensity r) y) =
        ∫⁻ t : Vec 1, ENNReal.ofReal (blockRotDensity r (y, t)) *
          ENNReal.ofReal (C * (1 - rescaledRange (blockChordCoord r y t))) := fun y => by
      dsimp only [C]
      simp_rw [rescaledRange_blockChordCoord, ← blockChordHi_sub_lo]
      have hmeas_t : Measurable (fun t : Vec 1 => ENNReal.ofReal (blockRotDensity r (y, t))) := by
        have heq : (fun t : Vec 1 => blockRotDensity r (y, t)) =
            (fun t : Vec 1 => (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator
              (fun _ => (2 * Real.sqrt 3)⁻¹ ^ (r + 1)) (t 0)) := by
          funext t; rw [blockRotDensity_eq_ite]; simp [Set.indicator]
        exact ENNReal.measurable_ofReal.comp
          (heq ▸ (measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply 0))
      rw [lintegral_mul_const _ hmeas_t]
      have hmarg_lint : (∫⁻ t : Vec 1, ENNReal.ofReal (blockRotDensity r (y, t))) =
          ENNReal.ofReal (marginalFst (blockRotDensity r) y) := by
        have hint_t : Integrable (fun t : Vec 1 => blockRotDensity r (y, t)) volume := by
          have heq : (fun t : Vec 1 => blockRotDensity r (y, t)) =
              (fun s : ℝ => (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator
                (fun _ => (2 * Real.sqrt 3)⁻¹ ^ (r + 1)) s) ∘
                (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
            funext t; rw [blockRotDensity_eq_ite]; simp [MeasurableEquiv.funUnique, Set.indicator]
          rw [heq]
          refine (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_of_integrable ?_
          exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc
        have hnn_t : 0 ≤ᵐ[volume] fun t : Vec 1 => blockRotDensity r (y, t) :=
          .of_forall fun t => by
            change 0 ≤ blockRotDensity r (y, t); rw [blockRotDensity_eq_ite]; split_ifs <;> positivity
        exact (ofReal_integral_eq_lintegral_ofReal hint_t hnn_t).symm
      rw [hmarg_lint]
      rcases le_total 0 (blockChordHi r y - blockChordLo r y) with h | h
      · have hlen : blockChordLen r y = blockChordHi r y - blockChordLo r y := max_eq_right h
        have hmarg_nn : 0 ≤ marginalFst (blockRotDensity r) y := by
          rw [block_marginalFst_eq]; exact mul_nonneg (by positivity) (le_max_left 0 _)
        rw [hlen, ← ENNReal.ofReal_mul hmarg_nn, mul_comm]
      · have hlen : blockChordLen r y = 0 := max_eq_left h
        rw [hlen, zero_mul, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h, mul_zero]
    simp_rw [hinner]
    rw [block_lintegral_range_eq r (φ := fun s => ENNReal.ofReal (C * (1 - s)))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.sub measurable_id)))]
    have hfactor : (∫⁻ U in unitCube (r + 1), ENNReal.ofReal (C * (1 - vecRange U))) =
        ENNReal.ofReal C * ∫⁻ U in unitCube (r + 1), ENNReal.ofReal (1 - vecRange U) := by
      have hmeas_u : Measurable (fun U : Vec (r + 1) => ENNReal.ofReal (1 - vecRange U)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_vecRange)
      rw [← lintegral_const_mul _ hmeas_u]
      refine setLIntegral_congr_fun (unitCube_measurableSet (r + 1)) fun U _ => ?_
      rw [ENNReal.ofReal_mul hC_pos.le]
    have hcube_int : (∫⁻ U in unitCube (r + 1), ENNReal.ofReal (1 - vecRange U)) =
        ENNReal.ofReal (2 / ((r + 2 : ℕ) : ℝ)) := by
      have hcomp : IsCompact (unitCube (r + 1)) := isCompact_univ_pi fun _ => isCompact_Icc
      have hint_u : IntegrableOn (fun U : Vec (r + 1) => 1 - vecRange U) (unitCube (r + 1)) volume :=
        (continuous_const.sub continuous_vecRange).continuousOn.integrableOn_compact hcomp
      have hnn_u : 0 ≤ᵐ[volume.restrict (unitCube (r + 1))] fun U : Vec (r + 1) => 1 - vecRange U := by
        filter_upwards [ae_restrict_mem (unitCube_measurableSet (r + 1))] with U hU
        change 0 ≤ 1 - vecRange U; linarith [vecRange_le_one_of_mem_unitCube hU]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u, integral_unitCube_one_sub_vecRange]
    rw [hfactor, hcube_int, ← ENNReal.ofReal_mul hC_pos.le]
    congr 1; dsimp only [C]; ring
  have hint : Integrable (fun y : Vec r => blockChordLen r y * marginalFst (blockRotDensity r) y) volume := by
    refine ⟨(hmeas_len.mul hmeas_marg).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hlint]
    exact ENNReal.ofReal_lt_top
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [hlint] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (by positivity)).mp h1

/-- **Exact single-block marginal differential entropy**:
`h(Y₁) = (r+1) log(2√3) - log(2√(3(r+1))) + H_{r+1} - 1`. -/
theorem block_diffEntropy_marginalFst (r : ℕ) :
    diffEntropy (marginalFst (blockRotDensity r)) =
      ((r + 1 : ℕ) : ℝ) * Real.log (2 * Real.sqrt 3) -
        Real.log (2 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ))) +
        harmonic (r + 1) - 1 := by
  let g : Vec r → ℝ := marginalFst (blockRotDensity r)
  let c : ℝ := (2 * Real.sqrt 3)⁻¹ ^ (r + 1)
  let C : ℝ := 2 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c := by positivity
  have hC_pos : 0 < C := by positivity
  have hlaw : LogConcaveEntropy278.Law volume g := law_marginalFst (blockRotDensity_logConcave r)
  -- Define the nonnegative remainder `h y = g y * (-log (1 - rescaledRange (blockBaseVec r y)))`
  let h : Vec r → ℝ := fun y =>
    if 0 < blockChordLen r y then g y * (-Real.log (1 - rescaledRange (blockBaseVec r y))) else 0
  have hcont_base : Continuous (blockBaseVec r) := by
    unfold blockBaseVec blockChordCoord
    have hj : Continuous (fun y : Vec r => coordJoin y (0 : Vec 1)) := by
      refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [coordJoin, Fin.append_left]; exact continuous_apply a
      · simp only [coordJoin, Fin.append_right]; exact continuous_const
    exact (blockDiagOrth r).transpose.mulVecLin.continuous_of_finiteDimensional.comp hj
  have hcont_len : Continuous (blockChordLen r) := by
    unfold blockChordLen
    simp_rw [blockChordHi_sub_lo]
    exact continuous_const.max (continuous_const.mul (continuous_const.sub
      ((continuous_vecRange.comp hcont_base).div_const _)))
  have hmeas_g : Measurable g := by
    have heq : g = fun y => c * blockChordLen r y := funext (block_marginalFst_eq r)
    rw [heq]; exact measurable_const.mul hcont_len.measurable
  have hmeas_h : Measurable h := by
    refine Measurable.ite (measurableSet_lt measurable_const hcont_len.measurable) ?_ measurable_const
    exact hmeas_g.mul ((Real.measurable_log.comp
      (measurable_const.sub (measurable_rescaledRange.comp hcont_base.measurable))).neg)
  have h_nonneg : ∀ y : Vec r, 0 ≤ h y := fun y => by
    dsimp only [h]
    split_ifs with hpos
    · have hlt1 : rescaledRange (blockBaseVec r y) < 1 := by
        have hlen : 0 < blockChordHi r y - blockChordLo r y := by
          unfold blockChordLen at hpos
          by_contra hle; push Not at hle
          rw [max_eq_left hle] at hpos; exact lt_irrefl 0 hpos
        rw [blockChordHi_sub_lo] at hlen
        have := (mul_pos_iff_of_pos_left hC_pos).mp hlen
        linarith
      have hge0 : 0 ≤ rescaledRange (blockBaseVec r y) :=
        div_nonneg (vecRange_nonneg _) (by positivity)
      exact mul_nonneg (hlaw.nonneg y)
        (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith)))
    · exact le_rfl
  -- Pointwise decomposition: `g y * log (g y) = g y * (log c + log C) - h y`
  have hdecomp : ∀ y : Vec r, g y * Real.log (g y) = g y * (Real.log c + Real.log C) - h y := fun y => by
    dsimp only [h]
    by_cases hpos : 0 < blockChordLen r y
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn)]
      have hlen : blockChordLen r y = C * (1 - rescaledRange (blockBaseVec r y)) := by
        unfold blockChordLen at hpos ⊢
        rcases le_total 0 (blockChordHi r y - blockChordLo r y) with hle | hle
        · rw [max_eq_right hle, blockChordHi_sub_lo]
        · rw [max_eq_left hle] at hpos; exact absurd hpos (lt_irrefl 0)
      have h1r : 0 < 1 - rescaledRange (blockBaseVec r y) := by
        have : 0 < C * (1 - rescaledRange (blockBaseVec r y)) := hlen ▸ hpos
        exact (mul_pos_iff_of_pos_left hC_pos).mp this
      have hgy : g y = c * (C * (1 - rescaledRange (blockBaseVec r y))) := by
        dsimp only [g, c]; rw [block_marginalFst_eq, hlen]
      conv_lhs => rw [hgy]
      rw [Real.log_mul hc_pos.ne' (mul_pos hC_pos h1r).ne',
        Real.log_mul hC_pos.ne' h1r.ne', ← hgy]
      ring
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hpos)]
      have hlen0 : blockChordLen r y = 0 := le_antisymm (not_lt.mp hpos) (le_max_left 0 _)
      have hgy0 : g y = 0 := by dsimp only [g]; rw [block_marginalFst_eq, hlen0, mul_zero]
      simp [hgy0]
  -- Compute `∫⁻ y, ENNReal.ofReal (h y) = ENNReal.ofReal (harmonic (r + 1) - 1)`
  have hlint_h : (∫⁻ y : Vec r, ENNReal.ofReal (h y)) = ENNReal.ofReal (harmonic (r + 1) - 1) := by
    have hinner : ∀ y : Vec r,
        ENNReal.ofReal (h y) =
        ∫⁻ t : Vec 1, ENNReal.ofReal (blockRotDensity r (y, t)) *
          ENNReal.ofReal (-Real.log (1 - rescaledRange (blockChordCoord r y t))) := fun y => by
      simp_rw [rescaledRange_blockChordCoord]
      have hmeas_t : Measurable (fun t : Vec 1 => ENNReal.ofReal (blockRotDensity r (y, t))) := by
        have heq : (fun t : Vec 1 => blockRotDensity r (y, t)) =
            (fun t : Vec 1 => (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator
              (fun _ => (2 * Real.sqrt 3)⁻¹ ^ (r + 1)) (t 0)) := by
          funext t; rw [blockRotDensity_eq_ite]; simp [Set.indicator]
        exact ENNReal.measurable_ofReal.comp
          (heq ▸ (measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply 0))
      rw [lintegral_mul_const _ hmeas_t]
      have hmarg_lint : (∫⁻ t : Vec 1, ENNReal.ofReal (blockRotDensity r (y, t))) =
          ENNReal.ofReal (g y) := by
        have hint_t : Integrable (fun t : Vec 1 => blockRotDensity r (y, t)) volume := by
          have heq : (fun t : Vec 1 => blockRotDensity r (y, t)) =
              (fun s : ℝ => (Set.Icc (blockChordLo r y) (blockChordHi r y)).indicator
                (fun _ => (2 * Real.sqrt 3)⁻¹ ^ (r + 1)) s) ∘
                (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
            funext t; rw [blockRotDensity_eq_ite]; simp [MeasurableEquiv.funUnique, Set.indicator]
          rw [heq]
          refine (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_of_integrable ?_
          exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc
        have hnn_t : 0 ≤ᵐ[volume] fun t : Vec 1 => blockRotDensity r (y, t) :=
          .of_forall fun t => by
            change 0 ≤ blockRotDensity r (y, t); rw [blockRotDensity_eq_ite]; split_ifs <;> positivity
        exact (ofReal_integral_eq_lintegral_ofReal hint_t hnn_t).symm
      rw [hmarg_lint]
      dsimp only [h]
      by_cases hpos : 0 < blockChordLen r y
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn), ENNReal.ofReal_mul (hlaw.nonneg y)]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hpos)]
        have hlen0 : blockChordLen r y = 0 := le_antisymm (not_lt.mp hpos) (le_max_left 0 _)
        have hgy0 : g y = 0 := by dsimp only [g]; rw [block_marginalFst_eq, hlen0, mul_zero]
        simp [hgy0]
    simp_rw [hinner]
    rw [block_lintegral_range_eq r (φ := fun s => ENNReal.ofReal (-Real.log (1 - s)))
      (ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg)),
      lintegral_unitCube_neg_log_one_sub_vecRange r]
  have hint_h : Integrable h volume := by
    refine ⟨hmeas_h.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall h_nonneg), hlint_h]
    exact ENNReal.ofReal_lt_top
  have hint_h_eq : (∫ y : Vec r, h y) = harmonic (r + 1) - 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_h (.of_forall h_nonneg)
    rw [hlint_h] at h1
    have hhr : 0 ≤ harmonic (r + 1) - 1 := by
      have : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
      have h1_le : (1 : ℝ) ≤ harmonic (r + 1) := by
        calc (1 : ℝ) = ((0 + 1 : ℕ) : ℝ)⁻¹ := by norm_num
          _ ≤ ∑ j ∈ Finset.range (r + 1), ((j + 1 : ℕ) : ℝ)⁻¹ :=
              Finset.single_le_sum (f := fun j => ((j + 1 : ℕ) : ℝ)⁻¹)
                (fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _)) this
      linarith
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg h_nonneg) hhr).mp h1
  -- Assemble `diffEntropy g = -∫ g * log g`
  change -∫ y : Vec r, g y * Real.log (g y) = _
  simp_rw [hdecomp]
  rw [integral_sub (hlaw.integrable.mul_const _) hint_h, integral_mul_const, hlaw.mass, one_mul,
    hint_h_eq]
  have hlogc : Real.log c = -(((r + 1 : ℕ) : ℝ) * Real.log (2 * Real.sqrt 3)) := by
    dsimp only [c]; rw [Real.log_pow, Real.log_inv]; ring
  rw [hlogc]
  dsimp only [C]
  ring

/-- Exact single-block Gaussian deficit difference. -/
theorem block_gaussDeficit_sub (r : ℕ) :
    gaussDeficit (blockRotDensity r ∘ coordSplit r 1) -
      gaussDeficit (marginalFst (blockRotDensity r)) =
      (1 / 2 : ℝ) * Real.log ((r + 1 : ℕ) : ℝ) +
        (Real.log (2 * Real.pi * Real.exp 1) / 2 - Real.log (2 * Real.sqrt 3) - 1 +
          (harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ))) := by
  have hjoint : diffEntropy (blockRotDensity r ∘ coordSplit r 1) =
      ((r + 1 : ℕ) : ℝ) * Real.log (2 * Real.sqrt 3) := by
    rw [blockRotDensity_comp_coordSplit,
      (blockDiagOrth_isOrthogonal r).rotateDensity_diffEntropy (isoCubeDensity_logConcave (r + 1)),
      isoCubeDensity_diffEntropy]
  have hmarg := block_diffEntropy_marginalFst r
  have hlog_prod : Real.log (2 * Real.sqrt (3 * ((r + 1 : ℕ) : ℝ))) =
      Real.log (2 * Real.sqrt 3) + (1 / 2 : ℝ) * Real.log ((r + 1 : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), ← mul_assoc,
      Real.log_mul (by positivity) (Real.sqrt_pos.mpr hm_pos).ne', Real.log_sqrt hm_pos.le]
    ring
  simp only [gaussDeficit, LogConcaveEntropy278.deficit, LogConcaveEntropy278.gaussianEntropy,
    hjoint, hmarg, hlog_prod]
  push_cast
  ring

/-! ## Section 5: Multi-block assembly (`k` disjoint blocks of size `r + 1`) and Proposition 5.3 -/

/-- Explicit bijection `Fin (k * r + k) ≃ Fin k × Fin (r + 1)` grouping the `d = k * r` transverse
coordinates and `k` diagonal coordinates into `k` disjoint blocks of size `r + 1`. -/
def blockEquiv (k r : ℕ) : Fin (k * r + k) ≃ Fin k × Fin (r + 1) where
  toFun p :=
    Fin.addCases
      (fun a => ((finProdFinEquiv.symm a).1, (finProdFinEquiv.symm a).2.castSucc))
      (fun b => (b, Fin.last r))
      p
  invFun q :=
    Fin.lastCases
      (Fin.natAdd (k * r) q.1)
      (fun j => Fin.castAdd k (finProdFinEquiv (q.1, j)))
      q.2
  left_inv p := by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) p
    · simp only [Fin.addCases_left, Fin.lastCases_castSucc, Prod.mk.eta, Equiv.apply_symm_apply]
    · simp only [Fin.addCases_right, Fin.lastCases_last]
  right_inv q := by
    rcases q with ⟨b, i⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last, Fin.addCases_right]
    · simp only [Fin.lastCases_castSucc, Fin.addCases_left, Equiv.symm_apply_apply]

/-- Block-diagonal orthogonal matrix on `ℝ^{k*r + k}` acting as `blockDiagOrth r` on each of the
`k` disjoint `(r + 1)`-blocks. -/
def multiBlockOrth (k r : ℕ) : Matrix (Fin (k * r + k)) (Fin (k * r + k)) ℝ :=
  Matrix.of fun p q =>
    let ep := blockEquiv k r p
    let eq := blockEquiv k r q
    if ep.1 = eq.1 then blockDiagOrth r ep.2 eq.2 else 0

theorem multiBlockOrth_isOrthogonal (k r : ℕ) : IsOrthogonalMatrix (multiBlockOrth k r) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, multiBlockOrth, Matrix.of_apply,
    Matrix.one_apply]
  rw [← (blockEquiv k r).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  set ep := blockEquiv k r p
  set eq := blockEquiv k r q
  by_cases hb : ep.1 = eq.1
  · have hinner : ∀ b : Fin k,
        (∑ i : Fin (r + 1),
          (if b = ep.1 then blockDiagOrth r i ep.2 else 0) *
          (if b = eq.1 then blockDiagOrth r i eq.2 else 0)) =
        if b = ep.1 then (if ep.2 = eq.2 then 1 else 0) else 0 := fun b => by
      by_cases hbe : b = ep.1
      · simp only [hbe, hb, ↓reduceIte]
        have horth := congrFun (congrFun (blockDiagOrth_isOrthogonal r) ep.2) eq.2
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using horth
      · simp [hbe]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ ep.1]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hpq : p = q
    · subst hpq; simp [ep, eq]
    · have hne : ep.2 ≠ eq.2 := by
        intro h2
        exact hpq ((blockEquiv k r).injective (Prod.ext hb h2))
      simp [hpq, hne]
  · have h0 : ∀ b : Fin k,
        (∑ i : Fin (r + 1),
          (if b = ep.1 then blockDiagOrth r i ep.2 else 0) *
          (if b = eq.1 then blockDiagOrth r i eq.2 else 0)) = 0 := fun b => by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : b = ep.1
      · simp [h1, hb]
      · simp [h1]
    simp_rw [h0, Finset.sum_const_zero]
    have hpq : p ≠ q := fun h => hb (congrArg (fun x => (blockEquiv k r x).1) h)
    simp [hpq]

/-- Extract the `b`-th transverse block `y_b ∈ Vec r` from `y ∈ Vec (k * r)`. -/
def blockSliceFst {k r : ℕ} (y : Vec (k * r)) (b : Fin k) : Vec r :=
  fun j => y (finProdFinEquiv (b, j))

/-- Measure-preserving equivalence `Vec (k * r) ≃ᵐ (Fin k → Vec r)` splitting `y` into `k` blocks. -/
def blockSplitFstEquiv (k r : ℕ) : Vec (k * r) ≃ᵐ (Fin k → Vec r) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (k * r) => ℝ) finProdFinEquiv).symm.trans
    (MeasurableEquiv.curry (Fin k) (Fin r) ℝ)

theorem blockSplitFstEquiv_apply {k r : ℕ} (y : Vec (k * r)) (b : Fin k) :
    blockSplitFstEquiv k r y b = blockSliceFst y b := rfl

theorem blockSplitFstEquiv_measurePreserving (k r : ℕ) :
    MeasurePreserving (blockSplitFstEquiv k r) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (k * r) => ℝ) finProdFinEquiv).symm
      volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (k * r) => ℝ) finProdFinEquiv).symm _
  have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin k) (Fin r) ℝ) volume volume := by
    have hsymm : MeasurePreserving (MeasurableEquiv.curry (Fin k) (Fin r) ℝ).symm volume volume := by
      refine ⟨(MeasurableEquiv.curry (Fin k) (Fin r) ℝ).symm.measurable, ?_⟩
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply (MeasurableEquiv.curry (Fin k) (Fin r) ℝ).symm.measurable
        (MeasurableSet.univ_pi hs)]
      have hpre : (MeasurableEquiv.curry (Fin k) (Fin r) ℝ).symm ⁻¹' (Set.univ.pi s) =
          Set.univ.pi (fun b : Fin k => Set.univ.pi (fun j : Fin r => s (b, j))) := by
        ext Y
        simp [MeasurableEquiv.curry, Set.mem_pi]
      rw [hpre, MeasureTheory.volume_pi_pi]
      have hinner : ∀ b : Fin k,
          volume (Set.univ.pi (fun j : Fin r => s (b, j))) = ∏ j : Fin r, volume (s (b, j)) :=
        fun b => MeasureTheory.volume_pi_pi _
      simp_rw [hinner]
      exact (Fintype.prod_prod_type (fun p : Fin k × Fin r => volume (s p))).symm
    exact hsymm.symm _
  exact h2.comp h1

/-- Multi-block rotated cube density on `Vec (k * r) × Vec k`. -/
def multiBlockDensity (k r : ℕ) : Vec (k * r) × Vec k → ℝ :=
  fun z => rotateDensity (multiBlockOrth k r) (isoCubeDensity (k * r + k)) (coordJoin z.1 z.2)

/-- **Pointwise factorization of the `k`-block rotated cube density** into `k` independent
single-block densities! -/
theorem multiBlockDensity_eq_prod (k r : ℕ) (y : Vec (k * r)) (z : Vec k) :
    multiBlockDensity k r (y, z) =
      ∏ b : Fin k, blockRotDensity r (blockSliceFst y b, fun _ => z b) := by
  have hmul : ∀ q : Fin (k * r + k),
      (multiBlockOrth k r).transpose.mulVec (coordJoin y z) q =
        blockChordCoord r (blockSliceFst y (blockEquiv k r q).1)
          (fun _ => z (blockEquiv k r q).1) (blockEquiv k r q).2 := fun q => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, multiBlockOrth, Matrix.of_apply,
      blockChordCoord]
    rw [← (blockEquiv k r).symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    set b := (blockEquiv k r q).1
    set j := (blockEquiv k r q).2
    have hsum : ∀ b' : Fin k,
        (∑ i : Fin (r + 1),
          (if b' = b then blockDiagOrth r i j else 0) *
            coordJoin y z ((blockEquiv k r).symm (b', i))) =
        if b' = b then
          ∑ i : Fin (r + 1), blockDiagOrth r i j * coordJoin (blockSliceFst y b) (fun _ => z b) i
        else 0 := fun b' => by
      by_cases hbb' : b' = b
      · subst hbb'
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        refine Fin.lastCases ?_ (fun a => ?_) i
        · have heq : Fin.natAdd r (0 : Fin 1) = Fin.last r := by ext; simp
          simp only [blockEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_last, coordJoin,
            Fin.append_right]
          rw [← heq, Fin.append_right]
        · have heq : Fin.castAdd 1 a = a.castSucc := by ext; simp
          simp only [blockEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, coordJoin,
            Fin.append_left]
          rw [← heq, Fin.append_left]
          rfl
      · simp [hbb']
    simp_rw [hsum]
    rw [Finset.sum_ite_eq' Finset.univ b]
    simp
  have hmem : (multiBlockOrth k r).transpose.mulVec (coordJoin y z) ∈ isoCube (k * r + k) ↔
      ∀ b : Fin k, blockChordCoord r (blockSliceFst y b) (fun _ => z b) ∈ isoCube (r + 1) := by
    simp only [isoCube, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h b i
      have := h ((blockEquiv k r).symm (b, i))
      rw [hmul, Equiv.apply_symm_apply] at this
      exact this
    · intro h q
      rw [hmul]
      exact h (blockEquiv k r q).1 (blockEquiv k r q).2
  unfold multiBlockDensity rotateDensity isoCubeDensity
  by_cases h : (multiBlockOrth k r).transpose.mulVec (coordJoin y z) ∈ isoCube (k * r + k)
  · simp only [h, ↓reduceIte]
    have hall := hmem.mp h
    have hprod : (∏ b : Fin k, blockRotDensity r (blockSliceFst y b, fun _ => z b)) =
        ∏ _b : Fin k, (2 * Real.sqrt 3)⁻¹ ^ (r + 1) :=
      Finset.prod_congr rfl fun b _ => by
        have hb : (blockDiagOrth r).transpose.mulVec (coordJoin (blockSliceFst y b) (fun _ => z b)) ∈
            isoCube (r + 1) := hall b
        unfold blockRotDensity rotateDensity isoCubeDensity
        simp only [hb, ↓reduceIte]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (r + 1) k]
    rfl
  · simp only [h, ↓reduceIte]
    have hex : ∃ b : Fin k, blockChordCoord r (blockSliceFst y b) (fun _ => z b) ∉ isoCube (r + 1) := by
      by_contra hall; push Not at hall
      exact h (hmem.mpr hall)
    obtain ⟨b, hb⟩ := hex
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    have hb' : (blockDiagOrth r).transpose.mulVec (coordJoin (blockSliceFst y b) (fun _ => z b)) ∉
        isoCube (r + 1) := hb
    unfold blockRotDensity rotateDensity isoCubeDensity
    simp only [hb', ↓reduceIte]

/-- **Multi-block shadow profile factorization**. -/
theorem multiBlock_shadowProfile_eq_prod (k r : ℕ) (y : Vec (k * r)) :
    shadowProfile (multiBlockDensity k r) y =
      ∏ b : Fin k, shadowProfile (blockRotDensity r) (blockSliceFst y b) := by
  unfold shadowProfile
  simp_rw [multiBlockDensity_eq_prod]
  let c : ℝ := (2 * Real.sqrt 3)⁻¹ ^ (r + 1)
  have hfactor_sup : ∀ b : Fin k,
      (⨆ t : Vec 1, blockRotDensity r (blockSliceFst y b, t)) =
        if blockChordLo r (blockSliceFst y b) ≤ blockChordHi r (blockSliceFst y b) then c else 0 := fun b => by
    by_cases hle : blockChordLo r (blockSliceFst y b) ≤ blockChordHi r (blockSliceFst y b)
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hle hn)]
      have hub : ∀ t : Vec 1, blockRotDensity r (blockSliceFst y b, t) ≤ c := fun t => by
        rw [blockRotDensity_eq_ite]; split_ifs
        · exact le_rfl
        · positivity
      apply le_antisymm (ciSup_le hub)
      have hval : blockRotDensity r (blockSliceFst y b, fun _ => blockChordLo r (blockSliceFst y b)) = c := by
        rw [blockRotDensity_eq_ite, ite_eq_left_iff.mpr (fun hn => absurd ⟨le_rfl, hle⟩ hn)]
      rw [← hval]
      exact le_ciSup ⟨c, Set.forall_mem_range.mpr hub⟩ _
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hle)]
      exact block_shadowProfile_eq_of_gt r (blockSliceFst y b) (lt_of_not_ge hle)
  simp_rw [hfactor_sup]
  by_cases hall : ∀ b : Fin k, blockChordLo r (blockSliceFst y b) ≤ blockChordHi r (blockSliceFst y b)
  · have hrhs : (∏ b : Fin k, if blockChordLo r (blockSliceFst y b) ≤ blockChordHi r (blockSliceFst y b) then c else 0) =
        c ^ k := by
      simp [hall, Finset.prod_const]
    rw [hrhs]
    have hprod_le_pow : ∀ (s : Finset (Fin k)) (a : Fin k → ℝ),
        (∀ b ∈ s, 0 ≤ a b) → (∀ b ∈ s, a b ≤ c) → ∏ b ∈ s, a b ≤ c ^ s.card := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _ _ _; simp
      | cons b s hb ih =>
        intro a ha0 hac
        rw [Finset.prod_cons, Finset.card_cons, pow_succ']
        exact mul_le_mul (hac b (Finset.mem_cons_self b s))
          (ih a (fun x hx => ha0 x (Finset.mem_cons_of_mem hx))
            (fun x hx => hac x (Finset.mem_cons_of_mem hx)))
          (Finset.prod_nonneg fun x hx => ha0 x (Finset.mem_cons_of_mem hx))
          (by positivity)
    have hub : ∀ z : Vec k, (∏ b : Fin k, blockRotDensity r (blockSliceFst y b, fun _ => z b)) ≤ c ^ k := fun z => by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        hprod_le_pow Finset.univ (fun b => blockRotDensity r (blockSliceFst y b, fun _ => z b))
          (fun b _ => by rw [blockRotDensity_eq_ite]; split_ifs <;> positivity)
          (fun b _ => by rw [blockRotDensity_eq_ite]; split_ifs; exact le_rfl; positivity)
    apply le_antisymm (ciSup_le hub)
    let z₀ : Vec k := fun b => blockChordLo r (blockSliceFst y b)
    have hval : (∏ b : Fin k, blockRotDensity r (blockSliceFst y b, fun _ => z₀ b)) = c ^ k := by
      have h1 : ∀ b : Fin k, blockRotDensity r (blockSliceFst y b, fun _ => z₀ b) = c := fun b => by
        rw [blockRotDensity_eq_ite, ite_eq_left_iff.mpr (fun hn => absurd ⟨le_rfl, hall b⟩ hn)]
      simp [h1]
    rw [← hval]
    exact le_ciSup ⟨c ^ k, Set.forall_mem_range.mpr hub⟩ z₀
  · push Not at hall
    obtain ⟨b₀, hb₀⟩ := hall
    have hrhs : (∏ b : Fin k, if blockChordLo r (blockSliceFst y b) ≤ blockChordHi r (blockSliceFst y b) then c else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [not_le.mpr hb₀])
    rw [hrhs]
    have h0 : ∀ z : Vec k, (∏ b : Fin k, blockRotDensity r (blockSliceFst y b, fun _ => z b)) = 0 := fun z =>
      Finset.prod_eq_zero (Finset.mem_univ b₀) (by
        rw [blockRotDensity_eq_ite, ite_eq_right_iff.mpr]
        rintro ⟨h1, h2⟩; linarith)
    simp [h0]

/-- **Multi-block shadow integral**: `R_k = (√((r + 1) / 12))^k`. -/
theorem multiBlock_shadowIntegral (k r : ℕ) :
    shadowIntegral (multiBlockDensity k r) = (Real.sqrt (((r + 1 : ℕ) : ℝ) / 12)) ^ k := by
  unfold shadowIntegral
  simp_rw [multiBlock_shadowProfile_eq_prod]
  have hcomp : ∀ y : Vec (k * r),
      (∏ b : Fin k, shadowProfile (blockRotDensity r) (blockSliceFst y b)) =
      (fun Y : Fin k → Vec r => ∏ b : Fin k, shadowProfile (blockRotDensity r) (Y b))
        (blockSplitFstEquiv k r y) := fun _ => rfl
  simp_rw [hcomp]
  rw [(blockSplitFstEquiv_measurePreserving k r).integral_comp'
      (fun Y : Fin k → Vec r => ∏ b : Fin k, shadowProfile (blockRotDensity r) (Y b))]
  change (∫ Y : Fin k → Vec r, ∏ b : Fin k, shadowProfile (blockRotDensity r) (Y b)
      ∂Measure.pi (fun _ => volume)) = _
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin k) => shadowProfile (blockRotDensity r))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact block_shadowIntegral r

/-- **Multi-block marginal density factorization**. -/
theorem multiBlock_marginalFst_eq_prod (k r : ℕ) (y : Vec (k * r)) :
    marginalFst (multiBlockDensity k r) y =
      ∏ b : Fin k, marginalFst (blockRotDensity r) (blockSliceFst y b) := by
  unfold marginalFst
  simp_rw [multiBlockDensity_eq_prod]
  change (∫ z : Fin k → ℝ, ∏ b : Fin k, blockRotDensity r (blockSliceFst y b, fun _ => z b)
      ∂Measure.pi (fun _ => volume)) = _
  rw [integral_fintype_prod_eq_prod
    (f := fun (b : Fin k) (s : ℝ) => blockRotDensity r (blockSliceFst y b, fun _ => s))]
  refine Finset.prod_congr rfl fun b _ => ?_
  have hfun : (fun t : Vec 1 => blockRotDensity r (blockSliceFst y b, t)) =
      fun t : Vec 1 =>
        (fun s : ℝ => blockRotDensity r (blockSliceFst y b, fun _ => s))
          ((MeasurableEquiv.funUnique (Fin 1) ℝ) t) := by
    funext t; congr 2; funext i; rw [Subsingleton.elim i 0]; rfl
  rw [show (∫ t : Vec 1, blockRotDensity r (blockSliceFst y b, t)) =
      ∫ t : Vec 1, (fun s : ℝ => blockRotDensity r (blockSliceFst y b, fun _ => s))
        ((MeasurableEquiv.funUnique (Fin 1) ℝ) t) from congrArg (integral volume) hfun]
  exact ((volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
      (fun s : ℝ => blockRotDensity r (blockSliceFst y b, fun _ => s))).symm

/-- Differential entropy of a `k`-fold i.i.d. product density equals `k` times the single-factor entropy. -/
theorem diffEntropy_pi_prod {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {k : ℕ} {g : α → ℝ} (hg : LogConcaveEntropy278.Law μ g) :
    LogConcaveEntropy278.entropy (Measure.pi fun _ : Fin k => μ) (fun Y => ∏ b : Fin k, g (Y b)) =
      (k : ℝ) * LogConcaveEntropy278.entropy μ g := by
  have hpoint : ∀ Y : Fin k → α,
      (∏ b : Fin k, g (Y b)) * Real.log (∏ b : Fin k, g (Y b)) =
        ∑ b : Fin k, ∏ b' : Fin k, if b' = b then g (Y b') * Real.log (g (Y b')) else g (Y b') := by
    intro Y
    by_cases hzero : ∃ b₀ : Fin k, g (Y b₀) = 0
    · obtain ⟨b₀, hb₀⟩ := hzero
      have hlhs : (∏ b : Fin k, g (Y b)) = 0 := Finset.prod_eq_zero (Finset.mem_univ b₀) hb₀
      rw [hlhs, zero_mul]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ b₀) ?_
      split_ifs <;> simp [hb₀]
    · push Not at hzero
      rw [Real.log_prod (fun b _ => hzero b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun b' => g (Y b')) (Finset.mem_univ b),
        ← Finset.mul_prod_erase Finset.univ
          (fun b' => if b' = b then g (Y b') * Real.log (g (Y b')) else g (Y b'))
          (Finset.mem_univ b)]
      simp only [↓reduceIte]
      have hrest : (∏ b' ∈ Finset.univ.erase b,
          if b' = b then g (Y b') * Real.log (g (Y b')) else g (Y b')) =
          ∏ b' ∈ Finset.univ.erase b, g (Y b') :=
        Finset.prod_congr rfl fun b' hb' => ite_eq_right_iff.mpr fun hp => absurd hp (Finset.mem_erase.mp hb').1
      rw [hrest]; ring
  unfold LogConcaveEntropy278.entropy
  simp_rw [hpoint]
  have hint_term : ∀ b : Fin k,
      Integrable (fun Y : Fin k → α =>
        ∏ b' : Fin k, if b' = b then g (Y b') * Real.log (g (Y b')) else g (Y b'))
        (Measure.pi fun _ : Fin k => μ) := fun b => by
    refine Integrable.fintype_prod
      (f := fun (b' : Fin k) (x : α) => if b' = b then g x * Real.log (g x) else g x) fun b' => ?_
    by_cases h : b' = b
    · simp only [h, ↓reduceIte]; exact hg.logInt
    · simp only [h, ↓reduceIte]; exact hg.integrable
  rw [integral_finsetSum Finset.univ (fun b _ => hint_term b)]
  have hval : ∀ b : Fin k,
      (∫ Y : Fin k → α,
        ∏ b' : Fin k, if b' = b then g (Y b') * Real.log (g (Y b')) else g (Y b')
        ∂Measure.pi fun _ : Fin k => μ) =
      ∫ x : α, g x * Real.log (g x) ∂μ := fun b => by
    rw [integral_fintype_prod_eq_prod
      (f := fun (b' : Fin k) (x : α) => if b' = b then g x * Real.log (g x) else g x)]
    rw [Finset.prod_eq_single b]
    · simp
    · intro b' _ hne; simp [hne, hg.mass]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Multi-block marginal differential entropy**: `h(Y) = k * h(Y₁)`. -/
theorem multiBlock_diffEntropy_marginalFst (k r : ℕ) :
    diffEntropy (marginalFst (multiBlockDensity k r)) =
      (k : ℝ) * diffEntropy (marginalFst (blockRotDensity r)) := by
  unfold diffEntropy
  have hcomp : marginalFst (multiBlockDensity k r) =
      (fun Y : Fin k → Vec r => ∏ b : Fin k, marginalFst (blockRotDensity r) (Y b)) ∘
        blockSplitFstEquiv k r := funext (multiBlock_marginalFst_eq_prod k r)
  have hent_eq : LogConcaveEntropy278.entropy volume (marginalFst (multiBlockDensity k r)) =
      LogConcaveEntropy278.entropy (Measure.pi fun _ : Fin k => volume)
        (fun Y : Fin k → Vec r => ∏ b : Fin k, marginalFst (blockRotDensity r) (Y b)) := by
    unfold LogConcaveEntropy278.entropy
    congr 1
    rw [hcomp]
    exact (blockSplitFstEquiv_measurePreserving k r).integral_comp'
      (fun Y : Fin k → Vec r => (∏ b : Fin k, marginalFst (blockRotDensity r) (Y b)) *
        Real.log (∏ b : Fin k, marginalFst (blockRotDensity r) (Y b)))
  rw [hent_eq]
  exact diffEntropy_pi_prod (law_marginalFst (blockRotDensity_logConcave r))

/-- **Multi-block Gaussian deficit difference**: exact `k`-fold scaling. -/
theorem multiBlock_gaussDeficit_sub (k r : ℕ) :
    gaussDeficit (multiBlockDensity k r ∘ coordSplit (k * r) k) -
      gaussDeficit (marginalFst (multiBlockDensity k r)) =
      (k : ℝ) * (gaussDeficit (blockRotDensity r ∘ coordSplit r 1) -
        gaussDeficit (marginalFst (blockRotDensity r))) := by
  have hcomp : multiBlockDensity k r ∘ coordSplit (k * r) k =
      rotateDensity (multiBlockOrth k r) (isoCubeDensity (k * r + k)) := by
    funext x; simp only [Function.comp_apply, multiBlockDensity, coordJoin_coordSplit]
  have hjoint_k : diffEntropy (multiBlockDensity k r ∘ coordSplit (k * r) k) =
      ((k * r + k : ℕ) : ℝ) * Real.log (2 * Real.sqrt 3) := by
    rw [hcomp,
      (multiBlockOrth_isOrthogonal k r).rotateDensity_diffEntropy (isoCubeDensity_logConcave _),
      isoCubeDensity_diffEntropy]
  have hjoint_1 : diffEntropy (blockRotDensity r ∘ coordSplit r 1) =
      ((r + 1 : ℕ) : ℝ) * Real.log (2 * Real.sqrt 3) := by
    rw [blockRotDensity_comp_coordSplit,
      (blockDiagOrth_isOrthogonal r).rotateDensity_diffEntropy (isoCubeDensity_logConcave _),
      isoCubeDensity_diffEntropy]
  simp only [gaussDeficit, LogConcaveEntropy278.deficit, LogConcaveEntropy278.gaussianEntropy,
    hjoint_k, hjoint_1, multiBlock_diffEntropy_marginalFst]
  push_cast
  ring

/-- **Proposition 5.3 (`prop:cube`)**, proved with ZERO external inputs! -/
theorem prop_5_3_proved :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k m : ℕ), 1 ≤ k → 1 ≤ m →
        let d := k * (m - 1)
        ∃ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q ∧
          let f : Vec d × Vec k → ℝ :=
            fun z => rotateDensity Q (isoCubeDensity (d + k)) (coordJoin z.1 z.2)
          shadowIntegral f = (Real.sqrt ((m : ℝ) / 12)) ^ k ∧
          |(gaussDeficit (f ∘ coordSplit d k) - gaussDeficit (marginalFst f)) -
              (k : ℝ) / 2 * Real.log (m : ℝ)| ≤ C * (k : ℝ) := by
  let c₀ : ℝ := Real.log (2 * Real.pi * Real.exp 1) / 2 - Real.log (2 * Real.sqrt 3) - 1
  refine ⟨|c₀| + 1, by positivity, fun k m hk hm => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  -- Now `m = r + 1` and `m - 1 = r` definitionally!
  refine ⟨multiBlockOrth k r, multiBlockOrth_isOrthogonal k r, ?_, ?_⟩
  · exact multiBlock_shadowIntegral k r
  · change |(gaussDeficit (multiBlockDensity k r ∘ coordSplit (k * r) k) -
        gaussDeficit (marginalFst (multiBlockDensity k r))) -
        (k : ℝ) / 2 * Real.log ((r + 1 : ℕ) : ℝ)| ≤ (|c₀| + 1) * (k : ℝ)
    rw [multiBlock_gaussDeficit_sub k r, block_gaussDeficit_sub r]
    have hfactor :
        (k : ℝ) * ((1 / 2 : ℝ) * Real.log ((r + 1 : ℕ) : ℝ) +
          (c₀ + (harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ)))) -
        (k : ℝ) / 2 * Real.log ((r + 1 : ℕ) : ℝ) =
        (k : ℝ) * (c₀ + (harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ))) := by ring
    change |(k : ℝ) * ((1 / 2 : ℝ) * Real.log ((r + 1 : ℕ) : ℝ) +
        (c₀ + (harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ)))) -
      (k : ℝ) / 2 * Real.log ((r + 1 : ℕ) : ℝ)| ≤ _
    rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hhar0 : 0 ≤ harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ) :=
      harmonic_sub_log_nonneg (Nat.succ_pos r)
    have hhar1 : harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ) ≤ 1 :=
      harmonic_sub_log_le_one (Nat.succ_pos r)
    have habs : |c₀ + (harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ))| ≤ |c₀| + 1 := by
      calc |c₀ + (harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ))|
          ≤ |c₀| + |harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ)| := abs_add_le _ _
        _ = |c₀| + (harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ)) := by rw [abs_of_nonneg hhar0]
        _ ≤ |c₀| + 1 := by linarith
    calc (k : ℝ) * |c₀ + (harmonic (r + 1) - Real.log ((r + 1 : ℕ) : ℝ))|
        ≤ (k : ℝ) * (|c₀| + 1) := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg k)
      _ = (|c₀| + 1) * (k : ℝ) := mul_comm _ _

end ProjectionLoss

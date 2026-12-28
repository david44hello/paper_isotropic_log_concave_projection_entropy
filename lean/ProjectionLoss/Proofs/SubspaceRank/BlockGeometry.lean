-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.SubspaceRank.LinearAlg

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Classical

namespace ProjectionLoss.SubspaceRank

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have heq : (fun x => (insert a s).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (s.sup' hne (fun i => f i x)) := by
        funext x; exact Finset.sup'_insert hne (f := fun i => f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hne fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have heq : (fun x => (insert a s).inf' hs (fun i => f i x)) =
          fun x => min (f a x) (s.inf' hne (fun i => f i x)) := by
        funext x; exact Finset.inf'_insert hne (f := fun i => f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hne fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ## Rotated cube blocks in `(y, z) ∈ Vec m' × ℝ` coordinates (`m = m' + 1`) -/

/-- Unit diagonal vector `(1/√(m'+1), ..., 1/√(m'+1))` in `Vec (m' + 1)`. -/
def diagVec (m' : ℕ) : Vec (m' + 1) :=
  fun _ => (Real.sqrt ((m' + 1 : ℕ) : ℝ))⁻¹

theorem euclidNorm_diagVec (m' : ℕ) : euclidNorm (diagVec m') = 1 := by
  simp only [euclidNorm, euclidNormSq, diagVec, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg (m' + 1)), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ (show ((m' + 1 : ℕ) : ℝ) ≠ 0 by positivity), Real.sqrt_one]

/-- Chosen orthogonal matrix `R_m` sending `diagVec m'` to the last basis vector `e_{m'}`. -/
def rotMat (m' : ℕ) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ :=
  (exists_orth_last_row (diagVec m') (euclidNorm_diagVec m')).choose

theorem rotMat_orth (m' : ℕ) : IsOrthogonalMatrix (rotMat m') :=
  (exists_orth_last_row (diagVec m') (euclidNorm_diagVec m')).choose_spec.1

theorem rotMat_last_row (m' : ℕ) :
    (rotMat m').transpose.mulVec (Pi.single ⟨m', by omega⟩ 1) = diagVec m' :=
  (exists_orth_last_row (diagVec m') (euclidNorm_diagVec m')).choose_spec.2

theorem rotMat_mulVec_diagVec (m' : ℕ) :
    (rotMat m').mulVec (diagVec m') = Pi.single ⟨m', by omega⟩ 1 := by
  have h := congrArg (rotMat m').mulVec (rotMat_last_row m')
  rw [Matrix.mulVec_mulVec, (rotMat_orth m').mul_transpose, Matrix.one_mulVec] at h
  exact h.symm

/-- Coordinate map `Vec (m' + 1) → Vec m' × ℝ` splitting perpendicular and diagonal parts. -/
def toYZ (m' : ℕ) (x : Vec (m' + 1)) : Vec m' × ℝ :=
  ((coordSplit m' 1 ((rotMat m').mulVec x)).1, (coordSplit m' 1 ((rotMat m').mulVec x)).2 0)

/-- Inverse coordinate map `Vec m' × ℝ → Vec (m' + 1)`. -/
def fromYZ (m' : ℕ) (y : Vec m') (z : ℝ) : Vec (m' + 1) :=
  (rotMat m').transpose.mulVec (coordJoin y (fun _ => z))

theorem fromYZ_toYZ (m' : ℕ) (x : Vec (m' + 1)) :
    fromYZ m' (toYZ m' x).1 (toYZ m' x).2 = x := by
  simp only [fromYZ, toYZ]
  have hfun : (fun _ : Fin 1 => (coordSplit m' 1 ((rotMat m').mulVec x)).2 0) =
      (coordSplit m' 1 ((rotMat m').mulVec x)).2 := by funext i; fin_cases i; rfl
  rw [hfun, coordJoin_coordSplit, Matrix.mulVec_mulVec, rotMat_orth m', Matrix.one_mulVec]

theorem toYZ_fromYZ (m' : ℕ) (y : Vec m') (z : ℝ) :
    toYZ m' (fromYZ m' y z) = (y, z) := by
  simp only [toYZ, fromYZ, Matrix.mulVec_mulVec, (rotMat_orth m').mul_transpose,
    Matrix.one_mulVec, coordSplit_coordJoin]

theorem toYZ_snd_eq_dot (m' : ℕ) (x : Vec (m' + 1)) :
    (toYZ m' x).2 = dot x (diagVec m') := by
  have h1 : (toYZ m' x).2 = dot ((rotMat m').mulVec x) (Pi.single ⟨m', by omega⟩ 1) := by
    simp only [dot, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, toYZ]
    change ((rotMat m').mulVec x) (finSumFinEquiv (Sum.inr (0 : Fin 1))) =
      ((rotMat m').mulVec x) ⟨m', by omega⟩
    apply congrArg ((rotMat m').mulVec x); ext; simp [finSumFinEquiv]
  rw [h1, dot_mulVec_transpose, rotMat_last_row]

theorem fromYZ_eq (m' : ℕ) (y : Vec m') (z : ℝ) :
    fromYZ m' y z = fromYZ m' y 0 + z • diagVec m' := by
  have hjoin : coordJoin y (fun _ : Fin 1 => z) =
      coordJoin y (fun _ : Fin 1 => (0 : ℝ)) + z • Pi.single ⟨m', by omega⟩ 1 := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [coordJoin, Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      have hne : (Fin.castAdd 1 a : Fin (m' + 1)) ≠ ⟨m', by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · fin_cases b
      simp only [coordJoin, Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        zero_add, Pi.single_apply]
      have heq : Fin.natAdd m' (0 : Fin 1) = ⟨m', by omega⟩ := by ext; simp
      simp [heq]
  rw [fromYZ, hjoin, Matrix.mulVec_add, Matrix.mulVec_smul, rotMat_last_row]; rfl

theorem fromYZ_neg (m' : ℕ) (y : Vec m') (z : ℝ) :
    fromYZ m' (-y) (-z) = -(fromYZ m' y z) := by
  have hjoin : coordJoin (-y) (fun _ : Fin 1 => -z) = -(coordJoin y (fun _ : Fin 1 => z)) := by
    funext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      simp [coordJoin, Fin.append_left, Fin.append_right]
  rw [fromYZ, hjoin, Matrix.mulVec_neg]; rfl

theorem fromYZ_linear_y (m' : ℕ) (y₁ y₂ : Vec m') (a b : ℝ) :
    fromYZ m' (a • y₁ + b • y₂) 0 = a • fromYZ m' y₁ 0 + b • fromYZ m' y₂ 0 := by
  have hjoin : coordJoin (a • y₁ + b • y₂) (fun _ : Fin 1 => (0 : ℝ)) =
      a • coordJoin y₁ (fun _ : Fin 1 => (0 : ℝ)) + b • coordJoin y₂ (fun _ : Fin 1 => (0 : ℝ)) := by
    funext i; refine Fin.addCases (fun c => ?_) (fun c => ?_) i <;>
      simp [coordJoin, Fin.append_left, Fin.append_right]
  rw [fromYZ, hjoin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl

theorem continuous_toYZ (m' : ℕ) : Continuous (toYZ m') := by
  have h1 : Continuous (rotMat m').mulVec := (rotMat m').mulVecLin.continuous_of_finiteDimensional
  have h2 : Continuous (coordSplit m' 1) :=
    (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  exact (continuous_fst.comp (h2.comp h1)).prodMk
    ((continuous_apply (0 : Fin 1)).comp (continuous_snd.comp (h2.comp h1)))

theorem continuous_fromYZ (m' : ℕ) : Continuous (fun p : Vec m' × ℝ => fromYZ m' p.1 p.2) := by
  have h1 : Continuous (rotMat m').transpose.mulVec :=
    (rotMat m').transpose.mulVecLin.continuous_of_finiteDimensional
  have hjoin : Continuous (fun p : Vec m' × ℝ => coordJoin p.1 (fun _ : Fin 1 => p.2)) := by
    refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [coordJoin, Fin.append_left]; exact (continuous_apply a).comp continuous_fst
    · simp only [coordJoin, Fin.append_right]; exact continuous_snd
  exact h1.comp hjoin

theorem measurePreserving_toYZ (m' : ℕ) :
    MeasurePreserving (toYZ m') volume (volume.prod volume) := by
  have h1 := (LogConcaveEntropy278.split_preserving m' 1).comp (orth_measurePreserving (rotMat_orth m'))
  have h2 : MeasurePreserving (Prod.map id (MeasurableEquiv.funUnique (Fin 1) ℝ))
      ((volume : Measure (Vec m')).prod volume) ((volume : Measure (Vec m')).prod volume) :=
    MeasurePreserving.prod (MeasurePreserving.id (volume : Measure (Vec m')))
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  exact h2.comp h1

/-- Measurable equivalence `toYZEquiv m' : Vec (m' + 1) ≃ᵐ Vec m' × ℝ`. -/
def toYZEquiv (m' : ℕ) : Vec (m' + 1) ≃ᵐ Vec m' × ℝ where
  toFun := toYZ m'
  invFun := fun p => fromYZ m' p.1 p.2
  left_inv := fromYZ_toYZ m'
  right_inv := fun ⟨y, z⟩ => toYZ_fromYZ m' y z
  measurable_toFun := (continuous_toYZ m').measurable
  measurable_invFun := (continuous_fromYZ m').measurable

theorem measurePreserving_toYZEquiv (m' : ℕ) :
    MeasurePreserving (toYZEquiv m') volume volume :=
  measurePreserving_toYZ m'

theorem measurePreserving_fromYZ (m' : ℕ) :
    MeasurePreserving (fun p : Vec m' × ℝ => fromYZ m' p.1 p.2) (volume.prod volume) volume :=
  (measurePreserving_toYZ m').symm (toYZEquiv m')

/-! ## The cube `[-1, 1]^n` and chord endpoints -/

/-- The cube `[-1, 1]^n`. -/
def unitCube (n : ℕ) : Set (Vec n) :=
  Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1

theorem unitCube_volume (n : ℕ) : volume (unitCube n) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
  rw [unitCube, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem unitCube_volume_real (n : ℕ) : volume.real (unitCube n) = (2 : ℝ) ^ n := by
  rw [Measure.real, unitCube_volume, ENNReal.toReal_ofReal (by positivity)]

theorem unitCube_compact (n : ℕ) : IsCompact (unitCube n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem unitCube_convex (n : ℕ) : Convex ℝ (unitCube n) :=
  convex_pi fun _ _ => convex_Icc _ _

/-- Uncut chord left endpoint `l_0(y)` of `[-1, 1]^{m'+1}` along `diagVec m'`. -/
def chordL0 (m' : ℕ) (y : Vec m') : ℝ :=
  Real.sqrt ((m' + 1 : ℕ) : ℝ) *
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m' + 1) => -1 - fromYZ m' y 0 i)

/-- Uncut chord right endpoint `r_0(y)` of `[-1, 1]^{m'+1}` along `diagVec m'`. -/
def chordR0 (m' : ℕ) (y : Vec m') : ℝ :=
  Real.sqrt ((m' + 1 : ℕ) : ℝ) *
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m' + 1) => 1 - fromYZ m' y 0 i)

/-- Uncut chord length `L_0(y) = r_0(y) - l_0(y)`. -/
def chordLen0 (m' : ℕ) (y : Vec m') : ℝ :=
  chordR0 m' y - chordL0 m' y

/-- Cut chord endpoints (`|z| ≤ 4`): `l(y) = max (l_0 y) (-4)`, `r(y) = min (r_0 y) 4`. -/
def chordL (m' : ℕ) (y : Vec m') : ℝ := max (chordL0 m' y) (-4)
def chordR (m' : ℕ) (y : Vec m') : ℝ := min (chordR0 m' y) 4
def chordLen (m' : ℕ) (y : Vec m') : ℝ := chordR m' y - chordL m' y

theorem fromYZ_mem_unitCube_iff (m' : ℕ) (y : Vec m') (z : ℝ) :
    fromYZ m' y z ∈ unitCube (m' + 1) ↔ chordL0 m' y ≤ z ∧ z ≤ chordR0 m' y := by
  have hsq_pos : 0 < Real.sqrt ((m' + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [fromYZ_eq, unitCube]
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, diagVec, chordL0, chordR0]
  constructor
  · intro h
    constructor
    · rw [← le_div_iff₀' hsq_pos, Finset.sup'_le_iff]
      intro i _
      have hi := (h i).1
      rw [← div_eq_mul_inv] at hi; linarith
    · rw [← div_le_iff₀' hsq_pos, Finset.le_inf'_iff]
      intro i _
      have hi := (h i).2
      rw [← div_eq_mul_inv] at hi; linarith
  · rintro ⟨hl, hr⟩ i
    have hli : Real.sqrt ((m' + 1 : ℕ) : ℝ) * (-1 - fromYZ m' y 0 i) ≤ z :=
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => -1 - fromYZ m' y 0 j) (Finset.mem_univ i))
        hsq_pos.le).trans hl
    have hri : z ≤ Real.sqrt ((m' + 1 : ℕ) : ℝ) * (1 - fromYZ m' y 0 i) :=
      hr.trans (mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun j => 1 - fromYZ m' y 0 j) (Finset.mem_univ i)) hsq_pos.le)
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hli (inv_pos.mpr hsq_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul] at h1
      linarith
    · have h2 := mul_le_mul_of_nonneg_left hri (inv_pos.mpr hsq_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul] at h2
      linarith

theorem fromYZ_mem_cutCube_iff (m' : ℕ) (y : Vec m') (z : ℝ) :
    (fromYZ m' y z ∈ unitCube (m' + 1) ∧ |z| ≤ 4) ↔ chordL m' y ≤ z ∧ z ≤ chordR m' y := by
  rw [fromYZ_mem_unitCube_iff, abs_le, chordL, chordR, max_le_iff, le_min_iff]
  tauto

theorem chordL0_neg (m' : ℕ) (y : Vec m') : chordL0 m' (-y) = -chordR0 m' y := by
  simp only [chordL0, chordR0]
  have hneg : fromYZ m' (-y) 0 = -(fromYZ m' y 0) := by
    simpa only [neg_zero] using fromYZ_neg m' y 0
  rw [hneg, ← mul_neg]
  congr 1
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    have h := Finset.inf'_le (fun j => 1 - fromYZ m' y 0 j) (Finset.mem_univ i)
    simp only [Pi.neg_apply]; linarith
  · rw [neg_le, Finset.le_inf'_iff]
    intro i _
    have h : -1 - (-(fromYZ m' y 0)) i ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j => -1 - (-(fromYZ m' y 0)) j) :=
      Finset.le_sup' (fun j => -1 - (-(fromYZ m' y 0)) j) (Finset.mem_univ i)
    have h' : -1 + fromYZ m' y 0 i ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j => -1 - (-(fromYZ m' y 0)) j) := by
      have : (-(fromYZ m' y 0)) i = -(fromYZ m' y 0 i) := rfl
      rw [this] at h; linarith
    linarith

theorem chordR0_neg (m' : ℕ) (y : Vec m') : chordR0 m' (-y) = -chordL0 m' y := by
  have := chordL0_neg m' (-y)
  rw [neg_neg] at this; linarith

theorem chordL_neg (m' : ℕ) (y : Vec m') : chordL m' (-y) = -chordR m' y := by
  simp only [chordL, chordR, chordL0_neg]
  rcases le_total (chordR0 m' y) 4 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

theorem chordR_neg (m' : ℕ) (y : Vec m') : chordR m' (-y) = -chordL m' y := by
  have := chordL_neg m' (-y); rw [neg_neg] at this; linarith

theorem chordLen_neg (m' : ℕ) (y : Vec m') : chordLen m' (-y) = chordLen m' y := by
  simp only [chordLen, chordL_neg, chordR_neg]; ring

theorem chordL_continuous (m' : ℕ) : Continuous (chordL m') := by
  have hfrom : Continuous (fun y : Vec m' => fromYZ m' y 0) :=
    (continuous_fromYZ m').comp (continuous_id.prodMk continuous_const)
  have hL0 : Continuous (chordL0 m') :=
    continuous_const.mul (continuous_finset_sup' Finset.univ_nonempty fun i _ =>
      continuous_const.sub ((continuous_apply i).comp hfrom))
  exact hL0.max continuous_const

theorem chordR_continuous (m' : ℕ) : Continuous (chordR m') := by
  have hfrom : Continuous (fun y : Vec m' => fromYZ m' y 0) :=
    (continuous_fromYZ m').comp (continuous_id.prodMk continuous_const)
  have hR0 : Continuous (chordR0 m') :=
    continuous_const.mul (continuous_finset_inf' Finset.univ_nonempty fun i _ =>
      continuous_const.sub ((continuous_apply i).comp hfrom))
  exact hR0.min continuous_const

theorem chordLen_continuous (m' : ℕ) : Continuous (chordLen m') :=
  (chordR_continuous m').sub (chordL_continuous m')

theorem chordL_convex (m' : ℕ) : ConvexOn ℝ Set.univ (chordL m') := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab => ?_⟩
  simp only [chordL, smul_eq_mul, max_le_iff]
  constructor
  · have hL0 : chordL0 m' (a • y₁ + b • y₂) ≤ a * chordL0 m' y₁ + b * chordL0 m' y₂ := by
      simp only [chordL0]
      have hsq : 0 ≤ Real.sqrt ((m' + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
      have hrhs : a * (Real.sqrt ((m' + 1 : ℕ) : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty (fun i => -1 - fromYZ m' y₁ 0 i)) +
          b * (Real.sqrt ((m' + 1 : ℕ) : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty (fun i => -1 - fromYZ m' y₂ 0 i)) =
          Real.sqrt ((m' + 1 : ℕ) : ℝ) *
            (a * Finset.univ.sup' Finset.univ_nonempty (fun i => -1 - fromYZ m' y₁ 0 i) +
             b * Finset.univ.sup' Finset.univ_nonempty (fun i => -1 - fromYZ m' y₂ 0 i)) := by ring
      rw [hrhs]
      refine mul_le_mul_of_nonneg_left ?_ hsq
      rw [Finset.sup'_le_iff]
      intro i _
      rw [fromYZ_linear_y, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 := Finset.le_sup' (fun j => -1 - fromYZ m' y₁ 0 j) (Finset.mem_univ i)
      have h2 := Finset.le_sup' (fun j => -1 - fromYZ m' y₂ 0 j) (Finset.mem_univ i)
      nlinarith
    have hm1 := le_max_left (chordL0 m' y₁) (-4)
    have hm2 := le_max_left (chordL0 m' y₂) (-4)
    nlinarith
  · have hm1 := le_max_right (chordL0 m' y₁) (-4)
    have hm2 := le_max_right (chordL0 m' y₂) (-4)
    nlinarith

theorem chordR_concave (m' : ℕ) : ConcaveOn ℝ Set.univ (chordR m') := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab => ?_⟩
  have h := (chordL_convex m').2 (Set.mem_univ (-y₁)) (Set.mem_univ (-y₂)) ha hb hab
  simp only [smul_eq_mul, smul_neg, ← neg_add, chordL_neg] at h
  change a * chordR m' y₁ + b * chordR m' y₂ ≤ chordR m' (a • y₁ + b • y₂)
  linarith

theorem chordLen_concave (m' : ℕ) : ConcaveOn ℝ Set.univ (chordLen m') := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab => ?_⟩
  have hR := (chordR_concave m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
  have hL := (chordL_convex m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
  simp only [smul_eq_mul] at hR hL ⊢
  unfold chordLen; linarith

/-- Uncut chord length equals `√m * (2 - (max x_i - min x_i))` for any `x = fromYZ m' y z`. -/
theorem chordLen0_eq_range (m' : ℕ) (x : Vec (m' + 1)) :
    chordLen0 m' (toYZ m' x).1 =
      Real.sqrt ((m' + 1 : ℕ) : ℝ) *
        (2 - (Finset.univ.sup' Finset.univ_nonempty x -
              Finset.univ.inf' Finset.univ_nonempty x)) := by
  set y := (toYZ m' x).1
  set z := (toYZ m' x).2
  have hx : x = fromYZ m' y 0 + z • diagVec m' := by
    rw [← fromYZ_eq, fromYZ_toYZ]
  set c := z * (Real.sqrt ((m' + 1 : ℕ) : ℝ))⁻¹
  have hxi : ∀ i : Fin (m' + 1), x i = fromYZ m' y 0 i + c := fun i => by
    rw [hx]; rfl
  have hsup : Finset.univ.sup' Finset.univ_nonempty x =
      Finset.univ.sup' Finset.univ_nonempty (fromYZ m' y 0) + c := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _; rw [hxi i]
      have := Finset.le_sup' (fromYZ m' y 0) (Finset.mem_univ i); linarith
    · rw [← le_sub_iff_add_le, Finset.sup'_le_iff]
      intro i _; have h := Finset.le_sup' x (Finset.mem_univ i); rw [hxi i] at h; linarith
  have hinf : Finset.univ.inf' Finset.univ_nonempty x =
      Finset.univ.inf' Finset.univ_nonempty (fromYZ m' y 0) + c := by
    apply le_antisymm
    · rw [← sub_le_iff_le_add, Finset.le_inf'_iff]
      intro i _; have h := Finset.inf'_le x (Finset.mem_univ i); rw [hxi i] at h; linarith
    · rw [Finset.le_inf'_iff]
      intro i _; rw [hxi i]
      have := Finset.inf'_le (fromYZ m' y 0) (Finset.mem_univ i); linarith
  have hinf_1 : Finset.univ.inf' Finset.univ_nonempty (fun i => 1 - fromYZ m' y 0 i) =
      1 - Finset.univ.sup' Finset.univ_nonempty (fromYZ m' y 0) := by
    apply le_antisymm
    · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, Finset.sup'_le_iff]
      intro i _; have := Finset.inf'_le (fun j => 1 - fromYZ m' y 0 j) (Finset.mem_univ i); linarith
    · rw [Finset.le_inf'_iff]
      intro i _; have := Finset.le_sup' (fromYZ m' y 0) (Finset.mem_univ i); linarith
  have hsup_neg1 : Finset.univ.sup' Finset.univ_nonempty (fun i => -1 - fromYZ m' y 0 i) =
      -1 - Finset.univ.inf' Finset.univ_nonempty (fromYZ m' y 0) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _; have := Finset.inf'_le (fromYZ m' y 0) (Finset.mem_univ i); linarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', Finset.le_inf'_iff]
      intro i _; have := Finset.le_sup' (fun j => -1 - fromYZ m' y 0 j) (Finset.mem_univ i); linarith
  rw [chordLen0, chordR0, chordL0, hinf_1, hsup_neg1, hsup, hinf]
  ring

/-! ## The cut block body `K_a` and base `B_a` -/

/-- Base set `B_a = {y ∈ Vec m' | 2 a ≤ L(y)}`. -/
def blockBase (m' : ℕ) (a : ℝ) : Set (Vec m') :=
  {y | 2 * a ≤ chordLen m' y}

/-- Block body `K_a = {(y, z) | y ∈ B_a ∧ l(y) ≤ z ≤ r(y)}`. -/
def blockBody (m' : ℕ) (a : ℝ) : Set (Vec m' × ℝ) :=
  {p | p.1 ∈ blockBase m' a ∧ chordL m' p.1 ≤ p.2 ∧ p.2 ≤ chordR m' p.1}

theorem blockBody_sub_toYZ_cube (m' : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    blockBody m' a ⊆ toYZ m' '' unitCube (m' + 1) := by
  rintro ⟨y, z⟩ ⟨_, hzl, hzr⟩
  have hmem : fromYZ m' y z ∈ unitCube (m' + 1) :=
    ((fromYZ_mem_cutCube_iff m' y z).mpr ⟨hzl, hzr⟩).1
  exact ⟨fromYZ m' y z, hmem, toYZ_fromYZ m' y z⟩

theorem blockBody_compact (m' : ℕ) {a : ℝ} (ha : 0 ≤ a) : IsCompact (blockBody m' a) := by
  have hclosed : IsClosed (blockBody m' a) :=
    ((isClosed_le continuous_const ((chordLen_continuous m').comp continuous_fst)).inter
      ((isClosed_le ((chordL_continuous m').comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd ((chordR_continuous m').comp continuous_fst))))
  exact ((unitCube_compact (m' + 1)).image (continuous_toYZ m')).of_isClosed_subset hclosed
    (blockBody_sub_toYZ_cube m' ha)

theorem blockBase_compact (m' : ℕ) {a : ℝ} (ha : 0 ≤ a) : IsCompact (blockBase m' a) := by
  have heq : blockBase m' a = Prod.fst '' blockBody m' a := by
    ext y
    simp only [Set.mem_image, blockBody, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · intro hy
      have hlr : chordL m' y ≤ chordR m' y := by
        have : 0 ≤ chordLen m' y := (by linarith : (0 : ℝ) ≤ 2 * a).trans hy
        unfold chordLen at this; linarith
      exact ⟨y, chordL m' y, ⟨hy, le_rfl, hlr⟩, rfl⟩
    · rintro ⟨_, _, ⟨hy, _, _⟩, rfl⟩; exact hy
  rw [heq]
  exact (blockBody_compact m' ha).image continuous_fst

theorem blockBase_convex (m' : ℕ) (a : ℝ) : Convex ℝ (blockBase m' a) := by
  intro y₁ hy₁ y₂ hy₂ s t hs ht hst
  have h := (chordLen_concave m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
  simp only [smul_eq_mul] at h
  have h1 : 2 * a ≤ chordLen m' y₁ := hy₁
  have h2 : 2 * a ≤ chordLen m' y₂ := hy₂
  have hcomb : s * (2 * a) + t * (2 * a) = 2 * a := by rw [← add_mul, hst, one_mul]
  change 2 * a ≤ chordLen m' (s • y₁ + t • y₂)
  nlinarith

theorem blockBody_convex (m' : ℕ) (a : ℝ) : Convex ℝ (blockBody m' a) := by
  rintro ⟨y₁, z₁⟩ ⟨hb₁, hl₁, hr₁⟩ ⟨y₂, z₂⟩ ⟨hb₂, hl₂, hr₂⟩ s t hs ht hst
  refine ⟨blockBase_convex m' a hb₁ hb₂ hs ht hst, ?_, ?_⟩
  · have hL := (chordL_convex m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
    simp only [smul_eq_mul] at hL
    change chordL m' (s • y₁ + t • y₂) ≤ s * z₁ + t * z₂
    nlinarith
  · have hR := (chordR_concave m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
    simp only [smul_eq_mul] at hR
    change s * z₁ + t * z₂ ≤ chordR m' (s • y₁ + t • y₂)
    nlinarith

theorem blockBody_symm (m' : ℕ) (a : ℝ) {p : Vec m' × ℝ} (hp : p ∈ blockBody m' a) :
    -p ∈ blockBody m' a := by
  rcases p with ⟨y, z⟩
  rcases hp with ⟨hb, hl, hr⟩
  refine ⟨?_, ?_, ?_⟩
  · change 2 * a ≤ chordLen m' (-y); rw [chordLen_neg]; exact hb
  · change chordL m' (-y) ≤ -z; rw [chordL_neg]; linarith
  · change -z ≤ chordR m' (-y); rw [chordR_neg]; linarith

/-! ## Exact cube moments and sheared-prism projection bound -/

/-- Second and fourth moments of `z = x · diagVec m'` on `unitCube (m' + 1)`. -/
theorem unitCube_z_moments (m' : ℕ) :
    (∫ x in unitCube (m' + 1), (dot x (diagVec m')) ^ 2) = (2 : ℝ) ^ (m' + 1) / 3 ∧
    (∫ x in unitCube (m' + 1), (dot x (diagVec m')) ^ 4) ≤ (2 : ℝ) ^ (m' + 1) / 3 := by
  set n := m' + 1
  -- Use normalized uniform probability density `u1` on `[-1, 1]`!
  let u1 : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ) / 2)
  have hu1_int : (∫ t : ℝ, u1 t) = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, sub_neg_eq_add, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hu1_t : (∫ t : ℝ, t * u1 t) = 0 := by
    have h : (fun t : ℝ => t * u1 t) = (Set.Icc (-1 : ℝ) 1).indicator (fun t => t * (1 / 2)) := by
      funext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [u1, ht]
    rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_mul_const]
    simp [integral_id]
  have hu1_t2 : (∫ t : ℝ, t ^ 2 * u1 t) = 1 / 3 := by
    have h : (fun t : ℝ => t ^ 2 * u1 t) = (Set.Icc (-1 : ℝ) 1).indicator (fun t => t ^ 2 * (1 / 2)) := by
      funext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [u1, ht]
    rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_mul_const,
      integral_pow]
    norm_num
  have hu1_t3 : (∫ t : ℝ, t ^ 3 * u1 t) = 0 := by
    have h : (fun t : ℝ => t ^ 3 * u1 t) = (Set.Icc (-1 : ℝ) 1).indicator (fun t => t ^ 3 * (1 / 2)) := by
      funext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [u1, ht]
    rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_mul_const,
      integral_pow]
    norm_num
  have hu1_t4 : (∫ t : ℝ, t ^ 4 * u1 t) = 1 / 5 := by
    have h : (fun t : ℝ => t ^ 4 * u1 t) = (Set.Icc (-1 : ℝ) 1).indicator (fun t => t ^ 4 * (1 / 2)) := by
      funext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [u1, ht]
    rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_mul_const,
      integral_pow]
    norm_num
  -- Product density `u_n(x) = ∏ i, u1 (x i) = 2^(-n) * 1_{unitCube n}(x)`.
  have hprod : ∀ x : Vec n, (unitCube n).indicator (fun _ => ((2 : ℝ) ^ n)⁻¹) x =
      ∏ i : Fin n, u1 (x i) := by
    intro x
    by_cases hx : x ∈ unitCube n
    · rw [Set.indicator_of_mem hx]
      have hmem : ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i => hx i (Set.mem_univ i)
      simp only [u1, Set.indicator_of_mem (hmem _), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, one_div, inv_pow]
    · rw [Set.indicator_of_notMem hx]
      have hex : ∃ i : Fin n, x i ∉ Set.Icc (-1 : ℝ) 1 := by
        by_contra hall; push Not at hall; exact hx fun i _ => hall i
      obtain ⟨i, hi⟩ := hex
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  -- Helper: expectation of `∏ i, x i ^ (a i)` under `u_n`!
  have hmom_prod : ∀ (p : Fin n → ℕ),
      (∫ x in unitCube n, ∏ i : Fin n, x i ^ (p i)) =
        (2 : ℝ) ^ n * ∏ i : Fin n, ∫ t : ℝ, t ^ (p i) * u1 t := by
    intro p
    have h1 : (∫ x : Vec n, (∏ i : Fin n, x i ^ (p i)) * ∏ i : Fin n, u1 (x i)) =
        ∏ i : Fin n, ∫ t : ℝ, t ^ (p i) * u1 t := by
      have hfn : (fun x : Vec n => (∏ i : Fin n, x i ^ (p i)) * ∏ i : Fin n, u1 (x i)) =
          fun x => ∏ i : Fin n, (x i ^ (p i) * u1 (x i)) := by
        funext x; rw [Finset.prod_mul_distrib]
      rw [hfn]
      exact integral_fintype_prod_eq_prod (f := fun i t => t ^ (p i) * u1 t)
    have h2 : (fun x : Vec n => (∏ i : Fin n, x i ^ (p i)) * ∏ i : Fin n, u1 (x i)) =
        (unitCube n).indicator (fun x => ((2 : ℝ) ^ n)⁻¹ * ∏ i : Fin n, x i ^ (p i)) := by
      funext x; rw [← hprod x]
      by_cases hx : x ∈ unitCube n <;> simp [hx, mul_comm]
    rw [h2, integral_indicator (unitCube_compact n).isClosed.measurableSet,
      integral_const_mul] at h1
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n] at h1 ⊢
    linarith
  have hint_poly : ∀ (f : Vec n → ℝ), Continuous f → IntegrableOn f (unitCube n) volume :=
    fun f hf => hf.continuousOn.integrableOn_compact (unitCube_compact n)
  -- Express `dot x (diagVec m') = (√n)⁻¹ * ∑ i, x i`.
  have hdot : ∀ x : Vec n, dot x (diagVec m') = (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, x i := by
    intro x; simp only [dot, diagVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  constructor
  · -- Second moment: `∫_{unitCube n} (dot x diagVec)^2 = 2^n / 3`.
    have hexp : ∀ x : Vec n, (dot x (diagVec m')) ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, x i * x j := by
      intro x
      rw [hdot x, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ (f := fun i (x : Vec n) => ∑ j : Fin n, x i * x j)
        (fun i _ => hint_poly _ (continuous_finset_sum' _ fun j _ =>
          (continuous_apply i).mul (continuous_apply j)))]
    simp_rw [integral_finsetSum Finset.univ (f := fun j (x : Vec n) => x _ * x j)
      (fun j _ => hint_poly _ ((continuous_apply _).mul (continuous_apply j)))]
    have hij : ∀ i j : Fin n, (∫ x in unitCube n, x i * x j) =
        if i = j then (2 : ℝ) ^ n / 3 else 0 := by
      intro i j
      by_cases h : i = j
      · subst h; simp only [↓reduceIte]
        have heq : (fun x : Vec n => x i * x i) = fun x => ∏ k : Fin n, x k ^ (if k = i then 2 else 0) := by
          funext x
          rw [Finset.prod_eq_single i]
          · simp [sq]
          · intro k _ hk; simp [hk]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [heq, hmom_prod]
        rw [Finset.prod_eq_single i]
        · simp [hu1_t2]; ring
        · intro k _ hk; simp [hk, hu1_int]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp only [h, ↓reduceIte]
        have heq : (fun x : Vec n => x i * x j) =
            fun x => ∏ k : Fin n, x k ^ (if k = i then 1 else if k = j then 1 else 0) := by
          funext x
          have h1 := Finset.mul_prod_erase Finset.univ
            (fun k : Fin n => x k ^ (if k = i then 1 else if k = j then 1 else 0)) (Finset.mem_univ i)
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩
          have h2 := Finset.mul_prod_erase (Finset.univ.erase i)
            (fun k : Fin n => x k ^ (if k = i then 1 else if k = j then 1 else 0)) hj_mem
          rw [← h1, ← h2]
          simp only [↓reduceIte, pow_one, Ne.symm h]
          have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
              x k ^ (if k = i then 1 else if k = j then 1 else 0)) = 1 :=
            Finset.prod_eq_one fun k hk => by
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [hki, hkj]
          rw [hrest, mul_one]
        rw [heq, hmom_prod]
        have hzero : (∏ k : Fin n, ∫ t : ℝ, t ^ (if k = i then 1 else if k = j then 1 else 0) * u1 t) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hu1_t])
        rw [hzero, mul_zero]
    simp_rw [hij]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have heq2 : (n : ℝ)⁻¹ * ((n : ℝ) * ((2 : ℝ) ^ n / 3)) = (2 : ℝ) ^ n / 3 := by
      field_simp [hn_ne]
    exact heq2
  · -- Fourth moment: `∫_{unitCube n} (dot x diagVec)^4 ≤ 2^n / 3`.
    have hexp : ∀ x : Vec n, (dot x (diagVec m')) ^ 4 =
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
          x i * x j * x l * x r := by
      intro x
      rw [hdot x, mul_pow, inv_pow,
        show Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]]
      congr 1
      have hsq : (∑ i : Fin n, x i) ^ 4 =
          (((∑ i : Fin n, x i) * (∑ j : Fin n, x j)) * (∑ l : Fin n, x l)) * (∑ r : Fin n, x r) := by ring
      rw [hsq]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hexp]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ
        (f := fun i (x : Vec n) => ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n, x i * x j * x l * x r)
        (fun i _ => hint_poly _ (continuous_finset_sum' _ fun j _ =>
          continuous_finset_sum' _ fun l _ => continuous_finset_sum' _ fun r _ =>
            (((continuous_apply i).mul (continuous_apply j)).mul (continuous_apply l)).mul (continuous_apply r)))]
    have h4int_eq : (∑ i : Fin n, ∫ x in unitCube n, ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
          x i * x j * x l * x r) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
          ∫ x in unitCube n, x i * x j * x l * x r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ
        (f := fun j (x : Vec n) => ∑ l : Fin n, ∑ r : Fin n, x i * x j * x l * x r)
        (fun j _ => hint_poly _ (continuous_finset_sum' _ fun l _ => continuous_finset_sum' _ fun r _ =>
          (((continuous_apply i).mul (continuous_apply j)).mul (continuous_apply l)).mul (continuous_apply r)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum Finset.univ
        (f := fun l (x : Vec n) => ∑ r : Fin n, x i * x j * x l * x r)
        (fun l _ => hint_poly _ (continuous_finset_sum' _ fun r _ =>
          (((continuous_apply i).mul (continuous_apply j)).mul (continuous_apply l)).mul (continuous_apply r)))]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact integral_finsetSum Finset.univ
        (f := fun r (x : Vec n) => x i * x j * x l * x r)
        (fun r _ => hint_poly _
          ((((continuous_apply i).mul (continuous_apply j)).mul (continuous_apply l)).mul (continuous_apply r)))
    rw [h4int_eq]
    -- Each 4-tuple integral `∫ x_i x_j x_l x_r` is `≤ (2^n / 9) * (#pairings)`!
    -- Even cleaner: compute `∫ x_i x_j x_l x_r` via `hmom_prod` with `p k = count k [i,j,l,r]`!
    have h4tuple : ∀ i j l r : Fin n,
        (∫ x in unitCube n, x i * x j * x l * x r) ≤
          (2 : ℝ) ^ n / 9 *
            ((if i = j ∧ l = r then (1 : ℝ) else 0) +
             (if i = l ∧ j = r then 1 else 0) +
             (if i = r ∧ j = l then 1 else 0)) := by
      intro i j l r
      let p : Fin n → ℕ := fun k =>
        (if k = i then 1 else 0) + (if k = j then 1 else 0) +
        (if k = l then 1 else 0) + (if k = r then 1 else 0)
      have hprod_eq : (fun x : Vec n => x i * x j * x l * x r) =
          fun x => ∏ k : Fin n, x k ^ (p k) := by
        funext x
        have hfac : ∀ a : Fin n, x a = ∏ k : Fin n, x k ^ (if k = a then 1 else 0) := fun a => by
          rw [Finset.prod_eq_single a]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ a) h
        conv_lhs => rw [hfac i, hfac j, hfac l, hfac r]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [p, pow_add]
      rw [hprod_eq, hmom_prod p]
      -- Case split on whether all indices are equal, 2+2 paired, or some index has odd multiplicity!
      by_cases hpair : (i = j ∧ l = r) ∨ (i = l ∧ j = r) ∨ (i = r ∧ j = l)
      · by_cases hall : i = j ∧ j = l ∧ l = r
        · rcases hall with ⟨rfl, rfl, rfl⟩
          have hpi : p i = 4 := by simp [p]
          have hprod_val : (∏ k : Fin n, ∫ t : ℝ, t ^ (p k) * u1 t) = 1 / 5 := by
            rw [Finset.prod_eq_single i]
            · rw [hpi, hu1_t4]
            · intro k _ hk; have : p k = 0 := by simp [p, hk]
              rw [this]; simp [hu1_int]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hprod_val]
          simp only [and_self, ↓reduceIte]
          have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
          linarith
        · -- Exactly two distinct indices, each occurring twice!
          have hex2 : ∃ a b : Fin n, a ≠ b ∧ p a = 2 ∧ p b = 2 ∧ ∀ k, k ≠ a → k ≠ b → p k = 0 := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hne : i ≠ l := fun h => hall ⟨rfl, h, rfl⟩
              exact ⟨i, l, hne, by simp [p, hne], by simp [p, hne.symm], fun k hk1 hk2 => by simp [p, hk1, hk2]⟩
            · have hne : i ≠ j := fun h => hall ⟨h, h.symm, h⟩
              exact ⟨i, j, hne, by simp [p, hne], by simp [p, hne.symm], fun k hk1 hk2 => by simp [p, hk1, hk2]⟩
            · have hne : i ≠ j := fun h => hall ⟨h, rfl, h.symm⟩
              exact ⟨i, j, hne, by simp [p, hne], by simp [p, hne.symm], fun k hk1 hk2 => by simp [p, hk1, hk2]⟩
          obtain ⟨a, b, hab, hpa, hpb, hp0⟩ := hex2
          have hprod_val : (∏ k : Fin n, ∫ t : ℝ, t ^ (p k) * u1 t) = 1 / 9 := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
            have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
            rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
            have hrest : (∏ k ∈ (Finset.univ.erase a).erase b, ∫ t : ℝ, t ^ (p k) * u1 t) = 1 :=
              Finset.prod_eq_one fun k hk => by
                have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
                have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                rw [hp0 k hka hkb]; simp [hu1_int]
            rw [hrest, mul_one, hpa, hpb, hu1_t2]; norm_num
          rw [hprod_val]
          have hsum_ge1 : (1 : ℝ) ≤ (if i = j ∧ l = r then 1 else 0) +
              (if i = l ∧ j = r then 1 else 0) + (if i = r ∧ j = l then 1 else 0) := by
            have h1 : (0 : ℝ) ≤ if i = j ∧ l = r then 1 else 0 := by split_ifs <;> norm_num
            have h2 : (0 : ℝ) ≤ if i = l ∧ j = r then 1 else 0 := by split_ifs <;> norm_num
            have h3 : (0 : ℝ) ≤ if i = r ∧ j = l then 1 else 0 := by split_ifs <;> norm_num
            rcases hpair with h | h | h
            · rw [if_pos h]; linarith
            · rw [if_pos h]; linarith
            · rw [if_pos h]; linarith
          have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n / 9 := by positivity
          nlinarith
      · -- Not paired: some index has `p a = 1` or `p a = 3`, so the product vanishes!
        have hex_odd : ∃ a : Fin n, p a = 1 ∨ p a = 3 := by
          by_cases hij : i = j
          · subst hij
            have hlr : l ≠ r := fun h => hpair (Or.inl ⟨rfl, h⟩)
            by_cases hil : i = l
            · subst hil; exact ⟨r, Or.inl (by simp [p, hlr.symm])⟩
            · exact ⟨l, Or.inl (by simp [p, Ne.symm hil, hlr])⟩
          · by_cases hil : i = l
            · subst hil
              have hjr : j ≠ r := fun h => hpair (Or.inr (Or.inl ⟨rfl, h⟩))
              by_cases hir : i = r
              · subst hir; exact ⟨j, Or.inl (by simp [p, Ne.symm hij])⟩
              · exact ⟨r, Or.inl (by simp [p, Ne.symm hir, hjr.symm])⟩
            · by_cases hir : i = r
              · subst hir
                have hjl : j ≠ l := fun h => hpair (Or.inr (Or.inr ⟨rfl, h⟩))
                exact ⟨j, Or.inl (by simp [p, Ne.symm hij, hjl])⟩
              · exact ⟨i, Or.inl (by simp [p, hij, hil, hir])⟩
        obtain ⟨a, ha⟩ := hex_odd
        have hzero : (∏ k : Fin n, ∫ t : ℝ, t ^ (p k) * u1 t) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
          rcases ha with h1 | h3
          · rw [h1]; simp [hu1_t]
          · rw [h3, hu1_t3]
        rw [hzero, mul_zero]
        have hnn : (0 : ℝ) ≤ (if i = j ∧ l = r then 1 else 0) +
            (if i = l ∧ j = r then 1 else 0) + (if i = r ∧ j = l then 1 else 0) := by
          have h1 : (0 : ℝ) ≤ if i = j ∧ l = r then 1 else 0 := by split_ifs <;> norm_num
          have h2 : (0 : ℝ) ≤ if i = l ∧ j = r then 1 else 0 := by split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ if i = r ∧ j = l then 1 else 0 := by split_ifs <;> norm_num
          linarith
        exact mul_nonneg (by positivity) hnn
    have hsum_bound : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
        ∫ x in unitCube n, x i * x j * x l * x r) ≤ (2 : ℝ) ^ n / 9 * (3 * (n : ℝ) ^ 2) := by
      calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
              (2 : ℝ) ^ n / 9 *
                ((if i = j ∧ l = r then (1 : ℝ) else 0) +
                 (if i = l ∧ j = r then 1 else 0) +
                 (if i = r ∧ j = l then 1 else 0)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun r _ => h4tuple i j l r
        _ = (2 : ℝ) ^ n / 9 * (3 * (n : ℝ) ^ 2) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
            have hA : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
                if i = j ∧ l = r then (1 : ℝ) else 0) = (n : ℝ) ^ 2 := by
              have hstep : ∀ i : Fin n, (∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
                  if i = j ∧ l = r then (1 : ℝ) else 0) = (n : ℝ) := fun i => by
                rw [Finset.sum_eq_single i]
                · simp [Finset.sum_ite_eq]
                · intro j _ hji; simp [Ne.symm hji]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              simp_rw [hstep]; simp [sq]
            have hB : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
                if i = l ∧ j = r then (1 : ℝ) else 0) = (n : ℝ) ^ 2 := by
              have hstep : ∀ i j : Fin n, (∑ l : Fin n, ∑ r : Fin n,
                  if i = l ∧ j = r then (1 : ℝ) else 0) = 1 := fun i j => by
                rw [Finset.sum_eq_single i]
                · simp [Finset.sum_ite_eq]
                · intro l _ hli; simp [Ne.symm hli]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              simp_rw [hstep]; simp [sq]
            have hC : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
                if i = r ∧ j = l then (1 : ℝ) else 0) = (n : ℝ) ^ 2 := by
              have hstep : ∀ i j : Fin n, (∑ l : Fin n, ∑ r : Fin n,
                  if i = r ∧ j = l then (1 : ℝ) else 0) = 1 := fun i j => by
                rw [Finset.sum_eq_single j]
                · simp [Finset.sum_ite_eq]
                · intro l _ hlj; simp [Ne.symm hlj]
                · intro hj; exact absurd (Finset.mem_univ j) hj
              simp_rw [hstep]; simp [sq]
            rw [hA, hB, hC]; ring
    calc ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ r : Fin n,
            ∫ x in unitCube n, x i * x j * x l * x r
        ≤ ((n : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ n / 9 * (3 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = (2 : ℝ) ^ n / 3 := by
          have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
          have heq : ((n : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ n / 9 * (3 * (n : ℝ) ^ 2)) =
              (((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2) * ((2 : ℝ) ^ n / 3) := by ring
          rw [heq, inv_mul_cancel₀ hn2, one_mul]

/-- Mean uncut chord length on `unitCube (m' + 1)`:
`∫_{unitCube (m'+1)} chordLen0(toYZ x).1 = 2^(m'+1) * 4 √(m'+1) / (m'+2) ≤ 2^(m'+1) * 4 / √(m'+1)`. -/
theorem unitCube_chordLen0_integral (m' : ℕ) :
    (∫ x in unitCube (m' + 1), chordLen0 m' (toYZ m' x).1) =
      (2 : ℝ) ^ (m' + 1) * (4 * Real.sqrt ((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ)) := by
  set n := m' + 1
  -- Compute `∫_{unitCube n} sup_i x_i` via layer-cake on `t ∈ [-1, 1]`!
  -- Change to `u_i = (x_i + 1) / 2 ∈ [0, 1]`, or integrate `sup_i x_i + 1 ∈ [0, 2]` directly!
  have hsup_int : (∫ x in unitCube n, Finset.univ.sup' Finset.univ_nonempty x) =
      (2 : ℝ) ^ n * (1 - 2 / ((n + 1 : ℕ) : ℝ)) := by
    let g : Vec n → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty x + 1
    have hg_cont : Continuous g :=
      (continuous_finset_sup' Finset.univ_nonempty fun i _ => continuous_apply i).add continuous_const
    have hg_nn : ∀ x ∈ unitCube n, 0 ≤ g x := fun x hx => by
      have h1 : -1 ≤ x 0 := (hx 0 (Set.mem_univ 0)).1
      have h2 := Finset.le_sup' x (Finset.mem_univ (0 : Fin n))
      dsimp [g]; linarith
    have hg_le2 : ∀ x ∈ unitCube n, g x ≤ 2 := fun x hx => by
      have h1 : Finset.univ.sup' Finset.univ_nonempty x ≤ 1 :=
        Finset.sup'_le _ _ fun i _ => (hx i (Set.mem_univ i)).2
      dsimp [g]; linarith
    -- Layer-cake on `volume.restrict (unitCube n)`!
    have hlc := lintegral_eq_lintegral_meas_le (volume.restrict (unitCube n))
      (ae_restrict_of_forall_mem (unitCube_compact n).isClosed.measurableSet hg_nn)
      hg_cont.measurable.aemeasurable
    have hmeas_t : ∀ t ∈ Set.Ioo (0 : ℝ) 2,
        (volume.restrict (unitCube n)) {x : Vec n | t ≤ g x} =
          ENNReal.ofReal ((2 : ℝ) ^ n - t ^ n) := by
      intro t ht
      rw [Measure.restrict_apply (isClosed_le continuous_const hg_cont).measurableSet]
      -- `{x ∈ unitCube n | t ≤ g x} = unitCube n \ {x ∈ unitCube n | g x < t}`!
      have hsub_set : {x : Vec n | g x < t} ∩ unitCube n =
          Set.pi Set.univ (fun _ : Fin n => Set.Ico (-1 : ℝ) (t - 1)) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, g, Set.mem_pi, Set.mem_univ, true_implies,
          Set.mem_Icc, Set.mem_Ico, unitCube]
        constructor
        · rintro ⟨hlt, hx⟩ i
          have hi := Finset.le_sup' x (Finset.mem_univ i)
          exact ⟨(hx i).1, by linarith⟩
        · intro hx
          refine ⟨?_, fun i => ⟨(hx i).1, by linarith [(hx i).2, ht.2]⟩⟩
          have hsup_lt : Finset.univ.sup' Finset.univ_nonempty x < t - 1 :=
            (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ => (hx i).2
          linarith
      have hdisj : Disjoint ({x : Vec n | t ≤ g x} ∩ unitCube n)
          ({x : Vec n | g x < t} ∩ unitCube n) := by
        rw [Set.disjoint_left]; intro x h1 h2
        have h1' : t ≤ g x := h1.1
        have h2' : g x < t := h2.1
        linarith
      have hunion : ({x : Vec n | t ≤ g x} ∩ unitCube n) ∪ ({x : Vec n | g x < t} ∩ unitCube n) =
          unitCube n := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
        · intro hx; rcases le_or_gt t (g x) with h | h
          · exact Or.inl ⟨h, hx⟩
          · exact Or.inr ⟨h, hx⟩
      have hvol_lt : volume ({x : Vec n | g x < t} ∩ unitCube n) = ENNReal.ofReal (t ^ n) := by
        rw [hsub_set, MeasureTheory.volume_pi_pi]
        simp only [Real.volume_Ico, show t - 1 - (-1 : ℝ) = t by ring, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow ht.1.le]
      have hadd := measure_union (μ := volume) hdisj
        ((isOpen_lt hg_cont continuous_const).measurableSet.inter (unitCube_compact n).isClosed.measurableSet)
      rw [hunion, unitCube_volume, hvol_lt] at hadd
      have htn_le : t ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ ht.1.le ht.2.le n
      have hsum : ENNReal.ofReal ((2 : ℝ) ^ n - t ^ n) + ENNReal.ofReal (t ^ n) =
          ENNReal.ofReal ((2 : ℝ) ^ n) := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr htn_le) (pow_nonneg ht.1.le n), sub_add_cancel]
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.symm.trans hsum.symm)
    have hmeas_ge2 : ∀ t ∈ Set.Ioi (2 : ℝ),
        (volume.restrict (unitCube n)) {x : Vec n | t ≤ g x} = 0 := by
      intro t ht
      rw [Measure.restrict_apply (isClosed_le continuous_const hg_cont).measurableSet]
      have hemp : {x : Vec n | t ≤ g x} ∩ unitCube n = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro h1 hx; linarith [hg_le2 x hx, Set.mem_Ioi.mp ht]
      rw [hemp, measure_empty]
    have hsplit_Ioi : (∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict (unitCube n)) {x | t ≤ g x}) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal ((2 : ℝ) ^ n - t ^ n) := by
      have hun : Set.Ioo (0 : ℝ) 2 ∪ Set.Ici 2 = Set.Ioi 0 := Set.Ioo_union_Ici_eq_Ioi (by norm_num)
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) 2) (Set.Ici 2) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2 h1.2
      rw [← hun, lintegral_union measurableSet_Ici hdisj]
      have hzero2 : (∫⁻ t in Set.Ici (2 : ℝ), (volume.restrict (unitCube n)) {x | t ≤ g x}) = 0 := by
        have hIoi_eq : (∫⁻ t in Set.Ici (2 : ℝ), (volume.restrict (unitCube n)) {x | t ≤ g x}) =
            ∫⁻ t in Set.Ioi (2 : ℝ), (volume.restrict (unitCube n)) {x | t ≤ g x} :=
          setLIntegral_congr Ioi_ae_eq_Ici.symm
        rw [hIoi_eq, setLIntegral_congr_fun measurableSet_Ioi hmeas_ge2, lintegral_zero]
      rw [hzero2, add_zero]
      exact setLIntegral_congr_fun measurableSet_Ioo hmeas_t
    rw [hsplit_Ioi] at hlc
    have hg_int : IntegrableOn g (unitCube n) volume :=
      hg_cont.continuousOn.integrableOn_compact (unitCube_compact n)
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_restrict_of_forall_mem (unitCube_compact n).isClosed.measurableSet hg_nn)] at hlc
    have hrhs_int : IntegrableOn (fun t : ℝ => (2 : ℝ) ^ n - t ^ n) (Set.Ioo 0 2) volume :=
      (continuous_const.sub (continuous_pow n)).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        sub_nonneg.mpr (pow_le_pow_left₀ ht.1.le ht.2.le n))] at hlc
    have hg_val_nn : 0 ≤ ∫ x in unitCube n, g x :=
      setIntegral_nonneg (unitCube_compact n).isClosed.measurableSet hg_nn
    have hrhs_val : (∫ t in Set.Ioo (0 : ℝ) 2, ((2 : ℝ) ^ n - t ^ n)) =
        (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_sub intervalIntegrable_const ((continuous_pow n).intervalIntegrable 0 2),
        intervalIntegral.integral_const, smul_eq_mul, integral_pow]
      have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
      rw [h0, sub_zero, sub_zero, pow_succ]
      push_cast; ring
    have hg_eq : (∫ x in unitCube n, g x) =
        (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      rw [hrhs_val] at hlc
      have hrhs_nn : 0 ≤ (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
        have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have := div_le_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1)) hge1
        linarith
      exact (ENNReal.ofReal_eq_ofReal_iff hg_val_nn hrhs_nn).mp hlc
    have hsplit_g : (∫ x in unitCube n, g x) =
        (∫ x in unitCube n, Finset.univ.sup' Finset.univ_nonempty x) + (2 : ℝ) ^ n := by
      simp only [g]
      have hfin_cube : volume (unitCube n) ≠ ⊤ := by rw [unitCube_volume]; exact ENNReal.ofReal_ne_top
      rw [integral_add
        ((continuous_finset_sup' Finset.univ_nonempty fun i _ => continuous_apply i).continuousOn.integrableOn_compact
          (unitCube_compact n))
        (integrableOn_const hfin_cube),
        setIntegral_const, smul_eq_mul, unitCube_volume_real, mul_one]
    have hpow_succ : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have hrhs_simp : (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) - (2 : ℝ) ^ n =
        (2 : ℝ) ^ n * (1 - 2 / ((n + 1 : ℕ) : ℝ)) := by rw [hpow_succ]; ring
    linarith
  have hinf_int : (∫ x in unitCube n, Finset.univ.inf' Finset.univ_nonempty x) =
      -((2 : ℝ) ^ n * (1 - 2 / ((n + 1 : ℕ) : ℝ))) := by
    have hneg_mp : MeasurePreserving (MeasurableEquiv.neg (Vec n)) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun x : Vec n => -x) ⁻¹' unitCube n = unitCube n := by
      ext x; simp only [Set.mem_preimage, unitCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        Pi.neg_apply, true_implies]
      constructor <;> intro h i <;> have := h i <;> constructor <;> linarith
    have h1 : (∫ x in unitCube n, Finset.univ.inf' Finset.univ_nonempty x) =
        ∫ x in unitCube n, Finset.univ.inf' Finset.univ_nonempty (-x) := by
      rw [← integral_indicator (unitCube_compact n).isClosed.measurableSet,
        ← integral_indicator (unitCube_compact n).isClosed.measurableSet,
        ← hneg_mp.integral_comp']
      congr 1; funext x
      have hiff : (-x) ∈ unitCube n ↔ x ∈ unitCube n := by
        rw [← Set.mem_preimage (f := fun y : Vec n => -y), hpre]
      by_cases hx : x ∈ unitCube n <;> simp [hx, hiff]
    have hinf_neg : ∀ x : Vec n,
        Finset.univ.inf' Finset.univ_nonempty (-x) = -Finset.univ.sup' Finset.univ_nonempty x := by
      intro x; apply le_antisymm
      · rw [le_neg, Finset.sup'_le_iff]
        intro i _
        have h : Finset.univ.inf' Finset.univ_nonempty (-x) ≤ -(x i) :=
          Finset.inf'_le (-x) (Finset.mem_univ i)
        linarith
      · rw [Finset.le_inf'_iff]
        intro i _
        have h : x i ≤ Finset.univ.sup' Finset.univ_nonempty x :=
          Finset.le_sup' x (Finset.mem_univ i)
        change -Finset.univ.sup' Finset.univ_nonempty x ≤ -(x i)
        linarith
    rw [h1]
    simp_rw [hinf_neg]
    rw [integral_neg, hsup_int]
  simp_rw [chordLen0_eq_range]
  have hfin_cube : volume (unitCube n) ≠ ⊤ := by rw [unitCube_volume]; exact ENNReal.ofReal_ne_top
  have hsup_i : IntegrableOn (fun x : Vec n => Finset.univ.sup' Finset.univ_nonempty x) (unitCube n) volume :=
    (continuous_finset_sup' Finset.univ_nonempty fun i _ => continuous_apply i).continuousOn.integrableOn_compact
      (unitCube_compact n)
  have hinf_i : IntegrableOn (fun x : Vec n => Finset.univ.inf' Finset.univ_nonempty x) (unitCube n) volume :=
    (continuous_finset_inf' Finset.univ_nonempty fun i _ => continuous_apply i).continuousOn.integrableOn_compact
      (unitCube_compact n)
  have hdiff_i : IntegrableOn (fun x : Vec n =>
      Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x) (unitCube n) volume :=
    hsup_i.sub hinf_i
  rw [integral_const_mul, integral_sub (integrableOn_const hfin_cube) hdiff_i,
    integral_sub hsup_i hinf_i, setIntegral_const, smul_eq_mul, unitCube_volume_real,
    hsup_int, hinf_int]
  have hcast : ((n + 1 : ℕ) : ℝ) = ((m' + 2 : ℕ) : ℝ) := by dsimp [n]
  rw [hcast]
  ring

/-- Sheared-prism upper bound on the base projection volume `|B_0|`:
`volume.real (blockBase m' 0) ≤ 2^m' * √(m' + 1)`. -/
theorem blockBase0_volume_le (m' : ℕ) :
    volume.real (blockBase m' 0) ≤ (2 : ℝ) ^ m' * Real.sqrt ((m' + 1 : ℕ) : ℝ) := by
  set n := m' + 1
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  -- For each `i : Fin n`, let `F_i = {x ∈ unitCube n | x i = 1}` (upper facet),
  -- and let `P_i = {y : Vec m' | ∃ x ∈ F_i, (toYZ m' x).1 = y}`.
  -- Step 1: `blockBase m' 0 ⊆ ⋃ i, P_i`!
  let F : Fin n → Set (Vec n) := fun i => {x ∈ unitCube n | x i = 1}
  let P : Fin n → Set (Vec m') := fun i => (fun x => (toYZ m' x).1) '' F i
  have hcov : blockBase m' 0 ⊆ ⋃ i : Fin n, P i := by
    intro y hy
    have hlr : chordL0 m' y ≤ chordR0 m' y := by
      have h1 : 0 ≤ chordLen m' y := by simpa [blockBase] using hy
      have h2 : chordL0 m' y ≤ chordL m' y := le_max_left _ _
      have h3 : chordR m' y ≤ chordR0 m' y := min_le_left _ _
      unfold chordLen at h1; linarith
    -- `chordR0 m' y` attains `min_i (1 - fromYZ m' y 0 i)` at some `i₀`!
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin n => 1 - fromYZ m' y 0 i)
    let x := fromYZ m' y (chordR0 m' y)
    have hx_cube : x ∈ unitCube n := (fromYZ_mem_unitCube_iff m' y (chordR0 m' y)).mpr ⟨hlr, le_rfl⟩
    have hx_i₀ : x i₀ = 1 := by
      dsimp only [x]
      rw [fromYZ_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, diagVec, chordR0, hi₀]
      rw [mul_comm (Real.sqrt (n : ℝ)), mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one]
      ring
    exact Set.mem_iUnion.mpr ⟨i₀, x, ⟨hx_cube, hx_i₀⟩, by dsimp only [x]; rw [toYZ_fromYZ]⟩
  -- Step 2: For each `i : Fin n`, compute `volume (P i) ≤ ENNReal.ofReal (2^m' / √n)` via
  -- the sheared prism `S_i = {x + t • diagVec m' | x ∈ F i, t ∈ [0, 1]}`!
  have hPi_vol : ∀ i : Fin n, volume (P i) ≤ ENNReal.ofReal ((2 : ℝ) ^ m' / Real.sqrt (n : ℝ)) := by
    intro i
    let S : Set (Vec n) := {w | ∃ x ∈ F i, ∃ t ∈ Set.Icc (0 : ℝ) 1, w = x + t • diagVec m'}
    have hF_comp : IsCompact (F i) :=
      (unitCube_compact n).of_isClosed_subset
        ((unitCube_compact n).isClosed.inter (isClosed_eq (continuous_apply i) continuous_const))
        (fun x hx => hx.1)
    have hS_comp : IsCompact S := by
      have heq : S = (fun p : Vec n × ℝ => p.1 + p.2 • diagVec m') '' (F i ×ˢ Set.Icc (0 : ℝ) 1) := by
        ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
        exact ⟨fun ⟨x, hx, t, ht, h⟩ => ⟨x, t, ⟨hx, ht⟩, h.symm⟩,
          fun ⟨x, t, ⟨hx, ht⟩, h⟩ => ⟨x, hx, t, ht, h.symm⟩⟩
      rw [heq]
      exact (hF_comp.prod isCompact_Icc).image (continuous_fst.add (continuous_snd.smul continuous_const))
    have hP_comp : IsCompact (P i) := hF_comp.image (continuous_fst.comp (continuous_toYZ m'))
    -- Lower bound on `volume S` in `(y, z)` coordinates: `volume (P i) ≤ volume S`!
    have hvol_ge : volume (P i) ≤ volume S := by
      have hS_eq : volume S = (volume.prod volume) (toYZ m' '' S) := by
        have hpre : toYZ m' ⁻¹' (toYZ m' '' S) = S :=
          Set.preimage_image_eq S (toYZEquiv m').injective
        have hm : MeasurableSet (toYZ m' '' S) :=
          (hS_comp.image (continuous_toYZ m')).isClosed.measurableSet
        rw [← (measurePreserving_toYZ m').measure_preimage hm.nullMeasurableSet, hpre]
      rw [hS_eq, Measure.prod_apply (hS_comp.image (continuous_toYZ m')).isClosed.measurableSet]
      have hslice : ∀ y : Vec m',
          (P i).indicator (fun _ => (1 : ℝ≥0∞)) y ≤ volume (Prod.mk y ⁻¹' (toYZ m' '' S)) := by
        intro y
        by_cases hy : y ∈ P i
        · rw [Set.indicator_of_mem hy]
          obtain ⟨x, hxF, hxy⟩ := hy
          set z₀ := (toYZ m' x).2
          have hsub : Set.Icc z₀ (z₀ + 1) ⊆ Prod.mk y ⁻¹' (toYZ m' '' S) := by
            intro z hz
            refine ⟨x + (z - z₀) • diagVec m', ⟨x, hxF, z - z₀, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩, ?_⟩
            have hfx : x = fromYZ m' y z₀ := by rw [← hxy]; exact (fromYZ_toYZ m' x).symm
            have heq : x + (z - z₀) • diagVec m' = fromYZ m' y z := by
              rw [hfx, fromYZ_eq m' y z₀, fromYZ_eq m' y z, add_assoc, ← add_smul, show z₀ + (z - z₀) = z by ring]
            rw [heq, toYZ_fromYZ]
          calc (1 : ℝ≥0∞) = volume (Set.Icc z₀ (z₀ + 1)) := by
                rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]
            _ ≤ volume (Prod.mk y ⁻¹' (toYZ m' '' S)) := measure_mono hsub
        · rw [Set.indicator_of_notMem hy]; exact bot_le
      calc volume (P i) = ∫⁻ y : Vec m', (P i).indicator (fun _ => 1) y := by
              rw [lintegral_indicator hP_comp.isClosed.measurableSet, setLIntegral_const, one_mul]
        _ ≤ ∫⁻ y : Vec m', volume (Prod.mk y ⁻¹' (toYZ m' '' S)) := lintegral_mono hslice
    let Φ_lin : Vec n ≃ₗ[ℝ] Vec n :=
      { toFun := fun w j => if j = i then w i else w j - w i
        invFun := fun u j => if j = i then u i else u j + u i
        map_add' := fun w₁ w₂ => by
          funext j
          by_cases h : j = i
          · simp [h]
          · simp [h]; ring
        map_smul' := fun r w => by
          funext j
          by_cases h : j = i
          · simp [h]
          · simp [h]; ring
        left_inv := fun w => by
          funext j
          by_cases h : j = i
          · simp [h]
          · simp [h]
        right_inv := fun u => by
          funext j
          by_cases h : j = i
          · simp [h]
          · simp [h] }
    let b_shift : Vec n := fun j => if j = i then 0 else 1
    -- Check `|det Φ_lin| = 1` by swapping `i` to the last index `m'` (upper triangular with 1s on diagonal)!
    have hdet : |(Φ_lin : Vec n →ₗ[ℝ] Vec n).det| = 1 := by
      let last : Fin n := ⟨m', by omega⟩
      let σ : Equiv.Perm (Fin n) := Equiv.swap i last
      have hdet_eq : (Φ_lin : Vec n →ₗ[ℝ] Vec n).det =
          ((LogConcaveEntropy278.Affine.mat Φ_lin).submatrix σ σ).det := by
        rw [← LogConcaveEntropy278.Affine.mat_det, Matrix.det_submatrix_equiv_self]
      rw [hdet_eq]
      have htri : ((LogConcaveEntropy278.Affine.mat Φ_lin).submatrix σ σ).BlockTriangular id := by
        intro r c hrc
        simp only [Matrix.submatrix_apply, LogConcaveEntropy278.Affine.mat, LinearMap.toMatrix'_apply,
          Φ_lin, LinearEquiv.coe_coe, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.single_apply]
        have hc_lt : c.val < m' := lt_of_lt_of_le hrc (Nat.lt_succ_iff.mp r.isLt)
        have hc_ne_last : c ≠ last := fun h => by rw [h] at hc_lt; exact lt_irrefl _ hc_lt
        have hσc_ne_i : σ c ≠ i := by
          intro h; apply hc_ne_last
          have := congrArg σ h; simp [σ] at this; exact this
        have hrc_ne : σ r ≠ σ c := fun h => ne_of_gt hrc (σ.injective h)
        by_cases hσr : σ r = i
        · simp [hσr, Ne.symm hσc_ne_i]
        · simp [hσr, hrc_ne, Ne.symm hσc_ne_i]
      rw [Matrix.det_of_upperTriangular htri]
      have hdiag : ∀ r : Fin n,
          LogConcaveEntropy278.Affine.mat Φ_lin (σ r) (σ r) = 1 := by
        intro r
        simp only [LogConcaveEntropy278.Affine.mat, LinearMap.toMatrix'_apply,
          Φ_lin, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.single_apply]
        by_cases hσr : σ r = i
        · simp [hσr]
        · simp [hσr, Ne.symm hσr]
      simp [Matrix.submatrix_apply, hdiag]
    -- `Ψ(w) = Φ_lin w + b_shift` is volume-preserving and maps `S` into `Box_i`!
    let Ψ : Vec n → Vec n := fun w => Φ_lin w + b_shift
    have hΨ_mp : MeasurePreserving Ψ volume volume := by
      have hinv := LogConcaveEntropy278.Affine.map_inverse_volume Φ_lin.symm (-Φ_lin.symm b_shift)
      have hfun : (LogConcaveEntropy278.Affine.inverse Φ_lin.symm (-Φ_lin.symm b_shift) : Vec n → Vec n) = Ψ := by
        funext w
        simp only [LogConcaveEntropy278.Affine.inverse_apply, LinearEquiv.symm_symm,
          sub_neg_eq_add, map_add, LinearEquiv.apply_symm_apply, Ψ]
      have hdet_symm : |(Φ_lin.symm : Vec n →ₗ[ℝ] Vec n).det| = 1 := by
        rw [Φ_lin.det_coe_symm, abs_inv, hdet, inv_one]
      rw [hfun, hdet_symm, ENNReal.ofReal_one, one_smul] at hinv
      exact ⟨(Φ_lin.continuous_of_finiteDimensional.add continuous_const).measurable, hinv⟩
    let Box : Set (Vec n) :=
      Set.pi Set.univ fun j : Fin n => if j = i then Set.Icc (1 : ℝ) (1 + (Real.sqrt (n : ℝ))⁻¹) else Set.Icc (-1 : ℝ) 1
    have hS_sub : S ⊆ Ψ ⁻¹' Box := by
      rintro w ⟨x, ⟨hx_cube, hxi⟩, t, ⟨ht0, ht1⟩, rfl⟩ j _
      simp only [Ψ, Pi.add_apply, Φ_lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        b_shift, Pi.smul_apply, smul_eq_mul, diagVec]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, add_zero, hxi, Set.mem_Icc]
        constructor
        · linarith [mul_nonneg ht0 (inv_pos.mpr hsq_pos).le]
        · have : t * (Real.sqrt (n : ℝ))⁻¹ ≤ 1 * (Real.sqrt (n : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right ht1 (inv_pos.mpr hsq_pos).le
          linarith
      · simp only [hji, ↓reduceIte, hxi]
        have heq : x j + t * (Real.sqrt (n : ℝ))⁻¹ - (1 + t * (Real.sqrt (n : ℝ))⁻¹) + 1 = x j := by ring
        rw [heq]
        exact hx_cube j (Set.mem_univ j)
    have hBox_meas : MeasurableSet Box :=
      MeasurableSet.univ_pi fun j => by by_cases h : j = i <;> simp [h, measurableSet_Icc]
    have hBox_vol : volume Box = ENNReal.ofReal ((2 : ℝ) ^ m' / Real.sqrt (n : ℝ)) := by
      dsimp only [Box]
      rw [MeasureTheory.volume_pi_pi]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, Real.volume_Icc, add_sub_cancel_left]
      have hrest : (∏ j ∈ Finset.univ.erase i,
          volume (if j = i then Set.Icc (1 : ℝ) (1 + (Real.sqrt (n : ℝ))⁻¹) else Set.Icc (-1 : ℝ) 1)) =
          ENNReal.ofReal ((2 : ℝ) ^ m') := by
        have hcongr : (∏ j ∈ Finset.univ.erase i,
            volume (if j = i then Set.Icc (1 : ℝ) (1 + (Real.sqrt (n : ℝ))⁻¹) else Set.Icc (-1 : ℝ) 1)) =
            ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal (2 : ℝ) :=
          Finset.prod_congr rfl fun j hj => by
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp only [hne, ↓reduceIte, Real.volume_Icc, sub_neg_eq_add]; norm_num
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, show n - 1 = m' by omega,
          ENNReal.ofReal_pow (by norm_num)]
      rw [hrest, ← ENNReal.ofReal_mul (inv_pos.mpr hsq_pos).le, div_eq_inv_mul]
    calc volume (P i) ≤ volume S := hvol_ge
      _ ≤ volume (Ψ ⁻¹' Box) := measure_mono hS_sub
      _ = volume Box := hΨ_mp.measure_preimage hBox_meas.nullMeasurableSet
      _ = ENNReal.ofReal ((2 : ℝ) ^ m' / Real.sqrt (n : ℝ)) := hBox_vol
  -- Step 3: Union bound over `i : Fin n`!
  have hvol_le : volume (blockBase m' 0) ≤ ENNReal.ofReal ((2 : ℝ) ^ m' * Real.sqrt (n : ℝ)) := by
    calc volume (blockBase m' 0)
        ≤ volume (⋃ i : Fin n, P i) := measure_mono hcov
      _ ≤ ∑ i : Fin n, volume (P i) := measure_iUnion_fintype_le volume P
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal ((2 : ℝ) ^ m' / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum fun i _ => hPi_vol i
      _ = ENNReal.ofReal ((2 : ℝ) ^ m' * Real.sqrt (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1
          have heq_n : (n : ℝ) * ((2 : ℝ) ^ m' / Real.sqrt (n : ℝ)) = (2 : ℝ) ^ m' * Real.sqrt (n : ℝ) := by
            calc (n : ℝ) * ((2 : ℝ) ^ m' / Real.sqrt (n : ℝ))
                = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * ((2 : ℝ) ^ m' / Real.sqrt (n : ℝ)) := by
                    rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
              _ = (2 : ℝ) ^ m' * Real.sqrt (n : ℝ) := by field_simp [hsq_pos.ne']
          exact heq_n
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))

/-! ## Proof of Equation `(10.1)` (`eq:rank-chords`) on `blockBody m' a` -/

/-- Exact Fubini volume identity: `volume.real (blockBody m' a) = ∫ y in blockBase m' a, chordLen m' y`. -/
theorem blockBody_volume_eq_integral (m' : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    volume.real (blockBody m' a) = ∫ y in blockBase m' a, chordLen m' y := by
  have hm_body : MeasurableSet (blockBody m' a) := (blockBody_compact m' ha).isClosed.measurableSet
  have hm_base : MeasurableSet (blockBase m' a) := (blockBase_compact m' ha).isClosed.measurableSet
  have hprod := Measure.prod_apply (μ := (volume : Measure (Vec m'))) (ν := (volume : Measure ℝ)) hm_body
  have hslice : ∀ y : Vec m', volume (Prod.mk y ⁻¹' blockBody m' a) =
      (blockBase m' a).indicator (fun y => ENNReal.ofReal (chordLen m' y)) y := by
    intro y
    by_cases hy : y ∈ blockBase m' a
    · rw [Set.indicator_of_mem hy]
      have hpre : Prod.mk y ⁻¹' blockBody m' a = Set.Icc (chordL m' y) (chordR m' y) := by
        ext z; simp [blockBody, hy]
      rw [hpre, Real.volume_Icc, chordLen]
    · rw [Set.indicator_of_notMem hy]
      have hpre : Prod.mk y ⁻¹' blockBody m' a = ∅ := by
        ext z; simp [blockBody, hy]
      rw [hpre, measure_empty]
  simp_rw [hslice] at hprod
  rw [lintegral_indicator hm_base] at hprod
  have hint : IntegrableOn (chordLen m') (blockBase m' a) volume :=
    (chordLen_continuous m').continuousOn.integrableOn_compact (blockBase_compact m' ha)
  have hnn : ∀ y ∈ blockBase m' a, 0 ≤ chordLen m' y := fun y hy =>
    (by linarith : (0 : ℝ) ≤ 2 * a).trans hy
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem hm_base hnn)] at hprod
  rw [Measure.real, show (volume : Measure (Vec m' × ℝ)) = volume.prod volume from rfl, hprod,
    ENNReal.toReal_ofReal (setIntegral_nonneg hm_base hnn)]

/-- All four chord/moment bounds of `(10.1)` on `blockBody m' a` for `0 ≤ a * √(m'+1) ≤ 1/100`. -/
theorem blockBody_estimates (m' : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    let n := m' + 1
    let V := volume.real (blockBody m' a)
    (2 : ℝ) ^ n / 2 ≤ V ∧ V ≤ (2 : ℝ) ^ n ∧
    (1 : ℝ) / 8 ≤ (∫ p in blockBody m' a, p.2 ^ 2) / V ∧
    (∫ p in blockBody m' a, p.2 ^ 2) / V ≤ 16 ∧
    (∫ p in blockBody m' a, chordLen m' p.1) / V ≤ 8 / Real.sqrt (n : ℝ) ∧
    Real.sqrt (n : ℝ) / 8 ≤ volume.real (blockBase m' a) / V ∧
    volume.real (blockBase m' a) / V ≤ Real.sqrt (n : ℝ) := by
  intro n V
  set b := a * Real.sqrt (n : ℝ)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hm_body : MeasurableSet (blockBody m' a) := (blockBody_compact m' ha).isClosed.measurableSet
  have hm_base : MeasurableSet (blockBase m' a) := (blockBase_compact m' ha).isClosed.measurableSet
  -- Pull `unitCube n` into `Vec m' × ℝ` as `Q_yz := toYZ m' '' unitCube n`:
  let Q_yz : Set (Vec m' × ℝ) := toYZ m' '' unitCube n
  have hm_Q : MeasurableSet Q_yz :=
    ((unitCube_compact n).image (continuous_toYZ m')).isClosed.measurableSet
  have hQ_vol : volume Q_yz = ENNReal.ofReal ((2 : ℝ) ^ n) := by
    have hpre : toYZ m' ⁻¹' Q_yz = unitCube n :=
      Set.preimage_image_eq _ (toYZEquiv m').injective
    rw [show volume Q_yz = volume (toYZEquiv m' ⁻¹' Q_yz) from
      ((measurePreserving_toYZEquiv m').measure_preimage hm_Q.nullMeasurableSet).symm,
      show toYZEquiv m' ⁻¹' Q_yz = unitCube n from hpre, unitCube_volume]
  have hQ_vol_real : volume.real Q_yz = (2 : ℝ) ^ n := by
    rw [Measure.real, hQ_vol, ENNReal.toReal_ofReal h2n_pos.le]
  have hbody_sub_Q : blockBody m' a ⊆ Q_yz := blockBody_sub_toYZ_cube m' ha
  have hV_le : V ≤ (2 : ℝ) ^ n := by
    rw [← hQ_vol_real]
    exact measureReal_mono hbody_sub_Q (by rw [hQ_vol]; exact ENNReal.ofReal_ne_top)
  -- Split `Q_yz \ blockBody m' a` into Cut 1 (`|p.2| > 4`) and Cut 2 (`|p.2| ≤ 4 ∧ chordLen m' p.1 < 2 a`)!
  let Cut1 : Set (Vec m' × ℝ) := {p ∈ Q_yz | 4 < |p.2|}
  let Cut2 : Set (Vec m' × ℝ) := {p ∈ Q_yz | |p.2| ≤ 4 ∧ chordLen m' p.1 < 2 * a}
  have hm_Cut1 : MeasurableSet Cut1 :=
    hm_Q.inter (isOpen_lt continuous_const continuous_snd.abs).measurableSet
  have hm_Cut2 : MeasurableSet Cut2 :=
    hm_Q.inter ((isClosed_le continuous_snd.abs continuous_const).measurableSet.inter
      (isOpen_lt ((chordLen_continuous m').comp continuous_fst) continuous_const).measurableSet)
  have hQ_cov : Q_yz ⊆ blockBody m' a ∪ Cut1 ∪ Cut2 := by
    rintro ⟨y, z⟩ hp
    by_cases hz : 4 < |z|
    · exact Or.inl (Or.inr ⟨hp, hz⟩)
    · push Not at hz
      by_cases hL : chordLen m' y < 2 * a
      · exact Or.inr ⟨hp, hz, hL⟩
      · push Not at hL
        obtain ⟨x, hx, hxyz⟩ := hp
        have hfx : fromYZ m' y z = x := by
          have h1 : fromYZ m' (toYZ m' x).1 (toYZ m' x).2 = x := fromYZ_toYZ m' x
          rwa [hxyz] at h1
        have hlr := (fromYZ_mem_cutCube_iff m' y z).mp ⟨hfx.symm ▸ hx, hz⟩
        exact Or.inl (Or.inl ⟨hL, hlr.1, hlr.2⟩)
  -- Moments of `z` on `Q_yz` via `measurePreserving_toYZ`:
  obtain ⟨hz2_cube, hz4_cube⟩ := unitCube_z_moments m'
  have hz2_Q : (∫ p in Q_yz, p.2 ^ 2) = (2 : ℝ) ^ n / 3 := by
    have hpre : toYZ m' ⁻¹' Q_yz = unitCube n :=
      Set.preimage_image_eq _ (toYZEquiv m').injective
    rw [← hz2_cube, ← integral_indicator (unitCube_compact n).isClosed.measurableSet,
      ← integral_indicator hm_Q, ← (measurePreserving_toYZEquiv m').integral_comp']
    congr 1; funext x
    have hiff : toYZ m' x ∈ Q_yz ↔ x ∈ unitCube n := by
      rw [← Set.mem_preimage (f := toYZ m'), hpre]
    by_cases hx : x ∈ unitCube n
    · simp [toYZEquiv, hx, hiff.mpr hx, toYZ_snd_eq_dot]
    · simp [toYZEquiv, hx, mt hiff.mp hx]
  have hz4_Q : (∫ p in Q_yz, p.2 ^ 4) ≤ (2 : ℝ) ^ n / 3 := by
    have hpre : toYZ m' ⁻¹' Q_yz = unitCube n :=
      Set.preimage_image_eq _ (toYZEquiv m').injective
    have heq : (∫ p in Q_yz, p.2 ^ 4) = ∫ x in unitCube n, (dot x (diagVec m')) ^ 4 := by
      rw [← integral_indicator (unitCube_compact n).isClosed.measurableSet,
        ← integral_indicator hm_Q, ← (measurePreserving_toYZEquiv m').integral_comp']
      congr 1; funext x
      have hiff : toYZ m' x ∈ Q_yz ↔ x ∈ unitCube n := by
        rw [← Set.mem_preimage (f := toYZ m'), hpre]
      by_cases hx : x ∈ unitCube n
      · simp [toYZEquiv, hx, hiff.mpr hx, toYZ_snd_eq_dot]
      · simp [toYZEquiv, hx, mt hiff.mp hx]
    rw [heq]; exact hz4_cube
  -- Cut 1 bounds: `volume.real Cut1 ≤ 2^n / 768` and `∫_{Cut1} z^2 ≤ 2^n / 48`!
  have hQ_z4_int : IntegrableOn (fun p : Vec m' × ℝ => p.2 ^ 4) Q_yz volume :=
    (continuous_snd.pow 4).continuousOn.integrableOn_compact
      ((unitCube_compact n).image (continuous_toYZ m'))
  have hCut1_z2 : (∫ p in Cut1, p.2 ^ 2) ≤ (2 : ℝ) ^ n / 48 := by
    have h1 : (∫ p in Cut1, 16 * p.2 ^ 2) ≤ ∫ p in Cut1, p.2 ^ 4 := by
      refine setIntegral_mono_on ((continuous_const.mul (continuous_snd.pow 2)).continuousOn.integrableOn_compact
          ((unitCube_compact n).image (continuous_toYZ m')) |>.mono_set fun _ h => h.1)
        (hQ_z4_int.mono_set fun _ h => h.1) hm_Cut1 fun p hp => ?_
      have habs : 4 < |p.2| := hp.2
      have hsq : 16 ≤ p.2 ^ 2 := by rw [← sq_abs]; nlinarith
      nlinarith [sq_nonneg p.2]
    have h2 : (∫ p in Cut1, p.2 ^ 4) ≤ ∫ p in Q_yz, p.2 ^ 4 :=
      setIntegral_mono_set hQ_z4_int (.of_forall fun _ => by positivity)
        (Eventually.of_forall fun _ h => h.1)
    rw [integral_const_mul] at h1
    linarith
  have hCut1_vol : volume.real Cut1 ≤ (2 : ℝ) ^ n / 768 := by
    have h1 : (∫ _p in Cut1, (16 : ℝ)) ≤ ∫ p in Cut1, p.2 ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const (ne_of_lt (lt_of_le_of_lt
          (measure_mono fun _ h => h.1) (by rw [hQ_vol]; exact ENNReal.ofReal_lt_top))))
        ((continuous_snd.pow 2).continuousOn.integrableOn_compact
          ((unitCube_compact n).image (continuous_toYZ m')) |>.mono_set fun _ h => h.1)
        hm_Cut1 fun p hp => ?_
      have habs : 4 < |p.2| := hp.2
      rw [← sq_abs]; nlinarith
    rw [setIntegral_const, smul_eq_mul] at h1
    linarith
  -- Cut 2 bounds: `volume.real Cut2 ≤ b * 2^n` and `∫_{Cut2} z^2 ≤ 16 * b * 2^n`!
  have hCut2_vol : volume.real Cut2 ≤ b * (2 : ℝ) ^ n := by
    -- `Cut2 ⊆ {(y, z) | y ∈ blockBase m' 0 ∧ chordL m' y ≤ z ∧ z ≤ chordR m' y ∧ chordLen m' y < 2 a}`
    let S2 : Set (Vec m' × ℝ) :=
      {p | p.1 ∈ blockBase m' 0 ∧ chordL m' p.1 ≤ p.2 ∧ p.2 ≤ chordR m' p.1 ∧ chordLen m' p.1 < 2 * a}
    have hCut2_sub : Cut2 ⊆ S2 := by
      rintro ⟨y, z⟩ ⟨⟨x, hx, hxyz⟩, hz4, hlt⟩
      have hfx : fromYZ m' y z = x := by
        have h1 : fromYZ m' (toYZ m' x).1 (toYZ m' x).2 = x := fromYZ_toYZ m' x
        rwa [hxyz] at h1
      have hlr := (fromYZ_mem_cutCube_iff m' y z).mp ⟨hfx.symm ▸ hx, hz4⟩
      have hbase0 : y ∈ blockBase m' 0 := by
        change 2 * 0 ≤ chordLen m' y; unfold chordLen; linarith
      exact ⟨hbase0, hlr.1, hlr.2, hlt⟩
    have hm_S2 : MeasurableSet S2 :=
      ((blockBase_compact m' le_rfl).isClosed.measurableSet.preimage continuous_fst.measurable).inter
        ((isClosed_le ((chordL_continuous m').comp continuous_fst) continuous_snd).measurableSet.inter
          ((isClosed_le continuous_snd ((chordR_continuous m').comp continuous_fst)).measurableSet.inter
            (isOpen_lt ((chordLen_continuous m').comp continuous_fst) continuous_const).measurableSet))
    have hS2_vol : volume S2 ≤ ENNReal.ofReal (2 * a) * volume (blockBase m' 0) := by
      rw [show (volume : Measure (Vec m' × ℝ)) = volume.prod volume from rfl, Measure.prod_apply hm_S2]
      have hslice : ∀ y : Vec m', volume (Prod.mk y ⁻¹' S2) ≤
          (blockBase m' 0).indicator (fun _ => ENNReal.ofReal (2 * a)) y := by
        intro y
        by_cases hy : y ∈ blockBase m' 0 ∧ chordLen m' y < 2 * a
        · rw [Set.indicator_of_mem hy.1]
          have hpre : Prod.mk y ⁻¹' S2 = Set.Icc (chordL m' y) (chordR m' y) := by
            ext z; simp [S2, hy.1, hy.2]
          rw [hpre, Real.volume_Icc]
          exact ENNReal.ofReal_le_ofReal hy.2.le
        · have hpre : Prod.mk y ⁻¹' S2 = ∅ := by
            ext z; simp only [Set.mem_preimage, S2, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]; tauto
          rw [hpre, measure_empty]; exact bot_le
      calc (∫⁻ y : Vec m', volume (Prod.mk y ⁻¹' S2))
          ≤ ∫⁻ y : Vec m', (blockBase m' 0).indicator (fun _ => ENNReal.ofReal (2 * a)) y :=
            lintegral_mono hslice
        _ = ENNReal.ofReal (2 * a) * volume (blockBase m' 0) := by
            rw [lintegral_indicator (blockBase_compact m' le_rfl).isClosed.measurableSet,
              setLIntegral_const]
    have hvol_le : volume Cut2 ≤ ENNReal.ofReal (2 * a) * volume (blockBase m' 0) :=
      (measure_mono hCut2_sub).trans hS2_vol
    have hB0_ne_top : volume (blockBase m' 0) ≠ ⊤ :=
      (blockBase_compact m' le_rfl).measure_lt_top.ne
    have hreal : volume.real Cut2 ≤ (2 * a) * volume.real (blockBase m' 0) := by
      rw [Measure.real, Measure.real]
      calc (volume Cut2).toReal
          ≤ (ENNReal.ofReal (2 * a) * volume (blockBase m' 0)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB0_ne_top) hvol_le
        _ = (2 * a) * (volume (blockBase m' 0)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    calc volume.real Cut2 ≤ (2 * a) * volume.real (blockBase m' 0) := hreal
      _ ≤ (2 * a) * ((2 : ℝ) ^ m' * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (blockBase0_volume_le m') (by linarith)
      _ = b * (2 : ℝ) ^ n := by dsimp [b, n]; rw [pow_succ]; ring
  have hCut2_z2 : (∫ p in Cut2, p.2 ^ 2) ≤ 16 * b * (2 : ℝ) ^ n := by
    have h1 : (∫ p in Cut2, p.2 ^ 2) ≤ ∫ _p in Cut2, (16 : ℝ) := by
      refine setIntegral_mono_on
        ((continuous_snd.pow 2).continuousOn.integrableOn_compact
          ((unitCube_compact n).image (continuous_toYZ m')) |>.mono_set fun _ h => h.1)
        (integrableOn_const (ne_of_lt (lt_of_le_of_lt (measure_mono fun _ h => h.1)
          (by rw [hQ_vol]; exact ENNReal.ofReal_lt_top)))) hm_Cut2 fun p hp => ?_
      have habs : |p.2| ≤ 4 := hp.2.1
      rw [← sq_abs]; nlinarith [abs_nonneg p.2]
    rw [setIntegral_const, smul_eq_mul] at h1
    nlinarith [hCut2_vol]
  -- Estimate 1: `V ≥ 2^n / 2`!
  have hV_ge : (2 : ℝ) ^ n / 2 ≤ V := by
    have h1 : volume.real Q_yz ≤ V + volume.real Cut1 + volume.real Cut2 := by
      have hfin1 : volume (blockBody m' a) ≠ ⊤ := (blockBody_compact m' ha).measure_lt_top.ne
      have hfin2 : volume Cut1 ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono fun _ h => h.1)
        (by rw [hQ_vol]; exact ENNReal.ofReal_lt_top))
      have hfin3 : volume Cut2 ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono fun _ h => h.1)
        (by rw [hQ_vol]; exact ENNReal.ofReal_lt_top))
      have hu1 := measureReal_union_le (μ := volume) (blockBody m' a ∪ Cut1) Cut2
      have hu2 := measureReal_union_le (μ := volume) (blockBody m' a) Cut1
      have hm := measureReal_mono hQ_cov (measure_union_ne_top (measure_union_ne_top hfin1 hfin2) hfin3)
      linarith
    rw [hQ_vol_real] at h1
    nlinarith [hb]
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_ge
  -- Estimate 2: `1/8 ≤ (∫_{blockBody} z^2) / V ≤ 16`!
  have hz2_ge : (1 : ℝ) / 8 ≤ (∫ p in blockBody m' a, p.2 ^ 2) / V := by
    have hQ_z2_int : IntegrableOn (fun p : Vec m' × ℝ => p.2 ^ 2) Q_yz volume :=
      (continuous_snd.pow 2).continuousOn.integrableOn_compact
        ((unitCube_compact n).image (continuous_toYZ m'))
    have hsplit : (∫ p in Q_yz, p.2 ^ 2) ≤
        (∫ p in blockBody m' a, p.2 ^ 2) + (∫ p in Cut1, p.2 ^ 2) + ∫ p in Cut2, p.2 ^ 2 := by
      have h1 : (∫ p in Q_yz, p.2 ^ 2) ≤ ∫ p in blockBody m' a ∪ Cut1 ∪ Cut2, p.2 ^ 2 :=
        setIntegral_mono_set
          ((continuous_snd.pow 2).continuousOn.integrableOn_compact
            ((unitCube_compact n).image (continuous_toYZ m')) |>.mono_set (by
              intro p hp
              rcases hp with (h | h) | h
              · exact hbody_sub_Q h
              · exact h.1
              · exact h.1))
          (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hQ_cov)
      -- Wait: use `setIntegral_union_le` via indicator inequality `1_{Q_yz} ≤ 1_{body} + 1_{Cut1} + 1_{Cut2}`!
      have hpt : ∀ p : Vec m' × ℝ,
          Q_yz.indicator (fun p => p.2 ^ 2) p ≤
            (blockBody m' a).indicator (fun p => p.2 ^ 2) p +
            Cut1.indicator (fun p => p.2 ^ 2) p +
            Cut2.indicator (fun p => p.2 ^ 2) p := by
        intro p
        by_cases hp : p ∈ Q_yz
        · rw [Set.indicator_of_mem hp]
          rcases hQ_cov hp with (h1 | h2) | h3
          · rw [Set.indicator_of_mem h1]
            have ha' : 0 ≤ Cut1.indicator (fun p : Vec m' × ℝ => p.2 ^ 2) p :=
              Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
            have hb' : 0 ≤ Cut2.indicator (fun p : Vec m' × ℝ => p.2 ^ 2) p :=
              Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
            linarith
          · rw [Set.indicator_of_mem h2]
            have ha' : 0 ≤ (blockBody m' a).indicator (fun p : Vec m' × ℝ => p.2 ^ 2) p :=
              Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
            have hb' : 0 ≤ Cut2.indicator (fun p : Vec m' × ℝ => p.2 ^ 2) p :=
              Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
            linarith
          · rw [Set.indicator_of_mem h3]
            have ha' : 0 ≤ (blockBody m' a).indicator (fun p : Vec m' × ℝ => p.2 ^ 2) p :=
              Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
            have hb' : 0 ≤ Cut1.indicator (fun p : Vec m' × ℝ => p.2 ^ 2) p :=
              Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
            linarith
        · rw [Set.indicator_of_notMem hp]
          have ha' : 0 ≤ (blockBody m' a).indicator (fun p : Vec m' × ℝ => p.2 ^ 2) p :=
            Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
          have hb' : 0 ≤ Cut1.indicator (fun p : Vec m' × ℝ => p.2 ^ 2) p :=
            Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
          have hc' : 0 ≤ Cut2.indicator (fun p : Vec m' × ℝ => p.2 ^ 2) p :=
            Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
          linarith
      have hiQ := hQ_z2_int.integrable_indicator hm_Q
      have hiB := (hQ_z2_int.mono_set hbody_sub_Q).integrable_indicator hm_body
      have hi1 := (hQ_z2_int.mono_set (fun _ (h : _ ∈ Cut1) => h.1)).integrable_indicator hm_Cut1
      have hi2 := (hQ_z2_int.mono_set (fun _ (h : _ ∈ Cut2) => h.1)).integrable_indicator hm_Cut2
      have hiB1 : Integrable (fun p : Vec m' × ℝ =>
          (blockBody m' a).indicator (fun p => p.2 ^ 2) p + Cut1.indicator (fun p => p.2 ^ 2) p) volume :=
        hiB.add hi1
      have hsum_int : Integrable (fun p : Vec m' × ℝ =>
          ((blockBody m' a).indicator (fun p => p.2 ^ 2) p +
          Cut1.indicator (fun p => p.2 ^ 2) p) +
          Cut2.indicator (fun p => p.2 ^ 2) p) volume := hiB1.add hi2
      have hmono := integral_mono hiQ hsum_int hpt
      rw [integral_add hiB1 hi2, integral_add hiB hi1,
        integral_indicator hm_Q, integral_indicator hm_body,
        integral_indicator hm_Cut1, integral_indicator hm_Cut2] at hmono
      exact hmono
    rw [hz2_Q] at hsplit
    rw [le_div_iff₀ hV_pos]
    nlinarith [hCut1_z2, hCut2_z2, hV_le, hb]
  have hz2_le : (∫ p in blockBody m' a, p.2 ^ 2) / V ≤ 16 := by
    rw [div_le_iff₀ hV_pos]
    have h1 : (∫ p in blockBody m' a, p.2 ^ 2) ≤ ∫ _p in blockBody m' a, (16 : ℝ) := by
      refine setIntegral_mono_on
        ((continuous_snd.pow 2).continuousOn.integrableOn_compact (blockBody_compact m' ha))
        (integrableOn_const (blockBody_compact m' ha).measure_lt_top.ne) hm_body fun p hp => ?_
      have h4 : |p.2| ≤ 4 := ((fromYZ_mem_cutCube_iff m' p.1 p.2).mpr ⟨hp.2.1, hp.2.2⟩).2
      rw [← sq_abs]; nlinarith [abs_nonneg p.2]
    rw [setIntegral_const, smul_eq_mul] at h1
    linarith
  -- Estimate 3: `(∫_{blockBody} chordLen) / V ≤ 8 / √n`!
  have hL_le : (∫ p in blockBody m' a, chordLen m' p.1) / V ≤ 8 / Real.sqrt (n : ℝ) := by
    have hL_le_L0 : ∀ y : Vec m', chordLen m' y ≤ chordLen0 m' y := fun y => by
      unfold chordLen chordLen0 chordL chordR
      linarith [le_max_left (chordL0 m' y) (-4), min_le_left (chordR0 m' y) 4]
    have hL0_cont : Continuous (chordLen0 m') := by
      have hfrom : Continuous (fun y : Vec m' => fromYZ m' y 0) :=
        (continuous_fromYZ m').comp (continuous_id.prodMk continuous_const)
      exact (continuous_const.mul (continuous_finset_inf' Finset.univ_nonempty fun i _ =>
        continuous_const.sub ((continuous_apply i).comp hfrom))).sub
        (continuous_const.mul (continuous_finset_sup' Finset.univ_nonempty fun i _ =>
          continuous_const.sub ((continuous_apply i).comp hfrom)))
    have h1 : (∫ p in blockBody m' a, chordLen m' p.1) ≤ ∫ p in Q_yz, chordLen0 m' p.1 := by
      have hstep1 : (∫ p in blockBody m' a, chordLen m' p.1) ≤ ∫ p in blockBody m' a, chordLen0 m' p.1 :=
        setIntegral_mono_on
          (((chordLen_continuous m').comp continuous_fst).continuousOn.integrableOn_compact
            (blockBody_compact m' ha))
          ((hL0_cont.comp continuous_fst).continuousOn.integrableOn_compact (blockBody_compact m' ha))
          hm_body fun p _ => hL_le_L0 p.1
      have hstep2 : (∫ p in blockBody m' a, chordLen0 m' p.1) ≤ ∫ p in Q_yz, chordLen0 m' p.1 := by
        refine setIntegral_mono_set
          ((hL0_cont.comp continuous_fst).continuousOn.integrableOn_compact
            ((unitCube_compact n).image (continuous_toYZ m')))
          (ae_restrict_of_forall_mem hm_Q fun p hp => ?_) (Eventually.of_forall hbody_sub_Q)
        obtain ⟨x, hx, rfl⟩ := hp
        have hlr := (fromYZ_mem_unitCube_iff m' (toYZ m' x).1 (toYZ m' x).2).mp (by rwa [fromYZ_toYZ])
        change 0 ≤ chordR0 m' (toYZ m' x).1 - chordL0 m' (toYZ m' x).1; linarith
      exact hstep1.trans hstep2
    have hL0_Q : (∫ p in Q_yz, chordLen0 m' p.1) =
        (2 : ℝ) ^ n * (4 * Real.sqrt (n : ℝ) / ((m' + 2 : ℕ) : ℝ)) := by
      have hpre : toYZ m' ⁻¹' Q_yz = unitCube n :=
        Set.preimage_image_eq _ (toYZEquiv m').injective
      rw [← unitCube_chordLen0_integral m',
        ← integral_indicator (unitCube_compact n).isClosed.measurableSet,
        ← integral_indicator hm_Q, ← (measurePreserving_toYZEquiv m').integral_comp']
      congr 1; funext x
      have hiff : toYZ m' x ∈ Q_yz ↔ x ∈ unitCube n := by
        rw [← Set.mem_preimage (f := toYZ m'), hpre]
      by_cases hx : x ∈ unitCube n <;> simp [toYZEquiv, hx, hiff]
    have hfrac : 4 * Real.sqrt (n : ℝ) / ((m' + 2 : ℕ) : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hsq_pos]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
      have hle : (n : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) := by dsimp [n]; norm_cast; omega
      nlinarith
    rw [div_le_iff₀ hV_pos]
    calc (∫ p in blockBody m' a, chordLen m' p.1)
        ≤ (2 : ℝ) ^ n * (4 * Real.sqrt (n : ℝ) / ((m' + 2 : ℕ) : ℝ)) := hL0_Q ▸ h1
      _ ≤ (2 : ℝ) ^ n * (4 / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hfrac h2n_pos.le
      _ = (8 / Real.sqrt (n : ℝ)) * ((2 : ℝ) ^ n / 2) := by ring
      _ ≤ (8 / Real.sqrt (n : ℝ)) * V := mul_le_mul_of_nonneg_left hV_ge (by positivity)
  -- Estimate 4: `√n / 8 ≤ |B_a| / V ≤ √n`!
  have hB_le : volume.real (blockBase m' a) / V ≤ Real.sqrt (n : ℝ) := by
    rw [div_le_iff₀ hV_pos]
    have hsub : blockBase m' a ⊆ blockBase m' 0 := fun y hy =>
      (by linarith : (2 : ℝ) * 0 ≤ 2 * a).trans hy
    have hB_le_B0 : volume.real (blockBase m' a) ≤ volume.real (blockBase m' 0) :=
      measureReal_mono hsub (blockBase_compact m' le_rfl).measure_lt_top.ne
    calc volume.real (blockBase m' a) ≤ volume.real (blockBase m' 0) := hB_le_B0
      _ ≤ (2 : ℝ) ^ m' * Real.sqrt (n : ℝ) := blockBase0_volume_le m'
      _ = Real.sqrt (n : ℝ) * ((2 : ℝ) ^ n / 2) := by dsimp [n]; rw [pow_succ]; ring
      _ ≤ Real.sqrt (n : ℝ) * V := mul_le_mul_of_nonneg_left hV_ge hsq_pos.le
  have hB_ge : Real.sqrt (n : ℝ) / 8 ≤ volume.real (blockBase m' a) / V := by
    -- By Cauchy-Schwarz on `B_a`: `V^2 = (∫_{B_a} L dy)^2 ≤ |B_a| * ∫_{B_a} L^2 dy = |B_a| * ∫_{K_a} L(y) dy dz`!
    have hL2_eq : (∫ p in blockBody m' a, chordLen m' p.1) =
        ∫ y in blockBase m' a, (chordLen m' y) ^ 2 := by
      have hint_body : Integrable (fun p : Vec m' × ℝ => (blockBody m' a).indicator (fun p => chordLen m' p.1) p)
          (volume.prod volume) :=
        (((chordLen_continuous m').comp continuous_fst).continuousOn.integrableOn_compact
          (blockBody_compact m' ha)).integrable_indicator hm_body
      rw [← integral_indicator hm_body,
        show (volume : Measure (Vec m' × ℝ)) = volume.prod volume from rfl,
        integral_prod _ hint_body, ← integral_indicator hm_base]
      congr 1; funext y
      by_cases hy : y ∈ blockBase m' a
      · rw [Set.indicator_of_mem hy]
        have hslice : (fun z : ℝ => (blockBody m' a).indicator (fun p => chordLen m' p.1) (y, z)) =
            (Set.Icc (chordL m' y) (chordR m' y)).indicator (fun _ => chordLen m' y) := by
          funext z; by_cases hz : chordL m' y ≤ z ∧ z ≤ chordR m' y <;> simp [blockBody, hy, hz]
        have hlr : chordL m' y ≤ chordR m' y := by
          have : 0 ≤ chordLen m' y := (by linarith : (0 : ℝ) ≤ 2 * a).trans hy
          unfold chordLen at this; linarith
        rw [hslice, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr), chordLen, sq]
      · rw [Set.indicator_of_notMem hy]
        have hzero : (fun z : ℝ => (blockBody m' a).indicator (fun p => chordLen m' p.1) (y, z)) =
            fun _ => (0 : ℝ) := by
          funext z; simp [blockBody, hy]
        rw [hzero, integral_zero]
    -- Elementary discriminant Cauchy-Schwarz on `B_a`: `(∫_{B_a} L)^2 ≤ |B_a| * ∫_{B_a} L^2`!
    have hcs : (∫ y in blockBase m' a, chordLen m' y) ^ 2 ≤
        volume.real (blockBase m' a) * ∫ y in blockBase m' a, (chordLen m' y) ^ 2 := by
      have hi1 : IntegrableOn (fun _ : Vec m' => (1 : ℝ)) (blockBase m' a) volume :=
        integrableOn_const (blockBase_compact m' ha).measure_lt_top.ne
      have hiL : IntegrableOn (chordLen m') (blockBase m' a) volume :=
        (chordLen_continuous m').continuousOn.integrableOn_compact (blockBase_compact m' ha)
      have hiL2 : IntegrableOn (fun y => (chordLen m' y) ^ 2) (blockBase m' a) volume :=
        ((chordLen_continuous m').pow 2).continuousOn.integrableOn_compact (blockBase_compact m' ha)
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * volume.real (blockBase m' a) -
          2 * t * (∫ y in blockBase m' a, chordLen m' y) + ∫ y in blockBase m' a, (chordLen m' y) ^ 2 := by
        intro t
        have hnn : 0 ≤ ∫ y in blockBase m' a, (t - chordLen m' y) ^ 2 :=
          setIntegral_nonneg hm_base fun _ _ => sq_nonneg _
        have hexp : (fun y : Vec m' => (t - chordLen m' y) ^ 2) =
            fun y => (t ^ 2 * 1 - (2 * t) * chordLen m' y) + (chordLen m' y) ^ 2 := by funext y; ring
        have hsub_int : IntegrableOn (fun y : Vec m' => t ^ 2 * 1 - (2 * t) * chordLen m' y)
            (blockBase m' a) volume := (hi1.const_mul (t ^ 2)).sub (hiL.const_mul (2 * t))
        rw [hexp, integral_add hsub_int hiL2,
          integral_sub (hi1.const_mul (t ^ 2)) (hiL.const_mul (2 * t)),
          integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one] at hnn
        exact hnn
      have hB_pos : 0 < volume.real (blockBase m' a) := by
        by_contra h0; push Not at h0
        have hB0 : volume.real (blockBase m' a) = 0 := le_antisymm h0 measureReal_nonneg
        have hvol0 : volume (blockBase m' a) = 0 := by
          rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hB0
          exact hB0.resolve_right (blockBase_compact m' ha).measure_lt_top.ne
        have hV0 : V = 0 := by
          dsimp only [V]
          rw [blockBody_volume_eq_integral m' ha, Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure]
        linarith
      have hopt := hquad ((∫ y in blockBase m' a, chordLen m' y) / volume.real (blockBase m' a))
      have hsimp : ((∫ y in blockBase m' a, chordLen m' y) / volume.real (blockBase m' a)) ^ 2 *
          volume.real (blockBase m' a) -
          2 * ((∫ y in blockBase m' a, chordLen m' y) / volume.real (blockBase m' a)) *
            (∫ y in blockBase m' a, chordLen m' y) +
          ∫ y in blockBase m' a, (chordLen m' y) ^ 2 =
          (∫ y in blockBase m' a, (chordLen m' y) ^ 2) -
          (∫ y in blockBase m' a, chordLen m' y) ^ 2 / volume.real (blockBase m' a) := by
        field_simp [hB_pos.ne']; ring
      rw [hsimp] at hopt
      have hdiv_le : (∫ y in blockBase m' a, chordLen m' y) ^ 2 / volume.real (blockBase m' a) ≤
          ∫ y in blockBase m' a, (chordLen m' y) ^ 2 := by linarith
      have hmul := (div_le_iff₀ hB_pos).mp hdiv_le
      linarith
    rw [← blockBody_volume_eq_integral m' ha, ← hL2_eq] at hcs
    have hL_bound : (∫ p in blockBody m' a, chordLen m' p.1) ≤ (8 / Real.sqrt (n : ℝ)) * V :=
      (div_le_iff₀ hV_pos).mp hL_le
    have h1 : V ^ 2 ≤ volume.real (blockBase m' a) * ((8 / Real.sqrt (n : ℝ)) * V) :=
      hcs.trans (mul_le_mul_of_nonneg_left hL_bound measureReal_nonneg)
    rw [div_le_div_iff₀ (by norm_num) hV_pos]
    have h2 : V * V ≤ (volume.real (blockBase m' a) * (8 / Real.sqrt (n : ℝ))) * V := by linarith
    have h3 : V ≤ volume.real (blockBase m' a) * (8 / Real.sqrt (n : ℝ)) :=
      le_of_mul_le_mul_right h2 hV_pos
    have h4 := mul_le_mul_of_nonneg_right h3 hsq_pos.le
    have h5 : volume.real (blockBase m' a) * (8 / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
        volume.real (blockBase m' a) * 8 := by field_simp [hsq_pos.ne']
    linarith
  exact ⟨hV_ge, hV_le, hz2_ge, hz2_le, hL_le, hB_ge, hB_le⟩

/-! ## `S_m`-invariance implies diagonal covariance in `(y, z)` coordinates -/

/-- Any even, coordinate-permutation-invariant probability density `ρ` on `Vec (m' + 1)`
with finite second moments becomes centered with DIAGONAL covariance in rotated `(y, z)`
coordinates `rotateDensity (rotMat m') ρ`, with equal variance `σ_⊥²` on the first `m'`
coordinates and variance `σ_∥²` on the last coordinate! -/
theorem cov_rotate_of_perm_even {m' : ℕ} {ρ : Vec (m' + 1) → ℝ}
    (hρ : LogConcaveDensity ρ) (heven : IsEvenDensity ρ)
    (hperm : ∀ (σ : Equiv.Perm (Fin (m' + 1))) (x : Vec (m' + 1)), ρ (x ∘ σ) = ρ x) :
    let ρ' := rotateDensity (rotMat m') ρ
    LogConcaveEntropy278.Affine.mean ρ' = 0 ∧
    ∃ (v_perp v_par : ℝ), 0 < v_perp ∧ 0 < v_par ∧
      LogConcaveEntropy278.Affine.cov ρ' =
        Matrix.diagonal fun i : Fin (m' + 1) => if i.val < m' then v_perp else v_par := by
  let n := m' + 1
  intro ρ'
  -- Step 1: `mean ρ = 0` by evenness!
  have hmean_ρ : LogConcaveEntropy278.Affine.mean ρ = 0 := by
    funext i
    change (∫ x : Vec n, x i * ρ x) = 0
    have hneg_mp : MeasurePreserving (MeasurableEquiv.neg (Vec n)) volume volume :=
      Measure.measurePreserving_neg volume
    have h1 : (∫ x : Vec n, x i * ρ x) = ∫ x : Vec n, (-x) i * ρ (-x) :=
      (hneg_mp.integral_comp' (fun x : Vec n => x i * ρ x)).symm
    have h2 : (fun x : Vec n => (-x) i * ρ (-x)) = fun x => -(x i * ρ x) := by
      funext x; simp [heven x]
    rw [h2, integral_neg] at h1
    linarith
  have hmean_ρ' : LogConcaveEntropy278.Affine.mean ρ' = 0 := by
    rw [show ρ' = LogConcaveEntropy278.Affine.transform (rotMat_orth m').toLinearEquiv 0 ρ from
      (rotMat_orth m').rotateDensity_eq_transform ρ,
      LogConcaveEntropy278.Affine.mean_transform _ 0 hρ.law hρ.moments, hmean_ρ, map_zero, add_zero]
  -- Step 2: `cov ρ` is `S_n`-invariant (`∀ σ i j, cov ρ (σ i) (σ j) = cov ρ i j`)!
  have hcov_perm : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      LogConcaveEntropy278.Affine.cov ρ (σ i) (σ j) = LogConcaveEntropy278.Affine.cov ρ i j := by
    intro σ i j
    simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hmean_ρ, Pi.zero_apply, sub_zero]
    let eσ : Vec n ≃ᵐ Vec n := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    have hmp : MeasurePreserving eσ volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    have h1 := hmp.integral_comp' (fun x : Vec n => x i * x j * ρ x)
    have heσ_apply : ∀ (x : Vec n), eσ x = x ∘ σ := fun x => by
      funext k
      change Equiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm x k = x (σ k)
      conv_lhs => rw [← σ.symm_apply_apply k]
      rw [Equiv.piCongrLeft_apply_apply]
    have hcomp : (fun x : Vec n => (eσ x) i * (eσ x) j * ρ (eσ x)) =
        fun x => x (σ i) * x (σ j) * ρ x := by
      funext x; rw [heσ_apply]; simp only [Function.comp_apply, hperm σ x]
    rw [← h1, ← hcomp]
  -- Hence all diagonal entries equal `α := cov ρ 0 0` and all off-diagonal entries equal `β`!
  let i0 : Fin n := ⟨0, by omega⟩
  set α : ℝ := LogConcaveEntropy278.Affine.cov ρ i0 i0
  have hdiag : ∀ i : Fin n, LogConcaveEntropy278.Affine.cov ρ i i = α := by
    intro i
    have h := hcov_perm (Equiv.swap i0 i) i0 i0
    simpa [Equiv.swap_apply_left] using h
  let β : ℝ := if h : 1 < n then LogConcaveEntropy278.Affine.cov ρ i0 ⟨1, h⟩ else 0
  have hoff : ∀ i j : Fin n, i ≠ j → LogConcaveEntropy278.Affine.cov ρ i j = β := by
    intro i j hij
    have hn1 : 1 < n := by
      by_contra h; have : n = 1 := by omega
      have hi : i.val = 0 := by omega
      have hj : j.val = 0 := by omega
      exact hij (Fin.ext (hi.trans hj.symm))
    simp only [β, hn1, ↓reduceDIte]
    let i1 : Fin n := ⟨1, hn1⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i0 i
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ i1) j
    let σ : Equiv.Perm (Fin n) := σ₂ * σ₁
    have hσ0 : σ i0 = i := by
      change σ₂ (σ₁ i0) = i
      have h1 : σ₁ i0 = i := Equiv.swap_apply_left i0 i
      rw [h1]
      have hne1 : i ≠ σ₁ i1 := fun h => h01 (σ₁.injective (h1.trans h))
      exact Equiv.swap_apply_of_ne_of_ne hne1 hij
    have hσ1 : σ i1 = j := by
      change σ₂ (σ₁ i1) = j
      exact Equiv.swap_apply_left _ _
    have h := hcov_perm σ i0 i1
    rwa [hσ0, hσ1] at h
  have hcov_ρ_eq : LogConcaveEntropy278.Affine.cov ρ =
      (α - β) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        Matrix.of fun _ _ => β := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp [hij, hoff i j hij]
  have hcov_ρ'_eq : LogConcaveEntropy278.Affine.cov ρ' =
      (rotMat m') * LogConcaveEntropy278.Affine.cov ρ * (rotMat m').transpose := by
    rw [show ρ' = LogConcaveEntropy278.Affine.transform (rotMat_orth m').toLinearEquiv 0 ρ from
      (rotMat_orth m').rotateDensity_eq_transform ρ,
      LogConcaveEntropy278.Affine.cov_transform _ 0 hρ.law hρ.moments,
      (rotMat_orth m').mat_toLinearEquiv]
  have hJ_rot : (rotMat m') * (Matrix.of fun _ _ : Fin n => (1 : ℝ)) * (rotMat m').transpose =
      Matrix.diagonal fun i : Fin n => if i.val < m' then 0 else (n : ℝ) := by
    have hrow : ∀ r : Fin n, (∑ k : Fin n, rotMat m' r k) =
        if r.val < m' then 0 else Real.sqrt (n : ℝ) := by
      intro r
      have hmv := congrFun (rotMat_mulVec_diagVec m') r
      simp only [Matrix.mulVec, dotProduct, diagVec, Pi.single_apply] at hmv
      rw [← Finset.sum_mul] at hmv
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hmul := congrArg (· * Real.sqrt (n : ℝ)) hmv
      rw [mul_assoc, inv_mul_cancel₀ hsq_pos.ne', mul_one] at hmul
      rw [hmul]
      by_cases hr : r.val < m'
      · have hne : r ≠ ⟨m', by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hr, hne]
      · have heq : r = ⟨m', by omega⟩ := by ext; dsimp; omega
        simp [heq]
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one,
      Matrix.diagonal_apply]
    have hfact : (∑ j : Fin n, (∑ k : Fin n, rotMat m' r k) * rotMat m' s j) =
        (∑ k : Fin n, rotMat m' r k) * (∑ j : Fin n, rotMat m' s j) :=
      (Finset.mul_sum _ _ _).symm
    rw [hfact, hrow r, hrow s]
    by_cases hr : r.val < m' <;> by_cases hs : s.val < m'
    · simp [hr, hs]
    · have hne : r ≠ s := fun h => hs (h ▸ hr)
      simp [hr, hs, hne]
    · have hne : r ≠ s := fun h => hr (h.symm ▸ hs)
      simp [hr, hs, hne]
    · have heq : r = s := by ext; omega
      simp [hs, heq, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hcov_diag : LogConcaveEntropy278.Affine.cov ρ' =
      Matrix.diagonal fun i : Fin n => if i.val < m' then (α - β) else (α - β + (n : ℝ) * β) := by
    rw [hcov_ρ'_eq, hcov_ρ_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, (rotMat_orth m').mul_transpose]
    have hbeta : (Matrix.of fun _ _ : Fin n => β) = β • Matrix.of fun _ _ : Fin n => (1 : ℝ) := by
      ext i j; simp
    rw [hbeta, Matrix.mul_smul, Matrix.smul_mul, hJ_rot]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.val < m' <;> simp [hi]; ring
    · simp [hij]
  -- Positivity of diagonal entries from `hpd.det_pos` and nonnegativity of diagonal entries!
  have hρ'_log := (rotMat_orth m').rotateDensity_logConcave hρ
  have hdet_pos : 0 < (LogConcaveEntropy278.Affine.cov ρ').det := hρ'_log.positive_covariance.det_pos
  rw [hcov_diag, Matrix.det_diagonal] at hdet_pos
  have hdiag_nn : ∀ i : Fin n, 0 ≤ LogConcaveEntropy278.Affine.cov ρ' i i := fun i => by
    simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hmean_ρ', Pi.zero_apply, sub_zero]
    exact integral_nonneg fun x => mul_nonneg (mul_self_nonneg (x i)) (hρ'_log.nonneg x)
  have hpar_nn : 0 ≤ α - β + (n : ℝ) * β := by
    have h := hdiag_nn ⟨m', by omega⟩
    rw [hcov_diag] at h
    simpa using h
  have hpar_ne : α - β + (n : ℝ) * β ≠ 0 := by
    intro h0
    have hprod0 : (∏ i : Fin n, if i.val < m' then α - β else α - β + (n : ℝ) * β) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨m', by omega⟩ : Fin n)) (by simp [h0])
    linarith
  have hpar_pos : 0 < α - β + (n : ℝ) * β := lt_of_le_of_ne hpar_nn (Ne.symm hpar_ne)
  refine ⟨hmean_ρ', ?_⟩
  by_cases hm0 : m' = 0
  · refine ⟨1, α - β + (n : ℝ) * β, zero_lt_one, hpar_pos, ?_⟩
    rw [hcov_diag]
    ext i j; simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; have : ¬ i.val < m' := by omega
      simp [this]
    · simp [hij]
  · have h0lt : (⟨0, by omega⟩ : Fin n).val < m' := by dsimp; omega
    have hperp_nn : 0 ≤ α - β := by
      have h := hdiag_nn ⟨0, by omega⟩
      rw [hcov_diag] at h
      simpa [h0lt] using h
    have hperp_ne : α - β ≠ 0 := by
      intro h0
      have hprod0 : (∏ i : Fin n, if i.val < m' then α - β else α - β + (n : ℝ) * β) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) (by simp [h0lt, h0])
      linarith
    have hperp_pos : 0 < α - β := lt_of_le_of_ne hperp_nn (Ne.symm hperp_ne)
    exact ⟨α - β, α - β + (n : ℝ) * β, hperp_pos, hpar_pos, hcov_diag⟩

end ProjectionLoss.SubspaceRank

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.PiWithDensity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

namespace TransportSharp

/-! ## Section 1: Elementary Euclidean norm and `phiModulus` helpers -/

private theorem euclidNorm_add_le {n : ℕ} (x y : Vec n) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  have hsq : euclidNormSq (x + y) ≤ (euclidNorm x + euclidNorm y) ^ 2 := by
    have hexp : euclidNormSq (x + y) = euclidNormSq x + 2 * dot x y + euclidNormSq y := by
      simp only [euclidNormSq, dot, Pi.add_apply]
      have h1 : ∀ i : Fin n, (x i + y i) ^ 2 = x i ^ 2 + 2 * (x i * y i) + y i ^ 2 := fun i => by
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs : dot x y ≤ euclidNorm x * euclidNorm y := by
      have h1 := dot_sq_le_mul x y
      have h2 : (euclidNorm x * euclidNorm y) ^ 2 = euclidNormSq x * euclidNormSq y := by
        rw [mul_pow, euclidNorm_sq, euclidNorm_sq]
      rw [← h2] at h1
      exact le_of_sq_le_sq h1 (mul_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y))
    rw [hexp, add_sq, euclidNorm_sq, euclidNorm_sq]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y), hsq⟩

private theorem euclidNorm_smul {n : ℕ} (c : ℝ) (x : Vec n) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  have hsq : euclidNormSq (c • x) = c ^ 2 * euclidNormSq x := by
    simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [euclidNorm, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclidNorm]

private theorem euclidNorm_le_sum_abs {n : ℕ} (x : Vec n) :
    euclidNorm x ≤ ∑ i, |x i| := by
  have hnn : 0 ≤ ∑ i : Fin n, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
  calc euclidNormSq x
      = ∑ i : Fin n, |x i| * |x i| := by
        simp only [euclidNormSq, sq, abs_mul_abs_self]
    _ ≤ ∑ i : Fin n, |x i| * (∑ j : Fin n, |x j|) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    _ = (∑ i : Fin n, |x i|) ^ 2 := by
        rw [← Finset.sum_mul, sq]

private theorem continuous_euclidNorm {n : ℕ} : Continuous (euclidNorm : Vec n → ℝ) := by
  unfold euclidNorm euclidNormSq
  fun_prop

private theorem phiModulus_exp_bounds {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_ne : p ≠ ∞) :
    1 / 2 ≤ (1 : ℝ) / (1 + 1 / p.toReal) ∧ (1 : ℝ) / (1 + 1 / p.toReal) ≤ 1 := by
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_ne hp
    simpa using this
  have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
  have hinv_pos : 0 < 1 / p.toReal := one_div_pos.mpr hp0
  have hinv_le : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 hp0.le
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · exact div_le_one_of_le₀ (by linarith) (by linarith)

private theorem phiModulus_nonneg (p : ℝ≥0∞) (t : ℝ) : 0 ≤ phiModulus p t := by
  unfold phiModulus
  split_ifs with h1 h2 h3
  · exact le_rfl
  · linarith
  · exact Real.rpow_nonneg (by linarith) _
  · exact Real.rpow_nonneg (by linarith) _

private theorem phiModulus_mono {p : ℝ≥0∞} (hp : 1 ≤ p) : Monotone (phiModulus p) := by
  intro t₁ t₂ hle
  by_cases h1 : t₁ ≤ 0
  · rw [show phiModulus p t₁ = 0 by simp [phiModulus, h1]]
    exact phiModulus_nonneg p t₂
  · push Not at h1
    have h2 : 0 < t₂ := lt_of_lt_of_le h1 hle
    have hn1 : ¬ t₁ ≤ 0 := not_le.mpr h1
    have hn2 : ¬ t₂ ≤ 0 := not_le.mpr h2
    unfold phiModulus
    simp only [hn1, hn2, ↓reduceIte]
    by_cases ht1 : t₁ ≤ 1
    · simp only [ht1, ↓reduceIte]
      by_cases ht2 : t₂ ≤ 1
      · simp only [ht2, ↓reduceIte]
        by_cases hpinf : p = ∞
        · simp [hpinf, hle]
        · simp only [hpinf, ↓reduceIte]
          have ⟨hlo, _⟩ := phiModulus_exp_bounds hp hpinf
          exact Real.rpow_le_rpow h1.le hle (by linarith)
      · simp only [ht2, ↓reduceIte]
        have ht2_gt : 1 < t₂ := not_le.mp ht2
        have h1le : (1 : ℝ) ≤ t₂ ^ ((2 : ℝ) / 3) :=
          Real.one_le_rpow ht2_gt.le (by norm_num)
        by_cases hpinf : p = ∞
        · simp only [hpinf, ↓reduceIte]; exact ht1.trans h1le
        · simp only [hpinf, ↓reduceIte]
          have ⟨hlo, _⟩ := phiModulus_exp_bounds hp hpinf
          have hle1 : t₁ ^ ((1 : ℝ) / (1 + 1 / p.toReal)) ≤ 1 :=
            Real.rpow_le_one h1.le ht1 (by linarith)
          exact hle1.trans h1le
    · have ht2 : ¬ t₂ ≤ 1 := by linarith
      simp only [ht1, ht2, ↓reduceIte]
      exact Real.rpow_le_rpow h1.le hle (by norm_num)

private theorem phiModulus_mul_le {p : ℝ≥0∞} (hp : 1 ≤ p) {b t : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t) :
    phiModulus p (b * t) ≤ b * phiModulus p t := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp [phiModulus]
  have hbtpos : 0 < b * t := mul_pos (lt_of_lt_of_le zero_lt_one hb) htpos
  unfold phiModulus
  have hnt : ¬ t ≤ 0 := not_le.mpr htpos
  have hnbt : ¬ b * t ≤ 0 := not_le.mpr hbtpos
  simp only [hnt, hnbt, ↓reduceIte]
  by_cases ht1 : t ≤ 1
  · simp only [ht1, ↓reduceIte]
    by_cases hbt1 : b * t ≤ 1
    · simp only [hbt1, ↓reduceIte]
      by_cases hpinf : p = ∞
      · simp [hpinf]
      · simp only [hpinf, ↓reduceIte]
        have ⟨_, hhi⟩ := phiModulus_exp_bounds hp hpinf
        rw [Real.mul_rpow (by linarith) htpos.le]
        have hbpow : b ^ ((1 : ℝ) / (1 + 1 / p.toReal)) ≤ b := by
          calc b ^ ((1 : ℝ) / (1 + 1 / p.toReal))
              ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb hhi
            _ = b := Real.rpow_one b
        exact mul_le_mul_of_nonneg_right hbpow (Real.rpow_nonneg htpos.le _)
    · simp only [hbt1, ↓reduceIte]
      have hbt_gt : 1 < b * t := not_le.mp hbt1
      have h1 : (b * t) ^ ((2 : ℝ) / 3) ≤ b * t := by
        calc (b * t) ^ ((2 : ℝ) / 3)
            ≤ (b * t) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbt_gt.le (by norm_num)
          _ = b * t := Real.rpow_one _
      by_cases hpinf : p = ∞
      · simp only [hpinf, ↓reduceIte]; exact h1
      · simp only [hpinf, ↓reduceIte]
        have ⟨_, hhi⟩ := phiModulus_exp_bounds hp hpinf
        have ht_le : t ≤ t ^ ((1 : ℝ) / (1 + 1 / p.toReal)) := by
          calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
            _ ≤ t ^ ((1 : ℝ) / (1 + 1 / p.toReal)) :=
              Real.rpow_le_rpow_of_exponent_ge htpos ht1 hhi
        exact h1.trans (mul_le_mul_of_nonneg_left ht_le (by linarith))
  · have hbt_gt : ¬ b * t ≤ 1 := by
      have : 1 < t := not_le.mp ht1
      nlinarith
    simp only [ht1, hbt_gt, ↓reduceIte]
    rw [Real.mul_rpow (by linarith) htpos.le]
    have hbpow : b ^ ((2 : ℝ) / 3) ≤ b := by
      calc b ^ ((2 : ℝ) / 3)
          ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
        _ = b := Real.rpow_one b
    exact mul_le_mul_of_nonneg_right hbpow (Real.rpow_nonneg htpos.le _)

/-! ## Section 2: 1D densities `ρU`, `ρZ`, $C^1$ transport `r1`, and convex excess `psi1` -/

private def ρU (u : ℝ) : ℝ :=
  if |u| ≤ 1 then 1 / 2 else 0

private def ρZ (a z : ℝ) : ℝ :=
  (1 / 2) * min 1 (max 0 ((1 + a - |z|) / (2 * a)))

private def r1 (a z : ℝ) : ℝ :=
  if z < -(1 + a) then -1
  else if z < -(1 - a) then -1 + (1 + a + z) ^ 2 / (4 * a)
  else if z ≤ 1 - a then z
  else if z ≤ 1 + a then 1 - (1 + a - z) ^ 2 / (4 * a)
  else 1

private def q1 (a u : ℝ) : ℝ :=
  if u < -1 then -(1 + a)
  else if u < -(1 - a) then -(1 - a) - 2 * a * (1 - Real.sqrt (1 - (-u - (1 - a)) / a))
  else if u ≤ 1 - a then u
  else if u ≤ 1 then (1 - a) + 2 * a * (1 - Real.sqrt (1 - (u - (1 - a)) / a))
  else 1 + a

private def psi1 (a u : ℝ) : ℝ :=
  2 * a * (1 - Real.sqrt (max 0 (1 - max 0 (|u| - (1 - a)) / a)))

private theorem ρU_nonneg (u : ℝ) : 0 ≤ ρU u := by
  unfold ρU; split_ifs <;> norm_num

private theorem ρU_even (u : ℝ) : ρU (-u) = ρU u := by
  simp [ρU]

private theorem measurable_ρU : Measurable ρU := by
  unfold ρU
  exact Measurable.ite (measurableSet_le measurable_abs measurable_const)
    measurable_const measurable_const

private theorem ρZ_nonneg (a z : ℝ) : 0 ≤ ρZ a z := by
  unfold ρZ
  have : 0 ≤ min (1 : ℝ) (max 0 ((1 + a - |z|) / (2 * a))) :=
    le_min zero_le_one (le_max_left _ _)
  linarith

private theorem ρZ_le_half (a z : ℝ) : ρZ a z ≤ 1 / 2 := by
  unfold ρZ
  have : min (1 : ℝ) (max 0 ((1 + a - |z|) / (2 * a))) ≤ 1 := min_le_left _ _
  linarith

private theorem ρZ_even (a z : ℝ) : ρZ a (-z) = ρZ a z := by
  simp [ρZ]

private theorem continuous_ρZ (a : ℝ) : Continuous (ρZ a) := by
  unfold ρZ
  fun_prop

private theorem ρZ_eq_half {a z : ℝ} (ha : 0 < a) (hz : |z| ≤ 1 - a) :
    ρZ a z = 1 / 2 := by
  unfold ρZ
  have h1 : 1 ≤ (1 + a - |z|) / (2 * a) := by
    rw [one_le_div (by linarith)]
    linarith
  rw [max_eq_right (by linarith), min_eq_left h1, mul_one]

private theorem ρZ_eq_linear {a z : ℝ} (ha : 0 < a) (hz1 : 1 - a ≤ |z|) (hz2 : |z| ≤ 1 + a) :
    ρZ a z = (1 + a - |z|) / (4 * a) := by
  unfold ρZ
  have h0 : 0 ≤ (1 + a - |z|) / (2 * a) := div_nonneg (by linarith) (by linarith)
  have h1 : (1 + a - |z|) / (2 * a) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rw [max_eq_right h0, min_eq_right h1]
  ring

private theorem ρZ_eq_zero {a z : ℝ} (ha : 0 < a) (hz : 1 + a ≤ |z|) :
    ρZ a z = 0 := by
  unfold ρZ
  have h0 : (1 + a - |z|) / (2 * a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left h0, min_eq_right zero_le_one, mul_zero]

private theorem ρZ_pos_iff {a z : ℝ} (ha : 0 < a) : 0 < ρZ a z ↔ |z| < 1 + a := by
  constructor
  · intro hpos
    by_contra h
    push Not at h
    have := ρZ_eq_zero ha h
    linarith
  · intro hlt
    unfold ρZ
    have hpos : 0 < (1 + a - |z|) / (2 * a) := div_pos (by linarith) (by linarith)
    have hmin : 0 < min (1 : ℝ) (max 0 ((1 + a - |z|) / (2 * a))) :=
      lt_min zero_lt_one (lt_max_of_lt_right hpos)
    linarith

private theorem concaveOn_ρZ {a : ℝ} (ha : 0 < a) :
    ConcaveOn ℝ (Set.Ioo (-(1 + a)) (1 + a)) (ρZ a) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  have hformula : ∀ w ∈ Set.Ioo (-(1 + a)) (1 + a),
      ρZ a w = min (1 / 2 : ℝ) ((1 + a - |w|) / (4 * a)) := by
    intro w hw
    have hwabs : |w| < 1 + a := abs_lt.mpr hw
    by_cases hle : |w| ≤ 1 - a
    · rw [ρZ_eq_half ha hle, min_eq_left]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    · push Not at hle
      rw [ρZ_eq_linear ha hle.le hwabs.le, min_eq_right]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
  have hmem : α • x + β • y ∈ Set.Ioo (-(1 + a)) (1 + a) :=
    (convex_Ioo _ _) hx hy hα hβ hαβ
  rw [hformula x hx, hformula y hy, hformula _ hmem]
  simp only [smul_eq_mul]
  refine le_min ?_ ?_
  · calc α * min (1 / 2) ((1 + a - |x|) / (4 * a)) + β * min (1 / 2) ((1 + a - |y|) / (4 * a))
        ≤ α * (1 / 2) + β * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hα)
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hβ)
      _ = 1 / 2 := by rw [← add_mul, hαβ, one_mul]
  · have habs : |α * x + β * y| ≤ α * |x| + β * |y| := by
      calc |α * x + β * y| ≤ |α * x| + |β * y| := abs_add_le _ _
        _ = α * |x| + β * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    calc α * min (1 / 2) ((1 + a - |x|) / (4 * a)) + β * min (1 / 2) ((1 + a - |y|) / (4 * a))
        ≤ α * ((1 + a - |x|) / (4 * a)) + β * ((1 + a - |y|) / (4 * a)) :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hα)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ)
      _ = (1 + a - (α * |x| + β * |y|)) / (4 * a) := by
          have : α * (1 + a) + β * (1 + a) = 1 + a := by rw [← add_mul, hαβ, one_mul]
          field_simp [ha.ne']
          linarith
      _ ≤ (1 + a - |α * x + β * y|) / (4 * a) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)

private theorem concaveOn_log_ρZ {a : ℝ} (ha : 0 < a) :
    ConcaveOn ℝ (Set.Ioo (-(1 + a)) (1 + a)) (fun z => Real.log (ρZ a z)) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  have hxpos : 0 < ρZ a x := (ρZ_pos_iff ha).mpr (abs_lt.mpr hx)
  have hypos : 0 < ρZ a y := (ρZ_pos_iff ha).mpr (abs_lt.mpr hy)
  have h2 := (concaveOn_ρZ ha).2 hx hy hα hβ hαβ
  simp only [smul_eq_mul] at h2 ⊢
  set m : ℝ := α * ρZ a x + β * ρZ a y
  have hmpos : 0 < m := by
    dsimp only [m]
    rcases hα.eq_or_lt with rfl | hαp
    · rw [zero_add] at hαβ; rw [hαβ, zero_mul, zero_add, one_mul]; exact hypos
    · exact add_pos_of_pos_of_nonneg (mul_pos hαp hxpos) (mul_nonneg hβ hypos.le)
  have hlogx : Real.log (ρZ a x / m) ≤ ρZ a x / m - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hxpos hmpos)
  have hlogy : Real.log (ρZ a y / m) ≤ ρZ a y / m - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hypos hmpos)
  rw [Real.log_div hxpos.ne' hmpos.ne'] at hlogx
  rw [Real.log_div hypos.ne' hmpos.ne'] at hlogy
  have h1 : α * Real.log (ρZ a x) + β * Real.log (ρZ a y) ≤ Real.log m := by
    have hmul : α * (Real.log (ρZ a x) - Real.log m) + β * (Real.log (ρZ a y) - Real.log m) ≤
        α * (ρZ a x / m - 1) + β * (ρZ a y / m - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hlogx hα) (mul_le_mul_of_nonneg_left hlogy hβ)
    have hrhs : α * (ρZ a x / m - 1) + β * (ρZ a y / m - 1) = 0 := by
      have : α * (ρZ a x / m) + β * (ρZ a y / m) = m / m := by dsimp [m]; ring
      rw [mul_sub, mul_sub, mul_one, mul_one]
      have : α * (ρZ a x / m) - α + (β * (ρZ a y / m) - β) = m / m - (α + β) := by
        dsimp [m]; ring
      rw [this, div_self hmpos.ne', hαβ, sub_self]
    have hlhs : α * (Real.log (ρZ a x) - Real.log m) + β * (Real.log (ρZ a y) - Real.log m) =
        α * Real.log (ρZ a x) + β * Real.log (ρZ a y) - Real.log m := by
      calc α * (Real.log (ρZ a x) - Real.log m) + β * (Real.log (ρZ a y) - Real.log m)
          = α * Real.log (ρZ a x) + β * Real.log (ρZ a y) - (α + β) * Real.log m := by ring
        _ = α * Real.log (ρZ a x) + β * Real.log (ρZ a y) - Real.log m := by rw [hαβ, one_mul]
    linarith
  exact h1.trans (Real.log_le_log hmpos h2)

/-! ### Piecewise evaluation lemmas for `r1` -/

private theorem r1_of_le_neg_add {a z : ℝ} (ha : 0 < a) (hz : z ≤ -(1 + a)) :
    r1 a z = -1 := by
  unfold r1
  rcases lt_or_eq_of_le hz with hlt | rfl
  · simp only [hlt, ↓reduceIte]
  · have hlt2 : -(1 + a) < -(1 - a) := by linarith
    simp only [lt_irrefl, hlt2, ↓reduceIte]
    ring

private theorem r1_of_neg_outer {a z : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h1 : -(1 + a) ≤ z) (h2 : z ≤ -(1 - a)) :
    r1 a z = -1 + (1 + a + z) ^ 2 / (4 * a) := by
  unfold r1
  have hn1 : ¬ z < -(1 + a) := not_lt.mpr h1
  simp only [hn1, ↓reduceIte]
  rcases lt_or_eq_of_le h2 with hlt | rfl
  · simp only [hlt, ↓reduceIte]
  · have hle : -(1 - a) ≤ 1 - a := by linarith
    simp only [lt_irrefl, hle, ↓reduceIte]
    field_simp [ha.ne']
    ring

private theorem r1_of_mid {a z : ℝ} (ha : 0 < a)
    (h1 : -(1 - a) ≤ z) (h2 : z ≤ 1 - a) :
    r1 a z = z := by
  unfold r1
  have hn1 : ¬ z < -(1 + a) := by linarith
  have hn2 : ¬ z < -(1 - a) := not_lt.mpr h1
  simp only [hn1, hn2, h2, ↓reduceIte]

private theorem r1_of_pos_outer {a z : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h1 : 1 - a ≤ z) (h2 : z ≤ 1 + a) :
    r1 a z = 1 - (1 + a - z) ^ 2 / (4 * a) := by
  unfold r1
  have hn1 : ¬ z < -(1 + a) := by linarith
  have hn2 : ¬ z < -(1 - a) := by linarith
  simp only [hn1, hn2, ↓reduceIte]
  rcases lt_or_eq_of_le h1 with hlt | rfl
  · have hn3 : ¬ z ≤ 1 - a := not_le.mpr hlt
    simp [hn3, h2]
  · simp only [le_refl, ↓reduceIte]
    field_simp [ha.ne']
    ring

private theorem r1_of_ge_add {a z : ℝ} (ha : 0 < a) (ha1 : a < 1) (hz : 1 + a ≤ z) :
    r1 a z = 1 := by
  unfold r1
  have hn1 : ¬ z < -(1 + a) := by linarith
  have hn2 : ¬ z < -(1 - a) := by linarith
  have hn3 : ¬ z ≤ 1 - a := by linarith
  simp only [hn1, hn2, hn3, ↓reduceIte]
  rcases lt_or_eq_of_le hz with hlt | rfl
  · have hn4 : ¬ z ≤ 1 + a := not_le.mpr hlt
    simp [hn4]
  · simp

private theorem hasDerivAt_glue {f g₁ g₂ : ℝ → ℝ} {c d : ℝ}
    (h1 : f =ᶠ[𝓝[Set.Iic c] c] g₁) (h2 : f =ᶠ[𝓝[Set.Ici c] c] g₂)
    (hc1 : f c = g₁ c) (hc2 : f c = g₂ c)
    (hd1 : HasDerivAt g₁ d c) (hd2 : HasDerivAt g₂ d c) :
    HasDerivAt f d c := by
  have hleftD : HasDerivWithinAt f d (Set.Iic c) c :=
    hd1.hasDerivWithinAt.congr_of_eventuallyEq h1 hc1
  have hrightD : HasDerivWithinAt f d (Set.Ici c) c :=
    hd2.hasDerivWithinAt.congr_of_eventuallyEq h2 hc2
  have hunion : Set.Iic c ∪ Set.Ici c = Set.univ := Set.Iic_union_Ici
  have h := hleftD.union hrightD
  rw [hunion, hasDerivWithinAt_univ] at h
  exact h

private theorem hasDerivAt_r1 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (z : ℝ) :
    HasDerivAt (r1 a) (2 * ρZ a z) z := by
  have hleft : ∀ x, HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 x := fun x => hasDerivAt_const x (-1)
  have hright : ∀ x, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := fun x => hasDerivAt_const x 1
  have hmid : ∀ x, HasDerivAt (fun t : ℝ => t) 1 x := fun x => hasDerivAt_id x
  have hnegQ : ∀ x, HasDerivAt (fun t => -1 + (1 + a + t) ^ 2 / (4 * a))
      ((1 + a + x) / (2 * a)) x := by
    intro x
    have h1 : HasDerivAt (fun t => 1 + a + t) 1 x := by
      have h0 : HasDerivAt (fun t : ℝ => 1 + a + t) (0 + 1) x :=
        (hasDerivAt_const x (1 + a)).add (hasDerivAt_id x)
      rwa [zero_add] at h0
    have h2 : HasDerivAt (fun t => (1 + a + t) ^ 2) (2 * (1 + a + x) ^ 1 * 1) x := h1.pow 2
    have h3 := (hasDerivAt_const x (-1 : ℝ)).add (h2.div_const (4 * a))
    convert h3 using 1
    field_simp [ha.ne']; ring
  have hposQ : ∀ x, HasDerivAt (fun t => 1 - (1 + a - t) ^ 2 / (4 * a))
      ((1 + a - x) / (2 * a)) x := by
    intro x
    have h1 : HasDerivAt (fun t => 1 + a - t) (-1) x := by
      have h0 : HasDerivAt (fun t : ℝ => 1 + a - t) (0 - 1) x :=
        (hasDerivAt_const x (1 + a)).sub (hasDerivAt_id x)
      rwa [zero_sub] at h0
    have h2 : HasDerivAt (fun t => (1 + a - t) ^ 2) (2 * (1 + a - x) ^ 1 * (-1)) x := h1.pow 2
    have h3 := (hasDerivAt_const x (1 : ℝ)).sub (h2.div_const (4 * a))
    convert h3 using 1
    field_simp [ha.ne']; ring
  by_cases h1 : z < -(1 + a)
  · have hρ : 2 * ρZ a z = 0 := by
      rw [ρZ_eq_zero ha (by rw [abs_of_neg (by linarith)]; linarith)]; ring
    rw [hρ]
    refine (hleft z).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with t (ht : t < -(1 + a))
    exact r1_of_le_neg_add ha ht.le
  · push Not at h1
    rcases h1.eq_or_lt with rfl | h1lt
    · have hρ : 2 * ρZ a (-(1 + a)) = 0 := by
        rw [ρZ_eq_zero ha (by rw [abs_neg, abs_of_pos (by linarith)])]; ring
      rw [hρ]
      have hd2 : HasDerivAt (fun t => -1 + (1 + a + t) ^ 2 / (4 * a)) 0 (-(1 + a)) := by
        convert hnegQ (-(1 + a)) using 1; ring
      refine hasDerivAt_glue ?_ ?_ (r1_of_le_neg_add ha le_rfl)
        (r1_of_neg_outer ha ha1 le_rfl (by linarith)) (hleft _) hd2
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ -(1 + a))
        exact r1_of_le_neg_add ha ht
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show -(1 + a) < -(1 - a) by linarith)),
          self_mem_nhdsWithin] with t (ht1 : t < -(1 - a)) (ht2 : -(1 + a) ≤ t)
        exact r1_of_neg_outer ha ha1 ht2 ht1.le
    · by_cases h2 : z < -(1 - a)
      · have hρ : 2 * ρZ a z = (1 + a + z) / (2 * a) := by
          have hzabs : |z| = -z := abs_of_neg (by linarith)
          rw [ρZ_eq_linear ha (by rw [hzabs]; linarith) (by rw [hzabs]; linarith), hzabs]; ring
        rw [hρ]
        refine (hnegQ z).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h1lt h2] with t ⟨ht1, ht2⟩
        exact r1_of_neg_outer ha ha1 ht1.le ht2.le
      · push Not at h2
        rcases h2.eq_or_lt with rfl | h2lt
        · have hρ : 2 * ρZ a (-(1 - a)) = 1 := by
            rw [ρZ_eq_half ha (by rw [abs_neg, abs_of_pos (by linarith)])]; ring
          rw [hρ]
          have hd1 : HasDerivAt (fun t => -1 + (1 + a + t) ^ 2 / (4 * a)) 1 (-(1 - a)) := by
            convert hnegQ (-(1 - a)) using 1; field_simp [ha.ne']; ring
          refine hasDerivAt_glue ?_ ?_ (r1_of_neg_outer ha ha1 (by linarith) le_rfl)
            (r1_of_mid ha le_rfl (by linarith)) hd1 (hmid _)
          · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show -(1 + a) < -(1 - a) by linarith)),
              self_mem_nhdsWithin] with t (ht1 : -(1 + a) < t) (ht2 : t ≤ -(1 - a))
            exact r1_of_neg_outer ha ha1 ht1.le ht2
          · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show -(1 - a) < 1 - a by linarith)),
              self_mem_nhdsWithin] with t (ht1 : t < 1 - a) (ht2 : -(1 - a) ≤ t)
            exact r1_of_mid ha ht2 ht1.le
        · by_cases h3 : z < 1 - a
          · have hρ : 2 * ρZ a z = 1 := by
              rw [ρZ_eq_half ha (abs_le.mpr ⟨h2lt.le, h3.le⟩)]; ring
            rw [hρ]
            refine (hmid z).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds h2lt h3] with t ⟨ht1, ht2⟩
            exact r1_of_mid ha ht1.le ht2.le
          · push Not at h3
            rcases h3.eq_or_lt with rfl | h3lt
            · have hρ : 2 * ρZ a (1 - a) = 1 := by
                rw [ρZ_eq_half ha (by rw [abs_of_pos (by linarith)])]; ring
              rw [hρ]
              have hd2 : HasDerivAt (fun t => 1 - (1 + a - t) ^ 2 / (4 * a)) 1 (1 - a) := by
                convert hposQ (1 - a) using 1; field_simp [ha.ne']; ring
              refine hasDerivAt_glue ?_ ?_ (r1_of_mid ha (by linarith) le_rfl)
                (r1_of_pos_outer ha ha1 le_rfl (by linarith)) (hmid _) hd2
              · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show -(1 - a) < 1 - a by linarith)),
                  self_mem_nhdsWithin] with t (ht1 : -(1 - a) < t) (ht2 : t ≤ 1 - a)
                exact r1_of_mid ha ht1.le ht2
              · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show 1 - a < 1 + a by linarith)),
                  self_mem_nhdsWithin] with t (ht1 : t < 1 + a) (ht2 : 1 - a ≤ t)
                exact r1_of_pos_outer ha ha1 ht2 ht1.le
            · by_cases h4 : z < 1 + a
              · have hρ : 2 * ρZ a z = (1 + a - z) / (2 * a) := by
                  have hzabs : |z| = z := abs_of_pos (by linarith)
                  rw [ρZ_eq_linear ha (by rw [hzabs]; linarith) (by rw [hzabs]; linarith), hzabs]
                  ring
                rw [hρ]
                refine (hposQ z).congr_of_eventuallyEq ?_
                filter_upwards [Ioo_mem_nhds h3lt h4] with t ⟨ht1, ht2⟩
                exact r1_of_pos_outer ha ha1 ht1.le ht2.le
              · push Not at h4
                rcases h4.eq_or_lt with rfl | h4lt
                · have hρ : 2 * ρZ a (1 + a) = 0 := by
                    rw [ρZ_eq_zero ha (by rw [abs_of_pos (by linarith)])]; ring
                  rw [hρ]
                  have hd1 : HasDerivAt (fun t => 1 - (1 + a - t) ^ 2 / (4 * a)) 0 (1 + a) := by
                    convert hposQ (1 + a) using 1; ring
                  refine hasDerivAt_glue ?_ ?_ (r1_of_pos_outer ha ha1 (by linarith) le_rfl)
                    (r1_of_ge_add ha ha1 le_rfl) hd1 (hright _)
                  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show 1 - a < 1 + a by linarith)),
                      self_mem_nhdsWithin] with t (ht1 : 1 - a < t) (ht2 : t ≤ 1 + a)
                    exact r1_of_pos_outer ha ha1 ht1.le ht2
                  · filter_upwards [self_mem_nhdsWithin] with t (ht : 1 + a ≤ t)
                    exact r1_of_ge_add ha ha1 ht
                · have hρ : 2 * ρZ a z = 0 := by
                    rw [ρZ_eq_zero ha (by rw [abs_of_pos (by linarith)]; linarith)]; ring
                  rw [hρ]
                  refine (hright z).congr_of_eventuallyEq ?_
                  filter_upwards [Ioi_mem_nhds h4lt] with t (ht : 1 + a < t)
                  exact r1_of_ge_add ha ha1 ht.le

private theorem continuous_r1 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : Continuous (r1 a) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_r1 ha ha1 z).continuousAt

private theorem monotone_r1 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : Monotone (r1 a) :=
  monotone_of_deriv_nonneg (fun z => (hasDerivAt_r1 ha ha1 z).differentiableAt)
    (fun z => by rw [(hasDerivAt_r1 ha ha1 z).deriv]; linarith [ρZ_nonneg a z])

private theorem strictMonoOn_r1 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    StrictMonoOn (r1 a) (Set.Icc (-(1 + a)) (1 + a)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_r1 ha ha1).continuousOn ?_
  intro z hz
  rw [interior_Icc] at hz
  rw [(hasDerivAt_r1 ha ha1 z).deriv]
  have hpos : 0 < ρZ a z := (ρZ_pos_iff ha).mpr (abs_lt.mpr hz)
  linarith

private theorem r1_odd {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (z : ℝ) : r1 a (-z) = -r1 a z := by
  by_cases h1 : z ≤ -(1 + a)
  · rw [r1_of_le_neg_add ha h1, r1_of_ge_add ha ha1 (by linarith)]; ring
  · push Not at h1
    by_cases h2 : z ≤ -(1 - a)
    · rw [r1_of_neg_outer ha ha1 h1.le h2, r1_of_pos_outer ha ha1 (by linarith) (by linarith)]
      ring
    · push Not at h2
      by_cases h3 : z ≤ 1 - a
      · rw [r1_of_mid ha h2.le h3, r1_of_mid ha (by linarith) (by linarith)]
      · push Not at h3
        by_cases h4 : z ≤ 1 + a
        · rw [r1_of_pos_outer ha ha1 h3.le h4, r1_of_neg_outer ha ha1 (by linarith) (by linarith)]
          ring
        · push Not at h4
          rw [r1_of_ge_add ha ha1 h4.le, r1_of_le_neg_add ha (by linarith)]

private theorem abs_r1_le_one {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (z : ℝ) : |r1 a z| ≤ 1 := by
  rw [abs_le]
  have hmono := monotone_r1 ha ha1
  constructor
  · by_cases h : z ≤ -(1 + a)
    · rw [r1_of_le_neg_add ha h]
    · push Not at h
      calc -1 = r1 a (-(1 + a)) := (r1_of_le_neg_add ha le_rfl).symm
        _ ≤ r1 a z := hmono h.le
  · by_cases h : 1 + a ≤ z
    · rw [r1_of_ge_add ha ha1 h]
    · push Not at h
      calc r1 a z ≤ r1 a (1 + a) := hmono h.le
        _ = 1 := r1_of_ge_add ha ha1 le_rfl

private theorem r1_q1 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    r1 a (q1 a u) = u ∧ -(1 + a) ≤ q1 a u ∧ q1 a u ≤ 1 + a := by
  unfold q1
  have hnu1 : ¬ u < -1 := not_lt.mpr hu1
  simp only [hnu1, ↓reduceIte]
  by_cases h1 : u < -(1 - a)
  · simp only [h1, ↓reduceIte]
    set t : ℝ := 1 - (-u - (1 - a)) / a
    have ht0 : 0 ≤ t := by
      dsimp only [t]; rw [sub_nonneg, div_le_one ha]; linarith
    have ht1 : t < 1 := by
      dsimp only [t]; rw [sub_lt_self_iff]; exact div_pos (by linarith) ha
    have hsq0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hsq1 : Real.sqrt t < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; simpa using ht1
    set z : ℝ := -(1 - a) - 2 * a * (1 - Real.sqrt t)
    have hz_lo : -(1 + a) ≤ z := by dsimp only [z]; nlinarith
    have hz_hi : z ≤ -(1 - a) := by dsimp only [z]; nlinarith
    refine ⟨?_, hz_lo, by linarith⟩
    rw [r1_of_neg_outer ha ha1 hz_lo hz_hi]
    have hsum : 1 + a + z = 2 * a * Real.sqrt t := by dsimp only [z]; ring
    rw [hsum, mul_pow, Real.sq_sqrt ht0]
    dsimp only [t]; field_simp [ha.ne']; ring
  · simp only [h1, ↓reduceIte]
    push Not at h1
    by_cases h2 : u ≤ 1 - a
    · simp only [h2, ↓reduceIte]
      exact ⟨r1_of_mid ha h1 h2, by linarith, by linarith⟩
    · simp only [h2, hu2, ↓reduceIte]
      push Not at h2
      set t : ℝ := 1 - (u - (1 - a)) / a
      have ht0 : 0 ≤ t := by
        dsimp only [t]; rw [sub_nonneg, div_le_one ha]; linarith
      have ht1 : t < 1 := by
        dsimp only [t]; rw [sub_lt_self_iff]; exact div_pos (by linarith) ha
      have hsq0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      have hsq1 : Real.sqrt t < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; simpa using ht1
      set z : ℝ := (1 - a) + 2 * a * (1 - Real.sqrt t)
      have hz_lo : 1 - a ≤ z := by dsimp only [z]; nlinarith
      have hz_hi : z ≤ 1 + a := by dsimp only [z]; nlinarith
      refine ⟨?_, by linarith, hz_hi⟩
      rw [r1_of_pos_outer ha ha1 hz_lo hz_hi]
      have hdiff : 1 + a - z = 2 * a * Real.sqrt t := by dsimp only [z]; ring
      rw [hdiff, mul_pow, Real.sq_sqrt ht0]
      dsimp only [t]; field_simp [ha.ne']; ring

private theorem r1_le_iff_le_q1 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {t : ℝ}
    (ht1 : -1 < t) (ht2 : t < 1) (z : ℝ) :
    r1 a z ≤ t ↔ z ≤ q1 a t := by
  obtain ⟨hrq, hqlo, hqhi⟩ := r1_q1 ha ha1 ht1.le ht2.le
  have hmono := monotone_r1 ha ha1
  have hstrict := strictMonoOn_r1 ha ha1
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    by_cases hz : z ≤ 1 + a
    · have hlt : r1 a (q1 a t) < r1 a z := hstrict ⟨hqlo, hqhi⟩ ⟨by linarith, hz⟩ hgt
      linarith
    · push Not at hz
      rw [r1_of_ge_add ha ha1 hz.le] at hle
      linarith
  · intro hle
    calc r1 a z ≤ r1 a (q1 a t) := hmono hle
      _ = t := hrq

private theorem intervalIntegral_ρZ {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (b c : ℝ) :
    (∫ z in b..c, ρZ a z) = (r1 a c - r1 a b) / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc b c, HasDerivAt (fun t => r1 a t / 2) (ρZ a x) x := fun x _ => by
    have := (hasDerivAt_r1 ha ha1 x).div_const 2
    convert this using 1; ring
  have hint : IntervalIntegrable (ρZ a) volume b c :=
    (continuous_ρZ a).intervalIntegrable b c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private theorem integrable_ρU : Integrable ρU volume := by
  have h : ρU = (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 2 : ℝ)) := by
    funext u; simp [ρU, Set.indicator, abs_le]
  rw [h]
  exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

private theorem integral_ρU : (∫ u, ρU u) = 1 := by
  have h : ρU = (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 2 : ℝ)) := by
    funext u; simp [ρU, Set.indicator, abs_le]
  rw [h, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private theorem integral_ρU_sq : (∫ u, u ^ 2 * ρU u) = 1 / 3 := by
  have h : (fun u : ℝ => u ^ 2 * ρU u) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun u => u ^ 2 * (1 / 2)) := by
    funext u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hu]; simp [ρU, abs_le, hu.1, hu.2]
    · rw [Set.indicator_of_notMem hu]
      have hna : ¬ |u| ≤ 1 := by rw [abs_le]; exact hu
      simp [ρU, hna]
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_mul_const, integral_pow]
  norm_num

private theorem integrable_ρZ {a : ℝ} (ha : 0 < a) : Integrable (ρZ a) volume := by
  have h : ρZ a = (Set.Icc (-(1 + a)) (1 + a)).indicator (ρZ a) := by
    funext z
    by_cases hz : z ∈ Set.Icc (-(1 + a)) (1 + a)
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have habs : 1 + a ≤ |z| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
        rcases hz with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact ρZ_eq_zero ha habs
  rw [h]
  exact ((continuous_ρZ a).continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc

private theorem integral_ρZ {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : (∫ z, ρZ a z) = 1 := by
  have h : ρZ a = (Set.Icc (-(1 + a)) (1 + a)).indicator (ρZ a) := by
    funext z
    by_cases hz : z ∈ Set.Icc (-(1 + a)) (1 + a)
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have habs : 1 + a ≤ |z| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
        rcases hz with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact ρZ_eq_zero ha habs
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral_ρZ ha ha1,
    r1_of_ge_add ha ha1 le_rfl, r1_of_le_neg_add ha le_rfl]
  norm_num

private theorem integral_ρZ_Iic {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {c : ℝ}
    (hc1 : -(1 + a) ≤ c) :
    (∫ z in Set.Iic c, ρZ a z) = (r1 a c + 1) / 2 := by
  have h : (Set.Iic c).indicator (ρZ a) = (Set.Icc (-(1 + a)) c).indicator (ρZ a) := by
    funext z
    by_cases hzc : z ≤ c
    · by_cases hzlo : -(1 + a) ≤ z
      · have hmem : z ∈ Set.Icc (-(1 + a)) c := ⟨hzlo, hzc⟩
        rw [Set.indicator_of_mem hzc, Set.indicator_of_mem hmem]
      · have hnot : z ∉ Set.Icc (-(1 + a)) c := fun hm => hzlo hm.1
        rw [Set.indicator_of_mem hzc, Set.indicator_of_notMem hnot]
        push Not at hzlo
        exact ρZ_eq_zero ha (by rw [abs_of_neg (by linarith)]; linarith)
    · have hnot : z ∉ Set.Icc (-(1 + a)) c := fun hm => hzc hm.2
      rw [Set.indicator_of_notMem hzc, Set.indicator_of_notMem hnot]
  rw [← integral_indicator measurableSet_Iic, h, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc1,
    intervalIntegral_ρZ ha ha1, r1_of_le_neg_add ha le_rfl]
  ring

private def μU1 : Measure ℝ := LogConcaveEntropy278.densityMeasure volume ρU

private def μZ1 (a : ℝ) : Measure ℝ := LogConcaveEntropy278.densityMeasure volume (ρZ a)

private theorem prob_μU1 : IsProbabilityMeasure μU1 := by
  constructor
  rw [μU1, LogConcaveEntropy278.densityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_ρU (ae_of_all _ ρU_nonneg),
    integral_ρU, ENNReal.ofReal_one]

private theorem prob_μZ1 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : IsProbabilityMeasure (μZ1 a) := by
  constructor
  rw [μZ1, LogConcaveEntropy278.densityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_ρZ ha) (ae_of_all _ (ρZ_nonneg a)),
    integral_ρZ ha ha1, ENNReal.ofReal_one]

private theorem map_r1_μZ1 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (μZ1 a).map (r1 a) = μU1 := by
  have : IsProbabilityMeasure (μZ1 a) := prob_μZ1 ha ha1
  have : IsProbabilityMeasure μU1 := prob_μU1
  have : IsProbabilityMeasure ((μZ1 a).map (r1 a)) :=
    ⟨by rw [Measure.map_apply (continuous_r1 ha ha1).measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply (continuous_r1 ha ha1).measurable measurableSet_Iic]
  have hμU_Iic : ∀ s : ℝ, μU1 (Set.Iic s) = ENNReal.ofReal (∫ u in Set.Iic s, ρU u) := fun s => by
    rw [μU1, LogConcaveEntropy278.densityMeasure, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal integrable_ρU.integrableOn (ae_of_all _ ρU_nonneg)]
  have hμZ_apply : ∀ S : Set ℝ, MeasurableSet S →
      μZ1 a S = ENNReal.ofReal (∫ z in S, ρZ a z) := fun S hS => by
    rw [μZ1, LogConcaveEntropy278.densityMeasure, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_ρZ ha).integrableOn
        (ae_of_all _ (ρZ_nonneg a))]
  by_cases ht_ge : 1 ≤ t
  · have hpre : r1 a ⁻¹' Set.Iic t = Set.univ := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact ((le_abs_self _).trans (abs_r1_le_one ha ha1 z)).trans ht_ge
    rw [hpre, measure_univ, hμU_Iic]
    have hind : (Set.Iic t).indicator ρU = ρU := by
      funext u
      by_cases hu : u ≤ t
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]
        have hna : ¬ |u| ≤ 1 := by rw [abs_le]; intro h; linarith
        simp [ρU, hna]
    rw [← integral_indicator measurableSet_Iic, hind, integral_ρU, ENNReal.ofReal_one]
  · push Not at ht_ge
    by_cases ht_le : t ≤ -1
    · have hU0 : μU1 (Set.Iic t) = 0 := by
        rw [hμU_Iic]
        have hzero : ∫ u in Set.Iic t, ρU u = 0 := by
          rw [integral_Iic_eq_integral_Iio]
          refine setIntegral_eq_zero_of_forall_eq_zero fun u (hu : u < t) => ?_
          have hna : ¬ |u| ≤ 1 := by rw [abs_le]; intro h; linarith
          simp [ρU, hna]
        rw [hzero, ENNReal.ofReal_zero]
      have hZ0 : μZ1 a (r1 a ⁻¹' Set.Iic t) = 0 := by
        rw [hμZ_apply _ ((continuous_r1 ha ha1).measurable measurableSet_Iic)]
        have hzero : ∫ z in r1 a ⁻¹' Set.Iic t, ρZ a z = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
          have hzt : r1 a z ≤ t := hz
          have hz_le : z ≤ -(1 + a) := by
            by_contra hgt
            push Not at hgt
            by_cases h1 : z ≤ 1 + a
            · have hlt := strictMonoOn_r1 ha ha1 ⟨le_rfl, by linarith⟩ ⟨hgt.le, h1⟩ hgt
              rw [r1_of_le_neg_add ha le_rfl] at hlt
              linarith
            · push Not at h1
              rw [r1_of_ge_add ha ha1 h1.le] at hzt
              linarith
          exact ρZ_eq_zero ha (by rw [abs_of_neg (by linarith)]; linarith)
        rw [hzero, ENNReal.ofReal_zero]
      rw [hU0, hZ0]
    · push Not at ht_le
      have hpre : r1 a ⁻¹' Set.Iic t = Set.Iic (q1 a t) := by
        ext z; exact r1_le_iff_le_q1 ha ha1 ht_le ht_ge z
      obtain ⟨hrq, hqlo, _⟩ := r1_q1 ha ha1 ht_le.le ht_ge.le
      rw [hpre, hμZ_apply _ measurableSet_Iic, integral_ρZ_Iic ha ha1 hqlo, hrq, hμU_Iic]
      congr 1
      have hind : (Set.Iic t).indicator ρU = (Set.Icc (-1 : ℝ) t).indicator (fun _ => (1 / 2 : ℝ)) := by
        funext u
        by_cases hut : u ≤ t
        · by_cases hu1 : -1 ≤ u
          · have hmem : u ∈ Set.Icc (-1 : ℝ) t := ⟨hu1, hut⟩
            rw [Set.indicator_of_mem hut, Set.indicator_of_mem hmem]
            have ha1u : |u| ≤ 1 := abs_le.mpr ⟨hu1, by linarith⟩
            simp [ρU, ha1u]
          · have hnot : u ∉ Set.Icc (-1 : ℝ) t := fun hm => hu1 hm.1
            rw [Set.indicator_of_mem hut, Set.indicator_of_notMem hnot]
            have hna : ¬ |u| ≤ 1 := by rw [abs_le]; intro h; linarith
            simp [ρU, hna]
        · have hnot : u ∉ Set.Icc (-1 : ℝ) t := fun hm => hut hm.2
          rw [Set.indicator_of_notMem hut, Set.indicator_of_notMem hnot]
      rw [← integral_indicator measurableSet_Iic, hind, integral_indicator measurableSet_Icc,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring

private theorem integral_ρZ_outer {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (∫ z, (if 1 - a < |z| then ρZ a z else 0)) = a := by
  have hsplit : (fun z : ℝ => if 1 - a < |z| then ρZ a z else 0) =
      fun z => (Set.Ico (-(1 + a)) (-(1 - a))).indicator (ρZ a) z +
        (Set.Ioc (1 - a) (1 + a)).indicator (ρZ a) z := by
    funext z
    by_cases h1 : z ∈ Set.Ico (-(1 + a)) (-(1 - a))
    · have h2 : z ∉ Set.Ioc (1 - a) (1 + a) := by
        simp only [Set.mem_Ioc, not_and_or, not_lt]; left; linarith [h1.2]
      have habs : 1 - a < |z| := by rw [abs_of_neg (by linarith [h1.2])]; linarith [h1.2]
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
      simp [habs]
    · by_cases h2 : z ∈ Set.Ioc (1 - a) (1 + a)
      · have habs : 1 - a < |z| := by rw [abs_of_pos (by linarith [h2.1])]; linarith [h2.1]
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
        simp [habs]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
        by_cases habs : 1 - a < |z|
        · simp only [habs, ↓reduceIte]
          have hge : 1 + a ≤ |z| := by
            by_contra hlt; push Not at hlt
            rcases lt_or_ge z 0 with hzneg | hzpos
            · rw [abs_of_neg hzneg] at habs hlt
              exact h1 ⟨by linarith, by linarith⟩
            · rw [abs_of_nonneg hzpos] at habs hlt
              exact h2 ⟨by linarith, by linarith⟩
          exact ρZ_eq_zero ha hge
        · simp [habs]
  have hi1 : Integrable ((Set.Ico (-(1 + a)) (-(1 - a))).indicator (ρZ a)) volume :=
    ((continuous_ρZ a).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator
      measurableSet_Ico
  have hi2 : Integrable ((Set.Ioc (1 - a) (1 + a)).indicator (ρZ a)) volume :=
    ((continuous_ρZ a).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc
  rw [hsplit, integral_add hi1 hi2, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ioc,
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral_ρZ ha ha1, intervalIntegral_ρZ ha ha1,
    r1_of_le_neg_add ha le_rfl, r1_of_ge_add ha ha1 le_rfl,
    r1_of_mid ha le_rfl (by linarith), r1_of_mid ha (by linarith) le_rfl]
  ring

private theorem integrable_ρZ_excess {a : ℝ} (ha : 0 < a) :
    Integrable (fun z => max 0 (|z| - (1 - a)) * ρZ a z) volume := by
  refine ((integrable_ρZ ha).const_mul (2 * a)).mono' ?_ (.of_forall fun z => ?_)
  · exact ((continuous_const.max (continuous_abs.sub continuous_const)).mul
      (continuous_ρZ a)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (ρZ_nonneg a z))]
    by_cases hz : |z| ≤ 1 + a
    · exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) (ρZ_nonneg a z)
    · push Not at hz
      rw [ρZ_eq_zero ha hz.le, mul_zero, mul_zero]

private theorem integral_ρZ_excess {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (∫ z, max 0 (|z| - (1 - a)) * ρZ a z) ≤ 2 * a ^ 2 := by
  have hint_outer : Integrable (fun z => 2 * a * (if 1 - a < |z| then ρZ a z else 0)) volume := by
    refine ((integrable_ρZ ha).const_mul (2 * a)).mono' ?_ (.of_forall fun z => ?_)
    · exact ((Measurable.ite (measurableSet_lt measurable_const measurable_abs)
        (continuous_ρZ a).measurable measurable_const).const_mul (2 * a)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg]
      · split_ifs
        · exact le_rfl
        · rw [mul_zero]; exact mul_nonneg (by linarith) (ρZ_nonneg a z)
      · split_ifs
        · exact mul_nonneg (by linarith) (ρZ_nonneg a z)
        · rw [mul_zero]
  calc (∫ z, max 0 (|z| - (1 - a)) * ρZ a z)
      ≤ ∫ z, 2 * a * (if 1 - a < |z| then ρZ a z else 0) := by
        refine integral_mono (integrable_ρZ_excess ha) hint_outer fun z => ?_
        by_cases h1 : 1 - a < |z|
        · simp only [h1, ↓reduceIte]
          by_cases h2 : |z| ≤ 1 + a
          · exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) (ρZ_nonneg a z)
          · push Not at h2
            rw [ρZ_eq_zero ha h2.le, mul_zero, mul_zero]
        · simp only [h1, ↓reduceIte, mul_zero]
          push Not at h1
          rw [max_eq_left (by linarith), zero_mul]
    _ = 2 * a * ∫ z, (if 1 - a < |z| then ρZ a z else 0) := integral_const_mul _ _
    _ = 2 * a ^ 2 := by rw [integral_ρZ_outer ha ha1]; ring

private theorem neg_log_two_mul_ρZ_nonneg (a z : ℝ) :
    0 ≤ -(Real.log (2 * ρZ a z)) * ρZ a z := by
  rcases (ρZ_nonneg a z).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
  · have hle : 2 * ρZ a z ≤ 1 := by linarith [ρZ_le_half a z]
    have hlog : Real.log (2 * ρZ a z) ≤ 0 := Real.log_nonpos (by linarith) hle
    exact mul_nonneg (neg_nonneg.mpr hlog) hpos.le

private theorem abs_mul_log_two_mul_ρZ_le (a z : ℝ) :
    |-(Real.log (2 * ρZ a z)) * ρZ a z| ≤ 1 / 2 := by
  rw [abs_of_nonneg (neg_log_two_mul_ρZ_nonneg a z)]
  rcases (ρZ_nonneg a z).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; norm_num
  · set t := 2 * ρZ a z
    have htpos : 0 < t := by dsimp [t]; linarith
    have htle : t ≤ 1 := by dsimp [t]; linarith [ρZ_le_half a z]
    have hlog_inv : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
    have hneg : -Real.log t ≤ t⁻¹ - 1 := by rwa [Real.log_inv] at hlog_inv
    have h1 : (-Real.log t) * t ≤ 1 := by
      calc (-Real.log t) * t ≤ (t⁻¹ - 1) * t := mul_le_mul_of_nonneg_right hneg htpos.le
        _ = 1 - t := by field_simp [htpos.ne']
        _ ≤ 1 := by linarith
    have heq : -(Real.log (2 * ρZ a z)) * ρZ a z = (-Real.log t) * t / 2 := by
      dsimp [t]; ring
    rw [heq]; linarith

private theorem integrable_ρZ_neg_log {a : ℝ} (ha : 0 < a) :
    Integrable (fun z => -(Real.log (2 * ρZ a z)) * ρZ a z) volume := by
  let S : Set ℝ := Set.Icc (-(1 + a)) (1 + a)
  have hS : MeasurableSet S := measurableSet_Icc
  have hsupp : (fun z => -(Real.log (2 * ρZ a z)) * ρZ a z) =
      S.indicator (fun z => -(Real.log (2 * ρZ a z)) * ρZ a z) := by
    funext z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have habs : 1 + a ≤ |z| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
        rcases hz with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [ρZ_eq_zero ha habs, mul_zero]
  rw [hsupp]
  have hdom : Integrable (S.indicator (fun _ : ℝ => (1 / 2 : ℝ))) volume :=
    (integrableOn_const (s := S) (C := (1 / 2 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator hS
  refine hdom.mono' ?_ (.of_forall fun z => ?_)
  · exact (((continuous_const.mul (continuous_ρZ a)).measurable.log.neg.mul
      (continuous_ρZ a).measurable).indicator hS).aestronglyMeasurable
  · by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.norm_eq_abs]
      exact abs_mul_log_two_mul_ρZ_le a z
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, norm_zero]

private theorem integral_ρZ_neg_log {a : ℝ} (ha : 0 < a) (ha4 : a ≤ 1 / 4) :
    a / 32 ≤ ∫ z, -(Real.log (2 * ρZ a z)) * ρZ a z := by
  let I : Set ℝ := Set.Icc (1 - a / 2) 1
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hlow : Integrable (I.indicator (fun _ => (1 / 16 : ℝ))) volume :=
    (integrableOn_const (s := I) (C := (1 / 16 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator hI_meas
  calc a / 32
      = ∫ z, I.indicator (fun _ => (1 / 16 : ℝ)) z := by
        rw [integral_indicator hI_meas, setIntegral_const, smul_eq_mul, Measure.real,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
    _ ≤ ∫ z, -(Real.log (2 * ρZ a z)) * ρZ a z := by
        refine integral_mono hlow (integrable_ρZ_neg_log ha) fun z => ?_
        by_cases hz : z ∈ I
        · rw [Set.indicator_of_mem hz]
          have hz_pos : 0 < z := by linarith [hz.1]
          have hz_abs : |z| = z := abs_of_pos hz_pos
          have hρ : ρZ a z = (1 + a - z) / (4 * a) := by
            rw [ρZ_eq_linear ha (by rw [hz_abs]; linarith [hz.1]) (by rw [hz_abs]; linarith [hz.2]),
              hz_abs]
          have h2ρ_lo : 1 / 2 ≤ 2 * ρZ a z := by
            rw [hρ]
            have h1 : 2 * ((1 + a - z) / (4 * a)) = (1 + a - z) / (2 * a) := by ring
            rw [h1, div_le_div_iff₀ (by norm_num) (by linarith)]
            linarith [hz.2]
          have h2ρ_hi : 2 * ρZ a z ≤ 3 / 4 := by
            rw [hρ]
            have h1 : 2 * ((1 + a - z) / (4 * a)) = (1 + a - z) / (2 * a) := by ring
            rw [h1, div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith [hz.1]
          have hlog : Real.log (2 * ρZ a z) ≤ -1 / 4 := by
            have := Real.log_le_sub_one_of_pos (show 0 < 2 * ρZ a z by linarith)
            linarith
          have hρ_lo : 1 / 4 ≤ ρZ a z := by linarith
          nlinarith
        · rw [Set.indicator_of_notMem hz]
          exact neg_log_two_mul_ρZ_nonneg a z

/-! ### Properties of `psi1` and pointwise bounds on `r1` -/

private theorem psi1_nonneg {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 ≤ psi1 a u := by
  unfold psi1
  have hle1 : max 0 (1 - max 0 (|u| - (1 - a)) / a) ≤ 1 := by
    refine max_le zero_le_one ?_
    have : 0 ≤ max 0 (|u| - (1 - a)) / a := div_nonneg (le_max_left _ _) ha.le
    linarith
  have hsq : Real.sqrt (max 0 (1 - max 0 (|u| - (1 - a)) / a)) ≤ 1 :=
    Real.sqrt_le_one.mpr hle1
  nlinarith

private theorem psi1_even (a u : ℝ) : psi1 a (-u) = psi1 a u := by
  simp [psi1]

private theorem continuous_psi1 (a : ℝ) : Continuous (psi1 a) := by
  unfold psi1
  fun_prop

private theorem convexOn_psi1 {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (psi1 a) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  have hxabs : |x| ≤ 1 := abs_le.mpr hx
  have hyabs : |y| ≤ 1 := abs_le.mpr hy
  let t : ℝ → ℝ := fun u => max 0 (|u| - (1 - a)) / a
  have ht_bounds : ∀ u, |u| ≤ 1 → 0 ≤ t u ∧ t u ≤ 1 := fun u hu => by
    refine ⟨div_nonneg (le_max_left _ _) ha.le, (div_le_one ha).mpr (max_le ha.le (by linarith))⟩
  have ⟨htx0, htx1⟩ := ht_bounds x hxabs
  have ⟨hty0, hty1⟩ := ht_bounds y hyabs
  have hcomb_abs : |α • x + β • y| ≤ 1 := by
    simp only [smul_eq_mul]
    calc |α * x + β * y| ≤ |α * x| + |β * y| := abs_add_le _ _
      _ = α * |x| + β * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      _ ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left hxabs hα)
        (mul_le_mul_of_nonneg_left hyabs hβ)
      _ = 1 := by linarith
  have ⟨htc0, htc1⟩ := ht_bounds (α • x + β • y) hcomb_abs
  have ht_conv : t (α • x + β • y) ≤ α * t x + β * t y := by
    dsimp only [t]
    simp only [smul_eq_mul]
    rw [show α * (max 0 (|x| - (1 - a)) / a) + β * (max 0 (|y| - (1 - a)) / a) =
        (α * max 0 (|x| - (1 - a)) + β * max 0 (|y| - (1 - a))) / a by ring]
    refine div_le_div_of_nonneg_right ?_ ha.le
    refine max_le (add_nonneg (mul_nonneg hα (le_max_left _ _)) (mul_nonneg hβ (le_max_left _ _))) ?_
    have habs : |α * x + β * y| ≤ α * |x| + β * |y| := by
      calc |α * x + β * y| ≤ |α * x| + |β * y| := abs_add_le _ _
        _ = α * |x| + β * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    have h1 : α * (|x| - (1 - a)) ≤ α * max 0 (|x| - (1 - a)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hα
    have h2 : β * (|y| - (1 - a)) ≤ β * max 0 (|y| - (1 - a)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hβ
    have h3 : α * (1 - a) + β * (1 - a) = 1 - a := by rw [← add_mul, hαβ, one_mul]
    linarith
  have hsqrt_conc : α * Real.sqrt (1 - t x) + β * Real.sqrt (1 - t y) ≤
      Real.sqrt (1 - t (α • x + β • y)) := by
    have h1 : α * Real.sqrt (1 - t x) + β * Real.sqrt (1 - t y) ≤
        Real.sqrt (α * (1 - t x) + β * (1 - t y)) := by
      refine Real.le_sqrt_of_sq_le ?_
      set sx : ℝ := Real.sqrt (1 - t x)
      set sy : ℝ := Real.sqrt (1 - t y)
      have hsqx : sx ^ 2 = 1 - t x := Real.sq_sqrt (by linarith)
      have hsqy : sy ^ 2 = 1 - t y := Real.sq_sqrt (by linarith)
      have hdiff : 0 ≤ α * β * (sx - sy) ^ 2 :=
        mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
      have hident : α * (1 - t x) + β * (1 - t y) - (α * sx + β * sy) ^ 2 =
          α * β * (sx - sy) ^ 2 := by
        rw [← hsqx, ← hsqy, show β = 1 - α by linarith]
        ring
      linarith
    have h2 : α * (1 - t x) + β * (1 - t y) ≤ 1 - t (α • x + β • y) := by
      have : α * 1 + β * 1 = 1 := by linarith
      linarith
    exact h1.trans (Real.sqrt_le_sqrt h2)
  have hpsi : ∀ u, |u| ≤ 1 → psi1 a u = 2 * a * (1 - Real.sqrt (1 - t u)) := fun u hu => by
    unfold psi1
    have hle : 0 ≤ 1 - max 0 (|u| - (1 - a)) / a := by
      have := (ht_bounds u hu).2; dsimp only [t] at this; linarith
    rw [max_eq_right hle]
  rw [hpsi _ hcomb_abs, hpsi _ hxabs, hpsi _ hyabs]
  simp only [smul_eq_mul] at hsqrt_conc ⊢
  have : α * (2 * a) + β * (2 * a) = 2 * a := by rw [← add_mul, hαβ, one_mul]
  nlinarith

private theorem psi1_r1 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {z : ℝ} (hz : |z| ≤ 1 + a) :
    psi1 a (r1 a z) = max 0 (|z| - (1 - a)) := by
  suffices hnonneg : ∀ w : ℝ, 0 ≤ w → w ≤ 1 + a →
      psi1 a (r1 a w) = max 0 (w - (1 - a)) by
    rcases le_total 0 z with hzp | hzn
    · rw [abs_of_nonneg hzp]; exact hnonneg z hzp (by rwa [abs_of_nonneg hzp] at hz)
    · have h1 : psi1 a (r1 a z) = psi1 a (r1 a (-z)) := by
        rw [r1_odd ha ha1, psi1_even]
      rw [h1, abs_of_nonpos hzn]
      exact hnonneg (-z) (by linarith) (by rwa [abs_of_nonpos hzn] at hz)
  intro w hw0 hw1
  by_cases hws : w ≤ 1 - a
  · rw [r1_of_mid ha (by linarith) hws, max_eq_left (show w - (1 - a) ≤ 0 by linarith)]
    unfold psi1
    rw [abs_of_nonneg hw0, max_eq_left (show w - (1 - a) ≤ 0 by linarith), zero_div, sub_zero,
      max_eq_right zero_le_one, Real.sqrt_one, sub_self, mul_zero]
  · push Not at hws
    have hrw : r1 a w = 1 - (1 + a - w) ^ 2 / (4 * a) := r1_of_pos_outer ha ha1 hws.le hw1
    have hrw_pos : 1 - a ≤ r1 a w := by
      rw [hrw]
      have hsq : (1 + a - w) ^ 2 ≤ (2 * a) ^ 2 := by nlinarith
      have hdiv : (1 + a - w) ^ 2 / (4 * a) ≤ a := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hrw_abs : |r1 a w| = r1 a w := abs_of_nonneg (by linarith)
    rw [max_eq_right (show 0 ≤ w - (1 - a) by linarith)]
    unfold psi1
    rw [hrw_abs, max_eq_right (show 0 ≤ r1 a w - (1 - a) by linarith)]
    have hinside : 1 - (r1 a w - (1 - a)) / a = ((1 + a - w) / (2 * a)) ^ 2 := by
      rw [hrw]; field_simp [ha.ne']; ring
    rw [hinside, max_eq_right (sq_nonneg _), Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
    field_simp [ha.ne']
    ring

private theorem abs_r1_le_abs {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {z : ℝ} (hz : |z| ≤ 1 + a) :
    |r1 a z| ≤ |z| := by
  suffices hnonneg : ∀ w : ℝ, 0 ≤ w → w ≤ 1 + a → 0 ≤ r1 a w ∧ r1 a w ≤ w by
    rcases le_total 0 z with hzp | hzn
    · obtain ⟨h1, h2⟩ := hnonneg z hzp (by rwa [abs_of_nonneg hzp] at hz)
      rw [abs_of_nonneg h1, abs_of_nonneg hzp]; exact h2
    · obtain ⟨h1, h2⟩ := hnonneg (-z) (by linarith) (by rwa [abs_of_nonpos hzn] at hz)
      have hodd : r1 a z = -r1 a (-z) := by rw [r1_odd ha ha1, neg_neg]
      rw [hodd, abs_neg, abs_of_nonneg h1, abs_of_nonpos hzn]; exact h2
  intro w hw0 hw1
  by_cases hws : w ≤ 1 - a
  · rw [r1_of_mid ha (by linarith) hws]; exact ⟨hw0, le_rfl⟩
  · push Not at hws
    rw [r1_of_pos_outer ha ha1 hws.le hw1]
    constructor
    · have hsq : (1 + a - w) ^ 2 ≤ (2 * a) ^ 2 := by nlinarith
      have hdiv : (1 + a - w) ^ 2 / (4 * a) ≤ a := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    · have hdiff : w - (1 - (1 + a - w) ^ 2 / (4 * a)) = (w - (1 - a)) ^ 2 / (4 * a) := by
        field_simp [ha.ne']; ring
      have : 0 ≤ (w - (1 - a)) ^ 2 / (4 * a) := div_nonneg (sq_nonneg _) (by linarith)
      linarith

private theorem r1_sq_le_sq {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {z : ℝ} (hz : |z| ≤ 1 + a) :
    r1 a z ^ 2 ≤ z ^ 2 := by
  have h := abs_r1_le_abs ha ha1 hz
  rw [← sq_abs (r1 a z), ← sq_abs z]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem abs_sub_r1_eq_zero {a : ℝ} (ha : 0 < a) {z : ℝ} (hz : |z| ≤ 1 - a) :
    z - r1 a z = 0 := by
  have ⟨hlo, hhi⟩ := abs_le.mp hz
  rw [r1_of_mid ha hlo hhi, sub_self]

private theorem abs_sub_r1_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {z : ℝ} (hz : |z| ≤ 1 + a) :
    |z - r1 a z| ≤ a ∧ |z - r1 a z| ≤ max 0 (|z| - (1 - a)) := by
  suffices hnonneg : ∀ w : ℝ, 0 ≤ w → w ≤ 1 + a →
      |w - r1 a w| ≤ a ∧ |w - r1 a w| ≤ max 0 (w - (1 - a)) by
    rcases le_total 0 z with hzp | hzn
    · rw [abs_of_nonneg hzp]; exact hnonneg z hzp (by rwa [abs_of_nonneg hzp] at hz)
    · have hodd : z - r1 a z = -((-z) - r1 a (-z)) := by rw [r1_odd ha ha1]; ring
      rw [hodd, abs_neg, abs_of_nonpos hzn]
      exact hnonneg (-z) (by linarith) (by rwa [abs_of_nonpos hzn] at hz)
  intro w hw0 hw1
  by_cases hws : w ≤ 1 - a
  · rw [r1_of_mid ha (by linarith) hws, sub_self, abs_zero]
    exact ⟨ha.le, le_max_left _ _⟩
  · push Not at hws
    have hrw : r1 a w = 1 - (1 + a - w) ^ 2 / (4 * a) := r1_of_pos_outer ha ha1 hws.le hw1
    have hdiff : w - r1 a w = (w - (1 - a)) ^ 2 / (4 * a) := by
      rw [hrw]; field_simp [ha.ne']; ring
    have hnn : 0 ≤ w - r1 a w := by rw [hdiff]; exact div_nonneg (sq_nonneg _) (by linarith)
    rw [abs_of_nonneg hnn, hdiff, max_eq_right (show 0 ≤ w - (1 - a) by linarith)]
    constructor
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith

private theorem sq_sub_r1_sq_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {z : ℝ} (hz : |z| ≤ 1 + a) :
    z ^ 2 - r1 a z ^ 2 ≤ 4 * a * (if 1 - a < |z| then 1 else 0) := by
  by_cases h : 1 - a < |z|
  · simp only [h, ↓reduceIte, mul_one]
    have h1 : |z - r1 a z| ≤ a := (abs_sub_r1_le ha ha1 hz).1
    have h2 : |z + r1 a z| ≤ 4 := by
      calc |z + r1 a z| ≤ |z| + |r1 a z| := abs_add_le _ _
        _ ≤ (1 + a) + 1 := add_le_add hz (abs_r1_le_one ha ha1 z)
        _ ≤ 4 := by linarith
    have hfac : z ^ 2 - r1 a z ^ 2 = (z - r1 a z) * (z + r1 a z) := by ring
    calc z ^ 2 - r1 a z ^ 2 ≤ |z ^ 2 - r1 a z ^ 2| := le_abs_self _
      _ = |z - r1 a z| * |z + r1 a z| := by rw [hfac, abs_mul]
      _ ≤ a * 4 := mul_le_mul h1 h2 (abs_nonneg _) ha.le
      _ = 4 * a := by ring
  · simp only [h, ↓reduceIte, mul_zero]
    push Not at h
    have h0 := abs_sub_r1_eq_zero ha h
    have heq : r1 a z = z := by linarith
    rw [heq, sub_self]

/-! ## Section 3: Product measures, convex events `AU`/`AZ`, and conditioned densities `fStar`/`gStar` -/

private def μUn (n : ℕ) : Measure (Vec n) :=
  Measure.pi (fun _ : Fin n => μU1)

private def μZn (n : ℕ) (a : ℝ) : Measure (Vec n) :=
  Measure.pi (fun _ : Fin n => μZ1 a)

private def Rn (n : ℕ) (a : ℝ) (z : Vec n) : Vec n :=
  fun i => r1 a (z i)

private theorem continuous_Rn (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Continuous (Rn n a) :=
  continuous_pi fun i => (continuous_r1 ha ha1).comp (continuous_apply i)

private theorem prob_μUn (n : ℕ) : IsProbabilityMeasure (μUn n) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure μU1 := fun _ => prob_μU1
  unfold μUn
  infer_instance

private theorem prob_μZn (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IsProbabilityMeasure (μZn n a) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (μZ1 a) := fun _ => prob_μZ1 ha ha1
  unfold μZn
  infer_instance

private theorem μUn_eq_densityMeasure (n : ℕ) :
    μUn n = LogConcaveEntropy278.densityMeasure volume (fun u : Vec n => ∏ i, ρU (u i)) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure μU1 := fun _ => prob_μU1
  have h1 := TauCeti.pi_withDensity (fun _ : Fin n => (volume : Measure ℝ))
    (f := fun _ : Fin n => fun u : ℝ => ENNReal.ofReal (ρU u))
    (fun _ => ENNReal.measurable_ofReal.comp measurable_ρU)
  change Measure.pi (fun _ : Fin n => volume.withDensity (fun u => ENNReal.ofReal (ρU u))) =
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).withDensity
      (fun u => ENNReal.ofReal (∏ i, ρU (u i)))
  rw [h1]
  congr 1
  funext u
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => ρU_nonneg (u i))]

private theorem μZn_eq_densityMeasure (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    μZn n a = LogConcaveEntropy278.densityMeasure volume (fun z : Vec n => ∏ i, ρZ a (z i)) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (μZ1 a) := fun _ => prob_μZ1 ha ha1
  have h1 := TauCeti.pi_withDensity (fun _ : Fin n => (volume : Measure ℝ))
    (f := fun _ : Fin n => fun z : ℝ => ENNReal.ofReal (ρZ a z))
    (fun _ => ENNReal.measurable_ofReal.comp (continuous_ρZ a).measurable)
  change Measure.pi (fun _ : Fin n => volume.withDensity (fun z => ENNReal.ofReal (ρZ a z))) =
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).withDensity
      (fun z => ENNReal.ofReal (∏ i, ρZ a (z i)))
  rw [h1]
  congr 1
  funext z
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => ρZ_nonneg a (z i))]

private theorem map_Rn_μZn (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (μZn n a).map (Rn n a) = μUn n := by
  have : ∀ _ : Fin n, IsProbabilityMeasure μU1 := fun _ => prob_μU1
  have : ∀ _ : Fin n, IsProbabilityMeasure (μZ1 a) := fun _ => prob_μZ1 ha ha1
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (continuous_Rn n ha ha1).measurable (MeasurableSet.univ_pi hs)]
  have hpre : Rn n a ⁻¹' Set.pi Set.univ s = Set.pi Set.univ (fun i => r1 a ⁻¹' s i) := by
    ext z; simp [Rn]
  rw [hpre, μZn, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (continuous_r1 ha ha1).measurable (hs i), map_r1_μZ1 ha ha1]

private def cubeU (n : ℕ) : Set (Vec n) :=
  {u | ∀ i, |u i| ≤ 1}

private def cubeZ (n : ℕ) (a : ℝ) : Set (Vec n) :=
  {z | ∀ i, |z i| ≤ 1 + a}

private def AU (n : ℕ) (a : ℝ) : Set (Vec n) :=
  cubeU n ∩ {u | (∑ i, psi1 a (u i)) ≤ 8 * a * (1 + (n : ℝ) * a)}

private def AZ (n : ℕ) (a : ℝ) : Set (Vec n) :=
  cubeZ n a ∩ {z | (∑ i, max 0 (|z i| - (1 - a))) ≤ 8 * a * (1 + (n : ℝ) * a)}

private def Bother (m : ℕ) (a : ℝ) : Set (Vec m) :=
  cubeZ m a ∩ {w | (∑ j : Fin m, max 0 (|w j| - (1 - a))) ≤ 6 * a * (1 + ((m + 1 : ℕ) : ℝ) * a)}

private theorem cubeU_eq_pi (n : ℕ) :
    cubeU n = Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
  ext u
  simp only [cubeU, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]

private theorem cubeZ_eq_pi (n : ℕ) (a : ℝ) :
    cubeZ n a = Set.pi Set.univ (fun _ => Set.Icc (-(1 + a)) (1 + a)) := by
  ext z
  simp only [cubeZ, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]

private theorem volume_cubeZ_ne_top (n : ℕ) (a : ℝ) : volume (cubeZ n a) ≠ ∞ := by
  rw [cubeZ_eq_pi, MeasureTheory.volume_pi_pi]
  exact (ENNReal.prod_lt_top fun _ _ => measure_Icc_lt_top).ne

private theorem isClosed_cubeU (n : ℕ) : IsClosed (cubeU n) := by
  rw [cubeU_eq_pi]; exact isClosed_set_pi fun _ _ => isClosed_Icc

private theorem isClosed_cubeZ (n : ℕ) (a : ℝ) : IsClosed (cubeZ n a) := by
  rw [cubeZ_eq_pi]; exact isClosed_set_pi fun _ _ => isClosed_Icc

private theorem continuous_finset_sum' {n : ℕ} {f : Fin n → Vec n → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x : Vec n => ∑ i : Fin n, f i x) := by
  have h : ∀ s : Finset (Fin n), Continuous (fun x : Vec n => ∑ i ∈ s, f i x) := fun s => by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons i s hi ih =>
      simp_rw [Finset.sum_cons]
      exact (hf i).add ih
  exact h Finset.univ

private theorem isClosed_AU (n : ℕ) (a : ℝ) : IsClosed (AU n a) := by
  refine (isClosed_cubeU n).inter ?_
  exact isClosed_le (continuous_finset_sum' fun i => (continuous_psi1 a).comp (continuous_apply i))
    continuous_const

private theorem isClosed_AZ (n : ℕ) (a : ℝ) : IsClosed (AZ n a) := by
  refine (isClosed_cubeZ n a).inter ?_
  exact isClosed_le (continuous_finset_sum' fun i =>
    continuous_const.max ((continuous_abs.comp (continuous_apply i)).sub continuous_const))
    continuous_const

private theorem isClosed_Bother (m : ℕ) (a : ℝ) : IsClosed (Bother m a) := by
  refine (isClosed_cubeZ m a).inter ?_
  exact isClosed_le (continuous_finset_sum' fun j =>
    continuous_const.max ((continuous_abs.comp (continuous_apply j)).sub continuous_const))
    continuous_const

private theorem convex_AU (n : ℕ) {a : ℝ} (ha : 0 < a) : Convex ℝ (AU n a) := by
  intro x hx y hy α β hα hβ hαβ
  have hcube : α • x + β • y ∈ cubeU n := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |α * x i + β * y i| ≤ |α * x i| + |β * y i| := abs_add_le _ _
      _ = α * |x i| + β * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      _ ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) hα)
        (mul_le_mul_of_nonneg_left (hy.1 i) hβ)
      _ = 1 := by linarith
  refine ⟨hcube, ?_⟩
  calc ∑ i : Fin n, psi1 a ((α • x + β • y) i)
      ≤ ∑ i : Fin n, (α * psi1 a (x i) + β * psi1 a (y i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := (convexOn_psi1 ha).2 (abs_le.mp (hx.1 i)) (abs_le.mp (hy.1 i)) hα hβ hαβ
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    _ = α * (∑ i : Fin n, psi1 a (x i)) + β * (∑ i : Fin n, psi1 a (y i)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ α * (8 * a * (1 + (n : ℝ) * a)) + β * (8 * a * (1 + (n : ℝ) * a)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 hα) (mul_le_mul_of_nonneg_left hy.2 hβ)
    _ = 8 * a * (1 + (n : ℝ) * a) := by rw [← add_mul, hαβ, one_mul]

private theorem convex_AZ (n : ℕ) (a : ℝ) : Convex ℝ (AZ n a) := by
  intro x hx y hy α β hα hβ hαβ
  have hcube : α • x + β • y ∈ cubeZ n a := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |α * x i + β * y i| ≤ |α * x i| + |β * y i| := abs_add_le _ _
      _ = α * |x i| + β * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      _ ≤ α * (1 + a) + β * (1 + a) := add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) hα)
        (mul_le_mul_of_nonneg_left (hy.1 i) hβ)
      _ = 1 + a := by rw [← add_mul, hαβ, one_mul]
  refine ⟨hcube, ?_⟩
  calc ∑ i : Fin n, max 0 (|(α • x + β • y) i| - (1 - a))
      ≤ ∑ i : Fin n, (α * max 0 (|x i| - (1 - a)) + β * max 0 (|y i| - (1 - a))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine max_le (add_nonneg (mul_nonneg hα (le_max_left _ _))
          (mul_nonneg hβ (le_max_left _ _))) ?_
        have habs : |α * x i + β * y i| ≤ α * |x i| + β * |y i| := by
          calc |α * x i + β * y i| ≤ |α * x i| + |β * y i| := abs_add_le _ _
            _ = α * |x i| + β * |y i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
        have h1 : α * (|x i| - (1 - a)) ≤ α * max 0 (|x i| - (1 - a)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hα
        have h2 : β * (|y i| - (1 - a)) ≤ β * max 0 (|y i| - (1 - a)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hβ
        have h3 : α * (1 - a) + β * (1 - a) = 1 - a := by rw [← add_mul, hαβ, one_mul]
        linarith
    _ = α * (∑ i : Fin n, max 0 (|x i| - (1 - a))) + β * (∑ i : Fin n, max 0 (|y i| - (1 - a))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ α * (8 * a * (1 + (n : ℝ) * a)) + β * (8 * a * (1 + (n : ℝ) * a)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 hα) (mul_le_mul_of_nonneg_left hy.2 hβ)
    _ = 8 * a * (1 + (n : ℝ) * a) := by rw [← add_mul, hαβ, one_mul]

private theorem μZ1_compl_Icc {a : ℝ} (ha : 0 < a) :
    μZ1 a (Set.Icc (-(1 + a)) (1 + a))ᶜ = 0 := by
  rw [μZ1, LogConcaveEntropy278.densityMeasure, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun z hz => ?_
  have habs : 1 + a ≤ |z| := by
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hz
    rcases hz with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [ρZ_eq_zero ha habs, ENNReal.ofReal_zero]; rfl

private theorem μZ1_Icc_ae_univ {a : ℝ} (ha : 0 < a) :
    (Set.Icc (-(1 + a)) (1 + a) : Set ℝ) =ᵐ[μZ1 a] Set.univ :=
  ae_eq_univ.mpr (μZ1_compl_Icc ha)

private theorem μZn_compl_cubeZ (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    μZn n a (cubeZ n a)ᶜ = 0 := by
  rw [μZn_eq_densityMeasure n ha ha1, LogConcaveEntropy278.densityMeasure,
    withDensity_apply _ (isClosed_cubeZ n a).measurableSet.compl]
  refine setLIntegral_eq_zero (isClosed_cubeZ n a).measurableSet.compl ?_
  intro z hz
  simp only [Set.mem_compl_iff, cubeZ, Set.mem_ofPred_eq, not_forall, not_le] at hz
  obtain ⟨i, hi⟩ := hz
  have hprod : (∏ j : Fin n, ρZ a (z j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (ρZ_eq_zero ha hi.le)
  dsimp only
  rw [hprod, ENNReal.ofReal_zero]; rfl

private theorem Rn_mem_AU_iff (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {z : Vec n} (hz : z ∈ cubeZ n a) :
    Rn n a z ∈ AU n a ↔ z ∈ AZ n a := by
  have hcube : Rn n a z ∈ cubeU n := fun i => abs_r1_le_one ha ha1 (z i)
  have hsum : (∑ i : Fin n, psi1 a (Rn n a z i)) = ∑ i : Fin n, max 0 (|z i| - (1 - a)) :=
    Finset.sum_congr rfl fun i _ => psi1_r1 ha ha1 (hz i)
  simp only [AU, AZ, Set.mem_inter_iff, Set.mem_ofPred_eq, hcube, hz, true_and, hsum]

private theorem μUn_AU_eq_μZn_AZ (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    μUn n (AU n a) = μZn n a (AZ n a) := by
  rw [← map_Rn_μZn n ha ha1,
    Measure.map_apply (continuous_Rn n ha ha1).measurable (isClosed_AU n a).measurableSet]
  have hae : (Rn n a ⁻¹' AU n a : Set (Vec n)) =ᵐ[μZn n a] AZ n a := by
    have hmem : ∀ᵐ z ∂μZn n a, z ∈ cubeZ n a := by
      rw [ae_iff]; exact μZn_compl_cubeZ n ha ha1
    filter_upwards [hmem] with z hz
    exact Rn_mem_AU_iff n ha ha1 hz
  exact measure_congr hae

private theorem mem_AZ_of_mem_Bother {m : ℕ} {a : ℝ} (ha : 0 < a) (i : Fin (m + 1))
    {z : Vec (m + 1)} (hz : |z i| ≤ 1 + a)
    (hw : (fun j : Fin m => z (i.succAbove j)) ∈ Bother m a) :
    z ∈ AZ (m + 1) a := by
  have hcube : z ∈ cubeZ (m + 1) a := by
    intro k
    by_cases hki : k = i
    · subst hki; exact hz
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      exact hw.1 j
  refine ⟨hcube, ?_⟩
  change (∑ k : Fin (m + 1), max 0 (|z k| - (1 - a))) ≤ 8 * a * (1 + ((m + 1 : ℕ) : ℝ) * a)
  rw [Fin.sum_univ_succAbove _ i]
  have hi_le : max 0 (|z i| - (1 - a)) ≤ 2 * a := max_le (by linarith) (by linarith)
  have hw_le : (∑ j : Fin m, max 0 (|z (i.succAbove j)| - (1 - a))) ≤
      6 * a * (1 + ((m + 1 : ℕ) : ℝ) * a) := hw.2
  have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * a := by positivity
  nlinarith

private theorem integrable_prod_ρZ (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : Vec n => ∏ i : Fin n, ρZ a (z i)) volume :=
  Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) => ρZ a t) fun _ => integrable_ρZ ha

private theorem continuous_prod_ρZ (n : ℕ) (a : ℝ) :
    Continuous (fun w : Vec n => ∏ k : Fin n, ρZ a (w k)) := by
  have h : ∀ s : Finset (Fin n), Continuous (fun w : Vec n => ∏ k ∈ s, ρZ a (w k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons i s hi ih =>
      simp_rw [Finset.prod_cons]
      exact ((continuous_ρZ a).comp (continuous_apply i)).mul ih
  exact h Finset.univ

private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfi : 0 ≤ f i := hf i (Finset.mem_cons_self i s)
    have hgi : f i ≤ g i := hfg i (Finset.mem_cons_self i s)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_cons_of_mem hj)
    have hgs : ∀ j ∈ s, f j ≤ g j := fun j hj => hfg j (Finset.mem_cons_of_mem hj)
    exact mul_le_mul hgi (ih hfs hgs) (Finset.prod_nonneg hfs) (hfi.trans hgi)

private theorem law_prod_ρZ (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    LogConcaveEntropy278.Law volume (fun w : Vec n => ∏ k, ρZ a (w k)) := by
  refine ⟨fun w => Finset.prod_nonneg fun k _ => ρZ_nonneg a (w k),
    integrable_prod_ρZ n ha, ?_, ?_⟩
  · change (∫ w : Fin n → ℝ, ∏ k, ρZ a (w k) ∂Measure.pi (fun _ => volume)) = 1
    rw [integral_fintype_prod_eq_prod (f := fun _ t => ρZ a t)]
    simp [integral_ρZ ha ha1]
  · have hsupp : (fun w : Vec n => (∏ k, ρZ a (w k)) * Real.log (∏ k, ρZ a (w k))) =
        (cubeZ n a).indicator (fun w => (∏ k, ρZ a (w k)) * Real.log (∏ k, ρZ a (w k))) := by
      funext w
      by_cases hw : w ∈ cubeZ n a
      · rw [Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem hw]
        simp only [cubeZ, Set.mem_ofPred_eq, not_forall, not_le] at hw
        obtain ⟨k, hk⟩ := hw
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (ρZ_eq_zero ha hk.le), zero_mul]
    rw [hsupp]
    refine ((integrableOn_const (s := cubeZ n a) (C := (1 : ℝ))
      (hs := volume_cubeZ_ne_top n a)).integrable_indicator
      (isClosed_cubeZ n a).measurableSet).mono' ?_ (.of_forall fun w => ?_)
    · have hcont : Continuous (fun w : Vec n => ∏ k, ρZ a (w k)) := continuous_prod_ρZ n a
      exact ((hcont.measurable.mul hcont.measurable.log).indicator
        (isClosed_cubeZ n a).measurableSet).aestronglyMeasurable
    · by_cases hw : w ∈ cubeZ n a
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, Real.norm_eq_abs]
        set p := ∏ k : Fin n, ρZ a (w k)
        have hp0 : 0 ≤ p := Finset.prod_nonneg fun k _ => ρZ_nonneg a (w k)
        have hp1 : p ≤ 1 := by
          calc ∏ k : Fin n, ρZ a (w k) ≤ ∏ _k : Fin n, (1 : ℝ) :=
                prod_le_prod_of_nonneg _ (fun k _ => ρZ_nonneg a (w k))
                  (fun k _ => (ρZ_le_half a (w k)).trans (by norm_num))
            _ = 1 := by simp
        rcases hp0.eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, abs_zero]; norm_num
        · have hlog : Real.log p ≤ 0 := Real.log_nonpos hpos.le hp1
          rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le hlog)]
          have hlinv : Real.log p⁻¹ ≤ p⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
          rw [Real.log_inv] at hlinv
          have h1 : (-Real.log p) * p ≤ 1 - p := by
            calc (-Real.log p) * p ≤ (p⁻¹ - 1) * p := mul_le_mul_of_nonneg_right hlinv hpos.le
              _ = 1 - p := by field_simp [hpos.ne']
          linarith
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, norm_zero]

private theorem integrable_μZn_coord_excess (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (j : Fin m) :
    Integrable (fun w : Vec m => max 0 (|w j| - (1 - a))) (μZn m a) := by
  have hlaw := law_prod_ρZ m ha ha1
  rw [μZn_eq_densityMeasure m ha ha1, hlaw.integrable_iff]
  have hfn : (fun w : Vec m => max 0 (|w j| - (1 - a)) * ∏ k, ρZ a (w k)) =
      fun w => ∏ k : Fin m, (if k = j then max 0 (|w k| - (1 - a)) * ρZ a (w k) else ρZ a (w k)) := by
    funext w
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ρZ a (w k)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ
        (fun k => if k = j then max 0 (|w k| - (1 - a)) * ρZ a (w k) else ρZ a (w k))
        (Finset.mem_univ j)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [hne]
  rw [hfn]
  refine Integrable.fintype_prod
    (f := fun k t => if k = j then max 0 (|t| - (1 - a)) * ρZ a t else ρZ a t) fun k => ?_
  by_cases hkj : k = j
  · simp only [hkj, ↓reduceIte]; exact integrable_ρZ_excess ha
  · simp only [hkj, ↓reduceIte]; exact integrable_ρZ ha

private theorem Bother_prob_ge (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    2 / 3 ≤ (μZn m a (Bother m a)).toReal := by
  have : IsProbabilityMeasure (μZn m a) := prob_μZn m ha ha1
  let S : Vec m → ℝ := fun w => ∑ j : Fin m, max 0 (|w j| - (1 - a))
  have hS_int : Integrable S (μZn m a) :=
    integrable_finsetSum _ fun j _ => integrable_μZn_coord_excess m ha ha1 j
  have hS_nonneg : ∀ w, 0 ≤ S w := fun w => Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hS_expect : (∫ w, S w ∂μZn m a) ≤ (m : ℝ) * (2 * a ^ 2) := by
    rw [integral_finsetSum _ fun j _ => integrable_μZn_coord_excess m ha ha1 j]
    calc ∑ j : Fin m, ∫ w, max 0 (|w j| - (1 - a)) ∂μZn m a
        ≤ ∑ _j : Fin m, (2 * a ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hmp : MeasurePreserving (Function.eval j) (μZn m a) (μZ1 a) :=
            @MeasureTheory.measurePreserving_eval _ _ _ _ (fun _ : Fin m => μZ1 a)
              (fun _ => prob_μZ1 ha ha1) j
          have hcont_ex : Continuous (fun z : ℝ => max 0 (|z| - (1 - a))) := by fun_prop
          have hmap_int : (∫ w, max 0 (|w j| - (1 - a)) ∂μZn m a) =
              ∫ z, max 0 (|z| - (1 - a)) ∂μZ1 a := by
            rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont_ex.aestronglyMeasurable]
          rw [hmap_int]
          rw [μZ1, LogConcaveEntropy278.densityMeasure,
            integral_withDensity_eq_integral_toReal_smul₀
              ((continuous_ρZ a).measurable.ennreal_ofReal.aemeasurable)
              (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          have heq : (fun z => (ENNReal.ofReal (ρZ a z)).toReal • max 0 (|z| - (1 - a))) =
              fun z => max 0 (|z| - (1 - a)) * ρZ a z := by
            funext z; rw [ENNReal.toReal_ofReal (ρZ_nonneg a z), smul_eq_mul, mul_comm]
          rw [heq]
          exact integral_ρZ_excess ha ha1
      _ = (m : ℝ) * (2 * a ^ 2) := by simp
  set c : ℝ := 6 * a * (1 + ((m + 1 : ℕ) : ℝ) * a)
  have hc_pos : 0 < c := by positivity
  have hmarkov : c * (μZn m a {w | c ≤ S w}).toReal ≤ ∫ w, S w ∂μZn m a := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hS_nonneg) hS_int c
    simpa only [Measure.real] using h
  have hcompl_le : (μZn m a (Bother m a)ᶜ).toReal ≤ 1 / 3 := by
    have hsub : (Bother m a)ᶜ ⊆ (cubeZ m a)ᶜ ∪ {w | c ≤ S w} := by
      intro w hw
      by_cases hcube : w ∈ cubeZ m a
      · right
        simp only [Set.mem_compl_iff, Bother, Set.mem_inter_iff, Set.mem_ofPred_eq, hcube,
          true_and, not_le] at hw
        exact hw.le
      · left; exact hcube
    have hmeas_le : μZn m a (Bother m a)ᶜ ≤ μZn m a {w | c ≤ S w} := by
      calc μZn m a (Bother m a)ᶜ
          ≤ μZn m a ((cubeZ m a)ᶜ ∪ {w | c ≤ S w}) := measure_mono hsub
        _ ≤ μZn m a (cubeZ m a)ᶜ + μZn m a {w | c ≤ S w} := measure_union_le _ _
        _ = μZn m a {w | c ≤ S w} := by rw [μZn_compl_cubeZ m ha ha1, zero_add]
    have htoReal : (μZn m a (Bother m a)ᶜ).toReal ≤ (μZn m a {w | c ≤ S w}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le
    have hmul : c * (μZn m a {w | c ≤ S w}).toReal ≤ c * (1 / 3) := by
      have hm_le : (m : ℝ) * (2 * a ^ 2) ≤ c * (1 / 3) := by
        dsimp only [c]
        push_cast
        nlinarith
      exact hmarkov.trans (hS_expect.trans hm_le)
    exact htoReal.trans (le_of_mul_le_mul_left hmul hc_pos)
  have hsum : (μZn m a (Bother m a)).toReal + (μZn m a (Bother m a)ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl (isClosed_Bother m a).measurableSet, measure_univ,
      ENNReal.toReal_one]
  linarith

private def pA (n : ℕ) (a : ℝ) : ℝ :=
  (μZn n a (AZ n a)).toReal

private theorem pA_bounds (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    2 / 3 ≤ pA (m + 1) a ∧ pA (m + 1) a ≤ 1 := by
  have : IsProbabilityMeasure (μZn (m + 1) a) := prob_μZn (m + 1) ha ha1
  have : IsProbabilityMeasure (μZn m a) := prob_μZn m ha ha1
  have : IsProbabilityMeasure (μZ1 a) := prob_μZ1 ha ha1
  have : ∀ _ : Fin (m + 1), IsProbabilityMeasure (μZ1 a) := fun _ => prob_μZ1 ha ha1
  constructor
  · have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μZ1 a) (0 : Fin (m + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    have hsub : e ⁻¹' (Set.Icc (-(1 + a)) (1 + a) ×ˢ Bother m a) ⊆ AZ (m + 1) a := by
      intro z hz
      exact mem_AZ_of_mem_Bother ha 0 (abs_le.mpr hz.1) hz.2
    have h1 : μZ1 a (Set.Icc (-(1 + a)) (1 + a)) = 1 := by
      have hadd := measure_add_measure_compl (μ := μZ1 a) (s := Set.Icc (-(1 + a)) (1 + a)) measurableSet_Icc
      rw [μZ1_compl_Icc ha, add_zero, measure_univ] at hadd
      exact hadd
    have hmeas_ge : μZn m a (Bother m a) ≤ μZn (m + 1) a (AZ (m + 1) a) := by
      calc μZn m a (Bother m a)
          = 1 * μZn m a (Bother m a) := (one_mul _).symm
        _ = ((μZ1 a).prod (μZn m a)) (Set.Icc (-(1 + a)) (1 + a) ×ˢ Bother m a) := by
            rw [Measure.prod_prod, h1]
        _ = μZn (m + 1) a (e ⁻¹' (Set.Icc (-(1 + a)) (1 + a) ×ˢ Bother m a)) := by
            unfold μZn
            exact (hmp.measure_preimage
              (measurableSet_Icc.prod (isClosed_Bother m a).measurableSet).nullMeasurableSet).symm
        _ ≤ μZn (m + 1) a (AZ (m + 1) a) := measure_mono hsub
    exact (Bother_prob_ge m ha ha1).trans (ENNReal.toReal_mono (measure_ne_top _ _) hmeas_ge)
  · unfold pA
    calc (μZn (m + 1) a (AZ (m + 1) a)).toReal
        ≤ (μZn (m + 1) a Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by rw [measure_univ, ENNReal.toReal_one]

private def fStar (n : ℕ) (a : ℝ) (u : Vec n) : ℝ :=
  open Classical in
  if u ∈ AU n a then (pA n a * 2 ^ n)⁻¹ else 0

private def gStar (n : ℕ) (a : ℝ) (z : Vec n) : ℝ :=
  open Classical in
  if z ∈ AZ n a then (pA n a)⁻¹ * ∏ i, ρZ a (z i) else 0

private theorem densityMeasure_fStar (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    LogConcaveEntropy278.densityMeasure volume (fStar (m + 1) a) =
      ENNReal.ofReal (pA (m + 1) a)⁻¹ • (μUn (m + 1)).restrict (AU (m + 1) a) := by
  have hpA_pos : 0 < pA (m + 1) a := by linarith [(pA_bounds m ha ha1).1]
  rw [μUn_eq_densityMeasure (m + 1)]
  unfold LogConcaveEntropy278.densityMeasure
  ext S hS
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS,
    withDensity_apply _ hS, withDensity_apply _ (hS.inter (isClosed_AU (m + 1) a).measurableSet),
    ← lintegral_indicator hS,
    ← lintegral_indicator (hS.inter (isClosed_AU (m + 1) a).measurableSet),
    ← lintegral_const_mul' (ENNReal.ofReal (pA (m + 1) a)⁻¹) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  by_cases huS : u ∈ S
  · by_cases huA : u ∈ AU (m + 1) a
    · have hmem : u ∈ S ∩ AU (m + 1) a := ⟨huS, huA⟩
      rw [Set.indicator_of_mem huS, Set.indicator_of_mem hmem]
      unfold fStar
      simp only [huA, ↓reduceIte]
      have hprod : (∏ i : Fin (m + 1), ρU (u i)) = (2 ^ (m + 1) : ℝ)⁻¹ := by
        have h1 : ∀ i : Fin (m + 1), ρU (u i) = 1 / 2 := fun i => by
          unfold ρU; simp [huA.1 i]
        simp [h1]
      rw [hprod, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpA_pos.le)]
      congr 1; field_simp
    · have hnot : u ∉ S ∩ AU (m + 1) a := fun h => huA h.2
      rw [Set.indicator_of_mem huS, Set.indicator_of_notMem hnot, mul_zero]
      simp [fStar, huA]
  · have hnot : u ∉ S ∩ AU (m + 1) a := fun h => huS h.1
    rw [Set.indicator_of_notMem huS, Set.indicator_of_notMem hnot, mul_zero]

private theorem densityMeasure_gStar (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    LogConcaveEntropy278.densityMeasure volume (gStar (m + 1) a) =
      ENNReal.ofReal (pA (m + 1) a)⁻¹ • (μZn (m + 1) a).restrict (AZ (m + 1) a) := by
  have hpA_pos : 0 < pA (m + 1) a := by linarith [(pA_bounds m ha ha1).1]
  rw [μZn_eq_densityMeasure (m + 1) ha ha1]
  unfold LogConcaveEntropy278.densityMeasure
  ext S hS
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS,
    withDensity_apply _ hS, withDensity_apply _ (hS.inter (isClosed_AZ (m + 1) a).measurableSet),
    ← lintegral_indicator hS,
    ← lintegral_indicator (hS.inter (isClosed_AZ (m + 1) a).measurableSet),
    ← lintegral_const_mul' (ENNReal.ofReal (pA (m + 1) a)⁻¹) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  by_cases hzS : z ∈ S
  · by_cases hzA : z ∈ AZ (m + 1) a
    · have hmem : z ∈ S ∩ AZ (m + 1) a := ⟨hzS, hzA⟩
      rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hmem]
      unfold gStar
      simp only [hzA, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpA_pos.le)]
    · have hnot : z ∉ S ∩ AZ (m + 1) a := fun h => hzA h.2
      rw [Set.indicator_of_mem hzS, Set.indicator_of_notMem hnot, mul_zero]
      simp [gStar, hzA]
  · have hnot : z ∉ S ∩ AZ (m + 1) a := fun h => hzS h.1
    rw [Set.indicator_of_notMem hzS, Set.indicator_of_notMem hnot, mul_zero]

private theorem map_Rn_gStar (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (LogConcaveEntropy278.densityMeasure volume (gStar (m + 1) a)).map (Rn (m + 1) a) =
      LogConcaveEntropy278.densityMeasure volume (fStar (m + 1) a) := by
  rw [densityMeasure_gStar m ha ha1, densityMeasure_fStar m ha ha1]
  ext S hS
  rw [Measure.map_apply (continuous_Rn (m + 1) ha ha1).measurable hS,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply ((continuous_Rn (m + 1) ha ha1).measurable hS),
    Measure.restrict_apply hS]
  congr 1
  rw [← map_Rn_μZn (m + 1) ha ha1,
    Measure.map_apply (continuous_Rn (m + 1) ha ha1).measurable
      (hS.inter (isClosed_AU (m + 1) a).measurableSet)]
  have hae : (Rn (m + 1) a ⁻¹' S ∩ AZ (m + 1) a : Set (Vec (m + 1))) =ᵐ[μZn (m + 1) a]
      Rn (m + 1) a ⁻¹' (S ∩ AU (m + 1) a) := by
    have hmem : ∀ᵐ z ∂μZn (m + 1) a, z ∈ cubeZ (m + 1) a := by
      rw [ae_iff]; exact μZn_compl_cubeZ (m + 1) ha ha1
    filter_upwards [hmem] with z hz
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact and_congr_right fun _ => (Rn_mem_AU_iff (m + 1) ha ha1 hz).symm
  exact measure_congr hae

private theorem upperSemicontinuous_indicator_closed {n : ℕ} {A : Set (Vec n)} {h : Vec n → ℝ}
    (hA : IsClosed A) (hh : Continuous h) (hnn : ∀ x, 0 ≤ h x) :
    UpperSemicontinuous (A.indicator h) := by
  intro x y hy
  by_cases hx : x ∈ A
  · have hlt : h x < y := by simpa [Set.indicator_of_mem hx] using hy
    have hypos : 0 < y := lt_of_le_of_lt (hnn x) hlt
    filter_upwards [hh.continuousAt.eventually (Iio_mem_nhds hlt)] with z (hz : h z < y)
    by_cases hzA : z ∈ A
    · simpa [Set.indicator_of_mem hzA] using hz
    · simpa [Set.indicator_of_notMem hzA] using hypos
  · have hypos : 0 < y := by simpa [Set.indicator_of_notMem hx] using hy
    filter_upwards [hA.isOpen_compl.mem_nhds hx] with z (hz : z ∉ A)
    simpa [Set.indicator_of_notMem hz] using hypos

private theorem fStar_logConcave (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    LogConcaveDensity (fStar (m + 1) a) := by
  have hpA_pos : 0 < pA (m + 1) a := by linarith [(pA_bounds m ha ha1).1]
  have hc_pos : 0 < (pA (m + 1) a * 2 ^ (m + 1))⁻¹ := by positivity
  have hind : fStar (m + 1) a = (AU (m + 1) a).indicator (fun _ => (pA (m + 1) a * 2 ^ (m + 1))⁻¹) := by
    funext u; simp [fStar, Set.indicator]
  refine ⟨fun u => by unfold fStar; split_ifs <;> positivity, ?_, ?_, ?_⟩
  · have hprob_univ : LogConcaveEntropy278.densityMeasure volume (fStar (m + 1) a) Set.univ = 1 := by
      have : IsProbabilityMeasure (μZn (m + 1) a) := prob_μZn (m + 1) ha ha1
      rw [densityMeasure_fStar m ha ha1, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        μUn_AU_eq_μZn_AZ (m + 1) ha ha1]
      rw [show μZn (m + 1) a (AZ (m + 1) a) = ENNReal.ofReal (pA (m + 1) a) from
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpA_pos.le), inv_mul_cancel₀ hpA_pos.ne',
        ENNReal.ofReal_one]
    have hint : Integrable (fStar (m + 1) a) volume := by
      rw [hind]
      have hfin : volume (AU (m + 1) a) ≠ ∞ := by
        have hsub : AU (m + 1) a ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := fun u hu i _ =>
          abs_le.mp (hu.1 i)
        refine (lt_of_le_of_lt (measure_mono hsub) ?_).ne
        rw [MeasureTheory.volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ => measure_Icc_lt_top
      exact (integrableOn_const (hs := hfin)).integrable_indicator (isClosed_AU (m + 1) a).measurableSet
    rw [LogConcaveEntropy278.densityMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun u => by unfold fStar; split_ifs <;> positivity)] at hprob_univ
    exact ENNReal.ofReal_eq_one.mp hprob_univ
  · rw [hind]
    exact upperSemicontinuous_indicator_closed (isClosed_AU (m + 1) a) continuous_const
      (fun _ => hc_pos.le)
  · have hset : {u | 0 < fStar (m + 1) a u} = AU (m + 1) a := by
      ext u
      change 0 < fStar (m + 1) a u ↔ u ∈ AU (m + 1) a
      by_cases hu : u ∈ AU (m + 1) a
      · simp only [fStar, hu, ↓reduceIte, hc_pos]
      · simp only [fStar, hu, ↓reduceIte, lt_irrefl]
    rw [hset]
    refine ⟨convex_AU (m + 1) ha, ?_⟩
    intro x hx y hy α β hα hβ hαβ
    have hmem : α • x + β • y ∈ AU (m + 1) a := convex_AU (m + 1) ha hx hy hα hβ hαβ
    simp only [fStar, hx, hy, hmem, ↓reduceIte, smul_eq_mul]
    rw [← add_mul, hαβ, one_mul]

private theorem gStar_logConcave (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    LogConcaveDensity (gStar (m + 1) a) := by
  have hpA_pos : 0 < pA (m + 1) a := by linarith [(pA_bounds m ha ha1).1]
  have hind : gStar (m + 1) a =
      (AZ (m + 1) a).indicator (fun z => (pA (m + 1) a)⁻¹ * ∏ i, ρZ a (z i)) := by
    funext z; simp [gStar, Set.indicator]
  have hnn : ∀ z, 0 ≤ gStar (m + 1) a z := fun z => by
    unfold gStar; split_ifs
    · exact mul_nonneg (inv_nonneg.mpr hpA_pos.le) (Finset.prod_nonneg fun _ _ => ρZ_nonneg a _)
    · exact le_rfl
  refine ⟨hnn, ?_, ?_, ?_⟩
  · have hprob_univ : LogConcaveEntropy278.densityMeasure volume (gStar (m + 1) a) Set.univ = 1 := by
      have : IsProbabilityMeasure (μZn (m + 1) a) := prob_μZn (m + 1) ha ha1
      rw [densityMeasure_gStar m ha ha1, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      rw [show μZn (m + 1) a (AZ (m + 1) a) = ENNReal.ofReal (pA (m + 1) a) from
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpA_pos.le), inv_mul_cancel₀ hpA_pos.ne',
        ENNReal.ofReal_one]
    have hint : Integrable (gStar (m + 1) a) volume := by
      rw [hind]
      exact ((integrable_prod_ρZ (m + 1) ha).const_mul (pA (m + 1) a)⁻¹).indicator
        (isClosed_AZ (m + 1) a).measurableSet
    rw [LogConcaveEntropy278.densityMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)] at hprob_univ
    exact ENNReal.ofReal_eq_one.mp hprob_univ
  · rw [hind]
    refine upperSemicontinuous_indicator_closed (isClosed_AZ (m + 1) a) ?_ ?_
    · exact continuous_const.mul (continuous_prod_ρZ (m + 1) a)
    · intro z
      exact mul_nonneg (inv_nonneg.mpr hpA_pos.le) (Finset.prod_nonneg fun _ _ => ρZ_nonneg a _)
  · have hset : {z | 0 < gStar (m + 1) a z} =
        AZ (m + 1) a ∩ Set.pi Set.univ (fun _ => Set.Ioo (-(1 + a)) (1 + a)) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, gStar]
      constructor
      · intro hpos
        by_cases hzA : z ∈ AZ (m + 1) a
        · simp only [hzA, ↓reduceIte] at hpos
          refine ⟨hzA, fun i => ?_⟩
          have hi_pos : 0 < ρZ a (z i) := by
            by_contra hle; push Not at hle
            have h0 : ρZ a (z i) = 0 := le_antisymm hle (ρZ_nonneg a _)
            rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero] at hpos
            exact lt_irrefl 0 hpos
          exact abs_lt.mp ((ρZ_pos_iff ha).mp hi_pos)
        · simp [hzA] at hpos
      · rintro ⟨hzA, hopen⟩
        simp only [hzA, ↓reduceIte]
        exact mul_pos (inv_pos.mpr hpA_pos)
          (Finset.prod_pos fun i _ => (ρZ_pos_iff ha).mpr (abs_lt.mpr (hopen i)))
    rw [hset]
    have hconv : Convex ℝ (AZ (m + 1) a ∩ Set.pi Set.univ (fun _ => Set.Ioo (-(1 + a)) (1 + a))) :=
      (convex_AZ (m + 1) a).inter (convex_pi fun _ _ => convex_Ioo _ _)
    refine ⟨hconv, ?_⟩
    intro x hx y hy α β hα hβ hαβ
    have hmem := hconv hx hy hα hβ hαβ
    have hlog_eq : ∀ w ∈ AZ (m + 1) a ∩ Set.pi Set.univ (fun _ => Set.Ioo (-(1 + a)) (1 + a)),
        Real.log (gStar (m + 1) a w) =
          Real.log (pA (m + 1) a)⁻¹ + ∑ i : Fin (m + 1), Real.log (ρZ a (w i)) := fun w hw => by
      unfold gStar
      simp only [hw.1, ↓reduceIte]
      have hpos_i : ∀ i : Fin (m + 1), ρZ a (w i) ≠ 0 := fun i =>
        ((ρZ_pos_iff ha).mpr (abs_lt.mpr (hw.2 i (Set.mem_univ i)))).ne'
      rw [Real.log_mul (inv_pos.mpr hpA_pos).ne' (Finset.prod_ne_zero_iff.mpr fun i _ => hpos_i i),
        Real.log_prod fun i _ => hpos_i i]
    change α • Real.log (gStar (m + 1) a x) + β • Real.log (gStar (m + 1) a y) ≤
      Real.log (gStar (m + 1) a (α • x + β • y))
    rw [hlog_eq x hx, hlog_eq y hy, hlog_eq _ hmem]
    simp only [smul_eq_mul]
    have hconst : α * Real.log (pA (m + 1) a)⁻¹ + β * Real.log (pA (m + 1) a)⁻¹ =
        Real.log (pA (m + 1) a)⁻¹ := by rw [← add_mul, hαβ, one_mul]
    have hsum_le : α * (∑ i : Fin (m + 1), Real.log (ρZ a (x i))) +
        β * (∑ i : Fin (m + 1), Real.log (ρZ a (y i))) ≤
        ∑ i : Fin (m + 1), Real.log (ρZ a ((α • x + β • y) i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := (concaveOn_log_ρZ ha).2 (hx.2 i (Set.mem_univ i)) (hy.2 i (Set.mem_univ i)) hα hβ hαβ
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    linarith

/-! ## Section 4: Symmetry, variances `vU`/`vZ`, and entropy difference -/

private theorem continuous_flipCoord {n : ℕ} (i : Fin n) :
    Continuous (fun (x : Vec n) (j : Fin n) => if j = i then -x j else x j) :=
  continuous_pi fun j => by
    by_cases h : j = i
    · simp only [h, ↓reduceIte]; exact (continuous_apply (A := fun _ : Fin n => ℝ) i).neg
    · simp only [h, ↓reduceIte]; exact continuous_apply (A := fun _ : Fin n => ℝ) j

private def flipCoord {n : ℕ} (i : Fin n) : Vec n ≃ᵐ Vec n where
  toFun x j := if j = i then -x j else x j
  invFun x j := if j = i then -x j else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]
  measurable_toFun := (continuous_flipCoord i).measurable
  measurable_invFun := (continuous_flipCoord i).measurable

private theorem measurePreserving_flipCoord {n : ℕ} (i : Fin n) :
    MeasurePreserving (flipCoord i) volume volume := by
  refine ⟨(flipCoord i).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (flipCoord i).measurable (MeasurableSet.univ_pi hs)]
  have hpre : flipCoord i ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun j => if j = i then Neg.neg ⁻¹' s j else s j) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, flipCoord, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk]
    refine forall_congr' fun j => ?_
    by_cases h : j = i <;> simp [h]
  rw [hpre, MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage (hs j).nullMeasurableSet
  · simp [h]

private theorem mean_eq_zero_of_flip_inv {n : ℕ} {h : Vec n → ℝ}
    (hflip : ∀ (i : Fin n) (x : Vec n), h (flipCoord i x) = h x) :
    LogConcaveEntropy278.Affine.mean h = 0 := by
  funext i
  change (∫ x : Vec n, x i * h x) = 0
  have heq : (∫ x : Vec n, x i * h x) = ∫ x : Vec n, (flipCoord i x) i * h (flipCoord i x) :=
    ((measurePreserving_flipCoord i).integral_comp' (g := fun x => x i * h x)).symm
  have hneg : (∫ x : Vec n, (flipCoord i x) i * h (flipCoord i x)) = -(∫ x : Vec n, x i * h x) := by
    have hfn : (fun x : Vec n => (flipCoord i x) i * h (flipCoord i x)) =
        fun x => -(x i * h x) := by
      funext x; rw [hflip i x]; simp [flipCoord]
    rw [hfn, integral_neg]
  linarith

private theorem cov_eq_smul_one_of_symm {m : ℕ} {h : Vec (m + 1) → ℝ}
    (hflip : ∀ (i : Fin (m + 1)) (x : Vec (m + 1)), h (flipCoord i x) = h x)
    (hperm : ∀ (σ : Equiv.Perm (Fin (m + 1))) (x : Vec (m + 1)), h (fun k => x (σ k)) = h x) :
    LogConcaveEntropy278.Affine.cov h =
      (∫ x : Vec (m + 1), x 0 ^ 2 * h x) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
  have hmean := mean_eq_zero_of_flip_inv hflip
  ext i j
  simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    hmean, sub_zero]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one]
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i 0
    have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) σ
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) σ
    have h1 : (∫ x : Vec (m + 1), x 0 ^ 2 * h x) =
        ∫ x : Vec (m + 1), (e x) 0 ^ 2 * h (e x) :=
      (hmp.integral_comp' (g := fun x => x 0 ^ 2 * h x)).symm
    have he_apply : ∀ (x : Vec (m + 1)) (k : Fin (m + 1)), e x k = x (σ.symm k) := fun x k => by
      have h0 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (m + 1) => ℝ) σ x (σ.symm k)
      simpa [e] using h0
    have hfn : (fun x : Vec (m + 1) => (e x) 0 ^ 2 * h (e x)) =
        fun x => x i * x i * h x := by
      funext x
      have h0 : e x 0 = x i := by rw [he_apply]; simp [σ]
      have hhe : h (e x) = h x := by
        have : e x = fun k => x (σ.symm k) := funext (he_apply x)
        rw [this]; exact hperm σ.symm x
      rw [h0, hhe, sq]
    rw [h1, hfn]
  · rw [Matrix.one_apply_ne hij, mul_zero]
    have heq : (∫ x : Vec (m + 1), x i * x j * h x) =
        ∫ x : Vec (m + 1), (flipCoord i x) i * (flipCoord i x) j * h (flipCoord i x) :=
      ((measurePreserving_flipCoord i).integral_comp' (g := fun x => x i * x j * h x)).symm
    have hneg : (∫ x : Vec (m + 1), (flipCoord i x) i * (flipCoord i x) j * h (flipCoord i x)) =
        -(∫ x : Vec (m + 1), x i * x j * h x) := by
      have hfn : (fun x : Vec (m + 1) => (flipCoord i x) i * (flipCoord i x) j * h (flipCoord i x)) =
          fun x => -(x i * x j * h x) := by
        funext x; rw [hflip i x]
        have hji : j ≠ i := Ne.symm hij
        simp [flipCoord, hji]
      rw [hfn, integral_neg]
    linarith

private theorem fStar_flip_inv (n : ℕ) (a : ℝ) (i : Fin n) (x : Vec n) :
    fStar n a (flipCoord i x) = fStar n a x := by
  have hmem : flipCoord i x ∈ AU n a ↔ x ∈ AU n a := by
    have habs : ∀ j : Fin n, |(flipCoord i x) j| = |x j| := fun j => by
      by_cases h : j = i <;> simp [flipCoord, h]
    have hpsi : ∀ j : Fin n, psi1 a ((flipCoord i x) j) = psi1 a (x j) := fun j => by
      by_cases h : j = i <;> simp [flipCoord, h, psi1_even]
    simp only [AU, cubeU, Set.mem_inter_iff, Set.mem_ofPred_eq, habs, hpsi]
  classical
  unfold fStar
  exact if_congr hmem rfl rfl

private theorem fStar_perm_inv (n : ℕ) (a : ℝ) (σ : Equiv.Perm (Fin n)) (x : Vec n) :
    fStar n a (fun k => x (σ k)) = fStar n a x := by
  have hmem : (fun k => x (σ k)) ∈ AU n a ↔ x ∈ AU n a := by
    have hcube : (∀ k, |x (σ k)| ≤ 1) ↔ (∀ k, |x k| ≤ 1) :=
      ⟨fun h k => by simpa using h (σ.symm k), fun h k => h (σ k)⟩
    have hsum : (∑ k : Fin n, psi1 a (x (σ k))) = ∑ k : Fin n, psi1 a (x k) :=
      Equiv.sum_comp σ (fun k => psi1 a (x k))
    simp only [AU, cubeU, Set.mem_inter_iff, Set.mem_ofPred_eq, hcube, hsum]
  classical
  unfold fStar
  exact if_congr hmem rfl rfl

private theorem fStar_even (n : ℕ) (a : ℝ) : IsEvenDensity (fStar n a) := by
  intro x
  have hmem : -x ∈ AU n a ↔ x ∈ AU n a := by
    simp only [AU, cubeU, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.neg_apply, abs_neg, psi1_even]
  classical
  unfold fStar
  exact if_congr hmem rfl rfl

private theorem gStar_flip_inv (n : ℕ) (a : ℝ) (i : Fin n) (x : Vec n) :
    gStar n a (flipCoord i x) = gStar n a x := by
  have habs : ∀ j : Fin n, |(flipCoord i x) j| = |x j| := fun j => by
    by_cases h : j = i <;> simp [flipCoord, h]
  have hmem : flipCoord i x ∈ AZ n a ↔ x ∈ AZ n a := by
    simp only [AZ, cubeZ, Set.mem_inter_iff, Set.mem_ofPred_eq, habs]
  have hprod : (∏ j : Fin n, ρZ a ((flipCoord i x) j)) = ∏ j : Fin n, ρZ a (x j) :=
    Finset.prod_congr rfl fun j _ => by by_cases h : j = i <;> simp [flipCoord, h, ρZ_even]
  classical
  unfold gStar
  exact if_congr hmem (by rw [hprod]) rfl

private theorem gStar_perm_inv (n : ℕ) (a : ℝ) (σ : Equiv.Perm (Fin n)) (x : Vec n) :
    gStar n a (fun k => x (σ k)) = gStar n a x := by
  have hcube : (∀ k, |x (σ k)| ≤ 1 + a) ↔ (∀ k, |x k| ≤ 1 + a) :=
    ⟨fun h k => by simpa using h (σ.symm k), fun h k => h (σ k)⟩
  have hsum : (∑ k : Fin n, max 0 (|x (σ k)| - (1 - a))) =
      ∑ k : Fin n, max 0 (|x k| - (1 - a)) :=
    Equiv.sum_comp σ (fun k => max 0 (|x k| - (1 - a)))
  have hmem : (fun k => x (σ k)) ∈ AZ n a ↔ x ∈ AZ n a := by
    simp only [AZ, cubeZ, Set.mem_inter_iff, Set.mem_ofPred_eq, hcube, hsum]
  have hprod : (∏ k : Fin n, ρZ a (x (σ k))) = ∏ k : Fin n, ρZ a (x k) :=
    Equiv.prod_comp σ (fun k => ρZ a (x k))
  classical
  unfold gStar
  exact if_congr hmem (by rw [hprod]) rfl

private theorem gStar_even (n : ℕ) (a : ℝ) : IsEvenDensity (gStar n a) := by
  intro x
  have hmem : -x ∈ AZ n a ↔ x ∈ AZ n a := by
    simp only [AZ, cubeZ, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.neg_apply, abs_neg]
  have hprod : (∏ j : Fin n, ρZ a ((-x) j)) = ∏ j : Fin n, ρZ a (x j) :=
    Finset.prod_congr rfl fun j _ => by simp [ρZ_even]
  classical
  unfold gStar
  exact if_congr hmem (by rw [hprod]) rfl

private def vU (m : ℕ) (a : ℝ) : ℝ :=
  ∫ u : Vec (m + 1), u 0 ^ 2 * fStar (m + 1) a u

private def vZ (m : ℕ) (a : ℝ) : ℝ :=
  ∫ z : Vec (m + 1), z 0 ^ 2 * gStar (m + 1) a z

private theorem vU_eq_integral_r1_sq (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    vU m a = ∫ z : Vec (m + 1), r1 a (z 0) ^ 2 * gStar (m + 1) a z := by
  have hfLaw := (fStar_logConcave m ha ha1).law
  have hgLaw := (gStar_logConcave m ha ha1).law
  have hcont : Continuous (fun u : Vec (m + 1) => u 0 ^ 2) := by fun_prop
  unfold vU
  rw [← hfLaw.integral (fun u : Vec (m + 1) => u 0 ^ 2),
    ← map_Rn_gStar m ha ha1,
    integral_map (continuous_Rn (m + 1) ha ha1).measurable.aemeasurable
      hcont.aestronglyMeasurable,
    hgLaw.integral]
  rfl

private theorem vU_ge (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    2 / 9 ≤ vU m a := by
  have hpA := pA_bounds m ha ha1
  have hpA_pos : 0 < pA (m + 1) a := by linarith [hpA.1]
  have hgLaw := (gStar_logConcave m ha ha1).law
  rw [vU_eq_integral_r1_sq m ha ha1, ← hgLaw.integral]
  rw [densityMeasure_gStar m ha ha1, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpA_pos.le), smul_eq_mul]
  have hinv_ge : 1 ≤ (pA (m + 1) a)⁻¹ := (one_le_inv₀ hpA_pos).mpr hpA.2
  have h1 : 2 / 9 ≤ ∫ z in AZ (m + 1) a, r1 a (z 0) ^ 2 ∂μZn (m + 1) a := by
    have : ∀ _ : Fin (m + 1), IsProbabilityMeasure (μZ1 a) := fun _ => prob_μZ1 ha ha1
    have : IsProbabilityMeasure (μZn (m + 1) a) := prob_μZn (m + 1) ha ha1
    have : IsProbabilityMeasure (μZn m a) := prob_μZn m ha ha1
    have : IsProbabilityMeasure (μZ1 a) := prob_μZ1 ha ha1
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μZ1 a) (0 : Fin (m + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    let E : Set (Vec (m + 1)) := e ⁻¹' (Set.Icc (-(1 + a)) (1 + a) ×ˢ Bother m a)
    have hsub : E ⊆ AZ (m + 1) a := fun z hz => mem_AZ_of_mem_Bother ha 0 (abs_le.mpr hz.1) hz.2
    have hE_meas : MeasurableSet E :=
      e.measurable (measurableSet_Icc.prod (isClosed_Bother m a).measurableSet)
    have hint_r1 : Integrable (fun z : Vec (m + 1) => r1 a (z 0) ^ 2) (μZn (m + 1) a) := by
      have hcont : Continuous (fun z : Vec (m + 1) => r1 a (z 0) ^ 2) :=
        ((continuous_r1 ha ha1).comp (continuous_apply 0)).pow 2
      refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_r1_le_one ha ha1 (z 0))
    have hmono : (∫ z in E, r1 a (z 0) ^ 2 ∂μZn (m + 1) a) ≤
        ∫ z in AZ (m + 1) a, r1 a (z 0) ^ 2 ∂μZn (m + 1) a :=
      setIntegral_mono_set hint_r1.integrableOn (ae_of_all _ fun z => sq_nonneg _)
        (ae_of_all _ hsub)
    have hprod_eq : (∫ z in E, r1 a (z 0) ^ 2 ∂μZn (m + 1) a) =
        (∫ t in Set.Icc (-(1 + a)) (1 + a), r1 a t ^ 2 ∂μZ1 a) * (μZn m a (Bother m a)).toReal := by
      rw [← integral_indicator hE_meas]
      have hfn : E.indicator (fun z : Vec (m + 1) => r1 a (z 0) ^ 2) =
          fun z => ((Set.Icc (-(1 + a)) (1 + a)).indicator (fun t => r1 a t ^ 2) (e z).1) *
            ((Bother m a).indicator (fun _ => (1 : ℝ)) (e z).2) := by
        funext z
        by_cases h1 : (e z).1 ∈ Set.Icc (-(1 + a)) (1 + a)
        · by_cases h2 : (e z).2 ∈ Bother m a
          · have hmem : z ∈ E := ⟨h1, h2⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_one]
            rfl
          · have hnot : z ∉ E := fun h => h2 h.2
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h2, mul_zero]
        · have hnot : z ∉ E := fun h => h1 h.1
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h1, zero_mul]
      rw [hfn]
      unfold μZn
      rw [hmp.integral_comp' (g := fun p : ℝ × Vec m =>
        (Set.Icc (-(1 + a)) (1 + a)).indicator (fun t => r1 a t ^ 2) p.1 *
          (Bother m a).indicator (fun _ => (1 : ℝ)) p.2)]
      rw [integral_prod_mul, integral_indicator measurableSet_Icc,
        integral_indicator (isClosed_Bother m a).measurableSet, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real]
    have hr1_int : (∫ t in Set.Icc (-(1 + a)) (1 + a), r1 a t ^ 2 ∂μZ1 a) = 1 / 3 := by
      rw [setIntegral_congr_set (μZ1_Icc_ae_univ ha), Measure.restrict_univ]
      have hsq : Continuous (fun u : ℝ => u ^ 2) := by fun_prop
      rw [← integral_map (continuous_r1 ha ha1).measurable.aemeasurable hsq.aestronglyMeasurable,
        map_r1_μZ1 ha ha1]
      rw [μU1, LogConcaveEntropy278.densityMeasure,
        integral_withDensity_eq_integral_toReal_smul₀
          (measurable_ρU.ennreal_ofReal.aemeasurable)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have heq : (fun u : ℝ => (ENNReal.ofReal (ρU u)).toReal • u ^ 2) = fun u => u ^ 2 * ρU u := by
        funext u; rw [ENNReal.toReal_ofReal (ρU_nonneg u), smul_eq_mul, mul_comm]
      rw [heq]
      exact integral_ρU_sq
    calc (2 / 9 : ℝ) = (1 / 3) * (2 / 3) := by norm_num
      _ ≤ (1 / 3) * (μZn m a (Bother m a)).toReal :=
          mul_le_mul_of_nonneg_left (Bother_prob_ge m ha ha1) (by norm_num)
      _ = ∫ z in E, r1 a (z 0) ^ 2 ∂μZn (m + 1) a := by rw [hprod_eq, hr1_int]
      _ ≤ ∫ z in AZ (m + 1) a, r1 a (z 0) ^ 2 ∂μZn (m + 1) a := hmono
  calc (2 / 9 : ℝ) = 1 * (2 / 9) := (one_mul _).symm
    _ ≤ (pA (m + 1) a)⁻¹ * (∫ z in AZ (m + 1) a, r1 a (z 0) ^ 2 ∂μZn (m + 1) a) :=
        mul_le_mul hinv_ge h1 (by norm_num) (inv_nonneg.mpr hpA_pos.le)

private theorem vU_le_vZ (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    vU m a ≤ vZ m a := by
  have hgLog := gStar_logConcave m ha ha1
  have hgLaw := hgLog.law
  have hgMom := hgLog.moments
  rw [vU_eq_integral_r1_sq m ha ha1]
  unfold vZ
  have hint_r1 : Integrable (fun z : Vec (m + 1) => r1 a (z 0) ^ 2 * gStar (m + 1) a z) volume := by
    have hcont : Continuous (fun z : Vec (m + 1) => r1 a (z 0) ^ 2) :=
      ((continuous_r1 ha ha1).comp (continuous_apply 0)).pow 2
    refine hgLaw.integrable.mono'
      (hcont.aestronglyMeasurable.mul hgLaw.integrable.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hgLog.nonneg z))]
    have h1 : r1 a (z 0) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_r1_le_one ha ha1 (z 0))
    exact mul_le_of_le_one_left (hgLog.nonneg z) h1
  refine integral_mono hint_r1 (hgMom 0) fun z => ?_
  by_cases hz : z ∈ AZ (m + 1) a
  · exact mul_le_mul_of_nonneg_right (r1_sq_le_sq ha ha1 (hz.1 0)) (hgLog.nonneg z)
  · simp [gStar, hz]

private theorem vZ_sub_vU_le (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    vZ m a - vU m a ≤ 6 * a ^ 2 := by
  have hpA := pA_bounds m ha ha1
  have hpA_pos : 0 < pA (m + 1) a := by linarith [hpA.1]
  have hgLog := gStar_logConcave m ha ha1
  have hgLaw := hgLog.law
  have hgMom := hgLog.moments
  rw [vU_eq_integral_r1_sq m ha ha1]
  unfold vZ
  have hint_r1 : Integrable (fun z : Vec (m + 1) => r1 a (z 0) ^ 2 * gStar (m + 1) a z) volume := by
    have hcont : Continuous (fun z : Vec (m + 1) => r1 a (z 0) ^ 2) :=
      ((continuous_r1 ha ha1).comp (continuous_apply 0)).pow 2
    refine hgLaw.integrable.mono'
      (hcont.aestronglyMeasurable.mul hgLaw.integrable.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hgLog.nonneg z))]
    have h1 : r1 a (z 0) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_r1_le_one ha ha1 (z 0))
    exact mul_le_of_le_one_left (hgLog.nonneg z) h1
  rw [← integral_sub (hgMom 0) hint_r1]
  have hdom_int : Integrable
      (fun z : Vec (m + 1) => (pA (m + 1) a)⁻¹ * (4 * a * (if 1 - a < |z 0| then 1 else 0)) *
        ∏ i, ρZ a (z i)) volume := by
    refine ((integrable_prod_ρZ (m + 1) ha).const_mul ((pA (m + 1) a)⁻¹ * (4 * a))).mono' ?_
      (.of_forall fun z => ?_)
    · have hm1 : Measurable (fun z : Vec (m + 1) => if 1 - a < |z 0| then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_lt measurable_const (measurable_abs.comp (measurable_pi_apply 0)))
          measurable_const measurable_const
      exact ((measurable_const.mul (measurable_const.mul hm1)).mul
        (Finset.measurable_prod _ fun i _ => (continuous_ρZ a).measurable.comp (measurable_pi_apply i))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg]
      · split_ifs
        · simp only [mul_one, mul_assoc]; exact le_rfl
        · simp only [mul_zero, zero_mul]
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hpA_pos.le) (by linarith))
            (Finset.prod_nonneg fun _ _ => ρZ_nonneg a _)
      · split_ifs
        · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hpA_pos.le) (by linarith))
            (Finset.prod_nonneg fun _ _ => ρZ_nonneg a _)
        · simp
  have hstep1 : (∫ z : Vec (m + 1), (z 0 ^ 2 * gStar (m + 1) a z - r1 a (z 0) ^ 2 * gStar (m + 1) a z)) ≤
      ∫ z : Vec (m + 1), (pA (m + 1) a)⁻¹ * (4 * a * (if 1 - a < |z 0| then 1 else 0)) *
        ∏ i, ρZ a (z i) := by
    refine integral_mono ((hgMom 0).sub hint_r1) hdom_int fun z => ?_
    by_cases hz : z ∈ AZ (m + 1) a
    · have hgval : gStar (m + 1) a z = (pA (m + 1) a)⁻¹ * ∏ i, ρZ a (z i) := by
        unfold gStar; simp [hz]
      rw [hgval]
      have hfactor : z 0 ^ 2 * ((pA (m + 1) a)⁻¹ * ∏ i, ρZ a (z i)) -
          r1 a (z 0) ^ 2 * ((pA (m + 1) a)⁻¹ * ∏ i, ρZ a (z i)) =
          (pA (m + 1) a)⁻¹ * (z 0 ^ 2 - r1 a (z 0) ^ 2) * ∏ i, ρZ a (z i) := by ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sq_sub_r1_sq_le ha ha1 (hz.1 0)) (inv_nonneg.mpr hpA_pos.le))
        (Finset.prod_nonneg fun _ _ => ρZ_nonneg a _)
    · have hgval : gStar (m + 1) a z = 0 := by unfold gStar; simp [hz]
      rw [hgval, mul_zero, mul_zero, sub_self]
      split_ifs
      · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hpA_pos.le) (by linarith))
          (Finset.prod_nonneg fun _ _ => ρZ_nonneg a _)
      · simp
  have hdom_eval : (∫ z : Vec (m + 1), (pA (m + 1) a)⁻¹ * (4 * a * (if 1 - a < |z 0| then 1 else 0)) *
      ∏ i, ρZ a (z i)) = (pA (m + 1) a)⁻¹ * (4 * a ^ 2) := by
    have hfn : (fun z : Vec (m + 1) =>
        (pA (m + 1) a)⁻¹ * (4 * a * (if 1 - a < |z 0| then 1 else 0)) * ∏ i, ρZ a (z i)) =
        fun z => ((pA (m + 1) a)⁻¹ * (4 * a)) *
          ∏ i : Fin (m + 1), (if i = 0 then (if 1 - a < |z i| then ρZ a (z i) else 0) else ρZ a (z i)) := by
      funext z
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ρZ a (z i)) (Finset.mem_univ (0 : Fin (m + 1))),
        ← Finset.mul_prod_erase Finset.univ
          (fun i => if i = 0 then (if 1 - a < |z i| then ρZ a (z i) else 0) else ρZ a (z i))
          (Finset.mem_univ (0 : Fin (m + 1)))]
      simp only [↓reduceIte]
      have hrest : (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
          if i = 0 then (if 1 - a < |z i| then ρZ a (z i) else 0) else ρZ a (z i)) =
          ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), ρZ a (z i) :=
        Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [hrest]
      by_cases h : 1 - a < |z 0|
      · simp only [h, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte, mul_zero, zero_mul]
    rw [hfn, integral_const_mul]
    change ((pA (m + 1) a)⁻¹ * (4 * a)) *
      (∫ z : Fin (m + 1) → ℝ, ∏ i, (if i = 0 then (if 1 - a < |z i| then ρZ a (z i) else 0) else ρZ a (z i))
        ∂Measure.pi (fun _ => volume)) = _
    rw [integral_fintype_prod_eq_prod
      (f := fun i t => if i = 0 then (if 1 - a < |t| then ρZ a t else 0) else ρZ a t)]
    rw [Finset.prod_eq_single (0 : Fin (m + 1))]
    · simp only [↓reduceIte, integral_ρZ_outer ha ha1]; ring
    · intro i _ hi0; simp [hi0, integral_ρZ ha ha1]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  calc (∫ z : Vec (m + 1), (z 0 ^ 2 * gStar (m + 1) a z - r1 a (z 0) ^ 2 * gStar (m + 1) a z))
      ≤ (pA (m + 1) a)⁻¹ * (4 * a ^ 2) := hstep1.trans_eq hdom_eval
    _ ≤ (3 / 2) * (4 * a ^ 2) := by
        have hinv : (pA (m + 1) a)⁻¹ ≤ 3 / 2 := by
          rw [inv_le_iff_one_le_mul₀ hpA_pos]; linarith [hpA.1]
        exact mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = 6 * a ^ 2 := by ring

private theorem diffEntropy_fStar (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    diffEntropy (fStar (m + 1) a) = Real.log (pA (m + 1) a * 2 ^ (m + 1)) := by
  have hfLog := fStar_logConcave m ha ha1
  have hfn : (fun u : Vec (m + 1) => fStar (m + 1) a u * Real.log (fStar (m + 1) a u)) =
      fun u => -(Real.log (pA (m + 1) a * 2 ^ (m + 1))) * fStar (m + 1) a u := by
    funext u
    unfold fStar
    by_cases hu : u ∈ AU (m + 1) a
    · simp only [hu, ↓reduceIte, Real.log_inv]; ring
    · simp only [hu, ↓reduceIte, zero_mul, mul_zero]
  rw [diffEntropy, LogConcaveEntropy278.entropy, hfn, integral_const_mul, hfLog.mass]
  ring

private theorem integrable_neg_log_gStar (m : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (i : Fin (m + 1)) :
    Integrable (fun z : Vec (m + 1) => -(Real.log (2 * ρZ a (z i))) * gStar (m + 1) a z) volume := by
  have hpA_pos : 0 < pA (m + 1) a := by linarith [(pA_bounds m ha ha1).1]
  set M : ℝ := (pA (m + 1) a)⁻¹ * (1 / 2)
  have hdom : Integrable ((cubeZ (m + 1) a).indicator (fun _ : Vec (m + 1) => M)) volume :=
    (integrableOn_const (s := cubeZ (m + 1) a) (C := M)
      (hs := volume_cubeZ_ne_top (m + 1) a)).integrable_indicator
      (isClosed_cubeZ (m + 1) a).measurableSet
  refine hdom.mono' ?_ (.of_forall fun z => ?_)
  · have hm1 : Measurable (fun z : Vec (m + 1) => -(Real.log (2 * ρZ a (z i)))) :=
      ((continuous_const.mul ((continuous_ρZ a).comp (continuous_apply i))).measurable.log).neg
    have hm2 : Measurable (gStar (m + 1) a) := (gStar_logConcave m ha ha1).upper.measurable
    exact (hm1.mul hm2).aestronglyMeasurable
  · by_cases hz : z ∈ AZ (m + 1) a
    · rw [Set.indicator_of_mem hz.1]
      unfold gStar
      simp only [hz, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ρZ a (z j)) (Finset.mem_univ i)]
      have hfac : -(Real.log (2 * ρZ a (z i))) * ((pA (m + 1) a)⁻¹ *
          (ρZ a (z i) * ∏ j ∈ Finset.univ.erase i, ρZ a (z j))) =
          (pA (m + 1) a)⁻¹ * (-(Real.log (2 * ρZ a (z i))) * ρZ a (z i)) *
            ∏ j ∈ Finset.univ.erase i, ρZ a (z j) := by ring
      rw [hfac, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hpA_pos.le)
        (neg_log_two_mul_ρZ_nonneg a (z i))) (Finset.prod_nonneg fun _ _ => ρZ_nonneg a _))]
      have hprod_le : (∏ j ∈ Finset.univ.erase i, ρZ a (z j)) ≤ 1 := by
        calc ∏ j ∈ Finset.univ.erase i, ρZ a (z j)
            ≤ ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
              prod_le_prod_of_nonneg _ (fun _ _ => ρZ_nonneg a _)
                (fun _ _ => (ρZ_le_half a _).trans (by norm_num))
          _ = 1 := by simp
      have hlog_le : -(Real.log (2 * ρZ a (z i))) * ρZ a (z i) ≤ 1 / 2 := by
        have := abs_mul_log_two_mul_ρZ_le a (z i)
        rwa [abs_of_nonneg (neg_log_two_mul_ρZ_nonneg a (z i))] at this
      calc (pA (m + 1) a)⁻¹ * (-(Real.log (2 * ρZ a (z i))) * ρZ a (z i)) *
            ∏ j ∈ Finset.univ.erase i, ρZ a (z j)
          ≤ (pA (m + 1) a)⁻¹ * (-(Real.log (2 * ρZ a (z i))) * ρZ a (z i)) * 1 :=
            mul_le_mul_of_nonneg_left hprod_le
              (mul_nonneg (inv_nonneg.mpr hpA_pos.le) (neg_log_two_mul_ρZ_nonneg a (z i)))
        _ = (pA (m + 1) a)⁻¹ * (-(Real.log (2 * ρZ a (z i))) * ρZ a (z i)) := mul_one _
        _ ≤ M := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hpA_pos.le)
    · have hg0 : gStar (m + 1) a z = 0 := by unfold gStar; simp [hz]
      rw [hg0, mul_zero, norm_zero]
      by_cases hzc : z ∈ cubeZ (m + 1) a
      · rw [Set.indicator_of_mem hzc]; dsimp [M]; positivity
      · rw [Set.indicator_of_notMem hzc]

private theorem diffEntropy_gStar_sub_fStar (m : ℕ) {a : ℝ} (ha : 0 < a) (ha4 : a ≤ 1 / 4) :
    ((m + 1 : ℕ) : ℝ) * a / 48 ≤
      diffEntropy (gStar (m + 1) a) - diffEntropy (fStar (m + 1) a) := by
  have ha1 : a < 1 := by linarith
  have hpA := pA_bounds m ha ha1
  have hpA_pos : 0 < pA (m + 1) a := by linarith [hpA.1]
  have hgLog := gStar_logConcave m ha ha1
  have hgLaw := hgLog.law
  have hpoint : ∀ z : Vec (m + 1),
      -(gStar (m + 1) a z * Real.log (gStar (m + 1) a z)) =
        Real.log (pA (m + 1) a * 2 ^ (m + 1)) * gStar (m + 1) a z +
          ∑ i : Fin (m + 1), -(Real.log (2 * ρZ a (z i))) * gStar (m + 1) a z := by
    intro z
    by_cases hg0 : gStar (m + 1) a z = 0
    · simp [hg0]
    · have hzA : z ∈ AZ (m + 1) a := by
        by_contra hnot; exact hg0 (by unfold gStar; simp [hnot])
      have hρpos : ∀ i : Fin (m + 1), 0 < ρZ a (z i) := fun i => by
        by_contra hle; push Not at hle
        have h0 : ρZ a (z i) = 0 := le_antisymm hle (ρZ_nonneg a _)
        apply hg0
        unfold gStar
        simp only [hzA, ↓reduceIte]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
      have hdecomp : gStar (m + 1) a z =
          (pA (m + 1) a * 2 ^ (m + 1))⁻¹ * ∏ i : Fin (m + 1), (2 * ρZ a (z i)) := by
        unfold gStar
        simp only [hzA, ↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        field_simp
      have hlog : Real.log (gStar (m + 1) a z) =
          -Real.log (pA (m + 1) a * 2 ^ (m + 1)) +
            ∑ i : Fin (m + 1), Real.log (2 * ρZ a (z i)) := by
        rw [hdecomp, Real.log_mul (by positivity)
          (Finset.prod_ne_zero_iff.mpr fun i _ => by linarith [hρpos i]),
          Real.log_inv, Real.log_prod fun i _ => by linarith [hρpos i]]
      rw [hlog, ← Finset.sum_mul]
      have hsum_neg : (∑ i : Fin (m + 1), -(Real.log (2 * ρZ a (z i)))) =
          -(∑ i : Fin (m + 1), Real.log (2 * ρZ a (z i))) := by
        rw [Finset.sum_neg_distrib]
      rw [hsum_neg]
      ring
  have hent_g : diffEntropy (gStar (m + 1) a) =
      Real.log (pA (m + 1) a * 2 ^ (m + 1)) +
        ∑ i : Fin (m + 1), ∫ z : Vec (m + 1), -(Real.log (2 * ρZ a (z i))) * gStar (m + 1) a z := by
    rw [diffEntropy, LogConcaveEntropy278.entropy, ← integral_neg]
    simp_rw [hpoint]
    rw [integral_add (hgLaw.integrable.const_mul _)
      (integrable_finsetSum _ fun i _ => integrable_neg_log_gStar m ha ha1 i),
      integral_const_mul, hgLog.mass, mul_one,
      integral_finsetSum _ fun i _ => integrable_neg_log_gStar m ha ha1 i]
  rw [hent_g, diffEntropy_fStar m ha ha1, add_sub_cancel_left]
  have hterm : ∀ i : Fin (m + 1),
      a / 48 ≤ ∫ z : Vec (m + 1), -(Real.log (2 * ρZ a (z i))) * gStar (m + 1) a z := by
    intro i
    have : ∀ _ : Fin (m + 1), IsProbabilityMeasure (μZ1 a) := fun _ => prob_μZ1 ha ha1
    have : IsProbabilityMeasure (μZn (m + 1) a) := prob_μZn (m + 1) ha ha1
    have : IsProbabilityMeasure (μZn m a) := prob_μZn m ha ha1
    have : IsProbabilityMeasure (μZ1 a) := prob_μZ1 ha ha1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μZ1 a) i
    let E : Set (Vec (m + 1)) := e ⁻¹' (Set.Icc (-(1 + a)) (1 + a) ×ˢ Bother m a)
    have hsub : E ⊆ AZ (m + 1) a := fun z hz => mem_AZ_of_mem_Bother ha i (abs_le.mpr hz.1) hz.2
    have hE_meas : MeasurableSet E :=
      e.measurable (measurableSet_Icc.prod (isClosed_Bother m a).measurableSet)
    have h1 : (∫ z : Vec (m + 1), -(Real.log (2 * ρZ a (z i))) * gStar (m + 1) a z) =
        (pA (m + 1) a)⁻¹ *
          ∫ z in AZ (m + 1) a, -(Real.log (2 * ρZ a (z i))) ∂μZn (m + 1) a := by
      rw [← hgLaw.integral, densityMeasure_gStar m ha ha1, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hpA_pos.le), smul_eq_mul]
    have hinv_ge : 1 ≤ (pA (m + 1) a)⁻¹ := (one_le_inv₀ hpA_pos).mpr hpA.2
    have hint_log_μZn : Integrable (fun z : Vec (m + 1) => -(Real.log (2 * ρZ a (z i)))) (μZn (m + 1) a) := by
      rw [μZn_eq_densityMeasure (m + 1) ha ha1, (law_prod_ρZ (m + 1) ha ha1).integrable_iff]
      have hfn : (fun z : Vec (m + 1) => -(Real.log (2 * ρZ a (z i))) * ∏ j, ρZ a (z j)) =
          fun z => ∏ j : Fin (m + 1),
            (if j = i then -(Real.log (2 * ρZ a (z j))) * ρZ a (z j) else ρZ a (z j)) := by
        funext z
        rw [← Finset.mul_prod_erase Finset.univ (fun j => ρZ a (z j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ
            (fun j => if j = i then -(Real.log (2 * ρZ a (z j))) * ρZ a (z j) else ρZ a (z j))
            (Finset.mem_univ i)]
        simp only [↓reduceIte, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [hfn]
      refine Integrable.fintype_prod
        (f := fun j t => if j = i then -(Real.log (2 * ρZ a t)) * ρZ a t else ρZ a t) fun j => ?_
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte]; exact integrable_ρZ_neg_log ha
      · simp only [hji, ↓reduceIte]; exact integrable_ρZ ha
    have hnn_log : ∀ z : Vec (m + 1), 0 ≤ -(Real.log (2 * ρZ a (z i))) := fun z => by
      rcases (ρZ_nonneg a (z i)).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.log_zero, neg_zero]
      · exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [ρZ_le_half a (z i)]))
    have hmono : (∫ z in E, -(Real.log (2 * ρZ a (z i))) ∂μZn (m + 1) a) ≤
        ∫ z in AZ (m + 1) a, -(Real.log (2 * ρZ a (z i))) ∂μZn (m + 1) a :=
      setIntegral_mono_set hint_log_μZn.integrableOn (ae_of_all _ hnn_log) (ae_of_all _ hsub)
    have hprod_eq : (∫ z in E, -(Real.log (2 * ρZ a (z i))) ∂μZn (m + 1) a) =
        (∫ t in Set.Icc (-(1 + a)) (1 + a), -(Real.log (2 * ρZ a t)) ∂μZ1 a) *
          (μZn m a (Bother m a)).toReal := by
      rw [← integral_indicator hE_meas]
      have hfn : E.indicator (fun z : Vec (m + 1) => -(Real.log (2 * ρZ a (z i)))) =
          fun z => ((Set.Icc (-(1 + a)) (1 + a)).indicator (fun t => -(Real.log (2 * ρZ a t))) (e z).1) *
            ((Bother m a).indicator (fun _ => (1 : ℝ)) (e z).2) := by
        funext z
        by_cases h1' : (e z).1 ∈ Set.Icc (-(1 + a)) (1 + a)
        · by_cases h2' : (e z).2 ∈ Bother m a
          · have hmem : z ∈ E := ⟨h1', h2'⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h1', Set.indicator_of_mem h2', mul_one]
            rfl
          · have hnot : z ∉ E := fun h => h2' h.2
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h2', mul_zero]
        · have hnot : z ∉ E := fun h => h1' h.1
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h1', zero_mul]
      rw [hfn]
      unfold μZn
      rw [hmp.integral_comp' (g := fun p : ℝ × Vec m =>
        (Set.Icc (-(1 + a)) (1 + a)).indicator (fun t => -(Real.log (2 * ρZ a t))) p.1 *
          (Bother m a).indicator (fun _ => (1 : ℝ)) p.2)]
      rw [integral_prod_mul, integral_indicator measurableSet_Icc,
        integral_indicator (isClosed_Bother m a).measurableSet, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real]
    have h1d : (∫ t in Set.Icc (-(1 + a)) (1 + a), -(Real.log (2 * ρZ a t)) ∂μZ1 a) =
        ∫ t, -(Real.log (2 * ρZ a t)) * ρZ a t := by
      rw [setIntegral_congr_set (μZ1_Icc_ae_univ ha), Measure.restrict_univ,
        μZ1, LogConcaveEntropy278.densityMeasure,
        integral_withDensity_eq_integral_toReal_smul₀
          ((continuous_ρZ a).measurable.ennreal_ofReal.aemeasurable)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (ρZ_nonneg a t), smul_eq_mul, mul_comm]
    have hlow : a / 48 ≤ ∫ z in AZ (m + 1) a, -(Real.log (2 * ρZ a (z i))) ∂μZn (m + 1) a := by
      calc a / 48 = (a / 32) * (2 / 3) := by ring
        _ ≤ (∫ t, -(Real.log (2 * ρZ a t)) * ρZ a t) * (μZn m a (Bother m a)).toReal :=
            mul_le_mul (integral_ρZ_neg_log ha ha4) (Bother_prob_ge m ha ha1) (by norm_num)
              (integral_nonneg fun t => neg_log_two_mul_ρZ_nonneg a t)
        _ = ∫ z in E, -(Real.log (2 * ρZ a (z i))) ∂μZn (m + 1) a := by rw [hprod_eq, h1d]
        _ ≤ ∫ z in AZ (m + 1) a, -(Real.log (2 * ρZ a (z i))) ∂μZn (m + 1) a := hmono
    rw [h1]
    calc a / 48 = 1 * (a / 48) := (one_mul _).symm
      _ ≤ (pA (m + 1) a)⁻¹ *
            ∫ z in AZ (m + 1) a, -(Real.log (2 * ρZ a (z i))) ∂μZn (m + 1) a :=
          mul_le_mul hinv_ge hlow (by positivity) (inv_nonneg.mpr hpA_pos.le)
  calc ((m + 1 : ℕ) : ℝ) * a / 48
      = ∑ _i : Fin (m + 1), (a / 48) := by simp [Finset.sum_const, mul_div_assoc]
    _ ≤ ∑ i : Fin (m + 1), ∫ z : Vec (m + 1), -(Real.log (2 * ρZ a (z i))) * gStar (m + 1) a z :=
        Finset.sum_le_sum fun i _ => hterm i

/-! ## Section 5: Scalar rescaling, coupling, `W_p` bounds, and `prop_8_2_proved` -/

private def scaleEquiv {n : ℕ} (σ : ℝ) (hσ : 0 < σ) : Vec n ≃ₗ[ℝ] Vec n where
  toFun x := σ⁻¹ • x
  invFun y := σ • y
  map_add' x y := smul_add σ⁻¹ x y
  map_smul' c x := smul_comm σ⁻¹ c x
  left_inv x := by simp [smul_smul, hσ.ne']
  right_inv y := by simp [smul_smul, hσ.ne']

private theorem mat_scaleEquiv {n : ℕ} (σ : ℝ) (hσ : 0 < σ) :
    LogConcaveEntropy278.Affine.mat (scaleEquiv (n := n) σ hσ) = σ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [LogConcaveEntropy278.Affine.mat, LinearMap.toMatrix'_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  change (σ⁻¹ • (Pi.single j (1 : ℝ) : Vec n)) i = σ⁻¹ * (if i = j then 1 else 0)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]

private theorem abs_det_scaleEquiv {n : ℕ} (σ : ℝ) (hσ : 0 < σ) :
    |((scaleEquiv (n := n) σ hσ : Vec n →ₗ[ℝ] Vec n).det)| = (σ⁻¹) ^ n := by
  rw [← LogConcaveEntropy278.Affine.mat_det, mat_scaleEquiv, Matrix.det_smul, Matrix.det_one,
    mul_one, Fintype.card_fin, abs_of_pos (by positivity)]

private theorem scale_logConcave {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {h : Vec n → ℝ}
    (hh : LogConcaveDensity h) :
    LogConcaveDensity (LogConcaveEntropy278.Affine.transform (scaleEquiv σ hσ) 0 h) := by
  set d : ℝ := |((scaleEquiv (n := n) σ hσ : Vec n →ₗ[ℝ] Vec n).det)|
  have hd_pos : 0 < d := by dsimp [d]; rw [abs_det_scaleEquiv]; positivity
  have hcont : Continuous (fun y : Vec n => σ • y) := continuous_const_smul σ
  refine ⟨fun y => div_nonneg (hh.nonneg _) hd_pos.le,
    (LogConcaveEntropy278.Affine.integral_transform (scaleEquiv σ hσ) 0 h).trans hh.mass,
    ?_, ?_⟩
  · intro x y hy
    have hlt : h (σ • x) < y * d := by
      have h1 : h (σ • x) / d < y := by
        simpa [LogConcaveEntropy278.Affine.transform, scaleEquiv, d] using hy
      exact (div_lt_iff₀ hd_pos).mp h1
    filter_upwards [hcont.continuousAt.eventually (hh.upper (σ • x) (y * d) hlt)] with z hz
    show LogConcaveEntropy278.Affine.transform (scaleEquiv σ hσ) 0 h z < y
    simp only [LogConcaveEntropy278.Affine.transform, sub_zero, scaleEquiv, LinearEquiv.coe_symm_mk]
    exact (div_lt_iff₀ hd_pos).mpr hz
  · have hset : {y : Vec n | 0 < LogConcaveEntropy278.Affine.transform (scaleEquiv σ hσ) 0 h y} =
        {y : Vec n | 0 < h (σ • y)} := by
      ext y
      simp only [Set.mem_ofPred_eq, LogConcaveEntropy278.Affine.transform, sub_zero, scaleEquiv,
        LinearEquiv.coe_symm_mk]
      exact div_pos_iff_of_pos_right hd_pos
    rw [hset]
    refine ⟨?_, ?_⟩
    · intro x hx y hy α β hα hβ hαβ
      change 0 < h (σ • (α • x + β • y))
      rw [smul_add, smul_comm σ α x, smul_comm σ β y]
      exact hh.concave.1 hx hy hα hβ hαβ
    · intro x hx y hy α β hα hβ hαβ
      have hlog_eq : ∀ w : Vec n, 0 < h (σ • w) →
          Real.log (LogConcaveEntropy278.Affine.transform (scaleEquiv σ hσ) 0 h w) =
            Real.log (h (σ • w)) - Real.log d := fun w hw => by
        simp only [LogConcaveEntropy278.Affine.transform, sub_zero]
        change Real.log (h (σ • w) / d) = Real.log (h (σ • w)) - Real.log d
        rw [Real.log_div hw.ne' hd_pos.ne']
      have hcomb_pos : 0 < h (σ • (α • x + β • y)) := by
        rw [smul_add, smul_comm σ α x, smul_comm σ β y]
        exact hh.concave.1 hx hy hα hβ hαβ
      change α • Real.log (LogConcaveEntropy278.Affine.transform (scaleEquiv σ hσ) 0 h x) +
          β • Real.log (LogConcaveEntropy278.Affine.transform (scaleEquiv σ hσ) 0 h y) ≤
          Real.log (LogConcaveEntropy278.Affine.transform (scaleEquiv σ hσ) 0 h (α • x + β • y))
      rw [hlog_eq x hx, hlog_eq y hy, hlog_eq _ hcomb_pos]
      have hconc := hh.concave.2 hx hy hα hβ hαβ
      simp only [smul_eq_mul] at hconc ⊢
      rw [smul_add, smul_comm σ α x, smul_comm σ β y]
      have hconst : α * Real.log d + β * Real.log d = Real.log d := by rw [← add_mul, hαβ, one_mul]
      linarith

private theorem scale_isotropic_even {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {h : Vec n → ℝ}
    (hh : LogConcaveDensity h) (heven : IsEvenDensity h)
    (hmean : LogConcaveEntropy278.Affine.mean h = 0)
    (hcov : LogConcaveEntropy278.Affine.cov h = (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    IsotropicLogConcave (LogConcaveEntropy278.Affine.transform (scaleEquiv σ hσ) 0 h) ∧
      IsEvenDensity (LogConcaveEntropy278.Affine.transform (scaleEquiv σ hσ) 0 h) := by
  refine ⟨⟨scale_logConcave hσ hh, ?_, ?_⟩, ?_⟩
  · rw [LogConcaveEntropy278.Affine.mean_transform (scaleEquiv σ hσ) 0 hh.law hh.moments,
      hmean, map_zero, add_zero]
  · rw [LogConcaveEntropy278.Affine.cov_transform (scaleEquiv σ hσ) 0 hh.law hh.moments,
      mat_scaleEquiv, hcov, Matrix.transpose_smul, Matrix.transpose_one]
    ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    have hcoeff : σ⁻¹ * (σ ^ 2 * σ⁻¹) = 1 := by field_simp [hσ.ne']
    rw [← mul_assoc, ← mul_assoc, show σ⁻¹ * σ ^ 2 * σ⁻¹ = 1 by field_simp [hσ.ne'], one_mul]
  · intro y
    simp only [LogConcaveEntropy278.Affine.transform, sub_zero, scaleEquiv,
      LinearEquiv.coe_symm_mk]
    rw [smul_neg, heven (σ • y)]

private theorem scale_diffEntropy {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {h : Vec n → ℝ}
    (hh : LogConcaveDensity h) :
    diffEntropy (LogConcaveEntropy278.Affine.transform (scaleEquiv σ hσ) 0 h) =
      diffEntropy h - (n : ℝ) * Real.log σ := by
  rw [diffEntropy, LogConcaveEntropy278.Affine.entropy_transform (scaleEquiv σ hσ) 0 hh.law,
    abs_det_scaleEquiv, Real.log_pow, Real.log_inv]
  change diffEntropy h + (n : ℝ) * -Real.log σ = diffEntropy h - (n : ℝ) * Real.log σ
  ring

private theorem eLpNorm_bounds_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {D : α → ℝ} (hDm : Measurable D) (hDnn : ∀ x, 0 ≤ D x)
    {M_inf M_1 : ℝ} (hMinf : 0 ≤ M_inf) (hM1 : 0 ≤ M_1)
    (hae_inf : ∀ᵐ x ∂μ, D x ≤ M_inf)
    (hL1 : (∫ x, D x ∂μ) ≤ M_1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm D p μ ≤ ENNReal.ofReal M_inf ∧
      (p ≠ ∞ → eLpNorm D p μ ≤
        ENNReal.ofReal (M_inf ^ (1 - 1 / p.toReal) * M_1 ^ (1 / p.toReal))) := by
  have hinf_bound : eLpNorm D p μ ≤ ENNReal.ofReal M_inf := by
    have h1 := eLpNorm_le_of_ae_bound (μ := μ) (f := D) (p := p) (C := M_inf)
      hDm.aestronglyMeasurable
      (hae_inf.mono fun x hx => by rwa [Real.norm_of_nonneg (hDnn x)])
    simpa [measure_univ] using h1
  refine ⟨hinf_bound, fun hp_ne => ?_⟩
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp; exact not_le.mpr zero_lt_one hp
  set q : ℝ := p.toReal
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_ne hp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  simp only [eLpNorm, hp0, hp_ne, hDm.aestronglyMeasurable, ↓reduceIte, eLpNorm']
  have hD_int : Integrable D μ := by
    refine (integrable_const M_inf).mono' hDm.aestronglyMeasurable ?_
    exact hae_inf.mono fun x hx => by rwa [Real.norm_of_nonneg (hDnn x)]
  have hlint : (∫⁻ x, ‖D x‖ₑ ^ q ∂μ) ≤ ENNReal.ofReal (M_inf ^ (q - 1) * M_1) := by
    calc (∫⁻ x, ‖D x‖ₑ ^ q ∂μ)
        ≤ ∫⁻ x, ENNReal.ofReal (M_inf ^ (q - 1) * D x) ∂μ := by
          refine lintegral_mono_ae (hae_inf.mono fun x hx => ?_)
          have hnorm : ‖D x‖ₑ = ENNReal.ofReal (D x) := by
            rw [Real.eNorm_eq_ofReal (hDnn x)]
          rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (hDnn x) hq0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : D x ^ q = D x ^ (q - 1) * D x := by
            conv_lhs => rw [show q = (q - 1) + 1 by ring]
            rcases (hDnn x).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
            · rw [Real.rpow_add hpos, Real.rpow_one]
          rw [hpow]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hDnn x) hx (by linarith)) (hDnn x)
      _ = ENNReal.ofReal (∫ x, M_inf ^ (q - 1) * D x ∂μ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hD_int.const_mul _)
            (ae_of_all _ fun x => mul_nonneg (Real.rpow_nonneg hMinf _) (hDnn x))]
      _ = ENNReal.ofReal (M_inf ^ (q - 1) * ∫ x, D x ∂μ) := by rw [integral_const_mul]
      _ ≤ ENNReal.ofReal (M_inf ^ (q - 1) * M_1) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hL1 (Real.rpow_nonneg hMinf _))
  calc (∫⁻ x, ‖D x‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ (ENNReal.ofReal (M_inf ^ (q - 1) * M_1)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal ((M_inf ^ (q - 1) * M_1) ^ (1 / q)) :=
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hMinf _) hM1) (by positivity)
    _ = ENNReal.ofReal (M_inf ^ (1 - 1 / q) * M_1 ^ (1 / q)) := by
        congr 1
        rw [Real.mul_rpow (Real.rpow_nonneg hMinf _) hM1, ← Real.rpow_mul hMinf]
        congr 2
        field_simp [hq0.ne']

end TransportSharp

/-- **Proposition 8.2 (`prop:transport-sharp`)**: Sharp lower-bound witnesses for the
Wasserstein entropy-continuity modulus `Φ_p(n W_p(X, Y))` simultaneously for all `1 ≤ p ≤ ∞`. -/
theorem prop_8_2_proved :
    ∃ a₀ c C : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℝ), 0 < a → a < a₀ →
        ∃ (f g : Vec n → ℝ),
          IsotropicLogConcave f ∧ IsEvenDensity f ∧
          IsotropicLogConcave g ∧ IsEvenDensity g ∧
          c * (n : ℝ) * a ≤ diffEntropy g - diffEntropy f ∧
          ∀ (p : ℝ≥0∞), 1 ≤ p →
            wassersteinDist p f g ≠ ∞ ∧
            phiModulus p ((n : ℝ) * (wassersteinDist p f g).toReal) ≤ C * (n : ℝ) * a := by
  refine ⟨1 / 1500, 1 / 100, 300, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n hn a ha ha0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one] at *
  have ha4 : a ≤ 1 / 4 := by linarith
  have ha1 : a < 1 := by linarith
  set fS := TransportSharp.fStar (m + 1) a
  set gS := TransportSharp.gStar (m + 1) a
  have hfS_lc : LogConcaveDensity fS := TransportSharp.fStar_logConcave m ha ha1
  have hgS_lc : LogConcaveDensity gS := TransportSharp.gStar_logConcave m ha ha1
  have hfS_mean : LogConcaveEntropy278.Affine.mean fS = 0 :=
    TransportSharp.mean_eq_zero_of_flip_inv (TransportSharp.fStar_flip_inv (m + 1) a)
  have hgS_mean : LogConcaveEntropy278.Affine.mean gS = 0 :=
    TransportSharp.mean_eq_zero_of_flip_inv (TransportSharp.gStar_flip_inv (m + 1) a)
  set vU := TransportSharp.vU m a
  set vZ := TransportSharp.vZ m a
  have hfS_cov : LogConcaveEntropy278.Affine.cov fS = vU • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
    TransportSharp.cov_eq_smul_one_of_symm (TransportSharp.fStar_flip_inv (m + 1) a)
      (TransportSharp.fStar_perm_inv (m + 1) a)
  have hgS_cov : LogConcaveEntropy278.Affine.cov gS = vZ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
    TransportSharp.cov_eq_smul_one_of_symm (TransportSharp.gStar_flip_inv (m + 1) a)
      (TransportSharp.gStar_perm_inv (m + 1) a)
  have hvU_ge : 2 / 9 ≤ vU := TransportSharp.vU_ge m ha ha1
  have hvU_le_vZ : vU ≤ vZ := TransportSharp.vU_le_vZ m ha ha1
  have hvZ_sub : vZ - vU ≤ 6 * a ^ 2 := TransportSharp.vZ_sub_vU_le m ha ha1
  have hvU_pos : 0 < vU := by linarith
  have hvZ_pos : 0 < vZ := by linarith
  set σU : ℝ := Real.sqrt vU
  set σZ : ℝ := Real.sqrt vZ
  have hσU_pos : 0 < σU := Real.sqrt_pos.mpr hvU_pos
  have hσZ_pos : 0 < σZ := Real.sqrt_pos.mpr hvZ_pos
  have hσU_sq : σU ^ 2 = vU := Real.sq_sqrt hvU_pos.le
  have hσZ_sq : σZ ^ 2 = vZ := Real.sq_sqrt hvZ_pos.le
  have hσU_ge : 1 / 3 ≤ σU := Real.le_sqrt_of_sq_le (by linarith)
  have hσZ_ge : 1 / 3 ≤ σZ := Real.le_sqrt_of_sq_le (by linarith)
  have hσU_le_σZ : σU ≤ σZ := Real.sqrt_le_sqrt hvU_le_vZ
  set f := LogConcaveEntropy278.Affine.transform (TransportSharp.scaleEquiv σU hσU_pos) 0 fS
  set g := LogConcaveEntropy278.Affine.transform (TransportSharp.scaleEquiv σZ hσZ_pos) 0 gS
  obtain ⟨hf_iso, hf_even⟩ := TransportSharp.scale_isotropic_even hσU_pos hfS_lc
    (TransportSharp.fStar_even (m + 1) a) hfS_mean (by rwa [hσU_sq])
  obtain ⟨hg_iso, hg_even⟩ := TransportSharp.scale_isotropic_even hσZ_pos hgS_lc
    (TransportSharp.gStar_even (m + 1) a) hgS_mean (by rwa [hσZ_sq])
  refine ⟨f, g, hf_iso, hf_even, hg_iso, hg_even, ?_, ?_⟩
  · -- Entropy lower bound
    have hdiff_star : ((m + 1 : ℕ) : ℝ) * a / 48 ≤ diffEntropy gS - diffEntropy fS :=
      TransportSharp.diffEntropy_gStar_sub_fStar m ha ha4
    rw [TransportSharp.scale_diffEntropy hσZ_pos hgS_lc,
      TransportSharp.scale_diffEntropy hσU_pos hfS_lc]
    have hlog_ratio : Real.log σZ - Real.log σU ≤ (27 / 2) * a ^ 2 := by
      have h1 : Real.log σZ - Real.log σU = (1 / 2) * Real.log (vZ / vU) := by
        rw [← Real.log_div hσZ_pos.ne' hσU_pos.ne',
          show vZ / vU = (σZ / σU) ^ 2 by rw [div_pow, hσZ_sq, hσU_sq], Real.log_pow]
        ring
      rw [h1]
      have h2 : Real.log (vZ / vU) ≤ vZ / vU - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hvZ_pos hvU_pos)
      have h3 : vZ / vU - 1 ≤ 27 * a ^ 2 := by
        rw [show vZ / vU - 1 = (vZ - vU) / vU by field_simp [hvU_pos.ne']]
        rw [div_le_iff₀ hvU_pos]
        nlinarith
      linarith
    have hnat_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hscale : ((m + 1 : ℕ) : ℝ) * (Real.log σZ - Real.log σU) ≤
        ((m + 1 : ℕ) : ℝ) * ((27 / 2) * a ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_ratio hnat_pos.le
    have ha_margin : (1 / 100 : ℝ) * a ≤ a / 48 - (27 / 2) * a ^ 2 := by nlinarith
    have hmul_margin : ((m + 1 : ℕ) : ℝ) * ((1 / 100 : ℝ) * a) ≤
        ((m + 1 : ℕ) : ℝ) * (a / 48 - (27 / 2) * a ^ 2) :=
      mul_le_mul_of_nonneg_left ha_margin hnat_pos.le
    linarith
  · -- Wasserstein & phiModulus bounds simultaneously for all 1 ≤ p ≤ ∞
    set μgS : Measure (Vec (m + 1)) := LogConcaveEntropy278.densityMeasure volume gS
    have : IsProbabilityMeasure μgS := hgS_lc.law.prob
    let T : Vec (m + 1) → Vec (m + 1) × Vec (m + 1) :=
      fun z => (σU⁻¹ • TransportSharp.Rn (m + 1) a z, σZ⁻¹ • z)
    have hT_cont : Continuous T :=
      ((TransportSharp.continuous_Rn (m + 1) ha ha1).const_smul σU⁻¹).prodMk
        (continuous_const_smul σZ⁻¹)
    set π : Measure (Vec (m + 1) × Vec (m + 1)) := μgS.map T
    have hCoup : IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) := by
      refine ⟨⟨by rw [Measure.map_apply hT_cont.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩, ?_, ?_⟩
      · rw [Measure.map_map continuous_fst.measurable hT_cont.measurable]
        have hcomp : Prod.fst ∘ T = (fun u : Vec (m + 1) => TransportSharp.scaleEquiv σU hσU_pos u + 0) ∘
            TransportSharp.Rn (m + 1) a := by
          funext z; simp [T, TransportSharp.scaleEquiv]
        have hmeas_sc : Measurable (fun u : Vec (m + 1) => TransportSharp.scaleEquiv σU hσU_pos u + 0) :=
          ((TransportSharp.scaleEquiv σU hσU_pos).toContinuousLinearEquiv.continuous.add
            continuous_const).measurable
        rw [hcomp, ← Measure.map_map hmeas_sc
          (TransportSharp.continuous_Rn (m + 1) ha ha1).measurable,
          TransportSharp.map_Rn_gStar m ha ha1]
        exact LogConcaveEntropy278.Affine.map_withDensity (TransportSharp.scaleEquiv σU hσU_pos) 0 hfS_lc.law
      · rw [Measure.map_map continuous_snd.measurable hT_cont.measurable]
        have hcomp : Prod.snd ∘ T = fun z : Vec (m + 1) => TransportSharp.scaleEquiv σZ hσZ_pos z + 0 := by
          funext z; simp [T, TransportSharp.scaleEquiv]
        rw [hcomp]
        exact LogConcaveEntropy278.Affine.map_withDensity (TransportSharp.scaleEquiv σZ hσZ_pos) 0 hgS_lc.law
    let D : Vec (m + 1) → ℝ := fun z => euclidNorm (σZ⁻¹ • z - σU⁻¹ • TransportSharp.Rn (m + 1) a z)
    have hD_cont : Continuous D :=
      TransportSharp.continuous_euclidNorm.comp
        ((continuous_const_smul σZ⁻¹).sub
          ((TransportSharp.continuous_Rn (m + 1) ha ha1).const_smul σU⁻¹))
    have hσ_inv_le : σU⁻¹ ≤ 3 := by rw [inv_le_iff_one_le_mul₀ hσU_pos]; linarith
    have hσ_diff : |σZ⁻¹ - σU⁻¹| ≤ 81 * a ^ 2 := by
      have hle : σZ⁻¹ ≤ σU⁻¹ := inv_anti₀ hσU_pos hσU_le_σZ
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      have heq : -(σZ⁻¹ - σU⁻¹) = (vZ - vU) / (σU * σZ * (σZ + σU)) := by
        have hsqdiff : σZ ^ 2 - σU ^ 2 = (σZ - σU) * (σZ + σU) := by ring
        rw [← hσZ_sq, ← hσU_sq, hsqdiff]
        field_simp [hσU_pos.ne', hσZ_pos.ne', (show σZ + σU ≠ 0 by linarith)]
        ring
      rw [heq, div_le_iff₀ (by positivity)]
      have hden : 2 / 27 ≤ σU * σZ * (σZ + σU) := by nlinarith
      nlinarith
    have hD_split : ∀ z : Vec (m + 1),
        D z ≤ 3 * euclidNorm (z - TransportSharp.Rn (m + 1) a z) + 81 * a ^ 2 * euclidNorm z := by
      intro z
      have hvec : σZ⁻¹ • z - σU⁻¹ • TransportSharp.Rn (m + 1) a z =
          σU⁻¹ • (z - TransportSharp.Rn (m + 1) a z) + (σZ⁻¹ - σU⁻¹) • z := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      dsimp only [D]
      rw [hvec]
      calc euclidNorm (σU⁻¹ • (z - TransportSharp.Rn (m + 1) a z) + (σZ⁻¹ - σU⁻¹) • z)
          ≤ euclidNorm (σU⁻¹ • (z - TransportSharp.Rn (m + 1) a z)) +
              euclidNorm ((σZ⁻¹ - σU⁻¹) • z) := TransportSharp.euclidNorm_add_le _ _
        _ = |σU⁻¹| * euclidNorm (z - TransportSharp.Rn (m + 1) a z) +
              |σZ⁻¹ - σU⁻¹| * euclidNorm z := by
            rw [TransportSharp.euclidNorm_smul, TransportSharp.euclidNorm_smul]
        _ ≤ 3 * euclidNorm (z - TransportSharp.Rn (m + 1) a z) + 81 * a ^ 2 * euclidNorm z := by
            rw [abs_of_pos (inv_pos.mpr hσU_pos)]
            exact add_le_add (mul_le_mul_of_nonneg_right hσ_inv_le (euclidNorm_nonneg _))
              (mul_le_mul_of_nonneg_right hσ_diff (euclidNorm_nonneg _))
    set N : ℝ := ((m + 1 : ℕ) : ℝ)
    have hN_ge1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_pos m
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN_ge1
    set M_inf : ℝ := 200 * a * Real.sqrt (1 + N * a)
    set M_1 : ℝ := 200 * N * a ^ 2
    have hMinf_pos : 0 < M_inf := by dsimp [M_inf]; positivity
    have hM1_pos : 0 < M_1 := by dsimp [M_1]; positivity
    have hAZ_ae : ∀ᵐ z ∂μgS, z ∈ TransportSharp.AZ (m + 1) a := by
      rw [ae_iff]
      change LogConcaveEntropy278.densityMeasure volume gS (TransportSharp.AZ (m + 1) a)ᶜ = 0
      rw [LogConcaveEntropy278.densityMeasure,
        withDensity_apply _ (TransportSharp.isClosed_AZ (m + 1) a).measurableSet.compl]
      refine setLIntegral_eq_zero (TransportSharp.isClosed_AZ (m + 1) a).measurableSet.compl fun z hz => ?_
      have hg0 : gS z = 0 := by
        dsimp only [gS, TransportSharp.gStar]
        simp only [Set.mem_compl_iff] at hz
        simp [hz]
      rw [hg0, ENNReal.ofReal_zero]; rfl
    have hD_inf_on_AZ : ∀ z ∈ TransportSharp.AZ (m + 1) a, D z ≤ M_inf := by
      intro z hz
      have hnorm_z : euclidNorm z ≤ 2 * Real.sqrt N := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hN_pos.le]
        calc euclidNormSq z = ∑ i : Fin (m + 1), z i ^ 2 := rfl
          _ ≤ ∑ _i : Fin (m + 1), (4 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hi : |z i| ≤ 2 := (hz.1 i).trans (by linarith)
              rw [← sq_abs]; nlinarith [abs_nonneg (z i)]
          _ = 2 ^ 2 * N := by simp [N]; ring
      have hnorm_disp : euclidNorm (z - TransportSharp.Rn (m + 1) a z) ≤ 3 * a * Real.sqrt (1 + N * a) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        calc euclidNormSq (z - TransportSharp.Rn (m + 1) a z)
            = ∑ i : Fin (m + 1), |z i - TransportSharp.r1 a (z i)| ^ 2 := by
              simp only [euclidNormSq, Pi.sub_apply, TransportSharp.Rn, sq_abs]
          _ ≤ ∑ i : Fin (m + 1), a * max 0 (|z i| - (1 - a)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              obtain ⟨h1, h2⟩ := TransportSharp.abs_sub_r1_le ha ha1 (hz.1 i)
              rw [sq]
              exact mul_le_mul h1 h2 (abs_nonneg _) ha.le
          _ = a * ∑ i : Fin (m + 1), max 0 (|z i| - (1 - a)) := by rw [← Finset.mul_sum]
          _ ≤ a * (8 * a * (1 + N * a)) := mul_le_mul_of_nonneg_left hz.2 ha.le
          _ ≤ 3 ^ 2 * a ^ 2 * (1 + N * a) := by nlinarith [sq_nonneg a]
      have hterm2 : 81 * a ^ 2 * (2 * Real.sqrt N) ≤ 162 * a * Real.sqrt (1 + N * a) := by
        have hsqrt_le : a * Real.sqrt N ≤ Real.sqrt (1 + N * a) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [mul_pow, Real.sq_sqrt hN_pos.le]
          nlinarith [sq_nonneg a]
        nlinarith
      calc D z ≤ 3 * euclidNorm (z - TransportSharp.Rn (m + 1) a z) + 81 * a ^ 2 * euclidNorm z :=
            hD_split z
        _ ≤ 3 * (3 * a * Real.sqrt (1 + N * a)) + 81 * a ^ 2 * (2 * Real.sqrt N) :=
            add_le_add (mul_le_mul_of_nonneg_left hnorm_disp (by norm_num))
              (mul_le_mul_of_nonneg_left hnorm_z (by positivity))
        _ ≤ 9 * a * Real.sqrt (1 + N * a) + 162 * a * Real.sqrt (1 + N * a) := by linarith
        _ ≤ M_inf := by dsimp [M_inf]; nlinarith [Real.sqrt_nonneg (1 + N * a)]
    have hD_L1 : (∫ z, D z ∂μgS) ≤ M_1 := by
      have hpA := TransportSharp.pA_bounds m ha ha1
      have hpA_pos : 0 < TransportSharp.pA (m + 1) a := by linarith [hpA.1]
      have hD_int : Integrable D μgS := by
        refine (integrable_const M_inf).mono' hD_cont.aestronglyMeasurable ?_
        exact hAZ_ae.mono fun z hz => by
          rw [Real.norm_of_nonneg (euclidNorm_nonneg _)]
          exact hD_inf_on_AZ z hz
      have hbound_int : Integrable (fun z : Vec (m + 1) =>
          (3 * a * ∑ i : Fin (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0)) + 162 * N * a ^ 2) μgS := by
        have hsum_int : Integrable (fun z : Vec (m + 1) =>
            ∑ i : Fin (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0)) μgS := by
          refine integrable_finsetSum _ fun i _ => ?_
          refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun z => by split_ifs <;> simp)
          exact (Measurable.ite (measurableSet_lt measurable_const
            (measurable_abs.comp (measurable_pi_apply i))) measurable_const measurable_const).aestronglyMeasurable
        exact (hsum_int.const_mul (3 * a)).add (integrable_const _)
      have hstep_ae : ∀ᵐ z ∂μgS, D z ≤
          (3 * a * ∑ i : Fin (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0)) + 162 * N * a ^ 2 := by
        refine hAZ_ae.mono fun z hz => ?_
        have hnorm_z : euclidNorm z ≤ 2 * N := by
          calc euclidNorm z ≤ ∑ i : Fin (m + 1), |z i| := TransportSharp.euclidNorm_le_sum_abs z
            _ ≤ ∑ _i : Fin (m + 1), (2 : ℝ) :=
                Finset.sum_le_sum fun i _ => (hz.1 i).trans (by linarith)
            _ = 2 * N := by simp [N]; ring
        have hnorm_disp : euclidNorm (z - TransportSharp.Rn (m + 1) a z) ≤
            a * ∑ i : Fin (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0) := by
          calc euclidNorm (z - TransportSharp.Rn (m + 1) a z)
              ≤ ∑ i : Fin (m + 1), |z i - TransportSharp.r1 a (z i)| :=
                TransportSharp.euclidNorm_le_sum_abs _
            _ ≤ ∑ i : Fin (m + 1), a * (if 1 - a < |z i| then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases h : 1 - a < |z i|
                · simp only [h, ↓reduceIte, mul_one]
                  exact (TransportSharp.abs_sub_r1_le ha ha1 (hz.1 i)).1
                · simp only [h, ↓reduceIte, mul_zero]
                  push Not at h
                  rw [TransportSharp.abs_sub_r1_eq_zero ha h, abs_zero]
            _ = a * ∑ i : Fin (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0) := by
                rw [← Finset.mul_sum]
        calc D z ≤ 3 * euclidNorm (z - TransportSharp.Rn (m + 1) a z) + 81 * a ^ 2 * euclidNorm z :=
              hD_split z
          _ ≤ 3 * (a * ∑ i : Fin (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0)) +
                81 * a ^ 2 * (2 * N) :=
              add_le_add (mul_le_mul_of_nonneg_left hnorm_disp (by norm_num))
                (mul_le_mul_of_nonneg_left hnorm_z (by positivity))
          _ = (3 * a * ∑ i : Fin (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0)) + 162 * N * a ^ 2 := by
              ring
      have hcoord_int : ∀ i : Fin (m + 1),
          (∫ z, (if 1 - a < |z i| then (1 : ℝ) else 0) ∂μgS) ≤ (3 / 2) * a := by
        intro i
        rw [hgS_lc.law.integral]
        have hdom : Integrable (fun z : Vec (m + 1) =>
            (TransportSharp.pA (m + 1) a)⁻¹ *
              ∏ j : Fin (m + 1), (if j = i then (if 1 - a < |z j| then TransportSharp.ρZ a (z j) else 0)
                else TransportSharp.ρZ a (z j))) volume := by
          refine ((TransportSharp.integrable_prod_ρZ (m + 1) ha).const_mul
            (TransportSharp.pA (m + 1) a)⁻¹).mono' ?_ (.of_forall fun z => ?_)
          · refine (measurable_const.mul (Finset.measurable_prod _ fun j _ => ?_)).aestronglyMeasurable
            by_cases hji : j = i
            · simp only [hji, ↓reduceIte]
              exact Measurable.ite (measurableSet_lt measurable_const
                (measurable_abs.comp (measurable_pi_apply i)))
                ((TransportSharp.continuous_ρZ a).measurable.comp (measurable_pi_apply i)) measurable_const
            · simp only [hji, ↓reduceIte]
              exact (TransportSharp.continuous_ρZ a).measurable.comp (measurable_pi_apply j)
          · have hnn_j : ∀ j : Fin (m + 1),
                0 ≤ (if j = i then (if 1 - a < |z j| then TransportSharp.ρZ a (z j) else 0)
                  else TransportSharp.ρZ a (z j)) := fun j => by
              split_ifs <;> first | exact TransportSharp.ρZ_nonneg a _ | exact le_rfl
            rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hpA_pos.le)
              (Finset.prod_nonneg fun j _ => hnn_j j))]
            refine mul_le_mul_of_nonneg_left (TransportSharp.prod_le_prod_of_nonneg _ (fun j _ => hnn_j j) fun j _ => ?_)
              (inv_nonneg.mpr hpA_pos.le)
            split_ifs <;> first | exact le_rfl | exact TransportSharp.ρZ_nonneg a _
        have hint_lhs : Integrable (fun z : Vec (m + 1) =>
            (if 1 - a < |z i| then (1 : ℝ) else 0) * gS z) volume := by
          refine hgS_lc.law.integrable.mono' ?_ (.of_forall fun z => ?_)
          · exact ((Measurable.ite (measurableSet_lt measurable_const
              (measurable_abs.comp (measurable_pi_apply i))) measurable_const measurable_const).aestronglyMeasurable.mul
              hgS_lc.law.integrable.aestronglyMeasurable)
          · split_ifs
            · rw [one_mul, Real.norm_of_nonneg (hgS_lc.nonneg z)]
            · rw [zero_mul, norm_zero]; exact hgS_lc.nonneg z
        have hle_dom : (∫ z : Vec (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0) * gS z) ≤
            ∫ z : Vec (m + 1), (TransportSharp.pA (m + 1) a)⁻¹ *
              ∏ j : Fin (m + 1), (if j = i then (if 1 - a < |z j| then TransportSharp.ρZ a (z j) else 0)
                else TransportSharp.ρZ a (z j)) := by
          refine integral_mono hint_lhs hdom fun z => ?_
          have hnn_rhs : 0 ≤ (TransportSharp.pA (m + 1) a)⁻¹ *
              ∏ j : Fin (m + 1), (if j = i then (if 1 - a < |z j| then TransportSharp.ρZ a (z j) else 0)
                else TransportSharp.ρZ a (z j)) := by
            refine mul_nonneg (inv_nonneg.mpr hpA_pos.le) (Finset.prod_nonneg fun j _ => ?_)
            split_ifs <;> first | exact TransportSharp.ρZ_nonneg a _ | exact le_rfl
          by_cases hz : z ∈ TransportSharp.AZ (m + 1) a
          · have hval : gS z = (TransportSharp.pA (m + 1) a)⁻¹ * ∏ j, TransportSharp.ρZ a (z j) := by
              dsimp only [gS, TransportSharp.gStar]; simp [hz]
            rw [hval]
            rw [← Finset.mul_prod_erase Finset.univ (fun j => TransportSharp.ρZ a (z j)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ
                (fun j => if j = i then (if 1 - a < |z j| then TransportSharp.ρZ a (z j) else 0)
                  else TransportSharp.ρZ a (z j))
                (Finset.mem_univ i)]
            simp only [↓reduceIte]
            have hrest : (∏ j ∈ Finset.univ.erase i,
                if j = i then (if 1 - a < |z j| then TransportSharp.ρZ a (z j) else 0)
                  else TransportSharp.ρZ a (z j)) =
                ∏ j ∈ Finset.univ.erase i, TransportSharp.ρZ a (z j) :=
              Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
            rw [hrest]
            by_cases h : 1 - a < |z i| <;> simp [h]
          · have hval : gS z = 0 := by dsimp only [gS, TransportSharp.gStar]; simp [hz]
            rw [hval, mul_zero]; exact hnn_rhs
        have hdom_eq : (∫ z : Vec (m + 1), (TransportSharp.pA (m + 1) a)⁻¹ *
            ∏ j : Fin (m + 1), (if j = i then (if 1 - a < |z j| then TransportSharp.ρZ a (z j) else 0)
              else TransportSharp.ρZ a (z j))) = (TransportSharp.pA (m + 1) a)⁻¹ * a := by
          rw [integral_const_mul]
          change (TransportSharp.pA (m + 1) a)⁻¹ *
            (∫ z : Fin (m + 1) → ℝ, ∏ j, (if j = i then (if 1 - a < |z j| then TransportSharp.ρZ a (z j) else 0)
              else TransportSharp.ρZ a (z j)) ∂Measure.pi (fun _ => volume)) = _
          rw [integral_fintype_prod_eq_prod
            (f := fun j t => if j = i then (if 1 - a < |t| then TransportSharp.ρZ a t else 0)
              else TransportSharp.ρZ a t)]
          rw [Finset.prod_eq_single i]
          · simp only [↓reduceIte, TransportSharp.integral_ρZ_outer ha ha1]
          · intro j _ hji; simp [hji, TransportSharp.integral_ρZ ha ha1]
          · intro hi; exact absurd (Finset.mem_univ _) hi
        calc (∫ z : Vec (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0) * gS z)
            ≤ (TransportSharp.pA (m + 1) a)⁻¹ * a := hle_dom.trans_eq hdom_eq
          _ ≤ (3 / 2) * a := by
              have hinv : (TransportSharp.pA (m + 1) a)⁻¹ ≤ 3 / 2 := by
                rw [inv_le_iff_one_le_mul₀ hpA_pos]; linarith [hpA.1]
              exact mul_le_mul_of_nonneg_right hinv ha.le
      have hsum_int : Integrable (fun z : Vec (m + 1) =>
          ∑ i : Fin (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0)) μgS := by
        refine integrable_finsetSum _ fun i _ => ?_
        refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun z => by split_ifs <;> simp)
        exact (Measurable.ite (measurableSet_lt measurable_const
          (measurable_abs.comp (measurable_pi_apply i))) measurable_const measurable_const).aestronglyMeasurable
      calc (∫ z, D z ∂μgS)
          ≤ ∫ z, ((3 * a * ∑ i : Fin (m + 1), (if 1 - a < |z i| then (1 : ℝ) else 0)) + 162 * N * a ^ 2) ∂μgS :=
            integral_mono_ae hD_int hbound_int hstep_ae
        _ = 3 * a * (∑ i : Fin (m + 1), ∫ z, (if 1 - a < |z i| then (1 : ℝ) else 0) ∂μgS) + 162 * N * a ^ 2 := by
            rw [integral_add (hsum_int.const_mul _) (integrable_const _), integral_const_mul,
              integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
              integral_finsetSum _ fun i _ => by
                refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun z => by split_ifs <;> simp)
                exact (Measurable.ite (measurableSet_lt measurable_const
                  (measurable_abs.comp (measurable_pi_apply i))) measurable_const measurable_const).aestronglyMeasurable]
        _ ≤ 3 * a * (∑ _i : Fin (m + 1), (3 / 2) * a) + 162 * N * a ^ 2 := by
            gcongr with i _
            exact hcoord_int i
        _ = (9 / 2) * N * a ^ 2 + 162 * N * a ^ 2 := by simp [N]; ring
        _ ≤ M_1 := by dsimp [M_1]; nlinarith [sq_nonneg a]
    -- Now prove the Wasserstein & phiModulus bounds for every 1 ≤ p ≤ ∞
    intro p hp
    have hWp_le_lp : wassersteinDist p f g ≤ eLpNorm D p μgS := by
      calc wassersteinDist p f g
          ≤ lpDispNorm p π (fun w => w.2 - w.1) := iInf₂_le π hCoup
        _ = eLpNorm (fun w : Vec (m + 1) × Vec (m + 1) => euclidNorm (w.2 - w.1)) p (μgS.map T) := rfl
        _ = eLpNorm D p μgS := by
            have hcont_sub : Continuous (fun w : Vec (m + 1) × Vec (m + 1) => euclidNorm (w.2 - w.1)) :=
              TransportSharp.continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)
            rw [eLpNorm_map_measure hcont_sub.aestronglyMeasurable
              hT_cont.measurable.aemeasurable]
            rfl
    obtain ⟨hLp_inf, hLp_interp⟩ := TransportSharp.eLpNorm_bounds_of_ae
      hD_cont.measurable (fun z => euclidNorm_nonneg _) hMinf_pos.le hM1_pos.le
      (hAZ_ae.mono hD_inf_on_AZ) hD_L1 hp
    have hWp_le_inf : wassersteinDist p f g ≤ ENNReal.ofReal M_inf :=
      hWp_le_lp.trans hLp_inf
    have hWp_ne_top : wassersteinDist p f g ≠ ∞ :=
      (lt_of_le_of_lt hWp_le_inf ENNReal.ofReal_lt_top).ne
    refine ⟨hWp_ne_top, ?_⟩
    set w : ℝ := (wassersteinDist p f g).toReal
    have hw_le_inf : w ≤ M_inf := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hWp_le_inf
      rwa [ENNReal.toReal_ofReal hMinf_pos.le] at this
    have hNa_pos : 0 < N * a := mul_pos hN_pos ha
    have h200sqrt2 : 200 * Real.sqrt 2 ≤ 300 := by
      have hsq : (200 * Real.sqrt 2) ^ 2 ≤ 300 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    by_cases hNa : N * a ≤ 1
    · -- Regime 1: n * a ≤ 1
      have hMinf_le : M_inf ≤ 300 * a := by
        dsimp only [M_inf]
        have hsqrt : Real.sqrt (1 + N * a) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
        nlinarith [Real.sqrt_nonneg 2]
      by_cases hpinf : p = ∞
      · subst hpinf
        have hnw : N * w ≤ 300 * (N * a) := by
          calc N * w ≤ N * M_inf := mul_le_mul_of_nonneg_left hw_le_inf hN_pos.le
            _ ≤ N * (300 * a) := mul_le_mul_of_nonneg_left hMinf_le hN_pos.le
            _ = 300 * (N * a) := by ring
        calc phiModulus ∞ (N * w)
            ≤ phiModulus ∞ (300 * (N * a)) := TransportSharp.phiModulus_mono hp hnw
          _ ≤ 300 * phiModulus ∞ (N * a) :=
              TransportSharp.phiModulus_mul_le hp (by norm_num) hNa_pos.le
          _ = 300 * N * a := by
              have hnot0 : ¬ N * a ≤ 0 := not_le.mpr hNa_pos
              simp only [phiModulus, hnot0, hNa, ↓reduceIte]
              ring
      · set q : ℝ := p.toReal
        have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hpinf hp
        have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
        have hw_interp : w ≤ M_inf ^ (1 - 1 / q) * M_1 ^ (1 / q) := by
          have h1 := hWp_le_lp.trans (hLp_interp hpinf)
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hMinf_pos.le _)
            (Real.rpow_nonneg hM1_pos.le _))] at h2
        have hM1_le : M_1 ≤ 300 * N * a ^ 2 := by dsimp [M_1]; nlinarith [sq_nonneg a]
        have hinv_le1 : 1 / q ≤ 1 := div_le_one_of_le₀ hq1 hq0.le
        have h1sub_nn : 0 ≤ 1 - 1 / q := by linarith
        have hnw : N * w ≤ 300 * (N * a) ^ (1 + 1 / q) := by
          have hpow1 : M_inf ^ (1 - 1 / q) ≤ (300 * a) ^ (1 - 1 / q) :=
            Real.rpow_le_rpow hMinf_pos.le hMinf_le h1sub_nn
          have hpow2 : M_1 ^ (1 / q) ≤ (300 * N * a ^ 2) ^ (1 / q) :=
            Real.rpow_le_rpow hM1_pos.le hM1_le (by positivity)
          have hprod_eq : N * ((300 * a) ^ (1 - 1 / q) * (300 * N * a ^ 2) ^ (1 / q)) =
              300 * (N * a) ^ (1 + 1 / q) := by
            have hcomb : (300 * a) ^ (1 - 1 / q) * (300 * a) ^ (1 / q) = 300 * a := by
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < 300 * a),
                show (1 - 1 / q) + 1 / q = 1 by ring, Real.rpow_one]
            calc N * ((300 * a) ^ (1 - 1 / q) * (300 * N * a ^ 2) ^ (1 / q))
                = N * ((300 * a) ^ (1 - 1 / q) * ((300 * a) * (N * a)) ^ (1 / q)) := by
                  congr 3; ring
              _ = N * (((300 * a) ^ (1 - 1 / q) * (300 * a) ^ (1 / q)) * (N * a) ^ (1 / q)) := by
                  rw [Real.mul_rpow (by positivity) hNa_pos.le]; ring
              _ = N * ((300 * a) * (N * a) ^ (1 / q)) := by rw [hcomb]
              _ = 300 * ((N * a) * (N * a) ^ (1 / q)) := by ring
              _ = 300 * (N * a) ^ (1 + 1 / q) := by
                  rw [Real.rpow_add hNa_pos, Real.rpow_one]
          calc N * w ≤ N * (M_inf ^ (1 - 1 / q) * M_1 ^ (1 / q)) :=
                mul_le_mul_of_nonneg_left hw_interp hN_pos.le
            _ ≤ N * ((300 * a) ^ (1 - 1 / q) * (300 * N * a ^ 2) ^ (1 / q)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hM1_pos.le _)
                    (Real.rpow_nonneg (by positivity) _)) hN_pos.le
            _ = 300 * (N * a) ^ (1 + 1 / q) := hprod_eq
        have ht_pos : 0 < (N * a) ^ (1 + 1 / q) := Real.rpow_pos_of_pos hNa_pos _
        have ht_le1 : (N * a) ^ (1 + 1 / q) ≤ 1 :=
          Real.rpow_le_one hNa_pos.le hNa (by positivity)
        have hphi_t : phiModulus p ((N * a) ^ (1 + 1 / q)) = N * a := by
          have hnot0 : ¬ (N * a) ^ (1 + 1 / q) ≤ 0 := not_le.mpr ht_pos
          simp only [phiModulus, hnot0, ht_le1, hpinf, ↓reduceIte]
          change ((N * a) ^ (1 + 1 / q)) ^ ((1 : ℝ) / (1 + 1 / q)) = N * a
          rw [← Real.rpow_mul hNa_pos.le, mul_one_div_cancel (by positivity : 1 + 1 / q ≠ 0),
            Real.rpow_one]
        calc phiModulus p (N * w)
            ≤ phiModulus p (300 * (N * a) ^ (1 + 1 / q)) := TransportSharp.phiModulus_mono hp hnw
          _ ≤ 300 * phiModulus p ((N * a) ^ (1 + 1 / q)) :=
              TransportSharp.phiModulus_mul_le hp (by norm_num) ht_pos.le
          _ = 300 * N * a := by rw [hphi_t]; ring
    · -- Regime 2: n * a > 1
      push Not at hNa
      have hMinf_le : M_inf ≤ 300 * a * Real.sqrt (N * a) := by
        dsimp only [M_inf]
        have hsqrt : Real.sqrt (1 + N * a) ≤ Real.sqrt 2 * Real.sqrt (N * a) := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith)
        have h1 : 200 * a * Real.sqrt (1 + N * a) ≤ 200 * a * (Real.sqrt 2 * Real.sqrt (N * a)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
        have h2 : 200 * a * (Real.sqrt 2 * Real.sqrt (N * a)) =
            (200 * Real.sqrt 2) * (a * Real.sqrt (N * a)) := by ring
        have h3 : (200 * Real.sqrt 2) * (a * Real.sqrt (N * a)) ≤ 300 * (a * Real.sqrt (N * a)) :=
          mul_le_mul_of_nonneg_right h200sqrt2 (by positivity)
        linarith
      have hnw : N * w ≤ 300 * (N * a) ^ ((3 : ℝ) / 2) := by
        have hrpow : (N * a) * Real.sqrt (N * a) = (N * a) ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
            Real.rpow_add hNa_pos, Real.rpow_one]
        calc N * w ≤ N * M_inf := mul_le_mul_of_nonneg_left hw_le_inf hN_pos.le
          _ ≤ N * (300 * a * Real.sqrt (N * a)) := mul_le_mul_of_nonneg_left hMinf_le hN_pos.le
          _ = 300 * ((N * a) * Real.sqrt (N * a)) := by ring
          _ = 300 * (N * a) ^ ((3 : ℝ) / 2) := by rw [hrpow]
      have ht_gt1 : 1 < (N * a) ^ ((3 : ℝ) / 2) := Real.one_lt_rpow hNa (by norm_num)
      have hphi_t : phiModulus p ((N * a) ^ ((3 : ℝ) / 2)) = N * a := by
        have hnot0 : ¬ (N * a) ^ ((3 : ℝ) / 2) ≤ 0 := not_le.mpr (lt_trans zero_lt_one ht_gt1)
        have hnot1 : ¬ (N * a) ^ ((3 : ℝ) / 2) ≤ 1 := not_le.mpr ht_gt1
        simp only [phiModulus, hnot0, hnot1, ↓reduceIte]
        rw [← Real.rpow_mul hNa_pos.le, show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num,
          Real.rpow_one]
      calc phiModulus p (N * w)
          ≤ phiModulus p (300 * (N * a) ^ ((3 : ℝ) / 2)) := TransportSharp.phiModulus_mono hp hnw
        _ ≤ 300 * phiModulus p ((N * a) ^ ((3 : ℝ) / 2)) :=
            TransportSharp.phiModulus_mul_le hp (by norm_num) (lt_trans zero_lt_one ht_gt1).le
        _ = 300 * N * a := by rw [hphi_t]; ring

end ProjectionLoss

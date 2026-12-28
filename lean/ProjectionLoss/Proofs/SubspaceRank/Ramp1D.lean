-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.SubspaceRank.LowerLarge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Classical

namespace ProjectionLoss.SubspaceRank

/-! ## Elementary 1D calculus helpers: `∫_0^1 (-t log t) dt = 1/4` and `H_ramp` -/

/-- Exact integral `∫ t in (0 : ℝ)..1, -(t * Real.log t) = 1 / 4`. -/
theorem integral_neg_mul_log_zero_one :
    (∫ t in (0 : ℝ)..1, -(t * Real.log t)) = 1 / 4 := by
  have hcont : Continuous (fun t : ℝ => -(t * Real.log t)) := Real.continuous_mul_log.neg
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ -(t * Real.log t) ∧ -(t * Real.log t) ≤ 1 := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · have hlog_le0 : Real.log t ≤ 0 := Real.log_nonpos ht.1 ht.2
      have hnn : 0 ≤ -(t * Real.log t) := by nlinarith
      have hinv : Real.log (t⁻¹) ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      rw [Real.log_inv] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv ht_pos.le
      rw [mul_sub, mul_inv_cancel₀ ht_pos.ne', mul_one] at hmul
      exact ⟨hnn, by linarith⟩
  have hclose : ∀ ε : ℝ, 0 < ε → ε < 1 →
      |(∫ t in (0 : ℝ)..1, -(t * Real.log t)) - 1 / 4| ≤ 2 * ε := by
    intro ε hε0 hε1
    have hsplit : (∫ t in (0 : ℝ)..1, -(t * Real.log t)) =
        (∫ t in (0 : ℝ)..ε, -(t * Real.log t)) + (∫ t in ε..1, -(t * Real.log t)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 ε) (hcont.intervalIntegrable ε 1)).symm
    let F : ℝ → ℝ := fun t => t ^ 2 / 4 - t ^ 2 / 2 * Real.log t
    have hderiv : ∀ t ∈ Set.uIcc ε 1, HasDerivAt F (-(t * Real.log t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hε1.le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hε0 ht.1
      have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (2 * t / 4) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).div_const 4
      have hd2a : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * t / 2) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).div_const 2
      have hd2b : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 * Real.log x)
          ((2 * t / 2) * Real.log t + (t ^ 2 / 2) * t⁻¹) t := hd2a.mul hd2b
      convert hd1.sub hd2 using 1
      field_simp [ht_pos.ne']
      ring
    have hftc : (∫ t in ε..1, -(t * Real.log t)) = F 1 - F ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable ε 1)
    have hF1 : F 1 = 1 / 4 := by simp [F]
    have hpart1_nn : 0 ≤ ∫ t in (0 : ℝ)..ε, -(t * Real.log t) :=
      intervalIntegral.integral_nonneg hε0.le fun t ht => (hbound t ⟨ht.1, ht.2.trans hε1.le⟩).1
    have hpart1_le : (∫ t in (0 : ℝ)..ε, -(t * Real.log t)) ≤ ε := by
      calc (∫ t in (0 : ℝ)..ε, -(t * Real.log t))
          ≤ ∫ _t in (0 : ℝ)..ε, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hε0.le (hcont.intervalIntegrable 0 ε)
              (continuous_const.intervalIntegrable 0 ε) fun t ht =>
                (hbound t ⟨ht.1, ht.2.trans hε1.le⟩).2
        _ = ε := by simp
    have hlog_ε : 0 ≤ -(ε * Real.log ε) ∧ -(ε * Real.log ε) ≤ 1 := hbound ε ⟨hε0.le, hε1.le⟩
    have hFε_abs : |F ε| ≤ ε := by
      have h1 : 0 ≤ ε ^ 2 / 4 := by positivity
      have h2 : ε ^ 2 / 4 ≤ ε / 4 := by nlinarith
      have h3 : 0 ≤ -(ε ^ 2 / 2 * Real.log ε) := by
        have : -(ε ^ 2 / 2 * Real.log ε) = (ε / 2) * (-(ε * Real.log ε)) := by ring
        rw [this]; exact mul_nonneg (by positivity) hlog_ε.1
      have h4 : -(ε ^ 2 / 2 * Real.log ε) ≤ ε / 2 := by
        have : -(ε ^ 2 / 2 * Real.log ε) = (ε / 2) * (-(ε * Real.log ε)) := by ring
        rw [this]; nlinarith
      have hFε_eq : F ε = ε ^ 2 / 4 + (-(ε ^ 2 / 2 * Real.log ε)) := by dsimp [F]; ring
      rw [hFε_eq, abs_of_nonneg (by linarith)]
      linarith
    rw [hsplit, hftc, hF1]
    have hdiff : (∫ t in (0 : ℝ)..ε, -(t * Real.log t)) + (1 / 4 - F ε) - 1 / 4 =
        (∫ t in (0 : ℝ)..ε, -(t * Real.log t)) - F ε := by ring
    rw [hdiff]
    calc |(∫ t in (0 : ℝ)..ε, -(t * Real.log t)) - F ε|
        ≤ |∫ t in (0 : ℝ)..ε, -(t * Real.log t)| + |F ε| := abs_sub _ _
      _ = (∫ t in (0 : ℝ)..ε, -(t * Real.log t)) + |F ε| := by rw [abs_of_nonneg hpart1_nn]
      _ ≤ ε + ε := add_le_add hpart1_le hFε_abs
      _ = 2 * ε := by ring
  by_contra hne
  have hpos : 0 < |(∫ t in (0 : ℝ)..1, -(t * Real.log t)) - 1 / 4| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε := min (1 / 2 : ℝ) (|(∫ t in (0 : ℝ)..1, -(t * Real.log t)) - 1 / 4| / 4)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε2 : 2 * ε ≤ |(∫ t in (0 : ℝ)..1, -(t * Real.log t)) - 1 / 4| / 2 := by
    have := min_le_right (1 / 2 : ℝ) (|(∫ t in (0 : ℝ)..1, -(t * Real.log t)) - 1 / 4| / 4)
    linarith
  linarith [hclose ε hε0 hε1]

/-- Ramp function `H(d) = 2 a (1 - √(1 - d / a))` on `[0, a]`. -/
def H_ramp (a d : ℝ) : ℝ :=
  2 * a * (1 - Real.sqrt (1 - d / a))

theorem H_ramp_continuous (a : ℝ) : Continuous (H_ramp a) :=
  continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_id.div_const a))))

theorem H_ramp_zero {a : ℝ} : H_ramp a 0 = 0 := by
  simp [H_ramp]

theorem H_ramp_self {a : ℝ} (ha : 0 < a) : H_ramp a a = 2 * a := by
  simp [H_ramp, div_self ha.ne']

theorem H_ramp_nonneg {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hda : d ≤ a) :
    0 ≤ H_ramp a d := by
  unfold H_ramp
  have h1 : Real.sqrt (1 - d / a) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by have : 0 ≤ d / a := div_nonneg hd0 ha.le; linarith)
  nlinarith

theorem H_ramp_le {a d : ℝ} (ha : 0 < a) : H_ramp a d ≤ 2 * a := by
  unfold H_ramp
  have hsq : 0 ≤ Real.sqrt (1 - d / a) := Real.sqrt_nonneg _
  nlinarith

theorem H_ramp_sub_self {a d : ℝ} (ha : 0 < a) (hda : d ≤ a) :
    H_ramp a d - d = a * (1 - Real.sqrt (1 - d / a)) ^ 2 := by
  unfold H_ramp
  have hnn : 0 ≤ 1 - d / a := by
    have : d / a ≤ 1 := (div_le_one ha).mpr hda
    linarith
  have hsq : Real.sqrt (1 - d / a) ^ 2 = 1 - d / a := Real.sq_sqrt hnn
  have hcalc : (1 - Real.sqrt (1 - d / a)) ^ 2 =
      1 - 2 * Real.sqrt (1 - d / a) + Real.sqrt (1 - d / a) ^ 2 := by ring
  rw [hcalc, hsq]
  field_simp [ha.ne']
  ring

theorem H_ramp_sub_le {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hda : d ≤ a) :
    0 ≤ H_ramp a d - d ∧ H_ramp a d - d ≤ a ∧ H_ramp a d - d ≤ H_ramp a d := by
  rw [H_ramp_sub_self ha hda]
  have hsq_nn : 0 ≤ Real.sqrt (1 - d / a) := Real.sqrt_nonneg _
  have hsq_le1 : Real.sqrt (1 - d / a) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by have : 0 ≤ d / a := div_nonneg hd0 ha.le; linarith)
  have h1 : 0 ≤ 1 - Real.sqrt (1 - d / a) := by linarith
  have h2 : 1 - Real.sqrt (1 - d / a) ≤ 1 := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · have : (1 - Real.sqrt (1 - d / a)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h1 h2 2
    nlinarith
  · rw [← H_ramp_sub_self ha hda]; linarith

theorem H_ramp_mono {a : ℝ} (ha : 0 < a) {d₁ d₂ : ℝ} (h12 : d₁ ≤ d₂) :
    H_ramp a d₁ ≤ H_ramp a d₂ := by
  unfold H_ramp
  have hle : 1 - d₂ / a ≤ 1 - d₁ / a := by
    have := div_le_div_of_nonneg_right h12 ha.le
    linarith
  have hsq : Real.sqrt (1 - d₂ / a) ≤ Real.sqrt (1 - d₁ / a) := Real.sqrt_le_sqrt hle
  nlinarith

theorem H_ramp_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (H_ramp a) (Set.Icc 0 a) := by
  intro d₁ h1 d₂ h2 hlt
  unfold H_ramp
  have h1' : 0 ≤ 1 - d₂ / a := by have : d₂ / a ≤ 1 := (div_le_one ha).mpr h2.2; linarith
  have hlt' : 1 - d₂ / a < 1 - d₁ / a := by
    have := div_lt_div_of_pos_right hlt ha
    linarith
  have hsq : Real.sqrt (1 - d₂ / a) < Real.sqrt (1 - d₁ / a) := Real.sqrt_lt_sqrt h1' hlt'
  nlinarith

theorem H_ramp_convexOn {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Set.Icc 0 a) (H_ramp a) := by
  refine ⟨convex_Icc 0 a, fun d₁ h1 d₂ h2 s t hs ht hst => ?_⟩
  set u₁ := 1 - d₁ / a
  set u₂ := 1 - d₂ / a
  have hu₁ : 0 ≤ u₁ := by have : d₁ / a ≤ 1 := (div_le_one ha).mpr h1.2; linarith
  have hu₂ : 0 ≤ u₂ := by have : d₂ / a ≤ 1 := (div_le_one ha).mpr h2.2; linarith
  have hu_comb : 1 - (s * d₁ + t * d₂) / a = s * u₁ + t * u₂ := by
    dsimp only [u₁, u₂]; field_simp [ha.ne']; nlinarith
  -- Concavity of `Real.sqrt`: `s √u₁ + t √u₂ ≤ √(s u₁ + t u₂)`!
  have hsqrt_conc : s * Real.sqrt u₁ + t * Real.sqrt u₂ ≤ Real.sqrt (s * u₁ + t * u₂) := by
    have hsq_le : (s * Real.sqrt u₁ + t * Real.sqrt u₂) ^ 2 ≤ s * u₁ + t * u₂ := by
      have h1_sq : Real.sqrt u₁ ^ 2 = u₁ := Real.sq_sqrt hu₁
      have h2_sq : Real.sqrt u₂ ^ 2 = u₂ := Real.sq_sqrt hu₂
      have hdiff : s * u₁ + t * u₂ - (s * Real.sqrt u₁ + t * Real.sqrt u₂) ^ 2 =
          s * t * (Real.sqrt u₁ - Real.sqrt u₂) ^ 2 := by
        have hsum : s + t = 1 := hst
        calc s * u₁ + t * u₂ - (s * Real.sqrt u₁ + t * Real.sqrt u₂) ^ 2
            = (s + t) * (s * Real.sqrt u₁ ^ 2 + t * Real.sqrt u₂ ^ 2) -
                (s * Real.sqrt u₁ + t * Real.sqrt u₂) ^ 2 := by rw [hsum, one_mul, h1_sq, h2_sq]
          _ = s * t * (Real.sqrt u₁ - Real.sqrt u₂) ^ 2 := by ring
      have hnn : 0 ≤ s * t * (Real.sqrt u₁ - Real.sqrt u₂) ^ 2 := by positivity
      linarith
    calc s * Real.sqrt u₁ + t * Real.sqrt u₂
        = Real.sqrt ((s * Real.sqrt u₁ + t * Real.sqrt u₂) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (s * u₁ + t * u₂) := Real.sqrt_le_sqrt hsq_le
  simp only [H_ramp, smul_eq_mul]
  rw [hu_comb]
  have hlin : s * (2 * a * (1 - Real.sqrt u₁)) + t * (2 * a * (1 - Real.sqrt u₂)) =
      2 * a * (1 - (s * Real.sqrt u₁ + t * Real.sqrt u₂)) := by
    have : s + t = 1 := hst; nlinarith
  rw [hlin]
  nlinarith

/-! ## 1D ramp transport `T_1d`, piecewise-quadratic inverse `S_1d`, and derivative `S'_1d` -/

/-- 1D increasing ramp transport from `[l, r]` onto `[l - a, r + a]` (for `r - l ≥ 2 a > 0`). -/
def T_1d (l r a z : ℝ) : ℝ :=
  if z < l + a then l + a - H_ramp a (l + a - z)
  else if r - a < z then r - a + H_ramp a (z - (r - a))
  else z

/-- 1D piecewise-quadratic inverse transport from `[l - a, r + a]` onto `[l, r]`. -/
def S_1d (l r a z' : ℝ) : ℝ :=
  if z' < l + a then z' + (l + a - z') ^ 2 / (4 * a)
  else if r - a < z' then z' - (z' - (r - a)) ^ 2 / (4 * a)
  else z'

/-- Derivative `S'_1d` of `S_1d` on `[l - a, r + a]` (vanishes outside `[l - a, r + a]`). -/
def S'_1d (l r a z' : ℝ) : ℝ :=
  (2 * a)⁻¹ * max 0 (min (2 * a) (min (z' - l + a) (r + a - z')))

theorem S'_1d_nonneg {a : ℝ} (ha : 0 < a) (l r z' : ℝ) : 0 ≤ S'_1d l r a z' :=
  mul_nonneg (inv_pos.mpr (by positivity)).le (le_max_left _ _)

theorem S'_1d_le_one {a : ℝ} (ha : 0 < a) (l r z' : ℝ) : S'_1d l r a z' ≤ 1 := by
  unfold S'_1d
  have hmax : max 0 (min (2 * a) (min (z' - l + a) (r + a - z'))) ≤ 2 * a :=
    max_le (by positivity) (min_le_left _ _)
  calc (2 * a)⁻¹ * max 0 (min (2 * a) (min (z' - l + a) (r + a - z')))
      ≤ (2 * a)⁻¹ * (2 * a) := mul_le_mul_of_nonneg_left hmax (inv_pos.mpr (by positivity)).le
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem T_1d_continuous {l r a : ℝ} (ha : 0 < a) (hL : 2 * a ≤ r - l) :
    Continuous (T_1d l r a) := by
  have hmid : l + a ≤ r - a := by linarith
  have heq : T_1d l r a = fun z =>
      z + (if z ≤ l + a then -(H_ramp a (l + a - z) - (l + a - z)) else 0) +
          (if r - a ≤ z then H_ramp a (z - (r - a)) - (z - (r - a)) else 0) := by
    funext z
    unfold T_1d
    by_cases h1 : z < l + a
    · have h1' : z ≤ l + a := h1.le
      have h2' : ¬ r - a ≤ z := by linarith
      simp [h1, h1', h2']; ring
    · push Not at h1
      by_cases h2 : r - a < z
      · have h2' : r - a ≤ z := h2.le
        rcases h1.eq_or_lt with rfl | h1gt
        · linarith
        · simp [not_lt.mpr h1, not_le.mpr h1gt, h2, h2']; ring
      · push Not at h2
        rcases h1.eq_or_lt with rfl | h1gt
        · rcases h2.eq_or_lt with h2eq | h2lt
          · rw [← h2eq]; simp [H_ramp_zero]
          · simp [not_le.mpr h2lt, not_lt.mpr h2lt.le, H_ramp_zero]
        · rcases h2.eq_or_lt with rfl | h2lt
          · simp [not_le.mpr h1gt, not_lt.mpr h1gt.le, H_ramp_zero]
          · simp [not_lt.mpr h1, not_le.mpr h1gt, not_lt.mpr h2, not_le.mpr h2lt]
  rw [heq]
  have hc1 : Continuous (fun z : ℝ =>
      if z ≤ l + a then -(H_ramp a (l + a - z) - (l + a - z)) else 0) := by
    have hcl : ContinuousOn (fun z : ℝ => -(H_ramp a (l + a - z) - (l + a - z))) (Set.Iic (l + a)) :=
      (((H_ramp_continuous a).comp (continuous_const.sub continuous_id)).sub
        (continuous_const.sub continuous_id)).neg.continuousOn
    have hcr : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ici (l + a)) := continuousOn_const
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := l + a)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · exact hcl.congr fun z hz => by simp [Set.mem_Iic.mp hz]
    · exact hcr.congr fun z hz => by
        rcases (Set.mem_Ici.mp hz).eq_or_lt with rfl | hgt
        · simp [H_ramp_zero]
        · simp [not_le.mpr hgt]
  have hc2 : Continuous (fun z : ℝ =>
      if r - a ≤ z then H_ramp a (z - (r - a)) - (z - (r - a)) else 0) := by
    have hcl : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Iic (r - a)) := continuousOn_const
    have hcr : ContinuousOn (fun z : ℝ => H_ramp a (z - (r - a)) - (z - (r - a))) (Set.Ici (r - a)) :=
      (((H_ramp_continuous a).comp (continuous_id.sub continuous_const)).sub
        (continuous_id.sub continuous_const)).continuousOn
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := r - a)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · exact hcl.congr fun z hz => by
        rcases (Set.mem_Iic.mp hz).eq_or_lt with rfl | hlt
        · simp [H_ramp_zero]
        · simp [not_le.mpr hlt]
    · exact hcr.congr fun z hz => by simp [Set.mem_Ici.mp hz]
  exact (continuous_id.add hc1).add hc2

theorem T_1d_mem_Icc {l r a z : ℝ} (ha : 0 < a) (hL : 2 * a ≤ r - l)
    (hzl : l ≤ z) (hzr : z ≤ r) : T_1d l r a z ∈ Set.Icc (l - a) (r + a) := by
  unfold T_1d
  split_ifs with h1 h2
  · have hd0 : 0 ≤ l + a - z := by linarith
    have hda : l + a - z ≤ a := by linarith
    have hH0 := H_ramp_nonneg ha hd0 hda
    have hH2 := H_ramp_le (d := l + a - z) ha
    constructor <;> linarith
  · have hd0 : 0 ≤ z - (r - a) := by linarith
    have hda : z - (r - a) ≤ a := by linarith
    have hH0 := H_ramp_nonneg ha hd0 hda
    have hH2 := H_ramp_le (d := z - (r - a)) ha
    constructor <;> linarith
  · constructor <;> linarith

theorem S_1d_mem_Icc {l r a z' : ℝ} (ha : 0 < a) (hL : 2 * a ≤ r - l)
    (hzl : l - a ≤ z') (hzr : z' ≤ r + a) : S_1d l r a z' ∈ Set.Icc l r := by
  unfold S_1d
  split_ifs with h1 h2
  · set u := l + a - z'
    have hu0 : 0 ≤ u := by linarith
    have hu2 : u ≤ 2 * a := by linarith
    have h1' : l ≤ z' + u ^ 2 / (4 * a) := by
      have : z' + u ^ 2 / (4 * a) - l = (2 * a - u) ^ 2 / (4 * a) := by
        dsimp only [u]; field_simp [ha.ne']; ring
      have hnn : 0 ≤ (2 * a - u) ^ 2 / (4 * a) := by positivity
      linarith
    have h2' : z' + u ^ 2 / (4 * a) ≤ l + a := by
      have : l + a - (z' + u ^ 2 / (4 * a)) = u * (4 * a - u) / (4 * a) := by
        dsimp only [u]; field_simp [ha.ne']; ring
      have hnn : 0 ≤ u * (4 * a - u) / (4 * a) := by
        have : 0 ≤ 4 * a - u := by linarith
        positivity
      linarith
    exact ⟨h1', by linarith⟩
  · set u := z' - (r - a)
    have hu0 : 0 ≤ u := by linarith
    have hu2 : u ≤ 2 * a := by linarith
    have h1' : r - a ≤ z' - u ^ 2 / (4 * a) := by
      have : z' - u ^ 2 / (4 * a) - (r - a) = u * (4 * a - u) / (4 * a) := by
        dsimp only [u]; field_simp [ha.ne']; ring
      have hnn : 0 ≤ u * (4 * a - u) / (4 * a) := by
        have : 0 ≤ 4 * a - u := by linarith
        positivity
      linarith
    have h2' : z' - u ^ 2 / (4 * a) ≤ r := by
      have : r - (z' - u ^ 2 / (4 * a)) = (2 * a - u) ^ 2 / (4 * a) := by
        dsimp only [u]; field_simp [ha.ne']; ring
      have hnn : 0 ≤ (2 * a - u) ^ 2 / (4 * a) := by positivity
      linarith
    exact ⟨by linarith, h2'⟩
  · exact ⟨by linarith, by linarith⟩

theorem S_1d_T_1d {l r a z : ℝ} (ha : 0 < a) (hL : 2 * a ≤ r - l)
    (hzl : l ≤ z) (hzr : z ≤ r) : S_1d l r a (T_1d l r a z) = z := by
  unfold T_1d
  split_ifs with h1 h2
  · have hd0 : 0 < l + a - z := by linarith
    have hda : l + a - z ≤ a := by linarith
    have hH_pos : 0 < H_ramp a (l + a - z) := by
      rw [← H_ramp_zero (a := a)]
      exact H_ramp_strictMonoOn ha ⟨le_rfl, ha.le⟩ ⟨hd0.le, hda⟩ hd0
    have hlt : l + a - H_ramp a (l + a - z) < l + a := by linarith
    unfold S_1d
    rw [if_pos hlt]
    have hsub : l + a - (l + a - H_ramp a (l + a - z)) = H_ramp a (l + a - z) := by ring
    rw [hsub]
    have hnn : 0 ≤ 1 - (l + a - z) / a := by
      have : (l + a - z) / a ≤ 1 := (div_le_one ha).mpr hda
      linarith
    have hsq : Real.sqrt (1 - (l + a - z) / a) ^ 2 = 1 - (l + a - z) / a := Real.sq_sqrt hnn
    unfold H_ramp
    have hexp : (2 * a * (1 - Real.sqrt (1 - (l + a - z) / a))) ^ 2 / (4 * a) =
        a * (1 - 2 * Real.sqrt (1 - (l + a - z) / a) + Real.sqrt (1 - (l + a - z) / a) ^ 2) := by
      field_simp [ha.ne']; ring
    rw [hexp, hsq]
    field_simp [ha.ne']
    ring
  · have hd0 : 0 < z - (r - a) := by linarith
    have hda : z - (r - a) ≤ a := by linarith
    have hH_pos : 0 < H_ramp a (z - (r - a)) := by
      rw [← H_ramp_zero (a := a)]
      exact H_ramp_strictMonoOn ha ⟨le_rfl, ha.le⟩ ⟨hd0.le, hda⟩ hd0
    have hgt : r - a < r - a + H_ramp a (z - (r - a)) := by linarith
    have hnlt : ¬ r - a + H_ramp a (z - (r - a)) < l + a := by linarith
    unfold S_1d
    rw [if_neg hnlt, if_pos hgt]
    have hsub : r - a + H_ramp a (z - (r - a)) - (r - a) = H_ramp a (z - (r - a)) := by ring
    rw [hsub]
    have hnn : 0 ≤ 1 - (z - (r - a)) / a := by
      have : (z - (r - a)) / a ≤ 1 := (div_le_one ha).mpr hda
      linarith
    have hsq : Real.sqrt (1 - (z - (r - a)) / a) ^ 2 = 1 - (z - (r - a)) / a := Real.sq_sqrt hnn
    unfold H_ramp
    have hexp : (2 * a * (1 - Real.sqrt (1 - (z - (r - a)) / a))) ^ 2 / (4 * a) =
        a * (1 - 2 * Real.sqrt (1 - (z - (r - a)) / a) + Real.sqrt (1 - (z - (r - a)) / a) ^ 2) := by
      field_simp [ha.ne']; ring
    rw [hexp, hsq]
    field_simp [ha.ne']
    ring
  · unfold S_1d; rw [if_neg h1, if_neg h2]

theorem T_1d_S_1d {l r a z' : ℝ} (ha : 0 < a) (hL : 2 * a ≤ r - l)
    (hzl : l - a ≤ z') (hzr : z' ≤ r + a) : T_1d l r a (S_1d l r a z') = z' := by
  unfold S_1d
  split_ifs with h1 h2
  · set u := l + a - z'
    have hu0 : 0 < u := by linarith
    have hu2 : u ≤ 2 * a := by linarith
    have hlt : z' + u ^ 2 / (4 * a) < l + a := by
      have : l + a - (z' + u ^ 2 / (4 * a)) = u * (4 * a - u) / (4 * a) := by
        dsimp only [u]; field_simp [ha.ne']; ring
      have hpos : 0 < u * (4 * a - u) / (4 * a) := by
        have : 0 < 4 * a - u := by linarith
        positivity
      linarith
    unfold T_1d; rw [if_pos hlt]
    unfold H_ramp
    have harg : 1 - (l + a - (z' + u ^ 2 / (4 * a))) / a = (1 - u / (2 * a)) ^ 2 := by
      dsimp only [u]; field_simp [ha.ne']; ring
    have hnn : 0 ≤ 1 - u / (2 * a) := by
      have : u / (2 * a) ≤ 1 := (div_le_one (by positivity)).mpr hu2
      linarith
    rw [harg, Real.sqrt_sq hnn]
    dsimp only [u]; field_simp [ha.ne']; ring
  · set u := z' - (r - a)
    have hu0 : 0 < u := by linarith
    have hu2 : u ≤ 2 * a := by linarith
    have hgt : r - a < z' - u ^ 2 / (4 * a) := by
      have : z' - u ^ 2 / (4 * a) - (r - a) = u * (4 * a - u) / (4 * a) := by
        dsimp only [u]; field_simp [ha.ne']; ring
      have hpos : 0 < u * (4 * a - u) / (4 * a) := by
        have : 0 < 4 * a - u := by linarith
        positivity
      linarith
    have hnlt : ¬ z' - u ^ 2 / (4 * a) < l + a := by linarith
    unfold T_1d; rw [if_neg hnlt, if_pos hgt]
    unfold H_ramp
    have harg : 1 - (z' - u ^ 2 / (4 * a) - (r - a)) / a = (1 - u / (2 * a)) ^ 2 := by
      dsimp only [u]; field_simp [ha.ne']; ring
    have hnn : 0 ≤ 1 - u / (2 * a) := by
      have : u / (2 * a) ≤ 1 := (div_le_one (by positivity)).mpr hu2
      linarith
    rw [harg, Real.sqrt_sq hnn]
    dsimp only [u]; field_simp [ha.ne']; ring
  · unfold T_1d; rw [if_neg h1, if_neg h2]

theorem T_1d_strictMonoOn {l r a : ℝ} (ha : 0 < a) (hL : 2 * a ≤ r - l) :
    StrictMonoOn (T_1d l r a) (Set.Icc l r) := by
  rintro z₁ ⟨hz1l, hz1r⟩ z₂ ⟨hz2l, hz2r⟩ hlt
  have hmid : l + a ≤ r - a := by linarith
  unfold T_1d
  split_ifs with ha1 hb1 ha2 hb2 ha3 hb3
  · have hH := H_ramp_strictMonoOn ha
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show l + a - z₂ < l + a - z₁ by linarith)
    linarith
  · have hH1 : 0 < H_ramp a (l + a - z₁) := by
      rw [← H_ramp_zero (a := a)]
      exact H_ramp_strictMonoOn ha ⟨le_rfl, ha.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hH2 : 0 ≤ H_ramp a (z₂ - (r - a)) := H_ramp_nonneg ha (by linarith) (by linarith)
    linarith
  · have hH1 : 0 < H_ramp a (l + a - z₁) := by
      rw [← H_ramp_zero (a := a)]
      exact H_ramp_strictMonoOn ha ⟨le_rfl, ha.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  · linarith
  · have hH := H_ramp_strictMonoOn ha
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show z₁ - (r - a) < z₂ - (r - a) by linarith)
    linarith
  · linarith
  · linarith
  · have hH2 : 0 < H_ramp a (z₂ - (r - a)) := by
      rw [← H_ramp_zero (a := a)]
      exact H_ramp_strictMonoOn ha ⟨le_rfl, ha.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  · exact hlt

theorem T_1d_le_iff {l r a z t : ℝ} (ha : 0 < a) (hL : 2 * a ≤ r - l)
    (hz : z ∈ Set.Icc l r) (ht : t ∈ Set.Icc (l - a) (r + a)) :
    T_1d l r a z ≤ t ↔ z ≤ S_1d l r a t := by
  have hS_mem : S_1d l r a t ∈ Set.Icc l r := S_1d_mem_Icc ha hL ht.1 ht.2
  have hTS : T_1d l r a (S_1d l r a t) = t := T_1d_S_1d ha hL ht.1 ht.2
  constructor
  · intro hle
    by_contra hgt; push Not at hgt
    have := T_1d_strictMonoOn ha hL hS_mem hz hgt
    linarith
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact hTS.le
    · exact (T_1d_strictMonoOn ha hL hz hS_mem hlt).le.trans hTS.le

/-- Exact integral of `S'_1d` on `[l - a, t]` equals `S_1d l r a t - l` for `t ∈ [l - a, r + a]`. -/
theorem integral_S'_1d_eq {l r a t : ℝ} (ha : 0 < a) (hL : 2 * a ≤ r - l)
    (htl : l - a ≤ t) (htr : t ≤ r + a) :
    (∫ z' in (l - a)..t, S'_1d l r a z') = S_1d l r a t - l := by
  have hmid : l + a ≤ r - a := by linarith
  have hcont_S' : Continuous (S'_1d l r a) :=
    continuous_const.mul (continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).add continuous_const).min
        (continuous_const.sub continuous_id))))
  -- Piece 1 integral on `[l - a, u]` for `l - a ≤ u ≤ l + a`:
  have hpiece1 : ∀ u : ℝ, l - a ≤ u → u ≤ l + a →
      (∫ z' in (l - a)..u, S'_1d l r a z') = u + (l + a - u) ^ 2 / (4 * a) - l := by
    intro u hu1 hu2
    have hcongr : Set.EqOn (S'_1d l r a) (fun z' => (z' - l + a) / (2 * a)) (Set.uIcc (l - a) u) := by
      intro z' hz'
      rw [Set.uIcc_of_le hu1] at hz'
      unfold S'_1d
      have h1 : 0 ≤ z' - l + a := by linarith [hz'.1]
      have h2 : z' - l + a ≤ 2 * a := by linarith [hz'.2]
      have h3 : z' - l + a ≤ r + a - z' := by linarith [hz'.2]
      dsimp only
      rw [min_eq_left h3, min_eq_right h2, max_eq_right h1, div_eq_inv_mul]
    rw [intervalIntegral.integral_congr hcongr]
    let F1 : ℝ → ℝ := fun z' => z' + (l + a - z') ^ 2 / (4 * a)
    have hd1 : ∀ z' ∈ Set.uIcc (l - a) u, HasDerivAt F1 ((z' - l + a) / (2 * a)) z' := by
      intro z' _
      have hsub : HasDerivAt (fun x : ℝ => l + a - x) (-1) z' := by
        have h := (hasDerivAt_const z' (l + a)).sub (hasDerivAt_id z')
        rwa [zero_sub] at h
      have hsq : HasDerivAt (fun x : ℝ => (l + a - x) ^ 2 / (4 * a))
          (2 * (l + a - z') * (-1) / (4 * a)) z' := by
        simpa [pow_one] using ((hasDerivAt_pow 2 (l + a - z')).comp z' hsub).div_const (4 * a)
      have hsum : HasDerivAt F1 (1 + 2 * (l + a - z') * (-1) / (4 * a)) z' :=
        (hasDerivAt_id z').add hsq
      have hval : 1 + 2 * (l + a - z') * (-1) / (4 * a) = (z' - l + a) / (2 * a) := by
        field_simp [ha.ne']; ring
      rwa [hval] at hsum
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((((continuous_id.sub continuous_const).add continuous_const).div_const _).intervalIntegrable _ _)]
    dsimp only [F1]
    have hbase : l - a + (l + a - (l - a)) ^ 2 / (4 * a) = l := by field_simp [ha.ne']; ring
    rw [hbase]
  -- Piece 2 integral on `[l + a, u]` for `l + a ≤ u ≤ r - a`:
  have hpiece2 : ∀ u : ℝ, l + a ≤ u → u ≤ r - a →
      (∫ z' in (l + a)..u, S'_1d l r a z') = u - (l + a) := by
    intro u hu1 hu2
    have hcongr : Set.EqOn (S'_1d l r a) (fun _ => (1 : ℝ)) (Set.uIcc (l + a) u) := by
      intro z' hz'
      rw [Set.uIcc_of_le hu1] at hz'
      unfold S'_1d
      have h1 : 2 * a ≤ z' - l + a := by linarith [hz'.1]
      have h2 : 2 * a ≤ r + a - z' := by linarith [hz'.2]
      rw [min_eq_left (le_min h1 h2), max_eq_right (by positivity), inv_mul_cancel₀ (by positivity)]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  -- Piece 3 integral on `[r - a, u]` for `r - a ≤ u ≤ r + a`:
  have hpiece3 : ∀ u : ℝ, r - a ≤ u → u ≤ r + a →
      (∫ z' in (r - a)..u, S'_1d l r a z') = u - (u - (r - a)) ^ 2 / (4 * a) - (r - a) := by
    intro u hu1 hu2
    have hcongr : Set.EqOn (S'_1d l r a) (fun z' => (r + a - z') / (2 * a)) (Set.uIcc (r - a) u) := by
      intro z' hz'
      rw [Set.uIcc_of_le hu1] at hz'
      unfold S'_1d
      have h1 : 0 ≤ r + a - z' := by linarith [hz'.2]
      have h2 : r + a - z' ≤ 2 * a := by linarith [hz'.1]
      have h3 : r + a - z' ≤ z' - l + a := by linarith [hz'.1]
      dsimp only
      rw [min_eq_right h3, min_eq_right h2, max_eq_right h1, div_eq_inv_mul]
    rw [intervalIntegral.integral_congr hcongr]
    let F3 : ℝ → ℝ := fun z' => z' - (z' - (r - a)) ^ 2 / (4 * a)
    have hd3 : ∀ z' ∈ Set.uIcc (r - a) u, HasDerivAt F3 ((r + a - z') / (2 * a)) z' := by
      intro z' _
      have hsub : HasDerivAt (fun x : ℝ => x - (r - a)) 1 z' := by
        have h := (hasDerivAt_id z').sub (hasDerivAt_const z' (r - a))
        rwa [sub_zero] at h
      have hsq : HasDerivAt (fun x : ℝ => (x - (r - a)) ^ 2 / (4 * a))
          (2 * (z' - (r - a)) * 1 / (4 * a)) z' := by
        simpa [pow_one] using ((hasDerivAt_pow 2 (z' - (r - a))).comp z' hsub).div_const (4 * a)
      have hdiff : HasDerivAt F3 (1 - 2 * (z' - (r - a)) * 1 / (4 * a)) z' :=
        (hasDerivAt_id z').sub hsq
      have hval : 1 - 2 * (z' - (r - a)) * 1 / (4 * a) = (r + a - z') / (2 * a) := by
        field_simp [ha.ne']; ring
      rwa [hval] at hdiff
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd3
      (((continuous_const.sub continuous_id).div_const _).intervalIntegrable _ _)]
    dsimp only [F3]
    simp
  by_cases h1 : t < l + a
  · rw [hpiece1 t htl h1.le]; unfold S_1d; rw [if_pos h1]
  · push Not at h1
    by_cases h2 : r - a < t
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := l + a)
        (hcont_S'.intervalIntegrable _ _) (hcont_S'.intervalIntegrable _ _),
        ← intervalIntegral.integral_add_adjacent_intervals (a := l + a) (b := r - a) (c := t)
        (hcont_S'.intervalIntegrable _ _) (hcont_S'.intervalIntegrable _ _),
        hpiece1 (l + a) (by linarith) le_rfl, hpiece2 (r - a) hmid le_rfl, hpiece3 t h2.le htr]
      unfold S_1d; rw [if_neg (not_lt.mpr h1), if_pos h2]; ring
    · push Not at h2
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := l + a)
        (hcont_S'.intervalIntegrable _ _) (hcont_S'.intervalIntegrable _ _),
        hpiece1 (l + a) (by linarith) le_rfl, hpiece2 t h1 h2]
      unfold S_1d; rw [if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]; ring

/-- Exact 1D pushforward: `T_1d` pushes `volume.restrict [l, r]` forward to
`(volume.restrict [l - a, r + a]).withDensity (ENNReal.ofReal ∘ S'_1d)`. -/
theorem map_T_1d_volume_Icc {l r a : ℝ} (ha : 0 < a) (hL : 2 * a ≤ r - l) :
    (volume.restrict (Set.Icc l r)).map (T_1d l r a) =
      (volume.restrict (Set.Icc (l - a) (r + a))).withDensity
        (fun z' => ENNReal.ofReal (S'_1d l r a z')) := by
  have hT_meas : Measurable (T_1d l r a) := (T_1d_continuous ha hL).measurable
  have hS'_cont : Continuous (S'_1d l r a) :=
    continuous_const.mul (continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).add continuous_const).min
        (continuous_const.sub continuous_id))))
  have hfin1 : IsFiniteMeasure ((volume.restrict (Set.Icc l r)).map (T_1d l r a)) := ⟨by
    rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hfin2 : IsFiniteMeasure ((volume.restrict (Set.Icc (l - a) (r + a))).withDensity
      (fun z' => ENNReal.ofReal (S'_1d l r a z'))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc (∫⁻ z' in Set.Icc (l - a) (r + a), ENNReal.ofReal (S'_1d l r a z'))
        ≤ ∫⁻ _z' in Set.Icc (l - a) (r + a), 1 :=
          setLIntegral_mono' measurableSet_Icc fun z' _ =>
            (ENNReal.ofReal_le_ofReal (S'_1d_le_one ha l r z')).trans (by simp)
      _ = volume (Set.Icc (l - a) (r + a)) := by simp
      _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hT_meas measurableSet_Iic,
    Measure.restrict_apply (hT_meas measurableSet_Iic),
    withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  by_cases ht1 : t < l - a
  · have he1 : T_1d l r a ⁻¹' Set.Iic t ∩ Set.Icc l r = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro htz hz
      have := (T_1d_mem_Icc ha hL hz.1 hz.2).1
      linarith
    have he2 : Set.Iic t ∩ Set.Icc (l - a) (r + a) = ∅ := by
      ext z'; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2 _; linarith
    rw [he1, he2, measure_empty, Measure.restrict_empty, lintegral_zero_measure]
  · push Not at ht1
    by_cases ht2 : t ≤ r + a
    · have hpre : T_1d l r a ⁻¹' Set.Iic t ∩ Set.Icc l r = Set.Icc l (S_1d l r a t) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨htz, hz1, hz2⟩
          exact ⟨hz1, (T_1d_le_iff ha hL ⟨hz1, hz2⟩ ⟨ht1, ht2⟩).mp htz⟩
        · rintro ⟨hz1, hzS⟩
          have hSr := (S_1d_mem_Icc ha hL ht1 ht2).2
          exact ⟨(T_1d_le_iff ha hL ⟨hz1, hzS.trans hSr⟩ ⟨ht1, ht2⟩).mpr hzS, hz1, hzS.trans hSr⟩
      have hinter : Set.Iic t ∩ Set.Icc (l - a) (r + a) = Set.Icc (l - a) t := by
        ext z'; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor <;> intro h
        · exact ⟨h.2.1, h.1⟩
        · exact ⟨h.2, h.1, h.2.trans ht2⟩
      rw [hpre, hinter, Real.volume_Icc,
        ← ofReal_integral_eq_lintegral_ofReal
          (hS'_cont.continuousOn.integrableOn_compact isCompact_Icc)
          (.of_forall fun z' => S'_1d_nonneg ha l r z'),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht1,
        integral_S'_1d_eq ha hL ht1 ht2]
    · push Not at ht2
      have hpre : T_1d l r a ⁻¹' Set.Iic t ∩ Set.Icc l r = Set.Icc l r := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
        constructor
        · exact fun h => h.2
        · intro hz; exact ⟨(T_1d_mem_Icc ha hL hz.1 hz.2).2.trans ht2.le, hz⟩
      have hinter : Set.Iic t ∩ Set.Icc (l - a) (r + a) = Set.Icc (l - a) (r + a) := by
        ext z'; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun h => h.2, fun h => ⟨h.2.trans ht2.le, h⟩⟩
      rw [hpre, hinter, Real.volume_Icc,
        ← ofReal_integral_eq_lintegral_ofReal
          (hS'_cont.continuousOn.integrableOn_compact isCompact_Icc)
          (.of_forall fun z' => S'_1d_nonneg ha l r z'),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        integral_S'_1d_eq ha hL (by linarith) le_rfl]
      have hS_top : S_1d l r a (r + a) = r := by
        unfold S_1d
        have h1 : ¬ r + a < l + a := by linarith
        have h2 : r - a < r + a := by linarith
        rw [if_neg h1, if_pos h2]
        field_simp [ha.ne']; ring
      rw [hS_top]

/-- Exact 1D entropy integral on a fiber `[l - a, r + a]`:
`∫ z' in [l - a, r + a], -(S'_1d l r a z' * Real.log (S'_1d l r a z')) = a`. -/
theorem integral_neg_S'_1d_mul_log {l r a : ℝ} (ha : 0 < a) (hL : 2 * a ≤ r - l) :
    (∫ z' in Set.Icc (l - a) (r + a), -(S'_1d l r a z' * Real.log (S'_1d l r a z'))) = a := by
  have hmid : l + a ≤ r - a := by linarith
  have hS'_cont : Continuous (S'_1d l r a) :=
    continuous_const.mul (continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).add continuous_const).min
        (continuous_const.sub continuous_id))))
  have hcont : Continuous (fun z' => -(S'_1d l r a z' * Real.log (S'_1d l r a z'))) :=
    (Real.continuous_mul_log.comp hS'_cont).neg
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := l + a)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := l + a) (b := r - a) (c := r + a)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  -- Left piece `[l - a, l + a]` gives `a / 2`:
  have h1 : (∫ z' in (l - a)..(l + a), -(S'_1d l r a z' * Real.log (S'_1d l r a z'))) = a / 2 := by
    have hcongr : Set.EqOn (fun z' => -(S'_1d l r a z' * Real.log (S'_1d l r a z')))
        (fun z' => -(((z' - (l - a)) / (2 * a)) * Real.log ((z' - (l - a)) / (2 * a))))
        (Set.uIcc (l - a) (l + a)) := by
      intro z' hz'
      rw [Set.uIcc_of_le (by linarith)] at hz'
      have hS' : S'_1d l r a z' = (z' - (l - a)) / (2 * a) := by
        unfold S'_1d
        have ha1 : 0 ≤ z' - l + a := by linarith [hz'.1]
        have ha2 : z' - l + a ≤ 2 * a := by linarith [hz'.2]
        have ha3 : z' - l + a ≤ r + a - z' := by linarith [hz'.2]
        rw [min_eq_left ha3, min_eq_right ha2, max_eq_right ha1, div_eq_inv_mul]
        ring
      dsimp only
      rw [hS']
    rw [intervalIntegral.integral_congr hcongr]
    have hsub := intervalIntegral.integral_comp_mul_add
      (f := fun t : ℝ => -(t * Real.log t)) (a := l - a) (b := l + a)
      (inv_ne_zero (by positivity : (2 * a) ≠ 0)) (-(l - a) / (2 * a))
    have hfn : (fun z' : ℝ => -(((z' - (l - a)) / (2 * a)) * Real.log ((z' - (l - a)) / (2 * a)))) =
        fun z' => -((((2 * a)⁻¹ * z' + -(l - a) / (2 * a))) *
          Real.log ((2 * a)⁻¹ * z' + -(l - a) / (2 * a))) := by
      funext z'; congr 2 <;> ring
    rw [hfn, hsub]
    have hlo : (2 * a)⁻¹ * (l - a) + -(l - a) / (2 * a) = 0 := by field_simp [ha.ne']; ring
    have hhi : (2 * a)⁻¹ * (l + a) + -(l - a) / (2 * a) = 1 := by field_simp [ha.ne']; ring
    rw [hlo, hhi, integral_neg_mul_log_zero_one, smul_eq_mul, inv_inv]
    ring
  -- Middle piece `[l + a, r - a]` gives `0`:
  have h2 : (∫ z' in (l + a)..(r - a), -(S'_1d l r a z' * Real.log (S'_1d l r a z'))) = 0 := by
    have hcongr : Set.EqOn (fun z' => -(S'_1d l r a z' * Real.log (S'_1d l r a z')))
        (fun _ => (0 : ℝ)) (Set.uIcc (l + a) (r - a)) := by
      intro z' hz'
      rw [Set.uIcc_of_le hmid] at hz'
      have hS' : S'_1d l r a z' = 1 := by
        unfold S'_1d
        have ha1 : 2 * a ≤ z' - l + a := by linarith [hz'.1]
        have ha2 : 2 * a ≤ r + a - z' := by linarith [hz'.2]
        rw [min_eq_left (le_min ha1 ha2), max_eq_right (by positivity), inv_mul_cancel₀ (by positivity)]
      simp [hS']
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  -- Right piece `[r - a, r + a]` gives `a / 2`:
  have h3 : (∫ z' in (r - a)..(r + a), -(S'_1d l r a z' * Real.log (S'_1d l r a z'))) = a / 2 := by
    have hcongr : Set.EqOn (fun z' => -(S'_1d l r a z' * Real.log (S'_1d l r a z')))
        (fun z' => -(((r + a - z') / (2 * a)) * Real.log ((r + a - z') / (2 * a))))
        (Set.uIcc (r - a) (r + a)) := by
      intro z' hz'
      rw [Set.uIcc_of_le (by linarith)] at hz'
      have hS' : S'_1d l r a z' = (r + a - z') / (2 * a) := by
        unfold S'_1d
        have ha1 : 0 ≤ r + a - z' := by linarith [hz'.2]
        have ha2 : r + a - z' ≤ 2 * a := by linarith [hz'.1]
        have ha3 : r + a - z' ≤ z' - l + a := by linarith [hz'.1]
        rw [min_eq_right ha3, min_eq_right ha2, max_eq_right ha1, div_eq_inv_mul]
      dsimp only
      rw [hS']
    rw [intervalIntegral.integral_congr hcongr]
    have hsub := intervalIntegral.integral_comp_mul_add
      (f := fun t : ℝ => -(t * Real.log t)) (a := r - a) (b := r + a)
      (neg_ne_zero.mpr (inv_ne_zero (by positivity : (2 * a) ≠ 0))) ((r + a) / (2 * a))
    have hfn : (fun z' : ℝ => -(((r + a - z') / (2 * a)) * Real.log ((r + a - z') / (2 * a)))) =
        fun z' => -((((-(2 * a)⁻¹) * z' + (r + a) / (2 * a))) *
          Real.log ((-(2 * a)⁻¹) * z' + (r + a) / (2 * a))) := by
      funext z'; congr 2 <;> ring
    rw [hfn, hsub]
    have hlo : -(2 * a)⁻¹ * (r - a) + (r + a) / (2 * a) = 1 := by field_simp [ha.ne']; ring
    have hhi : -(2 * a)⁻¹ * (r + a) + (r + a) / (2 * a) = 0 := by field_simp [ha.ne']; ring
    rw [hlo, hhi, intervalIntegral.integral_symm, integral_neg_mul_log_zero_one, smul_eq_mul,
      inv_neg, inv_inv]
    ring
  rw [h1, h2, h3]; ring

/-! ## Chord-level functions `B_exc`, `T_chord`, `S_deriv`, and 1-block densities `pU1`, `pZ1` -/

/-- Excess distance into the two boundary strips `[l, l+a]` and `[r-a, r]` (or extended). -/
def B_exc (m' : ℕ) (a : ℝ) (y : Vec m') (z : ℝ) : ℝ :=
  max 0 (max (chordL m' y + a - z) (z - chordR m' y + a))

/-- Fiberwise ramp transport on `Vec m' × ℝ`. -/
def T_chord (m' : ℕ) (a : ℝ) (y : Vec m') (z : ℝ) : ℝ :=
  T_1d (chordL m' y) (chordR m' y) a z

/-- Fiberwise inverse derivative on `Vec m' × ℝ`. -/
def S_deriv (m' : ℕ) (a : ℝ) (y : Vec m') (z' : ℝ) : ℝ :=
  S'_1d (chordL m' y) (chordR m' y) a z'

theorem B_exc_continuous (m' : ℕ) (a : ℝ) :
    Continuous (fun p : Vec m' × ℝ => B_exc m' a p.1 p.2) :=
  continuous_const.max
    ((((chordL_continuous m').comp continuous_fst).add continuous_const |>.sub continuous_snd).max
      ((continuous_snd.sub ((chordR_continuous m').comp continuous_fst)).add continuous_const))

theorem B_exc_nonneg (m' : ℕ) (a : ℝ) (y : Vec m') (z : ℝ) : 0 ≤ B_exc m' a y z :=
  le_max_left _ _

theorem B_exc_convex (m' : ℕ) (a : ℝ) :
    ConvexOn ℝ Set.univ (fun p : Vec m' × ℝ => B_exc m' a p.1 p.2) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ s t hs ht hst
  have hL := (chordL_convex m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
  have hR := (chordR_concave m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
  simp only [smul_eq_mul] at hL hR
  change B_exc m' a (s • y₁ + t • y₂) (s * z₁ + t * z₂) ≤
    s * B_exc m' a y₁ z₁ + t * B_exc m' a y₂ z₂
  have h0₁ : 0 ≤ B_exc m' a y₁ z₁ := le_max_left _ _
  have h1₁ : chordL m' y₁ + a - z₁ ≤ B_exc m' a y₁ z₁ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h2₁ : z₁ - chordR m' y₁ + a ≤ B_exc m' a y₁ z₁ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h0₂ : 0 ≤ B_exc m' a y₂ z₂ := le_max_left _ _
  have h1₂ : chordL m' y₂ + a - z₂ ≤ B_exc m' a y₂ z₂ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h2₂ : z₂ - chordR m' y₂ + a ≤ B_exc m' a y₂ z₂ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have ha_sum : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
  conv_lhs => unfold B_exc
  simp only [max_le_iff]
  refine ⟨by nlinarith, ⟨?_, ?_⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1₁ hs, mul_le_mul_of_nonneg_left h1₂ ht]
  · nlinarith [mul_le_mul_of_nonneg_left h2₁ hs, mul_le_mul_of_nonneg_left h2₂ ht]

theorem B_exc_neg (m' : ℕ) (a : ℝ) (y : Vec m') (z : ℝ) :
    B_exc m' a (-y) (-z) = B_exc m' a y z := by
  unfold B_exc
  rw [chordL_neg, chordR_neg]
  have h1 : -chordR m' y + a - -z = z - chordR m' y + a := by ring
  have h2 : -z - -chordL m' y + a = chordL m' y + a - z := by ring
  rw [h1, h2, max_comm (z - chordR m' y + a)]

theorem B_exc_perm (m' : ℕ) (a : ℝ) (p : Vec m' × ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    let q := toYZ m' (fromYZ m' p.1 p.2 ∘ σ)
    B_exc m' a q.1 q.2 = B_exc m' a p.1 p.2 := by
  simp only [B_exc, chordL_perm, chordR_perm, toYZ_perm_snd]

theorem B_exc_le_a_of_mem {m' : ℕ} {a : ℝ} (ha : 0 ≤ a) {p : Vec m' × ℝ}
    (hp : p ∈ blockBody m' a) : B_exc m' a p.1 p.2 ≤ a := by
  unfold B_exc
  simp only [max_le_iff]
  have h1 : chordL m' p.1 ≤ p.2 := hp.2.1
  have h2 : p.2 ≤ chordR m' p.1 := hp.2.2
  exact ⟨ha, by linarith, by linarith⟩

theorem B_exc_le_two_a {m' : ℕ} {a : ℝ} (ha : 0 < a) {y : Vec m'} {z' : ℝ}
    (hzl : chordL m' y - a ≤ z') (hzr : z' ≤ chordR m' y + a) :
    B_exc m' a y z' ≤ 2 * a := by
  unfold B_exc
  simp only [max_le_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem B_exc_T_chord {m' : ℕ} {a : ℝ} (ha : 0 < a) {p : Vec m' × ℝ} (hp : p ∈ blockBody m' a) :
    B_exc m' a p.1 (T_chord m' a p.1 p.2) = H_ramp a (B_exc m' a p.1 p.2) := by
  have hL : 2 * a ≤ chordR m' p.1 - chordL m' p.1 := hp.1
  have hmid : chordL m' p.1 + a ≤ chordR m' p.1 - a := by linarith
  have hzl : chordL m' p.1 ≤ p.2 := hp.2.1
  have hzr : p.2 ≤ chordR m' p.1 := hp.2.2
  unfold T_chord T_1d
  split_ifs with h1 h2
  · have hB1 : B_exc m' a p.1 p.2 = chordL m' p.1 + a - p.2 := by
      unfold B_exc
      have hpos : 0 ≤ chordL m' p.1 + a - p.2 := by linarith
      have hneg : p.2 - chordR m' p.1 + a ≤ 0 := by linarith
      rw [max_eq_left (hneg.trans hpos), max_eq_right hpos]
    rw [hB1]
    have hH_nn : 0 ≤ H_ramp a (chordL m' p.1 + a - p.2) := H_ramp_nonneg ha (by linarith) (by linarith)
    unfold B_exc
    have h1' : chordL m' p.1 + a - (chordL m' p.1 + a - H_ramp a (chordL m' p.1 + a - p.2)) =
        H_ramp a (chordL m' p.1 + a - p.2) := by ring
    have h2' : chordL m' p.1 + a - H_ramp a (chordL m' p.1 + a - p.2) - chordR m' p.1 + a ≤ 0 := by
      linarith
    rw [h1', max_eq_left (h2'.trans hH_nn), max_eq_right hH_nn]
  · have hB2 : B_exc m' a p.1 p.2 = p.2 - chordR m' p.1 + a := by
      unfold B_exc
      have hpos : 0 ≤ p.2 - chordR m' p.1 + a := by linarith
      have hneg : chordL m' p.1 + a - p.2 ≤ 0 := by linarith
      rw [max_eq_right (hneg.trans hpos), max_eq_right hpos]
    rw [hB2, show p.2 - (chordR m' p.1 - a) = p.2 - chordR m' p.1 + a by ring]
    have hH_nn : 0 ≤ H_ramp a (p.2 - chordR m' p.1 + a) := H_ramp_nonneg ha (by linarith) (by linarith)
    unfold B_exc
    have h1' : chordL m' p.1 + a - (chordR m' p.1 - a + H_ramp a (p.2 - chordR m' p.1 + a)) ≤ 0 := by
      linarith
    have h2' : chordR m' p.1 - a + H_ramp a (p.2 - chordR m' p.1 + a) - chordR m' p.1 + a =
        H_ramp a (p.2 - chordR m' p.1 + a) := by ring
    rw [h2', max_eq_right (h1'.trans hH_nn), max_eq_right hH_nn]
  · have hB0 : B_exc m' a p.1 p.2 = 0 := by
      unfold B_exc
      rw [max_eq_left (max_le (by linarith) (by linarith))]
    rw [hB0, H_ramp_zero]

theorem T_chord_sub_bound {m' : ℕ} {a : ℝ} (ha : 0 < a) {p : Vec m' × ℝ} (hp : p ∈ blockBody m' a) :
    |T_chord m' a p.1 p.2 - p.2| ≤ a ∧
    |T_chord m' a p.1 p.2 - p.2| ≤ B_exc m' a p.1 (T_chord m' a p.1 p.2) ∧
    (B_exc m' a p.1 p.2 = 0 → T_chord m' a p.1 p.2 = p.2) := by
  rw [B_exc_T_chord ha hp]
  have hL : 2 * a ≤ chordR m' p.1 - chordL m' p.1 := hp.1
  have hzl : chordL m' p.1 ≤ p.2 := hp.2.1
  have hzr : p.2 ≤ chordR m' p.1 := hp.2.2
  unfold T_chord T_1d
  split_ifs with h1 h2
  · have hd0 : 0 ≤ chordL m' p.1 + a - p.2 := by linarith
    have hda : chordL m' p.1 + a - p.2 ≤ a := by linarith
    have hB : B_exc m' a p.1 p.2 = chordL m' p.1 + a - p.2 := by
      unfold B_exc
      have hneg : p.2 - chordR m' p.1 + a ≤ 0 := by linarith
      rw [max_eq_left (hneg.trans hd0), max_eq_right hd0]
    rw [hB]
    have hsub := H_ramp_sub_le ha hd0 hda
    have heq : chordL m' p.1 + a - H_ramp a (chordL m' p.1 + a - p.2) - p.2 =
        -(H_ramp a (chordL m' p.1 + a - p.2) - (chordL m' p.1 + a - p.2)) := by ring
    rw [heq, abs_neg, abs_of_nonneg hsub.1]
    exact ⟨hsub.2.1, hsub.2.2, fun h0 => by linarith⟩
  · have hd0 : 0 ≤ p.2 - (chordR m' p.1 - a) := by linarith
    have hda : p.2 - (chordR m' p.1 - a) ≤ a := by linarith
    have hB : B_exc m' a p.1 p.2 = p.2 - (chordR m' p.1 - a) := by
      unfold B_exc
      have hneg : chordL m' p.1 + a - p.2 ≤ 0 := by linarith
      have heq1 : p.2 - chordR m' p.1 + a = p.2 - (chordR m' p.1 - a) := by ring
      rw [heq1, max_eq_right (hneg.trans hd0), max_eq_right hd0]
    rw [hB]
    have hsub := H_ramp_sub_le ha hd0 hda
    have heq : chordR m' p.1 - a + H_ramp a (p.2 - (chordR m' p.1 - a)) - p.2 =
        H_ramp a (p.2 - (chordR m' p.1 - a)) - (p.2 - (chordR m' p.1 - a)) := by ring
    rw [heq, abs_of_nonneg hsub.1]
    exact ⟨hsub.2.1, hsub.2.2, fun h0 => by linarith⟩
  · simp only [sub_self, abs_zero]
    exact ⟨ha.le, H_ramp_nonneg ha (B_exc_nonneg m' a p.1 p.2) (by
      have hB0 : B_exc m' a p.1 p.2 = 0 := by
        unfold B_exc; rw [max_eq_left (max_le (by linarith) (by linarith))]
      rw [hB0]; exact ha.le), fun _ => trivial⟩

theorem T_chord_neg {m' : ℕ} {a : ℝ} {y : Vec m'} (hy : y ∈ blockBase m' a) (z : ℝ) :
    T_chord m' a (-y) (-z) = -(T_chord m' a y z) := by
  have hL : 2 * a ≤ chordR m' y - chordL m' y := hy
  unfold T_chord T_1d
  rw [chordL_neg, chordR_neg]
  by_cases h1 : z < chordL m' y + a
  · have h2 : ¬ -z < -chordR m' y + a := by linarith
    have h3 : -chordL m' y - a < -z := by linarith
    rw [if_pos h1, if_neg h2, if_pos h3]
    have harg : -z - (-chordL m' y - a) = chordL m' y + a - z := by ring
    rw [harg]; ring
  · push Not at h1
    by_cases h2 : chordR m' y - a < z
    · have h3 : -z < -chordR m' y + a := by linarith
      rw [if_neg (not_lt.mpr h1), if_pos h2, if_pos h3]
      have harg : -chordR m' y + a - -z = z - (chordR m' y - a) := by ring
      rw [harg]; ring
    · push Not at h2
      have h3 : ¬ -z < -chordR m' y + a := by linarith
      have h4 : ¬ -chordL m' y - a < -z := by linarith
      rw [if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2), if_neg h3, if_neg h4]

theorem T_chord_perm (m' : ℕ) (a : ℝ) (p : Vec m' × ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    let q := toYZ m' (fromYZ m' p.1 p.2 ∘ σ)
    T_chord m' a q.1 q.2 = T_chord m' a p.1 p.2 := by
  simp only [T_chord, chordL_perm, chordR_perm, toYZ_perm_snd]

theorem T_chord_measurable (m' : ℕ) (a : ℝ) :
    Measurable (fun p : Vec m' × ℝ => T_chord m' a p.1 p.2) := by
  unfold T_chord T_1d
  have hmL : Measurable (fun p : Vec m' × ℝ => chordL m' p.1) :=
    ((chordL_continuous m').comp continuous_fst).measurable
  have hmR : Measurable (fun p : Vec m' × ℝ => chordR m' p.1) :=
    ((chordR_continuous m').comp continuous_fst).measurable
  have hmH : Measurable (H_ramp a) := (H_ramp_continuous a).measurable
  refine Measurable.ite ?_ ?_ (Measurable.ite ?_ ?_ measurable_snd)
  · exact measurableSet_lt measurable_snd (hmL.add measurable_const)
  · exact (hmL.add measurable_const).sub (hmH.comp ((hmL.add measurable_const).sub measurable_snd))
  · exact measurableSet_lt (hmR.sub measurable_const) measurable_snd
  · exact (hmR.sub measurable_const).add (hmH.comp (measurable_snd.sub (hmR.sub measurable_const)))

theorem S_deriv_continuous (m' : ℕ) (a : ℝ) :
    Continuous (fun p : Vec m' × ℝ => S_deriv m' a p.1 p.2) := by
  unfold S_deriv S'_1d
  have h1 : Continuous (fun p : Vec m' × ℝ => p.2 - chordL m' p.1 + a) :=
    (continuous_snd.sub ((chordL_continuous m').comp continuous_fst)).add continuous_const
  have h2 : Continuous (fun p : Vec m' × ℝ => chordR m' p.1 + a - p.2) :=
    (((chordR_continuous m').comp continuous_fst).add continuous_const).sub continuous_snd
  exact continuous_const.mul (continuous_const.max (continuous_const.min (h1.min h2)))

theorem S_deriv_neg (m' : ℕ) (a : ℝ) (y : Vec m') (z' : ℝ) :
    S_deriv m' a (-y) (-z') = S_deriv m' a y z' := by
  unfold S_deriv S'_1d
  rw [chordL_neg, chordR_neg]
  have h1 : -z' - -chordR m' y + a = chordR m' y + a - z' := by ring
  have h2 : -chordL m' y + a - -z' = z' - chordL m' y + a := by ring
  rw [h1, h2, min_comm (chordR m' y + a - z')]

theorem S_deriv_perm (m' : ℕ) (a : ℝ) (p : Vec m' × ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    let q := toYZ m' (fromYZ m' p.1 p.2 ∘ σ)
    S_deriv m' a q.1 q.2 = S_deriv m' a p.1 p.2 := by
  simp only [S_deriv, chordL_perm, chordR_perm, toYZ_perm_snd]

theorem S_deriv_pos_iff {m' : ℕ} {a : ℝ} (ha : 0 < a) (y : Vec m') (z' : ℝ) :
    0 < S_deriv m' a y z' ↔ chordL m' y - a < z' ∧ z' < chordR m' y + a := by
  unfold S_deriv S'_1d
  have hc : 0 < (2 * a)⁻¹ := inv_pos.mpr (by positivity)
  rw [mul_pos_iff_of_pos_left hc, lt_max_iff]
  simp only [lt_self_iff_false, false_or, lt_min_iff, show (0 : ℝ) < 2 * a by positivity, true_and]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem S_deriv_eq_zero_of_not_mem {m' : ℕ} {a : ℝ} (ha : 0 < a) {y : Vec m'} {z' : ℝ}
    (h : ¬ (chordL m' y - a ≤ z' ∧ z' ≤ chordR m' y + a)) :
    S_deriv m' a y z' = 0 := by
  rcases (S'_1d_nonneg ha (chordL m' y) (chordR m' y) z').eq_or_lt with h0 | hpos
  · exact h0.symm
  · exfalso
    have hlt := (S_deriv_pos_iff ha y z').mp hpos
    exact h ⟨hlt.1.le, hlt.2.le⟩

/-! ## Single-block densities `pU1` and `pZ1` and their exact pushforward + statistics -/

/-- Volume of the cut block `blockBody m' a`. -/
def Va (m' : ℕ) (a : ℝ) : ℝ := volume.real (blockBody m' a)

theorem Va_pos (m' : ℕ) {a : ℝ} (ha : 0 ≤ a) (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    0 < Va m' a := by
  have h := (blockBody_estimates m' ha hb).1
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m' + 1) / 2) h

/-- Uniform probability density on `blockBody m' a`. -/
def pU1 (m' : ℕ) (a : ℝ) (p : Vec m' × ℝ) : ℝ :=
  if p ∈ blockBody m' a then (Va m' a)⁻¹ else 0

/-- Output probability density `(T_chord)_# pU1` on `Vec m' × ℝ`. -/
def pZ1 (m' : ℕ) (a : ℝ) (p : Vec m' × ℝ) : ℝ :=
  if p.1 ∈ blockBase m' a then (Va m' a)⁻¹ * S_deriv m' a p.1 p.2 else 0

theorem pU1_nonneg (m' : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) (p : Vec m' × ℝ) :
    0 ≤ pU1 m' a p := by
  unfold pU1
  split_ifs
  · exact (inv_pos.mpr (Va_pos m' ha hb)).le
  · exact le_rfl

theorem pU1_upper (m' : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    UpperSemicontinuous (pU1 m' a) := by
  have hc : 0 < (Va m' a)⁻¹ := inv_pos.mpr (Va_pos m' ha hb)
  have hcl : IsClosed (blockBody m' a) := (blockBody_compact m' ha).isClosed
  intro p y hy
  by_cases hp : p ∈ blockBody m' a
  · have hval : (Va m' a)⁻¹ < y := by simpa [pU1, hp] using hy
    refine Filter.Eventually.of_forall fun q => ?_
    change pU1 m' a q < y
    unfold pU1
    by_cases hq : q ∈ blockBody m' a
    · simpa [hq] using hval
    · simp only [hq, ↓reduceIte]; exact hc.trans hval
  · have h0 : 0 < y := by simpa [pU1, hp] using hy
    filter_upwards [hcl.isOpen_compl.mem_nhds hp] with q hq
    have hnq : q ∉ blockBody m' a := hq
    simpa [pU1, hnq] using h0

theorem pU1_concave_log (m' : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    ConcaveOn ℝ {p | 0 < pU1 m' a p} (fun p => Real.log (pU1 m' a p)) := by
  have hset : {p | 0 < pU1 m' a p} = blockBody m' a := by
    ext p; simp only [Set.mem_ofPred_eq, pU1]
    by_cases hp : p ∈ blockBody m' a
    · simp [hp, inv_pos.mpr (Va_pos m' ha hb)]
    · simp [hp]
  rw [hset]
  refine ⟨blockBody_convex m' a, fun p₁ hp₁ p₂ hp₂ s t hs ht hst => ?_⟩
  have hcomb := blockBody_convex m' a hp₁ hp₂ hs ht hst
  simp only [pU1, hp₁, hp₂, hcomb, ↓reduceIte, smul_eq_mul]
  rw [← add_mul, hst, one_mul]

theorem pU1_mass (m' : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    (∫ p : Vec m' × ℝ, pU1 m' a p ∂(volume.prod volume)) = 1 := by
  have heq : pU1 m' a = (blockBody m' a).indicator (fun _ => (Va m' a)⁻¹) := by
    funext p; by_cases hp : p ∈ blockBody m' a <;> simp [pU1, hp]
  rw [heq, integral_indicator (blockBody_compact m' ha).isClosed.measurableSet,
    setIntegral_const, smul_eq_mul]
  exact mul_inv_cancel₀ (Va_pos m' ha hb).ne'

theorem pU1_integrable (m' : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (pU1 m' a) (volume.prod volume) := by
  have heq : pU1 m' a = (blockBody m' a).indicator (fun _ => (Va m' a)⁻¹) := by
    funext p; by_cases hp : p ∈ blockBody m' a <;> simp [pU1, hp]
  rw [heq]
  exact (integrableOn_const (blockBody_compact m' ha).measure_lt_top.ne).integrable_indicator
    (blockBody_compact m' ha).isClosed.measurableSet

theorem pU1_even (m' : ℕ) (a : ℝ) (p : Vec m' × ℝ) : pU1 m' a (-p) = pU1 m' a p := by
  unfold pU1
  have hiff : -p ∈ blockBody m' a ↔ p ∈ blockBody m' a :=
    ⟨fun h => by simpa using blockBody_symm m' a h, blockBody_symm m' a⟩
  by_cases hp : p ∈ blockBody m' a <;> simp [hp, hiff]

theorem pU1_perm (m' : ℕ) (a : ℝ) (p : Vec m' × ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    pU1 m' a (toYZ m' (fromYZ m' p.1 p.2 ∘ σ)) = pU1 m' a p := by
  unfold pU1
  have hiff : toYZ m' (fromYZ m' p.1 p.2 ∘ σ) ∈ blockBody m' a ↔ p ∈ blockBody m' a := by
    simp only [blockBody, blockBase, Set.mem_ofPred_eq, chordLen_perm, chordL_perm, chordR_perm,
      toYZ_perm_snd]
  by_cases hp : p ∈ blockBody m' a <;> simp [hp, hiff]

theorem pZ1_nonneg (m' : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) (p : Vec m' × ℝ) :
    0 ≤ pZ1 m' a p := by
  unfold pZ1
  split_ifs
  · exact mul_nonneg (inv_pos.mpr (Va_pos m' ha.le hb)).le (S'_1d_nonneg ha _ _ _)
  · exact le_rfl

theorem pZ1_upper (m' : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    UpperSemicontinuous (pZ1 m' a) := by
  have hcl : IsClosed (blockBase m' a) := (blockBase_compact m' ha.le).isClosed
  have hcont : Continuous (fun p : Vec m' × ℝ => (Va m' a)⁻¹ * S_deriv m' a p.1 p.2) :=
    continuous_const.mul (S_deriv_continuous m' a)
  intro p y hy
  by_cases hp : p.1 ∈ blockBase m' a
  · have hval : (Va m' a)⁻¹ * S_deriv m' a p.1 p.2 < y := by simpa [pZ1, hp] using hy
    have h0lt : 0 < y :=
      (mul_nonneg (inv_pos.mpr (Va_pos m' ha.le hb)).le (S'_1d_nonneg ha _ _ _)).trans_lt hval
    filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hval)] with q hq
    change pZ1 m' a q < y
    unfold pZ1
    by_cases hqb : q.1 ∈ blockBase m' a
    · simpa [hqb] using hq
    · simpa [hqb] using h0lt
  · have h0lt : 0 < y := by simpa [pZ1, hp] using hy
    filter_upwards [(hcl.preimage continuous_fst).isOpen_compl.mem_nhds hp] with q hq
    have hnq : q.1 ∉ blockBase m' a := hq
    simpa [pZ1, hnq] using h0lt

theorem pZ1_concave_log (m' : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    ConcaveOn ℝ {p | 0 < pZ1 m' a p} (fun p => Real.log (pZ1 m' a p)) := by
  have hc_pos : 0 < (2 * a * Va m' a)⁻¹ := inv_pos.mpr (by have := Va_pos m' ha.le hb; positivity)
  let K_lin : Vec m' × ℝ → ℝ := fun p =>
    min (2 * a) (min (p.2 - chordL m' p.1 + a) (chordR m' p.1 + a - p.2))
  have hK_conc : ConcaveOn ℝ Set.univ K_lin := by
    refine ⟨convex_univ, ?_⟩
    rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ s t hs ht hst
    have hL := (chordL_convex m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
    have hR := (chordR_concave m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
    simp only [smul_eq_mul] at hL hR
    change s * K_lin (y₁, z₁) + t * K_lin (y₂, z₂) ≤ K_lin (s • y₁ + t • y₂, s * z₁ + t * z₂)
    have h1₁ : K_lin (y₁, z₁) ≤ 2 * a := min_le_left _ _
    have h2₁ : K_lin (y₁, z₁) ≤ z₁ - chordL m' y₁ + a := (min_le_right _ _).trans (min_le_left _ _)
    have h3₁ : K_lin (y₁, z₁) ≤ chordR m' y₁ + a - z₁ := (min_le_right _ _).trans (min_le_right _ _)
    have h1₂ : K_lin (y₂, z₂) ≤ 2 * a := min_le_left _ _
    have h2₂ : K_lin (y₂, z₂) ≤ z₂ - chordL m' y₂ + a := (min_le_right _ _).trans (min_le_left _ _)
    have h3₂ : K_lin (y₂, z₂) ≤ chordR m' y₂ + a - z₂ := (min_le_right _ _).trans (min_le_right _ _)
    have ha_sum : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
    conv_rhs => dsimp only [K_lin]
    simp only [le_min_iff]
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · nlinarith [mul_le_mul_of_nonneg_left h1₁ hs, mul_le_mul_of_nonneg_left h1₂ ht]
    · nlinarith [mul_le_mul_of_nonneg_left h2₁ hs, mul_le_mul_of_nonneg_left h2₂ ht]
    · nlinarith [mul_le_mul_of_nonneg_left h3₁ hs, mul_le_mul_of_nonneg_left h3₂ ht]
  have hset : {p | 0 < pZ1 m' a p} = {p | p.1 ∈ blockBase m' a ∧ 0 < K_lin p} := by
    ext p
    simp only [Set.mem_ofPred_eq, pZ1, S_deriv, S'_1d, K_lin]
    by_cases hp : p.1 ∈ blockBase m' a
    · simp only [hp, ↓reduceIte, true_and]
      rw [← mul_assoc, ← mul_inv, mul_comm (Va m' a), mul_pos_iff_of_pos_left hc_pos, lt_max_iff]
      simp
    · simp [hp]
  rw [hset]
  refine ⟨?_, ?_⟩
  · rintro p₁ ⟨hb₁, hk₁⟩ p₂ ⟨hb₂, hk₂⟩ s t hs ht hst
    refine ⟨blockBase_convex m' a hb₁ hb₂ hs ht hst, ?_⟩
    have hconc := hK_conc.2 (Set.mem_univ p₁) (Set.mem_univ p₂) hs ht hst
    simp only [smul_eq_mul] at hconc
    have hpos : 0 < s * K_lin p₁ + t * K_lin p₂ := by
      rcases hs.eq_or_lt with rfl | hs'
      · have ht1 : t = 1 := by linarith
        rw [ht1]; simp; exact hk₂
      · exact add_pos_of_pos_of_nonneg (mul_pos hs' hk₁) (mul_nonneg ht hk₂.le)
    exact hpos.trans_le hconc
  · rintro p₁ ⟨hb₁, hk₁⟩ p₂ ⟨hb₂, hk₂⟩ s t hs ht hst
    have hbc := blockBase_convex m' a hb₁ hb₂ hs ht hst
    have hconc := hK_conc.2 (Set.mem_univ p₁) (Set.mem_univ p₂) hs ht hst
    simp only [smul_eq_mul] at hconc
    have hpos_lin : 0 < s * K_lin p₁ + t * K_lin p₂ := by
      rcases hs.eq_or_lt with rfl | hs'
      · have ht1 : t = 1 := by linarith
        rw [ht1]; simp; exact hk₂
      · exact add_pos_of_pos_of_nonneg (mul_pos hs' hk₁) (mul_nonneg ht hk₂.le)
    have hkc : 0 < K_lin (s • p₁ + t • p₂) := hpos_lin.trans_le hconc
    have hval : ∀ p : Vec m' × ℝ, p.1 ∈ blockBase m' a → 0 < K_lin p →
        pZ1 m' a p = (2 * a * Va m' a)⁻¹ * K_lin p := fun p hbp hkp => by
      simp only [pZ1, hbp, ↓reduceIte, S_deriv, S'_1d]
      change (Va m' a)⁻¹ * ((2 * a)⁻¹ * max 0 (K_lin p)) = _
      rw [max_eq_right hkp.le, ← mul_assoc, ← mul_inv, mul_comm (Va m' a)]
    have hlog_conc : s * Real.log (K_lin p₁) + t * Real.log (K_lin p₂) ≤
        Real.log (s * K_lin p₁ + t * K_lin p₂) :=
      log_concave_comb hk₁ hk₂ hs ht hst
    have hlog_mono : Real.log (s * K_lin p₁ + t * K_lin p₂) ≤ Real.log (K_lin (s • p₁ + t • p₂)) :=
      Real.log_le_log hpos_lin hconc
    simp only [smul_eq_mul]
    rw [hval p₁ hb₁ hk₁, hval p₂ hb₂ hk₂, hval (s • p₁ + t • p₂) hbc hkc,
      Real.log_mul hc_pos.ne' hk₁.ne', Real.log_mul hc_pos.ne' hk₂.ne',
      Real.log_mul hc_pos.ne' hkc.ne']
    have hsum_c : s * Real.log (2 * a * Va m' a)⁻¹ + t * Real.log (2 * a * Va m' a)⁻¹ =
        Real.log (2 * a * Va m' a)⁻¹ := by rw [← add_mul, hst, one_mul]
    linarith

theorem pZ1_even (m' : ℕ) (a : ℝ) (p : Vec m' × ℝ) : pZ1 m' a (-p) = pZ1 m' a p := by
  unfold pZ1
  have hiff : -p.1 ∈ blockBase m' a ↔ p.1 ∈ blockBase m' a := by
    simp only [blockBase, Set.mem_ofPred_eq, chordLen_neg]
  simp only [Prod.fst_neg, Prod.snd_neg, S_deriv_neg]
  by_cases hp : p.1 ∈ blockBase m' a
  · simp [hp, hiff.mpr hp]
  · simp [hp, mt hiff.mp hp]

theorem pZ1_perm (m' : ℕ) (a : ℝ) (p : Vec m' × ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    pZ1 m' a (toYZ m' (fromYZ m' p.1 p.2 ∘ σ)) = pZ1 m' a p := by
  unfold pZ1
  have hiff : (toYZ m' (fromYZ m' p.1 p.2 ∘ σ)).1 ∈ blockBase m' a ↔ p.1 ∈ blockBase m' a := by
    simp only [blockBase, Set.mem_ofPred_eq, chordLen_perm]
  by_cases hp : p.1 ∈ blockBase m' a
  · simp only [hp, hiff.mpr hp, ↓reduceIte, S_deriv_perm]
  · simp [hp, mt hiff.mp hp]

/-- Exact 1-block pushforward: `(y, z) ↦ (y, T_chord m' a y z)` pushes `pU1 m' a` forward to `pZ1 m' a`. -/
theorem map_T_chord_pU1 (m' : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    (LogConcaveEntropy278.densityMeasure (volume.prod volume) (pU1 m' a)).map
      (fun p : Vec m' × ℝ => (p.1, T_chord m' a p.1 p.2)) =
      LogConcaveEntropy278.densityMeasure (volume.prod volume) (pZ1 m' a) := by
  let Φ : Vec m' × ℝ → Vec m' × ℝ := fun p => (p.1, T_chord m' a p.1 p.2)
  have hΦ_meas : Measurable Φ := measurable_fst.prodMk (T_chord_measurable m' a)
  have hV_pos : 0 < Va m' a := Va_pos m' ha.le hb
  ext s hs
  rw [Measure.map_apply hΦ_meas hs]
  dsimp only [LogConcaveEntropy278.densityMeasure]
  rw [withDensity_apply _ (hΦ_meas hs), withDensity_apply _ hs,
    ← lintegral_indicator (hΦ_meas hs), ← lintegral_indicator hs]
  rw [lintegral_prod _ (((pU1_upper m' ha.le hb).measurable.ennreal_ofReal).indicator (hΦ_meas hs)).aemeasurable,
    lintegral_prod _ (((pZ1_upper m' ha hb).measurable.ennreal_ofReal).indicator hs).aemeasurable]
  refine lintegral_congr fun y => ?_
  have hs_y : MeasurableSet (Prod.mk y ⁻¹' s) := measurable_prodMk_left hs
  by_cases hy : y ∈ blockBase m' a
  · have hL : 2 * a ≤ chordR m' y - chordL m' y := hy
    have hT_meas : Measurable (T_chord m' a y) := (T_1d_continuous ha hL).measurable
    have hmap := congrArg (fun μ : Measure ℝ => μ (Prod.mk y ⁻¹' s)) (map_T_1d_volume_Icc ha hL)
    change ((volume.restrict (Set.Icc (chordL m' y) (chordR m' y))).map (T_chord m' a y)) (Prod.mk y ⁻¹' s) =
        ((volume.restrict (Set.Icc (chordL m' y - a) (chordR m' y + a))).withDensity
          (fun z' => ENNReal.ofReal (S_deriv m' a y z'))) (Prod.mk y ⁻¹' s) at hmap
    rw [Measure.map_apply hT_meas hs_y, Measure.restrict_apply (hT_meas hs_y),
      withDensity_apply _ hs_y, Measure.restrict_restrict hs_y] at hmap
    -- Evaluate LHS slice:
    have hlhs : (∫⁻ z : ℝ, (Φ ⁻¹' s).indicator (fun p => ENNReal.ofReal (pU1 m' a p)) (y, z)) =
        ENNReal.ofReal (Va m' a)⁻¹ * volume (T_chord m' a y ⁻¹' (Prod.mk y ⁻¹' s) ∩
          Set.Icc (chordL m' y) (chordR m' y)) := by
      have hind : (fun z : ℝ => (Φ ⁻¹' s).indicator (fun p => ENNReal.ofReal (pU1 m' a p)) (y, z)) =
          (T_chord m' a y ⁻¹' (Prod.mk y ⁻¹' s) ∩ Set.Icc (chordL m' y) (chordR m' y)).indicator
            (fun _ => ENNReal.ofReal (Va m' a)⁻¹) := by
        funext z
        by_cases h1 : (y, T_chord m' a y z) ∈ s <;> by_cases h2 : z ∈ Set.Icc (chordL m' y) (chordR m' y)
        · have hmem : z ∈ T_chord m' a y ⁻¹' (Prod.mk y ⁻¹' s) ∩ Set.Icc (chordL m' y) (chordR m' y) := ⟨h1, h2⟩
          have hp : (y, z) ∈ Φ ⁻¹' s := h1
          have hb_mem : (y, z) ∈ blockBody m' a := ⟨hy, h2.1, h2.2⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hmem, pU1, if_pos hb_mem]
        · have hmem : z ∉ T_chord m' a y ⁻¹' (Prod.mk y ⁻¹' s) ∩ Set.Icc (chordL m' y) (chordR m' y) :=
            fun h => h2 h.2
          have hp : (y, z) ∈ Φ ⁻¹' s := h1
          have hb_nmem : (y, z) ∉ blockBody m' a := fun h => h2 ⟨h.2.1, h.2.2⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hmem, pU1, if_neg hb_nmem, ENNReal.ofReal_zero]
        · have hmem : z ∉ T_chord m' a y ⁻¹' (Prod.mk y ⁻¹' s) ∩ Set.Icc (chordL m' y) (chordR m' y) :=
            fun h => h1 h.1
          have hp : (y, z) ∉ Φ ⁻¹' s := h1
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hmem]
        · have hmem : z ∉ T_chord m' a y ⁻¹' (Prod.mk y ⁻¹' s) ∩ Set.Icc (chordL m' y) (chordR m' y) :=
            fun h => h1 h.1
          have hp : (y, z) ∉ Φ ⁻¹' s := h1
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hmem]
      rw [hind, lintegral_indicator ((hT_meas hs_y).inter measurableSet_Icc), setLIntegral_const]
    -- Evaluate RHS slice:
    have hrhs : (∫⁻ z' : ℝ, s.indicator (fun p => ENNReal.ofReal (pZ1 m' a p)) (y, z')) =
        ENNReal.ofReal (Va m' a)⁻¹ *
          ∫⁻ z' in Prod.mk y ⁻¹' s ∩ Set.Icc (chordL m' y - a) (chordR m' y + a),
            ENNReal.ofReal (S_deriv m' a y z') := by
      have hm_S : Measurable (fun z' : ℝ => ENNReal.ofReal (S_deriv m' a y z')) :=
        ((S_deriv_continuous m' a).comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
      rw [← lintegral_indicator (hs_y.inter measurableSet_Icc),
        ← lintegral_const_mul _ (hm_S.indicator (hs_y.inter measurableSet_Icc))]
      refine lintegral_congr fun z' => ?_
      by_cases h1 : (y, z') ∈ s
      · rw [Set.indicator_of_mem h1, pZ1, if_pos hy, ENNReal.ofReal_mul (inv_pos.mpr hV_pos).le]
        by_cases h2 : z' ∈ Set.Icc (chordL m' y - a) (chordR m' y + a)
        · have h12 : z' ∈ Prod.mk y ⁻¹' s ∩ Set.Icc (chordL m' y - a) (chordR m' y + a) := ⟨h1, h2⟩
          rw [Set.indicator_of_mem h12]
        · have hn12 : z' ∉ Prod.mk y ⁻¹' s ∩ Set.Icc (chordL m' y - a) (chordR m' y + a) :=
            fun h => h2 h.2
          rw [Set.indicator_of_notMem hn12, S_deriv_eq_zero_of_not_mem ha h2,
            ENNReal.ofReal_zero, mul_zero]
      · have hn12 : z' ∉ Prod.mk y ⁻¹' s ∩ Set.Icc (chordL m' y - a) (chordR m' y + a) :=
          fun h => h1 h.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hn12, mul_zero]
    rw [hlhs, hrhs, hmap]
  · have hlhs : (∫⁻ z : ℝ, (Φ ⁻¹' s).indicator (fun p => ENNReal.ofReal (pU1 m' a p)) (y, z)) = 0 := by
      refine lintegral_eq_zero_iff ?_ |>.mpr (.of_forall fun z => ?_)
      · exact (((pU1_upper m' ha.le hb).measurable.ennreal_ofReal).indicator (hΦ_meas hs)).comp
          (measurable_const.prodMk measurable_id)
      · dsimp only
        by_cases h : (y, z) ∈ Φ ⁻¹' s
        · rw [Set.indicator_of_mem h, pU1, if_neg (fun hm => hy hm.1), ENNReal.ofReal_zero]; rfl
        · rw [Set.indicator_of_notMem h]; rfl
    have hrhs : (∫⁻ z' : ℝ, s.indicator (fun p => ENNReal.ofReal (pZ1 m' a p)) (y, z')) = 0 := by
      refine lintegral_eq_zero_iff ?_ |>.mpr (.of_forall fun z' => ?_)
      · exact (((pZ1_upper m' ha hb).measurable.ennreal_ofReal).indicator hs).comp
          (measurable_const.prodMk measurable_id)
      · dsimp only
        by_cases h : (y, z') ∈ s
        · rw [Set.indicator_of_mem h, pZ1, if_neg hy, ENNReal.ofReal_zero]; rfl
        · rw [Set.indicator_of_notMem h]; rfl
    rw [hlhs, hrhs]

theorem pZ1_integrable (m' : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    Integrable (pZ1 m' a) (volume.prod volume) := by
  let S : Set (Vec m' × ℝ) := blockBase m' a ×ˢ Set.Icc (-4 - a) (4 + a)
  have hS_comp : IsCompact S := (blockBase_compact m' ha.le).prod isCompact_Icc
  have hmeas : AEStronglyMeasurable (pZ1 m' a) (volume.prod volume) :=
    (pZ1_upper m' ha hb).measurable.aestronglyMeasurable
  refine ((integrableOn_const (C := (Va m' a)⁻¹) (hs := hS_comp.measure_lt_top.ne)).integrable_indicator
    hS_comp.isClosed.measurableSet).mono' hmeas (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pZ1_nonneg m' ha hb p)]
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp]
    unfold pZ1
    by_cases hy : p.1 ∈ blockBase m' a
    · simp only [hy, ↓reduceIte]
      calc (Va m' a)⁻¹ * S_deriv m' a p.1 p.2
          ≤ (Va m' a)⁻¹ * 1 := mul_le_mul_of_nonneg_left (S'_1d_le_one ha _ _ _) (inv_pos.mpr (Va_pos m' ha.le hb)).le
        _ = (Va m' a)⁻¹ := mul_one _
    · simp only [hy, ↓reduceIte]; exact (inv_pos.mpr (Va_pos m' ha.le hb)).le
  · rw [Set.indicator_of_notMem hp]
    unfold pZ1
    by_cases hy : p.1 ∈ blockBase m' a
    · simp only [hy, ↓reduceIte]
      have hz_out : ¬ (chordL m' p.1 - a ≤ p.2 ∧ p.2 ≤ chordR m' p.1 + a) := by
        intro h; apply hp
        have hL4 : -4 ≤ chordL m' p.1 := le_max_right _ _
        have hR4 : chordR m' p.1 ≤ 4 := min_le_right _ _
        exact ⟨hy, by linarith [h.1], by linarith [h.2]⟩
      rw [S_deriv_eq_zero_of_not_mem ha hz_out, mul_zero]
    · simp [hy]

theorem pZ1_mass (m' : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    (∫ p : Vec m' × ℝ, pZ1 m' a p ∂(volume.prod volume)) = 1 := by
  have hmap := congrArg (fun μ : Measure (Vec m' × ℝ) => μ Set.univ) (map_T_chord_pU1 m' ha hb)
  rw [Measure.map_apply (measurable_fst.prodMk (T_chord_measurable m' a)) MeasurableSet.univ,
    Set.preimage_univ] at hmap
  dsimp only [LogConcaveEntropy278.densityMeasure] at hmap
  rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (pU1_integrable m' ha.le) (.of_forall (pU1_nonneg m' ha.le hb)),
    ← ofReal_integral_eq_lintegral_ofReal (pZ1_integrable m' ha hb) (.of_forall (pZ1_nonneg m' ha hb)),
    pU1_mass m' ha.le hb] at hmap
  have hnn : 0 ≤ ∫ p : Vec m' × ℝ, pZ1 m' a p ∂(volume.prod volume) :=
    integral_nonneg (pZ1_nonneg m' ha hb)
  exact ((ENNReal.ofReal_eq_ofReal_iff zero_le_one hnn).mp hmap).symm

/-- `P_{pU1}(B_exc > 0) ≤ 2 a √(m'+1)` (and exact same bound for `pZ1`). -/
theorem pU1_prob_B_exc_pos (m' : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    (LogConcaveEntropy278.densityMeasure (volume.prod volume) (pU1 m' a))
      {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2} ≤
      ENNReal.ofReal (2 * a * Real.sqrt ((m' + 1 : ℕ) : ℝ)) := by
  have hV_pos : 0 < Va m' a := Va_pos m' ha.le hb
  have hopen : MeasurableSet {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2} :=
    (isOpen_lt continuous_const (B_exc_continuous m' a)).measurableSet
  dsimp only [LogConcaveEntropy278.densityMeasure]
  rw [withDensity_apply _ hopen, ← lintegral_indicator hopen,
    lintegral_prod _ (((pU1_upper m' ha.le hb).measurable.ennreal_ofReal).indicator hopen).aemeasurable]
  have hslice : ∀ y : Vec m',
      (∫⁻ z : ℝ, {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2}.indicator
        (fun p => ENNReal.ofReal (pU1 m' a p)) (y, z)) ≤
      (blockBase m' a).indicator (fun _ => ENNReal.ofReal ((Va m' a)⁻¹ * (2 * a))) y := by
    intro y
    by_cases hy : y ∈ blockBase m' a
    · rw [Set.indicator_of_mem hy]
      have hsub : {z : ℝ | (y, z) ∈ blockBody m' a ∧ 0 < B_exc m' a y z} ⊆
          Set.Icc (chordL m' y) (chordL m' y + a) ∪ Set.Icc (chordR m' y - a) (chordR m' y) := by
        intro z ⟨hzb, hzB⟩
        unfold B_exc at hzB
        rw [lt_max_iff] at hzB
        have hlt := hzB.resolve_left (lt_irrefl 0)
        rw [lt_max_iff] at hlt
        rcases hlt with h1 | h2
        · exact Or.inl ⟨hzb.2.1, by linarith⟩
        · exact Or.inr ⟨by linarith, hzb.2.2⟩
      have hdom : ∀ z : ℝ, {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2}.indicator
          (fun p => ENNReal.ofReal (pU1 m' a p)) (y, z) ≤
          (Set.Icc (chordL m' y) (chordL m' y + a) ∪ Set.Icc (chordR m' y - a) (chordR m' y)).indicator
            (fun _ => ENNReal.ofReal (Va m' a)⁻¹) z := by
        intro z
        by_cases h1 : 0 < B_exc m' a y z
        · rw [Set.indicator_of_mem (show (y, z) ∈ {p | 0 < B_exc m' a p.1 p.2} from h1)]
          by_cases h2 : (y, z) ∈ blockBody m' a
          · rw [pU1, if_pos h2, Set.indicator_of_mem (hsub ⟨h2, h1⟩)]
          · rw [pU1, if_neg h2, ENNReal.ofReal_zero]; exact zero_le
        · rw [Set.indicator_of_notMem (show (y, z) ∉ {p | 0 < B_exc m' a p.1 p.2} from h1)]
          exact zero_le
      calc (∫⁻ z : ℝ, {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2}.indicator
            (fun p => ENNReal.ofReal (pU1 m' a p)) (y, z))
          ≤ ∫⁻ z : ℝ, (Set.Icc (chordL m' y) (chordL m' y + a) ∪
              Set.Icc (chordR m' y - a) (chordR m' y)).indicator
              (fun _ => ENNReal.ofReal (Va m' a)⁻¹) z := lintegral_mono hdom
        _ = ENNReal.ofReal (Va m' a)⁻¹ *
              volume (Set.Icc (chordL m' y) (chordL m' y + a) ∪
                Set.Icc (chordR m' y - a) (chordR m' y)) := by
            rw [lintegral_indicator (measurableSet_Icc.union measurableSet_Icc), setLIntegral_const]
        _ ≤ ENNReal.ofReal (Va m' a)⁻¹ *
              (volume (Set.Icc (chordL m' y) (chordL m' y + a)) +
               volume (Set.Icc (chordR m' y - a) (chordR m' y))) :=
            mul_le_mul' le_rfl (measure_union_le _ _)
        _ = ENNReal.ofReal ((Va m' a)⁻¹ * (2 * a)) := by
            rw [Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left, sub_sub_cancel,
              ← ENNReal.ofReal_add ha.le ha.le, ← two_mul,
              ← ENNReal.ofReal_mul (inv_pos.mpr hV_pos).le]
    · rw [Set.indicator_of_notMem hy]
      have hzero : ∀ z : ℝ, {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2}.indicator
          (fun p => ENNReal.ofReal (pU1 m' a p)) (y, z) = 0 := fun z => by
        by_cases h1 : (y, z) ∈ {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2}
        · rw [Set.indicator_of_mem h1, pU1, if_neg (fun hm => hy hm.1), ENNReal.ofReal_zero]
        · rw [Set.indicator_of_notMem h1]
      simp_rw [hzero, lintegral_zero]; exact le_rfl
  calc (∫⁻ y : Vec m', ∫⁻ z : ℝ, {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2}.indicator
        (fun p => ENNReal.ofReal (pU1 m' a p)) (y, z))
      ≤ ∫⁻ y : Vec m', (blockBase m' a).indicator
          (fun _ => ENNReal.ofReal ((Va m' a)⁻¹ * (2 * a))) y := lintegral_mono hslice
    _ = ENNReal.ofReal ((Va m' a)⁻¹ * (2 * a)) * volume (blockBase m' a) := by
        rw [lintegral_indicator (blockBase_compact m' ha.le).isClosed.measurableSet, setLIntegral_const]
    _ = ENNReal.ofReal (2 * a * (volume.real (blockBase m' a) / Va m' a)) := by
        have hvol : volume (blockBase m' a) = ENNReal.ofReal (volume.real (blockBase m' a)) :=
          (ENNReal.ofReal_toReal (blockBase_compact m' ha.le).measure_lt_top.ne).symm
        rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (2 * a * Real.sqrt ((m' + 1 : ℕ) : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact (blockBody_estimates m' ha.le hb).2.2.2.2.2.2

theorem pZ1_prob_B_exc_pos (m' : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    (LogConcaveEntropy278.densityMeasure (volume.prod volume) (pZ1 m' a))
      {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2} ≤
      ENNReal.ofReal (2 * a * Real.sqrt ((m' + 1 : ℕ) : ℝ)) := by
  rw [← map_T_chord_pU1 m' ha hb,
    Measure.map_apply (measurable_fst.prodMk (T_chord_measurable m' a))
      (isOpen_lt continuous_const (B_exc_continuous m' a)).measurableSet]
  have hle : (LogConcaveEntropy278.densityMeasure (volume.prod volume) (pU1 m' a))
      ((fun p : Vec m' × ℝ => (p.1, T_chord m' a p.1 p.2)) ⁻¹' {p | 0 < B_exc m' a p.1 p.2}) ≤
      (LogConcaveEntropy278.densityMeasure (volume.prod volume) (pU1 m' a))
      {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2} := by
    refine measure_mono_ae ?_
    have hae : ∀ᵐ p ∂LogConcaveEntropy278.densityMeasure (volume.prod volume) (pU1 m' a),
        p ∈ blockBody m' a := by
      rw [ae_iff]
      dsimp only [LogConcaveEntropy278.densityMeasure]
      change (volume.prod volume).withDensity _ (blockBody m' a)ᶜ = 0
      rw [withDensity_apply _ (blockBody_compact m' ha.le).isClosed.measurableSet.compl]
      refine setLIntegral_eq_zero (blockBody_compact m' ha.le).isClosed.measurableSet.compl
        fun p hp => by
          have hnp : p ∉ blockBody m' a := hp
          simp [pU1, hnp]
    filter_upwards [hae] with p hp hpre
    change 0 < B_exc m' a p.1 (T_chord m' a p.1 p.2) at hpre
    rw [B_exc_T_chord ha hp] at hpre
    by_contra h0; push Not at h0
    have hBeq : B_exc m' a p.1 p.2 = 0 := le_antisymm h0 (B_exc_nonneg m' a p.1 p.2)
    rw [hBeq, H_ramp_zero] at hpre
    exact lt_irrefl 0 hpre
  exact hle.trans (pU1_prob_B_exc_pos m' ha hb)

/-- `E_{pZ1}[B_exc] ≤ 4 a^2 √(m'+1)`. -/
theorem pZ1_integral_B_exc_le (m' : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    (∫ p : Vec m' × ℝ, B_exc m' a p.1 p.2 * pZ1 m' a p ∂(volume.prod volume)) ≤
      4 * a * (a * Real.sqrt ((m' + 1 : ℕ) : ℝ)) := by
  have hopen : MeasurableSet {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2} :=
    (isOpen_lt continuous_const (B_exc_continuous m' a)).measurableSet
  have hdom : ∀ p : Vec m' × ℝ, B_exc m' a p.1 p.2 * pZ1 m' a p ≤
      (2 * a) * ({q : Vec m' × ℝ | 0 < B_exc m' a q.1 q.2}.indicator (pZ1 m' a) p) := by
    intro p
    by_cases hB : 0 < B_exc m' a p.1 p.2
    · rw [Set.indicator_of_mem (show p ∈ {q | 0 < B_exc m' a q.1 q.2} from hB)]
      rcases (pZ1_nonneg m' ha hb p).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ hpos.le
        unfold pZ1 at hpos
        split_ifs at hpos with hy
        · have hSpos : 0 < S_deriv m' a p.1 p.2 :=
            (mul_pos_iff_of_pos_left (inv_pos.mpr (Va_pos m' ha.le hb))).mp hpos
          have hI := (S_deriv_pos_iff ha p.1 p.2).mp hSpos
          exact B_exc_le_two_a ha hI.1.le hI.2.le
        · exact absurd hpos (lt_irrefl 0)
    · have hB0 : B_exc m' a p.1 p.2 = 0 := le_antisymm (not_lt.mp hB) (B_exc_nonneg m' a p.1 p.2)
      rw [hB0, zero_mul]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => pZ1_nonneg m' ha hb _) p)
  have hint_rhs : Integrable (fun p : Vec m' × ℝ =>
      (2 * a) * ({q : Vec m' × ℝ | 0 < B_exc m' a q.1 q.2}.indicator (pZ1 m' a) p))
      (volume.prod volume) :=
    ((pZ1_integrable m' ha hb).indicator hopen).const_mul (2 * a)
  have hint_lhs : Integrable (fun p : Vec m' × ℝ => B_exc m' a p.1 p.2 * pZ1 m' a p)
      (volume.prod volume) := by
    refine hint_rhs.mono'
      (((B_exc_continuous m' a).measurable.mul (pZ1_upper m' ha hb).measurable).aestronglyMeasurable)
      (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (B_exc_nonneg m' a p.1 p.2) (pZ1_nonneg m' ha hb p))]
    exact hdom p
  have hmono := integral_mono hint_lhs hint_rhs hdom
  rw [integral_const_mul, integral_indicator hopen] at hmono
  have hprob := pZ1_prob_B_exc_pos m' ha hb
  dsimp only [LogConcaveEntropy278.densityMeasure] at hprob
  rw [withDensity_apply _ hopen,
    ← ofReal_integral_eq_lintegral_ofReal (pZ1_integrable m' ha hb).integrableOn
      (.of_forall (pZ1_nonneg m' ha hb))] at hprob
  have hprob_real : (∫ p in {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2}, pZ1 m' a p ∂(volume.prod volume)) ≤
      2 * a * Real.sqrt ((m' + 1 : ℕ) : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hprob
  calc (∫ p : Vec m' × ℝ, B_exc m' a p.1 p.2 * pZ1 m' a p ∂(volume.prod volume))
      ≤ (2 * a) * ∫ p in {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2}, pZ1 m' a p ∂(volume.prod volume) := hmono
    _ ≤ (2 * a) * (2 * a * Real.sqrt ((m' + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprob_real (by positivity)
    _ = 4 * a * (a * Real.sqrt ((m' + 1 : ℕ) : ℝ)) := by ring

/-- One-block fiberwise entropy gain:
`∫ p, -(Real.log (S_deriv m' a p.1 p.2)) * pZ1 m' a p ≥ a * √(m'+1) / 8`. -/
theorem pZ1_integral_neg_log_S_deriv_ge (m' : ℕ) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100) :
    a * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 8 ≤
      ∫ p : Vec m' × ℝ, -(Real.log (S_deriv m' a p.1 p.2)) * pZ1 m' a p ∂(volume.prod volume) := by
  have hV_pos : 0 < Va m' a := Va_pos m' ha.le hb
  let S : Set (Vec m' × ℝ) := blockBase m' a ×ˢ Set.Icc (-4 - a) (4 + a)
  have hS_comp : IsCompact S := (blockBase_compact m' ha.le).prod isCompact_Icc
  have hfn_eq : (fun p : Vec m' × ℝ => -(Real.log (S_deriv m' a p.1 p.2)) * pZ1 m' a p) =
      (blockBase m' a ×ˢ Set.univ).indicator (fun p =>
        (Va m' a)⁻¹ * (-(S_deriv m' a p.1 p.2 * Real.log (S_deriv m' a p.1 p.2)))) := by
    funext p
    by_cases hy : p.1 ∈ blockBase m' a
    · have hmem : p ∈ blockBase m' a ×ˢ Set.univ := ⟨hy, Set.mem_univ _⟩
      rw [Set.indicator_of_mem hmem, pZ1, if_pos hy]; ring
    · have hnmem : p ∉ blockBase m' a ×ˢ Set.univ := fun h => hy h.1
      rw [Set.indicator_of_notMem hnmem, pZ1, if_neg hy, mul_zero]
  have hint : Integrable (fun p : Vec m' × ℝ => -(Real.log (S_deriv m' a p.1 p.2)) * pZ1 m' a p)
      (volume.prod volume) := by
    have hindS : (fun p : Vec m' × ℝ => -(Real.log (S_deriv m' a p.1 p.2)) * pZ1 m' a p) =
        S.indicator (fun p => (Va m' a)⁻¹ * (-(S_deriv m' a p.1 p.2 * Real.log (S_deriv m' a p.1 p.2)))) := by
      funext p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp, pZ1, if_pos hp.1]; ring
      · rw [Set.indicator_of_notMem hp]
        unfold pZ1
        by_cases hy : p.1 ∈ blockBase m' a
        · simp only [hy, ↓reduceIte]
          have hz_out : ¬ (chordL m' p.1 - a ≤ p.2 ∧ p.2 ≤ chordR m' p.1 + a) := by
            intro h; apply hp
            have hL4 : -4 ≤ chordL m' p.1 := le_max_right _ _
            have hR4 : chordR m' p.1 ≤ 4 := min_le_right _ _
            exact ⟨hy, by linarith [h.1], by linarith [h.2]⟩
          rw [S_deriv_eq_zero_of_not_mem ha hz_out, mul_zero, mul_zero]
        · simp [hy]
    rw [hindS]
    have hcont : Continuous (fun p : Vec m' × ℝ =>
        (Va m' a)⁻¹ * (-(S_deriv m' a p.1 p.2 * Real.log (S_deriv m' a p.1 p.2)))) :=
      continuous_const.mul (Real.continuous_mul_log.comp (S_deriv_continuous m' a)).neg
    exact (hcont.continuousOn.integrableOn_compact hS_comp).integrable_indicator
      hS_comp.isClosed.measurableSet
  rw [integral_prod _ hint]
  have hinner : ∀ y : Vec m',
      (∫ z' : ℝ, -(Real.log (S_deriv m' a y z')) * pZ1 m' a (y, z')) =
      (blockBase m' a).indicator (fun _ => (Va m' a)⁻¹ * a) y := by
    intro y
    by_cases hy : y ∈ blockBase m' a
    · rw [Set.indicator_of_mem hy]
      have hind : (fun z' : ℝ => -(Real.log (S_deriv m' a y z')) * pZ1 m' a (y, z')) =
          (Set.Icc (chordL m' y - a) (chordR m' y + a)).indicator
            (fun z' => (Va m' a)⁻¹ * (-(S_deriv m' a y z' * Real.log (S_deriv m' a y z')))) := by
        funext z'
        by_cases hz : z' ∈ Set.Icc (chordL m' y - a) (chordR m' y + a)
        · rw [Set.indicator_of_mem hz, pZ1, if_pos hy]; ring
        · rw [Set.indicator_of_notMem hz, pZ1, if_pos hy, S_deriv_eq_zero_of_not_mem ha hz,
            mul_zero, mul_zero]
      rw [hind, integral_indicator measurableSet_Icc, integral_const_mul]
      change (Va m' a)⁻¹ *
          ∫ z' in Set.Icc (chordL m' y - a) (chordR m' y + a),
            -(S'_1d (chordL m' y) (chordR m' y) a z' * Real.log (S'_1d (chordL m' y) (chordR m' y) a z')) = _
      rw [integral_neg_S'_1d_mul_log ha hy]
    · rw [Set.indicator_of_notMem hy]
      simp [pZ1, hy]
  simp_rw [hinner]
  rw [integral_indicator (blockBase_compact m' ha.le).isClosed.measurableSet,
    setIntegral_const, smul_eq_mul]
  have hbase := (blockBody_estimates m' ha.le hb).2.2.2.2.2.1
  have hcalc : volume.real (blockBase m' a) * ((Va m' a)⁻¹ * a) =
      a * (volume.real (blockBase m' a) / Va m' a) := by ring
  rw [hcalc]
  calc a * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 8
      = a * (Real.sqrt ((m' + 1 : ℕ) : ℝ) / 8) := by ring
    _ ≤ a * (volume.real (blockBase m' a) / Va m' a) := mul_le_mul_of_nonneg_left hbase ha.le

end ProjectionLoss.SubspaceRank

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers
public import ProjectionLoss.Proofs.FiberPairs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Matrix

namespace ProjectionLoss

/-!
# Theorem 5.1 (`th:profile`): Functional Projection (Shadow) Bound

Section 1: Elementary analytic helpers (1D exponential moments, `V² f` integrability,
upper semicontinuity of finite products, open-ball positive lower bound for log-concave densities,
attainment of `shadowProfile`, rank-1 matrix determinant).
Section 2: Multi-copy coordinate equivalences `Vec (N * m) ≃ᵐ (Fin N → Vec m)` and
`Vec (N * d + 1) ≃ᵐ (Fin N → Vec d) × ℝ`.
Section 3: Truncated epigraph convex bodies `epiBody f N j`, base projection, convergence of
`Z_{N, j}`, `I_{N, j}`, `M_{1, N, j}`, and convergence of `schurResidualCov` to the explicit
limit Schur complement `Σ_N`.
Section 4: Double limit `j → ∞`, `N → ∞` yielding `thm_5_1_of_thm_4_1`.
-/

/-! ## Section 1: Elementary analytic & linear-algebraic helpers -/

section ProfileHelpers

/-- Rank-1 perturbation determinant: `det (1 - c • (u ⊗ u)) = 1 - c * ∑ i, u i ^ 2`. -/
theorem det_one_sub_rankOne {m : ℕ} (c : ℝ) (u : Vec m) :
    (1 - c • Matrix.of (fun i j : Fin m => u i * u j)).det = 1 - c * euclidNormSq u := by
  let A : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ => -c * u i
  let B : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j => u j
  have hAB : (1 : Matrix (Fin m) (Fin m) ℝ) + A * B =
      1 - c • Matrix.of (fun i j : Fin m => u i * u j) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.of_apply, A, B, Fin.sum_univ_one, smul_eq_mul]
    ring
  rw [← hAB, Matrix.det_one_add_mul_comm]
  rw [Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.of_apply, A, B,
    euclidNormSq, sq]
  have hsum : (∑ j : Fin m, u j * (-c * u j)) = -(c * ∑ j : Fin m, u j * u j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]; ring

/-- 1D truncated exponential integral: for `a ≥ 0` and `j : ℝ`,
`∫ s, (if s ≤ j ∧ exp (-s) ≤ a then exp (-s) else 0) = max 0 (a - exp (-j))`. -/
theorem integral_exp_trunc (a j : ℝ) (_ha : 0 ≤ a) :
    (∫ s : ℝ, (if s ≤ j ∧ Real.exp (-s) ≤ a then Real.exp (-s) else 0)) =
      max 0 (a - Real.exp (-j)) := by
  by_cases hle : a ≤ Real.exp (-j)
  · have hmax : max 0 (a - Real.exp (-j)) = 0 := max_eq_left (by linarith)
    rw [hmax]
    have hzero : (fun s : ℝ => if s ≤ j ∧ Real.exp (-s) ≤ a then Real.exp (-s) else 0) =ᵐ[volume]
        fun _ => 0 := by
      filter_upwards [ae_iff.mpr (show volume {s : ℝ | ¬ (s ≠ j)} = 0 by simp)] with s hs
      have hne : s ≠ j := hs
      by_cases hcond : s ≤ j ∧ Real.exp (-s) ≤ a
      · have hlt : s < j := lt_of_le_of_ne hcond.1 hne
        have hexp : Real.exp (-j) < Real.exp (-s) := Real.exp_lt_exp.mpr (by linarith)
        linarith [hcond.2]
      · simp [hcond]
    rw [integral_congr_ae hzero, integral_zero]
  · push Not at hle
    have ha_pos : 0 < a := lt_trans (Real.exp_pos _) hle
    set v : ℝ := -Real.log a
    have hv_lt : v < j := by
      dsimp [v]
      have := Real.log_lt_log (Real.exp_pos _) hle
      rw [Real.log_exp] at this; linarith
    have hmax : max 0 (a - Real.exp (-j)) = a - Real.exp (-j) := max_eq_right (by linarith)
    rw [hmax]
    have hind : (fun s : ℝ => if s ≤ j ∧ Real.exp (-s) ≤ a then Real.exp (-s) else 0) =
        (Set.Icc v j).indicator (fun s => Real.exp (-s)) := by
      funext s
      have hiff : Real.exp (-s) ≤ a ↔ v ≤ s := by
        dsimp only [v]
        constructor
        · intro h
          have h1 := Real.log_le_log (Real.exp_pos (-s)) h
          rw [Real.log_exp] at h1; linarith
        · intro h
          have h1 := Real.exp_le_exp.mpr (show -s ≤ Real.log a by linarith)
          rwa [Real.exp_log ha_pos] at h1
      by_cases hs : s ∈ Set.Icc v j
      · rw [Set.indicator_of_mem hs, ite_eq_left_iff.mpr fun h => absurd ⟨hs.2, hiff.mpr hs.1⟩ h]
      · rw [Set.indicator_of_notMem hs,
          ite_eq_right_iff.mpr fun h => absurd ⟨hiff.mp h.2, h.1⟩ hs]
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hv_lt.le]
    have hderiv : ∀ s ∈ Set.uIcc v j, HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-s)) s :=
      fun s _ => by
        have h1 : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id s).neg
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-s) * (-1)) s := h1.exp
        have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-s) * (-1))) s := h2.neg
        simpa using h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable v j)]
    simp only [v, neg_neg, Real.exp_log ha_pos]
    ring

/-- The 3 standard exponential integrals on `[v, ∞)`. -/
theorem integral_exp_Ici (v : ℝ) :
    (∫ s in Set.Ici v, Real.exp (-s)) = Real.exp (-v) := by
  rw [integral_Ici_eq_integral_Ioi]
  have h := integral_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) v
  simp only [neg_one_mul, neg_div_neg_eq, div_one] at h
  exact h

theorem integrableOn_exp_Ici (v : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ici v) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) v

theorem integral_mul_exp_Ici (v : ℝ) :
    (∫ s in Set.Ici v, s * Real.exp (-s)) = (v + 1) * Real.exp (-v) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ s ∈ Set.Ioi v,
      HasDerivAt (fun t : ℝ => -(t + 1) * Real.exp (-t)) (s * Real.exp (-s)) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-s) * (-1)) s :=
      (hasDerivAt_id s).neg.exp
    convert h1.mul h2 using 1; ring
  have htend : Tendsto (fun t : ℝ => -(t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa only [pow_one] using h
    have h2 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h3 : Tendsto (fun t : ℝ => -(t * Real.exp (-t) + Real.exp (-t))) atTop (𝓝 0) := by
      simpa using (h1.add h2).neg
    exact h3.congr fun t => by ring
  have hint : IntegrableOn (fun s : ℝ => s * Real.exp (-s)) (Set.Ioi v) volume := by
    have hdom : IntegrableOn (fun s : ℝ => (|v| + 2) * Real.exp (-(1 / 2 : ℝ) * s) +
        (2 * Real.exp (-(1 / 2 : ℝ) * s))) (Set.Ioi v) volume := by
      exact ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) v).const_mul _).add
        ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) v).const_mul _)
    -- Simpler domination: `|s| * exp(-s) ≤ 2 * exp(-s/2)` for `s ≥ 0` and `|s| ≤ |v|` on `[v, 0]`!
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) v).const_mul
      (max (2 : ℝ) (|v| * Real.exp (|v| / 2)))).mono'
      (measurable_id.mul (measurable_id.neg.exp)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsplit : Real.exp (-s) = Real.exp (-(1 / 2 : ℝ) * s) * Real.exp (-(1 / 2 : ℝ) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    by_cases hs0 : 0 ≤ s
    · have hexp_ge : (1 / 2 : ℝ) * s ≤ Real.exp ((1 / 2 : ℝ) * s) := by
        linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * s)]
      have hbd : |s| * Real.exp (-(1 / 2 : ℝ) * s) ≤ 2 := by
        rw [abs_of_nonneg hs0, show -(1 / 2 : ℝ) * s = -((1 / 2 : ℝ) * s) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (Real.exp_pos _).le
    · push Not at hs0
      have hv_lt : v < s := hs
      have habs : |s| ≤ |v| := by rw [abs_of_neg hs0, abs_of_neg (lt_trans hv_lt hs0)]; linarith
      have hexp_le : Real.exp (-(1 / 2 : ℝ) * s) ≤ Real.exp (|v| / 2) := by
        apply Real.exp_le_exp.mpr
        rw [abs_of_neg (lt_trans hv_lt hs0)]; linarith
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact (mul_le_mul habs hexp_le (Real.exp_pos _).le (abs_nonneg _)).trans (le_max_right _ _)
  have hcont : ContinuousWithinAt (fun t : ℝ => -(t + 1) * Real.exp (-t)) (Set.Ici v) v :=
    ((continuous_id.add continuous_const).neg.mul (Real.continuous_exp.comp continuous_neg)).continuousWithinAt
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  linarith

theorem integral_sq_exp_Ici (v : ℝ) :
    (∫ s in Set.Ici v, s ^ 2 * Real.exp (-s)) = (v ^ 2 + 2 * v + 2) * Real.exp (-v) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ s ∈ Set.Ioi v,
      HasDerivAt (fun t : ℝ => -(t ^ 2 + 2 * t + 2) * Real.exp (-t)) (s ^ 2 * Real.exp (-s)) s :=
    fun s _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 + 2 * t + 2)) (-(2 * s + 2)) s := by
        have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
        have hb : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
        have hc : HasDerivAt (fun t : ℝ => -(t ^ 2 + 2 * t + 2)) (-(2 * s + 2)) s :=
          ((ha.add hb).add_const 2).neg
        exact hc
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-s) * (-1)) s :=
        (hasDerivAt_id s).neg.exp
      convert h1.mul h2 using 1; ring
  have htend : Tendsto (fun t : ℝ => -(t ^ 2 + 2 * t + 2) * Real.exp (-t)) atTop (𝓝 0) := by
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hcomb : Tendsto (fun t : ℝ => -(t ^ 2 * Real.exp (-t) + 2 * (t * Real.exp (-t)) + 2 * Real.exp (-t)))
        atTop (𝓝 0) := by
      simpa using ((h2.add (h1.const_mul 2)).add (h0.const_mul 2)).neg
    exact hcomb.congr fun t => by ring
  have hint : IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-s)) (Set.Ioi v) volume := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) v).const_mul
      (max (16 : ℝ) (v ^ 2 * Real.exp (|v| / 2)))).mono'
      ((measurable_id.pow_const 2).mul (measurable_id.neg.exp)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hsplit : Real.exp (-s) = Real.exp (-(1 / 2 : ℝ) * s) * Real.exp (-(1 / 2 : ℝ) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    by_cases hs0 : 0 ≤ s
    · have hexp_ge : (1 / 4 : ℝ) * s ≤ Real.exp ((1 / 4 : ℝ) * s) := by
        linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * s)]
      have hsq_ge : ((1 / 4 : ℝ) * s) ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * s) := by
        have h := pow_le_pow_left₀ (by positivity) hexp_ge 2
        rw [← Real.exp_natCast_mul] at h
        have h2 : ((2 : ℕ) : ℝ) * ((1 / 4 : ℝ) * s) = (1 / 2 : ℝ) * s := by norm_num; ring
        rwa [h2] at h
      have hbd : s ^ 2 * Real.exp (-(1 / 2 : ℝ) * s) ≤ 16 := by
        rw [show -(1 / 2 : ℝ) * s = -((1 / 2 : ℝ) * s) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        nlinarith
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (Real.exp_pos _).le
    · push Not at hs0
      have hv_lt : v < s := hs
      have hsq_le : s ^ 2 ≤ v ^ 2 := by nlinarith
      have hexp_le : Real.exp (-(1 / 2 : ℝ) * s) ≤ Real.exp (|v| / 2) := by
        apply Real.exp_le_exp.mpr
        rw [abs_of_neg (lt_trans hv_lt hs0)]; linarith
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact (mul_le_mul hsq_le hexp_le (Real.exp_pos _).le (sq_nonneg _)).trans (le_max_right _ _)
  have hcont : ContinuousWithinAt (fun t : ℝ => -(t ^ 2 + 2 * t + 2) * Real.exp (-t)) (Set.Ici v) v :=
    (((continuous_id.pow 2).add (continuous_const.mul continuous_id) |>.add continuous_const).neg.mul
      (Real.continuous_exp.comp continuous_neg)).continuousWithinAt
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  linarith

/-- For any log-concave density `f` on `ℝ^n`, `x ↦ (Real.log (f x)) ^ 2 * f x` is integrable. -/
theorem integrable_log_sq_mul {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    Integrable (fun x : Vec n => (Real.log (f x)) ^ 2 * f x) volume := by
  obtain ⟨A, c, hA, hc, hdec⟩ := hf.exp_decay
  obtain ⟨x₀, hx₀_pos, hmax⟩ := hf.mode
  let M : ℝ := max (f x₀) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hdom : Integrable (fun x : Vec n =>
      (Real.log M) ^ 2 * f x +
      16 * Real.sqrt A * ∏ i : Fin n, Real.exp (-(c / (2 * (max n 1 : ℝ))) * |x i|)) volume := by
    refine (hf.law.integrable.const_mul _).add ?_
    exact (Integrable.fintype_prod
      (f := fun (_ : Fin n) (t : ℝ) => Real.exp (-(c / (2 * (max n 1 : ℝ))) * |t|))
      (fun _ => integrable_exp_neg_abs (by positivity))).const_mul _
  refine hdom.mono'
    (((hf.upper.measurable.log.pow_const 2).mul hf.upper.measurable).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg x))]
  rcases (hf.nonneg x).eq_or_lt with hx0 | hxpos
  · rw [← hx0, mul_zero]; positivity
  · by_cases h1 : 1 ≤ f x
    · have hlog_le : |Real.log (f x)| ≤ Real.log M := by
        rw [abs_of_nonneg (Real.log_nonneg h1)]
        exact Real.log_le_log hxpos ((hmax x).trans (le_max_left _ _))
      have hsq : (Real.log (f x)) ^ 2 ≤ (Real.log M) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hlog_le 2
      have hterm1 : (Real.log (f x)) ^ 2 * f x ≤ (Real.log M) ^ 2 * f x :=
        mul_le_mul_of_nonneg_right hsq hxpos.le
      linarith [show 0 ≤ 16 * Real.sqrt A *
        ∏ i : Fin n, Real.exp (-(c / (2 * (max n 1 : ℝ))) * |x i|) by positivity]
    · push Not at h1
      set u : ℝ := -Real.log (f x)
      have hu_pos : 0 < u := neg_pos.mpr (Real.log_neg hxpos h1)
      have hexp_ge : u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
      have hsq_u : u ^ 2 ≤ 16 * Real.exp (u / 2) := by
        have h := pow_le_pow_left₀ (by positivity) hexp_ge 2
        rw [← Real.exp_natCast_mul] at h
        have h2 : ((2 : ℕ) : ℝ) * (u / 4) = u / 2 := by norm_num; ring
        rw [h2] at h
        nlinarith
      have hexp_u2 : Real.exp (u / 2) * f x = Real.sqrt (f x) := by
        rw [show f x = Real.exp (-u) by dsimp [u]; rw [neg_neg, Real.exp_log hxpos],
          ← Real.exp_add, show u / 2 + -u = -(u / 2) by ring, Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1; ring
      have hsq_fx : (Real.log (f x)) ^ 2 * f x ≤ 16 * Real.sqrt (f x) := by
        rw [show (Real.log (f x)) ^ 2 = u ^ 2 by dsimp [u]; ring]
        calc u ^ 2 * f x ≤ (16 * Real.exp (u / 2)) * f x := mul_le_mul_of_nonneg_right hsq_u hxpos.le
          _ = 16 * (Real.exp (u / 2) * f x) := by ring
          _ = 16 * Real.sqrt (f x) := by rw [hexp_u2]
      have hsqrt_dec : Real.sqrt (f x) ≤ Real.sqrt A *
          ∏ i : Fin n, Real.exp (-(c / (2 * (max n 1 : ℝ))) * |x i|) := by
        calc Real.sqrt (f x)
            ≤ Real.sqrt (A * Real.exp (-c * ‖x‖)) := Real.sqrt_le_sqrt (hdec x)
          _ = Real.sqrt A * Real.exp (-(c / 2) * ‖x‖) := by
              rw [Real.sqrt_mul hA.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
              congr 2; ring
          _ ≤ Real.sqrt A * ∏ i : Fin n, Real.exp (-(c / (2 * (max n 1 : ℝ))) * |x i|) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr; rw [← Finset.mul_sum]
              have hsum : (∑ i : Fin n, |x i|) ≤ (max n 1 : ℝ) * ‖x‖ := by
                calc (∑ i : Fin n, |x i|) ≤ ∑ _i : Fin n, ‖x‖ :=
                      Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
                  _ = (n : ℝ) * ‖x‖ := by simp
                  _ ≤ (max n 1 : ℝ) * ‖x‖ :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left n 1) (norm_nonneg _)
              have hdpos : (0 : ℝ) < (max n 1 : ℝ) := by positivity
              have hdiv : (∑ i : Fin n, |x i|) / (max n 1 : ℝ) ≤ ‖x‖ :=
                (div_le_iff₀ hdpos).mpr (by linarith)
              have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ c / 2)
              have heq : -(c / (2 * (max n 1 : ℝ))) * ∑ i : Fin n, |x i| =
                  -(c / 2 * ((∑ i : Fin n, |x i|) / (max n 1 : ℝ))) := by ring
              linarith
      have hterm2 : (Real.log (f x)) ^ 2 * f x ≤
          16 * Real.sqrt A * ∏ i : Fin n, Real.exp (-(c / (2 * (max n 1 : ℝ))) * |x i|) := by
        calc (Real.log (f x)) ^ 2 * f x ≤ 16 * Real.sqrt (f x) := hsq_fx
          _ ≤ 16 * (Real.sqrt A * ∏ i : Fin n, Real.exp (-(c / (2 * (max n 1 : ℝ))) * |x i|)) := by
              gcongr
          _ = _ := by ring
      linarith [show 0 ≤ (Real.log M) ^ 2 * f x by positivity]

/-- A finite product of nonnegative upper semicontinuous functions is upper semicontinuous. -/
theorem upperSemicontinuous_finset_prod {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {g : ι → α → ℝ}
    (hnn : ∀ i ∈ s, ∀ x, 0 ≤ g i x)
    (husc : ∀ i ∈ s, UpperSemicontinuous (g i)) :
    UpperSemicontinuous (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]; exact upperSemicontinuous_const
  | @insert a s ha ih =>
    have hprod_eq : (fun x => ∏ i ∈ insert a s, g i x) = fun x => g a x * ∏ i ∈ s, g i x := by
      funext x; exact Finset.prod_insert ha
    rw [hprod_eq]
    have h1 := husc a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
      (fun i hi => husc i (Finset.mem_insert_of_mem hi))
    have h1_nn : ∀ x, 0 ≤ g a x := hnn a (Finset.mem_insert_self a s)
    have h2_nn : ∀ x, 0 ≤ ∏ i ∈ s, g i x := fun x =>
      Finset.prod_nonneg fun i hi => hnn i (Finset.mem_insert_of_mem hi) x
    intro x c hc
    -- Since `g a x * P x < c`, find `u > g a x` and `v > P x` with `u * v ≤ c`:
    set A := g a x
    set B := ∏ i ∈ s, g i x
    have hA : 0 ≤ A := h1_nn x
    have hB : 0 ≤ B := h2_nn x
    have hgap : 0 < c - A * B := sub_pos.mpr hc
    set ε : ℝ := min 1 ((c - A * B) / (2 * (A + B + 1)))
    have hε : 0 < ε := lt_min zero_lt_one (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ (c - A * B) / (2 * (A + B + 1)) := min_le_right _ _
    have hmul_lt : (A + ε) * (B + ε) < c := by
      have h1' : ε * (A + B + 1) ≤ (c - A * B) / 2 := by
        have := mul_le_mul_of_nonneg_right hε2 (by positivity : 0 ≤ 2 * (A + B + 1))
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      have h2' : ε ^ 2 ≤ ε := by nlinarith
      nlinarith
    filter_upwards [h1 x (A + ε) (by linarith), h2 x (B + ε) (by linarith)] with y hy1 hy2
    calc g a y * ∏ i ∈ s, g i y
        ≤ (A + ε) * (B + ε) :=
          mul_le_mul hy1.le hy2.le (h2_nn y) (by linarith)
      _ < c := hmul_lt

/-- Every log-concave probability density is bounded below by a positive constant `δ > 0` on
some nonempty open ball. -/
theorem exists_ball_pos_lower_of_logConcave {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    ∃ (x₀ : Vec n) (r δ : ℝ), 0 < r ∧ 0 < δ ∧ ∀ x ∈ Metric.ball x₀ r, δ ≤ f x := by
  have hpos_meas : 0 < volume {x : Vec n | 0 < f x} := by
    by_contra h0
    push Not at h0
    have hzero : volume {x : Vec n | 0 < f x} = 0 := le_antisymm h0 bot_le
    have hae : f =ᵐ[volume] fun _ => 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx => ?_) hzero
      exact lt_of_le_of_ne (hf.nonneg x) (Ne.symm hx)
    have hmass := hf.mass
    rw [integral_congr_ae hae, integral_zero] at hmass
    exact zero_ne_one hmass
  have hint_ne : (interior {x : Vec n | 0 < f x}).Nonempty :=
    (hf.concave.1.addHaar_pos_iff_interior_nonempty).mp hpos_meas
  obtain ⟨x₀, hx₀⟩ := hint_ne
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  set r₀ : ℝ := R / 2
  have hr₀ : 0 < r₀ := half_pos hR
  -- Define the `2n + 1` points `x₀`, `x₀ + r₀ • e_j`, `x₀ - r₀ • e_j`, all in `ball x₀ R ⊆ {f > 0}`!
  let p : Fin n → Vec n := fun j => x₀ + r₀ • Pi.single (M := fun _ => ℝ) j 1
  let q : Fin n → Vec n := fun j => x₀ - r₀ • Pi.single (M := fun _ => ℝ) j 1
  have hp_pos : ∀ j : Fin n, 0 < f (p j) := fun j => by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [p]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₀.le]
    have h1 : ‖(Pi.single (M := fun _ => ℝ) j (1 : ℝ) : Vec n)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; by_cases h : i = j <;> simp [h]
    dsimp [r₀]; nlinarith
  have hq_pos : ∀ j : Fin n, 0 < f (q j) := fun j => by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [q]; rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr₀.le]
    have h1 : ‖(Pi.single (M := fun _ => ℝ) j (1 : ℝ) : Vec n)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; by_cases h : i = j <;> simp [h]
    dsimp [r₀]; nlinarith
  have hx₀_pos : 0 < f x₀ := hball (Metric.mem_ball_self hR)
  -- Minimum of `log f` over `{x₀} ∪ {p j} ∪ {q j}`:
  let c_min : ℝ := min (Real.log (f x₀))
    (Finset.univ.inf' (⟨(Sum.inl () : Unit ⊕ Fin n ⊕ Fin n), Finset.mem_univ _⟩)
      (fun (idx : Unit ⊕ Fin n ⊕ Fin n) =>
        match idx with
        | .inl () => Real.log (f x₀)
        | .inr (.inl j) => Real.log (f (p j))
        | .inr (.inr j) => Real.log (f (q j))))
  have hc_x₀ : c_min ≤ Real.log (f x₀) := min_le_left _ _
  have hc_p : ∀ j : Fin n, c_min ≤ Real.log (f (p j)) := fun j =>
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (Sum.inr (Sum.inl j) : Unit ⊕ Fin n ⊕ Fin n)))
  have hc_q : ∀ j : Fin n, c_min ≤ Real.log (f (q j)) := fun j =>
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (Sum.inr (Sum.inr j) : Unit ⊕ Fin n ⊕ Fin n)))
  set r₁ : ℝ := r₀ / ((n : ℝ) + 1)
  have hr₁ : 0 < r₁ := by positivity
  refine ⟨x₀, r₁, Real.exp c_min, hr₁, Real.exp_pos _, fun x hx => ?_⟩
  -- Express `x` as a convex combination of `x₀` and `(if x j ≥ x₀ j then p j else q j)`!
  let w : Unit ⊕ Fin n → ℝ := fun idx =>
    match idx with
    | .inl () => 1 - ∑ j : Fin n, |x j - x₀ j| / r₀
    | .inr j => |x j - x₀ j| / r₀
  let pts : Unit ⊕ Fin n → Vec n := fun idx =>
    match idx with
    | .inl () => x₀
    | .inr j => if 0 ≤ x j - x₀ j then p j else q j
  have hsum_le : (∑ j : Fin n, |x j - x₀ j| / r₀) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hr₀]
    have hdist : ‖x - x₀‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    calc (∑ j : Fin n, |x j - x₀ j|)
        ≤ ∑ _j : Fin n, ‖x - x₀‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm (x - x₀) j
      _ = (n : ℝ) * ‖x - x₀‖ := by simp
      _ ≤ (n : ℝ) * r₁ := mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg n)
      _ ≤ r₀ := by
          dsimp [r₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hw_nn : ∀ idx ∈ (Finset.univ : Finset (Unit ⊕ Fin n)), 0 ≤ w idx := fun idx _ => by
    cases idx with
    | inl u => dsimp [w]; linarith
    | inr j => dsimp [w]; positivity
  have hw_sum : (∑ idx : Unit ⊕ Fin n, w idx) = 1 := by
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    dsimp [w]; ring
  have hpts_mem : ∀ idx ∈ (Finset.univ : Finset (Unit ⊕ Fin n)), pts idx ∈ {y : Vec n | 0 < f y} :=
    fun idx _ => by
      cases idx with
      | inl u => exact hx₀_pos
      | inr j => dsimp [pts]; split_ifs; exacts [hp_pos j, hq_pos j]
  have hcomb : (∑ idx : Unit ⊕ Fin n, w idx • pts idx) = x := by
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    ext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, pts]
    have hsplit : (∑ j : Fin n, (|x j - x₀ j| / r₀) * (if 0 ≤ x j - x₀ j then p j else q j) i) =
        (∑ j : Fin n, (|x j - x₀ j| / r₀) * x₀ i) + (x i - x₀ i) := by
      have hterm : ∀ j : Fin n,
          (|x j - x₀ j| / r₀) * (if 0 ≤ x j - x₀ j then p j else q j) i =
            (|x j - x₀ j| / r₀) * x₀ i +
              (if i = j then x j - x₀ j else 0) := fun j => by
        by_cases hsign : 0 ≤ x j - x₀ j
        · rw [ite_eq_left_iff.mpr (fun h => absurd hsign h), abs_of_nonneg hsign]
          dsimp [p]
          by_cases hij : i = j
          · subst hij; simp [Pi.single_eq_same]; field_simp [hr₀.ne']
          · simp [hij]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hsign), abs_of_neg (not_le.mp hsign)]
          dsimp [q]
          by_cases hij : i = j
          · subst hij; simp [Pi.single_eq_same]; field_simp [hr₀.ne']; ring
          · simp [hij]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq]
    rw [hsplit, ← Finset.sum_mul]
    ring
  have hx_pos : 0 < f x := by
    rw [← hcomb]
    exact hf.concave.1.sum_mem hw_nn hw_sum hpts_mem
  have hlog_ge := hf.concave.le_map_sum hw_nn hw_sum hpts_mem
  rw [hcomb] at hlog_ge
  have hsum_c : c_min ≤ ∑ idx : Unit ⊕ Fin n, w idx • Real.log (f (pts idx)) := by
    calc c_min = (∑ idx : Unit ⊕ Fin n, w idx) * c_min := by rw [hw_sum, one_mul]
      _ = ∑ idx : Unit ⊕ Fin n, w idx * c_min := Finset.sum_mul _ _ _
      _ ≤ ∑ idx : Unit ⊕ Fin n, w idx • Real.log (f (pts idx)) := by
          refine Finset.sum_le_sum fun idx hidx => ?_
          simp only [smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (hw_nn idx hidx)
          cases idx with
          | inl u => exact hc_x₀
          | inr j => dsimp [pts]; split_ifs; exacts [hc_p j, hc_q j]
  have hexp := Real.exp_le_exp.mpr (hsum_c.trans hlog_ge)
  rwa [Real.exp_log hx_pos] at hexp

/-- Whenever `0 < shadowProfile f y`, the supremum is attained at some `z₀ : Vec k`. -/
theorem exists_shadowProfile_attained {d k : ℕ} {f : Vec d × Vec k → ℝ}
    (hf : LogConcaveDensity (f ∘ coordSplit d k)) {y : Vec d} (hy : 0 < shadowProfile f y) :
    ∃ z₀ : Vec k, f (y, z₀) = shadowProfile f y := by
  have hcomp_half : IsCompact {x : Vec (d + k) | shadowProfile f y / 2 ≤ (f ∘ coordSplit d k) x} :=
    LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave (half_pos hy)
  have hcomp_f_half : IsCompact {p : Vec d × Vec k | shadowProfile f y / 2 ≤ f p} := by
    have heq : {p : Vec d × Vec k | shadowProfile f y / 2 ≤ f p} =
        coordSplit d k '' {x : Vec (d + k) | shadowProfile f y / 2 ≤ (f ∘ coordSplit d k) x} := by
      ext ⟨y', z'⟩
      constructor
      · intro h
        refine ⟨coordJoin y' z', ?_, coordSplit_coordJoin y' z'⟩
        simpa only [Set.mem_ofPred_eq, Function.comp_apply, coordSplit_coordJoin] using h
      · rintro ⟨x, hx, hxy⟩; rw [← hxy]; exact hx
    rw [heq]; exact hcomp_half.image (continuous_coordSplit d k)
  have hslice_ne : {z : Vec k | shadowProfile f y / 2 ≤ f (y, z)}.Nonempty := by
    obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup (half_lt_self hy)
    exact ⟨z, hz.le⟩
  have hslice_comp : IsCompact {z : Vec k | shadowProfile f y / 2 ≤ f (y, z)} := by
    have h1 : IsCompact (Prod.snd '' ({p : Vec d × Vec k | shadowProfile f y / 2 ≤ f p} ∩ {p | p.1 = y})) :=
      (hcomp_f_half.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
    convert h1 using 1
    ext z; simp
  have hu_y : UpperSemicontinuous (fun z : Vec k => f (y, z)) := by
    have hcont : Continuous (fun z : Vec k => coordJoin y z) :=
      (continuous_coordJoin d k).comp (continuous_const.prodMk continuous_id)
    intro z c hc
    have hc' : (f ∘ coordSplit d k) (coordJoin y z) < c := by
      simpa only [Function.comp_apply, coordSplit_coordJoin] using hc
    filter_upwards [hcont.continuousAt.eventually (hf.upper _ c hc')] with z' hz'
    simpa only [Function.comp_apply, coordSplit_coordJoin] using hz'
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := UpperSemicontinuousOn.exists_isMaxOn hslice_ne hslice_comp
    (hu_y.upperSemicontinuousOn _)
  have hmax_all : ∀ z : Vec k, f (y, z) ≤ f (y, z₀) := fun z => by
    rcases le_total (shadowProfile f y / 2) (f (y, z)) with hz | hz
    · exact hz₀_max hz
    · exact hz.trans hz₀_mem
  obtain ⟨_, _, hb⟩ := hf.mode
  have hbdd : BddAbove (Set.range fun z : Vec k => f (y, z)) :=
    ⟨_, Set.forall_mem_range.mpr fun z => by
      simpa only [Function.comp_apply, coordSplit_coordJoin] using hb (coordJoin y z)⟩
  exact ⟨z₀, le_antisymm (le_ciSup hbdd z₀) (ciSup_le hmax_all)⟩

/-- `shadowIntegral f > 0` for any log-concave probability density `f ∘ coordSplit d k`. -/
theorem shadowIntegral_pos {d k : ℕ} {f : Vec d × Vec k → ℝ}
    (hf : LogConcaveDensity (f ∘ coordSplit d k)) :
    0 < shadowIntegral f := by
  obtain ⟨x₀, r, δ, hr, hδ, hball⟩ := exists_ball_pos_lower_of_logConcave hf
  obtain ⟨_, _, hb⟩ := hf.mode
  let y₀ := (coordSplit d k x₀).1
  let z₀ := (coordSplit d k x₀).2
  have hopen : IsOpen ((fun y : Vec d => coordJoin y z₀) ⁻¹' Metric.ball x₀ r) :=
    Metric.isOpen_ball.preimage ((continuous_coordJoin d k).comp (continuous_id.prodMk continuous_const))
  have hy₀_mem : y₀ ∈ (fun y : Vec d => coordJoin y z₀) ⁻¹' Metric.ball x₀ r := by
    simp only [Set.mem_preimage, y₀, z₀, coordJoin_coordSplit]; exact Metric.mem_ball_self hr
  obtain ⟨r', hr', hsub⟩ := Metric.isOpen_iff.mp hopen y₀ hy₀_mem
  have hball_pos : 0 < volume.real (Metric.ball y₀ r') :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨y₀, Metric.mem_ball_self hr'⟩).ne'
      (MeasureTheory.measure_ball_lt_top (μ := volume) (x := y₀) (r := r')).ne
  have hle : δ * volume.real (Metric.ball y₀ r') ≤ shadowIntegral f := by
    calc δ * volume.real (Metric.ball y₀ r')
        = ∫ _y in Metric.ball y₀ r', δ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in Metric.ball y₀ r', shadowProfile f y := by
          refine setIntegral_mono_on
            (integrableOn_const (C := δ) (MeasureTheory.measure_ball_lt_top (μ := volume) (x := y₀) (r := r')).ne)
            (integrable_shadowProfile hf).integrableOn measurableSet_ball fun y hy => ?_
          have h1 := hball (coordJoin y z₀) (hsub hy)
          simp only [Function.comp_apply, coordSplit_coordJoin] at h1
          have hbdd : BddAbove (Set.range fun z : Vec k => f (y, z)) :=
            ⟨_, Set.forall_mem_range.mpr fun z => by
              simpa only [Function.comp_apply, coordSplit_coordJoin] using hb (coordJoin y z)⟩
          exact h1.trans (le_ciSup hbdd z₀)
      _ ≤ shadowIntegral f :=
          setIntegral_le_integral (integrable_shadowProfile hf) (.of_forall fun y => by
            have hbdd : BddAbove (Set.range fun z : Vec k => f (y, z)) :=
              ⟨_, Set.forall_mem_range.mpr fun z => by
                simpa only [Function.comp_apply, coordSplit_coordJoin] using hb (coordJoin y z)⟩
            have h0 : 0 ≤ f (y, 0) := by
              simpa only [Function.comp_apply, coordSplit_coordJoin] using hf.nonneg (coordJoin y 0)
            exact h0.trans (le_ciSup hbdd 0))
  exact lt_of_lt_of_le (mul_pos hδ hball_pos) hle

end ProfileHelpers

/-! ## Section 2: Multi-copy coordinate equivalences -/

section MultiCopyEquivs

/-- Linear and measure-preserving equivalence `Vec (N * m) ≃ᵐ (Fin N → Vec m)`. -/
def vecProdEquiv (N m : ℕ) : Vec (N * m) ≃ᵐ (Fin N → Vec m) where
  toFun x i a := x (finProdFinEquiv (i, a))
  invFun y idx := y (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv x := by
    funext idx
    change x (finProdFinEquiv (finProdFinEquiv.symm idx)) = x idx
    rw [finProdFinEquiv.apply_symm_apply]
  right_inv y := by funext i a; simp
  measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
    measurable_pi_apply (finProdFinEquiv (i, a))
  measurable_invFun := measurable_pi_iff.mpr fun idx =>
    (measurable_pi_apply (finProdFinEquiv.symm idx).2).comp
      (measurable_pi_apply (finProdFinEquiv.symm idx).1)

theorem vecProdEquiv_continuous (N m : ℕ) : Continuous (vecProdEquiv N m) :=
  continuous_pi fun i => continuous_pi fun a => continuous_apply (finProdFinEquiv (i, a))

theorem vecProdEquiv_symm_continuous (N m : ℕ) : Continuous (vecProdEquiv N m).symm :=
  continuous_pi fun idx => (continuous_apply (finProdFinEquiv.symm idx).2).comp
    (continuous_apply (finProdFinEquiv.symm idx).1)

theorem vecProdEquiv_preserving (N m : ℕ) :
    MeasurePreserving (vecProdEquiv N m) volume volume := by
  have hsymm : MeasurePreserving (vecProdEquiv N m).symm volume volume := by
    refine ⟨(vecProdEquiv N m).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (vecProdEquiv N m).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (vecProdEquiv N m).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : Fin N => Set.univ.pi fun a : Fin m => s (finProdFinEquiv (i, a)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h i a
        have h1 := h (finProdFinEquiv (i, a))
        have hpair : finProdFinEquiv.symm (finProdFinEquiv (i, a)) = (i, a) :=
          finProdFinEquiv.symm_apply_apply (i, a)
        change y (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2 ∈ s (finProdFinEquiv (i, a)) at h1
        rwa [hpair] at h1
      · intro h idx
        have h1 := h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
        have h2 : finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2) = idx := by
          rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
        rw [h2] at h1
        exact h1
    rw [hpre, MeasureTheory.volume_pi_pi]
    simp_rw [MeasureTheory.volume_pi_pi]
    rw [← Fintype.prod_prod_type (f := fun p : Fin N × Fin m => volume (s (finProdFinEquiv p)))]
    exact Equiv.prod_comp finProdFinEquiv (fun idx => volume (s idx))
  exact hsymm.symm

/-- Linear and measure-preserving equivalence `Vec (N * d + 1) ≃ᵐ (Fin N → Vec d) × ℝ`. -/
def baseEquiv (N d : ℕ) : Vec (N * d + 1) ≃ᵐ (Fin N → Vec d) × ℝ :=
  (LogConcaveEntropy278.split (N * d) 1).trans
    ((vecProdEquiv N d).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))

def baseY {N d : ℕ} (u : Vec (N * d + 1)) : Fin N → Vec d := (baseEquiv N d u).1
def baseS {N d : ℕ} (u : Vec (N * d + 1)) : ℝ := (baseEquiv N d u).2

theorem vecProdEquiv_apply {N m : ℕ} (v : Vec (N * m)) (i : Fin N) (a : Fin m) :
    vecProdEquiv N m v i a = v (finProdFinEquiv (i, a)) := rfl

theorem baseY_apply {N d : ℕ} (u : Vec (N * d + 1)) (i : Fin N) (a : Fin d) :
    baseY u i a = u (Fin.castAdd 1 (finProdFinEquiv (i, a))) := rfl

theorem baseS_apply {N d : ℕ} (u : Vec (N * d + 1)) :
    baseS u = u (Fin.natAdd (N * d) 0) := rfl

theorem vecProdEquiv_symm_coord {N m : ℕ} (v : Vec (N * m)) (idx : Fin (N * m)) :
    v idx = vecProdEquiv N m v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rw [vecProdEquiv_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

theorem baseY_symm_coord {N d : ℕ} (u : Vec (N * d + 1)) (idx : Fin (N * d)) :
    u (Fin.castAdd 1 idx) = baseY u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rw [baseY_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

theorem baseS_coord {N d : ℕ} (u : Vec (N * d + 1)) :
    u (Fin.natAdd (N * d) 0) = baseS u := rfl

theorem baseEquiv_preserving (N d : ℕ) :
    MeasurePreserving (baseEquiv N d) volume (volume.prod volume) := by
  have h1 := LogConcaveEntropy278.split_preserving (N * d) 1
  have h2 := (vecProdEquiv_preserving N d).prod
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  exact h2.comp h1

theorem baseY_continuous (N d : ℕ) : Continuous (baseY (N := N) (d := d)) :=
  (vecProdEquiv_continuous N d).comp (continuous_fst.comp (continuous_coordSplit (N * d) 1))

theorem baseS_continuous (N d : ℕ) : Continuous (baseS (N := N) (d := d)) :=
  (continuous_apply (0 : Fin 1)).comp (continuous_snd.comp (continuous_coordSplit (N * d) 1))

theorem baseEquiv_symm_continuous (N d : ℕ) : Continuous (baseEquiv N d).symm := by
  have h1 : Continuous (fun p : (Fin N → Vec d) × ℝ =>
      coordJoin ((vecProdEquiv N d).symm p.1) (fun _ : Fin 1 => p.2)) :=
    (continuous_coordJoin (N * d) 1).comp
      (((vecProdEquiv_symm_continuous N d).comp continuous_fst).prodMk
        (continuous_pi fun _ => continuous_snd))
  convert h1 using 1
  funext ⟨y, s⟩
  apply (baseEquiv N d).injective
  simp only [MeasurableEquiv.apply_symm_apply]
  ext : 1
  · funext i a
    change y i a = (vecProdEquiv N d ((coordSplit (N * d) 1
      (coordJoin ((vecProdEquiv N d).symm y) (fun _ : Fin 1 => s))).1)) i a
    rw [coordSplit_coordJoin]
    change y i a = (vecProdEquiv N d ((vecProdEquiv N d).symm y)) i a
    rw [(vecProdEquiv N d).apply_symm_apply]
  · change s = (coordSplit (N * d) 1 (coordJoin ((vecProdEquiv N d).symm y) (fun _ : Fin 1 => s))).2 0
    rw [coordSplit_coordJoin]

end MultiCopyEquivs

/-! ## Section 3: Truncated epigraph convex bodies and limit Schur complement -/

section EpigraphBodies

/-- The truncated `N`-copy epigraph body in `Vec (N * d + 1) × Vec (N * k)`:
`{(u, v) : s ≤ j ∧ exp (-s) ≤ ∏_{i=1}^N f(y_i, z_i)}`. -/
def epiBody {d k : ℕ} (f : Vec d × Vec k → ℝ) (N : ℕ) (j : ℝ) :
    Set (Vec (N * d + 1) × Vec (N * k)) :=
  {p | baseS p.1 ≤ j ∧
    Real.exp (-baseS p.1) ≤ ∏ i : Fin N, f (baseY p.1 i, vecProdEquiv N k p.2 i)}

/-- Tilt vector `b_N : Vec (N * d + 1)` with `dot b_N u = baseS u`. -/
def epiTiltVec (N d : ℕ) : Vec (N * d + 1) :=
  coordJoin (0 : Vec (N * d)) (fun _ : Fin 1 => (1 : ℝ))

theorem dot_epiTiltVec {N d : ℕ} (u : Vec (N * d + 1)) :
    dot (epiTiltVec N d) u = baseS u := by
  conv_lhs => rw [← coordJoin_coordSplit u]
  unfold epiTiltVec
  rw [dot_coordJoin]
  simp only [dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_one,
    one_mul]
  rfl

/-- Linearity of `baseY`, `baseS`, and `vecProdEquiv`. -/
theorem baseY_add {N d : ℕ} (u₁ u₂ : Vec (N * d + 1)) :
    baseY (u₁ + u₂) = baseY u₁ + baseY u₂ := by
  ext i a; rfl

theorem baseY_smul {N d : ℕ} (c : ℝ) (u : Vec (N * d + 1)) :
    baseY (c • u) = c • baseY u := by
  ext i a; rfl

theorem baseS_add {N d : ℕ} (u₁ u₂ : Vec (N * d + 1)) :
    baseS (u₁ + u₂) = baseS u₁ + baseS u₂ := rfl

theorem baseS_smul {N d : ℕ} (c : ℝ) (u : Vec (N * d + 1)) :
    baseS (c • u) = c * baseS u := rfl

theorem vecProdEquiv_add {N m : ℕ} (v₁ v₂ : Vec (N * m)) :
    vecProdEquiv N m (v₁ + v₂) = vecProdEquiv N m v₁ + vecProdEquiv N m v₂ := by
  ext i a; rfl

theorem vecProdEquiv_smul {N m : ℕ} (c : ℝ) (v : Vec (N * m)) :
    vecProdEquiv N m (c • v) = c • vecProdEquiv N m v := by
  ext i a; rfl

/-- For `N ≥ 1` and sufficiently large `j`, `coordSplit (N * d + 1) (N * k) ⁻¹' epiBody f N j`
is a convex body! -/
theorem isConvexBody_epiBody {d k : ℕ} {f : Vec d × Vec k → ℝ}
    (hf : LogConcaveDensity (f ∘ coordSplit d k)) {N : ℕ} (_hN : 1 ≤ N) :
    ∃ j₀ : ℝ, ∀ j : ℝ, j₀ ≤ j →
      IsConvexBody (coordSplit (N * d + 1) (N * k) ⁻¹' epiBody f N j) := by
  obtain ⟨x₀, r, δ, hr, hδ, hball⟩ := exists_ball_pos_lower_of_logConcave hf
  obtain ⟨A, c, hA, hc, hdec⟩ := hf.exp_decay
  refine ⟨(N : ℝ) * (-Real.log δ) + 1, fun j hj => ?_⟩
  let e : Vec ((N * d + 1) + (N * k)) ≃ₜ Vec (N * d + 1) × Vec (N * k) :=
    (coordSplitLinEquiv (N * d + 1) (N * k)).toContinuousLinearEquiv.toHomeomorph
  have hf_nn : ∀ p : Vec d × Vec k, 0 ≤ f p := fun ⟨y, z⟩ => by
    simpa [Function.comp_apply, coordSplit_coordJoin] using hf.nonneg (coordJoin y z)
  have hf_usc : UpperSemicontinuous f := by
    intro p t ht
    have ht' : (f ∘ coordSplit d k) (coordJoin p.1 p.2) < t := by
      simpa [Function.comp_apply, coordSplit_coordJoin] using ht
    filter_upwards [(continuous_coordJoin d k).continuousAt.eventually (hf.upper _ t ht')] with q hq
    simpa [Function.comp_apply, coordSplit_coordJoin] using hq
  -- Closedness of `epiBody f N j`:
  have hclosed_prod : IsClosed (epiBody f N j) := by
    have h1 : IsClosed {p : Vec (N * d + 1) × Vec (N * k) | baseS p.1 ≤ j} :=
      isClosed_le ((baseS_continuous N d).comp continuous_fst) continuous_const
    have hprod_usc : UpperSemicontinuous (fun p : Vec (N * d + 1) × Vec (N * k) =>
        ∏ i : Fin N, f (baseY p.1 i, vecProdEquiv N k p.2 i)) := by
      refine upperSemicontinuous_finset_prod Finset.univ (fun i _ p => hf_nn _) (fun i _ => ?_)
      have hcont_i : Continuous (fun p : Vec (N * d + 1) × Vec (N * k) =>
          (baseY p.1 i, vecProdEquiv N k p.2 i)) :=
        ((continuous_apply i).comp ((baseY_continuous N d).comp continuous_fst)).prodMk
          ((continuous_apply i).comp ((vecProdEquiv_continuous N k).comp continuous_snd))
      exact fun p t ht => hcont_i.continuousAt.eventually (hf_usc _ t ht)
    have hdiff_usc : UpperSemicontinuous (fun p : Vec (N * d + 1) × Vec (N * k) =>
        (∏ i : Fin N, f (baseY p.1 i, vecProdEquiv N k p.2 i)) - Real.exp (-baseS p.1)) := by
      have hneg_cont : Continuous (fun p : Vec (N * d + 1) × Vec (N * k) => -Real.exp (-baseS p.1)) :=
        (Real.continuous_exp.comp ((baseS_continuous N d).comp continuous_fst).neg).neg
      simpa only [sub_eq_add_neg] using hprod_usc.add hneg_cont.upperSemicontinuous
    have h2 : IsClosed {p : Vec (N * d + 1) × Vec (N * k) |
        Real.exp (-baseS p.1) ≤ ∏ i : Fin N, f (baseY p.1 i, vecProdEquiv N k p.2 i)} := by
      have heq : {p : Vec (N * d + 1) × Vec (N * k) |
          Real.exp (-baseS p.1) ≤ ∏ i : Fin N, f (baseY p.1 i, vecProdEquiv N k p.2 i)} =
          {p | (0 : ℝ) ≤ (∏ i : Fin N, f (baseY p.1 i, vecProdEquiv N k p.2 i)) - Real.exp (-baseS p.1)} := by
        ext p; simp [sub_nonneg]
      rw [heq]
      exact (upperSemicontinuous_iff_isClosed_preimage.mp hdiff_usc) 0
    exact h1.inter h2
  -- Boundedness of `epiBody f N j`:
  have hbdd_prod : Bornology.IsBounded (epiBody f N j) := by
    let B_val : ℝ := max (|j|) (max (|(N : ℝ) * Real.log A|) ((|j| + (N : ℝ) * |Real.log A|) / c)) + 1
    have hB_nn : 0 ≤ B_val := by
      have : 0 ≤ max (|j|) (max (|(N : ℝ) * Real.log A|) ((|j| + (N : ℝ) * |Real.log A|) / c)) :=
        le_trans (abs_nonneg j) (le_max_left _ _)
      linarith
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨B_val, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hprod_le : Real.exp (-baseS p.1) ≤
        A ^ N * Real.exp (-c * ∑ i : Fin N, ‖coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i)‖) := by
      calc Real.exp (-baseS p.1)
          ≤ ∏ i : Fin N, f (baseY p.1 i, vecProdEquiv N k p.2 i) := hp.2
        _ ≤ ∏ i : Fin N, (A * Real.exp (-c * ‖coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i)‖)) := by
            gcongr with i _
            · exact fun i _ => hf_nn _
            · simpa [Function.comp_apply, coordSplit_coordJoin] using
                hdec (coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i))
        _ = A ^ N * Real.exp (-c * ∑ i : Fin N, ‖coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i)‖) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_sum, Finset.mul_sum]
    have hlog_ineq : -baseS p.1 ≤ (N : ℝ) * Real.log A -
        c * ∑ i : Fin N, ‖coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i)‖ := by
      have h1 := Real.log_le_log (Real.exp_pos _) hprod_le
      rw [Real.log_exp, Real.log_mul (pow_pos hA N).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp] at h1
      linarith
    have hsum_nn : 0 ≤ ∑ i : Fin N, ‖coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hs_abs : |baseS p.1| ≤ B_val := by
      have hs_lo : -((N : ℝ) * Real.log A) ≤ baseS p.1 := by nlinarith
      have hs_hi : baseS p.1 ≤ j := hp.1
      rw [abs_le]
      constructor
      · have h1 : -((N : ℝ) * Real.log A) ≥ -|(N : ℝ) * Real.log A| := neg_le_neg (le_abs_self _)
        have h2 : |(N : ℝ) * Real.log A| ≤ B_val :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans (by dsimp [B_val]; linarith)
        linarith
      · have h1 : j ≤ |j| := le_abs_self j
        have h2 : |j| ≤ B_val := (le_max_left _ _).trans (by dsimp [B_val]; linarith)
        linarith
    have hnorm_i : ∀ i : Fin N, ‖coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i)‖ ≤ B_val := by
      intro i
      have hle_sum : ‖coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i)‖ ≤
          ∑ m : Fin N, ‖coordJoin (baseY p.1 m) (vecProdEquiv N k p.2 m)‖ :=
        Finset.single_le_sum (f := fun m => ‖coordJoin (baseY p.1 m) (vecProdEquiv N k p.2 m)‖)
          (fun m _ => norm_nonneg _) (Finset.mem_univ i)
      have hc_sum : c * ∑ m : Fin N, ‖coordJoin (baseY p.1 m) (vecProdEquiv N k p.2 m)‖ ≤
          |j| + (N : ℝ) * |Real.log A| := by
        have h1 : baseS p.1 ≤ |j| := hp.1.trans (le_abs_self j)
        have h2 : (N : ℝ) * Real.log A ≤ (N : ℝ) * |Real.log A| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg N)
        linarith
      have hdiv : (∑ m : Fin N, ‖coordJoin (baseY p.1 m) (vecProdEquiv N k p.2 m)‖) ≤
          (|j| + (N : ℝ) * |Real.log A|) / c := (le_div_iff₀ hc).mpr (by linarith)
      have hB_ge : (|j| + (N : ℝ) * |Real.log A|) / c ≤ B_val :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (by dsimp [B_val]; linarith)
      exact hle_sum.trans (hdiv.trans hB_ge)
    rw [Prod.norm_def, max_le_iff]
    constructor
    · rw [pi_norm_le_iff_of_nonneg hB_nn]
      intro idx
      refine Fin.addCases ?_ ?_ idx
      · intro idx_y
        have heq : p.1 (Fin.castAdd 1 idx_y) =
            baseY p.1 (finProdFinEquiv.symm idx_y).1 (finProdFinEquiv.symm idx_y).2 :=
          baseY_symm_coord p.1 idx_y
        rw [heq]
        set i := (finProdFinEquiv.symm idx_y).1
        set a := (finProdFinEquiv.symm idx_y).2
        have hcoord : baseY p.1 i a = coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i) (Fin.castAdd k a) := by
          simp [coordJoin]
        rw [hcoord]
        exact (norm_le_pi_norm _ _).trans (hnorm_i i)
      · intro idx_s
        have h0 : idx_s = 0 := Subsingleton.elim _ _
        subst h0
        have heq : p.1 (Fin.natAdd (N * d) 0) = baseS p.1 := baseS_coord p.1
        rw [heq, Real.norm_eq_abs]
        exact hs_abs
    · rw [pi_norm_le_iff_of_nonneg hB_nn]
      intro idx_z
      set i := (finProdFinEquiv.symm idx_z).1
      set b := (finProdFinEquiv.symm idx_z).2
      have heq : p.2 idx_z = vecProdEquiv N k p.2 i b := vecProdEquiv_symm_coord p.2 idx_z
      rw [heq]
      have hcoord : vecProdEquiv N k p.2 i b =
          coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i) (Fin.natAdd d b) := by
        simp [coordJoin]
      rw [hcoord]
      exact (norm_le_pi_norm _ _).trans (hnorm_i i)
  have hcomp_prod : IsCompact (epiBody f N j) :=
    Metric.isCompact_of_isClosed_isBounded hclosed_prod hbdd_prod
  -- Convexity of `epiBody f N j`:
  have hconv_prod : Convex ℝ (epiBody f N j) := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hs_le : baseS (a • p₁ + b • p₂).1 ≤ j := by
      change baseS (a • p₁.1 + b • p₂.1) ≤ j
      rw [baseS_add, baseS_smul, baseS_smul]
      have hj_eq : j = a * j + b * j := by rw [← add_mul, hab, one_mul]
      nlinarith [hp₁.1, hp₂.1]
    refine ⟨hs_le, ?_⟩
    have hf1_pos : ∀ i : Fin N, 0 < f (baseY p₁.1 i, vecProdEquiv N k p₁.2 i) := fun i => by
      by_contra hle
      have h0 : f (baseY p₁.1 i, vecProdEquiv N k p₁.2 i) = 0 :=
        le_antisymm (not_lt.mp hle) (hf_nn _)
      have hp0 : (∏ m : Fin N, f (baseY p₁.1 m, vecProdEquiv N k p₁.2 m)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith [hp₁.2, Real.exp_pos (-baseS p₁.1)]
    have hf2_pos : ∀ i : Fin N, 0 < f (baseY p₂.1 i, vecProdEquiv N k p₂.2 i) := fun i => by
      by_contra hle
      have h0 : f (baseY p₂.1 i, vecProdEquiv N k p₂.2 i) = 0 :=
        le_antisymm (not_lt.mp hle) (hf_nn _)
      have hp0 : (∏ m : Fin N, f (baseY p₂.1 m, vecProdEquiv N k p₂.2 m)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith [hp₂.2, Real.exp_pos (-baseS p₂.1)]
    have hf3_pos : ∀ i : Fin N,
        0 < f (baseY (a • p₁ + b • p₂).1 i, vecProdEquiv N k (a • p₁ + b • p₂).2 i) := fun i => by
      have h1' : 0 < (f ∘ coordSplit d k) (coordJoin (baseY p₁.1 i) (vecProdEquiv N k p₁.2 i)) := by
        simpa [Function.comp_apply, coordSplit_coordJoin] using hf1_pos i
      have h2' : 0 < (f ∘ coordSplit d k) (coordJoin (baseY p₂.1 i) (vecProdEquiv N k p₂.2 i)) := by
        simpa [Function.comp_apply, coordSplit_coordJoin] using hf2_pos i
      have hcomb := hf.concave.1 h1' h2' ha hb hab
      have hjoin_eq : a • coordJoin (baseY p₁.1 i) (vecProdEquiv N k p₁.2 i) +
          b • coordJoin (baseY p₂.1 i) (vecProdEquiv N k p₂.2 i) =
          coordJoin (baseY (a • p₁ + b • p₂).1 i) (vecProdEquiv N k (a • p₁ + b • p₂).2 i) := by
        have hY : a • baseY p₁.1 i + b • baseY p₂.1 i = baseY (a • p₁ + b • p₂).1 i := by
          change (a • baseY p₁.1 + b • baseY p₂.1) i = baseY (a • p₁.1 + b • p₂.1) i
          rw [baseY_add, baseY_smul, baseY_smul]
        have hZ : a • vecProdEquiv N k p₁.2 i + b • vecProdEquiv N k p₂.2 i =
            vecProdEquiv N k (a • p₁ + b • p₂).2 i := by
          change (a • vecProdEquiv N k p₁.2 + b • vecProdEquiv N k p₂.2) i =
            vecProdEquiv N k (a • p₁.2 + b • p₂.2) i
          rw [vecProdEquiv_add, vecProdEquiv_smul, vecProdEquiv_smul]
        rw [← coordJoin_smul, ← coordJoin_smul, ← coordJoin_add, hY, hZ]
      rw [hjoin_eq] at hcomb
      simpa [Function.comp_apply, coordSplit_coordJoin] using hcomb
    have hlog_sum : -baseS (a • p₁ + b • p₂).1 ≤
        ∑ i : Fin N, Real.log (f (baseY (a • p₁ + b • p₂).1 i, vecProdEquiv N k (a • p₁ + b • p₂).2 i)) := by
      have hlog1 : -baseS p₁.1 ≤ ∑ i : Fin N, Real.log (f (baseY p₁.1 i, vecProdEquiv N k p₁.2 i)) := by
        have h := Real.log_le_log (Real.exp_pos _) hp₁.2
        rwa [Real.log_exp, Real.log_prod fun i _ => (hf1_pos i).ne'] at h
      have hlog2 : -baseS p₂.1 ≤ ∑ i : Fin N, Real.log (f (baseY p₂.1 i, vecProdEquiv N k p₂.2 i)) := by
        have h := Real.log_le_log (Real.exp_pos _) hp₂.2
        rwa [Real.log_exp, Real.log_prod fun i _ => (hf2_pos i).ne'] at h
      have hterm : ∀ i : Fin N,
          a * Real.log (f (baseY p₁.1 i, vecProdEquiv N k p₁.2 i)) +
          b * Real.log (f (baseY p₂.1 i, vecProdEquiv N k p₂.2 i)) ≤
          Real.log (f (baseY (a • p₁ + b • p₂).1 i, vecProdEquiv N k (a • p₁ + b • p₂).2 i)) := fun i => by
        have h1' : 0 < (f ∘ coordSplit d k) (coordJoin (baseY p₁.1 i) (vecProdEquiv N k p₁.2 i)) := by
          simpa [Function.comp_apply, coordSplit_coordJoin] using hf1_pos i
        have h2' : 0 < (f ∘ coordSplit d k) (coordJoin (baseY p₂.1 i) (vecProdEquiv N k p₂.2 i)) := by
          simpa [Function.comp_apply, coordSplit_coordJoin] using hf2_pos i
        have hconc := hf.concave.2 h1' h2' ha hb hab
        have hjoin_eq : a • coordJoin (baseY p₁.1 i) (vecProdEquiv N k p₁.2 i) +
            b • coordJoin (baseY p₂.1 i) (vecProdEquiv N k p₂.2 i) =
            coordJoin (baseY (a • p₁ + b • p₂).1 i) (vecProdEquiv N k (a • p₁ + b • p₂).2 i) := by
          have hY : a • baseY p₁.1 i + b • baseY p₂.1 i = baseY (a • p₁ + b • p₂).1 i := by
            change (a • baseY p₁.1 + b • baseY p₂.1) i = baseY (a • p₁.1 + b • p₂.1) i
            rw [baseY_add, baseY_smul, baseY_smul]
          have hZ : a • vecProdEquiv N k p₁.2 i + b • vecProdEquiv N k p₂.2 i =
              vecProdEquiv N k (a • p₁ + b • p₂).2 i := by
            change (a • vecProdEquiv N k p₁.2 + b • vecProdEquiv N k p₂.2) i =
              vecProdEquiv N k (a • p₁.2 + b • p₂.2) i
            rw [vecProdEquiv_add, vecProdEquiv_smul, vecProdEquiv_smul]
          rw [← coordJoin_smul, ← coordJoin_smul, ← coordJoin_add, hY, hZ]
        rw [hjoin_eq] at hconc
        simpa [Function.comp_apply, coordSplit_coordJoin, smul_eq_mul] using hconc
      have hsum_ge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_ge
      change -(baseS (a • p₁.1 + b • p₂.1)) ≤ _
      rw [baseS_add, baseS_smul, baseS_smul]
      nlinarith
    have hexp := Real.exp_le_exp.mpr hlog_sum
    rwa [← Real.log_prod fun i _ => (hf3_pos i).ne',
      Real.exp_log (Finset.prod_pos fun i _ => hf3_pos i)] at hexp
  -- Nonempty interior of `epiBody f N j`:
  have hint_prod : (interior (epiBody f N j)).Nonempty := by
    let U : Set (Vec (N * d + 1) × Vec (N * k)) :=
      {p | (N : ℝ) * (-Real.log δ) < baseS p.1 ∧ baseS p.1 < j ∧
        ∀ i : Fin N, coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i) ∈ Metric.ball x₀ r}
    have hU_open : IsOpen U := by
      have h1 : IsOpen {p : Vec (N * d + 1) × Vec (N * k) | (N : ℝ) * (-Real.log δ) < baseS p.1} :=
        isOpen_lt continuous_const ((baseS_continuous N d).comp continuous_fst)
      have h2 : IsOpen {p : Vec (N * d + 1) × Vec (N * k) | baseS p.1 < j} :=
        isOpen_lt ((baseS_continuous N d).comp continuous_fst) continuous_const
      have h3 : IsOpen (⋂ i : Fin N, {p : Vec (N * d + 1) × Vec (N * k) |
          coordJoin (baseY p.1 i) (vecProdEquiv N k p.2 i) ∈ Metric.ball x₀ r}) := by
        refine isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage ?_
        exact (continuous_coordJoin d k).comp
          (((continuous_apply i).comp ((baseY_continuous N d).comp continuous_fst)).prodMk
            ((continuous_apply i).comp ((vecProdEquiv_continuous N k).comp continuous_snd)))
      convert (h1.inter h2).inter h3 using 1
      ext p; simp [U, and_assoc]
    have hU_sub : U ⊆ epiBody f N j := by
      intro p ⟨hs_gt, hs_lt, hball_p⟩
      refine ⟨hs_lt.le, ?_⟩
      have hprod_ge : δ ^ N ≤ ∏ i : Fin N, f (baseY p.1 i, vecProdEquiv N k p.2 i) := by
        calc δ ^ N = ∏ _i : Fin N, δ := by simp
          _ ≤ ∏ i : Fin N, f (baseY p.1 i, vecProdEquiv N k p.2 i) := by
              gcongr with i _
              simpa [Function.comp_apply, coordSplit_coordJoin] using hball _ (hball_p i)
      have hexp_le : Real.exp (-baseS p.1) ≤ δ ^ N := by
        have h1 : -baseS p.1 ≤ (N : ℝ) * Real.log δ := by linarith
        have h2 := Real.exp_le_exp.mpr h1
        rwa [Real.exp_natCast_mul, Real.exp_log hδ] at h2
      exact hexp_le.trans hprod_ge
    let u₀ : Vec (N * d + 1) := (baseEquiv N d).symm
      (fun _ => (coordSplit d k x₀).1, (N : ℝ) * (-Real.log δ) + 1 / 2)
    let v₀ : Vec (N * k) := (vecProdEquiv N k).symm (fun _ => (coordSplit d k x₀).2)
    refine ⟨(u₀, v₀), mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩⟩
    have hbase_u₀ : baseEquiv N d u₀ = (fun _ => (coordSplit d k x₀).1, (N : ℝ) * (-Real.log δ) + 1 / 2) :=
      (baseEquiv N d).apply_symm_apply _
    have hY_u₀ : baseY u₀ = fun _ => (coordSplit d k x₀).1 := congrArg Prod.fst hbase_u₀
    have hS_u₀ : baseS u₀ = (N : ℝ) * (-Real.log δ) + 1 / 2 := congrArg Prod.snd hbase_u₀
    have hZ_v₀ : vecProdEquiv N k v₀ = fun _ => (coordSplit d k x₀).2 :=
      (vecProdEquiv N k).apply_symm_apply _
    refine ⟨by rw [hS_u₀]; linarith, by rw [hS_u₀]; linarith, fun i => ?_⟩
    rw [hY_u₀, hZ_v₀, coordJoin_coordSplit]
    exact Metric.mem_ball_self hr
  -- Pull back compact, convex, nonempty interior along `e`:
  have hpre_eq : coordSplit (N * d + 1) (N * k) ⁻¹' epiBody f N j = e.symm '' epiBody f N j := by
    ext x
    constructor
    · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨p, hp, rfl⟩
      change e (e.symm p) ∈ epiBody f N j
      rwa [e.apply_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpre_eq]; exact hcomp_prod.image e.symm.continuous
  · rw [hpre_eq]
    exact hconv_prod.linear_image (coordSplitLinEquiv (N * d + 1) (N * k)).symm.toLinearMap
  · obtain ⟨p₀, hp₀⟩ := hint_prod
    refine ⟨e.symm p₀, ?_⟩
    rw [hpre_eq, ← e.symm.image_interior]
    exact ⟨p₀, hp₀, rfl⟩

/-- Characterization of the base projection of `epiBody f N j`:
`u ∈ baseProj (epiBody f N j) ↔ baseS u ≤ j ∧ exp (-baseS u) ≤ ∏ i, shadowProfile f (baseY u i)`. -/
theorem mem_baseProj_epiBody_iff {d k : ℕ} {f : Vec d × Vec k → ℝ}
    (hf : LogConcaveDensity (f ∘ coordSplit d k)) {N : ℕ} (j : ℝ) (u : Vec (N * d + 1)) :
    u ∈ baseProj (epiBody f N j) ↔
      baseS u ≤ j ∧ Real.exp (-baseS u) ≤ ∏ i : Fin N, shadowProfile f (baseY u i) := by
  obtain ⟨_, _, hmax⟩ := hf.mode
  have hf_nn : ∀ p : Vec d × Vec k, 0 ≤ f p := fun ⟨y, z⟩ => by
    simpa [Function.comp_apply, coordSplit_coordJoin] using hf.nonneg (coordJoin y z)
  have hf_le_shad : ∀ y z, f (y, z) ≤ shadowProfile f y := fun y z => by
    have hbdd : BddAbove (Set.range fun z' : Vec k => f (y, z')) :=
      ⟨_, Set.forall_mem_range.mpr fun z' => by
        simpa [Function.comp_apply, coordSplit_coordJoin] using hmax (coordJoin y z')⟩
    exact le_ciSup hbdd z
  constructor
  · rintro ⟨⟨u', v⟩, ⟨hs, hexp⟩, rfl⟩
    refine ⟨hs, hexp.trans ?_⟩
    gcongr with i _
    · exact fun i _ => hf_nn _
    · exact hf_le_shad _ _
  · rintro ⟨hs, hexp⟩
    have hshad_pos : ∀ i : Fin N, 0 < shadowProfile f (baseY u i) := fun i => by
      by_contra hle
      have hshad_nn : 0 ≤ shadowProfile f (baseY u i) := (hf_nn (baseY u i, 0)).trans (hf_le_shad _ 0)
      have h0 : shadowProfile f (baseY u i) = 0 := le_antisymm (not_lt.mp hle) hshad_nn
      have hp0 : (∏ m : Fin N, shadowProfile f (baseY u m)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith [Real.exp_pos (-baseS u)]
    have hex : ∀ i : Fin N, ∃ z : Vec k, f (baseY u i, z) = shadowProfile f (baseY u i) :=
      fun i => exists_shadowProfile_attained hf (hshad_pos i)
    choose z hz using hex
    refine ⟨(u, (vecProdEquiv N k).symm z), ⟨hs, ?_⟩, rfl⟩
    have hv : vecProdEquiv N k ((vecProdEquiv N k).symm z) = z := (vecProdEquiv N k).apply_symm_apply z
    rw [hv]
    simpa only [hz] using hexp

/-- Unnormalized base integral `Z_{N, j} = ∫_{u ∈ baseProj (epiBody f N j)} exp(-baseS u)`
equals `∫ y : Fin N → Vec d, max 0 ((∏ i, shadowProfile f (y i)) - exp(-j))`, and tends to `R^N`. -/
theorem epi_base_integral_eq_and_tendsto {d k : ℕ} {f : Vec d × Vec k → ℝ}
    (hf : LogConcaveDensity (f ∘ coordSplit d k)) {N : ℕ} (_hN : 1 ≤ N) :
    (∀ j : ℝ,
      (∫ u : Vec (N * d + 1),
          (baseProj (epiBody f N j)).indicator (fun u => Real.exp (-baseS u)) u) =
        ∫ y : Fin N → Vec d, max 0 ((∏ i : Fin N, shadowProfile f (y i)) - Real.exp (-j))) ∧
    Tendsto (fun j : ℕ =>
      ∫ u : Vec (N * d + 1),
        (baseProj (epiBody f N (j : ℝ))).indicator (fun u => Real.exp (-baseS u)) u)
      atTop (𝓝 ((shadowIntegral f) ^ N)) := by
  classical
  have hshad_nn : ∀ y : Vec d, 0 ≤ shadowProfile f y := fun y => by
    obtain ⟨_, _, hmax⟩ := hf.mode
    have hbdd : BddAbove (Set.range fun z : Vec k => f (y, z)) :=
      ⟨_, Set.forall_mem_range.mpr fun z => by
        simpa [Function.comp_apply, coordSplit_coordJoin] using hmax (coordJoin y z)⟩
    have h0 : 0 ≤ f (y, 0) := by
      simpa [Function.comp_apply, coordSplit_coordJoin] using hf.nonneg (coordJoin y 0)
    exact h0.trans (le_ciSup hbdd 0)
  have hshad_int : Integrable (shadowProfile f) volume := integrable_shadowProfile hf
  have hprod_int : Integrable (fun y : Fin N → Vec d => ∏ i : Fin N, shadowProfile f (y i)) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin N) => shadowProfile f) (fun _ => hshad_int)
  have heq : ∀ j : ℝ,
      (∫ u : Vec (N * d + 1),
          (baseProj (epiBody f N j)).indicator (fun u => Real.exp (-baseS u)) u) =
        ∫ y : Fin N → Vec d, max 0 ((∏ i : Fin N, shadowProfile f (y i)) - Real.exp (-j)) := by
    intro j
    let g : (Fin N → Vec d) × ℝ → ℝ := fun q =>
      if q.2 ≤ j ∧ Real.exp (-q.2) ≤ ∏ i : Fin N, shadowProfile f (q.1 i) then Real.exp (-q.2) else 0
    have hcomp : (fun u : Vec (N * d + 1) =>
        (baseProj (epiBody f N j)).indicator (fun u => Real.exp (-baseS u)) u) =
        fun u => g (baseEquiv N d u) := by
      funext u
      change _ = if baseS u ≤ j ∧ Real.exp (-baseS u) ≤ ∏ i : Fin N, shadowProfile f (baseY u i) then
        Real.exp (-baseS u) else 0
      have hiff := mem_baseProj_epiBody_iff hf j u
      by_cases hu : u ∈ baseProj (epiBody f N j)
      · rw [Set.indicator_of_mem hu, ite_eq_left_iff.mpr (fun h => absurd (hiff.mp hu) h)]
      · rw [Set.indicator_of_notMem hu, ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h) hu)]
    rw [hcomp, (baseEquiv_preserving N d).integral_comp (baseEquiv N d).measurableEmbedding g]
    -- Show `g` is integrable on `(Fin N → Vec d) × ℝ`:
    have hg_meas : Measurable g := by
      have hm_prod : Measurable (fun q : (Fin N → Vec d) × ℝ =>
          ∏ i : Fin N, shadowProfile f (q.1 i)) :=
        Finset.measurable_prod _ fun i _ =>
          (shadowProfile_upperSemicontinuous hf).measurable.comp
            ((measurable_pi_apply i).comp measurable_fst)
      exact (measurable_snd.neg.exp).ite
        ((measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_le (measurable_snd.neg.exp) hm_prod))
        measurable_const
    have hg_int : Integrable g (volume.prod volume) := by
      rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
      have hinner_int : ∀ y : Fin N → Vec d, Integrable (fun s => g (y, s)) volume := fun y => by
        have hle_j : IntegrableOn (fun s : ℝ => Real.exp (-s))
            (Set.Icc (-Real.log (max (∏ i, shadowProfile f (y i)) 1)) j) volume :=
          (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_compact isCompact_Icc
        refine (hle_j.integrable_indicator measurableSet_Icc).mono'
          (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (.of_forall fun s => ?_)
        dsimp [g]
        by_cases hcond : s ≤ j ∧ Real.exp (-s) ≤ ∏ i : Fin N, shadowProfile f (y i)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), abs_of_pos (Real.exp_pos _)]
          have hmem : s ∈ Set.Icc (-Real.log (max (∏ i, shadowProfile f (y i)) 1)) j := by
            refine ⟨?_, hcond.1⟩
            have hle_max : Real.exp (-s) ≤ max (∏ i : Fin N, shadowProfile f (y i)) 1 :=
              hcond.2.trans (le_max_left _ _)
            have hlog := Real.log_le_log (Real.exp_pos _) hle_max
            rw [Real.log_exp] at hlog; linarith
          rw [Set.indicator_of_mem hmem]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond), abs_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) s
      refine ⟨.of_forall hinner_int, ?_⟩
      refine hprod_int.mono' ?_ (.of_forall fun y => ?_)
      · exact (((measurable_const (a := (0 : ℝ))).max (
          (Finset.measurable_prod Finset.univ fun i _ => (shadowProfile_upperSemicontinuous hf).measurable.comp
            (measurable_pi_apply i)).sub (measurable_const (a := Real.exp (-j))))).aestronglyMeasurable).congr
          (.of_forall fun y => by
            dsimp only
            have hnorm_eq : (∫ s, ‖g (y, s)‖) = ∫ s, g (y, s) :=
              integral_congr_ae (.of_forall fun s =>
                Real.norm_of_nonneg (by dsimp [g]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]))
            rw [hnorm_eq, integral_exp_trunc _ j (Finset.prod_nonneg fun i _ => hshad_nn _)]
            rfl)
      · have hnorm_eq : (∫ s, ‖g (y, s)‖) = ∫ s, g (y, s) :=
          integral_congr_ae (.of_forall fun s =>
            Real.norm_of_nonneg (by dsimp [g]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_eq,
          integral_exp_trunc _ j (Finset.prod_nonneg fun i _ => hshad_nn _)]
        exact max_le (Finset.prod_nonneg fun i _ => hshad_nn _) (by linarith [Real.exp_pos (-j)])
    rw [integral_prod _ hg_int]
    congr 1; funext y
    exact integral_exp_trunc _ j (Finset.prod_nonneg fun i _ => hshad_nn _)
  refine ⟨heq, ?_⟩
  simp_rw [heq]
  have hprod_val : (∫ y : Fin N → Vec d, ∏ i : Fin N, shadowProfile f (y i)) =
      (shadowIntegral f) ^ N := by
    change (∫ y : Fin N → Vec d, ∏ i : Fin N, shadowProfile f (y i) ∂Measure.pi fun _ => volume) = _
    rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin N) => shadowProfile f)]
    simp [shadowIntegral]
  rw [← hprod_val]
  refine tendsto_integral_of_dominated_convergence
    (fun y : Fin N → Vec d => ∏ i : Fin N, shadowProfile f (y i)) ?_ hprod_int ?_ ?_
  · intro j
    exact (measurable_const.max
      ((Finset.measurable_prod _ fun i _ => (shadowProfile_upperSemicontinuous hf).measurable.comp
        (measurable_pi_apply i)).sub measurable_const)).aestronglyMeasurable
  · intro j
    refine .of_forall fun y => ?_
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (Finset.prod_nonneg fun i _ => hshad_nn _) (by linarith [Real.exp_pos (-(j : ℝ))])
  · refine .of_forall fun y => ?_
    have hexp0 : Tendsto (fun j : ℕ => Real.exp (-(j : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun j : ℕ => (∏ i : Fin N, shadowProfile f (y i)) - Real.exp (-(j : ℝ)))
        atTop (𝓝 ((∏ i : Fin N, shadowProfile f (y i)) - 0)) := tendsto_const_nhds.sub hexp0
    have hmax := ((continuous_const (y := (0 : ℝ))).max continuous_id).continuousAt.tendsto.comp hsub
    simpa only [Function.comp_def, id_eq, sub_zero, max_eq_right (Finset.prod_nonneg fun i _ => hshad_nn _)] using hmax

/-- The limit joint density `p_N` on `Vec (N * d + 1) × Vec (N * k)`:
`p_N(u, v) = if exp(-baseS u) ≤ ∏ i, f(baseY u i, vecProdEquiv N k v i) then exp(-baseS u) else 0`. -/
def epiLimitDensity {d k : ℕ} (f : Vec d × Vec k → ℝ) (N : ℕ)
    (p : Vec (N * d + 1) × Vec (N * k)) : ℝ :=
  if Real.exp (-baseS p.1) ≤ ∏ i : Fin N, f (baseY p.1 i, vecProdEquiv N k p.2 i) then
    Real.exp (-baseS p.1)
  else 0

/-- Complete measure-preserving equivalence for the `N`-copy epigraph space:
`(Vec (N * d + 1) × Vec (N * k)) ≃ᵐ (Fin N → Vec d × Vec k) × ℝ`. -/
def epiSpaceEquiv (N d k : ℕ) :
    Vec (N * d + 1) × Vec (N * k) ≃ᵐ (Fin N → Vec d × Vec k) × ℝ where
  toFun p := (fun i => (baseY p.1 i, vecProdEquiv N k p.2 i), baseS p.1)
  invFun q := ((baseEquiv N d).symm (fun i => (q.1 i).1, q.2),
    (vecProdEquiv N k).symm (fun i => (q.1 i).2))
  left_inv p := by
    ext : 1
    · dsimp [baseY, baseS]; exact (baseEquiv N d).symm_apply_apply p.1
    · exact (vecProdEquiv N k).symm_apply_apply p.2
  right_inv q := by
    ext : 1
    · funext i; ext : 1
      · change (baseEquiv N d ((baseEquiv N d).symm (fun i => (q.1 i).1, q.2))).1 i = (q.1 i).1
        rw [(baseEquiv N d).apply_symm_apply]
      · change vecProdEquiv N k ((vecProdEquiv N k).symm (fun i => (q.1 i).2)) i = (q.1 i).2
        rw [(vecProdEquiv N k).apply_symm_apply]
    · change (baseEquiv N d ((baseEquiv N d).symm (fun i => (q.1 i).1, q.2))).2 = q.2
      rw [(baseEquiv N d).apply_symm_apply]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i =>
      (((measurable_pi_apply i).comp (baseY_continuous N d).measurable).comp measurable_fst).prodMk
        (((measurable_pi_apply i).comp (vecProdEquiv N k).measurable).comp measurable_snd)).prodMk
      ((baseS_continuous N d).measurable.comp measurable_fst)
  measurable_invFun :=
    ((baseEquiv N d).symm.measurable.comp
      ((measurable_pi_iff.mpr fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        measurable_snd)).prodMk
      ((vecProdEquiv N k).symm.measurable.comp
        (measurable_pi_iff.mpr fun i => measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))

theorem epiSpaceEquiv_preserving (N d k : ℕ) :
    MeasurePreserving (epiSpaceEquiv N d k) (volume.prod volume) (volume.prod volume) := by
  -- Compose `baseEquiv × vecProdEquiv`, swap `(y, s, z) ↦ ((y, z), s)`, and zip `(Fin N → Vec d) × (Fin N → Vec k) ≃ (Fin N → Vec d × Vec k)`:
  let e1 : Vec (N * d + 1) × Vec (N * k) ≃ᵐ ((Fin N → Vec d) × ℝ) × (Fin N → Vec k) :=
    (baseEquiv N d).prodCongr (vecProdEquiv N k)
  let e2 : ((Fin N → Vec d) × ℝ) × (Fin N → Vec k) ≃ᵐ ((Fin N → Vec d) × (Fin N → Vec k)) × ℝ :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
      measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst) }
  let e3 : (Fin N → Vec d) × (Fin N → Vec k) ≃ᵐ (Fin N → Vec d × Vec k) :=
    (MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Vec k) (Fin N)).symm
  have hmp1 : MeasurePreserving e1 (volume.prod volume) ((volume.prod volume).prod volume) :=
    (baseEquiv_preserving N d).prod (vecProdEquiv_preserving N k)
  have hmp2 : MeasurePreserving e2 ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) := by
    have ha := MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Fin N → Vec d))
      (volume : Measure ℝ) (volume : Measure (Fin N → Vec k))
    have hb := (MeasurePreserving.id (volume : Measure (Fin N → Vec d))).prod
      (MeasureTheory.Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Fin N → Vec k))))
    have hc := (MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Fin N → Vec d))
      (volume : Measure (Fin N → Vec k)) (volume : Measure ℝ)).symm
    exact (hc.comp hb).comp ha
  have hmp3 : MeasurePreserving e3 (volume.prod volume) volume := by
    -- Induction on `N` using `volume_preserving_piFinSuccAbove`:
    have hgen : ∀ n : ℕ, MeasurePreserving
        ((MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Vec k) (Fin n)).symm)
        (volume.prod volume) volume := by
      intro n
      induction n with
      | zero =>
        refine ⟨(MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Vec k) (Fin 0)).symm.measurable, ?_⟩
        refine Measure.ext fun A hA => ?_
        rw [Measure.map_apply (MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Vec k) (Fin 0)).symm.measurable hA]
        by_cases hne : A.Nonempty
        · have hAu : A = Set.univ := Set.eq_univ_of_forall fun x => by
            obtain ⟨a, ha⟩ := hne; rwa [Subsingleton.elim x a]
          rw [hAu, Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod]
          have h1 : (volume : Measure (Fin 0 → Vec d)) Set.univ = 1 := by
            rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp
          have h2 : (volume : Measure (Fin 0 → Vec k)) Set.univ = 1 := by
            rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp
          have h3 : (volume : Measure (Fin 0 → Vec d × Vec k)) Set.univ = 1 := by
            rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp
          rw [h1, h2, h3, mul_one]
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.preimage_empty, measure_empty, measure_empty]
      | succ n ih =>
        let splitD := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Vec d) 0
        let splitK := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Vec k) 0
        let splitDK := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Vec d × Vec k) 0
        let r1 : (Vec d × (Fin n → Vec d)) × (Vec k × (Fin n → Vec k)) ≃ᵐ
            Vec d × ((Fin n → Vec d) × (Vec k × (Fin n → Vec k))) :=
          MeasurableEquiv.prodAssoc
        let r2 : Vec d × ((Fin n → Vec d) × (Vec k × (Fin n → Vec k))) ≃ᵐ
            Vec d × (((Fin n → Vec d) × Vec k) × (Fin n → Vec k)) :=
          (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm
        let r3 : Vec d × (((Fin n → Vec d) × Vec k) × (Fin n → Vec k)) ≃ᵐ
            Vec d × ((Vec k × (Fin n → Vec d)) × (Fin n → Vec k)) :=
          (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _))
        let r4 : Vec d × ((Vec k × (Fin n → Vec d)) × (Fin n → Vec k)) ≃ᵐ
            Vec d × (Vec k × ((Fin n → Vec d) × (Fin n → Vec k))) :=
          (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc
        let r5 : Vec d × (Vec k × ((Fin n → Vec d) × (Fin n → Vec k))) ≃ᵐ
            (Vec d × Vec k) × ((Fin n → Vec d) × (Fin n → Vec k)) :=
          MeasurableEquiv.prodAssoc.symm
        let reshuf : (Vec d × (Fin n → Vec d)) × (Vec k × (Fin n → Vec k)) ≃ᵐ
            (Vec d × Vec k) × ((Fin n → Vec d) × (Fin n → Vec k)) :=
          r1.trans (r2.trans (r3.trans (r4.trans r5)))
        have hreshuf : MeasurePreserving reshuf
            ((volume.prod volume).prod (volume.prod volume))
            ((volume.prod volume).prod (volume.prod volume)) := by
          have hr1 : MeasurePreserving r1 ((volume.prod volume).prod (volume.prod volume))
              (volume.prod (volume.prod (volume.prod volume))) :=
            MeasureTheory.measurePreserving_prodAssoc _ _ _
          have hr2 : MeasurePreserving r2 (volume.prod (volume.prod (volume.prod volume)))
              (volume.prod ((volume.prod volume).prod volume)) :=
            (MeasurePreserving.id _).prod (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm
          have hr3 : MeasurePreserving r3 (volume.prod ((volume.prod volume).prod volume))
              (volume.prod ((volume.prod volume).prod volume)) :=
            (MeasurePreserving.id _).prod
              ((MeasureTheory.Measure.measurePreserving_swap).prod (MeasurePreserving.id _))
          have hr4 : MeasurePreserving r4 (volume.prod ((volume.prod volume).prod volume))
              (volume.prod (volume.prod (volume.prod volume))) :=
            (MeasurePreserving.id _).prod (MeasureTheory.measurePreserving_prodAssoc _ _ _)
          have hr5 : MeasurePreserving r5 (volume.prod (volume.prod (volume.prod volume)))
              ((volume.prod volume).prod (volume.prod volume)) :=
            (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm
          exact (((hr5.comp hr4).comp hr3).comp hr2).comp hr1
        have hstep :=
          (((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Vec d × Vec k) 0).symm).comp
            (((MeasurePreserving.id (volume : Measure (Vec d × Vec k))).prod ih).comp
              (hreshuf.comp
                ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Vec d) 0).prod
                 (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Vec k) 0)))))
        have hreshuf_apply : ∀ (a : Vec d) (b : Fin n → Vec d) (c : Vec k) (e : Fin n → Vec k),
            reshuf ((a, b), (c, e)) = ((a, c), (b, e)) := fun _ _ _ _ => rfl
        have hfun : (⇑splitDK.symm ∘ Prod.map id ⇑(MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Vec k) (Fin n)).symm ∘
            ⇑reshuf ∘ Prod.map ⇑splitD ⇑splitK) =
            ⇑(MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Vec k) (Fin (n + 1))).symm := by
          funext ⟨y, z⟩
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [splitD, splitK, splitDK, hreshuf_apply, MeasurableEquiv.arrowProdEquivProdArrow]
          · simp [splitD, splitK, splitDK, hreshuf_apply, MeasurableEquiv.arrowProdEquivProdArrow, Fin.tail]
        rwa [← hfun]
    exact hgen N
  have hcomp : epiSpaceEquiv N d k = (e1.trans e2).trans (e3.prodCongr (MeasurableEquiv.refl ℝ)) := by
    ext : 1; rfl
  rw [hcomp]
  exact ((hmp3.prod (MeasurePreserving.id volume)).comp hmp2).comp hmp1

private theorem continuous_matrix_det {m : ℕ} :
    Continuous (Matrix.det : Matrix (Fin m) (Fin m) ℝ → ℝ) := by
  have h : (Matrix.det : Matrix (Fin m) (Fin m) ℝ → ℝ) =
      fun M => ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i := by
    funext M; exact Matrix.det_apply M
  rw [h]
  have hsum : ∀ (s : Finset (Equiv.Perm (Fin m))),
      Continuous (fun M : Matrix (Fin m) (Fin m) ℝ =>
        ∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i) := fun s => by
    classical
    refine Finset.induction_on s ?_ (fun a s ha ih => ?_)
    · simp only [Finset.sum_empty]; exact continuous_const
    · simp_rw [Finset.sum_insert ha]
      have hprod : ∀ (t : Finset (Fin m)),
          Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => ∏ i ∈ t, M (a i) i) := fun t => by
        refine Finset.induction_on t ?_ (fun b t hb iht => ?_)
        · simp only [Finset.prod_empty]; exact continuous_const
        · simp_rw [Finset.prod_insert hb]
          have hM : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => M (a b) b) :=
            (continuous_apply b).comp
              (show Continuous (fun M : Fin m → Fin m → ℝ => M (a b)) from continuous_apply (a b))
          exact hM.mul iht
      exact (Continuous.const_smul (hprod Finset.univ) _).add ih
  exact hsum Finset.univ

private theorem submatrix_inv_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℝ) (hdet : M.det ≠ 0) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [Equiv.sum_comp e (fun b => M (e i) b * M⁻¹ b (e j))]
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have hij := congrFun (congrFun hmul (e i)) (e j)
  simpa only [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hij

/-- Continuous version of `Matrix.inv` at an invertible matrix: if `A_j → A` and `A.det ≠ 0`,
then `A_j⁻¹ → A⁻¹`. -/
theorem tendsto_matrix_inv {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ}
    (hA : Tendsto A atTop (𝓝 A₀)) (hdet : A₀.det ≠ 0) :
    Tendsto (fun j => (A j)⁻¹) atTop (𝓝 A₀⁻¹) := by
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin m) (Fin m) ℝ → ℝ) :=
    continuous_matrix_det
  have hadj_cont : Continuous (Matrix.adjugate : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) := by
    change Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => fun i j => M.adjugate i j)
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    simp_rw [Matrix.adjugate_apply]
    refine hdet_cont.comp ?_
    change Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => fun r c => (M.updateRow j (Pi.single i 1)) r c)
    rw [continuous_pi_iff]; intro r
    rw [continuous_pi_iff]; intro c
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne hr]
      exact (continuous_apply c).comp (continuous_apply r)
  have hinv_eq : ∀ M : Matrix (Fin m) (Fin m) ℝ, M⁻¹ = (M.det)⁻¹ • M.adjugate := fun M => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp_rw [hinv_eq]
  have hdet_t : Tendsto (fun j => (A j).det) atTop (𝓝 A₀.det) :=
    hdet_cont.continuousAt.tendsto.comp hA
  have hadj_t : Tendsto (fun j => (A j).adjugate) atTop (𝓝 A₀.adjugate) :=
    hadj_cont.continuousAt.tendsto.comp hA
  exact (hdet_t.inv₀ hdet).smul hadj_t

/-- Explicit Schur complement lower bound and convergence for the `N`-copy truncated epigraph
bodies of an isotropic log-concave density `f`. -/
theorem epi_limit_schur_bound {d k : ℕ} (hk : 1 ≤ k) {f : Vec d × Vec k → ℝ}
    (hf : IsotropicLogConcave (f ∘ coordSplit d k)) {N : ℕ} (hN : 1 ≤ N) :
    let V : Vec d × Vec k → ℝ := fun x => if 0 < f x then -Real.log (f x) else 0
    let μV : ℝ := ∫ x : Vec d × Vec k, V x * f x ∂volume.prod volume
    let σVsq : ℝ := ∫ x : Vec d × Vec k, (V x - μV) ^ 2 * f x ∂volume.prod volume
    0 ≤ σVsq ∧
    ∀ {C₄ : ℝ}, 0 < C₄ →
      (∀ (d' k' : ℕ), 1 ≤ k' →
        ∀ (K : Set (Vec d' × Vec k')), IsConvexBody (coordSplit d' k' ⁻¹' K) →
        ∀ (b : Vec d') (Z_B : ℝ) (pB : Vec d' → ℝ),
          IsBaseTilt (baseProj K) b Z_B pB →
          let M₁ := fiberMoment K pB 1
          let p := fiberJointDensity K pB M₁
          let Sig := schurResidualCov p
          (Sig.det) ^ ((1 : ℝ) / (2 * (k' : ℝ))) ≤
            C₄ * Real.sqrt (((d' + k' : ℕ) : ℝ) / (k' : ℝ)) * M₁ ^ ((1 : ℝ) / (k' : ℝ))) →
      (1 / (1 + (N : ℝ) * σVsq)) ^ ((1 : ℝ) / (2 * ((N * k : ℕ) : ℝ))) ≤
        C₄ * Real.sqrt ((((N * d + 1) + (N * k) : ℕ) : ℝ) / ((N * k : ℕ) : ℝ)) *
          (shadowIntegral f) ^ (-(1 : ℝ) / (k : ℝ)) := by
  intro V μV σVsq
  classical
  have hf_law_split : LogConcaveEntropy278.Law volume (f ∘ coordSplit d k) := hf.logLaw.law
  have hf_law : LogConcaveEntropy278.Law (volume.prod volume) f :=
    (LogConcaveEntropy278.law_split_iff f).mp hf_law_split
  have hf_mom : LogConcaveEntropy278.JointMoments f :=
    LogConcaveEntropy278.jointMoments_iff.mpr hf.logLaw.moments
  have hσ_nn : 0 ≤ σVsq :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hf_law.nonneg x)
  refine ⟨hσ_nn, fun {C₄} hC₄ hthm41 => ?_⟩
  -- Key integrability facts for `f`:
  have hf_meas : Measurable f := by
    have h1 : Measurable ((f ∘ coordSplit d k) ∘ fun p : Vec d × Vec k => coordJoin p.1 p.2) :=
      hf.logLaw.upper.measurable.comp (continuous_coordJoin d k).measurable
    have heq : ((f ∘ coordSplit d k) ∘ fun p : Vec d × Vec k => coordJoin p.1 p.2) = f := by
      funext ⟨y, z⟩; simp [coordSplit_coordJoin]
    rwa [heq] at h1
  have hV_meas : Measurable V :=
    (hf_meas.log.neg).ite (measurableSet_lt measurable_const hf_meas) measurable_const
  have hVsq_int : Integrable (fun x : Vec d × Vec k => V x ^ 2 * f x) (volume.prod volume) := by
    rw [← LogConcaveEntropy278.integrable_split_iff]
    refine (integrable_log_sq_mul hf.logLaw).congr (.of_forall fun x => ?_)
    change (Real.log ((f ∘ coordSplit d k) x)) ^ 2 * (f ∘ coordSplit d k) x =
      V (coordSplit d k x) ^ 2 * (f ∘ coordSplit d k) x
    dsimp only [V]
    rcases (hf.logLaw.nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hpos' : 0 < f (coordSplit d k x) := hpos
      rw [ite_eq_left_iff.mpr (fun h => absurd hpos' h), neg_sq]
      rfl
  have hV_int : Integrable (fun x : Vec d × Vec k => V x * f x) (volume.prod volume) := by
    refine (hVsq_int.add hf_law.integrable).mono'
      (hV_meas.mul hf_meas).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_law.nonneg x)]
    have h1 : |V x| ≤ V x ^ 2 + 1 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (|V x| - 1)]
    have := mul_le_mul_of_nonneg_right h1 (hf_law.nonneg x)
    simpa only [add_mul, one_mul, Pi.add_apply] using this
  have hY_sq_int : ∀ a : Fin d, Integrable (fun x : Vec d × Vec k => x.1 a ^ 2 * f x) (volume.prod volume) :=
    fun a => hf_mom (.inl a)
  have hZ_sq_int : ∀ b : Fin k, Integrable (fun x : Vec d × Vec k => x.2 b ^ 2 * f x) (volume.prod volume) :=
    fun b => hf_mom (.inr b)
  have hY_int : ∀ a : Fin d, Integrable (fun x : Vec d × Vec k => x.1 a * f x) (volume.prod volume) := fun a => by
    refine ((hY_sq_int a).add hf_law.integrable).mono'
      (((measurable_pi_apply a).comp measurable_fst).mul hf_meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_law.nonneg x)]
    have h1 : |x.1 a| ≤ x.1 a ^ 2 + 1 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x.1 a| - 1)]
    simpa only [add_mul, one_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right h1 (hf_law.nonneg x)
  have hZ_int : ∀ b : Fin k, Integrable (fun x : Vec d × Vec k => x.2 b * f x) (volume.prod volume) := fun b => by
    refine ((hZ_sq_int b).add hf_law.integrable).mono'
      (((measurable_pi_apply b).comp measurable_snd).mul hf_meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_law.nonneg x)]
    have h1 : |x.2 b| ≤ x.2 b ^ 2 + 1 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x.2 b| - 1)]
    simpa only [add_mul, one_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right h1 (hf_law.nonneg x)
  have hYV_int : ∀ a : Fin d, Integrable (fun x : Vec d × Vec k => x.1 a * V x * f x) (volume.prod volume) := fun a => by
    refine ((hY_sq_int a).add hVsq_int).mono'
      ((((measurable_pi_apply a).comp measurable_fst).mul hV_meas).mul hf_meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_law.nonneg x)]
    have h1 : |x.1 a| * |V x| ≤ x.1 a ^ 2 + V x ^ 2 := by
      rw [← sq_abs (x.1 a), ← sq_abs (V x)]; nlinarith [sq_nonneg (|x.1 a| - |V x|)]
    simpa only [add_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right h1 (hf_law.nonneg x)
  have hZV_int : ∀ b : Fin k, Integrable (fun x : Vec d × Vec k => x.2 b * V x * f x) (volume.prod volume) := fun b => by
    refine ((hZ_sq_int b).add hVsq_int).mono'
      ((((measurable_pi_apply b).comp measurable_snd).mul hV_meas).mul hf_meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_law.nonneg x)]
    have h1 : |x.2 b| * |V x| ≤ x.2 b ^ 2 + V x ^ 2 := by
      rw [← sq_abs (x.2 b), ← sq_abs (V x)]; nlinarith [sq_nonneg (|x.2 b| - |V x|)]
    simpa only [add_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right h1 (hf_law.nonneg x)
  have hYY_int : ∀ a b : Fin d, Integrable (fun x : Vec d × Vec k => x.1 a * x.1 b * f x) (volume.prod volume) := fun a b => by
    refine ((hY_sq_int a).add (hY_sq_int b)).mono'
      ((((measurable_pi_apply a).comp measurable_fst).mul ((measurable_pi_apply b).comp measurable_fst)).mul hf_meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_law.nonneg x)]
    have h1 : |x.1 a| * |x.1 b| ≤ x.1 a ^ 2 + x.1 b ^ 2 := by
      rw [← sq_abs (x.1 a), ← sq_abs (x.1 b)]; nlinarith [sq_nonneg (|x.1 a| - |x.1 b|)]
    simpa only [add_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right h1 (hf_law.nonneg x)
  have hZZ_int : ∀ a b : Fin k, Integrable (fun x : Vec d × Vec k => x.2 a * x.2 b * f x) (volume.prod volume) := fun a b => by
    refine ((hZ_sq_int a).add (hZ_sq_int b)).mono'
      ((((measurable_pi_apply a).comp measurable_snd).mul ((measurable_pi_apply b).comp measurable_snd)).mul hf_meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_law.nonneg x)]
    have h1 : |x.2 a| * |x.2 b| ≤ x.2 a ^ 2 + x.2 b ^ 2 := by
      rw [← sq_abs (x.2 a), ← sq_abs (x.2 b)]; nlinarith [sq_nonneg (|x.2 a| - |x.2 b|)]
    simpa only [add_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right h1 (hf_law.nonneg x)
  have hYZ_int : ∀ (a : Fin d) (b : Fin k), Integrable (fun x : Vec d × Vec k => x.1 a * x.2 b * f x) (volume.prod volume) := fun a b => by
    refine ((hY_sq_int a).add (hZ_sq_int b)).mono'
      ((((measurable_pi_apply a).comp measurable_fst).mul ((measurable_pi_apply b).comp measurable_snd)).mul hf_meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_law.nonneg x)]
    have h1 : |x.1 a| * |x.2 b| ≤ x.1 a ^ 2 + x.2 b ^ 2 := by
      rw [← sq_abs (x.1 a), ← sq_abs (x.2 b)]; nlinarith [sq_nonneg (|x.1 a| - |x.2 b|)]
    simpa only [add_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right h1 (hf_law.nonneg x)
  -- Isotropy moments of `f` on `Vec d × Vec k`:
  have hmean_f : LogConcaveEntropy278.jointMean f = 0 := by
    have h1 := LogConcaveEntropy278.mean_split (p := f)
    change (LogConcaveEntropy278.Affine.mean (f ∘ coordSplit d k)) ∘ finSumFinEquiv = _ at h1
    rw [hf.centered] at h1
    rw [← h1]; rfl
  have hcov_f : LogConcaveEntropy278.jointCov f = 1 := by
    have h1 := LogConcaveEntropy278.cov_split (p := f)
    change (LogConcaveEntropy278.Affine.cov (f ∘ coordSplit d k)).submatrix finSumFinEquiv finSumFinEquiv = _ at h1
    rw [hf.normalized] at h1
    rw [← h1]
    ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
  have hf_meanY : ∀ a : Fin d, (∫ x : Vec d × Vec k, x.1 a * f x ∂volume.prod volume) = 0 := fun a => by
    simpa [LogConcaveEntropy278.jointMean] using congrFun hmean_f (.inl a)
  have hf_meanZ : ∀ b : Fin k, (∫ x : Vec d × Vec k, x.2 b * f x ∂volume.prod volume) = 0 := fun b => by
    simpa [LogConcaveEntropy278.jointMean] using congrFun hmean_f (.inr b)
  have hf_covYY : ∀ a b : Fin d, (∫ x : Vec d × Vec k, x.1 a * x.1 b * f x ∂volume.prod volume) =
      (1 : Matrix (Fin d) (Fin d) ℝ) a b := fun a b => by
    have h := congrFun (congrFun hcov_f (.inl a)) (.inl b)
    simpa [LogConcaveEntropy278.jointCov, hmean_f, Matrix.one_apply] using h
  have hf_covZZ : ∀ a b : Fin k, (∫ x : Vec d × Vec k, x.2 a * x.2 b * f x ∂volume.prod volume) =
      (1 : Matrix (Fin k) (Fin k) ℝ) a b := fun a b => by
    have h := congrFun (congrFun hcov_f (.inr a)) (.inr b)
    simpa [LogConcaveEntropy278.jointCov, hmean_f, Matrix.one_apply] using h
  have hf_covYZ : ∀ (a : Fin d) (b : Fin k), (∫ x : Vec d × Vec k, x.1 a * x.2 b * f x ∂volume.prod volume) = 0 :=
    fun a b => by
      have h := congrFun (congrFun hcov_f (.inl a)) (.inr b)
      simpa [LogConcaveEntropy278.jointCov, hmean_f, Matrix.one_apply] using h
  -- Define `a_Y, a_Z` and prove `‖a_Y‖² + ‖a_Z‖² ≤ σVsq`:
  let aY : Vec d := fun a => ∫ x : Vec d × Vec k, x.1 a * V x * f x ∂volume.prod volume
  let aZ : Vec k := fun b => ∫ x : Vec d × Vec k, x.2 b * V x * f x ∂volume.prod volume
  have hnorm_a_le : euclidNormSq aY + euclidNormSq aZ ≤ σVsq := by
    have h0 : 0 ≤ ∫ x : Vec d × Vec k, ((V x - μV) - dot aY x.1 - dot aZ x.2) ^ 2 * f x ∂volume.prod volume :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hf_law.nonneg x)
    -- Expand `((V - μV) - (dot aY x.1 + dot aZ x.2))^2 * f`:
    have hV_cent_int : Integrable (fun x : Vec d × Vec k => (V x - μV) ^ 2 * f x) (volume.prod volume) := by
      have heq : (fun x : Vec d × Vec k => (V x - μV) ^ 2 * f x) =
          fun x => (V x ^ 2 * f x - (2 * μV) * (V x * f x)) + μV ^ 2 * f x := by funext x; ring
      rw [heq]
      exact (hVsq_int.sub (hV_int.const_mul _)).add (hf_law.integrable.const_mul _)
    have hdotY_sq_int : Integrable (fun x : Vec d × Vec k => (dot aY x.1) ^ 2 * f x) (volume.prod volume) := by
      have heq : (fun x : Vec d × Vec k => (dot aY x.1) ^ 2 * f x) =
          fun x => ∑ a : Fin d, ∑ b : Fin d, (aY a * aY b) * (x.1 a * x.1 b * f x) := by
        funext x; simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hYY_int a b).const_mul _
    have hdotZ_sq_int : Integrable (fun x : Vec d × Vec k => (dot aZ x.2) ^ 2 * f x) (volume.prod volume) := by
      have heq : (fun x : Vec d × Vec k => (dot aZ x.2) ^ 2 * f x) =
          fun x => ∑ a : Fin k, ∑ b : Fin k, (aZ a * aZ b) * (x.2 a * x.2 b * f x) := by
        funext x; simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hZZ_int a b).const_mul _
    have hdotYZ_int : Integrable (fun x : Vec d × Vec k => dot aY x.1 * dot aZ x.2 * f x) (volume.prod volume) := by
      have heq : (fun x : Vec d × Vec k => dot aY x.1 * dot aZ x.2 * f x) =
          fun x => ∑ a : Fin d, ∑ b : Fin k, (aY a * aZ b) * (x.1 a * x.2 b * f x) := by
        funext x; simp only [dot, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hYZ_int a b).const_mul _
    have hVY_int : Integrable (fun x : Vec d × Vec k => (V x - μV) * dot aY x.1 * f x) (volume.prod volume) := by
      have heq : (fun x : Vec d × Vec k => (V x - μV) * dot aY x.1 * f x) =
          fun x => ∑ a : Fin d, aY a * (x.1 a * V x * f x - μV * (x.1 a * f x)) := by
        funext x; simp only [dot, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun a _ => ((hYV_int a).sub ((hY_int a).const_mul _)).const_mul _
    have hVZ_int : Integrable (fun x : Vec d × Vec k => (V x - μV) * dot aZ x.2 * f x) (volume.prod volume) := by
      have heq : (fun x : Vec d × Vec k => (V x - μV) * dot aZ x.2 * f x) =
          fun x => ∑ b : Fin k, aZ b * (x.2 b * V x * f x - μV * (x.2 b * f x)) := by
        funext x; simp only [dot, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact integrable_finsetSum _ fun b _ => ((hZV_int b).sub ((hZ_int b).const_mul _)).const_mul _
    have hval_Ysq : (∫ x : Vec d × Vec k, (dot aY x.1) ^ 2 * f x ∂volume.prod volume) = euclidNormSq aY := by
      have heq : (fun x : Vec d × Vec k => (dot aY x.1) ^ 2 * f x) =
          fun x => ∑ a : Fin d, ∑ b : Fin d, (aY a * aY b) * (x.1 a * x.1 b * f x) := by
        funext x; simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hYY_int a b).const_mul _]
      simp only [euclidNormSq, sq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hYY_int a b).const_mul _]
      rw [Finset.sum_eq_single a]
      · rw [integral_const_mul, hf_covYY, Matrix.one_apply_eq, mul_one]
      · intro b _ hba; rw [integral_const_mul, hf_covYY, Matrix.one_apply_ne (Ne.symm hba), mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hval_Zsq : (∫ x : Vec d × Vec k, (dot aZ x.2) ^ 2 * f x ∂volume.prod volume) = euclidNormSq aZ := by
      have heq : (fun x : Vec d × Vec k => (dot aZ x.2) ^ 2 * f x) =
          fun x => ∑ a : Fin k, ∑ b : Fin k, (aZ a * aZ b) * (x.2 a * x.2 b * f x) := by
        funext x; simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hZZ_int a b).const_mul _]
      simp only [euclidNormSq, sq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hZZ_int a b).const_mul _]
      rw [Finset.sum_eq_single a]
      · rw [integral_const_mul, hf_covZZ, Matrix.one_apply_eq, mul_one]
      · intro b _ hba; rw [integral_const_mul, hf_covZZ, Matrix.one_apply_ne (Ne.symm hba), mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hval_YZ : (∫ x : Vec d × Vec k, dot aY x.1 * dot aZ x.2 * f x ∂volume.prod volume) = 0 := by
      have heq : (fun x : Vec d × Vec k => dot aY x.1 * dot aZ x.2 * f x) =
          fun x => ∑ a : Fin d, ∑ b : Fin k, (aY a * aZ b) * (x.1 a * x.2 b * f x) := by
        funext x; simp only [dot, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hYZ_int a b).const_mul _]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hYZ_int a b).const_mul _]
      exact Finset.sum_eq_zero fun b _ => by rw [integral_const_mul, hf_covYZ, mul_zero]
    have hval_VY : (∫ x : Vec d × Vec k, (V x - μV) * dot aY x.1 * f x ∂volume.prod volume) = euclidNormSq aY := by
      have heq : (fun x : Vec d × Vec k => (V x - μV) * dot aY x.1 * f x) =
          fun x => ∑ a : Fin d, aY a * (x.1 a * V x * f x - μV * (x.1 a * f x)) := by
        funext x; simp only [dot, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have hterm_i : ∀ a : Fin d, Integrable (fun x : Vec d × Vec k =>
          aY a * (x.1 a * V x * f x - μV * (x.1 a * f x))) (volume.prod volume) := fun a =>
        ((hYV_int a).sub ((hY_int a).const_mul _)).const_mul _
      rw [heq, integral_finsetSum _ fun a _ => hterm_i a]
      simp only [euclidNormSq, sq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_const_mul, integral_sub (hYV_int a) ((hY_int a).const_mul _),
        integral_const_mul, hf_meanY a, mul_zero, sub_zero]
    have hval_VZ : (∫ x : Vec d × Vec k, (V x - μV) * dot aZ x.2 * f x ∂volume.prod volume) = euclidNormSq aZ := by
      have heq : (fun x : Vec d × Vec k => (V x - μV) * dot aZ x.2 * f x) =
          fun x => ∑ b : Fin k, aZ b * (x.2 b * V x * f x - μV * (x.2 b * f x)) := by
        funext x; simp only [dot, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have hterm_i : ∀ b : Fin k, Integrable (fun x : Vec d × Vec k =>
          aZ b * (x.2 b * V x * f x - μV * (x.2 b * f x))) (volume.prod volume) := fun b =>
        ((hZV_int b).sub ((hZ_int b).const_mul _)).const_mul _
      rw [heq, integral_finsetSum _ fun b _ => hterm_i b]
      simp only [euclidNormSq, sq]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, integral_sub (hZV_int b) ((hZ_int b).const_mul _),
        integral_const_mul, hf_meanZ b, mul_zero, sub_zero]
    have hexp : (fun x : Vec d × Vec k => ((V x - μV) - dot aY x.1 - dot aZ x.2) ^ 2 * f x) =
        fun x => (((((V x - μV) ^ 2 * f x - 2 * ((V x - μV) * dot aY x.1 * f x)) -
          2 * ((V x - μV) * dot aZ x.2 * f x)) + (dot aY x.1) ^ 2 * f x) +
          (dot aZ x.2) ^ 2 * f x) + 2 * (dot aY x.1 * dot aZ x.2 * f x) := by funext x; ring
    have h1 : Integrable (fun x : Vec d × Vec k =>
        (V x - μV) ^ 2 * f x - 2 * ((V x - μV) * dot aY x.1 * f x)) (volume.prod volume) :=
      hV_cent_int.sub (hVY_int.const_mul 2)
    have h2 : Integrable (fun x : Vec d × Vec k =>
        ((V x - μV) ^ 2 * f x - 2 * ((V x - μV) * dot aY x.1 * f x)) -
          2 * ((V x - μV) * dot aZ x.2 * f x)) (volume.prod volume) :=
      h1.sub (hVZ_int.const_mul 2)
    have h3 : Integrable (fun x : Vec d × Vec k =>
        (((V x - μV) ^ 2 * f x - 2 * ((V x - μV) * dot aY x.1 * f x)) -
          2 * ((V x - μV) * dot aZ x.2 * f x)) + (dot aY x.1) ^ 2 * f x) (volume.prod volume) :=
      h2.add hdotY_sq_int
    have h4 : Integrable (fun x : Vec d × Vec k =>
        ((((V x - μV) ^ 2 * f x - 2 * ((V x - μV) * dot aY x.1 * f x)) -
          2 * ((V x - μV) * dot aZ x.2 * f x)) + (dot aY x.1) ^ 2 * f x) +
          (dot aZ x.2) ^ 2 * f x) (volume.prod volume) :=
      h3.add hdotZ_sq_int
    rw [hexp, integral_add h4 (hdotYZ_int.const_mul 2), integral_add h3 hdotZ_sq_int,
      integral_add h2 hdotY_sq_int, integral_sub h1 (hVZ_int.const_mul 2),
      integral_sub hV_cent_int (hVY_int.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hval_VY, hval_VZ, hval_Ysq, hval_Zsq, hval_YZ] at h0
    change 0 ≤ σVsq - 2 * euclidNormSq aY - 2 * euclidNormSq aZ + euclidNormSq aY + euclidNormSq aZ + 2 * 0 at h0
    linarith
  -- Now establish the exact moments & integrability of `pN := epiLimitDensity f N`!
  let pN : Vec (N * d + 1) × Vec (N * k) → ℝ := epiLimitDensity f N
  have hpN_nn : ∀ q, 0 ≤ pN q := fun q => by
    dsimp [pN, epiLimitDensity]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  have hpN_meas : Measurable pN := by
    have hm_prod : Measurable (fun q : Vec (N * d + 1) × Vec (N * k) =>
        ∏ i : Fin N, f (baseY q.1 i, vecProdEquiv N k q.2 i)) :=
      Finset.measurable_prod _ fun i _ =>
        hf_meas.comp ((((measurable_pi_apply i).comp (baseY_continuous N d).measurable).comp measurable_fst).prodMk
          (((measurable_pi_apply i).comp (vecProdEquiv N k).measurable).comp measurable_snd))
    exact (((baseS_continuous N d).measurable.comp measurable_fst).neg.exp).ite
      (measurableSet_le (((baseS_continuous N d).measurable.comp measurable_fst).neg.exp) hm_prod)
      measurable_const
  -- Helper: pull back any integral of `φ(w) * s^r * pN` (for `r ∈ {0, 1, 2}`) via `epiSpaceEquiv N d k`!
  have hL_s_int : ∀ (w : Fin N → Vec d × Vec k),
      (∫ s : ℝ, (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0)) =
        ∏ i : Fin N, f (w i) ∧
      (∫ s : ℝ, s * (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0)) =
        ((∑ i : Fin N, V (w i)) + 1) * ∏ i : Fin N, f (w i) ∧
      (∫ s : ℝ, s ^ 2 * (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0)) =
        ((∑ i : Fin N, V (w i)) ^ 2 + 2 * (∑ i : Fin N, V (w i)) + 2) * ∏ i : Fin N, f (w i) ∧
      Integrable (fun s : ℝ => (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0)) volume ∧
      Integrable (fun s : ℝ => s * (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0)) volume ∧
      Integrable (fun s : ℝ => s ^ 2 * (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0)) volume := by
    intro w
    by_cases hpos : ∀ i : Fin N, 0 < f (w i)
    · set v : ℝ := ∑ i : Fin N, V (w i)
      have hprod_pos : 0 < ∏ i : Fin N, f (w i) := Finset.prod_pos fun i _ => hpos i
      have hv_eq : Real.exp (-v) = ∏ i : Fin N, f (w i) := by
        dsimp [v, V]
        have hsum : -(∑ i : Fin N, if 0 < f (w i) then -Real.log (f (w i)) else 0) =
            ∑ i : Fin N, Real.log (f (w i)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ite_eq_left_iff.mpr (fun h => absurd (hpos i) h), neg_neg]
        rw [hsum, Real.exp_sum]
        exact Finset.prod_congr rfl fun i _ => Real.exp_log (hpos i)
      have hcond_iff : ∀ s : ℝ, (Real.exp (-s) ≤ ∏ i : Fin N, f (w i)) ↔ s ∈ Set.Ici v := fun s => by
        rw [← hv_eq, Real.exp_le_exp, Set.mem_Ici]; constructor <;> intro h <;> linarith
      have hind0 : (fun s : ℝ => if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0) =
          (Set.Ici v).indicator (fun s => Real.exp (-s)) := by
        funext s; by_cases hs : s ∈ Set.Ici v
        · rw [Set.indicator_of_mem hs, ite_eq_left_iff.mpr fun h => absurd ((hcond_iff s).mpr hs) h]
        · rw [Set.indicator_of_notMem hs, ite_eq_right_iff.mpr fun h => absurd ((hcond_iff s).mp h) hs]
      have hind1 : (fun s : ℝ => s * (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0)) =
          (Set.Ici v).indicator (fun s => s * Real.exp (-s)) := by
        funext s; rw [show (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0) =
          (Set.Ici v).indicator (fun s => Real.exp (-s)) s from congrFun hind0 s]
        by_cases hs : s ∈ Set.Ici v <;> simp [hs]
      have hind2 : (fun s : ℝ => s ^ 2 * (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0)) =
          (Set.Ici v).indicator (fun s => s ^ 2 * Real.exp (-s)) := by
        funext s; rw [show (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0) =
          (Set.Ici v).indicator (fun s => Real.exp (-s)) s from congrFun hind0 s]
        by_cases hs : s ∈ Set.Ici v <;> simp [hs]
      -- Integrability of `s * exp(-s)` and `s^2 * exp(-s)` on `Ici v`:
      have hint0 : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ici v) volume := integrableOn_exp_Ici v
      have hint2 : IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-s)) (Set.Ici v) volume := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) v).const_mul
          (max (16 : ℝ) (v ^ 2 * Real.exp (|v| / 2)))).mono'
          ((measurable_id.pow_const 2).mul (measurable_id.neg.exp)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs => ?_))
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        have hsplit : Real.exp (-s) = Real.exp (-(1 / 2 : ℝ) * s) * Real.exp (-(1 / 2 : ℝ) * s) := by
          rw [← Real.exp_add]; congr 1; ring
        by_cases hs0 : 0 ≤ s
        · have hexp_ge : (1 / 4 : ℝ) * s ≤ Real.exp ((1 / 4 : ℝ) * s) := by
            linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * s)]
          have hsq_ge : ((1 / 4 : ℝ) * s) ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * s) := by
            have h := pow_le_pow_left₀ (by positivity) hexp_ge 2
            rw [← Real.exp_natCast_mul] at h
            have h2 : ((2 : ℕ) : ℝ) * ((1 / 4 : ℝ) * s) = (1 / 2 : ℝ) * s := by norm_num; ring
            rwa [h2] at h
          have hbd : s ^ 2 * Real.exp (-(1 / 2 : ℝ) * s) ≤ 16 := by
            rw [show -(1 / 2 : ℝ) * s = -((1 / 2 : ℝ) * s) by ring, Real.exp_neg,
              ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; nlinarith
          rw [hsplit, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (Real.exp_pos _).le
        · push Not at hs0
          have hv_lt : v < s := hs
          have hsq_le : s ^ 2 ≤ v ^ 2 := by nlinarith
          have hexp_le : Real.exp (-(1 / 2 : ℝ) * s) ≤ Real.exp (|v| / 2) := by
            apply Real.exp_le_exp.mpr; rw [abs_of_neg (lt_trans hv_lt hs0)]; linarith
          rw [hsplit, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact (mul_le_mul hsq_le hexp_le (Real.exp_pos _).le (sq_nonneg _)).trans (le_max_right _ _)
      have hint1 : IntegrableOn (fun s : ℝ => s * Real.exp (-s)) (Set.Ici v) volume := by
        refine (hint2.add hint0).mono' (measurable_id.mul measurable_id.neg.exp).aestronglyMeasurable
          (.of_forall fun s => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |s| ≤ s ^ 2 + 1 := by rw [← sq_abs]; nlinarith [sq_nonneg (|s| - 1)]
        simpa only [add_mul, one_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      refine ⟨?_, ?_, ?_,
        by rw [hind0]; exact hint0.integrable_indicator measurableSet_Ici,
        by rw [hind1]; exact hint1.integrable_indicator measurableSet_Ici,
        by rw [hind2]; exact hint2.integrable_indicator measurableSet_Ici⟩
      · rw [hind0, integral_indicator measurableSet_Ici, integral_exp_Ici, hv_eq]
      · rw [hind1, integral_indicator measurableSet_Ici, integral_mul_exp_Ici, hv_eq]
      · rw [hind2, integral_indicator measurableSet_Ici, integral_sq_exp_Ici, hv_eq]
    · push Not at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      have hf0 : f (w i₀) = 0 := le_antisymm hi₀ (hf_law.nonneg _)
      have hprod0 : (∏ i : Fin N, f (w i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hf0
      have hfn0 : ∀ s : ℝ, (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0) = 0 :=
        fun s => by rw [hprod0, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (Real.exp_pos _)))]
      simp_rw [hfn0]
      simp [hprod0]
  have hprod_int_of : ∀ (g : Fin N → Vec d × Vec k → ℝ),
      (∀ i, Integrable (g i) (volume.prod volume)) →
      Integrable (fun w : Fin N → Vec d × Vec k => ∏ i : Fin N, g i (w i)) volume := fun g hg =>
    Integrable.fintype_prod (f := g) fun i => by rw [Measure.volume_eq_prod]; exact hg i
  -- Helper: integrability of `(1 + ‖x‖² + s²) * pN` so ALL second moments of `pN` exist and dominate `p_{N, j}`!
  have hpN_int : Integrable pN (volume.prod volume) := by
    have hmp := epiSpaceEquiv_preserving N d k
    let L : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun q => if Real.exp (-q.2) ≤ ∏ i : Fin N, f (q.1 i) then Real.exp (-q.2) else 0
    have hL_meas : Measurable L := by
      have hm_prod : Measurable (fun q : (Fin N → Vec d × Vec k) × ℝ => ∏ i : Fin N, f (q.1 i)) :=
        Finset.measurable_prod _ fun i _ => hf_meas.comp ((measurable_pi_apply i).comp measurable_fst)
      exact (measurable_snd.neg.exp).ite (measurableSet_le (measurable_snd.neg.exp) hm_prod) measurable_const
    have hL_int : Integrable L (volume.prod volume) := by
      rw [integrable_prod_iff hL_meas.aestronglyMeasurable]
      refine ⟨.of_forall fun w => (hL_s_int w).2.2.2.1, ?_⟩
      have hprod_int : Integrable (fun w : Fin N → Vec d × Vec k => ∏ i : Fin N, f (w i)) volume :=
        hprod_int_of (fun _ => f) (fun _ => hf_law.integrable)
      refine hprod_int.congr (.of_forall fun w => ?_)
      dsimp only
      have hnorm : (∫ s, ‖L (w, s)‖) = ∫ s, L (w, s) :=
        integral_congr_ae (.of_forall fun s =>
          Real.norm_of_nonneg (by dsimp [L]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]))
      rw [hnorm, (hL_s_int w).1]
    exact (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mpr hL_int
  have hpN_mass : (∫ q, pN q ∂volume.prod volume) = 1 := by
    have hmp := epiSpaceEquiv_preserving N d k
    let L : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun q => if Real.exp (-q.2) ≤ ∏ i : Fin N, f (q.1 i) then Real.exp (-q.2) else 0
    have hL_int : Integrable L (volume.prod volume) :=
      (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mp hpN_int
    have h1 : (∫ q, pN q ∂volume.prod volume) = ∫ q, L q ∂volume.prod volume :=
      hmp.integral_comp (epiSpaceEquiv N d k).measurableEmbedding L
    rw [h1, integral_prod _ hL_int]
    dsimp only [L]
    simp_rw [(hL_s_int _).1]
    change (∫ w : Fin N → Vec d × Vec k, ∏ i : Fin N, f (w i) ∂Measure.pi fun _ => volume.prod volume) = 1
    rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin N) => f)]
    simp [hf_law.mass]
  -- Helper for integrability of `g(w) * s^r * L(w, s)` (`r ∈ {0, 1, 2}`):
  have hint_Ls0 : ∀ (g : (Fin N → Vec d × Vec k) → ℝ), Measurable g →
      Integrable (fun w => |g w| * ∏ i : Fin N, f (w i)) volume →
      Integrable (fun q : (Fin N → Vec d × Vec k) × ℝ =>
        g q.1 * (if Real.exp (-q.2) ≤ ∏ i : Fin N, f (q.1 i) then Real.exp (-q.2) else 0))
        (volume.prod volume) := fun g hg hg_int => by
    have hm : Measurable (fun q : (Fin N → Vec d × Vec k) × ℝ =>
        g q.1 * (if Real.exp (-q.2) ≤ ∏ i : Fin N, f (q.1 i) then Real.exp (-q.2) else 0)) := by
      have hm_prod : Measurable (fun q : (Fin N → Vec d × Vec k) × ℝ => ∏ i : Fin N, f (q.1 i)) :=
        Finset.measurable_prod _ fun i _ => hf_meas.comp ((measurable_pi_apply i).comp measurable_fst)
      exact (hg.comp measurable_fst).mul
        ((measurable_snd.neg.exp).ite (measurableSet_le (measurable_snd.neg.exp) hm_prod) measurable_const)
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨.of_forall fun w => (hL_s_int w).2.2.2.1.const_mul (g w), ?_⟩
    refine hg_int.congr (.of_forall fun w => ?_)
    dsimp only
    have hnorm : (∫ s, ‖g w * (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0)‖) =
        |g w| * ∫ s, (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun s => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul]
      congr 1
      exact abs_of_nonneg (by split_ifs; exacts [(Real.exp_pos _).le, le_rfl])
    rw [hnorm, (hL_s_int w).1]
  have hint_Ls2 : Integrable (fun q : (Fin N → Vec d × Vec k) × ℝ =>
      q.2 ^ 2 * (if Real.exp (-q.2) ≤ ∏ i : Fin N, f (q.1 i) then Real.exp (-q.2) else 0))
      (volume.prod volume) := by
    have hm : Measurable (fun q : (Fin N → Vec d × Vec k) × ℝ =>
        q.2 ^ 2 * (if Real.exp (-q.2) ≤ ∏ i : Fin N, f (q.1 i) then Real.exp (-q.2) else 0)) := by
      have hm_prod : Measurable (fun q : (Fin N → Vec d × Vec k) × ℝ => ∏ i : Fin N, f (q.1 i)) :=
        Finset.measurable_prod _ fun i _ => hf_meas.comp ((measurable_pi_apply i).comp measurable_fst)
      exact (measurable_snd.pow_const 2).mul
        ((measurable_snd.neg.exp).ite (measurableSet_le (measurable_snd.neg.exp) hm_prod) measurable_const)
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨.of_forall fun w => (hL_s_int w).2.2.2.2.2, ?_⟩
    -- Integrability of `((∑ V)^2 + 2 (∑ V) + 2) * ∏ f`:
    have hVprod : ∀ m : Fin N, Integrable (fun w : Fin N → Vec d × Vec k =>
        V (w m) * ∏ i : Fin N, f (w i)) volume := fun m => by
      have heq : (fun w : Fin N → Vec d × Vec k => V (w m) * ∏ i : Fin N, f (w i)) =
          fun w => ∏ i : Fin N, (if i = m then V (w i) * f (w i) else f (w i)) := by
        funext w
        rw [← Finset.mul_prod_erase Finset.univ (fun i => f (w i)) (Finset.mem_univ m),
          ← Finset.mul_prod_erase Finset.univ (fun i => if i = m then V (w i) * f (w i) else f (w i)) (Finset.mem_univ m)]
        simp only [↓reduceIte, mul_assoc]
        congr 2; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [heq]
      exact hprod_int_of (fun i x => if i = m then V x * f x else f x)
        (fun i => by by_cases h : i = m <;> simp [h, hV_int, hf_law.integrable])
    have hV2prod : ∀ m₁ m₂ : Fin N, Integrable (fun w : Fin N → Vec d × Vec k =>
        (V (w m₁) * V (w m₂)) * ∏ i : Fin N, f (w i)) volume := fun m₁ m₂ => by
      by_cases hm : m₁ = m₂
      · subst hm
        have heq : (fun w : Fin N → Vec d × Vec k => (V (w m₁) * V (w m₁)) * ∏ i : Fin N, f (w i)) =
            fun w => ∏ i : Fin N, (if i = m₁ then V (w i) ^ 2 * f (w i) else f (w i)) := by
          funext w
          rw [← sq, ← Finset.mul_prod_erase Finset.univ (fun i => f (w i)) (Finset.mem_univ m₁),
            ← Finset.mul_prod_erase Finset.univ (fun i => if i = m₁ then V (w i) ^ 2 * f (w i) else f (w i)) (Finset.mem_univ m₁)]
          simp only [↓reduceIte, mul_assoc]
          congr 2; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        rw [heq]
        exact hprod_int_of (fun i x => if i = m₁ then V x ^ 2 * f x else f x)
          (fun i => by by_cases h : i = m₁ <;> simp [h, hVsq_int, hf_law.integrable])
      · have heq : (fun w : Fin N → Vec d × Vec k => (V (w m₁) * V (w m₂)) * ∏ i : Fin N, f (w i)) =
            fun w => ∏ i : Fin N, (if i = m₁ then V (w i) * f (w i) else if i = m₂ then V (w i) * f (w i) else f (w i)) := by
          funext w
          have h1 : m₁ ∈ Finset.univ := Finset.mem_univ m₁
          have h2 : m₂ ∈ Finset.univ.erase m₁ := Finset.mem_erase.mpr ⟨Ne.symm hm, Finset.mem_univ m₂⟩
          rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2,
            ← Finset.mul_prod_erase (s := Finset.univ) (f := fun i => if i = m₁ then V (w i) * f (w i) else if i = m₂ then V (w i) * f (w i) else f (w i)) h1,
            ← Finset.mul_prod_erase (s := Finset.univ.erase m₁) (f := fun i => if i = m₁ then V (w i) * f (w i) else if i = m₂ then V (w i) * f (w i) else f (w i)) h2]
          simp only [↓reduceIte, Ne.symm hm]
          have hrest : (∏ i ∈ (Finset.univ.erase m₁).erase m₂,
              if i = m₁ then V (w i) * f (w i) else if i = m₂ then V (w i) * f (w i) else f (w i)) =
              ∏ i ∈ (Finset.univ.erase m₁).erase m₂, f (w i) :=
            Finset.prod_congr rfl fun i hi => by
              have hne2 : i ≠ m₂ := (Finset.mem_erase.mp hi).1
              have hne1 : i ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp [hne1, hne2]
          rw [hrest]; ring
        rw [heq]
        exact hprod_int_of
          (fun i x => if i = m₁ then V x * f x else if i = m₂ then V x * f x else f x)
          (fun i => by by_cases h1 : i = m₁ <;> by_cases h2 : i = m₂ <;> simp [h1, h2, hV_int, hf_law.integrable])
    have hprod_int : Integrable (fun w : Fin N → Vec d × Vec k => ∏ i : Fin N, f (w i)) volume :=
      hprod_int_of (fun _ => f) (fun _ => hf_law.integrable)
    have hsum_int : Integrable (fun w : Fin N → Vec d × Vec k =>
        ((∑ i : Fin N, V (w i)) ^ 2 + 2 * (∑ i : Fin N, V (w i)) + 2) * ∏ i : Fin N, f (w i)) volume := by
      have heq : (fun w : Fin N → Vec d × Vec k =>
          ((∑ i : Fin N, V (w i)) ^ 2 + 2 * (∑ i : Fin N, V (w i)) + 2) * ∏ i : Fin N, f (w i)) =
          fun w => ((∑ m₁ : Fin N, ∑ m₂ : Fin N, (V (w m₁) * V (w m₂)) * ∏ i : Fin N, f (w i)) +
            ∑ m : Fin N, 2 * (V (w m) * ∏ i : Fin N, f (w i))) + 2 * ∏ i : Fin N, f (w i) := by
        funext w
        have hsq : (∑ i : Fin N, V (w i)) ^ 2 * ∏ i : Fin N, f (w i) =
            ∑ m₁ : Fin N, ∑ m₂ : Fin N, (V (w m₁) * V (w m₂)) * ∏ i : Fin N, f (w i) := by
          rw [sq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        have hlin : (2 * ∑ i : Fin N, V (w i)) * ∏ i : Fin N, f (w i) =
            ∑ m : Fin N, 2 * (V (w m) * ∏ i : Fin N, f (w i)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [add_mul, add_mul, hsq, hlin]
      rw [heq]
      exact ((integrable_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hV2prod m₁ m₂).add
        (integrable_finsetSum _ fun m _ => (hVprod m).const_mul 2)).add (hprod_int.const_mul 2)
    refine hsum_int.congr (.of_forall fun w => ?_)
    dsimp only
    have hnorm : (∫ s, ‖s ^ 2 * (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0)‖) =
        ∫ s, s ^ 2 * (if Real.exp (-s) ≤ ∏ i : Fin N, f (w i) then Real.exp (-s) else 0) :=
      integral_congr_ae (.of_forall fun s =>
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs; exacts [(Real.exp_pos _).le, le_rfl])))
    rw [hnorm, (hL_s_int w).2.2.1]
  -- All second moments of `pN` are integrable (`JointMoments pN`):
  have hpN_mom : LogConcaveEntropy278.JointMoments pN := by
    have hmp := epiSpaceEquiv_preserving N d k
    intro idx
    dsimp only [LogConcaveEntropy278.jointCoord]
    cases idx with
    | inl i_base =>
      refine Fin.addCases ?_ ?_ i_base
      · intro idx_y
        set m := (finProdFinEquiv.symm idx_y).1
        set a := (finProdFinEquiv.symm idx_y).2
        have hcoord : ∀ q : Vec (N * d + 1) × Vec (N * k),
            Sum.elim q.1 q.2 (.inl (Fin.castAdd 1 idx_y)) = baseY q.1 m a := fun q =>
          baseY_symm_coord q.1 idx_y
        have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
            (Sum.elim q.1 q.2 (.inl (Fin.castAdd 1 idx_y))) ^ 2 * pN q) =
            (fun t : (Fin N → Vec d × Vec k) × ℝ =>
              (t.1 m).1 a ^ 2 * (if Real.exp (-t.2) ≤ ∏ i : Fin N, f (t.1 i) then Real.exp (-t.2) else 0)) ∘
              epiSpaceEquiv N d k := by
          funext q; simp [hcoord q, pN, epiLimitDensity, epiSpaceEquiv]
        rw [hcomp]
        refine (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mpr ?_
        refine hint_Ls0 (fun w => (w m).1 a ^ 2)
          (((measurable_pi_apply a).comp (measurable_fst.comp (measurable_pi_apply m))).pow_const 2) ?_
        have heq : (fun w : Fin N → Vec d × Vec k => |(w m).1 a ^ 2| * ∏ i : Fin N, f (w i)) =
            fun w => ∏ i : Fin N, (if i = m then (w i).1 a ^ 2 * f (w i) else f (w i)) := by
          funext w
          rw [abs_of_nonneg (sq_nonneg _),
            ← Finset.mul_prod_erase Finset.univ (fun i => f (w i)) (Finset.mem_univ m),
            ← Finset.mul_prod_erase Finset.univ (fun i => if i = m then (w i).1 a ^ 2 * f (w i) else f (w i)) (Finset.mem_univ m)]
          simp only [↓reduceIte, mul_assoc]
          congr 2; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        rw [heq]
        exact hprod_int_of (fun i x => if i = m then x.1 a ^ 2 * f x else f x)
          (fun i => by by_cases h : i = m <;> simp [h, hY_sq_int a, hf_law.integrable])
      · intro idx_s
        have h0 : idx_s = 0 := Subsingleton.elim _ _
        subst h0
        have hcoord : ∀ q : Vec (N * d + 1) × Vec (N * k),
            Sum.elim q.1 q.2 (.inl (Fin.natAdd (N * d) 0)) = baseS q.1 := fun q =>
          baseS_coord q.1
        have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
            (Sum.elim q.1 q.2 (.inl (Fin.natAdd (N * d) 0))) ^ 2 * pN q) =
            (fun t : (Fin N → Vec d × Vec k) × ℝ =>
              t.2 ^ 2 * (if Real.exp (-t.2) ≤ ∏ i : Fin N, f (t.1 i) then Real.exp (-t.2) else 0)) ∘
              epiSpaceEquiv N d k := by
          funext q; simp [hcoord q, pN, epiLimitDensity, epiSpaceEquiv]
        rw [hcomp]
        exact (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mpr hint_Ls2
    | inr idx_z =>
      set m := (finProdFinEquiv.symm idx_z).1
      set b := (finProdFinEquiv.symm idx_z).2
      have hcoord : ∀ q : Vec (N * d + 1) × Vec (N * k),
          Sum.elim q.1 q.2 (.inr idx_z) = vecProdEquiv N k q.2 m b := fun q =>
        vecProdEquiv_symm_coord q.2 idx_z
      have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
          (Sum.elim q.1 q.2 (.inr idx_z)) ^ 2 * pN q) =
          (fun t : (Fin N → Vec d × Vec k) × ℝ =>
            (t.1 m).2 b ^ 2 * (if Real.exp (-t.2) ≤ ∏ i : Fin N, f (t.1 i) then Real.exp (-t.2) else 0)) ∘
            epiSpaceEquiv N d k := by
        funext q; simp [hcoord q, pN, epiLimitDensity, epiSpaceEquiv]
      rw [hcomp]
      refine (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mpr ?_
      refine hint_Ls0 (fun w => (w m).2 b ^ 2)
        (((measurable_pi_apply b).comp (measurable_snd.comp (measurable_pi_apply m))).pow_const 2) ?_
      have heq : (fun w : Fin N → Vec d × Vec k => |(w m).2 b ^ 2| * ∏ i : Fin N, f (w i)) =
          fun w => ∏ i : Fin N, (if i = m then (w i).2 b ^ 2 * f (w i) else f (w i)) := by
        funext w
        rw [abs_of_nonneg (sq_nonneg _),
          ← Finset.mul_prod_erase Finset.univ (fun i => f (w i)) (Finset.mem_univ m),
          ← Finset.mul_prod_erase Finset.univ (fun i => if i = m then (w i).2 b ^ 2 * f (w i) else f (w i)) (Finset.mem_univ m)]
        simp only [↓reduceIte, mul_assoc]
        congr 2; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [heq]
      exact hprod_int_of (fun i x => if i = m then x.2 b ^ 2 * f x else f x)
        (fun i => by by_cases h : i = m <;> simp [h, hZ_sq_int b, hf_law.integrable])
  -- Helper: integrability of `Sum.elim q.1 q.2 i * pN q` and `Sum.elim q.1 q.2 i * Sum.elim q.1 q.2 j * pN q`:
  have hpN_coord_int : ∀ i : Fin (N * d + 1) ⊕ Fin (N * k),
      Integrable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 i * pN q)
        (volume.prod volume) := fun i => by
    have hm : Measurable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 i) := by
      cases i with
      | inl a => exact (measurable_pi_apply a).comp measurable_fst
      | inr b => exact (measurable_pi_apply b).comp measurable_snd
    have hmom_i : Integrable (fun q : Vec (N * d + 1) × Vec (N * k) => (Sum.elim q.1 q.2 i) ^ 2 * pN q)
        (volume.prod volume) := hpN_mom i
    refine (hmom_i.add hpN_int).mono' (hm.mul hpN_meas).aestronglyMeasurable
      (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpN_nn q)]
    have h1 : |Sum.elim q.1 q.2 i| ≤ (Sum.elim q.1 q.2 i) ^ 2 + 1 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (|Sum.elim q.1 q.2 i| - 1)]
    simpa only [add_mul, one_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right h1 (hpN_nn q)
  have hpN_mul_int : ∀ i j : Fin (N * d + 1) ⊕ Fin (N * k),
      Integrable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 i * Sum.elim q.1 q.2 j * pN q)
        (volume.prod volume) := fun i j => by
    have hmi : Measurable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 i) := by
      cases i with
      | inl a => exact (measurable_pi_apply a).comp measurable_fst
      | inr b => exact (measurable_pi_apply b).comp measurable_snd
    have hmj : Measurable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 j) := by
      cases j with
      | inl a => exact (measurable_pi_apply a).comp measurable_fst
      | inr b => exact (measurable_pi_apply b).comp measurable_snd
    have hmom_i : Integrable (fun q : Vec (N * d + 1) × Vec (N * k) => (Sum.elim q.1 q.2 i) ^ 2 * pN q)
        (volume.prod volume) := hpN_mom i
    have hmom_j : Integrable (fun q : Vec (N * d + 1) × Vec (N * k) => (Sum.elim q.1 q.2 j) ^ 2 * pN q)
        (volume.prod volume) := hpN_mom j
    refine (hmom_i.add hmom_j).mono' ((hmi.mul hmj).mul hpN_meas).aestronglyMeasurable
      (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hpN_nn q)]
    have h1 : |Sum.elim q.1 q.2 i| * |Sum.elim q.1 q.2 j| ≤
        (Sum.elim q.1 q.2 i) ^ 2 + (Sum.elim q.1 q.2 j) ^ 2 := by
      rw [← sq_abs (Sum.elim q.1 q.2 i), ← sq_abs (Sum.elim q.1 q.2 j)]
      nlinarith [sq_nonneg (|Sum.elim q.1 q.2 i| - |Sum.elim q.1 q.2 j|)]
    simpa only [add_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right h1 (hpN_nn q)
  -- Compute `jointMean pN` and `jointCov pN` explicitly!
  -- Helper: evaluate `∫ w : Fin N → Vec d × Vec k, g (w m) * ∏ i, f (w i) = ∫ x, g x * f x`
  have hsingle_prod : ∀ (m : Fin N) (g : Vec d × Vec k → ℝ),
      (∫ w : Fin N → Vec d × Vec k, g (w m) * ∏ i : Fin N, f (w i)) =
        ∫ x : Vec d × Vec k, g x * f x ∂volume.prod volume := fun m g => by
    have heq : (fun w : Fin N → Vec d × Vec k => g (w m) * ∏ i : Fin N, f (w i)) =
        fun w => ∏ i : Fin N, (if i = m then g (w i) * f (w i) else f (w i)) := by
      funext w
      rw [← Finset.mul_prod_erase Finset.univ (fun i => f (w i)) (Finset.mem_univ m),
        ← Finset.mul_prod_erase Finset.univ (fun i => if i = m then g (w i) * f (w i) else f (w i)) (Finset.mem_univ m)]
      simp only [↓reduceIte, mul_assoc]
      congr 2; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [heq]
    change (∫ w : Fin N → Vec d × Vec k, ∏ i : Fin N, (if i = m then g (w i) * f (w i) else f (w i))
      ∂Measure.pi fun _ => volume.prod volume) = _
    rw [integral_fintype_prod_eq_prod (f := fun i x => if i = m then g x * f x else f x)]
    rw [Finset.prod_eq_single m]
    · simp
    · intro i _ him; simp [him, hf_law.mass]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  -- Helper: evaluate `∫ w, g₁ (w m₁) * g₂ (w m₂) * ∏ i, f (w i)` when `m₁ ≠ m₂`:
  have hpair_prod : ∀ {m₁ m₂ : Fin N}, m₁ ≠ m₂ → ∀ (g₁ g₂ : Vec d × Vec k → ℝ),
      (∫ w : Fin N → Vec d × Vec k, (g₁ (w m₁) * g₂ (w m₂)) * ∏ i : Fin N, f (w i)) =
        (∫ x : Vec d × Vec k, g₁ x * f x ∂volume.prod volume) *
        (∫ x : Vec d × Vec k, g₂ x * f x ∂volume.prod volume) := fun {m₁ m₂} hne g₁ g₂ => by
    have heq : (fun w : Fin N → Vec d × Vec k => (g₁ (w m₁) * g₂ (w m₂)) * ∏ i : Fin N, f (w i)) =
        fun w => ∏ i : Fin N, (if i = m₁ then g₁ (w i) * f (w i) else if i = m₂ then g₂ (w i) * f (w i) else f (w i)) := by
      funext w
      have h1 : m₁ ∈ Finset.univ := Finset.mem_univ m₁
      have h2 : m₂ ∈ Finset.univ.erase m₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ m₂⟩
      rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2,
        ← Finset.mul_prod_erase (s := Finset.univ)
          (f := fun i => if i = m₁ then g₁ (w i) * f (w i) else if i = m₂ then g₂ (w i) * f (w i) else f (w i)) h1,
        ← Finset.mul_prod_erase (s := Finset.univ.erase m₁)
          (f := fun i => if i = m₁ then g₁ (w i) * f (w i) else if i = m₂ then g₂ (w i) * f (w i) else f (w i)) h2]
      simp only [↓reduceIte, Ne.symm hne]
      have hrest : (∏ i ∈ (Finset.univ.erase m₁).erase m₂,
          if i = m₁ then g₁ (w i) * f (w i) else if i = m₂ then g₂ (w i) * f (w i) else f (w i)) =
          ∏ i ∈ (Finset.univ.erase m₁).erase m₂, f (w i) :=
        Finset.prod_congr rfl fun i hi => by
          have hne2 : i ≠ m₂ := (Finset.mem_erase.mp hi).1
          have hne1 : i ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hne1, hne2]
      rw [hrest]; ring
    rw [heq]
    change (∫ w : Fin N → Vec d × Vec k,
      ∏ i : Fin N, (if i = m₁ then g₁ (w i) * f (w i) else if i = m₂ then g₂ (w i) * f (w i) else f (w i))
      ∂Measure.pi fun _ => volume.prod volume) = _
    rw [integral_fintype_prod_eq_prod
      (f := fun i x => if i = m₁ then g₁ x * f x else if i = m₂ then g₂ x * f x else f x)]
    have h1 : m₁ ∈ Finset.univ := Finset.mem_univ m₁
    have h2 : m₂ ∈ Finset.univ.erase m₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ m₂⟩
    rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2]
    simp only [↓reduceIte, Ne.symm hne]
    have hrest : (∏ i ∈ (Finset.univ.erase m₁).erase m₂,
        ∫ x : Vec d × Vec k, (if i = m₁ then g₁ x * f x else if i = m₂ then g₂ x * f x else f x)
        ∂volume.prod volume) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne2 : i ≠ m₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hne1, hne2, hf_law.mass]
    rw [hrest, mul_one]
  -- Evaluate `jointMean pN`:
  have hmean_pN_Y : ∀ idx_y : Fin (N * d),
      LogConcaveEntropy278.jointMean pN (.inl (Fin.castAdd 1 idx_y)) = 0 := by
    intro idx_y
    set m := (finProdFinEquiv.symm idx_y).1
    set a := (finProdFinEquiv.symm idx_y).2
    have hmp := epiSpaceEquiv_preserving N d k
    let φ : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun t => (t.1 m).1 a * (if Real.exp (-t.2) ≤ ∏ i : Fin N, f (t.1 i) then Real.exp (-t.2) else 0)
    have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
        Sum.elim q.1 q.2 (.inl (Fin.castAdd 1 idx_y)) * pN q) = fun q => φ (epiSpaceEquiv N d k q) := by
      funext q
      have hc : q.1 (Fin.castAdd 1 idx_y) = baseY q.1 m a := baseY_symm_coord q.1 idx_y
      simp [φ, hc, pN, epiLimitDensity, epiSpaceEquiv]
    have hφ_int : Integrable φ (volume.prod volume) :=
      (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mp
        (by change Integrable (fun q => φ (epiSpaceEquiv N d k q)) _; rw [← hcomp]; exact hpN_coord_int (.inl (Fin.castAdd 1 idx_y)))
    change (∫ q, Sum.elim q.1 q.2 (.inl (Fin.castAdd 1 idx_y)) * pN q ∂volume.prod volume) = 0
    rw [hcomp, hmp.integral_comp (epiSpaceEquiv N d k).measurableEmbedding φ, integral_prod _ hφ_int]
    have hinner : ∀ w, (∫ s, φ (w, s)) = (w m).1 a * ∏ i : Fin N, f (w i) := fun w => by
      dsimp [φ]; rw [integral_const_mul, (hL_s_int w).1]
    simp_rw [hinner]
    rw [hsingle_prod m (fun x => x.1 a), hf_meanY a]
  have hmean_pN_Z : ∀ idx_z : Fin (N * k),
      LogConcaveEntropy278.jointMean pN (.inr idx_z) = 0 := by
    intro idx_z
    set m := (finProdFinEquiv.symm idx_z).1
    set b := (finProdFinEquiv.symm idx_z).2
    have hmp := epiSpaceEquiv_preserving N d k
    let φ : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun t => (t.1 m).2 b * (if Real.exp (-t.2) ≤ ∏ i : Fin N, f (t.1 i) then Real.exp (-t.2) else 0)
    have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
        Sum.elim q.1 q.2 (.inr idx_z) * pN q) = fun q => φ (epiSpaceEquiv N d k q) := by
      funext q
      have hc : q.2 idx_z = vecProdEquiv N k q.2 m b := vecProdEquiv_symm_coord q.2 idx_z
      simp [φ, hc, pN, epiLimitDensity, epiSpaceEquiv]
    have hφ_int : Integrable φ (volume.prod volume) :=
      (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mp
        (by change Integrable (fun q => φ (epiSpaceEquiv N d k q)) _; rw [← hcomp]; exact hpN_coord_int (.inr idx_z))
    change (∫ q, Sum.elim q.1 q.2 (.inr idx_z) * pN q ∂volume.prod volume) = 0
    rw [hcomp, hmp.integral_comp (epiSpaceEquiv N d k).measurableEmbedding φ, integral_prod _ hφ_int]
    have hinner : ∀ w, (∫ s, φ (w, s)) = (w m).2 b * ∏ i : Fin N, f (w i) := fun w => by
      dsimp [φ]; rw [integral_const_mul, (hL_s_int w).1]
    simp_rw [hinner]
    rw [hsingle_prod m (fun x => x.2 b), hf_meanZ b]
  have hmean_pN_S :
      LogConcaveEntropy278.jointMean pN (.inl (Fin.natAdd (N * d) 0)) = (N : ℝ) * μV + 1 := by
    have hmp := epiSpaceEquiv_preserving N d k
    let φ : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun t => t.2 * (if Real.exp (-t.2) ≤ ∏ i : Fin N, f (t.1 i) then Real.exp (-t.2) else 0)
    have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
        Sum.elim q.1 q.2 (.inl (Fin.natAdd (N * d) 0)) * pN q) = fun q => φ (epiSpaceEquiv N d k q) := by
      funext q
      have hc : q.1 (Fin.natAdd (N * d) 0) = baseS q.1 := baseS_coord q.1
      simp [φ, hc, pN, epiLimitDensity, epiSpaceEquiv]
    have hφ_int : Integrable φ (volume.prod volume) :=
      (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mp
        (by change Integrable (fun q => φ (epiSpaceEquiv N d k q)) _; rw [← hcomp]; exact hpN_coord_int (.inl (Fin.natAdd (N * d) 0)))
    change (∫ q, Sum.elim q.1 q.2 (.inl (Fin.natAdd (N * d) 0)) * pN q ∂volume.prod volume) = _
    rw [hcomp, hmp.integral_comp (epiSpaceEquiv N d k).measurableEmbedding φ, integral_prod _ hφ_int]
    have hinner : ∀ w, (∫ s, φ (w, s)) =
        (∑ m : Fin N, V (w m) * ∏ i : Fin N, f (w i)) + ∏ i : Fin N, f (w i) := fun w => by
      dsimp [φ]; rw [(hL_s_int w).2.1, add_mul, one_mul, Finset.sum_mul]
    simp_rw [hinner]
    have hVprod_i : ∀ m : Fin N, Integrable (fun w : Fin N → Vec d × Vec k =>
        V (w m) * ∏ i : Fin N, f (w i)) volume := fun m => by
      have heq : (fun w : Fin N → Vec d × Vec k => V (w m) * ∏ i : Fin N, f (w i)) =
          fun w => ∏ i : Fin N, (if i = m then V (w i) * f (w i) else f (w i)) := by
        funext w
        rw [← Finset.mul_prod_erase Finset.univ (fun i => f (w i)) (Finset.mem_univ m),
          ← Finset.mul_prod_erase Finset.univ (fun i => if i = m then V (w i) * f (w i) else f (w i)) (Finset.mem_univ m)]
        simp only [↓reduceIte, mul_assoc]
        congr 2; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [heq]
      exact hprod_int_of (fun i x => if i = m then V x * f x else f x)
        (fun i => by by_cases h : i = m <;> simp [h, hV_int, hf_law.integrable])
    have hprod_i : Integrable (fun w : Fin N → Vec d × Vec k => ∏ i : Fin N, f (w i)) volume :=
      hprod_int_of (fun _ => f) (fun _ => hf_law.integrable)
    rw [integral_add (integrable_finsetSum _ fun m _ => hVprod_i m) hprod_i,
      integral_finsetSum _ fun m _ => hVprod_i m]
    have hsum_V : (∑ m : Fin N, ∫ w : Fin N → Vec d × Vec k, V (w m) * ∏ i : Fin N, f (w i)) =
        (N : ℝ) * μV := by
      have hterm : ∀ m : Fin N, (∫ w : Fin N → Vec d × Vec k, V (w m) * ∏ i : Fin N, f (w i)) = μV :=
        fun m => hsingle_prod m V
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (∫ w : Fin N → Vec d × Vec k, ∏ i : Fin N, f (w i)) = 1 := by
      change (∫ w : Fin N → Vec d × Vec k, ∏ i : Fin N, f (w i) ∂Measure.pi fun _ => volume.prod volume) = 1
      rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin N) => f)]
      simp [hf_law.mass]
    rw [hsum_V, h1]
  -- Now compute EVERY block of `jointCov pN`!
  let uY : Vec (N * d) := fun idx => aY (finProdFinEquiv.symm idx).2
  let uZ : Vec (N * k) := fun idx => aZ (finProdFinEquiv.symm idx).2
  have hcov_pN_YY : ∀ i j : Fin (N * d),
      LogConcaveEntropy278.jointCov pN (.inl (Fin.castAdd 1 i)) (.inl (Fin.castAdd 1 j)) =
        (1 : Matrix (Fin (N * d)) (Fin (N * d)) ℝ) i j := by
    intro i j
    set m₁ := (finProdFinEquiv.symm i).1; set a₁ := (finProdFinEquiv.symm i).2
    set m₂ := (finProdFinEquiv.symm j).1; set a₂ := (finProdFinEquiv.symm j).2
    have hmp := epiSpaceEquiv_preserving N d k
    let φ : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun t => ((t.1 m₁).1 a₁ * (t.1 m₂).1 a₂) *
        (if Real.exp (-t.2) ≤ ∏ r : Fin N, f (t.1 r) then Real.exp (-t.2) else 0)
    have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.castAdd 1 i)) *
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.castAdd 1 j)) * pN q) =
        fun q => φ (epiSpaceEquiv N d k q) := by
      funext q
      simp only [Pi.sub_apply, hmean_pN_Y, sub_zero, φ]
      have hc1 : q.1 (Fin.castAdd 1 i) = baseY q.1 m₁ a₁ := baseY_symm_coord q.1 i
      have hc2 : q.1 (Fin.castAdd 1 j) = baseY q.1 m₂ a₂ := baseY_symm_coord q.1 j
      by_cases hcond : Real.exp (-baseS q.1) ≤ ∏ r : Fin N, f (baseY q.1 r, vecProdEquiv N k q.2 r) <;>
        simp [hc1, hc2, pN, epiLimitDensity, epiSpaceEquiv, hcond]
    have hφ_int : Integrable φ (volume.prod volume) :=
      (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mp (by
        change Integrable (fun q => φ (epiSpaceEquiv N d k q)) _
        rw [← hcomp]
        refine (hpN_mul_int (.inl (Fin.castAdd 1 i)) (.inl (Fin.castAdd 1 j))).congr (.of_forall fun q => ?_)
        simp [hmean_pN_Y])
    simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply]
    rw [hcomp, hmp.integral_comp (epiSpaceEquiv N d k).measurableEmbedding φ, integral_prod _ hφ_int]
    have hinner : ∀ w, (∫ s, φ (w, s)) = ((w m₁).1 a₁ * (w m₂).1 a₂) * ∏ r : Fin N, f (w r) := fun w => by
      dsimp [φ]; rw [integral_const_mul, (hL_s_int w).1]
    simp_rw [hinner]
    by_cases hm : m₁ = m₂
    · rw [← hm, hsingle_prod m₁ (fun x => x.1 a₁ * x.1 a₂), hf_covYY a₁ a₂]
      by_cases hij : i = j
      · subst hij; simp [a₁, a₂]
      · have ha : a₁ ≠ a₂ := fun heq => hij (finProdFinEquiv.symm.injective (Prod.ext hm heq))
        simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne ha]
    · rw [hpair_prod hm (fun x => x.1 a₁) (fun x => x.1 a₂), hf_meanY a₁, zero_mul]
      have hij : i ≠ j := fun heq => hm (congrArg Prod.fst (congrArg finProdFinEquiv.symm heq))
      simp [Matrix.one_apply_ne hij]
  have hcov_pN_ZZ : ∀ i j : Fin (N * k),
      LogConcaveEntropy278.jointCov pN (.inr i) (.inr j) =
        (1 : Matrix (Fin (N * k)) (Fin (N * k)) ℝ) i j := by
    intro i j
    set m₁ := (finProdFinEquiv.symm i).1; set b₁ := (finProdFinEquiv.symm i).2
    set m₂ := (finProdFinEquiv.symm j).1; set b₂ := (finProdFinEquiv.symm j).2
    have hmp := epiSpaceEquiv_preserving N d k
    let φ : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun t => ((t.1 m₁).2 b₁ * (t.1 m₂).2 b₂) *
        (if Real.exp (-t.2) ≤ ∏ r : Fin N, f (t.1 r) then Real.exp (-t.2) else 0)
    have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inr i) *
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inr j) * pN q) =
        fun q => φ (epiSpaceEquiv N d k q) := by
      funext q
      simp only [Pi.sub_apply, hmean_pN_Z, sub_zero, φ]
      have hc1 : q.2 i = vecProdEquiv N k q.2 m₁ b₁ := vecProdEquiv_symm_coord q.2 i
      have hc2 : q.2 j = vecProdEquiv N k q.2 m₂ b₂ := vecProdEquiv_symm_coord q.2 j
      by_cases hcond : Real.exp (-baseS q.1) ≤ ∏ r : Fin N, f (baseY q.1 r, vecProdEquiv N k q.2 r) <;>
        simp [hc1, hc2, pN, epiLimitDensity, epiSpaceEquiv, hcond]
    have hφ_int : Integrable φ (volume.prod volume) :=
      (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mp (by
        change Integrable (fun q => φ (epiSpaceEquiv N d k q)) _
        rw [← hcomp]
        refine (hpN_mul_int (.inr i) (.inr j)).congr (.of_forall fun q => ?_)
        simp [hmean_pN_Z])
    simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply]
    rw [hcomp, hmp.integral_comp (epiSpaceEquiv N d k).measurableEmbedding φ, integral_prod _ hφ_int]
    have hinner : ∀ w, (∫ s, φ (w, s)) = ((w m₁).2 b₁ * (w m₂).2 b₂) * ∏ r : Fin N, f (w r) := fun w => by
      dsimp [φ]; rw [integral_const_mul, (hL_s_int w).1]
    simp_rw [hinner]
    by_cases hm : m₁ = m₂
    · rw [← hm, hsingle_prod m₁ (fun x => x.2 b₁ * x.2 b₂), hf_covZZ b₁ b₂]
      by_cases hij : i = j
      · subst hij; simp [b₁, b₂]
      · have hb : b₁ ≠ b₂ := fun heq => hij (finProdFinEquiv.symm.injective (Prod.ext hm heq))
        simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hb]
    · rw [hpair_prod hm (fun x => x.2 b₁) (fun x => x.2 b₂), hf_meanZ b₁, zero_mul]
      have hij : i ≠ j := fun heq => hm (congrArg Prod.fst (congrArg finProdFinEquiv.symm heq))
      simp [Matrix.one_apply_ne hij]
  have hcov_pN_YZ : ∀ (i : Fin (N * d)) (j : Fin (N * k)),
      LogConcaveEntropy278.jointCov pN (.inl (Fin.castAdd 1 i)) (.inr j) = 0 := by
    intro i j
    set m₁ := (finProdFinEquiv.symm i).1; set a₁ := (finProdFinEquiv.symm i).2
    set m₂ := (finProdFinEquiv.symm j).1; set b₂ := (finProdFinEquiv.symm j).2
    have hmp := epiSpaceEquiv_preserving N d k
    let φ : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun t => ((t.1 m₁).1 a₁ * (t.1 m₂).2 b₂) *
        (if Real.exp (-t.2) ≤ ∏ r : Fin N, f (t.1 r) then Real.exp (-t.2) else 0)
    have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.castAdd 1 i)) *
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inr j) * pN q) =
        fun q => φ (epiSpaceEquiv N d k q) := by
      funext q
      simp only [Pi.sub_apply, hmean_pN_Y, hmean_pN_Z, sub_zero, φ]
      have hc1 : q.1 (Fin.castAdd 1 i) = baseY q.1 m₁ a₁ := baseY_symm_coord q.1 i
      have hc2 : q.2 j = vecProdEquiv N k q.2 m₂ b₂ := vecProdEquiv_symm_coord q.2 j
      by_cases hcond : Real.exp (-baseS q.1) ≤ ∏ r : Fin N, f (baseY q.1 r, vecProdEquiv N k q.2 r) <;>
        simp [hc1, hc2, pN, epiLimitDensity, epiSpaceEquiv, hcond]
    have hφ_int : Integrable φ (volume.prod volume) :=
      (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mp (by
        change Integrable (fun q => φ (epiSpaceEquiv N d k q)) _
        rw [← hcomp]
        refine (hpN_mul_int (.inl (Fin.castAdd 1 i)) (.inr j)).congr (.of_forall fun q => ?_)
        simp [hmean_pN_Y, hmean_pN_Z])
    simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply]
    rw [hcomp, hmp.integral_comp (epiSpaceEquiv N d k).measurableEmbedding φ, integral_prod _ hφ_int]
    have hinner : ∀ w, (∫ s, φ (w, s)) = ((w m₁).1 a₁ * (w m₂).2 b₂) * ∏ r : Fin N, f (w r) := fun w => by
      dsimp [φ]; rw [integral_const_mul, (hL_s_int w).1]
    simp_rw [hinner]
    by_cases hm : m₁ = m₂
    · rw [← hm, hsingle_prod m₁ (fun x => x.1 a₁ * x.2 b₂), hf_covYZ a₁ b₂]
    · rw [hpair_prod hm (fun x => x.1 a₁) (fun x => x.2 b₂), hf_meanY a₁, zero_mul]
  have hcov_pN_YS : ∀ i : Fin (N * d),
      LogConcaveEntropy278.jointCov pN (.inl (Fin.castAdd 1 i)) (.inl (Fin.natAdd (N * d) 0)) = uY i := by
    intro i
    set m := (finProdFinEquiv.symm i).1; set a := (finProdFinEquiv.symm i).2
    have hmp := epiSpaceEquiv_preserving N d k
    let φ : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun t => ((t.1 m).1 a * (t.2 - ((N : ℝ) * μV + 1))) *
        (if Real.exp (-t.2) ≤ ∏ r : Fin N, f (t.1 r) then Real.exp (-t.2) else 0)
    have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.castAdd 1 i)) *
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.natAdd (N * d) 0)) * pN q) =
        fun q => φ (epiSpaceEquiv N d k q) := by
      funext q
      simp only [Pi.sub_apply, hmean_pN_Y, hmean_pN_S, sub_zero, φ]
      have hc1 : q.1 (Fin.castAdd 1 i) = baseY q.1 m a := baseY_symm_coord q.1 i
      have hc2 : q.1 (Fin.natAdd (N * d) 0) = baseS q.1 := baseS_coord q.1
      by_cases hcond : Real.exp (-baseS q.1) ≤ ∏ r : Fin N, f (baseY q.1 r, vecProdEquiv N k q.2 r) <;>
        simp [hc1, hc2, pN, epiLimitDensity, epiSpaceEquiv, hcond]
    have hφ_int : Integrable φ (volume.prod volume) :=
      (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mp (by
        change Integrable (fun q => φ (epiSpaceEquiv N d k q)) _
        rw [← hcomp]
        have hsub : (fun q : Vec (N * d + 1) × Vec (N * k) =>
            (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.castAdd 1 i)) *
            (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.natAdd (N * d) 0)) * pN q) =
            fun q => Sum.elim q.1 q.2 (.inl (Fin.castAdd 1 i)) * Sum.elim q.1 q.2 (.inl (Fin.natAdd (N * d) 0)) * pN q -
              ((N : ℝ) * μV + 1) * (Sum.elim q.1 q.2 (.inl (Fin.castAdd 1 i)) * pN q) := by
          funext q; simp only [Pi.sub_apply, hmean_pN_Y, hmean_pN_S, sub_zero]; ring
        rw [hsub]
        exact (hpN_mul_int _ _).sub ((hpN_coord_int _).const_mul _))
    simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply]
    rw [hcomp, hmp.integral_comp (epiSpaceEquiv N d k).measurableEmbedding φ, integral_prod _ hφ_int]
    have hinner : ∀ w, (∫ s, φ (w, s)) =
        (∑ r : Fin N, ((w m).1 a * V (w r)) * ∏ t : Fin N, f (w t)) -
          ((N : ℝ) * μV) * ((w m).1 a * ∏ t : Fin N, f (w t)) := fun w => by
      have hsplit : (fun s => φ (w, s)) = fun s =>
          (w m).1 a * (s * (if Real.exp (-s) ≤ ∏ r : Fin N, f (w r) then Real.exp (-s) else 0)) -
          ((w m).1 a * ((N : ℝ) * μV + 1)) *
            (if Real.exp (-s) ≤ ∏ r : Fin N, f (w r) then Real.exp (-s) else 0) := by
        funext s; dsimp [φ]; ring
      rw [hsplit, integral_sub ((hL_s_int w).2.2.2.2.1.const_mul _) ((hL_s_int w).2.2.2.1.const_mul _),
        integral_const_mul, integral_const_mul, (hL_s_int w).2.1, (hL_s_int w).1]
      have hsum : (∑ r : Fin N, (w m).1 a * V (w r) * ∏ t : Fin N, f (w t)) =
          (w m).1 a * (∑ r : Fin N, V (w r)) * ∏ t : Fin N, f (w t) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum]; ring
    simp_rw [hinner]
    have hterm_int : ∀ r : Fin N, Integrable (fun w : Fin N → Vec d × Vec k =>
        ((w m).1 a * V (w r)) * ∏ t : Fin N, f (w t)) volume := fun r => by
      by_cases hr : r = m
      · subst hr
        have heq : (fun w : Fin N → Vec d × Vec k => ((w m).1 a * V (w m)) * ∏ t : Fin N, f (w t)) =
            fun w => ∏ t : Fin N, (if t = m then (w t).1 a * V (w t) * f (w t) else f (w t)) := by
          funext w
          rw [← Finset.mul_prod_erase Finset.univ (fun t => f (w t)) (Finset.mem_univ m),
            ← Finset.mul_prod_erase Finset.univ (fun t => if t = m then (w t).1 a * V (w t) * f (w t) else f (w t)) (Finset.mem_univ m)]
          simp only [↓reduceIte]
          have hrest : (∏ t ∈ Finset.univ.erase m, if t = m then (w t).1 a * V (w t) * f (w t) else f (w t)) =
              ∏ t ∈ Finset.univ.erase m, f (w t) :=
            Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
          rw [hrest]; ring
        rw [heq]
        exact hprod_int_of (fun t x => if t = m then x.1 a * V x * f x else f x)
          (fun t => by by_cases h : t = m <;> simp [h, hYV_int a, hf_law.integrable])
      · have heq : (fun w : Fin N → Vec d × Vec k => ((w m).1 a * V (w r)) * ∏ t : Fin N, f (w t)) =
            fun w => ∏ t : Fin N, (if t = m then (w t).1 a * f (w t) else if t = r then V (w t) * f (w t) else f (w t)) := by
          funext w
          have h1 : m ∈ Finset.univ := Finset.mem_univ m
          have h2 : r ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
          rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2,
            ← Finset.mul_prod_erase (s := Finset.univ)
              (f := fun t => if t = m then (w t).1 a * f (w t) else if t = r then V (w t) * f (w t) else f (w t)) h1,
            ← Finset.mul_prod_erase (s := Finset.univ.erase m)
              (f := fun t => if t = m then (w t).1 a * f (w t) else if t = r then V (w t) * f (w t) else f (w t)) h2]
          simp only [↓reduceIte, hr]
          have hrest : (∏ t ∈ (Finset.univ.erase m).erase r,
              if t = m then (w t).1 a * f (w t) else if t = r then V (w t) * f (w t) else f (w t)) =
              ∏ t ∈ (Finset.univ.erase m).erase r, f (w t) :=
            Finset.prod_congr rfl fun t ht => by
              have hne2 : t ≠ r := (Finset.mem_erase.mp ht).1
              have hne1 : t ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
              simp [hne1, hne2]
          rw [hrest]; ring
        rw [heq]
        exact hprod_int_of
          (fun t x => if t = m then x.1 a * f x else if t = r then V x * f x else f x)
          (fun t => by by_cases h1 : t = m <;> by_cases h2 : t = r <;> simp [h1, h2, hr, hY_int a, hV_int, hf_law.integrable])
    have hY_prod_int : Integrable (fun w : Fin N → Vec d × Vec k => (w m).1 a * ∏ t : Fin N, f (w t)) volume := by
      have heq : (fun w : Fin N → Vec d × Vec k => (w m).1 a * ∏ t : Fin N, f (w t)) =
          fun w => ∏ t : Fin N, (if t = m then (w t).1 a * f (w t) else f (w t)) := by
        funext w
        rw [← Finset.mul_prod_erase Finset.univ (fun t => f (w t)) (Finset.mem_univ m),
          ← Finset.mul_prod_erase Finset.univ (fun t => if t = m then (w t).1 a * f (w t) else f (w t)) (Finset.mem_univ m)]
        simp only [↓reduceIte, mul_assoc]
        congr 2; exact Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
      rw [heq]
      exact hprod_int_of (fun t x => if t = m then x.1 a * f x else f x)
        (fun t => by by_cases h : t = m <;> simp [h, hY_int a, hf_law.integrable])
    rw [integral_sub (integrable_finsetSum _ fun r _ => hterm_int r) (hY_prod_int.const_mul _),
      integral_const_mul, hsingle_prod m (fun x => x.1 a), hf_meanY a, mul_zero, sub_zero,
      integral_finsetSum _ fun r _ => hterm_int r]
    rw [Finset.sum_eq_single m]
    · rw [hsingle_prod m (fun x => x.1 a * V x)]
    · intro r _ hrm; rw [hpair_prod (Ne.symm hrm) (fun x => x.1 a) V, hf_meanY a, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hcov_pN_ZS : ∀ j : Fin (N * k),
      LogConcaveEntropy278.jointCov pN (.inr j) (.inl (Fin.natAdd (N * d) 0)) = uZ j := by
    intro j
    set m := (finProdFinEquiv.symm j).1; set b := (finProdFinEquiv.symm j).2
    have hmp := epiSpaceEquiv_preserving N d k
    let φ : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun t => ((t.1 m).2 b * (t.2 - ((N : ℝ) * μV + 1))) *
        (if Real.exp (-t.2) ≤ ∏ r : Fin N, f (t.1 r) then Real.exp (-t.2) else 0)
    have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inr j) *
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.natAdd (N * d) 0)) * pN q) =
        fun q => φ (epiSpaceEquiv N d k q) := by
      funext q
      simp only [Pi.sub_apply, hmean_pN_Z, hmean_pN_S, sub_zero, φ]
      have hc1 : q.2 j = vecProdEquiv N k q.2 m b := vecProdEquiv_symm_coord q.2 j
      have hc2 : q.1 (Fin.natAdd (N * d) 0) = baseS q.1 := baseS_coord q.1
      by_cases hcond : Real.exp (-baseS q.1) ≤ ∏ r : Fin N, f (baseY q.1 r, vecProdEquiv N k q.2 r) <;>
        simp [hc1, hc2, pN, epiLimitDensity, epiSpaceEquiv, hcond]
    have hφ_int : Integrable φ (volume.prod volume) :=
      (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mp (by
        change Integrable (fun q => φ (epiSpaceEquiv N d k q)) _
        rw [← hcomp]
        have hsub : (fun q : Vec (N * d + 1) × Vec (N * k) =>
            (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inr j) *
            (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.natAdd (N * d) 0)) * pN q) =
            fun q => Sum.elim q.1 q.2 (.inr j) * Sum.elim q.1 q.2 (.inl (Fin.natAdd (N * d) 0)) * pN q -
              ((N : ℝ) * μV + 1) * (Sum.elim q.1 q.2 (.inr j) * pN q) := by
          funext q; simp only [Pi.sub_apply, hmean_pN_Z, hmean_pN_S, sub_zero]; ring
        rw [hsub]
        exact (hpN_mul_int _ _).sub ((hpN_coord_int _).const_mul _))
    simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply]
    rw [hcomp, hmp.integral_comp (epiSpaceEquiv N d k).measurableEmbedding φ, integral_prod _ hφ_int]
    have hinner : ∀ w, (∫ s, φ (w, s)) =
        (∑ r : Fin N, ((w m).2 b * V (w r)) * ∏ t : Fin N, f (w t)) -
          ((N : ℝ) * μV) * ((w m).2 b * ∏ t : Fin N, f (w t)) := fun w => by
      have hsplit : (fun s => φ (w, s)) = fun s =>
          (w m).2 b * (s * (if Real.exp (-s) ≤ ∏ r : Fin N, f (w r) then Real.exp (-s) else 0)) -
          ((w m).2 b * ((N : ℝ) * μV + 1)) *
            (if Real.exp (-s) ≤ ∏ r : Fin N, f (w r) then Real.exp (-s) else 0) := by
        funext s; dsimp [φ]; ring
      rw [hsplit, integral_sub ((hL_s_int w).2.2.2.2.1.const_mul _) ((hL_s_int w).2.2.2.1.const_mul _),
        integral_const_mul, integral_const_mul, (hL_s_int w).2.1, (hL_s_int w).1]
      have hsum : (∑ r : Fin N, (w m).2 b * V (w r) * ∏ t : Fin N, f (w t)) =
          (w m).2 b * (∑ r : Fin N, V (w r)) * ∏ t : Fin N, f (w t) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum]; ring
    simp_rw [hinner]
    have hterm_int : ∀ r : Fin N, Integrable (fun w : Fin N → Vec d × Vec k =>
        ((w m).2 b * V (w r)) * ∏ t : Fin N, f (w t)) volume := fun r => by
      by_cases hr : r = m
      · subst hr
        have heq : (fun w : Fin N → Vec d × Vec k => ((w m).2 b * V (w m)) * ∏ t : Fin N, f (w t)) =
            fun w => ∏ t : Fin N, (if t = m then (w t).2 b * V (w t) * f (w t) else f (w t)) := by
          funext w
          rw [← Finset.mul_prod_erase Finset.univ (fun t => f (w t)) (Finset.mem_univ m),
            ← Finset.mul_prod_erase Finset.univ (fun t => if t = m then (w t).2 b * V (w t) * f (w t) else f (w t)) (Finset.mem_univ m)]
          simp only [↓reduceIte]
          have hrest : (∏ t ∈ Finset.univ.erase m, if t = m then (w t).2 b * V (w t) * f (w t) else f (w t)) =
              ∏ t ∈ Finset.univ.erase m, f (w t) :=
            Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
          rw [hrest]; ring
        rw [heq]
        exact hprod_int_of (fun t x => if t = m then x.2 b * V x * f x else f x)
          (fun t => by by_cases h : t = m <;> simp [h, hZV_int b, hf_law.integrable])
      · have heq : (fun w : Fin N → Vec d × Vec k => ((w m).2 b * V (w r)) * ∏ t : Fin N, f (w t)) =
            fun w => ∏ t : Fin N, (if t = m then (w t).2 b * f (w t) else if t = r then V (w t) * f (w t) else f (w t)) := by
          funext w
          have h1 : m ∈ Finset.univ := Finset.mem_univ m
          have h2 : r ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
          rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2,
            ← Finset.mul_prod_erase (s := Finset.univ)
              (f := fun t => if t = m then (w t).2 b * f (w t) else if t = r then V (w t) * f (w t) else f (w t)) h1,
            ← Finset.mul_prod_erase (s := Finset.univ.erase m)
              (f := fun t => if t = m then (w t).2 b * f (w t) else if t = r then V (w t) * f (w t) else f (w t)) h2]
          simp only [↓reduceIte, hr]
          have hrest : (∏ t ∈ (Finset.univ.erase m).erase r,
              if t = m then (w t).2 b * f (w t) else if t = r then V (w t) * f (w t) else f (w t)) =
              ∏ t ∈ (Finset.univ.erase m).erase r, f (w t) :=
            Finset.prod_congr rfl fun t ht => by
              have hne2 : t ≠ r := (Finset.mem_erase.mp ht).1
              have hne1 : t ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
              simp [hne1, hne2]
          rw [hrest]; ring
        rw [heq]
        exact hprod_int_of
          (fun t x => if t = m then x.2 b * f x else if t = r then V x * f x else f x)
          (fun t => by by_cases h1 : t = m <;> by_cases h2 : t = r <;> simp [h1, h2, hr, hZ_int b, hV_int, hf_law.integrable])
    have hZ_prod_int : Integrable (fun w : Fin N → Vec d × Vec k => (w m).2 b * ∏ t : Fin N, f (w t)) volume := by
      have heq : (fun w : Fin N → Vec d × Vec k => (w m).2 b * ∏ t : Fin N, f (w t)) =
          fun w => ∏ t : Fin N, (if t = m then (w t).2 b * f (w t) else f (w t)) := by
        funext w
        rw [← Finset.mul_prod_erase Finset.univ (fun t => f (w t)) (Finset.mem_univ m),
          ← Finset.mul_prod_erase Finset.univ (fun t => if t = m then (w t).2 b * f (w t) else f (w t)) (Finset.mem_univ m)]
        simp only [↓reduceIte, mul_assoc]
        congr 2; exact Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
      rw [heq]
      exact hprod_int_of (fun t x => if t = m then x.2 b * f x else f x)
        (fun t => by by_cases h : t = m <;> simp [h, hZ_int b, hf_law.integrable])
    rw [integral_sub (integrable_finsetSum _ fun r _ => hterm_int r) (hZ_prod_int.const_mul _),
      integral_const_mul, hsingle_prod m (fun x => x.2 b), hf_meanZ b, mul_zero, sub_zero,
      integral_finsetSum _ fun r _ => hterm_int r]
    rw [Finset.sum_eq_single m]
    · rw [hsingle_prod m (fun x => x.2 b * V x)]
    · intro r _ hrm; rw [hpair_prod (Ne.symm hrm) (fun x => x.2 b) V, hf_meanZ b, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hcov_pN_SS :
      LogConcaveEntropy278.jointCov pN (.inl (Fin.natAdd (N * d) 0)) (.inl (Fin.natAdd (N * d) 0)) =
        1 + (N : ℝ) * σVsq := by
    have hmp := epiSpaceEquiv_preserving N d k
    let φ : (Fin N → Vec d × Vec k) × ℝ → ℝ :=
      fun t => (t.2 - ((N : ℝ) * μV + 1)) ^ 2 *
        (if Real.exp (-t.2) ≤ ∏ r : Fin N, f (t.1 r) then Real.exp (-t.2) else 0)
    have hcomp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.natAdd (N * d) 0)) *
        (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.natAdd (N * d) 0)) * pN q) =
        fun q => φ (epiSpaceEquiv N d k q) := by
      funext q
      simp only [Pi.sub_apply, hmean_pN_S, φ, sq]
      have hc : q.1 (Fin.natAdd (N * d) 0) = baseS q.1 := baseS_coord q.1
      by_cases hcond : Real.exp (-baseS q.1) ≤ ∏ r : Fin N, f (baseY q.1 r, vecProdEquiv N k q.2 r) <;>
        simp [hc, pN, epiLimitDensity, epiSpaceEquiv, hcond]
    have hφ_int : Integrable φ (volume.prod volume) :=
      (hmp.integrable_comp_emb (epiSpaceEquiv N d k).measurableEmbedding).mp (by
        change Integrable (fun q => φ (epiSpaceEquiv N d k q)) _
        rw [← hcomp]
        have hsub : (fun q : Vec (N * d + 1) × Vec (N * k) =>
            (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.natAdd (N * d) 0)) *
            (Sum.elim q.1 q.2 - LogConcaveEntropy278.jointMean pN) (.inl (Fin.natAdd (N * d) 0)) * pN q) =
            fun q => (Sum.elim q.1 q.2 (.inl (Fin.natAdd (N * d) 0)) ^ 2 * pN q -
              (2 * ((N : ℝ) * μV + 1)) * (Sum.elim q.1 q.2 (.inl (Fin.natAdd (N * d) 0)) * pN q)) +
              ((N : ℝ) * μV + 1) ^ 2 * pN q := by
          funext q; simp only [Pi.sub_apply, hmean_pN_S]; ring
        rw [hsub]
        exact ((hpN_mom _).sub ((hpN_coord_int _).const_mul _)).add (hpN_int.const_mul _))
    simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply]
    rw [hcomp, hmp.integral_comp (epiSpaceEquiv N d k).measurableEmbedding φ, integral_prod _ hφ_int]
    have hinner : ∀ w, (∫ s, φ (w, s)) =
        (∏ t : Fin N, f (w t)) +
        ∑ m₁ : Fin N, ∑ m₂ : Fin N, ((V (w m₁) - μV) * (V (w m₂) - μV)) * ∏ t : Fin N, f (w t) := fun w => by
      have hsplit : (fun s => φ (w, s)) = fun s =>
          (s ^ 2 * (if Real.exp (-s) ≤ ∏ r : Fin N, f (w r) then Real.exp (-s) else 0) -
           (2 * ((N : ℝ) * μV + 1)) * (s * (if Real.exp (-s) ≤ ∏ r : Fin N, f (w r) then Real.exp (-s) else 0))) +
          ((N : ℝ) * μV + 1) ^ 2 * (if Real.exp (-s) ≤ ∏ r : Fin N, f (w r) then Real.exp (-s) else 0) := by
        funext s; dsimp [φ]; ring
      have h12 : Integrable (fun s =>
          s ^ 2 * (if Real.exp (-s) ≤ ∏ r : Fin N, f (w r) then Real.exp (-s) else 0) -
          (2 * ((N : ℝ) * μV + 1)) * (s * (if Real.exp (-s) ≤ ∏ r : Fin N, f (w r) then Real.exp (-s) else 0))) volume :=
        (hL_s_int w).2.2.2.2.2.sub ((hL_s_int w).2.2.2.2.1.const_mul _)
      rw [hsplit, integral_add h12 ((hL_s_int w).2.2.2.1.const_mul _),
        integral_sub (hL_s_int w).2.2.2.2.2 ((hL_s_int w).2.2.2.2.1.const_mul _),
        integral_const_mul, integral_const_mul,
        (hL_s_int w).2.2.1, (hL_s_int w).2.1, (hL_s_int w).1]
      have hsum_sq : (∑ m₁ : Fin N, ∑ m₂ : Fin N, ((V (w m₁) - μV) * (V (w m₂) - μV)) * ∏ t : Fin N, f (w t)) =
          ((∑ m : Fin N, V (w m)) - (N : ℝ) * μV) ^ 2 * ∏ t : Fin N, f (w t) := by
        have hdiff : (∑ m : Fin N, (V (w m) - μV)) = (∑ m : Fin N, V (w m)) - (N : ℝ) * μV := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← hdiff, sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum_sq]; ring
    simp_rw [hinner]
    have hVcent_int : Integrable (fun x : Vec d × Vec k => (V x - μV) * f x) (volume.prod volume) := by
      have heq : (fun x : Vec d × Vec k => (V x - μV) * f x) = fun x => V x * f x - μV * f x := by
        funext x; ring
      rw [heq]; exact hV_int.sub (hf_law.integrable.const_mul _)
    have hVcent_sq_int : Integrable (fun x : Vec d × Vec k => (V x - μV) ^ 2 * f x) (volume.prod volume) := by
      have heq : (fun x : Vec d × Vec k => (V x - μV) ^ 2 * f x) =
          fun x => (V x ^ 2 * f x - (2 * μV) * (V x * f x)) + μV ^ 2 * f x := by funext x; ring
      rw [heq]; exact (hVsq_int.sub (hV_int.const_mul _)).add (hf_law.integrable.const_mul _)
    have hVcent_mean : (∫ x : Vec d × Vec k, (V x - μV) * f x ∂volume.prod volume) = 0 := by
      have heq : (fun x : Vec d × Vec k => (V x - μV) * f x) = fun x => V x * f x - μV * f x := by
        funext x; ring
      rw [heq, integral_sub hV_int (hf_law.integrable.const_mul _), integral_const_mul,
        hf_law.mass, mul_one]; exact sub_self _
    have hprod_i : Integrable (fun w : Fin N → Vec d × Vec k => ∏ t : Fin N, f (w t)) volume :=
      hprod_int_of (fun _ => f) (fun _ => hf_law.integrable)
    have hpair_i : ∀ m₁ m₂ : Fin N, Integrable (fun w : Fin N → Vec d × Vec k =>
        ((V (w m₁) - μV) * (V (w m₂) - μV)) * ∏ t : Fin N, f (w t)) volume := fun m₁ m₂ => by
      by_cases hm : m₁ = m₂
      · subst hm
        have heq : (fun w : Fin N → Vec d × Vec k => ((V (w m₁) - μV) * (V (w m₁) - μV)) * ∏ t : Fin N, f (w t)) =
            fun w => ∏ t : Fin N, (if t = m₁ then (V (w t) - μV) ^ 2 * f (w t) else f (w t)) := by
          funext w
          rw [← sq, ← Finset.mul_prod_erase Finset.univ (fun t => f (w t)) (Finset.mem_univ m₁),
            ← Finset.mul_prod_erase Finset.univ (fun t => if t = m₁ then (V (w t) - μV) ^ 2 * f (w t) else f (w t)) (Finset.mem_univ m₁)]
          simp only [↓reduceIte, mul_assoc]
          congr 2; exact Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
        rw [heq]
        exact hprod_int_of (fun t x => if t = m₁ then (V x - μV) ^ 2 * f x else f x)
          (fun t => by by_cases h : t = m₁ <;> simp [h, hVcent_sq_int, hf_law.integrable])
      · have heq : (fun w : Fin N → Vec d × Vec k => ((V (w m₁) - μV) * (V (w m₂) - μV)) * ∏ t : Fin N, f (w t)) =
            fun w => ∏ t : Fin N, (if t = m₁ then (V (w t) - μV) * f (w t) else if t = m₂ then (V (w t) - μV) * f (w t) else f (w t)) := by
          funext w
          have h1 : m₁ ∈ Finset.univ := Finset.mem_univ m₁
          have h2 : m₂ ∈ Finset.univ.erase m₁ := Finset.mem_erase.mpr ⟨Ne.symm hm, Finset.mem_univ m₂⟩
          rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2,
            ← Finset.mul_prod_erase (s := Finset.univ)
              (f := fun t => if t = m₁ then (V (w t) - μV) * f (w t) else if t = m₂ then (V (w t) - μV) * f (w t) else f (w t)) h1,
            ← Finset.mul_prod_erase (s := Finset.univ.erase m₁)
              (f := fun t => if t = m₁ then (V (w t) - μV) * f (w t) else if t = m₂ then (V (w t) - μV) * f (w t) else f (w t)) h2]
          simp only [↓reduceIte, Ne.symm hm]
          have hrest : (∏ t ∈ (Finset.univ.erase m₁).erase m₂,
              if t = m₁ then (V (w t) - μV) * f (w t) else if t = m₂ then (V (w t) - μV) * f (w t) else f (w t)) =
              ∏ t ∈ (Finset.univ.erase m₁).erase m₂, f (w t) :=
            Finset.prod_congr rfl fun t ht => by
              have hne2 : t ≠ m₂ := (Finset.mem_erase.mp ht).1
              have hne1 : t ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
              simp [hne1, hne2]
          rw [hrest]; ring
        rw [heq]
        exact hprod_int_of
          (fun t x => if t = m₁ then (V x - μV) * f x else if t = m₂ then (V x - μV) * f x else f x)
          (fun t => by by_cases h1 : t = m₁ <;> by_cases h2 : t = m₂ <;> simp [h1, h2, hVcent_int, hf_law.integrable])
    rw [integral_add hprod_i (integrable_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hpair_i m₁ m₂),
      integral_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hpair_i m₁ m₂]
    have h1 : (∫ w : Fin N → Vec d × Vec k, ∏ t : Fin N, f (w t)) = 1 := by
      change (∫ w : Fin N → Vec d × Vec k, ∏ t : Fin N, f (w t) ∂Measure.pi fun _ => volume.prod volume) = 1
      rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin N) => f)]; simp [hf_law.mass]
    rw [h1]
    congr 1
    have hdiag : ∀ m₁ : Fin N,
        (∫ w : Fin N → Vec d × Vec k,
          ∑ m₂ : Fin N, ((V (w m₁) - μV) * (V (w m₂) - μV)) * ∏ t : Fin N, f (w t)) = σVsq := fun m₁ => by
      rw [integral_finsetSum _ fun m₂ _ => hpair_i m₁ m₂, Finset.sum_eq_single m₁]
      · rw [hsingle_prod m₁ (fun x => (V x - μV) * (V x - μV))]
        simp_rw [← sq]; rfl
      · intro m₂ _ hne
        rw [hpair_prod (Ne.symm hne) (fun x => V x - μV) (fun x => V x - μV), hVcent_mean, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ m₁) hm
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Explicit inverse of the base covariance block `C_BB` of `pN`, and `det (schurResidualCov pN)`:
  let C_BB : Matrix (Fin (N * d + 1)) (Fin (N * d + 1)) ℝ :=
    Matrix.of fun i j => LogConcaveEntropy278.jointCov pN (.inl i) (.inl j)
  let vN : ℝ := 1 + (N : ℝ) * σVsq - euclidNormSq uY
  have huY_norm : euclidNormSq uY = (N : ℝ) * euclidNormSq aY := by
    dsimp [euclidNormSq, uY]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul]
  have huZ_norm : euclidNormSq uZ = (N : ℝ) * euclidNormSq aZ := by
    dsimp [euclidNormSq, uZ]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hvN_ge : 1 + euclidNormSq uZ ≤ vN := by
    dsimp [vN]; rw [huY_norm, huZ_norm]
    have := mul_le_mul_of_nonneg_left hnorm_a_le (Nat.cast_nonneg N)
    linarith
  have hvN_pos : 0 < vN := by linarith [euclidNormSq_nonneg uZ]
  have hvN_le : vN ≤ 1 + (N : ℝ) * σVsq := by dsimp [vN]; linarith [euclidNormSq_nonneg uY]
  -- Explicit block inverse of `C_BB` in `Fin (N * d) ⊕ Fin 1` coordinates:
  let eB : Fin (N * d) ⊕ Fin 1 ≃ Fin (N * d + 1) := finSumFinEquiv
  let C_BB_blk : Matrix (Fin (N * d) ⊕ Fin 1) (Fin (N * d) ⊕ Fin 1) ℝ := C_BB.submatrix eB eB
  have hCBB_blk_eq : C_BB_blk = Matrix.fromBlocks
      (1 : Matrix (Fin (N * d)) (Fin (N * d)) ℝ)
      (Matrix.of fun i _ => uY i)
      (Matrix.of fun _ j => uY j)
      (Matrix.of fun _ _ => 1 + (N : ℝ) * σVsq) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [C_BB_blk, C_BB, eB, finSumFinEquiv] using hcov_pN_YY i j
    · have h0 : j = 0 := Subsingleton.elim _ _
      subst h0
      simpa [C_BB_blk, C_BB, eB, finSumFinEquiv] using hcov_pN_YS i
    · have h0 : i = 0 := Subsingleton.elim _ _
      subst h0
      have hsym : LogConcaveEntropy278.jointCov pN (.inl (Fin.natAdd (N * d) 0)) (.inl (Fin.castAdd 1 j)) =
          LogConcaveEntropy278.jointCov pN (.inl (Fin.castAdd 1 j)) (.inl (Fin.natAdd (N * d) 0)) := by
        simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply]
        congr 1; funext q; ring
      simpa [C_BB_blk, C_BB, eB, finSumFinEquiv, hsym] using hcov_pN_YS j
    · have h0i : i = 0 := Subsingleton.elim _ _
      have h0j : j = 0 := Subsingleton.elim _ _
      subst h0i; subst h0j
      simpa [C_BB_blk, C_BB, eB, finSumFinEquiv] using hcov_pN_SS
  let R_blk : Matrix (Fin (N * d) ⊕ Fin 1) (Fin (N * d) ⊕ Fin 1) ℝ := Matrix.fromBlocks
    (1 + vN⁻¹ • Matrix.of fun i j => uY i * uY j)
    (Matrix.of fun i _ => -vN⁻¹ * uY i)
    (Matrix.of fun _ j => -vN⁻¹ * uY j)
    (Matrix.of fun _ _ => vN⁻¹)
  have hCBB_mul_R : C_BB_blk * R_blk = 1 := by
    rw [hCBB_blk_eq]
    dsimp [R_blk]
    rw [Matrix.fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_mul,
        Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply]
      by_cases h : i = j <;> simp [h] <;> ring
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.one_mul, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
      ring
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.one_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one, reduceCtorEq, ↓reduceIte]
      have h1 : (∑ x : Fin (N * d), uY x * ((if x = j then (1 : ℝ) else 0) + vN⁻¹ * (uY x * uY j))) =
          uY j + vN⁻¹ * euclidNormSq uY * uY j := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        congr 1
        simp only [euclidNormSq, sq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1]
      have hvN_def : 1 + (N : ℝ) * σVsq = vN + euclidNormSq uY := by dsimp [vN]; ring
      rw [hvN_def]; field_simp [hvN_pos.ne']; ring
    · have h0i : i = 0 := Subsingleton.elim _ _
      have h0j : j = 0 := Subsingleton.elim _ _
      subst h0i; subst h0j
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_one, Matrix.one_apply_eq]
      have hsum : (∑ x : Fin (N * d), uY x * (-vN⁻¹ * uY x)) = -vN⁻¹ * euclidNormSq uY := by
        simp only [euclidNormSq, sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsum]
      have hvN_def : 1 + (N : ℝ) * σVsq = vN + euclidNormSq uY := by dsimp [vN]; ring
      rw [hvN_def]; field_simp [hvN_pos.ne']; ring
  have hCBB_det_ne : C_BB.det ≠ 0 := by
    have h1 : C_BB_blk.det ≠ 0 := by
      intro h0
      have hmul := congrArg Matrix.det hCBB_mul_R
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hmul
      exact zero_ne_one hmul
    intro h0
    apply h1
    have hre := Matrix.det_reindex_self eB.symm C_BB
    simp only [Matrix.reindex_apply, Equiv.symm_symm] at hre
    rwa [hre]
  have hCBB_inv : C_BB⁻¹ = R_blk.submatrix eB.symm eB.symm := by
    have hblk_inv : C_BB_blk⁻¹ = R_blk := Matrix.inv_eq_right_inv hCBB_mul_R
    have hsub := submatrix_inv_equiv eB C_BB hCBB_det_ne
    rw [hblk_inv] at hsub
    ext i j
    have := congrFun (congrFun hsub (eB.symm i)) (eB.symm j)
    simpa using this.symm
  -- Explicit formula for `schurResidualCov pN` and its determinant!
  have hschur_pN : schurResidualCov pN =
      1 - vN⁻¹ • Matrix.of (fun i j : Fin (N * k) => uZ i * uZ j) := by
    ext i j
    dsimp [schurResidualCov]
    change LogConcaveEntropy278.jointCov pN (.inr i) (.inr j) -
        ((Matrix.of fun a b => LogConcaveEntropy278.jointCov pN (.inr a) (.inl b)) * C_BB⁻¹ *
          (Matrix.of fun a b => LogConcaveEntropy278.jointCov pN (.inl a) (.inr b))) i j = _
    rw [hcov_pN_ZZ i j, hCBB_inv]
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    congr 1
    rw [Fin.sum_univ_add]
    have hfirst0 : (∑ x : Fin (N * d),
        (∑ x_1 : Fin (N * d + 1), LogConcaveEntropy278.jointCov pN (.inr i) (.inl x_1) *
          R_blk (eB.symm x_1) (eB.symm (Fin.castAdd 1 x))) *
          LogConcaveEntropy278.jointCov pN (.inl (Fin.castAdd 1 x)) (.inr j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hcov_pN_YZ x j, mul_zero]
    rw [hfirst0, zero_add, Fin.sum_univ_one]
    have hSZ : LogConcaveEntropy278.jointCov pN (.inl (Fin.natAdd (N * d) 0)) (.inr j) = uZ j := by
      have hsym : LogConcaveEntropy278.jointCov pN (.inl (Fin.natAdd (N * d) 0)) (.inr j) =
          LogConcaveEntropy278.jointCov pN (.inr j) (.inl (Fin.natAdd (N * d) 0)) := by
        simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply]
        congr 1; funext q; ring
      rw [hsym, hcov_pN_ZS j]
    rw [hSZ, Fin.sum_univ_add]
    have hinner0 : (∑ x : Fin (N * d),
        LogConcaveEntropy278.jointCov pN (.inr i) (.inl (Fin.castAdd 1 x)) *
          R_blk (eB.symm (Fin.castAdd 1 x)) (eB.symm (Fin.natAdd (N * d) 0))) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hsym : LogConcaveEntropy278.jointCov pN (.inr i) (.inl (Fin.castAdd 1 x)) =
            LogConcaveEntropy278.jointCov pN (.inl (Fin.castAdd 1 x)) (.inr i) := by
          simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply]
          congr 1; funext q; ring
        rw [hsym, hcov_pN_YZ x i, zero_mul]
    rw [hinner0, zero_add, Fin.sum_univ_one, hcov_pN_ZS i]
    have heB_s : eB.symm (Fin.natAdd (N * d) 0) = .inr 0 := by
      apply eB.injective; simp [eB, finSumFinEquiv]
    rw [heB_s]
    simp only [R_blk, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    ring
  have hdet_pN_ge : 1 / (1 + (N : ℝ) * σVsq) ≤ (schurResidualCov pN).det := by
    rw [hschur_pN, det_one_sub_rankOne]
    have h1 : 1 - vN⁻¹ * euclidNormSq uZ = (vN - euclidNormSq uZ) / vN := by
      field_simp [hvN_pos.ne']
    rw [h1]
    calc 1 / (1 + (N : ℝ) * σVsq)
        ≤ 1 / vN := one_div_le_one_div_of_le hvN_pos hvN_le
      _ ≤ (vN - euclidNormSq uZ) / vN :=
          div_le_div_of_nonneg_right (by linarith) hvN_pos.le
  -- Now consider the sequence of truncated convex bodies `K_j := epiBody f N (j : ℝ)` for large `j : ℕ`!
  obtain ⟨j₀, hj₀⟩ := isConvexBody_epiBody hf.logLaw hN
  let ZB : ℕ → ℝ := fun j =>
    ∫ u : Vec (N * d + 1), (baseProj (epiBody f N (j : ℝ))).indicator (fun u => Real.exp (-baseS u)) u
  let pB : ℕ → Vec (N * d + 1) → ℝ := fun j u =>
    if u ∈ baseProj (epiBody f N (j : ℝ)) then (ZB j)⁻¹ * Real.exp (-baseS u) else 0
  let IN : ℕ → ℝ := fun j =>
    ∫ q : Vec (N * d + 1) × Vec (N * k),
      (if baseS q.1 ≤ (j : ℝ) then pN q else 0) ∂volume.prod volume
  -- `ZB j → R^N > 0` and `IN j → 1`:
  have hR_pos : 0 < shadowIntegral f := shadowIntegral_pos hf.logLaw
  have hZB_tendsto : Tendsto ZB atTop (𝓝 ((shadowIntegral f) ^ N)) :=
    (epi_base_integral_eq_and_tendsto hf.logLaw hN).2
  have hIN_tendsto : Tendsto IN atTop (𝓝 1) := by
    rw [← hpN_mass]
    refine tendsto_integral_of_dominated_convergence pN ?_ hpN_int ?_ ?_
    · intro j
      exact (hpN_meas.ite (measurableSet_le ((baseS_continuous N d).measurable.comp measurable_fst)
        measurable_const) measurable_const).aestronglyMeasurable
    · intro j
      refine .of_forall fun q => ?_
      rw [Real.norm_of_nonneg (by split_ifs; exacts [hpN_nn q, le_rfl])]
      split_ifs; exacts [le_rfl, hpN_nn q]
    · refine .of_forall fun q => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (max (baseS q.1) 0)) fun j hj => ?_
      have hle : baseS q.1 ≤ (j : ℝ) :=
        (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast hj))
      rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
  -- For eventually all `j`, `j₀ ≤ j`, `0 < ZB j`, `1 / 2 ≤ IN j`, `IsBaseTilt`, and `M₁_j = IN j / ZB j`:
  have hev_j : ∀ᶠ j : ℕ in atTop,
      j₀ ≤ (j : ℝ) ∧ 0 < ZB j ∧ (1 / 2 : ℝ) ≤ IN j := by
    have h1 : ∀ᶠ j : ℕ in atTop, j₀ ≤ (j : ℝ) :=
      Filter.eventually_atTop.mpr ⟨Nat.ceil (max j₀ 0), fun j hj =>
        (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast hj))⟩
    have h2 : ∀ᶠ j : ℕ in atTop, 0 < ZB j :=
      hZB_tendsto.eventually (Ioi_mem_nhds (pow_pos hR_pos N))
    have h3 : ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) < IN j :=
      hIN_tendsto.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [h1, h2, h3] with j h1 h2 h3
    exact ⟨h1, h2, h3.le⟩
  -- For `j` satisfying `hev_j`, check `IsBaseTilt`, `M₁ = IN j / ZB j`, and `fiberJointDensity = (IN j)⁻¹ * 1_{s ≤ j} * pN`:
  have hpj_eq : ∀ j : ℕ, j₀ ≤ (j : ℝ) → 0 < ZB j → (1 / 2 : ℝ) ≤ IN j →
      IsBaseTilt (baseProj (epiBody f N (j : ℝ))) (epiTiltVec N d) (ZB j) (pB j) ∧
      fiberMoment (epiBody f N (j : ℝ)) (pB j) 1 = IN j / ZB j ∧
      fiberJointDensity (epiBody f N (j : ℝ)) (pB j) (fiberMoment (epiBody f N (j : ℝ)) (pB j) 1) =
        fun q => (IN j)⁻¹ * (if baseS q.1 ≤ (j : ℝ) then pN q else 0) := by
    intro j hj hZB_pos hIN_ge
    have hK_j := hj₀ (j : ℝ) hj
    have hIN_pos : 0 < IN j := lt_of_lt_of_le (by norm_num) hIN_ge
    have hpB_tilt : IsBaseTilt (baseProj (epiBody f N (j : ℝ))) (epiTiltVec N d) (ZB j) (pB j) := by
      refine ⟨hZB_pos, fun u hu => ?_, fun u hu => ?_, ?_⟩
      · dsimp [pB]; rw [ite_eq_left_iff.mpr (fun h => absurd hu h), dot_epiTiltVec]
      · dsimp [pB]; exact ite_eq_right_iff.mpr (fun h => absurd h hu)
      · have heq : pB j = fun u => (ZB j)⁻¹ *
            (baseProj (epiBody f N (j : ℝ))).indicator (fun u => Real.exp (-baseS u)) u := by
          funext u; dsimp [pB]; by_cases hu : u ∈ baseProj (epiBody f N (j : ℝ)) <;> simp [hu]
        rw [heq, integral_const_mul, inv_mul_cancel₀ hZB_pos.ne']
    have hM1_j : fiberMoment (epiBody f N (j : ℝ)) (pB j) 1 = IN j / ZB j := by
      dsimp [fiberMoment, IN]
      simp_rw [pow_one]
      have hfn : (fun u : Vec (N * d + 1) => fiberVol (epiBody f N (j : ℝ)) u * pB j u) =
          fun u => (ZB j)⁻¹ * ∫ v : Vec (N * k), (if baseS u ≤ (j : ℝ) then pN (u, v) else 0) := by
        funext u
        rw [fiberVol_eq_integral hK_j u]
        by_cases hu : u ∈ baseProj (epiBody f N (j : ℝ))
        · dsimp [pB]
          rw [ite_eq_left_iff.mpr (fun h => absurd hu h), ← integral_mul_const, ← integral_const_mul]
          congr 1; funext v
          by_cases huv : (u, v) ∈ epiBody f N (j : ℝ)
          · rw [Set.indicator_of_mem huv, ite_eq_left_iff.mpr (fun h => absurd huv.1 h)]
            dsimp [pN, epiLimitDensity]
            rw [ite_eq_left_iff.mpr (fun h => absurd huv.2 h)]; ring
          · rw [Set.indicator_of_notMem huv, zero_mul]
            by_cases hs : baseS u ≤ (j : ℝ)
            · have hnot2 : ¬ Real.exp (-baseS u) ≤ ∏ i : Fin N, f (baseY u i, vecProdEquiv N k v i) :=
                fun h2 => huv ⟨hs, h2⟩
              dsimp [pN, epiLimitDensity]
              rw [ite_eq_left_iff.mpr (fun h => absurd hs h),
                ite_eq_right_iff.mpr (fun h => absurd h hnot2), mul_zero]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hs), mul_zero]
        · dsimp [pB]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hu), mul_zero]
          have h0 : (fun v : Vec (N * k) => if baseS u ≤ (j : ℝ) then pN (u, v) else 0) = fun _ => 0 := by
            funext v
            by_cases hs : baseS u ≤ (j : ℝ)
            · have hnot2 : ¬ Real.exp (-baseS u) ≤ ∏ i : Fin N, f (baseY u i, vecProdEquiv N k v i) :=
                fun h2 => hu ⟨(u, v), ⟨hs, h2⟩, rfl⟩
              dsimp [pN, epiLimitDensity]
              rw [ite_eq_left_iff.mpr (fun h => absurd hs h),
                ite_eq_right_iff.mpr (fun h => absurd h hnot2)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]
          rw [h0, integral_zero, mul_zero]
      rw [hfn, integral_const_mul]
      have hint_j : Integrable (fun q : Vec (N * d + 1) × Vec (N * k) =>
          if baseS q.1 ≤ (j : ℝ) then pN q else 0) (volume.prod volume) :=
        hpN_int.mono' (hpN_meas.ite
          (measurableSet_le ((baseS_continuous N d).measurable.comp measurable_fst) measurable_const)
          measurable_const).aestronglyMeasurable
          (.of_forall fun q => by
            rw [Real.norm_of_nonneg (by split_ifs; exacts [hpN_nn q, le_rfl])]
            split_ifs; exacts [le_rfl, hpN_nn q])
      rw [← integral_prod _ hint_j, div_eq_inv_mul]
    refine ⟨hpB_tilt, hM1_j, ?_⟩
    funext q
    rw [hM1_j]
    unfold fiberJointDensity
    by_cases hq : q ∈ epiBody f N (j : ℝ)
    · have hu : q.1 ∈ baseProj (epiBody f N (j : ℝ)) := ⟨q, hq, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hq h), ite_eq_left_iff.mpr (fun h => absurd hq.1 h)]
      dsimp [pB, pN, epiLimitDensity]
      rw [ite_eq_left_iff.mpr (fun h => absurd hu h), ite_eq_left_iff.mpr (fun h => absurd hq.2 h)]
      field_simp [hZB_pos.ne', hIN_pos.ne']
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hq)]
      by_cases hs : baseS q.1 ≤ (j : ℝ)
      · have hnot2 : ¬ Real.exp (-baseS q.1) ≤ ∏ i : Fin N, f (baseY q.1 i, vecProdEquiv N k q.2 i) :=
          fun h2 => hq ⟨hs, h2⟩
        dsimp [pN, epiLimitDensity]
        rw [ite_eq_left_iff.mpr (fun h => absurd hs h),
          ite_eq_right_iff.mpr (fun h => absurd h hnot2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hs), mul_zero]
  -- Define `pj j q := (IN j)⁻¹ * (if baseS q.1 ≤ j then pN q else 0)` and prove `schurResidualCov (pj j) → schurResidualCov pN`!
  let pj : ℕ → Vec (N * d + 1) × Vec (N * k) → ℝ :=
    fun j q => (IN j)⁻¹ * (if baseS q.1 ≤ (j : ℝ) then pN q else 0)
  have hpj_mean_tendsto : ∀ idx : Fin (N * d + 1) ⊕ Fin (N * k),
      Tendsto (fun j : ℕ => LogConcaveEntropy278.jointMean (pj j) idx) atTop
        (𝓝 (LogConcaveEntropy278.jointMean pN idx)) := by
    intro idx
    have hfn : ∀ j : ℕ, LogConcaveEntropy278.jointMean (pj j) idx =
        (IN j)⁻¹ * ∫ q : Vec (N * d + 1) × Vec (N * k),
          (if baseS q.1 ≤ (j : ℝ) then Sum.elim q.1 q.2 idx * pN q else 0) ∂volume.prod volume := fun j => by
      dsimp [LogConcaveEntropy278.jointMean, pj]
      rw [← integral_const_mul]
      congr 1; funext q; split_ifs <;> ring
    simp_rw [hfn]
    have hmul1 : LogConcaveEntropy278.jointMean pN idx = 1⁻¹ * LogConcaveEntropy278.jointMean pN idx := by
      simp
    rw [hmul1]
    refine Tendsto.mul (hIN_tendsto.inv₀ one_ne_zero) ?_
    refine tendsto_integral_of_dominated_convergence
      (fun q => |Sum.elim q.1 q.2 idx * pN q|) ?_ (hpN_coord_int idx).abs ?_ ?_
    · intro j
      have hm : Measurable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 idx) := by
        cases idx with
        | inl a => exact (measurable_pi_apply a).comp measurable_fst
        | inr b => exact (measurable_pi_apply b).comp measurable_snd
      exact ((hm.mul hpN_meas).ite
        (measurableSet_le ((baseS_continuous N d).measurable.comp measurable_fst) measurable_const)
        measurable_const).aestronglyMeasurable
    · intro j
      refine .of_forall fun q => ?_
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact abs_nonneg _
    · refine .of_forall fun q => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (max (baseS q.1) 0)) fun j hj => ?_
      have hle : baseS q.1 ≤ (j : ℝ) :=
        (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast hj))
      rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
  have hpj_cov_tendsto : ∀ idx₁ idx₂ : Fin (N * d + 1) ⊕ Fin (N * k),
      Tendsto (fun j : ℕ => LogConcaveEntropy278.jointCov (pj j) idx₁ idx₂) atTop
        (𝓝 (LogConcaveEntropy278.jointCov pN idx₁ idx₂)) := by
    intro idx₁ idx₂
    -- `Cov(X_1, X_2) = E[X_1 X_2] - E[X_1] E[X_2]` for `pj j` (when `j` large so `∫ pj j = 1`) and `pN`:
    have hcov_expand : ∀ j : ℕ, (1 / 2 : ℝ) ≤ IN j →
        LogConcaveEntropy278.jointCov (pj j) idx₁ idx₂ =
          (IN j)⁻¹ * (∫ q : Vec (N * d + 1) × Vec (N * k),
            (if baseS q.1 ≤ (j : ℝ) then Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q else 0)
            ∂volume.prod volume) -
          LogConcaveEntropy278.jointMean (pj j) idx₁ * LogConcaveEntropy278.jointMean (pj j) idx₂ := by
      intro j hj_ge
      have hIN_pos : 0 < IN j := lt_of_lt_of_le (by norm_num) hj_ge
      have hpj_int_0 : Integrable (pj j) (volume.prod volume) :=
        (hpN_int.mono' (hpN_meas.ite
          (measurableSet_le ((baseS_continuous N d).measurable.comp measurable_fst) measurable_const)
          measurable_const).aestronglyMeasurable
          (.of_forall fun q => by
            rw [Real.norm_of_nonneg (by split_ifs; exacts [hpN_nn q, le_rfl])]
            split_ifs; exacts [le_rfl, hpN_nn q])).const_mul _
      have hpj_mass : (∫ q, pj j q ∂volume.prod volume) = 1 := by
        dsimp [pj]; rw [integral_const_mul]
        change (IN j)⁻¹ * IN j = 1
        exact inv_mul_cancel₀ hIN_pos.ne'
      have hpj_int_1 : ∀ idx, Integrable (fun q => Sum.elim q.1 q.2 idx * pj j q) (volume.prod volume) := fun idx => by
        have hm : Measurable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 idx) := by
          cases idx with
          | inl a => exact (measurable_pi_apply a).comp measurable_fst
          | inr b => exact (measurable_pi_apply b).comp measurable_snd
        refine ((hpN_coord_int idx).abs.const_mul (IN j)⁻¹).mono'
          (hm.mul ((hpN_meas.ite
            (measurableSet_le ((baseS_continuous N d).measurable.comp measurable_fst) measurable_const)
            measurable_const).const_mul _)).aestronglyMeasurable
          (.of_forall fun q => ?_)
        dsimp [pj]
        split_ifs
        · rw [show Sum.elim q.1 q.2 idx * ((IN j)⁻¹ * pN q) =
            (IN j)⁻¹ * (Sum.elim q.1 q.2 idx * pN q) by ring, abs_mul, abs_of_pos (inv_pos.mpr hIN_pos)]
        · rw [mul_zero, mul_zero, abs_zero]
          exact mul_nonneg (inv_pos.mpr hIN_pos).le (abs_nonneg _)
      have hpj_int_2 : Integrable (fun q => Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pj j q)
          (volume.prod volume) := by
        have hm1 : Measurable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 idx₁) := by
          cases idx₁ with
          | inl a => exact (measurable_pi_apply a).comp measurable_fst
          | inr b => exact (measurable_pi_apply b).comp measurable_snd
        have hm2 : Measurable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 idx₂) := by
          cases idx₂ with
          | inl a => exact (measurable_pi_apply a).comp measurable_fst
          | inr b => exact (measurable_pi_apply b).comp measurable_snd
        refine ((hpN_mul_int idx₁ idx₂).abs.const_mul (IN j)⁻¹).mono'
          ((hm1.mul hm2).mul ((hpN_meas.ite
            (measurableSet_le ((baseS_continuous N d).measurable.comp measurable_fst) measurable_const)
            measurable_const).const_mul _)).aestronglyMeasurable
          (.of_forall fun q => ?_)
        dsimp [pj]
        split_ifs
        · rw [show Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * ((IN j)⁻¹ * pN q) =
            (IN j)⁻¹ * (Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q) by ring,
            abs_mul, abs_of_pos (inv_pos.mpr hIN_pos)]
        · rw [mul_zero, mul_zero, abs_zero]
          exact mul_nonneg (inv_pos.mpr hIN_pos).le (abs_nonneg _)
      simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply, Pi.sub_apply]
      set μ₁ := LogConcaveEntropy278.jointMean (pj j) idx₁
      set μ₂ := LogConcaveEntropy278.jointMean (pj j) idx₂
      have hexp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
          (Sum.elim q.1 q.2 idx₁ - μ₁) * (Sum.elim q.1 q.2 idx₂ - μ₂) * pj j q) =
          fun q => ((Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pj j q -
            μ₂ * (Sum.elim q.1 q.2 idx₁ * pj j q)) -
            μ₁ * (Sum.elim q.1 q.2 idx₂ * pj j q)) + (μ₁ * μ₂) * pj j q := by funext q; ring
      have h12 : Integrable (fun q : Vec (N * d + 1) × Vec (N * k) =>
          Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pj j q -
            μ₂ * (Sum.elim q.1 q.2 idx₁ * pj j q)) (volume.prod volume) :=
        hpj_int_2.sub ((hpj_int_1 idx₁).const_mul μ₂)
      have h123 : Integrable (fun q : Vec (N * d + 1) × Vec (N * k) =>
          (Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pj j q -
            μ₂ * (Sum.elim q.1 q.2 idx₁ * pj j q)) -
            μ₁ * (Sum.elim q.1 q.2 idx₂ * pj j q)) (volume.prod volume) :=
        h12.sub ((hpj_int_1 idx₂).const_mul μ₁)
      rw [hexp, integral_add h123 (hpj_int_0.const_mul _), integral_sub h12 ((hpj_int_1 idx₂).const_mul _),
        integral_sub hpj_int_2 ((hpj_int_1 idx₁).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hpj_mass]
      have h2nd : (∫ q, Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pj j q ∂volume.prod volume) =
          (IN j)⁻¹ * ∫ q, (if baseS q.1 ≤ (j : ℝ) then Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q else 0)
            ∂volume.prod volume := by
        rw [← integral_const_mul]; congr 1; funext q; dsimp [pj]; split_ifs <;> ring
      rw [h2nd]
      change _ - μ₂ * μ₁ - μ₁ * μ₂ + μ₁ * μ₂ * 1 = _
      ring
    have hcov_pN_expand : LogConcaveEntropy278.jointCov pN idx₁ idx₂ =
        (∫ q : Vec (N * d + 1) × Vec (N * k),
          Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q ∂volume.prod volume) -
        LogConcaveEntropy278.jointMean pN idx₁ * LogConcaveEntropy278.jointMean pN idx₂ := by
      simp only [LogConcaveEntropy278.jointCov, Matrix.of_apply, Pi.sub_apply]
      set μ₁ := LogConcaveEntropy278.jointMean pN idx₁
      set μ₂ := LogConcaveEntropy278.jointMean pN idx₂
      have hexp : (fun q : Vec (N * d + 1) × Vec (N * k) =>
          (Sum.elim q.1 q.2 idx₁ - μ₁) * (Sum.elim q.1 q.2 idx₂ - μ₂) * pN q) =
          fun q => ((Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q -
            μ₂ * (Sum.elim q.1 q.2 idx₁ * pN q)) -
            μ₁ * (Sum.elim q.1 q.2 idx₂ * pN q)) + (μ₁ * μ₂) * pN q := by funext q; ring
      have h12 : Integrable (fun q : Vec (N * d + 1) × Vec (N * k) =>
          Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q -
            μ₂ * (Sum.elim q.1 q.2 idx₁ * pN q)) (volume.prod volume) :=
        (hpN_mul_int idx₁ idx₂).sub ((hpN_coord_int idx₁).const_mul μ₂)
      have h123 : Integrable (fun q : Vec (N * d + 1) × Vec (N * k) =>
          (Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q -
            μ₂ * (Sum.elim q.1 q.2 idx₁ * pN q)) -
            μ₁ * (Sum.elim q.1 q.2 idx₂ * pN q)) (volume.prod volume) :=
        h12.sub ((hpN_coord_int idx₂).const_mul μ₁)
      rw [hexp, integral_add h123 (hpN_int.const_mul _), integral_sub h12 ((hpN_coord_int idx₂).const_mul _),
        integral_sub (hpN_mul_int idx₁ idx₂) ((hpN_coord_int idx₁).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hpN_mass]
      change _ - μ₂ * μ₁ - μ₁ * μ₂ + μ₁ * μ₂ * 1 = _
      ring
    have htend_rhs : Tendsto (fun j : ℕ =>
        (IN j)⁻¹ * (∫ q : Vec (N * d + 1) × Vec (N * k),
          (if baseS q.1 ≤ (j : ℝ) then Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q else 0)
          ∂volume.prod volume) -
        LogConcaveEntropy278.jointMean (pj j) idx₁ * LogConcaveEntropy278.jointMean (pj j) idx₂)
        atTop (𝓝 (LogConcaveEntropy278.jointCov pN idx₁ idx₂)) := by
      rw [hcov_pN_expand]
      have h1 : Tendsto (fun j : ℕ => (IN j)⁻¹ * (∫ q : Vec (N * d + 1) × Vec (N * k),
          (if baseS q.1 ≤ (j : ℝ) then Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q else 0)
          ∂volume.prod volume)) atTop
          (𝓝 (1⁻¹ * ∫ q : Vec (N * d + 1) × Vec (N * k),
            Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q ∂volume.prod volume)) := by
        refine Tendsto.mul (hIN_tendsto.inv₀ one_ne_zero) ?_
        refine tendsto_integral_of_dominated_convergence
          (fun q => |Sum.elim q.1 q.2 idx₁ * Sum.elim q.1 q.2 idx₂ * pN q|) ?_
          (hpN_mul_int idx₁ idx₂).abs ?_ ?_
        · intro j
          have hm1 : Measurable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 idx₁) := by
            cases idx₁ with
            | inl a => exact (measurable_pi_apply a).comp measurable_fst
            | inr b => exact (measurable_pi_apply b).comp measurable_snd
          have hm2 : Measurable (fun q : Vec (N * d + 1) × Vec (N * k) => Sum.elim q.1 q.2 idx₂) := by
            cases idx₂ with
            | inl a => exact (measurable_pi_apply a).comp measurable_fst
            | inr b => exact (measurable_pi_apply b).comp measurable_snd
          exact (((hm1.mul hm2).mul hpN_meas).ite
            (measurableSet_le ((baseS_continuous N d).measurable.comp measurable_fst) measurable_const)
            measurable_const).aestronglyMeasurable
        · intro j
          refine .of_forall fun q => ?_
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact abs_nonneg _
        · refine .of_forall fun q => ?_
          refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (max (baseS q.1) 0)) fun j hj => ?_
          have hle : baseS q.1 ≤ (j : ℝ) :=
            (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast hj))
          rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
      rw [inv_one, one_mul] at h1
      exact h1.sub ((hpj_mean_tendsto idx₁).mul (hpj_mean_tendsto idx₂))
    refine htend_rhs.congr' ?_
    filter_upwards [hev_j] with j ⟨_, _, hIN_ge⟩
    exact (hcov_expand j hIN_ge).symm
  -- Hence `schurResidualCov (pj j) → schurResidualCov pN` and its determinant converges!
  have hschur_tendsto : Tendsto (fun j : ℕ => schurResidualCov (pj j)) atTop
      (𝓝 (schurResidualCov pN)) := by
    have hC11_t : Tendsto (fun j : ℕ =>
        Matrix.of fun a b : Fin (N * d + 1) => LogConcaveEntropy278.jointCov (pj j) (.inl a) (.inl b))
        atTop (𝓝 C_BB) :=
      tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => hpj_cov_tendsto (.inl a) (.inl b)
    have hC12_t : Tendsto (fun j : ℕ =>
        Matrix.of fun (a : Fin (N * d + 1)) (b : Fin (N * k)) =>
          LogConcaveEntropy278.jointCov (pj j) (.inl a) (.inr b))
        atTop (𝓝 (Matrix.of fun a b => LogConcaveEntropy278.jointCov pN (.inl a) (.inr b))) :=
      tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => hpj_cov_tendsto (.inl a) (.inr b)
    have hC21_t : Tendsto (fun j : ℕ =>
        Matrix.of fun (a : Fin (N * k)) (b : Fin (N * d + 1)) =>
          LogConcaveEntropy278.jointCov (pj j) (.inr a) (.inl b))
        atTop (𝓝 (Matrix.of fun a b => LogConcaveEntropy278.jointCov pN (.inr a) (.inl b))) :=
      tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => hpj_cov_tendsto (.inr a) (.inl b)
    have hC22_t : Tendsto (fun j : ℕ =>
        Matrix.of fun (a b : Fin (N * k)) => LogConcaveEntropy278.jointCov (pj j) (.inr a) (.inr b))
        atTop (𝓝 (Matrix.of fun a b => LogConcaveEntropy278.jointCov pN (.inr a) (.inr b))) :=
      tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => hpj_cov_tendsto (.inr a) (.inr b)
    have hC11inv_t := tendsto_matrix_inv hC11_t hCBB_det_ne
    -- Matrix multiplication is continuous in finite dimensions:
    have hmul_cont : ∀ {p q r : ℕ},
        Continuous (fun pair : Matrix (Fin p) (Fin q) ℝ × Matrix (Fin q) (Fin r) ℝ => pair.1 * pair.2) :=
      fun {p q r} => by
        change Continuous (fun pair : Matrix (Fin p) (Fin q) ℝ × Matrix (Fin q) (Fin r) ℝ =>
          fun a b => (pair.1 * pair.2) a b)
        rw [continuous_pi_iff]; intro a; rw [continuous_pi_iff]; intro b
        simp only [Matrix.mul_apply]
        have hsum : ∀ (s : Finset (Fin q)),
            Continuous (fun pair : Matrix (Fin p) (Fin q) ℝ × Matrix (Fin q) (Fin r) ℝ =>
              ∑ x ∈ s, pair.1 a x * pair.2 x b) := fun s => by
          classical
          refine Finset.induction_on s ?_ (fun c s hc ih => ?_)
          · simp only [Finset.sum_empty]; exact continuous_const
          · simp_rw [Finset.sum_insert hc]
            have h1 : Continuous (fun pair : Matrix (Fin p) (Fin q) ℝ × Matrix (Fin q) (Fin r) ℝ => pair.1 a c) :=
              ((continuous_apply c).comp
                (show Continuous (fun M : Fin p → Fin q → ℝ => M a) from continuous_apply a)).comp continuous_fst
            have h2 : Continuous (fun pair : Matrix (Fin p) (Fin q) ℝ × Matrix (Fin q) (Fin r) ℝ => pair.2 c b) :=
              ((continuous_apply b).comp
                (show Continuous (fun M : Fin q → Fin r → ℝ => M c) from continuous_apply c)).comp continuous_snd
            exact (h1.mul h2).add ih
        exact hsum Finset.univ
    have hprod1 := hmul_cont.continuousAt.tendsto.comp (hC21_t.prodMk_nhds hC11inv_t)
    have hprod2 := hmul_cont.continuousAt.tendsto.comp (hprod1.prodMk_nhds hC12_t)
    exact hC22_t.sub hprod2
  have hdet_tendsto : Tendsto (fun j : ℕ => (schurResidualCov (pj j)).det) atTop
      (𝓝 (schurResidualCov pN).det) :=
    continuous_matrix_det.continuousAt.tendsto.comp hschur_tendsto
  -- Apply `hthm41` for eventually all `j` and pass to the limit `j → ∞`!
  have hNk_pos : 1 ≤ N * k := Nat.mul_pos hN hk
  have hdet_pN_pos : 0 < (schurResidualCov pN).det :=
    lt_of_lt_of_le (by positivity) hdet_pN_ge
  have hlhs_t : Tendsto (fun j : ℕ =>
      ((schurResidualCov (pj j)).det) ^ ((1 : ℝ) / (2 * ((N * k : ℕ) : ℝ)))) atTop
      (𝓝 (((schurResidualCov pN).det) ^ ((1 : ℝ) / (2 * ((N * k : ℕ) : ℝ))))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hdet_pN_pos.ne')).tendsto.comp hdet_tendsto
  have hM1_t : Tendsto (fun j : ℕ => IN j / ZB j) atTop (𝓝 (1 / (shadowIntegral f) ^ N)) :=
    hIN_tendsto.div hZB_tendsto (pow_pos hR_pos N).ne'
  have hrhs_t : Tendsto (fun j : ℕ =>
      C₄ * Real.sqrt ((((N * d + 1) + (N * k) : ℕ) : ℝ) / ((N * k : ℕ) : ℝ)) *
        (IN j / ZB j) ^ ((1 : ℝ) / ((N * k : ℕ) : ℝ))) atTop
      (𝓝 (C₄ * Real.sqrt ((((N * d + 1) + (N * k) : ℕ) : ℝ) / ((N * k : ℕ) : ℝ)) *
        (1 / (shadowIntegral f) ^ N) ^ ((1 : ℝ) / ((N * k : ℕ) : ℝ)))) :=
    tendsto_const_nhds.mul
      ((Real.continuousAt_rpow_const _ _ (Or.inl (div_pos one_pos (pow_pos hR_pos N)).ne')).tendsto.comp hM1_t)
  have hev_ineq : ∀ᶠ j : ℕ in atTop,
      ((schurResidualCov (pj j)).det) ^ ((1 : ℝ) / (2 * ((N * k : ℕ) : ℝ))) ≤
        C₄ * Real.sqrt ((((N * d + 1) + (N * k) : ℕ) : ℝ) / ((N * k : ℕ) : ℝ)) *
          (IN j / ZB j) ^ ((1 : ℝ) / ((N * k : ℕ) : ℝ)) := by
    filter_upwards [hev_j] with j ⟨hj, hZB_pos, hIN_ge⟩
    obtain ⟨hpB_tilt, hM1_j, hp_j_eq⟩ := hpj_eq j hj hZB_pos hIN_ge
    have h41 := hthm41 (N * d + 1) (N * k) hNk_pos (epiBody f N (j : ℝ)) (hj₀ (j : ℝ) hj)
      (epiTiltVec N d) (ZB j) (pB j) hpB_tilt
    dsimp only at h41
    rw [hp_j_eq, hM1_j] at h41
    exact h41
  have hlim := le_of_tendsto_of_tendsto hlhs_t hrhs_t hev_ineq
  have hrpow_R : (1 / (shadowIntegral f) ^ N) ^ ((1 : ℝ) / ((N * k : ℕ) : ℝ)) =
      (shadowIntegral f) ^ (-(1 : ℝ) / (k : ℝ)) := by
    rw [one_div, ← Real.rpow_natCast (shadowIntegral f) N, ← Real.rpow_neg hR_pos.le,
      ← Real.rpow_mul hR_pos.le]
    congr 1
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hN_ne]
  rw [hrpow_R] at hlim
  exact (Real.rpow_le_rpow (by positivity) hdet_pN_ge (by positivity)).trans hlim

end EpigraphBodies

/-! ## Section 4: Theorem 5.1 (`thm_5_1_of_thm_4_1`) -/

/-- **Theorem 5.1 (`th:profile`)** proved from Theorem 4.1 (`hthm41`):
For every `d, k` (`1 ≤ k`) and isotropic log-concave density `f ∘ coordSplit d k`,
`shadowIntegral f ≤ (C₄ * √((d + k) / k)) ^ k`. -/
theorem thm_5_1_of_thm_4_1 {C₄ : ℝ} (hC₄ : 0 < C₄)
    (hthm41 : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (K : Set (Vec d × Vec k)), IsConvexBody (coordSplit d k ⁻¹' K) →
      ∀ (b : Vec d) (Z_B : ℝ) (pB : Vec d → ℝ),
        IsBaseTilt (baseProj K) b Z_B pB →
        let M₁ := fiberMoment K pB 1
        let p := fiberJointDensity K pB M₁
        let Sig := schurResidualCov p
        (Sig.det) ^ ((1 : ℝ) / (2 * (k : ℝ))) ≤
          C₄ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ)) * M₁ ^ ((1 : ℝ) / (k : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d k : ℕ), 1 ≤ k →
        ∀ (f : Vec d × Vec k → ℝ), IsotropicLogConcave (f ∘ coordSplit d k) →
          shadowIntegral f ≤ (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k := by
  refine ⟨C₄, hC₄, fun d k hk f hf => ?_⟩
  have hkreal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hR_pos : 0 < shadowIntegral f := shadowIntegral_pos hf.logLaw
  let V : Vec d × Vec k → ℝ := fun x => if 0 < f x then -Real.log (f x) else 0
  let μV : ℝ := ∫ x : Vec d × Vec k, V x * f x ∂volume.prod volume
  let σVsq : ℝ := ∫ x : Vec d × Vec k, (V x - μV) ^ 2 * f x ∂volume.prod volume
  have hσ_nn : 0 ≤ σVsq := (epi_limit_schur_bound hk hf (N := 1) le_rfl).1
  have hboundN : ∀ N : ℕ, 1 ≤ N →
      (1 / (1 + (N : ℝ) * σVsq)) ^ ((1 : ℝ) / (2 * ((N * k : ℕ) : ℝ))) ≤
        C₄ * Real.sqrt ((((N * d + 1) + (N * k) : ℕ) : ℝ) / ((N * k : ℕ) : ℝ)) *
          (shadowIntegral f) ^ (-(1 : ℝ) / (k : ℝ)) := fun N hN =>
    (epi_limit_schur_bound hk hf hN).2 hC₄ hthm41
  -- Limit of LHS as `N → ∞` is `1`:
  have hlhs_t : Tendsto (fun N : ℕ =>
      (1 / (1 + (N : ℝ) * σVsq)) ^ ((1 : ℝ) / (2 * ((N * k : ℕ) : ℝ)))) atTop (𝓝 1) := by
    -- Express as `exp (-log(1 + N * σVsq) / (2 * N * k)) → exp 0 = 1`!
    have hlog_zero : Tendsto (fun N : ℕ =>
        -(Real.log (1 + (N : ℝ) * σVsq) / (2 * ((N * k : ℕ) : ℝ)))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun N : ℕ => Real.log (1 + (N : ℝ) * σVsq) / (2 * ((N * k : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (show Tendsto (fun N : ℕ => Real.sqrt (1 + (N : ℝ) * σVsq) / ((N : ℝ) * (k : ℝ))) atTop (𝓝 0) from ?_)
        · refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
          have h1 : 1 ≤ 1 + (N : ℝ) * σVsq := by linarith [mul_nonneg (Nat.cast_nonneg N) hσ_nn]
          have hlog_nn : 0 ≤ Real.log (1 + (N : ℝ) * σVsq) := Real.log_nonneg h1
          rw [Real.norm_of_nonneg (by positivity)]
          -- `log u = 2 log (√u) ≤ 2 √u`:
          have hlog_le : Real.log (1 + (N : ℝ) * σVsq) ≤ 2 * Real.sqrt (1 + (N : ℝ) * σVsq) := by
            have hsqrt_pos : 0 < Real.sqrt (1 + (N : ℝ) * σVsq) := Real.sqrt_pos.mpr (by linarith)
            have h2 := Real.log_le_sub_one_of_pos hsqrt_pos
            have hsq_eq : Real.log (1 + (N : ℝ) * σVsq) = 2 * Real.log (Real.sqrt (1 + (N : ℝ) * σVsq)) := by
              rw [Real.log_sqrt (by linarith)]; ring
            linarith
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          have hden : 2 * ((N * k : ℕ) : ℝ) = 2 * ((N : ℝ) * (k : ℝ)) := by push_cast; ring
          rw [hden]
          calc Real.log (1 + (N : ℝ) * σVsq) / (2 * ((N : ℝ) * (k : ℝ)))
              ≤ (2 * Real.sqrt (1 + (N : ℝ) * σVsq)) / (2 * ((N : ℝ) * (k : ℝ))) := by gcongr
            _ = Real.sqrt (1 + (N : ℝ) * σVsq) / ((N : ℝ) * (k : ℝ)) := by
                field_simp [hN_pos.ne', hkreal.ne']
        · -- `√(1 + N σ) / (N k) = √(1/N^2 + σ/N) / k → 0`
          have hinner : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) ^ 2) + σVsq / (N : ℝ)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
              tendsto_one_div_atTop_nhds_zero_nat
            have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
              simpa [div_pow, one_pow] using h1.pow 2
            have h3 : Tendsto (fun N : ℕ => σVsq / (N : ℝ)) atTop (𝓝 0) := by
              simpa [div_eq_mul_inv, one_div] using h1.const_mul σVsq
            simpa using h2.add h3
          have hsqrt : Tendsto (fun N : ℕ => Real.sqrt ((1 : ℝ) / ((N : ℝ) ^ 2) + σVsq / (N : ℝ)) / (k : ℝ))
              atTop (𝓝 0) := by
            simpa [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hinner).div_const (k : ℝ)
          refine hsqrt.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          have heq : (1 : ℝ) / ((N : ℝ) ^ 2) + σVsq / (N : ℝ) = (1 + (N : ℝ) * σVsq) / (N : ℝ) ^ 2 := by
            field_simp [hN_pos.ne']
          rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hN_pos.le, div_div]
      simpa using hsq.neg
    have hexp_t := Real.continuous_exp.continuousAt.tendsto.comp hlog_zero
    rw [Real.exp_zero] at hexp_t
    refine hexp_t.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have h1 : 0 < 1 + (N : ℝ) * σVsq := by linarith [mul_nonneg (Nat.cast_nonneg N) hσ_nn]
    dsimp only
    rw [Function.comp_apply, Real.rpow_def_of_pos (one_div_pos.mpr h1),
      one_div, Real.log_inv]
    congr 1; ring
  -- Limit of RHS as `N → ∞` is `C₄ * √((d + k) / k) * R ^ (-1 / k)`:
  have hrhs_t : Tendsto (fun N : ℕ =>
      C₄ * Real.sqrt ((((N * d + 1) + (N * k) : ℕ) : ℝ) / ((N * k : ℕ) : ℝ)) *
        (shadowIntegral f) ^ (-(1 : ℝ) / (k : ℝ))) atTop
      (𝓝 (C₄ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ)) *
        (shadowIntegral f) ^ (-(1 : ℝ) / (k : ℝ)))) := by
    have hfrac : Tendsto (fun N : ℕ => ((((N * d + 1) + (N * k) : ℕ) : ℝ) / ((N * k : ℕ) : ℝ)))
        atTop (𝓝 (((d + k : ℕ) : ℝ) / (k : ℝ))) := by
      have h1 : Tendsto (fun N : ℕ => ((d + k : ℕ) : ℝ) / (k : ℝ) + (1 : ℝ) / (k : ℝ) * (1 / (N : ℝ)))
          atTop (𝓝 (((d + k : ℕ) : ℝ) / (k : ℝ))) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((1 : ℝ) / (k : ℝ)))
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      push_cast; field_simp [hN_pos.ne', hkreal.ne']; ring
    exact (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hfrac)).mul_const _
  have hlim : (1 : ℝ) ≤ C₄ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ)) *
      (shadowIntegral f) ^ (-(1 : ℝ) / (k : ℝ)) :=
    le_of_tendsto_of_tendsto hlhs_t hrhs_t (Filter.eventually_atTop.mpr ⟨1, hboundN⟩)
  -- Multiply by `R ^ (1 / k)` and raise to power `k`:
  have hRk_pos : 0 < (shadowIntegral f) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hR_pos _
  have h1 : (shadowIntegral f) ^ ((1 : ℝ) / (k : ℝ)) ≤
      C₄ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hlim hRk_pos.le
    rw [one_mul, mul_assoc, ← Real.rpow_add hR_pos,
      show -(1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) = 0 by ring, Real.rpow_zero, mul_one] at hmul
    exact hmul
  have hpow := pow_le_pow_left₀ hRk_pos.le h1 k
  rwa [one_div, Real.rpow_inv_natCast_pow hR_pos.le (by omega)] at hpow

end ProjectionLoss

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers
public import ProjectionLoss.Proofs.SubspaceRank.UpperMain
public import ProjectionLoss.Proofs.SubspaceRank.LowerLarge
public import ProjectionLoss.Proofs.SubspaceRank.LowerSmall

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Classical

namespace ProjectionLoss

open SubspaceRank

/-! ## Theorem 10.1 (`thm_10_1_of_profile`) -/

/-- **Theorem 10.1 (`th:rank`)** derived from the rotated shadow-profile bound (`thm_5_1_rotated`):
sharp entropy continuity bounds `D_{p,F}(w)` for displacements confined to a prescribed
`k`-dimensional subspace `F`, both for general targets (`HasDensityFiniteFirstMoment`) and
arbitrary isotropic targets (`IsotropicTarget`, capped at `min(w, √k)`), with even log-concave /
even isotropic log-concave lower-bound witnesses attaining the constraints on `Y - X` itself. -/
theorem thm_10_1_of_profile {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
          let t := Real.sqrt ((n : ℝ) * (k : ℝ)) * w
          let k32 := (k : ℝ) ^ ((3 : ℝ) / 2)
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
            ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
              (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
                (∀ᵐ z ∂π, InRange P_F (z.2 - μ_X z.2)) →
                lpDispNorm p π (fun z => z.2 - μ_X z.2) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal))) ∧
              ((∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) →
                lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal)))) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ IsEvenDensity f ∧
            LogConcaveDensity g ∧ IsEvenDensity g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
            lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
            (t ≤ k32 → c * phiModulus p t ≤ diffEntropy g - diffEntropy f) ∧
            (k32 ≤ t →
              max (c * (k : ℝ)) ((k : ℝ) * Real.log (t / k32) - C * (k : ℝ)) ≤
                diffEntropy g - diffEntropy f))) ∧
      (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
          let t := Real.sqrt ((n : ℝ) * (k : ℝ)) * min w (Real.sqrt (k : ℝ))
          let k32 := (k : ℝ) ^ ((3 : ℝ) / 2)
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (ν_Y : Measure (Vec n)), IsotropicTarget ν_Y →
            ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
              (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
                (∀ᵐ z ∂π, InRange P_F (z.2 - μ_X z.2)) →
                lpDispNorm p π (fun z => z.2 - μ_X z.2) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal))) ∧
              ((∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) →
                lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal)))) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ IsEvenDensity f ∧
            IsotropicLogConcave g ∧ IsEvenDensity g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
            lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
            (t ≤ k32 → c * phiModulus p t ≤ diffEntropy g - diffEntropy f) ∧
            (k32 ≤ t →
              max (c * (k : ℝ)) ((k : ℝ) * Real.log (t / k32) - C * (k : ℝ)) ≤
                diffEntropy g - diffEntropy f))) := by
  obtain ⟨C₁, hC₁, hup_gen⟩ := thm_10_1_upper_general hC₀ hprof
  obtain ⟨C₂, hC₂, hup_iso⟩ := thm_10_1_upper_isotropic hC₀ hprof
  set c : ℝ := 1 / 1024000
  set C : ℝ := max (max C₁ C₂) 9
  have hc_pos : 0 < c := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hC₁_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ _)
  have hC₂_le : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ _)
  have h9_le : (9 : ℝ) ≤ C := le_max_right _ _
  have hc_le_half : c ≤ 1 / 2 := by dsimp [c]; norm_num
  refine ⟨c, C, hc_pos, hC_pos, ?_, ?_⟩
  · -- Part 1: General target
    intro n k hk hkn P_F hPF p hp w hw t k32
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hk.trans hkn)
    have hsqnk_pos : 0 < Real.sqrt ((n : ℝ) * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hk32_pos : 0 < k32 := by dsimp [k32]; rw [k32_eq_mul_sqrt]; positivity
    constructor
    · -- General-target upper bound:
      intro f hf ν_Y hν π hπ
      have hgen := hup_gen n k hk hkn P_F hPF p hp w hw f hf ν_Y hν π hπ
      constructor
      · intro μ_X hμ hF hLp
        have h := hgen.1 μ_X hμ hF hLp
        exact ⟨fun ht => (h.1 ht).trans (EReal.coe_le_coe_iff.mpr (by
            have hnn := phiModulus_nonneg p t; nlinarith)),
          fun ht => (h.2 ht).trans (EReal.coe_le_coe_iff.mpr (by nlinarith))⟩
      · intro hF hLp
        have h := hgen.2 hF hLp
        exact ⟨fun ht => (h.1 ht).trans (EReal.coe_le_coe_iff.mpr (by
            have hnn := phiModulus_nonneg p t; nlinarith)),
          fun ht => (h.2 ht).trans (EReal.coe_le_coe_iff.mpr (by nlinarith))⟩
    · -- General-target lower bound:
      by_cases ht1 : t ≤ k32
      · obtain ⟨f, g, π, hf, hfe, hg, hge, hπ, hF, hLp, hdH⟩ :=
          thm_10_1_lower_small hk hkn hPF hp hw ht1
        refine ⟨f, g, π, hf, hfe, hg.logLaw, hge, hπ, hF, hLp, fun _ => hdH, fun hge => ?_⟩
        have hteq : t = k32 := le_antisymm ht1 hge
        rw [hteq, div_self hk32_pos.ne', Real.log_one, mul_zero, zero_sub]
        have hphi : phiModulus p t = (k : ℝ) := by rw [hteq]; exact phiModulus_k32 hk p
        rw [hphi] at hdH
        rw [max_le_iff]
        exact ⟨hdH, (by nlinarith : -(C * (k : ℝ)) ≤ c * (k : ℝ)).trans hdH⟩
      · push Not at ht1
        by_cases ht2 : t ≤ 4000 * k32
        · -- Medium-large regime `k^(3/2) < t ≤ 4000 * k^(3/2)`: evaluate Component 3 at `w₀ = k^(3/2)/√(nk) ≤ w`!
          set w₀ : ℝ := k32 / Real.sqrt ((n : ℝ) * (k : ℝ))
          have hw₀_nn : 0 ≤ w₀ := by positivity
          have hw₀_le : w₀ ≤ w := (div_le_iff₀' hsqnk_pos).mpr ht1.le
          have ht₀_eq : Real.sqrt ((n : ℝ) * (k : ℝ)) * w₀ = k32 := by
            dsimp only [w₀]; field_simp [hsqnk_pos.ne']
          obtain ⟨f, g, π, hf, hfe, hg, hge, hπ, hF, hLp, hdH⟩ :=
            thm_10_1_lower_small hk hkn hPF hp hw₀_nn ht₀_eq.le
          rw [ht₀_eq, phiModulus_k32 hk p] at hdH
          refine ⟨f, g, π, hf, hfe, hg.logLaw, hge, hπ, hF,
            hLp.trans (ENNReal.ofReal_le_ofReal hw₀_le), fun hle => absurd hle (not_le.mpr ht1), fun _ => ?_⟩
          have hlog_le : Real.log (t / k32) ≤ 9 := by
            have hrat : t / k32 ≤ 4000 := (div_le_iff₀ hk32_pos).mpr ht2
            exact (Real.log_le_log (div_pos (hk32_pos.trans ht1) hk32_pos) hrat).trans log_4000_le_9
          rw [max_le_iff]
          exact ⟨hdH, (by nlinarith : (k : ℝ) * Real.log (t / k32) - C * (k : ℝ) ≤ c * (k : ℝ)).trans hdH⟩
        · push Not at ht2
          obtain ⟨f, g, π, hf, hfe, hg, hge, hπ, hF, hLp, hdH⟩ :=
            thm_10_1_lower_large_general hk hkn hPF hp hw ht2.le
          refine ⟨f, g, π, hf, hfe, hg, hge, hπ, hF, hLp, fun hle => absurd hle (not_le.mpr ht1), fun _ => ?_⟩
          refine (max_le_max ?_ ?_).trans hdH
          · exact mul_le_mul_of_nonneg_right hc_le_half hk_pos.le
          · nlinarith
  · -- Part 2: Isotropic target
    intro n k hk hkn P_F hPF p hp w hw t k32
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hk.trans hkn)
    have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsqnk_pos : 0 < Real.sqrt ((n : ℝ) * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hk32_pos : 0 < k32 := by dsimp [k32]; rw [k32_eq_mul_sqrt]; positivity
    set w_eff : ℝ := min w (Real.sqrt (k : ℝ))
    have hw_eff_nn : 0 ≤ w_eff := le_min hw hsqk_pos.le
    have hw_eff_le : w_eff ≤ w := min_le_left _ _
    constructor
    · -- Isotropic-target upper bound:
      intro f hf ν_Y hν π hπ
      have hiso := hup_iso n k hk hkn P_F hPF p hp w hw f hf ν_Y hν π hπ
      constructor
      · intro μ_X hμ hF hLp
        have h := hiso.1 μ_X hμ hF hLp
        exact ⟨fun ht => (h.1 ht).trans (EReal.coe_le_coe_iff.mpr (by
            have hnn := phiModulus_nonneg p t; nlinarith)),
          fun ht => (h.2 ht).trans (EReal.coe_le_coe_iff.mpr (by nlinarith))⟩
      · intro hF hLp
        have h := hiso.2 hF hLp
        exact ⟨fun ht => (h.1 ht).trans (EReal.coe_le_coe_iff.mpr (by
            have hnn := phiModulus_nonneg p t; nlinarith)),
          fun ht => (h.2 ht).trans (EReal.coe_le_coe_iff.mpr (by nlinarith))⟩
    · -- Isotropic-target lower bound:
      by_cases ht1 : t ≤ k32
      · obtain ⟨f, g, π, hf, hfe, hg, hge, hπ, hF, hLp, hdH⟩ :=
          thm_10_1_lower_small hk hkn hPF hp hw_eff_nn ht1
        refine ⟨f, g, π, hf, hfe, hg, hge, hπ, hF,
          hLp.trans (ENNReal.ofReal_le_ofReal hw_eff_le), fun _ => hdH, fun hge => ?_⟩
        have hteq : t = k32 := le_antisymm ht1 hge
        rw [hteq, div_self hk32_pos.ne', Real.log_one, mul_zero, zero_sub]
        have hphi : phiModulus p t = (k : ℝ) := by rw [hteq]; exact phiModulus_k32 hk p
        rw [hphi] at hdH
        rw [max_le_iff]
        exact ⟨hdH, (by nlinarith : -(C * (k : ℝ)) ≤ c * (k : ℝ)).trans hdH⟩
      · push Not at ht1
        by_cases ht2 : t ≤ 4000 * k32
        · set w₀ : ℝ := k32 / Real.sqrt ((n : ℝ) * (k : ℝ))
          have hw₀_nn : 0 ≤ w₀ := by positivity
          have hw₀_le_eff : w₀ ≤ w_eff := (div_le_iff₀' hsqnk_pos).mpr ht1.le
          have ht₀_eq : Real.sqrt ((n : ℝ) * (k : ℝ)) * w₀ = k32 := by
            dsimp only [w₀]; field_simp [hsqnk_pos.ne']
          obtain ⟨f, g, π, hf, hfe, hg, hge, hπ, hF, hLp, hdH⟩ :=
            thm_10_1_lower_small hk hkn hPF hp hw₀_nn ht₀_eq.le
          rw [ht₀_eq, phiModulus_k32 hk p] at hdH
          refine ⟨f, g, π, hf, hfe, hg, hge, hπ, hF,
            hLp.trans (ENNReal.ofReal_le_ofReal (hw₀_le_eff.trans hw_eff_le)),
            fun hle => absurd hle (not_le.mpr ht1), fun _ => ?_⟩
          have hlog_le : Real.log (t / k32) ≤ 9 := by
            have hrat : t / k32 ≤ 4000 := (div_le_iff₀ hk32_pos).mpr ht2
            exact (Real.log_le_log (div_pos (hk32_pos.trans ht1) hk32_pos) hrat).trans log_4000_le_9
          rw [max_le_iff]
          exact ⟨hdH, (by nlinarith : (k : ℝ) * Real.log (t / k32) - C * (k : ℝ) ≤ c * (k : ℝ)).trans hdH⟩
        · push Not at ht2
          obtain ⟨f, g, π, hf, hfe, hg, hge, hπ, hF, hLp, hdH⟩ :=
            thm_10_1_lower_large_isotropic hk hkn hPF hp hw ht2.le
          refine ⟨f, g, π, hf, hfe, hg, hge, hπ, hF, hLp, fun hle => absurd hle (not_le.mpr ht1), fun _ => ?_⟩
          refine (max_le_max ?_ ?_).trans hdH
          · exact mul_le_mul_of_nonneg_right hc_le_half hk_pos.le
          · nlinarith

/-! ## Introduction Wasserstein modulus summary (`intro_modulus_order_of_thm_10_1`) -/

/-- Symmetry of Euclidean `L^p` Wasserstein distance: `wassersteinDist p g f = wassersteinDist p f g`. -/
theorem wassersteinDist_symm {n : ℕ} (p : ℝ≥0∞) (f g : Vec n → ℝ) :
    wassersteinDist p g f = wassersteinDist p f g := by
  have hle : ∀ (f₁ f₂ : Vec n → ℝ), wassersteinDist p f₂ f₁ ≤ wassersteinDist p f₁ f₂ := by
    intro f₁ f₂
    unfold wassersteinDist
    refine le_iInf₂ fun π hπ => ?_
    have : IsProbabilityMeasure π := hπ.prob
    let π' := π.map Prod.swap
    have hπ' : IsCoupling π' f₂ (LogConcaveEntropy278.densityMeasure volume f₁) := by
      refine ⟨isProb_map measurable_swap.aemeasurable, ?_, ?_⟩
      · dsimp only [π']; rw [Measure.map_map measurable_fst measurable_swap]; exact hπ.snd
      · dsimp only [π']; rw [Measure.map_map measurable_snd measurable_swap]; exact hπ.fst
    refine (iInf₂_le π' hπ').trans ?_
    dsimp only [π']
    have hmeas : AEStronglyMeasurable (fun z : Vec n × Vec n => euclidNorm (z.2 - z.1))
        (π.map Prod.swap) :=
      (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
    rw [lpDispNorm_map_eq measurable_swap hmeas fun z => by
      change euclidNorm (z.1 - z.2) = euclidNorm (z.2 - z.1)
      apply congrArg Real.sqrt
      unfold euclidNormSq
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring]
  exact le_antisymm (hle f g) (hle g f)

/-- **Introduction Wasserstein modulus summary** (Section 1), proved as a direct corollary of
the isotropic-target part of Theorem 10.1 at `k = n`, `P_F = 1`. -/
theorem intro_modulus_order_of_thm_10_1
    (h10 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
          let t := Real.sqrt ((n : ℝ) * (k : ℝ)) * min w (Real.sqrt (k : ℝ))
          let k32 := (k : ℝ) ^ ((3 : ℝ) / 2)
          (∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
            ∀ (π : Measure (Vec n × Vec n)),
              IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) →
              ((∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) →
                lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w →
                (t ≤ k32 → diffEntropy g - diffEntropy f ≤ C * phiModulus p t) ∧
                (k32 ≤ t → diffEntropy g - diffEntropy f ≤
                  (k : ℝ) * Real.log (t / k32) + C * (k : ℝ)))) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ IsEvenDensity f ∧
            IsotropicLogConcave g ∧ IsEvenDensity g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
            lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
            (t ≤ k32 → c * phiModulus p t ≤ diffEntropy g - diffEntropy f) ∧
            (k32 ≤ t →
              max (c * (k : ℝ)) ((k : ℝ) * Real.log (t / k32) - C * (k : ℝ)) ≤
                diffEntropy g - diffEntropy f))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
        let target := min (phiModulus p ((n : ℝ) * w)) (n : ℝ)
        (∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
          wassersteinDist p f g ≤ ENNReal.ofReal w →
          |diffEntropy g - diffEntropy f| ≤ C * target) ∧
        (∃ (f g : Vec n → ℝ), IsotropicLogConcave f ∧ IsotropicLogConcave g ∧
          wassersteinDist p f g ≤ ENNReal.ofReal w ∧
          c * target ≤ |diffEntropy g - diffEntropy f|) := by
  obtain ⟨c, C, hc, hC, hmain⟩ := h10
  refine ⟨c, C, hc, hC, fun n hn p hp w hw => ?_⟩
  intro target
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hP1 : IsOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) n := by
    refine ⟨Matrix.transpose_one, Matrix.mul_one 1, ?_⟩
    simp [Matrix.trace]
  have ht_eq : ∀ u : ℝ,
      Real.sqrt ((n : ℝ) * (n : ℝ)) * min u (Real.sqrt (n : ℝ)) =
        (n : ℝ) * min u (Real.sqrt (n : ℝ)) := fun u => by
    rw [Real.sqrt_mul_self hn_pos.le]
  have ht_le : ∀ u : ℝ,
      Real.sqrt ((n : ℝ) * (n : ℝ)) * min u (Real.sqrt (n : ℝ)) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := fun u => by
    rw [ht_eq u, k32_eq_mul_sqrt]
    exact mul_le_mul_of_nonneg_left (min_le_right u _) hn_pos.le
  -- One-sided upper bound for any isotropic log-concave pair with `W_p(f, g) ≤ w`:
  have honesided : ∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
      wassersteinDist p f g ≤ ENNReal.ofReal w →
      diffEntropy g - diffEntropy f ≤ C * target := by
    intro f g hf hg hW
    have hstep : ∀ ε : ℝ, 0 < ε →
        diffEntropy g - diffEntropy f ≤ C * min (phiModulus p ((n : ℝ) * (w + ε))) (n : ℝ) := by
      intro ε hε
      have hlt : wassersteinDist p f g < ENNReal.ofReal (w + ε) :=
        hW.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
      unfold wassersteinDist at hlt
      rw [iInf_lt_iff] at hlt
      obtain ⟨π, hlt'⟩ := hlt
      rw [iInf_lt_iff] at hlt'
      obtain ⟨hπ, hLp⟩ := hlt'
      have hup := (hmain n n hn le_rfl 1 hP1 p hp (w + ε) (by linarith)).1 f g hf hg π hπ
        (.of_forall fun z => Matrix.one_mulVec (z.2 - z.1)) hLp.le
      have hbd := hup.1 (ht_le (w + ε))
      rw [ht_eq (w + ε), phiModulus_min_eq hn hp (w + ε)] at hbd
      exact hbd
    -- Let `ε → 0⁺` using right-continuity of `phiModulus p` on `[0, ∞)`!
    let ψ : ℝ → ℝ := fun u => C * min (phiModulus p ((n : ℝ) * u)) (n : ℝ)
    have hψ_cont : ContinuousOn ψ (Set.Ici 0) := by
      have hmin : Continuous (fun x : ℝ => min x (n : ℝ)) := continuous_id.min continuous_const
      refine continuousOn_const.mul (hmin.comp_continuousOn ?_)
      exact (phiModulus_continuousOn hp).comp (continuous_const.mul continuous_id).continuousOn
        fun u hu => mul_nonneg hn_pos.le (Set.mem_Ici.mp hu)
    have htend : Tendsto (fun m : ℕ => ψ (w + (1 : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 (ψ w)) := by
      have harg : Tendsto (fun m : ℕ => w + (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝[Set.Ici 0] w) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun m => by
          show 0 ≤ w + 1 / ((m : ℝ) + 1); positivity⟩
        have h1 : Tendsto (fun m : ℕ => w + (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (w + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [add_zero] at h1
      exact (hψ_cont w hw).tendsto.comp harg
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun m => hstep _ (by positivity))
  constructor
  · intro f g hf hg hW
    rw [abs_le]
    refine ⟨?_, honesided f g hf hg hW⟩
    have hW' : wassersteinDist p g f ≤ ENNReal.ofReal w := by rwa [wassersteinDist_symm]
    linarith [honesided g f hg hf hW']
  · obtain ⟨f, g, π, hf, _, hg, _, hπ, _, hLp, hlow, _⟩ :=
      (hmain n n hn le_rfl 1 hP1 p hp w hw).2
    have hbd := hlow (ht_le w)
    rw [ht_eq w, phiModulus_min_eq hn hp w] at hbd
    have hW : wassersteinDist p f g ≤ ENNReal.ofReal w :=
      (iInf₂_le π hπ).trans hLp
    exact ⟨f, g, hf, hg, hW, hbd.trans (le_abs_self _)⟩

/-- Direct version of `intro_modulus_order` from `thm_5_1_rotated`. -/
theorem intro_modulus_order_of_profile {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
        let target := min (phiModulus p ((n : ℝ) * w)) (n : ℝ)
        (∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
          wassersteinDist p f g ≤ ENNReal.ofReal w →
          |diffEntropy g - diffEntropy f| ≤ C * target) ∧
        (∃ (f g : Vec n → ℝ), IsotropicLogConcave f ∧ IsotropicLogConcave g ∧
          wassersteinDist p f g ≤ ENNReal.ofReal w ∧
          c * target ≤ |diffEntropy g - diffEntropy f|) := by
  obtain ⟨c, C, hc, hC, _, hiso⟩ := thm_10_1_of_profile hC₀ hprof
  refine intro_modulus_order_of_thm_10_1 ⟨c, C, hc, hC, fun n k hk hkn P_F hPF p hp w hw => ?_⟩
  let ⟨hup, hlow⟩ := hiso n k hk hkn P_F hPF p hp w hw
  refine ⟨fun f g hf hg π hπ hF hLp => ?_, hlow⟩
  have hbd := (hup f hf _ (isotropicTarget_of_isotropicLogConcave hg) π hπ).2 hF hLp
  have hext : extEntropy (LogConcaveEntropy278.densityMeasure volume g) = (diffEntropy g : EReal) :=
    hg.logLaw.law.relDiffEntropy_eq
  rw [hext] at hbd
  exact ⟨fun ht => by linarith [EReal.coe_le_coe_iff.mp (hbd.1 ht)],
    fun ht => by linarith [EReal.coe_le_coe_iff.mp (hbd.2 ht)]⟩

end ProjectionLoss

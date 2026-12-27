-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.SubspaceRank.UpperBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Classical

namespace ProjectionLoss.SubspaceRank

/-! ## Small Finset / Measure helpers -/

theorem continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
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

theorem isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

/-! ## Conditional expectation helpers (`IsCondMean`) -/

/-- Under a coupling `π` of `f` (with `IsotropicLogConcave f`) and `ν_Y`, each coordinate
`z ↦ z.1 i` and its square `z ↦ (z.1 i)^2` are `π`-integrable, with `∫ (z.1 i)^2 ∂π = 1`. -/
theorem coupling_fst_coord_integrable {n : ℕ} {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    (i : Fin n) :
    Integrable (fun z : Vec n × Vec n => z.1 i) π ∧
    Integrable (fun z : Vec n × Vec n => (z.1 i) ^ 2) π ∧
    (∫ z : Vec n × Vec n, (z.1 i) ^ 2 ∂π) = 1 := by
  haveI : IsProbabilityMeasure π := hπ.prob
  have hlaw := hf.logLaw.law
  have hmom := hf.logLaw.moments
  have h1_vol : Integrable (fun x : Vec n => x i) (LogConcaveEntropy278.densityMeasure volume f) := by
    rw [LogConcaveEntropy278.densityMeasure,
      integrable_withDensity_iff (hf.logLaw.upper.measurable.ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i).congr (.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hf.logLaw.nonneg x), mul_comm]
  have h2_vol : Integrable (fun x : Vec n => (x i) ^ 2)
      (LogConcaveEntropy278.densityMeasure volume f) := by
    rw [LogConcaveEntropy278.densityMeasure,
      integrable_withDensity_iff (hf.logLaw.upper.measurable.ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hmul := LogConcaveEntropy278.Affine.integrable_coord_mul hlaw hmom i i
    refine hmul.congr (.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hf.logLaw.nonneg x), sq, mul_comm, mul_left_comm]
  have h1 : Integrable (fun z : Vec n × Vec n => z.1 i) π := by
    rw [← hπ.fst] at h1_vol
    exact h1_vol.comp_measurable measurable_fst
  have h2 : Integrable (fun z : Vec n × Vec n => (z.1 i) ^ 2) π := by
    rw [← hπ.fst] at h2_vol
    exact h2_vol.comp_measurable measurable_fst
  have hint : (∫ z : Vec n × Vec n, (z.1 i) ^ 2 ∂π) = 1 := by
    have hmap := integral_map measurable_fst.aemeasurable
      (f := fun x : Vec n => (x i) ^ 2) (by
        rw [hπ.fst]; exact h2_vol.aestronglyMeasurable)
    rw [← hmap, hπ.fst, LogConcaveEntropy278.densityMeasure,
      integral_withDensity_eq_integral_toReal_smul (hf.logLaw.upper.measurable.ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcov := congrFun (congrFun hf.normalized i) i
    simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hf.centered, Pi.zero_apply,
      sub_zero, Matrix.one_apply_eq] at hcov
    rw [← hcov]
    congr 1; funext x
    simp [ENNReal.toReal_ofReal (hf.logLaw.nonneg x), sq, mul_comm]
  exact ⟨h1, h2, hint⟩

/-- Every coordinate `z ↦ μ_X z.2 i` is `π`-integrable when `IsCondMean π μ_X`. -/
theorem condMean_coord_integrable {n : ℕ} {π : Measure (Vec n × Vec n)} {μ_X : Vec n → Vec n}
    (hμ : IsCondMean π μ_X) (i : Fin n) :
    Integrable (fun z : Vec n × Vec n => μ_X z.2 i) π := by
  refine hμ.integrable.mono'
    (((measurable_pi_apply i).comp hμ.measurable).comp measurable_snd).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  calc |μ_X z.2 i| = Real.sqrt (μ_X z.2 i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (euclidNormSq (μ_X z.2)) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    _ = euclidNorm (μ_X z.2) := rfl

/-- Multiplying by any bounded measurable function `h(z.2)` preserves the conditional expectation
identity `∫ h(z.2) * z.1 i ∂π = ∫ h(z.2) * μ_X(z.2) i ∂π`. -/
theorem condMean_integral_mul_eq {n : ℕ} {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X) (i : Fin n)
    {h : Vec n → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : ∀ y, |h y| ≤ M) :
    (∫ z : Vec n × Vec n, h z.2 * z.1 i ∂π) = ∫ z : Vec n × Vec n, h z.2 * μ_X z.2 i ∂π := by
  haveI : IsProbabilityMeasure π := hπ.prob
  have hx_int : Integrable (fun z : Vec n × Vec n => z.1 i) π :=
    (coupling_fst_coord_integrable hf hπ i).1
  have hμ_int : Integrable (fun z : Vec n × Vec n => μ_X z.2 i) π :=
    condMean_coord_integrable hμ i
  let g : Vec n × Vec n → ℝ := fun z => z.1 i - μ_X z.2 i
  have hg_int : Integrable g π := hx_int.sub hμ_int
  have hg_set : ∀ A : Set (Vec n), MeasurableSet A →
      (∫ z in Prod.snd ⁻¹' A, g z ∂π) = 0 := fun A hA => by
    rw [integral_sub hx_int.integrableOn hμ_int.integrableOn, hμ.condEq i A hA, sub_self]
  have hnonneg : ∀ (k : Vec n → ℝ), Measurable k → (∀ y, 0 ≤ k y) → (∃ B, ∀ y, k y ≤ B) →
      (∫ z : Vec n × Vec n, k z.2 * g z ∂π) = 0 := by
    intro k hk_meas hk_nn ⟨B, hk_le⟩
    have hB : 0 ≤ B := (hk_nn 0).trans (hk_le 0)
    let sf : ℕ → SimpleFunc (Vec n) ℝ≥0∞ := SimpleFunc.eapprox (fun y => ENNReal.ofReal (k y))
    have hsf_zero : ∀ m : ℕ, (∫ z : Vec n × Vec n, (sf m z.2).toReal * g z ∂π) = 0 := by
      intro m
      have hdecomp : ∀ z : Vec n × Vec n,
          (sf m z.2).toReal * g z =
            ∑ c ∈ (sf m).range, c.toReal *
              (Prod.snd ⁻¹' (sf m ⁻¹' {c})).indicator g z := by
        intro z
        have hmem : sf m z.2 ∈ (sf m).range := SimpleFunc.mem_range_self (sf m) z.2
        rw [Finset.sum_eq_single (sf m z.2)]
        · simp [Set.indicator_of_mem]
        · intro c _ hc
          have hnot : z ∉ Prod.snd ⁻¹' (sf m ⁻¹' {c}) := by
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            exact Ne.symm hc
          simp [Set.indicator_of_notMem hnot]
        · intro h; exact absurd hmem h
      simp_rw [hdecomp]
      rw [integral_finsetSum _ fun c _ => by
        refine (hg_int.indicator ((sf m).measurableSet_fiber c |>.preimage measurable_snd)).const_mul _]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [integral_const_mul, integral_indicator (((sf m).measurableSet_fiber c).preimage measurable_snd),
        hg_set _ ((sf m).measurableSet_fiber c), mul_zero]
    have htend : Tendsto (fun m : ℕ => ∫ z : Vec n × Vec n, (sf m z.2).toReal * g z ∂π)
        atTop (𝓝 (∫ z : Vec n × Vec n, k z.2 * g z ∂π)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => B * |g z|) ?_
        (hg_int.abs.const_mul B) ?_ ?_
      · intro m
        exact ((((sf m).measurable.ennreal_toReal).comp measurable_snd).aestronglyMeasurable).mul
          hg_int.aestronglyMeasurable
      · intro m
        refine .of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hsup := SimpleFunc.iSup_eapprox_apply (hk_meas.ennreal_ofReal) z.2
        have hle1 : sf m z.2 ≤ ENNReal.ofReal (k z.2) := by
          rw [← hsup]; exact le_iSup (fun n => sf n z.2) m
        have hle2 : sf m z.2 ≤ ENNReal.ofReal B := hle1.trans (ENNReal.ofReal_le_ofReal (hk_le z.2))
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle2).trans
          (le_of_eq (ENNReal.toReal_ofReal hB))
      · refine .of_forall fun z => ?_
        refine Tendsto.mul_const (g z) ?_
        have hconv : Tendsto (fun m => sf m z.2) atTop (𝓝 (ENNReal.ofReal (k z.2))) := by
          have hsup := SimpleFunc.iSup_eapprox_apply (hk_meas.ennreal_ofReal) z.2
          rw [← hsup]
          have hmono : Monotone fun m => sf m z.2 := fun m₁ m₂ hm =>
            SimpleFunc.monotone_eapprox (fun y => ENNReal.ofReal (k y)) hm z.2
          exact tendsto_atTop_iSup hmono
        have htr := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hconv
        simpa only [Function.comp_def, ENNReal.toReal_ofReal (hk_nn z.2)] using htr
    have h0 : Tendsto (fun m : ℕ => ∫ z : Vec n × Vec n, (sf m z.2).toReal * g z ∂π)
        atTop (𝓝 0) := by
      simp_rw [hsf_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htend h0
  have hpos := hnonneg (fun y => max (h y) 0) (hh_meas.max measurable_const)
    (fun y => le_max_right _ _) ⟨max M 0, fun y => max_le ((le_abs_self _).trans (hM y) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩
  have hneg := hnonneg (fun y => max (-h y) 0) (hh_meas.neg.max measurable_const)
    (fun y => le_max_right _ _) ⟨max M 0, fun y => max_le ((neg_le_abs _).trans (hM y) |>.trans (le_max_left _ _)) (le_max_right _ _)⟩
  have hMnn : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0)
  have hint_pos : Integrable (fun z : Vec n × Vec n => max (h z.2) 0 * g z) π := by
    refine (hg_int.abs.const_mul M).mono'
      (((hh_meas.max measurable_const).comp measurable_snd).aestronglyMeasurable.mul
        hg_int.aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (max_le ((le_abs_self _).trans (hM z.2)) hMnn) (abs_nonneg _)
  have hint_neg : Integrable (fun z : Vec n × Vec n => max (-h z.2) 0 * g z) π := by
    refine (hg_int.abs.const_mul M).mono'
      (((hh_meas.neg.max measurable_const).comp measurable_snd).aestronglyMeasurable.mul
        hg_int.aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (max_le ((neg_le_abs _).trans (hM z.2)) hMnn) (abs_nonneg _)
  have hhg_zero : (∫ z : Vec n × Vec n, h z.2 * g z ∂π) = 0 := by
    have heq : (fun z : Vec n × Vec n => h z.2 * g z) =
        fun z => max (h z.2) 0 * g z - max (-h z.2) 0 * g z := by
      funext z
      rcases le_total (h z.2) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
    rw [heq, integral_sub hint_pos hint_neg, hpos, hneg, sub_self]
  have hint_hx : Integrable (fun z : Vec n × Vec n => h z.2 * z.1 i) π := by
    refine (hx_int.abs.const_mul M).mono'
      ((hh_meas.comp measurable_snd).aestronglyMeasurable.mul hx_int.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM z.2) (abs_nonneg _)
  have hint_hμ : Integrable (fun z : Vec n × Vec n => h z.2 * μ_X z.2 i) π := by
    refine (hμ_int.abs.const_mul M).mono'
      ((hh_meas.comp measurable_snd).aestronglyMeasurable.mul hμ_int.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM z.2) (abs_nonneg _)
  have hsub : (fun z : Vec n × Vec n => h z.2 * g z) =
      fun z => h z.2 * z.1 i - h z.2 * μ_X z.2 i := by funext z; dsimp [g]; ring
  rw [hsub, integral_sub hint_hx hint_hμ] at hhg_zero
  linarith

/-- Conditional Jensen for squares: `E[(μ_X(Y)_i)^2] ≤ E[X_i^2] = 1` for isotropic `X`. -/
theorem condMean_coord_sq_le {n : ℕ} {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X) (i : Fin n) :
    (∫⁻ z : Vec n × Vec n, ENNReal.ofReal ((μ_X z.2 i) ^ 2) ∂π) ≤ 1 := by
  haveI : IsProbabilityMeasure π := hπ.prob
  obtain ⟨hx_int, hx2_int, hx2_val⟩ := coupling_fst_coord_integrable hf hπ i
  have hμ_int := condMean_coord_integrable hμ i
  let u : ℕ → Vec n → ℝ := fun M y => max (-(M : ℝ)) (min (M : ℝ) (μ_X y i))
  have hu_meas : ∀ M, Measurable (u M) := fun M =>
    measurable_const.max (measurable_const.min ((measurable_pi_apply i).comp hμ.measurable))
  have hu_bdd : ∀ M y, |u M y| ≤ (M : ℝ) := fun M y => by
    rw [abs_le]; dsimp [u]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)
  have hu_sq_le : ∀ M y, (u M y) ^ 2 ≤ u M y * μ_X y i := fun M y => by
    dsimp only [u]
    rcases le_total (μ_X y i) (M : ℝ) with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total (-(M : ℝ)) (μ_X y i) with h2 | h2
      · rw [max_eq_right h2, sq]
      · rw [max_eq_left h2]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
    · rw [min_eq_left h1, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M])]
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hstep : ∀ M : ℕ, (∫ z : Vec n × Vec n, (u M z.2) ^ 2 ∂π) ≤ 1 := by
    intro M
    have hu2_int : Integrable (fun z : Vec n × Vec n => (u M z.2) ^ 2) π :=
      (integrable_const ((M : ℝ) ^ 2)).mono'
        (((hu_meas M).pow_const 2).comp measurable_snd).aestronglyMeasurable
        (.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd M z.2) 2)
    have hux_int : Integrable (fun z : Vec n × Vec n => u M z.2 * z.1 i) π :=
      (hx_int.abs.const_mul (M : ℝ)).mono'
        (((hu_meas M).comp measurable_snd).aestronglyMeasurable.mul hx_int.aestronglyMeasurable)
        (.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hu_bdd M z.2) (abs_nonneg _))
    have huμ_int : Integrable (fun z : Vec n × Vec n => u M z.2 * μ_X z.2 i) π :=
      (hμ_int.abs.const_mul (M : ℝ)).mono'
        (((hu_meas M).comp measurable_snd).aestronglyMeasurable.mul hμ_int.aestronglyMeasurable)
        (.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hu_bdd M z.2) (abs_nonneg _))
    have hnn : 0 ≤ ∫ z : Vec n × Vec n, (z.1 i - u M z.2) ^ 2 ∂π :=
      integral_nonneg fun z => sq_nonneg _
    have hexp : (fun z : Vec n × Vec n => (z.1 i - u M z.2) ^ 2) =
        fun z => ((z.1 i) ^ 2 - 2 * (u M z.2 * z.1 i)) + (u M z.2) ^ 2 := by funext z; ring
    have hsub_int : Integrable (fun z : Vec n × Vec n => (z.1 i) ^ 2 - 2 * (u M z.2 * z.1 i)) π :=
      hx2_int.sub (hux_int.const_mul 2)
    rw [hexp, integral_add hsub_int hu2_int,
      integral_sub hx2_int (hux_int.const_mul 2), integral_const_mul, hx2_val,
      condMean_integral_mul_eq hf hπ hμ i (hu_meas M) (hu_bdd M)] at hnn
    have hle : (∫ z : Vec n × Vec n, (u M z.2) ^ 2 ∂π) ≤
        ∫ z : Vec n × Vec n, u M z.2 * μ_X z.2 i ∂π :=
      integral_mono hu2_int huμ_int fun z => hu_sq_le M z.2
    linarith
  have hmono : Monotone (fun M : ℕ => fun z : Vec n × Vec n => ENNReal.ofReal ((u M z.2) ^ 2)) := by
    intro M₁ M₂ hM z
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (u M₁ z.2), ← sq_abs (u M₂ z.2)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h1 : |u M₁ z.2| = min (M₁ : ℝ) |μ_X z.2 i| := by
      dsimp only [u]
      rcases le_total 0 (μ_X z.2 i) with h | h
      · rw [abs_of_nonneg h, max_eq_right (le_min (by linarith) (by linarith)),
          abs_of_nonneg (le_min (Nat.cast_nonneg _) h)]
      · rw [abs_of_nonpos h, min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M₁])]
        rcases le_total (-(M₁ : ℝ)) (μ_X z.2 i) with h2 | h2
        · rw [max_eq_right h2, abs_of_nonpos h, min_eq_right (by linarith)]
        · rw [max_eq_left h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), min_eq_left (by linarith)]
    have h2 : |u M₂ z.2| = min (M₂ : ℝ) |μ_X z.2 i| := by
      dsimp only [u]
      rcases le_total 0 (μ_X z.2 i) with h | h
      · rw [abs_of_nonneg h, max_eq_right (le_min (by linarith) (by linarith)),
          abs_of_nonneg (le_min (Nat.cast_nonneg _) h)]
      · rw [abs_of_nonpos h, min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M₂])]
        rcases le_total (-(M₂ : ℝ)) (μ_X z.2 i) with h2 | h2
        · rw [max_eq_right h2, abs_of_nonpos h, min_eq_right (by linarith)]
        · rw [max_eq_left h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), min_eq_left (by linarith)]
    rw [h1, h2]
    exact min_le_min_right _ (Nat.cast_le.mpr hM)
  have hsup : (fun z : Vec n × Vec n => ENNReal.ofReal ((μ_X z.2 i) ^ 2)) =
      fun z => ⨆ M : ℕ, ENNReal.ofReal ((u M z.2) ^ 2) := by
    funext z
    apply le_antisymm
    · obtain ⟨M, hM⟩ := exists_nat_ge |μ_X z.2 i|
      have heq : u M z.2 = μ_X z.2 i := by
        dsimp only [u]
        rw [min_eq_right ((le_abs_self _).trans hM),
          max_eq_right (by linarith [neg_abs_le (μ_X z.2 i)])]
      rw [← heq]
      exact le_iSup (fun M => ENNReal.ofReal ((u M z.2) ^ 2)) M
    · refine iSup_le fun M => ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs (u M z.2), ← sq_abs (μ_X z.2 i)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      dsimp only [u]
      rcases le_total 0 (μ_X z.2 i) with h | h
      · rw [abs_of_nonneg h, max_eq_right (le_min (by linarith) (by linarith)),
          abs_of_nonneg (le_min (Nat.cast_nonneg _) h)]
        exact min_le_right _ _
      · rw [abs_of_nonpos h, min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M])]
        rcases le_total (-(M : ℝ)) (μ_X z.2 i) with h2 | h2
        · rw [max_eq_right h2, abs_of_nonpos h]
        · rw [max_eq_left h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; linarith
  have hsup_eq : (∫⁻ z : Vec n × Vec n, ENNReal.ofReal ((μ_X z.2 i) ^ 2) ∂π) =
      ∫⁻ z : Vec n × Vec n, ⨆ M : ℕ, ENNReal.ofReal ((u M z.2) ^ 2) ∂π := by
    rw [hsup]
  have hu_enn_meas : ∀ M : ℕ, Measurable (fun z : Vec n × Vec n => ENNReal.ofReal ((u M z.2) ^ 2)) :=
    fun M => (((hu_meas M).pow_const 2).comp measurable_snd).ennreal_ofReal
  rw [hsup_eq, lintegral_iSup hu_enn_meas hmono]
  refine iSup_le fun M => ?_
  have hu2_int : Integrable (fun z : Vec n × Vec n => (u M z.2) ^ 2) π :=
    (integrable_const ((M : ℝ) ^ 2)).mono'
      (((hu_meas M).pow_const 2).comp measurable_snd).aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd M z.2) 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hu2_int (.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (hstep M)

/-! ## Conditional Jensen for `-log f` under `IsCondMean` (split into 3 modular lemmas) -/

/-- For any isotropic log-concave density `f`, the origin `0` lies in the interior of `{x | 0 < f x}`. -/
theorem zero_mem_interior_support {n : ℕ} {f : Vec n → ℝ} (hf : IsotropicLogConcave f) :
    (0 : Vec n) ∈ interior {x : Vec n | 0 < f x} := by
  set S : Set (Vec n) := {x | 0 < f x}
  have hS_conv : Convex ℝ S := hf.logLaw.concave.1
  have hno_sep : ∀ u : Vec n, u ≠ 0 → ¬ (∀ x ∈ S, dot u x ≤ 0) := by
    intro u hu hle
    have hlaw := hf.logLaw.law
    have hmom := hf.logLaw.moments
    have hlin_int : Integrable (fun x : Vec n => dot u x * f x) volume := by
      simp only [dot, Finset.sum_mul]
      exact integrable_finsetSum _ fun i _ => by
        simpa only [mul_assoc] using (LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i).const_mul (u i)
    have hlin_mean : (∫ x : Vec n, dot u x * f x) = 0 := by
      simp only [dot, Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ => by
        simpa only [mul_assoc] using (LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i).const_mul (u i)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (∫ x : Vec n, x i * f x) = 0 := congrFun hf.centered i
      have : (fun x : Vec n => u i * x i * f x) = fun x => u i * (x i * f x) := by funext x; ring
      rw [this, integral_const_mul, hi, mul_zero]
    have hnonpos : ∀ x : Vec n, dot u x * f x ≤ 0 := fun x => by
      rcases (hf.logLaw.nonneg x).eq_or_lt with hx0 | hxpos
      · simp [← hx0]
      · exact mul_nonpos_of_nonpos_of_nonneg (hle x hxpos) hxpos.le
    have hae0 : ∀ᵐ x : Vec n, dot u x * f x = 0 := by
      have hneg_int : Integrable (fun x : Vec n => -(dot u x * f x)) volume := hlin_int.neg
      have hneg_nn : 0 ≤ᵐ[volume] fun x : Vec n => -(dot u x * f x) :=
        .of_forall fun x => neg_nonneg.mpr (hnonpos x)
      have hneg_zero : (∫ x : Vec n, -(dot u x * f x)) = 0 := by
        rw [integral_neg, hlin_mean, neg_zero]
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hneg_nn hneg_int).mp hneg_zero] with x hx
      have hx' : -(dot u x * f x) = 0 := hx
      linarith
    have hsq_zero : (∫ x : Vec n, (dot u x) ^ 2 * f x) = 0 := by
      have hae_sq : (fun x : Vec n => (dot u x) ^ 2 * f x) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [hae0] with x hx
        have : (dot u x) ^ 2 * f x = dot u x * (dot u x * f x) := by ring
        rw [this, hx, mul_zero]
      rw [integral_congr_ae hae_sq, integral_zero]
    have hsq_eq : (∫ x : Vec n, (dot u x) ^ 2 * f x) = euclidNormSq u := by
      have hfn : (fun x : Vec n => (dot u x) ^ 2 * f x) =
          fun x => ∑ i, ∑ j, (u i * u j) * (x i * x j * f x) := by
        funext x
        simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hfn, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (LogConcaveEntropy278.Affine.integrable_coord_mul hlaw hmom i j).const_mul _]
      simp_rw [integral_finsetSum _ fun j _ =>
        (LogConcaveEntropy278.Affine.integrable_coord_mul hlaw hmom _ j).const_mul _,
        integral_const_mul]
      have hcov : ∀ i j, (∫ x : Vec n, x i * x j * f x) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j => by
        have h := congrFun (congrFun hf.normalized i) j
        simpa only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hf.centered, Pi.zero_apply,
          sub_zero] using h
      simp_rw [hcov]
      simp only [euclidNormSq, sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hu_sq_pos : 0 < euclidNormSq u := by
      have hex : ∃ i, u i ≠ 0 := by
        by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨i, hi⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))
    linarith
  by_cases hn0 : n = 0
  · subst hn0
    have h0_mem : (0 : Vec 0) ∈ S := by
      obtain ⟨x₀, hx₀, _⟩ := hf.logLaw.mode
      have : x₀ = 0 := funext fun i => i.elim0
      rwa [← this]
    have huniv : S = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      have : x = 0 := funext fun i => i.elim0
      rwa [this]
    rw [huniv, interior_univ]; exact Set.mem_univ 0
  · let sph : Set (Vec n) := {v | euclidNorm v = 1}
    have hcont_en : Continuous (euclidNorm (n := n)) := continuous_euclidNorm
    have hsph_comp : IsCompact sph := by
      refine Metric.isCompact_iff_isClosed_bounded.mpr
        ⟨isClosed_eq hcont_en continuous_const,
          Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun v hv => ?_⟩⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      calc |v j| = Real.sqrt (v j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (euclidNormSq v) :=
            Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j))
        _ = 1 := hv
    have hcov_open : sph ⊆ ⋃ x ∈ S, {v : Vec n | 0 < dot v x} := by
      intro v hv
      have hv_ne : v ≠ 0 := by
        intro h0
        have hv1 : euclidNorm (0 : Vec n) = 1 := h0 ▸ hv
        simp [euclidNorm, euclidNormSq] at hv1
      have hnot := hno_sep v hv_ne
      push Not at hnot
      obtain ⟨x, hxS, hpos⟩ := hnot
      exact Set.mem_biUnion hxS hpos
    have hopen : ∀ x ∈ S, IsOpen {v : Vec n | 0 < dot v x} := fun x _ =>
      isOpen_lt continuous_const (continuous_dot_left x)
    obtain ⟨F, hFS_sub, hF_fin, hFcov⟩ := hsph_comp.elim_finite_subcover_image hopen hcov_open
    let Ffin : Finset (Vec n) := hF_fin.toFinset
    have hFS : (Ffin : Set (Vec n)) ⊆ S := by
      intro x hx; exact hFS_sub (hF_fin.mem_toFinset.mp hx)
    have hsph_ne : sph.Nonempty := by
      refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩
      simp only [sph, Set.mem_ofPred_eq, euclidNorm, euclidNormSq]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hF_ne : Ffin.Nonempty := by
      obtain ⟨v, hv⟩ := hsph_ne
      obtain ⟨x, hxF, _⟩ := Set.mem_iUnion₂.mp (hFcov hv)
      exact ⟨x, hF_fin.mem_toFinset.mpr hxF⟩
    let KF : Set (Vec n) := convexHull ℝ (Ffin : Set (Vec n))
    have hKF_sub : KF ⊆ S := convexHull_min hFS hS_conv
    have hKF_comp : IsCompact KF := Set.Finite.isCompact_convexHull (𝕜 := ℝ) Ffin.finite_toSet
    have hKF_conv : Convex ℝ KF := convex_convexHull ℝ _
    let ψ : Vec n → ℝ := fun v => Ffin.sup' hF_ne (fun x => dot v x)
    have hψ_cont : Continuous ψ :=
      continuous_finset_sup' hF_ne fun x _ => continuous_dot_left x
    have hψ_pos : ∀ v ∈ sph, 0 < ψ v := by
      intro v hv
      obtain ⟨x, hxF, hpos⟩ := Set.mem_iUnion₂.mp (hFcov hv)
      exact lt_of_lt_of_le hpos (Finset.le_sup' (fun y => dot v y) (hF_fin.mem_toFinset.mpr hxF))
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hsph_comp.exists_isMinOn hsph_ne hψ_cont.continuousOn
    set δ := ψ v₀
    have hδ_pos : 0 < δ := hψ_pos v₀ hv₀_mem
    have hball_sub : {y : Vec n | euclidNorm y < δ} ⊆ KF := by
      intro y hy
      by_contra hy_not
      obtain ⟨L, α, hLy, hLKF⟩ := geometric_hahn_banach_point_closed hKF_conv hKF_comp.isClosed hy_not
      let u : Vec n := fun i => -(L (Pi.single i 1))
      have hL_eq : ∀ z : Vec n, L z = -(dot u z) := by
        intro z
        have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hz]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, dot, u, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hu_ne : u ≠ 0 := by
        intro hu0
        obtain ⟨x, hxF⟩ := hF_ne
        have h1 : L y < L x := lt_trans hLy (hLKF x (subset_convexHull ℝ _ hxF))
        rw [hL_eq y, hL_eq x, hu0] at h1
        simp [dot] at h1
      have hu_pos : 0 < euclidNorm u := by
        rw [euclidNorm, Real.sqrt_pos]
        have hex : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
        obtain ⟨i, hi⟩ := hex
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))
      let v : Vec n := (euclidNorm u)⁻¹ • u
      have hv_sph : v ∈ sph := by
        change euclidNorm v = 1
        have h1 : euclidNorm v = (euclidNorm u)⁻¹ * euclidNorm u := by
          simp only [v, euclidNorm, euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
            ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        rw [h1, inv_mul_cancel₀ hu_pos.ne']
      obtain ⟨x, hxF, hxv⟩ : ∃ x ∈ Ffin, δ ≤ dot v x := by
        obtain ⟨x, hxF, hxsup⟩ := Finset.exists_mem_eq_sup' hF_ne (fun x => dot v x)
        exact ⟨x, hxF, (hv₀_min hv_sph).trans (le_of_eq hxsup)⟩
      have h1 : L y < L x := lt_trans hLy (hLKF x (subset_convexHull ℝ _ hxF))
      rw [hL_eq y, hL_eq x] at h1
      have hdot_x : δ * euclidNorm u ≤ dot u x := by
        have hmul := mul_le_mul_of_nonneg_right hxv hu_pos.le
        simp only [v, dot_smul_left] at hmul
        rwa [mul_comm _ (dot u x), mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one] at hmul
      have hdot_y : dot u y ≤ euclidNorm u * euclidNorm y := by
        have hsq := dot_sq_le_mul u y
        calc dot u y ≤ |dot u y| := le_abs_self _
          _ = Real.sqrt ((dot u y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (euclidNormSq u * euclidNormSq y) := Real.sqrt_le_sqrt hsq
          _ = euclidNorm u * euclidNorm y := Real.sqrt_mul (euclidNormSq_nonneg u) _
      have hy_lt : euclidNorm y < δ := hy
      have hlt_uy : dot u y < δ * euclidNorm u := by
        calc dot u y ≤ euclidNorm u * euclidNorm y := hdot_y
          _ < euclidNorm u * δ := mul_lt_mul_of_pos_left hy_lt hu_pos
          _ = δ * euclidNorm u := mul_comm _ _
      linarith
    exact mem_interior.mpr ⟨{y : Vec n | euclidNorm y < δ}, hball_sub.trans hKF_sub,
      isOpen_lt hcont_en continuous_const, by simp [euclidNorm, euclidNormSq, hδ_pos]⟩

/-- Step 1 of conditional Jensen: `μ_X y ∈ closure {x | 0 < f x}` for `ν_Y`-a.e. `y`. -/
private theorem condMean_mem_closure_support {n : ℕ} {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X) :
    ∀ᵐ y ∂ν_Y, μ_X y ∈ closure {x : Vec n | 0 < f x} := by
  haveI : IsProbabilityMeasure π := hπ.prob
  haveI : IsProbabilityMeasure ν_Y := by rw [← hπ.snd]; exact isProb_map measurable_snd.aemeasurable
  set S : Set (Vec n) := {x | 0 < f x}
  have hK_conv : Convex ℝ (closure S) := hf.logLaw.concave.1.closure
  have hx_mem_S : ∀ᵐ z : Vec n × Vec n ∂π, z.1 ∈ S := by
    have hvol : ∀ᵐ x ∂LogConcaveEntropy278.densityMeasure volume f, x ∈ S := by
      rw [LogConcaveEntropy278.ae_densityMeasure_iff hf.logLaw.upper.measurable.aemeasurable]
      exact .of_forall fun _ hx => hx
    rw [← hπ.fst] at hvol
    exact ae_of_ae_map measurable_fst.aemeasurable hvol
  have hdot_cond : ∀ (u : Vec n) (A : Set (Vec n)), MeasurableSet A →
      (∫ z in Prod.snd ⁻¹' A, dot u z.1 ∂π) = ∫ z in Prod.snd ⁻¹' A, dot u (μ_X z.2) ∂π := by
    intro u A hA
    simp only [dot]
    rw [integral_finsetSum _ fun i _ =>
        ((coupling_fst_coord_integrable hf hπ i).1.integrableOn).const_mul (u i),
      integral_finsetSum _ fun i _ =>
        ((condMean_coord_integrable hμ i).integrableOn).const_mul (u i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, hμ.condEq i A hA]
  let U : Set (Vec n) := (closure S)ᶜ
  have hsep : ∀ z ∈ U, ∃ (u : Vec n) (c : ℝ),
      (∀ x ∈ closure S, dot u x ≤ c) ∧ c < dot u z := by
    intro z hz
    obtain ⟨L, α, hLz, hLK⟩ := geometric_hahn_banach_point_closed hK_conv isClosed_closure hz
    let u : Vec n := fun i => -(L (Pi.single i 1))
    have hL_eq : ∀ w : Vec n, L w = -(dot u w) := by
      intro w
      have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dot, u, mul_neg, Finset.sum_neg_distrib, neg_neg, mul_comm]
    refine ⟨u, -α, fun x hx => ?_, ?_⟩
    · have := (hLK x hx).le; rw [hL_eq x] at this; linarith
    · rw [hL_eq z] at hLz; linarith
  choose u_s c_s hu_s hc_s using hsep
  let fam : U → Set (Vec n) := fun z => {w | c_s z.1 z.2 < dot (u_s z.1 z.2) w}
  have hopen : ∀ z : U, IsOpen (fam z) := fun z =>
    isOpen_lt continuous_const (continuous_dot_right (u_s z.1 z.2))
  have hunion : (⋃ z : U, fam z) = U := by
    ext w
    simp only [Set.mem_iUnion, fam, Set.mem_ofPred_eq, U, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨z, hz⟩, hlt⟩ hwK; linarith [hu_s z hz w hwK]
    · intro hw; exact ⟨⟨w, hw⟩, hc_s w hw⟩
  obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable fam hopen
  have hnull_each : ∀ z ∈ T, ν_Y {y | μ_X y ∈ fam z} = 0 := by
    intro z _
    set A : Set (Vec n) := {y | c_s z.1 z.2 < dot (u_s z.1 z.2) (μ_X y)}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt measurable_const
        (Finset.measurable_sum Finset.univ fun i _ =>
          measurable_const.mul ((measurable_pi_apply i).comp hμ.measurable))
    have hint_x : Integrable (fun w : Vec n × Vec n => dot (u_s z.1 z.2) w.1) π := by
      simp only [dot]
      exact integrable_finsetSum _ fun i _ => (coupling_fst_coord_integrable hf hπ i).1.const_mul _
    have hint_μ : Integrable (fun w : Vec n × Vec n => dot (u_s z.1 z.2) (μ_X w.2)) π := by
      simp only [dot]
      exact integrable_finsetSum _ fun i _ => (condMean_coord_integrable hμ i).const_mul _
    have hle_x : (∫ w in Prod.snd ⁻¹' A, dot (u_s z.1 z.2) w.1 ∂π) ≤
        (∫ _w in Prod.snd ⁻¹' A, c_s z.1 z.2 ∂π) := by
      refine setIntegral_mono_ae_restrict hint_x.integrableOn (integrableOn_const (measure_ne_top _ _)) ?_
      filter_upwards [ae_restrict_of_ae hx_mem_S] with w hw
      exact hu_s z.1 z.2 w.1 (subset_closure hw)
    rw [hdot_cond (u_s z.1 z.2) A hA_meas] at hle_x
    have hdiff_nn : ∀ w : Vec n × Vec n, w ∈ Prod.snd ⁻¹' A →
        0 ≤ dot (u_s z.1 z.2) (μ_X w.2) - c_s z.1 z.2 :=
      fun w hw => sub_nonneg.mpr (le_of_lt hw)
    have hdiff_int : Integrable (fun w : Vec n × Vec n =>
        dot (u_s z.1 z.2) (μ_X w.2) - c_s z.1 z.2) (π.restrict (Prod.snd ⁻¹' A)) :=
      hint_μ.integrableOn.sub (integrableOn_const (measure_ne_top _ _))
    have hdiff_le0 : (∫ w in Prod.snd ⁻¹' A, (dot (u_s z.1 z.2) (μ_X w.2) - c_s z.1 z.2) ∂π) ≤ 0 := by
      rw [integral_sub hint_μ.integrableOn (integrableOn_const (measure_ne_top _ _))]
      linarith
    have hdiff_eq0 : (∫ w in Prod.snd ⁻¹' A, (dot (u_s z.1 z.2) (μ_X w.2) - c_s z.1 z.2) ∂π) = 0 :=
      le_antisymm hdiff_le0 (setIntegral_nonneg (hA_meas.preimage measurable_snd) hdiff_nn)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem (hA_meas.preimage measurable_snd) hdiff_nn) hdiff_int).mp hdiff_eq0
    have hae_empty : ∀ᵐ w ∂(π.restrict (Prod.snd ⁻¹' A)), False := by
      filter_upwards [hae0, ae_restrict_mem (hA_meas.preimage measurable_snd)] with w hw0 hwA
      have hpos : 0 < dot (u_s z.1 z.2) (μ_X w.2) - c_s z.1 z.2 := sub_pos.mpr hwA
      have hw0' : dot (u_s z.1 z.2) (μ_X w.2) - c_s z.1 z.2 = 0 := hw0
      linarith
    have hpi0 : π (Prod.snd ⁻¹' A) = 0 := by
      rw [ae_iff] at hae_empty
      have hcompl : {w : Vec n × Vec n | ¬ False} = Set.univ := by ext w; simp
      rw [hcompl, Measure.restrict_apply_univ] at hae_empty
      exact hae_empty
    rw [← hπ.snd]
    change (π.map Prod.snd) A = 0
    rw [Measure.map_apply measurable_snd hA_meas]
    exact hpi0
  have hbad : ν_Y {y | μ_X y ∉ closure S} = 0 := by
    have hsub : {y | μ_X y ∉ closure S} ⊆ ⋃ z ∈ T, {y | μ_X y ∈ fam z} := by
      intro y hy
      have hyU : μ_X y ∈ U := hy
      rw [← hunion, ← hT_cov] at hyU
      obtain ⟨z, hzT, hzfam⟩ := Set.mem_iUnion₂.mp hyU
      exact Set.mem_iUnion₂.mpr ⟨z, hzT, hzfam⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff hT_count).mpr hnull_each)
  exact ae_iff.mpr hbad

/-- Step 2 of conditional Jensen: scaled estimate at any `ε ∈ (0, 1)`. -/
private theorem condMean_jensen_scaled {n : ℕ} {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X)
    {M : ℝ} (hM : ∀ x, f x ≤ M)
    (hμ_mem_K : ∀ᵐ y ∂ν_Y, μ_X y ∈ closure {x : Vec n | 0 < f x})
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∫⁻ y : Vec n, ENNReal.ofReal (Real.log M - Real.log (f ((1 - ε) • μ_X y))) ∂ν_Y) ≤
      ENNReal.ofReal (Real.log M + (1 - ε) * diffEntropy f - ε * Real.log (f 0)) := by
  haveI : IsProbabilityMeasure π := hπ.prob
  haveI : IsProbabilityMeasure ν_Y := by rw [← hπ.snd]; exact isProb_map measurable_snd.aemeasurable
  set S : Set (Vec n) := {x | 0 < f x}
  have hS_conv : Convex ℝ S := hf.logLaw.concave.1
  have hK_conv : Convex ℝ (closure S) := hS_conv.closure
  have h0_int : (0 : Vec n) ∈ interior S := zero_mem_interior_support hf
  obtain ⟨r₀, hr₀_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hscale_mem : ∀ z ∈ closure S, (1 - ε) • z ∈ S := by
    intro z hz
    obtain ⟨s, hs_S, hs_ball⟩ := Metric.mem_closure_iff.mp hz ((ε / (1 - ε)) * r₀) (by positivity)
    let w : Vec n := ((1 - ε) / ε) • (z - s)
    have hw_ball : w ∈ Metric.ball (0 : Vec n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm]
      calc ((1 - ε) / ε) * dist z s < ((1 - ε) / ε) * ((ε / (1 - ε)) * r₀) :=
            mul_lt_mul_of_pos_left hs_ball (by positivity)
        _ = r₀ := by field_simp [hε0.ne', h1ε.ne']
    have hcomb : (1 - ε) • z = (1 - ε) • s + ε • w := by
      funext i; simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hε0.ne']; ring
    rw [hcomb]
    exact hS_conv hs_S (hball_sub hw_ball) h1ε.le hε0.le (by ring)
  have hx_mem_S : ∀ᵐ z : Vec n × Vec n ∂π, z.1 ∈ S := by
    have hvol : ∀ᵐ x ∂LogConcaveEntropy278.densityMeasure volume f, x ∈ S := by
      rw [LogConcaveEntropy278.ae_densityMeasure_iff hf.logLaw.upper.measurable.aemeasurable]
      exact .of_forall fun _ hx => hx
    rw [← hπ.fst] at hvol
    exact ae_of_ae_map measurable_fst.aemeasurable hvol
  have hdot_cond : ∀ (u : Vec n) (A : Set (Vec n)), MeasurableSet A →
      (∫ z in Prod.snd ⁻¹' A, dot u z.1 ∂π) = ∫ z in Prod.snd ⁻¹' A, dot u (μ_X z.2) ∂π := by
    intro u A hA
    simp only [dot]
    rw [integral_finsetSum _ fun i _ =>
        ((coupling_fst_coord_integrable hf hπ i).1.integrableOn).const_mul (u i),
      integral_finsetSum _ fun i _ =>
        ((condMean_coord_integrable hμ i).integrableOn).const_mul (u i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, hμ.condEq i A hA]
  have hlogf_vol : Integrable (fun x : Vec n => Real.log (f x))
      (LogConcaveEntropy278.densityMeasure volume f) := by
    rw [LogConcaveEntropy278.densityMeasure,
      integrable_withDensity_iff (hf.logLaw.upper.measurable.ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hf.logLaw.law.logInt.congr (.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hf.logLaw.nonneg x), mul_comm]
  have hlogf_int : Integrable (fun z : Vec n × Vec n => Real.log (f z.1)) π := by
    have h1 := hlogf_vol; rw [← hπ.fst] at h1
    exact h1.comp_measurable measurable_fst
  have hlogf_val : (∫ z : Vec n × Vec n, Real.log (f z.1) ∂π) = -diffEntropy f := by
    have hmap := integral_map measurable_fst.aemeasurable (f := fun x : Vec n => Real.log (f x))
      (by rw [hπ.fst]; exact hlogf_vol.aestronglyMeasurable)
    rw [← hmap, hπ.fst, LogConcaveEntropy278.densityMeasure,
      integral_withDensity_eq_integral_toReal_smul (hf.logLaw.upper.measurable.ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [diffEntropy, LogConcaveEntropy278.entropy, neg_neg]
    congr 1; funext x; simp [ENNReal.toReal_ofReal (hf.logLaw.nonneg x)]
  let hε : Vec n → ℝ := fun z => Real.log (f ((1 - ε) • z))
  let H : Set (Vec n × ℝ) := {p | p.1 ∈ closure S ∧ p.2 ≤ hε p.1}
  have hH_conv : Convex ℝ H := by
    rintro ⟨z₁, t₁⟩ ⟨hz₁, ht₁⟩ ⟨z₂, t₂⟩ ⟨hz₂, ht₂⟩ a b ha hb hab
    refine ⟨hK_conv hz₁ hz₂ ha hb hab, ?_⟩
    have hconc := hf.logLaw.concave.2 (hscale_mem z₁ hz₁) (hscale_mem z₂ hz₂) ha hb hab
    simp only [smul_eq_mul] at hconc
    have hlin : (1 - ε) • (a • z₁ + b • z₂) = a • ((1 - ε) • z₁) + b • ((1 - ε) • z₂) := by
      rw [smul_add, smul_comm (1 - ε) a z₁, smul_comm (1 - ε) b z₂]
    change a * t₁ + b * t₂ ≤ Real.log (f ((1 - ε) • (a • z₁ + b • z₂)))
    rw [hlin]
    exact (add_le_add (mul_le_mul_of_nonneg_left ht₁ ha) (mul_le_mul_of_nonneg_left ht₂ hb)).trans hconc
  have hH_closed : IsClosed H := by
    have hchar : H = {p : Vec n × ℝ | p.1 ∈ closure S ∧ Real.exp p.2 ≤ f ((1 - ε) • p.1)} := by
      ext ⟨z, t⟩; simp only [H, Set.mem_ofPred_eq, hε]
      exact ⟨fun ⟨hz, ht⟩ => ⟨hz, (Real.le_log_iff_exp_le (hscale_mem z hz)).mp ht⟩,
        fun ⟨hz, ht⟩ => ⟨hz, (Real.le_log_iff_exp_le (hscale_mem z hz)).mpr ht⟩⟩
    rw [hchar]
    have hu : UpperSemicontinuous (fun p : Vec n × ℝ => f ((1 - ε) • p.1) - Real.exp p.2) := by
      intro p c hc
      have hc' : f ((1 - ε) • p.1) - Real.exp p.2 < c := hc
      set b := (f ((1 - ε) • p.1) + (c + Real.exp p.2)) / 2
      have h1 : ∀ᶠ q in 𝓝 p, f ((1 - ε) • q.1) < b :=
        ((continuous_id.const_smul (1 - ε)).comp continuous_fst).continuousAt.eventually
          (hf.logLaw.upper _ b (by dsimp [b]; linarith [hc']))
      have h2 : ∀ᶠ q in 𝓝 p, b - c < Real.exp q.2 :=
        (Real.continuous_exp.comp continuous_snd).continuousAt.eventually
          (Ioi_mem_nhds (by dsimp [b]; linarith [hc']))
      filter_upwards [h1, h2] with q hq1 hq2; linarith
    have heq : {p : Vec n × ℝ | p.1 ∈ closure S ∧ Real.exp p.2 ≤ f ((1 - ε) • p.1)} =
        (Prod.fst ⁻¹' closure S) ∩ {p | 0 ≤ f ((1 - ε) • p.1) - Real.exp p.2} := by
      ext p; simp [sub_nonneg]
    rw [heq]
    exact (isClosed_closure.preimage continuous_fst).inter (hu.isClosed_preimage 0)
  let U_hyp : Set (Vec n × ℝ) := {p | p.1 ∈ closure S ∧ hε p.1 < p.2}
  have hsep_hyp : ∀ p ∈ U_hyp, ∃ (u : Vec n) (c : ℝ),
      (∀ w ∈ closure S, hε w ≤ dot u w + c) ∧ dot u p.1 + c < p.2 := by
    intro p hp
    have hp_not : p ∉ H := fun h => not_le.mpr hp.2 h.2
    obtain ⟨L, α, hLp, hLH⟩ := geometric_hahn_banach_point_closed hH_conv hH_closed hp_not
    let u0 : Vec n := fun i => L (Pi.single i 1, 0)
    let a0 : ℝ := L (0, 1)
    have hL_eq : ∀ q : Vec n × ℝ, L q = dot u0 q.1 + a0 * q.2 := by
      intro ⟨w, t⟩
      have hq : (w, t) =
          (∑ i : Fin n, w i • (Pi.single i (1 : ℝ), (0 : ℝ))) + t • ((0 : Vec n), (1 : ℝ)) := by
        apply Prod.ext
        · funext j
          simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_sum,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Ne.symm hij]
          · intro h; exact absurd (Finset.mem_univ j) h
        · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
            Finset.sum_const_zero, zero_add, mul_one]
      conv_lhs => rw [hq]
      rw [map_add, map_sum, map_smul, smul_eq_mul]
      simp only [map_smul, smul_eq_mul, dot, u0, a0]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      · exact mul_comm _ _
    have hlt_base : L p < L (p.1, hε p.1) := lt_trans hLp (hLH _ ⟨hp.1, le_rfl⟩)
    rw [hL_eq p, hL_eq (p.1, hε p.1)] at hlt_base
    have ha0_neg : a0 < 0 := by
      have hp2 : hε p.1 < p.2 := hp.2
      nlinarith
    have hneg_a0 : 0 < -a0 := neg_pos.mpr ha0_neg
    refine ⟨(-a0)⁻¹ • u0, (-a0)⁻¹ * (-α), fun w hw => ?_, ?_⟩
    · have h1 := (hLH (w, hε w) ⟨hw, le_rfl⟩).le
      rw [hL_eq (w, hε w)] at h1
      have h2 : (-a0) * hε w ≤ dot u0 w - α := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hneg_a0).le
      rw [← mul_assoc, inv_mul_cancel₀ hneg_a0.ne', one_mul] at h3
      rw [dot_smul_left]; linarith
    · rw [hL_eq p] at hLp
      have h2 : dot u0 p.1 - α < (-a0) * p.2 := by linarith
      have h3 := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hneg_a0)
      rw [← mul_assoc, inv_mul_cancel₀ hneg_a0.ne', one_mul] at h3
      rw [dot_smul_left]; linarith
  choose u_h c_h hu_h hc_h using hsep_hyp
  let fam : U_hyp → Set (Vec n × ℝ) := fun p => {q | dot (u_h p.1 p.2) q.1 + c_h p.1 p.2 < q.2}
  have hopen : ∀ p : U_hyp, IsOpen (fam p) := fun p =>
    isOpen_lt (((continuous_dot_right (u_h p.1 p.2)).comp continuous_fst).add continuous_const)
      continuous_snd
  obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable fam hopen
  have hT_enum : ∃ (u_seq : ℕ → Vec n) (c_seq : ℕ → ℝ),
      u_seq 0 = 0 ∧ c_seq 0 = Real.log M ∧
      (∀ m : ℕ, ∀ w ∈ closure S, hε w ≤ dot (u_seq m) w + c_seq m) ∧
      (∀ w ∈ closure S, ∀ t : ℝ, hε w < t → ∃ m : ℕ, dot (u_seq m) w + c_seq m < t) := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · exfalso
      have hp0 : ((0 : Vec n), hε 0 + 1) ∈ U_hyp := ⟨subset_closure (interior_subset h0_int), by linarith⟩
      have hmem_u : ((0 : Vec n), hε 0 + 1) ∈ ⋃ p : U_hyp, fam p :=
        Set.mem_iUnion.mpr ⟨⟨_, hp0⟩, hc_h _ hp0⟩
      rw [← hT_cov, hTe] at hmem_u; simp at hmem_u
    · obtain ⟨enum, henum⟩ := hT_count.exists_eq_range hTne
      refine ⟨fun m => match m with | 0 => 0 | m + 1 => u_h (enum m).1 (enum m).2,
        fun m => match m with | 0 => Real.log M | m + 1 => c_h (enum m).1 (enum m).2,
        rfl, rfl, fun m w hw => ?_, fun w hw t ht => ?_⟩
      · cases m with
        | zero =>
          simp only [dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hε]
          exact Real.log_le_log (hscale_mem w hw) (hM _)
        | succ m => exact hu_h (enum m).1 (enum m).2 w hw
      · have hmem : (w, t) ∈ ⋃ p : U_hyp, fam p :=
          Set.mem_iUnion.mpr ⟨⟨(w, t), ⟨hw, ht⟩⟩, hc_h (w, t) ⟨hw, ht⟩⟩
        rw [← hT_cov] at hmem
        obtain ⟨p, hpT, hp_fam⟩ := Set.mem_iUnion₂.mp hmem
        rw [henum] at hpT
        obtain ⟨m, rfl⟩ := hpT
        exact ⟨m + 1, hp_fam⟩
  obtain ⟨u_seq, c_seq, hu0, hc0, hL_ge, hL_approx⟩ := hT_enum
  let Lf : ℕ → Vec n → ℝ := fun m w => dot (u_seq m) w + c_seq m
  have hne_range : ∀ N : ℕ, (Finset.range (N + 1)).Nonempty :=
    fun N => ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let MN : ℕ → Vec n → ℝ := fun N w =>
    (Finset.range (N + 1)).inf' (hne_range N) (fun m => Lf m w)
  have hLf_meas : ∀ m, Measurable (fun y : Vec n => Lf m (μ_X y)) := fun m =>
    (Finset.measurable_sum Finset.univ fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).comp hμ.measurable)).add measurable_const
  have hMN_meas : ∀ N, Measurable (fun y : Vec n => MN N (μ_X y)) := by
    intro N; induction N with
    | zero => simpa [MN] using hLf_meas 0
    | succ k ihk =>
      have heq : (fun y : Vec n => MN (k + 1) (μ_X y)) =
          fun y => min (MN k (μ_X y)) (Lf (k + 1) (μ_X y)) := by
        funext y
        change (Finset.range (k + 2)).inf' (hne_range (k + 1)) (fun m => Lf m (μ_X y)) = _
        have hr : Finset.range (k + 2) = insert (k + 1) (Finset.range (k + 1)) :=
          Finset.range_add_one
        have heq_inf : (Finset.range (k + 2)).inf' (hne_range (k + 1)) (fun m => Lf m (μ_X y)) =
            (insert (k + 1) (Finset.range (k + 1))).inf' (by rw [← hr]; exact hne_range (k + 1))
              (fun m => Lf m (μ_X y)) := by congr 1
        rw [heq_inf, Finset.inf'_insert (hne_range k), min_comm]
      rw [heq]; exact ihk.min (hLf_meas (k + 1))
  have hMN_le_M : ∀ N w, MN N w ≤ Real.log M := fun N w => by
    have h0 := Finset.inf'_le (f := fun m => Lf m w) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    have hLf0 : Lf 0 w = Real.log M := by simp [Lf, hu0, hc0, dot]
    rwa [hLf0] at h0
  have hMN_ge_hε : ∀ N, ∀ w ∈ closure S, hε w ≤ MN N w := fun N w hw =>
    Finset.le_inf' _ _ fun m _ => hL_ge m w hw
  have hMN_int_π : ∀ N, Integrable (fun z : Vec n × Vec n => MN N (μ_X z.2)) π := by
    intro N
    have hLf_int : ∀ m, Integrable (fun z : Vec n × Vec n => Lf m (μ_X z.2)) π := fun m =>
      (integrable_finsetSum _ fun i _ => (condMean_coord_integrable hμ i).const_mul _).add
        (integrable_const _)
    have hdom : Integrable (fun z : Vec n × Vec n =>
        ∑ m ∈ Finset.range (N + 1), |Lf m (μ_X z.2)|) π :=
      integrable_finsetSum _ fun m _ => (hLf_int m).abs
    refine hdom.mono' ((hMN_meas N).comp measurable_snd).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_inf' (hne_range N) (fun m => Lf m (μ_X z.2))
    change |MN N (μ_X z.2)| ≤ _
    rw [show MN N (μ_X z.2) = Lf m (μ_X z.2) from hmeq]
    exact Finset.single_le_sum (f := fun j => |Lf j (μ_X z.2)|) (fun j _ => abs_nonneg _) hm
  have hε_int_x : Integrable (fun z : Vec n × Vec n => hε z.1) π := by
    have hbound : ∀ᵐ z : Vec n × Vec n ∂π,
        (1 - ε) * Real.log (f z.1) + ε * Real.log (f 0) ≤ hε z.1 ∧ hε z.1 ≤ Real.log M := by
      filter_upwards [hx_mem_S] with z hz
      have hconc := hf.logLaw.concave.2 hz (interior_subset h0_int) h1ε.le hε0.le (by ring)
      simp only [smul_eq_mul, smul_zero, add_zero] at hconc
      exact ⟨hconc, Real.log_le_log (hscale_mem z.1 (subset_closure hz)) (hM _)⟩
    have hmeas_hε : Measurable (fun z : Vec n × Vec n => hε z.1) := by
      have hcont_smul : Continuous (fun x : Vec n => (1 - ε) • x) := continuous_id.const_smul (1 - ε)
      have h1 : Measurable (fun x : Vec n => f ((1 - ε) • x)) :=
        hf.logLaw.upper.measurable.comp hcont_smul.measurable
      exact h1.log.comp measurable_fst
    have hdom_int : Integrable (fun z : Vec n × Vec n =>
        |(1 - ε) * Real.log (f z.1) + ε * Real.log (f 0)| + |Real.log M|) π :=
      (((hlogf_int.const_mul (1 - ε)).add (integrable_const _)).abs).add (integrable_const _)
    refine hdom_int.mono' hmeas_hε.aestronglyMeasurable ?_
    filter_upwards [hbound] with z ⟨hl, hu⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le ((1 - ε) * Real.log (f z.1) + ε * Real.log (f 0)), abs_nonneg (Real.log M)]
    · linarith [le_abs_self (Real.log M), abs_nonneg ((1 - ε) * Real.log (f z.1) + ε * Real.log (f 0))]
  have hMN_bound : ∀ N : ℕ,
      (∫ z : Vec n × Vec n, hε z.1 ∂π) ≤ ∫ z : Vec n × Vec n, MN N (μ_X z.2) ∂π := by
    intro N
    let piece : ℕ → Set (Vec n) := fun m =>
      {y | MN N (μ_X y) = Lf m (μ_X y) ∧ ∀ j < m, MN N (μ_X y) < Lf j (μ_X y)}
    have hpiece_meas : ∀ m, MeasurableSet (piece m) := fun m => by
      have heq : piece m = {y | MN N (μ_X y) = Lf m (μ_X y)} ∩
          ⋂ j ∈ ({j : ℕ | j < m} : Set ℕ), {y | MN N (μ_X y) < Lf j (μ_X y)} := by
        ext y; simp [piece]
      rw [heq]
      exact (measurableSet_eq_fun (hMN_meas N) (hLf_meas m)).inter
        (MeasurableSet.biInter (Set.to_countable _) fun j _ =>
          measurableSet_lt (hMN_meas N) (hLf_meas j))
    have hpiece_disj : ∀ m₁ ∈ Finset.range (N + 1), ∀ m₂ ∈ Finset.range (N + 1), m₁ ≠ m₂ →
        Disjoint (Prod.snd ⁻¹' piece m₁ : Set (Vec n × Vec n)) (Prod.snd ⁻¹' piece m₂) := by
      intro m₁ _ m₂ _ hne
      rw [Set.disjoint_left]; intro z hz₁ hz₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hz₁.1, hz₂.2 m₁ hlt]
      · linarith [hz₂.1, hz₁.2 m₂ hgt]
    have hpiece_union : (⋃ m ∈ Finset.range (N + 1), (Prod.snd ⁻¹' piece m : Set (Vec n × Vec n))) = Set.univ := by
      ext ⟨x, y⟩
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, Finset.mem_range]
      have hex : ∃ m, m < N + 1 ∧ MN N (μ_X y) = Lf m (μ_X y) := by
        obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_inf' (hne_range N) (fun m => Lf m (μ_X y))
        exact ⟨m, Finset.mem_range.mp hm, hmeq⟩
      let m₀ := Nat.find hex
      have hm₀ := Nat.find_spec hex
      refine ⟨m₀, hm₀.1, hm₀.2, fun j hj => ?_⟩
      have hle := Finset.inf'_le (f := fun m => Lf m (μ_X y))
        (Finset.mem_range.mpr (lt_trans hj hm₀.1))
      have hne : MN N (μ_X y) ≠ Lf j (μ_X y) := fun heq =>
        Nat.find_min hex hj ⟨lt_trans hj hm₀.1, heq⟩
      exact lt_of_le_of_ne hle hne
    have hsplit_lhs : (∫ z : Vec n × Vec n, hε z.1 ∂π) =
        ∑ m ∈ Finset.range (N + 1), ∫ z in Prod.snd ⁻¹' piece m, hε z.1 ∂π := by
      rw [← setIntegral_univ, ← hpiece_union,
        integral_biUnion_finset (Finset.range (N + 1))
          (fun m _ => (hpiece_meas m).preimage measurable_snd)
          hpiece_disj (fun m _ => hε_int_x.integrableOn)]
    have hsplit_rhs : (∫ z : Vec n × Vec n, MN N (μ_X z.2) ∂π) =
        ∑ m ∈ Finset.range (N + 1), ∫ z in Prod.snd ⁻¹' piece m, MN N (μ_X z.2) ∂π := by
      rw [← setIntegral_univ, ← hpiece_union,
        integral_biUnion_finset (Finset.range (N + 1))
          (fun m _ => (hpiece_meas m).preimage measurable_snd)
          hpiece_disj (fun m _ => (hMN_int_π N).integrableOn)]
    rw [hsplit_lhs, hsplit_rhs]
    refine Finset.sum_le_sum fun m _ => ?_
    have hLfx_int : Integrable (fun z : Vec n × Vec n => Lf m z.1) π :=
      (integrable_finsetSum _ fun i _ =>
        (coupling_fst_coord_integrable hf hπ i).1.const_mul _).add (integrable_const _)
    have h1 : (∫ z in Prod.snd ⁻¹' piece m, hε z.1 ∂π) ≤
        ∫ z in Prod.snd ⁻¹' piece m, Lf m z.1 ∂π := by
      refine setIntegral_mono_ae_restrict hε_int_x.integrableOn hLfx_int.integrableOn ?_
      filter_upwards [ae_restrict_of_ae hx_mem_S] with z hz
      exact hL_ge m z.1 (subset_closure hz)
    have h2 : (∫ z in Prod.snd ⁻¹' piece m, Lf m z.1 ∂π) =
        ∫ z in Prod.snd ⁻¹' piece m, Lf m (μ_X z.2) ∂π := by
      simp only [Lf]
      have hdot1 : Integrable (fun z : Vec n × Vec n => dot (u_seq m) z.1) π := by
        simp only [dot]
        exact integrable_finsetSum _ fun i _ =>
          (coupling_fst_coord_integrable hf hπ i).1.const_mul _
      have hdot2 : Integrable (fun z : Vec n × Vec n => dot (u_seq m) (μ_X z.2)) π := by
        simp only [dot]
        exact integrable_finsetSum _ fun i _ => (condMean_coord_integrable hμ i).const_mul _
      rw [integral_add hdot1.integrableOn (integrableOn_const (measure_ne_top _ _)),
        integral_add hdot2.integrableOn (integrableOn_const (measure_ne_top _ _)),
        hdot_cond (u_seq m) (piece m) (hpiece_meas m)]
    have h3 : (∫ z in Prod.snd ⁻¹' piece m, Lf m (μ_X z.2) ∂π) =
        ∫ z in Prod.snd ⁻¹' piece m, MN N (μ_X z.2) ∂π :=
      setIntegral_congr_fun ((hpiece_meas m).preimage measurable_snd) fun z hz => hz.1.symm
    linarith
  have hMN_anti : ∀ y : Vec n, Antitone (fun N : ℕ => MN N y) := by
    intro y N₁ N₂ hN
    refine Finset.le_inf' _ _ fun m hm => ?_
    exact Finset.inf'_le (f := fun m => Lf m y)
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.add_le_add_right hN 1)))
  have hsup_eq : ∀ᵐ y ∂ν_Y,
      ENNReal.ofReal (Real.log M - hε (μ_X y)) =
        ⨆ N : ℕ, ENNReal.ofReal (Real.log M - MN N (μ_X y)) := by
    filter_upwards [hμ_mem_K] with y hy
    apply le_antisymm
    · have hfin : (⨆ N : ℕ, ENNReal.ofReal (Real.log M - MN N (μ_X y))) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (iSup_le fun N =>
          ENNReal.ofReal_le_ofReal (sub_le_sub_left (hMN_ge_hε N (μ_X y) hy) _)) ENNReal.ofReal_lt_top)
      rw [ENNReal.ofReal_le_iff_le_toReal hfin]
      by_contra hlt; push Not at hlt
      set B := (⨆ N : ℕ, ENNReal.ofReal (Real.log M - MN N (μ_X y))).toReal
      set t := Real.log M - (B + (Real.log M - hε (μ_X y))) / 2
      have ht_gt : hε (μ_X y) < t := by dsimp [t]; linarith
      obtain ⟨m, hm⟩ := hL_approx (μ_X y) hy t ht_gt
      have hMN_le : MN m (μ_X y) ≤ Lf m (μ_X y) :=
        Finset.inf'_le (f := fun j => Lf j (μ_X y)) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hge : ENNReal.ofReal (Real.log M - MN m (μ_X y)) ≤
          ⨆ N : ℕ, ENNReal.ofReal (Real.log M - MN N (μ_X y)) :=
        le_iSup (fun N => ENNReal.ofReal (Real.log M - MN N (μ_X y))) m
      have htr := ENNReal.toReal_mono hfin hge
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hMN_le_M m (μ_X y)))] at htr
      dsimp only [t, B] at hm htr; linarith
    · exact iSup_le fun N => ENNReal.ofReal_le_ofReal (sub_le_sub_left (hMN_ge_hε N (μ_X y) hy) _)
  have hmono_enn : Monotone (fun N : ℕ => fun y : Vec n => ENNReal.ofReal (Real.log M - MN N (μ_X y))) :=
    fun N₁ N₂ hN y => ENNReal.ofReal_le_ofReal (sub_le_sub_left (hMN_anti (μ_X y) hN) _)
  have hMN_enn_meas : ∀ N, Measurable (fun y : Vec n => ENNReal.ofReal (Real.log M - MN N (μ_X y))) :=
    fun N => (measurable_const.sub (hMN_meas N)).ennreal_ofReal
  rw [lintegral_congr_ae hsup_eq, lintegral_iSup hMN_enn_meas hmono_enn]
  refine iSup_le fun N => ?_
  have hmap_eq : (∫⁻ y : Vec n, ENNReal.ofReal (Real.log M - MN N (μ_X y)) ∂ν_Y) =
      ∫⁻ z : Vec n × Vec n, ENNReal.ofReal (Real.log M - MN N (μ_X z.2)) ∂π := by
    rw [← hπ.snd, lintegral_map (hMN_enn_meas N) measurable_snd]
  rw [hmap_eq]
  have hdiff_int : Integrable (fun z : Vec n × Vec n => Real.log M - MN N (μ_X z.2)) π :=
    (integrable_const _).sub (hMN_int_π N)
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int
    (.of_forall fun z => sub_nonneg.mpr (hMN_le_M N _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_sub (integrable_const _) (hMN_int_π N), integral_const, probReal_univ, one_smul]
  have hconc_int : (1 - ε) * (-diffEntropy f) + ε * Real.log (f 0) ≤
      ∫ z : Vec n × Vec n, hε z.1 ∂π := by
    have hconc_ae : ∀ᵐ z : Vec n × Vec n ∂π,
        (1 - ε) * Real.log (f z.1) + ε * Real.log (f 0) ≤ hε z.1 := by
      filter_upwards [hx_mem_S] with z hz
      have hconc := hf.logLaw.concave.2 hz (interior_subset h0_int) h1ε.le hε0.le (by ring)
      simpa only [smul_eq_mul, smul_zero, add_zero] using hconc
    have hlhs_int : Integrable (fun z : Vec n × Vec n => (1 - ε) * Real.log (f z.1) + ε * Real.log (f 0)) π :=
      (hlogf_int.const_mul (1 - ε)).add (integrable_const _)
    have hl := integral_mono_ae hlhs_int hε_int_x hconc_ae
    rw [integral_add (hlogf_int.const_mul (1 - ε)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hlogf_val] at hl
    exact hl
  linarith [hMN_bound N]

/-- Step 3 (complete conditional Jensen inequality for `log f` via Fatou's lemma). -/
theorem condMean_jensen_log_density {n : ℕ} {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X) :
    (∀ᵐ y ∂ν_Y, 0 < f (μ_X y)) ∧
    Integrable (fun y : Vec n => Real.log (f (μ_X y))) ν_Y ∧
    -diffEntropy f ≤ ∫ y : Vec n, Real.log (f (μ_X y)) ∂ν_Y := by
  haveI : IsProbabilityMeasure π := hπ.prob
  haveI : IsProbabilityMeasure ν_Y := by rw [← hπ.snd]; exact isProb_map measurable_snd.aemeasurable
  set S : Set (Vec n) := {x | 0 < f x}
  have h0_int : (0 : Vec n) ∈ interior S := zero_mem_interior_support hf
  obtain ⟨r₀, hr₀_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  have hμ_mem_K : ∀ᵐ y ∂ν_Y, μ_X y ∈ closure S := condMean_mem_closure_support hf hπ hμ
  obtain ⟨x₀, hx₀_pos, hx₀_max⟩ := hf.logLaw.mode
  set M := f x₀
  have hM_pos : 0 < M := hx₀_pos
  have hscale_mem : ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ z ∈ closure S, (1 - ε) • z ∈ S := by
    intro ε hε0 hε1 z hz
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    obtain ⟨s, hs_S, hs_ball⟩ := Metric.mem_closure_iff.mp hz ((ε / (1 - ε)) * r₀) (by positivity)
    let w : Vec n := ((1 - ε) / ε) • (z - s)
    have hw_ball : w ∈ Metric.ball (0 : Vec n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm]
      calc ((1 - ε) / ε) * dist z s < ((1 - ε) / ε) * ((ε / (1 - ε)) * r₀) :=
            mul_lt_mul_of_pos_left hs_ball (by positivity)
        _ = r₀ := by field_simp [hε0.ne', h1ε.ne']
    have hcomb : (1 - ε) • z = (1 - ε) • s + ε • w := by
      funext i; simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hε0.ne']; ring
    rw [hcomb]
    exact hf.logLaw.concave.1 hs_S (hball_sub hw_ball) h1ε.le hε0.le (by ring)
  let eps : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 2)
  have heps0 : ∀ k, 0 < eps k := fun k => by dsimp [eps]; positivity
  have heps1 : ∀ k, eps k < 1 := fun k => by
    dsimp [eps]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let g_seq : ℕ → Vec n → ℝ≥0∞ := fun k y =>
    ENNReal.ofReal (Real.log M - Real.log (f ((1 - eps k) • μ_X y)))
  have hg_meas : ∀ k, Measurable (g_seq k) := fun k =>
    (measurable_const.sub
      ((hf.logLaw.upper.measurable.comp
        ((continuous_id.const_smul (1 - eps k)).measurable.comp hμ.measurable)).log)).ennreal_ofReal
  have hfatou : (∫⁻ y : Vec n, liminf (fun k => g_seq k y) atTop ∂ν_Y) ≤
      liminf (fun k => ∫⁻ y : Vec n, g_seq k y ∂ν_Y) atTop :=
    lintegral_liminf_le hg_meas
  have he0 : Tendsto eps atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : eps = fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
      funext k; dsimp [eps]; push_cast; ring
    rw [h2]; exact h1.comp (tendsto_add_atTop_nat 1)
  have hlim_rhs : liminf (fun k => ∫⁻ y : Vec n, g_seq k y ∂ν_Y) atTop ≤
      ENNReal.ofReal (Real.log M + diffEntropy f) := by
    have hle_seq : ∀ k, (∫⁻ y : Vec n, g_seq k y ∂ν_Y) ≤
        ENNReal.ofReal (Real.log M + (1 - eps k) * diffEntropy f - eps k * Real.log (f 0)) :=
      fun k => condMean_jensen_scaled hf hπ hμ hx₀_max hμ_mem_K (heps0 k) (heps1 k)
    have htend_rhs : Tendsto (fun k : ℕ =>
        ENNReal.ofReal (Real.log M + (1 - eps k) * diffEntropy f - eps k * Real.log (f 0)))
        atTop (𝓝 (ENNReal.ofReal (Real.log M + diffEntropy f))) := by
      have hreal : Tendsto (fun k : ℕ =>
          Real.log M + (1 - eps k) * diffEntropy f - eps k * Real.log (f 0))
          atTop (𝓝 (Real.log M + diffEntropy f)) := by
        have h1 : Tendsto (fun k : ℕ =>
            Real.log M + (1 - eps k) * diffEntropy f - eps k * Real.log (f 0))
            atTop (𝓝 (Real.log M + (1 - 0) * diffEntropy f - 0 * Real.log (f 0))) :=
          ((tendsto_const_nhds.add ((tendsto_const_nhds.sub he0).mul tendsto_const_nhds)).sub
            (he0.mul tendsto_const_nhds))
        simpa [sub_zero, one_mul, zero_mul] using h1
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    calc liminf (fun k => ∫⁻ y : Vec n, g_seq k y ∂ν_Y) atTop
        ≤ liminf (fun k => ENNReal.ofReal (Real.log M + (1 - eps k) * diffEntropy f - eps k * Real.log (f 0))) atTop :=
          liminf_le_liminf (Eventually.of_forall hle_seq)
      _ = ENNReal.ofReal (Real.log M + diffEntropy f) := htend_rhs.liminf_eq
  have hfatou_le : (∫⁻ y : Vec n, liminf (fun k => g_seq k y) atTop ∂ν_Y) ≤
      ENNReal.ofReal (Real.log M + diffEntropy f) := hfatou.trans hlim_rhs
  have hlim_seq_pt : ∀ y : Vec n, Tendsto (fun k : ℕ => (1 - eps k) • μ_X y) atTop (𝓝 (μ_X y)) := by
    intro y
    have h1 : Tendsto (fun k : ℕ => 1 - eps k) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub he0
    simpa using h1.smul_const (μ_X y)
  have hle_liminf_nat : ∀ (u : ℕ → ℝ≥0∞) (c : ℝ≥0∞), (∀ᶠ k in atTop, c ≤ u k) →
      c ≤ liminf u atTop := by
    intro u c hev
    rw [Filter.liminf_eq_iSup_iInf_of_nat]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    exact le_iSup_of_le N₀ (le_iInf fun k => le_iInf fun hk => hN₀ k hk)
  have hliminf_top_of_zero : ∀ y : Vec n, μ_X y ∈ closure S → f (μ_X y) = 0 →
      liminf (fun k => g_seq k y) atTop = ⊤ := by
    intro y hyK hf0
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    obtain ⟨B, hB_gt⟩ : ∃ B : ℝ, 0 < B ∧ c < ENNReal.ofReal B := by
      have hBpos : 0 < c.toReal + 1 := by positivity
      refine ⟨c.toReal + 1, hBpos, ?_⟩
      conv_lhs => rw [← ENNReal.ofReal_toReal hc.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hBpos).mpr (lt_add_one c.toReal)
    set δ := M * Real.exp (-B)
    have hδ_pos : 0 < δ := by positivity
    have hlt_δ : f (μ_X y) < δ := by rw [hf0]; exact hδ_pos
    have hev : ∀ᶠ k in atTop, f ((1 - eps k) • μ_X y) < δ :=
      (hlim_seq_pt y).eventually (hf.logLaw.upper (μ_X y) δ hlt_δ)
    refine hle_liminf_nat _ c ?_
    filter_upwards [hev] with k hk
    have hpos_k : 0 < f ((1 - eps k) • μ_X y) := hscale_mem (heps0 k) (heps1 k) (μ_X y) hyK
    have hlog_lt : Real.log (f ((1 - eps k) • μ_X y)) < Real.log M - B := by
      have h1 := Real.log_lt_log hpos_k hk
      dsimp only [δ] at h1
      rw [Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    exact hB_gt.2.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hliminf_ge_pos : ∀ y : Vec n, μ_X y ∈ closure S → 0 < f (μ_X y) →
      ENNReal.ofReal (Real.log M - Real.log (f (μ_X y))) ≤ liminf (fun k => g_seq k y) atTop := by
    intro y hyK hfpos
    have hle_all : ∀ η : ℝ, 0 < η →
        ENNReal.ofReal (Real.log M - Real.log (f (μ_X y)) - η) ≤
          liminf (fun k => g_seq k y) atTop := by
      intro η hη
      have hlt : f (μ_X y) < f (μ_X y) * Real.exp η :=
        lt_mul_of_one_lt_right hfpos (Real.one_lt_exp_iff.mpr hη)
      have hev : ∀ᶠ k in atTop, f ((1 - eps k) • μ_X y) < f (μ_X y) * Real.exp η :=
        (hlim_seq_pt y).eventually (hf.logLaw.upper (μ_X y) _ hlt)
      refine hle_liminf_nat _ _ ?_
      filter_upwards [hev] with k hk
      have hpos_k : 0 < f ((1 - eps k) • μ_X y) := hscale_mem (heps0 k) (heps1 k) (μ_X y) hyK
      have hlog := Real.log_lt_log hpos_k hk
      rw [Real.log_mul hfpos.ne' (Real.exp_pos η).ne', Real.log_exp] at hlog
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have htend_η : Tendsto (fun m : ℕ =>
        ENNReal.ofReal (Real.log M - Real.log (f (μ_X y)) - (1 : ℝ) / ((m : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal (Real.log M - Real.log (f (μ_X y))))) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hr : Tendsto (fun m : ℕ => Real.log M - Real.log (f (μ_X y)) - (1 : ℝ) / ((m : ℝ) + 1))
          atTop (𝓝 (Real.log M - Real.log (f (μ_X y)))) := by
        simpa using tendsto_const_nhds.sub h0
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    exact le_of_tendsto htend_η (Eventually.of_forall fun m => hle_all _ (by positivity))
  have hfin_ae : ∀ᵐ y ∂ν_Y, liminf (fun k => g_seq k y) atTop ≠ ⊤ :=
    (ae_lt_top (Measurable.liminf hg_meas) (lt_of_le_of_lt hfatou_le ENNReal.ofReal_lt_top).ne).mono
      fun _ h => h.ne
  have hμ_pos : ∀ᵐ y ∂ν_Y, 0 < f (μ_X y) := by
    filter_upwards [hμ_mem_K, hfin_ae] with y hyK hyfin
    rcases (hf.logLaw.nonneg (μ_X y)).eq_or_lt with h0 | hpos
    · exact absurd (hliminf_top_of_zero y hyK h0.symm) hyfin
    · exact hpos
  have hdiff_lint : (∫⁻ y : Vec n, ENNReal.ofReal (Real.log M - Real.log (f (μ_X y))) ∂ν_Y) ≤
      ENNReal.ofReal (Real.log M + diffEntropy f) := by
    refine (lintegral_mono_ae ?_).trans hfatou_le
    filter_upwards [hμ_mem_K, hμ_pos] with y hyK hypos
    exact hliminf_ge_pos y hyK hypos
  have hdiff_nn : ∀ᵐ y ∂ν_Y, 0 ≤ Real.log M - Real.log (f (μ_X y)) := by
    filter_upwards [hμ_pos] with y hypos
    exact sub_nonneg.mpr (Real.log_le_log hypos (hx₀_max _))
  have hdiff_meas : Measurable (fun y : Vec n => Real.log M - Real.log (f (μ_X y))) :=
    measurable_const.sub ((hf.logLaw.upper.measurable.comp hμ.measurable).log)
  have hdiff_int : Integrable (fun y : Vec n => Real.log M - Real.log (f (μ_X y))) ν_Y := by
    refine ⟨hdiff_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hae_norm : (fun y : Vec n => ‖Real.log M - Real.log (f (μ_X y))‖ₑ) =ᵐ[ν_Y]
        fun y => ENNReal.ofReal (Real.log M - Real.log (f (μ_X y))) := by
      filter_upwards [hdiff_nn] with y hy; exact Real.enorm_eq_ofReal hy
    rw [lintegral_congr_ae hae_norm]
    exact lt_of_le_of_lt hdiff_lint ENNReal.ofReal_lt_top
  have hlogμ_int : Integrable (fun y : Vec n => Real.log (f (μ_X y))) ν_Y := by
    have heq : (fun y : Vec n => Real.log (f (μ_X y))) =
        fun y => Real.log M - (Real.log M - Real.log (f (μ_X y))) := by funext y; ring
    rw [heq]; exact (integrable_const _).sub hdiff_int
  have hdiff_real : (∫ y : Vec n, (Real.log M - Real.log (f (μ_X y))) ∂ν_Y) ≤
      Real.log M + diffEntropy f := by
    have h1 := hdiff_lint
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int hdiff_nn] at h1
    have hnn : 0 ≤ Real.log M + diffEntropy f := by
      have hge0 : 0 ≤ ∫ x : Vec n, f x * (Real.log M - Real.log (f x)) :=
        integral_nonneg fun x => by
          rcases (hf.logLaw.nonneg x).eq_or_lt with hx0 | hxpos
          · simp [← hx0]
          · exact mul_nonneg hxpos.le (sub_nonneg.mpr (Real.log_le_log hxpos (hx₀_max x)))
      have heq_ent : (∫ x : Vec n, f x * (Real.log M - Real.log (f x))) =
          Real.log M + diffEntropy f := by
        have : (fun x : Vec n => f x * (Real.log M - Real.log (f x))) =
            fun x => f x * Real.log M - f x * Real.log (f x) := by funext x; ring
        rw [this, integral_sub (hf.logLaw.law.integrable.mul_const _) hf.logLaw.law.logInt,
          integral_mul_const, hf.logLaw.mass, one_mul, diffEntropy, LogConcaveEntropy278.entropy]
        ring
      linarith
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp h1
  rw [integral_sub (integrable_const _) hlogμ_int, integral_const, probReal_univ, one_smul] at hdiff_real
  exact ⟨hμ_pos, hlogμ_int, by linarith⟩

/-! ## Component 1 & 2: General-target and Isotropic-target Upper Bounds of Theorem 10.1 -/

/-- Core upper bound in canonical coordinates `F = {0}^d × ℝ^k` for a given `lam > 0`. -/
private theorem upper_bound_canonical_of_lam {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k)
    {d k : ℕ} (hk : 1 ≤ k) {f : Vec (d + k) → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec (d + k))} (hν : HasDensityFiniteFirstMoment ν_Y)
    {π : Measure (Vec (d + k) × Vec (d + k))} (hπ : IsCoupling π f ν_Y)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {w lam : ℝ} (hw : 0 ≤ w) (hlam : 0 < lam)
    (hlam_inf : p = ∞ → w ≤ lam)
    (X_src : Vec (d + k) × Vec (d + k) → Vec (d + k))
    (hX_meas : Measurable X_src)
    (hX_pos : ∀ᵐ z ∂π, 0 < f (X_src z))
    (hX_int : Integrable (fun z => Real.log (f (X_src z))) π)
    (hX_ent : -diffEntropy f ≤ ∫ z, Real.log (f (X_src z)) ∂π)
    (hF : ∀ᵐ z ∂π, InRange (diagLastProj d k) (z.2 - X_src z))
    (hLp : lpDispNorm p π (fun z => z.2 - X_src z) ≤ ENNReal.ofReal w) :
    let u := Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * lam
    let α : ℝ := if p = ∞ then (3 : ℝ) / 2 else (3 : ℝ) / 2 - 1 / p.toReal
    let C_env : ℝ := 8 * Real.exp 1 * Real.sqrt 3 * C₀
    let cost : ℝ := if p = ∞ then 0 else (w / lam) ^ p.toReal
    extEntropy ν_Y ≤
      ((diffEntropy f +
        Real.log (1 + ∑ j ∈ Finset.Icc 1 k, (C_env * u / (j : ℝ) ^ α) ^ j) + cost : ℝ) : EReal) := by
  intro u α C_env cost
  haveI : IsProbabilityMeasure π := hπ.prob
  haveI : IsProbabilityMeasure ν_Y := hν.prob
  let q := envQ d k f p lam
  have hq_meas : Measurable q := (envQ_upperSemicontinuous hf.logLaw hp hlam).measurable
  have hq_nn : ∀ y, 0 ≤ q y := envQ_nonneg hf.logLaw hp hlam
  obtain ⟨x₀, hx₀_pos, hx₀_max⟩ := hf.logLaw.mode
  have hq_lint := lintegral_envQ_le hC₀ hprof hk hf hp hlam
  have hq_int : Integrable q volume := by
    refine ⟨hq_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun y => ‖q y‖ₑ) = fun y => ENNReal.ofReal (q y) := by
      funext y; exact Real.enorm_eq_ofReal (hq_nn y)
    rw [heq]
    exact lt_of_le_of_lt hq_lint ENNReal.ofReal_lt_top
  have hq_mass_ge1 : 1 ≤ ∫ y, q y := by
    rw [← hf.logLaw.mass]
    exact integral_mono hf.logLaw.law.integrable hq_int (envQ_ge_self hf.logLaw hp hlam)
  have hq_mass_pos : 0 < ∫ y, q y := lt_of_lt_of_le zero_lt_one hq_mass_ge1
  have hq_mass_le : (∫ y, q y) ≤
      1 + ∑ j ∈ Finset.Icc 1 k, (C_env * u / (j : ℝ) ^ α) ^ j := by
    have hsum_nn : 0 ≤ 1 + ∑ j ∈ Finset.Icc 1 k, (C_env * u / (j : ℝ) ^ α) ^ j :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hq_int (.of_forall hq_nn)] at hq_lint
    exact (ENNReal.ofReal_le_ofReal_iff hsum_nn).mp hq_lint
  have hcont_en : Continuous (euclidNorm (n := d + k)) := continuous_euclidNorm
  let φ_cost : Vec (d + k) × Vec (d + k) → ℝ := fun z =>
    if p = ∞ then 0 else (euclidNorm (z.2 - X_src z) / lam) ^ p.toReal
  have hcost_int_le : Integrable φ_cost π ∧ (∫ z, φ_cost z ∂π) ≤ cost := by
    by_cases hpinf : p = ∞
    · simp only [φ_cost, cost, hpinf, ↓reduceIte]
      exact ⟨integrable_const 0, by simp⟩
    · simp only [φ_cost, cost, hpinf, ↓reduceIte]
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpinf
      have hp_ne0 : p ≠ 0 := by positivity
      have h_eLp := hLp
      have h_aesm : AEStronglyMeasurable (fun z : Vec (d + k) × Vec (d + k) => euclidNorm (z.2 - X_src z)) π :=
        (hcont_en.measurable.comp (measurable_snd.sub hX_meas)).aestronglyMeasurable
      rw [lpDispNorm, eLpNorm_eq_eLpNorm' hp_ne0 hpinf, eLpNorm'_eq_lintegral_enorm] at h_eLp
      swap; · exact h_aesm
      have hlint_le : (∫⁻ z, ‖euclidNorm (z.2 - X_src z)‖ₑ ^ p.toReal ∂π) ≤
          ENNReal.ofReal (w ^ p.toReal) := by
        have h1 := ENNReal.rpow_le_rpow h_eLp hp_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hw hp_pos.le] at h1
        exact h1
      have hmeas_φ : Measurable (fun z : Vec (d + k) × Vec (d + k) =>
          (euclidNorm (z.2 - X_src z) / lam) ^ p.toReal) :=
        (((hcont_en.measurable.comp (measurable_snd.sub hX_meas)).div_const lam).pow_const p.toReal)
      have hlint_φ : (∫⁻ z, ENNReal.ofReal ((euclidNorm (z.2 - X_src z) / lam) ^ p.toReal) ∂π) ≤
          ENNReal.ofReal ((w / lam) ^ p.toReal) := by
        have hfactor : ∀ z : Vec (d + k) × Vec (d + k),
            ENNReal.ofReal ((euclidNorm (z.2 - X_src z) / lam) ^ p.toReal) =
              ENNReal.ofReal ((lam⁻¹) ^ p.toReal) * ‖euclidNorm (z.2 - X_src z)‖ₑ ^ p.toReal := by
          intro z
          rw [div_eq_mul_inv, Real.mul_rpow (euclidNorm_nonneg _) (inv_pos.mpr hlam).le,
            mul_comm, ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (euclidNorm_nonneg _) hp_pos.le,
            Real.enorm_eq_ofReal (euclidNorm_nonneg _)]
        simp_rw [hfactor]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hmul_l : ENNReal.ofReal (lam⁻¹ ^ p.toReal) *
              (∫⁻ z, ‖euclidNorm (z.2 - X_src z)‖ₑ ^ p.toReal ∂π) ≤
            ENNReal.ofReal (lam⁻¹ ^ p.toReal) * ENNReal.ofReal (w ^ p.toReal) := by gcongr
        refine hmul_l.trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (inv_pos.mpr hlam).le hw,
          mul_comm, ← div_eq_mul_inv]
      have hint_φ : Integrable (fun z => (euclidNorm (z.2 - X_src z) / lam) ^ p.toReal) π := by
        refine ⟨hmeas_φ.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have heq : (fun z => ‖(euclidNorm (z.2 - X_src z) / lam) ^ p.toReal‖ₑ) =
            fun z => ENNReal.ofReal ((euclidNorm (z.2 - X_src z) / lam) ^ p.toReal) := by
          funext z; exact Real.enorm_eq_ofReal (Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg _) hlam.le) _)
        rw [heq]
        exact lt_of_le_of_lt hlint_φ ENNReal.ofReal_lt_top
      refine ⟨hint_φ, ?_⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint_φ
        (.of_forall fun z => Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg _) hlam.le) _)] at hlint_φ
      exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (div_nonneg hw hlam.le) _)).mp hlint_φ
  have hinf_ae : p = ∞ → ∀ᵐ z ∂π, euclidNorm (z.2 - X_src z) ≤ lam := by
    intro hpinf
    have h_aesm : AEStronglyMeasurable (fun z : Vec (d + k) × Vec (d + k) => euclidNorm (z.2 - X_src z)) π :=
      (hcont_en.measurable.comp (measurable_snd.sub hX_meas)).aestronglyMeasurable
    have h1 := hLp
    rw [lpDispNorm, hpinf, eLpNorm_exponent_top] at h1
    swap; · exact h_aesm
    have hae := ae_le_eLpNormEssSup (f := fun z : Vec (d + k) × Vec (d + k) => euclidNorm (z.2 - X_src z))
      (μ := π)
    filter_upwards [hae] with z hz
    have h2 : ‖euclidNorm (z.2 - X_src z)‖ₑ ≤ ENNReal.ofReal w := hz.trans h1
    rw [Real.enorm_eq_ofReal (euclidNorm_nonneg _)] at h2
    exact ((ENNReal.ofReal_le_ofReal_iff hw).mp h2).trans (hlam_inf hpinf)
  have hpt_q : ∀ᵐ z : Vec (d + k) × Vec (d + k) ∂π,
      0 < q z.2 ∧ Real.log (f (X_src z)) - φ_cost z ≤ Real.log (q z.2) := by
    by_cases hpinf : p = ∞
    · filter_upwards [hX_pos, hF, hinf_ae hpinf] with z hz_pos hzF hnorm_le
      let v : Vec k := (coordSplit d k (z.2 - X_src z)).2
      have hjoin_eq : coordJoin (0 : Vec d) v = z.2 - X_src z := by
        have h0 := (inRange_diagLastProj_iff (z.2 - X_src z)).mp hzF
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [coordJoin, Fin.append_left, Pi.zero_apply]
          exact (h0 a).symm
        · simp only [coordJoin, Fin.append_right, v]
          change (z.2 - X_src z) (finSumFinEquiv (Sum.inr b)) = (z.2 - X_src z) (Fin.natAdd d b)
          simp [finSumFinEquiv]
      have hv_norm : euclidNorm v = euclidNorm (z.2 - X_src z) := by
        rw [← hjoin_eq]
        simp only [euclidNorm, euclidNormSq]
        congr 1; rw [Fin.sum_univ_add]
        have h1 : (∑ i : Fin d, (coordJoin (0 : Vec d) v) (Fin.castAdd k i) ^ 2) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [coordJoin, Fin.append_left]
        rw [h1, zero_add]
        refine Finset.sum_congr rfl fun j _ => by simp [coordJoin, Fin.append_right]
      have hv_le : euclidNorm v ≤ lam := by rwa [hv_norm]
      have hbdd : BddAbove (Set.range fun v' : {v' : Vec k // euclidNorm v' ≤ lam} =>
          f (z.2 - coordJoin 0 v'.1)) := ⟨f x₀, Set.forall_mem_range.mpr fun _ => hx₀_max _⟩
      have hle_q : f (X_src z) ≤ q z.2 := by
        simp only [q, envQ, hpinf, ↓reduceIte]
        have hsub : z.2 - coordJoin 0 v = X_src z := by rw [hjoin_eq]; abel
        have hsup := le_ciSup hbdd ⟨v, hv_le⟩
        dsimp only at hsup
        rwa [hsub] at hsup
      have hqpos : 0 < q z.2 := lt_of_lt_of_le hz_pos hle_q
      refine ⟨hqpos, ?_⟩
      simp only [φ_cost, hpinf, ↓reduceIte, sub_zero]
      exact Real.log_le_log hz_pos hle_q
    · filter_upwards [hX_pos, hF] with z hz_pos hzF
      let v : Vec k := (coordSplit d k (z.2 - X_src z)).2
      have hjoin_eq : coordJoin (0 : Vec d) v = z.2 - X_src z := by
        have h0 := (inRange_diagLastProj_iff (z.2 - X_src z)).mp hzF
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [coordJoin, Fin.append_left, Pi.zero_apply]
          exact (h0 a).symm
        · simp only [coordJoin, Fin.append_right, v]
          change (z.2 - X_src z) (finSumFinEquiv (Sum.inr b)) = (z.2 - X_src z) (Fin.natAdd d b)
          simp [finSumFinEquiv]
      have hv_norm : euclidNorm v = euclidNorm (z.2 - X_src z) := by
        rw [← hjoin_eq]
        simp only [euclidNorm, euclidNormSq]
        congr 1; rw [Fin.sum_univ_add]
        have h1 : (∑ i : Fin d, (coordJoin (0 : Vec d) v) (Fin.castAdd k i) ^ 2) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [coordJoin, Fin.append_left]
        rw [h1, zero_add]
        refine Finset.sum_congr rfl fun j _ => by simp [coordJoin, Fin.append_right]
      have hbdd : BddAbove (Set.range fun v' : Vec k =>
          f (z.2 - coordJoin 0 v') * Real.exp (- (euclidNorm v' / lam) ^ p.toReal)) :=
        ⟨f x₀, Set.forall_mem_range.mpr fun v' =>
          (mul_le_of_le_one_right (hf.logLaw.nonneg _) (Real.exp_le_one_iff.mpr (by
            have : 0 ≤ (euclidNorm v' / lam) ^ p.toReal :=
              Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg v') hlam.le) _
            linarith))).trans (hx₀_max _)⟩
      have hle_q : f (X_src z) * Real.exp (-φ_cost z) ≤ q z.2 := by
        simp only [q, envQ, φ_cost, hpinf, ↓reduceIte]
        have hsub : z.2 - coordJoin 0 v = X_src z := by rw [hjoin_eq]; abel
        have hsup := le_ciSup hbdd v
        rwa [hsub, hv_norm] at hsup
      have hlhs_pos : 0 < f (X_src z) * Real.exp (-φ_cost z) := mul_pos hz_pos (Real.exp_pos _)
      have hqpos : 0 < q z.2 := lt_of_lt_of_le hlhs_pos hle_q
      refine ⟨hqpos, ?_⟩
      have hlog := Real.log_le_log hlhs_pos hle_q
      rw [Real.log_mul hz_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      linarith
  have hq_pos_ν : ∀ᵐ y ∂ν_Y, 0 < q y := by
    rw [← hπ.snd]
    exact (ae_map_iff measurable_snd.aemeasurable (measurableSet_lt measurable_const hq_meas)).mpr
      (hpt_q.mono fun _ h => h.1)
  have hlogq_int_π : Integrable (fun z : Vec (d + k) × Vec (d + k) => Real.log (q z.2)) π := by
    have hdom : Integrable (fun z => |Real.log (f (X_src z)) - φ_cost z| + |Real.log (f x₀)|) π :=
      (hX_int.sub hcost_int_le.1).abs.add (integrable_const _)
    refine hdom.mono' ((hq_meas.log).comp measurable_snd).aestronglyMeasurable ?_
    filter_upwards [hpt_q] with z ⟨hqpos, hlo⟩
    have hhi : Real.log (q z.2) ≤ Real.log (f x₀) :=
      Real.log_le_log hqpos (envQ_le_mode hf.logLaw hlam hx₀_max z.2)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (f (X_src z)) - φ_cost z), abs_nonneg (Real.log (f x₀))]
    · linarith [le_abs_self (Real.log (f x₀)), abs_nonneg (Real.log (f (X_src z)) - φ_cost z)]
  have hlogq_int_ν : Integrable (fun y : Vec (d + k) => Real.log (q y)) ν_Y := by
    rw [← hπ.snd]
    exact (integrable_map_measure (hq_meas.log).aestronglyMeasurable measurable_snd.aemeasurable).mpr
      hlogq_int_π
  have hlogq_eq : (∫ y : Vec (d + k), Real.log (q y) ∂ν_Y) =
      ∫ z : Vec (d + k) × Vec (d + k), Real.log (q z.2) ∂π := by
    rw [← hπ.snd, integral_map measurable_snd.aemeasurable (hq_meas.log).aestronglyMeasurable]
  have hcross_ge : -diffEntropy f - cost ≤ ∫ y : Vec (d + k), Real.log (q y) ∂ν_Y := by
    rw [hlogq_eq]
    have hsub_int : Integrable (fun z : Vec (d + k) × Vec (d + k) => Real.log (f (X_src z)) - φ_cost z) π :=
      hX_int.sub hcost_int_le.1
    have hmono := integral_mono_ae hsub_int hlogq_int_π (hpt_q.mono fun _ h => h.2)
    rw [integral_sub hX_int hcost_int_le.1] at hmono
    linarith [hX_ent, hcost_int_le.2]
  have hrel := LogConcaveEntropy278.relDiffEntropy_le_log_mass_sub_integral
    hq_mass_pos (.of_forall hq_nn) hq_pos_ν hlogq_int_ν
  refine hrel.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hlog_mass : Real.log (∫ y, q y) ≤
      Real.log (1 + ∑ j ∈ Finset.Icc 1 k, (C_env * u / (j : ℝ) ^ α) ^ j) :=
    Real.log_le_log hq_mass_pos hq_mass_le
  linarith

/-- Optimize `lam > 0` in `upper_bound_canonical_of_lam` for both `t ≤ k^{3/2}` and `k^{3/2} ≤ t`. -/
private theorem upper_bound_canonical {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d k : ℕ), 1 ≤ k →
        ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
        ∀ (ν_Y : Measure (Vec (d + k))), HasDensityFiniteFirstMoment ν_Y →
        ∀ (π : Measure (Vec (d + k) × Vec (d + k))), IsCoupling π f ν_Y →
        ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
          ∀ (X_src : Vec (d + k) × Vec (d + k) → Vec (d + k)),
            Measurable X_src →
            (∀ᵐ z ∂π, 0 < f (X_src z)) →
            Integrable (fun z => Real.log (f (X_src z))) π →
            -diffEntropy f ≤ ∫ z, Real.log (f (X_src z)) ∂π →
            (∀ᵐ z ∂π, InRange (diagLastProj d k) (z.2 - X_src z)) →
            lpDispNorm p π (fun z => z.2 - X_src z) ≤ ENNReal.ofReal w →
            let t := Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * w
            let k32 := (k : ℝ) ^ ((3 : ℝ) / 2)
            (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
            (k32 ≤ t → extEntropy ν_Y ≤
              ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal)) := by
  let B : ℝ := max 1 (8 * Real.exp 1 * Real.sqrt 3 * C₀)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_ge : 8 * Real.exp 1 * Real.sqrt 3 * C₀ ≤ B := le_max_right _ _
  have hBpos : 0 < B := by linarith
  let C : ℝ := max (4 * B ^ 2 * Real.exp (B ^ 2) + 2) (max (12 * B ^ 2 + 3) (Real.log B + 4))
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 4 * B ^ 2 * Real.exp (B ^ 2) + 2) (le_max_left _ _)
  refine ⟨C, hCpos, fun d k hk f hf ν_Y hν π hπ p hp w hw X_src hXm hXp hXi hXe hF hLp => ?_⟩
  intro t k32
  have hnk_pos : 0 < Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) := by
    have h1 : (0 : ℝ) < ((d + k : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) := by positivity
    positivity
  have hCenv_le_B : ∀ {α u : ℝ}, 0 ≤ u →
      Real.log (1 + ∑ j ∈ Finset.Icc 1 k,
        (8 * Real.exp 1 * Real.sqrt 3 * C₀ * u / (j : ℝ) ^ α) ^ j) ≤
      Real.log (1 + ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j) := by
    intro α u hu
    refine Real.log_le_log (by
      have : 0 ≤ ∑ j ∈ Finset.Icc 1 k,
          (8 * Real.exp 1 * Real.sqrt 3 * C₀ * u / (j : ℝ) ^ α) ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith) (add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB_ge hu) (by positivity)) j))
  let α : ℝ := if p = ∞ then (3 : ℝ) / 2 else (3 : ℝ) / 2 - 1 / p.toReal
  have hα_lo : (1 : ℝ) / 2 ≤ α := by
    dsimp only [α]; split_ifs with hpinf
    · norm_num
    · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpinf hp
      have : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (by linarith)
      linarith
  have hα_hi : α ≤ (3 : ℝ) / 2 := by
    dsimp only [α]; split_ifs with hpinf
    · norm_num
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpinf
      have : 0 ≤ 1 / p.toReal := by positivity
      linarith
  have hpos_small : ∀ {w' : ℝ}, 0 < w' → w ≤ w' →
      extEntropy ν_Y ≤
        ((diffEntropy f + C * phiModulus p (Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * w') : ℝ) : EReal) := by
    intro w' hw' hww'
    set t' := Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * w'
    have ht' : 0 < t' := mul_pos hnk_pos hw'
    have hLp' : lpDispNorm p π (fun z => z.2 - X_src z) ≤ ENNReal.ofReal w' :=
      hLp.trans (ENNReal.ofReal_le_ofReal hww')
    rcases le_or_gt t' 1 with ht1 | ht1
    · set u := phiModulus p t'
      have hu_pos : 0 < u := by
        dsimp only [u]; unfold phiModulus
        simp only [not_le.mpr ht', ht1, ↓reduceIte]
        split_ifs <;> positivity
      have hu_le1 : u ≤ 1 := by rw [← phiModulus_at_one p]; exact phiModulus_mono hp ht1
      set lam := u / Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ))
      have hlam : 0 < lam := div_pos hu_pos hnk_pos
      have hu_eq : Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * lam = u := mul_div_cancel₀ u hnk_pos.ne'
      have hlam_inf : p = ∞ → w' ≤ lam := fun hpinf => by
        have hu_t : u = t' := by simp [u, phiModulus, not_le.mpr ht', ht1, hpinf]
        dsimp only [lam]; rw [hu_t]; dsimp only [t']; rw [mul_div_cancel_left₀ _ hnk_pos.ne']
      have hmain := upper_bound_canonical_of_lam hC₀ hprof hk hf hν hπ hp hw'.le hlam hlam_inf
        X_src hXm hXp hXi hXe hF hLp'
      refine hmain.trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [hu_eq]
      have hlog_le : Real.log (1 + ∑ j ∈ Finset.Icc 1 k,
          (8 * Real.exp 1 * Real.sqrt 3 * C₀ * u / (j : ℝ) ^ α) ^ j) ≤
          (4 * B ^ 2 * Real.exp (B ^ 2) + 1) * u :=
        (hCenv_le_B hu_pos.le).trans (log_envSum_small hBpos hα_lo hu_pos hu_le1 k)
      have hcost_le : (if p = ∞ then (0 : ℝ) else (w' / lam) ^ p.toReal) ≤ u := by
        split_ifs with hpinf
        · exact hu_pos.le
        · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpinf
          have hdiv : w' / lam = t' / u := by
            dsimp only [lam, t']; field_simp [hnk_pos.ne', hu_pos.ne']
          rw [hdiv]
          have hu_def : u = t' ^ ((1 : ℝ) / (1 + 1 / p.toReal)) := by
            simp [u, phiModulus, not_le.mpr ht', ht1, hpinf]
          have hexp_eq : (t' / u) ^ p.toReal = u := by
            rw [hu_def, Real.div_rpow ht'.le (Real.rpow_nonneg ht'.le _) p.toReal,
              ← Real.rpow_mul ht'.le, ← Real.rpow_sub ht']
            congr 1; field_simp [hp_pos.ne']; ring
          rw [hexp_eq]
      have hC_ge : 4 * B ^ 2 * Real.exp (B ^ 2) + 2 ≤ C := le_max_left _ _
      nlinarith
    · have hα_pos : 0 < α := by linarith
      set u := t' ^ (((2 : ℝ) / 3) * α)
      have hu_ge1 : 1 ≤ u := Real.one_le_rpow ht1.le (by positivity)
      have hu_pos : 0 < u := by linarith
      set lam := u / Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ))
      have hlam : 0 < lam := div_pos hu_pos hnk_pos
      have hu_eq : Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * lam = u := mul_div_cancel₀ u hnk_pos.ne'
      have hphi_t' : phiModulus p t' = t' ^ ((2 : ℝ) / 3) := by
        unfold phiModulus; simp [not_le.mpr ht', not_le.mpr ht1]
      have hu_rpow : u ^ (1 / α) = phiModulus p t' := by
        rw [hphi_t']; dsimp only [u]
        rw [← Real.rpow_mul ht'.le]; congr 1; field_simp [hα_pos.ne']
      have hlam_inf : p = ∞ → w' ≤ lam := fun hpinf => by
        have hα32 : α = (3 : ℝ) / 2 := by simp [α, hpinf]
        have hu_t : u = t' := by dsimp only [u]; rw [hα32]; norm_num
        dsimp only [lam]; rw [hu_t]; dsimp only [t']; rw [mul_div_cancel_left₀ _ hnk_pos.ne']
      have hmain := upper_bound_canonical_of_lam hC₀ hprof hk hf hν hπ hp hw'.le hlam hlam_inf
        X_src hXm hXp hXi hXe hF hLp'
      refine hmain.trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [hu_eq]
      have hlog_le : Real.log (1 + ∑ j ∈ Finset.Icc 1 k,
          (8 * Real.exp 1 * Real.sqrt 3 * C₀ * u / (j : ℝ) ^ α) ^ j) ≤
          (12 * B ^ 2 + 2) * phiModulus p t' := by
        rw [← hu_rpow]
        exact (hCenv_le_B hu_pos.le).trans (log_envSum_medium hB1 hα_lo hα_hi hu_ge1 k)
      have hcost_le : (if p = ∞ then (0 : ℝ) else (w' / lam) ^ p.toReal) ≤ phiModulus p t' := by
        split_ifs with hpinf
        · exact phiModulus_nonneg p t'
        · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpinf
          have hdiv : w' / lam = t' / u := by
            dsimp only [lam, t']; field_simp [hnk_pos.ne', hu_pos.ne']
          rw [hdiv, hphi_t']
          dsimp only [u]
          have hα_def : α = (3 : ℝ) / 2 - 1 / p.toReal := by simp [α, hpinf]
          refine le_of_eq ?_
          rw [hα_def, Real.div_rpow ht'.le (Real.rpow_nonneg ht'.le _) p.toReal,
            ← Real.rpow_mul ht'.le, ← Real.rpow_sub ht']
          congr 1; field_simp [hp_pos.ne']; ring
      have hC_ge : 12 * B ^ 2 + 3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      nlinarith [phiModulus_nonneg p t']
  constructor
  · intro _ht_le
    rcases hw.eq_or_lt with rfl | hw_pos
    · have ht0 : t = 0 := by simp [t]
      rw [ht0, phiModulus_zero, mul_zero, add_zero]
      have hseq : ∀ m : ℕ, extEntropy ν_Y ≤
          ((diffEntropy f + C * phiModulus p
            (Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))) : ℝ) : EReal) :=
        fun m => hpos_small (by positivity) (by positivity)
      have htend_arg : Tendsto (fun m : ℕ =>
          Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)))
      have htend_phi : Tendsto (fun m : ℕ =>
          phiModulus p (Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))))
          atTop (𝓝 (phiModulus p 0)) := by
        have hcont := (phiModulus_continuousOn hp).continuousWithinAt (Set.mem_Ici.mpr le_rfl)
        exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_arg
          (Eventually.of_forall fun m => by
            change 0 ≤ Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))
            positivity))
      have htend_real : Tendsto (fun m : ℕ =>
          diffEntropy f + C * phiModulus p
            (Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))))
          atTop (𝓝 (diffEntropy f)) := by
        rw [phiModulus_zero] at htend_phi
        simpa using tendsto_const_nhds.add (htend_phi.const_mul C)
      have htend_ereal : Tendsto (fun m : ℕ =>
          ((diffEntropy f + C * phiModulus p
            (Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * ((1 : ℝ) / ((m : ℝ) + 1))) : ℝ) : EReal))
          atTop (𝓝 (diffEntropy f : EReal)) :=
        (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp htend_real
      exact ge_of_tendsto htend_ereal (Eventually.of_forall hseq)
    · exact hpos_small hw_pos le_rfl
  · intro ht_ge
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk32_pos : 0 < k32 := Real.rpow_pos_of_pos hkpos _
    have ht_pos : 0 < t := lt_of_lt_of_le hk32_pos ht_ge
    have hw_pos : 0 < w := by
      by_contra h; push Not at h
      have : t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnk_pos.le h
      linarith
    set lam : ℝ := if p = ∞ then w else w / (k : ℝ) ^ (1 / p.toReal)
    have hlam : 0 < lam := by dsimp only [lam]; split_ifs <;> positivity
    have hlam_inf : p = ∞ → w ≤ lam := fun hpinf => by simp [lam, hpinf]
    have hmain := upper_bound_canonical_of_lam hC₀ hprof hk hf hν hπ hp hw hlam hlam_inf
      X_src hXm hXp hXi hXe hF hLp
    refine hmain.trans (EReal.coe_le_coe_iff.mpr ?_)
    set R := t / k32
    have hR : 1 ≤ R := (one_le_div hk32_pos).mpr ht_ge
    have hu_eq : Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * lam = (k : ℝ) ^ α * R := by
      dsimp only [lam, α, R, t, k32]
      split_ifs with hpinf
      · field_simp [hk32_pos.ne']
      · rw [Real.rpow_sub hkpos]
        have h1 : (k : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
        have h2 : (k : ℝ) ^ (1 / p.toReal) ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
        field_simp [h1, h2]
    rw [hu_eq]
    have hlog_le : Real.log (1 + ∑ j ∈ Finset.Icc 1 k,
        (8 * Real.exp 1 * Real.sqrt 3 * C₀ * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) ^ j) ≤
        (k : ℝ) * Real.log R + (Real.log B + 3) * (k : ℝ) :=
      (hCenv_le_B (by positivity)).trans
        (log_envSum_large hB1 (by linarith) hα_hi hR hk)
    have hcost_le : (if p = ∞ then (0 : ℝ) else (w / lam) ^ p.toReal) ≤ (k : ℝ) := by
      split_ifs with hpinf
      · exact hkpos.le
      · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpinf
        dsimp only [lam]; simp only [hpinf, ↓reduceIte]
        have hdiv_eq : w / (w / (k : ℝ) ^ (1 / p.toReal)) = (k : ℝ) ^ (1 / p.toReal) := by
          field_simp [hw_pos.ne']
        rw [hdiv_eq, ← Real.rpow_mul hkpos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hC_ge : Real.log B + 4 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith

/-- Helper: orthogonal pushforward of a density measure `densityMeasure volume f` by `U.mulVec`. -/
private theorem map_densityMeasure_orth {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthogonalMatrix U) {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    (LogConcaveEntropy278.densityMeasure volume f).map U.mulVec =
      LogConcaveEntropy278.densityMeasure volume (rotateDensity U f) := by
  have hmap := LogConcaveEntropy278.Affine.map_withDensity hU.toLinearEquiv 0 hf.law
  have hfun : (fun x : Vec n => (hU.toLinearEquiv : Vec n → Vec n) x + 0) = U.mulVec := by
    funext x; simp [IsOrthogonalMatrix.toLinearEquiv]
  rw [hfun, ← hU.rotateDensity_eq_transform] at hmap
  exact hmap

/-- Helper: orthogonal invariance of `extEntropy ν_Y` for `ν_Y ≪ volume`. -/
private theorem extEntropy_map_orth {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthogonalMatrix U) {ν_Y : Measure (Vec n)} [IsProbabilityMeasure ν_Y]
    (hac : ν_Y ≪ volume) :
    extEntropy ν_Y = extEntropy (ν_Y.map U.mulVec) := by
  have hU_cont : Continuous U.mulVec := U.mulVecLin.continuous_of_finiteDimensional
  have hUt_cont : Continuous U.transpose.mulVec := U.transpose.mulVecLin.continuous_of_finiteDimensional
  let ν'_Y : Measure (Vec n) := ν_Y.map U.mulVec
  haveI : IsProbabilityMeasure ν'_Y := isProb_map hU_cont.measurable.aemeasurable
  have hmp := orth_measurePreserving hU
  have hν'_ac : ν'_Y ≪ volume := by
    rw [← hmp.map_eq]; exact hac.map hU_cont.measurable
  let eU : Vec n ≃ᵐ Vec n :=
    { toFun := U.mulVec
      invFun := U.transpose.mulVec
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hU.mul_transpose, Matrix.one_mulVec]
      measurable_toFun := hU_cont.measurable
      measurable_invFun := hUt_cont.measurable }
  have hrn : ∀ᵐ x ∂volume, ν'_Y.rnDeriv volume (eU x) = ν_Y.rnDeriv volume x := by
    have hwd1 : volume.withDensity (ν'_Y.rnDeriv volume) = ν'_Y :=
      Measure.withDensity_rnDeriv_eq ν'_Y volume hν'_ac
    have hwd2 : volume.withDensity (fun y => ν_Y.rnDeriv volume (eU.symm y)) = ν'_Y := by
      ext s hs
      dsimp only [ν'_Y]
      rw [withDensity_apply _ hs, Measure.map_apply hU_cont.measurable hs]
      have hcomp_lint : (∫⁻ y in s, ν_Y.rnDeriv volume (eU.symm y) ∂volume) =
          ∫⁻ x in eU ⁻¹' s, ν_Y.rnDeriv volume x ∂volume := by
        have hset : (fun y => s.indicator (fun y => ν_Y.rnDeriv volume (eU.symm y)) y) =
            (fun y => (eU ⁻¹' s).indicator (fun x => ν_Y.rnDeriv volume x) (eU.symm y)) := by
          funext y
          by_cases hy : y ∈ s
          · have hy' : eU.symm y ∈ eU ⁻¹' s := by simp [hy]
            rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
          · have hy' : eU.symm y ∉ eU ⁻¹' s := by simp [hy]
            rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
        rw [← lintegral_indicator hs, hset]
        have hmp_symm := orth_measurePreserving (orth_transpose hU)
        have hmeas_ind : Measurable ((eU ⁻¹' s).indicator (ν_Y.rnDeriv volume)) :=
          (ν_Y.measurable_rnDeriv volume).indicator (hs.preimage eU.measurable)
        have hmp_eq := hmp_symm.lintegral_comp hmeas_ind
        change (∫⁻ y, (eU ⁻¹' s).indicator (ν_Y.rnDeriv volume) (U.transpose.mulVec y) ∂volume) = _
        rw [hmp_eq, lintegral_indicator (hs.preimage eU.measurable)]
      rw [hcomp_lint, ← withDensity_apply _ (hs.preimage eU.measurable),
        Measure.withDensity_rnDeriv_eq ν_Y volume hac]
      rfl
    have hae_y : ν'_Y.rnDeriv volume =ᵐ[volume] fun y => ν_Y.rnDeriv volume (eU.symm y) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (ν'_Y.measurable_rnDeriv volume)
        ((ν_Y.measurable_rnDeriv volume).comp eU.symm.measurable) fun s hs _ => ?_
      have h1 := congrArg (fun m : Measure (Vec n) => m s) (hwd1.trans hwd2.symm)
      simpa only [withDensity_apply _ hs] using h1
    have hpre := hmp.quasiMeasurePreserving.ae hae_y
    filter_upwards [hpre] with x hx
    change ν'_Y.rnDeriv volume (eU x) = ν_Y.rnDeriv volume (eU.symm (eU x)) at hx
    rwa [eU.symm_apply_apply] at hx
  unfold extEntropy
  rw [InformationTheory.relDiffEntropy_def, InformationTheory.relDiffEntropy_def]
  congr 1
  rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
    TauCeti.boltzmannEntropy_of_absolutelyContinuous hν'_ac]
  have hcomp_eq : (fun x : Vec n =>
      (ν'_Y.rnDeriv volume (eU x)).toReal * Real.log (ν'_Y.rnDeriv volume (eU x)).toReal) =ᵐ[volume]
      fun x => (ν_Y.rnDeriv volume x).toReal * Real.log (ν_Y.rnDeriv volume x).toReal := by
    filter_upwards [hrn] with x hx; rw [hx]
  have hpos_eq : (∫⁻ y, ENNReal.ofReal ((ν'_Y.rnDeriv volume y).toReal *
        Real.log (ν'_Y.rnDeriv volume y).toReal) ∂volume) =
      ∫⁻ x, ENNReal.ofReal ((ν_Y.rnDeriv volume x).toReal *
        Real.log (ν_Y.rnDeriv volume x).toReal) ∂volume := by
    have hm1 : Measurable (fun y : Vec n => ENNReal.ofReal ((ν'_Y.rnDeriv volume y).toReal *
        Real.log (ν'_Y.rnDeriv volume y).toReal)) :=
      ((ν'_Y.measurable_rnDeriv volume).ennreal_toReal.mul
        ((ν'_Y.measurable_rnDeriv volume).ennreal_toReal.log)).ennreal_ofReal
    rw [← hmp.lintegral_comp hm1]
    exact lintegral_congr_ae (hcomp_eq.mono fun x hx => congrArg ENNReal.ofReal hx)
  have hneg_eq : (∫⁻ y, ENNReal.ofReal (-((ν'_Y.rnDeriv volume y).toReal *
        Real.log (ν'_Y.rnDeriv volume y).toReal)) ∂volume) =
      ∫⁻ x, ENNReal.ofReal (-((ν_Y.rnDeriv volume x).toReal *
        Real.log (ν_Y.rnDeriv volume x).toReal)) ∂volume := by
    have hm2 : Measurable (fun y : Vec n => ENNReal.ofReal (-((ν'_Y.rnDeriv volume y).toReal *
        Real.log (ν'_Y.rnDeriv volume y).toReal))) :=
      (((ν'_Y.measurable_rnDeriv volume).ennreal_toReal.mul
        ((ν'_Y.measurable_rnDeriv volume).ennreal_toReal.log)).neg).ennreal_ofReal
    rw [← hmp.lintegral_comp hm2]
    exact lintegral_congr_ae (hcomp_eq.mono fun x hx => congrArg (fun r => ENNReal.ofReal (-r)) hx)
  by_cases htop : (∫⁻ x, ENNReal.ofReal ((ν_Y.rnDeriv volume x).toReal *
      Real.log (ν_Y.rnDeriv volume x).toReal) ∂volume) = ⊤
  · rw [TauCeti.potentialEnergy_eq_top_iff.mpr htop,
      TauCeti.potentialEnergy_eq_top_iff.mpr (hpos_eq.trans htop)]
  · rw [TauCeti.potentialEnergy_of_lintegral_ne_top htop,
      TauCeti.potentialEnergy_of_lintegral_ne_top (by rwa [hpos_eq]), hpos_eq, hneg_eq]

/-- **Component 1**: General-target upper bound of Theorem 10.1. -/
theorem thm_10_1_upper_general {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
          let t := Real.sqrt ((n : ℝ) * (k : ℝ)) * w
          let k32 := (k : ℝ) ^ ((3 : ℝ) / 2)
          ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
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
                ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal))) := by
  obtain ⟨C, hC, hcan⟩ := upper_bound_canonical hC₀ hprof
  refine ⟨C, hC, fun n k hk hkn P_F hPF p hp w hw => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = d + k := ⟨n - k, by omega⟩
  obtain ⟨U, hU, hUP⟩ := exists_orth_diag_proj hPF
  have hU_cont : Continuous U.mulVec := U.mulVecLin.continuous_of_finiteDimensional
  have hUt_cont : Continuous U.transpose.mulVec := U.transpose.mulVecLin.continuous_of_finiteDimensional
  intro t k32 f hf ν_Y hν π hπ
  haveI : IsProbabilityMeasure π := hπ.prob
  haveI : IsProbabilityMeasure ν_Y := hν.prob
  let f' : Vec (d + k) → ℝ := rotateDensity U f
  have hf' : IsotropicLogConcave f' := hU.rotateDensity_isotropic hf
  have hdiff_f' : diffEntropy f' = diffEntropy f := hU.rotateDensity_diffEntropy hf.logLaw
  let ν'_Y : Measure (Vec (d + k)) := ν_Y.map U.mulVec
  have hν'_prob : IsProbabilityMeasure ν'_Y := isProb_map hU_cont.measurable.aemeasurable
  have hν'_ac : ν'_Y ≪ volume := by
    have hmp := orth_measurePreserving hU; rw [← hmp.map_eq]; exact hν.ac.map hU_cont.measurable
  have hν'_mom : Integrable (fun y => euclidNorm y) ν'_Y := by
    rw [integrable_map_measure continuous_euclidNorm.aestronglyMeasurable hU_cont.measurable.aemeasurable]
    exact hν.firstMoment.congr (.of_forall fun y => (orth_euclidNorm_mulVec hU y).symm)
  have hν' : HasDensityFiniteFirstMoment ν'_Y := ⟨hν'_prob, hν'_ac, hν'_mom⟩
  let φU : Vec (d + k) × Vec (d + k) → Vec (d + k) × Vec (d + k) := Prod.map U.mulVec U.mulVec
  have hφU_meas : Measurable φU := (hU_cont.measurable.comp measurable_fst).prodMk
    (hU_cont.measurable.comp measurable_snd)
  let π' : Measure (Vec (d + k) × Vec (d + k)) := π.map φU
  have hπ'_fst : π'.map Prod.fst = LogConcaveEntropy278.densityMeasure volume f' := by
    rw [Measure.map_map measurable_fst hφU_meas]
    have hcomp : Prod.fst ∘ φU = U.mulVec ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hU_cont.measurable measurable_fst, hπ.fst]
    exact map_densityMeasure_orth hU hf.logLaw
  have hπ'_snd : π'.map Prod.snd = ν'_Y := by
    rw [Measure.map_map measurable_snd hφU_meas]
    have hcomp : Prod.snd ∘ φU = U.mulVec ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hU_cont.measurable measurable_snd, hπ.snd]
  have hπ' : IsCoupling π' f' ν'_Y := ⟨isProb_map hφU_meas.aemeasurable, hπ'_fst, hπ'_snd⟩
  rw [extEntropy_map_orth hU hν.ac, ← hdiff_f']
  have hrange_iff : ∀ v : Vec (d + k),
      InRange P_F v ↔ InRange (diagLastProj d k) (U.mulVec v) := by
    intro v
    unfold InRange
    have hUPU : U * P_F * U.transpose * U = U * P_F := by
      rw [Matrix.mul_assoc (U * P_F), hU, Matrix.mul_one]
    rw [← hUP, Matrix.mulVec_mulVec, hUPU, ← Matrix.mulVec_mulVec]
    constructor
    · intro h; rw [h]
    · intro h
      have h2 := congrArg U.transpose.mulVec h
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at h2
      exact h2
  constructor
  · intro μ_X hμ hF hLp
    let μ'_X : Vec (d + k) → Vec (d + k) := fun y => U.mulVec (μ_X (U.transpose.mulVec y))
    have hμ'_meas : Measurable μ'_X :=
      hU_cont.measurable.comp (hμ.measurable.comp hUt_cont.measurable)
    have hμ'_int : Integrable (fun z : Vec (d + k) × Vec (d + k) => euclidNorm (μ'_X z.2)) π' := by
      dsimp only [π']
      have hfm : AEStronglyMeasurable (fun z : Vec (d + k) × Vec (d + k) => euclidNorm (μ'_X z.2))
          (π.map φU) :=
        (continuous_euclidNorm.measurable.comp (hμ'_meas.comp measurable_snd)).aestronglyMeasurable
      rw [integrable_map_measure hfm hφU_meas.aemeasurable]
      refine hμ.integrable.congr (.of_forall fun z => ?_)
      change euclidNorm (μ_X z.2) = euclidNorm (U.mulVec (μ_X (U.transpose.mulVec (U.mulVec z.2))))
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, orth_euclidNorm_mulVec hU]
    have hμ'_cond : IsCondMean π' μ'_X := by
      refine ⟨hμ'_meas, hμ'_int, fun i A hA => ?_⟩
      have hA' : MeasurableSet (U.mulVec ⁻¹' A) := hA.preimage hU_cont.measurable
      have h1 : (∫ z in Prod.snd ⁻¹' A, z.1 i ∂π') =
          ∫ z in Prod.snd ⁻¹' (U.mulVec ⁻¹' A), (U.mulVec z.1) i ∂π := by
        dsimp only [π']
        have hfm : AEStronglyMeasurable
            ((Prod.snd ⁻¹' A).indicator (fun z : Vec (d + k) × Vec (d + k) => z.1 i)) (π.map φU) :=
          (((measurable_pi_apply i).comp measurable_fst).indicator
            (hA.preimage measurable_snd)).aestronglyMeasurable
        rw [← integral_indicator (hA.preimage measurable_snd),
          integral_map hφU_meas.aemeasurable hfm,
          ← integral_indicator (hA'.preimage measurable_snd)]
        congr 1
      have h2 : (∫ z in Prod.snd ⁻¹' A, μ'_X z.2 i ∂π') =
          ∫ z in Prod.snd ⁻¹' (U.mulVec ⁻¹' A), (U.mulVec (μ_X z.2)) i ∂π := by
        dsimp only [π']
        have hfm : AEStronglyMeasurable
            ((Prod.snd ⁻¹' A).indicator (fun z : Vec (d + k) × Vec (d + k) => μ'_X z.2 i)) (π.map φU) :=
          ((((measurable_pi_apply i).comp hμ'_meas).comp measurable_snd).indicator
            (hA.preimage measurable_snd)).aestronglyMeasurable
        rw [← integral_indicator (hA.preimage measurable_snd),
          integral_map hφU_meas.aemeasurable hfm,
          ← integral_indicator (hA'.preimage measurable_snd)]
        congr 1; funext z
        by_cases hz : U.mulVec z.2 ∈ A
        · have hz1 : φU z ∈ Prod.snd ⁻¹' A := hz
          have hz2 : z ∈ Prod.snd ⁻¹' (U.mulVec ⁻¹' A) := hz
          rw [Set.indicator_of_mem hz1, Set.indicator_of_mem hz2]
          change (U.mulVec (μ_X (U.transpose.mulVec (U.mulVec z.2)))) i = (U.mulVec (μ_X z.2)) i
          rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
        · have hz1 : φU z ∉ Prod.snd ⁻¹' A := hz
          have hz2 : z ∉ Prod.snd ⁻¹' (U.mulVec ⁻¹' A) := hz
          rw [Set.indicator_of_notMem hz1, Set.indicator_of_notMem hz2]
      rw [h1, h2]
      simp only [Matrix.mulVec, dotProduct]
      rw [integral_finsetSum _ fun j _ =>
          ((coupling_fst_coord_integrable hf hπ j).1.integrableOn).const_mul (U i j),
        integral_finsetSum _ fun j _ =>
          ((condMean_coord_integrable hμ j).integrableOn).const_mul (U i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_const_mul, hμ.condEq j _ hA']
    obtain ⟨hμ'_pos, hμ'_logint, hμ'_ent⟩ := condMean_jensen_log_density hf' hπ' hμ'_cond
    have hX_pos : ∀ᵐ z ∂π', 0 < f' (μ'_X z.2) := by
      have h1 := hμ'_pos; rw [← hπ'.snd] at h1
      exact ae_of_ae_map measurable_snd.aemeasurable h1
    have hX_int : Integrable (fun z => Real.log (f' (μ'_X z.2))) π' := by
      have h1 := hμ'_logint; rw [← hπ'.snd] at h1
      exact h1.comp_measurable measurable_snd
    have hX_ent : -diffEntropy f' ≤ ∫ z, Real.log (f' (μ'_X z.2)) ∂π' := by
      have hmap := integral_map measurable_snd.aemeasurable
        (f := fun y => Real.log (f' (μ'_X y)))
        (by rw [hπ'.snd]; exact hμ'_logint.aestronglyMeasurable)
      rw [← hmap, hπ'.snd]; exact hμ'_ent
    have hF' : ∀ᵐ z ∂π', InRange (diagLastProj d k) (z.2 - μ'_X z.2) := by
      have hmeas_set : MeasurableSet {z : Vec (d + k) × Vec (d + k) |
          InRange (diagLastProj d k) (z.2 - μ'_X z.2)} := by
        have hlin : Continuous (diagLastProj d k).mulVec :=
          (diagLastProj d k).mulVecLin.continuous_of_finiteDimensional
        exact measurableSet_eq_fun (hlin.measurable.comp (measurable_snd.sub (hμ'_meas.comp measurable_snd)))
          (measurable_snd.sub (hμ'_meas.comp measurable_snd))
      rw [ae_map_iff hφU_meas.aemeasurable hmeas_set]
      filter_upwards [hF] with z hz
      change InRange (diagLastProj d k) (U.mulVec z.2 - U.mulVec (μ_X (U.transpose.mulVec (U.mulVec z.2))))
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, ← Matrix.mulVec_sub]
      exact (hrange_iff _).mp hz
    have hLp' : lpDispNorm p π' (fun z => z.2 - μ'_X z.2) ≤ ENNReal.ofReal w := by
      dsimp only [π']
      have hfm : AEStronglyMeasurable
          (fun z : Vec (d + k) × Vec (d + k) => euclidNorm (z.2 - μ'_X z.2)) (π.map φU) :=
        (continuous_euclidNorm.measurable.comp (measurable_snd.sub (hμ'_meas.comp measurable_snd))).aestronglyMeasurable
      rw [lpDispNorm, eLpNorm_map_measure hfm hφU_meas.aemeasurable]
      have heq : (fun z : Vec (d + k) × Vec (d + k) => euclidNorm ((φU z).2 - μ'_X (φU z).2)) =
          fun z => euclidNorm (z.2 - μ_X z.2) := by
        funext z
        change euclidNorm (U.mulVec z.2 - U.mulVec (μ_X (U.transpose.mulVec (U.mulVec z.2)))) = _
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, ← Matrix.mulVec_sub, orth_euclidNorm_mulVec hU]
      simpa only [Function.comp_def, heq] using
        (show eLpNorm (fun z => euclidNorm (z.2 - μ_X z.2)) p π ≤ ENNReal.ofReal w from hLp)
    exact hcan d k hk f' hf' ν'_Y hν' π' hπ' p hp w hw (fun z => μ'_X z.2)
      (hμ'_meas.comp measurable_snd) hX_pos hX_int hX_ent hF' hLp'
  · intro hF hLp
    have hX_pos : ∀ᵐ z ∂π', 0 < f' z.1 := by
      have hvol : ∀ᵐ x ∂LogConcaveEntropy278.densityMeasure volume f', 0 < f' x := by
        rw [LogConcaveEntropy278.ae_densityMeasure_iff hf'.logLaw.upper.measurable.aemeasurable]
        exact .of_forall fun _ hx => hx
      rw [← hπ'.fst] at hvol
      exact ae_of_ae_map measurable_fst.aemeasurable hvol
    have hlog_vol : Integrable (fun x : Vec (d + k) => Real.log (f' x))
        (LogConcaveEntropy278.densityMeasure volume f') := by
      rw [LogConcaveEntropy278.densityMeasure,
        integrable_withDensity_iff (hf'.logLaw.upper.measurable.ennreal_ofReal)
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine hf'.logLaw.law.logInt.congr (.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hf'.logLaw.nonneg x), mul_comm]
    have hX_int : Integrable (fun z => Real.log (f' z.1)) π' := by
      have h1 := hlog_vol; rw [← hπ'.fst] at h1
      exact h1.comp_measurable measurable_fst
    have hX_ent : -diffEntropy f' ≤ ∫ z, Real.log (f' z.1) ∂π' := by
      have hmap := integral_map measurable_fst.aemeasurable (f := fun x => Real.log (f' x))
        (by rw [hπ'.fst]; exact hlog_vol.aestronglyMeasurable)
      rw [← hmap, hπ'.fst, LogConcaveEntropy278.densityMeasure,
        integral_withDensity_eq_integral_toReal_smul (hf'.logLaw.upper.measurable.ennreal_ofReal)
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have heq : (∫ x, (ENNReal.ofReal (f' x)).toReal • Real.log (f' x)) = -diffEntropy f' := by
        simp only [diffEntropy, LogConcaveEntropy278.entropy, neg_neg]
        congr 1; funext x; simp [ENNReal.toReal_ofReal (hf'.logLaw.nonneg x)]
      rw [heq]
    have hF' : ∀ᵐ z ∂π', InRange (diagLastProj d k) (z.2 - z.1) := by
      have hmeas_set : MeasurableSet {z : Vec (d + k) × Vec (d + k) |
          InRange (diagLastProj d k) (z.2 - z.1)} := by
        have hlin : Continuous (diagLastProj d k).mulVec :=
          (diagLastProj d k).mulVecLin.continuous_of_finiteDimensional
        exact measurableSet_eq_fun (hlin.measurable.comp (measurable_snd.sub measurable_fst))
          (measurable_snd.sub measurable_fst)
      rw [ae_map_iff hφU_meas.aemeasurable hmeas_set]
      filter_upwards [hF] with z hz
      change InRange (diagLastProj d k) (U.mulVec z.2 - U.mulVec z.1)
      rw [← Matrix.mulVec_sub]
      exact (hrange_iff _).mp hz
    have hLp' : lpDispNorm p π' (fun z => z.2 - z.1) ≤ ENNReal.ofReal w := by
      dsimp only [π']
      have hfm : AEStronglyMeasurable
          (fun z : Vec (d + k) × Vec (d + k) => euclidNorm (z.2 - z.1)) (π.map φU) :=
        (continuous_euclidNorm.measurable.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
      rw [lpDispNorm, eLpNorm_map_measure hfm hφU_meas.aemeasurable]
      have heq : (fun z : Vec (d + k) × Vec (d + k) => euclidNorm ((φU z).2 - (φU z).1)) =
          fun z => euclidNorm (z.2 - z.1) := by
        funext z
        change euclidNorm (U.mulVec z.2 - U.mulVec z.1) = _
        rw [← Matrix.mulVec_sub, orth_euclidNorm_mulVec hU]
      simpa only [Function.comp_def, heq] using
        (show eLpNorm (fun z => euclidNorm (z.2 - z.1)) p π ≤ ENNReal.ofReal w from hLp)
    exact hcan d k hk f' hf' ν'_Y hν' π' hπ' p hp w hw Prod.fst
      measurable_fst hX_pos hX_int hX_ent hF' hLp'

/-- Helper: `HasDensityFiniteFirstMoment (densityMeasure volume g)` for any `LogConcaveDensity g`. -/
theorem hasDensityFiniteFirstMoment_of_logConcave {n : ℕ} {g : Vec n → ℝ}
    (hg : LogConcaveDensity g) :
    HasDensityFiniteFirstMoment (LogConcaveEntropy278.densityMeasure volume g) := by
  have hprob : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume g) := by
    refine ⟨?_⟩
    rw [LogConcaveEntropy278.densityMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hg.law.integrable
        (.of_forall hg.nonneg), hg.mass, ENNReal.ofReal_one]
  have hac : LogConcaveEntropy278.densityMeasure volume g ≪ volume :=
    LogConcaveEntropy278.densityMeasure_ac volume g
  have hmom : Integrable (fun y : Vec n => euclidNorm y)
      (LogConcaveEntropy278.densityMeasure volume g) := by
    rw [LogConcaveEntropy278.densityMeasure,
      integrable_withDensity_iff (hg.upper.measurable.ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hdom : Integrable (fun y : Vec n => (1 + euclidNormSq y) * g y) volume := by
      have hsq : Integrable (fun y : Vec n => euclidNormSq y * g y) volume := by
        simp only [euclidNormSq, Finset.sum_mul]
        exact integrable_finsetSum _ fun i _ => by
          simpa only [sq] using LogConcaveEntropy278.Affine.integrable_coord_mul hg.law hg.moments i i
      refine (hg.law.integrable.add hsq).congr (.of_forall fun y => by simp only [Pi.add_apply]; ring)
    refine hdom.mono'
      (continuous_euclidNorm.aestronglyMeasurable.mul
        (hg.upper.measurable.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable)
      (.of_forall fun y => ?_)
    change ‖euclidNorm y * (ENNReal.ofReal (g y)).toReal‖ ≤ _
    rw [ENNReal.toReal_ofReal (hg.nonneg y),
      Real.norm_of_nonneg (mul_nonneg (euclidNorm_nonneg y) (hg.nonneg y))]
    have h1 : euclidNorm y ≤ 1 + euclidNormSq y := by
      have hsq : euclidNorm y ^ 2 = euclidNormSq y := euclidNorm_sq y
      nlinarith [sq_nonneg (euclidNorm y - 1)]
    exact mul_le_mul_of_nonneg_right h1 (hg.nonneg y)
  exact ⟨hprob, hac, hmom⟩

/-- Helper: `HasDensityFiniteFirstMoment ν_Y` for any `IsotropicTarget ν_Y`. -/
theorem hasDensityFiniteFirstMoment_of_isotropicTarget {n : ℕ} {ν_Y : Measure (Vec n)}
    (hν : IsotropicTarget ν_Y) :
    HasDensityFiniteFirstMoment ν_Y := by
  haveI : IsProbabilityMeasure ν_Y := hν.prob
  refine ⟨hν.prob, hν.ac, ?_⟩
  have hdom : Integrable (fun y : Vec n => (1 : ℝ) + euclidNormSq y) ν_Y :=
    (integrable_const (1 : ℝ)).add hν.secondMoment
  refine hdom.mono' continuous_euclidNorm.aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (euclidNorm_nonneg y)]
  have hsq : euclidNorm y ^ 2 = euclidNormSq y := euclidNorm_sq y
  nlinarith [sq_nonneg (euclidNorm y - 1)]

/-- Helper: every `IsotropicLogConcave g` gives an `IsotropicTarget (densityMeasure volume g)`. -/
theorem isotropicTarget_of_isotropicLogConcave {n : ℕ} {g : Vec n → ℝ}
    (hg : IsotropicLogConcave g) :
    IsotropicTarget (LogConcaveEntropy278.densityMeasure volume g) := by
  have hlaw := hg.logLaw.law
  have hmom := hg.logLaw.moments
  have hprob : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume g) := by
    refine ⟨?_⟩
    rw [LogConcaveEntropy278.densityMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hlaw.integrable
        (.of_forall hg.logLaw.nonneg), hg.logLaw.mass, ENNReal.ofReal_one]
  have hac : LogConcaveEntropy278.densityMeasure volume g ≪ volume :=
    LogConcaveEntropy278.densityMeasure_ac volume g
  have hsec : Integrable (fun y : Vec n => euclidNormSq y)
      (LogConcaveEntropy278.densityMeasure volume g) := by
    rw [LogConcaveEntropy278.densityMeasure,
      integrable_withDensity_iff (hg.logLaw.upper.measurable.ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hsq : Integrable (fun y : Vec n => euclidNormSq y * g y) volume := by
      simp only [euclidNormSq, Finset.sum_mul]
      exact integrable_finsetSum _ fun i _ => by
        simpa only [sq] using LogConcaveEntropy278.Affine.integrable_coord_mul hlaw hmom i i
    refine hsq.congr (.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal (hg.logLaw.nonneg y), mul_comm]
  have hcent : ∀ i : Fin n,
      (∫ y, y i ∂(LogConcaveEntropy278.densityMeasure volume g)) = 0 := by
    intro i
    rw [LogConcaveEntropy278.densityMeasure,
      integral_withDensity_eq_integral_toReal_smul (hg.logLaw.upper.measurable.ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun y : Vec n => (ENNReal.ofReal (g y)).toReal • y i) =
        fun y => y i * g y := by
      funext y; simp [ENNReal.toReal_ofReal (hg.logLaw.nonneg y), smul_eq_mul, mul_comm]
    rw [heq]
    have h0 := congrFun hg.centered i
    simpa [LogConcaveEntropy278.Affine.mean] using h0
  have hcov : ∀ i j : Fin n,
      (∫ y, y i * y j ∂(LogConcaveEntropy278.densityMeasure volume g)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    intro i j
    rw [LogConcaveEntropy278.densityMeasure,
      integral_withDensity_eq_integral_toReal_smul (hg.logLaw.upper.measurable.ennreal_ofReal)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun y : Vec n => (ENNReal.ofReal (g y)).toReal • (y i * y j)) =
        fun y => y i * y j * g y := by
      funext y; simp [ENNReal.toReal_ofReal (hg.logLaw.nonneg y), smul_eq_mul, mul_comm]
    rw [heq]
    have h1 := congrFun (congrFun hg.normalized i) j
    have hm0 : ∀ l : Fin n, LogConcaveEntropy278.Affine.mean g l = 0 := fun l =>
      congrFun hg.centered l
    simpa [LogConcaveEntropy278.Affine.cov, hm0] using h1
  exact ⟨hprob, hac, hsec, hcent, hcov⟩

/-- **Component 2**: Isotropic-target upper bound of Theorem 10.1 for ANY isotropic target
measure `ν_Y` (having a density, finite second moment, zero mean, and identity covariance,
not necessarily log-concave). -/
theorem thm_10_1_upper_isotropic {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
          let t := Real.sqrt ((n : ℝ) * (k : ℝ)) * min w (Real.sqrt (k : ℝ))
          let k32 := (k : ℝ) ^ ((3 : ℝ) / 2)
          ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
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
                ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal))) := by
  obtain ⟨C₁, hC₁, hgen⟩ := thm_10_1_upper_general hC₀ hprof
  refine ⟨C₁ + Real.log 2, by positivity, fun n k hk hkn P_F hPF p hp w hw => ?_⟩
  intro t k32 f hf ν_Y hν π hπ
  have hν_fin := hasDensityFiniteFirstMoment_of_isotropicTarget hν
  -- Unified L² cap helper after rotating `P_F` to `diagLastProj d k`:
  have hL2_cap : ∀ (X_src : Vec n × Vec n → Vec n) (hXm : Measurable X_src),
      (∀ (d : ℕ) (hnd : n = d + k) (U : Matrix (Fin n) (Fin n) ℝ) (hU : IsOrthogonalMatrix U)
        (j : Fin k),
        (∫⁻ z, ENNReal.ofReal (((U.mulVec (X_src z)) ((Fin.natAdd d j).cast hnd.symm)) ^ 2) ∂π) ≤ 1) →
      (∀ᵐ z ∂π, InRange P_F (z.2 - X_src z)) →
      lpDispNorm 2 π (fun z => z.2 - X_src z) ≤ ENNReal.ofReal (2 * Real.sqrt (k : ℝ)) := by
    intro X_src hXm hX2 hF
    obtain ⟨d, rfl⟩ : ∃ d, n = d + k := ⟨n - k, by omega⟩
    obtain ⟨U, hU, hUP⟩ := exists_orth_diag_proj hPF
    have hU_cont : Continuous U.mulVec := U.mulVecLin.continuous_of_finiteDimensional
    haveI : IsProbabilityMeasure π := hπ.prob
    haveI : IsProbabilityMeasure ν_Y := hν.prob
    have hrange_iff : ∀ v : Vec (d + k),
        InRange P_F v ↔ InRange (diagLastProj d k) (U.mulVec v) := by
      intro v; unfold InRange
      have hUPU : U * P_F * U.transpose * U = U * P_F := by
        rw [Matrix.mul_assoc (U * P_F), hU, Matrix.mul_one]
      rw [← hUP, Matrix.mulVec_mulVec, hUPU, ← Matrix.mulVec_mulVec]
      exact ⟨fun h => by rw [h], fun h => by
        have h2 := congrArg U.transpose.mulVec h
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at h2
        exact h2⟩
    have hlint_sq : (∫⁻ z, ENNReal.ofReal (euclidNormSq (z.2 - X_src z)) ∂π) ≤
        ENNReal.ofReal (4 * (k : ℝ)) := by
      have hpt : ∀ᵐ z ∂π,
          ENNReal.ofReal (euclidNormSq (z.2 - X_src z)) ≤
            ∑ j : Fin k,
              (ENNReal.ofReal (2 * ((U.mulVec z.2) (Fin.natAdd d j)) ^ 2) +
                ENNReal.ofReal (2 * ((U.mulVec (X_src z)) (Fin.natAdd d j)) ^ 2)) := by
        filter_upwards [hF] with z hz
        rw [← orth_euclidNormSq_mulVec hU, Matrix.mulVec_sub]
        have h0 := (inRange_diagLastProj_iff (U.mulVec z.2 - U.mulVec (X_src z))).mp
          (by rw [← Matrix.mulVec_sub]; exact (hrange_iff _).mp hz)
        have hsum_eq : euclidNormSq (U.mulVec z.2 - U.mulVec (X_src z)) =
            ∑ j : Fin k, ((U.mulVec z.2) (Fin.natAdd d j) - (U.mulVec (X_src z)) (Fin.natAdd d j)) ^ 2 := by
          simp only [euclidNormSq, Fin.sum_univ_add]
          have h1 : (∑ i : Fin d, (U.mulVec z.2 - U.mulVec (X_src z)) (Fin.castAdd k i) ^ 2) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_pow (by norm_num)]
          rw [h1, zero_add]; rfl
        rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg ((U.mulVec z.2) (Fin.natAdd d j) + (U.mulVec (X_src z)) (Fin.natAdd d j))]
      refine (lintegral_mono_ae hpt).trans ?_
      rw [lintegral_finset_sum_eq Finset.univ (f := fun j z =>
          ENNReal.ofReal (2 * ((U.mulVec z.2) (Fin.natAdd d j)) ^ 2) +
            ENNReal.ofReal (2 * ((U.mulVec (X_src z)) (Fin.natAdd d j)) ^ 2))
        (fun j _ =>
          ((((measurable_pi_apply _).comp (hU_cont.measurable.comp measurable_snd)).pow_const 2).const_mul 2).ennreal_ofReal.add
            ((((measurable_pi_apply _).comp (hU_cont.measurable.comp hXm)).pow_const 2).const_mul 2).ennreal_ofReal)]
      have h4k : ENNReal.ofReal (4 * (k : ℝ)) = ∑ _j : Fin k, ENNReal.ofReal 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k), mul_comm]
      rw [h4k]
      refine Finset.sum_le_sum fun j _ => ?_
      have hm_snd_j : Measurable (fun x : Vec (d + k) × Vec (d + k) =>
          ENNReal.ofReal (2 * ((U.mulVec x.2) (Fin.natAdd d j)) ^ 2)) :=
        ((((measurable_pi_apply (Fin.natAdd d j)).comp (hU_cont.measurable.comp measurable_snd)).pow_const 2).const_mul 2).ennreal_ofReal
      rw [lintegral_add_left hm_snd_j]
      -- First term: `ν_Y` is isotropic (`hν.covId`) and `U` is orthogonal, so `∫ (U y)_idx^2 dν_Y = 1`!
      have hterm1 : (∫⁻ z, ENNReal.ofReal (2 * ((U.mulVec z.2) (Fin.natAdd d j)) ^ 2) ∂π) =
          ENNReal.ofReal 2 := by
        let idx : Fin (d + k) := Fin.natAdd d j
        have hpull_y : (∫⁻ z, ENNReal.ofReal (2 * ((U.mulVec z.2) idx) ^ 2) ∂π) =
            ∫⁻ y, ENNReal.ofReal (2 * ((U.mulVec y) idx) ^ 2) ∂ν_Y := by
          rw [← hπ.snd]
          have hm_y : Measurable (fun y : Vec (d + k) => ENNReal.ofReal (2 * ((U.mulVec y) idx) ^ 2)) :=
            ((((measurable_pi_apply idx).comp hU_cont.measurable).pow_const 2).const_mul 2).ennreal_ofReal
          exact (lintegral_map hm_y measurable_snd).symm
        rw [hpull_y]
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hprod_int : ∀ a b : Fin (d + k), Integrable (fun y : Vec (d + k) => y a * y b) ν_Y := by
          intro a b
          refine hν.secondMoment.mono'
            (((measurable_pi_apply a).mul (measurable_pi_apply b)).aestronglyMeasurable)
            (.of_forall fun y => ?_)
          rw [Real.norm_eq_abs]
          have ha : (y a) ^ 2 ≤ euclidNormSq y :=
            Finset.single_le_sum (fun l _ => sq_nonneg (y l)) (Finset.mem_univ a)
          have hb : (y b) ^ 2 ≤ euclidNormSq y :=
            Finset.single_le_sum (fun l _ => sq_nonneg (y l)) (Finset.mem_univ b)
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (y a - y b), sq_nonneg (y a + y b)]
        have hexpand : ∀ y : Vec (d + k),
            ((U.mulVec y) idx) ^ 2 =
              ∑ a : Fin (d + k), ∑ b : Fin (d + k), (U idx a * U idx b) * (y a * y b) := by
          intro y
          rw [sq]
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have hsq_int : Integrable (fun y : Vec (d + k) => ((U.mulVec y) idx) ^ 2) ν_Y := by
          simp_rw [hexpand]
          exact integrable_finsetSum _ fun a _ =>
            integrable_finsetSum _ fun b _ => (hprod_int a b).const_mul _
        have hsq_val : (∫ y : Vec (d + k), ((U.mulVec y) idx) ^ 2 ∂ν_Y) = 1 := by
          simp_rw [hexpand]
          rw [integral_finsetSum _ fun a _ =>
            integrable_finsetSum _ fun b _ => (hprod_int a b).const_mul _]
          have hinner : ∀ a : Fin (d + k),
              (∫ y : Vec (d + k), ∑ b : Fin (d + k), (U idx a * U idx b) * (y a * y b) ∂ν_Y) =
                U idx a * U idx a := by
            intro a
            rw [integral_finsetSum _ fun b _ => (hprod_int a b).const_mul _]
            simp_rw [integral_const_mul, hν.covId, Matrix.one_apply]
            simp
          simp_rw [hinner]
          have hUU' : U * U.transpose = 1 := mul_eq_one_comm.mp hU
          have hdiag := congrFun (congrFun hUU' idx) idx
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using hdiag
        rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ => sq_nonneg _),
          hsq_val, ENNReal.ofReal_one, mul_one]
      have hterm2 : (∫⁻ z, ENNReal.ofReal (2 * ((U.mulVec (X_src z)) (Fin.natAdd d j)) ^ 2) ∂π) ≤
          ENNReal.ofReal 2 := by
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal 2 * ∫⁻ z, ENNReal.ofReal (((U.mulVec (X_src z)) (Fin.natAdd d j)) ^ 2) ∂π
            ≤ ENNReal.ofReal 2 * 1 := by gcongr; exact hX2 d rfl U hU j
          _ = ENNReal.ofReal 2 := mul_one _
      rw [hterm1]
      calc ENNReal.ofReal 2 + ∫⁻ z, ENNReal.ofReal (2 * ((U.mulVec (X_src z)) (Fin.natAdd d j)) ^ 2) ∂π
          ≤ ENNReal.ofReal 2 + ENNReal.ofReal 2 := add_le_add le_rfl hterm2
        _ = ENNReal.ofReal 4 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have h_aesm : AEStronglyMeasurable (fun z : Vec (d + k) × Vec (d + k) => euclidNorm (z.2 - X_src z)) π :=
      (continuous_euclidNorm.measurable.comp (measurable_snd.sub hXm)).aestronglyMeasurable
    rw [lpDispNorm, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm'_eq_lintegral_enorm]
    swap; · exact h_aesm
    simp only [ENNReal.toReal_ofNat]
    have hsq_eq : (fun z : Vec (d + k) × Vec (d + k) => ‖euclidNorm (z.2 - X_src z)‖ₑ ^ (2 : ℝ)) =
        fun z => ENNReal.ofReal (euclidNormSq (z.2 - X_src z)) := by
      funext z
      rw [Real.enorm_eq_ofReal (euclidNorm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (euclidNorm_nonneg _) (by norm_num),
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, euclidNorm_sq]
    rw [hsq_eq]
    calc (∫⁻ z, ENNReal.ofReal (euclidNormSq (z.2 - X_src z)) ∂π) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal (4 * (k : ℝ))) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hlint_sq (by norm_num)
      _ = ENNReal.ofReal ((4 * (k : ℝ)) ^ (1 / (2 : ℝ))) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
      _ = ENNReal.ofReal (2 * Real.sqrt (k : ℝ)) := by
          congr 1; rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]; norm_num
  have hcap_finish : ∀ (hcap_bound : extEntropy ν_Y ≤
      ((diffEntropy f +
        (k : ℝ) * Real.log (2 * (Real.sqrt ((n : ℝ) * (k : ℝ)) * Real.sqrt (k : ℝ)) / k32) +
        C₁ * (k : ℝ) : ℝ) : EReal)),
      Real.sqrt (k : ℝ) ≤ w →
      (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + (C₁ + Real.log 2) * phiModulus p t : ℝ) : EReal)) ∧
      (k32 ≤ t → extEntropy ν_Y ≤
        ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + (C₁ + Real.log 2) * (k : ℝ) : ℝ) : EReal)) := by
    intro hcap hw_ge
    have ht_eq : t = Real.sqrt ((n : ℝ) * (k : ℝ)) * Real.sqrt (k : ℝ) := by
      simp [t, min_eq_right hw_ge]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk32_pos : 0 < k32 := Real.rpow_pos_of_pos hk_pos _
    have ht_ge_k32 : k32 ≤ t := by
      rw [ht_eq, Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt hk_pos.le]
      have hsq_ge : Real.sqrt (k : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hkn)
      have hk32_eq : k32 = Real.sqrt (k : ℝ) * (k : ℝ) := by
        dsimp only [k32]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hk_pos.ne']; norm_num
      rw [hk32_eq]
      exact mul_le_mul_of_nonneg_right hsq_ge hk_pos.le
    have hlog_split : Real.log (2 * (Real.sqrt ((n : ℝ) * (k : ℝ)) * Real.sqrt (k : ℝ)) / k32) =
        Real.log 2 + Real.log (t / k32) := by
      rw [← ht_eq, mul_div_assoc, Real.log_mul (by norm_num) (div_pos (lt_of_lt_of_le hk32_pos ht_ge_k32) hk32_pos).ne']
    rw [hlog_split] at hcap
    constructor
    · intro ht_le
      have ht_k32 : t = k32 := le_antisymm ht_le ht_ge_k32
      rw [ht_k32, div_self hk32_pos.ne', Real.log_one, add_zero] at hcap
      rw [ht_k32, phiModulus_k32 hk p]
      exact hcap.trans (EReal.coe_le_coe_iff.mpr (by linarith))
    · intro _
      exact hcap.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  have hk32_le_2 : k32 ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) * (2 * Real.sqrt (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk32_eq : k32 = Real.sqrt (k : ℝ) * (k : ℝ) := by
      dsimp only [k32]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hk_pos.ne']; norm_num
    rw [hk32_eq, Real.sqrt_mul (by positivity)]
    have hsq : Real.sqrt (k : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hkn)
    have : Real.sqrt (n : ℝ) * Real.sqrt (k : ℝ) * (2 * Real.sqrt (k : ℝ)) =
        2 * Real.sqrt (n : ℝ) * (k : ℝ) := by
      have hsqk := Real.mul_self_sqrt hk_pos.le
      calc Real.sqrt (n : ℝ) * Real.sqrt (k : ℝ) * (2 * Real.sqrt (k : ℝ))
          = 2 * Real.sqrt (n : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
        _ = 2 * Real.sqrt (n : ℝ) * (k : ℝ) := by rw [hsqk]
    rw [this]; nlinarith [Real.sqrt_nonneg (k : ℝ), Real.sqrt_nonneg (n : ℝ)]
  constructor
  · intro μ_X hμ hF hLp
    rcases le_or_gt w (Real.sqrt (k : ℝ)) with hw_le | hw_gt
    · have ht_eq : t = Real.sqrt ((n : ℝ) * (k : ℝ)) * w := by simp [t, min_eq_left hw_le]
      have h1 := (hgen n k hk hkn P_F hPF p hp w hw f hf ν_Y hν_fin π hπ).1 μ_X hμ hF hLp
      rw [ht_eq]
      constructor
      · intro hle
        exact (h1.1 hle).trans (EReal.coe_le_coe_iff.mpr (by
          nlinarith [phiModulus_nonneg p (Real.sqrt ((n : ℝ) * (k : ℝ)) * w),
            Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]))
      · intro hge
        exact (h1.2 hge).trans (EReal.coe_le_coe_iff.mpr (by
          nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]))
    · have hL2 : lpDispNorm 2 π (fun z => z.2 - μ_X z.2) ≤ ENNReal.ofReal (2 * Real.sqrt (k : ℝ)) := by
        refine hL2_cap (fun z => μ_X z.2) (hμ.measurable.comp measurable_snd) (fun d hnd U hU j => ?_) hF
        have hU_cont : Continuous U.mulVec := U.mulVecLin.continuous_of_finiteDimensional
        have hUt_cont : Continuous U.transpose.mulVec := U.transpose.mulVecLin.continuous_of_finiteDimensional
        haveI : IsProbabilityMeasure π := hπ.prob
        let φU : Vec n × Vec n → Vec n × Vec n := Prod.map U.mulVec U.mulVec
        have hφU_meas : Measurable φU := (hU_cont.measurable.comp measurable_fst).prodMk
          (hU_cont.measurable.comp measurable_snd)
        let π' := π.map φU
        let μ'_X : Vec n → Vec n := fun y => U.mulVec (μ_X (U.transpose.mulVec y))
        have hμ'_meas : Measurable μ'_X := hU_cont.measurable.comp (hμ.measurable.comp hUt_cont.measurable)
        have hπ'_fst : π'.map Prod.fst = LogConcaveEntropy278.densityMeasure volume (rotateDensity U f) := by
          rw [Measure.map_map measurable_fst hφU_meas]
          have hcomp : Prod.fst ∘ φU = U.mulVec ∘ Prod.fst := rfl
          rw [hcomp, ← Measure.map_map hU_cont.measurable measurable_fst, hπ.fst]
          exact map_densityMeasure_orth hU hf.logLaw
        have hπ'_snd : π'.map Prod.snd = ν_Y.map U.mulVec := by
          rw [Measure.map_map measurable_snd hφU_meas]
          have hcomp : Prod.snd ∘ φU = U.mulVec ∘ Prod.snd := rfl
          rw [hcomp, ← Measure.map_map hU_cont.measurable measurable_snd, hπ.snd]
        have hπ' : IsCoupling π' (rotateDensity U f) (ν_Y.map U.mulVec) :=
          ⟨isProb_map hφU_meas.aemeasurable, hπ'_fst, hπ'_snd⟩
        have hμ'_cond : IsCondMean π' μ'_X := by
          refine ⟨hμ'_meas, ?_, fun i A hA => ?_⟩
          · dsimp only [π']
            have hfm : AEStronglyMeasurable
                (fun z : Vec n × Vec n => euclidNorm (μ'_X z.2)) (π.map φU) :=
              (continuous_euclidNorm.measurable.comp (hμ'_meas.comp measurable_snd)).aestronglyMeasurable
            rw [integrable_map_measure hfm hφU_meas.aemeasurable]
            refine hμ.integrable.congr (.of_forall fun z => ?_)
            change euclidNorm (μ_X z.2) = euclidNorm (U.mulVec (μ_X (U.transpose.mulVec (U.mulVec z.2))))
            rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, orth_euclidNorm_mulVec hU]
          · have hA' : MeasurableSet (U.mulVec ⁻¹' A) := hA.preimage hU_cont.measurable
            have h1 : (∫ z in Prod.snd ⁻¹' A, z.1 i ∂π') =
                ∫ z in Prod.snd ⁻¹' (U.mulVec ⁻¹' A), (U.mulVec z.1) i ∂π := by
              dsimp only [π']
              have hfm : AEStronglyMeasurable
                  ((Prod.snd ⁻¹' A).indicator (fun z : Vec n × Vec n => z.1 i)) (π.map φU) :=
                (((measurable_pi_apply i).comp measurable_fst).indicator
                  (hA.preimage measurable_snd)).aestronglyMeasurable
              rw [← integral_indicator (hA.preimage measurable_snd),
                integral_map hφU_meas.aemeasurable hfm,
                ← integral_indicator (hA'.preimage measurable_snd)]
              congr 1
            have h2 : (∫ z in Prod.snd ⁻¹' A, μ'_X z.2 i ∂π') =
                ∫ z in Prod.snd ⁻¹' (U.mulVec ⁻¹' A), (U.mulVec (μ_X z.2)) i ∂π := by
              dsimp only [π']
              have hfm : AEStronglyMeasurable
                  ((Prod.snd ⁻¹' A).indicator (fun z : Vec n × Vec n => μ'_X z.2 i)) (π.map φU) :=
                ((((measurable_pi_apply i).comp hμ'_meas).comp measurable_snd).indicator
                  (hA.preimage measurable_snd)).aestronglyMeasurable
              rw [← integral_indicator (hA.preimage measurable_snd),
                integral_map hφU_meas.aemeasurable hfm,
                ← integral_indicator (hA'.preimage measurable_snd)]
              congr 1; funext z
              by_cases hz : U.mulVec z.2 ∈ A
              · have hz1 : φU z ∈ Prod.snd ⁻¹' A := hz
                have hz2 : z ∈ Prod.snd ⁻¹' (U.mulVec ⁻¹' A) := hz
                rw [Set.indicator_of_mem hz1, Set.indicator_of_mem hz2]
                change (U.mulVec (μ_X (U.transpose.mulVec (U.mulVec z.2)))) i = (U.mulVec (μ_X z.2)) i
                rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
              · have hz1 : φU z ∉ Prod.snd ⁻¹' A := hz
                have hz2 : z ∉ Prod.snd ⁻¹' (U.mulVec ⁻¹' A) := hz
                rw [Set.indicator_of_notMem hz1, Set.indicator_of_notMem hz2]
            rw [h1, h2]; simp only [Matrix.mulVec, dotProduct]
            rw [integral_finsetSum _ fun l _ =>
                ((coupling_fst_coord_integrable hf hπ l).1.integrableOn).const_mul (U i l),
              integral_finsetSum _ fun l _ =>
                ((condMean_coord_integrable hμ l).integrableOn).const_mul (U i l)]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [integral_const_mul, integral_const_mul, hμ.condEq l _ hA']
        have hpull : (∫⁻ z, ENNReal.ofReal (((U.mulVec (μ_X z.2)) ((Fin.natAdd d j).cast hnd.symm)) ^ 2) ∂π) =
            ∫⁻ z, ENNReal.ofReal ((μ'_X z.2 ((Fin.natAdd d j).cast hnd.symm)) ^ 2) ∂π' := by
          dsimp only [π']
          have hm : Measurable (fun z : Vec n × Vec n =>
              ENNReal.ofReal ((μ'_X z.2 ((Fin.natAdd d j).cast hnd.symm)) ^ 2)) :=
            (((measurable_pi_apply ((Fin.natAdd d j).cast hnd.symm)).comp
              (hμ'_meas.comp measurable_snd)).pow_const 2).ennreal_ofReal
          rw [lintegral_map hm hφU_meas]
          refine lintegral_congr fun z => ?_
          change _ = ENNReal.ofReal (((U.mulVec (μ_X (U.transpose.mulVec (U.mulVec z.2)))) _) ^ 2)
          rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
        rw [hpull]
        exact condMean_coord_sq_le (hU.rotateDensity_isotropic hf) hπ' hμ'_cond _
      have h2 := (hgen n k hk hkn P_F hPF 2 (by norm_num) (2 * Real.sqrt (k : ℝ)) (by positivity)
        f hf ν_Y hν_fin π hπ).1 μ_X hμ hF hL2
      have hcap := h2.2 hk32_le_2
      have hcap' : extEntropy ν_Y ≤
          ((diffEntropy f +
            (k : ℝ) * Real.log (2 * (Real.sqrt ((n : ℝ) * (k : ℝ)) * Real.sqrt (k : ℝ)) / k32) +
            C₁ * (k : ℝ) : ℝ) : EReal) := by
        have : Real.sqrt ((n : ℝ) * (k : ℝ)) * (2 * Real.sqrt (k : ℝ)) =
            2 * (Real.sqrt ((n : ℝ) * (k : ℝ)) * Real.sqrt (k : ℝ)) := by ring
        rw [this] at hcap; exact hcap
      exact hcap_finish hcap' hw_gt.le
  · intro hF hLp
    rcases le_or_gt w (Real.sqrt (k : ℝ)) with hw_le | hw_gt
    · have ht_eq : t = Real.sqrt ((n : ℝ) * (k : ℝ)) * w := by simp [t, min_eq_left hw_le]
      have h1 := (hgen n k hk hkn P_F hPF p hp w hw f hf ν_Y hν_fin π hπ).2 hF hLp
      rw [ht_eq]
      constructor
      · intro hle
        exact (h1.1 hle).trans (EReal.coe_le_coe_iff.mpr (by
          nlinarith [phiModulus_nonneg p (Real.sqrt ((n : ℝ) * (k : ℝ)) * w),
            Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]))
      · intro hge
        exact (h1.2 hge).trans (EReal.coe_le_coe_iff.mpr (by
          nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]))
    · have hL2 : lpDispNorm 2 π (fun z => z.2 - z.1) ≤ ENNReal.ofReal (2 * Real.sqrt (k : ℝ)) := by
        refine hL2_cap Prod.fst measurable_fst (fun d hnd U hU j => ?_) hF
        have hU_cont : Continuous U.mulVec := U.mulVecLin.continuous_of_finiteDimensional
        haveI : IsProbabilityMeasure π := hπ.prob
        let φU : Vec n × Vec n → Vec n × Vec n := Prod.map U.mulVec U.mulVec
        have hφU_meas : Measurable φU := (hU_cont.measurable.comp measurable_fst).prodMk
          (hU_cont.measurable.comp measurable_snd)
        let π' := π.map φU
        have hπ'_fst : π'.map Prod.fst = LogConcaveEntropy278.densityMeasure volume (rotateDensity U f) := by
          rw [Measure.map_map measurable_fst hφU_meas]
          have hcomp : Prod.fst ∘ φU = U.mulVec ∘ Prod.fst := rfl
          rw [hcomp, ← Measure.map_map hU_cont.measurable measurable_fst, hπ.fst]
          exact map_densityMeasure_orth hU hf.logLaw
        have hπ'_snd : π'.map Prod.snd = ν_Y.map U.mulVec := by
          rw [Measure.map_map measurable_snd hφU_meas]
          have hcomp : Prod.snd ∘ φU = U.mulVec ∘ Prod.snd := rfl
          rw [hcomp, ← Measure.map_map hU_cont.measurable measurable_snd, hπ.snd]
        have hπ' : IsCoupling π' (rotateDensity U f) (ν_Y.map U.mulVec) :=
          ⟨isProb_map hφU_meas.aemeasurable, hπ'_fst, hπ'_snd⟩
        obtain ⟨_, hf2_int, hf2_val⟩ := coupling_fst_coord_integrable (hU.rotateDensity_isotropic hf)
          hπ' ((Fin.natAdd d j).cast hnd.symm)
        have hpull : (∫⁻ z, ENNReal.ofReal (((U.mulVec z.1) ((Fin.natAdd d j).cast hnd.symm)) ^ 2) ∂π) =
            ∫⁻ z, ENNReal.ofReal ((z.1 ((Fin.natAdd d j).cast hnd.symm)) ^ 2) ∂π' := by
          dsimp only [π']
          have hm : Measurable (fun z : Vec n × Vec n =>
              ENNReal.ofReal ((z.1 ((Fin.natAdd d j).cast hnd.symm)) ^ 2)) :=
            (((measurable_pi_apply ((Fin.natAdd d j).cast hnd.symm)).comp
              measurable_fst).pow_const 2).ennreal_ofReal
          rw [lintegral_map hm hφU_meas]
          rfl
        rw [hpull, ← ofReal_integral_eq_lintegral_ofReal hf2_int (.of_forall fun _ => sq_nonneg _),
          hf2_val, ENNReal.ofReal_one]
      have h2 := (hgen n k hk hkn P_F hPF 2 (by norm_num) (2 * Real.sqrt (k : ℝ)) (by positivity)
        f hf ν_Y hν_fin π hπ).2 hF hL2
      have hcap := h2.2 hk32_le_2
      have hcap' : extEntropy ν_Y ≤
          ((diffEntropy f +
            (k : ℝ) * Real.log (2 * (Real.sqrt ((n : ℝ) * (k : ℝ)) * Real.sqrt (k : ℝ)) / k32) +
            C₁ * (k : ℝ) : ℝ) : EReal) := by
        have : Real.sqrt ((n : ℝ) * (k : ℝ)) * (2 * Real.sqrt (k : ℝ)) =
            2 * (Real.sqrt ((n : ℝ) * (k : ℝ)) * Real.sqrt (k : ℝ)) := by ring
        rw [this] at hcap; exact hcap
      exact hcap_finish hcap' hw_gt.le

end ProjectionLoss.SubspaceRank

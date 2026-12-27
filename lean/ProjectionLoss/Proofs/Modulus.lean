-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology MatrixOrder

namespace ProjectionLoss

/-!
# Section 8: Entropy Continuity in Transport Distance (`thm_8_1`)

This module proves:
1. `transport_test_bound` and `transport_test_bound_uncond`: the core transport-envelope
   comparison inequality `(8.5)` via `LogConcaveEntropy278.relDiffEntropy_le_log_mass_sub_integral`
   and conditional Jensen for `-log f`.
2. `second_moment_bound_of_envelope`: the second-moment displacement bound `(8.3)` from `lem_6_1`.
3. `thm_8_1_of_profile_and_envelope`: the full statement of Theorem 8.1 (`(8.2)`, `(8.3)`, `(8.4)`).
-/

/-! ## Section 1: Core Transport-Envelope Comparison `(8.5)` -/

section TransportTestBound

/-- Any continuous linear functional on `Vec n × ℝ` splits as `dot a x + c * t`. -/
private lemma clm_vec_prod_real_eq {n : ℕ} (L : (Vec n × ℝ) →L[ℝ] ℝ) :
    ∃ (a : Vec n) (c : ℝ), ∀ (x : Vec n) (t : ℝ), L (x, t) = dot a x + c * t := by
  refine ⟨fun i => L (Pi.single i 1, 0), L (0, 1), fun x t => ?_⟩
  have hx : (x, t) = (∑ i : Fin n, (x i • Pi.single i (1 : ℝ), (0 : ℝ))) + ((0 : Vec n), t) := by
    apply Prod.ext
    · funext j
      simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Pi.zero_apply, add_zero,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_const_zero, zero_add]
  have hx' : (x, t) = (∑ i : Fin n, x i • (Pi.single i (1 : ℝ), (0 : ℝ))) + t • ((0 : Vec n), (1 : ℝ)) := by
    simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero] using hx
  conv_lhs => rw [hx']
  rw [map_add, map_sum, map_smul]
  simp only [map_smul, smul_eq_mul, dot]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · exact mul_comm _ _

/-- Epigraph affine representation of `-log f` for a log-concave probability density `f`:
there exists a countable sequence of affine minorants `x ↦ dot (a k) x + b k ≤ -log (f x)`
starting with the constant `-log M`, whose pointwise supremum equals `-log (f x)` (and `+∞`
where `f x = 0`). -/
private lemma exists_countable_affine_epigraph {n : ℕ} {f : Vec n → ℝ}
    (hf : LogConcaveDensity f) :
    ∃ (M : ℝ) (a : ℕ → Vec n) (b : ℕ → ℝ),
      0 < M ∧ (∀ x, f x ≤ M) ∧
      a 0 = 0 ∧ b 0 = -Real.log M ∧
      (∀ k x, 0 < f x → dot (a k) x + b k ≤ -Real.log (f x)) ∧
      (∀ x t, f x < Real.exp (-t) → ∃ k, t < dot (a k) x + b k) := by
  obtain ⟨z₀, hz₀_pos, hz₀_max⟩ := hf.mode
  set M : ℝ := f z₀
  have hM : 0 < M := hz₀_pos
  -- Closed convex epigraph `E = {(x, t) | exp(-t) ≤ f x}`.
  let E : Set (Vec n × ℝ) := {p | Real.exp (-p.2) ≤ f p.1}
  have hE_closed : IsClosed E := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro ⟨x₀, t₀⟩ hp
    have hlt : f x₀ < Real.exp (-t₀) := not_le.mp hp
    obtain ⟨c, hxc, hct⟩ := exists_between hlt
    have h1 : {x : Vec n | f x < c} ∈ 𝓝 x₀ := hf.upper x₀ c hxc
    have h2 : {t : ℝ | c < Real.exp (-t)} ∈ 𝓝 t₀ :=
      (isOpen_lt continuous_const (Real.continuous_exp.comp continuous_neg)).mem_nhds hct
    filter_upwards [prod_mem_nhds h1 h2] with ⟨x, t⟩ ⟨hx, ht⟩
    exact not_le.mpr (lt_trans (show f x < c from hx) (show c < Real.exp (-t) from ht))
  have hE_conv : Convex ℝ E := by
    intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ u v hu hv huv
    change Real.exp (-(u * t₁ + v * t₂)) ≤ f (u • x₁ + v • x₂)
    have hf1 : 0 < f x₁ := lt_of_lt_of_le (Real.exp_pos _) h₁
    have hf2 : 0 < f x₂ := lt_of_lt_of_le (Real.exp_pos _) h₂
    have hf12 : 0 < f (u • x₁ + v • x₂) := hf.concave.1 hf1 hf2 hu hv huv
    have hlog := hf.concave.2 hf1 hf2 hu hv huv
    simp only [smul_eq_mul] at hlog
    have h1' : -t₁ ≤ Real.log (f x₁) := by
      have := Real.log_le_log (Real.exp_pos _) h₁; rwa [Real.log_exp] at this
    have h2' : -t₂ ≤ Real.log (f x₂) := by
      have := Real.log_le_log (Real.exp_pos _) h₂; rwa [Real.log_exp] at this
    have hcomb : -(u * t₁ + v * t₂) ≤ Real.log (f (u • x₁ + v • x₂)) := by nlinarith
    have := Real.exp_le_exp.mpr hcomb
    rwa [Real.exp_log hf12] at this
  -- Every point outside `E` is separated by a valid affine minorant.
  have hsep : ∀ x₀ t₀, f x₀ < Real.exp (-t₀) →
      ∃ (a : Vec n) (b : ℝ),
        (∀ x, 0 < f x → dot a x + b ≤ -Real.log (f x)) ∧
        t₀ < dot a x₀ + b := by
    intro x₀ t₀ hlt
    have hnot : (x₀, t₀) ∉ E := not_le.mpr hlt
    obtain ⟨L, s, hL_pt, hL_E⟩ := geometric_hahn_banach_point_closed hE_conv hE_closed hnot
    obtain ⟨a, c, hLac⟩ := clm_vec_prod_real_eq L
    -- Check `c ≥ 0` since `(z₀, T) ∈ E` for arbitrarily large `T`.
    have hc_nonneg : 0 ≤ c := by
      by_contra hneg
      push Not at hneg
      -- Choose `T` large enough so `(z₀, T) ∈ E` and `dot a z₀ + c * T ≤ s`.
      set T : ℝ := max (-Real.log M) ((s - dot a z₀) / c + 1)
      have hT_mem : (z₀, T) ∈ E := by
        change Real.exp (-T) ≤ M
        have h1 : -T ≤ Real.log M := by
          have : -Real.log M ≤ T := le_max_left _ _
          linarith
        have := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log hM] at this
      have hT_gt : s < dot a z₀ + c * T := by
        have := hL_E (z₀, T) hT_mem
        rwa [hLac] at this
      have hT_ge : (s - dot a z₀) / c + 1 ≤ T := le_max_right _ _
      have hmul : c * T ≤ c * ((s - dot a z₀) / c + 1) :=
        mul_le_mul_of_nonpos_left hT_ge hneg.le
      have heq : c * ((s - dot a z₀) / c + 1) = s - dot a z₀ + c := by
        field_simp [hneg.ne]
      linarith
    rcases hc_nonneg.eq_or_lt with rfl | hc_pos
    · -- Vertical separation: `dot a x₀ < s < dot a x` for all `x` with `0 < f x`.
      have hpt : dot a x₀ < s := by simpa [hLac] using hL_pt
      have hpos_gap : 0 < s - dot a x₀ := sub_pos.mpr hpt
      set lam : ℝ := max 0 ((t₀ + Real.log M + 1) / (s - dot a x₀))
      have hlam : 0 ≤ lam := le_max_left _ _
      refine ⟨(-lam) • a, -Real.log M + lam * s, ?_, ?_⟩
      · intro x hfx
        have hxE : (x, -Real.log (f x)) ∈ E := by
          change Real.exp (- -Real.log (f x)) ≤ f x
          rw [neg_neg, Real.exp_log hfx]
        have hx_gt : s < dot a x := by
          have := hL_E (x, -Real.log (f x)) hxE
          simpa [hLac] using this
        have hleM : -Real.log M ≤ -Real.log (f x) :=
          neg_le_neg (Real.log_le_log hfx (hz₀_max x))
        rw [dot_smul_left]
        nlinarith
      · rw [dot_smul_left]
        have hlam_ge : (t₀ + Real.log M + 1) / (s - dot a x₀) ≤ lam := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_right hlam_ge hpos_gap.le
        rw [div_mul_cancel₀ _ hpos_gap.ne'] at hmul
        linarith
    · -- Non-vertical separation: divide by `c > 0`.
      refine ⟨(-c⁻¹) • a, c⁻¹ * s, ?_, ?_⟩
      · intro x hfx
        have hxE : (x, -Real.log (f x)) ∈ E := by
          change Real.exp (- -Real.log (f x)) ≤ f x
          rw [neg_neg, Real.exp_log hfx]
        have hx_gt : s < dot a x + c * (-Real.log (f x)) := by
          have := hL_E (x, -Real.log (f x)) hxE
          rwa [hLac] at this
        rw [dot_smul_left]
        have hmul := mul_le_mul_of_nonneg_left hx_gt.le (inv_pos.mpr hc_pos).le
        have hcancel : c⁻¹ * (dot a x + c * -Real.log (f x)) =
            c⁻¹ * dot a x + -Real.log (f x) := by
          field_simp [hc_pos.ne']
        linarith
      · have hpt : dot a x₀ + c * t₀ < s := by rwa [hLac] at hL_pt
        rw [dot_smul_left]
        have hmul := mul_lt_mul_of_pos_left hpt (inv_pos.mpr hc_pos)
        have hcancel : c⁻¹ * (dot a x₀ + c * t₀) = c⁻¹ * dot a x₀ + t₀ := by
          field_simp [hc_pos.ne']
        linarith
  -- Extract a countable subcover of `Eᶜ` using second countability of `Vec n × ℝ`.
  let ι := {q : Vec n × ℝ // ∀ x, 0 < f x → dot q.1 x + q.2 ≤ -Real.log (f x)}
  let U : ι → Set (Vec n × ℝ) := fun q => {p | p.2 < dot q.1.1 p.1 + q.1.2}
  have hU_open : ∀ q : ι, IsOpen (U q) := fun q => by
    unfold U dot
    exact isOpen_lt continuous_snd (by fun_prop)
  obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  let q₀ : ι := ⟨(0, -Real.log M), fun x hfx => by
    simp only [dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact neg_le_neg (Real.log_le_log hfx (hz₀_max x))⟩
  let T' : Set ι := insert q₀ T
  have hT'_count : T'.Countable := hT_count.insert q₀
  have hT'_ne : T'.Nonempty := ⟨q₀, Set.mem_insert q₀ T⟩
  obtain ⟨g, hg⟩ := hT'_count.exists_eq_range hT'_ne
  let seq : ℕ → ι := fun k => match k with | 0 => q₀ | k + 1 => g k
  refine ⟨M, fun k => (seq k).1.1, fun k => (seq k).1.2, hM, hz₀_max, rfl, rfl,
    fun k => (seq k).2, fun x t hlt => ?_⟩
  obtain ⟨a, b, hab, htab⟩ := hsep x t hlt
  have hmem : (x, t) ∈ ⋃ q : ι, U q := Set.mem_iUnion.mpr ⟨⟨(a, b), hab⟩, htab⟩
  rw [← hT_eq] at hmem
  obtain ⟨q, hqT, hxq⟩ := Set.mem_iUnion₂.mp hmem
  have hqT' : q ∈ Set.range g := hg ▸ Set.mem_insert_of_mem q₀ hqT
  obtain ⟨k, rfl⟩ := hqT'
  exact ⟨k + 1, hxq⟩

/-- Under a coupling `π` with first marginal `f`, `0 < f z.1` a.e., `-log (f z.1)` is integrable
with integral `diffEntropy f`, and coordinates of `z.1` are square-integrable. -/
private lemma coupling_fst_props {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y) :
    (∀ᵐ z ∂π, 0 < f z.1) ∧
    Integrable (fun z : Vec n × Vec n => -Real.log (f z.1)) π ∧
    (∫ z : Vec n × Vec n, -Real.log (f z.1) ∂π) = diffEntropy f ∧
    (∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i) π) ∧
    (∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i ^ 2) π) := by
  have hlaw := hf.law
  have hmom := hf.moments
  have hmeas_f : Measurable f := hf.upper.measurable
  have hpos_f : ∀ᵐ x ∂LogConcaveEntropy278.densityMeasure volume f, 0 < f x := by
    rw [LogConcaveEntropy278.densityMeasure, ae_withDensity_iff hmeas_f.ennreal_ofReal]
    filter_upwards with x hx
    by_contra hle
    push Not at hle
    exact hx (ENNReal.ofReal_eq_zero.mpr hle)
  have hpos_π : ∀ᵐ z ∂π, 0 < f z.1 := by
    have hs : MeasurableSet {x : Vec n | 0 < f x} := measurableSet_lt measurable_const hmeas_f
    have h0 : LogConcaveEntropy278.densityMeasure volume f {x : Vec n | 0 < f x}ᶜ = 0 := hpos_f
    rw [← hπ.fst, Measure.map_apply measurable_fst hs.compl] at h0
    exact h0
  have hlog_int_f : Integrable (fun x : Vec n => -Real.log (f x))
      (LogConcaveEntropy278.densityMeasure volume f) := by
    rw [hlaw.integrable_iff]
    refine hlaw.logInt.neg.congr (.of_forall fun x => ?_)
    simp only [Pi.neg_apply]; ring
  have hlog_int_π : Integrable (fun z : Vec n × Vec n => -Real.log (f z.1)) π := by
    have h1 : Integrable (fun x : Vec n => -Real.log (f x)) (π.map Prod.fst) := by
      rwa [hπ.fst]
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
  have hlog_eq : (∫ z : Vec n × Vec n, -Real.log (f z.1) ∂π) = diffEntropy f := by
    have h1 := integral_map measurable_fst.aemeasurable
      (hπ.fst ▸ hlog_int_f.aestronglyMeasurable)
    rw [hπ.fst, hlaw.integral] at h1
    rw [← h1, diffEntropy, LogConcaveEntropy278.entropy, ← integral_neg]
    congr 1; funext x; ring
  have hcoord1 : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i) π := fun i => by
    have hi : Integrable (fun x : Vec n => x i) (LogConcaveEntropy278.densityMeasure volume f) := by
      rw [hlaw.integrable_iff]
      exact LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i
    rw [← hπ.fst] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable measurable_fst.aemeasurable).mp hi
  have hcoord2 : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => z.1 i ^ 2) π := fun i => by
    have hi : Integrable (fun x : Vec n => x i ^ 2) (LogConcaveEntropy278.densityMeasure volume f) := by
      rw [hlaw.integrable_iff]
      exact hmom i
    rw [← hπ.fst] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable measurable_fst.aemeasurable).mp hi
  exact ⟨hpos_π, hlog_int_π, hlog_eq, hcoord1, hcoord2⟩

/-- Coordinate integrability of `μ_X z.2` from `IsCondMean`. -/
private lemma condMean_coord_integrable {n : ℕ} {π : Measure (Vec n × Vec n)}
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X) (i : Fin n) :
    Integrable (fun z : Vec n × Vec n => μ_X z.2 i) π := by
  refine hμ.integrable.mono' ((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd)).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  have hsq : (μ_X z.2 i) ^ 2 ≤ euclidNormSq (μ_X z.2) :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at h1

/-- Conditional Jensen inequality for `V = -log f`: for any coupling `π` of `f` and `ν_Y`
and any conditional mean `μ_X = E[X | Y]`, we have `0 < f (μ_X y)` `ν_Y`-a.e.,
`-log (f (μ_X y))` is `ν_Y`-integrable, and `∫ y, -log (f (μ_X y)) ∂ν_Y ≤ diffEntropy f`. -/
theorem condMean_jensen_neg_log {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X) :
    (∀ᵐ y ∂ν_Y, 0 < f (μ_X y)) ∧
    Integrable (fun y : Vec n => -Real.log (f (μ_X y))) ν_Y ∧
    (∫ y : Vec n, -Real.log (f (μ_X y)) ∂ν_Y) ≤ diffEntropy f := by
  have : IsProbabilityMeasure π := hπ.prob
  have : IsProbabilityMeasure ν_Y :=
    ⟨by rw [← hπ.snd, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨M, a, b, hM, hMle, ha0, hb0, hminor, hsup⟩ := exists_countable_affine_epigraph hf
  obtain ⟨hpos_π, hlog_int_π, hlog_eq, hcoord1_π, _⟩ := coupling_fst_props hf hπ
  have hcoord_μ : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => μ_X z.2 i) π :=
    condMean_coord_integrable hμ
  -- For any `k` and measurable `B : Set (Vec n)`, `∫_{snd ⁻¹' B} L_k(μ_X z.2) = ∫_{snd ⁻¹' B} L_k(z.1)`.
  let L : ℕ → Vec n → ℝ := fun k x => dot (a k) x + b k
  have hL_meas : ∀ k, Measurable (L k) := fun k =>
    (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)).add measurable_const
  have hL_int_fst : ∀ k, Integrable (fun z : Vec n × Vec n => L k z.1) π := fun k =>
    (integrable_finsetSum _ fun i _ => (hcoord1_π i).const_mul (a k i)).add (integrable_const (b k))
  have hL_int_μ : ∀ k, Integrable (fun z : Vec n × Vec n => L k (μ_X z.2)) π := fun k =>
    (integrable_finsetSum _ fun i _ => (hcoord_μ i).const_mul (a k i)).add (integrable_const (b k))
  have hL_cond : ∀ (k : ℕ) (B : Set (Vec n)), MeasurableSet B →
      (∫ z in Prod.snd ⁻¹' B, L k (μ_X z.2) ∂π) = ∫ z in Prod.snd ⁻¹' B, L k z.1 ∂π := by
    intro k B hB
    simp only [L, dot]
    rw [integral_add (integrable_finsetSum _ fun i _ => ((hcoord_μ i).const_mul _).integrableOn)
          (integrable_const _).integrableOn,
        integral_add (integrable_finsetSum _ fun i _ => ((hcoord1_π i).const_mul _).integrableOn)
          (integrable_const _).integrableOn,
        integral_finsetSum _ fun i _ => ((hcoord_μ i).const_mul _).integrableOn,
        integral_finsetSum _ fun i _ => ((hcoord1_π i).const_mul _).integrableOn]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, hμ.condEq i B hB]
  -- Finite maxima `M_N(x) = max_{k ≤ N} L_k(x)`.
  let Mfn : ℕ → Vec n → ℝ := fun N x =>
    (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k => L k x
  have hMfn_ge0 : ∀ N x, -Real.log M ≤ Mfn N x := fun N x => by
    have h0 : L 0 x ≤ Mfn N x :=
      Finset.le_sup' (fun k => L k x) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    simpa only [L, ha0, hb0, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] using h0
  have hMfn_mono : ∀ x, Monotone (fun N => Mfn N x) := fun x N₁ N₂ hN => by
    refine Finset.sup'_le _ _ fun k hk => ?_
    exact Finset.le_sup' (fun k => L k x)
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hN 1)))
  have hMfn_succ : ∀ N x, Mfn (N + 1) x = max (Mfn N x) (L (N + 1) x) := fun N x => by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k hk => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
      · exact (Finset.le_sup' (fun j => L j x) (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)
      · exact le_max_right _ _
    · exact max_le (hMfn_mono x (Nat.le_succ N))
        (Finset.le_sup' (fun j => L j x) (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1))))
  have hMfn_meas : ∀ N, Measurable (Mfn N) := fun N => by
    induction N with
    | zero =>
      have : Mfn 0 = L 0 := by funext x; simp [Mfn]
      rw [this]; exact hL_meas 0
    | succ N ih =>
      have : Mfn (N + 1) = fun x => max (Mfn N x) (L (N + 1) x) := funext (hMfn_succ N)
      rw [this]; exact ih.max (hL_meas (N + 1))
  have hMfn_int_μ : ∀ N, Integrable (fun z : Vec n × Vec n => Mfn N (μ_X z.2)) π := fun N => by
    induction N with
    | zero =>
      have : (fun z : Vec n × Vec n => Mfn 0 (μ_X z.2)) = fun z => L 0 (μ_X z.2) := by
        funext z; simp [Mfn]
      rw [this]; exact hL_int_μ 0
    | succ N ih =>
      have : (fun z : Vec n × Vec n => Mfn (N + 1) (μ_X z.2)) =
          fun z => max (Mfn N (μ_X z.2)) (L (N + 1) (μ_X z.2)) := funext fun z => hMfn_succ N (μ_X z.2)
      rw [this]; exact ih.sup (hL_int_μ (N + 1))
  -- Core finite-max integral bound: `∫ z, Mfn N (μ_X z.2) ∂π ≤ diffEntropy f`.
  have hMfn_bound : ∀ N : ℕ, (∫ z : Vec n × Vec n, Mfn N (μ_X z.2) ∂π) ≤ diffEntropy f := by
    intro N
    -- Partition `Vec n` by the smallest `k ≤ N` attaining `Mfn N (μ_X y)`.
    let B : ℕ → Set (Vec n) := fun k =>
      {y : Vec n | Mfn N (μ_X y) = L k (μ_X y) ∧ ∀ j < k, L j (μ_X y) < Mfn N (μ_X y)}
    have hB_meas : ∀ k, MeasurableSet (B k) := fun k => by
      have h1 : MeasurableSet {y : Vec n | Mfn N (μ_X y) = L k (μ_X y)} :=
        measurableSet_eq_fun ((hMfn_meas N).comp hμ.measurable) ((hL_meas k).comp hμ.measurable)
      have h2 : MeasurableSet {y : Vec n | ∀ j < k, L j (μ_X y) < Mfn N (μ_X y)} := by
        have heq : {y : Vec n | ∀ j < k, L j (μ_X y) < Mfn N (μ_X y)} =
            ⋂ j ∈ Finset.range k, {y : Vec n | L j (μ_X y) < Mfn N (μ_X y)} := by
          ext y; simp [Finset.mem_range]
        rw [heq]
        exact Finset.measurableSet_biInter (Finset.range k) fun j _ =>
          measurableSet_lt ((hL_meas j).comp hμ.measurable) ((hMfn_meas N).comp hμ.measurable)
      exact h1.inter h2
    have hB_disj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) B := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (lt_irrefl _ (hy₁.1 ▸ hy₂.2 k₁ hlt))
      · exact (lt_irrefl _ (hy₂.1 ▸ hy₁.2 k₂ hgt))
    have hB_cover : (⋃ k ∈ Finset.range (N + 1), B k) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_univ, iff_true]
      have hex : ∃ k, k < N + 1 ∧ Mfn N (μ_X y) = L k (μ_X y) := by
        obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k => L k (μ_X y))
        exact ⟨k, Finset.mem_range.mp hk, hkeq⟩
      classical
      let kmin := Nat.find hex
      have hkmin := Nat.find_spec hex
      refine ⟨kmin, hkmin.1, hkmin.2, fun j hj => ?_⟩
      have hle : L j (μ_X y) ≤ Mfn N (μ_X y) :=
        Finset.le_sup' (fun k => L k (μ_X y)) (Finset.mem_range.mpr (lt_trans hj hkmin.1))
      refine lt_of_le_of_ne hle fun heq => ?_
      exact Nat.find_min hex hj ⟨lt_trans hj hkmin.1, heq.symm⟩
    have hpre_disj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ)
        (fun k => (Prod.snd : Vec n × Vec n → Vec n) ⁻¹' B k) :=
      fun k₁ hk₁ k₂ hk₂ hne => (hB_disj hk₁ hk₂ hne).preimage (Prod.snd : Vec n × Vec n → Vec n)
    have hpre_cover : (⋃ k ∈ Finset.range (N + 1), (Prod.snd : Vec n × Vec n → Vec n) ⁻¹' B k) = Set.univ := by
      rw [← Set.preimage_iUnion₂, hB_cover, Set.preimage_univ]
    calc (∫ z : Vec n × Vec n, Mfn N (μ_X z.2) ∂π)
        = ∫ z in (⋃ k ∈ Finset.range (N + 1), Prod.snd ⁻¹' B k), Mfn N (μ_X z.2) ∂π := by
          rw [hpre_cover, setIntegral_univ]
      _ = ∑ k ∈ Finset.range (N + 1), ∫ z in Prod.snd ⁻¹' B k, Mfn N (μ_X z.2) ∂π :=
          integral_biUnion_finset (Finset.range (N + 1))
            (fun k _ => measurable_snd (hB_meas k)) hpre_disj
            (fun k _ => (hMfn_int_μ N).integrableOn)
      _ = ∑ k ∈ Finset.range (N + 1), ∫ z in Prod.snd ⁻¹' B k, L k (μ_X z.2) ∂π := by
          refine Finset.sum_congr rfl fun k _ =>
            setIntegral_congr_fun (measurable_snd (hB_meas k)) fun z hz => hz.1
      _ = ∑ k ∈ Finset.range (N + 1), ∫ z in Prod.snd ⁻¹' B k, L k z.1 ∂π := by
          refine Finset.sum_congr rfl fun k _ => hL_cond k (B k) (hB_meas k)
      _ ≤ ∑ k ∈ Finset.range (N + 1), ∫ z in Prod.snd ⁻¹' B k, (-Real.log (f z.1)) ∂π := by
          refine Finset.sum_le_sum fun k _ =>
            setIntegral_mono_ae_restrict (hL_int_fst k).integrableOn hlog_int_π.integrableOn ?_
          filter_upwards [ae_restrict_of_ae hpos_π] with z hz
          exact hminor k z.1 hz
      _ = ∫ z in (⋃ k ∈ Finset.range (N + 1), Prod.snd ⁻¹' B k), (-Real.log (f z.1)) ∂π :=
          (integral_biUnion_finset (Finset.range (N + 1))
            (fun k _ => measurable_snd (hB_meas k)) hpre_disj
            (fun k _ => hlog_int_π.integrableOn)).symm
      _ = diffEntropy f := by rw [hpre_cover, setIntegral_univ, hlog_eq]
  -- Apply Monotone Convergence Theorem to `g_N(y) = ENNReal.ofReal (Mfn N (μ_X y) + Real.log M)`.
  let g : ℕ → Vec n → ℝ≥0∞ := fun N y => ENNReal.ofReal (Mfn N (μ_X y) + Real.log M)
  have hg_meas : ∀ N, Measurable (g N) := fun N =>
    ENNReal.measurable_ofReal.comp (((hMfn_meas N).comp hμ.measurable).add measurable_const)
  have hg_mono : Monotone g := fun N₁ N₂ hN y =>
    ENNReal.ofReal_le_ofReal (by linarith [hMfn_mono (μ_X y) hN])
  have hg_lint_le : ∀ N, (∫⁻ y, g N y ∂ν_Y) ≤ ENNReal.ofReal (diffEntropy f + Real.log M) := by
    intro N
    rw [← hπ.snd, lintegral_map (hg_meas N) measurable_snd]
    have hnn : ∀ z : Vec n × Vec n, 0 ≤ Mfn N (μ_X z.2) + Real.log M := fun z => by
      linarith [hMfn_ge0 N (μ_X z.2)]
    have hint : Integrable (fun z : Vec n × Vec n => Mfn N (μ_X z.2) + Real.log M) π :=
      (hMfn_int_μ N).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_add (hMfn_int_μ N) (integrable_const _), integral_const, probReal_univ, one_smul]
    linarith [hMfn_bound N]
  have hsup_le : (∫⁻ y, ⨆ N, g N y ∂ν_Y) ≤ ENNReal.ofReal (diffEntropy f + Real.log M) := by
    rw [lintegral_iSup hg_meas hg_mono]
    exact iSup_le hg_lint_le
  -- Identify `⨆ N, g N y` pointwise: `∞` if `f (μ_X y) = 0`, else `ofReal (-log (f (μ_X y)) + log M)`.
  have hsup_eq_top : ∀ y, f (μ_X y) = 0 → (⨆ N, g N y) = ∞ := by
    intro y hy0
    by_contra hne
    have hfin : (⨆ N, g N y) < ∞ := lt_top_iff_ne_top.mpr hne
    set t : ℝ := (⨆ N, g N y).toReal + 1
    have ht_pos : 0 < t := by linarith [ENNReal.toReal_nonneg (a := ⨆ N, g N y)]
    have hlt : f (μ_X y) < Real.exp (-(t - Real.log M)) := by
      rw [hy0]; exact Real.exp_pos _
    obtain ⟨k, hk⟩ := hsup (μ_X y) (t - Real.log M) hlt
    have hle : L k (μ_X y) ≤ Mfn k (μ_X y) :=
      Finset.le_sup' (fun j => L j (μ_X y)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hgt : t < Mfn k (μ_X y) + Real.log M := by linarith
    have h1 : (⨆ N, g N y) < g k y := by
      calc (⨆ N, g N y) = ENNReal.ofReal (⨆ N, g N y).toReal := (ENNReal.ofReal_toReal hne).symm
        _ < ENNReal.ofReal (Mfn k (μ_X y) + Real.log M) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact not_lt_of_ge (le_iSup (fun N => g N y) k) h1
  have hsup_eq_pos : ∀ y, 0 < f (μ_X y) →
      (⨆ N, g N y) = ENNReal.ofReal (-Real.log (f (μ_X y)) + Real.log M) := by
    intro y hypos
    apply le_antisymm
    · refine iSup_le fun N => ENNReal.ofReal_le_ofReal ?_
      have hle : Mfn N (μ_X y) ≤ -Real.log (f (μ_X y)) :=
        Finset.sup'_le _ _ fun k _ => hminor k (μ_X y) hypos
      linarith
    · by_contra hlt_not
      push Not at hlt_not
      have hfin : (⨆ N, g N y) ≠ ∞ := (lt_trans hlt_not ENNReal.ofReal_lt_top).ne
      have hnn : 0 ≤ -Real.log (f (μ_X y)) + Real.log M := by
        have := Real.log_le_log hypos (hMle (μ_X y)); linarith
      have ht_lt : (⨆ N, g N y).toReal < -Real.log (f (μ_X y)) + Real.log M := by
        have h1 : ENNReal.ofReal (⨆ N, g N y).toReal < ENNReal.ofReal (-Real.log (f (μ_X y)) + Real.log M) := by
          rwa [ENNReal.ofReal_toReal hfin]
        have hpos_rhs : 0 < -Real.log (f (μ_X y)) + Real.log M := by
          by_contra hle; push Not at hle
          have h0 : -Real.log (f (μ_X y)) + Real.log M = 0 := le_antisymm hle hnn
          rw [h0, ENNReal.ofReal_zero] at h1; exact not_lt_bot h1
        exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mp h1
      have hlt : f (μ_X y) < Real.exp (-((⨆ N, g N y).toReal - Real.log M)) := by
        have := Real.exp_lt_exp.mpr (show -(-Real.log (f (μ_X y))) < -((⨆ N, g N y).toReal - Real.log M) by linarith)
        rwa [neg_neg, Real.exp_log hypos] at this
      obtain ⟨k, hk⟩ := hsup (μ_X y) ((⨆ N, g N y).toReal - Real.log M) hlt
      have hle : L k (μ_X y) ≤ Mfn k (μ_X y) :=
        Finset.le_sup' (fun j => L j (μ_X y)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have h1 : (⨆ N, g N y) < g k y := by
        calc (⨆ N, g N y) = ENNReal.ofReal (⨆ N, g N y).toReal := (ENNReal.ofReal_toReal hfin).symm
          _ < ENNReal.ofReal (Mfn k (μ_X y) + Real.log M) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := ⨆ N, g N y)])).mpr (by linarith)
      exact not_lt_of_ge (le_iSup (fun N => g N y) k) h1
  -- Deduce `0 < f (μ_X y)` a.e. from finiteness of `∫⁻ y, ⨆ N, g N y ∂ν_Y`.
  have hlt_top : (∫⁻ y, ⨆ N, g N y ∂ν_Y) < ∞ := lt_of_le_of_lt hsup_le ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ y ∂ν_Y, (⨆ N, g N y) ≠ ∞ := ae_lt_top (Measurable.iSup hg_meas) hlt_top.ne |>.mono fun _ h => h.ne
  have hpos_ν : ∀ᵐ y ∂ν_Y, 0 < f (μ_X y) := by
    filter_upwards [hae_fin] with y hy
    rcases (hf.nonneg (μ_X y)).eq_or_lt with h0 | hpos
    · exact absurd (hsup_eq_top y h0.symm) hy
    · exact hpos
  -- Deduce integrability and integral bound of `-log (f (μ_X y))`.
  have hshift_meas : Measurable (fun y : Vec n => -Real.log (f (μ_X y)) + Real.log M) :=
    ((hf.upper.measurable.comp hμ.measurable).log.neg).add measurable_const
  have hshift_nn : ∀ᵐ y ∂ν_Y, 0 ≤ -Real.log (f (μ_X y)) + Real.log M := by
    filter_upwards [hpos_ν] with y hy
    have := Real.log_le_log hy (hMle (μ_X y))
    linarith
  have hshift_lint : (∫⁻ y, ENNReal.ofReal (-Real.log (f (μ_X y)) + Real.log M) ∂ν_Y) ≤
      ENNReal.ofReal (diffEntropy f + Real.log M) := by
    calc (∫⁻ y, ENNReal.ofReal (-Real.log (f (μ_X y)) + Real.log M) ∂ν_Y)
        = ∫⁻ y, (⨆ N, g N y) ∂ν_Y := lintegral_congr_ae (hpos_ν.mono fun y hy => (hsup_eq_pos y hy).symm)
      _ ≤ ENNReal.ofReal (diffEntropy f + Real.log M) := hsup_le
  have hshift_int : Integrable (fun y : Vec n => -Real.log (f (μ_X y)) + Real.log M) ν_Y := by
    refine ⟨hshift_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ y, ‖-Real.log (f (μ_X y)) + Real.log M‖ₑ ∂ν_Y) =
        ∫⁻ y, ENNReal.ofReal (-Real.log (f (μ_X y)) + Real.log M) ∂ν_Y := by
      refine lintegral_congr_ae (hshift_nn.mono fun y hy => ?_)
      exact Real.eNorm_eq_ofReal hy
    rw [heq]
    exact lt_of_le_of_lt hshift_lint ENNReal.ofReal_lt_top
  have hlog_int : Integrable (fun y : Vec n => -Real.log (f (μ_X y))) ν_Y := by
    refine (hshift_int.sub (integrable_const (Real.log M))).congr (.of_forall fun y => ?_)
    simp
  have hlog_le : (∫ y : Vec n, -Real.log (f (μ_X y)) ∂ν_Y) ≤ diffEntropy f := by
    have h1 : ENNReal.ofReal (∫ y, (-Real.log (f (μ_X y)) + Real.log M) ∂ν_Y) ≤
        ENNReal.ofReal (diffEntropy f + Real.log M) := by
      rw [ofReal_integral_eq_lintegral_ofReal hshift_int hshift_nn]
      exact hshift_lint
    have h2 : (∫ y, (-Real.log (f (μ_X y)) + Real.log M) ∂ν_Y) ≤ diffEntropy f + Real.log M := by
      by_cases hnn' : 0 ≤ diffEntropy f + Real.log M
      · exact (ENNReal.ofReal_le_ofReal_iff hnn').mp h1
      · have hzero : ENNReal.ofReal (diffEntropy f + Real.log M) = 0 :=
          ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hnn')
        rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
        have hpos_int : 0 ≤ ∫ y, (-Real.log (f (μ_X y)) + Real.log M) ∂ν_Y :=
          integral_nonneg_of_ae hshift_nn
        -- Actually `diffEntropy f + Real.log M ≥ 0` since `f x ≤ M`!
        have hM_ent : 0 ≤ diffEntropy f + Real.log M := by
          have hle := hMfn_bound 0
          have h0 : (∫ z : Vec n × Vec n, Mfn 0 (μ_X z.2) ∂π) = -Real.log M := by
            have : (fun z : Vec n × Vec n => Mfn 0 (μ_X z.2)) = fun _ => -Real.log M := by
              funext z
              simp [Mfn, L, ha0, hb0, dot]
            rw [this, integral_const, probReal_univ, one_smul]
          linarith
        exact absurd hM_ent hnn'
    rw [integral_add hlog_int (integrable_const _), integral_const, probReal_univ, one_smul] at h2
    linarith
  exact ⟨hpos_ν, hlog_int, hlog_le⟩

/-- **Core transport-envelope comparison lemma `(8.5)` (unconditioned version)**:
For any log-concave density `f`, coupling `π` of `f` and `ν_Y`, measurable bounded envelope `Q ≥ 0`
with `0 < ∫ Q`, and `π`-integrable cost `ψ` satisfying `f(X) exp(-ψ(X, Y)) ≤ Q(Y)` `π`-a.e.,
`h(Y) ≤ h(X) + log ∫ Q + E_π[ψ]`. -/
theorem transport_test_bound_uncond {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {Q : Vec n → ℝ} (hQm : Measurable Q) (hQnn : ∀ y, 0 ≤ Q y)
    (hQbdd : ∃ M_Q, ∀ y, Q y ≤ M_Q) (hQpos : 0 < ∫ y, Q y)
    {ψ : Vec n × Vec n → ℝ} (hψ_int : Integrable ψ π)
    (hpoint : ∀ᵐ z ∂π, f z.1 * Real.exp (-ψ z) ≤ Q z.2) :
    extEntropy ν_Y ≤
      ((diffEntropy f + Real.log (∫ y, Q y) + ∫ z, ψ z ∂π : ℝ) : EReal) := by
  have : IsProbabilityMeasure π := hπ.prob
  have : IsProbabilityMeasure ν_Y :=
    ⟨by rw [← hπ.snd, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨M_Q, hMQ⟩ := hQbdd
  obtain ⟨hpos_π, hlog_int_π, hlog_eq, _, _⟩ := coupling_fst_props hf hπ
  have hQpos_π : ∀ᵐ z ∂π, 0 < Q z.2 := by
    filter_upwards [hpos_π, hpoint] with z hfx hle
    exact lt_of_lt_of_le (mul_pos hfx (Real.exp_pos _)) hle
  have hQpos_ν : ∀ᵐ y ∂ν_Y, 0 < Q y := by
    have hs : MeasurableSet {y : Vec n | 0 < Q y} := measurableSet_lt measurable_const hQm
    have h0 : π (Prod.snd ⁻¹' {y : Vec n | 0 < Q y}ᶜ) = 0 := hQpos_π
    rw [← Measure.map_apply measurable_snd hs.compl, hπ.snd] at h0
    exact h0
  have hMQ_pos : 0 < M_Q := by
    obtain ⟨y, hy⟩ := hQpos_ν.exists
    exact lt_of_lt_of_le hy (hMQ y)
  have hlogQ_lb : ∀ᵐ z ∂π, Real.log (f z.1) - ψ z ≤ Real.log (Q z.2) := by
    filter_upwards [hpos_π, hpoint] with z hfx hle
    have h1 := Real.log_le_log (mul_pos hfx (Real.exp_pos _)) hle
    rw [Real.log_mul hfx.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have hlogQ_ub : ∀ᵐ z ∂π, Real.log (Q z.2) ≤ Real.log M_Q := by
    filter_upwards [hQpos_π] with z hz
    exact Real.log_le_log hz (hMQ z.2)
  have hlogQ_int_π : Integrable (fun z : Vec n × Vec n => Real.log (Q z.2)) π := by
    have hdom : Integrable (fun z : Vec n × Vec n => |Real.log (f z.1) - ψ z| + |Real.log M_Q|) π :=
      ((hlog_int_π.neg.congr (.of_forall fun z => by simp)).sub hψ_int).abs.add (integrable_const _)
    refine hdom.mono' (hQm.log.comp measurable_snd).aestronglyMeasurable ?_
    filter_upwards [hlogQ_lb, hlogQ_ub] with z hlb hub
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (f z.1) - ψ z), abs_nonneg (Real.log M_Q)]
    · linarith [le_abs_self (Real.log M_Q), abs_nonneg (Real.log (f z.1) - ψ z)]
  have hlogQ_int_ν : Integrable (fun y : Vec n => Real.log (Q y)) ν_Y := by
    rw [← hπ.snd]
    exact (integrable_map_measure (hQm.log.aestronglyMeasurable) measurable_snd.aemeasurable).mpr hlogQ_int_π
  have hcomp := LogConcaveEntropy278.relDiffEntropy_le_log_mass_sub_integral (μ := volume) (P := ν_Y)
    hQpos (.of_forall hQnn) hQpos_ν hlogQ_int_ν
  refine hcomp.trans ?_
  rw [EReal.coe_le_coe_iff]
  have hlogQ_eq : (∫ y, Real.log (Q y) ∂ν_Y) = ∫ z, Real.log (Q z.2) ∂π := by
    rw [← hπ.snd, integral_map measurable_snd.aemeasurable hQm.log.aestronglyMeasurable]
  rw [hlogQ_eq]
  have hneg_lb : (∫ z, (Real.log (f z.1) - ψ z) ∂π) ≤ ∫ z, Real.log (Q z.2) ∂π :=
    integral_mono_ae ((hlog_int_π.neg.congr (.of_forall fun z => by simp)).sub hψ_int) hlogQ_int_π hlogQ_lb
  rw [integral_sub (hlog_int_π.neg.congr (.of_forall fun z => by simp)) hψ_int] at hneg_lb
  have hf_eq : (∫ z, Real.log (f z.1) ∂π) = -diffEntropy f := by
    rw [← hlog_eq, ← integral_neg]
    congr 1; funext z; simp
  linarith

/-- **Core transport-envelope comparison lemma `(8.5)` (conditioned version, `δ = Y - E[X|Y]`)**:
For any log-concave density `f`, coupling `π` of `f` and `ν_Y`, conditional mean `μ_X = E[X|Y]`,
measurable bounded envelope `Q ≥ 0` with `0 < ∫ Q`, and `π`-integrable cost `ψ` satisfying
`f(μ_X(Y)) exp(-ψ(X, Y)) ≤ Q(Y)` `π`-a.e., `h(Y) ≤ h(X) + log ∫ Q + E_π[ψ]`. -/
theorem transport_test_bound {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X)
    {Q : Vec n → ℝ} (hQm : Measurable Q) (hQnn : ∀ y, 0 ≤ Q y)
    (hQbdd : ∃ M_Q, ∀ y, Q y ≤ M_Q) (hQpos : 0 < ∫ y, Q y)
    {ψ : Vec n × Vec n → ℝ} (hψ_int : Integrable ψ π)
    (hpoint : ∀ᵐ z ∂π, f (μ_X z.2) * Real.exp (-ψ z) ≤ Q z.2) :
    extEntropy ν_Y ≤
      ((diffEntropy f + Real.log (∫ y, Q y) + ∫ z, ψ z ∂π : ℝ) : EReal) := by
  have : IsProbabilityMeasure π := hπ.prob
  have : IsProbabilityMeasure ν_Y :=
    ⟨by rw [← hπ.snd, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨M_Q, hMQ⟩ := hQbdd
  obtain ⟨hpos_ν, hlogμ_int_ν, hlogμ_le⟩ := condMean_jensen_neg_log hf hπ hμ
  have hpos_π : ∀ᵐ z ∂π, 0 < f (μ_X z.2) := by
    have hs : MeasurableSet {y : Vec n | 0 < f (μ_X y)} :=
      measurableSet_lt measurable_const (hf.upper.measurable.comp hμ.measurable)
    have h0 : ν_Y {y : Vec n | 0 < f (μ_X y)}ᶜ = 0 := hpos_ν
    rw [← hπ.snd, Measure.map_apply measurable_snd hs.compl] at h0
    exact h0
  have hQpos_π : ∀ᵐ z ∂π, 0 < Q z.2 := by
    filter_upwards [hpos_π, hpoint] with z hfx hle
    exact lt_of_lt_of_le (mul_pos hfx (Real.exp_pos _)) hle
  have hQpos_ν : ∀ᵐ y ∂ν_Y, 0 < Q y := by
    have hs : MeasurableSet {y : Vec n | 0 < Q y} := measurableSet_lt measurable_const hQm
    have h0 : π (Prod.snd ⁻¹' {y : Vec n | 0 < Q y}ᶜ) = 0 := hQpos_π
    rw [← Measure.map_apply measurable_snd hs.compl, hπ.snd] at h0
    exact h0
  have hlogμ_int_π : Integrable (fun z : Vec n × Vec n => Real.log (f (μ_X z.2))) π := by
    have h1 : Integrable (fun y : Vec n => Real.log (f (μ_X y))) (π.map Prod.snd) := by
      rw [hπ.snd]
      exact hlogμ_int_ν.neg.congr (.of_forall fun y => by simp)
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).mp h1
  have hlogQ_lb : ∀ᵐ z ∂π, Real.log (f (μ_X z.2)) - ψ z ≤ Real.log (Q z.2) := by
    filter_upwards [hpos_π, hpoint] with z hfx hle
    have h1 := Real.log_le_log (mul_pos hfx (Real.exp_pos _)) hle
    rw [Real.log_mul hfx.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have hlogQ_ub : ∀ᵐ z ∂π, Real.log (Q z.2) ≤ Real.log M_Q := by
    filter_upwards [hQpos_π] with z hz
    exact Real.log_le_log hz (hMQ z.2)
  have hlogQ_int_π : Integrable (fun z : Vec n × Vec n => Real.log (Q z.2)) π := by
    have hdom : Integrable (fun z : Vec n × Vec n => |Real.log (f (μ_X z.2)) - ψ z| + |Real.log M_Q|) π :=
      (hlogμ_int_π.sub hψ_int).abs.add (integrable_const _)
    refine hdom.mono' (hQm.log.comp measurable_snd).aestronglyMeasurable ?_
    filter_upwards [hlogQ_lb, hlogQ_ub] with z hlb hub
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (f (μ_X z.2)) - ψ z), abs_nonneg (Real.log M_Q)]
    · linarith [le_abs_self (Real.log M_Q), abs_nonneg (Real.log (f (μ_X z.2)) - ψ z)]
  have hlogQ_int_ν : Integrable (fun y : Vec n => Real.log (Q y)) ν_Y := by
    rw [← hπ.snd]
    exact (integrable_map_measure hQm.log.aestronglyMeasurable measurable_snd.aemeasurable).mpr hlogQ_int_π
  have hcomp := LogConcaveEntropy278.relDiffEntropy_le_log_mass_sub_integral (μ := volume) (P := ν_Y)
    hQpos (.of_forall hQnn) hQpos_ν hlogQ_int_ν
  refine hcomp.trans ?_
  rw [EReal.coe_le_coe_iff]
  have hlogQ_eq : (∫ y, Real.log (Q y) ∂ν_Y) = ∫ z, Real.log (Q z.2) ∂π := by
    rw [← hπ.snd, integral_map measurable_snd.aemeasurable hQm.log.aestronglyMeasurable]
  rw [hlogQ_eq]
  have hneg_lb : (∫ z, (Real.log (f (μ_X z.2)) - ψ z) ∂π) ≤ ∫ z, Real.log (Q z.2) ∂π :=
    integral_mono_ae (hlogμ_int_π.sub hψ_int) hlogQ_int_π hlogQ_lb
  rw [integral_sub hlogμ_int_π hψ_int] at hneg_lb
  have hlogμ_eq : (∫ z, Real.log (f (μ_X z.2)) ∂π) = -(∫ y, -Real.log (f (μ_X y)) ∂ν_Y) := by
    have hmeas : AEStronglyMeasurable (fun y : Vec n => Real.log (f (μ_X y))) (π.map Prod.snd) :=
      ((hf.upper.measurable.comp hμ.measurable).log).aestronglyMeasurable
    have h1 := integral_map measurable_snd.aemeasurable hmeas
    rw [hπ.snd] at h1
    rw [← h1, ← integral_neg]
    congr 1; funext y; simp
  linarith

end TransportTestBound

/-! ## Section 2: Second-Moment Bound `(8.3)` from `lem_6_1` -/

section SecondMomentBound

/-- A positive definite matrix `A` has a positive lower bound on its quadratic form. -/
private lemma posDef_quadForm_lower {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Vec n, c * euclidNormSq v ≤ quadForm A v := by
  let S : Set (Vec n) := {v | euclidNormSq v = 1}
  have hS_ne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hn⟩ 1, ?_⟩
    simp only [S, Set.mem_ofPred_eq, euclidNormSq]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcont_sq : Continuous (euclidNormSq (n := n)) := by unfold euclidNormSq; fun_prop
  have hS_closed : IsClosed S := isClosed_eq hcont_sq continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    have h1 : (v i) ^ 2 ≤ 1 := by
      calc (v i) ^ 2 ≤ euclidNormSq v := Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        _ = 1 := hv
    nlinarith [sq_abs (v i), abs_nonneg (v i)]
  have hS_comp : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  have hcont_q : Continuous (fun v : Vec n => quadForm A v) := by
    unfold quadForm dot Matrix.mulVec dotProduct; fun_prop
  obtain ⟨v₀, hv₀S, hv₀min⟩ := hS_comp.exists_isMinOn hS_ne hcont_q.continuousOn
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; simp [S, euclidNormSq, h0] at hv₀S
  have hc_pos : 0 < quadForm A v₀ := by
    have := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv₀_ne
    simpa only [quadForm, dot, star_trivial, dotProduct] using this
  refine ⟨quadForm A v₀, hc_pos, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, euclidNormSq, quadForm, dot]
  · have hnv_pos : 0 < euclidNorm v := by
      apply Real.sqrt_pos.mpr
      have hex : ∃ i, v i ≠ 0 := by
        by_contra h; push Not at h; exact hv (funext h)
      obtain ⟨i, hi⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    let u : Vec n := (euclidNorm v)⁻¹ • v
    have huS : u ∈ S := by
      simp only [S, Set.mem_ofPred_eq, euclidNormSq, u, Pi.smul_apply, smul_eq_mul, mul_pow,
        ← Finset.mul_sum]
      change (euclidNorm v)⁻¹ ^ 2 * euclidNormSq v = 1
      rw [← euclidNorm_sq v, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnv_pos.ne')]
    have hmin : quadForm A v₀ ≤ quadForm A u := hv₀min huS
    have hq_scale : quadForm A u = (euclidNorm v)⁻¹ ^ 2 * quadForm A v := by
      simp only [quadForm, u, Matrix.mulVec_smul, dot_smul_left, dot_smul_right]; ring
    rw [hq_scale] at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin (euclidNormSq_nonneg v)
    rw [← euclidNorm_sq v] at hmul
    have hsimp : euclidNorm v ^ 2 * ((euclidNorm v)⁻¹ ^ 2 * quadForm A v) = quadForm A v := by
      rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hnv_pos.ne'), one_mul]
    rw [hsimp, euclidNorm_sq v, mul_comm] at hmul
    exact hmul

/-- General upper semicontinuity of supremum-convolution `y ↦ ⨆ x, f x * w (y - x)`
when `f` is a log-concave density and `w : Vec n → ℝ` is upper semicontinuous, bounded in `[0, 1]`,
and vanishes at infinity (`∀ ε > 0, ∃ R, ∀ z, R < ‖z‖ → w z < ε`). -/
theorem supConv_upperSemicontinuous {n : ℕ} {f w : Vec n → ℝ}
    (hf : LogConcaveDensity f) (hw_nn : ∀ z, 0 ≤ w z) (hw_le1 : ∀ z, w z ≤ 1)
    (hw_usc : UpperSemicontinuous w)
    (hw_vanish : ∀ ε > 0, ∃ R : ℝ, ∀ z : Vec n, R < ‖z‖ → w z < ε) :
    UpperSemicontinuous (fun y : Vec n => ⨆ x : Vec n, f x * w (y - x)) := by
  obtain ⟨z₀, hz₀_pos, hMle⟩ := hf.mode
  set M : ℝ := f z₀
  have hM : 0 < M := hz₀_pos
  have hbdd : ∀ y : Vec n, BddAbove (Set.range fun x : Vec n => f x * w (y - x)) := fun y =>
    ⟨M, Set.forall_mem_range.mpr fun x =>
      (mul_le_of_le_one_right (hf.nonneg x) (hw_le1 _)).trans (hMle x)⟩
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro t
  change IsClosed {y : Vec n | t ≤ ⨆ x : Vec n, f x * w (y - x)}
  by_cases ht : t ≤ 0
  · have huniv : {y : Vec n | t ≤ ⨆ x : Vec n, f x * w (y - x)} = Set.univ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ht.trans ((mul_nonneg (hf.nonneg 0) (hw_nn _)).trans (le_ciSup (hbdd y) 0))
    rw [huniv]; exact isClosed_univ
  · push Not at ht
    have hK_comp : IsCompact {x : Vec n | t / 2 ≤ f x} :=
      LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave (half_pos ht)
    obtain ⟨R₁, hR₁⟩ := hK_comp.isBounded.exists_norm_le
    obtain ⟨R₂, hR₂⟩ := hw_vanish (t / (2 * M)) (by positivity)
    -- Joint function `(y, x) ↦ f x * w (y - x)` is upper semicontinuous (since `f, w ≥ 0`).
    have hprod_usc : UpperSemicontinuous (fun p : Vec n × Vec n => f p.2 * w (p.1 - p.2)) := by
      intro ⟨y, x⟩ c hc
      have h1 : UpperSemicontinuous (fun p : Vec n × Vec n => f p.2) :=
        fun p d hd => continuous_snd.continuousAt.eventually (hf.upper p.2 d hd)
      have h2 : UpperSemicontinuous (fun p : Vec n × Vec n => w (p.1 - p.2)) :=
        fun p d hd => (continuous_fst.sub continuous_snd).continuousAt.eventually (hw_usc (p.1 - p.2) d hd)
      -- Split into `f x * w (y - x) = 0` vs `> 0` (or pick `a > f x, b > w (y-x)` with `a * b < c`).
      obtain ⟨δ, hδ, hlt⟩ : ∃ δ > 0, (f x + δ) * (w (y - x) + δ) < c := by
        have hcont : ContinuousAt (fun d : ℝ => (f x + d) * (w (y - x) + d)) 0 := by fun_prop
        have h0 : (f x + 0) * (w (y - x) + 0) < c := by simpa using hc
        obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds h0))
        refine ⟨r / 2, half_pos hr, hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)⟩
      filter_upwards [h1 (y, x) (f x + δ) (by linarith), h2 (y, x) (w (y - x) + δ) (by linarith)] with p hp1 hp2
      calc f p.2 * w (p.1 - p.2)
          ≤ (f x + δ) * (w (y - x) + δ) :=
            mul_le_mul hp1.le hp2.le (hw_nn _) (by linarith [hf.nonneg x])
        _ < c := hlt
    let S : Set (Vec n × Vec n) := {p | t ≤ f p.2 * w (p.1 - p.2)}
    have hS_closed : IsClosed S := hprod_usc.isClosed_preimage t
    have hS_bdd : Bornology.IsBounded S := by
      refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨max R₁ 0 + max R₂ 0 + max R₁ 0, fun ⟨y, x⟩ hmem => ?_⟩
      have hmem' : t ≤ f x * w (y - x) := hmem
      have hfx : t / 2 ≤ f x := by
        have h1 : t ≤ f x * 1 := hmem'.trans (mul_le_mul_of_nonneg_left (hw_le1 _) (hf.nonneg x))
        linarith
      have hx_norm : ‖x‖ ≤ max R₁ 0 := (hR₁ x hfx).trans (le_max_left _ _)
      have hdiff_norm : ‖y - x‖ ≤ max R₂ 0 := by
        by_contra hgt
        push Not at hgt
        have hw_lt : w (y - x) < t / (2 * M) := hR₂ (y - x) (lt_of_le_of_lt (le_max_left _ _) hgt)
        have h1 : f x * w (y - x) ≤ M * w (y - x) := mul_le_mul_of_nonneg_right (hMle x) (hw_nn _)
        have h2 : M * w (y - x) < M * (t / (2 * M)) := mul_lt_mul_of_pos_left hw_lt hM
        have h3 : M * (t / (2 * M)) = t / 2 := by field_simp [hM.ne']
        linarith [hmem']
      have hy_norm : ‖y‖ ≤ max R₁ 0 + max R₂ 0 := by
        have := norm_add_le (y - x) x
        rw [sub_add_cancel] at this
        linarith
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (by linarith [le_max_right R₁ 0]) (by linarith [le_max_right R₁ 0, le_max_right R₂ 0])
    have hS_comp : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
    have hEq : {y : Vec n | t ≤ ⨆ x : Vec n, f x * w (y - x)} = Prod.fst '' S := by
      ext y
      constructor
      · intro hy
        have hslice_ne : {x : Vec n | t / 2 ≤ f x}.Nonempty := by
          obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (lt_of_lt_of_le (half_lt_self ht) hy)
          exact ⟨x, hx.le.trans (mul_le_of_le_one_right (hf.nonneg x) (hw_le1 _))⟩
        have hu_y : UpperSemicontinuous (fun x : Vec n => f x * w (y - x)) :=
          fun x c hc => (continuous_const.prodMk continuous_id).continuousAt.eventually (hprod_usc (y, x) c hc)
        obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := UpperSemicontinuousOn.exists_isMaxOn hslice_ne hK_comp
          (hu_y.upperSemicontinuousOn _)
        have hmax_all : ∀ x : Vec n, f x * w (y - x) ≤ max (f x₀ * w (y - x₀)) (t / 2) := fun x => by
          rcases le_total (t / 2) (f x) with hx | hx
          · exact (hx₀_max hx).trans (le_max_left _ _)
          · exact ((mul_le_of_le_one_right (hf.nonneg x) (hw_le1 _)).trans hx).trans (le_max_right _ _)
        have hsup_le : (⨆ x : Vec n, f x * w (y - x)) ≤ max (f x₀ * w (y - x₀)) (t / 2) :=
          ciSup_le hmax_all
        have ht_le : t ≤ max (f x₀ * w (y - x₀)) (t / 2) := hy.trans hsup_le
        have hfx₀ : t ≤ f x₀ * w (y - x₀) := by
          rcases le_max_iff.mp ht_le with h | h
          · exact h
          · linarith
        exact ⟨(y, x₀), hfx₀, rfl⟩
      · rintro ⟨⟨y', x⟩, hx, rfl⟩
        exact hx.trans (le_ciSup (hbdd y') x)
    rw [hEq]
    exact (hS_comp.image continuous_fst).isClosed

/-- Properties of the Gaussian envelope `envelopeQ f Γ` for `Γ.PosDef`:
measurability, nonnegativity, upper bound by mode, pointwise domination of `f`,
integrability, and positivity of its integral. -/
private lemma envelopeQ_props {n : ℕ} (hn : 1 ≤ n) {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    Measurable (envelopeQ f Γ) ∧
    (∀ y, 0 ≤ envelopeQ f Γ y) ∧
    (∃ M, ∀ y, envelopeQ f Γ y ≤ M) ∧
    (∀ y, f y ≤ envelopeQ f Γ y) ∧
    Integrable (envelopeQ f Γ) volume ∧
    0 < ∫ y, envelopeQ f Γ y := by
  have hΓinv : Γ⁻¹.PosDef := hΓ.inv
  obtain ⟨c_Γ, hc_Γ, hq_lb⟩ := posDef_quadForm_lower hn hΓinv
  obtain ⟨z₀, hz₀_pos, hMle⟩ := hf.mode
  let w : Vec n → ℝ := fun z => Real.exp (-(quadForm Γ⁻¹ z) / 4)
  have hw_nn : ∀ z, 0 ≤ w z := fun z => (Real.exp_pos _).le
  have hw_le1 : ∀ z, w z ≤ 1 := fun z => by
    apply Real.exp_le_one_iff.mpr
    have hq0 : 0 ≤ quadForm Γ⁻¹ z := (mul_nonneg hc_Γ.le (euclidNormSq_nonneg z)).trans (hq_lb z)
    linarith
  have hw_cont : Continuous w := by
    unfold w quadForm dot Matrix.mulVec dotProduct; fun_prop
  have hnorm_sq_le : ∀ z : Vec n, ‖z‖ ^ 2 ≤ euclidNormSq z := fun z => by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i : Fin n => ‖z i‖)
    have hpi : ‖z‖ = ‖z i‖ := by
      rw [Pi.norm_def]
      have : (Finset.univ.sup fun j : Fin n => ‖z j‖₊) = ‖z i‖₊ := by
        apply le_antisymm
        · refine Finset.sup_le fun j _ => ?_
          have hle : ‖z j‖ ≤ ‖z i‖ := hi ▸ Finset.le_sup' (fun j => ‖z j‖) (Finset.mem_univ j)
          exact_mod_cast hle
        · exact Finset.le_sup (f := fun j : Fin n => ‖z j‖₊) (Finset.mem_univ i)
      rw [this]; rfl
    rw [hpi, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hw_vanish : ∀ ε > 0, ∃ R : ℝ, ∀ z : Vec n, R < ‖z‖ → w z < ε := fun ε hε => by
    refine ⟨Real.sqrt (max 0 (4 * (|Real.log ε| + 1) / c_Γ)), fun z hz => ?_⟩
    have hsq : max 0 (4 * (|Real.log ε| + 1) / c_Γ) < ‖z‖ ^ 2 := by
      have h1 := Real.sq_sqrt (le_max_left 0 (4 * (|Real.log ε| + 1) / c_Γ))
      nlinarith [Real.sqrt_nonneg (max 0 (4 * (|Real.log ε| + 1) / c_Γ))]
    have hq : 4 * (|Real.log ε| + 1) < quadForm Γ⁻¹ z := by
      have h1 : 4 * (|Real.log ε| + 1) / c_Γ < euclidNormSq z :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hsq (hnorm_sq_le z))
      have h2 := mul_lt_mul_of_pos_left h1 hc_Γ
      rw [mul_div_cancel₀ _ hc_Γ.ne'] at h2
      exact lt_of_lt_of_le h2 (hq_lb z)
    have hexp_lt : -(quadForm Γ⁻¹ z) / 4 < Real.log ε := by
      linarith [neg_abs_le (Real.log ε)]
    calc w z = Real.exp (-(quadForm Γ⁻¹ z) / 4) := rfl
      _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr hexp_lt
      _ = ε := Real.exp_log hε
  have hQ_usc : UpperSemicontinuous (envelopeQ f Γ) :=
    supConv_upperSemicontinuous hf hw_nn hw_le1 hw_cont.upperSemicontinuous hw_vanish
  have hQ_meas : Measurable (envelopeQ f Γ) := hQ_usc.measurable
  have hbdd : ∀ y, BddAbove (Set.range fun x : Vec n => f x * w (y - x)) := fun y =>
    ⟨f z₀, Set.forall_mem_range.mpr fun x =>
      (mul_le_of_le_one_right (hf.nonneg x) (hw_le1 _)).trans (hMle x)⟩
  have hQ_nn : ∀ y, 0 ≤ envelopeQ f Γ y := fun y =>
    (mul_nonneg (hf.nonneg y) (hw_nn _)).trans (le_ciSup (hbdd y) y)
  have hQ_leM : ∀ y, envelopeQ f Γ y ≤ f z₀ := fun y =>
    ciSup_le fun x => (mul_le_of_le_one_right (hf.nonneg x) (hw_le1 _)).trans (hMle x)
  have hf_leQ : ∀ y, f y ≤ envelopeQ f Γ y := fun y => by
    have h0 : f y * w (y - y) = f y := by
      simp [w, sub_self, quadForm, dot]
    rw [← h0]
    exact le_ciSup (hbdd y) y
  -- Integrability via exponential decay of `f` and Gaussian decay of `w`.
  have hQ_int : Integrable (envelopeQ f Γ) volume := by
    obtain ⟨A, c, hA, hc, hdec⟩ := hf.exp_decay
    -- `c_Γ * ‖z‖^2 / 4 ≥ c * ‖z‖ - c^2 / c_Γ` for all `z`.
    have hw_dec : ∀ z : Vec n, w z ≤ Real.exp (c ^ 2 / c_Γ) * Real.exp (-c * ‖z‖) := fun z => by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hq : c_Γ * ‖z‖ ^ 2 ≤ quadForm Γ⁻¹ z :=
        (mul_le_mul_of_nonneg_left (hnorm_sq_le z) hc_Γ.le).trans (hq_lb z)
      have hquad : c * ‖z‖ ≤ c_Γ * ‖z‖ ^ 2 / 4 + c ^ 2 / c_Γ := by
        have h4 : 0 ≤ (c_Γ * ‖z‖ - 2 * c) ^ 2 := sq_nonneg _
        have hmul : 4 * c_Γ * (c * ‖z‖) ≤ 4 * c_Γ * (c_Γ * ‖z‖ ^ 2 / 4 + c ^ 2 / c_Γ) := by
          have hr : 4 * c_Γ * (c_Γ * ‖z‖ ^ 2 / 4 + c ^ 2 / c_Γ) = c_Γ ^ 2 * ‖z‖ ^ 2 + 4 * c ^ 2 := by
            field_simp [hc_Γ.ne']
          rw [hr]; nlinarith
        exact le_of_mul_le_mul_left hmul (by positivity)
      linarith
    have hQ_dec : ∀ y : Vec n, envelopeQ f Γ y ≤
        (A * Real.exp (c ^ 2 / c_Γ)) * ∏ i : Fin n, Real.exp (-(c / (n : ℝ)) * |y i|) := by
      intro y
      refine ciSup_le fun x => ?_
      have h1 := hdec x
      have h2 := hw_dec (y - x)
      have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        simpa only [add_sub_cancel] using norm_add_le x (y - x)
      have hsum_le : (∑ i : Fin n, |y i|) ≤ (n : ℝ) * ‖y‖ := by
        calc (∑ i : Fin n, |y i|)
            ≤ ∑ _i : Fin n, ‖y‖ := Finset.sum_le_sum fun i _ => by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
          _ = (n : ℝ) * ‖y‖ := by simp
      have hexp_le : Real.exp (-c * ‖x‖) * Real.exp (-c * ‖y - x‖) ≤
          ∏ i : Fin n, Real.exp (-(c / (n : ℝ)) * |y i|) := by
        rw [← Real.exp_add, ← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hdiv : (∑ i : Fin n, |y i|) / (n : ℝ) ≤ ‖y‖ :=
          (div_le_iff₀ hn_pos).mpr (by linarith)
        have hmul := mul_le_mul_of_nonneg_left (hdiv.trans htri) hc.le
        have heq : -(c / (n : ℝ)) * ∑ i : Fin n, |y i| =
            -(c * ((∑ i : Fin n, |y i|) / (n : ℝ))) := by ring
        linarith
      calc f x * w (y - x)
          ≤ (A * Real.exp (-c * ‖x‖)) * (Real.exp (c ^ 2 / c_Γ) * Real.exp (-c * ‖y - x‖)) :=
            mul_le_mul h1 h2 (hw_nn _) (by positivity)
        _ = (A * Real.exp (c ^ 2 / c_Γ)) * (Real.exp (-c * ‖x‖) * Real.exp (-c * ‖y - x‖)) := by ring
        _ ≤ (A * Real.exp (c ^ 2 / c_Γ)) * ∏ i : Fin n, Real.exp (-(c / (n : ℝ)) * |y i|) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hint_dom : Integrable (fun y : Vec n =>
        (A * Real.exp (c ^ 2 / c_Γ)) * ∏ i : Fin n, Real.exp (-(c / (n : ℝ)) * |y i|)) volume :=
      (Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) =>
        Real.exp (-(c / (n : ℝ)) * |t|)) (fun _ => integrable_exp_neg_abs (by positivity))).const_mul _
    exact hint_dom.mono' hQ_meas.aestronglyMeasurable (.of_forall fun y => by
      rw [Real.norm_of_nonneg (hQ_nn y)]; exact hQ_dec y)
  have hQ_int_pos : 0 < ∫ y, envelopeQ f Γ y := by
    have h1 : (1 : ℝ) ≤ ∫ y, envelopeQ f Γ y := by
      rw [← hf.mass]
      exact integral_mono hf.law.integrable hQ_int hf_leQ
    linarith
  exact ⟨hQ_meas, hQ_nn, ⟨f z₀, hQ_leM⟩, hf_leQ, hQ_int, hQ_int_pos⟩

/-- Conditional expectation `μ_X = E[X | Y]` inherits square-integrability from `X` via the
elementary floor-tangent inequality `t^2 - 1 ≤ 2 ⌊t⌋ t - ⌊t⌋^2`. -/
private lemma condMean_integrable_sq {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {ν_Y : Measure (Vec n)} {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y)
    {μ_X : Vec n → Vec n} (hμ : IsCondMean π μ_X) :
    Integrable (fun z : Vec n × Vec n => euclidNormSq (μ_X z.2)) π := by
  have : IsProbabilityMeasure π := hπ.prob
  obtain ⟨_, _, _, hcoord1_π, hcoord2_π⟩ := coupling_fst_props hf hπ
  have hcoord_μ := condMean_coord_integrable hμ
  suffices hcoord_sq : ∀ i : Fin n, Integrable (fun z : Vec n × Vec n => (μ_X z.2 i) ^ 2) π by
    exact integrable_finsetSum _ fun i _ => hcoord_sq i
  intro i
  -- Partition `Vec n` into `B k = {y | k ≤ μ_X y i < k + 1}` for `k : ℤ`.
  let B : ℤ → Set (Vec n) := fun k => {y : Vec n | (k : ℝ) ≤ μ_X y i ∧ μ_X y i < (k : ℝ) + 1}
  have hB_meas : ∀ k : ℤ, MeasurableSet (B k) := fun k =>
    (measurableSet_le measurable_const ((continuous_apply i).measurable.comp hμ.measurable)).inter
      (measurableSet_lt ((continuous_apply i).measurable.comp hμ.measurable) measurable_const)
  have hB_disj : Pairwise (Function.onFun Disjoint fun k : ℤ => (Prod.snd : Vec n × Vec n → Vec n) ⁻¹' B k) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z h1 h2
    have hlt1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
    have hlt2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
    have h1' : k₁ ≤ k₂ := Int.lt_add_one_iff.mp (by exact_mod_cast hlt1)
    have h2' : k₂ ≤ k₁ := Int.lt_add_one_iff.mp (by exact_mod_cast hlt2)
    exact hne (le_antisymm h1' h2')
  have hB_cover : (⋃ k : ℤ, (Prod.snd : Vec n × Vec n → Vec n) ⁻¹' B k) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq]
    exact ⟨⌊μ_X z.2 i⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  -- For each `k : ℤ`, `∫_{snd⁻¹ B k} (μ_X z.2 i)^2 ≤ ∫_{snd⁻¹ B k} ((z.1 i)^2 + 1)`.
  have hpiece : ∀ k : ℤ,
      (∫⁻ z in Prod.snd ⁻¹' B k, ENNReal.ofReal ((μ_X z.2 i) ^ 2) ∂π) ≤
        ∫⁻ z in Prod.snd ⁻¹' B k, ENNReal.ofReal ((z.1 i) ^ 2 + 1) ∂π := by
    intro k
    have hbdd_k : IntegrableOn (fun z : Vec n × Vec n => (μ_X z.2 i) ^ 2) (Prod.snd ⁻¹' B k) π := by
      have hC : IntegrableOn (fun _ : Vec n × Vec n => max ((k : ℝ) ^ 2) (((k : ℝ) + 1) ^ 2))
          (Prod.snd ⁻¹' B k) π := integrableOn_const (measure_ne_top _ _)
      refine hC.mono' (((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd)).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurable_snd (hB_meas k))] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : (k : ℝ) ≤ μ_X z.2 i := hz.1
      have h2 : μ_X z.2 i ≤ (k : ℝ) + 1 := hz.2.le
      rcases le_total 0 (μ_X z.2 i) with hpos | hneg
      · exact (sq_le_sq.mpr (by rw [abs_of_nonneg hpos, abs_of_nonneg (by linarith)]; linarith)).trans (le_max_right _ _)
      · exact (sq_le_sq.mpr (by rw [abs_of_nonpos hneg, abs_of_nonpos (by linarith)]; linarith)).trans (le_max_left _ _)
    have hrhs_int : IntegrableOn (fun z : Vec n × Vec n => (z.1 i) ^ 2 + 1) (Prod.snd ⁻¹' B k) π :=
      ((hcoord2_π i).add (integrable_const 1)).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hbdd_k (.of_forall fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hrhs_int (.of_forall fun _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have htan_int_μ : IntegrableOn (fun z : Vec n × Vec n => 2 * (k : ℝ) * μ_X z.2 i - (k : ℝ) ^ 2 + 1)
        (Prod.snd ⁻¹' B k) π :=
      (((hcoord_μ i).const_mul _).sub (integrable_const _)).add (integrable_const 1) |>.integrableOn
    have htan_int_1 : IntegrableOn (fun z : Vec n × Vec n => 2 * (k : ℝ) * z.1 i - (k : ℝ) ^ 2 + 1)
        (Prod.snd ⁻¹' B k) π :=
      (((hcoord1_π i).const_mul _).sub (integrable_const _)).add (integrable_const 1) |>.integrableOn
    calc (∫ z in Prod.snd ⁻¹' B k, (μ_X z.2 i) ^ 2 ∂π)
        ≤ ∫ z in Prod.snd ⁻¹' B k, (2 * (k : ℝ) * μ_X z.2 i - (k : ℝ) ^ 2 + 1) ∂π := by
          refine setIntegral_mono_on hbdd_k htan_int_μ (measurable_snd (hB_meas k)) fun z hz => ?_
          have h1 : (k : ℝ) ≤ μ_X z.2 i := hz.1
          have h2 : μ_X z.2 i < (k : ℝ) + 1 := hz.2
          nlinarith [sq_nonneg (μ_X z.2 i - (k : ℝ))]
      _ = ∫ z in Prod.snd ⁻¹' B k, (2 * (k : ℝ) * z.1 i - (k : ℝ) ^ 2 + 1) ∂π := by
          have hadd_μ : (∫ z in Prod.snd ⁻¹' B k, (2 * (k : ℝ) * μ_X z.2 i - (k : ℝ) ^ 2 + 1) ∂π) =
              (∫ z in Prod.snd ⁻¹' B k, (2 * (k : ℝ) * μ_X z.2 i) ∂π) -
              (∫ _ in Prod.snd ⁻¹' B k, ((k : ℝ) ^ 2) ∂π) +
              (∫ _ in Prod.snd ⁻¹' B k, (1 : ℝ) ∂π) := by
            have h1 : IntegrableOn (fun z : Vec n × Vec n => 2 * (k : ℝ) * μ_X z.2 i - (k : ℝ) ^ 2)
                (Prod.snd ⁻¹' B k) π :=
              (((hcoord_μ i).const_mul (2 * (k : ℝ))).sub (integrable_const ((k : ℝ) ^ 2))).integrableOn
            have h2 : IntegrableOn (fun z : Vec n × Vec n => 2 * (k : ℝ) * μ_X z.2 i)
                (Prod.snd ⁻¹' B k) π :=
              ((hcoord_μ i).const_mul (2 * (k : ℝ))).integrableOn
            rw [integral_add h1 (integrable_const (1 : ℝ)).integrableOn,
                integral_sub h2 (integrable_const ((k : ℝ) ^ 2)).integrableOn]
          have hadd_1 : (∫ z in Prod.snd ⁻¹' B k, (2 * (k : ℝ) * z.1 i - (k : ℝ) ^ 2 + 1) ∂π) =
              (∫ z in Prod.snd ⁻¹' B k, (2 * (k : ℝ) * z.1 i) ∂π) -
              (∫ _ in Prod.snd ⁻¹' B k, ((k : ℝ) ^ 2) ∂π) +
              (∫ _ in Prod.snd ⁻¹' B k, (1 : ℝ) ∂π) := by
            have h1 : IntegrableOn (fun z : Vec n × Vec n => 2 * (k : ℝ) * z.1 i - (k : ℝ) ^ 2)
                (Prod.snd ⁻¹' B k) π :=
              (((hcoord1_π i).const_mul (2 * (k : ℝ))).sub (integrable_const ((k : ℝ) ^ 2))).integrableOn
            have h2 : IntegrableOn (fun z : Vec n × Vec n => 2 * (k : ℝ) * z.1 i)
                (Prod.snd ⁻¹' B k) π :=
              ((hcoord1_π i).const_mul (2 * (k : ℝ))).integrableOn
            rw [integral_add h1 (integrable_const (1 : ℝ)).integrableOn,
                integral_sub h2 (integrable_const ((k : ℝ) ^ 2)).integrableOn]
          rw [hadd_μ, hadd_1, integral_const_mul, integral_const_mul, hμ.condEq i (B k) (hB_meas k)]
      _ ≤ ∫ z in Prod.snd ⁻¹' B k, ((z.1 i) ^ 2 + 1) ∂π := by
          refine setIntegral_mono_on htan_int_1 hrhs_int (measurable_snd (hB_meas k)) fun z _ => ?_
          nlinarith [sq_nonneg (z.1 i - (k : ℝ))]
  have hlint_le : (∫⁻ z, ENNReal.ofReal ((μ_X z.2 i) ^ 2) ∂π) ≤
      ∫⁻ z, ENNReal.ofReal ((z.1 i) ^ 2 + 1) ∂π := by
    calc (∫⁻ z, ENNReal.ofReal ((μ_X z.2 i) ^ 2) ∂π)
        = ∫⁻ z in (⋃ k : ℤ, (Prod.snd : Vec n × Vec n → Vec n) ⁻¹' B k), ENNReal.ofReal ((μ_X z.2 i) ^ 2) ∂π := by
          rw [hB_cover, Measure.restrict_univ]
      _ = ∑' k : ℤ, ∫⁻ z in Prod.snd ⁻¹' B k, ENNReal.ofReal ((μ_X z.2 i) ^ 2) ∂π :=
          lintegral_iUnion (fun k => measurable_snd (hB_meas k)) hB_disj _
      _ ≤ ∑' k : ℤ, ∫⁻ z in Prod.snd ⁻¹' B k, ENNReal.ofReal ((z.1 i) ^ 2 + 1) ∂π :=
          tsum_le_tsum hpiece
      _ = ∫⁻ z in (⋃ k : ℤ, (Prod.snd : Vec n × Vec n → Vec n) ⁻¹' B k), ENNReal.ofReal ((z.1 i) ^ 2 + 1) ∂π :=
          (lintegral_iUnion (fun k => measurable_snd (hB_meas k)) hB_disj _).symm
      _ = ∫⁻ z, ENNReal.ofReal ((z.1 i) ^ 2 + 1) ∂π := by rw [hB_cover, Measure.restrict_univ]
  have hfin : (∫⁻ z, ENNReal.ofReal ((z.1 i) ^ 2 + 1) ∂π) < ∞ := by
    have hint1 : Integrable (fun z : Vec n × Vec n => (z.1 i) ^ 2 + 1) π :=
      (hcoord2_π i).add (integrable_const 1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 (.of_forall fun z => add_nonneg (sq_nonneg _) zero_le_one)]
    exact ENNReal.ofReal_lt_top
  refine ⟨(((continuous_apply i).measurable.comp (hμ.measurable.comp measurable_snd)).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ z, ‖(μ_X z.2 i) ^ 2‖ₑ ∂π) = ∫⁻ z, ENNReal.ofReal ((μ_X z.2 i) ^ 2) ∂π :=
    lintegral_congr fun z => Real.eNorm_eq_ofReal (sq_nonneg _)
  rw [heq]
  exact lt_of_le_of_lt hlint_le hfin

/-- `dispSecondMoment π δ` is symmetric positive semidefinite and `∫ quadForm A (δ z) ∂π = (A * Sig).trace`
whenever `euclidNormSq ∘ δ` is `π`-integrable. -/
private lemma dispSecondMoment_props {n : ℕ} {π : Measure (Vec n × Vec n)}
    {δ : Vec n × Vec n → Vec n} (hδm : Measurable δ)
    (hδ2 : Integrable (fun z => euclidNormSq (δ z)) π) :
    (dispSecondMoment π δ).PosSemidef ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ,
      Integrable (fun z => quadForm A (δ z)) π ∧
      (∫ z, quadForm A (δ z) ∂π) = (A * dispSecondMoment π δ).trace := by
  have hij_int : ∀ i j : Fin n, Integrable (fun z => δ z i * δ z j) π := fun i j => by
    refine hδ2.mono' (((continuous_apply i).measurable.comp hδm).mul
      ((continuous_apply j).measurable.comp hδm)).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hi : (δ z i) ^ 2 ≤ euclidNormSq (δ z) :=
      Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hj : (δ z j) ^ 2 ≤ euclidNormSq (δ z) :=
      Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 := two_mul_le_add_sq |δ z i| |δ z j|
    rw [sq_abs, sq_abs] at h2
    linarith
  have hsymm : (dispSecondMoment π δ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, dispSecondMoment, Matrix.of_apply, mul_comm]
  have hpsd : (dispSecondMoment π δ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun v => ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, dispSecondMoment, Matrix.of_apply]
    have hsum : (∑ i : Fin n, v i * ∑ j : Fin n, (∫ z, δ z i * δ z j ∂π) * v j) =
        ∫ z, (dot v (δ z)) ^ 2 ∂π := by
      have hexp : ∀ z : Vec n × Vec n, (dot v (δ z)) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (δ z i * δ z j) := fun z => by
        simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hij_int i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hij_int i j).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; ring
    rw [hsum]
    exact integral_nonneg fun z => sq_nonneg _
  refine ⟨hpsd, fun A => ?_⟩
  have hq_eq : (fun z => quadForm A (δ z)) =
      fun z => ∑ i : Fin n, ∑ j : Fin n, A i j * (δ z i * δ z j) := by
    funext z
    simp only [quadForm, dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hq_int : Integrable (fun z => quadForm A (δ z)) π := by
    rw [hq_eq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hij_int i j).const_mul _
  refine ⟨hq_int, ?_⟩
  rw [hq_eq]
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => (hij_int i j).const_mul (A i j)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dispSecondMoment, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun j _ => (hij_int i j).const_mul (A i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  congr 1
  exact integral_congr_ae (.of_forall fun z => mul_comm _ _)

/-- Purely algebraic matrix-square-root inequality for optimizing `Γ = a √Σ + ε I`:
`(Γ⁻¹ * Σ).trace ≤ a⁻¹ * (√Σ).trace`, without needing spectral decomposition. -/
private lemma matrix_sqrt_trace_opt {n : ℕ} {Sig : Matrix (Fin n) (Fin n) ℝ} (hSig : Sig.PosSemidef) :
    0 ≤ (CFC.sqrt Sig).trace ∧
    ((CFC.sqrt Sig).trace = 0 → Sig = 0) ∧
    (∀ (a ε : ℝ), 0 < a → 0 < ε →
      let Γ := a • CFC.sqrt Sig + ε • (1 : Matrix (Fin n) (Fin n) ℝ)
      Γ.PosDef ∧
      Γ.trace = a * (CFC.sqrt Sig).trace + (n : ℝ) * ε ∧
      (Γ⁻¹ * Sig).trace ≤ a⁻¹ * (CFC.sqrt Sig).trace) := by
  set R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Sig
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sig)
  have hRR : R * R = Sig := CFC.sqrt_mul_sqrt_self Sig hSig.nonneg
  set T : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt R
  have hT_psd : T.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R)
  have hTT : T * T = R := CFC.sqrt_mul_sqrt_self R hR_psd.nonneg
  have hT_symm : T.transpose = T := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hT_psd.isHermitian.eq
  have hR_trace_frob : R.trace = frobNormSq T := by
    rw [frobNormSq_eq_trace_mul_transpose, hT_symm, hTT]
  have hR_trace_nn : 0 ≤ R.trace := by rw [hR_trace_frob]; exact frobNormSq_nonneg T
  have hR_trace_zero : R.trace = 0 → Sig = 0 := by
    intro h0
    rw [hR_trace_frob] at h0
    have hT0 : T = 0 := by
      ext i j
      have h1 : (T i j) ^ 2 ≤ frobNormSq T := by
        calc (T i j) ^ 2 ≤ ∑ j' : Fin n, (T i j') ^ 2 :=
              Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          _ ≤ frobNormSq T :=
              Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h2 : (T i j) ^ 2 = 0 := le_antisymm (h0 ▸ h1) (sq_nonneg _)
      exact sq_eq_zero_iff.mp h2
    rw [← hRR, ← hTT, hT0, Matrix.zero_mul, Matrix.zero_mul]
  refine ⟨hR_trace_nn, hR_trace_zero, fun a ε ha hε => ?_⟩
  set Γ : Matrix (Fin n) (Fin n) ℝ := a • R + ε • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hΓ_symm : Γ.IsHermitian := by
    have h1 : (a • R).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hR_psd.isHermitian.eq]
    have h2 : (ε • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    exact h1.add h2
  have hΓ_pd : Γ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hΓ_symm, fun x hx => ?_⟩
    have hRx : 0 ≤ dotProduct (star x) (R.mulVec x) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR_psd).2 x
    have hIx : 0 < dotProduct (star x) ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec x) := by
      simp only [star_trivial, Matrix.one_mulVec, dotProduct]
      have hex : ∃ i, x i ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      obtain ⟨i, hi⟩ := hex
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
    have hadd : dotProduct (star x) (Γ.mulVec x) =
        a * dotProduct (star x) (R.mulVec x) +
        ε * dotProduct (star x) ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec x) := by
      simp only [Γ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hadd]
    nlinarith
  have hΓ_trace : Γ.trace = a * R.trace + (n : ℝ) * ε := by
    simp only [Γ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
      Fintype.card_fin, mul_comm ε (n : ℝ)]
  have hΓ_inv_mul : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul Γ hΓ_pd.det_pos.ne'.isUnit
  have hdiff : a⁻¹ • R - Γ⁻¹ * Sig = (ε * a⁻¹) • (Γ⁻¹ * R) := by
    have h1 : Γ * (a⁻¹ • R) - Sig = (ε * a⁻¹) • R := by
      calc Γ * (a⁻¹ • R) - Sig
          = (a • R + ε • 1) * (a⁻¹ • R) - R * R := by rw [hRR]
        _ = (a * a⁻¹) • (R * R) + (ε * a⁻¹) • R - R * R := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, smul_smul, smul_smul]
        _ = (ε * a⁻¹) • R := by rw [mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel_left]
    calc a⁻¹ • R - Γ⁻¹ * Sig
        = Γ⁻¹ * (Γ * (a⁻¹ • R) - Sig) := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc, hΓ_inv_mul, Matrix.one_mul]
      _ = Γ⁻¹ * ((ε * a⁻¹) • R) := by rw [h1]
      _ = (ε * a⁻¹) • (Γ⁻¹ * R) := Matrix.mul_smul _ _ _
  have htr_nonneg : 0 ≤ (Γ⁻¹ * R).trace := by
    rw [← hTT, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Γ⁻¹ * T) T]
    have hΓinv_pd : Γ⁻¹.PosDef := hΓ_pd.inv
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_nonneg fun i _ => ?_
    have hentry : (T * (Γ⁻¹ * T)) i i = dotProduct (star (fun j => T j i)) (Γ⁻¹.mulVec (fun j => T j i)) := by
      simp only [Matrix.mul_apply, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hTik : T i k = T k i := by
        have := congrArg (fun M => M i k) hT_symm
        simpa [Matrix.transpose_apply] using this.symm
      rw [hTik]
    rw [hentry]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓinv_pd.posSemidef).2 _
  have htr_le : (Γ⁻¹ * Sig).trace ≤ a⁻¹ * R.trace := by
    have htr := congrArg Matrix.trace hdiff
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr
    have hnn : 0 ≤ ε * a⁻¹ * (Γ⁻¹ * R).trace := mul_nonneg (by positivity) htr_nonneg
    linarith
  exact ⟨hΓ_pd, hΓ_trace, htr_le⟩

/-- **Second-moment bound `(8.3)`** from `lem_6_1` and `transport_test_bound`:
holds for both conditioned `δ = Y - E[X|Y]` and unconditioned `δ = Y - X`, with
constant `C_env + 1 / 4`. -/
theorem second_moment_bound_of_envelope
    {C_env : ℝ} (hC_env : 0 < C_env)
    (henv : ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef →
        Real.log (∫ y : Vec n, envelopeQ f Γ y) ≤ C_env * Real.sqrt ((n : ℝ) * Γ.trace))
    {n : ℕ} (hn : 1 ≤ n)
    {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {ν_Y : Measure (Vec n)} (hν : HasDensityFiniteFirstMoment ν_Y)
    (hν2 : Integrable (fun y => euclidNormSq y) ν_Y)
    {π : Measure (Vec n × Vec n)} (hπ : IsCoupling π f ν_Y) :
    (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
      let Sig := dispSecondMoment π (fun z => z.2 - μ_X z.2)
      extEntropy ν_Y ≤
        ((diffEntropy f +
          (C_env + 1 / 4) * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal)) ∧
    (let Sig := dispSecondMoment π (fun z => z.2 - z.1);
      extEntropy ν_Y ≤
        ((diffEntropy f +
          (C_env + 1 / 4) * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal)) := by
  have : IsProbabilityMeasure π := hπ.prob
  have : IsProbabilityMeasure ν_Y := hν.prob
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Helper: optimize over `Γ.PosDef` once we know `extEntropy ν_Y ≤ diffEntropy f + C_env √(n tr Γ) + (Γ⁻¹ Sig).trace / 4`.
  have hopt : ∀ (Sig : Matrix (Fin n) (Fin n) ℝ), Sig.PosSemidef →
      (∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef →
        extEntropy ν_Y ≤
          ((diffEntropy f + C_env * Real.sqrt ((n : ℝ) * Γ.trace) + (Γ⁻¹ * Sig).trace / 4 : ℝ) : EReal)) →
      extEntropy ν_Y ≤
        ((diffEntropy f +
          (C_env + 1 / 4) * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal) := by
    intro Sig hSig hbound
    obtain ⟨hb_nn, hb_zero, hmat⟩ := matrix_sqrt_trace_opt hSig
    set b : ℝ := (CFC.sqrt Sig).trace
    rcases hb_nn.eq_or_lt with hb0 | hb_pos
    · have hSig0 : Sig = 0 := hb_zero hb0.symm
      rw [← hb0, Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0), mul_zero, add_zero]
      -- Apply `Γ = ε • 1` and let `ε ↓ 0`.
      suffices hforall : ∀ η > 0, extEntropy ν_Y ≤ ((diffEntropy f + η : ℝ) : EReal) by
        rcases eq_or_ne (extEntropy ν_Y) ⊥ with hbot | hnbot
        · rw [hbot]; exact bot_le
        · rcases eq_or_ne (extEntropy ν_Y) ⊤ with htop | hntop
          · exfalso
            have h1 := hforall 1 one_pos
            rw [htop] at h1
            exact not_lt_of_ge h1 (EReal.coe_lt_top _)
          · lift (extEntropy ν_Y) to ℝ using ⟨hntop, hnbot⟩ with r
            rw [EReal.coe_le_coe_iff]
            refine le_of_forall_pos_le_add fun η hη => ?_
            exact EReal.coe_le_coe_iff.mp (hforall η hη)
      intro η hη
      set ε : ℝ := (η / (C_env * (n : ℝ))) ^ 2
      have hε : 0 < ε := by positivity
      have hΓ_pd : (ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one], fun x hx => ?_⟩
        simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        apply mul_pos hε
        have hex : ∃ i, x i ≠ 0 := by
          by_contra h; push Not at h; exact hx (funext h)
        obtain ⟨i, hi⟩ := hex
        exact lt_of_lt_of_le (mul_self_pos.mpr hi)
          (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
      have h1 := hbound (ε • 1) hΓ_pd
      have htr : (ε • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = (n : ℝ) * ε := by
        simp [Matrix.trace_smul, Matrix.trace_one, mul_comm]
      rw [htr, hSig0, Matrix.mul_zero, Matrix.trace_zero, zero_div, add_zero] at h1
      refine h1.trans ?_
      rw [EReal.coe_le_coe_iff]
      have hsq : Real.sqrt ((n : ℝ) * ((n : ℝ) * ε)) = η / C_env := by
        have hEq : (n : ℝ) * ((n : ℝ) * ε) = (η / C_env) ^ 2 := by
          dsimp [ε]; field_simp [hC_env.ne', hn_pos.ne']
        rw [hEq, Real.sqrt_sq (by positivity)]
      rw [hsq, mul_div_cancel₀ _ hC_env.ne']
    · -- `b > 0`: set `a = (b / n)^(1/3)` and `Γ = a • CFC.sqrt Sig + ε • 1`, let `ε ↓ 0`.
      set a : ℝ := (b / (n : ℝ)) ^ ((1 : ℝ) / 3)
      have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hb_pos hn_pos) _
      have ha_prod : (n : ℝ) * (a * b) = ((n : ℝ) ^ ((1 : ℝ) / 3) * b ^ ((2 : ℝ) / 3)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_natCast (b ^ _),
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hb_pos.le]
        dsimp [a]
        rw [Real.div_rpow hb_pos.le hn_pos.le,
          show (n : ℝ) * (b ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) * b) =
            ((n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) * (b ^ ((1 : ℝ) / 3) * b) by ring]
        have hn1 : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [show (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) by
            rw [Real.rpow_one], ← Real.rpow_sub hn_pos]; norm_num
        have hb1 : b ^ ((1 : ℝ) / 3) * b = b ^ ((4 : ℝ) / 3) := by
          rw [show b ^ ((1 : ℝ) / 3) * b = b ^ ((1 : ℝ) / 3) * b ^ (1 : ℝ) by
            rw [Real.rpow_one], ← Real.rpow_add hb_pos]; norm_num
        rw [hn1, hb1]; norm_num
      have ha_inv : a⁻¹ * b = (n : ℝ) ^ ((1 : ℝ) / 3) * b ^ ((2 : ℝ) / 3) := by
        dsimp [a]
        rw [Real.div_rpow hb_pos.le hn_pos.le, inv_div]
        have hb1 : b / b ^ ((1 : ℝ) / 3) = b ^ ((2 : ℝ) / 3) := by
          rw [show b / b ^ ((1 : ℝ) / 3) = b ^ (1 : ℝ) / b ^ ((1 : ℝ) / 3) by
            rw [Real.rpow_one], ← Real.rpow_sub hb_pos]; norm_num
        rw [show (n : ℝ) ^ ((1 : ℝ) / 3) / b ^ ((1 : ℝ) / 3) * b =
          (n : ℝ) ^ ((1 : ℝ) / 3) * (b / b ^ ((1 : ℝ) / 3)) by ring, hb1]
      set target : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3) * b ^ ((2 : ℝ) / 3)
      have htarget_nn : 0 ≤ target := by positivity
      suffices hforall : ∀ η > 0, extEntropy ν_Y ≤ ((diffEntropy f + (C_env + 1 / 4) * target + η : ℝ) : EReal) by
        rcases eq_or_ne (extEntropy ν_Y) ⊥ with hbot | hnbot
        · rw [hbot]; exact bot_le
        · rcases eq_or_ne (extEntropy ν_Y) ⊤ with htop | hntop
          · exfalso
            have h1 := hforall 1 one_pos
            rw [htop] at h1
            exact not_lt_of_ge h1 (EReal.coe_lt_top _)
          · lift (extEntropy ν_Y) to ℝ using ⟨hntop, hnbot⟩ with r
            rw [EReal.coe_le_coe_iff]
            have hle : r ≤ diffEntropy f + (C_env + 1 / 4) * target :=
              le_of_forall_pos_le_add fun η hη => EReal.coe_le_coe_iff.mp (hforall η hη)
            simpa only [target, mul_assoc] using hle
      intro η hη
      set ε : ℝ := (η / (C_env * (n : ℝ))) ^ 2
      have hε : 0 < ε := by positivity
      obtain ⟨hΓ_pd, hΓ_tr, hΓ_inv⟩ := hmat a ε ha hε
      set Γ := a • CFC.sqrt Sig + ε • (1 : Matrix (Fin n) (Fin n) ℝ)
      have h1 := hbound Γ hΓ_pd
      refine h1.trans ?_
      rw [EReal.coe_le_coe_iff]
      have hsqrt_le : Real.sqrt ((n : ℝ) * Γ.trace) ≤ target + η / C_env := by
        rw [hΓ_tr, mul_add, ha_prod]
        have hsub : Real.sqrt (target ^ 2 + (n : ℝ) * ((n : ℝ) * ε)) ≤
            Real.sqrt (target ^ 2) + Real.sqrt ((n : ℝ) * ((n : ℝ) * ε)) := by
          have hsq_le : target ^ 2 + (n : ℝ) * ((n : ℝ) * ε) ≤
              (Real.sqrt (target ^ 2) + Real.sqrt ((n : ℝ) * ((n : ℝ) * ε))) ^ 2 := by
            rw [add_sq, Real.sq_sqrt (sq_nonneg _), Real.sq_sqrt (by positivity)]
            linarith [mul_nonneg (Real.sqrt_nonneg (target ^ 2)) (Real.sqrt_nonneg ((n : ℝ) * ((n : ℝ) * ε)))]
          calc Real.sqrt (target ^ 2 + (n : ℝ) * ((n : ℝ) * ε))
              ≤ Real.sqrt ((Real.sqrt (target ^ 2) + Real.sqrt ((n : ℝ) * ((n : ℝ) * ε))) ^ 2) :=
                Real.sqrt_le_sqrt hsq_le
            _ = Real.sqrt (target ^ 2) + Real.sqrt ((n : ℝ) * ((n : ℝ) * ε)) :=
                Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have hsq2 : Real.sqrt ((n : ℝ) * ((n : ℝ) * ε)) = η / C_env := by
          have hEq : (n : ℝ) * ((n : ℝ) * ε) = (η / C_env) ^ 2 := by
            dsimp [ε]; field_simp [hC_env.ne', hn_pos.ne']
          rw [hEq, Real.sqrt_sq (by positivity)]
        rwa [Real.sqrt_sq htarget_nn, hsq2] at hsub
      have hmul1 : C_env * Real.sqrt ((n : ℝ) * Γ.trace) ≤ C_env * target + η := by
        have := mul_le_mul_of_nonneg_left hsqrt_le hC_env.le
        rw [mul_add, mul_div_cancel₀ _ hC_env.ne'] at this
        exact this
      have hinv2 : (Γ⁻¹ * Sig).trace / 4 ≤ (1 / 4) * target := by
        have : (Γ⁻¹ * Sig).trace ≤ target := by rwa [← ha_inv]
        linarith
      linarith
  have hν2_π : Integrable (fun z : Vec n × Vec n => euclidNormSq z.2) π := by
    have h1 : Integrable (fun y : Vec n => euclidNormSq y) (π.map Prod.snd) := by rwa [hπ.snd]
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).mp h1
  constructor
  · -- Conditioned case `δ z = z.2 - μ_X z.2`
    intro μ_X hμ
    let δ : Vec n × Vec n → Vec n := fun z => z.2 - μ_X z.2
    have hδm : Measurable δ := measurable_snd.sub (hμ.measurable.comp measurable_snd)
    have hμ2_π : Integrable (fun z : Vec n × Vec n => euclidNormSq (μ_X z.2)) π :=
      condMean_integrable_sq hf.logLaw hπ hμ
    have hδ2 : Integrable (fun z => euclidNormSq (δ z)) π := by
      refine ((hν2_π.add hμ2_π).const_mul 2).mono'
        (Finset.measurable_sum _ fun i _ => ((continuous_apply i).measurable.comp hδm).pow_const 2).aestronglyMeasurable
        (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (euclidNormSq_nonneg _)]
      simp only [euclidNormSq, δ, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (z.2 i + μ_X z.2 i)]
    obtain ⟨hSig_psd, hSig_q⟩ := dispSecondMoment_props hδm hδ2
    refine hopt (dispSecondMoment π δ) hSig_psd fun Γ hΓ => ?_
    obtain ⟨hQm, hQnn, hQbdd, _, _, hQpos⟩ := envelopeQ_props hn hf.logLaw hΓ
    obtain ⟨hq_int, hq_eq⟩ := hSig_q Γ⁻¹
    have hψ_int : Integrable (fun z => quadForm Γ⁻¹ (δ z) / 4) π := hq_int.div_const 4
    have hpoint : ∀ᵐ z ∂π, f (μ_X z.2) * Real.exp (-(quadForm Γ⁻¹ (δ z) / 4)) ≤ envelopeQ f Γ z.2 := by
      refine .of_forall fun z => ?_
      have hbdd : BddAbove (Set.range fun x : Vec n => f x * Real.exp (-(quadForm Γ⁻¹ (z.2 - x)) / 4)) := by
        obtain ⟨z₀, _, hMle⟩ := hf.logLaw.mode
        refine ⟨f z₀, Set.forall_mem_range.mpr fun x => ?_⟩
        have hq0 : 0 ≤ quadForm Γ⁻¹ (z.2 - x) := by
          have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓ.inv.posSemidef).2 (z.2 - x)
          simpa only [quadForm, dot, star_trivial, dotProduct] using this
        exact (mul_le_of_le_one_right (hf.logLaw.nonneg x) (Real.exp_le_one_iff.mpr (by linarith))).trans (hMle x)
      have heq : -(quadForm Γ⁻¹ (δ z) / 4) = -(quadForm Γ⁻¹ (z.2 - μ_X z.2)) / 4 := by ring
      rw [heq]
      exact le_ciSup hbdd (μ_X z.2)
    have h1 := transport_test_bound hf.logLaw hπ hμ hQm hQnn hQbdd hQpos hψ_int hpoint
    refine h1.trans ?_
    rw [EReal.coe_le_coe_iff, integral_div, hq_eq]
    linarith [henv n hn f hf Γ hΓ]
  · -- Unconditioned case `δ z = z.2 - z.1`
    let δ : Vec n × Vec n → Vec n := fun z => z.2 - z.1
    have hδm : Measurable δ := measurable_snd.sub measurable_fst
    obtain ⟨_, _, _, _, hcoord2_π⟩ := coupling_fst_props hf.logLaw hπ
    have h12_π : Integrable (fun z : Vec n × Vec n => euclidNormSq z.1) π :=
      integrable_finsetSum _ fun i _ => hcoord2_π i
    have hδ2 : Integrable (fun z => euclidNormSq (δ z)) π := by
      refine ((hν2_π.add h12_π).const_mul 2).mono'
        (Finset.measurable_sum _ fun i _ => ((continuous_apply i).measurable.comp hδm).pow_const 2).aestronglyMeasurable
        (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (euclidNormSq_nonneg _)]
      simp only [euclidNormSq, δ, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (z.2 i + z.1 i)]
    obtain ⟨hSig_psd, hSig_q⟩ := dispSecondMoment_props hδm hδ2
    refine hopt (dispSecondMoment π δ) hSig_psd fun Γ hΓ => ?_
    obtain ⟨hQm, hQnn, hQbdd, _, _, hQpos⟩ := envelopeQ_props hn hf.logLaw hΓ
    obtain ⟨hq_int, hq_eq⟩ := hSig_q Γ⁻¹
    have hψ_int : Integrable (fun z => quadForm Γ⁻¹ (δ z) / 4) π := hq_int.div_const 4
    have hpoint : ∀ᵐ z ∂π, f z.1 * Real.exp (-(quadForm Γ⁻¹ (δ z) / 4)) ≤ envelopeQ f Γ z.2 := by
      refine .of_forall fun z => ?_
      have hbdd : BddAbove (Set.range fun x : Vec n => f x * Real.exp (-(quadForm Γ⁻¹ (z.2 - x)) / 4)) := by
        obtain ⟨z₀, _, hMle⟩ := hf.logLaw.mode
        refine ⟨f z₀, Set.forall_mem_range.mpr fun x => ?_⟩
        have hq0 : 0 ≤ quadForm Γ⁻¹ (z.2 - x) := by
          have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓ.inv.posSemidef).2 (z.2 - x)
          simpa only [quadForm, dot, star_trivial, dotProduct] using this
        exact (mul_le_of_le_one_right (hf.logLaw.nonneg x) (Real.exp_le_one_iff.mpr (by linarith))).trans (hMle x)
      have heq : -(quadForm Γ⁻¹ (δ z) / 4) = -(quadForm Γ⁻¹ (z.2 - z.1)) / 4 := by ring
      rw [heq]
      exact le_ciSup hbdd z.1
    have h1 := transport_test_bound_uncond hf.logLaw hπ hQm hQnn hQbdd hQpos hψ_int hpoint
    refine h1.trans ?_
    rw [EReal.coe_le_coe_iff, integral_div, hq_eq]
    linarith [henv n hn f hf Γ hΓ]

end SecondMomentBound

/-! ## Section 3: Rademacher Zonotope and Finite Segment Volume Expansion -/

section RademacherZonotope

open scoped Pointwise

/-- Rademacher sign vector `ω ↦ (±1, …, ±1)` in `Vec n`. -/
private def rademacherVec {n : ℕ} (ω : Fin n → Bool) : Vec n :=
  fun i => if ω i then 1 else -1

private lemma rademacher_euclidNormSq {n : ℕ} (ω : Fin n → Bool) :
    euclidNormSq (rademacherVec ω) = (n : ℝ) := by
  simp only [euclidNormSq, rademacherVec]
  have h1 : ∀ i : Fin n, ((if ω i then (1 : ℝ) else -1) ^ 2) = 1 := fun i => by
    cases ω i <;> norm_num
  simp [h1]

/-- Second and fourth moments of `ω ↦ u · ε(ω)` over `{-1, +1}^n`, by induction on `n`. -/
private lemma rademacher_moments : ∀ (n : ℕ) (u : Vec n),
    (∑ ω : Fin n → Bool, (dot u (rademacherVec ω)) ^ 2) = (2 : ℝ) ^ n * euclidNormSq u ∧
    (∑ ω : Fin n → Bool, (dot u (rademacherVec ω)) ^ 4) ≤ 3 * (2 : ℝ) ^ n * (euclidNormSq u) ^ 2
  | 0, u => by
    simp [dot, euclidNormSq]
  | n + 1, u => by
    let u' : Vec n := fun i => u i.succ
    let a : ℝ := u 0
    have hnorm : euclidNormSq u = a ^ 2 + euclidNormSq u' := by
      simp only [euclidNormSq, Fin.sum_univ_succ, a, u']
    obtain ⟨ih2, ih4⟩ := rademacher_moments n u'
    have hdot : ∀ (b : Bool) (ω' : Fin n → Bool),
        dot u (rademacherVec (Fin.cons b ω')) =
          (if b then a else -a) + dot u' (rademacherVec ω') := fun b ω' => by
      simp only [dot, Fin.sum_univ_succ, rademacherVec, Fin.cons_zero, Fin.cons_succ, a, u']
      cases b <;> simp
    have hsum_split : ∀ (F : (Fin (n + 1) → Bool) → ℝ),
        (∑ ω : Fin (n + 1) → Bool, F ω) =
          ∑ ω' : Fin n → Bool, (F (Fin.cons true ω') + F (Fin.cons false ω')) := fun F => by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      simp [Fin.consEquiv]
    constructor
    · rw [hsum_split]
      have hterm : ∀ ω' : Fin n → Bool,
          (dot u (rademacherVec (Fin.cons true ω'))) ^ 2 +
            (dot u (rademacherVec (Fin.cons false ω'))) ^ 2 =
          2 * (dot u' (rademacherVec ω')) ^ 2 + 2 * a ^ 2 := fun ω' => by
        rw [hdot true ω', hdot false ω']; simp; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ih2, hnorm, pow_succ]
      push_cast
      ring
    · rw [hsum_split]
      have hterm : ∀ ω' : Fin n → Bool,
          (dot u (rademacherVec (Fin.cons true ω'))) ^ 4 +
            (dot u (rademacherVec (Fin.cons false ω'))) ^ 4 =
          2 * (dot u' (rademacherVec ω')) ^ 4 +
            12 * a ^ 2 * (dot u' (rademacherVec ω')) ^ 2 + 2 * a ^ 4 := fun ω' => by
        rw [hdot true ω', hdot false ω']; simp; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ih2]
      rw [hnorm, show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by rw [pow_succ]; ring]
      push_cast
      have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      have ha4 : (0 : ℝ) ≤ a ^ 4 := by positivity
      nlinarith [ih4, euclidNormSq_nonneg u']

/-- Elementary Khintchine `L¹–L²` lower bound on `{-1, +1}^n` with constant `1/√3`. -/
private lemma rademacher_khintchine {n : ℕ} (u : Vec n) :
    (2 : ℝ) ^ n * euclidNorm u / Real.sqrt 3 ≤ ∑ ω : Fin n → Bool, |dot u (rademacherVec ω)| := by
  rcases (euclidNorm_nonneg u).eq_or_lt with hu0 | hu_pos
  · rw [← hu0, mul_zero, zero_div]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · obtain ⟨h2, h4⟩ := rademacher_moments n u
    set t : ℝ := Real.sqrt 3 * euclidNorm u
    have ht_pos : 0 < t := by positivity
    -- Pointwise `3 * x^2 ≤ 2 * t * x + t⁻² * x^4` for `x ≥ 0` from `y * (y - 1)^2 * (y + 2) ≥ 0`.
    have hpt : ∀ ω : Fin n → Bool,
        3 * (dot u (rademacherVec ω)) ^ 2 ≤
          2 * t * |dot u (rademacherVec ω)| + t⁻¹ ^ 2 * (dot u (rademacherVec ω)) ^ 4 := by
      intro ω
      set x : ℝ := |dot u (rademacherVec ω)|
      have hx : 0 ≤ x := abs_nonneg _
      have hsqx : x ^ 2 = (dot u (rademacherVec ω)) ^ 2 := sq_abs _
      have h4x : x ^ 4 = (dot u (rademacherVec ω)) ^ 4 := by
        calc x ^ 4 = (x ^ 2) ^ 2 := by ring
          _ = ((dot u (rademacherVec ω)) ^ 2) ^ 2 := by rw [hsqx]
          _ = (dot u (rademacherVec ω)) ^ 4 := by ring
      rw [← hsqx, ← h4x]
      set y : ℝ := x / t
      have hy : 0 ≤ y := div_nonneg hx ht_pos.le
      have hpoly : 3 * y ^ 2 ≤ 2 * y + y ^ 4 := by
        have hfact : 2 * y + y ^ 4 - 3 * y ^ 2 = y * (y - 1) ^ 2 * (y + 2) := by ring
        have hnn : 0 ≤ y * (y - 1) ^ 2 * (y + 2) :=
          mul_nonneg (mul_nonneg hy (sq_nonneg _)) (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hpoly (sq_nonneg t)
      have hl : t ^ 2 * (3 * y ^ 2) = 3 * x ^ 2 := by
        dsimp [y]; field_simp [ht_pos.ne']
      have hr : t ^ 2 * (2 * y + y ^ 4) = 2 * t * x + t⁻¹ ^ 2 * x ^ 4 := by
        dsimp [y]; field_simp [ht_pos.ne']
      linarith
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2] at hsum
    have ht2 : t ^ 2 = 3 * euclidNormSq u := by
      dsimp [t]; rw [mul_pow, Real.sq_sqrt (by norm_num), euclidNorm_sq]
    have h4_bound : t⁻¹ ^ 2 * (∑ ω : Fin n → Bool, (dot u (rademacherVec ω)) ^ 4) ≤
        (2 : ℝ) ^ n * euclidNormSq u := by
      calc t⁻¹ ^ 2 * (∑ ω : Fin n → Bool, (dot u (rademacherVec ω)) ^ 4)
          ≤ t⁻¹ ^ 2 * (3 * (2 : ℝ) ^ n * (euclidNormSq u) ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = (2 : ℝ) ^ n * euclidNormSq u := by
            rw [inv_pow, ht2]
            have hne : euclidNormSq u ≠ 0 := by rw [← euclidNorm_sq]; exact pow_ne_zero 2 hu_pos.ne'
            field_simp [hne]
    have h2_le : 2 * ((2 : ℝ) ^ n * euclidNormSq u) ≤
        2 * t * ∑ ω : Fin n → Bool, |dot u (rademacherVec ω)| := by linarith
    have hdiv : (2 : ℝ) ^ n * euclidNormSq u / t ≤ ∑ ω : Fin n → Bool, |dot u (rademacherVec ω)| := by
      rw [div_le_iff₀ ht_pos]; linarith
    have heq : (2 : ℝ) ^ n * euclidNormSq u / t = (2 : ℝ) ^ n * euclidNorm u / Real.sqrt 3 := by
      dsimp [t]; rw [← euclidNorm_sq]
      have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hu_pos.ne', hs]
    rwa [heq] at hdiv

/-- Symmetric closed line segment `[-w, w]` in `Vec d`. -/
private def seg {d : ℕ} (w : Vec d) : Set (Vec d) :=
  (fun t : ℝ => t • w) '' Set.Icc (-1 : ℝ) 1

private lemma seg_compact {d : ℕ} (w : Vec d) : IsCompact (seg w) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

private lemma seg_convex {d : ℕ} (w : Vec d) : Convex ℝ (seg w) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
  dsimp only
  rw [add_smul, mul_smul, mul_smul]

private lemma zero_mem_seg {d : ℕ} (w : Vec d) : (0 : Vec d) ∈ seg w :=
  ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ w⟩

private lemma seg_zero {d : ℕ} : seg (0 : Vec d) = {0} := by
  ext x
  simp only [seg, Set.mem_image, smul_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl; exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma smul_seg {d : ℕ} (r : ℝ) (w : Vec d) :
    r • seg w = seg (r • w) := by
  ext x
  simp only [Set.mem_smul_set, seg, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by rw [smul_comm]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t • w, ⟨t, ht, rfl⟩, by rw [smul_comm]⟩

private lemma smul_set_add_eq {d : ℕ} (r : ℝ) (A B : Set (Vec d)) :
    r • (A + B) = r • A + r • B := by
  ext x
  simp only [Set.mem_smul_set, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨r • a, ⟨a, ha, rfl⟩, r • b, ⟨b, hb, rfl⟩, (smul_add r a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, smul_add r a b⟩

/-- Finite Minkowski sum of symmetric segments `∑_{w ∈ ws} [-w, w]`. -/
private def zonotope {d : ℕ} : List (Vec d) → Set (Vec d)
  | [] => {0}
  | w :: ws => zonotope ws + seg w

private lemma zonotope_compact {d : ℕ} : ∀ (ws : List (Vec d)), IsCompact (zonotope ws)
  | [] => isCompact_singleton
  | w :: ws => (zonotope_compact ws).add (seg_compact w)

private lemma zonotope_convex {d : ℕ} : ∀ (ws : List (Vec d)), Convex ℝ (zonotope ws)
  | [] => convex_singleton 0
  | w :: ws => (zonotope_convex ws).add (seg_convex w)

private lemma zero_mem_zonotope {d : ℕ} : ∀ (ws : List (Vec d)), (0 : Vec d) ∈ zonotope ws
  | [] => Set.mem_singleton 0
  | w :: ws => ⟨0, zero_mem_zonotope ws, 0, zero_mem_seg w, zero_add 0⟩

private lemma linear_image_seg {d₁ d₂ : ℕ} (L : Vec d₁ →ₗ[ℝ] Vec d₂) (w : Vec d₁) :
    L '' seg w = seg (L w) := by
  ext y
  simp only [Set.mem_image, seg]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (map_smul L t w).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t • w, ⟨t, ht, rfl⟩, map_smul L t w⟩

private lemma linear_image_zonotope {d₁ d₂ : ℕ} (L : Vec d₁ →ₗ[ℝ] Vec d₂) :
    ∀ (ws : List (Vec d₁)), L '' zonotope ws = zonotope (ws.map L)
  | [] => by simp [zonotope]
  | w :: ws => by
    simp only [zonotope, List.map_cons, Set.image_add, linear_image_zonotope L ws, linear_image_seg L w]

private lemma exists_mem_zonotope_dot_eq {d : ℕ} :
    ∀ (ws : List (Vec d)) (u : Vec d),
      ∃ z ∈ zonotope ws, dot u z = (ws.map fun w => |dot u w|).sum
  | [], u => ⟨0, Set.mem_singleton 0, by simp [dot]⟩
  | w :: ws, u => by
    obtain ⟨z, hz, hdz⟩ := exists_mem_zonotope_dot_eq ws u
    let t : ℝ := if 0 ≤ dot u w then 1 else -1
    have ht : t ∈ Set.Icc (-1 : ℝ) 1 := by
      dsimp [t]; split_ifs <;> norm_num
    have htw : dot u (t • w) = |dot u w| := by
      rw [dot_smul_right]
      dsimp [t]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    refine ⟨z + t • w, Set.add_mem_add hz ⟨t, ht, rfl⟩, ?_⟩
    rw [dot_comm, dot_add_left, dot_comm z u, dot_comm (t • w) u, hdz, htw]
    simp only [List.map_cons, List.sum_cons, add_comm]

private lemma clm_vec_eq_dot {n : ℕ} (L : Vec n →L[ℝ] ℝ) :
    ∃ a : Vec n, ∀ x : Vec n, L x = dot a x := by
  refine ⟨fun i => L (Pi.single i 1), fun x => ?_⟩
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dot]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma dot_le_euclidNorm_mul {n : ℕ} (u x : Vec n) :
    dot u x ≤ euclidNorm u * euclidNorm x := by
  have h1 := dot_sq_le_mul u x
  rw [← euclidNorm_sq u, ← euclidNorm_sq x, ← mul_pow] at h1
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (euclidNorm_nonneg u) (euclidNorm_nonneg x))] at h2
  exact (le_abs_self _).trans h2

/-- Any zonotope whose support function dominates `euclidNorm` contains the Euclidean unit ball. -/
private lemma unitBall_subset_zonotope {n : ℕ} {ws : List (Vec n)}
    (hsupp : ∀ u : Vec n, euclidNorm u ≤ (ws.map fun w => |dot u w|).sum) :
    {x : Vec n | euclidNorm x ≤ 1} ⊆ zonotope ws := by
  intro x hx
  by_contra hnot
  obtain ⟨L, s, hL_x, hL_Z⟩ := geometric_hahn_banach_point_closed
    (zonotope_convex ws) (zonotope_compact ws).isClosed hnot
  obtain ⟨a, hLa⟩ := clm_vec_eq_dot L
  obtain ⟨z, hz, hdz⟩ := exists_mem_zonotope_dot_eq ws (-a)
  have hdot_neg : ∀ v : Vec n, dot (-a) v = -dot a v := fun v => by
    simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hmap : (ws.map fun w => |dot (-a) w|) = ws.map fun w => |dot a w| := by
    refine List.map_congr_left fun w _ => ?_
    rw [hdot_neg, abs_neg]
  rw [hdot_neg, hmap] at hdz
  have hLz : s < dot a z := by simpa [hLa] using hL_Z z hz
  have hLx : dot a x < s := by simpa [hLa] using hL_x
  have hax : -dot a x ≤ euclidNorm a := by
    have h1 : dot (-a) x ≤ euclidNorm (-a) * euclidNorm x := dot_le_euclidNorm_mul (-a) x
    have hna : euclidNorm (-a) = euclidNorm a := by
      simp only [euclidNorm, euclidNormSq, Pi.neg_apply, neg_sq]
    rw [hdot_neg, hna] at h1
    exact h1.trans (mul_le_of_le_one_right (euclidNorm_nonneg a) hx)
  linarith [hsupp a]

/-- Explicit Rademacher segment list of length `2^n` whose zonotope contains the unit ball. -/
private def rademacherList (n : ℕ) : List (Vec n) :=
  (Finset.univ : Finset (Fin n → Bool)).toList.map
    fun ω => (Real.sqrt 3 / (2 : ℝ) ^ n) • rademacherVec ω

private lemma rademacherList_props (n : ℕ) :
    (rademacherList n).length = 2 ^ n ∧
    (∀ w ∈ rademacherList n, euclidNorm w ≤ Real.sqrt 3 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ n) ∧
    {x : Vec n | euclidNorm x ≤ 1} ⊆ zonotope (rademacherList n) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rademacherList, Finset.length_toList, Fintype.card_bool, Fintype.card_fin]
  · intro w hw
    simp only [rademacherList, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hw
    obtain ⟨ω, rfl⟩ := hw
    have hc : 0 ≤ Real.sqrt 3 / (2 : ℝ) ^ n := by positivity
    have hsq : euclidNormSq ((Real.sqrt 3 / (2 : ℝ) ^ n) • rademacherVec ω) =
        (Real.sqrt 3 / (2 : ℝ) ^ n) ^ 2 * (n : ℝ) := by
      simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      change (Real.sqrt 3 / (2 : ℝ) ^ n) ^ 2 * euclidNormSq (rademacherVec ω) = _
      rw [rademacher_euclidNormSq]
    rw [euclidNorm, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    exact le_of_eq (by ring)
  · apply unitBall_subset_zonotope
    intro u
    have hc : 0 ≤ Real.sqrt 3 / (2 : ℝ) ^ n := by positivity
    have hmap : ((rademacherList n).map fun w => |dot u w|).sum =
        (Real.sqrt 3 / (2 : ℝ) ^ n) * ∑ ω : Fin n → Bool, |dot u (rademacherVec ω)| := by
      simp only [rademacherList, List.map_map, Function.comp_def, dot_smul_right, abs_mul,
        abs_of_nonneg hc]
      rw [List.sum_map_mul_left, Finset.sum_map_toList]
    rw [hmap]
    have hk := rademacher_khintchine u
    have hmul := mul_le_mul_of_nonneg_left hk hc
    have heq : Real.sqrt 3 / (2 : ℝ) ^ n * ((2 : ℝ) ^ n * euclidNorm u / Real.sqrt 3) = euclidNorm u := by
      have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hs, h2]
    linarith

/-- Prefix projection onto the first `m` coordinates (`m ≤ n`). -/
private def projPrefix (m : ℕ) {n : ℕ} (hm : m ≤ n) (x : Vec n) : Vec m :=
  fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

private def projPrefixLin (m : ℕ) {n : ℕ} (hm : m ≤ n) : Vec n →ₗ[ℝ] Vec m where
  toFun := projPrefix m hm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_projPrefix (m : ℕ) {n : ℕ} (hm : m ≤ n) :
    Continuous (projPrefix m hm) :=
  continuous_pi fun i => continuous_apply (⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : Fin n)

private lemma euclidNorm_projPrefix_le (m : ℕ) {n : ℕ} (hm : m ≤ n) (x : Vec n) :
    euclidNorm (projPrefix m hm x) ≤ euclidNorm x := by
  apply Real.sqrt_le_sqrt
  simp only [euclidNormSq, projPrefix]
  let emb : Fin m ↪ Fin n := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm⟩, fun i j h => by
    apply Fin.ext
    have hval := congrArg Fin.val h
    exact hval⟩
  calc (∑ i : Fin m, x (emb i) ^ 2)
      = ∑ j ∈ Finset.univ.map emb, x j ^ 2 := (Finset.sum_map Finset.univ emb (fun j => x j ^ 2)).symm
    _ ≤ ∑ j : Fin n, x j ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _

private lemma euclidNorm_orth_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) (x : Vec n) :
    euclidNorm (Q.mulVec x) = euclidNorm x := by
  unfold euclidNorm
  congr 1
  rw [← dot_self, ← dot_self, dot_mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- Block-diagonal orthogonal lift `diag(Q, 1)` from `Fin d'` to `Fin (d' + 1)`. -/
private def liftOrth {d' : ℕ} (Q : Matrix (Fin d') (Fin d') ℝ) :
    Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.lastCases
      (Fin.lastCases (1 : ℝ) (fun _ => 0) j)
      (fun i' => Fin.lastCases (0 : ℝ) (fun j' => Q i' j') j)
      i

private lemma liftOrth_isOrthogonal {d' : ℕ} {Q : Matrix (Fin d') (Fin d') ℝ}
    (hQ : IsOrthogonalMatrix Q) : IsOrthogonalMatrix (liftOrth Q) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [liftOrth]
    · simp [liftOrth, (Fin.castSucc_ne_last j').symm]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [liftOrth, Fin.castSucc_ne_last]
    · simp only [liftOrth, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        mul_zero, add_zero, Fin.castSucc_inj]
      have h := congrArg (fun M => M i' j') hQ
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

private lemma isOrthogonal_mul {n : ℕ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : IsOrthogonalMatrix Q₁) (h2 : IsOrthogonalMatrix Q₂) :
    IsOrthogonalMatrix (Q₁ * Q₂) := by
  rw [IsOrthogonalMatrix, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁.transpose,
    h1, Matrix.one_mul, h2]

private lemma projPrefix_liftOrth_mul {d' m : ℕ} (hm : m ≤ d')
    (Q : Matrix (Fin d') (Fin d') ℝ) (Q₀ : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)
    (x : Vec (d' + 1)) :
    projPrefix m (hm.trans (Nat.le_succ d')) ((liftOrth Q * Q₀).mulVec x) =
      projPrefix m hm (Q.mulVec (projPrefix d' (Nat.le_succ d') (Q₀.mulVec x))) := by
  funext i
  rw [← Matrix.mulVec_mulVec]
  set y : Vec (d' + 1) := Q₀.mulVec x
  have hi_eq : (⟨i.val, lt_of_lt_of_le i.isLt (hm.trans (Nat.le_succ d'))⟩ : Fin (d' + 1)) =
      Fin.castSucc (⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : Fin d') := rfl
  simp only [projPrefix, hi_eq, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp only [liftOrth, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero]
  rfl

/-- Householder reflection sending `e_{n-1}` to a given unit vector `v` (`n ≥ 1`). -/
private lemma exists_orth_last_row {n : ℕ} (hn : 1 ≤ n) (v : Vec n) (hv : euclidNorm v = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsOrthogonalMatrix Q ∧
      Q.transpose.mulVec (Pi.single ⟨n - 1, by omega⟩ 1) = v := by
  let idx : Fin n := ⟨n - 1, by omega⟩
  let e : Vec n := Pi.single idx 1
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
  · let w : Vec n := v - e
    have hw_sq : euclidNormSq w = 2 * (1 - dot v e) := by
      have h1 : euclidNormSq w = euclidNormSq v - 2 * dot v e + euclidNormSq e := by
        simp only [w, euclidNormSq, dot, Pi.sub_apply, sub_sq, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum]
        have hmid : (∑ i : Fin n, 2 * v i * e i) = ∑ i : Fin n, 2 * (v i * e i) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hmid]
      linarith [h1, hv2, he2]
    have hw_pos : 0 < euclidNormSq w := by
      have hne : ∃ i, w i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hve (funext fun i => sub_eq_zero.mp (hall i))
      obtain ⟨i, hi⟩ := hne
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    have hwe : dot w e = -(1 - dot v e) := by
      have := dot_sub_left v e e; rw [dot_self, he2] at this; linarith
    let c : ℝ := 2 / euclidNormSq w
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.of fun i j => c * (w i * w j)
    have hQsymm : Q.transpose = Q := by
      ext i j
      simp only [Q, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply,
        mul_comm (w j) (w i)]
      by_cases h : i = j <;> simp [h, eq_comm]
    refine ⟨Q, ?_, ?_⟩
    · rw [IsOrthogonalMatrix, hQsymm]
      ext i j
      simp only [Matrix.mul_apply, Q, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      have hsum : (∑ k : Fin n,
          ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
          ((if k = j then (1 : ℝ) else 0) - c * (w k * w j))) =
          (if i = j then (1 : ℝ) else 0) - 2 * c * (w i * w j) +
            c ^ 2 * (w i * w j) * euclidNormSq w := by
        have hstep : ∀ k : Fin n,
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
        have := congrArg (fun t => t * (w i * w j)) hc; linarith
      linarith
    · rw [hQsymm]
      funext i
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      have hsum : (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) =
          e i - c * w i * dot w e := by
        have hstep : ∀ j : Fin n,
            ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j =
            (if i = j then e j else 0) - (c * w i) * (w j * e j) := fun j => by
          by_cases hij : i = j <;> simp [hij] <;> ring
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i, ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte, dot]
      change (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) = v i
      rw [hsum]
      have hce : c * dot w e = -1 := by
        dsimp [c]; rw [hw_sq, hwe]
        have hne : 1 - dot v e ≠ 0 := by linarith
        field_simp [hne]
      have : e i - c * w i * dot w e = e i - (c * dot w e) * w i := by ring
      rw [this, hce]; simp [w]

/-- Orthogonal transformation preserves Lebesgue volume of measurable sets. -/
private lemma volume_orth_image {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthogonalMatrix Q) {S : Set (Vec n)} (hS : MeasurableSet S) :
    volume (Q.mulVec '' S) = volume S := by
  have hmap := LogConcaveEntropy278.Affine.map_inverse_volume hQ.toLinearEquiv 0
  have hdet : |(hQ.toLinearEquiv : Vec n →ₗ[ℝ] Vec n).det| = 1 := by
    rw [← LogConcaveEntropy278.Affine.mat_det, hQ.mat_toLinearEquiv, hQ.abs_det]
  rw [hdet, ENNReal.ofReal_one, one_smul] at hmap
  have hpre : (LogConcaveEntropy278.Affine.inverse hQ.toLinearEquiv 0) ⁻¹' S = Q.mulVec '' S := by
    ext y
    simp only [Set.mem_preimage, LogConcaveEntropy278.Affine.inverse_apply, sub_zero, Set.mem_image]
    change Q.transpose.mulVec y ∈ S ↔ ∃ x ∈ S, Q.mulVec x = y
    constructor
    · intro hy; exact ⟨Q.transpose.mulVec y, hy, by rw [Matrix.mulVec_mulVec, hQ.mul_transpose, Matrix.one_mulVec]⟩
    · rintro ⟨x, hx, rfl⟩; rwa [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  rw [← hpre, ← Measure.map_apply (LogConcaveEntropy278.Affine.inverse hQ.toLinearEquiv 0).measurable hS, hmap]

/-- One-segment Minkowski addition volume identity in `ℝ≥0∞`:
`|K + [-w, w]| = |K| + 2 |w| |P_{w^⊥} K|_{d'}` for compact convex `K ⊂ ℝ^{d'+1}`. -/
private lemma volume_add_seg {d' : ℕ} {K : Set (Vec (d' + 1))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {w : Vec (d' + 1)} (hw : w ≠ 0)
    {Q₀ : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ} (hQ₀ : IsOrthogonalMatrix Q₀)
    (hQ₀w : Q₀.transpose.mulVec (Pi.single ⟨d', Nat.lt_succ_self d'⟩ 1) = (euclidNorm w)⁻¹ • w) :
    volume (K + seg w) =
      volume K + ENNReal.ofReal (2 * euclidNorm w) *
        volume (projPrefix d' (Nat.le_succ d') '' (Q₀.mulVec '' K)) := by
  have hnw_pos : 0 < euclidNorm w := by
    apply Real.sqrt_pos.mpr
    have hex : ∃ i, w i ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
    obtain ⟨i, hi⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set r : ℝ := euclidNorm w
  let e_last : Vec (d' + 1) := Pi.single ⟨d', Nat.lt_succ_self d'⟩ 1
  have hQ₀_img_w : Q₀.mulVec w = r • e_last := by
    have h1 := congrArg (fun u => r • Q₀.mulVec u) hQ₀w
    simp only [Matrix.mulVec_mulVec, hQ₀.mul_transpose, Matrix.one_mulVec, Matrix.mulVec_smul,
      smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul] at h1
    exact h1.symm
  let K' : Set (Vec (d' + 1)) := Q₀.mulVec '' K
  have hK'_comp : IsCompact K' := hK_comp.image Q₀.mulVecLin.continuous_of_finiteDimensional
  have hK'_conv : Convex ℝ K' := hK_conv.linear_image Q₀.mulVecLin
  have hK_add_comp : IsCompact (K + seg w) := hK_comp.add (seg_compact w)
  have hQ_img_add : Q₀.mulVec '' (K + seg w) = K' + seg (r • e_last) := by
    change Q₀.mulVecLin '' (K + seg w) = K' + seg (r • e_last)
    rw [Set.image_add, linear_image_seg Q₀.mulVecLin w]
    change K' + seg (Q₀.mulVec w) = K' + seg (r • e_last)
    rw [hQ₀_img_w]
  rw [← volume_orth_image hQ₀ hK_add_comp.isClosed.measurableSet,
      ← volume_orth_image hQ₀ hK_comp.isClosed.measurableSet, hQ_img_add]
  -- Write volume of any measurable set `S ⊂ Vec (d' + 1)` as `∫⁻ y : Vec d', volume {t : ℝ | coordJoin y (fun _ => t) ∈ S}`.
  have hvol_fubini : ∀ (S : Set (Vec (d' + 1))), MeasurableSet S →
      volume S = ∫⁻ y : Vec d', volume {t : ℝ | coordJoin y (fun _ => t) ∈ S} := by
    intro S hS
    have hsp := LogConcaveEntropy278.split_preserving d' 1
    let e := LogConcaveEntropy278.split d' 1
    have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by ext x; simp
    rw [← hpre, ← Measure.map_apply e.measurable (e.symm.measurable hS), hsp.map_eq,
      Measure.prod_apply (e.symm.measurable hS)]
    refine lintegral_congr fun y => ?_
    have h1 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    let u := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hset : Prod.mk y ⁻¹' (e.symm ⁻¹' S) = u ⁻¹' {t : ℝ | coordJoin y (fun _ => t) ∈ S} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, u, MeasurableEquiv.funUnique_apply]
      have hjoin : e.symm (y, z) = coordJoin y (fun _ => z default) := by
        have h1' : coordSplit d' 1 (coordJoin y (fun _ => z default)) = (y, z) := by
          rw [coordSplit_coordJoin]
          congr 1; funext i; fin_cases i; rfl
        exact (e.symm_apply_eq).mpr h1'.symm
      rw [hjoin]
    have hmeas_fib : MeasurableSet {t : ℝ | coordJoin y (fun _ : Fin 1 => t) ∈ S} := by
      have hcont : Continuous (fun t : ℝ => coordJoin y (fun _ : Fin 1 => t)) := by
        refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [coordJoin, Fin.append_left]; exact continuous_const
        · simp only [coordJoin, Fin.append_right]; exact continuous_id
      exact hcont.measurable hS
    rw [hset, ← Measure.map_apply u.measurable hmeas_fib, show Measure.map u volume = volume from h1.map_eq, hpre]
  rw [hvol_fubini (K' + seg (r • e_last)) (hK'_comp.add (seg_compact _)).isClosed.measurableSet,
      hvol_fubini K' hK'_comp.isClosed.measurableSet]
  let P : Set (Vec d') := projPrefix d' (Nat.le_succ d') '' K'
  have hP_meas : MeasurableSet P :=
    (hK'_comp.image (continuous_projPrefix d' (Nat.le_succ d'))).isClosed.measurableSet
  -- Fiber-by-fiber 1D interval identity.
  have hfib : ∀ y : Vec d',
      volume {t : ℝ | coordJoin y (fun _ => t) ∈ K' + seg (r • e_last)} =
        volume {t : ℝ | coordJoin y (fun _ => t) ∈ K'} +
          P.indicator (fun _ => ENNReal.ofReal (2 * r)) y := by
    intro y
    let I : Set ℝ := {t : ℝ | coordJoin y (fun _ => t) ∈ K'}
    let J : Set ℝ := {t : ℝ | coordJoin y (fun _ => t) ∈ K' + seg (r • e_last)}
    have hJ_eq : J = I + Set.Icc (-r) r := by
      ext t
      simp only [J, I, Set.mem_ofPred_eq, Set.mem_add, seg, Set.mem_image]
      constructor
      · rintro ⟨x, hx, _, ⟨s, hs, rfl⟩, hadd⟩
        have hxs : projPrefix d' (Nat.le_succ d') x = y := by
          funext i
          have hi := congrArg (fun v : Vec (d' + 1) => v (Fin.castAdd 1 i)) hadd
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_last, Pi.single_apply,
            coordJoin, Fin.append_left] at hi
          have hne : (Fin.castAdd 1 i : Fin (d' + 1)) ≠ ⟨d', Nat.lt_succ_self d'⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [hne, ↓reduceIte, mul_zero, add_zero] at hi
          exact hi
        have hx_eq : x = coordJoin y (fun _ : Fin 1 => x ⟨d', Nat.lt_succ_self d'⟩) := by
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [coordJoin, Fin.append_left]
            exact congrFun hxs a
          · fin_cases b
            simp only [coordJoin, Fin.append_right]
            rfl
        have ht_eq : x ⟨d', Nat.lt_succ_self d'⟩ + s * r = t := by
          have hi := congrArg (fun v : Vec (d' + 1) => v ⟨d', Nat.lt_succ_self d'⟩) hadd
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_last, Pi.single_apply,
            ↓reduceIte, mul_one] at hi
          have hcj : coordJoin y (fun _ : Fin 1 => t) ⟨d', Nat.lt_succ_self d'⟩ = t := by
            have : (⟨d', Nat.lt_succ_self d'⟩ : Fin (d' + 1)) = Fin.natAdd d' (0 : Fin 1) := by ext; simp
            rw [this, coordJoin, Fin.append_right]
          linarith [hi, hcj]
        refine ⟨x ⟨d', Nat.lt_succ_self d'⟩, ?_, s * r, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ht_eq⟩
        rwa [← hx_eq]
      · rintro ⟨t', ht', u, hu, rfl⟩
        refine ⟨coordJoin y (fun _ : Fin 1 => t'), ht', (u / r) • (r • e_last),
          ⟨u / r, ⟨(le_div_iff₀ hnw_pos).mpr (by linarith [hu.1]),
            (div_le_iff₀ hnw_pos).mpr (by linarith [hu.2])⟩, rfl⟩, ?_⟩
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_last, Pi.single_apply,
            coordJoin, Fin.append_left]
          have hne : (Fin.castAdd 1 a : Fin (d' + 1)) ≠ ⟨d', Nat.lt_succ_self d'⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne]
        · fin_cases b
          have hnat : Fin.natAdd d' (⟨0, Nat.zero_lt_one⟩ : Fin 1) = ⟨d', Nat.lt_succ_self d'⟩ := by ext; simp
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_last, Pi.single_apply,
            coordJoin, Fin.append_right]
          rw [hnat]
          simp only [↓reduceIte, mul_one]
          rw [div_mul_cancel₀ _ hnw_pos.ne']
    have hmemP : y ∈ P ↔ I.Nonempty := by
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x ⟨d', Nat.lt_succ_self d'⟩, ?_⟩
        have hxeq : coordJoin (projPrefix d' (Nat.le_succ d') x) (fun _ : Fin 1 => x ⟨d', Nat.lt_succ_self d'⟩) = x := by
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [coordJoin, Fin.append_left, projPrefix]; rfl
          · fin_cases b; simp [coordJoin, Fin.append_right]; rfl
        change coordJoin _ _ ∈ K'
        rwa [hxeq]
      · rintro ⟨t, ht⟩
        refine ⟨coordJoin y (fun _ : Fin 1 => t), ht, ?_⟩
        funext i
        change Fin.append y (fun _ : Fin 1 => t) (Fin.castAdd 1 i) = y i
        rw [Fin.append_left]
    by_cases hyP : y ∈ P
    · rw [Set.indicator_of_mem hyP]
      change volume J = volume I + ENNReal.ofReal (2 * r)
      rw [hJ_eq]
      have hIne : I.Nonempty := hmemP.mp hyP
      have hcont_line : Continuous (fun t : ℝ => coordJoin y (fun _ : Fin 1 => t)) := by
        refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [coordJoin, Fin.append_left]; exact continuous_const
        · simp only [coordJoin, Fin.append_right]; exact continuous_id
      have hI_closed : IsClosed I := hK'_comp.isClosed.preimage hcont_line
      have hI_bdd : Bornology.IsBounded I := by
        obtain ⟨R, hR⟩ := hK'_comp.isBounded.exists_norm_le
        refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun t ht => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := hR _ ht
        have h2 := norm_le_pi_norm (coordJoin y (fun _ : Fin 1 => t)) (Fin.natAdd d' (0 : Fin 1))
        simpa only [coordJoin, Fin.append_right] using h2.trans h1
      have hI_comp : IsCompact I := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hI_closed, hI_bdd⟩
      have hI_conv : Convex ℝ I := by
        intro t₁ ht₁ t₂ ht₂ a b ha hb hab
        have hlin : coordJoin y (fun _ : Fin 1 => a • t₁ + b • t₂) =
            a • coordJoin y (fun _ : Fin 1 => t₁) + b • coordJoin y (fun _ : Fin 1 => t₂) := by
          funext i
          refine Fin.addCases (fun c => ?_) (fun c => ?_) i
          · simp only [coordJoin, Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [← add_mul, hab, one_mul]
          · simp only [coordJoin, Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change coordJoin y _ ∈ K'
        rw [hlin]
        exact hK'_conv ht₁ ht₂ ha hb hab
      set a := sInf I
      set b := sSup I
      have ha_mem : a ∈ I := hI_comp.sInf_mem hIne
      have hb_mem : b ∈ I := hI_comp.sSup_mem hIne
      have hab : a ≤ b := csInf_le hI_comp.bddBelow hb_mem
      have hI_eq : I = Set.Icc a b := by
        ext t
        constructor
        · intro ht
          exact ⟨csInf_le hI_comp.bddBelow ht, le_csSup hI_comp.bddAbove ht⟩
        · intro ht
          exact hI_conv.ordConnected.out ha_mem hb_mem ht
      have hadd_eq : I + Set.Icc (-r) r = Set.Icc (a - r) (b + r) := by
        rw [hI_eq]
        ext t
        simp only [Set.mem_add, Set.mem_Icc]
        constructor
        · rintro ⟨t', ht', u, hu, rfl⟩; constructor <;> linarith
        · rintro ⟨hlo, hhi⟩
          by_cases h1 : t ≤ a
          · exact ⟨a, ⟨le_rfl, hab⟩, t - a, ⟨by linarith, by linarith⟩, by ring⟩
          · by_cases h2 : t ≤ b
            · exact ⟨t, ⟨by linarith, h2⟩, 0, ⟨by linarith, by linarith⟩, by ring⟩
            · exact ⟨b, ⟨hab, le_rfl⟩, t - b, ⟨by linarith, by linarith⟩, by ring⟩
      rw [hadd_eq, hI_eq, Real.volume_Icc, Real.volume_Icc,
        show b + r - (a - r) = (b - a) + 2 * r by ring,
        ENNReal.ofReal_add (sub_nonneg.mpr hab) (by linarith)]
    · rw [Set.indicator_of_notMem hyP, add_zero]
      have hI_empty : I = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt hmemP.mpr hyP)
      change volume J = volume I
      rw [hJ_eq, hI_empty, Set.empty_add]
  simp_rw [hfib]
  rw [lintegral_add_right _ (measurable_const.indicator hP_meas), lintegral_indicator hP_meas,
    setLIntegral_const]

private lemma volume_projPrefix_congr {a b n : ℕ} (hab : a = b) (ha : a ≤ n) (hb : b ≤ n)
    (S : Set (Vec n)) :
    volume (projPrefix a ha '' S) = volume (projPrefix b hb '' S) := by
  subst hab; rfl

/-- **Finite zonotope volume expansion (independent of `K` and scaling `r ≥ 0`)**:
For any list `ws` of vectors in `ℝ^d` of norm `≤ L`, there exist fixed weighted orthogonal
matrices `terms j` (`1 ≤ j ≤ d`) with total weight `≤ (2 L)^j * choose(ws.length, j)` such that
for EVERY `r ≥ 0` and EVERY compact convex `K ⊂ ℝ^d`,
`|K + r • zonotope ws| ≤ |K| + ∑_{j=1}^d r^j ∑_{(c, Q) ∈ terms j} c |P_{d-j}(Q K)|`. -/
private lemma zonotope_volume_expansion :
    ∀ (d : ℕ) (ws : List (Vec d)) (L : ℝ), 0 ≤ L → (∀ w ∈ ws, euclidNorm w ≤ L) →
    ∃ (terms : ℕ → List (ℝ × Matrix (Fin d) (Fin d) ℝ)),
      (∀ j ∈ Finset.Icc 1 d, ∀ p ∈ terms j, 0 ≤ p.1 ∧ IsOrthogonalMatrix p.2) ∧
      (∀ j ∈ Finset.Icc 1 d, ((terms j).map Prod.fst).sum ≤ (2 * L) ^ j * (ws.length.choose j : ℝ)) ∧
      (∀ (r : ℝ), 0 ≤ r → ∀ (K : Set (Vec d)), IsCompact K → Convex ℝ K →
        volume (K + r • zonotope ws) ≤
          volume K +
          ∑ j ∈ Finset.Icc 1 d,
            if _hj : j ≤ d then
              ENNReal.ofReal (r ^ j) *
                ((terms j).map fun p =>
                  ENNReal.ofReal p.1 *
                    volume (projPrefix (d - j) (Nat.sub_le d j) '' (p.2.mulVec '' K))).sum
            else 0)
  | 0, ws, L, hL, _ => by
    refine ⟨fun _ => [], fun j hj => by simp at hj, fun j hj => by simp at hj, fun r hr K _ _ => ?_⟩
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
    rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hsub : K + r • zonotope ws ⊆ K := by
        intro y _
        have : y = x₀ := Subsingleton.elim y x₀
        rwa [this]
      exact measure_mono hsub
  | d' + 1, [], L, hL, _ => by
    refine ⟨fun _ => [], fun _ _ _ hp => by simp at hp, fun j _hj => by
      simp only [List.map_nil, List.sum_nil, List.length_nil]
      exact mul_nonneg (pow_nonneg (by linarith) j) (Nat.cast_nonneg _), fun r hr K _ _ => ?_⟩
    have h0 : K + r • zonotope ([] : List (Vec (d' + 1))) = K := by
      simp [zonotope]
    rw [h0]
    exact le_self_add
  | d' + 1, w :: ws', L, hL, hws => by
    have hws' : ∀ v ∈ ws', euclidNorm v ≤ L := fun v hv => hws v (List.mem_cons_of_mem w hv)
    have hwL : euclidNorm w ≤ L := hws w (List.mem_cons_self ..)
    obtain ⟨terms₁, hok₁, hwt₁, hvol₁⟩ := zonotope_volume_expansion (d' + 1) ws' L hL hws'
    by_cases hw0 : w = 0
    · refine ⟨terms₁, hok₁, fun j hj => ?_, fun r hr K hK_comp hK_conv => ?_⟩
      · refine (hwt₁ j hj).trans ?_
        have hch : ws'.length.choose j ≤ (w :: ws').length.choose j := by
          simp only [List.length_cons]
          exact Nat.choose_le_choose j (Nat.le_succ _)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hch) (pow_nonneg (by linarith) j)
      · have heq : K + r • zonotope (w :: ws') = K + r • zonotope ws' := by
          rw [hw0, zonotope, smul_set_add_eq, smul_seg, smul_zero, seg_zero, Set.add_singleton]
          simp
        rw [heq]
        exact hvol₁ r hr K hK_comp hK_conv
    · have hnw_pos : 0 < euclidNorm w := by
        apply Real.sqrt_pos.mpr
        have hex : ∃ i, w i ≠ 0 := by by_contra h; push Not at h; exact hw0 (funext h)
        obtain ⟨i, hi⟩ := hex
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
      have hunit : euclidNorm ((euclidNorm w)⁻¹ • w) = 1 := by
        rw [euclidNorm, show euclidNormSq ((euclidNorm w)⁻¹ • w) = (euclidNorm w)⁻¹ ^ 2 * euclidNormSq w by
          simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum],
          ← euclidNorm_sq w, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnw_pos.ne'), Real.sqrt_one]
      obtain ⟨Q₀, hQ₀, hQ₀w⟩ := exists_orth_last_row (Nat.succ_pos d') ((euclidNorm w)⁻¹ • w) hunit
      let projQ₀ : Vec (d' + 1) →ₗ[ℝ] Vec d' := (projPrefixLin d' (Nat.le_succ d')).comp Q₀.mulVecLin
      let ws_proj : List (Vec d') := ws'.map projQ₀
      have hws_proj : ∀ v' ∈ ws_proj, euclidNorm v' ≤ L := by
        intro v' hv'
        simp only [ws_proj, List.mem_map] at hv'
        obtain ⟨v, hv, rfl⟩ := hv'
        calc euclidNorm (projQ₀ v)
            ≤ euclidNorm (Q₀.mulVec v) := by
              change euclidNorm (projPrefix d' (Nat.le_succ d') (Q₀.mulVec v)) ≤ _
              exact euclidNorm_projPrefix_le d' (Nat.le_succ d') (Q₀.mulVec v)
          _ = euclidNorm v := euclidNorm_orth_mulVec hQ₀ v
          _ ≤ L := hws' v hv
      obtain ⟨terms₂, hok₂, hwt₂, hvol₂⟩ := zonotope_volume_expansion d' ws_proj L hL hws_proj
      let terms : ℕ → List (ℝ × Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) := fun j =>
        match j with
        | 0 => []
        | 1 => (2 * euclidNorm w, Q₀) :: terms₁ 1
        | k + 2 => terms₁ (k + 2) ++ (terms₂ (k + 1)).map fun p => (2 * euclidNorm w * p.1, liftOrth p.2 * Q₀)
      refine ⟨terms, ?_, ?_, ?_⟩
      · -- Weight nonnegativity & orthogonality
        intro j hj p hp
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjd : j ≤ d' + 1 := (Finset.mem_Icc.mp hj).2
        match j with
        | 0 => omega
        | 1 =>
          simp only [terms, List.mem_cons] at hp
          rcases hp with rfl | hp1
          · exact ⟨by positivity, hQ₀⟩
          · exact hok₁ 1 hj p hp1
        | k + 2 =>
          simp only [terms, List.mem_append, List.mem_map] at hp
          rcases hp with hp1 | ⟨q, hq, rfl⟩
          · exact hok₁ (k + 2) hj p hp1
          · obtain ⟨hq1, hq2⟩ := hok₂ (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) q hq
            exact ⟨by positivity, isOrthogonal_mul (liftOrth_isOrthogonal hq2) hQ₀⟩
      · -- Total weight bound via Pascal's identity
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjd : j ≤ d' + 1 := (Finset.mem_Icc.mp hj).2
        match j with
        | 0 => omega
        | 1 =>
          simp only [terms, List.map_cons, List.sum_cons, List.length_cons, Nat.choose_one_right, pow_one]
          have h1 := hwt₁ 1 hj
          simp only [pow_one, Nat.choose_one_right] at h1
          push_cast
          linarith
        | k + 2 =>
          simp only [terms, List.map_append, List.sum_append, List.map_map, Function.comp_def,
            List.length_cons]
          have h1 := hwt₁ (k + 2) hj
          have h2 := hwt₂ (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hlen : ws_proj.length = ws'.length := List.length_map _
          rw [hlen] at h2
          have hmap_sum : ((terms₂ (k + 1)).map fun x => 2 * euclidNorm w * x.1).sum =
              (2 * euclidNorm w) * ((terms₂ (k + 1)).map Prod.fst).sum := by
            rw [List.sum_map_mul_left]
          rw [hmap_sum]
          have hmul2 : (2 * euclidNorm w) * ((terms₂ (k + 1)).map Prod.fst).sum ≤
              (2 * L) ^ (k + 2) * (ws'.length.choose (k + 1) : ℝ) := by
            calc (2 * euclidNorm w) * ((terms₂ (k + 1)).map Prod.fst).sum
                ≤ (2 * L) * ((2 * L) ^ (k + 1) * (ws'.length.choose (k + 1) : ℝ)) :=
                  mul_le_mul (by linarith) h2
                    (List.sum_nonneg fun x hx => by
                      simp only [List.mem_map] at hx; obtain ⟨q, hq, rfl⟩ := hx
                      exact (hok₂ (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) q hq).1)
                    (by linarith)
              _ = (2 * L) ^ (k + 2) * (ws'.length.choose (k + 1) : ℝ) := by
                  rw [show (2 * L) ^ (k + 2) = (2 * L) * (2 * L) ^ (k + 1) by rw [pow_succ']]; ring
          have hpascal : ((ws'.length + 1).choose (k + 2) : ℝ) =
              (ws'.length.choose (k + 1) : ℝ) + (ws'.length.choose (k + 2) : ℝ) := by
            exact_mod_cast Nat.choose_succ_succ ws'.length (k + 1)
          rw [hpascal]
          linarith
      · -- Volume inequality for arbitrary `r ≥ 0` and compact convex `K`
        intro r hr K hK_comp hK_conv
        rcases hr.eq_or_lt with rfl | hr_pos
        · have h0 : K + (0 : ℝ) • zonotope (w :: ws') = K := by
            have hne : (zonotope (w :: ws')).Nonempty := ⟨0, zero_mem_zonotope _⟩
            have hz : (0 : ℝ) • zonotope (w :: ws') = {0} := by
              ext y; simp only [Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
              constructor
              · rintro ⟨_, _, rfl⟩; rfl
              · rintro rfl; exact ⟨0, zero_mem_zonotope _, rfl⟩
            rw [hz, Set.add_singleton]
            simp
          rw [h0]
          exact le_self_add
        · have hassoc : K + r • zonotope (w :: ws') = (K + r • zonotope ws') + seg (r • w) := by
            rw [zonotope, smul_set_add_eq, smul_seg, add_assoc]
          rw [hassoc]
          have hK'_comp : IsCompact (K + r • zonotope ws') :=
            hK_comp.add ((zonotope_compact ws').image (continuous_id.const_smul r))
          have hK'_conv : Convex ℝ (K + r • zonotope ws') :=
            hK_conv.add ((zonotope_convex ws').smul r)
          have hrw_ne : r • w ≠ 0 := smul_ne_zero hr_pos.ne' hw0
          have hnrw : euclidNorm (r • w) = r * euclidNorm w := by
            rw [euclidNorm, show euclidNormSq (r • w) = r ^ 2 * euclidNormSq w by
              simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum],
              Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]; rfl
          have hQ₀w' : Q₀.transpose.mulVec (Pi.single ⟨d', Nat.lt_succ_self d'⟩ 1) =
              (euclidNorm w)⁻¹ • w := hQ₀w
          have hQ₀rw : Q₀.transpose.mulVec (Pi.single ⟨d', Nat.lt_succ_self d'⟩ 1) =
              (euclidNorm (r • w))⁻¹ • (r • w) := by
            rw [hnrw, mul_inv, smul_smul,
              show r⁻¹ * (euclidNorm w)⁻¹ * r = (euclidNorm w)⁻¹ by field_simp [hr_pos.ne', hnw_pos.ne'],
              hQ₀w']
          rw [volume_add_seg hK'_comp hK'_conv hrw_ne hQ₀ hQ₀rw, hnrw]
          -- Rewrite projected Minkowski sum `projPrefix d' (Q₀ (K + r • Z')) = projQ₀(K) + r • zonotope ws_proj`.
          have hproj_eq : projPrefix d' (Nat.le_succ d') '' (Q₀.mulVec '' (K + r • zonotope ws')) =
              (projQ₀ '' K) + r • zonotope ws_proj := by
            have hcomp : projPrefix d' (Nat.le_succ d') '' (Q₀.mulVec '' (K + r • zonotope ws')) =
                projQ₀ '' (K + r • zonotope ws') := by
              rw [← Set.image_comp]; rfl
            have hsmul_img : projQ₀ '' (r • zonotope ws') = r • (projQ₀ '' zonotope ws') := by
              ext y
              simp only [Set.mem_image, Set.mem_smul_set]
              constructor
              · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨projQ₀ x, ⟨x, hx, rfl⟩, (map_smul projQ₀ r x).symm⟩
              · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨r • x, ⟨x, hx, rfl⟩, map_smul projQ₀ r x⟩
            rw [hcomp, Set.image_add, hsmul_img, linear_image_zonotope projQ₀ ws']
          rw [hproj_eq]
          have hPK_comp : IsCompact (projQ₀ '' K) :=
            hK_comp.image projQ₀.continuous_of_finiteDimensional
          have hPK_conv : Convex ℝ (projQ₀ '' K) := hK_conv.linear_image projQ₀
          have h1 := hvol₁ r hr_pos.le K hK_comp hK_conv
          have h2 := hvol₂ r hr_pos.le (projQ₀ '' K) hPK_comp hPK_conv
          -- Combine `h1` and `ENNReal.ofReal (2 * (r * euclidNorm w)) * h2`.
          have hcomb : volume (K + r • zonotope ws') +
              ENNReal.ofReal (2 * (r * euclidNorm w)) * volume (projQ₀ '' K + r • zonotope ws_proj) ≤
              (volume K + ∑ j ∈ Finset.Icc 1 (d' + 1),
                if hj : j ≤ d' + 1 then
                  ENNReal.ofReal (r ^ j) *
                    ((terms₁ j).map fun p => ENNReal.ofReal p.1 *
                      volume (projPrefix (d' + 1 - j) (Nat.sub_le (d' + 1) j) '' (p.2.mulVec '' K))).sum
                else 0) +
              ENNReal.ofReal (2 * (r * euclidNorm w)) *
                (volume (projQ₀ '' K) + ∑ k ∈ Finset.Icc 1 d',
                  if hk : k ≤ d' then
                    ENNReal.ofReal (r ^ k) *
                      ((terms₂ k).map fun p => ENNReal.ofReal p.1 *
                        volume (projPrefix (d' - k) (Nat.sub_le d' k) '' (p.2.mulVec '' (projQ₀ '' K)))).sum
                  else 0) :=
            add_le_add h1 (mul_le_mul_right h2 _)
          refine hcomb.trans (le_of_eq ?_)
          -- Algebraic rearrangement of the `Icc 1 (d' + 1)` sum!
          have hsplit : Finset.Icc 1 (d' + 1) = insert 1 (Finset.Icc 2 (d' + 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (d' + 1) := by simp
          rw [mul_add, Finset.mul_sum]
          -- Reindex `k ∈ Icc 1 d'` to `j = k + 1 ∈ Icc 2 (d' + 1)`.
          have hshift :
              (∑ k ∈ Finset.Icc 1 d', ENNReal.ofReal (2 * (r * euclidNorm w)) *
                if hk : k ≤ d' then
                  ENNReal.ofReal (r ^ k) *
                    ((terms₂ k).map fun p => ENNReal.ofReal p.1 *
                      volume (projPrefix (d' - k) (Nat.sub_le d' k) '' (p.2.mulVec '' (projQ₀ '' K)))).sum
                else 0) =
              ∑ j ∈ Finset.Icc 2 (d' + 1),
                ENNReal.ofReal (r ^ j) *
                  (((terms₂ (j - 1)).map fun p => (2 * euclidNorm w * p.1, liftOrth p.2 * Q₀)).map fun p =>
                    ENNReal.ofReal p.1 *
                      volume (projPrefix (d' + 1 - j) (Nat.sub_le (d' + 1) j) '' (p.2.mulVec '' K))).sum := by
            refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
              (fun _ _ _ _ h => by omega) (fun j hj => ⟨j - 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩) ?_
            intro k hk
            have hk_le : k ≤ d' := (Finset.mem_Icc.mp hk).2
            simp only [dite_eq_left, hk_le, Nat.add_sub_cancel]
            have hmul_r : ENNReal.ofReal (2 * (r * euclidNorm w)) * ENNReal.ofReal (r ^ k) =
                ENNReal.ofReal (r ^ (k + 1)) * ENNReal.ofReal (2 * euclidNorm w) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [pow_succ']; ring
            rw [← mul_assoc, hmul_r, mul_assoc]
            congr 1
            rw [List.map_map, ← List.sum_map_mul_left]
            congr 1
            refine List.map_congr_left fun p hp => ?_
            have hp1 : 0 ≤ p.1 := (hok₂ k hk p hp).1
            simp only [Function.comp_def]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hset_eq : projPrefix (d' - k) (Nat.sub_le d' k) '' (p.2.mulVec '' (projQ₀ '' K)) =
                projPrefix (d' - k) ((Nat.sub_le d' k).trans (Nat.le_succ d')) '' ((liftOrth p.2 * Q₀).mulVec '' K) := by
              ext y
              simp only [Set.mem_image]
              constructor
              · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
                exact ⟨(liftOrth p.2 * Q₀).mulVec x, ⟨x, hx, rfl⟩,
                  projPrefix_liftOrth_mul (Nat.sub_le d' k) p.2 Q₀ x⟩
              · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                exact ⟨p.2.mulVec (projQ₀ x), ⟨projQ₀ x, ⟨x, hx, rfl⟩, rfl⟩,
                  (projPrefix_liftOrth_mul (Nat.sub_le d' k) p.2 Q₀ x).symm⟩
            rw [congrArg volume hset_eq]
            exact volume_projPrefix_congr (Nat.succ_sub_succ_eq_sub d' k).symm
              ((Nat.sub_le d' k).trans (Nat.le_succ d')) (Nat.sub_le (d' + 1) (k + 1)) _
          rw [hshift]
          -- Now expand both `Finset.Icc 1 (d' + 1)` sums via `hsplit`.
          have h1_rhs : ∀ j ∈ Finset.Icc 2 (d' + 1),
              (if hj : j ≤ d' + 1 then
                ENNReal.ofReal (r ^ j) *
                  ((terms j).map fun p => ENNReal.ofReal p.1 *
                    volume (projPrefix (d' + 1 - j) (Nat.sub_le (d' + 1) j) '' (p.2.mulVec '' K))).sum
              else 0) =
              (if hj : j ≤ d' + 1 then
                ENNReal.ofReal (r ^ j) *
                  ((terms₁ j).map fun p => ENNReal.ofReal p.1 *
                    volume (projPrefix (d' + 1 - j) (Nat.sub_le (d' + 1) j) '' (p.2.mulVec '' K))).sum
              else 0) +
              ENNReal.ofReal (r ^ j) *
                (((terms₂ (j - 1)).map fun p => (2 * euclidNorm w * p.1, liftOrth p.2 * Q₀)).map fun p =>
                  ENNReal.ofReal p.1 *
                    volume (projPrefix (d' + 1 - j) (Nat.sub_le (d' + 1) j) '' (p.2.mulVec '' K))).sum := by
            intro j hj
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjd : j ≤ d' + 1 := (Finset.mem_Icc.mp hj).2
            obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
            simp only [dite_eq_left, hjd, terms, List.map_append, List.sum_append, mul_add,
              show k + 2 - 1 = k + 1 by omega]
          conv_rhs => rw [hsplit, Finset.sum_insert hnot1]
          conv_lhs => rw [hsplit, Finset.sum_insert hnot1]
          rw [Finset.sum_congr rfl h1_rhs, Finset.sum_add_distrib]
          have hterm1 : ENNReal.ofReal (2 * (r * euclidNorm w)) * volume (projQ₀ '' K) +
              (if hj : 1 ≤ d' + 1 then
                ENNReal.ofReal (r ^ 1) *
                  ((terms₁ 1).map fun p => ENNReal.ofReal p.1 *
                    volume (projPrefix (d' + 1 - 1) (Nat.sub_le (d' + 1) 1) '' (p.2.mulVec '' K))).sum
              else 0) =
              if hj : 1 ≤ d' + 1 then
                ENNReal.ofReal (r ^ 1) *
                  ((terms 1).map fun p => ENNReal.ofReal p.1 *
                    volume (projPrefix (d' + 1 - 1) (Nat.sub_le (d' + 1) 1) '' (p.2.mulVec '' K))).sum
              else 0 := by
            simp only [terms, List.map_cons, List.sum_cons, mul_add, pow_one,
              show 1 ≤ d' + 1 from Nat.succ_pos d', ↓reduceDIte]
            congr 1
            rw [show 2 * (r * euclidNorm w) = r * (2 * euclidNorm w) by ring,
              ENNReal.ofReal_mul hr_pos.le, mul_assoc]
            congr 2
            change volume (projQ₀ '' K) = volume (projPrefix d' (Nat.le_succ d') '' (Q₀.mulVec '' K))
            have hset1 : projQ₀ '' K = projPrefix d' (Nat.le_succ d') '' (Q₀.mulVec '' K) := by
              ext y
              simp only [Set.mem_image]
              constructor
              · rintro ⟨x, hx, rfl⟩; exact ⟨Q₀.mulVec x, ⟨x, hx, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
            exact congrArg volume hset1
          rw [← hterm1]
          ac_rfl

end RademacherZonotope

/-! ## Section 4: `L^p` / `L^∞` Envelope Integral Bound from `thm_5_1_rotated` -/

section LpEnvelopeBound

open scoped Pointwise

/-- `∫⁻ a in Ioi c, ENNReal.ofReal (exp (-a)) = ENNReal.ofReal (exp (-c))`. -/
private lemma lintegral_exp_neg_Ioi (c : ℝ) :
    (∫⁻ a in Set.Ioi c, ENNReal.ofReal (Real.exp (-a))) = ENNReal.ofReal (Real.exp (-c)) := by
  have hint : IntegrableOn (fun a : ℝ => Real.exp (-a)) (Set.Ioi c) volume := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) c
  have hval : (∫ a in Set.Ioi c, Real.exp (-a)) = Real.exp (-c) := by
    have hderiv : ∀ a ∈ Set.Ioi c, HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-a)) a := by
      intro a _
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-a)) a := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-a)).comp a (hasDerivAt_neg a)
      simpa [Pi.neg_def] using h1.neg
    have htend : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    have hcont : ContinuousWithinAt (fun x : ℝ => -Real.exp (-x)) (Set.Ici c) c :=
      (Real.continuous_exp.comp continuous_neg).neg.continuousWithinAt
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => (Real.exp_pos _).le), hval]

/-- Layer-cake representation of `∫⁻ x, ENNReal.ofReal (g x)` for any nonnegative measurable
function `g` bounded above by `M > 0`. -/
private lemma layer_cake_of_bdd {m : ℕ} {g : Vec m → ℝ} (hgm : Measurable g)
    (hgnn : ∀ x, 0 ≤ g x) {M : ℝ} (_hM : 0 < M) (hgM : ∀ x, g x ≤ M) :
    (∫⁻ a in Set.Ioi (-Real.log M),
      ENNReal.ofReal (Real.exp (-a)) * volume {x : Vec m | Real.exp (-a) ≤ g x}) =
      ∫⁻ x : Vec m, ENNReal.ofReal (g x) := by
  let S : Set (ℝ × Vec m) := {p | Real.exp (-p.1) ≤ g p.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le ((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_fst)
      (hgm.comp measurable_snd)
  have hstep1 : ∀ a : ℝ,
      ENNReal.ofReal (Real.exp (-a)) * volume {x : Vec m | Real.exp (-a) ≤ g x} =
        ∫⁻ x : Vec m, ENNReal.ofReal (Real.exp (-a)) * S.indicator (1 : ℝ × Vec m → ℝ≥0∞) (a, x) := by
    intro a
    have hmf : Measurable (fun x : Vec m => S.indicator (1 : ℝ × Vec m → ℝ≥0∞) (a, x)) :=
      (measurable_const.indicator hS_meas).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hmf]
    congr 1
    have heq : (fun x : Vec m => S.indicator (1 : ℝ × Vec m → ℝ≥0∞) (a, x)) =
        fun x => {x : Vec m | Real.exp (-a) ≤ g x}.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      funext x
      by_cases hx : Real.exp (-a) ≤ g x <;> simp [S, hx]
    rw [heq, lintegral_indicator (measurableSet_le measurable_const hgm), setLIntegral_const, one_mul]
  simp_rw [hstep1]
  rw [lintegral_lintegral_swap
    ((ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_fst)).mul
      (measurable_const.indicator hS_meas)).aemeasurable]
  refine lintegral_congr fun x => ?_
  rcases (hgnn x).eq_or_lt with hx0 | hxpos
  · have hzero : ∀ a : ℝ, ENNReal.ofReal (Real.exp (-a)) * S.indicator (1 : ℝ × Vec m → ℝ≥0∞) (a, x) = 0 := by
      intro a
      have hnot : (a, x) ∉ S := by
        change ¬ Real.exp (-a) ≤ g x
        rw [← hx0]; exact not_le.mpr (Real.exp_pos _)
      simp [Set.indicator_of_notMem hnot]
    simp [hzero, ← hx0]
  · have hleM : -Real.log M ≤ -Real.log (g x) := neg_le_neg (Real.log_le_log hxpos (hgM x))
    have hae : (fun a : ℝ => ENNReal.ofReal (Real.exp (-a)) * S.indicator (1 : ℝ × Vec m → ℝ≥0∞) (a, x)) =ᵐ[volume.restrict (Set.Ioi (-Real.log M))]
        (Set.Ioi (-Real.log (g x))).indicator (fun a => ENNReal.ofReal (Real.exp (-a))) := by
      have hpt : ∀ a : ℝ, a ≠ -Real.log (g x) →
          ENNReal.ofReal (Real.exp (-a)) * S.indicator (1 : ℝ × Vec m → ℝ≥0∞) (a, x) =
            (Set.Ioi (-Real.log (g x))).indicator (fun a => ENNReal.ofReal (Real.exp (-a))) a := by
        intro a hne
        have hiff : (a, x) ∈ S ↔ -Real.log (g x) ≤ a := by
          change Real.exp (-a) ≤ g x ↔ -Real.log (g x) ≤ a
          rw [← Real.log_le_log_iff (Real.exp_pos _) hxpos, Real.log_exp]
          constructor <;> intro h <;> linarith
        by_cases hgt : -Real.log (g x) < a
        · have hmem : (a, x) ∈ S := hiff.mpr hgt.le
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
        · have hnot : (a, x) ∉ S := fun h => hgt (lt_of_le_of_ne (hiff.mp h) (Ne.symm hne))
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem (show a ∉ Set.Ioi (-Real.log (g x)) from hgt)]
      have hcompl : volume ({-Real.log (g x)} : Set ℝ) = 0 := Real.volume_singleton
      have hnull : (volume.restrict (Set.Ioi (-Real.log M))) ({-Real.log (g x)} : Set ℝ) = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans hcompl.le) bot_le
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun a ha => ?_) hnull
      simp only [Set.mem_singleton_iff]
      by_contra hne
      exact ha (hpt a hne)
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_left hleM, lintegral_exp_neg_Ioi, neg_neg, Real.exp_log hxpos]

/-- Layer-cake shadow bound for `projPrefix d (Q '' K_a)` directly from `thm_5_1_rotated`. -/
private lemma layer_projPrefix_add_le {C_prof : ℝ}
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C_prof * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k)
    {d j : ℕ} (hj : 1 ≤ j)
    {f : Vec (d + j) → ℝ} (hf : IsotropicLogConcave f)
    {Q : Matrix (Fin (d + j)) (Fin (d + j)) ℝ} (hQ : IsOrthogonalMatrix Q)
    {M : ℝ} (hM : 0 < M) (hMle : ∀ x, f x ≤ M) :
    (∫⁻ a in Set.Ioi (-Real.log M),
      ENNReal.ofReal (Real.exp (-a)) *
        volume (projPrefix d (Nat.le_add_right d j) '' (Q.mulVec '' {x : Vec (d + j) | Real.exp (-a) ≤ f x}))) ≤
      ENNReal.ofReal ((C_prof * Real.sqrt (((d + j : ℕ) : ℝ) / (j : ℝ))) ^ j) := by
  let g : Vec d × Vec j → ℝ := fun z => rotateDensity Q f (coordJoin z.1 z.2)
  have hg_lc : LogConcaveDensity (g ∘ coordSplit d j) := by
    have heq : g ∘ coordSplit d j = rotateDensity Q f := by
      funext x; simp only [Function.comp_apply, g, coordJoin_coordSplit]
    rw [heq]; exact hQ.rotateDensity_logConcave hf.logLaw
  have hbdd : ∀ y : Vec d, BddAbove (Set.range fun z : Vec j => g (y, z)) := fun y =>
    ⟨M, Set.forall_mem_range.mpr fun z => hMle _⟩
  have hshad_nn : ∀ y : Vec d, 0 ≤ shadowProfile g y := fun y =>
    (hf.logLaw.nonneg _).trans (le_ciSup (hbdd y) 0)
  have hshad_leM : ∀ y : Vec d, shadowProfile g y ≤ M := fun y =>
    ciSup_le fun z => hMle _
  have hsub : ∀ a : ℝ,
      projPrefix d (Nat.le_add_right d j) '' (Q.mulVec '' {x : Vec (d + j) | Real.exp (-a) ≤ f x}) ⊆
        {y : Vec d | Real.exp (-a) ≤ shadowProfile g y} := by
    intro a y hy
    rcases hy with ⟨u, ⟨x, hx, rfl⟩, rfl⟩
    change Real.exp (-a) ≤ shadowProfile g (projPrefix d (Nat.le_add_right d j) (Q.mulVec x))
    set z : Vec j := (coordSplit d j (Q.mulVec x)).2
    have hjoin : coordJoin (projPrefix d (Nat.le_add_right d j) (Q.mulVec x)) z = Q.mulVec x := by
      have hp : projPrefix d (Nat.le_add_right d j) (Q.mulVec x) = (coordSplit d j (Q.mulVec x)).1 := by
        funext i; rfl
      rw [hp]; exact coordJoin_coordSplit (Q.mulVec x)
    have hgx : g (projPrefix d (Nat.le_add_right d j) (Q.mulVec x), z) = f x := by
      dsimp only [g, rotateDensity]
      rw [hjoin, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    exact (show Real.exp (-a) ≤ f x from hx).trans (hgx ▸ le_ciSup (hbdd _) z)
  calc (∫⁻ a in Set.Ioi (-Real.log M),
        ENNReal.ofReal (Real.exp (-a)) *
          volume (projPrefix d (Nat.le_add_right d j) '' (Q.mulVec '' {x : Vec (d + j) | Real.exp (-a) ≤ f x})))
      ≤ ∫⁻ a in Set.Ioi (-Real.log M),
          ENNReal.ofReal (Real.exp (-a)) * volume {y : Vec d | Real.exp (-a) ≤ shadowProfile g y} :=
        lintegral_mono fun a => mul_le_mul_right (measure_mono (hsub a)) _
    _ = ∫⁻ y : Vec d, ENNReal.ofReal (shadowProfile g y) :=
        layer_cake_of_bdd (shadowProfile_upperSemicontinuous hg_lc).measurable hshad_nn hM hshad_leM
    _ = ENNReal.ofReal (shadowIntegral g) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_shadowProfile hg_lc) (.of_forall hshad_nn)).symm
    _ ≤ ENNReal.ofReal ((C_prof * Real.sqrt (((d + j : ℕ) : ℝ) / (j : ℝ))) ^ j) :=
        ENNReal.ofReal_le_ofReal (hprof d j hj f hf Q hQ)

private lemma layer_projPrefix_le {C_prof : ℝ}
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C_prof * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k)
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsOrthogonalMatrix Q)
    {M : ℝ} (hM : 0 < M) (hMle : ∀ x, f x ≤ M) :
    (∫⁻ a in Set.Ioi (-Real.log M),
      ENNReal.ofReal (Real.exp (-a)) *
        volume (projPrefix (n - j) (Nat.sub_le n j) '' (Q.mulVec '' {x : Vec n | Real.exp (-a) ≤ f x}))) ≤
      ENNReal.ofReal ((C_prof * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ j) := by
  obtain ⟨d, hd⟩ : ∃ d, n = d + j := ⟨n - j, (Nat.sub_add_cancel hjn).symm⟩
  subst hd
  simp_rw [volume_projPrefix_congr (Nat.add_sub_cancel d j) (Nat.sub_le (d + j) j) (Nat.le_add_right d j)]
  exact layer_projPrefix_add_le hprof hj1 hf hQ hM hMle

/-- Elementary Stirling bound `j^j ≤ e^j * j!`. -/
private lemma pow_le_exp_mul_factorial : ∀ j : ℕ, (j : ℝ) ^ j ≤ Real.exp (j : ℝ) * (j.factorial : ℝ)
  | 0 => by simp
  | j + 1 => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [Nat.zero_add, Nat.cast_one, one_pow, Nat.factorial_one, mul_one]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    · have ih := pow_le_exp_mul_factorial j
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      have h1 : (1 + 1 / (j : ℝ)) ^ j ≤ Real.exp 1 := by
        have hstep := Real.add_one_le_exp (1 / (j : ℝ))
        have hpow := pow_le_pow_left₀ (by positivity) hstep j
        rw [← Real.exp_natCast_mul] at hpow
        have hmul : (j : ℝ) * (1 / (j : ℝ)) = 1 := mul_one_div_cancel hjpos.ne'
        simpa only [add_comm (1 / (j : ℝ)) 1, hmul] using hpow
      have hrat : ((j + 1 : ℕ) : ℝ) ^ (j + 1) =
          (1 + 1 / (j : ℝ)) ^ j * ((j + 1 : ℕ) : ℝ) * (j : ℝ) ^ j := by
        rw [pow_succ]
        have hbase : ((j + 1 : ℕ) : ℝ) = (1 + 1 / (j : ℝ)) * (j : ℝ) := by
          push_cast; field_simp [hjpos.ne']
        calc ((j + 1 : ℕ) : ℝ) ^ j * ((j + 1 : ℕ) : ℝ)
            = ((1 + 1 / (j : ℝ)) * (j : ℝ)) ^ j * ((j + 1 : ℕ) : ℝ) := by rw [hbase]
          _ = (1 + 1 / (j : ℝ)) ^ j * ((j + 1 : ℕ) : ℝ) * (j : ℝ) ^ j := by rw [mul_pow]; ring
      rw [hrat, Nat.factorial_succ]
      push_cast
      rw [Real.exp_add]
      have hnn : (0 : ℝ) ≤ ((j + 1 : ℝ)) * (j : ℝ) ^ j := by positivity
      calc (1 + 1 / (j : ℝ)) ^ j * ((j : ℝ) + 1) * (j : ℝ) ^ j
          = (1 + 1 / (j : ℝ)) ^ j * (((j : ℝ) + 1) * (j : ℝ) ^ j) := by ring
        _ ≤ Real.exp 1 * (((j : ℝ) + 1) * (Real.exp (j : ℝ) * (j.factorial : ℝ))) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left ih (by positivity)) hnn (Real.exp_pos 1).le
        _ = Real.exp (j : ℝ) * Real.exp 1 * (((j : ℝ) + 1) * (j.factorial : ℝ)) := by ring

private lemma choose_le_pow_div_factorial (m j : ℕ) :
    (m.choose j : ℝ) ≤ (m : ℝ) ^ j / (j.factorial : ℝ) := by
  have hnat : j.factorial * m.choose j ≤ m ^ j := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m j
  have hreal : (j.factorial : ℝ) * (m.choose j : ℝ) ≤ (m : ℝ) ^ j := by exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  rw [le_div_iff₀ hfac_pos, mul_comm]
  exact hreal

/-- Elementary exponential-Weibull moment bound:
`∫_{t > 0} e^{-t} (t^{1/q})^j dt ≤ (4 j^{1/q})^j` for `q ≥ 1` and `j ≥ 1`. -/
private lemma exp_rpow_moment_le {q : ℝ} (hq : 1 ≤ q) {j : ℕ} (hj : 1 ≤ j) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal ((t ^ (1 / q)) ^ j)) ≤
      ENNReal.ofReal ((4 * (j : ℝ) ^ (1 / q)) ^ j) := by
  have hq_pos : 0 < q := by linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  set s : ℝ := (j : ℝ) / q
  have hs_pos : 0 < s := div_pos hj_pos hq_pos
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal ((t ^ (1 / q)) ^ j) ≤
        ENNReal.ofReal ((2 * s) ^ s) * ENNReal.ofReal (Real.exp (-(t / 2))) := by
    intro t ht
    have ht_pos : 0 < t := ht
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : (t ^ (1 / q)) ^ j = t ^ s := by
      rw [← Real.rpow_natCast (t ^ (1 / q)), ← Real.rpow_mul ht_pos.le]
      congr 1; dsimp [s]; ring
    rw [hpow, show Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) by
      rw [← Real.exp_add]; congr 1; ring]
    have hpeak : Real.exp (-(t / 2)) * t ^ s ≤ (2 * s) ^ s := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos ht_pos (by positivity : 0 < 2 * s))
      rw [Real.log_div ht_pos.ne' (by positivity)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hs_pos.le
      have hcancel : s * (t / (2 * s) - 1) = t / 2 - s := by field_simp [hs_pos.ne']
      have hineq : -(t / 2) + s * Real.log t ≤ s * Real.log (2 * s) := by linarith
      have hexp := Real.exp_le_exp.mpr hineq
      rw [Real.exp_add, Real.rpow_def_of_pos ht_pos, Real.rpow_def_of_pos (by positivity : 0 < 2 * s),
        mul_comm (Real.log t) s, mul_comm (Real.log (2 * s)) s] at *
      exact hexp
    calc Real.exp (-(t / 2)) * Real.exp (-(t / 2)) * t ^ s
        = (Real.exp (-(t / 2)) * t ^ s) * Real.exp (-(t / 2)) := by ring
      _ ≤ (2 * s) ^ s * Real.exp (-(t / 2)) :=
          mul_le_mul_of_nonneg_right hpeak (Real.exp_pos _).le
  have hhalf_int : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t / 2)))) = ENNReal.ofReal 2 := by
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-(t / 2))) (Set.Ioi 0) volume := by
      simpa [show ∀ t : ℝ, -(t / 2) = (-1 / 2) * t by intro t; ring] using
        integrableOn_exp_mul_Ioi (show (-1 / 2 : ℝ) < 0 by norm_num) 0
    have hval : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t / 2))) = 2 := by
      have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => -2 * Real.exp (-(x / 2))) (Real.exp (-(t / 2))) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -(x / 2)) (-1 / 2) t := by
          simpa [Pi.neg_def, neg_div] using ((hasDerivAt_id t).div_const 2).neg
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x / 2))) (Real.exp (-(t / 2)) * (-1 / 2)) t :=
          (Real.hasDerivAt_exp _).comp t h1
        have h3 := h2.const_mul (-2 : ℝ)
        convert h3 using 1; ring
      have htend : Tendsto (fun x : ℝ => -2 * Real.exp (-(x / 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => -(x / 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-2 : ℝ)
      have hcont : ContinuousWithinAt (fun x : ℝ => -2 * Real.exp (-(x / 2))) (Set.Ici 0) 0 := by
        fun_prop
      have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
      simp only [zero_div, neg_zero, Real.exp_zero, mul_one, sub_neg_eq_add, zero_add] at h
      exact h
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => (Real.exp_pos _).le), hval]
  calc (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal ((t ^ (1 / q)) ^ j))
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((2 * s) ^ s) * ENNReal.ofReal (Real.exp (-(t / 2))) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal ((2 * s) ^ s) * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t / 2))) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
    _ = ENNReal.ofReal ((2 * s) ^ s * 2) := by
        rw [hhalf_int, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((4 * (j : ℝ) ^ (1 / q)) ^ j) := by
        apply ENNReal.ofReal_le_ofReal
        have h2j : (2 : ℝ) ≤ 2 ^ j := by
          calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
        have hs_le : 2 * s ≤ 2 * (j : ℝ) := by
          dsimp [s]
          have : (j : ℝ) / q ≤ (j : ℝ) := div_le_self hj_pos.le hq
          linarith
        have hpow_le : (2 * s) ^ s ≤ (2 * (j : ℝ) ^ (1 / q)) ^ j := by
          calc (2 * s) ^ s
              ≤ (2 * (j : ℝ)) ^ s := Real.rpow_le_rpow (by positivity) hs_le hs_pos.le
            _ = (2 * (j : ℝ)) ^ ((1 / q) * (j : ℝ)) := by congr 1; dsimp [s]; ring
            _ = ((2 * (j : ℝ)) ^ (1 / q)) ^ j := by
                rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
            _ = (2 ^ (1 / q) * (j : ℝ) ^ (1 / q)) ^ j := by
                rw [Real.mul_rpow (by norm_num) hj_pos.le]
            _ ≤ (2 * (j : ℝ) ^ (1 / q)) ^ j := by
                refine pow_le_pow_left₀ (by positivity) ?_ j
                have h2q : (2 : ℝ) ^ (1 / q) ≤ 2 := by
                  calc (2 : ℝ) ^ (1 / q) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hq_pos).mpr hq)
                    _ = 2 := Real.rpow_one 2
                exact mul_le_mul_of_nonneg_right h2q (by positivity)
        calc (2 * s) ^ s * 2
            ≤ (2 * (j : ℝ) ^ (1 / q)) ^ j * 2 ^ j := mul_le_mul hpow_le h2j (by norm_num) (by positivity)
          _ = (4 * (j : ℝ) ^ (1 / q)) ^ j := by rw [← mul_pow]; congr 1; ring

/-- `L^p` / `L^∞` supremum-convolution envelope of `f` at scale `lam > 0`. -/
def lpEnvelope {n : ℕ} (p : ℝ≥0∞) (lam : ℝ) (f : Vec n → ℝ) (y : Vec n) : ℝ :=
  if p = ∞ then
    ⨆ x : Vec n, f x * (if euclidNorm (y - x) ≤ lam then 1 else 0)
  else
    ⨆ x : Vec n, f x * Real.exp (-((euclidNorm (y - x) / lam) ^ p.toReal))

/-- Basic regularity of `lpEnvelope`: measurability, nonnegativity, upper bound by mode, and `f ≤ Q`. -/
private lemma lpEnvelope_props {n : ℕ} (hn : 1 ≤ n) {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    Measurable (lpEnvelope p lam f) ∧
    (∀ y, 0 ≤ lpEnvelope p lam f y) ∧
    (∃ M, ∀ y, lpEnvelope p lam f y ≤ M) ∧
    (∀ y, f y ≤ lpEnvelope p lam f y) := by
  obtain ⟨z₀, hz₀_pos, hMle⟩ := hf.mode
  have hnorm_le_euclid : ∀ z : Vec n, ‖z‖ ≤ euclidNorm z := fun z => by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i : Fin n => ‖z i‖)
    have hpi : ‖z‖ = |z i| := by
      rw [Pi.norm_def]
      have : (Finset.univ.sup fun j : Fin n => ‖z j‖₊) = ‖z i‖₊ := by
        apply le_antisymm
        · refine Finset.sup_le fun j _ => ?_
          have hle : ‖z j‖ ≤ ‖z i‖ := hi ▸ Finset.le_sup' (fun j => ‖z j‖) (Finset.mem_univ j)
          exact_mod_cast hle
        · exact Finset.le_sup (f := fun j : Fin n => ‖z j‖₊) (Finset.mem_univ i)
      rw [this]; rfl
    rw [hpi, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hcont_enorm : Continuous (euclidNorm (n := n)) := by
    unfold euclidNorm euclidNormSq; fun_prop
  by_cases hpinf : p = ∞
  · subst hpinf
    let w : Vec n → ℝ := fun z => if euclidNorm z ≤ lam then 1 else 0
    have hw_nn : ∀ z, 0 ≤ w z := fun z => by dsimp [w]; split_ifs <;> norm_num
    have hw_le1 : ∀ z, w z ≤ 1 := fun z => by dsimp [w]; split_ifs <;> norm_num
    have hw_usc : UpperSemicontinuous w := by
      rw [upperSemicontinuous_iff_isClosed_preimage]
      intro t
      change IsClosed {z : Vec n | t ≤ w z}
      by_cases ht0 : t ≤ 0
      · have : {z : Vec n | t ≤ w z} = Set.univ := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact ht0.trans (hw_nn z)
        rw [this]; exact isClosed_univ
      · by_cases ht1 : t ≤ 1
        · have : {z : Vec n | t ≤ w z} = {z : Vec n | euclidNorm z ≤ lam} := by
            ext z; simp only [Set.mem_ofPred_eq, w]
            split_ifs with h <;> constructor <;> intro hz
            · exact h
            · exact ht1
            · linarith
            · exact absurd hz h
          rw [this]; exact isClosed_le hcont_enorm continuous_const
        · have : {z : Vec n | t ≤ w z} = ∅ := by
            ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact not_le.mpr (lt_of_le_of_lt (hw_le1 z) (not_le.mp ht1))
          rw [this]; exact isClosed_empty
    have hw_vanish : ∀ ε > 0, ∃ R : ℝ, ∀ z : Vec n, R < ‖z‖ → w z < ε := fun ε hε => by
      refine ⟨lam, fun z hz => ?_⟩
      have hgt : lam < euclidNorm z := lt_of_lt_of_le hz (hnorm_le_euclid z)
      simpa [w, not_le.mpr hgt] using hε
    have hQ_eq : lpEnvelope ∞ lam f = fun y => ⨆ x : Vec n, f x * w (y - x) := by
      funext y; simp [lpEnvelope, w]
    have hQ_usc : UpperSemicontinuous (lpEnvelope ∞ lam f) := by
      rw [hQ_eq]; exact supConv_upperSemicontinuous hf hw_nn hw_le1 hw_usc hw_vanish
    have hbdd : ∀ y, BddAbove (Set.range fun x : Vec n => f x * w (y - x)) := fun y =>
      ⟨f z₀, Set.forall_mem_range.mpr fun x =>
        (mul_le_of_le_one_right (hf.nonneg x) (hw_le1 _)).trans (hMle x)⟩
    refine ⟨hQ_usc.measurable, fun y => ?_, ⟨f z₀, fun y => ?_⟩, fun y => ?_⟩
    · rw [hQ_eq]; exact (mul_nonneg (hf.nonneg y) (hw_nn _)).trans (le_ciSup (hbdd y) y)
    · rw [hQ_eq]; exact ciSup_le fun x => (mul_le_of_le_one_right (hf.nonneg x) (hw_le1 _)).trans (hMle x)
    · rw [hQ_eq]
      have h0 : f y * w (y - y) = f y := by
        have hzero : euclidNorm (0 : Vec n) = 0 := by simp [euclidNorm, euclidNormSq]
        simp [w, sub_self, hzero, hlam.le]
      rw [← h0]; exact le_ciSup (hbdd y) y
  · have hq1 : 1 ≤ p.toReal := by
      have h1 := ENNReal.toReal_mono hpinf hp
      simpa using h1
    have hq_pos : 0 < p.toReal := by linarith
    let w : Vec n → ℝ := fun z => Real.exp (-((euclidNorm z / lam) ^ p.toReal))
    have hw_nn : ∀ z, 0 ≤ w z := fun z => (Real.exp_pos _).le
    have hw_le1 : ∀ z, w z ≤ 1 := fun z => Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (euclidNorm z / lam) ^ p.toReal := Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg z) hlam.le) _
      linarith)
    have hw_cont : Continuous w :=
      Real.continuous_exp.comp ((Continuous.rpow_const (hcont_enorm.div_const lam) fun _ => Or.inr hq_pos.le).neg)
    have hw_vanish : ∀ ε > 0, ∃ R : ℝ, ∀ z : Vec n, R < ‖z‖ → w z < ε := fun ε hε => by
      refine ⟨lam * (|Real.log ε| + 1), fun z hz => ?_⟩
      have heu : lam * (|Real.log ε| + 1) < euclidNorm z := lt_of_lt_of_le hz (hnorm_le_euclid z)
      have hdiv : |Real.log ε| + 1 < euclidNorm z / lam := (lt_div_iff₀ hlam).mpr (by linarith)
      have hge1 : 1 ≤ euclidNorm z / lam := by linarith [abs_nonneg (Real.log ε)]
      have hpow : euclidNorm z / lam ≤ (euclidNorm z / lam) ^ p.toReal := by
        calc euclidNorm z / lam = (euclidNorm z / lam) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (euclidNorm z / lam) ^ p.toReal := Real.rpow_le_rpow_of_exponent_le hge1 hq1
      have hexp : -((euclidNorm z / lam) ^ p.toReal) < Real.log ε := by linarith [neg_abs_le (Real.log ε)]
      calc w z = Real.exp (-((euclidNorm z / lam) ^ p.toReal)) := rfl
        _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr hexp
        _ = ε := Real.exp_log hε
    have hQ_eq : lpEnvelope p lam f = fun y => ⨆ x : Vec n, f x * w (y - x) := by
      funext y; simp [lpEnvelope, hpinf, w]
    have hQ_usc : UpperSemicontinuous (lpEnvelope p lam f) := by
      rw [hQ_eq]; exact supConv_upperSemicontinuous hf hw_nn hw_le1 hw_cont.upperSemicontinuous hw_vanish
    have hbdd : ∀ y, BddAbove (Set.range fun x : Vec n => f x * w (y - x)) := fun y =>
      ⟨f z₀, Set.forall_mem_range.mpr fun x =>
        (mul_le_of_le_one_right (hf.nonneg x) (hw_le1 _)).trans (hMle x)⟩
    refine ⟨hQ_usc.measurable, fun y => ?_, ⟨f z₀, fun y => ?_⟩, fun y => ?_⟩
    · rw [hQ_eq]; exact (mul_nonneg (hf.nonneg y) (hw_nn _)).trans (le_ciSup (hbdd y) y)
    · rw [hQ_eq]; exact ciSup_le fun x => (mul_le_of_le_one_right (hf.nonneg x) (hw_le1 _)).trans (hMle x)
    · rw [hQ_eq]
      have h0 : f y * w (y - y) = f y := by
        have hzero : euclidNorm (0 : Vec n) = 0 := by simp [euclidNorm, euclidNormSq]
        simp [w, sub_self, hzero, Real.zero_rpow hq_pos.ne']
      rw [← h0]; exact le_ciSup (hbdd y) y

/-- Closedness (hence measurability) of the level-Minkowski-sum graph
`{(a, r, y) | 0 ≤ r ∧ y ∈ {x | exp(-a) ≤ f x} + r • Z}` for compact `Z`. -/
private lemma closed_level_add_smul {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {Z : Set (Vec n)} (hZ_comp : IsCompact Z) :
    IsClosed {p : (ℝ × ℝ) × Vec n | 0 ≤ p.1.2 ∧ p.2 ∈ {x : Vec n | Real.exp (-p.1.1) ≤ f x} + p.1.2 • Z} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hseq htend
  have ha_tend : Tendsto (fun m => (seq m).1.1) atTop (𝓝 p.1.1) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp htend
  have hr_tend : Tendsto (fun m => (seq m).1.2) atTop (𝓝 p.1.2) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp htend
  have hy_tend : Tendsto (fun m => (seq m).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp htend
  have hr_nn : 0 ≤ p.1.2 := ge_of_tendsto' hr_tend fun m => (hseq m).1
  -- Extract `x m ∈ K_{a m}` and `z m ∈ Z` with `y m = x m + r m • z m`.
  have hex : ∀ m, ∃ x z : Vec n, Real.exp (-(seq m).1.1) ≤ f x ∧ z ∈ Z ∧ (seq m).2 = x + (seq m).1.2 • z := by
    intro m
    obtain ⟨x, hx, u, ⟨z, hz, rfl⟩, hy⟩ := (hseq m).2
    exact ⟨x, z, hx, hz, hy.symm⟩
  choose x z hx hz hxy using hex
  -- Eventually `a m ≤ p.1.1 + 1`, so `x m` lies in the compact set `K_{p.1.1 + 1}`.
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha_tend.eventually (gt_mem_nhds (lt_add_one p.1.1)))
  let K_hi : Set (Vec n) := {u : Vec n | Real.exp (-(p.1.1 + 1)) ≤ f u}
  have hK_hi_comp : IsCompact K_hi :=
    LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave (Real.exp_pos _)
  have hmem_prod : ∀ m, (x (m + N), z (m + N)) ∈ K_hi ×ˢ Z := fun m => by
    refine ⟨?_, hz (m + N)⟩
    have hle : (seq (m + N)).1.1 ≤ p.1.1 + 1 := (hN (m + N) (Nat.le_add_left N m)).le
    exact (Real.exp_le_exp.mpr (neg_le_neg hle)).trans (hx (m + N))
  obtain ⟨⟨x₀, z₀⟩, ⟨_, hz₀Z⟩, φ, hφ_mono, hφ_tend⟩ :=
    (hK_hi_comp.prod hZ_comp).tendsto_subseq hmem_prod
  have hx_tend : Tendsto (fun m => x (φ m + N)) atTop (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hz_tend : Tendsto (fun m => z (φ m + N)) atTop (𝓝 z₀) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hshift_tend : Tendsto (fun m => φ m + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
  have hy_eq : p.2 = x₀ + p.1.2 • z₀ := by
    have h1 : Tendsto (fun m => (seq (φ m + N)).2) atTop (𝓝 p.2) := hy_tend.comp hshift_tend
    have h2 : Tendsto (fun m => x (φ m + N) + (seq (φ m + N)).1.2 • z (φ m + N)) atTop (𝓝 (x₀ + p.1.2 • z₀)) :=
      hx_tend.add ((hr_tend.comp hshift_tend).smul hz_tend)
    have h12 : (fun m => (seq (φ m + N)).2) = fun m => x (φ m + N) + (seq (φ m + N)).1.2 • z (φ m + N) :=
      funext fun m => hxy (φ m + N)
    rw [h12] at h1
    exact tendsto_nhds_unique h1 h2
  have hx₀_mem : Real.exp (-p.1.1) ≤ f x₀ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hfc, hce⟩ := exists_between hlt
    have h1 : ∀ᶠ m in atTop, f (x (φ m + N)) < c := hx_tend.eventually (hf.upper x₀ c hfc)
    have h2 : ∀ᶠ m in atTop, c < Real.exp (-(seq (φ m + N)).1.1) :=
      (ha_tend.comp hshift_tend).eventually
        ((isOpen_lt continuous_const (Real.continuous_exp.comp continuous_neg)).mem_nhds hce)
    obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
    linarith [hx (φ m + N)]
  exact ⟨hr_nn, ⟨x₀, hx₀_mem, p.1.2 • z₀, ⟨z₀, hz₀Z, rfl⟩, hy_eq.symm⟩⟩

/-- **Core `L^p` / `L^∞` envelope integral bound** from `thm_5_1_rotated`, using the Rademacher
zonotope volume expansion and layer-cake integration. -/
private lemma lpEnvelope_integral_bound
    {C_prof : ℝ} (hC_prof : 0 < C_prof)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C_prof * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k)
    {n : ℕ} (hn : 1 ≤ n) {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    let C₂ := max 1 (8 * Real.sqrt 3 * Real.exp 1 * C_prof)
    let u := (n : ℝ) * lam
    let α : ℝ := if p = ∞ then (3 : ℝ) / 2 else (3 : ℝ) / 2 - 1 / p.toReal
    Integrable (lpEnvelope p lam f) volume ∧
    0 < ∫ y, lpEnvelope p lam f y ∧
    (∫ y, lpEnvelope p lam f y) ≤ 1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j := by
  set C₂ : ℝ := max 1 (8 * Real.sqrt 3 * Real.exp 1 * C_prof)
  set u : ℝ := (n : ℝ) * lam
  set α : ℝ := if p = ∞ then (3 : ℝ) / 2 else (3 : ℝ) / 2 - 1 / p.toReal
  have hC₂_ge : 8 * Real.sqrt 3 * Real.exp 1 * C_prof ≤ C₂ := le_max_right _ _
  obtain ⟨z₀, hz₀_pos, hMle⟩ := hf.logLaw.mode
  set M : ℝ := f z₀
  have hM : 0 < M := hz₀_pos
  obtain ⟨hQm, hQnn, _, hf_leQ⟩ := lpEnvelope_props hn hf.logLaw hp hlam
  -- Rademacher zonotope & fixed volume expansion terms
  obtain ⟨hrad_len, hrad_norm, hball_sub⟩ := rademacherList_props n
  set Z : Set (Vec n) := zonotope (rademacherList n)
  have hZ_comp : IsCompact Z := zonotope_compact _
  set L : ℝ := Real.sqrt 3 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ n
  obtain ⟨terms, hok, hwt, hvol⟩ := zonotope_volume_expansion n (rademacherList n) L (by positivity) hrad_norm
  -- Superlevels `K_a` are compact and convex for all `a ∈ ℝ`.
  let K : ℝ → Set (Vec n) := fun a => {x : Vec n | Real.exp (-a) ≤ f x}
  have hK_comp : ∀ a : ℝ, IsCompact (K a) := fun a =>
    LogConcaveEntropy278.compact_superlevel hf.logLaw.nonneg hf.logLaw.mass hf.logLaw.upper
      hf.logLaw.concave (Real.exp_pos _)
  have hK_conv : ∀ a : ℝ, Convex ℝ (K a) := fun a x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hc12 => by
    have hf1 : 0 < f x₁ := lt_of_lt_of_le (Real.exp_pos _) hx₁
    have hf2 : 0 < f x₂ := lt_of_lt_of_le (Real.exp_pos _) hx₂
    have hf12 : 0 < f (c₁ • x₁ + c₂ • x₂) := hf.logLaw.concave.1 hf1 hf2 hc₁ hc₂ hc12
    have hlog := hf.logLaw.concave.2 hf1 hf2 hc₁ hc₂ hc12
    simp only [smul_eq_mul] at hlog
    have h1 : -a ≤ Real.log (f x₁) := by
      have := Real.log_le_log (Real.exp_pos _) hx₁; rwa [Real.log_exp] at this
    have h2 : -a ≤ Real.log (f x₂) := by
      have := Real.log_le_log (Real.exp_pos _) hx₂; rwa [Real.log_exp] at this
    have hcomb : -a ≤ Real.log (f (c₁ • x₁ + c₂ • x₂)) := by
      have ha_eq : c₁ * (-a) + c₂ * (-a) = -a := by rw [← add_mul, hc12, one_mul]
      nlinarith
    have hexp := Real.exp_le_exp.mpr hcomb
    rwa [Real.exp_log hf12] at hexp
  have hexp_meas : Measurable (fun a : ℝ => ENNReal.ofReal (Real.exp (-a))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable
  -- Bound the `j`-th term's `a`-integral using `hwt` and `layer_projPrefix_le`.
  have hterm_a_bound : ∀ j ∈ Finset.Icc 1 n, (hj : j ≤ n) →
      (∫⁻ a in Set.Ioi (-Real.log M),
        ENNReal.ofReal (Real.exp (-a)) *
          ((terms j).map fun q => ENNReal.ofReal q.1 *
            volume (projPrefix (n - j) (Nat.sub_le n j) '' (q.2.mulVec '' K a))).sum) ≤
      ENNReal.ofReal ((2 * Real.sqrt 3 * Real.exp 1 * C_prof * (n : ℝ) / (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j) := by
    intro j hj hj_le
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    -- Push `∫⁻ a` inside the finite list sum!
    have hpush : ∀ (l : List (ℝ × Matrix (Fin n) (Fin n) ℝ)),
        (∀ q ∈ l, 0 ≤ q.1 ∧ IsOrthogonalMatrix q.2) →
        (∫⁻ a in Set.Ioi (-Real.log M),
          ENNReal.ofReal (Real.exp (-a)) *
            (l.map fun q => ENNReal.ofReal q.1 *
              volume (projPrefix (n - j) (Nat.sub_le n j) '' (q.2.mulVec '' K a))).sum) ≤
          ENNReal.ofReal ((l.map Prod.fst).sum * (C_prof * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ j) := by
      intro l hl
      induction l with
      | nil => simp
      | cons q l' ih =>
        obtain ⟨hq1, hq2⟩ := hl q (List.mem_cons_self ..)
        have hl' : ∀ q' ∈ l', 0 ≤ q'.1 ∧ IsOrthogonalMatrix q'.2 := fun q' hq' =>
          hl q' (List.mem_cons_of_mem q hq')
        have hsum_nn : 0 ≤ (l'.map Prod.fst).sum := List.sum_nonneg fun x hx => by
          simp only [List.mem_map] at hx; obtain ⟨q', hq', rfl⟩ := hx; exact (hl' q' hq').1
        have hstep : ∀ a : ℝ,
            ENNReal.ofReal (Real.exp (-a)) *
              (((q :: l').map fun p => ENNReal.ofReal p.1 *
                volume (projPrefix (n - j) (Nat.sub_le n j) '' (p.2.mulVec '' K a))).sum) =
            ENNReal.ofReal q.1 * (ENNReal.ofReal (Real.exp (-a)) *
              volume (projPrefix (n - j) (Nat.sub_le n j) '' (q.2.mulVec '' K a))) +
            ENNReal.ofReal (Real.exp (-a)) *
              ((l'.map fun p => ENNReal.ofReal p.1 *
                volume (projPrefix (n - j) (Nat.sub_le n j) '' (p.2.mulVec '' K a))).sum) := fun a => by
          simp only [List.map_cons, List.sum_cons, mul_add]
          congr 1; ring
        simp_rw [hstep]
        -- Note: `lintegral_add_left'` needs measurability? Use `lintegral_mono`? No, `lintegral_add_left_le`?
        -- Actually `a ↦ volume (projPrefix ... (K a))` is MONOTONE (hence measurable!) since `K a` is monotone in `a`!
        have hvol_meas : ∀ (Q : Matrix (Fin n) (Fin n) ℝ),
            Measurable (fun a : ℝ => volume (projPrefix (n - j) (Nat.sub_le n j) '' (Q.mulVec '' K a))) := fun Q => by
          refine Monotone.measurable fun a₁ a₂ ha => measure_mono ?_
          refine Set.image_mono (Set.image_mono fun x hx => ?_)
          exact (Real.exp_le_exp.mpr (neg_le_neg ha)).trans hx
        have hm1 : Measurable (fun a : ℝ => ENNReal.ofReal (Real.exp (-a)) *
            volume (projPrefix (n - j) (Nat.sub_le n j) '' (q.2.mulVec '' K a))) :=
          hexp_meas.mul (hvol_meas q.2)
        have hm2 : Measurable (fun a : ℝ => ENNReal.ofReal q.1 * (ENNReal.ofReal (Real.exp (-a)) *
            volume (projPrefix (n - j) (Nat.sub_le n j) '' (q.2.mulVec '' K a)))) :=
          measurable_const.mul hm1
        rw [lintegral_add_left hm2, lintegral_const_mul _ hm1]
        have hhead := layer_projPrefix_le hprof hj1 hj_le hf hq2 hM hMle
        calc ENNReal.ofReal q.1 * (∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) *
                volume (projPrefix (n - j) (Nat.sub_le n j) '' (q.2.mulVec '' K a))) +
              (∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) *
                ((l'.map fun p => ENNReal.ofReal p.1 *
                  volume (projPrefix (n - j) (Nat.sub_le n j) '' (p.2.mulVec '' K a))).sum))
            ≤ ENNReal.ofReal q.1 * ENNReal.ofReal ((C_prof * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ j) +
                ENNReal.ofReal ((l'.map Prod.fst).sum * (C_prof * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ j) :=
              add_le_add (mul_le_mul_right hhead _) (ih hl')
          _ = ENNReal.ofReal (((q :: l').map Prod.fst).sum * (C_prof * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ j) := by
              rw [← ENNReal.ofReal_mul hq1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              simp only [List.map_cons, List.sum_cons, add_mul]
    refine (hpush (terms j) (hok j hj)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hwt_j : ((terms j).map Prod.fst).sum ≤ (2 * Real.sqrt 3 * Real.sqrt (n : ℝ)) ^ j / (j.factorial : ℝ) := by
      calc ((terms j).map Prod.fst).sum
          ≤ (2 * L) ^ j * ((rademacherList n).length.choose j : ℝ) := hwt j hj
        _ ≤ (2 * L) ^ j * (((2 ^ n : ℕ) : ℝ) ^ j / (j.factorial : ℝ)) := by
            rw [hrad_len]
            exact mul_le_mul_of_nonneg_left (choose_le_pow_div_factorial (2 ^ n) j) (by positivity)
        _ = (2 * Real.sqrt 3 * Real.sqrt (n : ℝ)) ^ j / (j.factorial : ℝ) := by
            dsimp [L]
            have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
            rw [← mul_div_assoc, ← mul_pow]
            congr 2
            push_cast
            field_simp [h2ne]
    have hfac : (1 : ℝ) / (j.factorial : ℝ) ≤ (Real.exp 1 / (j : ℝ)) ^ j := by
      have h1 := pow_le_exp_mul_factorial j
      have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
      rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hj_pos j), one_mul, ← Real.exp_natCast_mul, mul_one]
      exact h1
    calc ((terms j).map Prod.fst).sum * (C_prof * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ j
        ≤ ((2 * Real.sqrt 3 * Real.sqrt (n : ℝ)) ^ j * (1 / (j.factorial : ℝ))) *
            (C_prof * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ j := by
          rw [mul_one_div]
          exact mul_le_mul_of_nonneg_right hwt_j (by positivity)
      _ ≤ ((2 * Real.sqrt 3 * Real.sqrt (n : ℝ)) ^ j * (Real.exp 1 / (j : ℝ)) ^ j) *
            (C_prof * Real.sqrt ((n : ℝ) / (j : ℝ))) ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity)) (by positivity)
      _ = (2 * Real.sqrt 3 * Real.exp 1 * C_prof * (n : ℝ) / (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j := by
          rw [Real.sqrt_div (Nat.cast_nonneg n), ← mul_pow, ← mul_pow,
            show 2 * Real.sqrt 3 * Real.sqrt (n : ℝ) * (Real.exp 1 / (j : ℝ)) *
                (C_prof * (Real.sqrt (n : ℝ) / Real.sqrt (j : ℝ))) =
              2 * Real.sqrt 3 * Real.exp 1 * C_prof * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) /
                ((j : ℝ) * Real.sqrt (j : ℝ)) by ring,
            Real.mul_self_sqrt (Nat.cast_nonneg n)]
          congr 1
          rw [show (j : ℝ) ^ ((3 : ℝ) / 2) = (j : ℝ) * Real.sqrt (j : ℝ) by
            rw [Real.sqrt_eq_rpow, show (j : ℝ) * (j : ℝ) ^ ((1 : ℝ) / 2) = (j : ℝ) ^ (1 : ℝ) * (j : ℝ) ^ ((1 : ℝ) / 2) by
              rw [Real.rpow_one], ← Real.rpow_add hj_pos]; norm_num]
  -- Helper: `y - x ∈ r • Z` whenever `euclidNorm (y - x) ≤ r` and `0 ≤ r`.
  have hmem_smul_Z : ∀ {r : ℝ} (hr : 0 ≤ r) (v : Vec n), euclidNorm v ≤ r → v ∈ r • Z := by
    intro r hr v hv
    rcases hr.eq_or_lt with rfl | hr_pos
    · have hv0 : v = 0 := by
        have hsq0 : euclidNormSq v = 0 := by
          have h1 : euclidNorm v = 0 := le_antisymm hv (euclidNorm_nonneg v)
          rw [← euclidNorm_sq v, h1, zero_pow (by norm_num)]
        funext i
        have hi : (v i) ^ 2 = 0 := le_antisymm
          ((Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hsq0.le) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hi
      rw [hv0]
      exact ⟨0, zero_mem_zonotope _, smul_zero 0⟩
    · refine ⟨r⁻¹ • v, hball_sub ?_, smul_inv_smul₀ hr_pos.ne' v⟩
      change euclidNorm (r⁻¹ • v) ≤ 1
      have hsq : euclidNormSq (r⁻¹ • v) = (r⁻¹) ^ 2 * euclidNormSq v := by
        simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [euclidNorm, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hr_pos.le)]
      change r⁻¹ * euclidNorm v ≤ 1
      rw [← div_eq_inv_mul, div_le_one hr_pos]
      exact hv
  -- Helper: `ENNReal.ofReal (⨆ x, F x) ≤ B` if `∀ x, ENNReal.ofReal (F x) ≤ B` and `F` is bounded above.
  have hofReal_ciSup_le : ∀ (F : Vec n → ℝ) (B : ℝ≥0∞), BddAbove (Set.range F) →
      (∀ x, ENNReal.ofReal (F x) ≤ B) → ENNReal.ofReal (⨆ x, F x) ≤ B := by
    intro F B hbdd hle
    by_cases htop : B = ∞
    · rw [htop]; exact le_top
    · rw [← ENNReal.ofReal_toReal htop]
      apply ENNReal.ofReal_le_ofReal
      refine ciSup_le fun x => ?_
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (hle x)
  -- Measurability of `a ↦ volume (K a)` and `a ↦ sum_q c_q volume (projPrefix ... (Q '' K a))`.
  have hKa_meas : Measurable (fun a : ℝ => volume (K a)) :=
    Monotone.measurable fun a₁ a₂ ha => measure_mono fun x hx =>
      (Real.exp_le_exp.mpr (neg_le_neg ha)).trans hx
  have hterms_meas : ∀ j (hj : j ≤ n), Measurable (fun a : ℝ =>
      ((terms j).map fun q => ENNReal.ofReal q.1 *
        volume (projPrefix (n - j) (Nat.sub_le n j) '' (q.2.mulVec '' K a))).sum) := by
    intro j hj
    refine Monotone.measurable fun a₁ a₂ ha => ?_
    have hsub : K a₁ ⊆ K a₂ := fun x hx => (Real.exp_le_exp.mpr (neg_le_neg ha)).trans hx
    induction (terms j) with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (mul_le_mul_right (measure_mono (Set.image_mono (Set.image_mono hsub))) _) ih
  have hKa_layer : (∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) * volume (K a)) = 1 := by
    rw [layer_cake_of_bdd hf.logLaw.upper.measurable hf.logLaw.nonneg hM hMle,
      ← ofReal_integral_eq_lintegral_ofReal hf.logLaw.law.integrable (.of_forall hf.logLaw.nonneg),
      hf.logLaw.mass, ENNReal.ofReal_one]
  -- Now prove the `lintegral` bound `∫⁻ y, ENNReal.ofReal (lpEnvelope p lam f y) ≤ ENNReal.ofReal (1 + ∑ ...)`
  -- splitting into `p = ∞` and `1 ≤ p < ∞`.
  have hlint_bound : (∫⁻ y : Vec n, ENNReal.ofReal (lpEnvelope p lam f y)) ≤
      ENNReal.ofReal (1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j) := by
    by_cases hpinf : p = ∞
    · -- Case `p = ∞`: `r = lam` (constant)
      have hα_eq : α = (3 : ℝ) / 2 := by simp [α, hpinf]
      let G : Set (ℝ × Vec n) := {q | q.2 ∈ K q.1 + lam • Z}
      have hG_closed : IsClosed G := by
        have hcont : Continuous (fun q : ℝ × Vec n => ((q.1, lam), q.2)) :=
          (continuous_fst.prodMk continuous_const).prodMk continuous_snd
        have hcl := (closed_level_add_smul hf.logLaw hZ_comp).preimage hcont
        convert hcl using 1
        ext ⟨a, y⟩
        simp [G, K, hlam.le]
      have hG_meas : MeasurableSet G := hG_closed.measurableSet
      -- Pointwise layer-cake inequality for `lpEnvelope ∞ lam f y`:
      have hpt_Q : ∀ y : Vec n, ENNReal.ofReal (lpEnvelope p lam f y) ≤
          ∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) * G.indicator 1 (a, y) := by
        intro y
        simp only [hpinf, lpEnvelope, ↓reduceIte]
        refine hofReal_ciSup_le _ _ ⟨M, Set.forall_mem_range.mpr fun x => by
          split_ifs
          · rw [mul_one]; exact hMle x
          · rw [mul_zero]; exact hM.le⟩ fun x => ?_
        by_cases hdist : euclidNorm (y - x) ≤ lam
        · simp only [hdist, ↓reduceIte, mul_one]
          rcases (hf.logLaw.nonneg x).eq_or_lt with hx0 | hxpos
          · rw [← hx0, ENNReal.ofReal_zero]; exact bot_le
          · have hleM : -Real.log M ≤ -Real.log (f x) := neg_le_neg (Real.log_le_log hxpos (hMle x))
            have hsubI : Set.Ioi (-Real.log (f x)) ⊆ Set.Ioi (-Real.log M) := Set.Ioi_subset_Ioi hleM
            have hmemG : ∀ a ∈ Set.Ioi (-Real.log (f x)), (a, y) ∈ G := by
              intro a ha
              have hxa : x ∈ K a := by
                change Real.exp (-a) ≤ f x
                have h1 : -a < Real.log (f x) := by linarith [Set.mem_Ioi.mp ha]
                have := Real.exp_le_exp.mpr h1.le
                rwa [Real.exp_log hxpos] at this
              exact ⟨x, hxa, y - x, hmem_smul_Z hlam.le (y - x) hdist, add_sub_cancel x y⟩
            calc ENNReal.ofReal (f x)
                = ENNReal.ofReal (Real.exp (-(-Real.log (f x)))) := by rw [neg_neg, Real.exp_log hxpos]
              _ = ∫⁻ a in Set.Ioi (-Real.log (f x)), ENNReal.ofReal (Real.exp (-a)) :=
                  (lintegral_exp_neg_Ioi (-Real.log (f x))).symm
              _ ≤ ∫⁻ a in Set.Ioi (-Real.log (f x)), ENNReal.ofReal (Real.exp (-a)) * G.indicator 1 (a, y) := by
                  refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
                  simp [Set.indicator_of_mem (hmemG a ha)]
              _ ≤ ∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) * G.indicator 1 (a, y) :=
                  lintegral_mono_set hsubI
        · simp only [hdist, ↓reduceIte, mul_zero, ENNReal.ofReal_zero]; exact bot_le
      have hswap : (∫⁻ y : Vec n, ∫⁻ a in Set.Ioi (-Real.log M),
            ENNReal.ofReal (Real.exp (-a)) * G.indicator 1 (a, y)) =
          ∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) * volume (K a + lam • Z) := by
        have hm_swap : Measurable (Function.uncurry fun (y : Vec n) (a : ℝ) =>
            ENNReal.ofReal (Real.exp (-a)) * G.indicator (1 : ℝ × Vec n → ℝ≥0∞) (a, y)) :=
          (hexp_meas.comp measurable_snd).mul ((measurable_const.indicator hG_meas).comp measurable_swap)
        rw [lintegral_lintegral_swap hm_swap.aemeasurable]
        refine lintegral_congr fun a => ?_
        have hmf : Measurable (fun y : Vec n => G.indicator (1 : ℝ × Vec n → ℝ≥0∞) (a, y)) :=
          (measurable_const.indicator hG_meas).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hmf]
        congr 1
        have heq : (fun y : Vec n => G.indicator (1 : ℝ × Vec n → ℝ≥0∞) (a, y)) =
            fun y => (K a + lam • Z).indicator (fun _ => (1 : ℝ≥0∞)) y := by
          funext y; by_cases hy : y ∈ K a + lam • Z <;> simp [G, hy]
        have hKaZ_meas : MeasurableSet (K a + lam • Z) :=
          ((hK_comp a).add (hZ_comp.image (continuous_id.const_smul lam))).isClosed.measurableSet
        rw [heq, lintegral_indicator hKaZ_meas, setLIntegral_const, one_mul]
      calc (∫⁻ y : Vec n, ENNReal.ofReal (lpEnvelope p lam f y))
          ≤ ∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) * volume (K a + lam • Z) :=
            (lintegral_mono hpt_Q).trans (le_of_eq hswap)
        _ ≤ ∫⁻ a in Set.Ioi (-Real.log M),
              (ENNReal.ofReal (Real.exp (-a)) * volume (K a) +
                ∑ j ∈ Finset.Icc 1 n,
                  if hj : j ≤ n then
                    ENNReal.ofReal (lam ^ j) *
                      (ENNReal.ofReal (Real.exp (-a)) *
                        ((terms j).map fun q => ENNReal.ofReal q.1 *
                          volume (projPrefix (n - j) (Nat.sub_le n j) '' (q.2.mulVec '' K a))).sum)
                  else 0) := by
            refine lintegral_mono fun a => ?_
            have hv := hvol lam hlam.le (K a) (hK_comp a) (hK_conv a)
            refine (mul_le_mul_right hv _).trans (le_of_eq ?_)
            rw [mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · ring
            · rw [mul_zero]
        _ = (∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) * volume (K a)) +
              ∑ j ∈ Finset.Icc 1 n,
                ∫⁻ a in Set.Ioi (-Real.log M),
                  if hj : j ≤ n then
                    ENNReal.ofReal (lam ^ j) *
                      (ENNReal.ofReal (Real.exp (-a)) *
                        ((terms j).map fun q => ENNReal.ofReal q.1 *
                          volume (projPrefix (n - j) (Nat.sub_le n j) '' (q.2.mulVec '' K a))).sum)
                  else 0 := by
            have hm_ka : Measurable (fun a : ℝ => ENNReal.ofReal (Real.exp (-a)) * volume (K a)) :=
              hexp_meas.mul hKa_meas
            rw [lintegral_add_left hm_ka]
            congr 1
            refine lintegral_finsetSum _ fun j _ => ?_
            split_ifs with hj
            · exact measurable_const.mul (hexp_meas.mul (hterms_meas j hj))
            · exact measurable_const
        _ ≤ 1 + ∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal ((C₂ * u / (j : ℝ) ^ α) ^ j) := by
            rw [hKa_layer]
            refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
            have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
            simp only [dite_eq_left, hjn]
            have hm_j : Measurable (fun a : ℝ => ENNReal.ofReal (Real.exp (-a)) *
                ((terms j).map fun q => ENNReal.ofReal q.1 *
                  volume (projPrefix (n - j) (Nat.sub_le n j) '' (q.2.mulVec '' K a))).sum) :=
              hexp_meas.mul (hterms_meas j hjn)
            rw [lintegral_const_mul _ hm_j]
            refine (mul_le_mul_right (hterm_a_bound j hj hjn) _).trans ?_
            rw [← ENNReal.ofReal_mul (pow_nonneg hlam.le j)]
            apply ENNReal.ofReal_le_ofReal
            rw [← mul_pow, hα_eq]
            refine pow_le_pow_left₀ (by positivity) ?_ j
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjpos : (0 : ℝ) < (j : ℝ) ^ ((3 : ℝ) / 2) := by positivity
            rw [show lam * (2 * Real.sqrt 3 * Real.exp 1 * C_prof * (n : ℝ) / (j : ℝ) ^ ((3 : ℝ) / 2)) =
              (2 * Real.sqrt 3 * Real.exp 1 * C_prof) * u / (j : ℝ) ^ ((3 : ℝ) / 2) by dsimp [u]; ring]
            refine div_le_div_of_nonneg_right ?_ hjpos.le
            have hprod_nn : 0 ≤ Real.sqrt 3 * Real.exp 1 * C_prof := by positivity
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ENNReal.ofReal (1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j) := by
            rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun _ _ => by positivity),
              ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    · -- Case `1 ≤ p < ∞`: `q = p.toReal ≥ 1`, integrate over `(a, t) ∈ Ioi (-log M) × Ioi 0`
      set q : ℝ := p.toReal
      have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hpinf hp
      have hq_pos : 0 < q := by linarith
      have hα_eq : α = (3 : ℝ) / 2 - 1 / q := by simp [α, hpinf, q]
      let rad : ℝ → ℝ := fun t => (max 0 t) ^ (1 / q) * lam
      have hrad_cont : Continuous rad :=
        (Continuous.rpow_const (continuous_const.max continuous_id) fun _ => Or.inr (by positivity)).mul continuous_const
      let G : Set ((ℝ × ℝ) × Vec n) := {s | 0 ≤ s.1.2 ∧ s.2 ∈ K s.1.1 + (rad s.1.2) • Z}
      have hG_closed : IsClosed G := by
        have h1 : IsClosed {s : (ℝ × ℝ) × Vec n | 0 ≤ s.1.2} :=
          isClosed_le continuous_const (continuous_snd.comp continuous_fst)
        have hcont : Continuous (fun s : (ℝ × ℝ) × Vec n => ((s.1.1, rad s.1.2), s.2)) :=
          ((continuous_fst.comp continuous_fst).prodMk (hrad_cont.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
        have h2 := (closed_level_add_smul hf.logLaw hZ_comp).preimage hcont
        have heq : G = {s : (ℝ × ℝ) × Vec n | 0 ≤ s.1.2} ∩
            ((fun s : (ℝ × ℝ) × Vec n => ((s.1.1, rad s.1.2), s.2)) ⁻¹'
              {p : (ℝ × ℝ) × Vec n | 0 ≤ p.1.2 ∧ p.2 ∈ K p.1.1 + p.1.2 • Z}) := by
          ext ⟨⟨a, t⟩, y⟩
          simp only [G, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨ht, hy⟩; exact ⟨ht, ⟨by positivity, hy⟩⟩
          · rintro ⟨ht, ⟨_, hy⟩⟩; exact ⟨ht, hy⟩
        rw [heq]
        exact h1.inter h2
      have hG_meas : MeasurableSet G := hG_closed.measurableSet
      let μA : Measure ℝ := volume.restrict (Set.Ioi (-Real.log M))
      let μT : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
      -- Pointwise layer-cake inequality for `lpEnvelope p lam f y`:
      have hpt_Q : ∀ y : Vec n, ENNReal.ofReal (lpEnvelope p lam f y) ≤
          ∫⁻ at_ : ℝ × ℝ,
            ENNReal.ofReal (Real.exp (-at_.1)) * ENNReal.ofReal (Real.exp (-at_.2)) *
              G.indicator 1 (at_, y) ∂(μA.prod μT) := by
        intro y
        simp only [lpEnvelope, hpinf, ↓reduceIte]
        refine hofReal_ciSup_le _ _ ⟨M, Set.forall_mem_range.mpr fun x =>
          (mul_le_of_le_one_right (hf.logLaw.nonneg x)
            (Real.exp_le_one_iff.mpr (by
              have : 0 ≤ (euclidNorm (y - x) / lam) ^ q :=
                Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg _) hlam.le) q
              linarith))).trans (hMle x)⟩ fun x => ?_
        rcases (hf.logLaw.nonneg x).eq_or_lt with hx0 | hxpos
        · rw [← hx0, zero_mul, ENNReal.ofReal_zero]; exact bot_le
        · set a₀ : ℝ := -Real.log (f x)
          set t₀ : ℝ := (euclidNorm (y - x) / lam) ^ q
          have ha₀_ge : -Real.log M ≤ a₀ := neg_le_neg (Real.log_le_log hxpos (hMle x))
          have ht₀_nn : 0 ≤ t₀ := Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg _) hlam.le) q
          have hmemG : ∀ a t : ℝ, a ∈ Set.Ioi a₀ → t ∈ Set.Ioi t₀ → ((a, t), y) ∈ G := by
            intro a t ha ht
            have ht_pos : 0 < t := lt_of_le_of_lt ht₀_nn ht
            have hxa : x ∈ K a := by
              change Real.exp (-a) ≤ f x
              have h1 : -a < Real.log (f x) := by linarith [Set.mem_Ioi.mp ha]
              have := Real.exp_le_exp.mpr h1.le
              rwa [Real.exp_log hxpos] at this
            have hdist : euclidNorm (y - x) ≤ rad t := by
              dsimp only [rad]
              rw [max_eq_right ht_pos.le]
              have hle : t₀ ^ (1 / q) ≤ t ^ (1 / q) :=
                Real.rpow_le_rpow ht₀_nn (Set.mem_Ioi.mp ht).le (by positivity)
              have ht0_eq : t₀ ^ (1 / q) = euclidNorm (y - x) / lam := by
                dsimp only [t₀]
                rw [← Real.rpow_mul (div_nonneg (euclidNorm_nonneg _) hlam.le),
                  mul_one_div_cancel hq_pos.ne', Real.rpow_one]
              rw [ht0_eq] at hle
              calc euclidNorm (y - x) = (euclidNorm (y - x) / lam) * lam := (div_mul_cancel₀ _ hlam.ne').symm
                _ ≤ t ^ (1 / q) * lam := mul_le_mul_of_nonneg_right hle hlam.le
            exact ⟨ht_pos.le, ⟨x, hxa, y - x, hmem_smul_Z (by positivity) (y - x) hdist, add_sub_cancel x y⟩⟩
          -- Evaluate product integral on `Ioi a₀ ×ˢ Ioi t₀`.
          have hprod_val : ENNReal.ofReal (f x * Real.exp (-t₀)) =
              (∫⁻ a in Set.Ioi a₀, ENNReal.ofReal (Real.exp (-a))) *
                (∫⁻ t in Set.Ioi t₀, ENNReal.ofReal (Real.exp (-t))) := by
            rw [lintegral_exp_neg_Ioi a₀, lintegral_exp_neg_Ioi t₀,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 1; dsimp [a₀]; rw [neg_neg, Real.exp_log hxpos]
          rw [hprod_val]
          have hsubA : Set.Ioi a₀ ⊆ Set.Ioi (-Real.log M) := Set.Ioi_subset_Ioi ha₀_ge
          have hsubT : Set.Ioi t₀ ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi ht₀_nn
          have hlint_prod : (∫⁻ at_ : ℝ × ℝ,
              ENNReal.ofReal (Real.exp (-at_.1)) * ENNReal.ofReal (Real.exp (-at_.2)) *
                G.indicator 1 (at_, y) ∂(μA.prod μT)) =
            ∫⁻ a, ∫⁻ t, ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp (-t)) *
              G.indicator 1 ((a, t), y) ∂μT ∂μA := by
            refine lintegral_prod _ ?_
            exact (((ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_fst)).mul
              (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_snd))).mul
              ((measurable_const.indicator hG_meas).comp (measurable_id.prodMk measurable_const))).aemeasurable
          rw [hlint_prod]
          calc (∫⁻ a in Set.Ioi a₀, ENNReal.ofReal (Real.exp (-a))) *
                (∫⁻ t in Set.Ioi t₀, ENNReal.ofReal (Real.exp (-t)))
              = ∫⁻ a in Set.Ioi a₀, ENNReal.ofReal (Real.exp (-a)) *
                  (∫⁻ t in Set.Ioi t₀, ENNReal.ofReal (Real.exp (-t))) :=
                (lintegral_mul_const _ hexp_meas).symm
            _ ≤ ∫⁻ a in Set.Ioi a₀, ∫⁻ t in Set.Ioi t₀,
                  ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp (-t)) *
                    G.indicator 1 ((a, t), y) := by
                refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
                rw [← lintegral_const_mul _ hexp_meas]
                refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
                simp [Set.indicator_of_mem (hmemG a t ha ht)]
            _ ≤ ∫⁻ a in Set.Ioi (-Real.log M), ∫⁻ t in Set.Ioi (0 : ℝ),
                  ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp (-t)) *
                    G.indicator 1 ((a, t), y) := by
                refine (lintegral_mono_set hsubA).trans (lintegral_mono fun a => lintegral_mono_set hsubT)
      have hswap : (∫⁻ y : Vec n, ∫⁻ at_ : ℝ × ℝ,
            ENNReal.ofReal (Real.exp (-at_.1)) * ENNReal.ofReal (Real.exp (-at_.2)) *
              G.indicator 1 (at_, y) ∂(μA.prod μT)) =
          ∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * volume (K a + (rad t) • Z) := by
        have hm_swap : Measurable (Function.uncurry fun (y : Vec n) (at_ : ℝ × ℝ) =>
            ENNReal.ofReal (Real.exp (-at_.1)) * ENNReal.ofReal (Real.exp (-at_.2)) *
              G.indicator (1 : (ℝ × ℝ) × Vec n → ℝ≥0∞) (at_, y)) :=
          (((hexp_meas.comp (measurable_fst.comp measurable_snd)).mul
            (hexp_meas.comp (measurable_snd.comp measurable_snd))).mul
            ((measurable_const.indicator hG_meas).comp measurable_swap))
        rw [lintegral_lintegral_swap hm_swap.aemeasurable]
        have hinner : ∀ at_ : ℝ × ℝ, 0 ≤ at_.2 →
            (∫⁻ y : Vec n, ENNReal.ofReal (Real.exp (-at_.1)) * ENNReal.ofReal (Real.exp (-at_.2)) *
              G.indicator 1 (at_, y)) =
            ENNReal.ofReal (Real.exp (-at_.1)) * (ENNReal.ofReal (Real.exp (-at_.2)) *
              volume (K at_.1 + (rad at_.2) • Z)) := by
          intro ⟨a, t⟩ ht
          have hmf : Measurable (fun y : Vec n => G.indicator (1 : (ℝ × ℝ) × Vec n → ℝ≥0∞) ((a, t), y)) :=
            (measurable_const.indicator hG_meas).comp (measurable_const.prodMk measurable_id)
          rw [lintegral_const_mul _ hmf, mul_assoc]
          congr 2
          have heq : (fun y : Vec n => G.indicator (1 : (ℝ × ℝ) × Vec n → ℝ≥0∞) ((a, t), y)) =
              fun y => (K a + (rad t) • Z).indicator (fun _ => (1 : ℝ≥0∞)) y := by
            funext y; by_cases hy : y ∈ K a + (rad t) • Z <;> simp [G, ht, hy]
          have hKaZ_meas : MeasurableSet (K a + (rad t) • Z) :=
            ((hK_comp a).add (hZ_comp.image (continuous_id.const_smul (rad t)))).isClosed.measurableSet
          rw [heq, lintegral_indicator hKaZ_meas, setLIntegral_const, one_mul]
        rw [lintegral_prod _ ?_]
        · refine lintegral_congr fun a => ?_
          have hvol_t_meas : Measurable (fun t : ℝ => volume (K a + (rad t) • Z)) := by
            refine Monotone.measurable fun t₁ t₂ ht => measure_mono ?_
            have hr12 : rad t₁ ≤ rad t₂ :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (le_max_left 0 t₁) (max_le_max_left 0 ht) (by positivity)) hlam.le
            intro y hy
            rcases hy with ⟨x, hx, u, ⟨z, hz, rfl⟩, rfl⟩
            rcases (show 0 ≤ rad t₂ by positivity).eq_or_lt with hr20 | hr2pos
            · have hr10 : rad t₁ = 0 := le_antisymm (hr12.trans hr20.symm.le) (by positivity)
              rw [hr10, ← hr20]; exact ⟨x, hx, 0 • z, ⟨z, hz, rfl⟩, rfl⟩
            · have hθ0 : 0 ≤ rad t₁ / rad t₂ := div_nonneg (by positivity) hr2pos.le
              have hθ1 : rad t₁ / rad t₂ ≤ 1 := (div_le_one hr2pos).mpr hr12
              have hz' : (rad t₁ / rad t₂) • z ∈ Z := by
                have hconv := zonotope_convex (rademacherList n) hz (zero_mem_zonotope (rademacherList n))
                  hθ0 (sub_nonneg.mpr hθ1) (by ring)
                simpa only [smul_zero, add_zero] using hconv
              refine ⟨x, hx, (rad t₂) • ((rad t₁ / rad t₂) • z), ⟨_, hz', rfl⟩, ?_⟩
              rw [smul_smul, mul_div_cancel₀ _ hr2pos.ne']
          have hm_et : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) * volume (K a + (rad t) • Z)) :=
            hexp_meas.mul hvol_t_meas
          rw [← lintegral_const_mul _ hm_et]
          exact setLIntegral_congr_fun measurableSet_Ioi fun t ht => hinner (a, t) (Set.mem_Ioi.mp ht).le
        · exact (Measurable.lintegral_prod_right'
            (((hexp_meas.comp (measurable_fst.comp measurable_fst)).mul
              (hexp_meas.comp (measurable_snd.comp measurable_fst))).mul
              (measurable_const.indicator hG_meas))).aemeasurable
      have hexp0 : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t))) = 1 := by
        rw [lintegral_exp_neg_Ioi 0, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
      calc (∫⁻ y : Vec n, ENNReal.ofReal (lpEnvelope p lam f y))
          ≤ ∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) *
              ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * volume (K a + (rad t) • Z) :=
            (lintegral_mono hpt_Q).trans (le_of_eq hswap)
        _ ≤ ∫⁻ a in Set.Ioi (-Real.log M),
              (ENNReal.ofReal (Real.exp (-a)) * volume (K a) +
                ∑ j ∈ Finset.Icc 1 n,
                  if hj : j ≤ n then
                    ENNReal.ofReal ((lam * (4 * (j : ℝ) ^ (1 / q))) ^ j) *
                      (ENNReal.ofReal (Real.exp (-a)) *
                        ((terms j).map fun q' => ENNReal.ofReal q'.1 *
                          volume (projPrefix (n - j) (Nat.sub_le n j) '' (q'.2.mulVec '' K a))).sum)
                  else 0) := by
            refine lintegral_mono fun a => ?_
            have ht_step : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * volume (K a + (rad t) • Z)) ≤
                volume (K a) + ∑ j ∈ Finset.Icc 1 n,
                  if hj : j ≤ n then
                    ENNReal.ofReal ((lam * (4 * (j : ℝ) ^ (1 / q))) ^ j) *
                      ((terms j).map fun q' => ENNReal.ofReal q'.1 *
                        volume (projPrefix (n - j) (Nat.sub_le n j) '' (q'.2.mulVec '' K a))).sum
                  else 0 := by
              calc (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * volume (K a + (rad t) • Z))
                  ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
                      (ENNReal.ofReal (Real.exp (-t)) * volume (K a) +
                        ∑ j ∈ Finset.Icc 1 n,
                          if hj : j ≤ n then
                            (ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal ((rad t) ^ j)) *
                              ((terms j).map fun q' => ENNReal.ofReal q'.1 *
                                volume (projPrefix (n - j) (Nat.sub_le n j) '' (q'.2.mulVec '' K a))).sum
                          else 0) := by
                    refine lintegral_mono fun t => ?_
                    have hv := hvol (rad t) (by positivity) (K a) (hK_comp a) (hK_conv a)
                    refine (mul_le_mul_right hv _).trans (le_of_eq ?_)
                    rw [mul_add, Finset.mul_sum]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ => ?_
                    split_ifs with hj
                    · ring
                    · rw [mul_zero]
                _ = (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * volume (K a)) +
                      ∑ j ∈ Finset.Icc 1 n,
                        ∫⁻ t in Set.Ioi (0 : ℝ),
                          if hj : j ≤ n then
                            (ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal ((rad t) ^ j)) *
                              ((terms j).map fun q' => ENNReal.ofReal q'.1 *
                                volume (projPrefix (n - j) (Nat.sub_le n j) '' (q'.2.mulVec '' K a))).sum
                          else 0 := by
                    have hm_tka : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) * volume (K a)) :=
                      hexp_meas.mul measurable_const
                    rw [lintegral_add_left hm_tka]
                    congr 1
                    refine lintegral_finsetSum _ fun j _ => ?_
                    split_ifs with hj
                    · exact (hexp_meas.mul (ENNReal.measurable_ofReal.comp (hrad_cont.measurable.pow_const j))).mul measurable_const
                    · exact measurable_const
                _ ≤ volume (K a) + ∑ j ∈ Finset.Icc 1 n,
                      if hj : j ≤ n then
                        ENNReal.ofReal ((lam * (4 * (j : ℝ) ^ (1 / q))) ^ j) *
                          ((terms j).map fun q' => ENNReal.ofReal q'.1 *
                            volume (projPrefix (n - j) (Nat.sub_le n j) '' (q'.2.mulVec '' K a))).sum
                      else 0 := by
                    rw [lintegral_mul_const _ hexp_meas, hexp0, one_mul]
                    refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
                    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
                    simp only [dite_eq_left, hjn]
                    have hm_rad : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal ((rad t) ^ j)) :=
                      hexp_meas.mul (ENNReal.measurable_ofReal.comp (hrad_cont.measurable.pow_const j))
                    rw [lintegral_mul_const _ hm_rad]
                    refine mul_le_mul_left ?_ _
                    have hrad_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
                        ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal ((rad t) ^ j) =
                          ENNReal.ofReal (lam ^ j) * (ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal ((t ^ (1 / q)) ^ j)) := by
                      intro t ht
                      have ht_pos : 0 < t := ht
                      dsimp only [rad]
                      rw [max_eq_right ht_pos.le, mul_pow,
                        ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg ht_pos.le _) j)]
                      ring
                    have hm_tq : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal ((t ^ (1 / q)) ^ j)) :=
                      hexp_meas.mul (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const (1 / q)).pow_const j))
                    rw [setLIntegral_congr_fun measurableSet_Ioi hrad_eq, lintegral_const_mul _ hm_tq]
                    refine (mul_le_mul_right (exp_rpow_moment_le hq1 hj1) _).trans ?_
                    rw [← ENNReal.ofReal_mul (pow_nonneg hlam.le j), ← mul_pow]
            refine (mul_le_mul_right ht_step _).trans (le_of_eq ?_)
            rw [mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · ring
            · rw [mul_zero]
        _ = (∫⁻ a in Set.Ioi (-Real.log M), ENNReal.ofReal (Real.exp (-a)) * volume (K a)) +
              ∑ j ∈ Finset.Icc 1 n,
                ∫⁻ a in Set.Ioi (-Real.log M),
                  if hj : j ≤ n then
                    ENNReal.ofReal ((lam * (4 * (j : ℝ) ^ (1 / q))) ^ j) *
                      (ENNReal.ofReal (Real.exp (-a)) *
                        ((terms j).map fun q' => ENNReal.ofReal q'.1 *
                          volume (projPrefix (n - j) (Nat.sub_le n j) '' (q'.2.mulVec '' K a))).sum)
                  else 0 := by
            have hm_ka : Measurable (fun a : ℝ => ENNReal.ofReal (Real.exp (-a)) * volume (K a)) :=
              hexp_meas.mul hKa_meas
            rw [lintegral_add_left hm_ka]
            congr 1
            refine lintegral_finsetSum _ fun j _ => ?_
            split_ifs with hj
            · exact measurable_const.mul (hexp_meas.mul (hterms_meas j hj))
            · exact measurable_const
        _ ≤ 1 + ∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal ((C₂ * u / (j : ℝ) ^ α) ^ j) := by
            rw [hKa_layer]
            refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
            have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
            simp only [dite_eq_left, hjn]
            have hm_j : Measurable (fun a : ℝ => ENNReal.ofReal (Real.exp (-a)) *
                ((terms j).map fun q' => ENNReal.ofReal q'.1 *
                  volume (projPrefix (n - j) (Nat.sub_le n j) '' (q'.2.mulVec '' K a))).sum) :=
              hexp_meas.mul (hterms_meas j hjn)
            rw [lintegral_const_mul _ hm_j]
            refine (mul_le_mul_right (hterm_a_bound j hj hjn) _).trans ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [← mul_pow, hα_eq]
            refine pow_le_pow_left₀ (by positivity) ?_ j
            have hj_div : (j : ℝ) ^ (1 / q) / (j : ℝ) ^ ((3 : ℝ) / 2) = 1 / (j : ℝ) ^ ((3 : ℝ) / 2 - 1 / q) := by
              rw [Real.rpow_sub hj_pos, one_div_div]
            have hlhs_eq : lam * (4 * (j : ℝ) ^ (1 / q)) *
                (2 * Real.sqrt 3 * Real.exp 1 * C_prof * (n : ℝ) / (j : ℝ) ^ ((3 : ℝ) / 2)) =
                (8 * Real.sqrt 3 * Real.exp 1 * C_prof) * u / (j : ℝ) ^ ((3 : ℝ) / 2 - 1 / q) := by
              rw [show lam * (4 * (j : ℝ) ^ (1 / q)) *
                  (2 * Real.sqrt 3 * Real.exp 1 * C_prof * (n : ℝ) / (j : ℝ) ^ ((3 : ℝ) / 2)) =
                ((8 * Real.sqrt 3 * Real.exp 1 * C_prof) * u) *
                  ((j : ℝ) ^ (1 / q) / (j : ℝ) ^ ((3 : ℝ) / 2)) by dsimp [u]; ring,
                hj_div, mul_one_div]
            rw [hlhs_eq]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂_ge (by positivity)) (by positivity)
        _ = ENNReal.ofReal (1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j) := by
            rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun _ _ => by positivity),
              ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  have hQ_int : Integrable (lpEnvelope p lam f) volume := by
    refine ⟨hQm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ y : Vec n, ‖lpEnvelope p lam f y‖ₑ) = ∫⁻ y : Vec n, ENNReal.ofReal (lpEnvelope p lam f y) :=
      lintegral_congr fun y => Real.eNorm_eq_ofReal (hQnn y)
    rw [heq]
    exact lt_of_le_of_lt hlint_bound ENNReal.ofReal_lt_top
  have hQ_pos : 0 < ∫ y : Vec n, lpEnvelope p lam f y := by
    have h1 : (1 : ℝ) ≤ ∫ y : Vec n, lpEnvelope p lam f y := by
      rw [← hf.logLaw.mass]
      exact integral_mono hf.logLaw.law.integrable hQ_int hf_leQ
    linarith
  have hQ_ub : (∫ y : Vec n, lpEnvelope p lam f y) ≤ 1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j := by
    have h1 : ENNReal.ofReal (∫ y : Vec n, lpEnvelope p lam f y) ≤
        ENNReal.ofReal (1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j) := by
      rw [ofReal_integral_eq_lintegral_ofReal hQ_int (.of_forall hQnn)]
      exact hlint_bound
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity))).mp h1
  exact ⟨hQ_int, hQ_pos, hQ_ub⟩

/-- Uniform logarithmic bound for the series `1 + ∑_{j=1}^n (C₂ u / j^α)^j` across
all `n ≥ 1`, `u > 0`, and `1/2 ≤ α ≤ 3/2`. -/
private lemma log_one_add_sum_le {C₂ : ℝ} (hC₂ : 1 ≤ C₂) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (n : ℕ) (u α : ℝ), 0 < u → (1 : ℝ) / 2 ≤ α → α ≤ (3 : ℝ) / 2 →
        Real.log (1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j) ≤
          C₃ * (if u ≤ 1 then u else u ^ (1 / α)) := by
  let J : ℕ := Nat.ceil (4 * C₂ ^ 2) + 1
  set K₁ : ℝ := (J : ℝ) * C₂ ^ J + 2
  set K₂ : ℝ := 3 * (2 * C₂) ^ 2
  set C₃ : ℝ := max K₁ K₂
  have hC₃_pos : 0 < C₃ := by positivity
  refine ⟨C₃, hC₃_pos, fun n u α hu hα_lo hα_hi => ?_⟩
  have hα_pos : 0 < α := by linarith
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j :=
    Finset.sum_nonneg fun j hj => by positivity
  -- Helper: finite tail geometric sum `∑_{j ∈ S} (1/2)^j ≤ 2` for any `S : Finset ℕ`.
  have hgeom : ∀ (S : Finset ℕ), (∑ j ∈ S, ((1 : ℝ) / 2) ^ j) ≤ 2 := by
    intro S
    obtain ⟨N, hN⟩ := S.exists_nat_subset_range
    calc (∑ j ∈ S, ((1 : ℝ) / 2) ^ j)
        ≤ ∑ j ∈ Finset.range N, ((1 : ℝ) / 2) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity
      _ = (1 - ((1 : ℝ) / 2) ^ N) / (1 - (1 : ℝ) / 2) := by
          rw [geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
          ring
      _ ≤ 2 := by
          have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ N := by positivity
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one]
          linarith
  by_cases hu1 : u ≤ 1
  · -- Regime 1: `0 < u ≤ 1`. Use `log(1 + S) ≤ S` and factor out `u`.
    simp only [hu1, ↓reduceIte]
    have hlog_le : Real.log (1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j) ≤
        ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j by linarith)
      linarith
    have hfactor : (∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j) ≤
        u * ∑ j ∈ Finset.Icc 1 n, (C₂ / Real.sqrt (j : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have huj : u ^ j ≤ u := by
        calc u ^ j ≤ u ^ 1 := pow_le_pow_of_le_one hu.le hu1 hj1
          _ = u := pow_one u
      have hja : Real.sqrt (j : ℝ) ≤ (j : ℝ) ^ α := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hj_ge1 hα_lo
      have hbase : C₂ / (j : ℝ) ^ α ≤ C₂ / Real.sqrt (j : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (by positivity)) hja
      calc (C₂ * u / (j : ℝ) ^ α) ^ j
          = u ^ j * (C₂ / (j : ℝ) ^ α) ^ j := by rw [← mul_pow]; congr 1; ring
        _ ≤ u * (C₂ / Real.sqrt (j : ℝ)) ^ j :=
            mul_le_mul huj (pow_le_pow_left₀ (by positivity) hbase j) (by positivity) hu.le
    have hhead_tail : (∑ j ∈ Finset.Icc 1 n, (C₂ / Real.sqrt (j : ℝ)) ^ j) ≤ K₁ := by
      let S₁ := (Finset.Icc 1 n).filter (fun j => j ≤ J)
      let S₂ := (Finset.Icc 1 n).filter (fun j => ¬ j ≤ J)
      have hpart : (∑ j ∈ Finset.Icc 1 n, (C₂ / Real.sqrt (j : ℝ)) ^ j) =
          (∑ j ∈ S₁, (C₂ / Real.sqrt (j : ℝ)) ^ j) + ∑ j ∈ S₂, (C₂ / Real.sqrt (j : ℝ)) ^ j :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun j => j ≤ J) _).symm
      rw [hpart]
      have hS₁_le : (∑ j ∈ S₁, (C₂ / Real.sqrt (j : ℝ)) ^ j) ≤ (J : ℝ) * C₂ ^ J := by
        have hterm : ∀ j ∈ S₁, (C₂ / Real.sqrt (j : ℝ)) ^ j ≤ C₂ ^ J := fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
          have hjJ : j ≤ J := (Finset.mem_filter.mp hj).2
          have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (j : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hj1)
          calc (C₂ / Real.sqrt (j : ℝ)) ^ j
              ≤ C₂ ^ j := pow_le_pow_left₀ (by positivity) (div_le_self (by linarith) hsqrt1) j
            _ ≤ C₂ ^ J := pow_le_pow_right₀ hC₂ hjJ
        have hcard : S₁.card ≤ J := by
          have hsub : S₁ ⊆ Finset.Icc 1 J := fun j hj =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1, (Finset.mem_filter.mp hj).2⟩
          exact (Finset.card_le_card hsub).trans (by simp)
        calc (∑ j ∈ S₁, (C₂ / Real.sqrt (j : ℝ)) ^ j)
            ≤ ∑ _j ∈ S₁, C₂ ^ J := Finset.sum_le_sum hterm
          _ = (S₁.card : ℝ) * C₂ ^ J := by simp
          _ ≤ (J : ℝ) * C₂ ^ J := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      have hS₂_le : (∑ j ∈ S₂, (C₂ / Real.sqrt (j : ℝ)) ^ j) ≤ 2 := by
        refine (Finset.sum_le_sum fun j hj => ?_).trans (hgeom S₂)
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        have hjgt : J < j := not_le.mp (Finset.mem_filter.mp hj).2
        have hj4 : 4 * C₂ ^ 2 ≤ (j : ℝ) := by
          have h1 : 4 * C₂ ^ 2 ≤ (Nat.ceil (4 * C₂ ^ 2) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (4 * C₂ ^ 2) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 * C₂ ^ 2) ≤ j)
          linarith
        have hsq : 2 * C₂ ≤ Real.sqrt (j : ℝ) := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * C₂)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hdiv : C₂ / Real.sqrt (j : ℝ) ≤ (1 : ℝ) / 2 := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
          linarith
        exact pow_le_pow_left₀ (by positivity) hdiv j
      dsimp [K₁]; linarith
    have hK₁_le : K₁ ≤ C₃ := le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left (hhead_tail.trans hK₁_le) hu.le
    linarith
  · -- Regime 2: `u > 1`. Split at `M = (2 C₂ u)^(1/α)`.
    simp only [hu1, ↓reduceIte]
    push Not at hu1
    set A : ℝ := (C₂ * u) ^ (1 / α)
    set M : ℝ := (2 * C₂ * u) ^ (1 / α)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) _
    have hM_ge1 : 1 ≤ M := Real.one_le_rpow (by nlinarith) (by positivity)
    let S₁ : Finset ℕ := (Finset.Icc 1 n).filter (fun j : ℕ => (j : ℝ) < M)
    let S₂ : Finset ℕ := (Finset.Icc 1 n).filter (fun j : ℕ => ¬ (j : ℝ) < M)
    have hpart : (∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j) =
        (∑ j ∈ S₁, (C₂ * u / (j : ℝ) ^ α) ^ j) + ∑ j ∈ S₂, (C₂ * u / (j : ℝ) ^ α) ^ j :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun j => (j : ℝ) < M) _).symm
    -- Tail sum `≤ 2`
    have hS₂_le : (∑ j ∈ S₂, (C₂ * u / (j : ℝ) ^ α) ^ j) ≤ 2 := by
      refine (Finset.sum_le_sum fun j hj => ?_).trans (hgeom S₂)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have hjM : M ≤ (j : ℝ) := not_lt.mp (Finset.mem_filter.mp hj).2
      have hj_pow : 2 * C₂ * u ≤ (j : ℝ) ^ α := by
        have h1 : M ^ α = 2 * C₂ * u := by
          dsimp [M]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
        rw [← h1]
        exact Real.rpow_le_rpow (by positivity) hjM hα_pos.le
      have hdiv : C₂ * u / (j : ℝ) ^ α ≤ (1 : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact pow_le_pow_left₀ (by positivity) hdiv j
    -- Head terms: each `≤ exp (A)` (since `j * log(C₂ u / j^α) = α j log(A / j) ≤ α A / e ≤ A`)
    have hhead_term : ∀ j ∈ S₁, (C₂ * u / (j : ℝ) ^ α) ^ j ≤ Real.exp A := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have hbase_pos : 0 < C₂ * u / (j : ℝ) ^ α := by positivity
      rw [← Real.exp_log (pow_pos hbase_pos j)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]
      have hCu : C₂ * u = A ^ α := by
        dsimp [A]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
      have hlog_eq : Real.log (C₂ * u / (j : ℝ) ^ α) = α * Real.log (A / (j : ℝ)) := by
        rw [hCu, ← Real.div_rpow hA_pos.le hj_pos.le, Real.log_rpow (div_pos hA_pos hj_pos)]
      rw [hlog_eq]
      -- `log (A / j) ≤ A / (e * j)` via `log (A / (e * j)) ≤ A / (e * j) - 1`.
      have hlog_ub : Real.log (A / (j : ℝ)) ≤ A / (Real.exp 1 * (j : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hA_pos (mul_pos (Real.exp_pos 1) hj_pos))
        rw [show A / (Real.exp 1 * (j : ℝ)) = (A / (j : ℝ)) / Real.exp 1 by ring,
          Real.log_div (div_pos hA_pos hj_pos).ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
        rw [div_div, mul_comm (j : ℝ) (Real.exp 1)] at h1
        linarith
      have hmul : (j : ℝ) * (α * Real.log (A / (j : ℝ))) ≤ α * (A / Real.exp 1) := by
        calc (j : ℝ) * (α * Real.log (A / (j : ℝ)))
            = α * ((j : ℝ) * Real.log (A / (j : ℝ))) := by ring
          _ ≤ α * ((j : ℝ) * (A / (Real.exp 1 * (j : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ub hj_pos.le) hα_pos.le
          _ = α * (A / Real.exp 1) := by congr 1; field_simp [hj_pos.ne', (Real.exp_pos 1).ne']
      have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hα_div : α / Real.exp 1 ≤ 1 := by
        rw [div_le_one (Real.exp_pos 1)]; linarith
      calc (j : ℝ) * (α * Real.log (A / (j : ℝ)))
          ≤ α * (A / Real.exp 1) := hmul
        _ = (α / Real.exp 1) * A := by ring
        _ ≤ 1 * A := mul_le_mul_of_nonneg_right hα_div hA_pos.le
        _ = A := one_mul A
    have hS₁_card : (S₁.card : ℝ) ≤ M := by
      have hsub : S₁ ⊆ Finset.Icc 1 (Nat.floor M) := fun j hj => by
        refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1, ?_⟩
        exact Nat.le_floor (Finset.mem_filter.mp hj).2.le
      have hc : S₁.card ≤ Nat.floor M := (Finset.card_le_card hsub).trans (by simp)
      calc (S₁.card : ℝ) ≤ (Nat.floor M : ℝ) := by exact_mod_cast hc
        _ ≤ M := Nat.floor_le (by positivity)
    have hS₁_le : (∑ j ∈ S₁, (C₂ * u / (j : ℝ) ^ α) ^ j) ≤ M * Real.exp A := by
      calc (∑ j ∈ S₁, (C₂ * u / (j : ℝ) ^ α) ^ j)
          ≤ ∑ _j ∈ S₁, Real.exp A := Finset.sum_le_sum hhead_term
        _ = (S₁.card : ℝ) * Real.exp A := by simp
        _ ≤ M * Real.exp A := mul_le_mul_of_nonneg_right hS₁_card (Real.exp_pos A).le
    have htotal : 1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j ≤ (3 + M) * Real.exp A := by
      rw [hpart]
      have hexp1 : 1 ≤ Real.exp A := Real.one_le_exp hA_pos.le
      nlinarith
    have hlog_tot : Real.log (1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j) ≤
        Real.log (3 + M) + A := by
      calc Real.log (1 + ∑ j ∈ Finset.Icc 1 n, (C₂ * u / (j : ℝ) ^ α) ^ j)
          ≤ Real.log ((3 + M) * Real.exp A) := Real.log_le_log (by linarith) htotal
        _ = Real.log (3 + M) + A := by rw [Real.log_mul (by linarith) (Real.exp_pos A).ne', Real.log_exp]
    have hlog3M : Real.log (3 + M) ≤ 2 + M := by
      have := Real.log_le_sub_one_of_pos (show 0 < 3 + M by linarith)
      linarith
    -- Compare `2 + M + A` with `K₂ * u^(1/α)`: note `A ≤ M`, `2 ≤ 2 * M`, so `2 + M + A ≤ 4 * M`... wait `K₂ = 3 * (2 C₂)^2`!
    -- Even better: `log(3 + M) = log(4) + log((3 + M)/4) ≤ 2 + (3 + M)/4 - 1 ≤ 2 + M`?
    -- Wait: `(3 + M) / 4 ≤ M` since `M ≥ 1`! So `log(3 + M) ≤ log(4 * M) = log 4 + log M ≤ 2 * M`!
    have hlog3M' : Real.log (3 + M) ≤ 2 * M := by
      have h1 : Real.log (3 + M) ≤ Real.log (4 * M) := Real.log_le_log (by linarith) (by linarith)
      have h2 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        push_cast; linarith
      have h3 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      linarith
    have hA_le_M : A ≤ M := Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
    have hM_le : M ≤ (2 * C₂) ^ 2 * u ^ (1 / α) := by
      dsimp [M]
      rw [Real.mul_rpow (by positivity) hu.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hexp : 1 / α ≤ 2 := by
        rw [div_le_iff₀ hα_pos]; linarith
      calc (2 * C₂) ^ (1 / α) ≤ (2 * C₂) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        _ = (2 * C₂) ^ 2 := Real.rpow_natCast _ 2
    have hK₂_le : K₂ ≤ C₃ := le_max_right _ _
    have h3M : 3 * M ≤ C₃ * u ^ (1 / α) := by
      calc 3 * M ≤ 3 * ((2 * C₂) ^ 2 * u ^ (1 / α)) := mul_le_mul_of_nonneg_left hM_le (by norm_num)
        _ = K₂ * u ^ (1 / α) := by dsimp [K₂]; ring
        _ ≤ C₃ * u ^ (1 / α) := mul_le_mul_of_nonneg_right hK₂_le (by positivity)
    linarith

end LpEnvelopeBound

/-! ## Section 5: `L^p` Modulus Bound `(8.2)`, Wasserstein Symmetry `(8.4)`, and `thm_8_1` -/

section Theorem81

/-- `eLpNorm` of `euclidNorm ∘ δ` gives `L^q` integrability and exact integral `((lpDispNorm p π δ).toReal)^q`
when `1 ≤ p < ∞` and `lpDispNorm p π δ ≠ ∞`. -/
private lemma lpDispNorm_finite_integral {n : ℕ} {π : Measure (Vec n × Vec n)}
    {δ : Vec n × Vec n → Vec n} (hδm : Measurable δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpinf : p ≠ ∞) (hfin : lpDispNorm p π δ ≠ ∞) :
    Integrable (fun z => (euclidNorm (δ z)) ^ p.toReal) π ∧
    (∫ z, (euclidNorm (δ z)) ^ p.toReal ∂π) = ((lpDispNorm p π δ).toReal) ^ p.toReal := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  set q : ℝ := p.toReal
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hpinf hp
  have hq_pos : 0 < q := by linarith
  have hmeas_n : Measurable (fun z => euclidNorm (δ z)) := by
    have hc : Continuous (euclidNorm (n := n)) := by unfold euclidNorm euclidNormSq; fun_prop
    exact hc.measurable.comp hδm
  have heq_lp := eLpNorm_eq_eLpNorm' hp0 hpinf (μ := π) hmeas_n.aestronglyMeasurable
  have hlint_eq : (∫⁻ z, ENNReal.ofReal ((euclidNorm (δ z)) ^ q) ∂π) = (lpDispNorm p π δ) ^ q := by
    have h1 : lpDispNorm p π δ = (∫⁻ z, ‖euclidNorm (δ z)‖ₑ ^ q ∂π) ^ (1 / q) := heq_lp
    have h2 : (lpDispNorm p π δ) ^ q = ∫⁻ z, ‖euclidNorm (δ z)‖ₑ ^ q ∂π := by
      rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [h2]
    refine lintegral_congr fun z => ?_
    rw [Real.eNorm_eq_ofReal (euclidNorm_nonneg _), ENNReal.ofReal_rpow_of_nonneg (euclidNorm_nonneg _) hq_pos.le]
  have hfin_pow : (lpDispNorm p π δ) ^ q < ∞ := ENNReal.rpow_lt_top_of_nonneg hq_pos.le hfin
  have hint : Integrable (fun z => (euclidNorm (δ z)) ^ q) π := by
    refine ⟨(hmeas_n.pow_const q).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h3 : (∫⁻ z, ‖(euclidNorm (δ z)) ^ q‖ₑ ∂π) = ∫⁻ z, ENNReal.ofReal ((euclidNorm (δ z)) ^ q) ∂π :=
      lintegral_congr fun z => Real.eNorm_eq_ofReal (Real.rpow_nonneg (euclidNorm_nonneg _) q)
    rw [h3, hlint_eq]
    exact hfin_pow
  refine ⟨hint, ?_⟩
  have h4 : ENNReal.ofReal (∫ z, (euclidNorm (δ z)) ^ q ∂π) = ENNReal.ofReal (((lpDispNorm p π δ).toReal) ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z => Real.rpow_nonneg (euclidNorm_nonneg _) q),
      hlint_eq, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le, ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z => Real.rpow_nonneg (euclidNorm_nonneg _) q)
    (Real.rpow_nonneg ENNReal.toReal_nonneg q)).mp h4

/-- **`L^p` modulus bound `(8.2)`** from `thm_5_1_rotated`, uniformly in `1 ≤ p ≤ ∞` and `n ≥ 1`,
for both conditioned and unconditioned displacements. -/
private lemma lp_modulus_bound_of_profile
    {C_prof : ℝ} (hC_prof : 0 < C_prof)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C_prof * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
        ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
        ∀ (p : ℝ≥0∞), 1 ≤ p →
          (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
            let δ : Vec n × Vec n → Vec n := fun z => z.2 - μ_X z.2
            lpDispNorm p π δ ≠ ∞ →
            extEntropy ν_Y ≤
              ((diffEntropy f + C * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal)) ∧
          (let δ : Vec n × Vec n → Vec n := fun z => z.2 - z.1;
            lpDispNorm p π δ ≠ ∞ →
            extEntropy ν_Y ≤
              ((diffEntropy f + C * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal)) := by
  set C₂ : ℝ := max 1 (8 * Real.sqrt 3 * Real.exp 1 * C_prof)
  obtain ⟨C₃, hC₃_pos, hlog_sum⟩ := log_one_add_sum_le (C₂ := C₂) (le_max_left 1 _)
  refine ⟨C₃ + 1, by positivity, fun n hn f hf ν_Y hν π hπ p hp => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Unified optimizer given a displacement `δ` and a proof that the test bound holds for any `lam > 0`
  -- and `ψ` with `f (x_of z) * exp(-ψ z) ≤ lpEnvelope p lam f z.2`.
  have hcore : ∀ (δ : Vec n × Vec n → Vec n), Measurable δ →
      (∀ (lam : ℝ) (hlam : 0 < lam) (ψ : Vec n × Vec n → ℝ), Integrable ψ π →
        (∀ᵐ z ∂π, (if p = ∞ then euclidNorm (δ z) ≤ lam ∧ ψ z = 0 else ψ z = (euclidNorm (δ z) / lam) ^ p.toReal)) →
        extEntropy ν_Y ≤
          ((diffEntropy f + Real.log (∫ y, lpEnvelope p lam f y) + ∫ z, ψ z ∂π : ℝ) : EReal)) →
      lpDispNorm p π δ ≠ ∞ →
      extEntropy ν_Y ≤
        ((diffEntropy f + (C₃ + 1) * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal) := by
    intro δ hδm htest hfin
    have : IsProbabilityMeasure π := hπ.prob
    set α : ℝ := if p = ∞ then (3 : ℝ) / 2 else (3 : ℝ) / 2 - 1 / p.toReal
    have hα_bounds : (1 : ℝ) / 2 ≤ α ∧ α ≤ (3 : ℝ) / 2 := by
      by_cases hpinf : p = ∞
      · simp [α, hpinf]; norm_num
      · have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpinf hp
        have hinv_le : 1 / p.toReal ≤ 1 := (div_le_one (by linarith)).mpr hq1
        have hinv_nn : 0 ≤ 1 / p.toReal := by positivity
        simp only [α, hpinf, ↓reduceIte]; constructor <;> linarith
    have hlog_env : ∀ lam : ℝ, 0 < lam →
        Real.log (∫ y, lpEnvelope p lam f y) ≤
          C₃ * (if (n : ℝ) * lam ≤ 1 then (n : ℝ) * lam else ((n : ℝ) * lam) ^ (1 / α)) := by
      intro lam hlam
      obtain ⟨_, hQpos, hQub⟩ := lpEnvelope_integral_bound hC_prof hprof hn hf hp hlam
      exact (Real.log_le_log hQpos hQub).trans (hlog_sum n ((n : ℝ) * lam) α (mul_pos hn_pos hlam)
        hα_bounds.1 hα_bounds.2)
    set t : ℝ := (n : ℝ) * (lpDispNorm p π δ).toReal
    have ht_nn : 0 ≤ t := mul_nonneg hn_pos.le ENNReal.toReal_nonneg
    rcases ht_nn.eq_or_lt with ht0 | ht_pos
    · -- Case `t = 0`: `euclidNorm (δ z) = 0` a.e., let `lam ↓ 0`!
      rw [← ht0, phiModulus]
      simp only [le_refl, ↓reduceIte, mul_zero, add_zero]
      have hlp0 : lpDispNorm p π δ = 0 := by
        have htr0 : (lpDispNorm p π δ).toReal = 0 := (mul_eq_zero.mp ht0.symm).resolve_left hn_pos.ne'
        exact (ENNReal.toReal_eq_zero_iff (lpDispNorm p π δ)).mp htr0 |>.resolve_right hfin
      have hae0 : ∀ᵐ z ∂π, euclidNorm (δ z) = 0 :=
        (eLpNorm_eq_zero_iff (lt_of_lt_of_le zero_lt_one hp).ne').mp hlp0
      suffices hforall : ∀ η > 0, extEntropy ν_Y ≤ ((diffEntropy f + η : ℝ) : EReal) by
        rcases eq_or_ne (extEntropy ν_Y) ⊥ with hbot | hnbot
        · rw [hbot]; exact bot_le
        · rcases eq_or_ne (extEntropy ν_Y) ⊤ with htop | hntop
          · exfalso
            have h1 := hforall 1 one_pos
            rw [htop] at h1
            exact not_lt_of_ge h1 (EReal.coe_lt_top _)
          · lift (extEntropy ν_Y) to ℝ using ⟨hntop, hnbot⟩ with r
            rw [EReal.coe_le_coe_iff]
            exact le_of_forall_pos_le_add fun η hη => EReal.coe_le_coe_iff.mp (hforall η hη)
      intro η hη
      set lam : ℝ := min (1 / (n : ℝ)) (η / (C₃ * (n : ℝ)))
      have hlam : 0 < lam := lt_min (by positivity) (by positivity)
      have hu_le1 : (n : ℝ) * lam ≤ 1 := by
        have : lam ≤ 1 / (n : ℝ) := min_le_left _ _
        calc (n : ℝ) * lam ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left this hn_pos.le
          _ = 1 := mul_one_div_cancel hn_pos.ne'
      have hpoint0 : ∀ᵐ z ∂π,
          (if p = ∞ then euclidNorm (δ z) ≤ lam ∧ (0 : ℝ) = 0 else (0 : ℝ) = (euclidNorm (δ z) / lam) ^ p.toReal) := by
        filter_upwards [hae0] with z hz
        by_cases hpinf : p = ∞
        · simp [hpinf, hz, hlam.le]
        · have hq_pos : 0 < p.toReal := by
            have := ENNReal.toReal_mono hpinf hp; simp at this; linarith
          simp [hpinf, hz, Real.zero_rpow hq_pos.ne']
      have h1 := htest lam hlam (fun _ => 0) (integrable_const 0) hpoint0
      refine h1.trans ?_
      rw [EReal.coe_le_coe_iff, integral_zero, add_zero]
      have hle := hlog_env lam hlam
      simp only [hu_le1, ↓reduceIte] at hle
      have hlam2 : lam ≤ η / (C₃ * (n : ℝ)) := min_le_right _ _
      have h2 : C₃ * ((n : ℝ) * lam) ≤ η := by
        calc C₃ * ((n : ℝ) * lam) = (C₃ * (n : ℝ)) * lam := by ring
          _ ≤ (C₃ * (n : ℝ)) * (η / (C₃ * (n : ℝ))) := mul_le_mul_of_nonneg_left hlam2 (by positivity)
          _ = η := mul_div_cancel₀ _ (by positivity)
      linarith
    · -- Case `t > 0`
      by_cases hpinf : p = ∞
      · -- Subcase `p = ∞`: set `lam = t / n` (so `u = t`) and `ψ = 0`.
        set lam : ℝ := t / (n : ℝ)
        have hlam : 0 < lam := div_pos ht_pos hn_pos
        have hu_eq : (n : ℝ) * lam = t := mul_div_cancel₀ _ hn_pos.ne'
        have hmeas_n : AEStronglyMeasurable (fun z => euclidNorm (δ z)) π := by
          have hc : Continuous (euclidNorm (n := n)) := by unfold euclidNorm euclidNormSq; fun_prop
          exact (hc.measurable.comp hδm).aestronglyMeasurable
        have hae_le : ∀ᵐ z ∂π, euclidNorm (δ z) ≤ lam := by
          have h1 := ae_le_eLpNormEssSup (f := fun z => euclidNorm (δ z)) (μ := π)
          filter_upwards [h1] with z hz
          have h2 : ENNReal.ofReal (euclidNorm (δ z)) ≤ lpDispNorm ∞ π δ := by
            rw [← Real.eNorm_eq_ofReal (euclidNorm_nonneg _), lpDispNorm, eLpNorm_exponent_top hmeas_n]
            exact hz
          have h3 := (ENNReal.ofReal_le_iff_le_toReal (hpinf ▸ hfin)).mp h2
          simpa only [lam, t, hpinf, mul_div_cancel_left₀ _ hn_pos.ne'] using h3
        have h1 := htest lam hlam (fun _ => 0) (integrable_const 0) (hae_le.mono fun z hz => by simp [hpinf, hz])
        refine h1.trans ?_
        rw [EReal.coe_le_coe_iff, integral_zero, add_zero]
        have hle := hlog_env lam hlam
        rw [hu_eq] at hle
        have hphi_eq : (if t ≤ 1 then t else t ^ (1 / α)) = phiModulus p t := by
          have hα32 : 1 / α = (2 : ℝ) / 3 := by simp [α, hpinf]
          rw [hα32, phiModulus, hpinf]
          simp only [not_le.mpr ht_pos, ↓reduceIte]
        rw [hphi_eq] at hle
        have hphi_nn : 0 ≤ phiModulus p t := by
          rw [← hphi_eq]; split_ifs <;> positivity
        linarith
      · -- Subcase `1 ≤ p < ∞`: `q = p.toReal ≥ 1`
        set q : ℝ := p.toReal
        have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hpinf hp
        have hq_pos : 0 < q := by linarith
        have hα_eq : α = (3 : ℝ) / 2 - 1 / q := by simp [α, hpinf, q]
        obtain ⟨hint_q, hint_q_eq⟩ := lpDispNorm_finite_integral hδm hp hpinf hfin
        set u : ℝ := if t ≤ 1 then t ^ ((1 : ℝ) / (1 + 1 / q)) else t ^ (1 - 2 / (3 * q))
        have hu_pos : 0 < u := by dsimp [u]; split_ifs <;> exact Real.rpow_pos_of_pos ht_pos _
        set lam : ℝ := u / (n : ℝ)
        have hlam : 0 < lam := div_pos hu_pos hn_pos
        have hu_eq : (n : ℝ) * lam = u := mul_div_cancel₀ _ hn_pos.ne'
        let ψ : Vec n × Vec n → ℝ := fun z => (euclidNorm (δ z) / lam) ^ q
        have hψ_eq : ψ = fun z => lam ^ (-q) * (euclidNorm (δ z)) ^ q := by
          funext z
          dsimp only [ψ]
          rw [Real.div_rpow (euclidNorm_nonneg _) hlam.le, Real.rpow_neg hlam.le, div_eq_inv_mul]
        have hψ_int : Integrable ψ π := by
          rw [hψ_eq]; exact hint_q.const_mul _
        have hψ_val : (∫ z, ψ z ∂π) = (t / u) ^ q := by
          rw [hψ_eq, integral_const_mul, hint_q_eq, Real.rpow_neg hlam.le, ← div_eq_inv_mul,
            ← Real.div_rpow ENNReal.toReal_nonneg hlam.le]
          congr 1
          dsimp [lam, t]
          field_simp [hn_pos.ne', hu_pos.ne']
        have h1 := htest lam hlam ψ hψ_int (.of_forall fun z => by simp [hpinf, ψ, q])
        refine h1.trans ?_
        rw [EReal.coe_le_coe_iff, hψ_val]
        have hle := hlog_env lam hlam
        rw [hu_eq] at hle
        by_cases ht1 : t ≤ 1
        · -- `0 < t ≤ 1`
          have hu_def : u = t ^ ((1 : ℝ) / (1 + 1 / q)) := by simp [u, ht1]
          have hphi_def : phiModulus p t = t ^ ((1 : ℝ) / (1 + 1 / q)) := by
            simp [phiModulus, not_le.mpr ht_pos, ht1, hpinf, q]
          have hu_le1 : u ≤ 1 := by
            rw [hu_def]; exact Real.rpow_le_one ht_pos.le ht1 (by positivity)
          simp only [hu_le1, ↓reduceIte] at hle
          rw [hu_def, ← hphi_def] at hle
          have hcost_eq : (t / u) ^ q = phiModulus p t := by
            rw [hu_def, hphi_def, show t / t ^ ((1 : ℝ) / (1 + 1 / q)) =
                t ^ (1 : ℝ) / t ^ ((1 : ℝ) / (1 + 1 / q)) by rw [Real.rpow_one],
              ← Real.rpow_sub ht_pos, ← Real.rpow_mul ht_pos.le]
            congr 1
            have hden : 1 + 1 / q ≠ 0 := by positivity
            field_simp [hq_pos.ne', hden]; ring
          rw [hcost_eq]
          linarith
        · -- `1 < t`
          have ht_gt1 : 1 < t := not_le.mp ht1
          have hu_def : u = t ^ (1 - 2 / (3 * q)) := by simp [u, ht1]
          have hphi_def : phiModulus p t = t ^ ((2 : ℝ) / 3) := by
            simp [phiModulus, not_le.mpr ht_pos, ht1]
          have hexp_pos : 0 < 1 - 2 / (3 * q) := by
            have : 2 / (3 * q) ≤ 2 / 3 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          have hu_gt1 : 1 < u := by
            rw [hu_def]; exact Real.one_lt_rpow ht_gt1 hexp_pos
          simp only [not_le.mpr hu_gt1, ↓reduceIte] at hle
          rw [hu_def, ← Real.rpow_mul ht_pos.le] at hle
          have hexp1 : (1 - 2 / (3 * q)) * (1 / α) = (2 : ℝ) / 3 := by
            rw [hα_eq]
            have h3q : 3 * q - 2 ≠ 0 := by linarith
            have h1 : 1 - 2 / (3 * q) = (3 * q - 2) / (3 * q) := by field_simp [hq_pos.ne']
            have h2 : (3 : ℝ) / 2 - 1 / q = (3 * q - 2) / (2 * q) := by field_simp [hq_pos.ne']
            rw [h1, h2]
            field_simp [hq_pos.ne', h3q]
          rw [hexp1, ← hphi_def] at hle
          have hcost_eq : (t / u) ^ q = phiModulus p t := by
            rw [hu_def, hphi_def, show t / t ^ (1 - 2 / (3 * q)) =
                t ^ (1 : ℝ) / t ^ (1 - 2 / (3 * q)) by rw [Real.rpow_one],
              ← Real.rpow_sub ht_pos, ← Real.rpow_mul ht_pos.le]
            congr 1
            field_simp [hq_pos.ne']; ring
          rw [hcost_eq]
          linarith
  constructor
  · -- Conditioned case `δ z = z.2 - μ_X z.2`
    intro μ_X hμ
    refine hcore (fun z => z.2 - μ_X z.2) (measurable_snd.sub (hμ.measurable.comp measurable_snd)) ?_
    intro lam hlam ψ hψ_int hψ_ae
    obtain ⟨hQm, hQnn, hQbdd, _⟩ := lpEnvelope_props hn hf.logLaw hp hlam
    obtain ⟨_, hQpos, _⟩ := lpEnvelope_integral_bound hC_prof hprof hn hf hp hlam
    refine transport_test_bound hf.logLaw hπ hμ hQm hQnn hQbdd hQpos hψ_int ?_
    obtain ⟨z₀, _, hMle⟩ := hf.logLaw.mode
    filter_upwards [hψ_ae] with z hz
    by_cases hpinf : p = ∞
    · simp only [hpinf, ↓reduceIte] at hz
      simp only [hpinf, lpEnvelope, ↓reduceIte, hz.2, neg_zero, Real.exp_zero, mul_one]
      have hbdd : BddAbove (Set.range fun x : Vec n => f x * (if euclidNorm (z.2 - x) ≤ lam then 1 else 0)) :=
        ⟨f z₀, Set.forall_mem_range.mpr fun x => by
          split_ifs
          · rw [mul_one]; exact hMle x
          · rw [mul_zero]; exact hf.logLaw.nonneg z₀⟩
      have h0 : f (μ_X z.2) = f (μ_X z.2) * (if euclidNorm (z.2 - μ_X z.2) ≤ lam then 1 else 0) := by
        simp [hz.1]
      rw [h0]; exact le_ciSup hbdd (μ_X z.2)
    · simp only [hpinf, ↓reduceIte] at hz
      simp only [lpEnvelope, hpinf, ↓reduceIte, hz]
      have hbdd : BddAbove (Set.range fun x : Vec n => f x * Real.exp (-((euclidNorm (z.2 - x) / lam) ^ p.toReal))) :=
        ⟨f z₀, Set.forall_mem_range.mpr fun x =>
          (mul_le_of_le_one_right (hf.logLaw.nonneg x)
            (Real.exp_le_one_iff.mpr (by
              have : 0 ≤ (euclidNorm (z.2 - x) / lam) ^ p.toReal :=
                Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg _) hlam.le) _
              linarith))).trans (hMle x)⟩
      exact le_ciSup hbdd (μ_X z.2)
  · -- Unconditioned case `δ z = z.2 - z.1`
    refine hcore (fun z => z.2 - z.1) (measurable_snd.sub measurable_fst) ?_
    intro lam hlam ψ hψ_int hψ_ae
    obtain ⟨hQm, hQnn, hQbdd, _⟩ := lpEnvelope_props hn hf.logLaw hp hlam
    obtain ⟨_, hQpos, _⟩ := lpEnvelope_integral_bound hC_prof hprof hn hf hp hlam
    refine transport_test_bound_uncond hf.logLaw hπ hQm hQnn hQbdd hQpos hψ_int ?_
    obtain ⟨z₀, _, hMle⟩ := hf.logLaw.mode
    filter_upwards [hψ_ae] with z hz
    by_cases hpinf : p = ∞
    · simp only [hpinf, ↓reduceIte] at hz
      simp only [hpinf, lpEnvelope, ↓reduceIte, hz.2, neg_zero, Real.exp_zero, mul_one]
      have hbdd : BddAbove (Set.range fun x : Vec n => f x * (if euclidNorm (z.2 - x) ≤ lam then 1 else 0)) :=
        ⟨f z₀, Set.forall_mem_range.mpr fun x => by
          split_ifs
          · rw [mul_one]; exact hMle x
          · rw [mul_zero]; exact hf.logLaw.nonneg z₀⟩
      have h0 : f z.1 = f z.1 * (if euclidNorm (z.2 - z.1) ≤ lam then 1 else 0) := by
        simp [hz.1]
      rw [h0]; exact le_ciSup hbdd z.1
    · simp only [hpinf, ↓reduceIte] at hz
      simp only [lpEnvelope, hpinf, ↓reduceIte, hz]
      have hbdd : BddAbove (Set.range fun x : Vec n => f x * Real.exp (-((euclidNorm (z.2 - x) / lam) ^ p.toReal))) :=
        ⟨f z₀, Set.forall_mem_range.mpr fun x =>
          (mul_le_of_le_one_right (hf.logLaw.nonneg x)
            (Real.exp_le_one_iff.mpr (by
              have : 0 ≤ (euclidNorm (z.2 - x) / lam) ^ p.toReal :=
                Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg _) hlam.le) _
              linarith))).trans (hMle x)⟩
      exact le_ciSup hbdd z.1

/-- Right-continuity and monotonicity of `phiModulus p` on `[0, ∞)`. -/
private lemma phiModulus_continuousOn {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ContinuousOn (phiModulus p) (Set.Ici (0 : ℝ)) := by
  -- Express `phiModulus p` on `[0, ∞)` as piecewise continuous functions agreeing at `0` and `1`.
  let β : ℝ := if p = ∞ then 1 else (1 : ℝ) / (1 + 1 / p.toReal)
  have hβ_pos : 0 < β := by
    by_cases hpinf : p = ∞
    · simp [β, hpinf]
    · have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpinf hp
      simp only [β, hpinf, ↓reduceIte]; positivity
  have heq : Set.EqOn (phiModulus p) (fun t : ℝ => if t ≤ 1 then t ^ β else t ^ ((2 : ℝ) / 3)) (Set.Ici 0) := by
    intro t ht
    change 0 ≤ t at ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [phiModulus, Real.zero_rpow hβ_pos.ne']
    · by_cases ht1 : t ≤ 1
      · by_cases hpinf : p = ∞
        · simp [phiModulus, not_le.mpr ht_pos, ht1, hpinf, β]
        · simp [phiModulus, not_le.mpr ht_pos, ht1, hpinf, β]
      · simp [phiModulus, not_le.mpr ht_pos, ht1]
  refine ContinuousOn.congr ?_ heq
  intro t ht
  have ht0 : 0 ≤ t := ht
  rcases lt_trichotomy t 1 with ht_lt | rfl | ht_gt
  · have h1 : ContinuousWithinAt (fun s : ℝ => s ^ β) (Set.Ici 0) t :=
      (Real.continuousAt_rpow_const t β (Or.inr hβ_pos.le)).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ (by simp [ht_lt.le])
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_lt)] with s hs
    simp [Set.mem_Iio.mp hs |>.le]
  · -- Continuity at `t = 1`: both branches equal `1` at `1`!
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hc1 : ContinuousAt (fun s : ℝ => s ^ β) 1 := Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)
    have hc2 : ContinuousAt (fun s : ℝ => s ^ ((2 : ℝ) / 3)) 1 :=
      Real.continuousAt_rpow_const 1 ((2 : ℝ) / 3) (Or.inl one_ne_zero)
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hc1 ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hc2 ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s _ hs => ?_⟩
    simp only [le_refl, ↓reduceIte, Real.one_rpow]
    by_cases hs1 : s ≤ 1
    · simp only [hs1, ↓reduceIte]
      simpa [Real.one_rpow] using h1 (lt_of_lt_of_le hs (min_le_left _ _))
    · simp only [hs1, ↓reduceIte]
      simpa [Real.one_rpow] using h2 (lt_of_lt_of_le hs (min_le_right _ _))
  · have h1 : ContinuousWithinAt (fun s : ℝ => s ^ ((2 : ℝ) / 3)) (Set.Ici 0) t :=
      (Real.continuousAt_rpow_const t ((2 : ℝ) / 3) (Or.inr (by norm_num))).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ (by simp [not_le.mpr ht_gt])
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_gt)] with s hs
    simp [not_le.mpr (Set.mem_Ioi.mp hs)]

private lemma hasDensityFiniteFirstMoment_of_logConcave {n : ℕ} {f : Vec n → ℝ}
    (hf : LogConcaveDensity f) :
    HasDensityFiniteFirstMoment (LogConcaveEntropy278.densityMeasure volume f) := by
  refine ⟨hf.law.prob, LogConcaveEntropy278.densityMeasure_ac volume f, ?_⟩
  rw [hf.law.integrable_iff]
  have h2 : Integrable (fun x : Vec n => (euclidNormSq x + 1) * f x) volume := by
    have heq : (fun x : Vec n => (euclidNormSq x + 1) * f x) =
        fun x => (∑ i : Fin n, x i ^ 2 * f x) + f x := by
      funext x; simp [euclidNormSq, add_mul, Finset.sum_mul]
    rw [heq]
    exact (integrable_finsetSum _ fun i _ => hf.moments i).add hf.law.integrable
  have hc : Continuous (euclidNorm (n := n)) := by unfold euclidNorm euclidNormSq; fun_prop
  refine h2.mono' (hc.aestronglyMeasurable.mul hf.upper.measurable.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (euclidNorm_nonneg x) (hf.nonneg x))]
  refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg x)
  have hsq : euclidNorm x ^ 2 = euclidNormSq x := euclidNorm_sq x
  nlinarith [sq_nonneg (euclidNorm x - 1)]

private lemma wassersteinDist_symm {n : ℕ} (p : ℝ≥0∞) (f g : Vec n → ℝ) :
    wassersteinDist p g f = wassersteinDist p f g := by
  have hle : ∀ (f₁ f₂ : Vec n → ℝ), wassersteinDist p f₂ f₁ ≤ wassersteinDist p f₁ f₂ := by
    intro f₁ f₂
    refine le_iInf fun π => le_iInf fun hπ => ?_
    have : IsProbabilityMeasure π := hπ.prob
    let π' : Measure (Vec n × Vec n) := π.map Prod.swap
    have hπ' : IsCoupling π' f₂ (LogConcaveEntropy278.densityMeasure volume f₁) := by
      refine ⟨⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_, ?_⟩
      · rw [Measure.map_map measurable_fst measurable_swap]; exact hπ.snd
      · rw [Measure.map_map measurable_snd measurable_swap]; exact hπ.fst
    refine (iInf_le_of_le π' (iInf_le_of_le hπ' le_rfl)).trans (le_of_eq ?_)
    dsimp only [lpDispNorm, π']
    have hmeas : AEStronglyMeasurable (fun z : Vec n × Vec n => euclidNorm (z.2 - z.1)) (π.map Prod.swap) := by
      have hc : Continuous (fun z : Vec n × Vec n => euclidNorm (z.2 - z.1)) := by
        unfold euclidNorm euclidNormSq; fun_prop
      exact hc.aestronglyMeasurable
    rw [eLpNorm_map_measure hmeas measurable_swap.aemeasurable]
    congr 1; funext z
    simp only [Function.comp_apply, Prod.swap, euclidNorm, euclidNormSq, Pi.sub_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  exact le_antisymm (hle f g) (hle g f)

/-- **Theorem 8.1 (`th:modulus`)** proved from `thm_5_1_rotated` and `lem_6_1`. -/
theorem thm_8_1_of_profile_and_envelope
    {C_prof C_env : ℝ} (hC_prof : 0 < C_prof) (hC_env : 0 < C_env)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C_prof * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k)
    (henv : ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef →
        Real.log (∫ y : Vec n, envelopeQ f Γ y) ≤ C_env * Real.sqrt ((n : ℝ) * Γ.trace)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
        ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
        ∀ (p : ℝ≥0∞), 1 ≤ p →
          (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
            let δ : Vec n × Vec n → Vec n := fun z => z.2 - μ_X z.2
            lpDispNorm p π δ ≠ ∞ →
            extEntropy ν_Y ≤
              ((diffEntropy f + C * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal)) ∧
          (let δ : Vec n × Vec n → Vec n := fun z => z.2 - z.1;
            lpDispNorm p π δ ≠ ∞ →
            extEntropy ν_Y ≤
              ((diffEntropy f + C * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal))) ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
          Integrable (fun y => euclidNormSq y) ν_Y →
        ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
          (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
            let Sig := dispSecondMoment π (fun z => z.2 - μ_X z.2)
            extEntropy ν_Y ≤
              ((diffEntropy f +
                C * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal)) ∧
          (let Sig := dispSecondMoment π (fun z => z.2 - z.1);
            extEntropy ν_Y ≤
              ((diffEntropy f +
                C * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal))) ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
        ∀ (p : ℝ≥0∞), 1 ≤ p →
          wassersteinDist p f g ≠ ∞ →
          |diffEntropy g - diffEntropy f| ≤
            C * phiModulus p ((n : ℝ) * (wassersteinDist p f g).toReal)) := by
  obtain ⟨C₁, hC₁, hlp⟩ := lp_modulus_bound_of_profile hC_prof hprof
  set C : ℝ := max C₁ (C_env + 1 / 4)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hC₁_le : C₁ ≤ C := le_max_left _ _
  have hC₂_le : C_env + 1 / 4 ≤ C := le_max_right _ _
  have hphi_nn : ∀ (p : ℝ≥0∞) (t : ℝ), 0 ≤ phiModulus p t := fun p t => by
    unfold phiModulus
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact (not_le.mp h1).le
    · exact Real.rpow_nonneg (not_le.mp h1).le _
    · exact Real.rpow_nonneg (not_le.mp h1).le _
  -- Part 1: `(8.2)` with constant `C`
  have hpart1 : ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
      ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
      ∀ (p : ℝ≥0∞), 1 ≤ p →
        (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
          let δ : Vec n × Vec n → Vec n := fun z => z.2 - μ_X z.2
          lpDispNorm p π δ ≠ ∞ →
          extEntropy ν_Y ≤
            ((diffEntropy f + C * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal)) ∧
        (let δ : Vec n × Vec n → Vec n := fun z => z.2 - z.1;
          lpDispNorm p π δ ≠ ∞ →
          extEntropy ν_Y ≤
            ((diffEntropy f + C * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal)) := by
    intro n hn f hf ν_Y hν π hπ p hp
    obtain ⟨hc, hu⟩ := hlp n hn f hf ν_Y hν π hπ p hp
    refine ⟨fun μ_X hμ hfin => (hc μ_X hμ hfin).trans (EReal.coe_le_coe_iff.mpr ?_),
      fun hfin => (hu hfin).trans (EReal.coe_le_coe_iff.mpr ?_)⟩
    · linarith [mul_le_mul_of_nonneg_right hC₁_le (hphi_nn p ((n : ℝ) * (lpDispNorm p π fun z => z.2 - μ_X z.2).toReal))]
    · linarith [mul_le_mul_of_nonneg_right hC₁_le (hphi_nn p ((n : ℝ) * (lpDispNorm p π fun z => z.2 - z.1).toReal))]
  -- Part 2: `(8.3)` with constant `C`
  have hpart2 : ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
        Integrable (fun y => euclidNormSq y) ν_Y →
      ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
        (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
          let Sig := dispSecondMoment π (fun z => z.2 - μ_X z.2)
          extEntropy ν_Y ≤
            ((diffEntropy f +
              C * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal)) ∧
        (let Sig := dispSecondMoment π (fun z => z.2 - z.1);
          extEntropy ν_Y ≤
            ((diffEntropy f +
              C * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal)) := by
    intro n hn f hf ν_Y hν hν2 π hπ
    obtain ⟨hc, hu⟩ := second_moment_bound_of_envelope hC_env henv hn hf hν hν2 hπ
    refine ⟨fun μ_X hμ => (hc μ_X hμ).trans (EReal.coe_le_coe_iff.mpr ?_),
      hu.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
    · have hnn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt (dispSecondMoment π (fun z => z.2 - μ_X z.2))).trace) ^ ((2 : ℝ) / 3) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg
          (matrix_sqrt_trace_opt (by
            have hν2_π : Integrable (fun z : Vec n × Vec n => euclidNormSq z.2) π := by
              have h1 : Integrable (fun y : Vec n => euclidNormSq y) (π.map Prod.snd) := by rwa [hπ.snd]
              exact (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).mp h1
            have hμ2_π := condMean_integrable_sq hf.logLaw hπ hμ
            have hδm : Measurable (fun z : Vec n × Vec n => z.2 - μ_X z.2) :=
              measurable_snd.sub (hμ.measurable.comp measurable_snd)
            have hδ2 : Integrable (fun z : Vec n × Vec n => euclidNormSq (z.2 - μ_X z.2)) π := by
              refine ((hν2_π.add hμ2_π).const_mul 2).mono'
                (Finset.measurable_sum _ fun i _ => ((continuous_apply i).measurable.comp hδm).pow_const 2).aestronglyMeasurable
                (.of_forall fun z => ?_)
              rw [Real.norm_of_nonneg (euclidNormSq_nonneg _)]
              simp only [euclidNormSq, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i _ => ?_
              nlinarith [sq_nonneg (z.2 i + μ_X z.2 i)]
            exact (dispSecondMoment_props hδm hδ2).1)).1 _)
      have hmul := mul_le_mul_of_nonneg_right hC₂_le hnn
      linarith
    · have hnn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt (dispSecondMoment π (fun z => z.2 - z.1))).trace) ^ ((2 : ℝ) / 3) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg
          (matrix_sqrt_trace_opt (by
            have hν2_π : Integrable (fun z : Vec n × Vec n => euclidNormSq z.2) π := by
              have h1 : Integrable (fun y : Vec n => euclidNormSq y) (π.map Prod.snd) := by rwa [hπ.snd]
              exact (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).mp h1
            obtain ⟨_, _, _, _, hcoord2_π⟩ := coupling_fst_props hf.logLaw hπ
            have h12_π : Integrable (fun z : Vec n × Vec n => euclidNormSq z.1) π :=
              integrable_finsetSum _ fun i _ => hcoord2_π i
            have hδm : Measurable (fun z : Vec n × Vec n => z.2 - z.1) := measurable_snd.sub measurable_fst
            have hδ2 : Integrable (fun z : Vec n × Vec n => euclidNormSq (z.2 - z.1)) π := by
              refine ((hν2_π.add h12_π).const_mul 2).mono'
                (Finset.measurable_sum _ fun i _ => ((continuous_apply i).measurable.comp hδm).pow_const 2).aestronglyMeasurable
                (.of_forall fun z => ?_)
              rw [Real.norm_of_nonneg (euclidNormSq_nonneg _)]
              simp only [euclidNormSq, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i _ => ?_
              nlinarith [sq_nonneg (z.2 i + z.1 i)]
            exact (dispSecondMoment_props hδm hδ2).1)).1 _)
      have hmul := mul_le_mul_of_nonneg_right hC₂_le hnn
      linarith
  -- Part 3: `(8.4)` from Part 1 + symmetry + continuity of `phiModulus p`
  have hpart3 : ∀ (n : ℕ), 1 ≤ n →
      ∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
      ∀ (p : ℝ≥0∞), 1 ≤ p →
        wassersteinDist p f g ≠ ∞ →
        |diffEntropy g - diffEntropy f| ≤
          C * phiModulus p ((n : ℝ) * (wassersteinDist p f g).toReal) := by
    have honesided : ∀ (n : ℕ), 1 ≤ n →
        ∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
        ∀ (p : ℝ≥0∞), 1 ≤ p →
          wassersteinDist p f g ≠ ∞ →
          diffEntropy g - diffEntropy f ≤
            C * phiModulus p ((n : ℝ) * (wassersteinDist p f g).toReal) := by
      intro n hn f g hf hg p hp hfin
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hcont : ContinuousWithinAt (phiModulus p) (Set.Ici (0 : ℝ))
          ((n : ℝ) * (wassersteinDist p f g).toReal) :=
        phiModulus_continuousOn hp _ (mul_nonneg hn_pos.le ENNReal.toReal_nonneg)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / C) (div_pos hε hC_pos)
      set target : ℝ≥0∞ := wassersteinDist p f g + ENNReal.ofReal (δ / (2 * (n : ℝ)))
      have hlt : wassersteinDist p f g < target :=
        ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      unfold wassersteinDist at hlt
      obtain ⟨π, hπ_lt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hπ, hlp_lt⟩ := iInf_lt_iff.mp hπ_lt
      have hlp_fin : lpDispNorm p π (fun z => z.2 - z.1) ≠ ∞ :=
        (lt_of_lt_of_le hlp_lt (le_of_eq rfl)).ne.trans_eq rfl |> fun _ =>
          (lt_trans hlp_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, ENNReal.ofReal_lt_top⟩)).ne
      have hνg := hasDensityFiniteFirstMoment_of_logConcave hg.logLaw
      have hbound := (hpart1 n hn f hf (LogConcaveEntropy278.densityMeasure volume g) hνg π hπ p hp).2 hlp_fin
      have hext_eq : extEntropy (LogConcaveEntropy278.densityMeasure volume g) = (diffEntropy g : EReal) :=
        hg.logLaw.law.relDiffEntropy_eq
      rw [hext_eq, EReal.coe_le_coe_iff] at hbound
      have hW_le : wassersteinDist p f g ≤ lpDispNorm p π (fun z => z.2 - z.1) :=
        iInf_le_of_le π (iInf_le_of_le hπ le_rfl)
      have hdist_r : dist ((n : ℝ) * (lpDispNorm p π (fun z => z.2 - z.1)).toReal)
          ((n : ℝ) * (wassersteinDist p f g).toReal) < δ := by
        rw [Real.dist_eq]
        have hlo : (wassersteinDist p f g).toReal ≤ (lpDispNorm p π (fun z => z.2 - z.1)).toReal :=
          ENNReal.toReal_mono hlp_fin hW_le
        have hhi : (lpDispNorm p π (fun z => z.2 - z.1)).toReal <
            (wassersteinDist p f g).toReal + δ / (2 * (n : ℝ)) := by
          have h1 := ENNReal.toReal_strict_mono
            (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, ENNReal.ofReal_lt_top⟩).ne hlp_lt
          rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h1
          exact h1
        rw [abs_of_nonneg (by nlinarith)]
        have hmul : (n : ℝ) * (δ / (2 * (n : ℝ))) = δ / 2 := by field_simp [hn_pos.ne']
        nlinarith
      have hphi_close := hδ_cont (mul_nonneg hn_pos.le ENNReal.toReal_nonneg) hdist_r
      rw [Real.dist_eq] at hphi_close
      have hphi_le : phiModulus p ((n : ℝ) * (lpDispNorm p π (fun z => z.2 - z.1)).toReal) ≤
          phiModulus p ((n : ℝ) * (wassersteinDist p f g).toReal) + ε / C := by
        linarith [le_abs_self (phiModulus p ((n : ℝ) * (lpDispNorm p π (fun z => z.2 - z.1)).toReal) -
          phiModulus p ((n : ℝ) * (wassersteinDist p f g).toReal))]
      have hmul := mul_le_mul_of_nonneg_left hphi_le hC_pos.le
      rw [mul_add, mul_div_cancel₀ _ hC_pos.ne'] at hmul
      linarith
    intro n hn f g hf hg p hp hfin
    rw [abs_le]
    refine ⟨?_, honesided n hn f g hf hg p hp hfin⟩
    have hsym := honesided n hn g f hg hf p hp (by rwa [wassersteinDist_symm])
    rw [wassersteinDist_symm] at hsym
    linarith
  exact ⟨C, hC_pos, hpart1, hpart2, hpart3⟩

end Theorem81

end ProjectionLoss

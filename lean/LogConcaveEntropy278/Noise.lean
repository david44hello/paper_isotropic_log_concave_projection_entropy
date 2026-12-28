-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Affine
public import LogConcaveEntropy278.Density
public import LogConcaveEntropy278.Gibbs

@[expose] public section
noncomputable section
open MeasureTheory

namespace LogConcaveEntropy278

/-! # Entropy gain from independent additive noise

The joint reference measure uses the noise law itself in the first coordinate.
Thus the noise may be discrete or singular with respect to volume.
-/

open LogConcaveEntropy278.Affine (Vec)

variable {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ] {f : Vec n → ℝ}

/-- Density of the noise and the noisy observation relative to `μ.prod volume`. -/
def noiseJoint (f : Vec n → ℝ) (z : Vec n × Vec n) : ℝ := f (z.2 - z.1)

/-- Density of the noisy observation, obtained by averaging translates of the input. -/
def noiseOutput (f : Vec n → ℝ) (y : Vec n) : ℝ := ∫ w, noiseJoint f (w, y) ∂μ

/-- Subtracting the noise in each fiber preserves the volume of every measurable set. -/
private lemma measurePreserving_noiseSub :
    MeasurePreserving (fun z : Vec n × Vec n => z.2 - z.1) (μ.prod volume) volume := by
  have hm : Measurable (fun z : Vec n × Vec n => z.2 - z.1) :=
    measurable_snd.sub measurable_fst
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  change (∫⁻ w, volume ((fun y => y - w) ⁻¹' s) ∂μ) = volume s
  simp_rw [fun w => (measurePreserving_sub_right volume w).measure_preimage hs.nullMeasurableSet]
  rw [lintegral_const, measure_univ, mul_one]

private lemma integral_noiseJoint (hi : Integrable f volume) :
    (∫ z, noiseJoint f z ∂μ.prod volume) = ∫ x, f x := by
  have h := measurePreserving_noiseSub μ
  have hm : AEStronglyMeasurable f (Measure.map (fun z => z.2 - z.1) (μ.prod volume)) :=
    h.map_eq.symm ▸ hi.aestronglyMeasurable
  exact (integral_map h.measurable.aemeasurable hm).symm.trans (by rw [h.map_eq])

/-- Translation in each fiber preserves both normalization and finite entropy. -/
theorem law_noiseJoint (hf : Law volume f) : Law (μ.prod volume) (noiseJoint f) where
  nonneg z := hf.nonneg (z.2 - z.1)
  integrable := (measurePreserving_noiseSub μ).integrable_comp_of_integrable hf.integrable
  mass := (integral_noiseJoint μ hf.integrable).trans hf.mass
  logInt := (measurePreserving_noiseSub μ).integrable_comp_of_integrable hf.logInt

/-- Relative to the noise law times volume, the joint entropy is the input entropy. -/
theorem entropy_noiseJoint (hf : Law volume f) :
    entropy (μ.prod volume) (noiseJoint f) = entropy volume f :=
  congrArg Neg.neg (integral_noiseJoint μ hf.logInt)

/-- A zero of the output density has zero joint density for almost every noise value,
outside a volume-null set of observations. -/
theorem noiseOutput_pos_ae (hf : Law volume f) (hm : Measurable f) :
    ∀ᵐ z ∂μ.prod volume, 0 < noiseJoint f z → 0 < noiseOutput μ f z.2 := by
  have hp := law_noiseJoint μ hf
  have hmp : Measurable (noiseJoint f) := hm.comp (measurable_snd.sub measurable_fst)
  have hmg : Measurable (noiseOutput μ f) :=
    (hmp.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hs : MeasurableSet {z | 0 < noiseJoint f z → 0 < noiseOutput μ f z.2} :=
    (measurableSet_lt measurable_const hmp).imp
      (measurableSet_lt measurable_const (hmg.comp measurable_snd))
  rw [Measure.ae_prod_iff_ae_ae hs, Measure.ae_ae_comm
    (p := fun w y => 0 < noiseJoint f (w, y) → 0 < noiseOutput μ f y) hs]
  filter_upwards [hp.integrable.prod_left_ae] with y hy
  have hn : 0 ≤ fun w => noiseJoint f (w, y) := fun w => hp.nonneg (w, y)
  have hg : 0 ≤ noiseOutput μ f y := integral_nonneg hn
  rcases hg.eq_or_lt with he | hpos
  · filter_upwards [(integral_eq_zero_iff_of_nonneg hn hy).mp he.symm] with w hw
    exact fun hw' => (hw'.ne' hw).elim
  · exact .of_forall fun _ _ => hpos

/-- The joint expectation of the output log-density reduces to the marginal
integral. The same reduction with absolute values gives integrability. -/
theorem noiseOutput_cross_integral (hf : Law volume f) (hg : Law volume (noiseOutput μ f)) :
    Integrable (fun z => noiseJoint f z * Real.log (noiseOutput μ f z.2)) (μ.prod volume) ∧
      (∫ z, noiseJoint f z * Real.log (noiseOutput μ f z.2) ∂μ.prod volume) =
        ∫ y, noiseOutput μ f y * Real.log (noiseOutput μ f y) := by
  have hp := law_noiseJoint μ hf
  have hi : Integrable (fun z => noiseJoint f z * Real.log (noiseOutput μ f z.2))
      (μ.prod volume) := by
    have hm : AEStronglyMeasurable (fun z => noiseJoint f z * Real.log (noiseOutput μ f z.2))
        (μ.prod volume) :=
      hp.integrable.aestronglyMeasurable.mul
        hg.integrable.aemeasurable.log.aestronglyMeasurable.comp_snd
    refine (integrable_prod_iff' hm).2 ⟨?_, hg.logInt.norm.congr ?_⟩
    · filter_upwards [hp.integrable.prod_left_ae] with y hy
      exact hy.mul_const (Real.log (noiseOutput μ f y))
    · filter_upwards with y
      change ‖noiseOutput μ f y * Real.log (noiseOutput μ f y)‖ =
        ∫ w, ‖noiseJoint f (w, y) * Real.log (noiseOutput μ f y)‖ ∂μ
      simp_rw [norm_mul, Real.norm_of_nonneg (hg.nonneg _), Real.norm_of_nonneg (hp.nonneg _)]
      rw [integral_mul_const]
      rfl
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  simp_rw [integral_mul_const]
  rfl

/-- The integrand defining the relative entropy is integrable. -/
theorem integrable_mul_log_div_noiseOutput (hf : Law volume f) (hm : Measurable f)
    (hg : Law volume (noiseOutput μ f)) :
    Integrable (fun z => noiseJoint f z * Real.log (noiseJoint f z / noiseOutput μ f z.2))
      (μ.prod volume) :=
  integrable_mul_log_div (law_noiseJoint μ hf) (noiseOutput_pos_ae μ hf hm)
    (noiseOutput_cross_integral μ hf hg).1

/-- Equivalently, the log ratio is integrable under the joint probability law. -/
theorem integrable_log_div_noiseOutput (hf : Law volume f) (hm : Measurable f)
    (hg : Law volume (noiseOutput μ f)) :
    Integrable (fun z => Real.log (noiseJoint f z / noiseOutput μ f z.2))
      (densityMeasure (μ.prod volume) (noiseJoint f)) := by
  rw [(law_noiseJoint μ hf).integrable_iff]
  simpa only [mul_comm] using integrable_mul_log_div_noiseOutput μ hf hm hg

/-- The relative entropy of the joint law against the product of its marginals
equals the gain in differential entropy under independent additive noise. -/
theorem kl_noise_eq_entropy_sub (hf : Law volume f) (hm : Measurable f)
    (hg : Law volume (noiseOutput μ f)) :
    kl (μ.prod volume) (noiseJoint f) (fun z => noiseOutput μ f z.2) =
      entropy volume (noiseOutput μ f) - entropy volume f := by
  obtain ⟨hi, he⟩ := noiseOutput_cross_integral μ hf hg
  rw [kl_eq_neg_entropy_sub_integral (law_noiseJoint μ hf) (noiseOutput_pos_ae μ hf hm) hi,
    entropy_noiseJoint μ hf, he]
  unfold entropy
  ring

/-- Independent additive noise has nonnegative entropy gain. -/
theorem entropy_gain_noise_nonneg (hf : Law volume f) (hm : Measurable f)
    (hg : Law volume (noiseOutput μ f)) :
    0 ≤ entropy volume (noiseOutput μ f) - entropy volume f := by
  rw [← kl_noise_eq_entropy_sub μ hf hm hg]
  refine kl_nonneg (law_noiseJoint μ hf) (hg.integrable.comp_snd μ) ?_
    (.of_forall fun z => hg.nonneg z.2) (noiseOutput_pos_ae μ hf hm)
    (noiseOutput_cross_integral μ hf hg).1
  rw [integral_fun_snd, probReal_univ, one_smul, hg.mass]

end LogConcaveEntropy278

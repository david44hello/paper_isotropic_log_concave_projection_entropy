-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Noise
public import LogConcaveEntropy278.Finiteness

@[expose] public section
noncomputable section
open MeasureTheory

namespace LogConcaveEntropy278

/-! # Finite entropy after adding independent noise

Translation in the observation coordinate lets us bound the output second
moments by the input and noise second moments, even for singular noise.
-/

open LogConcaveEntropy278.Affine (Vec FiniteSecondMoments)

variable {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ] {f : Vec n → ℝ} {M : ℝ}

private theorem measurePreserving_noiseShear :
    MeasurePreserving (fun z : Vec n × Vec n => (z.1, z.2 - z.1))
      (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).skew_product (g := fun w y => y - w)
    (measurable_snd.sub measurable_fst)
    (.of_forall fun w => (measurePreserving_sub_right volume w).map_eq)

/-- Finite coordinate second moments are preserved by adding independent noise
with finite coordinate second moments. -/
theorem finiteSecondMoments_noiseOutput (hf : Law volume f) (hf₂ : FiniteSecondMoments f)
    (hμ : ∀ i, Integrable (fun w => w i ^ 2) μ) :
    FiniteSecondMoments (noiseOutput μ f) := by
  intro i
  have hb := (((hf₂ i).comp_snd μ).add ((hμ i).mul_prod hf.integrable)).const_mul (2 : ℝ)
  have hp := law_noiseJoint μ hf
  have hj : Integrable (fun z => z.2 i ^ 2 * noiseJoint f z) (μ.prod volume) := by
    have hc : Continuous (fun z : Vec n × Vec n => z.2 i ^ 2) := by fun_prop
    refine ((measurePreserving_noiseShear μ).integrable_comp_of_integrable hb).mono_nonneg
      (hc.aestronglyMeasurable.mul hp.integrable.aestronglyMeasurable)
      (.of_forall fun z => mul_nonneg (sq_nonneg _) (hp.nonneg z)) ?_
    filter_upwards with z
    change z.2 i ^ 2 * f (z.2 - z.1) ≤
      2 * ((z.2 i - z.1 i) ^ 2 * f (z.2 - z.1) + z.1 i ^ 2 * f (z.2 - z.1))
    rw [← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hf.nonneg _)
    simpa only [sub_add_cancel] using add_sq_le (a := z.2 i - z.1 i) (b := z.1 i)
  simpa only [integral_const_mul, noiseOutput] using hj.integral_prod_right

/-- An almost everywhere upper bound passes to the output of the noise channel. -/
theorem noiseOutput_ae_le (hf : Law volume f) (hb : ∀ᵐ x, f x ≤ M) :
    ∀ᵐ y, noiseOutput μ f y ≤ M := by
  have ht : MeasurePreserving (fun z : Vec n × Vec n => z.1 - z.2)
      (volume.prod μ) volume :=
    measurePreserving_snd.comp
      ((measurePreserving_noiseShear μ).comp Measure.measurePreserving_swap)
  filter_upwards [Measure.ae_ae_of_ae_prod (ht.quasiMeasurePreserving.ae hb)] with y hy
  calc
    noiseOutput μ f y ≤ ∫ _w, M ∂μ :=
      integral_mono_of_nonneg (.of_forall fun w => hf.nonneg (y - w)) (integrable_const M) hy
    _ = M := by rw [integral_const, probReal_univ, one_smul]

/-- A bounded density and independent noise with finite second moments have
an output density of finite entropy. An almost everywhere bound suffices. -/
theorem law_noiseOutput_of_ae_bounded (hf : Law volume f) (hb : ∀ᵐ x, f x ≤ M)
    (hf₂ : FiniteSecondMoments f) (hμ : ∀ i, Integrable (fun w => w i ^ 2) μ) :
    Law volume (noiseOutput μ f) := by
  have hp := law_noiseJoint μ hf
  exact Affine.law_of_ae_bounded_finiteSecondMoments
    (fun y => integral_nonneg fun w => hp.nonneg (w, y))
    ((integral_prod_symm _ hp.integrable).symm.trans hp.mass)
    (noiseOutput_ae_le μ hf hb) (finiteSecondMoments_noiseOutput μ hf hf₂ hμ)

/-- The output of a bounded input law has finite entropy when the input
and noise have finite second moments. -/
theorem law_noiseOutput (hf : Law volume f) (hb : ∀ x, f x ≤ M)
    (hf₂ : FiniteSecondMoments f) (hμ : ∀ i, Integrable (fun w => w i ^ 2) μ) :
    Law volume (noiseOutput μ f) :=
  law_noiseOutput_of_ae_bounded μ hf (.of_forall hb) hf₂ hμ

/-- The relative entropy identity under hypotheses on the input and noise alone. -/
theorem kl_noise_eq_entropy_sub_of_finiteSecondMoments (hf : Law volume f)
    (hm : Measurable f) (hb : ∀ x, f x ≤ M) (hf₂ : FiniteSecondMoments f)
    (hμ : ∀ i, Integrable (fun w => w i ^ 2) μ) :
    kl (μ.prod volume) (noiseJoint f) (fun z => noiseOutput μ f z.2) =
      entropy volume (noiseOutput μ f) - entropy volume f :=
  kl_noise_eq_entropy_sub μ hf hm (law_noiseOutput μ hf hb hf₂ hμ)

/-- Independent additive noise of finite second moments cannot decrease
the entropy of a bounded measurable input law of finite second moments. -/
theorem entropy_gain_noise_nonneg_of_finiteSecondMoments (hf : Law volume f)
    (hm : Measurable f) (hb : ∀ x, f x ≤ M) (hf₂ : FiniteSecondMoments f)
    (hμ : ∀ i, Integrable (fun w => w i ^ 2) μ) :
    0 ≤ entropy volume (noiseOutput μ f) - entropy volume f :=
  entropy_gain_noise_nonneg μ hf hm (law_noiseOutput μ hf hb hf₂ hμ)

end LogConcaveEntropy278

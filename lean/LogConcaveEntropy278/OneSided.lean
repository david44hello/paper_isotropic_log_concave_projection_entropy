-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Gibbs
public import LogConcaveEntropy278.Port.PaperLib.InformationTheory.Entropy.Differential

@[expose] public section
noncomputable section
open MeasureTheory InformationTheory

namespace LogConcaveEntropy278

variable {X : Type*} [MeasurableSpace X] {μ P : Measure X} [SigmaFinite μ]
  [IsProbabilityMeasure P] {q : X → ℝ}

/-- An upper comparison valid also for entropy minus infinity. The envelope q
can vanish outside a set of full P-measure. Singular targets are allowed. -/
theorem relDiffEntropy_le_log_mass_sub_integral
    (hm : 0 < ∫ x, q x ∂μ) (hn : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hs : ∀ᵐ x ∂P, 0 < q x) (hi : Integrable (fun x => Real.log (q x)) P) :
    relDiffEntropy μ P ≤
      ((Real.log (∫ x, q x ∂μ) - (∫ x, Real.log (q x) ∂P) : ℝ) : EReal) := by
  by_cases ha : P ≪ μ
  · by_cases ht : TauCeti.boltzmannEntropy μ P = ⊤
    · rw [relDiffEntropy_def, ht, EReal.neg_top]
      exact bot_le
    let f := fun x => (P.rnDeriv μ x).toReal
    have hf : (∫ x, f x ∂μ) = 1 := (Measure.integral_toReal_rnDeriv ha).trans probReal_univ
    have hfi : Integrable f μ := Integrable.of_integral_ne_zero (hf.trans_ne one_ne_zero)
    have hqi : Integrable q μ := Integrable.of_integral_ne_zero hm.ne'
    have hcross : Integrable (fun x => f x * Real.log (q x)) μ :=
      (integrable_toReal_rnDeriv_mul_iff ha).mpr hi
    have hs' : ∀ᵐ x ∂μ, 0 < f x → 0 < q x := by
      filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (ν := μ) hs] with x hx
      exact fun hp => hx (fun h => by simp [f,h] at hp)
    have hb : TauCeti.boltzmannEntropy μ P ≠ ⊥ := by
      rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous ha]
      refine TauCeti.potentialEnergy_ne_bot_of_le ((hfi.sub' hqi).add hcross) ?_
      filter_upwards [hn,hs'] with x hx hx'
      change f x - q x + f x * Real.log (q x) ≤ f x * Real.log (f x)
      rcases (show 0 ≤ f x from ENNReal.toReal_nonneg).eq_or_lt with h | h
      · simp [← h,hx]
      have hle := (gibbs_pointwise h.le hx hx').1
      rw [Real.log_div h.ne' (hx' h).ne', mul_sub] at hle
      linarith
    have hlog := (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot ha).mpr ⟨ht,hb⟩
    have hL : Law μ f := ⟨fun _ => ENNReal.toReal_nonneg, hfi, hf, hlog⟩
    rw [relDiffEntropy_of_integrable ha hlog, EReal.coe_le_coe_iff,
      ← integral_toReal_rnDeriv_mul ha (f := fun x => Real.log (q x))]
    let Z := ∫ x, q x ∂μ
    have hmul := mul_log_div_ae (g := fun _ => Z) hL hs' (.of_forall fun _ _ => hm)
    have hZ := hfi.mul_const (Real.log Z)
    have h := entropy_le_cross_entropy (g := fun x => q x / Z) hL (hqi.div_const Z)
      (by rw [integral_div, div_self hm.ne']) (hn.mono fun _ hx => div_nonneg hx hm.le)
      (hs'.mono fun _ hx hfx => div_pos (hx hfx) hm) ((hcross.sub hZ).congr hmul.symm)
    rw [integral_congr_ae hmul, integral_sub hcross hZ, integral_mul_const, hf,
      one_mul, neg_sub] at h
    exact h
  · rw [relDiffEntropy_of_not_absolutelyContinuous ha]
    exact bot_le

end LogConcaveEntropy278

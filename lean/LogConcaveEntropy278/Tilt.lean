-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Gibbs

@[expose] public section
noncomputable section
open MeasureTheory

namespace LogConcaveEntropy278

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g q t : X → ℝ}

/-- Gibbs' bound against an unnormalized envelope. Positivity of its real integral
already ensures integrability. Only its logarithm weighted by `f` needs to be integrable. -/
theorem entropy_le_log_integral_sub_integral (hf : Law μ f)
    (hm : 0 < ∫ x, q x ∂μ) (hn : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < q x)
    (hcross : Integrable (fun x => f x * Real.log (q x)) μ) :
    entropy μ f ≤ Real.log (∫ x, q x ∂μ) - ∫ x, f x * Real.log (q x) ∂μ := by
  let Z := ∫ x, q x ∂μ
  have hi : Integrable q μ := by
    by_contra h
    exact hm.ne' (integral_undef h)
  have hmass : (∫ x, q x / Z ∂μ) = 1 := by
    rw [integral_div, div_self hm.ne']
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ q x / Z :=
    hn.mono fun _ hx => div_nonneg hx hm.le
  have hpos : ∀ᵐ x ∂μ, 0 < f x → 0 < q x / Z :=
    hs.mono fun _ hx hfx => div_pos (hx hfx) hm
  have heq := mul_log_div_ae (g := fun _ => Z) hf hs (.of_forall fun _ _ => hm)
  have hc := hf.integrable.mul_const (Real.log Z)
  have h := entropy_le_cross_entropy hf (hi.div_const Z) hmass hnonneg hpos
    ((hcross.sub hc).congr heq.symm)
  rwa [integral_congr_ae heq, integral_sub hcross hc, integral_mul_const, hf.mass,
    one_mul, neg_sub] at h

/-- An integrable exponential tilt of a probability density has positive mass. -/
theorem integral_mul_exp_pos (hg : Law μ g)
    (htilt : Integrable (fun x => g x * Real.exp (t x)) μ) :
    0 < ∫ x, g x * Real.exp (t x) ∂μ := by
  have hn : ∀ x, 0 ≤ g x * Real.exp (t x) :=
    fun x => mul_nonneg (hg.nonneg x) (Real.exp_pos _).le
  refine (integral_nonneg hn).lt_of_ne ?_
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hn) htilt).mp h.symm
  have hgzero : g =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hz] with x hx
    exact (mul_eq_zero.mp hx).resolve_right (Real.exp_ne_zero _)
  have hmass := hg.mass
  rw [integral_congr_ae hgzero, integral_zero] at hmass
  exact zero_ne_one hmass

/-- The entropy variational inequality for an exponential tilt of `g`.
The tilted density need not have finite entropy. -/
theorem integral_mul_le_kl_add_log_integral_mul_exp (hf : Law μ f) (hg : Law μ g)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hcross : Integrable (fun x => f x * Real.log (g x)) μ)
    (ht : Integrable (fun x => f x * t x) μ)
    (htilt : Integrable (fun x => g x * Real.exp (t x)) μ) :
    (∫ x, f x * t x ∂μ) ≤ kl μ f g + Real.log (∫ x, g x * Real.exp (t x) ∂μ) := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ g x * Real.exp (t x) :=
    .of_forall fun x => mul_nonneg (hg.nonneg x) (Real.exp_pos _).le
  have hp : ∀ᵐ x ∂μ, 0 < f x → 0 < g x * Real.exp (t x) :=
    hs.mono fun _ hx hfx => mul_pos (hx hfx) (Real.exp_pos _)
  have heq : (fun x => f x * Real.log (g x * Real.exp (t x))) =ᵐ[μ]
      fun x => f x * Real.log (g x) + f x * t x := by
    filter_upwards [hs] with x hx
    rcases (hf.nonneg x).eq_or_lt with hfx | hfx
    · simp [← hfx]
    rw [Real.log_mul (hx hfx).ne' (Real.exp_ne_zero _), Real.log_exp, mul_add]
  have h := entropy_le_log_integral_sub_integral hf (integral_mul_exp_pos hg htilt)
    hn hp ((hcross.add ht).congr heq.symm)
  rw [integral_congr_ae heq, integral_add hcross ht] at h
  rw [kl_eq_neg_entropy_sub_integral hf hs hcross]
  linarith

/-- Optimize a one-sided quadratic bound, allowing zero variance proxy. -/
theorem le_sqrt_of_forall_mul_le_quadratic {m k v : ℝ} (hv : 0 ≤ v)
    (h : ∀ s : ℝ, 0 < s → s * m ≤ k + v * s ^ 2 / 2) :
    m ≤ Real.sqrt (2 * v * k) := by
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (Real.sqrt_nonneg _)
  rcases hv.eq_or_lt with hz | hv'
  · have hb := h ((|k| + 1) / m) (by positivity)
    rw [div_mul_cancel₀ _ hm.ne', ← hz, zero_mul, zero_div, add_zero] at hb
    linarith [le_abs_self k]
  have hb := h (m / v) (div_pos hm hv')
  field_simp at hb
  apply Real.le_sqrt_of_sq_le
  linarith

/-- A one-sided subgaussian moment bound under `g` controls the mean under `f`.
It suffices to know the exponential moments for positive parameters. -/
theorem integral_mul_le_sqrt_of_subgaussian (hf : Law μ f) (hg : Law μ g)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hcross : Integrable (fun x => f x * Real.log (g x)) μ)
    (ht : Integrable (fun x => f x * t x) μ) {v : ℝ} (hv : 0 ≤ v)
    (htilt : ∀ s : ℝ, 0 < s → Integrable (fun x => g x * Real.exp (s * t x)) μ)
    (hmgf : ∀ s : ℝ, 0 < s →
      Real.log (∫ x, g x * Real.exp (s * t x) ∂μ) ≤ v * s ^ 2 / 2) :
    (∫ x, f x * t x ∂μ) ≤ Real.sqrt (2 * v * kl μ f g) := by
  apply le_sqrt_of_forall_mul_le_quadratic hv
  intro s hpos
  have hi : Integrable (fun x => f x * (s * t x)) μ := by
    simpa only [mul_left_comm s] using ht.const_mul s
  have h := integral_mul_le_kl_add_log_integral_mul_exp hf hg hs hcross hi (htilt s hpos)
  simp only [mul_left_comm _ s, integral_const_mul] at h
  exact h.trans (add_le_add le_rfl (hmgf s hpos))

/-- For a two-sided subgaussian bound, the squared mean is controlled by relative
entropy. The product form includes the case of a zero variance proxy. -/
theorem sq_integral_mul_le_of_subgaussian (hf : Law μ f) (hg : Law μ g)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hcross : Integrable (fun x => f x * Real.log (g x)) μ)
    (ht : Integrable (fun x => f x * t x) μ) {v : ℝ} (hv : 0 ≤ v)
    (htilt : ∀ s : ℝ, Integrable (fun x => g x * Real.exp (s * t x)) μ)
    (hmgf : ∀ s : ℝ, Real.log (∫ x, g x * Real.exp (s * t x) ∂μ) ≤ v * s ^ 2 / 2) :
    (∫ x, f x * t x ∂μ) ^ 2 ≤ 2 * v * kl μ f g := by
  have hk := kl_nonneg hf hg.integrable hg.mass (.of_forall hg.nonneg) hs hcross
  have hn : 0 ≤ 2 * v * kl μ f g := by positivity
  rw [← Real.sq_sqrt hn, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
  refine ⟨?_, integral_mul_le_sqrt_of_subgaussian hf hg hs hcross ht hv
    (fun s _ => htilt s) (fun s _ => hmgf s)⟩
  have ht' : Integrable (fun x => f x * -t x) μ :=
    ht.neg.congr (.of_forall fun _ => (mul_neg _ _).symm)
  have h := integral_mul_le_sqrt_of_subgaussian hf hg hs hcross ht' hv
    (fun s _ => by simpa only [neg_mul, mul_neg] using htilt (-s))
    (fun s _ => by simpa only [neg_mul, mul_neg, neg_sq] using hmgf (-s))
  apply neg_le.mpr
  simpa only [mul_neg, integral_neg] using h

end LogConcaveEntropy278

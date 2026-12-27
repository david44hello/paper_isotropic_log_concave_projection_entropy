-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.SubspaceRank.BlockEmbed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Classical

namespace ProjectionLoss.SubspaceRank

/-! ## `S_{m'+1}`-invariance of chord endpoints `(chordL, chordR, chordLen)` -/

theorem toYZ_perm_snd (m' : ℕ) (y : Vec m') (z : ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    (toYZ m' (fromYZ m' y z ∘ σ)).2 = z := by
  rw [toYZ_snd_eq_dot]
  have hdot : dot (fromYZ m' y z ∘ σ) (diagVec m') = dot (fromYZ m' y z) (diagVec m') := by
    simp only [dot, diagVec, Function.comp_apply]
    exact Equiv.sum_comp σ (fun i => fromYZ m' y z i * (Real.sqrt ((m' + 1 : ℕ) : ℝ))⁻¹)
  rw [hdot, ← toYZ_snd_eq_dot, toYZ_fromYZ]

theorem fromYZ_perm_zero (m' : ℕ) (y : Vec m') (z : ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    fromYZ m' (toYZ m' (fromYZ m' y z ∘ σ)).1 0 = fromYZ m' y 0 ∘ σ := by
  have h1 := fromYZ_eq m' (toYZ m' (fromYZ m' y z ∘ σ)).1 (toYZ m' (fromYZ m' y z ∘ σ)).2
  rw [fromYZ_toYZ, toYZ_perm_snd] at h1
  have h2 := fromYZ_eq m' y z
  funext i
  have hi1 := congrFun h1 i
  have hi2 := congrFun h2 (σ i)
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, diagVec] at hi1 hi2 ⊢
  linarith

theorem chordL0_perm (m' : ℕ) (y : Vec m') (z : ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    chordL0 m' (toYZ m' (fromYZ m' y z ∘ σ)).1 = chordL0 m' y := by
  simp only [chordL0, fromYZ_perm_zero, Function.comp_apply]
  congr 1
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    exact Finset.le_sup' (fun j => -1 - fromYZ m' y 0 j) (Finset.mem_univ (σ i))
  · rw [Finset.sup'_le_iff]
    intro i _
    have h := Finset.le_sup' (fun j => -1 - fromYZ m' y 0 (σ j)) (Finset.mem_univ (σ.symm i))
    rw [Equiv.apply_symm_apply] at h; exact h

theorem chordR0_perm (m' : ℕ) (y : Vec m') (z : ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    chordR0 m' (toYZ m' (fromYZ m' y z ∘ σ)).1 = chordR0 m' y := by
  simp only [chordR0, fromYZ_perm_zero, Function.comp_apply]
  congr 1
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    have h := Finset.inf'_le (fun j => 1 - fromYZ m' y 0 (σ j)) (Finset.mem_univ (σ.symm i))
    rw [Equiv.apply_symm_apply] at h; exact h
  · rw [Finset.le_inf'_iff]
    intro i _
    exact Finset.inf'_le (fun j => 1 - fromYZ m' y 0 j) (Finset.mem_univ (σ i))

theorem chordL_perm (m' : ℕ) (y : Vec m') (z : ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    chordL m' (toYZ m' (fromYZ m' y z ∘ σ)).1 = chordL m' y := by
  simp only [chordL, chordL0_perm]

theorem chordR_perm (m' : ℕ) (y : Vec m') (z : ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    chordR m' (toYZ m' (fromYZ m' y z ∘ σ)).1 = chordR m' y := by
  simp only [chordR, chordR0_perm]

theorem chordLen_perm (m' : ℕ) (y : Vec m') (z : ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    chordLen m' (toYZ m' (fromYZ m' y z ∘ σ)).1 = chordLen m' y := by
  simp only [chordLen, chordL_perm, chordR_perm]

/-! ## One-block uniform density `unifBlock0` and convolved density `convBlock0` -/

/-- Volume of the cut cube block `K_0 = blockBody m' 0`. -/
def V0 (m' : ℕ) : ℝ := volume.real (blockBody m' 0)

theorem V0_pos (m' : ℕ) : 0 < V0 m' := by
  have h := (blockBody_estimates m' (le_refl 0) (by simp)).1
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (m' + 1) / 2 := by positivity
  exact h2.trans_le h

/-- Uniform probability density on `blockBody m' 0`. -/
def unifBlock0 (m' : ℕ) (p : Vec m' × ℝ) : ℝ :=
  if p ∈ blockBody m' 0 then (V0 m')⁻¹ else 0

/-- Concave piecewise-linear kernel for `Uniform(K_0) * Uniform[-a', a']` along `z`. -/
def convKernel (m' : ℕ) (a' : ℝ) (p : Vec m' × ℝ) : ℝ :=
  min (min (chordLen m' p.1) (chordR m' p.1 + a' - p.2))
      (min (p.2 - chordL m' p.1 + a') (2 * a'))

/-- Exact probability density of `(Y, Z + W)` where `(Y, Z) ~ Uniform(K_0)` and
`W ~ Uniform[-a', a']` independently. -/
def convBlock0 (m' : ℕ) (a' : ℝ) (p : Vec m' × ℝ) : ℝ :=
  (2 * a' * V0 m')⁻¹ * max 0 (convKernel m' a' p)

theorem unifBlock0_nonneg (m' : ℕ) (p : Vec m' × ℝ) : 0 ≤ unifBlock0 m' p := by
  unfold unifBlock0
  split_ifs
  · exact (inv_pos.mpr (V0_pos m')).le
  · exact le_refl 0

theorem unifBlock0_upper (m' : ℕ) : UpperSemicontinuous (unifBlock0 m') := by
  have hc : 0 < (V0 m')⁻¹ := inv_pos.mpr (V0_pos m')
  have hcl : IsClosed (blockBody m' 0) := (blockBody_compact m' (le_refl 0)).isClosed
  intro p y hy
  by_cases hp : p ∈ blockBody m' 0
  · have hval : (V0 m')⁻¹ < y := by simpa [unifBlock0, hp] using hy
    refine Filter.Eventually.of_forall fun q => ?_
    change unifBlock0 m' q < y
    unfold unifBlock0
    by_cases hq : q ∈ blockBody m' 0
    · simpa [hq] using hval
    · simp only [hq, ↓reduceIte]; exact hc.trans hval
  · have h0 : 0 < y := by simpa [unifBlock0, hp] using hy
    filter_upwards [hcl.isOpen_compl.mem_nhds hp] with q hq
    have hnq : q ∉ blockBody m' 0 := hq
    simpa [unifBlock0, hnq] using h0

theorem unifBlock0_concave_log (m' : ℕ) :
    ConcaveOn ℝ {p | 0 < unifBlock0 m' p} (fun p => Real.log (unifBlock0 m' p)) := by
  have hset : {p | 0 < unifBlock0 m' p} = blockBody m' 0 := by
    ext p
    simp only [Set.mem_ofPred_eq, unifBlock0]
    by_cases hp : p ∈ blockBody m' 0
    · simp [hp, inv_pos.mpr (V0_pos m')]
    · simp [hp]
  rw [hset]
  refine ⟨blockBody_convex m' 0, fun p₁ hp₁ p₂ hp₂ s t hs ht hst => ?_⟩
  have hcomb : s • p₁ + t • p₂ ∈ blockBody m' 0 := blockBody_convex m' 0 hp₁ hp₂ hs ht hst
  simp only [unifBlock0, hp₁, hp₂, hcomb, ↓reduceIte, smul_eq_mul]
  rw [← add_mul, hst, one_mul]

theorem unifBlock0_mass (m' : ℕ) : (∫ p : Vec m' × ℝ, unifBlock0 m' p ∂(volume.prod volume)) = 1 := by
  have heq : unifBlock0 m' = (blockBody m' 0).indicator (fun _ => (V0 m')⁻¹) := by
    funext p; by_cases hp : p ∈ blockBody m' 0 <;> simp [unifBlock0, hp]
  rw [heq, integral_indicator (blockBody_compact m' (le_refl 0)).isClosed.measurableSet,
    setIntegral_const, smul_eq_mul]
  exact mul_inv_cancel₀ (V0_pos m').ne'

theorem unifBlock0_integrable (m' : ℕ) : Integrable (unifBlock0 m') (volume.prod volume) := by
  have heq : unifBlock0 m' = (blockBody m' 0).indicator (fun _ => (V0 m')⁻¹) := by
    funext p; by_cases hp : p ∈ blockBody m' 0 <;> simp [unifBlock0, hp]
  rw [heq]
  exact (integrableOn_const (blockBody_compact m' (le_refl 0)).measure_lt_top.ne).integrable_indicator
    (blockBody_compact m' (le_refl 0)).isClosed.measurableSet

theorem unifBlock0_even (m' : ℕ) (p : Vec m' × ℝ) : unifBlock0 m' (-p) = unifBlock0 m' p := by
  unfold unifBlock0
  have hiff : -p ∈ blockBody m' 0 ↔ p ∈ blockBody m' 0 :=
    ⟨fun h => by simpa using blockBody_symm m' 0 h, blockBody_symm m' 0⟩
  by_cases hp : p ∈ blockBody m' 0 <;> simp [hp, hiff]

theorem unifBlock0_perm (m' : ℕ) (p : Vec m' × ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    unifBlock0 m' (toYZ m' (fromYZ m' p.1 p.2 ∘ σ)) = unifBlock0 m' p := by
  unfold unifBlock0
  have hiff : toYZ m' (fromYZ m' p.1 p.2 ∘ σ) ∈ blockBody m' 0 ↔ p ∈ blockBody m' 0 := by
    simp only [blockBody, blockBase, Set.mem_ofPred_eq, chordLen_perm, chordL_perm, chordR_perm,
      toYZ_perm_snd]
  by_cases hp : p ∈ blockBody m' 0 <;> simp [hp, hiff]

theorem convKernel_continuous (m' : ℕ) (a' : ℝ) : Continuous (convKernel m' a') := by
  unfold convKernel
  have h1 : Continuous (fun p : Vec m' × ℝ => chordLen m' p.1) := (chordLen_continuous m').comp continuous_fst
  have h2 : Continuous (fun p : Vec m' × ℝ => chordR m' p.1 + a' - p.2) :=
    (((chordR_continuous m').comp continuous_fst).add continuous_const).sub continuous_snd
  have h3 : Continuous (fun p : Vec m' × ℝ => p.2 - chordL m' p.1 + a') :=
    (continuous_snd.sub ((chordL_continuous m').comp continuous_fst)).add continuous_const
  exact (h1.min h2).min (h3.min continuous_const)

theorem convBlock0_continuous (m' : ℕ) (a' : ℝ) : Continuous (convBlock0 m' a') :=
  continuous_const.mul (continuous_const.max (convKernel_continuous m' a'))

theorem convBlock0_nonneg (m' : ℕ) {a' : ℝ} (ha' : 0 < a') (p : Vec m' × ℝ) :
    0 ≤ convBlock0 m' a' p :=
  mul_nonneg (inv_pos.mpr (by have := V0_pos m'; positivity)).le (le_max_left _ _)

/-- Elementary concavity of `Real.log` on `(0, ∞)` via `Real.log_le_sub_one_of_pos`. -/
theorem log_concave_comb {x y s t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * Real.log x + t * Real.log y ≤ Real.log (s * x + t * y) := by
  have hm : 0 < s * x + t * y := by
    rcases hs.eq_or_lt with rfl | hs'
    · have ht1 : t = 1 := by linarith
      rw [ht1]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' hx) (mul_nonneg ht hy.le)
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hm)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hm)
  rw [Real.log_div hx.ne' hm.ne'] at h1
  rw [Real.log_div hy.ne' hm.ne'] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 hs
  have hm2 := mul_le_mul_of_nonneg_left h2 ht
  have hsum : s * (x / (s * x + t * y) - 1) + t * (y / (s * x + t * y) - 1) = 0 := by
    field_simp [hm.ne']
    have : s + t = 1 := hst
    nlinarith
  have hlogm : s * Real.log (s * x + t * y) + t * Real.log (s * x + t * y) =
      Real.log (s * x + t * y) := by rw [← add_mul, hst, one_mul]
  linarith

theorem convKernel_concave (m' : ℕ) (a' : ℝ) : ConcaveOn ℝ Set.univ (convKernel m' a') := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ s t hs ht hst
  have hL := (chordL_convex m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
  have hR := (chordR_concave m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
  have hLen := (chordLen_concave m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
  simp only [smul_eq_mul] at hL hR hLen
  change s * convKernel m' a' (y₁, z₁) + t * convKernel m' a' (y₂, z₂) ≤
    convKernel m' a' (s • y₁ + t • y₂, s * z₁ + t * z₂)
  have h1₁ : convKernel m' a' (y₁, z₁) ≤ chordLen m' y₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2₁ : convKernel m' a' (y₁, z₁) ≤ chordR m' y₁ + a' - z₁ := (min_le_left _ _).trans (min_le_right _ _)
  have h3₁ : convKernel m' a' (y₁, z₁) ≤ z₁ - chordL m' y₁ + a' := (min_le_right _ _).trans (min_le_left _ _)
  have h4₁ : convKernel m' a' (y₁, z₁) ≤ 2 * a' := (min_le_right _ _).trans (min_le_right _ _)
  have h1₂ : convKernel m' a' (y₂, z₂) ≤ chordLen m' y₂ := (min_le_left _ _).trans (min_le_left _ _)
  have h2₂ : convKernel m' a' (y₂, z₂) ≤ chordR m' y₂ + a' - z₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3₂ : convKernel m' a' (y₂, z₂) ≤ z₂ - chordL m' y₂ + a' := (min_le_right _ _).trans (min_le_left _ _)
  have h4₂ : convKernel m' a' (y₂, z₂) ≤ 2 * a' := (min_le_right _ _).trans (min_le_right _ _)
  have ha_sum : s * a' + t * a' = a' := by rw [← add_mul, hst, one_mul]
  conv_rhs => unfold convKernel
  simp only [le_min_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1₁ hs, mul_le_mul_of_nonneg_left h1₂ ht]
  · nlinarith [mul_le_mul_of_nonneg_left h2₁ hs, mul_le_mul_of_nonneg_left h2₂ ht]
  · nlinarith [mul_le_mul_of_nonneg_left h3₁ hs, mul_le_mul_of_nonneg_left h3₂ ht]
  · nlinarith [mul_le_mul_of_nonneg_left h4₁ hs, mul_le_mul_of_nonneg_left h4₂ ht]

theorem convBlock0_concave_log (m' : ℕ) {a' : ℝ} (ha' : 0 < a') :
    ConcaveOn ℝ {p | 0 < convBlock0 m' a' p} (fun p => Real.log (convBlock0 m' a' p)) := by
  have hc_pos : 0 < (2 * a' * V0 m')⁻¹ := inv_pos.mpr (by have := V0_pos m'; positivity)
  have hset : {p | 0 < convBlock0 m' a' p} = {p | 0 < convKernel m' a' p} := by
    ext p
    simp only [Set.mem_ofPred_eq, convBlock0, mul_pos_iff_of_pos_left hc_pos, lt_max_iff,
      lt_self_iff_false, false_or]
  rw [hset]
  refine ⟨?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ s t hs ht hst
    have hconc := (convKernel_concave m' a').2 (Set.mem_univ p₁) (Set.mem_univ p₂) hs ht hst
    simp only [smul_eq_mul] at hconc
    have hpos : 0 < s * convKernel m' a' p₁ + t * convKernel m' a' p₂ := by
      rcases hs.eq_or_lt with rfl | hs'
      · have ht1 : t = 1 := by linarith
        rw [ht1]; simp; exact hp₂
      · exact add_pos_of_pos_of_nonneg (mul_pos hs' hp₁) (mul_nonneg ht (le_of_lt hp₂))
    exact hpos.trans_le hconc
  · intro p₁ hp₁ p₂ hp₂ s t hs ht hst
    have h1 : 0 < convKernel m' a' p₁ := hp₁
    have h2 : 0 < convKernel m' a' p₂ := hp₂
    have hconc := (convKernel_concave m' a').2 (Set.mem_univ p₁) (Set.mem_univ p₂) hs ht hst
    simp only [smul_eq_mul] at hconc
    have hpos_lin : 0 < s * convKernel m' a' p₁ + t * convKernel m' a' p₂ := by
      rcases hs.eq_or_lt with rfl | hs'
      · have ht1 : t = 1 := by linarith
        rw [ht1]; simp; exact h2
      · exact add_pos_of_pos_of_nonneg (mul_pos hs' h1) (mul_nonneg ht h2.le)
    have h3 : 0 < convKernel m' a' (s • p₁ + t • p₂) := hpos_lin.trans_le hconc
    have hlog_conc : s * Real.log (convKernel m' a' p₁) + t * Real.log (convKernel m' a' p₂) ≤
        Real.log (s * convKernel m' a' p₁ + t * convKernel m' a' p₂) :=
      log_concave_comb h1 h2 hs ht hst
    have hlog_mono : Real.log (s * convKernel m' a' p₁ + t * convKernel m' a' p₂) ≤
        Real.log (convKernel m' a' (s • p₁ + t • p₂)) :=
      Real.log_le_log hpos_lin hconc
    simp only [convBlock0, max_eq_right h1.le, max_eq_right h2.le, max_eq_right h3.le,
      Real.log_mul hc_pos.ne' h1.ne', Real.log_mul hc_pos.ne' h2.ne',
      Real.log_mul hc_pos.ne' h3.ne', smul_eq_mul]
    have hsum_c : s * Real.log (2 * a' * V0 m')⁻¹ + t * Real.log (2 * a' * V0 m')⁻¹ =
        Real.log (2 * a' * V0 m')⁻¹ := by rw [← add_mul, hst, one_mul]
    linarith

theorem convBlock0_even (m' : ℕ) (a' : ℝ) (p : Vec m' × ℝ) :
    convBlock0 m' a' (-p) = convBlock0 m' a' p := by
  unfold convBlock0 convKernel
  congr 2
  have h1 : chordLen m' (-p.1) = chordLen m' p.1 := chordLen_neg m' p.1
  have h2 : chordR m' (-p.1) + a' - (-p.2) = p.2 - chordL m' p.1 + a' := by
    rw [chordR_neg]; ring
  have h3 : -p.2 - chordL m' (-p.1) + a' = chordR m' p.1 + a' - p.2 := by
    rw [chordL_neg]; ring
  simp only [Prod.fst_neg, Prod.snd_neg, h1, h2, h3]
  ac_rfl

theorem convBlock0_perm (m' : ℕ) (a' : ℝ) (p : Vec m' × ℝ) (σ : Equiv.Perm (Fin (m' + 1))) :
    convBlock0 m' a' (toYZ m' (fromYZ m' p.1 p.2 ∘ σ)) = convBlock0 m' a' p := by
  simp only [convBlock0, convKernel, chordLen_perm, chordL_perm, chordR_perm, toYZ_perm_snd]

/-- Exact convolution identity: `convBlock0 m' a' (y, z')` equals the uniform-noise
convolution `∫ w in [-a', a'], (2 a')⁻¹ * unifBlock0 m' (y, z' - w)`. -/
theorem convBlock0_eq_integral (m' : ℕ) {a' : ℝ} (ha' : 0 < a') (p : Vec m' × ℝ) :
    convBlock0 m' a' p = ∫ w in Set.Icc (-a') a', (2 * a')⁻¹ * unifBlock0 m' (p.1, p.2 - w) := by
  rcases p with ⟨y, z'⟩
  by_cases hy : y ∈ blockBase m' 0
  · let lo : ℝ := max (-a') (z' - chordR m' y)
    let hi : ℝ := min a' (z' - chordL m' y)
    have hset : {w : ℝ | w ∈ Set.Icc (-a') a' ∧ (y, z' - w) ∈ blockBody m' 0} = Set.Icc lo hi := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, blockBody, hy, true_and, lo, hi, max_le_iff,
        le_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, by linarith, by linarith⟩
    have hfn : Set.indicator (Set.Icc (-a') a') (fun w => (2 * a')⁻¹ * unifBlock0 m' (y, z' - w)) =
        Set.indicator (Set.Icc lo hi) (fun _ => (2 * a' * V0 m')⁻¹) := by
      funext w
      by_cases hw : w ∈ Set.Icc lo hi
      · have hw' : w ∈ Set.Icc (-a') a' ∧ (y, z' - w) ∈ blockBody m' 0 := by
          rw [← hset] at hw; exact hw
        rw [Set.indicator_of_mem hw'.1, Set.indicator_of_mem hw, unifBlock0, if_pos hw'.2, mul_inv]
        ring
      · rw [Set.indicator_of_notMem hw]
        by_cases hw1 : w ∈ Set.Icc (-a') a'
        · have hw2 : (y, z' - w) ∉ blockBody m' 0 := fun h => hw (by rw [← hset]; exact ⟨hw1, h⟩)
          rw [Set.indicator_of_mem hw1, unifBlock0, if_neg hw2, mul_zero]
        · rw [Set.indicator_of_notMem hw1]
    have htoReal : (ENNReal.ofReal (hi - lo)).toReal = max 0 (hi - lo) := by
      rcases le_total 0 (hi - lo) with h | h
      · rw [ENNReal.toReal_ofReal h, max_eq_right h]
      · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]
    rw [← integral_indicator measurableSet_Icc, hfn, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, htoReal, mul_comm]
    have hdiff : hi - lo = convKernel m' a' (y, z') := by
      dsimp only [hi, lo, convKernel, chordLen]
      simp only [min_def, max_def]
      split_ifs <;> linarith
    rw [convBlock0, hdiff]
  · have hlen_neg : chordLen m' y < 0 := by
      have : ¬ 2 * (0 : ℝ) ≤ chordLen m' y := hy
      linarith
    have hker_le : convKernel m' a' (y, z') ≤ 0 :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans hlen_neg.le
    have hlhs : convBlock0 m' a' (y, z') = 0 := by
      rw [convBlock0, max_eq_left hker_le, mul_zero]
    have hrhs : (∫ w in Set.Icc (-a') a', (2 * a')⁻¹ * unifBlock0 m' (y, z' - w)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun w _ => ?_
      have hnot : (y, z' - w) ∉ blockBody m' 0 := fun h => hy h.1
      simp [unifBlock0, hnot]
    rw [hlhs, hrhs]

/-- Support of `convBlock0 m' a'` is contained in the compact box `blockBase m' 0 ×ˢ [-4 - a', 4 + a']`. -/
theorem convBlock0_support_sub (m' : ℕ) {a' : ℝ} (ha' : 0 < a') {p : Vec m' × ℝ}
    (hp : 0 < convBlock0 m' a' p) :
    p.1 ∈ blockBase m' 0 ∧ p.2 ∈ Set.Icc (-4 - a') (4 + a') := by
  have hc_pos : 0 < (2 * a' * V0 m')⁻¹ := inv_pos.mpr (by have := V0_pos m'; positivity)
  have hker : 0 < convKernel m' a' p := by
    have : 0 < max 0 (convKernel m' a' p) := (mul_pos_iff_of_pos_left hc_pos).mp hp
    exact (lt_max_iff.mp this).resolve_left (lt_irrefl 0)
  have h1 : 0 < chordLen m' p.1 := hker.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : 0 < chordR m' p.1 + a' - p.2 := hker.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : 0 < p.2 - chordL m' p.1 + a' := hker.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hR4 : chordR m' p.1 ≤ 4 := min_le_right _ _
  have hL4 : -4 ≤ chordL m' p.1 := le_max_right _ _
  refine ⟨by change 2 * 0 ≤ chordLen m' p.1; linarith, by constructor <;> linarith⟩

theorem convBlock0_integrable (m' : ℕ) {a' : ℝ} (ha' : 0 < a') :
    Integrable (convBlock0 m' a') (volume.prod volume) := by
  let S : Set (Vec m' × ℝ) := blockBase m' 0 ×ˢ Set.Icc (-4 - a') (4 + a')
  have hS_comp : IsCompact S := (blockBase_compact m' (le_refl 0)).prod isCompact_Icc
  have hind : convBlock0 m' a' = S.indicator (convBlock0 m' a') := by
    funext p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      rcases (convBlock0_nonneg m' ha' p).eq_or_lt with h0 | hpos
      · exact h0.symm
      · exact absurd (convBlock0_support_sub m' ha' hpos) hp
  rw [hind]
  exact ((convBlock0_continuous m' a').continuousOn.integrableOn_compact hS_comp).integrable_indicator
    hS_comp.isClosed.measurableSet

/-- Pushforward expectation identity for `convBlock0`: for any continuous `φ : Vec m' × ℝ → ℝ`,
`∫ p, φ p * convBlock0 m' a' p = ∫ p, (∫ w in [-a', a'], (2 a')⁻¹ * φ (p.1, p.2 + w)) * unifBlock0 m' p`. -/
theorem convBlock0_integral_mul (m' : ℕ) {a' : ℝ} (ha' : 0 < a')
    {φ : Vec m' × ℝ → ℝ} (hφ : Continuous φ) :
    (∫ p : Vec m' × ℝ, φ p * convBlock0 m' a' p ∂(volume.prod volume)) =
      ∫ p : Vec m' × ℝ,
        (∫ w in Set.Icc (-a') a', (2 * a')⁻¹ * φ (p.1, p.2 + w)) * unifBlock0 m' p
          ∂(volume.prod volume) := by
  let S : Set (Vec m' × ℝ) := blockBase m' 0 ×ˢ Set.Icc (-4 - a') (4 + a')
  have hS_comp : IsCompact S := (blockBase_compact m' (le_refl 0)).prod isCompact_Icc
  have hK_comp : IsCompact (S ×ˢ Set.Icc (-a') a') := hS_comp.prod isCompact_Icc
  have hK2_comp : IsCompact (blockBody m' 0 ×ˢ Set.Icc (-a') a') :=
    (blockBody_compact m' (le_refl 0)).prod isCompact_Icc
  -- Indicator-gated integrands on `(Vec m' × ℝ) × ℝ` with full product Lebesgue measure!
  let G : (Vec m' × ℝ) × ℝ → ℝ := fun q =>
    (Set.Icc (-a') a').indicator (fun w => φ q.1 * ((2 * a')⁻¹ * unifBlock0 m' (q.1.1, q.1.2 - w))) q.2
  let G' : (Vec m' × ℝ) × ℝ → ℝ := fun q =>
    (Set.Icc (-a') a').indicator (fun w => (2 * a')⁻¹ * φ (q.1.1, q.1.2 + w) * unifBlock0 m' q.1) q.2
  have hG_int : Integrable G ((volume.prod volume).prod volume) := by
    obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn hφ.continuousOn
    have hmeas : AEStronglyMeasurable G ((volume.prod volume).prod volume) := by
      have hsub : Measurable (fun q : (Vec m' × ℝ) × ℝ => (q.1.1, q.1.2 - q.2)) :=
        (continuous_fst.comp continuous_fst).measurable.prodMk
          ((continuous_snd.comp continuous_fst).sub continuous_snd).measurable
      have hcore : Measurable (fun q : (Vec m' × ℝ) × ℝ =>
          φ q.1 * ((2 * a')⁻¹ * unifBlock0 m' (q.1.1, q.1.2 - q.2))) :=
        (hφ.comp continuous_fst).measurable.mul
          (measurable_const.mul ((unifBlock0_upper m').measurable.comp hsub))
      have heqG : G = (Set.univ ×ˢ Set.Icc (-a') a').indicator
          (fun q => φ q.1 * ((2 * a')⁻¹ * unifBlock0 m' (q.1.1, q.1.2 - q.2))) := by
        funext ⟨p, w⟩; by_cases hw : w ∈ Set.Icc (-a') a' <;> simp [G, hw]
      rw [heqG]
      exact (hcore.indicator (MeasurableSet.univ.prod measurableSet_Icc)).aestronglyMeasurable
    have hdom : Integrable (fun q : (Vec m' × ℝ) × ℝ =>
        (S ×ˢ Set.Icc (-a') a').indicator (fun _ => max M 0 * ((2 * a')⁻¹ * (V0 m')⁻¹)) q)
        ((volume.prod volume).prod volume) :=
      (integrableOn_const hK_comp.measure_lt_top.ne).integrable_indicator hK_comp.isClosed.measurableSet
    refine hdom.mono' hmeas (.of_forall fun ⟨p, w⟩ => ?_)
    by_cases hw : w ∈ Set.Icc (-a') a'
    · by_cases hmem : (p.1, p.2 - w) ∈ blockBody m' 0
      · have hpS : p ∈ S := by
          have hR4 : chordR m' p.1 ≤ 4 := min_le_right _ _
          have hL4 : -4 ≤ chordL m' p.1 := le_max_right _ _
          exact ⟨hmem.1, by linarith [hmem.2.1, hw.1], by linarith [hmem.2.2, hw.2]⟩
        simp only [G, Set.indicator_of_mem hw, Set.indicator_of_mem (Set.mk_mem_prod hpS hw),
          unifBlock0, if_pos hmem, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * a')),
          abs_of_pos (inv_pos.mpr (V0_pos m'))]
        exact mul_le_mul_of_nonneg_right ((hM p hpS).trans (le_max_left M 0))
          (by have := V0_pos m'; positivity)
      · simp only [G, Set.indicator_of_mem hw, unifBlock0, if_neg hmem, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by have := V0_pos m'; positivity) (p, w)
    · simp only [G, Set.indicator_of_notMem hw, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by have := V0_pos m'; positivity) (p, w)
  have hG'_int : Integrable G' ((volume.prod volume).prod volume) := by
    have hφ_add : Continuous (fun q : (Vec m' × ℝ) × ℝ => φ (q.1.1, q.1.2 + q.2)) :=
      hφ.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).add continuous_snd))
    obtain ⟨M, hM⟩ := hK2_comp.exists_bound_of_continuousOn hφ_add.continuousOn
    have hmeas : AEStronglyMeasurable G' ((volume.prod volume).prod volume) := by
      have hcore : Measurable (fun q : (Vec m' × ℝ) × ℝ =>
          (2 * a')⁻¹ * φ (q.1.1, q.1.2 + q.2) * unifBlock0 m' q.1) :=
        (measurable_const.mul hφ_add.measurable).mul ((unifBlock0_upper m').measurable.comp measurable_fst)
      have heqG' : G' = (Set.univ ×ˢ Set.Icc (-a') a').indicator
          (fun q => (2 * a')⁻¹ * φ (q.1.1, q.1.2 + q.2) * unifBlock0 m' q.1) := by
        funext ⟨p, w⟩; by_cases hw : w ∈ Set.Icc (-a') a' <;> simp [G', hw]
      rw [heqG']
      exact (hcore.indicator (MeasurableSet.univ.prod measurableSet_Icc)).aestronglyMeasurable
    have hdom : Integrable (fun q : (Vec m' × ℝ) × ℝ =>
        (blockBody m' 0 ×ˢ Set.Icc (-a') a').indicator
          (fun _ => (2 * a')⁻¹ * max M 0 * (V0 m')⁻¹) q)
        ((volume.prod volume).prod volume) :=
      (integrableOn_const hK2_comp.measure_lt_top.ne).integrable_indicator hK2_comp.isClosed.measurableSet
    refine hdom.mono' hmeas (.of_forall fun ⟨p, w⟩ => ?_)
    by_cases hw : w ∈ Set.Icc (-a') a'
    · by_cases hmem : p ∈ blockBody m' 0
      · simp only [G', Set.indicator_of_mem hw, Set.indicator_of_mem (Set.mk_mem_prod hmem hw),
          unifBlock0, if_pos hmem, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * a')),
          abs_of_pos (inv_pos.mpr (V0_pos m'))]
        have hle := (hM (p, w) ⟨hmem, hw⟩).trans (le_max_left M 0)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (inv_pos.mpr (by positivity)).le)
          (inv_pos.mpr (V0_pos m')).le
      · simp only [G', Set.indicator_of_mem hw, unifBlock0, if_neg hmem, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by have := V0_pos m'; positivity) (p, w)
    · simp only [G', Set.indicator_of_notMem hw, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by have := V0_pos m'; positivity) (p, w)
  have h1 : (∫ p : Vec m' × ℝ, φ p * convBlock0 m' a' p ∂(volume.prod volume)) =
      ∫ q : (Vec m' × ℝ) × ℝ, G q ∂((volume.prod volume).prod volume) := by
    rw [integral_prod G hG_int]
    refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only
    rw [convBlock0_eq_integral m' ha' p, ← integral_const_mul, ← integral_indicator measurableSet_Icc]
  have h2 : (∫ q : (Vec m' × ℝ) × ℝ, G q ∂((volume.prod volume).prod volume)) =
      ∫ q : (Vec m' × ℝ) × ℝ, G' q ∂((volume.prod volume).prod volume) := by
    rw [integral_prod_symm G hG_int, integral_prod_symm G' hG'_int]
    refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only
    by_cases hw : w ∈ Set.Icc (-a') a'
    · let e_shift : Vec m' × ℝ ≃ᵐ Vec m' × ℝ :=
        (MeasurableEquiv.refl (Vec m')).prodCongr (MeasurableEquiv.addRight w)
      have he_apply : ∀ p : Vec m' × ℝ, e_shift p = (p.1, p.2 + w) := fun _ => rfl
      have hmp_s : MeasurePreserving e_shift (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod (measurePreserving_add_right volume w)
      have hcomp := hmp_s.integral_comp' (fun p : Vec m' × ℝ => G (p, w))
      rw [← hcomp]
      refine integral_congr_ae (.of_forall fun p => ?_)
      dsimp only
      rw [he_apply p]
      simp only [G, G', Set.indicator_of_mem hw, add_sub_cancel_right]
      ring
    · simp [G, G', hw]
  have h3 : (∫ q : (Vec m' × ℝ) × ℝ, G' q ∂((volume.prod volume).prod volume)) =
      ∫ p : Vec m' × ℝ,
        (∫ w in Set.Icc (-a') a', (2 * a')⁻¹ * φ (p.1, p.2 + w)) * unifBlock0 m' p
          ∂(volume.prod volume) := by
    rw [integral_prod G' hG'_int]
    refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only
    rw [← integral_mul_const, ← integral_indicator measurableSet_Icc]
  exact h1.trans (h2.trans h3)

theorem convBlock0_mass (m' : ℕ) {a' : ℝ} (ha' : 0 < a') :
    (∫ p : Vec m' × ℝ, convBlock0 m' a' p ∂(volume.prod volume)) = 1 := by
  have h := convBlock0_integral_mul m' ha' (φ := fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul, mul_one] at h
  rw [h]
  have hinner : (∫ _w in Set.Icc (-a') a', (2 * a')⁻¹) = 1 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity), mul_inv_cancel₀ (by positivity)]
  simp only [hinner, one_mul, unifBlock0_mass]

theorem convBlock0_integral_fst_mul (m' : ℕ) {a' : ℝ} (ha' : 0 < a')
    {ψ : Vec m' → ℝ} (hψ : Continuous ψ) :
    (∫ p : Vec m' × ℝ, ψ p.1 * convBlock0 m' a' p ∂(volume.prod volume)) =
      ∫ p : Vec m' × ℝ, ψ p.1 * unifBlock0 m' p ∂(volume.prod volume) := by
  have h := convBlock0_integral_mul m' ha' (φ := fun p => ψ p.1) (hψ.comp continuous_fst)
  rw [h]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  have hinner : (∫ _w in Set.Icc (-a') a', (2 * a')⁻¹ * ψ p.1) = ψ p.1 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hinner]

theorem convBlock0_second_moment (m' : ℕ) {a' : ℝ} (ha' : 0 < a') :
    (∫ p : Vec m' × ℝ, p.2 ^ 2 * convBlock0 m' a' p ∂(volume.prod volume)) =
      (∫ p : Vec m' × ℝ, p.2 ^ 2 * unifBlock0 m' p ∂(volume.prod volume)) + a' ^ 2 / 3 := by
  have h := convBlock0_integral_mul m' ha' (φ := fun p => p.2 ^ 2) (continuous_snd.pow 2)
  rw [h]
  have hinner : ∀ z : ℝ, (∫ w in Set.Icc (-a') a', (2 * a')⁻¹ * (z + w) ^ 2) = z ^ 2 + a' ^ 2 / 3 := by
    intro z
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul]
    have hexp : (fun w : ℝ => (z + w) ^ 2) = fun w => (z ^ 2 + (2 * z) * w) + w ^ 2 := by
      funext w; ring
    have hi_a : IntervalIntegrable (fun w : ℝ => z ^ 2 + 2 * z * w) volume (-a') a' :=
      (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hi_b : IntervalIntegrable (fun w : ℝ => w ^ 2) volume (-a') a' :=
      (continuous_id.pow 2).intervalIntegrable _ _
    have hi_a1 : IntervalIntegrable (fun _ : ℝ => z ^ 2) volume (-a') a' :=
      continuous_const.intervalIntegrable _ _
    have hi_a2 : IntervalIntegrable (fun w : ℝ => 2 * z * w) volume (-a') a' :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [hexp, intervalIntegral.integral_add hi_a hi_b, intervalIntegral.integral_add hi_a1 hi_a2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    simp only [smul_eq_mul]
    field_simp [ha'.ne']
    ring
  simp_rw [hinner, add_mul]
  have hi1 : Integrable (fun p : Vec m' × ℝ => p.2 ^ 2 * unifBlock0 m' p) (volume.prod volume) := by
    have heq : (fun p : Vec m' × ℝ => p.2 ^ 2 * unifBlock0 m' p) =
        (blockBody m' 0).indicator (fun p => p.2 ^ 2 * (V0 m')⁻¹) := by
      funext p; by_cases hp : p ∈ blockBody m' 0 <;> simp [unifBlock0, hp]
    rw [heq]
    exact (((continuous_snd.pow 2).mul continuous_const).continuousOn.integrableOn_compact
      (blockBody_compact m' (le_refl 0))).integrable_indicator
      (blockBody_compact m' (le_refl 0)).isClosed.measurableSet
  rw [integral_add hi1 ((unifBlock0_integrable m').const_mul _), integral_const_mul,
    unifBlock0_mass, mul_one]

/-- One-block entropy gain: `h(convBlock0 m' a') - h(unifBlock0 m') ≥ log (a' √(m'+1) / 4)`. -/
theorem convBlock0_entropy_gain (m' : ℕ) {a' : ℝ} (ha' : 0 < a') :
    -(∫ p : Vec m' × ℝ, convBlock0 m' a' p * Real.log (convBlock0 m' a' p) ∂(volume.prod volume)) -
      (-(∫ p : Vec m' × ℝ, unifBlock0 m' p * Real.log (unifBlock0 m' p) ∂(volume.prod volume))) ≥
      Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) := by
  have hV_pos : 0 < V0 m' := V0_pos m'
  have hsq_pos : 0 < Real.sqrt ((m' + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  set μ : ℝ := 8 / Real.sqrt ((m' + 1 : ℕ) : ℝ)
  have hμ_pos : 0 < μ := by positivity
  -- Compute `-(∫ unifBlock0 * log unifBlock0) = log (V0 m')`!
  have hunif_ent : -(∫ p : Vec m' × ℝ, unifBlock0 m' p * Real.log (unifBlock0 m' p)
      ∂(volume.prod volume)) = Real.log (V0 m') := by
    have heq : (fun p : Vec m' × ℝ => unifBlock0 m' p * Real.log (unifBlock0 m' p)) =
        (blockBody m' 0).indicator (fun _ => (V0 m')⁻¹ * Real.log (V0 m')⁻¹) := by
      funext p; by_cases hp : p ∈ blockBody m' 0 <;> simp [unifBlock0, hp]
    rw [heq, integral_indicator (blockBody_compact m' (le_refl 0)).isClosed.measurableSet,
      setIntegral_const, smul_eq_mul, ← mul_assoc]
    change -(V0 m' * (V0 m')⁻¹ * Real.log (V0 m')⁻¹) = Real.log (V0 m')
    rw [mul_inv_cancel₀ hV_pos.ne', one_mul, Real.log_inv, neg_neg]
  -- Pointwise upper bound: `convBlock0 p * log (convBlock0 p) ≤ convBlock0 p * (log μ - 1 - log(2 a' V0)) + μ⁻¹ * (chordLen p.1 * convBlock0 p)`!
  have hpw : ∀ p : Vec m' × ℝ,
      convBlock0 m' a' p * Real.log (convBlock0 m' a' p) ≤
        (Real.log μ - 1 - Real.log (2 * a' * V0 m')) * convBlock0 m' a' p +
        μ⁻¹ * (chordLen m' p.1 * convBlock0 m' a' p) := by
    intro p
    rcases (convBlock0_nonneg m' ha' p).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hc_pos : 0 < (2 * a' * V0 m')⁻¹ := inv_pos.mpr (by positivity)
      have hker_pos : 0 < convKernel m' a' p := by
        have : 0 < max 0 (convKernel m' a' p) := (mul_pos_iff_of_pos_left hc_pos).mp hpos
        exact (lt_max_iff.mp this).resolve_left (lt_irrefl 0)
      have hker_le_L : convKernel m' a' p ≤ chordLen m' p.1 :=
        (min_le_left _ _).trans (min_le_left _ _)
      have hL_pos : 0 < chordLen m' p.1 := hker_pos.trans_le hker_le_L
      have hg_le : convBlock0 m' a' p ≤ chordLen m' p.1 / (2 * a' * V0 m') := by
        rw [convBlock0, max_eq_right hker_pos.le, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hker_le_L hc_pos.le
      have hlog1 : Real.log (convBlock0 m' a' p) ≤
          Real.log (chordLen m' p.1) - Real.log (2 * a' * V0 m') := by
        calc Real.log (convBlock0 m' a' p)
            ≤ Real.log (chordLen m' p.1 / (2 * a' * V0 m')) := Real.log_le_log hpos hg_le
          _ = Real.log (chordLen m' p.1) - Real.log (2 * a' * V0 m') :=
              Real.log_div hL_pos.ne' (by positivity)
      have hlogL : Real.log (chordLen m' p.1) ≤ Real.log μ + chordLen m' p.1 / μ - 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hL_pos hμ_pos)
        rw [Real.log_div hL_pos.ne' hμ_pos.ne'] at h
        linarith
      have htot : Real.log (convBlock0 m' a' p) ≤
          (Real.log μ - 1 - Real.log (2 * a' * V0 m')) + μ⁻¹ * chordLen m' p.1 := by
        rw [div_eq_inv_mul] at hlogL; linarith
      have hmul := mul_le_mul_of_nonneg_left htot hpos.le
      linarith
  -- Integrability of LHS and RHS (compact support + continuous!)
  let S : Set (Vec m' × ℝ) := blockBase m' 0 ×ˢ Set.Icc (-4 - a') (4 + a')
  have hS_comp : IsCompact S := (blockBase_compact m' (le_refl 0)).prod isCompact_Icc
  have hint_lhs : Integrable (fun p : Vec m' × ℝ =>
      convBlock0 m' a' p * Real.log (convBlock0 m' a' p)) (volume.prod volume) := by
    have hind : (fun p : Vec m' × ℝ => convBlock0 m' a' p * Real.log (convBlock0 m' a' p)) =
        S.indicator (fun p => convBlock0 m' a' p * Real.log (convBlock0 m' a' p)) := by
      funext p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]
        rcases (convBlock0_nonneg m' ha' p).eq_or_lt with h0 | hpos
        · simp [← h0]
        · exact absurd (convBlock0_support_sub m' ha' hpos) hp
    rw [hind]
    exact ((Real.continuous_mul_log.comp (convBlock0_continuous m' a')).continuousOn.integrableOn_compact
      hS_comp).integrable_indicator hS_comp.isClosed.measurableSet
  have hint_L : Integrable (fun p : Vec m' × ℝ => chordLen m' p.1 * convBlock0 m' a' p)
      (volume.prod volume) := by
    have hind : (fun p : Vec m' × ℝ => chordLen m' p.1 * convBlock0 m' a' p) =
        S.indicator (fun p => chordLen m' p.1 * convBlock0 m' a' p) := by
      funext p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]
        rcases (convBlock0_nonneg m' ha' p).eq_or_lt with h0 | hpos
        · simp [← h0]
        · exact absurd (convBlock0_support_sub m' ha' hpos) hp
    rw [hind]
    exact ((((chordLen_continuous m').comp continuous_fst).mul
      (convBlock0_continuous m' a')).continuousOn.integrableOn_compact hS_comp).integrable_indicator
      hS_comp.isClosed.measurableSet
  have hint_rhs : Integrable (fun p : Vec m' × ℝ =>
      (Real.log μ - 1 - Real.log (2 * a' * V0 m')) * convBlock0 m' a' p +
      μ⁻¹ * (chordLen m' p.1 * convBlock0 m' a' p)) (volume.prod volume) :=
    ((convBlock0_integrable m' ha').const_mul _).add (hint_L.const_mul _)
  have hint_mono := integral_mono hint_lhs hint_rhs hpw
  rw [integral_add ((convBlock0_integrable m' ha').const_mul _) (hint_L.const_mul _),
    integral_const_mul, integral_const_mul, convBlock0_mass m' ha', mul_one,
    convBlock0_integral_fst_mul m' ha' (chordLen_continuous m')] at hint_mono
  -- Bound `∫ p, chordLen m' p.1 * unifBlock0 m' p ≤ μ` via `blockBody_estimates`!
  have hEL_le : (∫ p : Vec m' × ℝ, chordLen m' p.1 * unifBlock0 m' p ∂(volume.prod volume)) ≤ μ := by
    have heq : (fun p : Vec m' × ℝ => chordLen m' p.1 * unifBlock0 m' p) =
        (blockBody m' 0).indicator (fun p => chordLen m' p.1 * (V0 m')⁻¹) := by
      funext p; by_cases hp : p ∈ blockBody m' 0 <;> simp [unifBlock0, hp]
    rw [heq, integral_indicator (blockBody_compact m' (le_refl 0)).isClosed.measurableSet,
      integral_mul_const, ← div_eq_mul_inv]
    exact (blockBody_estimates m' (le_refl 0) (by simp)).2.2.2.2.1
  have hμ_term : μ⁻¹ * (∫ p : Vec m' × ℝ, chordLen m' p.1 * unifBlock0 m' p ∂(volume.prod volume)) ≤ 1 := by
    calc μ⁻¹ * (∫ p : Vec m' × ℝ, chordLen m' p.1 * unifBlock0 m' p ∂(volume.prod volume))
        ≤ μ⁻¹ * μ := mul_le_mul_of_nonneg_left hEL_le (inv_pos.mpr hμ_pos).le
      _ = 1 := inv_mul_cancel₀ hμ_pos.ne'
  have hlog_eq : Real.log (2 * a' * V0 m') - Real.log μ - Real.log (V0 m') =
      Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) := by
    rw [Real.log_mul (by positivity) hV_pos.ne']
    have hsub : Real.log (2 * a') + Real.log (V0 m') - Real.log μ - Real.log (V0 m') =
        Real.log (2 * a') - Real.log μ := by ring
    rw [hsub, ← Real.log_div (by positivity) hμ_pos.ne']
    have harg : 2 * a' / μ = a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4 := by
      dsimp only [μ]; field_simp [hsq_pos.ne']; ring
    rw [harg]
  rw [hunif_ent]
  linarith

/-- One-block coupling measure `π₁` of `unifBlock0 m'` and `convBlock0 m' a'` with
`q.2.1 = q.1.1` and `|q.2.2 - q.1.2| ≤ a'` a.e. -/
theorem exists_oneBlock_conv_coupling (m' : ℕ) {a' : ℝ} (ha' : 0 < a') :
    ∃ π₁ : Measure ((Vec m' × ℝ) × (Vec m' × ℝ)),
      IsProbabilityMeasure π₁ ∧
      π₁.map Prod.fst = LogConcaveEntropy278.densityMeasure (volume.prod volume) (unifBlock0 m') ∧
      π₁.map Prod.snd = LogConcaveEntropy278.densityMeasure (volume.prod volume) (convBlock0 m' a') ∧
      ∀ᵐ q ∂π₁, q.1 ∈ blockBody m' 0 ∧ q.2.1 = q.1.1 ∧ |q.2.2 - q.1.2| ≤ a' := by
  let μ_X : Measure (Vec m' × ℝ) :=
    LogConcaveEntropy278.densityMeasure (volume.prod volume) (unifBlock0 m')
  let μ_W : Measure ℝ :=
    (volume.restrict (Set.Icc (-a') a')).withDensity (fun _ => ENNReal.ofReal (2 * a')⁻¹)
  have hμX_prob : IsProbabilityMeasure μ_X := ⟨by
    dsimp only [μ_X, LogConcaveEntropy278.densityMeasure]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (unifBlock0_integrable m') (.of_forall (unifBlock0_nonneg m')),
      unifBlock0_mass, ENNReal.ofReal_one]⟩
  have hμW_prob : IsProbabilityMeasure μ_W := ⟨by
    dsimp only [μ_W]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ← ENNReal.ofReal_mul (inv_pos.mpr (by positivity)).le, inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]⟩
  let Φ : (Vec m' × ℝ) × ℝ → (Vec m' × ℝ) × (Vec m' × ℝ) :=
    fun t => (t.1, (t.1.1, t.1.2 + t.2))
  have hΦ_cont : Continuous Φ :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).add continuous_snd))
  let π₁ := (μ_X.prod μ_W).map Φ
  have hπ₁_prob : IsProbabilityMeasure π₁ := isProb_map hΦ_cont.measurable.aemeasurable
  refine ⟨π₁, hπ₁_prob, ?_, ?_, ?_⟩
  · -- First marginal is `μ_X`:
    rw [Measure.map_map continuous_fst.measurable hΦ_cont.measurable]
    change (μ_X.prod μ_W).map Prod.fst = μ_X
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · -- Second marginal is `densityMeasure (convBlock0 m' a')`:
    rw [Measure.map_map continuous_snd.measurable hΦ_cont.measurable]
    ext s hs
    rw [Measure.map_apply (continuous_snd.comp hΦ_cont).measurable hs,
      LogConcaveEntropy278.densityMeasure, withDensity_apply _ hs]
    have hpre_meas : MeasurableSet ((Prod.snd ∘ Φ) ⁻¹' s) :=
      (continuous_snd.comp hΦ_cont).measurable hs
    rw [Measure.prod_apply_symm hpre_meas]
    have hstep1 : ∀ w : ℝ, μ_X ((fun p : Vec m' × ℝ => (p.1, p.2 + w)) ⁻¹' s) =
        ∫⁻ p in s, ENNReal.ofReal (unifBlock0 m' (p.1, p.2 - w)) ∂(volume.prod volume) := by
      intro w
      have hmeas_s : Measurable (fun p : Vec m' × ℝ => (p.1, p.2 + w)) :=
        continuous_fst.measurable.prodMk (continuous_snd.add continuous_const).measurable
      dsimp only [μ_X, LogConcaveEntropy278.densityMeasure]
      rw [withDensity_apply _ (hmeas_s hs),
        ← lintegral_indicator (hmeas_s hs), ← lintegral_indicator hs]
      let e_sub : Vec m' × ℝ ≃ᵐ Vec m' × ℝ :=
        (MeasurableEquiv.refl (Vec m')).prodCongr (MeasurableEquiv.addRight (-w))
      have hmp_sub : MeasurePreserving e_sub (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (-w))
      have hcomp := hmp_sub.lintegral_comp
        (f := ((fun p : Vec m' × ℝ => (p.1, p.2 + w)) ⁻¹' s).indicator
          (fun p => ENNReal.ofReal (unifBlock0 m' p)))
        (((unifBlock0_upper m').measurable.ennreal_ofReal).indicator (hmeas_s hs))
      rw [← hcomp]
      refine lintegral_congr fun p => ?_
      have he_sub : ∀ p : Vec m' × ℝ, e_sub p = (p.1, p.2 - w) := fun p => by
        change (p.1, p.2 + -w) = (p.1, p.2 - w); rw [sub_eq_add_neg]
      have hmem_iff : e_sub p ∈ (fun q : Vec m' × ℝ => (q.1, q.2 + w)) ⁻¹' s ↔ p ∈ s := by
        rw [Set.mem_preimage, he_sub p, sub_add_cancel]
      by_cases hp : p ∈ s
      · rw [Set.indicator_of_mem (hmem_iff.mpr hp), Set.indicator_of_mem hp, he_sub p]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hp), Set.indicator_of_notMem hp]
    have hstep1' : ∀ w : ℝ, μ_X ((fun p : Vec m' × ℝ => (p, w)) ⁻¹' ((Prod.snd ∘ Φ) ⁻¹' s)) =
        ∫⁻ p : Vec m' × ℝ, s.indicator (fun p => ENNReal.ofReal (unifBlock0 m' (p.1, p.2 - w))) p
          ∂(volume.prod volume) := fun w => by
      change μ_X ((fun p : Vec m' × ℝ => (p.1, p.2 + w)) ⁻¹' s) = _
      rw [hstep1 w, lintegral_indicator hs]
    have hrewrite : (∫⁻ w : ℝ, μ_X (Prod.snd ∘ Φ ⁻¹' s |>.preimage (fun p => (p, w))) ∂μ_W) =
        ∫⁻ w : ℝ, ∫⁻ p : Vec m' × ℝ,
          s.indicator (fun p => ENNReal.ofReal (unifBlock0 m' (p.1, p.2 - w))) p
            ∂(volume.prod volume) ∂μ_W :=
      lintegral_congr fun w => hstep1' w
    change (∫⁻ w : ℝ, μ_X ((fun p : Vec m' × ℝ => (p, w)) ⁻¹' (Prod.snd ∘ Φ ⁻¹' s)) ∂μ_W) = _
    rw [hrewrite]
    dsimp only [μ_W]
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_const]
    · have hpull : ∀ w : ℝ,
          ENNReal.ofReal (2 * a')⁻¹ *
            (∫⁻ p : Vec m' × ℝ, s.indicator (fun p => ENNReal.ofReal (unifBlock0 m' (p.1, p.2 - w))) p
              ∂(volume.prod volume)) =
          ∫⁻ p : Vec m' × ℝ, ENNReal.ofReal (2 * a')⁻¹ *
            s.indicator (fun p => ENNReal.ofReal (unifBlock0 m' (p.1, p.2 - w))) p
              ∂(volume.prod volume) := fun w =>
        (lintegral_const_mul _ (((unifBlock0_upper m').measurable.comp
          (measurable_fst.prodMk (measurable_snd.sub measurable_const))).ennreal_ofReal.indicator hs)).symm
      refine Eq.trans (lintegral_congr fun w => hpull w) ?_
      have hmeas_2d : Measurable (fun q : ℝ × (Vec m' × ℝ) =>
          ENNReal.ofReal (2 * a')⁻¹ *
            s.indicator (fun p => ENNReal.ofReal (unifBlock0 m' (p.1, p.2 - q.1))) q.2) := by
        have hcomp_m : Measurable (fun q : ℝ × (Vec m' × ℝ) =>
            ENNReal.ofReal (unifBlock0 m' (q.2.1, q.2.2 - q.1))) :=
          ((unifBlock0_upper m').measurable.comp
            ((measurable_fst.comp measurable_snd).prodMk
              ((measurable_snd.comp measurable_snd).sub measurable_fst))).ennreal_ofReal
        have heq_ind : (fun q : ℝ × (Vec m' × ℝ) =>
            s.indicator (fun p => ENNReal.ofReal (unifBlock0 m' (p.1, p.2 - q.1))) q.2) =
            (Set.univ ×ˢ s).indicator (fun q => ENNReal.ofReal (unifBlock0 m' (q.2.1, q.2.2 - q.1))) := by
          funext ⟨w, p⟩; by_cases hp : p ∈ s <;> simp [hp]
        refine measurable_const.mul ?_
        rw [heq_ind]
        exact hcomp_m.indicator (MeasurableSet.univ.prod hs)
      rw [lintegral_lintegral_swap hmeas_2d.aemeasurable, ← lintegral_indicator hs]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ s
      · rw [Set.indicator_of_mem hp]
        simp_rw [Set.indicator_of_mem hp]
        rw [convBlock0_eq_integral m' ha' p]
        have hint_w : IntegrableOn (fun w : ℝ => (2 * a')⁻¹ * unifBlock0 m' (p.1, p.2 - w))
            (Set.Icc (-a') a') volume := by
          have hmeas_w : AEStronglyMeasurable (fun w : ℝ => (2 * a')⁻¹ * unifBlock0 m' (p.1, p.2 - w))
              (volume.restrict (Set.Icc (-a') a')) :=
            (measurable_const.mul ((unifBlock0_upper m').measurable.comp
              (measurable_const.prodMk (measurable_const.sub measurable_id)))).aestronglyMeasurable
          refine (integrableOn_const (C := (2 * a')⁻¹ * (V0 m')⁻¹)
            (hs := show volume (Set.Icc (-a') a') ≠ ⊤ by simp [Real.volume_Icc])).mono' hmeas_w (.of_forall fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)),
            abs_of_nonneg (unifBlock0_nonneg m' _)]
          have hle : unifBlock0 m' (p.1, p.2 - w) ≤ (V0 m')⁻¹ := by
            unfold unifBlock0; split_ifs
            · exact le_rfl
            · exact (inv_pos.mpr (V0_pos m')).le
          exact mul_le_mul_of_nonneg_left hle (inv_pos.mpr (by positivity : 0 < 2 * a')).le
        rw [ofReal_integral_eq_lintegral_ofReal hint_w
          (.of_forall fun w => mul_nonneg (inv_pos.mpr (by positivity)).le (unifBlock0_nonneg m' _))]
        refine lintegral_congr fun w => ?_
        exact (ENNReal.ofReal_mul (inv_pos.mpr (by positivity)).le).symm
      · simp only [Set.indicator_of_notMem hp, mul_zero, lintegral_zero]
    · have hmeas_ind : Measurable (fun q : ℝ × (Vec m' × ℝ) =>
          s.indicator (fun p => ENNReal.ofReal (unifBlock0 m' (p.1, p.2 - q.1))) q.2) := by
        have hcomp_m : Measurable (fun q : ℝ × (Vec m' × ℝ) =>
            ENNReal.ofReal (unifBlock0 m' (q.2.1, q.2.2 - q.1))) :=
          ((unifBlock0_upper m').measurable.comp
            ((measurable_fst.comp measurable_snd).prodMk
              ((measurable_snd.comp measurable_snd).sub measurable_fst))).ennreal_ofReal
        have heq_ind : (fun q : ℝ × (Vec m' × ℝ) =>
            s.indicator (fun p => ENNReal.ofReal (unifBlock0 m' (p.1, p.2 - q.1))) q.2) =
            (Set.univ ×ˢ s).indicator (fun q => ENNReal.ofReal (unifBlock0 m' (q.2.1, q.2.2 - q.1))) := by
          funext ⟨w, p⟩; by_cases hp : p ∈ s <;> simp [hp]
        rw [heq_ind]
        exact hcomp_m.indicator (MeasurableSet.univ.prod hs)
      exact hmeas_ind.lintegral_prod_right'
  · -- Support property a.e.:
    have hS_meas : MeasurableSet {q : (Vec m' × ℝ) × (Vec m' × ℝ) |
        q.1 ∈ blockBody m' 0 ∧ q.2.1 = q.1.1 ∧ |q.2.2 - q.1.2| ≤ a'} :=
      ((blockBody_compact m' (le_refl 0)).isClosed.preimage continuous_fst).measurableSet.inter
        ((isClosed_eq (continuous_fst.comp continuous_snd) (continuous_fst.comp continuous_fst)).measurableSet.inter
          (isClosed_le ((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).abs
            continuous_const).measurableSet)
    rw [ae_map_iff hΦ_cont.measurable.aemeasurable hS_meas]
    have hae_X : ∀ᵐ p ∂μ_X, p ∈ blockBody m' 0 := by
      rw [ae_iff]
      dsimp only [μ_X, LogConcaveEntropy278.densityMeasure]
      change (volume.prod volume).withDensity _ (blockBody m' 0)ᶜ = 0
      rw [withDensity_apply _ (blockBody_compact m' (le_refl 0)).isClosed.measurableSet.compl]
      refine setLIntegral_eq_zero (blockBody_compact m' (le_refl 0)).isClosed.measurableSet.compl
        fun p hp => by
          have hnp : p ∉ blockBody m' 0 := hp
          simp [unifBlock0, hnp]
    have hae_W : ∀ᵐ w ∂μ_W, w ∈ Set.Icc (-a') a' := by
      rw [ae_iff]
      dsimp only [μ_W]
      change (volume.restrict (Set.Icc (-a') a')).withDensity _ (Set.Icc (-a') a')ᶜ = 0
      rw [withDensity_apply _ measurableSet_Icc.compl]
      have hzero : (volume.restrict (Set.Icc (-a') a')) (Set.Icc (-a') a')ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
      rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]
    have hae_prod : ∀ᵐ t ∂(μ_X.prod μ_W), t.1 ∈ blockBody m' 0 ∧ t.2 ∈ Set.Icc (-a') a' :=
      (MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_X).and
        (MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_W)
    filter_upwards [hae_prod] with ⟨p, w⟩ ⟨hp, hw⟩
    refine ⟨hp, rfl, ?_⟩
    change |p.2 + w - p.2| ≤ a'
    rw [add_sub_cancel_left]
    exact abs_le.mpr hw

/-! ## Product of `k` independent blocks and large-displacement lower bounds -/

/-- Product of `k` copies of a 1-block density on `Fin k → Vec m' × ℝ`. -/
def prodBlock (k m' : ℕ) (f₁ : Vec m' × ℝ → ℝ) (u : Fin k → Vec m' × ℝ) : ℝ :=
  ∏ i : Fin k, f₁ (u i)

theorem prodBlock_logConcave (k m' : ℕ) {f₁ : Vec m' × ℝ → ℝ}
    (hnn : ∀ p, 0 ≤ f₁ p)
    (hmass : (∫ p : Vec m' × ℝ, f₁ p ∂(volume.prod volume)) = 1)
    (hupper : UpperSemicontinuous f₁)
    (hconc : ConcaveOn ℝ {p | 0 < f₁ p} (fun p => Real.log (f₁ p))) :
    LogConcaveDensity (prodBlock k m' f₁ ∘ (blocksEquiv k m').symm) := by
  refine logConcave_of_blocks (fun u => Finset.prod_nonneg fun i _ => hnn (u i)) ?_ ?_ ?_
  · rw [blocksMeasure]
    change (∫ u : Fin k → Vec m' × ℝ, ∏ i : Fin k, f₁ (u i) ∂Measure.pi fun _ => volume.prod volume) = 1
    rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin k) => f₁)]
    simp [hmass]
  · -- Upper semicontinuity of finite product of nonnegative USC functions!
    have hprod_usc : ∀ (s : Finset (Fin k)),
        UpperSemicontinuous (fun u : Fin k → Vec m' × ℝ => ∏ i ∈ s, f₁ (u i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const.upperSemicontinuous
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact upperSemicontinuous_mul_of_nonneg
          (fun u => hnn (u a))
          (fun u => Finset.prod_nonneg fun i _ => hnn (u i))
          (fun u c hc => (continuous_apply a).continuousAt.eventually (hupper _ c hc))
          ih
    exact hprod_usc Finset.univ
  · have hpos_iff : ∀ u : Fin k → Vec m' × ℝ, 0 < prodBlock k m' f₁ u ↔ ∀ i : Fin k, 0 < f₁ (u i) := by
      intro u
      constructor
      · intro h i
        by_contra hle; push Not at hle
        have h0 : f₁ (u i) = 0 := le_antisymm hle (hnn _)
        have hp0 : prodBlock k m' f₁ u = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
        linarith
      · intro h; exact Finset.prod_pos fun i _ => h i
    refine ⟨?_, ?_⟩
    · intro u hu v hv s t hs ht hst
      rw [Set.mem_ofPred_eq, hpos_iff] at hu hv ⊢
      intro i
      exact hconc.1 (hu i) (hv i) hs ht hst
    · intro u hu v hv s t hs ht hst
      rw [Set.mem_ofPred_eq, hpos_iff] at hu hv
      have huv : ∀ i : Fin k, 0 < f₁ ((s • u + t • v) i) :=
        fun i => hconc.1 (hu i) (hv i) hs ht hst
      simp only [prodBlock, smul_eq_mul,
        Real.log_prod fun i _ => (hu i).ne',
        Real.log_prod fun i _ => (hv i).ne',
        Real.log_prod fun i _ => (huv i).ne',
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hci := hconc.2 (hu i) (hv i) hs ht hst
      simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using hci

theorem prodBlock_symmetric (k m' : ℕ) {f₁ : Vec m' × ℝ → ℝ}
    (heven : ∀ p, f₁ (-p) = f₁ p)
    (hperm : ∀ p (σ : Equiv.Perm (Fin (m' + 1))), f₁ (toYZ m' (fromYZ m' p.1 p.2 ∘ σ)) = f₁ p) :
    BlockSymmetric (prodBlock k m' f₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u i
    unfold prodBlock
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst h; simp only [Function.update_self]; exact heven (u j)
    · simp [Function.update, h]
  · intro u i σ
    unfold prodBlock
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst h; simp only [Function.update_self]; exact hperm (u j) σ
    · simp [Function.update, h]
  · intro u τ
    unfold prodBlock
    exact Equiv.prod_comp τ (fun j => f₁ (u j))

theorem prodBlock_diffEntropy (k m' : ℕ) {f₁ : Vec m' × ℝ → ℝ}
    (hnn : ∀ p, 0 ≤ f₁ p)
    (hint : Integrable f₁ (volume.prod volume))
    (hmass : (∫ p : Vec m' × ℝ, f₁ p ∂(volume.prod volume)) = 1)
    (hlog : Integrable (fun p : Vec m' × ℝ => f₁ p * Real.log (f₁ p)) (volume.prod volume)) :
    diffEntropy (prodBlock k m' f₁ ∘ (blocksEquiv k m').symm) =
      (k : ℝ) * (-(∫ p : Vec m' × ℝ, f₁ p * Real.log (f₁ p) ∂(volume.prod volume))) := by
  rw [diffEntropy_of_blocks]
  have hident : ∀ u : Fin k → Vec m' × ℝ,
      prodBlock k m' f₁ u * Real.log (prodBlock k m' f₁ u) =
        ∑ i : Fin k, ∏ j : Fin k, if j = i then f₁ (u j) * Real.log (f₁ (u j)) else f₁ (u j) := by
    intro u
    by_cases hall : ∀ i : Fin k, 0 < f₁ (u i)
    · unfold prodBlock
      rw [Real.log_prod fun i _ => (hall i).ne', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j => f₁ (u j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun j => if j = i then f₁ (u j) * Real.log (f₁ (u j)) else f₁ (u j)) (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : (∏ j ∈ Finset.univ.erase i,
          if j = i then f₁ (u j) * Real.log (f₁ (u j)) else f₁ (u j)) =
          ∏ j ∈ Finset.univ.erase i, f₁ (u j) :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [hrest]; ring
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have h0 : f₁ (u i₀) = 0 := le_antisymm hi₀ (hnn _)
      have hlhs : prodBlock k m' f₁ u = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) h0
      rw [hlhs, zero_mul]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      split_ifs <;> simp [h0]
  simp_rw [hident]
  rw [blocksMeasure, integral_finsetSum Finset.univ (fun i _ =>
    Integrable.fintype_prod (f := fun j p => if j = i then f₁ p * Real.log (f₁ p) else f₁ p)
      fun j => by by_cases h : j = i <;> simp [h, hlog, hint])]
  have hterm : ∀ i : Fin k,
      (∫ u : Fin k → Vec m' × ℝ,
        ∏ j : Fin k, (if j = i then f₁ (u j) * Real.log (f₁ (u j)) else f₁ (u j))
        ∂Measure.pi fun _ => volume.prod volume) =
      ∫ p : Vec m' × ℝ, f₁ p * Real.log (f₁ p) ∂(volume.prod volume) := by
    intro i
    rw [integral_fintype_prod_eq_prod (f := fun j p => if j = i then f₁ p * Real.log (f₁ p) else f₁ p)]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji, hmass]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem prodBlock_integral_single {k m' : ℕ} (hk : 1 ≤ k) {f₁ : Vec m' × ℝ → ℝ}
    (hmass : (∫ p : Vec m' × ℝ, f₁ p ∂(volume.prod volume)) = 1)
    (φ : Vec m' × ℝ → ℝ) :
    (∫ u : Fin k → Vec m' × ℝ, φ (u ⟨0, hk⟩) * prodBlock k m' f₁ u ∂blocksMeasure k m') =
      ∫ p : Vec m' × ℝ, φ p * f₁ p ∂(volume.prod volume) := by
  let i0 : Fin k := ⟨0, hk⟩
  have hfn : (fun u : Fin k → Vec m' × ℝ => φ (u i0) * prodBlock k m' f₁ u) =
      fun u => ∏ j : Fin k, if j = i0 then φ (u j) * f₁ (u j) else f₁ (u j) := by
    funext u
    unfold prodBlock
    rw [← Finset.mul_prod_erase Finset.univ (fun j => f₁ (u j)) (Finset.mem_univ i0),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => if j = i0 then φ (u j) * f₁ (u j) else f₁ (u j)) (Finset.mem_univ i0)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [hfn, blocksMeasure, integral_fintype_prod_eq_prod
    (f := fun j p => if j = i0 then φ p * f₁ p else f₁ p)]
  rw [Finset.prod_eq_single i0]
  · simp
  · intro j _ hji; simp [hji, hmass]
  · intro hi; exact absurd (Finset.mem_univ i0) hi

theorem pi_densityMeasure_map_blocksEquiv (k m' : ℕ) {f₁ : Vec m' × ℝ → ℝ}
    (hnn : ∀ p, 0 ≤ f₁ p) (hm : Measurable f₁) (hint : Integrable f₁ (volume.prod volume))
    (hmass : (∫ p : Vec m' × ℝ, f₁ p ∂(volume.prod volume)) = 1) :
    (Measure.pi fun _ : Fin k => LogConcaveEntropy278.densityMeasure (volume.prod volume) f₁).map
      (blocksEquiv k m') =
      LogConcaveEntropy278.densityMeasure volume (prodBlock k m' f₁ ∘ (blocksEquiv k m').symm) := by
  haveI : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure (volume.prod volume) f₁) := ⟨by
    rw [LogConcaveEntropy278.densityMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn), hmass, ENNReal.ofReal_one]⟩
  -- First prove `Measure.pi (densityMeasure f₁) = (blocksMeasure k m').withDensity (ENNReal.ofReal ∘ prodBlock)`!
  have hpi_wd : (Measure.pi fun _ : Fin k =>
      LogConcaveEntropy278.densityMeasure (volume.prod volume) f₁) =
      (blocksMeasure k m').withDensity (fun u => ENNReal.ofReal (prodBlock k m' f₁ u)) := by
    refine Measure.pi_eq (μ := fun _ : Fin k =>
      LogConcaveEntropy278.densityMeasure (volume.prod volume) f₁) fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : (Set.pi Set.univ s).indicator (fun u : Fin k → Vec m' × ℝ =>
        ENNReal.ofReal (prodBlock k m' f₁ u)) =
        fun u => ENNReal.ofReal (∏ i : Fin k, (s i).indicator f₁ (u i)) := by
      funext u
      by_cases hu : u ∈ Set.pi Set.univ s
      · rw [Set.indicator_of_mem hu]
        congr 1; unfold prodBlock
        exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hu i (Set.mem_univ i)) f₁).symm
      · rw [Set.indicator_of_notMem hu]
        simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hu
        obtain ⟨i, hi⟩ := hu
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi f₁),
          ENNReal.ofReal_zero]
    rw [hind, blocksMeasure, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun i => (s i).indicator f₁) fun i => hint.indicator (hs i))
      (.of_forall fun u => Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => hnn _) _),
      integral_fintype_prod_eq_prod (f := fun i => (s i).indicator f₁),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun p =>
        Set.indicator_nonneg (fun _ _ => hnn _) _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [LogConcaveEntropy278.densityMeasure, withDensity_apply _ (hs i),
      ← lintegral_indicator (hs i),
      ofReal_integral_eq_lintegral_ofReal (hint.indicator (hs i))
        (.of_forall fun p => Set.indicator_nonneg (fun _ _ => hnn _) _)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ s i <;> simp [hp]
  rw [hpi_wd]
  ext A hA
  rw [Measure.map_apply (blocksEquiv k m').measurable hA,
    withDensity_apply _ ((blocksEquiv k m').measurable hA),
    LogConcaveEntropy278.densityMeasure, withDensity_apply _ hA,
    ← lintegral_indicator ((blocksEquiv k m').measurable hA), ← lintegral_indicator hA]
  have hmeas_prod : Measurable (prodBlock k m' f₁) :=
    Finset.measurable_prod Finset.univ fun i _ => hm.comp (measurable_pi_apply i)
  have hcomp := (measurePreserving_blocksEquiv k m').lintegral_comp
    (f := A.indicator (fun x => ENNReal.ofReal ((prodBlock k m' f₁ ∘ (blocksEquiv k m').symm) x)))
    (((hmeas_prod.comp (blocksEquiv k m').symm.measurable).ennreal_ofReal).indicator hA)
  rw [← hcomp]
  refine lintegral_congr fun u => ?_
  by_cases hu : blocksEquiv k m' u ∈ A
  · have hpre : u ∈ (blocksEquiv k m') ⁻¹' A := hu
    rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hu]
    simp
  · have hpre : u ∉ (blocksEquiv k m') ⁻¹' A := hu
    rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hu]

/-! ## Elementary numeric bounds for the large-displacement threshold `R₀ = 4000` -/

theorem k32_eq_mul_sqrt (k : ℕ) :
    ((k : ℝ) ^ ((3 : ℝ) / 2)) = (k : ℝ) * Real.sqrt (k : ℝ) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num]
  rcases hk.eq_or_lt with h0 | hpos
  · rw [← h0]; norm_num
  · rw [Real.rpow_add hpos, Real.rpow_one]

theorem log_288_le_6 : Real.log 288 ≤ 6 := by
  have h1 : (2.71 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h2 : (288 : ℝ) ≤ Real.exp 6 := by
    calc (288 : ℝ) ≤ (2.71 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.log 288 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) h2
    _ = 6 := Real.log_exp 6

theorem log_32_le_4 : Real.log 32 ≤ 4 := by
  have h1 : (2.71 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h2 : (32 : ℝ) ≤ Real.exp 4 := by
    calc (32 : ℝ) ≤ (2.71 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.log 32 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h2
    _ = 4 := Real.log_exp 4

theorem eight_le_log_4000 : (8 : ℝ) ≤ Real.log 4000 := by
  have h1 : Real.exp 1 ≤ (2.72 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2 : Real.exp 8 ≤ (4000 : ℝ) := by
    calc Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 8
      _ ≤ 4000 := by norm_num
  calc (8 : ℝ) = Real.log (Real.exp 8) := (Real.log_exp 8).symm
    _ ≤ Real.log 4000 := Real.log_le_log (Real.exp_pos 8) h2

theorem log_4000_le_9 : Real.log 4000 ≤ 9 := by
  have h1 : (2.71 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h2 : (4000 : ℝ) ≤ Real.exp 9 := by
    calc (4000 : ℝ) ≤ (2.71 : ℝ) ^ 9 := by norm_num
      _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) h1 9
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.log 4000 ≤ Real.log (Real.exp 9) := Real.log_le_log (by norm_num) h2
    _ = 9 := Real.log_exp 9

/-! ## Component 4: Large-displacement lower bounds (`t ≥ 4000 * k^(3/2)`) -/

/-- Shared `k`-block convolution construction for both general and isotropic targets. -/
private theorem kblock_conv_witness {k m' : ℕ} (hk : 1 ≤ k) {a' : ℝ} (ha' : 0 < a') :
    let F := prodBlock k m' (unifBlock0 m')
    let G := prodBlock k m' (convBlock0 m' a')
    let f₀ := F ∘ (blocksEquiv k m').symm
    let g₀ := G ∘ (blocksEquiv k m').symm
    ∃ (v_perp σ0_sq : ℝ),
      0 < v_perp ∧ (1 : ℝ) / 8 ≤ σ0_sq ∧ σ0_sq ≤ 16 ∧
      LogConcaveDensity f₀ ∧ LogConcaveDensity g₀ ∧
      IsEvenDensity f₀ ∧ IsEvenDensity g₀ ∧
      LogConcaveEntropy278.Affine.mean f₀ = 0 ∧
      LogConcaveEntropy278.Affine.mean g₀ = 0 ∧
      LogConcaveEntropy278.Affine.cov f₀ =
        Matrix.diagonal (fun idx : Fin (k * m' + k) => if idx.val < k * m' then v_perp else σ0_sq) ∧
      LogConcaveEntropy278.Affine.cov g₀ =
        Matrix.diagonal (fun idx : Fin (k * m' + k) =>
          if idx.val < k * m' then v_perp else σ0_sq + a' ^ 2 / 3) ∧
      diffEntropy g₀ - diffEntropy f₀ ≥
        (k : ℝ) * Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) ∧
      ∃ π₀ : Measure (Vec (k * m' + k) × Vec (k * m' + k)),
        IsCoupling π₀ f₀ (LogConcaveEntropy278.densityMeasure volume g₀) ∧
        (∀ᵐ u ∂π₀, InRange (diagLastProj (k * m') k) (u.2 - u.1) ∧
          (∀ i : Fin k, |u.1 (Fin.natAdd (k * m') i)| ≤ 4) ∧
          (∀ i : Fin k, |u.2 (Fin.natAdd (k * m') i) - u.1 (Fin.natAdd (k * m') i)| ≤ a')) := by
  intro F G f₀ g₀
  have hf₀ : LogConcaveDensity f₀ :=
    prodBlock_logConcave k m' (unifBlock0_nonneg m') (unifBlock0_mass m')
      (unifBlock0_upper m') (unifBlock0_concave_log m')
  have hg₀ : LogConcaveDensity g₀ :=
    prodBlock_logConcave k m' (convBlock0_nonneg m' ha') (convBlock0_mass m' ha')
      (convBlock0_continuous m' a').upperSemicontinuous (convBlock0_concave_log m' ha')
  have hF_sym : BlockSymmetric F :=
    prodBlock_symmetric k m' (unifBlock0_even m') (unifBlock0_perm m')
  have hG_sym : BlockSymmetric G :=
    prodBlock_symmetric k m' (convBlock0_even m' a') (convBlock0_perm m' a')
  obtain ⟨hf₀_even, hf₀_mean, v_perp_f, v_par_f, hvpf_pos, hvparf_pos, hcov_f, hvparf_eq, hvpf_eq⟩ :=
    cov_of_blockSymmetric hk hf₀ hF_sym
  obtain ⟨hg₀_even, hg₀_mean, v_perp_g, v_par_g, hvpg_pos, hvparg_pos, hcov_g, hvparg_eq, hvpg_eq⟩ :=
    cov_of_blockSymmetric hk hg₀ hG_sym
  -- `v_par_f = (∫_{K_0} z^2) / V0 ∈ [1/8, 16]` and `v_par_g = v_par_f + a'^2 / 3`!
  have hvparf_block : v_par_f = ∫ p : Vec m' × ℝ, p.2 ^ 2 * unifBlock0 m' p ∂(volume.prod volume) := by
    rw [hvparf_eq]
    exact prodBlock_integral_single hk (unifBlock0_mass m') (fun p => p.2 ^ 2)
  have hvparg_block : v_par_g = v_par_f + a' ^ 2 / 3 := by
    rw [hvparg_eq, prodBlock_integral_single hk (convBlock0_mass m' ha') (fun p => p.2 ^ 2),
      convBlock0_second_moment m' ha', hvparf_block]
  have hσ0_bounds : (1 : ℝ) / 8 ≤ v_par_f ∧ v_par_f ≤ 16 := by
    have heq : (∫ p : Vec m' × ℝ, p.2 ^ 2 * unifBlock0 m' p ∂(volume.prod volume)) =
        (∫ p in blockBody m' 0, p.2 ^ 2) / V0 m' := by
      have hfn : (fun p : Vec m' × ℝ => p.2 ^ 2 * unifBlock0 m' p) =
          (blockBody m' 0).indicator (fun p => p.2 ^ 2 * (V0 m')⁻¹) := by
        funext p; by_cases hp : p ∈ blockBody m' 0 <;> simp [unifBlock0, hp]
      rw [hfn, integral_indicator (blockBody_compact m' (le_refl 0)).isClosed.measurableSet,
        integral_mul_const, div_eq_mul_inv]
      rfl
    rw [hvparf_block, heq]
    have hest := blockBody_estimates m' (le_refl 0) (by simp)
    exact ⟨hest.2.2.1, hest.2.2.2.1⟩
  -- `v_perp_g = v_perp_f` (when `m' > 0`, by identical `y`-marginals; when `m' = 0`, both entries unused)!
  have hcov_g' : LogConcaveEntropy278.Affine.cov g₀ =
      Matrix.diagonal (fun idx : Fin (k * m' + k) =>
        if idx.val < k * m' then v_perp_f else v_par_f + a' ^ 2 / 3) := by
    rw [hcov_g, hvparg_block]
    by_cases hm' : 0 < m'
    · have hv_eq : v_perp_g = v_perp_f := by
        rw [hvpg_eq hm', hvpf_eq hm',
          prodBlock_integral_single hk (convBlock0_mass m' ha') (fun p => (p.1 ⟨0, hm'⟩) ^ 2),
          prodBlock_integral_single hk (unifBlock0_mass m') (fun p => (p.1 ⟨0, hm'⟩) ^ 2)]
        exact convBlock0_integral_fst_mul m' ha' (ψ := fun y : Vec m' => (y ⟨0, hm'⟩) ^ 2)
          ((continuous_apply (⟨0, hm'⟩ : Fin m')).pow 2)
      rw [hv_eq]
    · have hm0 : m' = 0 := by omega
      ext idx₁ idx₂
      by_cases h12 : idx₁ = idx₂
      · subst h12; simp [Matrix.diagonal_apply, hm0]
      · simp [Matrix.diagonal_apply, h12]
  -- Entropy gain over `k` blocks!
  have hdH : diffEntropy g₀ - diffEntropy f₀ ≥
      (k : ℝ) * Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) := by
    have hunif_log : Integrable (fun p : Vec m' × ℝ => unifBlock0 m' p * Real.log (unifBlock0 m' p))
        (volume.prod volume) := by
      have heq : (fun p : Vec m' × ℝ => unifBlock0 m' p * Real.log (unifBlock0 m' p)) =
          (blockBody m' 0).indicator (fun _ => (V0 m')⁻¹ * Real.log (V0 m')⁻¹) := by
        funext p; by_cases hp : p ∈ blockBody m' 0 <;> simp [unifBlock0, hp]
      rw [heq]
      exact (integrableOn_const (blockBody_compact m' (le_refl 0)).measure_lt_top.ne).integrable_indicator
        (blockBody_compact m' (le_refl 0)).isClosed.measurableSet
    have hconv_log : Integrable (fun p : Vec m' × ℝ =>
        convBlock0 m' a' p * Real.log (convBlock0 m' a' p)) (volume.prod volume) := by
      let S : Set (Vec m' × ℝ) := blockBase m' 0 ×ˢ Set.Icc (-4 - a') (4 + a')
      have hS_comp : IsCompact S := (blockBase_compact m' (le_refl 0)).prod isCompact_Icc
      have heq : (fun p : Vec m' × ℝ => convBlock0 m' a' p * Real.log (convBlock0 m' a' p)) =
          S.indicator (fun p => convBlock0 m' a' p * Real.log (convBlock0 m' a' p)) := by
        funext p
        by_cases hp : p ∈ S
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]
          rcases (convBlock0_nonneg m' ha' p).eq_or_lt with h0 | hpos
          · simp [← h0]
          · exact absurd (convBlock0_support_sub m' ha' hpos) hp
      rw [heq]
      exact ((Real.continuous_mul_log.comp (convBlock0_continuous m' a')).continuousOn.integrableOn_compact
        hS_comp).integrable_indicator hS_comp.isClosed.measurableSet
    rw [prodBlock_diffEntropy k m' (convBlock0_nonneg m' ha') (convBlock0_integrable m' ha')
        (convBlock0_mass m' ha') hconv_log,
      prodBlock_diffEntropy k m' (unifBlock0_nonneg m') (unifBlock0_integrable m')
        (unifBlock0_mass m') hunif_log, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (convBlock0_entropy_gain m' ha') (Nat.cast_nonneg k)
  -- Product coupling of `k` independent copies of `π₁`!
  obtain ⟨π₁, hπ₁_prob, hπ₁_fst, hπ₁_snd, hπ₁_ae⟩ := exists_oneBlock_conv_coupling m' ha'
  have : IsProbabilityMeasure π₁ := hπ₁_prob
  let π_pi : Measure (Fin k → (Vec m' × ℝ) × (Vec m' × ℝ)) := Measure.pi fun _ : Fin k => π₁
  let Ψ : (Fin k → (Vec m' × ℝ) × (Vec m' × ℝ)) → Vec (k * m' + k) × Vec (k * m' + k) :=
    fun q => (blocksEquiv k m' (fun i => (q i).1), blocksEquiv k m' (fun i => (q i).2))
  have hΨ_cont : Continuous Ψ :=
    ((blocksEquiv_continuous k m').comp (continuous_pi fun i => continuous_fst.comp (continuous_apply i))).prodMk
      ((blocksEquiv_continuous k m').comp (continuous_pi fun i => continuous_snd.comp (continuous_apply i)))
  let π₀ := π_pi.map Ψ
  have hπ₀_prob : IsProbabilityMeasure π₀ := isProb_map hΨ_cont.measurable.aemeasurable
  have hpi_map_proj : ∀ (proj : (Vec m' × ℝ) × (Vec m' × ℝ) → Vec m' × ℝ),
      Measurable proj →
      π_pi.map (fun q i => proj (q i)) = Measure.pi fun _ : Fin k => π₁.map proj := by
    intro proj hproj
    have hmap_meas : Measurable (fun (q : Fin k → (Vec m' × ℝ) × (Vec m' × ℝ)) (i : Fin k) => proj (q i)) :=
      measurable_pi_iff.mpr fun i => hproj.comp (measurable_pi_apply i)
    have : IsProbabilityMeasure (π₁.map proj) := isProb_map hproj.aemeasurable
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hmap_meas (MeasurableSet.univ_pi hs)]
    have hpre : (fun (q : Fin k → (Vec m' × ℝ) × (Vec m' × ℝ)) (i : Fin k) => proj (q i)) ⁻¹'
        Set.pi Set.univ s = Set.pi Set.univ fun i => proj ⁻¹' s i := by
      ext q; simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.map_apply hproj (hs i)]
  have hπ₀_coup : IsCoupling π₀ f₀ (LogConcaveEntropy278.densityMeasure volume g₀) := by
    refine ⟨hπ₀_prob, ?_, ?_⟩
    · rw [Measure.map_map continuous_fst.measurable hΨ_cont.measurable]
      have hm1 : Measurable (fun (q : Fin k → (Vec m' × ℝ) × (Vec m' × ℝ)) (i : Fin k) => (q i).1) :=
        measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
      have hcomp : Prod.fst ∘ Ψ = (blocksEquiv k m') ∘ (fun q i => (q i).1) := rfl
      rw [hcomp, ← Measure.map_map (blocksEquiv k m').measurable hm1,
        hpi_map_proj Prod.fst measurable_fst]
      simp_rw [hπ₁_fst]
      exact pi_densityMeasure_map_blocksEquiv k m' (unifBlock0_nonneg m')
        (unifBlock0_upper m').measurable (unifBlock0_integrable m') (unifBlock0_mass m')
    · rw [Measure.map_map continuous_snd.measurable hΨ_cont.measurable]
      have hm2 : Measurable (fun (q : Fin k → (Vec m' × ℝ) × (Vec m' × ℝ)) (i : Fin k) => (q i).2) :=
        measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
      have hcomp : Prod.snd ∘ Ψ = (blocksEquiv k m') ∘ (fun q i => (q i).2) := rfl
      rw [hcomp, ← Measure.map_map (blocksEquiv k m').measurable hm2,
        hpi_map_proj Prod.snd measurable_snd]
      simp_rw [hπ₁_snd]
      exact pi_densityMeasure_map_blocksEquiv k m' (convBlock0_nonneg m' ha')
        (convBlock0_continuous m' a').measurable (convBlock0_integrable m' ha') (convBlock0_mass m' ha')
  have hπ₀_ae : ∀ᵐ u ∂π₀, InRange (diagLastProj (k * m') k) (u.2 - u.1) ∧
      (∀ i : Fin k, |u.1 (Fin.natAdd (k * m') i)| ≤ 4) ∧
      (∀ i : Fin k, |u.2 (Fin.natAdd (k * m') i) - u.1 (Fin.natAdd (k * m') i)| ≤ a') := by
    have hset_closed : IsClosed {u : Vec (k * m' + k) × Vec (k * m' + k) |
        InRange (diagLastProj (k * m') k) (u.2 - u.1) ∧
        (∀ i : Fin k, |u.1 (Fin.natAdd (k * m') i)| ≤ 4) ∧
        (∀ i : Fin k, |u.2 (Fin.natAdd (k * m') i) - u.1 (Fin.natAdd (k * m') i)| ≤ a')} := by
      have h1 : IsClosed {u : Vec (k * m' + k) × Vec (k * m' + k) |
          InRange (diagLastProj (k * m') k) (u.2 - u.1)} :=
        isClosed_eq ((diagLastProj (k * m') k).mulVecLin.continuous_of_finiteDimensional.comp
          (continuous_snd.sub continuous_fst)) (continuous_snd.sub continuous_fst)
      have h2 : IsClosed {u : Vec (k * m' + k) × Vec (k * m' + k) |
          ∀ i : Fin k, |u.1 (Fin.natAdd (k * m') i)| ≤ 4} := by
        rw [show {u : Vec (k * m' + k) × Vec (k * m' + k) |
            ∀ i : Fin k, |u.1 (Fin.natAdd (k * m') i)| ≤ 4} =
            ⋂ i : Fin k, {u | |u.1 (Fin.natAdd (k * m') i)| ≤ 4} by ext u; simp]
        exact isClosed_iInter fun i =>
          isClosed_le ((continuous_apply (Fin.natAdd (k * m') i)).comp continuous_fst).abs continuous_const
      have h3 : IsClosed {u : Vec (k * m' + k) × Vec (k * m' + k) |
          ∀ i : Fin k, |u.2 (Fin.natAdd (k * m') i) - u.1 (Fin.natAdd (k * m') i)| ≤ a'} := by
        rw [show {u : Vec (k * m' + k) × Vec (k * m' + k) |
            ∀ i : Fin k, |u.2 (Fin.natAdd (k * m') i) - u.1 (Fin.natAdd (k * m') i)| ≤ a'} =
            ⋂ i : Fin k, {u | |u.2 (Fin.natAdd (k * m') i) - u.1 (Fin.natAdd (k * m') i)| ≤ a'} by
              ext u; simp]
        exact isClosed_iInter fun i =>
          isClosed_le (((continuous_apply (Fin.natAdd (k * m') i)).comp continuous_snd).sub
            ((continuous_apply (Fin.natAdd (k * m') i)).comp continuous_fst)).abs continuous_const
      exact h1.inter (h2.inter h3)
    rw [ae_map_iff hΨ_cont.measurable.aemeasurable hset_closed.measurableSet]
    have hall_i : ∀ i : Fin k, ∀ᵐ q ∂π_pi,
        (q i).1 ∈ blockBody m' 0 ∧ (q i).2.1 = (q i).1.1 ∧ |(q i).2.2 - (q i).1.2| ≤ a' := by
      intro i
      have hqmp : MeasureTheory.QuasiMeasurePreserving (Function.eval i) π_pi π₁ :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin k => π₁) i |>.quasiMeasurePreserving
      exact hqmp.ae hπ₁_ae
    rw [← ae_all_iff] at hall_i
    filter_upwards [hall_i] with q hq
    refine ⟨blocksEquiv_diff_inRange (fun i => (hq i).2.1), fun i => ?_, fun i => ?_⟩
    · simp only [Ψ, blocksEquiv_apply_natAdd]
      exact ((fromYZ_mem_cutCube_iff m' (q i).1.1 (q i).1.2).mpr ⟨(hq i).1.2.1, (hq i).1.2.2⟩).2
    · simp only [Ψ, blocksEquiv_apply_natAdd]
      exact (hq i).2.2
  exact ⟨v_perp_f, v_par_f, hvpf_pos, hσ0_bounds.1, hσ0_bounds.2,
    hf₀, hg₀, hf₀_even, hg₀_even, hf₀_mean, hg₀_mean, hcov_f, hcov_g', hdH, π₀, hπ₀_coup, hπ₀_ae⟩

/-- **Component 4 (General target)**: for `t = √(nk) * w ≥ 4000 * k^(3/2)`, constructs even
isotropic log-concave `f`, even log-concave `g`, and coupling `π` with displacement in `P_F`,
`lpDispNorm p π ≤ w`, and `diffEntropy g - diffEntropy f ≥ max (k / 2) (k * log (t / k^(3/2)) - 9 k)`. -/
theorem thm_10_1_lower_large_general {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {P_F : Matrix (Fin n) (Fin n) ℝ} (hPF : IsOrthProj P_F k)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {w : ℝ} (hw : 0 ≤ w)
    (ht : 4000 * ((k : ℝ) ^ ((3 : ℝ) / 2)) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) * w) :
    ∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
      IsotropicLogConcave f ∧ IsEvenDensity f ∧
      LogConcaveDensity g ∧ IsEvenDensity g ∧
      IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
      (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
      lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
      max ((1 / 2 : ℝ) * (k : ℝ))
        ((k : ℝ) * Real.log (Real.sqrt ((n : ℝ) * (k : ℝ)) * w / (k : ℝ) ^ ((3 : ℝ) / 2)) -
          9 * (k : ℝ)) ≤ diffEntropy g - diffEntropy f := by
  let m := n / k
  have hm_pos : 1 ≤ m := Nat.div_pos hkn hk
  let m' := m - 1
  have hm'_eq : m' + 1 = m := by omega
  have hkm_le : k * m ≤ n := Nat.mul_div_le n k
  let r := n - k * m
  have hdim : r + (k * m' + k) = n := by
    have : k * m' + k = k * m := by
      calc k * m' + k = k * (m' + 1) := by ring
        _ = k * m := by rw [hm'_eq]
    omega
  have hn_le : (n : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by
    have hlt : n < k * (m + 1) := by
      have hdiv := Nat.div_add_mod n k
      have hmod := Nat.mod_lt n (by omega : 0 < k)
      calc n = k * m + n % k := hdiv.symm
        _ < k * m + k := Nat.add_lt_add_left hmod _
        _ = k * (m + 1) := by ring
    have hle : k * (m + 1) ≤ 2 * k * m := by nlinarith
    exact_mod_cast (le_of_lt hlt).trans hle
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hk.trans hkn)
  have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hk32_pos : 0 < (k : ℝ) ^ ((3 : ℝ) / 2) := by rw [k32_eq_mul_sqrt]; positivity
  have hw_pos : 0 < w := by
    by_contra h0; push Not at h0
    have hw0 : w = 0 := le_antisymm h0 hw
    rw [hw0, mul_zero] at ht; linarith
  set a' : ℝ := w / (4 * Real.sqrt (k : ℝ))
  have ha' : 0 < a' := by positivity
  obtain ⟨v_perp, σ0_sq, hv_perp, hσ0_ge, hσ0_le, hf₀, hg₀, hf₀_e, hg₀_e, hf₀_m, hg₀_m,
    hcov_f, hcov_g, hdH₀, π₀, hπ₀, hπ₀_ae⟩ := kblock_conv_witness (m' := m') hk ha'
  have hσ0_pos : 0 < σ0_sq := by linarith
  set s_perp := Real.sqrt v_perp
  set σ0 := Real.sqrt σ0_sq
  have hs_perp_pos : 0 < s_perp := Real.sqrt_pos.mpr hv_perp
  have hσ0_sqrt_pos : 0 < σ0 := Real.sqrt_pos.mpr hσ0_pos
  have hσ0_ge_quarter : (1 : ℝ) / 4 ≤ σ0 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  let L := whitenBlocksEquiv k m' hs_perp_pos hσ0_sqrt_pos
  let f_blk := LogConcaveEntropy278.Affine.transform L 0
    (prodBlock k m' (unifBlock0 m') ∘ (blocksEquiv k m').symm)
  let g_blk := LogConcaveEntropy278.Affine.transform L 0
    (prodBlock k m' (convBlock0 m' a') ∘ (blocksEquiv k m').symm)
  have hf_blk : IsotropicLogConcave f_blk := whitenBlocks_isotropic hf₀ hf₀_m hv_perp hσ0_pos hcov_f
  have hg_blk : LogConcaveDensity g_blk := logConcave_transform_linear L hg₀
  have hf_blk_e : IsEvenDensity f_blk := even_transform_linear L hf₀_e
  have hg_blk_e : IsEvenDensity g_blk := even_transform_linear L hg₀_e
  have hdH_blk : diffEntropy g_blk - diffEntropy f_blk ≥
      (k : ℝ) * Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) := by
    rw [whitenBlocks_diffEntropy hg₀ hs_perp_pos hσ0_sqrt_pos,
      whitenBlocks_diffEntropy hf₀ hs_perp_pos hσ0_sqrt_pos]
    linarith
  -- Push coupling `π₀` through `(L, L)`!
  have : IsProbabilityMeasure π₀ := hπ₀.prob
  let Φ_L : Vec (k * m' + k) × Vec (k * m' + k) → Vec (k * m' + k) × Vec (k * m' + k) :=
    fun z => (L z.1, L z.2)
  have hL_cont : Continuous (L : Vec (k * m' + k) → Vec (k * m' + k)) :=
    L.toContinuousLinearEquiv.continuous
  have hΦ_L_cont : Continuous Φ_L :=
    (hL_cont.comp continuous_fst).prodMk (hL_cont.comp continuous_snd)
  let π_blk := π₀.map Φ_L
  have hπ_blk_prob : IsProbabilityMeasure π_blk := isProb_map hΦ_L_cont.measurable.aemeasurable
  have hπ_blk : IsCoupling π_blk f_blk (LogConcaveEntropy278.densityMeasure volume g_blk) := by
    refine ⟨hπ_blk_prob, ?_, ?_⟩
    · rw [Measure.map_map continuous_fst.measurable hΦ_L_cont.measurable]
      have hL0 : Measurable (fun x : Vec (k * m' + k) => L x + 0) :=
        (hL_cont.add continuous_const).measurable
      have hcomp : Prod.fst ∘ Φ_L = (fun x => L x + 0) ∘ Prod.fst := by funext z; simp [Φ_L]
      rw [hcomp, ← Measure.map_map hL0 continuous_fst.measurable, hπ₀.fst]
      exact LogConcaveEntropy278.Affine.map_withDensity L 0 hf₀.law
    · rw [Measure.map_map continuous_snd.measurable hΦ_L_cont.measurable]
      have hL0 : Measurable (fun x : Vec (k * m' + k) => L x + 0) :=
        (hL_cont.add continuous_const).measurable
      have hcomp : Prod.snd ∘ Φ_L = (fun x => L x + 0) ∘ Prod.snd := by funext z; simp [Φ_L]
      rw [hcomp, ← Measure.map_map hL0 continuous_snd.measurable, hπ₀.snd]
      exact LogConcaveEntropy278.Affine.map_withDensity L 0 hg₀.law
  have hrange_blk : ∀ᵐ u ∂π_blk, InRange (diagLastProj (k * m') k) (u.2 - u.1) := by
    dsimp only [π_blk]
    have hrm : MeasurableSet {u : Vec (k * m' + k) × Vec (k * m' + k) |
        InRange (diagLastProj (k * m') k) (u.2 - u.1)} :=
      (isClosed_eq ((diagLastProj (k * m') k).mulVecLin.continuous_of_finiteDimensional.comp
        (continuous_snd.sub continuous_fst)) (continuous_snd.sub continuous_fst)).measurableSet
    rw [ae_map_iff hΦ_L_cont.measurable.aemeasurable hrm]
    filter_upwards [hπ₀_ae] with u ⟨hr, _, _⟩
    rw [inRange_diagLastProj_iff] at hr ⊢
    intro a
    change L u.2 (Fin.castAdd k a) - L u.1 (Fin.castAdd k a) = 0
    have hlt : (Fin.castAdd k a).val < k * m' := by simp
    simp only [L, whitenBlocksEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      hlt, ↓reduceIte, ← mul_sub]
    have ha0 : u.2 (Fin.castAdd k a) - u.1 (Fin.castAdd k a) = 0 := hr a
    rw [ha0, mul_zero]
  have hdisp_blk : lpDispNorm p π_blk (fun u => u.2 - u.1) ≤ ENNReal.ofReal w := by
    have hmeas_n : AEStronglyMeasurable
        (fun u : Vec (k * m' + k) × Vec (k * m' + k) => euclidNorm (u.2 - u.1)) π_blk :=
      (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
    refine lpDispNorm_le_of_ae_le hp hw hmeas_n ?_
    dsimp only [π_blk]
    have hdm : MeasurableSet {u : Vec (k * m' + k) × Vec (k * m' + k) | euclidNorm (u.2 - u.1) ≤ w} :=
      (isClosed_le (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)) continuous_const).measurableSet
    rw [ae_map_iff hΦ_L_cont.measurable.aemeasurable hdm]
    filter_upwards [hπ₀_ae] with u ⟨hr, _, hdiff⟩
    rw [inRange_diagLastProj_iff] at hr
    change euclidNorm (L u.2 - L u.1) ≤ w
    have hsq_le : euclidNormSq (L u.2 - L u.1) ≤ w ^ 2 := by
      unfold euclidNormSq
      rw [Fin.sum_univ_add]
      have h1 : (∑ a : Fin (k * m'), (L u.2 - L u.1) (Fin.castAdd k a) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hlt : (Fin.castAdd k a).val < k * m' := by simp
        simp only [Pi.sub_apply, L, whitenBlocksEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, hlt, ↓reduceIte, ← mul_sub]
        have ha0 : u.2 (Fin.castAdd k a) - u.1 (Fin.castAdd k a) = 0 := hr a
        rw [ha0, mul_zero, zero_pow (by norm_num)]
      have h2 : (∑ i : Fin k, (L u.2 - L u.1) (Fin.natAdd (k * m') i) ^ 2) ≤ w ^ 2 := by
        have hterm : ∀ i : Fin k, (L u.2 - L u.1) (Fin.natAdd (k * m') i) ^ 2 ≤ (4 * a') ^ 2 := by
          intro i
          have hnlt : ¬ (Fin.natAdd (k * m') i).val < k * m' := by simp
          simp only [Pi.sub_apply, L, whitenBlocksEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, hnlt, ↓reduceIte, ← mul_sub]
          have habs : |σ0⁻¹ * (u.2 (Fin.natAdd (k * m') i) - u.1 (Fin.natAdd (k * m') i))| ≤ 4 * a' := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hσ0_sqrt_pos)]
            have hinv : σ0⁻¹ ≤ 4 := by
              rw [inv_le_comm₀ hσ0_sqrt_pos (by norm_num)]; linarith
            exact mul_le_mul hinv (hdiff i) (abs_nonneg _) (by norm_num)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc (∑ i : Fin k, (L u.2 - L u.1) (Fin.natAdd (k * m') i) ^ 2)
            ≤ ∑ _i : Fin k, (4 * a') ^ 2 := Finset.sum_le_sum fun i _ => hterm i
          _ = (k : ℝ) * (4 * a') ^ 2 := by simp
          _ = w ^ 2 := by
              dsimp only [a']
              rw [show 4 * (w / (4 * Real.sqrt (k : ℝ))) = w / Real.sqrt (k : ℝ) by
                field_simp [hsqk_pos.ne']]
              rw [div_pow, Real.sq_sqrt hk_pos.le]
              field_simp [hk_pos.ne']
      rw [h1, zero_add]; exact h2
    calc euclidNorm (L u.2 - L u.1)
        = Real.sqrt (euclidNormSq (L u.2 - L u.1)) := rfl
      _ ≤ Real.sqrt (w ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = w := Real.sqrt_sq hw
  obtain ⟨f, g, π, hf, hfe, hg, hge, hπ, hrange, hdisp, hdH_eq⟩ :=
    embed_blocks_to_subspace_general hdim hPF hf_blk hf_blk_e hg_blk hg_blk_e hπ_blk hrange_blk hdisp_blk
  refine ⟨f, g, π, hf, hfe, hg, hge, hπ, hrange, hdisp, ?_⟩
  rw [hdH_eq]
  -- Evaluate the entropy lower bound!
  set ratio : ℝ := Real.sqrt ((n : ℝ) * (k : ℝ)) * w / (k : ℝ) ^ ((3 : ℝ) / 2)
  have hratio_ge : 4000 ≤ ratio := (le_div_iff₀ hk32_pos).mpr ht
  have harg_ge : ratio / 32 ≤ a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4 := by
    rw [hm'_eq]
    have hsqm_ge : Real.sqrt ((n : ℝ) / (2 * (k : ℝ))) ≤ Real.sqrt (m : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcalc : ratio / 32 ≤ a' * Real.sqrt ((n : ℝ) / (2 * (k : ℝ))) / 4 := by
      dsimp only [ratio, a']
      rw [k32_eq_mul_sqrt, Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2_le : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hnum_pos : 0 < Real.sqrt (n : ℝ) * w := mul_pos (Real.sqrt_pos.mpr hn_pos) hw_pos
      have hlhs : Real.sqrt (n : ℝ) * Real.sqrt (k : ℝ) * w / ((k : ℝ) * Real.sqrt (k : ℝ)) / 32 =
          (Real.sqrt (n : ℝ) * w) / (32 * (k : ℝ)) := by
        field_simp [hk_pos.ne', hsqk_pos.ne']
      have hrhs : w / (4 * Real.sqrt (k : ℝ)) * (Real.sqrt (n : ℝ) / (Real.sqrt 2 * Real.sqrt (k : ℝ))) / 4 =
          (Real.sqrt (n : ℝ) * w) / (16 * Real.sqrt 2 * (k : ℝ)) := by
        have hsqk2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        field_simp [hsqk_pos.ne', hsq2_pos.ne', hk_pos.ne']
        rw [show Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) from Real.sq_sqrt hk_pos.le]
        ring
      rw [hlhs, hrhs]
      refine div_le_div_of_nonneg_left hnum_pos.le (by positivity) ?_
      nlinarith
    exact hcalc.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqm_ge ha'.le) (by norm_num))
  have hlog_ge : Real.log ratio - 4 ≤ Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) := by
    calc Real.log ratio - 4
        ≤ Real.log ratio - Real.log 32 := by linarith [log_32_le_4]
      _ = Real.log (ratio / 32) := (Real.log_div (by linarith) (by norm_num)).symm
      _ ≤ Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) :=
          Real.log_le_log (by linarith) harg_ge
  have hlog_ratio_ge : (8 : ℝ) ≤ Real.log ratio :=
    eight_le_log_4000.trans (Real.log_le_log (by norm_num) hratio_ge)
  rw [max_le_iff]
  constructor
  · have : (1 / 2 : ℝ) * (k : ℝ) ≤ (k : ℝ) * Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) := by
      nlinarith
    exact this.trans hdH_blk
  · have : (k : ℝ) * Real.log ratio - 9 * (k : ℝ) ≤
        (k : ℝ) * Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) := by
      nlinarith
    exact this.trans hdH_blk

/-- **Component 4 (Isotropic target)**: for `t = √(nk) * min w √k ≥ 4000 * k^(3/2)`, constructs
even isotropic log-concave `(f, g)` and coupling `π` with displacement in `P_F`,
`lpDispNorm p π ≤ w`, and `diffEntropy g - diffEntropy f ≥ max (k / 2) (k * log (t / k^(3/2)) - 9 k)`. -/
theorem thm_10_1_lower_large_isotropic {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {P_F : Matrix (Fin n) (Fin n) ℝ} (hPF : IsOrthProj P_F k)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {w : ℝ} (hw : 0 ≤ w)
    (ht : 4000 * ((k : ℝ) ^ ((3 : ℝ) / 2)) ≤
      Real.sqrt ((n : ℝ) * (k : ℝ)) * min w (Real.sqrt (k : ℝ))) :
    let t := Real.sqrt ((n : ℝ) * (k : ℝ)) * min w (Real.sqrt (k : ℝ))
    ∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
      IsotropicLogConcave f ∧ IsEvenDensity f ∧
      IsotropicLogConcave g ∧ IsEvenDensity g ∧
      IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
      (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
      lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
      max ((1 / 2 : ℝ) * (k : ℝ))
        ((k : ℝ) * Real.log (t / (k : ℝ) ^ ((3 : ℝ) / 2)) - 9 * (k : ℝ)) ≤
          diffEntropy g - diffEntropy f := by
  intro t
  let m := n / k
  have hm_pos : 1 ≤ m := Nat.div_pos hkn hk
  let m' := m - 1
  have hm'_eq : m' + 1 = m := by omega
  have hkm_le : k * m ≤ n := Nat.mul_div_le n k
  let r := n - k * m
  have hdim : r + (k * m' + k) = n := by
    have : k * m' + k = k * m := by
      calc k * m' + k = k * (m' + 1) := by ring
        _ = k * m := by rw [hm'_eq]
    omega
  have hn_le : (n : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by
    have hlt : n < k * (m + 1) := by
      have hdiv := Nat.div_add_mod n k
      have hmod := Nat.mod_lt n (by omega : 0 < k)
      calc n = k * m + n % k := hdiv.symm
        _ < k * m + k := Nat.add_lt_add_left hmod _
        _ = k * (m + 1) := by ring
    have hle : k * (m + 1) ≤ 2 * k * m := by nlinarith
    exact_mod_cast (le_of_lt hlt).trans hle
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hk.trans hkn)
  have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hk32_pos : 0 < (k : ℝ) ^ ((3 : ℝ) / 2) := by rw [k32_eq_mul_sqrt]; positivity
  set w_eff : ℝ := min w (Real.sqrt (k : ℝ))
  have hw_eff_le_w : w_eff ≤ w := min_le_left _ _
  have hw_eff_le_sqk : w_eff ≤ Real.sqrt (k : ℝ) := min_le_right _ _
  have hw_eff_nn : 0 ≤ w_eff := le_min hw hsqk_pos.le
  have hw_eff_pos : 0 < w_eff := by
    by_contra h0; push Not at h0
    have heq : w_eff = 0 := le_antisymm h0 hw_eff_nn
    change 4000 * ((k : ℝ) ^ ((3 : ℝ) / 2)) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) * w_eff at ht
    rw [heq, mul_zero] at ht; linarith
  set a' : ℝ := w_eff / (36 * Real.sqrt (k : ℝ))
  have ha' : 0 < a' := by positivity
  have ha'_le : a' ≤ 1 / 36 := by
    dsimp only [a']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨v_perp, σ0_sq, hv_perp, hσ0_ge, hσ0_le, hf₀, hg₀, hf₀_e, hg₀_e, hf₀_m, hg₀_m,
    hcov_f, hcov_g, hdH₀, π₀, hπ₀, hπ₀_ae⟩ := kblock_conv_witness (m' := m') hk ha'
  have hσ0_pos : 0 < σ0_sq := by linarith
  set σ1_sq : ℝ := σ0_sq + a' ^ 2 / 3
  have hσ1_pos : 0 < σ1_sq := by positivity
  set s_perp := Real.sqrt v_perp
  set σ0 := Real.sqrt σ0_sq
  set σ1 := Real.sqrt σ1_sq
  have hs_perp_pos : 0 < s_perp := Real.sqrt_pos.mpr hv_perp
  have hσ0_sqrt_pos : 0 < σ0 := Real.sqrt_pos.mpr hσ0_pos
  have hσ1_sqrt_pos : 0 < σ1 := Real.sqrt_pos.mpr hσ1_pos
  have hσ0_le_σ1 : σ0 ≤ σ1 := Real.sqrt_le_sqrt (by dsimp [σ1_sq]; linarith [sq_nonneg a'])
  have hσ0_ge_quarter : (1 : ℝ) / 4 ≤ σ0 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hσ1_sub_σ0 : σ1 - σ0 ≤ a' := by
    have hsq : σ1_sq ≤ (σ0 + a') ^ 2 := by
      dsimp only [σ1_sq]
      have h0 : σ0 ^ 2 = σ0_sq := Real.sq_sqrt hσ0_pos.le
      nlinarith
    have h1 : σ1 ≤ σ0 + a' := by
      calc σ1 = Real.sqrt σ1_sq := rfl
        _ ≤ Real.sqrt ((σ0 + a') ^ 2) := Real.sqrt_le_sqrt hsq
        _ = σ0 + a' := Real.sqrt_sq (by linarith)
    linarith
  have hlog_ratio_le : Real.log (σ1 / σ0) ≤ 1 := by
    have hdiv_le : σ1 / σ0 ≤ 2 := by
      rw [div_le_iff₀ hσ0_sqrt_pos]
      have hsq : σ1_sq ≤ (2 * σ0) ^ 2 := by
        dsimp only [σ1_sq]
        have h0 : σ0 ^ 2 = σ0_sq := Real.sq_sqrt hσ0_pos.le
        nlinarith
      calc σ1 = Real.sqrt σ1_sq := rfl
        _ ≤ Real.sqrt ((2 * σ0) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * σ0 := Real.sqrt_sq (by positivity)
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    calc Real.log (σ1 / σ0) ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (div_pos hσ1_sqrt_pos hσ0_sqrt_pos) (hdiv_le.trans h2_le)
      _ = 1 := Real.log_exp 1
  let Lf := whitenBlocksEquiv k m' hs_perp_pos hσ0_sqrt_pos
  let Lg := whitenBlocksEquiv k m' hs_perp_pos hσ1_sqrt_pos
  let f_blk := LogConcaveEntropy278.Affine.transform Lf 0
    (prodBlock k m' (unifBlock0 m') ∘ (blocksEquiv k m').symm)
  let g_blk := LogConcaveEntropy278.Affine.transform Lg 0
    (prodBlock k m' (convBlock0 m' a') ∘ (blocksEquiv k m').symm)
  have hf_blk : IsotropicLogConcave f_blk := whitenBlocks_isotropic hf₀ hf₀_m hv_perp hσ0_pos hcov_f
  have hg_blk : IsotropicLogConcave g_blk := whitenBlocks_isotropic hg₀ hg₀_m hv_perp hσ1_pos hcov_g
  have hf_blk_e : IsEvenDensity f_blk := even_transform_linear Lf hf₀_e
  have hg_blk_e : IsEvenDensity g_blk := even_transform_linear Lg hg₀_e
  have hdH_blk : diffEntropy g_blk - diffEntropy f_blk ≥
      (k : ℝ) * (Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) - 1) := by
    rw [whitenBlocks_diffEntropy hg₀ hs_perp_pos hσ1_sqrt_pos,
      whitenBlocks_diffEntropy hf₀ hs_perp_pos hσ0_sqrt_pos]
    have hsub : Real.log σ1 - Real.log σ0 = Real.log (σ1 / σ0) :=
      (Real.log_div hσ1_sqrt_pos.ne' hσ0_sqrt_pos.ne').symm
    nlinarith
  -- Push coupling `π₀` through `(Lf, Lg)`!
  have : IsProbabilityMeasure π₀ := hπ₀.prob
  let Φ_L : Vec (k * m' + k) × Vec (k * m' + k) → Vec (k * m' + k) × Vec (k * m' + k) :=
    fun z => (Lf z.1, Lg z.2)
  have hLf_cont : Continuous (Lf : Vec (k * m' + k) → Vec (k * m' + k)) :=
    Lf.toContinuousLinearEquiv.continuous
  have hLg_cont : Continuous (Lg : Vec (k * m' + k) → Vec (k * m' + k)) :=
    Lg.toContinuousLinearEquiv.continuous
  have hΦ_L_cont : Continuous Φ_L :=
    (hLf_cont.comp continuous_fst).prodMk (hLg_cont.comp continuous_snd)
  let π_blk := π₀.map Φ_L
  have hπ_blk_prob : IsProbabilityMeasure π_blk := isProb_map hΦ_L_cont.measurable.aemeasurable
  have hπ_blk : IsCoupling π_blk f_blk (LogConcaveEntropy278.densityMeasure volume g_blk) := by
    refine ⟨hπ_blk_prob, ?_, ?_⟩
    · rw [Measure.map_map continuous_fst.measurable hΦ_L_cont.measurable]
      have hLf0 : Measurable (fun x : Vec (k * m' + k) => Lf x + 0) :=
        (hLf_cont.add continuous_const).measurable
      have hcomp : Prod.fst ∘ Φ_L = (fun x => Lf x + 0) ∘ Prod.fst := by funext z; simp [Φ_L]
      rw [hcomp, ← Measure.map_map hLf0 continuous_fst.measurable, hπ₀.fst]
      exact LogConcaveEntropy278.Affine.map_withDensity Lf 0 hf₀.law
    · rw [Measure.map_map continuous_snd.measurable hΦ_L_cont.measurable]
      have hLg0 : Measurable (fun x : Vec (k * m' + k) => Lg x + 0) :=
        (hLg_cont.add continuous_const).measurable
      have hcomp : Prod.snd ∘ Φ_L = (fun x => Lg x + 0) ∘ Prod.snd := by funext z; simp [Φ_L]
      rw [hcomp, ← Measure.map_map hLg0 continuous_snd.measurable, hπ₀.snd]
      exact LogConcaveEntropy278.Affine.map_withDensity Lg 0 hg₀.law
  have hrange_blk : ∀ᵐ u ∂π_blk, InRange (diagLastProj (k * m') k) (u.2 - u.1) := by
    dsimp only [π_blk]
    have hrm : MeasurableSet {u : Vec (k * m' + k) × Vec (k * m' + k) |
        InRange (diagLastProj (k * m') k) (u.2 - u.1)} :=
      (isClosed_eq ((diagLastProj (k * m') k).mulVecLin.continuous_of_finiteDimensional.comp
        (continuous_snd.sub continuous_fst)) (continuous_snd.sub continuous_fst)).measurableSet
    rw [ae_map_iff hΦ_L_cont.measurable.aemeasurable hrm]
    filter_upwards [hπ₀_ae] with u ⟨hr, _, _⟩
    rw [inRange_diagLastProj_iff] at hr ⊢
    intro a
    change Lg u.2 (Fin.castAdd k a) - Lf u.1 (Fin.castAdd k a) = 0
    have hlt : (Fin.castAdd k a).val < k * m' := by simp
    simp only [Lf, Lg, whitenBlocksEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      hlt, ↓reduceIte, ← mul_sub]
    have ha0 : u.2 (Fin.castAdd k a) - u.1 (Fin.castAdd k a) = 0 := hr a
    rw [ha0, mul_zero]
  have hdisp_blk : lpDispNorm p π_blk (fun u => u.2 - u.1) ≤ ENNReal.ofReal w := by
    have hmeas_n : AEStronglyMeasurable
        (fun u : Vec (k * m' + k) × Vec (k * m' + k) => euclidNorm (u.2 - u.1)) π_blk :=
      (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
    refine (lpDispNorm_le_of_ae_le hp hw_eff_nn hmeas_n ?_).trans
      (ENNReal.ofReal_le_ofReal hw_eff_le_w)
    dsimp only [π_blk]
    have hdm : MeasurableSet {u : Vec (k * m' + k) × Vec (k * m' + k) | euclidNorm (u.2 - u.1) ≤ w_eff} :=
      (isClosed_le (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)) continuous_const).measurableSet
    rw [ae_map_iff hΦ_L_cont.measurable.aemeasurable hdm]
    filter_upwards [hπ₀_ae] with u ⟨hr, hbd, hdiff⟩
    rw [inRange_diagLastProj_iff] at hr
    change euclidNorm (Lg u.2 - Lf u.1) ≤ w_eff
    have hsq_le : euclidNormSq (Lg u.2 - Lf u.1) ≤ w_eff ^ 2 := by
      unfold euclidNormSq
      rw [Fin.sum_univ_add]
      have h1 : (∑ a : Fin (k * m'), (Lg u.2 - Lf u.1) (Fin.castAdd k a) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hlt : (Fin.castAdd k a).val < k * m' := by simp
        simp only [Pi.sub_apply, Lf, Lg, whitenBlocksEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, hlt, ↓reduceIte, ← mul_sub]
        have ha0 : u.2 (Fin.castAdd k a) - u.1 (Fin.castAdd k a) = 0 := hr a
        rw [ha0, mul_zero, zero_pow (by norm_num)]
      have h2 : (∑ i : Fin k, (Lg u.2 - Lf u.1) (Fin.natAdd (k * m') i) ^ 2) ≤ w_eff ^ 2 := by
        have hterm : ∀ i : Fin k, (Lg u.2 - Lf u.1) (Fin.natAdd (k * m') i) ^ 2 ≤ (36 * a') ^ 2 := by
          intro i
          have hnlt : ¬ (Fin.natAdd (k * m') i).val < k * m' := by simp
          simp only [Pi.sub_apply, Lf, Lg, whitenBlocksEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, hnlt, ↓reduceIte]
          set z1 := u.1 (Fin.natAdd (k * m') i)
          set z2 := u.2 (Fin.natAdd (k * m') i)
          have hsplit : σ1⁻¹ * z2 - σ0⁻¹ * z1 = σ1⁻¹ * (z2 - z1) - (σ0⁻¹ - σ1⁻¹) * z1 := by ring
          have hinv1 : σ1⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ hσ1_sqrt_pos (by norm_num)]; linarith
          have hinv_diff_nn : 0 ≤ σ0⁻¹ - σ1⁻¹ := by
            rw [sub_nonneg]; exact inv_anti₀ hσ0_sqrt_pos hσ0_le_σ1
          have hinv_diff_le : σ0⁻¹ - σ1⁻¹ ≤ 8 * a' := by
            have hprod_ge : (1 : ℝ) / 8 ≤ σ0 * σ1 := by
              calc (1 : ℝ) / 8 ≤ σ0_sq := hσ0_ge
                _ = σ0 * σ0 := (Real.mul_self_sqrt hσ0_pos.le).symm
                _ ≤ σ0 * σ1 := mul_le_mul_of_nonneg_left hσ0_le_σ1 hσ0_sqrt_pos.le
            have hfrac : σ0⁻¹ - σ1⁻¹ = (σ1 - σ0) / (σ0 * σ1) := by
              field_simp [hσ0_sqrt_pos.ne', hσ1_sqrt_pos.ne']
            rw [hfrac, div_le_iff₀ (by positivity)]
            nlinarith
          have habs : |σ1⁻¹ * z2 - σ0⁻¹ * z1| ≤ 36 * a' := by
            rw [hsplit]
            calc |σ1⁻¹ * (z2 - z1) - (σ0⁻¹ - σ1⁻¹) * z1|
                ≤ |σ1⁻¹ * (z2 - z1)| + |(σ0⁻¹ - σ1⁻¹) * z1| := abs_sub _ _
              _ = σ1⁻¹ * |z2 - z1| + (σ0⁻¹ - σ1⁻¹) * |z1| := by
                  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hσ1_sqrt_pos),
                    abs_of_nonneg hinv_diff_nn]
              _ ≤ 4 * a' + (8 * a') * 4 := by
                  have hA := mul_le_mul hinv1 (hdiff i) (abs_nonneg _) (by norm_num)
                  have hB := mul_le_mul hinv_diff_le (hbd i) (abs_nonneg _) (by positivity)
                  linarith
              _ = 36 * a' := by ring
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc (∑ i : Fin k, (Lg u.2 - Lf u.1) (Fin.natAdd (k * m') i) ^ 2)
            ≤ ∑ _i : Fin k, (36 * a') ^ 2 := Finset.sum_le_sum fun i _ => hterm i
          _ = (k : ℝ) * (36 * a') ^ 2 := by simp
          _ = w_eff ^ 2 := by
              dsimp only [a']
              rw [show 36 * (w_eff / (36 * Real.sqrt (k : ℝ))) = w_eff / Real.sqrt (k : ℝ) by
                field_simp [hsqk_pos.ne']]
              rw [div_pow, Real.sq_sqrt hk_pos.le]
              field_simp [hk_pos.ne']
      rw [h1, zero_add]; exact h2
    calc euclidNorm (Lg u.2 - Lf u.1)
        = Real.sqrt (euclidNormSq (Lg u.2 - Lf u.1)) := rfl
      _ ≤ Real.sqrt (w_eff ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = w_eff := Real.sqrt_sq hw_eff_nn
  obtain ⟨f, g, π, hf, hfe, hg, hge, hπ, hrange, hdisp, hdH_eq⟩ :=
    embed_blocks_to_subspace_isotropic hdim hPF hf_blk hf_blk_e hg_blk hg_blk_e hπ_blk hrange_blk hdisp_blk
  refine ⟨f, g, π, hf, hfe, hg, hge, hπ, hrange, hdisp, ?_⟩
  rw [hdH_eq]
  set ratio : ℝ := t / (k : ℝ) ^ ((3 : ℝ) / 2)
  have hratio_ge : 4000 ≤ ratio := (le_div_iff₀ hk32_pos).mpr ht
  have harg_ge : ratio / 288 ≤ a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4 := by
    rw [hm'_eq]
    have hsqm_ge : Real.sqrt ((n : ℝ) / (2 * (k : ℝ))) ≤ Real.sqrt (m : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcalc : ratio / 288 ≤ a' * Real.sqrt ((n : ℝ) / (2 * (k : ℝ))) / 4 := by
      dsimp only [ratio, t, a', w_eff]
      rw [k32_eq_mul_sqrt, Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2_le : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hnum_pos : 0 < Real.sqrt (n : ℝ) * min w (Real.sqrt (k : ℝ)) :=
        mul_pos (Real.sqrt_pos.mpr hn_pos) hw_eff_pos
      have hlhs : Real.sqrt (n : ℝ) * Real.sqrt (k : ℝ) * min w (Real.sqrt (k : ℝ)) /
          ((k : ℝ) * Real.sqrt (k : ℝ)) / 288 =
          (Real.sqrt (n : ℝ) * min w (Real.sqrt (k : ℝ))) / (288 * (k : ℝ)) := by
        field_simp [hk_pos.ne', hsqk_pos.ne']
      have hrhs : min w (Real.sqrt (k : ℝ)) / (36 * Real.sqrt (k : ℝ)) *
          (Real.sqrt (n : ℝ) / (Real.sqrt 2 * Real.sqrt (k : ℝ))) / 4 =
          (Real.sqrt (n : ℝ) * min w (Real.sqrt (k : ℝ))) / (144 * Real.sqrt 2 * (k : ℝ)) := by
        field_simp [hsqk_pos.ne', hsq2_pos.ne', hk_pos.ne']
        rw [show Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) from Real.sq_sqrt hk_pos.le]
        ring
      rw [hlhs, hrhs]
      refine div_le_div_of_nonneg_left hnum_pos.le (by positivity) ?_
      nlinarith
    exact hcalc.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqm_ge ha'.le) (by norm_num))
  have hlog_ge : Real.log ratio - 6 ≤ Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) := by
    calc Real.log ratio - 6
        ≤ Real.log ratio - Real.log 288 := by linarith [log_288_le_6]
      _ = Real.log (ratio / 288) := (Real.log_div (by linarith) (by norm_num)).symm
      _ ≤ Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) :=
          Real.log_le_log (by linarith) harg_ge
  have hlog_ratio_ge : (8 : ℝ) ≤ Real.log ratio :=
    eight_le_log_4000.trans (Real.log_le_log (by norm_num) hratio_ge)
  rw [max_le_iff]
  constructor
  · have h1 : (1 / 2 : ℝ) ≤ Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) - 1 := by linarith
    have h2 : (1 / 2 : ℝ) * (k : ℝ) ≤
        (k : ℝ) * (Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) - 1) := by
      rw [mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left h1 hk_pos.le
    exact h2.trans hdH_blk
  · have h1 : Real.log ratio - 9 ≤ Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) - 1 := by linarith
    have h2 : (k : ℝ) * Real.log ratio - 9 * (k : ℝ) ≤
        (k : ℝ) * (Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) - 1) := by
      calc (k : ℝ) * Real.log ratio - 9 * (k : ℝ)
          = (k : ℝ) * (Real.log ratio - 9) := by ring
        _ ≤ (k : ℝ) * (Real.log (a' * Real.sqrt ((m' + 1 : ℕ) : ℝ) / 4) - 1) :=
            mul_le_mul_of_nonneg_left h1 hk_pos.le
    exact h2.trans hdH_blk

end ProjectionLoss.SubspaceRank

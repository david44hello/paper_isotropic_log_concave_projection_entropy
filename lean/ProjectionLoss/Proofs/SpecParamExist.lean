-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

/-!
# Existence and Uniqueness of Spectral Parameters `(s, L)` (§§7, 9)

Proves existence and uniqueness of the spectral parameters `(s, L)` defined in:
- `(7.1)` (`IsNoiseSpecParam`) for every `Γ ⪰ 0`,
- `(9.1)` (`IsDispSpecParam`) for every `Σ ⪰ 0`, and
- its truncated version (`IsDispSpecParamTrunc`) for every `Σ ⪰ 0`.
-/

/-- If `A ⪰ 0` and `A ≠ 0`, then at least one eigenvalue of `A` is strictly positive. -/
private theorem exists_pos_eigenvalue_of_posSemidef_ne_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hne : A ≠ 0) :
    ∃ i : Fin n, 0 < hA.isHermitian.eigenvalues i := by
  by_contra hall
  push Not at hall
  have hzero : ∀ i : Fin n, hA.isHermitian.eigenvalues i = 0 := fun i =>
    le_antisymm (hall i) (hA.eigenvalues_nonneg i)
  have hspec := hA.isHermitian.spectral_theorem
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) =
      (0 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij, hzero]
  rw [hdiag, map_zero] at hspec
  exact hne hspec

/-- Generic IVT existence and uniqueness for `s = ∑_i ψ(n * a_i / s)` on `(0, ∞)`. -/
private theorem existsUnique_spec_root {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → ℝ) (ha_nn : ∀ i, 0 ≤ a i) (ha_pos : ∃ i, 0 < a i)
    (ψ : ℝ → ℝ) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hψ_le1 : ∀ q ≥ 0, ψ q ≤ 1) (hψ_nn : ∀ q ≥ 0, 0 ≤ ψ q)
    (hψ_ge_half : ∃ q₀ : ℝ, 0 < q₀ ∧ (1 / 2 : ℝ) ≤ ψ q₀) :
    ∃! s : ℝ, 0 < s ∧ s = ∑ i : Fin n, ψ ((n : ℝ) * a i / s) := by
  obtain ⟨i₀, hi₀⟩ := ha_pos
  obtain ⟨q₀, hq₀, hψq₀⟩ := hψ_ge_half
  let φ : ℝ → ℝ := fun s => ∑ i : Fin n, ψ ((n : ℝ) * a i / s)
  let g : ℝ → ℝ := fun s => s - φ s
  have hφ_anti : AntitoneOn φ (Set.Ioi 0) := by
    intro s₁ hs₁ s₂ hs₂ h12
    refine Finset.sum_le_sum fun i _ => ?_
    have hq2 : 0 ≤ (n : ℝ) * a i / s₂ := by
      have := ha_nn i; have := Set.mem_Ioi.mp hs₂; positivity
    have hq1 : 0 ≤ (n : ℝ) * a i / s₁ := by
      have := ha_nn i; have := Set.mem_Ioi.mp hs₁; positivity
    have hdiv : (n : ℝ) * a i / s₂ ≤ (n : ℝ) * a i / s₁ :=
      div_le_div_of_nonneg_left (by have := ha_nn i; positivity) (Set.mem_Ioi.mp hs₁) h12
    exact hψ_mono hq2 hq1 hdiv
  have hg_strict : StrictMonoOn g (Set.Ioi 0) := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hφ := hφ_anti hs₁ hs₂ h12.le
    dsimp only [g]; linarith
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) := by
    have hterm : ∀ i : Fin n, ContinuousOn (fun s : ℝ => ψ ((n : ℝ) * a i / s)) (Set.Ioi 0) := fun i => by
      have hdiv_cont : ContinuousOn (fun s : ℝ => (n : ℝ) * a i / s) (Set.Ioi 0) :=
        continuousOn_const.div continuousOn_id fun s hs => (Set.mem_Ioi.mp hs).ne'
      refine hψ_cont.comp hdiv_cont fun s hs => ?_
      have := ha_nn i; have := Set.mem_Ioi.mp hs
      exact Set.mem_Ici.mpr (by positivity)
    change ContinuousOn (fun s => ∑ i ∈ Finset.univ, ψ ((n : ℝ) * a i / s)) (Set.Ioi 0)
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi 0))
    | insert x s hx ih =>
      have : (fun r => ∑ i ∈ insert x s, ψ ((n : ℝ) * a i / r)) =
          fun r => ψ ((n : ℝ) * a x / r) + ∑ i ∈ s, ψ ((n : ℝ) * a i / r) := by
        funext r; exact Finset.sum_insert hx
      rw [this]
      exact (hterm x).add ih
  have hg_cont : ContinuousOn g (Set.Ioi 0) := continuousOn_id.sub hφ_cont
  -- Find `s_lo > 0` with `g s_lo ≤ 0` and `s_hi ≥ s_lo` with `0 ≤ g s_hi`:
  set s_lo : ℝ := min (1 / 4 : ℝ) ((n : ℝ) * a i₀ / q₀)
  have hs_lo_pos : 0 < s_lo := lt_min (by norm_num) (by positivity)
  have hs_lo_le : s_lo ≤ (n : ℝ) + 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle1 : s_lo ≤ 1 / 4 := min_le_left _ _
    linarith
  have hg_lo : g s_lo ≤ 0 := by
    have hq_ge : q₀ ≤ (n : ℝ) * a i₀ / s_lo := by
      rw [le_div_iff₀ hs_lo_pos]
      have h1 : s_lo ≤ (n : ℝ) * a i₀ / q₀ := min_le_right _ _
      have := mul_le_mul_of_nonneg_left h1 hq₀.le
      rwa [mul_div_cancel₀ _ hq₀.ne'] at this
    have hψ_i₀ : (1 / 2 : ℝ) ≤ ψ ((n : ℝ) * a i₀ / s_lo) :=
      hψq₀.trans (hψ_mono (Set.mem_Ici.mpr hq₀.le)
        (Set.mem_Ici.mpr (hq₀.le.trans hq_ge)) hq_ge)
    have hφ_ge : (1 / 2 : ℝ) ≤ φ s_lo := by
      calc (1 / 2 : ℝ) ≤ ψ ((n : ℝ) * a i₀ / s_lo) := hψ_i₀
        _ ≤ ∑ i : Fin n, ψ ((n : ℝ) * a i / s_lo) :=
            Finset.single_le_sum (f := fun i => ψ ((n : ℝ) * a i / s_lo))
              (fun i _ => hψ_nn _ (by have := ha_nn i; positivity))
              (Finset.mem_univ i₀)
    have hslo_le : s_lo ≤ 1 / 4 := min_le_left _ _
    dsimp only [g]; linarith
  set s_hi : ℝ := (n : ℝ) + 1
  have hg_hi : 0 ≤ g s_hi := by
    have hφ_le : φ s_hi ≤ (n : ℝ) := by
      calc φ s_hi ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => hψ_le1 _ (by have := ha_nn i; positivity)
        _ = (n : ℝ) := by simp
    dsimp only [g, s_hi]; linarith
  have hsub : Set.Icc s_lo s_hi ⊆ Set.Ioi 0 := fun s hs => hs_lo_pos.trans_le hs.1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g s_lo) (g s_hi) := ⟨hg_lo, hg_hi⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hs_lo_le (hg_cont.mono hsub) h0_mem
  have hs_pos : 0 < s := hsub hs_mem
  refine ⟨s, ⟨hs_pos, sub_eq_zero.mp hs_eq⟩, ?_⟩
  rintro s' ⟨hs'_pos, hs'_eq⟩
  have hg' : g s' = 0 := sub_eq_zero.mpr hs'_eq
  rcases lt_trichotomy s' s with hlt | rfl | hgt
  · exact absurd (hg_strict hs'_pos hs_pos hlt) (by rw [hg', hs_eq]; exact lt_irrefl 0)
  · rfl
  · exact absurd (hg_strict hs_pos hs'_pos hgt) (by rw [hg', hs_eq]; exact lt_irrefl 0)

/-- **Existence and uniqueness of `(7.1)` noise spectral parameters** (`IsNoiseSpecParam`). -/
theorem existsUnique_noiseSpecParam {n : ℕ} (hn : 1 ≤ n)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (hΓ : Γ.PosSemidef) :
    ∃! p : ℝ × ℝ, IsNoiseSpecParam Γ hΓ p.1 p.2 := by
  by_cases h0 : Γ = 0
  · refine ⟨(0, 0), ?_, ?_⟩
    · simp [IsNoiseSpecParam, h0]
    · rintro ⟨s, L⟩ hp
      simp only [IsNoiseSpecParam, h0, ↓reduceIte] at hp
      exact Prod.ext hp.1 hp.2
  · have ha_pos := exists_pos_eigenvalue_of_posSemidef_ne_zero hΓ h0
    let ψ : ℝ → ℝ := fun q => q / (1 + q)
    have hroot := existsUnique_spec_root hn hΓ.isHermitian.eigenvalues
      (fun i => hΓ.eigenvalues_nonneg i) ha_pos ψ
      (continuousOn_id.div (continuousOn_const.add continuousOn_id) fun q hq => by
        have := Set.mem_Ici.mp hq; linarith)
      (by
        intro q₁ hq₁ q₂ hq₂ h12
        have h1 : 0 ≤ q₁ := hq₁
        have h2 : 0 ≤ q₂ := hq₂
        dsimp only [ψ]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith)
      (fun q hq => (div_le_one (by linarith)).mpr (by linarith))
      (fun q hq => div_nonneg hq (by linarith))
      ⟨1, zero_lt_one, by dsimp [ψ]; norm_num⟩
    obtain ⟨s, ⟨hs_pos, hs_eq⟩, hs_uniq⟩ := hroot
    let L : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n,
      Real.log (1 + (n : ℝ) * hΓ.isHermitian.eigenvalues i / s)
    refine ⟨(s, L), ?_, ?_⟩
    · simp only [IsNoiseSpecParam, h0, ↓reduceIte]
      exact ⟨hs_pos, hs_eq, rfl⟩
    · rintro ⟨s', L'⟩ hp
      simp only [IsNoiseSpecParam, h0, ↓reduceIte] at hp
      have hs' : s' = s := hs_uniq s' ⟨hp.1, hp.2.1⟩
      subst hs'
      exact Prod.ext rfl hp.2.2

/-- **Existence and uniqueness of `(9.1)` displacement spectral parameters** (`IsDispSpecParam`). -/
theorem existsUnique_dispSpecParam {n : ℕ} (hn : 1 ≤ n)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) :
    ∃! p : ℝ × ℝ, IsDispSpecParam S hS p.1 p.2 := by
  by_cases h0 : S = 0
  · refine ⟨(0, 0), ?_, ?_⟩
    · simp [IsDispSpecParam, h0]
    · rintro ⟨s, L⟩ hp
      simp only [IsDispSpecParam, h0, ↓reduceIte] at hp
      exact Prod.ext hp.1 hp.2
  · have ha_pos := exists_pos_eigenvalue_of_posSemidef_ne_zero hS h0
    let ψ : ℝ → ℝ := fun q => min 1 (Real.sqrt q)
    have hroot := existsUnique_spec_root hn hS.isHermitian.eigenvalues
      (fun i => hS.eigenvalues_nonneg i) ha_pos ψ
      (continuous_const.min Real.continuous_sqrt).continuousOn
      (fun q₁ _ q₂ _ h12 => min_le_min_left 1 (Real.sqrt_le_sqrt h12))
      (fun _ _ => min_le_left _ _)
      (fun _ _ => le_min zero_le_one (Real.sqrt_nonneg _))
      ⟨1, zero_lt_one, by dsimp [ψ]; norm_num⟩
    obtain ⟨s, ⟨hs_pos, hs_eq⟩, hs_uniq⟩ := hroot
    let L : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n,
      Real.log (1 + (n : ℝ) * hS.isHermitian.eigenvalues i / s)
    refine ⟨(s, L), ?_, ?_⟩
    · simp only [IsDispSpecParam, h0, ↓reduceIte]
      exact ⟨hs_pos, hs_eq, rfl⟩
    · rintro ⟨s', L'⟩ hp
      simp only [IsDispSpecParam, h0, ↓reduceIte] at hp
      have hs' : s' = s := hs_uniq s' ⟨hp.1, hp.2.1⟩
      subst hs'
      exact Prod.ext rfl hp.2.2

/-- **Existence and uniqueness of truncated `(9.1)` spectral parameters** (`IsDispSpecParamTrunc`). -/
theorem existsUnique_dispSpecParamTrunc {n : ℕ} (hn : 1 ≤ n)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) :
    ∃! p : ℝ × ℝ, IsDispSpecParamTrunc S hS p.1 p.2 := by
  by_cases h0 : S = 0
  · refine ⟨(0, 0), ?_, ?_⟩
    · simp [IsDispSpecParamTrunc, h0]
    · rintro ⟨s, L⟩ hp
      simp only [IsDispSpecParamTrunc, h0, ↓reduceIte] at hp
      exact Prod.ext hp.1 hp.2
  · obtain ⟨i₀, hi₀⟩ := exists_pos_eigenvalue_of_posSemidef_ne_zero hS h0
    have ha_pos : ∃ i, 0 < min (hS.isHermitian.eigenvalues i) 1 :=
      ⟨i₀, lt_min hi₀ zero_lt_one⟩
    let ψ : ℝ → ℝ := fun q => min 1 (Real.sqrt q)
    have hroot := existsUnique_spec_root hn (fun i => min (hS.isHermitian.eigenvalues i) 1)
      (fun i => le_min (hS.eigenvalues_nonneg i) zero_le_one) ha_pos ψ
      (continuous_const.min Real.continuous_sqrt).continuousOn
      (fun q₁ _ q₂ _ h12 => min_le_min_left 1 (Real.sqrt_le_sqrt h12))
      (fun _ _ => min_le_left _ _)
      (fun _ _ => le_min zero_le_one (Real.sqrt_nonneg _))
      ⟨1, zero_lt_one, by dsimp [ψ]; norm_num⟩
    obtain ⟨s, ⟨hs_pos, hs_eq⟩, hs_uniq⟩ := hroot
    let L : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n,
      Real.log (1 + (n : ℝ) * min (hS.isHermitian.eigenvalues i) 1 / s)
    refine ⟨(s, L), ?_, ?_⟩
    · simp only [IsDispSpecParamTrunc, h0, ↓reduceIte]
      exact ⟨hs_pos, hs_eq, rfl⟩
    · rintro ⟨s', L'⟩ hp
      simp only [IsDispSpecParamTrunc, h0, ↓reduceIte] at hp
      have hs' : s' = s := hs_uniq s' ⟨hp.1, hp.2.1⟩
      subst hs'
      exact Prod.ext rfl hp.2.2

end ProjectionLoss

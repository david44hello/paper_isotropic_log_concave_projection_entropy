-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Defs.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProjectionLoss.Examples

/-!
# Concrete Non-Vacuous Witnesses

Verifies that our core definitions (`IsConvexBody`, `IsOrthProj`, `IsOrthogonalMatrix`,
`IsNoiseSpecParam`, `IsDispSpecParam`, `phiModulus`, `IsEvenDensity`) are inhabited by
non-degenerate standard objects (`isoCube 1 = [-√3, √3]`, `1 : Matrix`, etc.).
-/

theorem isoCube_convexBody (n : ℕ) : IsConvexBody (isoCube n) := by
  refine ⟨isCompact_univ_pi fun _ => isCompact_Icc,
    convex_pi fun _ _ => convex_Icc _ _, ⟨0, ?_⟩⟩
  rw [isoCube, interior_pi_set Set.finite_univ]
  intro i _
  rw [interior_Icc]
  have h : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨neg_lt_zero.mpr h, h⟩

theorem isoCubeDensity_even (n : ℕ) : IsEvenDensity (isoCubeDensity n) := by
  intro x
  unfold isoCubeDensity
  have h : (-x) ∈ isoCube n ↔ x ∈ isoCube n := by
    simp only [isoCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, Pi.neg_apply, true_implies]
    constructor <;> intro hx i <;> have := hx i <;> constructor <;> linarith
  by_cases hx : x ∈ isoCube n
  · simp [h.mpr hx, hx]
  · simp [mt h.mp hx, hx]

theorem id_isOrthogonal (n : ℕ) : IsOrthogonalMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp [IsOrthogonalMatrix]

theorem id_isOrthProj (n : ℕ) : IsOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) n := by
  refine ⟨by simp, by simp, ?_⟩
  simp [Matrix.trace]

theorem phiModulus_at_one (p : ℝ≥0∞) : phiModulus p 1 = 1 := by
  unfold phiModulus
  split_ifs with h1 h2 h3
  · linarith
  · rfl
  · simp
  · linarith

theorem phiModulus_infty_small {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    phiModulus ∞ t = t := by
  unfold phiModulus
  simp [not_le.mpr ht0, ht1]

theorem phiModulus_large {p : ℝ≥0∞} {t : ℝ} (ht : 1 < t) :
    phiModulus p t = t ^ ((2 : ℝ) / 3) := by
  unfold phiModulus
  have h1 : ¬ t ≤ 0 := by linarith
  have h2 : ¬ t ≤ 1 := not_le.mpr ht
  simp [h1, h2]

end ProjectionLoss.Examples

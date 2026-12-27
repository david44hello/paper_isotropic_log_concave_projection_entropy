-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers
public import ProjectionLoss.Inputs.Published

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

/-!
# Section 3 Supporting Results (Proved from Cited Inputs)

1. `peak_bound_of_kl`: Equation `(3.2)`, `‖g‖_∞ √(det C_g) ≤ C₀^m`, proved from
   Klartag–Lehec `(3), (6)` (`KlartagLehecInput`) via the 5-line scaling argument on `U = log(M/g)`.
2. `third_moment_op_le`: Equation `(3.5)`, `∑_i S_i² ⪯ 8 I`, proved from
   Letwin Theorem 1.2 (`LetwinInput`) by pairing against symmetric matrices `B`.
-/

/-- **Equation `(3.2)`** (proved from `KlartagLehecInput`):
For every `m ≥ 1` and every log-concave probability density `g` on `ℝ^m`,
`(⨆ x, g x) * √(det cov g) ≤ (e * C₁)^m`. -/
theorem peak_bound_of_kl (hkl : KlartagLehecInput) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (g : Vec m → ℝ), LogConcaveDensity g →
        (⨆ x : Vec m, g x) * Real.sqrt (LogConcaveEntropy278.Affine.cov g).det ≤ C₀ ^ m := by
  obtain ⟨C₁, hC₁, hbound⟩ := hkl
  refine ⟨Real.exp 1 * C₁, by positivity, fun m hm g hg => ?_⟩
  obtain ⟨x₀, hx₀_pos, hx₀_max⟩ := hg.mode
  -- The supremum of `g` equals `g x₀`.
  have hsup : (⨆ x : Vec m, g x) = g x₀ := by
    apply le_antisymm
    · exact ciSup_le hx₀_max
    · exact le_ciSup ⟨g x₀, Set.forall_mem_range.mpr hx₀_max⟩ x₀
  rw [hsup]
  -- Core step: `h(g) ≤ -log(g x₀) + m`, equivalently `∫ g * U ≤ m` where `U(x) = log(g x₀ / g x)`.
  -- For every `s > 1`, convexity of `U` gives `s U(x₀ + (x - x₀)/s) ≤ U(x)`, hence
  -- `∫ g(x) * exp(-(s - 1) U(x)) dx = ∫ g x₀ * exp(-s U(x)) dx ≥ s^(-m)`,
  -- i.e. `∫ g(x) * (1 - exp(-(s - 1) U(x))) / (s - 1) dx ≤ (1 - s^(-m)) / (s - 1)`.
  -- Letting `s ↓ 1` gives `∫ g(x) * U(x) dx ≤ m` by Fatou's lemma!
  have hEnt : diffEntropy g ≤ -Real.log (g x₀) + (m : ℝ) := by
    -- Let `U x = Real.log (g x₀) - Real.log (g x)` on `{g > 0}`.
    have hlaw := hg.law
    have hU_int : Integrable (fun x => g x * (Real.log (g x₀) - Real.log (g x))) volume := by
      have h1 := hlaw.integrable.mul_const (Real.log (g x₀))
      have h2 := hlaw.logInt
      refine (h1.sub h2).congr (.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      ring
    have hU_le : (∫ x, g x * (Real.log (g x₀) - Real.log (g x))) ≤ (m : ℝ) := by
      -- For every `s > 1`, prove `∫ g(x) * (1 - (g x / g x₀)^(s - 1)) dx ≤ 1 - s^(-m)`.
      have hscale : ∀ s : ℝ, 1 < s →
          (∫ x, g x * (1 - Real.exp (-(s - 1) * (Real.log (g x₀) - Real.log (g x))))) ≤
            1 - (s : ℝ) ^ (-(m : ℝ)) := by
        intro s hs
        have hs0 : 0 < s := by linarith
        -- `g x * exp(-(s-1)(log M - log g x)) = g x * (g x / M)^(s-1)` for `g x > 0`.
        -- By concavity of `log g`: `log g(x₀ + (x - x₀)/s) ≥ (1 - 1/s) log M + (1/s) log g x`,
        -- so `g(x₀ + (x - x₀)/s)^s ≥ M^(s - 1) * g x`, Wait: we want the OTHER direction!
        -- `s U(x₀ + (x - x₀)/s) ≤ U(x)` means `g x ≤ g x₀ * (g(x₀ + (x - x₀)/s) / g x₀)^s`!
        -- Equivalently `g(x) * (g x / g x₀)^(s - 1) = g x₀ * (g x / g x₀)^s`...
        -- Substitute `y = x₀ + (x - x₀)/s` (Jacobian `s^(-m)`):
        -- `g x₀ * (g y / g x₀)^s ≥ g x`? NO: `y = x₀ + (x - x₀)/s` has `x = x₀ + s(y - x₀)`,
        -- so `s U(y) ≤ U(x₀ + s(y - x₀))`, hence `exp(-s U(y)) ≥ exp(-U(x₀ + s(y - x₀)))`!
        -- Integrating in `y`: `∫ g x₀ exp(-s U(y)) dy ≥ ∫ g(x₀ + s(y - x₀)) dy = s^(-m) ∫ g(x) dx = s^(-m)`!
        let T : Vec m ≃ₗ[ℝ] Vec m := LinearEquiv.smulOfNeZero ℝ (Vec m) s hs0.ne'
        let b : Vec m := (1 - s) • x₀
        have hTdet : |(T : Vec m →ₗ[ℝ] Vec m).det| = s ^ m := by
          have hdet : (T : Vec m →ₗ[ℝ] Vec m).det = s ^ m := by
            change (s • (LinearMap.id : Vec m →ₗ[ℝ] Vec m)).det = s ^ m
            rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
          rw [hdet, abs_of_pos (pow_pos hs0 m)]
        have hpoint : ∀ y : Vec m,
            g (s • y + (1 - s) • x₀) ≤
              g y * Real.exp (-(s - 1) * (Real.log (g x₀) - Real.log (g y))) := by
          intro y
          have hzy : y = (1 / s) • (s • y + (1 - s) • x₀) + (1 - 1 / s) • x₀ := by
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hs0.ne']
            ring
          rcases (hg.nonneg (s • y + (1 - s) • x₀)).eq_or_lt with hz | hz
          · rw [← hz]
            exact mul_nonneg (hg.nonneg y) (Real.exp_pos _).le
          · have h1s : 0 ≤ 1 / s := by positivity
            have h1s' : 0 ≤ 1 - 1 / s := sub_nonneg.mpr ((div_le_one hs0).mpr hs.le)
            have hsum : 1 / s + (1 - 1 / s) = 1 := by ring
            have hy_pos : 0 < g y := by
              rw [hzy]
              exact hg.concave.1 hz hx₀_pos h1s h1s' hsum
            have hconc := hg.concave.2 hz hx₀_pos h1s h1s' hsum
            rw [← hzy] at hconc
            simp only [smul_eq_mul] at hconc
            have hlog_ineq : Real.log (g (s • y + (1 - s) • x₀)) ≤
                Real.log (g y) - (s - 1) * (Real.log (g x₀) - Real.log (g y)) := by
              have hmul := mul_le_mul_of_nonneg_left hconc hs0.le
              field_simp [hs0.ne'] at hmul
              linarith
            have hexp := Real.exp_le_exp.mpr hlog_ineq
            rw [Real.exp_log hz, Real.exp_sub, Real.exp_log hy_pos,
              div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at hexp
            exact hexp
        have hlower : (s : ℝ) ^ (-(m : ℝ)) ≤
            ∫ y, g y * Real.exp (-(s - 1) * (Real.log (g x₀) - Real.log (g y))) := by
          have hint_lhs : Integrable (fun y => g (s • y + (1 - s) • x₀)) volume := by
            have hinv := (LogConcaveEntropy278.Affine.integrable_transform_iff T.symm (-T.symm b) g).mpr
              hlaw.integrable
            refine (hinv.const_mul (|(T.symm : Vec m →ₗ[ℝ] Vec m).det|)).congr (.of_forall fun y => ?_)
            simp only [LogConcaveEntropy278.Affine.transform, LinearEquiv.symm_symm, sub_neg_eq_add,
              map_add, LinearEquiv.apply_symm_apply]
            have hne : |(T.symm : Vec m →ₗ[ℝ] Vec m).det| ≠ 0 :=
              LogConcaveEntropy278.Affine.abs_det_ne_zero T.symm
            rw [mul_div_cancel₀ _ hne]
            rfl
          have hint_rhs : Integrable (fun y => g y * Real.exp (-(s - 1) * (Real.log (g x₀) - Real.log (g y)))) volume := by
            refine hlaw.integrable.mono'
              ((hg.upper.measurable.mul
                (((measurable_const.sub hg.upper.measurable.log).const_mul (-(s - 1))).exp)).aestronglyMeasurable)
              (.of_forall fun y => ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (hg.nonneg y) (Real.exp_pos _).le)]
            rcases (hg.nonneg y).eq_or_lt with hy0 | hy0
            · simp [← hy0]
            · have hdiff : 0 ≤ Real.log (g x₀) - Real.log (g y) :=
                sub_nonneg.mpr (Real.log_le_log hy0 (hx₀_max y))
              have hle1 : Real.exp (-(s - 1) * (Real.log (g x₀) - Real.log (g y))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith)
              simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 hy0.le
          have hval : (∫ y, g (s • y + (1 - s) • x₀)) = (s : ℝ) ^ (-(m : ℝ)) := by
            have htr := LogConcaveEntropy278.Affine.integral_transform T.symm (-T.symm b) g
            rw [hlaw.mass] at htr
            have hdet_symm : |(T.symm : Vec m →ₗ[ℝ] Vec m).det| = (s ^ m)⁻¹ := by
              rw [T.det_coe_symm, abs_inv, hTdet]
            have heq : (fun y => LogConcaveEntropy278.Affine.transform T.symm (-T.symm b) g y) =
                fun y => g (s • y + (1 - s) • x₀) * s ^ m := by
              funext y
              simp only [LogConcaveEntropy278.Affine.transform, LinearEquiv.symm_symm,
                sub_neg_eq_add, map_add, LinearEquiv.apply_symm_apply, hdet_symm, div_inv_eq_mul]
              rfl
            rw [heq, integral_mul_const] at htr
            rw [Real.rpow_neg hs0.le, Real.rpow_natCast]
            have hsm : s ^ m ≠ 0 := (pow_pos hs0 m).ne'
            field_simp [hsm]
            linarith
          rw [← hval]
          exact integral_mono hint_lhs hint_rhs hpoint
        have hint_exp : Integrable (fun y => g y * Real.exp (-(s - 1) * (Real.log (g x₀) - Real.log (g y)))) volume := by
          refine hlaw.integrable.mono'
            ((hg.upper.measurable.mul
              (((measurable_const.sub hg.upper.measurable.log).const_mul (-(s - 1))).exp)).aestronglyMeasurable)
            (.of_forall fun y => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (hg.nonneg y) (Real.exp_pos _).le)]
          rcases (hg.nonneg y).eq_or_lt with hy0 | hy0
          · simp [← hy0]
          · have hdiff : 0 ≤ Real.log (g x₀) - Real.log (g y) :=
              sub_nonneg.mpr (Real.log_le_log hy0 (hx₀_max y))
            have hle1 : Real.exp (-(s - 1) * (Real.log (g x₀) - Real.log (g y))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 hy0.le
        have hsub : (fun x => g x * (1 - Real.exp (-(s - 1) * (Real.log (g x₀) - Real.log (g x))))) =
            fun x => g x - g x * Real.exp (-(s - 1) * (Real.log (g x₀) - Real.log (g x))) := by
          funext x; ring
        rw [hsub, integral_sub hlaw.integrable hint_exp, hlaw.mass]
        linarith
      -- Now apply dominated convergence as `ε = s - 1 → 0+` using `0 ≤ (1 - e^{-ε U})/ε ≤ U`!
      let seq : ℕ → ℝ := fun k => 1 + (1 : ℝ) / ((k : ℝ) + 1)
      have hseq_gt : ∀ k : ℕ, 1 < seq k := fun k => by
        dsimp [seq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hdom : ∀ k : ℕ,
          (∫ x, g x * ((1 - Real.exp (-(seq k - 1) * (Real.log (g x₀) - Real.log (g x)))) / (seq k - 1))) ≤
            (1 - (seq k) ^ (-(m : ℝ))) / (seq k - 1) := by
        intro k
        have hε : 0 < seq k - 1 := sub_pos.mpr (hseq_gt k)
        have h1 := hscale (seq k) (hseq_gt k)
        have hdiv := div_le_div_of_nonneg_right h1 hε.le
        rw [← integral_div] at hdiv
        refine le_trans (le_of_eq ?_) hdiv
        congr 1
        funext x
        ring
      -- LHS converges to `∫ g x * (log (g x₀) - log (g x))` by dominated convergence!
      have hlhs_tendsto : Tendsto (fun k : ℕ =>
          ∫ x, g x * ((1 - Real.exp (-(seq k - 1) * (Real.log (g x₀) - Real.log (g x)))) / (seq k - 1)))
          atTop (𝓝 (∫ x, g x * (Real.log (g x₀) - Real.log (g x)))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x => g x * (Real.log (g x₀) - Real.log (g x))) ?_ hU_int ?_ ?_
        · intro k
          exact (hg.upper.measurable.mul
            ((measurable_const.sub (((measurable_const.sub hg.upper.measurable.log).const_mul _).exp)).div_const _)).aestronglyMeasurable
        · intro k
          refine .of_forall fun x => ?_
          have hε : 0 < seq k - 1 := sub_pos.mpr (hseq_gt k)
          rcases (hg.nonneg x).eq_or_lt with hx0 | hx0
          · simp [← hx0]
          · have hU : 0 ≤ Real.log (g x₀) - Real.log (g x) :=
              sub_nonneg.mpr (Real.log_le_log hx0 (hx₀_max x))
            have h0 : 0 ≤ (1 - Real.exp (-(seq k - 1) * (Real.log (g x₀) - Real.log (g x)))) / (seq k - 1) := by
              apply div_nonneg _ hε.le
              have : Real.exp (-(seq k - 1) * (Real.log (g x₀) - Real.log (g x))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith)
              linarith
            rw [Real.norm_of_nonneg (mul_nonneg hx0.le h0)]
            apply mul_le_mul_of_nonneg_left _ hx0.le
            rw [div_le_iff₀ hε]
            have hexp := Real.add_one_le_exp (-(seq k - 1) * (Real.log (g x₀) - Real.log (g x)))
            linarith
        · refine .of_forall fun x => ?_
          rcases (hg.nonneg x).eq_or_lt with hx0 | hx0
          · simp [← hx0]
          · apply Tendsto.const_mul
            set u := Real.log (g x₀) - Real.log (g x)
            have hε0 : Tendsto (fun k : ℕ => seq k - 1) atTop (𝓝 0) := by
              have : (fun k : ℕ => seq k - 1) = fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) := by
                funext k; dsimp [seq]; ring
              rw [this]
              exact tendsto_one_div_add_atTop_nhds_zero_nat
            have hderiv : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * u)) u 0 := by
              have h1 : HasDerivAt (fun t : ℝ => -t * u) (-u) 0 := by
                simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const u
              have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t * u)) (-u) 0 := by
                simpa using h1.exp
              simpa using h2.const_sub 1
            have hslope := hderiv.tendsto_slope_zero_right
            have hcomp := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε0
              (Eventually.of_forall fun k => sub_pos.mpr (hseq_gt k)))
            refine hcomp.congr fun k => ?_
            simp only [Function.comp_def, smul_eq_mul, div_eq_inv_mul, sub_zero, zero_add,
              zero_mul, neg_zero, Real.exp_zero, sub_self]
      -- RHS converges to `m` as `seq k → 1+`!
      have hrhs_tendsto : Tendsto (fun k : ℕ => (1 - (seq k) ^ (-(m : ℝ))) / (seq k - 1))
          atTop (𝓝 (m : ℝ)) := by
        have hderiv : HasDerivAt (fun s : ℝ => 1 - s ^ (-(m : ℝ))) (m : ℝ) 1 := by
          have h1 : HasDerivAt (fun s : ℝ => s ^ (-(m : ℝ))) (-(m : ℝ)) 1 := by
            simpa using Real.hasDerivAt_rpow_const (p := -(m : ℝ)) (Or.inl (one_ne_zero (α := ℝ)))
          simpa using h1.const_sub 1
        have hslope := hderiv.tendsto_slope_zero_right
        have hε0 : Tendsto (fun k : ℕ => seq k - 1) atTop (𝓝 0) := by
          have : (fun k : ℕ => seq k - 1) = fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) := by
            funext k; dsimp [seq]; ring
          rw [this]
          exact tendsto_one_div_add_atTop_nhds_zero_nat
        have hcomp := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε0
          (Eventually.of_forall fun k => sub_pos.mpr (hseq_gt k)))
        refine hcomp.congr fun k => ?_
        simp only [Function.comp_def, smul_eq_mul, div_eq_inv_mul, add_sub_cancel,
          Real.one_rpow, sub_self, sub_zero]
      exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hdom)
    have hsplit : (∫ x, g x * (Real.log (g x₀) - Real.log (g x))) =
        Real.log (g x₀) + diffEntropy g := by
      have hfn : (fun x => g x * (Real.log (g x₀) - Real.log (g x))) =
          fun x => g x * Real.log (g x₀) - g x * Real.log (g x) := by
        funext x; ring
      rw [hfn, integral_sub (hlaw.integrable.mul_const _) hlaw.logInt,
        integral_mul_const, hlaw.mass, one_mul, diffEntropy, LogConcaveEntropy278.entropy]
      ring
    linarith
  -- Combine `hEnt` with `KlartagLehecInput`:
  have hkl_m := hbound m hm g hg
  have hgx₀ : g x₀ ≤ Real.exp (m : ℝ) * Real.exp (-diffEntropy g) := by
    have := Real.exp_le_exp.mpr (show Real.log (g x₀) ≤ (m : ℝ) - diffEntropy g by linarith)
    rwa [Real.exp_log hx₀_pos, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at this
  calc g x₀ * Real.sqrt (LogConcaveEntropy278.Affine.cov g).det
      ≤ (Real.exp (m : ℝ) * Real.exp (-diffEntropy g)) *
          Real.sqrt (LogConcaveEntropy278.Affine.cov g).det :=
        mul_le_mul_of_nonneg_right hgx₀ (Real.sqrt_nonneg _)
    _ = Real.exp (m : ℝ) * (Real.exp (-diffEntropy g) *
          Real.sqrt (LogConcaveEntropy278.Affine.cov g).det) := by ring
    _ ≤ Real.exp (m : ℝ) * C₁ ^ m :=
        mul_le_mul_of_nonneg_left hkl_m (Real.exp_pos _).le
    _ = (Real.exp 1 * C₁) ^ m := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_one]

/-- **Equation `(3.5)`** (proved from `LetwinInput`):
For any isotropic log-concave density `g` on `ℝ^n` (`n ≥ 1`), with third-moment matrices
`S_i j k = ∫ x_i x_j x_k g(x) dx`, we have `∑_i S_i² ⪯ 8 I`, i.e., for every `u ∈ ℝ^n`,
`∑_i euclidNormSq ((S i).mulVec u) ≤ 8 * euclidNormSq u`. -/
theorem third_moment_op_le (hlet : LetwinInput) {n : ℕ} (hn : 1 ≤ n)
    {g : Vec n → ℝ} (hg : IsotropicLogConcave g)
    (S : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ i j k, S i j k = ∫ x, x i * x j * x k * g x)
    (hS_int : ∀ i j k, Integrable (fun x => x i * x j * x k * g x) volume)
    (hB_int : ∀ (B : Matrix (Fin n) (Fin n) ℝ),
      Integrable (fun x => (quadForm B x) ^ 2 * g x) volume)
    (u : Vec n) :
    (∑ i : Fin n, euclidNormSq ((S i).mulVec u)) ≤ 8 * euclidNormSq u := by
  -- Define symmetric matrix `B j k = ∑ i, u i * S i j k = E[(u · X) X_j X_k]`.
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k => ∑ i : Fin n, u i * S i j k
  have hB_symm : B.transpose = B := by
    ext j k
    simp only [Matrix.transpose_apply, B, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [hS, hS]
    congr 1; funext x; ring
  have hLHS_eq : (∑ i : Fin n, euclidNormSq ((S i).mulVec u)) = frobNormSq B := by
    simp only [euclidNormSq, frobNormSq, Matrix.mulVec, dotProduct, B, Matrix.of_apply]
    -- `S i j k` is totally symmetric in `(i, j, k)`:
    have hsym : ∀ i j k, S i j k = S k j i := fun i j k => by
      rw [hS, hS]; congr 1; funext x; ring
    have hstep : ∀ i j, (∑ k : Fin n, S i j k * u k) = ∑ k : Fin n, u k * S k j i := fun i j =>
      Finset.sum_congr rfl fun k _ => by rw [hsym i j k, mul_comm]
    simp_rw [hstep]
    rw [Finset.sum_comm]
  rw [hLHS_eq]
  rcases (frobNormSq_nonneg B).eq_or_lt with hB0 | hBpos
  · rw [← hB0]; exact mul_nonneg (by norm_num) (euclidNormSq_nonneg u)
  -- Express `frobNormSq B = Cov_g(u · X, Xᵀ B X)`:
  have hlaw := hg.logLaw.law
  have hmom := hg.logLaw.moments
  let q : Vec n → ℝ := fun x => quadForm B x
  let mq : ℝ := ∫ x, q x * g x
  have hlin_int : Integrable (fun x => dot u x * g x) volume := by
    simp only [dot, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => by
      simpa only [mul_assoc] using (LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i).const_mul (u i)
  have hlin_mean : (∫ x, dot u x * g x) = 0 := by
    simp only [dot, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => by
      simpa only [mul_assoc] using (LogConcaveEntropy278.Affine.integrable_coord hlaw hmom i).const_mul (u i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : (∫ x, x i * g x) = 0 := congrFun hg.centered i
    have : (fun x => u i * x i * g x) = fun x => u i * (x i * g x) := by funext x; ring
    rw [this, integral_const_mul, hi, mul_zero]
  have hlin_sq : (∫ x, (dot u x) ^ 2 * g x) = euclidNormSq u := by
    have hfn : (fun x => (dot u x) ^ 2 * g x) =
        fun x => ∑ i, ∑ j, (u i * u j) * (x i * x j * g x) := by
      funext x
      simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hfn, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (LogConcaveEntropy278.Affine.integrable_coord_mul hlaw hmom i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ =>
      (LogConcaveEntropy278.Affine.integrable_coord_mul hlaw hmom _ j).const_mul _,
      integral_const_mul]
    have hcov : ∀ i j, (∫ x, x i * x j * g x) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j => by
      have h := congrFun (congrFun hg.normalized i) j
      simpa only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hg.centered, sub_zero] using h
    simp_rw [hcov]
    simp only [euclidNormSq, sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h_u_q_int : Integrable (fun x => dot u x * q x * g x) volume := by
    have hfn : (fun x => dot u x * q x * g x) =
        fun x => ∑ i, ∑ j, ∑ k, (B i j * u k) * (x k * x i * x j * g x) := by
      funext x
      simp only [q, quadForm, dot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hfn]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (hS_int k i j).const_mul _
  have hcov_eq : (∫ x, dot u x * (q x - mq) * g x) = frobNormSq B := by
    have h2 : Integrable (fun x => dot u x * mq * g x) volume := by
      simpa only [mul_assoc, mul_comm mq] using hlin_int.const_mul mq
    have hsub : (fun x => dot u x * (q x - mq) * g x) =
        fun x => dot u x * q x * g x - dot u x * mq * g x := by funext x; ring
    rw [hsub, integral_sub h_u_q_int h2]
    have hzero : (∫ x, dot u x * mq * g x) = 0 := by
      have : (fun x => dot u x * mq * g x) = fun x => mq * (dot u x * g x) := by funext x; ring
      rw [this, integral_const_mul, hlin_mean, mul_zero]
    rw [hzero, sub_zero]
    have hfn : (fun x => dot u x * q x * g x) =
        fun x => ∑ i, ∑ j, ∑ k, (B i j * u k) * (x k * x i * x j * g x) := by
      funext x
      simp only [q, quadForm, dot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hfn, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (hS_int k i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (hS_int k _ j).const_mul _,
      integral_finsetSum _ fun k _ => (hS_int k _ _).const_mul _,
      integral_const_mul, ← hS]
    simp only [frobNormSq, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsum : (∑ k : Fin n, B i j * u k * S k i j) = B i j * (∑ k : Fin n, u k * S k i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    change B i j * B i j = B i j * B i j
    rfl
  -- Cauchy–Schwarz on `∫ (dot u x) * (q x - mq) * g x`:
  have hlet_B := hlet n hn g hg B hB_symm
  have hcs : (∫ x, dot u x * (q x - mq) * g x) ^ 2 ≤
      (∫ x, (dot u x) ^ 2 * g x) * (∫ x, (q x - mq) ^ 2 * g x) := by
    -- Elementary discriminant argument: `∀ t, 0 ≤ ∫ (t * (dot u x) - (q x - mq))^2 * g x`
    have hlin_sq_int : Integrable (fun x => (dot u x) ^ 2 * g x) volume := by
      have hfn : (fun x => (dot u x) ^ 2 * g x) =
          fun x => ∑ i, ∑ j, (u i * u j) * (x i * x j * g x) := by
        funext x
        simp only [dot, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hfn]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (LogConcaveEntropy278.Affine.integrable_coord_mul hlaw hmom i j).const_mul _
    have hq_int : Integrable (fun x => q x * g x) volume := by
      have hfn : (fun x => q x * g x) = fun x => ∑ i, ∑ j, B i j * (x i * x j * g x) := by
        funext x
        simp only [q, quadForm, dot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hfn]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (LogConcaveEntropy278.Affine.integrable_coord_mul hlaw hmom i j).const_mul _
    have hq_sq_int : Integrable (fun x => (q x - mq) ^ 2 * g x) volume := by
      have hfn : (fun x => (q x - mq) ^ 2 * g x) =
          fun x => (q x) ^ 2 * g x - (2 * mq) * (q x * g x) + mq ^ 2 * g x := by funext x; ring
      rw [hfn]
      exact ((hB_int B).sub (hq_int.const_mul _)).add (hlaw.integrable.const_mul _)
    have hcross_int : Integrable (fun x => dot u x * (q x - mq) * g x) volume := by
      have hfn : (fun x => dot u x * (q x - mq) * g x) =
          fun x => dot u x * q x * g x - mq * (dot u x * g x) := by funext x; ring
      rw [hfn]
      exact h_u_q_int.sub (hlin_int.const_mul _)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, (dot u x) ^ 2 * g x) -
        2 * t * (∫ x, dot u x * (q x - mq) * g x) + (∫ x, (q x - mq) ^ 2 * g x) := by
      intro t
      have hnn : 0 ≤ ∫ x, (t * dot u x - (q x - mq)) ^ 2 * g x :=
        integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hg.logLaw.nonneg x)
      have h1 : Integrable (fun x => t ^ 2 * ((dot u x) ^ 2 * g x)) volume :=
        hlin_sq_int.const_mul _
      have h2 : Integrable (fun x => (2 * t) * (dot u x * (q x - mq) * g x)) volume :=
        hcross_int.const_mul _
      have h12 : Integrable (fun x => t ^ 2 * ((dot u x) ^ 2 * g x) -
          (2 * t) * (dot u x * (q x - mq) * g x)) volume := h1.sub h2
      have hexp : (fun x => (t * dot u x - (q x - mq)) ^ 2 * g x) =
          fun x => (t ^ 2 * ((dot u x) ^ 2 * g x) - (2 * t) * (dot u x * (q x - mq) * g x)) +
            (q x - mq) ^ 2 * g x := by funext x; ring
      rw [hexp, integral_add h12 hq_sq_int, integral_sub h1 h2,
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    set a := ∫ x, (dot u x) ^ 2 * g x
    set b := ∫ x, dot u x * (q x - mq) * g x
    set c := ∫ x, (q x - mq) ^ 2 * g x
    have ha : 0 ≤ a := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hg.logLaw.nonneg x)
    rcases ha.eq_or_lt with ha0 | hapos
    · by_contra hlt
      push Not at hlt
      rw [← ha0, zero_mul] at hlt
      have hbne : b ≠ 0 := fun hb => by rw [hb, zero_pow (by norm_num)] at hlt; exact lt_irrefl _ hlt
      have hbig := hquad ((c + 1) / (2 * b))
      rw [← ha0, mul_zero, zero_sub] at hbig
      have : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp [hbne]
      linarith
    · have hopt := hquad (b / a)
      have : (b / a) ^ 2 * a - 2 * (b / a) * b + c = c - b ^ 2 / a := by
        field_simp [hapos.ne']; ring
      rw [this] at hopt
      have := (div_le_iff₀ hapos).mp (by linarith : b ^ 2 / a ≤ c)
      linarith
  rw [hcov_eq, hlin_sq] at hcs
  have h1 : (frobNormSq B) ^ 2 ≤ euclidNormSq u * (8 * frobNormSq B) :=
    hcs.trans (mul_le_mul_of_nonneg_left hlet_B (euclidNormSq_nonneg u))
  have h2 : frobNormSq B * frobNormSq B ≤ (8 * euclidNormSq u) * frobNormSq B := by
    nlinarith [h1]
  exact le_of_mul_le_mul_right h2 hBpos

end ProjectionLoss

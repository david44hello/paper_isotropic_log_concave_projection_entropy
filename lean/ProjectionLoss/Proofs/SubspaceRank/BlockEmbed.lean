-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.SubspaceRank.BlockGeometry
public import ProjectionLoss.Proofs.SubspaceRank.UpperMain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Classical

namespace ProjectionLoss.SubspaceRank

/-! ## General helpers for products, linear transforms, and couplings -/

/-- Product of two nonnegative upper semicontinuous functions is upper semicontinuous. -/
theorem upperSemicontinuous_mul_of_nonneg {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf : UpperSemicontinuous f) (hg : UpperSemicontinuous g) :
    UpperSemicontinuous (fun x => f x * g x) := by
  intro x c hc
  have hfx := hf_nn x
  have hgx := hg_nn x
  have hc_pos : 0 < c - f x * g x := sub_pos.mpr hc
  set M : ℝ := f x + g x + 1
  have hM : 0 < M := by dsimp [M]; linarith
  set δ : ℝ := min 1 ((c - f x * g x) / (2 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc_pos (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (c - f x * g x) / (2 * M) := min_le_right _ _
  have hprod_lt : (f x + δ) * (g x + δ) < c := by
    have h1 : δ * (f x + g x + δ) ≤ δ * M := by
      refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
      dsimp [M]; linarith
    have h2 : δ * M ≤ (c - f x * g x) / 2 := by
      have := mul_le_mul_of_nonneg_right hδ2 hM.le
      have hsimp : (c - f x * g x) / (2 * M) * M = (c - f x * g x) / 2 := by
        field_simp [hM.ne']
      linarith
    nlinarith
  filter_upwards [hf x (f x + δ) (by linarith), hg x (g x + δ) (by linarith)] with z hfz hgz
  have hmul : f z * g z < (f x + δ) * (g x + δ) :=
    mul_lt_mul'' hfz hgz (hf_nn z) (hg_nn z)
  exact hmul.trans hprod_lt

/-- `isoCubeDensity n` is an even density. -/
theorem isoCubeDensity_even (n : ℕ) : IsEvenDensity (isoCubeDensity n) := by
  intro x
  unfold isoCubeDensity
  have hiff : -x ∈ isoCube n ↔ x ∈ isoCube n := by
    simp only [isoCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, Pi.neg_apply]
    constructor <;> intro h i <;> constructor <;> linarith [(h i).1, (h i).2]
  by_cases hx : x ∈ isoCube n
  · simp [hx, hiff.mpr hx]
  · simp [hx, mt hiff.mp hx]

/-- `densityMeasure volume f` is a probability measure for any `LogConcaveDensity f`. -/
theorem densityMeasure_isProb {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume f) := by
  refine ⟨?_⟩
  rw [LogConcaveEntropy278.densityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.law.integrable (.of_forall hf.nonneg),
    hf.mass, ENNReal.ofReal_one]

/-- Pointwise a.e. bound `‖δ‖ ≤ c` implies `lpDispNorm p π δ ≤ ENNReal.ofReal c` for `1 ≤ p`. -/
theorem lpDispNorm_le_of_ae_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {π : Measure (Vec n × Vec n)} [IsProbabilityMeasure π]
    {δ : Vec n × Vec n → Vec n} {c : ℝ} (hc : 0 ≤ c)
    (hm : AEStronglyMeasurable (fun z => euclidNorm (δ z)) π)
    (hbound : ∀ᵐ z ∂π, euclidNorm (δ z) ≤ c) :
    lpDispNorm p π δ ≤ ENNReal.ofReal c := by
  unfold lpDispNorm
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  by_cases hptop : p = ∞
  · subst hptop
    rw [eLpNorm_exponent_top]
    · refine essSup_le_of_ae_le (ENNReal.ofReal c) ?_
      filter_upwards [hbound] with z hz
      rw [Real.enorm_eq_ofReal (euclidNorm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hz
    · exact hm
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    rw [eLpNorm_eq_eLpNorm' hp0 hptop, eLpNorm'_eq_lintegral_enorm]
    swap; · exact hm
    have hle : (∫⁻ z, ‖euclidNorm (δ z)‖ₑ ^ p.toReal ∂π) ≤
        ∫⁻ _z, (ENNReal.ofReal c) ^ p.toReal ∂π := by
      refine lintegral_mono_ae ?_
      filter_upwards [hbound] with z hz
      rw [Real.enorm_eq_ofReal (euclidNorm_nonneg _)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hz) hp_pos.le
    calc (∫⁻ z, ‖euclidNorm (δ z)‖ₑ ^ p.toReal ∂π) ^ (1 / p.toReal)
        ≤ (∫⁻ _z, (ENNReal.ofReal c) ^ p.toReal ∂π) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow hle (by positivity)
      _ = ((ENNReal.ofReal c) ^ p.toReal * π Set.univ) ^ (1 / p.toReal) := by
            rw [lintegral_const]
      _ = ((ENNReal.ofReal c) ^ p.toReal) ^ (1 / p.toReal) := by
            rw [measure_univ, mul_one]
      _ = ENNReal.ofReal c := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- `lpDispNorm` is preserved under measurable pushforwards that preserve Euclidean norms. -/
theorem lpDispNorm_map_eq {n₁ n₂ : ℕ} {p : ℝ≥0∞}
    {π : Measure (Vec n₁ × Vec n₁)}
    {Φ : Vec n₁ × Vec n₁ → Vec n₂ × Vec n₂} (hΦ : Measurable Φ)
    {δ₁ : Vec n₁ × Vec n₁ → Vec n₁} {δ₂ : Vec n₂ × Vec n₂ → Vec n₂}
    (hδ₂ : AEStronglyMeasurable (fun w => euclidNorm (δ₂ w)) (π.map Φ))
    (hnorm : ∀ z, euclidNorm (δ₂ (Φ z)) = euclidNorm (δ₁ z)) :
    lpDispNorm p (π.map Φ) δ₂ = lpDispNorm p π δ₁ := by
  unfold lpDispNorm
  rw [eLpNorm_map_measure hδ₂ hΦ.aemeasurable]
  congr 1; funext z; exact hnorm z

/-- Any linear equivalence preserves `LogConcaveDensity` under `Affine.transform`. -/
theorem logConcave_transform_linear {n : ℕ} (L : Vec n ≃ₗ[ℝ] Vec n)
    {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    LogConcaveDensity (LogConcaveEntropy278.Affine.transform L 0 f) := by
  set D := |(L : Vec n →ₗ[ℝ] Vec n).det|
  have hD_pos : 0 < D := abs_pos.mpr (LogConcaveEntropy278.Affine.det_ne_zero L)
  have hcont_symm : Continuous (fun y : Vec n => L.symm y) :=
    L.symm.toContinuousLinearEquiv.continuous
  refine ⟨fun y => div_nonneg (hf.nonneg _) hD_pos.le,
    (LogConcaveEntropy278.Affine.integral_transform L 0 f).trans hf.mass, ?_, ?_⟩
  · intro y c hc
    change f (L.symm (y - 0)) / D < c at hc
    rw [sub_zero, div_lt_iff₀ hD_pos] at hc
    filter_upwards [hcont_symm.continuousAt.eventually (hf.upper (L.symm y) (c * D) hc)] with z hz
    change f (L.symm (z - 0)) / D < c
    rw [sub_zero, div_lt_iff₀ hD_pos]
    exact hz
  · have hpos_iff : ∀ y : Vec n, 0 < LogConcaveEntropy278.Affine.transform L 0 f y ↔
        0 < f (L.symm y) := fun y => by
      change 0 < f (L.symm (y - 0)) / D ↔ 0 < f (L.symm y)
      rw [sub_zero, div_pos_iff_of_pos_right hD_pos]
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      rw [Set.mem_ofPred_eq, hpos_iff] at hx hy ⊢
      rw [map_add, map_smul, map_smul]
      exact hf.concave.1 hx hy ha hb hab
    · intro x hx y hy a b ha hb hab
      rw [Set.mem_ofPred_eq, hpos_iff] at hx hy
      have hxy' : 0 < f (a • L.symm x + b • L.symm y) := hf.concave.1 hx hy ha hb hab
      have hlog := hf.concave.2 hx hy ha hb hab
      change a * Real.log (f (L.symm (x - 0)) / D) + b * Real.log (f (L.symm (y - 0)) / D) ≤
        Real.log (f (L.symm ((a • x + b • y) - 0)) / D)
      simp only [sub_zero, map_add, map_smul, smul_eq_mul] at hlog ⊢
      rw [Real.log_div hx.ne' hD_pos.ne', Real.log_div hy.ne' hD_pos.ne',
        Real.log_div hxy'.ne' hD_pos.ne']
      have hD_sum : a * Real.log D + b * Real.log D = Real.log D := by
        rw [← add_mul, hab, one_mul]
      linarith

/-- Any linear equivalence preserves `IsEvenDensity` under `Affine.transform`. -/
theorem even_transform_linear {n : ℕ} (L : Vec n ≃ₗ[ℝ] Vec n)
    {f : Vec n → ℝ} (hf : IsEvenDensity f) :
    IsEvenDensity (LogConcaveEntropy278.Affine.transform L 0 f) := by
  intro y
  simp only [LogConcaveEntropy278.Affine.transform, sub_zero, map_neg, hf (L.symm y)]

/-! ## Front-padding with `isoCubeDensity r` and orthogonal embedding -/

/-- Pad a density `f_blk` on `Vec d_blk` in front with `r` independent isotropic cube coordinates. -/
def padFront (r d_blk : ℕ) (f_blk : Vec d_blk → ℝ) (x : Vec (r + d_blk)) : ℝ :=
  isoCubeDensity r (coordSplit r d_blk x).1 * f_blk (coordSplit r d_blk x).2

theorem continuous_coordSplit (r d_blk : ℕ) : Continuous (coordSplit r d_blk) :=
  (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)

theorem continuous_coordJoin (r d_blk : ℕ) :
    Continuous (fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) := by
  refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [coordJoin, Fin.append_left]; exact (continuous_apply a).comp continuous_fst
  · simp only [coordJoin, Fin.append_right]; exact (continuous_apply b).comp continuous_snd

/-- Measurable equivalence `coordSplitEquiv r d_blk : Vec (r + d_blk) ≃ᵐ Vec r × Vec d_blk`. -/
def coordSplitEquiv (r d_blk : ℕ) : Vec (r + d_blk) ≃ᵐ Vec r × Vec d_blk where
  toFun := coordSplit r d_blk
  invFun := fun p => coordJoin p.1 p.2
  left_inv := coordJoin_coordSplit
  right_inv := fun ⟨y, z⟩ => coordSplit_coordJoin y z
  measurable_toFun := (continuous_coordSplit r d_blk).measurable
  measurable_invFun := (continuous_coordJoin r d_blk).measurable

theorem measurePreserving_coordSplitEquiv (r d_blk : ℕ) :
    MeasurePreserving (coordSplitEquiv r d_blk) volume (volume.prod volume) :=
  LogConcaveEntropy278.split_preserving r d_blk

theorem coordSplitEquiv_apply {r d_blk : ℕ} (x : Vec (r + d_blk)) :
    coordSplitEquiv r d_blk x = coordSplit r d_blk x := rfl

theorem coordSplit_fst_apply {r d_blk : ℕ} (x : Vec (r + d_blk)) (a : Fin r) :
    (coordSplit r d_blk x).1 a = x (Fin.castAdd d_blk a) := by
  change x (finSumFinEquiv (Sum.inl a)) = x (Fin.castAdd d_blk a)
  simp [finSumFinEquiv]

theorem coordSplit_snd_apply {r d_blk : ℕ} (x : Vec (r + d_blk)) (b : Fin d_blk) :
    (coordSplit r d_blk x).2 b = x (Fin.natAdd r b) := by
  change x (finSumFinEquiv (Sum.inr b)) = x (Fin.natAdd r b)
  simp [finSumFinEquiv]

theorem padFront_logConcave (r d_blk : ℕ) {f_blk : Vec d_blk → ℝ} (hf : LogConcaveDensity f_blk) :
    LogConcaveDensity (padFront r d_blk f_blk) := by
  have hc := isoCubeDensity_logConcave r
  have hsplit := continuous_coordSplit r d_blk
  refine ⟨fun x => mul_nonneg (hc.nonneg _) (hf.nonneg _), ?_, ?_, ?_⟩
  · have hmp := measurePreserving_coordSplitEquiv r d_blk
    have heq : (∫ x : Vec (r + d_blk), padFront r d_blk f_blk x) =
        ∫ p : Vec r × Vec d_blk, isoCubeDensity r p.1 * f_blk p.2 ∂(volume.prod volume) :=
      hmp.integral_comp' (fun p : Vec r × Vec d_blk => isoCubeDensity r p.1 * f_blk p.2)
    rw [heq, integral_prod_mul, hc.mass, hf.mass, mul_one]
  · have hu1 : UpperSemicontinuous (fun x : Vec (r + d_blk) =>
        isoCubeDensity r (coordSplit r d_blk x).1) :=
      fun x y hy => (continuous_fst.comp hsplit).continuousAt.eventually (hc.upper _ y hy)
    have hu2 : UpperSemicontinuous (fun x : Vec (r + d_blk) =>
        f_blk (coordSplit r d_blk x).2) :=
      fun x y hy => (continuous_snd.comp hsplit).continuousAt.eventually (hf.upper _ y hy)
    exact upperSemicontinuous_mul_of_nonneg (fun _ => hc.nonneg _) (fun _ => hf.nonneg _) hu1 hu2
  · have hpos_iff : ∀ x : Vec (r + d_blk), 0 < padFront r d_blk f_blk x ↔
        0 < isoCubeDensity r (coordSplit r d_blk x).1 ∧ 0 < f_blk (coordSplit r d_blk x).2 := by
      intro x
      constructor
      · intro h
        have h1 : 0 ≤ isoCubeDensity r (coordSplit r d_blk x).1 := hc.nonneg _
        have h2 : 0 ≤ f_blk (coordSplit r d_blk x).2 := hf.nonneg _
        constructor <;> by_contra hle <;> push Not at hle
        · have : isoCubeDensity r (coordSplit r d_blk x).1 = 0 := le_antisymm hle h1
          simp [padFront, this] at h
        · have : f_blk (coordSplit r d_blk x).2 = 0 := le_antisymm hle h2
          simp [padFront, this] at h
      · rintro ⟨h1, h2⟩; exact mul_pos h1 h2
    have hsplit_lin : ∀ (a b : ℝ) (x y : Vec (r + d_blk)),
        coordSplit r d_blk (a • x + b • y) =
          (a • (coordSplit r d_blk x).1 + b • (coordSplit r d_blk y).1,
           a • (coordSplit r d_blk x).2 + b • (coordSplit r d_blk y).2) := by
      intro a b x y; ext i <;> rfl
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      rw [Set.mem_ofPred_eq, hpos_iff] at hx hy ⊢
      rw [hsplit_lin]
      exact ⟨hc.concave.1 hx.1 hy.1 ha hb hab, hf.concave.1 hx.2 hy.2 ha hb hab⟩
    · intro x hx y hy a b ha hb hab
      rw [Set.mem_ofPred_eq, hpos_iff] at hx hy
      have h1 := hc.concave.2 hx.1 hy.1 ha hb hab
      have h2 := hf.concave.2 hx.2 hy.2 ha hb hab
      have hx1 : 0 < isoCubeDensity r (a • (coordSplit r d_blk x).1 + b • (coordSplit r d_blk y).1) :=
        hc.concave.1 hx.1 hy.1 ha hb hab
      have hx2 : 0 < f_blk (a • (coordSplit r d_blk x).2 + b • (coordSplit r d_blk y).2) :=
        hf.concave.1 hx.2 hy.2 ha hb hab
      simp only [padFront, hsplit_lin, smul_eq_mul] at h1 h2 ⊢
      rw [Real.log_mul hx.1.ne' hx.2.ne', Real.log_mul hy.1.ne' hy.2.ne',
        Real.log_mul hx1.ne' hx2.ne']
      linarith

theorem padFront_even (r d_blk : ℕ) {f_blk : Vec d_blk → ℝ} (hf : IsEvenDensity f_blk) :
    IsEvenDensity (padFront r d_blk f_blk) := by
  intro x
  have hneg : coordSplit r d_blk (-x) = (-(coordSplit r d_blk x).1, -(coordSplit r d_blk x).2) := by
    ext i <;> rfl
  rw [padFront, padFront, hneg, isoCubeDensity_even r, hf]

theorem padFront_isotropic (r d_blk : ℕ) {f_blk : Vec d_blk → ℝ}
    (hf : IsotropicLogConcave f_blk) : IsotropicLogConcave (padFront r d_blk f_blk) := by
  have hc := isoCubeDensity_isotropic r
  have hmp := measurePreserving_coordSplitEquiv r d_blk
  have hmean : LogConcaveEntropy278.Affine.mean (padFront r d_blk f_blk) = 0 := by
    funext i
    change (∫ x : Vec (r + d_blk), x i * padFront r d_blk f_blk x) = 0
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · have hfn : (fun x : Vec (r + d_blk) => x (Fin.castAdd d_blk a) * padFront r d_blk f_blk x) =
          fun x => ((coordSplitEquiv r d_blk x).1 a * isoCubeDensity r (coordSplitEquiv r d_blk x).1) *
            f_blk (coordSplitEquiv r d_blk x).2 := by
        funext x; simp only [coordSplitEquiv_apply, padFront, coordSplit_fst_apply]; ring
      rw [hfn, hmp.integral_comp' (fun p : Vec r × Vec d_blk => (p.1 a * isoCubeDensity r p.1) * f_blk p.2),
        integral_prod_mul (f := fun u : Vec r => u a * isoCubeDensity r u) (g := f_blk)]
      have hm : (∫ u : Vec r, u a * isoCubeDensity r u) = 0 := congrFun hc.centered a
      rw [hm, zero_mul]
    · have hfn : (fun x : Vec (r + d_blk) => x (Fin.natAdd r b) * padFront r d_blk f_blk x) =
          fun x => isoCubeDensity r (coordSplitEquiv r d_blk x).1 *
            ((coordSplitEquiv r d_blk x).2 b * f_blk (coordSplitEquiv r d_blk x).2) := by
        funext x; simp only [coordSplitEquiv_apply, padFront, coordSplit_snd_apply]; ring
      rw [hfn, hmp.integral_comp' (fun p : Vec r × Vec d_blk => isoCubeDensity r p.1 * (p.2 b * f_blk p.2)),
        integral_prod_mul (f := isoCubeDensity r) (g := fun v : Vec d_blk => v b * f_blk v)]
      have hm : (∫ v : Vec d_blk, v b * f_blk v) = 0 := congrFun hf.centered b
      rw [hm, mul_zero]
  refine ⟨padFront_logConcave r d_blk hf.logLaw, hmean, ?_⟩
  ext i j
  simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hmean, sub_zero]
  refine Fin.addCases (fun a₁ => ?_) (fun b₁ => ?_) i <;>
    refine Fin.addCases (fun a₂ => ?_) (fun b₂ => ?_) j
  · have hfn : (fun x : Vec (r + d_blk) =>
        x (Fin.castAdd d_blk a₁) * x (Fin.castAdd d_blk a₂) * padFront r d_blk f_blk x) =
        fun x => ((coordSplitEquiv r d_blk x).1 a₁ * (coordSplitEquiv r d_blk x).1 a₂ *
          isoCubeDensity r (coordSplitEquiv r d_blk x).1) * f_blk (coordSplitEquiv r d_blk x).2 := by
      funext x; simp only [coordSplitEquiv_apply, padFront, coordSplit_fst_apply]; ring
    change (∫ x, x (Fin.castAdd d_blk a₁) * x (Fin.castAdd d_blk a₂) * padFront r d_blk f_blk x) = _
    rw [hfn, hmp.integral_comp' (fun p : Vec r × Vec d_blk =>
      (p.1 a₁ * p.1 a₂ * isoCubeDensity r p.1) * f_blk p.2),
      integral_prod_mul (f := fun u : Vec r => u a₁ * u a₂ * isoCubeDensity r u) (g := f_blk),
      hf.logLaw.mass, mul_one]
    have hcov := congrFun (congrFun hc.normalized a₁) a₂
    simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hc.centered, sub_zero,
      Matrix.one_apply] at hcov ⊢
    convert hcov using 1
    simp [Fin.castAdd_inj]
  · have hfn : (fun x : Vec (r + d_blk) =>
        x (Fin.castAdd d_blk a₁) * x (Fin.natAdd r b₂) * padFront r d_blk f_blk x) =
        fun x => ((coordSplitEquiv r d_blk x).1 a₁ * isoCubeDensity r (coordSplitEquiv r d_blk x).1) *
          ((coordSplitEquiv r d_blk x).2 b₂ * f_blk (coordSplitEquiv r d_blk x).2) := by
      funext x; simp only [coordSplitEquiv_apply, padFront, coordSplit_fst_apply, coordSplit_snd_apply]; ring
    change (∫ x, x (Fin.castAdd d_blk a₁) * x (Fin.natAdd r b₂) * padFront r d_blk f_blk x) = _
    rw [hfn, hmp.integral_comp' (fun p : Vec r × Vec d_blk =>
      (p.1 a₁ * isoCubeDensity r p.1) * (p.2 b₂ * f_blk p.2)),
      integral_prod_mul (f := fun u : Vec r => u a₁ * isoCubeDensity r u)
        (g := fun v : Vec d_blk => v b₂ * f_blk v)]
    have hm : (∫ u : Vec r, u a₁ * isoCubeDensity r u) = 0 := congrFun hc.centered a₁
    rw [hm, zero_mul, Matrix.one_apply_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]
  · have hfn : (fun x : Vec (r + d_blk) =>
        x (Fin.natAdd r b₁) * x (Fin.castAdd d_blk a₂) * padFront r d_blk f_blk x) =
        fun x => ((coordSplitEquiv r d_blk x).1 a₂ * isoCubeDensity r (coordSplitEquiv r d_blk x).1) *
          ((coordSplitEquiv r d_blk x).2 b₁ * f_blk (coordSplitEquiv r d_blk x).2) := by
      funext x; simp only [coordSplitEquiv_apply, padFront, coordSplit_fst_apply, coordSplit_snd_apply]; ring
    change (∫ x, x (Fin.natAdd r b₁) * x (Fin.castAdd d_blk a₂) * padFront r d_blk f_blk x) = _
    rw [hfn, hmp.integral_comp' (fun p : Vec r × Vec d_blk =>
      (p.1 a₂ * isoCubeDensity r p.1) * (p.2 b₁ * f_blk p.2)),
      integral_prod_mul (f := fun u : Vec r => u a₂ * isoCubeDensity r u)
        (g := fun v : Vec d_blk => v b₁ * f_blk v)]
    have hm : (∫ u : Vec r, u a₂ * isoCubeDensity r u) = 0 := congrFun hc.centered a₂
    rw [hm, zero_mul, Matrix.one_apply_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]
  · have hfn : (fun x : Vec (r + d_blk) =>
        x (Fin.natAdd r b₁) * x (Fin.natAdd r b₂) * padFront r d_blk f_blk x) =
        fun x => isoCubeDensity r (coordSplitEquiv r d_blk x).1 *
          ((coordSplitEquiv r d_blk x).2 b₁ * (coordSplitEquiv r d_blk x).2 b₂ *
            f_blk (coordSplitEquiv r d_blk x).2) := by
      funext x; simp only [coordSplitEquiv_apply, padFront, coordSplit_snd_apply]; ring
    change (∫ x, x (Fin.natAdd r b₁) * x (Fin.natAdd r b₂) * padFront r d_blk f_blk x) = _
    rw [hfn, hmp.integral_comp' (fun p : Vec r × Vec d_blk =>
      isoCubeDensity r p.1 * (p.2 b₁ * p.2 b₂ * f_blk p.2)),
      integral_prod_mul (f := isoCubeDensity r) (g := fun v : Vec d_blk => v b₁ * v b₂ * f_blk v),
      hc.logLaw.mass, one_mul]
    have hcov := congrFun (congrFun hf.normalized b₁) b₂
    simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hf.centered, sub_zero,
      Matrix.one_apply] at hcov ⊢
    convert hcov using 1
    simp

theorem padFront_diffEntropy (r d_blk : ℕ) {f_blk : Vec d_blk → ℝ} (hf : LogConcaveDensity f_blk) :
    diffEntropy (padFront r d_blk f_blk) =
      diffEntropy (isoCubeDensity r) + diffEntropy f_blk := by
  have hc := isoCubeDensity_logConcave r
  have hmp := measurePreserving_coordSplitEquiv r d_blk
  have hident : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a * b) * Real.log (a * b) = (a * Real.log a) * b + a * (b * Real.log b) := by
    intro a b ha hb
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    · rcases hb.eq_or_lt with rfl | hb'
      · simp
      · rw [Real.log_mul ha'.ne' hb'.ne']; ring
  unfold diffEntropy LogConcaveEntropy278.entropy
  have heq : (∫ x : Vec (r + d_blk), padFront r d_blk f_blk x * Real.log (padFront r d_blk f_blk x)) =
      ∫ p : Vec r × Vec d_blk,
        ((isoCubeDensity r p.1 * Real.log (isoCubeDensity r p.1)) * f_blk p.2 +
         isoCubeDensity r p.1 * (f_blk p.2 * Real.log (f_blk p.2))) ∂(volume.prod volume) := by
    have hfn : (fun x : Vec (r + d_blk) =>
        padFront r d_blk f_blk x * Real.log (padFront r d_blk f_blk x)) =
        fun x =>
          (isoCubeDensity r (coordSplitEquiv r d_blk x).1 *
            Real.log (isoCubeDensity r (coordSplitEquiv r d_blk x).1)) *
            f_blk (coordSplitEquiv r d_blk x).2 +
          isoCubeDensity r (coordSplitEquiv r d_blk x).1 *
            (f_blk (coordSplitEquiv r d_blk x).2 * Real.log (f_blk (coordSplitEquiv r d_blk x).2)) := by
      funext x
      exact hident _ _ (hc.nonneg _) (hf.nonneg _)
    rw [hfn]
    exact hmp.integral_comp' (fun p : Vec r × Vec d_blk =>
      (isoCubeDensity r p.1 * Real.log (isoCubeDensity r p.1)) * f_blk p.2 +
      isoCubeDensity r p.1 * (f_blk p.2 * Real.log (f_blk p.2)))
  have hi1 : Integrable (fun p : Vec r × Vec d_blk =>
      (isoCubeDensity r p.1 * Real.log (isoCubeDensity r p.1)) * f_blk p.2)
      (volume.prod volume) :=
    hc.law.logInt.mul_prod hf.law.integrable
  have hi2 : Integrable (fun p : Vec r × Vec d_blk =>
      isoCubeDensity r p.1 * (f_blk p.2 * Real.log (f_blk p.2)))
      (volume.prod volume) :=
    hc.law.integrable.mul_prod hf.law.logInt
  rw [heq, integral_add hi1 hi2,
    integral_prod_mul (f := fun u : Vec r => isoCubeDensity r u * Real.log (isoCubeDensity r u)) (g := f_blk),
    integral_prod_mul (f := isoCubeDensity r) (g := fun v : Vec d_blk => f_blk v * Real.log (f_blk v)),
    hc.mass, hf.mass, mul_one, one_mul]
  ring

/-- Pushing a product density measure forward along `coordJoin` gives `densityMeasure (padFront ...)`. -/
theorem map_coordJoin_prod_densityMeasure (r d_blk : ℕ) {f_blk : Vec d_blk → ℝ}
    (hf : LogConcaveDensity f_blk) :
    ((LogConcaveEntropy278.densityMeasure volume (isoCubeDensity r)).prod
      (LogConcaveEntropy278.densityMeasure volume f_blk)).map
      (fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) =
      LogConcaveEntropy278.densityMeasure volume (padFront r d_blk f_blk) := by
  have hc := isoCubeDensity_logConcave r
  have hp := padFront_logConcave r d_blk hf
  have hmp := measurePreserving_coordSplitEquiv r d_blk
  have hjoin_meas : Measurable (fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) :=
    (continuous_coordJoin r d_blk).measurable
  have : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume (isoCubeDensity r)) :=
    densityMeasure_isProb hc
  have : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume f_blk) :=
    densityMeasure_isProb hf
  ext s hs
  rw [Measure.map_apply hjoin_meas hs]
  have hpre_meas : MeasurableSet ((fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s) :=
    hjoin_meas hs
  have hprod_eval : ((LogConcaveEntropy278.densityMeasure volume (isoCubeDensity r)).prod
      (LogConcaveEntropy278.densityMeasure volume f_blk))
      ((fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s) =
      ∫⁻ p in (fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s,
        ENNReal.ofReal (isoCubeDensity r p.1 * f_blk p.2) ∂(volume.prod volume) := by
    rw [Measure.prod_apply hpre_meas, ← lintegral_indicator hpre_meas]
    have hm_ind : Measurable (((fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s).indicator
        (fun p => ENNReal.ofReal (isoCubeDensity r p.1 * f_blk p.2))) :=
      (((hc.upper.measurable.comp measurable_fst).mul
        (hf.upper.measurable.comp measurable_snd)).ennreal_ofReal).indicator hpre_meas
    rw [lintegral_prod _ hm_ind.aemeasurable, LogConcaveEntropy278.densityMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hc.upper.measurable.ennreal_ofReal
        (measurable_measure_prodMk_left hpre_meas)]
    refine lintegral_congr fun u => ?_
    have hs_u : MeasurableSet (Prod.mk u ⁻¹' ((fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s)) :=
      measurable_prodMk_left hpre_meas
    change ENNReal.ofReal (isoCubeDensity r u) *
        (volume.withDensity fun x => ENNReal.ofReal (f_blk x))
          (Prod.mk u ⁻¹' ((fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s)) = _
    rw [withDensity_apply _ hs_u,
      ← lintegral_indicator hs_u,
      ← lintegral_const_mul _ (hf.upper.measurable.ennreal_ofReal.indicator hs_u)]
    refine lintegral_congr fun v => ?_
    by_cases huv : coordJoin u v ∈ s
    · have h1 : v ∈ Prod.mk u ⁻¹' ((fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s) := huv
      have h2 : (u, v) ∈ (fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s := huv
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, ENNReal.ofReal_mul (hc.nonneg u)]
    · have h1 : v ∉ Prod.mk u ⁻¹' ((fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s) := huv
      have h2 : (u, v) ∉ (fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s := huv
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]
  rw [hprod_eval, LogConcaveEntropy278.densityMeasure, withDensity_apply _ hs,
    ← lintegral_indicator hpre_meas, ← lintegral_indicator hs]
  have hmp_inv : MeasurePreserving (coordSplitEquiv r d_blk).symm (volume.prod volume) volume :=
    hmp.symm (coordSplitEquiv r d_blk)
  have hcomp := hmp_inv.lintegral_comp
    (f := s.indicator (fun x => ENNReal.ofReal (padFront r d_blk f_blk x)))
    ((hp.upper.measurable.ennreal_ofReal).indicator hs)
  rw [← hcomp]
  refine lintegral_congr fun ⟨u, v⟩ => ?_
  change Set.indicator ((fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s)
      (fun p => ENNReal.ofReal (isoCubeDensity r p.1 * f_blk p.2)) (u, v) =
    Set.indicator s (fun x => ENNReal.ofReal (padFront r d_blk f_blk x)) (coordJoin u v)
  by_cases huv : coordJoin u v ∈ s
  · have h2 : (u, v) ∈ (fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s := huv
    rw [Set.indicator_of_mem h2, Set.indicator_of_mem huv]
    simp [padFront, coordSplit_coordJoin]
  · have h2 : (u, v) ∉ (fun p : Vec r × Vec d_blk => coordJoin p.1 p.2) ⁻¹' s := huv
    rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem huv]

/-- Dimension-cast transfer helper (substitutes `n₁ = n₂` cleanly without `Fin.cast` boilerplate). -/
private theorem transfer_dim_witness {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {k : ℕ} {P_F : Matrix (Fin n₂) (Fin n₂) ℝ}
    {p : ℝ≥0∞} {w : ℝ} {dH : ℝ}
    (hw : ∀ (P' : Matrix (Fin n₁) (Fin n₁) ℝ), IsOrthProj P' k →
      ∃ (f g : Vec n₁ → ℝ) (π : Measure (Vec n₁ × Vec n₁)),
        IsotropicLogConcave f ∧ IsEvenDensity f ∧
        LogConcaveDensity g ∧ IsEvenDensity g ∧
        IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
        (∀ᵐ z ∂π, InRange P' (z.2 - z.1)) ∧
        lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
        diffEntropy g - diffEntropy f = dH)
    (hPF : IsOrthProj P_F k) :
    ∃ (f g : Vec n₂ → ℝ) (π : Measure (Vec n₂ × Vec n₂)),
      IsotropicLogConcave f ∧ IsEvenDensity f ∧
      LogConcaveDensity g ∧ IsEvenDensity g ∧
      IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
      (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
      lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
      diffEntropy g - diffEntropy f = dH := by
  subst h
  exact hw P_F hPF

private theorem transfer_dim_witness_iso {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {k : ℕ} {P_F : Matrix (Fin n₂) (Fin n₂) ℝ}
    {p : ℝ≥0∞} {w : ℝ} {dH : ℝ}
    (hw : ∀ (P' : Matrix (Fin n₁) (Fin n₁) ℝ), IsOrthProj P' k →
      ∃ (f g : Vec n₁ → ℝ) (π : Measure (Vec n₁ × Vec n₁)),
        IsotropicLogConcave f ∧ IsEvenDensity f ∧
        IsotropicLogConcave g ∧ IsEvenDensity g ∧
        IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
        (∀ᵐ z ∂π, InRange P' (z.2 - z.1)) ∧
        lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
        diffEntropy g - diffEntropy f = dH)
    (hPF : IsOrthProj P_F k) :
    ∃ (f g : Vec n₂ → ℝ) (π : Measure (Vec n₂ × Vec n₂)),
      IsotropicLogConcave f ∧ IsEvenDensity f ∧
      IsotropicLogConcave g ∧ IsEvenDensity g ∧
      IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
      (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
      lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
      diffEntropy g - diffEntropy f = dH := by
  subst h
  exact hw P_F hPF

/-- Core embedding: pad `(f_blk, g_blk, π_blk)` on `Vec (k * m' + k)` with `r` unchanged
isotropic cube coordinates and rotate `diagLastProj (r + k * m') k` onto any rank-`k`
orthogonal projection `P_F` on `Vec n` (`r + (k * m' + k) = n`). -/
theorem embed_blocks_to_subspace_general {n k m' r : ℕ}
    (hdim : r + (k * m' + k) = n)
    {P_F : Matrix (Fin n) (Fin n) ℝ} (hPF : IsOrthProj P_F k)
    {p : ℝ≥0∞} {w : ℝ}
    {f_blk g_blk : Vec (k * m' + k) → ℝ}
    {π_blk : Measure (Vec (k * m' + k) × Vec (k * m' + k))}
    (hf : IsotropicLogConcave f_blk) (hf_even : IsEvenDensity f_blk)
    (hg : LogConcaveDensity g_blk) (hg_even : IsEvenDensity g_blk)
    (hπ : IsCoupling π_blk f_blk (LogConcaveEntropy278.densityMeasure volume g_blk))
    (hrange : ∀ᵐ u ∂π_blk, InRange (diagLastProj (k * m') k) (u.2 - u.1))
    (hdisp : lpDispNorm p π_blk (fun u => u.2 - u.1) ≤ ENNReal.ofReal w) :
    ∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
      IsotropicLogConcave f ∧ IsEvenDensity f ∧
      LogConcaveDensity g ∧ IsEvenDensity g ∧
      IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
      (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
      lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
      diffEntropy g - diffEntropy f = diffEntropy g_blk - diffEntropy f_blk := by
  -- Step 1: Pad in front with `isoCubeDensity r` on `Vec (r + (k * m' + k))`.
  let f_pad := padFront r (k * m' + k) f_blk
  let g_pad := padFront r (k * m' + k) g_blk
  have hf_pad : IsotropicLogConcave f_pad := padFront_isotropic r _ hf
  have hf_pad_even : IsEvenDensity f_pad := padFront_even r _ hf_even
  have hg_pad : LogConcaveDensity g_pad := padFront_logConcave r _ hg
  have hg_pad_even : IsEvenDensity g_pad := padFront_even r _ hg_even
  have hdH_pad : diffEntropy g_pad - diffEntropy f_pad = diffEntropy g_blk - diffEntropy f_blk := by
    rw [padFront_diffEntropy r _ hg, padFront_diffEntropy r _ hf.logLaw]; ring
  let μ_r := LogConcaveEntropy278.densityMeasure volume (isoCubeDensity r)
  haveI : IsProbabilityMeasure μ_r := densityMeasure_isProb (isoCubeDensity_logConcave r)
  haveI : IsProbabilityMeasure π_blk := hπ.prob
  let Φ_pad : Vec r × (Vec (k * m' + k) × Vec (k * m' + k)) →
      Vec (r + (k * m' + k)) × Vec (r + (k * m' + k)) :=
    fun t => (coordJoin t.1 t.2.1, coordJoin t.1 t.2.2)
  have hΦ_pad_cont : Continuous Φ_pad :=
    ((continuous_coordJoin r _).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_coordJoin r _).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  let π_pad := (μ_r.prod π_blk).map Φ_pad
  have : IsProbabilityMeasure π_pad := isProb_map hΦ_pad_cont.measurable.aemeasurable
  have hπ_pad : IsCoupling π_pad f_pad (LogConcaveEntropy278.densityMeasure volume g_pad) := by
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Measure.map_map continuous_fst.measurable hΦ_pad_cont.measurable]
      have hcomp : Prod.fst ∘ Φ_pad =
          (fun p : Vec r × Vec (k * m' + k) => coordJoin p.1 p.2) ∘
            (Prod.map id Prod.fst) := rfl
      rw [hcomp, ← Measure.map_map (continuous_coordJoin r _).measurable
        (measurable_id.prodMap continuous_fst.measurable),
        ← Measure.map_prod_map _ _ measurable_id continuous_fst.measurable,
        Measure.map_id, hπ.fst]
      exact map_coordJoin_prod_densityMeasure r _ hf.logLaw
    · rw [Measure.map_map continuous_snd.measurable hΦ_pad_cont.measurable]
      have hcomp : Prod.snd ∘ Φ_pad =
          (fun p : Vec r × Vec (k * m' + k) => coordJoin p.1 p.2) ∘
            (Prod.map id Prod.snd) := rfl
      rw [hcomp, ← Measure.map_map (continuous_coordJoin r _).measurable
        (measurable_id.prodMap continuous_snd.measurable),
        ← Measure.map_prod_map _ _ measurable_id continuous_snd.measurable,
        Measure.map_id, hπ.snd]
      exact map_coordJoin_prod_densityMeasure r _ hg
  have hdisp_pad : lpDispNorm p π_pad (fun z => z.2 - z.1) ≤ ENNReal.ofReal w := by
    have hcont_norm : Continuous (fun z : Vec (r + (k * m' + k)) × Vec (r + (k * m' + k)) =>
        euclidNorm (z.2 - z.1)) :=
      continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)
    have hnorm_eq : ∀ t : Vec r × (Vec (k * m' + k) × Vec (k * m' + k)),
        euclidNorm ((Φ_pad t).2 - (Φ_pad t).1) = euclidNorm (t.2.2 - t.2.1) := by
      intro ⟨u, x, y⟩
      apply congrArg Real.sqrt
      change (∑ i : Fin (r + (k * m' + k)), (coordJoin u y i - coordJoin u x i) ^ 2) =
        ∑ j : Fin (k * m' + k), (y j - x j) ^ 2
      rw [Fin.sum_univ_add]
      have h1 : (∑ i : Fin r, (coordJoin u y (Fin.castAdd _ i) - coordJoin u x (Fin.castAdd _ i)) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [coordJoin, Fin.append_left]
      have h2 : (∑ j : Fin (k * m' + k),
          (coordJoin u y (Fin.natAdd r j) - coordJoin u x (Fin.natAdd r j)) ^ 2) =
          ∑ j : Fin (k * m' + k), (y j - x j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [coordJoin, Fin.append_right]
      rw [h1, zero_add, h2]
    rw [lpDispNorm, eLpNorm_map_measure hcont_norm.aestronglyMeasurable hΦ_pad_cont.measurable.aemeasurable]
    have hcomp_eq : (fun z : Vec (r + (k * m' + k)) × Vec (r + (k * m' + k)) =>
        euclidNorm (z.2 - z.1)) ∘ Φ_pad =
        (fun v : Vec (k * m' + k) × Vec (k * m' + k) => euclidNorm (v.2 - v.1)) ∘ Prod.snd := by
      funext t; exact hnorm_eq t
    have hmeas_v : AEStronglyMeasurable
        (fun v : Vec (k * m' + k) × Vec (k * m' + k) => euclidNorm (v.2 - v.1))
        ((μ_r.prod π_blk).map Prod.snd) :=
      (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
    rw [hcomp_eq, ← eLpNorm_map_measure hmeas_v continuous_snd.measurable.aemeasurable,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact hdisp
  have hrange_pad : ∀ᵐ z ∂π_pad, ∀ i : Fin (r + (k * m' + k)),
      i.val < r + k * m' → (z.2 - z.1) i = 0 := by
    rw [ae_map_iff hΦ_pad_cont.measurable.aemeasurable]
    · have hae : ∀ᵐ t ∂(μ_r.prod π_blk), InRange (diagLastProj (k * m') k) (t.2.2 - t.2.1) :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hrange
      filter_upwards [hae] with ⟨u, x, y⟩ hxy i hi
      rw [inRange_diagLastProj_iff] at hxy
      change coordJoin u y i - coordJoin u x i = 0
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i hi
      · intro _; simp [coordJoin, Fin.append_left]
      · intro hb
        simp only [Fin.val_natAdd] at hb
        have hlt : b.val < k * m' := by omega
        have hb_eq : b = Fin.castAdd k ⟨b.val, hlt⟩ := by ext; simp
        simp only [coordJoin, Fin.append_right]
        rw [hb_eq]
        exact hxy ⟨b.val, hlt⟩
    · have hclosed : IsClosed {z : Vec (r + (k * m' + k)) × Vec (r + (k * m' + k)) |
          ∀ i : Fin (r + (k * m' + k)), i.val < r + k * m' → (z.2 - z.1) i = 0} := by
        have : {z : Vec (r + (k * m' + k)) × Vec (r + (k * m' + k)) |
            ∀ i : Fin (r + (k * m' + k)), i.val < r + k * m' → (z.2 - z.1) i = 0} =
            ⋂ i : {i : Fin (r + (k * m' + k)) // i.val < r + k * m'},
              {z | (z.2 - z.1) i.1 = 0} := by ext z; simp
        rw [this]
        exact isClosed_iInter fun i =>
          isClosed_eq ((continuous_apply i.1).comp (continuous_snd.sub continuous_fst)) continuous_const
      exact hclosed.measurableSet
  -- Step 2: Reassociate `r + (k * m' + k) = (r + k * m') + k = n` and rotate onto `P_F`!
  have hassoc : r + (k * m' + k) = (r + k * m') + k := (Nat.add_assoc r (k * m') k).symm
  have hmain : ∀ (P' : Matrix (Fin ((r + k * m') + k)) (Fin ((r + k * m') + k)) ℝ),
      IsOrthProj P' k →
      ∃ (f g : Vec ((r + k * m') + k) → ℝ) (π : Measure (Vec ((r + k * m') + k) × Vec ((r + k * m') + k))),
        IsotropicLogConcave f ∧ IsEvenDensity f ∧
        LogConcaveDensity g ∧ IsEvenDensity g ∧
        IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
        (∀ᵐ z ∂π, InRange P' (z.2 - z.1)) ∧
        lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
        diffEntropy g - diffEntropy f = diffEntropy g_blk - diffEntropy f_blk := by
    -- Transfer `(f_pad, g_pad, π_pad)` along `hassoc` via `cast`!
    have hstep_assoc : ∃ (f₀ g₀ : Vec ((r + k * m') + k) → ℝ)
        (π₀ : Measure (Vec ((r + k * m') + k) × Vec ((r + k * m') + k))),
        IsotropicLogConcave f₀ ∧ IsEvenDensity f₀ ∧
        LogConcaveDensity g₀ ∧ IsEvenDensity g₀ ∧
        IsCoupling π₀ f₀ (LogConcaveEntropy278.densityMeasure volume g₀) ∧
        (∀ᵐ z ∂π₀, InRange (diagLastProj (r + k * m') k) (z.2 - z.1)) ∧
        lpDispNorm p π₀ (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
        diffEntropy g₀ - diffEntropy f₀ = diffEntropy g_blk - diffEntropy f_blk := by
      have hcast : ∀ {a b : ℕ} (hab : a = b) (d_cut : ℕ)
          (f₁ g₁ : Vec a → ℝ) (π₁ : Measure (Vec a × Vec a)),
          IsotropicLogConcave f₁ → IsEvenDensity f₁ →
          LogConcaveDensity g₁ → IsEvenDensity g₁ →
          IsCoupling π₁ f₁ (LogConcaveEntropy278.densityMeasure volume g₁) →
          (∀ᵐ z ∂π₁, ∀ i : Fin a, i.val < d_cut → (z.2 - z.1) i = 0) →
          lpDispNorm p π₁ (fun z => z.2 - z.1) ≤ ENNReal.ofReal w →
          diffEntropy g₁ - diffEntropy f₁ = diffEntropy g_blk - diffEntropy f_blk →
          ∃ (f₂ g₂ : Vec b → ℝ) (π₂ : Measure (Vec b × Vec b)),
            IsotropicLogConcave f₂ ∧ IsEvenDensity f₂ ∧
            LogConcaveDensity g₂ ∧ IsEvenDensity g₂ ∧
            IsCoupling π₂ f₂ (LogConcaveEntropy278.densityMeasure volume g₂) ∧
            (∀ᵐ z ∂π₂, ∀ i : Fin b, i.val < d_cut → (z.2 - z.1) i = 0) ∧
            lpDispNorm p π₂ (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
            diffEntropy g₂ - diffEntropy f₂ = diffEntropy g_blk - diffEntropy f_blk := by
        rintro a b rfl d_cut f₁ g₁ π₁ h1 h2 h3 h4 h5 h6 h7 h8
        exact ⟨f₁, g₁, π₁, h1, h2, h3, h4, h5, h6, h7, h8⟩
      obtain ⟨f₀, g₀, π₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        hcast hassoc (r + k * m') f_pad g_pad π_pad hf_pad hf_pad_even hg_pad hg_pad_even
          hπ_pad hrange_pad hdisp_pad hdH_pad
      refine ⟨f₀, g₀, π₀, h1, h2, h3, h4, h5, ?_, h7, h8⟩
      filter_upwards [h6] with z hz
      rw [inRange_diagLastProj_iff]
      intro i; exact hz (Fin.castAdd k i) i.isLt
    obtain ⟨f₀, g₀, π₀, hf₀, hf₀_e, hg₀, hg₀_e, hπ₀, hr₀, hd₀, hdH₀⟩ := hstep_assoc
    intro P' hP'
    obtain ⟨U, hU_orth, hU_diag⟩ := exists_orth_diag_proj hP'
    let Q := U.transpose
    have hQ_orth : IsOrthogonalMatrix Q := orth_transpose hU_orth
    have hPQ : P' * Q = Q * diagLastProj (r + k * m') k := by
      calc P' * Q = (U.transpose * U) * P' * U.transpose := by
            rw [hU_orth, Matrix.one_mul]
        _ = Q * (U * P' * U.transpose) := by
            simp only [Q, Matrix.mul_assoc]
        _ = Q * diagLastProj (r + k * m') k := by rw [hU_diag]
    haveI : IsProbabilityMeasure π₀ := hπ₀.prob
    let Φ_rot : Vec ((r + k * m') + k) × Vec ((r + k * m') + k) →
        Vec ((r + k * m') + k) × Vec ((r + k * m') + k) :=
      fun z => (Q.mulVec z.1, Q.mulVec z.2)
    have hQ_cont : Continuous Q.mulVec := Q.mulVecLin.continuous_of_finiteDimensional
    have hΦ_rot_cont : Continuous Φ_rot :=
      (hQ_cont.comp continuous_fst).prodMk (hQ_cont.comp continuous_snd)
    let π := π₀.map Φ_rot
    have : IsProbabilityMeasure π := isProb_map hΦ_rot_cont.measurable.aemeasurable
    have hmap_rot : ∀ {h : Vec ((r + k * m') + k) → ℝ}, LogConcaveDensity h →
        (LogConcaveEntropy278.densityMeasure volume h).map Q.mulVec =
          LogConcaveEntropy278.densityMeasure volume (rotateDensity Q h) := by
      intro h hh
      have h1 := LogConcaveEntropy278.Affine.map_withDensity hQ_orth.toLinearEquiv 0 hh.law
      have hfun : (fun x : Vec ((r + k * m') + k) => hQ_orth.toLinearEquiv x + 0) = Q.mulVec := by
        funext x; simp [IsOrthogonalMatrix.toLinearEquiv]
      rw [hfun, ← hQ_orth.rotateDensity_eq_transform] at h1
      exact h1
    refine ⟨rotateDensity Q f₀, rotateDensity Q g₀, π,
      hQ_orth.rotateDensity_isotropic hf₀, orth_even_rotateDensity hf₀_e,
      hQ_orth.rotateDensity_logConcave hg₀, orth_even_rotateDensity hg₀_e,
      ⟨inferInstance, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Measure.map_map continuous_fst.measurable hΦ_rot_cont.measurable]
      have hcomp : Prod.fst ∘ Φ_rot = Q.mulVec ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hQ_cont.measurable continuous_fst.measurable, hπ₀.fst]
      exact hmap_rot hf₀.logLaw
    · rw [Measure.map_map continuous_snd.measurable hΦ_rot_cont.measurable]
      have hcomp : Prod.snd ∘ Φ_rot = Q.mulVec ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map hQ_cont.measurable continuous_snd.measurable, hπ₀.snd]
      exact hmap_rot hg₀
    · rw [ae_map_iff hΦ_rot_cont.measurable.aemeasurable]
      · filter_upwards [hr₀] with z hz
        change P'.mulVec (Q.mulVec z.2 - Q.mulVec z.1) = Q.mulVec z.2 - Q.mulVec z.1
        rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPQ, ← Matrix.mulVec_mulVec, hz]
      · exact (isClosed_eq (P'.mulVecLin.continuous_of_finiteDimensional.comp
          (continuous_snd.sub continuous_fst)) (continuous_snd.sub continuous_fst)).measurableSet
    · dsimp only [π]
      have hmeas_n : AEStronglyMeasurable
          (fun z : Vec ((r + k * m') + k) × Vec ((r + k * m') + k) => euclidNorm (z.2 - z.1))
          (π₀.map Φ_rot) :=
        (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
      rw [lpDispNorm_map_eq hΦ_rot_cont.measurable hmeas_n
        (fun z => by
          change euclidNorm (Q.mulVec z.2 - Q.mulVec z.1) = euclidNorm (z.2 - z.1)
          rw [← Matrix.mulVec_sub, orth_euclidNorm_mulVec hQ_orth])]
      exact hd₀
    · rw [hQ_orth.rotateDensity_diffEntropy hg₀, hQ_orth.rotateDensity_diffEntropy hf₀.logLaw, hdH₀]
  exact transfer_dim_witness (hassoc.symm.trans hdim) hmain hPF

/-- Isotropic-target version of `embed_blocks_to_subspace_general`. -/
theorem embed_blocks_to_subspace_isotropic {n k m' r : ℕ}
    (hdim : r + (k * m' + k) = n)
    {P_F : Matrix (Fin n) (Fin n) ℝ} (hPF : IsOrthProj P_F k)
    {p : ℝ≥0∞} {w : ℝ}
    {f_blk g_blk : Vec (k * m' + k) → ℝ}
    {π_blk : Measure (Vec (k * m' + k) × Vec (k * m' + k))}
    (hf : IsotropicLogConcave f_blk) (hf_even : IsEvenDensity f_blk)
    (hg : IsotropicLogConcave g_blk) (hg_even : IsEvenDensity g_blk)
    (hπ : IsCoupling π_blk f_blk (LogConcaveEntropy278.densityMeasure volume g_blk))
    (hrange : ∀ᵐ u ∂π_blk, InRange (diagLastProj (k * m') k) (u.2 - u.1))
    (hdisp : lpDispNorm p π_blk (fun u => u.2 - u.1) ≤ ENNReal.ofReal w) :
    ∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
      IsotropicLogConcave f ∧ IsEvenDensity f ∧
      IsotropicLogConcave g ∧ IsEvenDensity g ∧
      IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
      (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
      lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
      diffEntropy g - diffEntropy f = diffEntropy g_blk - diffEntropy f_blk := by
  let f_pad := padFront r (k * m' + k) f_blk
  let g_pad := padFront r (k * m' + k) g_blk
  have hf_pad : IsotropicLogConcave f_pad := padFront_isotropic r _ hf
  have hf_pad_even : IsEvenDensity f_pad := padFront_even r _ hf_even
  have hg_pad : IsotropicLogConcave g_pad := padFront_isotropic r _ hg
  have hg_pad_even : IsEvenDensity g_pad := padFront_even r _ hg_even
  have hdH_pad : diffEntropy g_pad - diffEntropy f_pad = diffEntropy g_blk - diffEntropy f_blk := by
    rw [padFront_diffEntropy r _ hg.logLaw, padFront_diffEntropy r _ hf.logLaw]; ring
  let μ_r := LogConcaveEntropy278.densityMeasure volume (isoCubeDensity r)
  haveI : IsProbabilityMeasure μ_r := densityMeasure_isProb (isoCubeDensity_logConcave r)
  haveI : IsProbabilityMeasure π_blk := hπ.prob
  let Φ_pad : Vec r × (Vec (k * m' + k) × Vec (k * m' + k)) →
      Vec (r + (k * m' + k)) × Vec (r + (k * m' + k)) :=
    fun t => (coordJoin t.1 t.2.1, coordJoin t.1 t.2.2)
  have hΦ_pad_cont : Continuous Φ_pad :=
    ((continuous_coordJoin r _).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_coordJoin r _).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  let π_pad := (μ_r.prod π_blk).map Φ_pad
  have : IsProbabilityMeasure π_pad := isProb_map hΦ_pad_cont.measurable.aemeasurable
  have hπ_pad : IsCoupling π_pad f_pad (LogConcaveEntropy278.densityMeasure volume g_pad) := by
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Measure.map_map continuous_fst.measurable hΦ_pad_cont.measurable]
      have hcomp : Prod.fst ∘ Φ_pad =
          (fun p : Vec r × Vec (k * m' + k) => coordJoin p.1 p.2) ∘ (Prod.map id Prod.fst) := rfl
      rw [hcomp, ← Measure.map_map (continuous_coordJoin r _).measurable
        (measurable_id.prodMap continuous_fst.measurable),
        ← Measure.map_prod_map _ _ measurable_id continuous_fst.measurable,
        Measure.map_id, hπ.fst]
      exact map_coordJoin_prod_densityMeasure r _ hf.logLaw
    · rw [Measure.map_map continuous_snd.measurable hΦ_pad_cont.measurable]
      have hcomp : Prod.snd ∘ Φ_pad =
          (fun p : Vec r × Vec (k * m' + k) => coordJoin p.1 p.2) ∘ (Prod.map id Prod.snd) := rfl
      rw [hcomp, ← Measure.map_map (continuous_coordJoin r _).measurable
        (measurable_id.prodMap continuous_snd.measurable),
        ← Measure.map_prod_map _ _ measurable_id continuous_snd.measurable,
        Measure.map_id, hπ.snd]
      exact map_coordJoin_prod_densityMeasure r _ hg.logLaw
  have hdisp_pad : lpDispNorm p π_pad (fun z => z.2 - z.1) ≤ ENNReal.ofReal w := by
    have hcont_norm : Continuous (fun z : Vec (r + (k * m' + k)) × Vec (r + (k * m' + k)) =>
        euclidNorm (z.2 - z.1)) :=
      continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)
    have hnorm_eq : ∀ t : Vec r × (Vec (k * m' + k) × Vec (k * m' + k)),
        euclidNorm ((Φ_pad t).2 - (Φ_pad t).1) = euclidNorm (t.2.2 - t.2.1) := by
      intro ⟨u, x, y⟩
      apply congrArg Real.sqrt
      change (∑ i : Fin (r + (k * m' + k)), (coordJoin u y i - coordJoin u x i) ^ 2) =
        ∑ j : Fin (k * m' + k), (y j - x j) ^ 2
      rw [Fin.sum_univ_add]
      have h1 : (∑ i : Fin r, (coordJoin u y (Fin.castAdd _ i) - coordJoin u x (Fin.castAdd _ i)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [coordJoin, Fin.append_left]
      have h2 : (∑ j : Fin (k * m' + k),
          (coordJoin u y (Fin.natAdd r j) - coordJoin u x (Fin.natAdd r j)) ^ 2) =
          ∑ j : Fin (k * m' + k), (y j - x j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by simp [coordJoin, Fin.append_right]
      rw [h1, zero_add, h2]
    rw [lpDispNorm, eLpNorm_map_measure hcont_norm.aestronglyMeasurable hΦ_pad_cont.measurable.aemeasurable]
    have hcomp_eq : (fun z : Vec (r + (k * m' + k)) × Vec (r + (k * m' + k)) =>
        euclidNorm (z.2 - z.1)) ∘ Φ_pad =
        (fun v : Vec (k * m' + k) × Vec (k * m' + k) => euclidNorm (v.2 - v.1)) ∘ Prod.snd := by
      funext t; exact hnorm_eq t
    have hmeas_v : AEStronglyMeasurable
        (fun v : Vec (k * m' + k) × Vec (k * m' + k) => euclidNorm (v.2 - v.1))
        ((μ_r.prod π_blk).map Prod.snd) :=
      (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
    rw [hcomp_eq, ← eLpNorm_map_measure hmeas_v continuous_snd.measurable.aemeasurable,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact hdisp
  have hrange_pad : ∀ᵐ z ∂π_pad, ∀ i : Fin (r + (k * m' + k)),
      i.val < r + k * m' → (z.2 - z.1) i = 0 := by
    rw [ae_map_iff hΦ_pad_cont.measurable.aemeasurable]
    · have hae : ∀ᵐ t ∂(μ_r.prod π_blk), InRange (diagLastProj (k * m') k) (t.2.2 - t.2.1) :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hrange
      filter_upwards [hae] with ⟨u, x, y⟩ hxy i hi
      rw [inRange_diagLastProj_iff] at hxy
      change coordJoin u y i - coordJoin u x i = 0
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i hi
      · intro _; simp [coordJoin, Fin.append_left]
      · intro hb
        simp only [Fin.val_natAdd] at hb
        have hlt : b.val < k * m' := by omega
        have hb_eq : b = Fin.castAdd k ⟨b.val, hlt⟩ := by ext; simp
        simp only [coordJoin, Fin.append_right]; rw [hb_eq]; exact hxy ⟨b.val, hlt⟩
    · have hclosed : IsClosed {z : Vec (r + (k * m' + k)) × Vec (r + (k * m' + k)) |
          ∀ i : Fin (r + (k * m' + k)), i.val < r + k * m' → (z.2 - z.1) i = 0} := by
        have : {z : Vec (r + (k * m' + k)) × Vec (r + (k * m' + k)) |
            ∀ i : Fin (r + (k * m' + k)), i.val < r + k * m' → (z.2 - z.1) i = 0} =
            ⋂ i : {i : Fin (r + (k * m' + k)) // i.val < r + k * m'},
              {z | (z.2 - z.1) i.1 = 0} := by ext z; simp
        rw [this]
        exact isClosed_iInter fun i =>
          isClosed_eq ((continuous_apply i.1).comp (continuous_snd.sub continuous_fst)) continuous_const
      exact hclosed.measurableSet
  have hassoc : r + (k * m' + k) = (r + k * m') + k := (Nat.add_assoc r (k * m') k).symm
  have hmain : ∀ (P' : Matrix (Fin ((r + k * m') + k)) (Fin ((r + k * m') + k)) ℝ),
      IsOrthProj P' k →
      ∃ (f g : Vec ((r + k * m') + k) → ℝ) (π : Measure (Vec ((r + k * m') + k) × Vec ((r + k * m') + k))),
        IsotropicLogConcave f ∧ IsEvenDensity f ∧
        IsotropicLogConcave g ∧ IsEvenDensity g ∧
        IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
        (∀ᵐ z ∂π, InRange P' (z.2 - z.1)) ∧
        lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
        diffEntropy g - diffEntropy f = diffEntropy g_blk - diffEntropy f_blk := by
    have hstep_assoc : ∃ (f₀ g₀ : Vec ((r + k * m') + k) → ℝ)
        (π₀ : Measure (Vec ((r + k * m') + k) × Vec ((r + k * m') + k))),
        IsotropicLogConcave f₀ ∧ IsEvenDensity f₀ ∧
        IsotropicLogConcave g₀ ∧ IsEvenDensity g₀ ∧
        IsCoupling π₀ f₀ (LogConcaveEntropy278.densityMeasure volume g₀) ∧
        (∀ᵐ z ∂π₀, InRange (diagLastProj (r + k * m') k) (z.2 - z.1)) ∧
        lpDispNorm p π₀ (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
        diffEntropy g₀ - diffEntropy f₀ = diffEntropy g_blk - diffEntropy f_blk := by
      have hcast : ∀ {a b : ℕ} (hab : a = b) (d_cut : ℕ)
          (f₁ g₁ : Vec a → ℝ) (π₁ : Measure (Vec a × Vec a)),
          IsotropicLogConcave f₁ → IsEvenDensity f₁ →
          IsotropicLogConcave g₁ → IsEvenDensity g₁ →
          IsCoupling π₁ f₁ (LogConcaveEntropy278.densityMeasure volume g₁) →
          (∀ᵐ z ∂π₁, ∀ i : Fin a, i.val < d_cut → (z.2 - z.1) i = 0) →
          lpDispNorm p π₁ (fun z => z.2 - z.1) ≤ ENNReal.ofReal w →
          diffEntropy g₁ - diffEntropy f₁ = diffEntropy g_blk - diffEntropy f_blk →
          ∃ (f₂ g₂ : Vec b → ℝ) (π₂ : Measure (Vec b × Vec b)),
            IsotropicLogConcave f₂ ∧ IsEvenDensity f₂ ∧
            IsotropicLogConcave g₂ ∧ IsEvenDensity g₂ ∧
            IsCoupling π₂ f₂ (LogConcaveEntropy278.densityMeasure volume g₂) ∧
            (∀ᵐ z ∂π₂, ∀ i : Fin b, i.val < d_cut → (z.2 - z.1) i = 0) ∧
            lpDispNorm p π₂ (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
            diffEntropy g₂ - diffEntropy f₂ = diffEntropy g_blk - diffEntropy f_blk := by
        rintro a b rfl d_cut f₁ g₁ π₁ h1 h2 h3 h4 h5 h6 h7 h8
        exact ⟨f₁, g₁, π₁, h1, h2, h3, h4, h5, h6, h7, h8⟩
      obtain ⟨f₀, g₀, π₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        hcast hassoc (r + k * m') f_pad g_pad π_pad hf_pad hf_pad_even hg_pad hg_pad_even
          hπ_pad hrange_pad hdisp_pad hdH_pad
      refine ⟨f₀, g₀, π₀, h1, h2, h3, h4, h5, ?_, h7, h8⟩
      filter_upwards [h6] with z hz
      rw [inRange_diagLastProj_iff]
      intro i; exact hz (Fin.castAdd k i) i.isLt
    obtain ⟨f₀, g₀, π₀, hf₀, hf₀_e, hg₀, hg₀_e, hπ₀, hr₀, hd₀, hdH₀⟩ := hstep_assoc
    intro P' hP'
    obtain ⟨U, hU_orth, hU_diag⟩ := exists_orth_diag_proj hP'
    let Q := U.transpose
    have hQ_orth : IsOrthogonalMatrix Q := orth_transpose hU_orth
    have hPQ : P' * Q = Q * diagLastProj (r + k * m') k := by
      calc P' * Q = (U.transpose * U) * P' * U.transpose := by rw [hU_orth, Matrix.one_mul]
        _ = Q * (U * P' * U.transpose) := by simp only [Q, Matrix.mul_assoc]
        _ = Q * diagLastProj (r + k * m') k := by rw [hU_diag]
    haveI : IsProbabilityMeasure π₀ := hπ₀.prob
    let Φ_rot : Vec ((r + k * m') + k) × Vec ((r + k * m') + k) →
        Vec ((r + k * m') + k) × Vec ((r + k * m') + k) :=
      fun z => (Q.mulVec z.1, Q.mulVec z.2)
    have hQ_cont : Continuous Q.mulVec := Q.mulVecLin.continuous_of_finiteDimensional
    have hΦ_rot_cont : Continuous Φ_rot :=
      (hQ_cont.comp continuous_fst).prodMk (hQ_cont.comp continuous_snd)
    let π := π₀.map Φ_rot
    have : IsProbabilityMeasure π := isProb_map hΦ_rot_cont.measurable.aemeasurable
    have hmap_rot : ∀ {h : Vec ((r + k * m') + k) → ℝ}, LogConcaveDensity h →
        (LogConcaveEntropy278.densityMeasure volume h).map Q.mulVec =
          LogConcaveEntropy278.densityMeasure volume (rotateDensity Q h) := by
      intro h hh
      have h1 := LogConcaveEntropy278.Affine.map_withDensity hQ_orth.toLinearEquiv 0 hh.law
      have hfun : (fun x : Vec ((r + k * m') + k) => hQ_orth.toLinearEquiv x + 0) = Q.mulVec := by
        funext x; simp [IsOrthogonalMatrix.toLinearEquiv]
      rw [hfun, ← hQ_orth.rotateDensity_eq_transform] at h1
      exact h1
    refine ⟨rotateDensity Q f₀, rotateDensity Q g₀, π,
      hQ_orth.rotateDensity_isotropic hf₀, orth_even_rotateDensity hf₀_e,
      hQ_orth.rotateDensity_isotropic hg₀, orth_even_rotateDensity hg₀_e,
      ⟨inferInstance, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Measure.map_map continuous_fst.measurable hΦ_rot_cont.measurable]
      have hcomp : Prod.fst ∘ Φ_rot = Q.mulVec ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hQ_cont.measurable continuous_fst.measurable, hπ₀.fst]
      exact hmap_rot hf₀.logLaw
    · rw [Measure.map_map continuous_snd.measurable hΦ_rot_cont.measurable]
      have hcomp : Prod.snd ∘ Φ_rot = Q.mulVec ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map hQ_cont.measurable continuous_snd.measurable, hπ₀.snd]
      exact hmap_rot hg₀.logLaw
    · rw [ae_map_iff hΦ_rot_cont.measurable.aemeasurable]
      · filter_upwards [hr₀] with z hz
        change P'.mulVec (Q.mulVec z.2 - Q.mulVec z.1) = Q.mulVec z.2 - Q.mulVec z.1
        rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPQ, ← Matrix.mulVec_mulVec, hz]
      · exact (isClosed_eq (P'.mulVecLin.continuous_of_finiteDimensional.comp
          (continuous_snd.sub continuous_fst)) (continuous_snd.sub continuous_fst)).measurableSet
    · dsimp only [π]
      have hmeas_n : AEStronglyMeasurable
          (fun z : Vec ((r + k * m') + k) × Vec ((r + k * m') + k) => euclidNorm (z.2 - z.1))
          (π₀.map Φ_rot) :=
        (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
      rw [lpDispNorm_map_eq hΦ_rot_cont.measurable hmeas_n
        (fun z => by
          change euclidNorm (Q.mulVec z.2 - Q.mulVec z.1) = euclidNorm (z.2 - z.1)
          rw [← Matrix.mulVec_sub, orth_euclidNorm_mulVec hQ_orth])]
      exact hd₀
    · rw [hQ_orth.rotateDensity_diffEntropy hg₀.logLaw, hQ_orth.rotateDensity_diffEntropy hf₀.logLaw, hdH₀]
  exact transfer_dim_witness_iso (hassoc.symm.trans hdim) hmain hPF

/-! ## `k`-block coordinate equivalence, symmetries, and diagonal whitening -/

/-- Reference product Lebesgue measure on `Fin k → Vec m' × ℝ`. -/
def blocksMeasure (k m' : ℕ) : Measure (Fin k → Vec m' × ℝ) :=
  Measure.pi fun _ : Fin k => (volume : Measure (Vec m')).prod volume

/-- Linear equivalence rearranging `k` blocks `(y_i, z_i) ∈ Vec m' × ℝ` into `Vec (k * m' + k)`
with all `k * m'` transverse coordinates first and all `k` axial coordinates last. -/
def blocksLinearEquiv (k m' : ℕ) : (Fin k → Vec m' × ℝ) ≃ₗ[ℝ] Vec (k * m' + k) where
  toFun u := coordJoin (fun idx : Fin (k * m') =>
    let p := finProdFinEquiv.symm idx
    (u p.1).1 p.2) (fun i : Fin k => (u i).2)
  invFun x i := (fun j : Fin m' => (coordSplit (k * m') k x).1 (finProdFinEquiv (i, j)),
    (coordSplit (k * m') k x).2 i)
  map_add' u v := by
    funext idx
    refine Fin.addCases (fun a => ?_) (fun b => ?_) idx <;>
      simp [coordJoin, Fin.append_left, Fin.append_right]
  map_smul' c u := by
    funext idx
    refine Fin.addCases (fun a => ?_) (fun b => ?_) idx <;>
      simp [coordJoin, Fin.append_left, Fin.append_right]
  left_inv u := by
    funext i; ext j
    · simp only [coordSplit_coordJoin, Equiv.symm_apply_apply]
    · simp only [coordSplit_coordJoin]
  right_inv x := by
    funext idx
    refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
    · simp only [coordJoin, Fin.append_left, Prod.mk.eta, Equiv.apply_symm_apply,
        coordSplit_fst_apply]
    · simp only [coordJoin, Fin.append_right, coordSplit_snd_apply]

/-- Measurable equivalence version of `blocksLinearEquiv k m'`. -/
def blocksEquiv (k m' : ℕ) : (Fin k → Vec m' × ℝ) ≃ᵐ Vec (k * m' + k) where
  toFun := blocksLinearEquiv k m'
  invFun := (blocksLinearEquiv k m').symm
  left_inv := (blocksLinearEquiv k m').left_inv
  right_inv := (blocksLinearEquiv k m').right_inv
  measurable_toFun := (blocksLinearEquiv k m').toContinuousLinearEquiv.continuous.measurable
  measurable_invFun := (blocksLinearEquiv k m').symm.toContinuousLinearEquiv.continuous.measurable

theorem blocksEquiv_apply (k m' : ℕ) (u : Fin k → Vec m' × ℝ) :
    blocksEquiv k m' u = blocksLinearEquiv k m' u := rfl

theorem blocksEquiv_symm_apply (k m' : ℕ) (x : Vec (k * m' + k)) :
    (blocksEquiv k m').symm x = (blocksLinearEquiv k m').symm x := rfl

theorem blocksEquiv_apply_castAdd (k m' : ℕ) (u : Fin k → Vec m' × ℝ) (i : Fin k) (j : Fin m') :
    blocksEquiv k m' u (Fin.castAdd k (finProdFinEquiv (i, j))) = (u i).1 j := by
  simp only [blocksEquiv_apply, blocksLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, coordJoin, Fin.append_left, Equiv.symm_apply_apply]

theorem blocksEquiv_apply_natAdd (k m' : ℕ) (u : Fin k → Vec m' × ℝ) (i : Fin k) :
    blocksEquiv k m' u (Fin.natAdd (k * m') i) = (u i).2 := by
  simp only [blocksEquiv_apply, blocksLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, coordJoin, Fin.append_right]

theorem blocksEquiv_continuous (k m' : ℕ) : Continuous (blocksEquiv k m') :=
  (blocksLinearEquiv k m').toContinuousLinearEquiv.continuous

theorem blocksEquiv_symm_continuous (k m' : ℕ) : Continuous (blocksEquiv k m').symm :=
  (blocksLinearEquiv k m').symm.toContinuousLinearEquiv.continuous

theorem measurePreserving_blocksEquiv (k m' : ℕ) :
    MeasurePreserving (blocksEquiv k m') (blocksMeasure k m') volume := by
  refine ⟨(blocksEquiv k m').measurable, ?_⟩
  change (blocksMeasure k m').map (blocksEquiv k m') = Measure.pi (fun _ : Fin (k * m' + k) => volume)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (blocksEquiv k m').measurable (MeasurableSet.univ_pi hs)]
  have hpre : (blocksEquiv k m') ⁻¹' (Set.pi Set.univ s) =
      Set.pi Set.univ fun i : Fin k =>
        (Set.pi Set.univ fun j : Fin m' => s (Fin.castAdd k (finProdFinEquiv (i, j)))) ×ˢ
          s (Fin.natAdd (k * m') i) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro hu i
      exact ⟨fun j => by rw [← blocksEquiv_apply_castAdd]; exact hu _,
        by rw [← blocksEquiv_apply_natAdd]; exact hu _⟩
    · intro hu idx
      refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
      · obtain ⟨⟨i, j⟩, hij⟩ := finProdFinEquiv.surjective a
        rw [← hij, blocksEquiv_apply_castAdd]; exact (hu i).1 j
      · rw [blocksEquiv_apply_natAdd]; exact (hu b).2
  rw [hpre, blocksMeasure, Measure.pi_pi]
  simp_rw [Measure.prod_prod, MeasureTheory.volume_pi_pi]
  rw [Finset.prod_mul_distrib, ← Fintype.prod_prod_type']
  simp only [Prod.mk.eta]
  rw [Equiv.prod_comp finProdFinEquiv (fun a : Fin (k * m') => volume (s (Fin.castAdd k a))),
    Fin.prod_univ_add]

theorem blocksEquiv_diff_inRange {k m' : ℕ} {u v : Fin k → Vec m' × ℝ}
    (hy : ∀ i : Fin k, (v i).1 = (u i).1) :
    InRange (diagLastProj (k * m') k) (blocksEquiv k m' v - blocksEquiv k m' u) := by
  rw [inRange_diagLastProj_iff]
  intro a
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  simp only [Pi.sub_apply, blocksEquiv_apply_castAdd, hy i, sub_self]

theorem blocksEquiv_diff_euclidNormSq {k m' : ℕ} {u v : Fin k → Vec m' × ℝ}
    (hy : ∀ i : Fin k, (v i).1 = (u i).1) :
    euclidNormSq (blocksEquiv k m' v - blocksEquiv k m' u) =
      ∑ i : Fin k, ((v i).2 - (u i).2) ^ 2 := by
  unfold euclidNormSq
  rw [Fin.sum_univ_add]
  simp only [Pi.sub_apply]
  have h1 : (∑ a : Fin (k * m'),
      (blocksEquiv k m' v (Fin.castAdd k a) - blocksEquiv k m' u (Fin.castAdd k a)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    simp [blocksEquiv_apply_castAdd, hy i]
  have h2 : (∑ b : Fin k,
      (blocksEquiv k m' v (Fin.natAdd (k * m') b) - blocksEquiv k m' u (Fin.natAdd (k * m') b)) ^ 2) =
      ∑ i : Fin k, ((v i).2 - (u i).2) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => by simp [blocksEquiv_apply_natAdd]
  rw [h1, zero_add, h2]

/-- Single-block measure-preserving update on `blocksMeasure k m'`. -/
def blocksUpdateEquiv (k m' : ℕ) (i : Fin k) (e : Vec m' × ℝ ≃ᵐ Vec m' × ℝ) :
    (Fin k → Vec m' × ℝ) ≃ᵐ (Fin k → Vec m' × ℝ) where
  toFun u := Function.update u i (e (u i))
  invFun u := Function.update u i (e.symm (u i))
  left_inv u := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [Function.update, h]
  right_inv u := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [Function.update, h]
  measurable_toFun := measurable_pi_iff.mpr fun j => by
    simp only [Equiv.coe_fn_mk]
    by_cases h : j = i
    · subst h
      have heq : (fun u : Fin k → Vec m' × ℝ => Function.update u j (e (u j)) j) =
          fun u => e (u j) := by funext u; simp
      rw [heq]; exact e.measurable.comp (measurable_pi_apply j)
    · have heq : (fun u : Fin k → Vec m' × ℝ => Function.update u i (e (u i)) j) =
          fun u => u j := by funext u; simp [Function.update, h]
      rw [heq]; exact measurable_pi_apply j
  measurable_invFun := measurable_pi_iff.mpr fun j => by
    simp only [Equiv.coe_fn_symm_mk]
    by_cases h : j = i
    · subst h
      have heq : (fun u : Fin k → Vec m' × ℝ => Function.update u j (e.symm (u j)) j) =
          fun u => e.symm (u j) := by funext u; simp
      rw [heq]; exact e.symm.measurable.comp (measurable_pi_apply j)
    · have heq : (fun u : Fin k → Vec m' × ℝ => Function.update u i (e.symm (u i)) j) =
          fun u => u j := by funext u; simp [Function.update, h]
      rw [heq]; exact measurable_pi_apply j

theorem measurePreserving_blocksUpdateEquiv (k m' : ℕ) (i : Fin k)
    {e : Vec m' × ℝ ≃ᵐ Vec m' × ℝ}
    (he : MeasurePreserving e (volume.prod volume) (volume.prod volume)) :
    MeasurePreserving (blocksUpdateEquiv k m' i e) (blocksMeasure k m') (blocksMeasure k m') := by
  refine ⟨(blocksUpdateEquiv k m' i e).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (blocksUpdateEquiv k m' i e).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (blocksUpdateEquiv k m' i e) ⁻¹' (Set.pi Set.univ s) =
      Set.pi Set.univ fun j : Fin k => if j = i then e ⁻¹' s i else s j := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, blocksUpdateEquiv]
    constructor
    · intro hu j; by_cases h : j = i
      · subst h; simpa using hu j
      · simpa [Function.update, h] using hu j
    · intro hu j; by_cases h : j = i
      · subst h; simpa using hu j
      · simpa [Function.update, h] using hu j
  rw [hpre, blocksMeasure, Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; exact he.measure_preimage (hs j).nullMeasurableSet
  · simp [h]

theorem measurePreserving_blocksPerm (k m' : ℕ) (τ : Equiv.Perm (Fin k)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin k => Vec m' × ℝ) τ.symm)
      (blocksMeasure k m') (blocksMeasure k m') := by
  let eτ := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Vec m' × ℝ) τ.symm
  refine ⟨eτ.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply eτ.measurable (MeasurableSet.univ_pi hs)]
  have happly : ∀ (u : Fin k → Vec m' × ℝ) (j : Fin k), eτ u j = u (τ j) := fun u j => by
    change Equiv.piCongrLeft (fun _ : Fin k => Vec m' × ℝ) τ.symm u j = u (τ j)
    conv_lhs => rw [← τ.symm_apply_apply j]
    rw [Equiv.piCongrLeft_apply_apply]
  have hpre : eτ ⁻¹' (Set.pi Set.univ s) = Set.pi Set.univ (fun j : Fin k => s (τ.symm j)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, happly]
    constructor
    · intro hu j; simpa using hu (τ.symm j)
    · intro hu j; simpa using hu (τ j)
  rw [hpre, blocksMeasure, Measure.pi_pi]
  exact Equiv.prod_comp τ.symm (fun j : Fin k => (volume.prod volume) (s j))

/-- The three block symmetries (independent block sign flips, within-block `S_m`-invariance,
and block-permutation invariance) that force diagonal covariance in `blocksEquiv` coordinates. -/
structure BlockSymmetric {k m' : ℕ} (F : (Fin k → Vec m' × ℝ) → ℝ) : Prop where
  signFlip : ∀ (u : Fin k → Vec m' × ℝ) (i : Fin k),
    F (Function.update u i (-(u i).1, -(u i).2)) = F u
  permInBlock : ∀ (u : Fin k → Vec m' × ℝ) (i : Fin k) (σ : Equiv.Perm (Fin (m' + 1))),
    F (Function.update u i (toYZ m' (fromYZ m' (u i).1 (u i).2 ∘ σ))) = F u
  permBlocks : ∀ (u : Fin k → Vec m' × ℝ) (τ : Equiv.Perm (Fin k)),
    F (u ∘ τ) = F u

/-- Criterion for `F ∘ (blocksEquiv k m').symm` to be a `LogConcaveDensity`. -/
theorem logConcave_of_blocks {k m' : ℕ} {F : (Fin k → Vec m' × ℝ) → ℝ}
    (hnn : ∀ u, 0 ≤ F u)
    (hmass : (∫ u, F u ∂blocksMeasure k m') = 1)
    (hupper : UpperSemicontinuous F)
    (hconc : ConcaveOn ℝ {u | 0 < F u} (fun u => Real.log (F u))) :
    LogConcaveDensity (F ∘ (blocksEquiv k m').symm) := by
  have hmp := (measurePreserving_blocksEquiv k m').symm (blocksEquiv k m')
  refine ⟨fun x => hnn _, ?_, ?_, ?_⟩
  · change (∫ x : Vec (k * m' + k), F ((blocksEquiv k m').symm x)) = 1
    rw [hmp.integral_comp' F]; exact hmass
  · intro x c hc
    exact (blocksEquiv_symm_continuous k m').continuousAt.eventually (hupper _ c hc)
  · have hlin : ∀ (a b : ℝ) (x y : Vec (k * m' + k)),
        (blocksEquiv k m').symm (a • x + b • y) =
          a • (blocksEquiv k m').symm x + b • (blocksEquiv k m').symm y := fun a b x y => by
      simp only [blocksEquiv_symm_apply, map_add, map_smul]
    refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      change 0 < F ((blocksEquiv k m').symm (a • x + b • y))
      rw [hlin]; exact hconc.1 hx hy ha hb hab
    · intro x hx y hy a b ha hb hab
      change a • Real.log (F ((blocksEquiv k m').symm x)) +
        b • Real.log (F ((blocksEquiv k m').symm y)) ≤
        Real.log (F ((blocksEquiv k m').symm (a • x + b • y)))
      rw [hlin]; exact hconc.2 hx hy ha hb hab

/-- Entropy identity in `blocksMeasure k m'` coordinates. -/
theorem diffEntropy_of_blocks {k m' : ℕ} (F : (Fin k → Vec m' × ℝ) → ℝ) :
    diffEntropy (F ∘ (blocksEquiv k m').symm) =
      -(∫ u, F u * Real.log (F u) ∂blocksMeasure k m') := by
  have hmp := (measurePreserving_blocksEquiv k m').symm (blocksEquiv k m')
  unfold diffEntropy LogConcaveEntropy278.entropy
  congr 1
  exact hmp.integral_comp' (fun u => F u * Real.log (F u))

/-- Any `BlockSymmetric` density `F` with `LogConcaveDensity (F ∘ blocksEquiv.symm)` is even,
centered, and has diagonal covariance `diag(v_⊥, ..., v_⊥, v_∥, ..., v_∥)` with `v_⊥, v_∥ > 0`,
where `v_∥ = E[z_0²]` and (for `m' > 0`) `v_⊥ = E[(y_0)_0²]`. -/
theorem cov_of_blockSymmetric {k m' : ℕ} (hk : 1 ≤ k) {F : (Fin k → Vec m' × ℝ) → ℝ}
    (hf : LogConcaveDensity (F ∘ (blocksEquiv k m').symm))
    (hsym : BlockSymmetric F) :
    let f := F ∘ (blocksEquiv k m').symm
    IsEvenDensity f ∧
    LogConcaveEntropy278.Affine.mean f = 0 ∧
    ∃ (v_perp v_par : ℝ), 0 < v_perp ∧ 0 < v_par ∧
      LogConcaveEntropy278.Affine.cov f =
        Matrix.diagonal (fun idx : Fin (k * m' + k) => if idx.val < k * m' then v_perp else v_par) ∧
      v_par = ∫ u, ((u ⟨0, hk⟩).2) ^ 2 * F u ∂blocksMeasure k m' ∧
      (∀ hm' : 0 < m', v_perp = ∫ u, ((u ⟨0, hk⟩).1 ⟨0, hm'⟩) ^ 2 * F u ∂blocksMeasure k m') := by
  intro f
  have hmp := measurePreserving_blocksEquiv k m'
  have hmp_symm := hmp.symm (blocksEquiv k m')
  -- Step 1: `F (-u) = F u` by flipping each block in `Finset.univ`!
  have hF_even : ∀ u : Fin k → Vec m' × ℝ, F (-u) = F u := by
    have hflip_set : ∀ (s : Finset (Fin k)) (u : Fin k → Vec m' × ℝ),
        F (fun i => if i ∈ s then (-(u i).1, -(u i).2) else u i) = F u := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro u; simp
      | insert a s ha ih =>
        intro u
        have hupd : (fun i => if i ∈ insert a s then (-(u i).1, -(u i).2) else u i) =
            Function.update (fun i => if i ∈ s then (-(u i).1, -(u i).2) else u i) a
              (-((fun i => if i ∈ s then (-(u i).1, -(u i).2) else u i) a).1,
               -((fun i => if i ∈ s then (-(u i).1, -(u i).2) else u i) a).2) := by
          funext i
          by_cases hia : i = a
          · subst hia; simp [Function.update, ha]
          · simp [Function.update, hia]
        rw [hupd, hsym.signFlip, ih u]
    intro u
    have hneg_eq : -u = fun i => if i ∈ (Finset.univ : Finset (Fin k)) then (-(u i).1, -(u i).2) else u i := by
      funext i; simp only [Finset.mem_univ, ↓reduceIte, Pi.neg_apply]; rfl
    rw [hneg_eq, hflip_set]
  have hf_even : IsEvenDensity f := fun x => by
    change F ((blocksEquiv k m').symm (-x)) = F ((blocksEquiv k m').symm x)
    have hneg : (blocksEquiv k m').symm (-x) = -((blocksEquiv k m').symm x) :=
      (blocksLinearEquiv k m').symm.map_neg x
    rw [hneg, hF_even]
  -- Step 2: `mean f = 0` by evenness!
  have hmean : LogConcaveEntropy278.Affine.mean f = 0 := by
    funext i
    change (∫ x : Vec (k * m' + k), x i * f x) = 0
    have hneg_mp : MeasurePreserving (MeasurableEquiv.neg (Vec (k * m' + k))) volume volume :=
      Measure.measurePreserving_neg volume
    have h1 : (∫ x : Vec (k * m' + k), x i * f x) = ∫ x : Vec (k * m' + k), (-x) i * f (-x) :=
      (hneg_mp.integral_comp' (fun x => x i * f x)).symm
    have h2 : (fun x : Vec (k * m' + k) => (-x) i * f (-x)) = fun x => -(x i * f x) := by
      funext x; simp [hf_even x]
    rw [h2, integral_neg] at h1
    linarith
  -- Helper: pull any covariance entry `cov f idx1 idx2` into `blocksMeasure k m'`!
  have hcov_pull : ∀ idx₁ idx₂ : Fin (k * m' + k),
      LogConcaveEntropy278.Affine.cov f idx₁ idx₂ =
        ∫ u, blocksEquiv k m' u idx₁ * blocksEquiv k m' u idx₂ * F u ∂blocksMeasure k m' := by
    intro idx₁ idx₂
    simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hmean, sub_zero]
    rw [← hmp.integral_comp' (fun x : Vec (k * m' + k) => x idx₁ * x idx₂ * f x)]
    congr 1; funext u
    simp [f]
  -- Helper: negate block `i` is measure-preserving!
  let negPair : Vec m' × ℝ ≃ᵐ Vec m' × ℝ :=
    (MeasurableEquiv.neg (Vec m')).prodCongr (MeasurableEquiv.neg ℝ)
  have hnegPair_mp : MeasurePreserving negPair (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  -- Helper: coordinates in different blocks have covariance 0!
  have hcross_zero : ∀ {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) (g₁ g₂ : Vec m' × ℝ → ℝ),
      (∀ p : Vec m' × ℝ, g₁ (-p) = -g₁ p) →
      (∫ u, g₁ (u i₁) * g₂ (u i₂) * F u ∂blocksMeasure k m') = 0 := by
    intro i₁ i₂ hne g₁ g₂ hg₁_odd
    have hmp_i := measurePreserving_blocksUpdateEquiv k m' i₁ hnegPair_mp
    have h1 := (hmp_i.integral_comp' (fun u => g₁ (u i₁) * g₂ (u i₂) * F u)).symm
    have h2 : (fun u => g₁ ((blocksUpdateEquiv k m' i₁ negPair u) i₁) *
        g₂ ((blocksUpdateEquiv k m' i₁ negPair u) i₂) *
        F (blocksUpdateEquiv k m' i₁ negPair u)) =
        fun u => -(g₁ (u i₁) * g₂ (u i₂) * F u) := by
      funext u
      have hu1 : (blocksUpdateEquiv k m' i₁ negPair u) i₁ = -(u i₁) := by
        simp [blocksUpdateEquiv, negPair]; rfl
      have hu2 : (blocksUpdateEquiv k m' i₁ negPair u) i₂ = u i₂ := by
        simp [blocksUpdateEquiv, Function.update, hne.symm]
      have hFu : F (blocksUpdateEquiv k m' i₁ negPair u) = F u := hsym.signFlip u i₁
      rw [hu1, hu2, hFu, hg₁_odd]; ring
    rw [h2, integral_neg] at h1
    linarith
  -- Step 3: Within block `i`, compute covariance via `S_{m'+1}`-invariance in `fromYZ` coordinates!
  let n_blk := m' + 1
  -- Define `M_blk i a b = ∫ u, (fromYZ m' (u i).1 (u i).2 a) * (fromYZ m' (u i).1 (u i).2 b) * F u`
  let M_blk : Fin k → Matrix (Fin n_blk) (Fin n_blk) ℝ := fun i =>
    Matrix.of fun a b =>
      ∫ u, fromYZ m' (u i).1 (u i).2 a * fromYZ m' (u i).1 (u i).2 b * F u ∂blocksMeasure k m'
  -- Block `i` has the SAME `M_blk` as block `0` by `permBlocks`!
  let i0 : Fin k := ⟨0, hk⟩
  have hM_eq_i0 : ∀ i : Fin k, M_blk i = M_blk i0 := by
    intro i
    ext a b
    simp only [M_blk, Matrix.of_apply]
    let τ : Equiv.Perm (Fin k) := Equiv.swap i0 i
    let eτ := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Vec m' × ℝ) τ.symm
    have hmp_τ := measurePreserving_blocksPerm k m' τ
    have happly : ∀ u : Fin k → Vec m' × ℝ, eτ u = u ∘ τ := fun u => by
      funext j
      change Equiv.piCongrLeft (fun _ : Fin k => Vec m' × ℝ) τ.symm u j = u (τ j)
      conv_lhs => rw [← τ.symm_apply_apply j]
      rw [Equiv.piCongrLeft_apply_apply]
    have h1 := hmp_τ.integral_comp'
      (fun u => fromYZ m' (u i0).1 (u i0).2 a * fromYZ m' (u i0).1 (u i0).2 b * F u)
    have h2 : (fun u => fromYZ m' (eτ u i0).1 (eτ u i0).2 a *
        fromYZ m' (eτ u i0).1 (eτ u i0).2 b * F (eτ u)) =
        fun u => fromYZ m' (u i).1 (u i).2 a * fromYZ m' (u i).1 (u i).2 b * F u := by
      funext u; rw [happly u]
      simp only [Function.comp_apply, τ, Equiv.swap_apply_left, hsym.permBlocks]
    rw [← h1, ← h2]
  -- `M_blk i0` is `S_{n_blk}`-invariant!
  have hM_perm : ∀ (σ : Equiv.Perm (Fin n_blk)) (a b : Fin n_blk),
      M_blk i0 (σ a) (σ b) = M_blk i0 a b := by
    intro σ a b
    simp only [M_blk, Matrix.of_apply]
    let eσ_vec : Vec n_blk ≃ᵐ Vec n_blk :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin n_blk => ℝ) σ.symm
    let eσ : Vec m' × ℝ ≃ᵐ Vec m' × ℝ :=
      ((toYZEquiv m').symm.trans eσ_vec).trans (toYZEquiv m')
    have heσ_mp : MeasurePreserving eσ (volume.prod volume) (volume.prod volume) :=
      ((measurePreserving_toYZEquiv m').comp
        (volume_measurePreserving_piCongrLeft (fun _ : Fin n_blk => ℝ) σ.symm)).comp
          (measurePreserving_fromYZ m')
    have hmp_upd := measurePreserving_blocksUpdateEquiv k m' i0 heσ_mp
    have heσ_apply : ∀ p : Vec m' × ℝ, eσ p = toYZ m' (fromYZ m' p.1 p.2 ∘ σ) := fun p => by
      change toYZ m' (eσ_vec (fromYZ m' p.1 p.2)) = _
      congr 1; funext c
      change Equiv.piCongrLeft (fun _ : Fin n_blk => ℝ) σ.symm (fromYZ m' p.1 p.2) c = _
      conv_lhs => rw [← σ.symm_apply_apply c]
      rw [Equiv.piCongrLeft_apply_apply]; rfl
    have h1 := hmp_upd.integral_comp'
      (fun u => fromYZ m' (u i0).1 (u i0).2 a * fromYZ m' (u i0).1 (u i0).2 b * F u)
    have h2 : (fun u =>
        fromYZ m' ((blocksUpdateEquiv k m' i0 eσ u) i0).1 ((blocksUpdateEquiv k m' i0 eσ u) i0).2 a *
        fromYZ m' ((blocksUpdateEquiv k m' i0 eσ u) i0).1 ((blocksUpdateEquiv k m' i0 eσ u) i0).2 b *
        F (blocksUpdateEquiv k m' i0 eσ u)) =
        fun u => fromYZ m' (u i0).1 (u i0).2 (σ a) * fromYZ m' (u i0).1 (u i0).2 (σ b) * F u := by
      funext u
      have hupd_eq : blocksUpdateEquiv k m' i0 eσ u =
          Function.update u i0 (toYZ m' (fromYZ m' (u i0).1 (u i0).2 ∘ σ)) := by
        simp [blocksUpdateEquiv, heσ_apply]
      rw [hupd_eq, hsym.permInBlock, Function.update_self, fromYZ_toYZ]
      rfl
    rw [← h1, ← h2]
  -- Hence `M_blk i0 = (α - β) • 1 + β • J`!
  let a0 : Fin n_blk := ⟨0, by omega⟩
  set α : ℝ := M_blk i0 a0 a0
  have hM_diag : ∀ a : Fin n_blk, M_blk i0 a a = α := fun a => by
    simpa [Equiv.swap_apply_left] using hM_perm (Equiv.swap a0 a) a0 a0
  let β : ℝ := if h : 1 < n_blk then M_blk i0 a0 ⟨1, h⟩ else 0
  have hM_off : ∀ a b : Fin n_blk, a ≠ b → M_blk i0 a b = β := by
    intro a b hab
    have hn1 : 1 < n_blk := by
      by_contra h; have : n_blk = 1 := by omega
      exact hab (Fin.ext (by omega))
    simp only [β, hn1, ↓reduceDIte]
    let a1 : Fin n_blk := ⟨1, hn1⟩
    have h01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; simp [a0, a1] at this
    let σ₁ : Equiv.Perm (Fin n_blk) := Equiv.swap a0 a
    let σ₂ : Equiv.Perm (Fin n_blk) := Equiv.swap (σ₁ a1) b
    let σ : Equiv.Perm (Fin n_blk) := σ₂ * σ₁
    have hσ0 : σ a0 = a := by
      change σ₂ (σ₁ a0) = a
      have h1 : σ₁ a0 = a := Equiv.swap_apply_left a0 a
      rw [h1]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => h01 (σ₁.injective (h1.trans h))) hab
    have hσ1 : σ a1 = b := by change σ₂ (σ₁ a1) = b; exact Equiv.swap_apply_left _ _
    have h := hM_perm σ a0 a1
    rwa [hσ0, hσ1] at h
  have hM_eq : M_blk i0 = (α - β) • (1 : Matrix (Fin n_blk) (Fin n_blk) ℝ) +
      β • Matrix.of fun _ _ => (1 : ℝ) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply,
      mul_one]
    by_cases hab : a = b
    · subst hab; simp [hM_diag a]
    · simp [hab, hM_off a b hab]
  -- Rotate `M_blk i` by `rotMat m'` to get covariance of `(y_i, z_i)`!
  have hrotM_eq : ∀ (i : Fin k) (r s : Fin n_blk),
      (∫ u, coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) r *
            coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) s * F u ∂blocksMeasure k m') =
      ((rotMat m') * M_blk i * (rotMat m').transpose) r s := by
    intro i r s
    have hcoord : ∀ (u : Fin k → Vec m' × ℝ) (t : Fin n_blk),
        coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) t =
          ∑ c : Fin n_blk, rotMat m' t c * fromYZ m' (u i).1 (u i).2 c := by
      intro u t
      have hmv : (rotMat m').mulVec (fromYZ m' (u i).1 (u i).2) =
          coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) := by
        simp only [fromYZ, Matrix.mulVec_mulVec, (rotMat_orth m').mul_transpose, Matrix.one_mulVec]
      exact (congrFun hmv t).symm
    have hint_from : ∀ c d : Fin n_blk,
        Integrable (fun u => fromYZ m' (u i).1 (u i).2 c * fromYZ m' (u i).1 (u i).2 d * F u)
          (blocksMeasure k m') := by
      intro c d
      -- Express `fromYZ` as linear combination of `blocksEquiv` coordinates!
      have hfrom_lin : ∀ (u : Fin k → Vec m' × ℝ) (e : Fin n_blk),
          fromYZ m' (u i).1 (u i).2 e =
            ∑ t : Fin n_blk, (rotMat m').transpose e t *
              coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) t := fun _ _ => rfl
      have hint_coord : ∀ t₁ t₂ : Fin n_blk,
          Integrable (fun u => coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) t₁ *
            coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) t₂ * F u) (blocksMeasure k m') := by
        intro t₁ t₂
        have hidx : ∀ t : Fin n_blk, ∃ idx : Fin (k * m' + k),
            ∀ u, coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) t = blocksEquiv k m' u idx := by
          intro t
          refine Fin.addCases (fun j => ?_) (fun b => ?_) t
          · refine ⟨Fin.castAdd k (finProdFinEquiv (i, j)), fun u => ?_⟩
            rw [blocksEquiv_apply_castAdd]; simp [coordJoin, Fin.append_left]
          · fin_cases b
            refine ⟨Fin.natAdd (k * m') i, fun u => ?_⟩
            rw [blocksEquiv_apply_natAdd]; simp [coordJoin, Fin.append_right]
        obtain ⟨idx₁, h1⟩ := hidx t₁
        obtain ⟨idx₂, h2⟩ := hidx t₂
        have hi_f := LogConcaveEntropy278.Affine.integrable_coord_mul hf.law hf.moments idx₁ idx₂
        have hi_pull := hmp.integrable_comp_of_integrable hi_f
        refine hi_pull.congr (.of_forall fun u => ?_)
        simp only [Function.comp_apply, f, h1 u, h2 u, MeasurableEquiv.symm_apply_apply]
      have hfun : (fun u => fromYZ m' (u i).1 (u i).2 c * fromYZ m' (u i).1 (u i).2 d * F u) =
          fun u => ∑ t₁ : Fin n_blk, ∑ t₂ : Fin n_blk,
            ((rotMat m').transpose c t₁ * (rotMat m').transpose d t₂) *
              (coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) t₁ *
               coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) t₂ * F u) := by
        funext u
        simp_rw [hfrom_lin u, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => by ring
      rw [hfun]
      exact integrable_finsetSum _ fun t₁ _ => integrable_finsetSum _ fun t₂ _ =>
        (hint_coord t₁ t₂).const_mul _
    have hfun_prod : (fun u => coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) r *
        coordJoin (u i).1 (fun _ : Fin 1 => (u i).2) s * F u) =
        fun u => ∑ c : Fin n_blk, ∑ d : Fin n_blk,
          (rotMat m' r c * rotMat m' s d) *
            (fromYZ m' (u i).1 (u i).2 c * fromYZ m' (u i).1 (u i).2 d * F u) := by
      funext u
      simp_rw [hcoord u, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hfun_prod, integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun d _ =>
      (hint_from c d).const_mul _)]
    simp_rw [integral_finsetSum _ (fun d _ => (hint_from _ d).const_mul _), integral_const_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M_blk, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  -- Evaluate `rotMat m' * M_blk i0 * (rotMat m').transpose`!
  have hJ_rot : (rotMat m') * (Matrix.of fun _ _ : Fin n_blk => (1 : ℝ)) * (rotMat m').transpose =
      Matrix.diagonal fun t : Fin n_blk => if t.val < m' then 0 else (n_blk : ℝ) := by
    have hrow : ∀ r : Fin n_blk, (∑ c : Fin n_blk, rotMat m' r c) =
        if r.val < m' then 0 else Real.sqrt (n_blk : ℝ) := by
      intro r
      have hmv := congrFun (rotMat_mulVec_diagVec m') r
      simp only [Matrix.mulVec, dotProduct, diagVec, Pi.single_apply] at hmv
      rw [← Finset.sum_mul] at hmv
      have hsq_pos : 0 < Real.sqrt (n_blk : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hmul := congrArg (· * Real.sqrt (n_blk : ℝ)) hmv
      rw [mul_assoc, inv_mul_cancel₀ hsq_pos.ne', mul_one] at hmul
      rw [hmul]
      by_cases hr : r.val < m'
      · have hne : r ≠ ⟨m', by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hr, hne]
      · have heq : r = ⟨m', by omega⟩ := by ext; dsimp; omega
        simp [heq]
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one,
      Matrix.diagonal_apply]
    rw [(Finset.mul_sum _ _ _).symm, hrow r, hrow s]
    by_cases hr : r.val < m' <;> by_cases hs : s.val < m'
    · simp [hr, hs]
    · have hne : r ≠ s := fun h => hs (h ▸ hr)
      simp [hr, hs, hne]
    · have hne : r ≠ s := fun h => hr (h.symm ▸ hs)
      simp [hr, hs, hne]
    · have heq : r = s := by ext; omega
      simp [hs, heq, Real.mul_self_sqrt (Nat.cast_nonneg n_blk)]
  have hrotM_diag : ∀ i : Fin k,
      (rotMat m') * M_blk i * (rotMat m').transpose =
        Matrix.diagonal fun t : Fin n_blk => if t.val < m' then (α - β) else (α - β + (n_blk : ℝ) * β) := by
    intro i
    rw [hM_eq_i0 i, hM_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, (rotMat_orth m').mul_transpose, Matrix.mul_smul, Matrix.smul_mul, hJ_rot]
    ext r s
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; by_cases hr : r.val < m' <;> simp [hr]; ring
    · simp [hrs]
  -- Assemble `cov f` on all `Fin (k * m' + k)`!
  set v_perp_raw := α - β
  set v_par := α - β + (n_blk : ℝ) * β
  have hcov_raw : LogConcaveEntropy278.Affine.cov f =
      Matrix.diagonal (fun idx : Fin (k * m' + k) =>
        if idx.val < k * m' then v_perp_raw else v_par) := by
    ext idx₁ idx₂
    rw [hcov_pull idx₁ idx₂]
    refine Fin.addCases (fun a₁ => ?_) (fun b₁ => ?_) idx₁ <;>
      refine Fin.addCases (fun a₂ => ?_) (fun b₂ => ?_) idx₂
    · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective a₁
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective a₂
      simp_rw [blocksEquiv_apply_castAdd]
      by_cases hi : i₁ = i₂
      · subst hi
        have h1 := hrotM_eq i₁ (Fin.castAdd 1 j₁) (Fin.castAdd 1 j₂)
        simp only [coordJoin, Fin.append_left] at h1
        rw [h1, hrotM_diag i₁, Matrix.diagonal_apply, Matrix.diagonal_apply]
        by_cases hj : j₁ = j₂
        · subst hj
          have hlt : (Fin.castAdd k (finProdFinEquiv (i₁, j₁))).val < k * m' := by
            simp only [Fin.val_castAdd]; exact (finProdFinEquiv (i₁, j₁)).isLt
          have hlt1 : (Fin.castAdd 1 j₁).val < m' := by simp
          simp only [↓reduceIte, hlt, hlt1, v_perp_raw]
        · have hne1 : Fin.castAdd 1 j₁ ≠ Fin.castAdd 1 j₂ := fun h => hj (Fin.castAdd_injective _ _ h)
          have hne2 : Fin.castAdd k (finProdFinEquiv (i₁, j₁)) ≠
              Fin.castAdd k (finProdFinEquiv (i₁, j₂)) := fun h => by
            have := finProdFinEquiv.injective (Fin.castAdd_injective _ _ h)
            exact hj (congrArg Prod.snd this)
          simp [hne1, hne2]
      · rw [hcross_zero hi (fun p => p.1 j₁) (fun p => p.1 j₂) (fun _ => by simp)]
        have hne : Fin.castAdd k (finProdFinEquiv (i₁, j₁)) ≠
            Fin.castAdd k (finProdFinEquiv (i₂, j₂)) := fun h => by
          have := finProdFinEquiv.injective (Fin.castAdd_injective _ _ h)
          exact hi (congrArg Prod.fst this)
        simp [Matrix.diagonal_apply, hne]
    · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective a₁
      simp_rw [blocksEquiv_apply_castAdd, blocksEquiv_apply_natAdd]
      have hne_idx : Fin.castAdd k (finProdFinEquiv (i₁, j₁)) ≠ Fin.natAdd (k * m') b₂ := by
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        have hlt := (finProdFinEquiv (i₁, j₁)).isLt
        omega
      simp only [Matrix.diagonal_apply, hne_idx, ↓reduceIte]
      by_cases hi : i₁ = b₂
      · subst hi
        have h1 := hrotM_eq i₁ (Fin.castAdd 1 j₁) (Fin.natAdd m' (0 : Fin 1))
        simp only [coordJoin, Fin.append_left, Fin.append_right] at h1
        rw [h1, hrotM_diag i₁, Matrix.diagonal_apply]
        have hne : Fin.castAdd 1 j₁ ≠ Fin.natAdd m' (0 : Fin 1) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · exact hcross_zero hi (fun p => p.1 j₁) (fun p => p.2) (fun _ => by simp)
    · obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective a₂
      simp_rw [blocksEquiv_apply_natAdd, blocksEquiv_apply_castAdd]
      have hne_idx : Fin.natAdd (k * m') b₁ ≠ Fin.castAdd k (finProdFinEquiv (i₂, j₂)) := by
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        have hlt := (finProdFinEquiv (i₂, j₂)).isLt
        omega
      simp only [Matrix.diagonal_apply, hne_idx, ↓reduceIte]
      by_cases hi : b₁ = i₂
      · subst hi
        have h1 := hrotM_eq b₁ (Fin.natAdd m' (0 : Fin 1)) (Fin.castAdd 1 j₂)
        simp only [coordJoin, Fin.append_left, Fin.append_right] at h1
        rw [h1, hrotM_diag b₁, Matrix.diagonal_apply]
        have hne : Fin.natAdd m' (0 : Fin 1) ≠ Fin.castAdd 1 j₂ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · exact hcross_zero hi (fun p => p.2) (fun p => p.1 j₂) (fun _ => by simp)
    · simp_rw [blocksEquiv_apply_natAdd]
      by_cases hi : b₁ = b₂
      · subst hi
        have h1 := hrotM_eq b₁ (Fin.natAdd m' (0 : Fin 1)) (Fin.natAdd m' (0 : Fin 1))
        simp only [coordJoin, Fin.append_right] at h1
        rw [h1, hrotM_diag b₁, Matrix.diagonal_apply, Matrix.diagonal_apply]
        simp [v_par]
      · rw [hcross_zero hi (fun p => p.2) (fun p => p.2) (fun _ => by simp)]
        have hne : Fin.natAdd (k * m') b₁ ≠ Fin.natAdd (k * m') b₂ := fun h =>
          hi (Fin.natAdd_injective _ _ h)
        simp [Matrix.diagonal_apply, hne]
  -- Positivity of `v_par` and (when `m' > 0`) `v_perp_raw`, plus integral formulas!
  have hdet_pos : 0 < (LogConcaveEntropy278.Affine.cov f).det := hf.positive_covariance.det_pos
  rw [hcov_raw, Matrix.det_diagonal] at hdet_pos
  have hdiag_nn : ∀ idx : Fin (k * m' + k), 0 ≤ LogConcaveEntropy278.Affine.cov f idx idx := fun idx => by
    simp only [LogConcaveEntropy278.Affine.cov, Matrix.of_apply, hmean, sub_zero]
    exact integral_nonneg fun x => mul_nonneg (mul_self_nonneg (x idx)) (hf.nonneg x)
  have hv_par_eq : v_par = ∫ u, ((u i0).2) ^ 2 * F u ∂blocksMeasure k m' := by
    have h1 := congrFun (congrFun hcov_raw (Fin.natAdd (k * m') i0)) (Fin.natAdd (k * m') i0)
    rw [hcov_pull] at h1
    simp only [blocksEquiv_apply_natAdd, Matrix.diagonal_apply, ↓reduceIte, Fin.val_natAdd,
      not_lt.mpr (Nat.le_add_right (k * m') i0.val), ← sq] at h1
    exact h1.symm
  have hv_par_pos : 0 < v_par := by
    have hnn := hdiag_nn (Fin.natAdd (k * m') i0)
    rw [hcov_raw, Matrix.diagonal_apply] at hnn
    simp only [↓reduceIte, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right (k * m') i0.val)] at hnn
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hprod0 : (∏ idx : Fin (k * m' + k), if idx.val < k * m' then v_perp_raw else v_par) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd (k * m') i0)) (by simp [← h0])
    linarith
  refine ⟨hf_even, hmean, ?_⟩
  by_cases hm' : 0 < m'
  · have hidx0_lt : (Fin.castAdd k (finProdFinEquiv (i0, (⟨0, hm'⟩ : Fin m')))).val < k * m' := by
      simp only [Fin.val_castAdd]; exact (finProdFinEquiv (i0, ⟨0, hm'⟩)).isLt
    have hv_perp_eq : v_perp_raw =
        ∫ u, ((u i0).1 ⟨0, hm'⟩) ^ 2 * F u ∂blocksMeasure k m' := by
      have h1 := congrFun (congrFun hcov_raw (Fin.castAdd k (finProdFinEquiv (i0, ⟨0, hm'⟩))))
        (Fin.castAdd k (finProdFinEquiv (i0, ⟨0, hm'⟩)))
      rw [hcov_pull] at h1
      simp only [blocksEquiv_apply_castAdd, Matrix.diagonal_apply, ↓reduceIte, hidx0_lt, ← sq] at h1
      exact h1.symm
    have hv_perp_pos : 0 < v_perp_raw := by
      have hnn := hdiag_nn (Fin.castAdd k (finProdFinEquiv (i0, ⟨0, hm'⟩)))
      rw [hcov_raw, Matrix.diagonal_apply] at hnn
      simp only [↓reduceIte, hidx0_lt] at hnn
      refine lt_of_le_of_ne hnn fun h0 => ?_
      have hprod0 : (∏ idx : Fin (k * m' + k), if idx.val < k * m' then v_perp_raw else v_par) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd k (finProdFinEquiv (i0, ⟨0, hm'⟩))))
          (by rw [if_pos hidx0_lt]; exact h0.symm)
      linarith
    exact ⟨v_perp_raw, v_par, hv_perp_pos, hv_par_pos, hcov_raw, hv_par_eq, fun _ => hv_perp_eq⟩
  · have hm0 : m' = 0 := by omega
    refine ⟨1, v_par, zero_lt_one, hv_par_pos, ?_, hv_par_eq, fun h => absurd h hm'⟩
    rw [hcov_raw]
    ext idx₁ idx₂
    by_cases h12 : idx₁ = idx₂
    · subst h12; simp [Matrix.diagonal_apply, hm0]
    · simp [Matrix.diagonal_apply, h12]

/-- Diagonal whitening linear equivalence on `Vec (k * m' + k)`: divides the first `k * m'`
coordinates by `s_perp > 0` and the last `k` coordinates by `s_par > 0`. -/
def whitenBlocksEquiv (k m' : ℕ) {s_perp s_par : ℝ} (hs_perp : 0 < s_perp) (hs_par : 0 < s_par) :
    Vec (k * m' + k) ≃ₗ[ℝ] Vec (k * m' + k) where
  toFun x idx := if idx.val < k * m' then s_perp⁻¹ * x idx else s_par⁻¹ * x idx
  invFun x idx := if idx.val < k * m' then s_perp * x idx else s_par * x idx
  map_add' x y := by
    funext idx; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext idx; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv x := by
    funext idx; dsimp only; split_ifs <;> field_simp [hs_perp.ne', hs_par.ne']
  right_inv x := by
    funext idx; dsimp only; split_ifs <;> field_simp [hs_perp.ne', hs_par.ne']

theorem mat_whitenBlocksEquiv (k m' : ℕ) {s_perp s_par : ℝ}
    (hs_perp : 0 < s_perp) (hs_par : 0 < s_par) :
    LogConcaveEntropy278.Affine.mat (whitenBlocksEquiv k m' hs_perp hs_par) =
      Matrix.diagonal (fun idx : Fin (k * m' + k) => if idx.val < k * m' then s_perp⁻¹ else s_par⁻¹) := by
  ext i j
  simp only [LogConcaveEntropy278.Affine.mat, LinearMap.toMatrix'_apply, whitenBlocksEquiv,
    Matrix.diagonal_apply]
  change (if i.val < k * m' then s_perp⁻¹ * Pi.single (M := fun _ => ℝ) j (1 : ℝ) i
    else s_par⁻¹ * Pi.single (M := fun _ => ℝ) j (1 : ℝ) i) = _
  by_cases hij : i = j
  · subst hij; simp
  · simp [Pi.single_eq_of_ne hij, hij]

theorem det_whitenBlocksEquiv (k m' : ℕ) {s_perp s_par : ℝ}
    (hs_perp : 0 < s_perp) (hs_par : 0 < s_par) :
    ((whitenBlocksEquiv k m' hs_perp hs_par : Vec (k * m' + k) →ₗ[ℝ] Vec (k * m' + k)).det) =
      s_perp⁻¹ ^ (k * m') * s_par⁻¹ ^ k := by
  rw [← LogConcaveEntropy278.Affine.mat_det, mat_whitenBlocksEquiv, Matrix.det_diagonal,
    Fin.prod_univ_add]
  have h1 : (∏ a : Fin (k * m'),
      if (Fin.castAdd k a).val < k * m' then s_perp⁻¹ else s_par⁻¹) = s_perp⁻¹ ^ (k * m') := by
    simp [Finset.prod_const]
  have h2 : (∏ b : Fin k,
      if (Fin.natAdd (k * m') b).val < k * m' then s_perp⁻¹ else s_par⁻¹) = s_par⁻¹ ^ k := by
    have : ∀ b : Fin k, ¬ (Fin.natAdd (k * m') b).val < k * m' := fun b => by simp
    simp [this, Finset.prod_const]
  rw [h1, h2]

theorem whitenBlocks_isotropic {k m' : ℕ} {f : Vec (k * m' + k) → ℝ}
    (hf : LogConcaveDensity f) (hmean : LogConcaveEntropy278.Affine.mean f = 0)
    {v_perp v_par : ℝ} (hv_perp : 0 < v_perp) (hv_par : 0 < v_par)
    (hcov : LogConcaveEntropy278.Affine.cov f =
      Matrix.diagonal (fun idx : Fin (k * m' + k) => if idx.val < k * m' then v_perp else v_par)) :
    IsotropicLogConcave
      (LogConcaveEntropy278.Affine.transform
        (whitenBlocksEquiv k m' (Real.sqrt_pos.mpr hv_perp) (Real.sqrt_pos.mpr hv_par)) 0 f) := by
  let L := whitenBlocksEquiv k m' (Real.sqrt_pos.mpr hv_perp) (Real.sqrt_pos.mpr hv_par)
  refine ⟨logConcave_transform_linear L hf, ?_, ?_⟩
  · rw [LogConcaveEntropy278.Affine.mean_transform L 0 hf.law hf.moments, hmean, map_zero, add_zero]
  · rw [LogConcaveEntropy278.Affine.cov_transform L 0 hf.law hf.moments,
      mat_whitenBlocksEquiv, hcov, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs
      · have hsq : Real.sqrt v_perp * Real.sqrt v_perp = v_perp := Real.mul_self_sqrt hv_perp.le
        have hpos : Real.sqrt v_perp ≠ 0 := (Real.sqrt_pos.mpr hv_perp).ne'
        calc (Real.sqrt v_perp)⁻¹ * v_perp * (Real.sqrt v_perp)⁻¹
            = (Real.sqrt v_perp)⁻¹ * (Real.sqrt v_perp * Real.sqrt v_perp) * (Real.sqrt v_perp)⁻¹ := by
                rw [hsq]
          _ = 1 := by field_simp [hpos]
      · have hsq : Real.sqrt v_par * Real.sqrt v_par = v_par := Real.mul_self_sqrt hv_par.le
        have hpos : Real.sqrt v_par ≠ 0 := (Real.sqrt_pos.mpr hv_par).ne'
        calc (Real.sqrt v_par)⁻¹ * v_par * (Real.sqrt v_par)⁻¹
            = (Real.sqrt v_par)⁻¹ * (Real.sqrt v_par * Real.sqrt v_par) * (Real.sqrt v_par)⁻¹ := by
                rw [hsq]
          _ = 1 := by field_simp [hpos]
    · simp [hij]

theorem whitenBlocks_diffEntropy {k m' : ℕ} {f : Vec (k * m' + k) → ℝ}
    (hf : LogConcaveDensity f) {s_perp s_par : ℝ} (hs_perp : 0 < s_perp) (hs_par : 0 < s_par) :
    diffEntropy (LogConcaveEntropy278.Affine.transform (whitenBlocksEquiv k m' hs_perp hs_par) 0 f) =
      diffEntropy f - (k * m' : ℝ) * Real.log s_perp - (k : ℝ) * Real.log s_par := by
  let L := whitenBlocksEquiv k m' hs_perp hs_par
  rw [diffEntropy, LogConcaveEntropy278.Affine.entropy_transform L 0 hf.law,
    det_whitenBlocksEquiv, abs_of_pos (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_inv, Real.log_inv]
  change diffEntropy f + _ = _
  push_cast
  ring

end ProjectionLoss.SubspaceRank

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal MatrixOrder

namespace ProjectionLoss.ConditionalDisplacement

/-!
For a coupling of two log-concave densities, factor the conditional expectation of
the first coordinate through the second. The resulting conditional displacement is
the conditional expectation of the ordinary one, so all bounds concern the same law.
-/

variable {n : ℕ} {π : Measure (Vec n × Vec n)} {f g : Vec n → ℝ}

private abbrev givenY (n : ℕ) : MeasurableSpace (Vec n × Vec n) :=
  MeasurableSpace.comap Prod.snd inferInstance

private theorem marginal_L2 (hf : LogConcaveDensity f) :
    MemLp id 2 (LogConcaveEntropy278.densityMeasure volume f) := by
  refine MemLp.of_eval fun i => ?_
  exact (memLp_two_iff_integrable_sq (continuous_apply i).aestronglyMeasurable).2
    (hf.law.integrable_iff.mpr (hf.moments i))

private def euclidean (n : ℕ) : Vec n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  toEuclid.toContinuousLinearEquiv.toContinuousLinearMap

private theorem norm_euclidean (x : Vec n) : ‖euclidean n x‖ = euclidNorm x := by
  rw [PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private theorem condition [IsProbabilityMeasure π]
    (hX : Integrable (Prod.fst : Vec n × Vec n → Vec n) π)
    (hY : Integrable (Prod.snd : Vec n × Vec n → Vec n) π) :
    ∃ M : Vec n → Vec n, IsCondMean π M ∧
      (fun z : Vec n × Vec n => z.2 - M z.2) =ᵐ[π]
        π[(fun z => z.2 - z.1) | givenY n] := by
  have hle : givenY n ≤ (inferInstance : MeasurableSpace (Vec n × Vec n)) := measurable_snd.comap_le
  have hs : StronglyMeasurable[givenY n] (π[Prod.fst | givenY n]) :=
    stronglyMeasurable_condExp
  obtain ⟨M, hM, heq⟩ := hs.exists_eq_measurable_comp
  refine ⟨M, ⟨hM.measurable, ?_, ?_⟩, ?_⟩
  · have h : Integrable (M ∘ Prod.snd) π := heq ▸ integrable_condExp
    simpa only [Function.comp_apply, norm_euclidean] using ((euclidean n).integrable_comp h).norm
  · intro i A hA
    have hset : MeasurableSet[givenY n] (Prod.snd ⁻¹' A) := ⟨A, hA, rfl⟩
    have h := setIntegral_condExp hle hX hset
    rw [heq] at h
    have hint : Integrable (M ∘ Prod.snd) π := heq ▸ integrable_condExp
    let L : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact ((L.integral_comp_comm (hX.restrict (s := Prod.snd ⁻¹' A))).trans
      (congrArg L h.symm)).trans (L.integral_comp_comm hint.restrict).symm
  · have hm : Measurable[givenY n] (Prod.snd : Vec n × Vec n → Vec n) :=
      measurable_iff_comap_le.mpr le_rfl
    have h := (condExp_sub hY hX (givenY n)).symm
    rw [condExp_of_stronglyMeasurable hle hm.stronglyMeasurable hY, heq] at h
    exact h

private theorem displacements (hf : LogConcaveDensity f) (hg : LogConcaveDensity g)
    (hπ : IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g)) :
    MemLp (fun z : Vec n × Vec n => z.2 - z.1) 2 π ∧
    ∃ M : Vec n → Vec n, IsCondMean π M ∧
      (fun z : Vec n × Vec n => z.2 - M z.2) =ᵐ[π]
        π[(fun z => z.2 - z.1) | givenY n] := by
  have := hπ.prob
  have hX : MemLp Prod.fst 2 π :=
    (marginal_L2 hf).comp_measurePreserving (f := Prod.fst) ⟨measurable_fst, hπ.fst⟩
  have hY : MemLp Prod.snd 2 π :=
    (marginal_L2 hg).comp_measurePreserving (f := Prod.snd) ⟨measurable_snd, hπ.snd⟩
  exact ⟨hY.sub hX, condition (hX.integrable (by norm_num)) (hY.integrable (by norm_num))⟩

variable {D d : Vec n × Vec n → Vec n}

private theorem square_integrable (hD : MemLp D 2 π) :
    Integrable (fun z => euclidNormSq (D z)) π :=
  integrable_finsetSum Finset.univ fun i _ => (hD.eval i).integrable_sq

/-- Integrating the quadratic form is legitimate since every pair of coordinates
has integrable product. -/
private theorem moment_quad (hD : MemLp D 2 π) (v : Vec n) :
    star v ⬝ᵥ (dispSecondMoment π D).mulVec v = ∫ z, (dot v (D z)) ^ 2 ∂π := by
  have hmul (i j : Fin n) : Integrable (fun z => D z i * D z j) π :=
    (hD.eval i).integrable_mul (hD.eval j)
  simp only [star_trivial, dot, Matrix.mulVec, dotProduct, dispSecondMoment, Matrix.of_apply,
    Finset.mul_sum]
  have hfn : (fun z => (∑ i : Fin n, v i * D z i) ^ 2) =
      fun z => ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (D z i * D z j) := by
    funext z
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfn, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hmul i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hmul i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

private def direction (v : Vec n) : Vec n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := dot v
      map_add' := by intros; simp [dot, mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; exact dot_smul_right _ _ _ }

private theorem second_moment_le [IsProbabilityMeasure π] (hD : MemLp D 2 π)
    (hd : d =ᵐ[π] π[D | givenY n]) :
    LoewnerLE (dispSecondMoment π d) (dispSecondMoment π D) := by
  have hd2 : MemLp d 2 π := (memLp_congr_ae hd).2 (hD.condExp (by norm_num))
  rw [LoewnerLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
      dispSecondMoment, Matrix.of_apply, mul_comm]
  rw [Matrix.sub_mulVec, dotProduct_sub, moment_quad hD, moment_quad hd2, sub_nonneg]
  have hproj : (fun z => dot v (d z)) =ᵐ[π] π[direction v ∘ D | givenY n] :=
    (hd.fun_comp (direction v)).trans
      ((direction v).comp_condExp_comm (hD.integrable (by norm_num)))
  have hint : Integrable (fun z => (dot v (D z)) ^ 2) π := by
    refine ((square_integrable hD).const_mul (euclidNormSq v)).mono'
      (((direction v).integrable_comp (hD.integrable (by norm_num))).1.pow 2)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact dot_sq_le_mul _ _
  have hnorm : Integrable (fun z => ‖(direction v ∘ D) z‖ ^ (2 : ℝ)) π := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using! hint
  rw [integral_congr_ae (hproj.mono fun _ h => congrArg (fun x : ℝ => x ^ 2) h)]
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using!
    integral_norm_condExp_rpow_le (m := givenY n) (by norm_num : (1 : ℝ) ≤ 2) hnorm

/-- The matrix budget transfers to a conditional mean on the very same coupling.
Both matrix integrals have finite second moments. -/
theorem matrix (hf : LogConcaveDensity f) (hg : LogConcaveDensity g)
    (hπ : IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g))
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) S) :
    Integrable (fun z => euclidNormSq (z.2 - z.1)) π ∧
    ∃ M : Vec n → Vec n, IsCondMean π M ∧
      Integrable (fun z => euclidNormSq (z.2 - M z.2)) π ∧
      LoewnerLE (dispSecondMoment π (fun z => z.2 - M z.2)) S := by
  have := hπ.prob
  obtain ⟨hD, M, hM, hd⟩ := displacements hf hg hπ
  refine ⟨square_integrable hD, M, hM, square_integrable
    ((memLp_congr_ae hd).2 (hD.condExp (by norm_num))), ?_⟩
  have h := second_moment_le hD hd
  unfold LoewnerLE at *
  simpa only [sub_add_sub_cancel] using hS.add h

private theorem lp_le (hD : Integrable D π) (hd : d =ᵐ[π] π[D | givenY n])
    {p : ℝ≥0∞} (hp : 1 ≤ p) : lpDispNorm p π d ≤ lpDispNorm p π D := by
  have hcomm : euclidean n ∘ d =ᵐ[π] π[euclidean n ∘ D | givenY n] :=
    (hd.fun_comp (euclidean n)).trans ((euclidean n).comp_condExp_comm hD)
  have hnorm (u : Vec n × Vec n → Vec n) (hu : Integrable u π) :
      lpDispNorm p π u = eLpNorm (euclidean n ∘ u) p π := by
    rw [← eLpNorm_norm (euclidean n ∘ u) ((euclidean n).integrable_comp hu).1]
    simp only [lpDispNorm, Function.comp_apply, norm_euclidean]
  rw [hnorm d (integrable_condExp.congr hd.symm), hnorm D hD, eLpNorm_congr_ae hcomm]
  exact eLpNorm_condExp_le_eLpNorm _ hp

/-- Conditional expectation preserves the fixed space of P. The Euclidean norm
contracts for every exponent from one through infinity. -/
theorem subspace (hf : LogConcaveDensity f) (hg : LogConcaveDensity g)
    (hπ : IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g))
    {P : Matrix (Fin n) (Fin n) ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {w : ℝ}
    (hP : ∀ᵐ z ∂π, InRange P (z.2 - z.1))
    (hw : lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w) :
    ∃ M : Vec n → Vec n, IsCondMean π M ∧
      (∀ᵐ z ∂π, InRange P (z.2 - M z.2)) ∧
      lpDispNorm p π (fun z => z.2 - M z.2) ≤ ENNReal.ofReal w := by
  have := hπ.prob
  obtain ⟨hD, M, hM, hd⟩ := displacements hf hg hπ
  have hint := hD.integrable (by norm_num)
  refine ⟨M, hM, ?_, (lp_le hint hd hp).trans hw⟩
  let T := P.mulVecLin.toContinuousLinearMap
  have heq : T ∘ (fun z => z.2 - z.1) =ᵐ[π] (fun z => z.2 - z.1) := hP
  exact ((hd.fun_comp T).trans (T.comp_condExp_comm hint)).trans
    ((condExp_congr_ae heq).trans hd.symm)

end ProjectionLoss.ConditionalDisplacement

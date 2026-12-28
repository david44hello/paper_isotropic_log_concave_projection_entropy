-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

/-!
# Theorem 7.1 (`th:spectrum`) and Corollary 7.2 (`cor:ranknoise`)

Spectral upper and lower bounds for the entropy gain under independent subgaussian noise,
and the specialization to fixed-rank noise `Γ = t P_F`.
-/

/-! ## Section 1: Spectral and Orthogonal Matrix Helpers -/

private theorem mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have hm : AEStronglyMeasurable g (Measure.map f μ) :=
    hmp.map_eq.symm ▸ hg.aestronglyMeasurable
  exact (integral_map hmp.measurable.aemeasurable hm).symm.trans (by rw [hmp.map_eq])

private theorem integrable_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have h2 : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine (h1.add h2).congr (.of_forall fun x => ?_)
    simp [Finset.sum_insert ha]

private theorem dot_mulVec_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Vec n) :
    dot x (A.mulVec y) = dot (A.transpose.mulVec x) y := by
  rw [dot_comm, dot_mulVec_transpose, dot_comm]

private theorem quadForm_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (x : Vec n) : 0 ≤ quadForm A x := by
  have h := hA.dotProduct_mulVec_nonneg x
  simpa [quadForm, dot, dotProduct] using h

private theorem isOrthogonal_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    IsOrthogonalMatrix (U : Matrix (Fin n) (Fin n) ℝ) := by
  have h := Unitary.coe_star_mul_self U
  simpa [IsOrthogonalMatrix, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem IsOrthogonalMatrix.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsOrthogonalMatrix A) (hB : IsOrthogonalMatrix B) :
    IsOrthogonalMatrix (A * B) := by
  rw [IsOrthogonalMatrix, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose,
    hA, Matrix.one_mul, hB]

private theorem IsOrthogonalMatrix.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsOrthogonalMatrix A) : IsOrthogonalMatrix A.transpose := by
  rw [IsOrthogonalMatrix, Matrix.transpose_transpose, hA.mul_transpose]

private theorem spectral_decomp_real {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ.PosSemidef) :
    let U : Matrix (Fin n) (Fin n) ℝ := hΓ.isHermitian.eigenvectorUnitary
    IsOrthogonalMatrix U ∧
    Γ = U * Matrix.diagonal hΓ.isHermitian.eigenvalues * U.transpose := by
  refine ⟨isOrthogonal_unitary hΓ.isHermitian.eigenvectorUnitary, ?_⟩
  have h := hΓ.isHermitian.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

private theorem quadForm_conj_diagonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (x : Vec n) :
    quadForm (U * Matrix.diagonal d * U.transpose) x =
      ∑ i : Fin n, d i * (U.transpose.mulVec x i) ^ 2 := by
  have h1 : quadForm (U * Matrix.diagonal d * U.transpose) x =
      dot (U.transpose.mulVec x) ((Matrix.diagonal d).mulVec (U.transpose.mulVec x)) := by
    rw [quadForm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_right,
      ← Matrix.mulVec_mulVec]
  rw [h1]
  simp only [dot, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem conj_diagonal_posSemidef {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (U * Matrix.diagonal d * U.transpose).PosSemidef := by
  have hD : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal hd
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U

private theorem conj_diagonal_posDef {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthogonalMatrix U) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (U * Matrix.diagonal d * U.transpose).PosDef := by
  have hH : (U * Matrix.diagonal d * U.transpose).IsHermitian :=
    (conj_diagonal_posSemidef U (fun i => (hd i).le)).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
  have hne : U.transpose.mulVec x ≠ 0 := by
    intro h0
    apply hx
    have := congrArg U.mulVec h0
    rw [Matrix.mulVec_mulVec, hU.mul_transpose, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hq : dotProduct (star x) ((U * Matrix.diagonal d * U.transpose).mulVec x) =
      ∑ i : Fin n, d i * (U.transpose.mulVec x i) ^ 2 := by
    have : dotProduct (star x) ((U * Matrix.diagonal d * U.transpose).mulVec x) =
        quadForm (U * Matrix.diagonal d * U.transpose) x := by
      simp [quadForm, dot, dotProduct]
    rw [this, quadForm_conj_diagonal]
  rw [hq]
  have hex : ∃ i, U.transpose.mulVec x i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  calc (0 : ℝ) < d i₀ * (U.transpose.mulVec x i₀) ^ 2 :=
        mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)
    _ ≤ ∑ i : Fin n, d i * (U.transpose.mulVec x i) ^ 2 :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hd i).le (sq_nonneg _)) (Finset.mem_univ i₀)

private theorem conj_diagonal_inv {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthogonalMatrix U) {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (U * Matrix.diagonal d * U.transpose)⁻¹ =
      U * Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose := by
  refine Matrix.inv_eq_right_inv ?_
  calc (U * Matrix.diagonal d * U.transpose) *
        (U * Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose)
      = U * Matrix.diagonal d * (U.transpose * U) *
          Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) * U.transpose := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = U * 1 * U.transpose := by
        rw [Matrix.diagonal_mul_diagonal]
        have : Matrix.diagonal (fun i => d i * (d i)⁻¹) = 1 := by
          ext i j
          by_cases h : i = j
          · subst h; simp [mul_inv_cancel₀ (hd i)]
          · simp [h]
        rw [this]
    _ = 1 := by rw [Matrix.mul_one, hU.mul_transpose]

private theorem conj_diagonal_det {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthogonalMatrix U) (d : Fin n → ℝ) :
    (U * Matrix.diagonal d * U.transpose).det = ∏ i : Fin n, d i := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hsq : U.det * U.det = 1 := by rw [← sq]; exact hU.det_sq
  calc U.det * (∏ i, d i) * U.det = (U.det * U.det) * ∏ i, d i := by ring
    _ = ∏ i, d i := by rw [hsq, one_mul]

private theorem conj_diagonal_trace {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOrthogonalMatrix U) (d : Fin n → ℝ) :
    (U * Matrix.diagonal d * U.transpose).trace = ∑ i : Fin n, d i := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

private theorem quadForm_posDef_lower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ v : Vec n, α * euclidNormSq v ≤ quadForm A v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun v => ?_⟩
    simp [euclidNormSq, quadForm, dot]
  · obtain ⟨hU, hspec⟩ := spectral_decomp_real hA.posSemidef
    let U : Matrix (Fin n) (Fin n) ℝ := hA.posSemidef.isHermitian.eigenvectorUnitary
    let ev := hA.posSemidef.isHermitian.eigenvalues
    have hev_pos : ∀ i : Fin n, 0 < ev i := hA.eigenvalues_pos
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let α : ℝ := Finset.univ.inf' hne ev
    have hα_pos : 0 < α := by
      rw [Finset.lt_inf'_iff]; exact fun i _ => hev_pos i
    refine ⟨α, hα_pos, fun v => ?_⟩
    rw [hspec, quadForm_conj_diagonal]
    have hnorm : euclidNormSq (U.transpose.mulVec v) = euclidNormSq v := by
      rw [← dot_self, ← dot_self, dot_mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hU.mul_transpose, Matrix.one_mulVec]
    rw [← hnorm, euclidNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ i)) (sq_nonneg _)

/-! ## Section 2: Subgaussian Noise Helpers and Upper Bound of Theorem 7.1 -/

private theorem cosh_ge_one_add_sq_div_two (a : ℝ) :
    1 + a ^ 2 / 2 ≤ (Real.exp a + Real.exp (-a)) / 2 := by
  let ψ : ℝ → ℝ := fun t => (Real.exp t + Real.exp (-t)) / 2 - 1 - t ^ 2 / 2
  let ψ' : ℝ → ℝ := fun t => (Real.exp t - Real.exp (-t)) / 2 - t
  have hderiv_neg_exp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    intro t
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using h
  have hderiv1 : ∀ t, HasDerivAt ψ (ψ' t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp s + Real.exp (-s))
        (Real.exp t - Real.exp (-t)) t := by
      have := (Real.hasDerivAt_exp t).fun_add (hderiv_neg_exp t)
      simpa [sub_eq_add_neg] using this
    have h2 := ((h1.div_const 2).sub_const 1).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    convert h2 using 1
    dsimp [ψ']; ring
  have hderiv2 : ∀ t, HasDerivAt ψ' ((Real.exp t + Real.exp (-t)) / 2 - 1) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp s - Real.exp (-s))
        (Real.exp t + Real.exp (-t)) t := by
      have := (Real.hasDerivAt_exp t).fun_sub (hderiv_neg_exp t)
      simpa [sub_neg_eq_add] using this
    exact (h1.div_const 2).fun_sub (hasDerivAt_id t)
  have hdd_nn : ∀ t, 0 ≤ (Real.exp t + Real.exp (-t)) / 2 - 1 := fun t => by
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have hsq : 0 ≤ (Real.exp t - 1) ^ 2 := sq_nonneg _
    rw [Real.exp_neg]
    have hmul : 2 * Real.exp t ≤ Real.exp t * Real.exp t + 1 := by nlinarith
    have hdiv : 2 ≤ Real.exp t + (Real.exp t)⁻¹ := by
      have h1 : 2 ≤ (Real.exp t * Real.exp t + 1) / Real.exp t := (le_div_iff₀ hpos).mpr hmul
      have h2 : (Real.exp t * Real.exp t + 1) / Real.exp t = Real.exp t + (Real.exp t)⁻¹ := by
        field_simp [hpos.ne']
      linarith
    linarith
  have hψ'_mono : Monotone ψ' :=
    monotone_of_deriv_nonneg (fun t => (hderiv2 t).differentiableAt)
      (fun t => by rw [(hderiv2 t).deriv]; exact hdd_nn t)
  have hψ'0 : ψ' 0 = 0 := by simp [ψ']
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_nonneg : 0 ≤ ψ a := by
    rcases le_total 0 a with ha | ha
    · have hmono : MonotoneOn ψ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hderiv1 t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv1 t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hderiv1 t).deriv, ← hψ'0]
            exact hψ'_mono (le_of_lt (by simpa [interior_Ici] using ht)))
      rw [← hψ0]
      exact hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ha ha
    · have hanti : AntitoneOn ψ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (hderiv1 t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv1 t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hderiv1 t).deriv, ← hψ'0]
            exact hψ'_mono (le_of_lt (by simpa [interior_Iic] using ht)))
      rw [← hψ0]
      exact hanti ha (by simp : (0 : ℝ) ∈ Set.Iic 0) ha
  dsimp [ψ] at hψ_nonneg
  linarith

private theorem IsSubgaussianNoise.integrable_dot_sq {n : ℕ} {μ : Measure (Vec n)}
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ) (v : Vec n) :
    Integrable (fun w : Vec n => (dot v w) ^ 2) μ := by
  have hdom : Integrable (fun w : Vec n => Real.exp (dot v w) + Real.exp (dot (-v) w)) μ :=
    (hμ.mgfInt v).add (hμ.mgfInt (-v))
  have hcont : Continuous (fun w : Vec n => (dot v w) ^ 2) := by
    unfold dot; fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hneg : dot (-v) w = -dot v w := by
    simp [dot, Finset.sum_neg_distrib]
  rw [hneg]
  have hc := cosh_ge_one_add_sq_div_two (dot v w)
  linarith

private theorem IsSubgaussianNoise.integrable_sq {n : ℕ} {μ : Measure (Vec n)}
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ) (i : Fin n) :
    Integrable (fun w : Vec n => w i ^ 2) μ := by
  have h := hμ.integrable_dot_sq (Pi.single i 1)
  refine h.congr (.of_forall fun w => ?_)
  have heq : dot (Pi.single i (1 : ℝ)) w = w i := by
    simp only [dot]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  dsimp only
  rw [heq]

private theorem IsSubgaussianNoise.second_moment_le {n : ℕ} {μ : Measure (Vec n)}
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ) (v : Vec n) :
    (∫ w, (dot v w) ^ 2 ∂μ) ≤ quadForm Γ v := by
  let _ := hμ.prob
  set σ2 : ℝ := quadForm Γ v
  have hstep : ∀ t : ℝ, 0 < t →
      (∫ w, (dot v w) ^ 2 ∂μ) ≤ 2 * (Real.exp (t ^ 2 * σ2 / 2) - 1) / t ^ 2 := by
    intro t ht
    have hpos_int : ∀ u : Vec n, 0 < ∫ w, Real.exp (dot u w) ∂μ := fun u => by
      have hnn : 0 ≤ fun w : Vec n => Real.exp (dot u w) := fun w => (Real.exp_pos _).le
      refine (integral_nonneg hnn).lt_of_ne ?_
      intro h0
      have hae := (integral_eq_zero_iff_of_nonneg hnn (hμ.mgfInt u)).mp h0.symm
      have hfalse : ∀ᵐ w ∂μ, False := hae.mono fun w hw => (Real.exp_pos _).ne' hw
      simp [ae_iff] at hfalse
    have hmgf1 : (∫ w, Real.exp (t * dot v w) ∂μ) ≤ Real.exp (t ^ 2 * σ2 / 2) := by
      have hb := hμ.mgfBound (t • v)
      have hdot : (fun w => Real.exp (dot (t • v) w)) = fun w => Real.exp (t * dot v w) := by
        funext w; rw [dot_smul_left]
      have hq : quadForm Γ (t • v) = t ^ 2 * σ2 := by
        simp only [quadForm, Matrix.mulVec_smul, dot_smul_left, dot_smul_right, σ2]; ring
      rw [hdot, hq] at hb
      have hp : 0 < ∫ w, Real.exp (t * dot v w) ∂μ := by
        simpa only [hdot] using hpos_int (t • v)
      have := Real.exp_le_exp.mpr hb
      rwa [Real.exp_log hp] at this
    have hmgf2 : (∫ w, Real.exp (-(t * dot v w)) ∂μ) ≤ Real.exp (t ^ 2 * σ2 / 2) := by
      have hb := hμ.mgfBound ((-t) • v)
      have hdot : (fun w => Real.exp (dot ((-t) • v) w)) = fun w => Real.exp (-(t * dot v w)) := by
        funext w; rw [dot_smul_left, neg_mul]
      have hq : quadForm Γ ((-t) • v) = t ^ 2 * σ2 := by
        simp only [quadForm, Matrix.mulVec_smul, dot_smul_left, dot_smul_right, σ2]; ring
      rw [hdot, hq] at hb
      have hp : 0 < ∫ w, Real.exp (-(t * dot v w)) ∂μ := by
        simpa only [hdot] using hpos_int ((-t) • v)
      have := Real.exp_le_exp.mpr hb
      rwa [Real.exp_log hp] at this
    have hint1 : Integrable (fun w => Real.exp (t * dot v w)) μ := by
      simpa only [dot_smul_left] using hμ.mgfInt (t • v)
    have hint2 : Integrable (fun w => Real.exp (-(t * dot v w))) μ := by
      have := hμ.mgfInt ((-t) • v)
      simpa only [dot_smul_left, neg_mul] using this
    have hlow : 1 + (t ^ 2 / 2) * (∫ w, (dot v w) ^ 2 ∂μ) ≤
        (∫ w, (Real.exp (t * dot v w) + Real.exp (-(t * dot v w))) / 2 ∂μ) := by
      have h1 : Integrable (fun w : Vec n => 1 + (t ^ 2 / 2) * (dot v w) ^ 2) μ :=
        (integrable_const (1 : ℝ)).add ((hμ.integrable_dot_sq v).const_mul _)
      have h2 : Integrable (fun w : Vec n => (Real.exp (t * dot v w) + Real.exp (-(t * dot v w))) / 2) μ :=
        (hint1.add hint2).div_const 2
      have hmono : (∫ w, (1 + (t ^ 2 / 2) * (dot v w) ^ 2) ∂μ) ≤
          ∫ w, (Real.exp (t * dot v w) + Real.exp (-(t * dot v w))) / 2 ∂μ := by
        refine integral_mono h1 h2 fun w => ?_
        have hc := cosh_ge_one_add_sq_div_two (t * dot v w)
        have hsq : (t * dot v w) ^ 2 / 2 = t ^ 2 / 2 * (dot v w) ^ 2 := by ring
        linarith
      rw [integral_add (integrable_const _) ((hμ.integrable_dot_sq v).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
      exact hmono
    have hup : (∫ w, (Real.exp (t * dot v w) + Real.exp (-(t * dot v w))) / 2 ∂μ) ≤
        Real.exp (t ^ 2 * σ2 / 2) := by
      rw [integral_div, integral_add hint1 hint2]
      linarith
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    rw [le_div_iff₀ ht2]
    linarith
  have htend : Tendsto (fun u : ℝ => 2 * ((Real.exp (u * (σ2 / 2)) - 1) / u))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (σ2 / 2))) := by
    have hd : HasDerivAt (fun u : ℝ => Real.exp (u * (σ2 / 2))) (σ2 / 2) 0 := by
      have h := (Real.hasDerivAt_exp (0 * (σ2 / 2))).comp 0
        ((hasDerivAt_id (0 : ℝ)).mul_const (σ2 / 2))
      simpa [Function.comp_def] using h
    have hslope := hd.tendsto_slope_zero_right
    have hslope' : Tendsto (fun u : ℝ => (Real.exp (u * (σ2 / 2)) - 1) / u)
        (𝓝[>] (0 : ℝ)) (𝓝 (σ2 / 2)) := by
      refine hslope.congr fun u => ?_
      simp [smul_eq_mul, inv_mul_eq_div]
    exact hslope'.const_mul 2
  have htend_sq : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
      have h0 : Tendsto (fun t : ℝ => t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sq_pos_of_pos ht
  have htend_comp : Tendsto (fun t : ℝ => 2 * (Real.exp (t ^ 2 * σ2 / 2) - 1) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 σ2) := by
    have h := htend.comp htend_sq
    have hval : 2 * (σ2 / 2) = σ2 := by ring
    rw [hval] at h
    refine h.congr fun t => ?_
    change 2 * ((Real.exp (t ^ 2 * (σ2 / 2)) - 1) / t ^ 2) =
      2 * (Real.exp (t ^ 2 * σ2 / 2) - 1) / t ^ 2
    have harg : t ^ 2 * (σ2 / 2) = t ^ 2 * σ2 / 2 := by ring
    rw [harg]
    ring
  exact ge_of_tendsto htend_comp (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hstep t ht)

private theorem IsSubgaussianNoise.map_linear {n : ℕ} {μ : Measure (Vec n)}
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsSubgaussianNoise (μ.map A.mulVec) (A * Γ * A.transpose) := by
  let _ := hμ.prob
  have hm : Measurable A.mulVec := A.mulVecLin.continuous_of_finiteDimensional.measurable
  have hprob : IsProbabilityMeasure (μ.map A.mulVec) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpsd : (A * Γ * A.transpose).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hμ.psd.mul_mul_conjTranspose_same A
  refine ⟨hprob, hpsd, fun u => ?_, fun u => ?_⟩
  · have hcont : Continuous (fun w : Vec n => Real.exp (dot u w)) := by
      unfold dot; fun_prop
    rw [integrable_map_measure hcont.aestronglyMeasurable hm.aemeasurable]
    have hcomp : (fun w => Real.exp (dot u w)) ∘ A.mulVec =
        fun w => Real.exp (dot (A.transpose.mulVec u) w) := by
      funext w
      simp only [Function.comp_apply]
      rw [dot_mulVec_right]
    rw [hcomp]
    exact hμ.mgfInt (A.transpose.mulVec u)
  · have hcont : Continuous (fun w : Vec n => Real.exp (dot u w)) := by
      unfold dot; fun_prop
    rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
    have hcomp : (fun w => Real.exp (dot u (A.mulVec w))) =
        fun w => Real.exp (dot (A.transpose.mulVec u) w) := by
      funext w; rw [dot_mulVec_right]
    rw [hcomp]
    have hq : quadForm Γ (A.transpose.mulVec u) = quadForm (A * Γ * A.transpose) u := by
      calc quadForm Γ (A.transpose.mulVec u)
          = dot (A.transpose.mulVec u) (Γ.mulVec (A.transpose.mulVec u)) := rfl
        _ = dot u (A.mulVec (Γ.mulVec (A.transpose.mulVec u))) := (dot_mulVec_right A u _).symm
        _ = dot u ((A * Γ * A.transpose).mulVec u) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = quadForm (A * Γ * A.transpose) u := rfl
    rw [← hq]
    exact hμ.mgfBound (A.transpose.mulVec u)

private theorem envelopeQ_bddAbove {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (y : Vec n) :
    ∃ M : ℝ, ∀ x : Vec n, f x * Real.exp (-(quadForm B⁻¹ (y - x)) / 4) ≤ M := by
  obtain ⟨z, _, hM⟩ := hf.mode
  refine ⟨f z, fun x => ?_⟩
  have hq : 0 ≤ quadForm B⁻¹ (y - x) := quadForm_nonneg_of_posSemidef hB.inv.posSemidef (y - x)
  calc f x * Real.exp (-(quadForm B⁻¹ (y - x)) / 4)
      ≤ f x * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (hf.nonneg x)
    _ = f x := mul_one _
    _ ≤ f z := hM x

private theorem envelopeQ_le_mode {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) {z : Vec n}
    (hM : ∀ x, f x ≤ f z) (y : Vec n) :
    envelopeQ f B y ≤ f z := by
  refine ciSup_le fun x => ?_
  have hq : 0 ≤ quadForm B⁻¹ (y - x) := quadForm_nonneg_of_posSemidef hB.inv.posSemidef (y - x)
  calc f x * Real.exp (-(quadForm B⁻¹ (y - x)) / 4)
      ≤ f x * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (hf.nonneg x)
    _ = f x := mul_one _
    _ ≤ f z := hM x

private theorem envelopeQ_ge_point {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (y x : Vec n) :
    f x * Real.exp (-(quadForm B⁻¹ (y - x)) / 4) ≤ envelopeQ f B y := by
  obtain ⟨M, hM⟩ := envelopeQ_bddAbove hf hB y
  exact le_ciSup ⟨M, Set.forall_mem_range.mpr hM⟩ x

private theorem envelopeQ_lowerSemicontinuous {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    LowerSemicontinuous (envelopeQ f B) := by
  intro y a ha
  obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup ha
  have hcont : Continuous (fun y' : Vec n => f x * Real.exp (-(quadForm B⁻¹ (y' - x)) / 4)) := by
    unfold quadForm dot Matrix.mulVec dotProduct
    fun_prop
  filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hx)] with y' hy'
  exact hy'.trans_le (envelopeQ_ge_point hf hB y' x)

private theorem envelopeQ_pos {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (y : Vec n) :
    0 < envelopeQ f B y := by
  obtain ⟨z, hz, _⟩ := hf.mode
  exact (mul_pos hz (Real.exp_pos _)).trans_le (envelopeQ_ge_point hf hB y z)

private theorem integrable_envelopeQ {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    Integrable (envelopeQ f B) volume := by
  obtain ⟨z, _, hM⟩ := hf.mode
  obtain ⟨A, c, hA, hc, hdec⟩ := hf.exp_decay
  obtain ⟨α, hα, hquad⟩ := quadForm_posDef_lower hB.inv
  let κ : ℝ := min (c / 2) (α / 16)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  let Cdom : ℝ := max A (f z * Real.exp (α / 16))
  have hCdom : 0 ≤ Cdom := le_trans hA.le (le_max_left _ _)
  have hdom : ∀ y : Vec n, envelopeQ f B y ≤
      Cdom * ∏ i : Fin n, Real.exp (-(κ / (max n 1 : ℝ)) * |y i|) := by
    intro y
    have hnorm_bound : Real.exp (-κ * ‖y‖) ≤
        ∏ i : Fin n, Real.exp (-(κ / (max n 1 : ℝ)) * |y i|) := by
      have hsum_le : (∑ i : Fin n, |y i|) ≤ (max n 1 : ℝ) * ‖y‖ := by
        calc (∑ i : Fin n, |y i|)
            ≤ ∑ _i : Fin n, ‖y‖ := Finset.sum_le_sum fun i _ => by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
          _ = (n : ℝ) * ‖y‖ := by simp
          _ ≤ (max n 1 : ℝ) * ‖y‖ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left n 1) (norm_nonneg _)
      rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr; rw [← Finset.mul_sum]
      have hnpos : (0 : ℝ) < (max n 1 : ℝ) := by positivity
      have hdiv : (∑ i : Fin n, |y i|) / (max n 1 : ℝ) ≤ ‖y‖ :=
        (div_le_iff₀ hnpos).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv hκ.le
      have heq : -(κ / (max n 1 : ℝ)) * ∑ i : Fin n, |y i| =
          -(κ * ((∑ i : Fin n, |y i|) / (max n 1 : ℝ))) := by ring
      linarith
    refine ciSup_le fun x => ?_
    have hq_nn : 0 ≤ quadForm B⁻¹ (y - x) :=
      quadForm_nonneg_of_posSemidef hB.inv.posSemidef (y - x)
    have hpt : f x * Real.exp (-(quadForm B⁻¹ (y - x)) / 4) ≤ Cdom * Real.exp (-κ * ‖y‖) := by
      rcases le_total (‖y‖ / 2) ‖x‖ with hx | hx
      · calc f x * Real.exp (-(quadForm B⁻¹ (y - x)) / 4)
            ≤ f x * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (hf.nonneg x)
          _ = f x := mul_one _
          _ ≤ A * Real.exp (-c * ‖x‖) := hdec x
          _ ≤ A * Real.exp (-κ * ‖y‖) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le
              have hκc : κ ≤ c / 2 := min_le_left _ _
              nlinarith [norm_nonneg y]
          _ ≤ Cdom * Real.exp (-κ * ‖y‖) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      · have hyx : ‖y‖ / 2 ≤ ‖y - x‖ := by
          have hsub : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
            simpa only [sub_add_cancel] using norm_add_le (y - x) x
          linarith
        have hsq_le : ‖y - x‖ ^ 2 ≤ euclidNormSq (y - x) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [euclidNormSq, Subsingleton.elim (y - x) 0]
          · have hpi := (pi_norm_le_iff_of_nonneg (euclidNorm_nonneg (y - x))).mpr fun i => by
              rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg ((y - x) j))
                (Finset.mem_univ i))
            calc ‖y - x‖ ^ 2 ≤ (euclidNorm (y - x)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hpi 2
              _ = euclidNormSq (y - x) := euclidNorm_sq _
        have hq_ge : (α / 16) * ‖y‖ ^ 2 ≤ quadForm B⁻¹ (y - x) / 4 := by
          have h1 : (‖y‖ / 2) ^ 2 ≤ ‖y - x‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hyx 2
          have h2 := hquad (y - x)
          nlinarith
        have hlin : κ * ‖y‖ - α / 16 ≤ (α / 16) * ‖y‖ ^ 2 := by
          have hκα : κ ≤ α / 16 := min_le_right _ _
          have hsq : 0 ≤ (‖y‖ - 1) ^ 2 := sq_nonneg _
          nlinarith [norm_nonneg y]
        calc f x * Real.exp (-(quadForm B⁻¹ (y - x)) / 4)
            ≤ f z * Real.exp (-(α / 16) * ‖y‖ ^ 2) :=
              mul_le_mul (hM x) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                (hf.nonneg z)
          _ ≤ f z * Real.exp (α / 16 - κ * ‖y‖) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hf.nonneg z)
          _ = (f z * Real.exp (α / 16)) * Real.exp (-κ * ‖y‖) := by
              rw [show α / 16 - κ * ‖y‖ = α / 16 + (-κ * ‖y‖) by ring, Real.exp_add, mul_assoc]
          _ ≤ Cdom * Real.exp (-κ * ‖y‖) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    exact hpt.trans (mul_le_mul_of_nonneg_left hnorm_bound hCdom)
  have hint_prod : Integrable (fun y : Vec n =>
      Cdom * ∏ i : Fin n, Real.exp (-(κ / (max n 1 : ℝ)) * |y i|)) volume :=
    (Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) =>
      Real.exp (-(κ / (max n 1 : ℝ)) * |t|))
      (fun _ => integrable_exp_neg_abs (by positivity))).const_mul Cdom
  refine hint_prod.mono' (envelopeQ_lowerSemicontinuous hf hB).measurable.aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (envelopeQ_pos hf hB y).le]
  exact hdom y

private theorem integral_envelopeQ_pos {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    0 < ∫ y : Vec n, envelopeQ f B y := by
  have h1 : (∫ y : Vec n, f y) ≤ ∫ y : Vec n, envelopeQ f B y := by
    refine integral_mono hf.law.integrable (integrable_envelopeQ hf hB) fun y => ?_
    have h := envelopeQ_ge_point hf hB y y
    simpa [sub_self, quadForm, dot, Matrix.mulVec_zero] using h
  rw [hf.mass] at h1
  linarith

private theorem measurePreserving_noiseSub_prob {n : ℕ} (ν : Measure (Vec n))
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : Vec n × Vec n => p.2 - p.1) (ν.prod volume) volume := by
  have hm : Measurable (fun p : Vec n × Vec n => p.2 - p.1) := measurable_snd.sub measurable_fst
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  change (∫⁻ w, volume ((fun y => y - w) ⁻¹' s) ∂ν) = volume s
  simp_rw [fun w => (measurePreserving_sub_right volume w).measure_preimage hs.nullMeasurableSet]
  rw [lintegral_const, measure_univ, mul_one]

private theorem quadForm_sub_le_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (a b : Vec n) :
    quadForm A (a - b) ≤ 2 * quadForm A a + 2 * quadForm A b := by
  have hq_nn : 0 ≤ quadForm A (a + b) := quadForm_nonneg_of_posSemidef hA (a + b)
  have hsymm : A.transpose = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  have hba : dot b (A.mulVec a) = dot a (A.mulVec b) := by
    rw [dot_mulVec_right, hsymm, dot_comm]
  have hdot_sub_r : ∀ x y z : Vec n, dot x (y - z) = dot x y - dot x z := fun x y z => by
    rw [dot_comm, dot_sub_left, dot_comm y x, dot_comm z x]
  have hdot_add_r : ∀ x y z : Vec n, dot x (y + z) = dot x y + dot x z := fun x y z => by
    rw [dot_comm, dot_add_left, dot_comm y x, dot_comm z x]
  have hexp1 : quadForm A (a - b) = quadForm A a - 2 * dot a (A.mulVec b) + quadForm A b := by
    change dot (a - b) (A.mulVec (a - b)) = dot a (A.mulVec a) - 2 * dot a (A.mulVec b) + dot b (A.mulVec b)
    rw [Matrix.mulVec_sub, dot_sub_left, hdot_sub_r, hdot_sub_r, hba]
    ring
  have hexp2 : quadForm A (a + b) = quadForm A a + 2 * dot a (A.mulVec b) + quadForm A b := by
    change dot (a + b) (A.mulVec (a + b)) = dot a (A.mulVec a) + 2 * dot a (A.mulVec b) + dot b (A.mulVec b)
    rw [Matrix.mulVec_add, dot_add_left, hdot_add_r, hdot_add_r, hba]
    ring
  linarith

private theorem convolve_envelopeQ_props {n : ℕ}
    {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {η : Measure (Vec n)} [IsProbabilityMeasure η]
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    Measurable (convolveNoise η (envelopeQ f B)) ∧
    (∫ y : Vec n, convolveNoise η (envelopeQ f B) y) = (∫ y : Vec n, envelopeQ f B y) ∧
    (∀ y : Vec n, 0 < convolveNoise η (envelopeQ f B) y) ∧
    (∃ z₀ c₀ : ℝ, 0 < c₀ ∧ (∀ y, convolveNoise η (envelopeQ f B) y ≤ z₀) ∧
      ∃ x₀ : Vec n, ∀ y : Vec n,
        c₀ * Real.exp (-(quadForm B⁻¹ (y - x₀)) / 2) ≤ convolveNoise η (envelopeQ f B) y) ∧
    (∀ u w₁ : Vec n,
      Real.exp (-(quadForm B⁻¹ w₁) / 4) * convolveNoise η f u ≤
        convolveNoise η (envelopeQ f B) (u + w₁)) := by
  obtain ⟨z₀, hz₀_pos, hz₀_max⟩ := hf.mode
  have hQ_meas : Measurable (envelopeQ f B) := (envelopeQ_lowerSemicontinuous hf hB).measurable
  have hQ_int : Integrable (envelopeQ f B) volume := integrable_envelopeQ hf hB
  have hQ_pos : ∀ y, 0 < envelopeQ f B y := envelopeQ_pos hf hB
  have hQ_le : ∀ y, envelopeQ f B y ≤ f z₀ := envelopeQ_le_mode hf hB hz₀_max
  have hQ_joint_int : Integrable (fun p : Vec n × Vec n => envelopeQ f B (p.2 - p.1)) (η.prod volume) :=
    (measurePreserving_noiseSub_prob η).integrable_comp_of_integrable hQ_int
  have hQ_w_int : ∀ y : Vec n, Integrable (fun w₀ : Vec n => envelopeQ f B (y - w₀)) η := fun y =>
    (integrable_const (f z₀)).mono'
      (hQ_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (.of_forall fun w₀ => by rw [Real.norm_of_nonneg (hQ_pos _).le]; exact hQ_le _)
  have hR_meas : Measurable (convolveNoise η (envelopeQ f B)) := by
    have hm_joint : Measurable (fun p : Vec n × Vec n => envelopeQ f B (p.2 - p.1)) :=
      hQ_meas.comp (measurable_snd.sub measurable_fst)
    exact (hm_joint.stronglyMeasurable.integral_prod_left' (μ := η)).measurable
  have hR_mass : (∫ y : Vec n, convolveNoise η (envelopeQ f B) y) = ∫ y : Vec n, envelopeQ f B y := by
    change (∫ y : Vec n, ∫ w₀, envelopeQ f B (y - w₀) ∂η) = ∫ y : Vec n, envelopeQ f B y
    rw [← integral_prod_symm _ hQ_joint_int]
    exact mp_integral_comp (measurePreserving_noiseSub_prob η) hQ_int
  have hR_pos : ∀ y : Vec n, 0 < convolveNoise η (envelopeQ f B) y := fun y => by
    have hnn : 0 ≤ fun w₀ : Vec n => envelopeQ f B (y - w₀) := fun w₀ => (hQ_pos _).le
    refine (integral_nonneg hnn).lt_of_ne ?_
    intro h0
    have hae := (integral_eq_zero_iff_of_nonneg hnn (hQ_w_int y)).mp h0.symm
    have hfalse : ∀ᵐ w₀ ∂η, False := hae.mono fun w₀ hw => (hQ_pos _).ne' hw
    simp [ae_iff] at hfalse
  have hR_le : ∀ y : Vec n, convolveNoise η (envelopeQ f B) y ≤ f z₀ := fun y => by
    calc convolveNoise η (envelopeQ f B) y = ∫ w₀, envelopeQ f B (y - w₀) ∂η := rfl
      _ ≤ ∫ _w₀, f z₀ ∂η := integral_mono (hQ_w_int y) (integrable_const _) fun w₀ => hQ_le _
      _ = f z₀ := by rw [integral_const, probReal_univ, one_smul]
  let c₀ : ℝ := ∫ w₀, Real.exp (-(quadForm B⁻¹ w₀) / 2) ∂η
  have hc₀_int : Integrable (fun w₀ : Vec n => Real.exp (-(quadForm B⁻¹ w₀) / 2)) η := by
    have hcont : Continuous (fun w₀ : Vec n => Real.exp (-(quadForm B⁻¹ w₀) / 2)) := by
      unfold quadForm dot Matrix.mulVec dotProduct; fun_prop
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (.of_forall fun w₀ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [quadForm_nonneg_of_posSemidef hB.inv.posSemidef w₀])
  have hc₀_pos : 0 < c₀ := by
    have hnn : 0 ≤ fun w₀ : Vec n => Real.exp (-(quadForm B⁻¹ w₀) / 2) := fun _ => (Real.exp_pos _).le
    refine (integral_nonneg hnn).lt_of_ne ?_
    intro h0
    have hae := (integral_eq_zero_iff_of_nonneg hnn hc₀_int).mp h0.symm
    have hfalse : ∀ᵐ w₀ ∂η, False := hae.mono fun w₀ hw => (Real.exp_pos _).ne' hw
    simp [ae_iff] at hfalse
  refine ⟨hR_meas, hR_mass, hR_pos, ⟨f z₀, f z₀ * c₀, by positivity, hR_le, z₀, fun y => ?_⟩, fun u w₁ => ?_⟩
  · have hle : ∀ w₀ : Vec n,
        f z₀ * Real.exp (-(quadForm B⁻¹ (y - z₀)) / 2) * Real.exp (-(quadForm B⁻¹ w₀) / 2) ≤
          envelopeQ f B (y - w₀) := fun w₀ => by
      have h1 := envelopeQ_ge_point hf hB (y - w₀) z₀
      have hsub : y - w₀ - z₀ = (y - z₀) - w₀ := by abel
      rw [hsub] at h1
      have ht := quadForm_sub_le_two hB.inv.posSemidef (y - z₀) w₀
      calc f z₀ * Real.exp (-(quadForm B⁻¹ (y - z₀)) / 2) * Real.exp (-(quadForm B⁻¹ w₀) / 2)
          = f z₀ * Real.exp (-(2 * quadForm B⁻¹ (y - z₀) + 2 * quadForm B⁻¹ w₀) / 4) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ f z₀ * Real.exp (-(quadForm B⁻¹ ((y - z₀) - w₀)) / 4) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hz₀_pos.le
        _ ≤ envelopeQ f B (y - w₀) := h1
    calc f z₀ * c₀ * Real.exp (-(quadForm B⁻¹ (y - z₀)) / 2)
        = (f z₀ * Real.exp (-(quadForm B⁻¹ (y - z₀)) / 2)) * c₀ := by ring
      _ = ∫ w₀, (f z₀ * Real.exp (-(quadForm B⁻¹ (y - z₀)) / 2)) *
            Real.exp (-(quadForm B⁻¹ w₀) / 2) ∂η := by rw [integral_const_mul]
      _ ≤ ∫ w₀, envelopeQ f B (y - w₀) ∂η :=
          integral_mono (hc₀_int.const_mul _) (hQ_w_int y) hle
  · have hf_w_int : Integrable (fun w₀ : Vec n => f (u - w₀)) η :=
      (integrable_const (f z₀)).mono'
        (hf.upper.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (.of_forall fun w₀ => by rw [Real.norm_of_nonneg (hf.nonneg _)]; exact hz₀_max _)
    calc Real.exp (-(quadForm B⁻¹ w₁) / 4) * convolveNoise η f u
        = ∫ w₀, Real.exp (-(quadForm B⁻¹ w₁) / 4) * f (u - w₀) ∂η := by
          rw [integral_const_mul]; rfl
      _ ≤ ∫ w₀, envelopeQ f B (u + w₁ - w₀) ∂η := by
          refine integral_mono (hf_w_int.const_mul _) (hQ_w_int (u + w₁)) fun w₀ => ?_
          have h1 := envelopeQ_ge_point hf hB (u + w₁ - w₀) (u - w₀)
          have hsub : u + w₁ - w₀ - (u - w₀) = w₁ := by abel
          rw [hsub, mul_comm] at h1
          exact h1

private theorem convolve_envelopeQ_entropy_bound {n : ℕ}
    {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {μ : Measure (Vec n)} {Γ : Matrix (Fin n) (Fin n) ℝ} (hμ : IsSubgaussianNoise μ Γ)
    {P₀ P₁ B : Matrix (Fin n) (Fin n) ℝ}
    (hPsum : ∀ w, P₀.mulVec w + P₁.mulVec w = w)
    (hB : B.PosDef) :
    diffEntropy (convolveNoise μ f) - diffEntropy (convolveNoise (μ.map P₀.mulVec) f) ≤
      Real.log (∫ y : Vec n, envelopeQ f B y) +
        (1 / 4 : ℝ) * ∫ w, quadForm B⁻¹ (P₁.mulVec w) ∂μ := by
  let _ := hμ.prob
  have hmP₀ : Measurable P₀.mulVec := P₀.mulVecLin.continuous_of_finiteDimensional.measurable
  have hη_sub : IsSubgaussianNoise (μ.map P₀.mulVec) (P₀ * Γ * P₀.transpose) := hμ.map_linear P₀
  let _ := hη_sub.prob
  obtain ⟨z₀, _, hz₀_max⟩ := hf.mode
  set η := μ.map P₀.mulVec
  set g := convolveNoise η f
  set h := convolveNoise μ f
  set R := convolveNoise η (envelopeQ f B)
  have hlaw_g : LogConcaveEntropy278.Law volume g :=
    LogConcaveEntropy278.law_noiseOutput η hf.law hz₀_max hf.moments hη_sub.integrable_sq
  have hlaw_h : LogConcaveEntropy278.Law volume h :=
    LogConcaveEntropy278.law_noiseOutput μ hf.law hz₀_max hf.moments hμ.integrable_sq
  obtain ⟨hR_meas, hR_mass, hR_pos, ⟨M_R, c_R, hcR_pos, hR_le, x₀, hR_low⟩, hR_ge_g⟩ :=
    convolve_envelopeQ_props hf (η := η) hB
  have hR_pos_mass : 0 < ∫ y : Vec n, R y := by
    rw [hR_mass]; exact integral_envelopeQ_pos hf hB
  -- Integrability of `h y * log (R y)`:
  have hlogR_lower : ∀ y : Vec n,
      Real.log c_R - quadForm B⁻¹ (y - x₀) / 2 ≤ Real.log (R y) := fun y => by
    have h1 := Real.log_le_log (by positivity) (hR_low y)
    rw [Real.log_mul hcR_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
    change Real.log c_R - quadForm B⁻¹ (y - x₀) / 2 ≤ Real.log (convolveNoise η (envelopeQ f B) y)
    linarith
  have hlogR_upper : ∀ y : Vec n, Real.log (R y) ≤ Real.log M_R := fun y =>
    Real.log_le_log (hR_pos y) (hR_le y)
  have hh_mom := LogConcaveEntropy278.finiteSecondMoments_noiseOutput μ hf.law hf.moments
    hμ.integrable_sq
  have hquad_h_int : Integrable (fun y : Vec n => h y * quadForm B⁻¹ (y - x₀)) volume := by
    have hexp : (fun y : Vec n => h y * quadForm B⁻¹ (y - x₀)) =
        fun y => ∑ i : Fin n, ∑ j : Fin n, B⁻¹ i j * ((y - x₀) i * (y - x₀) j * h y) := by
      funext y
      simp only [quadForm, dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    refine integrable_sum Finset.univ fun i _ => integrable_sum Finset.univ fun j _ => ?_
    exact (LogConcaveEntropy278.Affine.integrable_shifted_mul hlaw_h hh_mom x₀ i j).const_mul _
  have hcross_int : Integrable (fun y : Vec n => h y * Real.log (R y)) volume := by
    refine integrable_of_le_of_le
      (hlaw_h.integrable.aestronglyMeasurable.mul hR_meas.log.aestronglyMeasurable)
      (.of_forall fun y => mul_le_mul_of_nonneg_left (hlogR_lower y) (hlaw_h.nonneg y))
      (.of_forall fun y => mul_le_mul_of_nonneg_left (hlogR_upper y) (hlaw_h.nonneg y))
      ?_ (hlaw_h.integrable.mul_const _)
    have : (fun y => h y * (Real.log c_R - quadForm B⁻¹ (y - x₀) / 2)) =
        fun y => h y * Real.log c_R - (h y * quadForm B⁻¹ (y - x₀)) / 2 := by
      funext y; ring
    rw [this]
    exact (hlaw_h.integrable.mul_const _).sub (hquad_h_int.div_const 2)
  have hgibbs : diffEntropy h ≤ Real.log (∫ y, R y) - ∫ y, h y * Real.log (R y) :=
    LogConcaveEntropy278.entropy_le_log_integral_sub_integral hlaw_h hR_pos_mass
      (.of_forall fun y => (hR_pos y).le) (.of_forall fun y _ => hR_pos y) hcross_int
  -- Rewrite `∫ y, h y * log (R y)` via shear `(w, x) ↦ (w, x + w)`:
  have hmp_add : MeasurePreserving (fun p : Vec n × Vec n => (p.1, p.2 + p.1))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (measurable_snd.add measurable_fst)
      (.of_forall fun w => (measurePreserving_add_right volume w).map_eq)
  have hjoint_logR_int : Integrable (fun p : Vec n × Vec n => f (p.2 - p.1) * Real.log (R p.2))
      (μ.prod volume) := by
    have hlaw_j := LogConcaveEntropy278.law_noiseJoint μ hf.law
    have hm : AEStronglyMeasurable (fun p : Vec n × Vec n => f (p.2 - p.1) * Real.log (R p.2))
        (μ.prod volume) :=
      hlaw_j.integrable.aestronglyMeasurable.mul hR_meas.log.aestronglyMeasurable.comp_snd
    refine (integrable_prod_iff' hm).2 ⟨?_, hcross_int.norm.congr ?_⟩
    · filter_upwards [hlaw_j.integrable.prod_left_ae] with y hy
      exact hy.mul_const (Real.log (R y))
    · filter_upwards with y
      change ‖h y * Real.log (R y)‖ = ∫ w, ‖f (y - w) * Real.log (R y)‖ ∂μ
      simp_rw [norm_mul, Real.norm_of_nonneg (hlaw_h.nonneg _), Real.norm_of_nonneg (hf.nonneg _)]
      rw [integral_mul_const]; rfl
  have hjoint_logR_eq : (∫ y, h y * Real.log (R y)) =
      ∫ p : Vec n × Vec n, f p.2 * Real.log (R (p.2 + p.1)) ∂(μ.prod volume) := by
    have h1 : (∫ p : Vec n × Vec n, f (p.2 - p.1) * Real.log (R p.2) ∂(μ.prod volume)) =
        ∫ y, h y * Real.log (R y) := by
      rw [integral_prod_symm _ hjoint_logR_int]
      simp_rw [integral_mul_const]; rfl
    rw [← h1, ← mp_integral_comp hmp_add hjoint_logR_int]
    congr 1; funext ⟨w, x⟩
    simp only [add_sub_cancel_right]
  have hfx_logR_int : Integrable (fun p : Vec n × Vec n => f p.2 * Real.log (R (p.2 + p.1)))
      (μ.prod volume) := by
    have h1 := hmp_add.integrable_comp_of_integrable hjoint_logR_int
    refine h1.congr (.of_forall fun ⟨w, x⟩ => ?_)
    simp only [Function.comp_apply, add_sub_cancel_right]
  -- Rewrite `-diffEntropy g` via `(w, x) ↦ (P₀ w, x + P₀ w)`:
  have hmp_P₀ : MeasurePreserving (fun p : Vec n × Vec n => (P₀.mulVec p.1, p.2 + P₀.mulVec p.1))
      (μ.prod volume) (η.prod volume) := by
    have hstep1 : MeasurePreserving (fun p : Vec n × Vec n => (P₀.mulVec p.1, p.2))
        (μ.prod volume) (η.prod volume) := by
      refine ⟨hmP₀.prodMap measurable_id, ?_⟩
      change Measure.map (Prod.map P₀.mulVec id) (μ.prod volume) = η.prod volume
      rw [← Measure.map_prod_map _ _ hmP₀ measurable_id, Measure.map_id]
    have hstep2 : MeasurePreserving (fun p : Vec n × Vec n => (p.1, p.2 + p.1))
        (η.prod volume) (η.prod volume) :=
      (MeasurePreserving.id η).skew_product (measurable_snd.add measurable_fst)
        (.of_forall fun w₀ => (measurePreserving_add_right volume w₀).map_eq)
    exact hstep2.comp hstep1
  obtain ⟨hcross_g_int, hcross_g_eq⟩ := LogConcaveEntropy278.noiseOutput_cross_integral η hf.law hlaw_g
  have hfx_logg_int : Integrable (fun p : Vec n × Vec n => f p.2 * Real.log (g (p.2 + P₀.mulVec p.1)))
      (μ.prod volume) := by
    have h1 := hmp_P₀.integrable_comp_of_integrable hcross_g_int
    refine h1.congr (.of_forall fun ⟨w, x⟩ => ?_)
    change LogConcaveEntropy278.noiseJoint f (P₀.mulVec w, x + P₀.mulVec w) *
        Real.log (LogConcaveEntropy278.noiseOutput η f (x + P₀.mulVec w)) =
      f x * Real.log (LogConcaveEntropy278.noiseOutput η f (x + P₀.mulVec w))
    simp only [LogConcaveEntropy278.noiseJoint, add_sub_cancel_right]
  have hfx_logg_eq : (∫ p : Vec n × Vec n, f p.2 * Real.log (g (p.2 + P₀.mulVec p.1)) ∂(μ.prod volume)) =
      -diffEntropy g := by
    have h1 := mp_integral_comp hmp_P₀ hcross_g_int
    simp only [LogConcaveEntropy278.noiseJoint, add_sub_cancel_right] at h1
    change (∫ p : Vec n × Vec n, f p.2 * Real.log (LogConcaveEntropy278.noiseOutput η f (p.2 + P₀.mulVec p.1))
      ∂(μ.prod volume)) = -diffEntropy g
    rw [h1]
    change (∫ z : Vec n × Vec n, LogConcaveEntropy278.noiseJoint f z *
      Real.log (LogConcaveEntropy278.noiseOutput η f z.2) ∂(η.prod volume)) = -diffEntropy g
    rw [hcross_g_eq, diffEntropy, LogConcaveEntropy278.entropy, neg_neg]
    rfl
  have hpos_g_ae : ∀ᵐ p : Vec n × Vec n ∂(μ.prod volume),
      0 < f p.2 → 0 < g (p.2 + P₀.mulVec p.1) := by
    have h1 := LogConcaveEntropy278.noiseOutput_pos_ae η hf.law hf.upper.measurable
    have h2 := hmp_P₀.quasiMeasurePreserving.ae h1
    filter_upwards [h2] with ⟨w, x⟩ hwx
    change 0 < f x → 0 < LogConcaveEntropy278.noiseOutput η f (x + P₀.mulVec w)
    simpa only [LogConcaveEntropy278.noiseJoint, add_sub_cancel_right] using hwx
  -- Integrability of `quadForm B⁻¹ (P₁.mulVec w)` under `μ`:
  have hquad_P1_int : Integrable (fun w : Vec n => quadForm B⁻¹ (P₁.mulVec w)) μ := by
    have hexp : (fun w : Vec n => quadForm B⁻¹ (P₁.mulVec w)) =
        fun w => ∑ i : Fin n, ∑ j : Fin n,
          (P₁.transpose * B⁻¹ * P₁) i j * (w i * w j) := by
      funext w
      have hq : quadForm B⁻¹ (P₁.mulVec w) = quadForm (P₁.transpose * B⁻¹ * P₁) w := by
        calc quadForm B⁻¹ (P₁.mulVec w)
            = dot (P₁.mulVec w) (B⁻¹.mulVec (P₁.mulVec w)) := rfl
          _ = dot w (P₁.transpose.mulVec (B⁻¹.mulVec (P₁.mulVec w))) :=
              dot_mulVec_transpose P₁ w _
          _ = dot w ((P₁.transpose * B⁻¹ * P₁).mulVec w) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = quadForm (P₁.transpose * B⁻¹ * P₁) w := rfl
      rw [hq]
      simp only [quadForm, dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    refine integrable_sum Finset.univ fun i _ => integrable_sum Finset.univ fun j _ => ?_
    refine Integrable.const_mul ?_ _
    have hcont : Continuous (fun w : Vec n => w i * w j) := by fun_prop
    refine ((hμ.integrable_sq i).add (hμ.integrable_sq j)).mono' hcont.aestronglyMeasurable
      (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]
  have hprod_quad_int : Integrable (fun p : Vec n × Vec n =>
      f p.2 * (quadForm B⁻¹ (P₁.mulVec p.1) / 4)) (μ.prod volume) := by
    simpa only [mul_comm (f _)] using (hquad_P1_int.div_const 4).mul_prod hf.law.integrable
  have hprod_quad_eq : (∫ p : Vec n × Vec n,
      f p.2 * (quadForm B⁻¹ (P₁.mulVec p.1) / 4) ∂(μ.prod volume)) =
      (1 / 4 : ℝ) * ∫ w, quadForm B⁻¹ (P₁.mulVec w) ∂μ := by
    have : (fun p : Vec n × Vec n => f p.2 * (quadForm B⁻¹ (P₁.mulVec p.1) / 4)) =
        fun p => (quadForm B⁻¹ (P₁.mulVec p.1) / 4) * f p.2 := by funext p; ring
    rw [this, integral_prod_mul (fun w => quadForm B⁻¹ (P₁.mulVec w) / 4) f, hf.mass, mul_one,
      integral_div]
    ring
  have hmain_ae : (fun p : Vec n × Vec n =>
      f p.2 * Real.log (g (p.2 + P₀.mulVec p.1)) - f p.2 * (quadForm B⁻¹ (P₁.mulVec p.1) / 4))
      ≤ᵐ[μ.prod volume] fun p => f p.2 * Real.log (R (p.2 + p.1)) := by
    filter_upwards [hpos_g_ae] with ⟨w, x⟩ hgx
    rcases (hf.nonneg x).eq_or_lt with hfx0 | hfx_pos
    · simp [← hfx0]
    · have hgp : 0 < g (x + P₀.mulVec w) := hgx hfx_pos
      have hge := hR_ge_g (x + P₀.mulVec w) (P₁.mulVec w)
      have hadd : x + P₀.mulVec w + P₁.mulVec w = x + w := by rw [add_assoc, hPsum w]
      rw [hadd] at hge
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hgp) hge
      rw [Real.log_mul (Real.exp_ne_zero _) hgp.ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hfx_pos.le
      linarith
  have hmono := integral_mono_ae (hfx_logg_int.sub hprod_quad_int) hfx_logR_int hmain_ae
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub hfx_logg_int hprod_quad_int, hfx_logg_eq, hprod_quad_eq, ← hjoint_logR_eq] at hmono
  have hR_eq : (∫ y : Vec n, R y) = ∫ y : Vec n, envelopeQ f B y := hR_mass
  rw [hR_eq] at hgibbs
  change diffEntropy h - diffEntropy g ≤
    Real.log (∫ y : Vec n, envelopeQ f B y) + (1 / 4 : ℝ) * ∫ w, quadForm B⁻¹ (P₁.mulVec w) ∂μ
  linarith

private theorem thm_7_1_upper
    {C₆ C₂ : ℝ} (hC₆ : 0 < C₆) (hC₂ : 0 < C₂)
    (hheat : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (μ : Measure (Vec n)) (Γ : Matrix (Fin n) (Fin n) ℝ), IsSubgaussianNoise μ Γ →
        0 ≤ diffEntropy (convolveNoise μ f) - diffEntropy f ∧
        diffEntropy (convolveNoise μ f) - diffEntropy f ≤ C₆ * Real.sqrt ((n : ℝ) * Γ.trace))
    (hdet : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef → ∀ (s : ℝ), 0 < s →
        (∫ y : Vec n, envelopeQ f Γ y) ≤
          Real.sqrt (Real.exp s * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det))
    {n : ℕ} (hn : 1 ≤ n)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosSemidef) {s L : ℝ}
    (hspec : IsNoiseSpecParam Γ hΓ s L)
    {f : Vec n → ℝ} (hf : IsotropicLogConcave f)
    {μ : Measure (Vec n)} (hμ : IsSubgaussianNoise μ Γ) :
    diffEntropy (convolveNoise μ f) - diffEntropy f ≤
      L + (1 + 2 * Real.log (max 1 C₂) + C₆ * Real.sqrt 2) * s := by
  by_cases hΓ0 : Γ = 0
  · subst hΓ0
    simp only [IsNoiseSpecParam, ↓reduceIte] at hspec
    obtain ⟨rfl, rfl⟩ := hspec
    have hh := (hheat n hn f hf μ 0 hμ).2
    simpa [Matrix.trace_zero] using hh
  · simp only [IsNoiseSpecParam, hΓ0, ↓reduceIte] at hspec
    obtain ⟨hs_pos, hs_eq, hL_eq⟩ := hspec
    obtain ⟨hU, hdecomp⟩ := spectral_decomp_real hΓ
    set U : Matrix (Fin n) (Fin n) ℝ := (hΓ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    set ev := hΓ.isHermitian.eigenvalues
    have hev_nn : ∀ i, 0 ≤ ev i := hΓ.eigenvalues_nonneg
    let q : Fin n → ℝ := fun i => (n : ℝ) * ev i / s
    have hq_nn : ∀ i, 0 ≤ q i := fun i => by positivity [hev_nn i]
    let dP₀ : Fin n → ℝ := fun i => if q i < 1 then 1 else 0
    let dP₁ : Fin n → ℝ := fun i => if 1 ≤ q i then 1 else 0
    let P₀ : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal dP₀ * U.transpose
    let P₁ : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal dP₁ * U.transpose
    have hPsum_mat : P₀ + P₁ = 1 := by
      have h1 : Matrix.diagonal dP₀ + Matrix.diagonal dP₁ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
            dP₀, dP₁]
          split_ifs with h1 h2 <;> linarith
        · simp [hij]
      calc P₀ + P₁ = U * (Matrix.diagonal dP₀ + Matrix.diagonal dP₁) * U.transpose := by
            simp only [P₀, P₁, Matrix.mul_add, Matrix.add_mul]
        _ = U * 1 * U.transpose := by rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hU.mul_transpose]
    have hPsum : ∀ w, P₀.mulVec w + P₁.mulVec w = w := fun w => by
      rw [← Matrix.add_mulVec, hPsum_mat, Matrix.one_mulVec]
    let d₀ : Fin n → ℝ := fun i => if q i < 1 then ev i else 0
    let d₁ : Fin n → ℝ := fun i => if 1 ≤ q i then ev i else 0
    have hP₀_symm : P₀.transpose = P₀ := by
      simp only [P₀, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    have hΓ₀_eq : P₀ * Γ * P₀.transpose = U * Matrix.diagonal d₀ * U.transpose := by
      rw [hP₀_symm]
      have hmid : (U * Matrix.diagonal dP₀ * U.transpose) * (U * Matrix.diagonal ev * U.transpose) *
          (U * Matrix.diagonal dP₀ * U.transpose) =
          U * (Matrix.diagonal dP₀ * Matrix.diagonal ev * Matrix.diagonal dP₀) * U.transpose := by
        have hstep1 : U.transpose * (U * Matrix.diagonal ev) = Matrix.diagonal ev := by
          rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
        have hstep2 : U.transpose * (U * Matrix.diagonal dP₀) = Matrix.diagonal dP₀ := by
          rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
        calc (U * Matrix.diagonal dP₀ * U.transpose) * (U * Matrix.diagonal ev * U.transpose) *
              (U * Matrix.diagonal dP₀ * U.transpose)
            = U * Matrix.diagonal dP₀ * (U.transpose * (U * Matrix.diagonal ev)) *
                (U.transpose * (U * Matrix.diagonal dP₀)) * U.transpose := by
              simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal dP₀ * Matrix.diagonal ev * Matrix.diagonal dP₀ * U.transpose := by
              rw [hstep1, hstep2]
          _ = U * (Matrix.diagonal dP₀ * Matrix.diagonal ev * Matrix.diagonal dP₀) * U.transpose := by
              simp only [Matrix.mul_assoc]
      calc P₀ * Γ * P₀
          = (U * Matrix.diagonal dP₀ * U.transpose) * (U * Matrix.diagonal ev * U.transpose) *
              (U * Matrix.diagonal dP₀ * U.transpose) := by rw [hdecomp]
        _ = U * (Matrix.diagonal dP₀ * Matrix.diagonal ev * Matrix.diagonal dP₀) * U.transpose := hmid
        _ = U * Matrix.diagonal d₀ * U.transpose := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            have hdiag : Matrix.diagonal (fun i => dP₀ i * ev i * dP₀ i) = Matrix.diagonal d₀ := by
              congr 1; funext i; dsimp [dP₀, d₀]; split_ifs <;> ring
            rw [hdiag]
    let η := μ.map P₀.mulVec
    have hη_sub : IsSubgaussianNoise η (P₀ * Γ * P₀.transpose) := hμ.map_linear P₀
    have htr_le : (n : ℝ) * (P₀ * Γ * P₀.transpose).trace ≤ 2 * s ^ 2 := by
      rw [hΓ₀_eq, conj_diagonal_trace hU, Finset.mul_sum]
      have h1 : (∑ i : Fin n, (n : ℝ) * d₀ i) = s * ∑ i : Fin n, (if q i < 1 then q i else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [d₀, q]
        split_ifs
        · field_simp [hs_pos.ne']
        · ring
      rw [h1]
      have h2 : (∑ i : Fin n, (if q i < 1 then q i else 0)) ≤ 2 * s := by
        rw [hs_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hlt
        · have hden : 0 < 1 + q i := by linarith [hq_nn i]
          rw [mul_div_assoc', le_div_iff₀ hden]
          nlinarith [hq_nn i]
        · exact mul_nonneg (by norm_num) (div_nonneg (hq_nn i) (by linarith [hq_nn i]))
      nlinarith [hs_pos]
    have hgain0 : diffEntropy (convolveNoise η f) - diffEntropy f ≤ C₆ * Real.sqrt 2 * s := by
      have hh := (hheat n hn f hf η (P₀ * Γ * P₀.transpose) hη_sub).2
      have hsq : Real.sqrt ((n : ℝ) * (P₀ * Γ * P₀.transpose).trace) ≤ Real.sqrt 2 * s := by
        calc Real.sqrt ((n : ℝ) * (P₀ * Γ * P₀.transpose).trace)
            ≤ Real.sqrt (2 * s ^ 2) := Real.sqrt_le_sqrt htr_le
          _ = Real.sqrt 2 * Real.sqrt (s ^ 2) := Real.sqrt_mul (by norm_num) _
          _ = Real.sqrt 2 * s := by rw [Real.sqrt_sq hs_pos.le]
      calc diffEntropy (convolveNoise η f) - diffEntropy f
          ≤ C₆ * Real.sqrt ((n : ℝ) * (P₀ * Γ * P₀.transpose).trace) := hh
        _ ≤ C₆ * (Real.sqrt 2 * s) := mul_le_mul_of_nonneg_left hsq hC₆.le
        _ = C₆ * Real.sqrt 2 * s := by ring
    let I₁ : Finset (Fin n) := Finset.univ.filter fun i => 1 ≤ q i
    have hr_le : (I₁.card : ℝ) ≤ 2 * s := by
      have h1 : (I₁.card : ℝ) / 2 ≤ s := by
        rw [hs_eq]
        calc (I₁.card : ℝ) / 2
            = ∑ _i ∈ I₁, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
          _ ≤ ∑ i ∈ I₁, q i / (1 + q i) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hqi : 1 ≤ q i := (Finset.mem_filter.mp hi).2
              rw [div_le_div_iff₀ (by norm_num) (by linarith)]
              linarith
          _ ≤ ∑ i : Fin n, q i / (1 + q i) :=
              Finset.sum_le_univ_sum_of_nonneg fun i =>
                div_nonneg (hq_nn i) (by linarith [hq_nn i])
      linarith
    have hstep_eps : ∀ ε : ℝ, 0 < ε →
        diffEntropy (convolveNoise μ f) - diffEntropy (convolveNoise η f) ≤
          s / 2 + (1 / 2 : ℝ) * ∑ i : Fin n,
            Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ i + ε)) + (I₁.card : ℝ) / 4 := by
      intro ε hε
      let dB : Fin n → ℝ := fun i => d₁ i + ε
      have hdB_pos : ∀ i, 0 < dB i := fun i => by
        dsimp [dB, d₁]; split_ifs <;> linarith [hev_nn i]
      let B : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal dB * U.transpose
      have hB_pd : B.PosDef := conj_diagonal_posDef hU hdB_pos
      have hconv := convolve_envelopeQ_entropy_bound hf.logLaw hμ hPsum hB_pd
      have hdet_B := hdet n hn f hf B hB_pd s hs_pos
      have hlogQ : Real.log (∫ y : Vec n, envelopeQ f B y) ≤
          s / 2 + (1 / 2 : ℝ) * ∑ i : Fin n,
            Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * dB i) := by
        have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • B =
            U * Matrix.diagonal (fun i => 1 + (C₂ ^ 2 * (n : ℝ) / s) * dB i) * U.transpose := by
          have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) =
              U * Matrix.diagonal (fun _ => (1 : ℝ)) * U.transpose := by
            rw [Matrix.diagonal_one, Matrix.mul_one, hU.mul_transpose]
          have hsmul_diag : ∀ (c : ℝ) (v : Fin n → ℝ),
              c • Matrix.diagonal v = Matrix.diagonal (fun i => c * v i) := fun c v => by
            ext i j; by_cases hij : i = j <;> simp [hij]
          have h2 : (C₂ ^ 2 * (n : ℝ) / s) • B =
              U * Matrix.diagonal (fun i => (C₂ ^ 2 * (n : ℝ) / s) * dB i) * U.transpose := by
            dsimp [B]
            rw [← Matrix.smul_mul, ← Matrix.mul_smul, hsmul_diag]
          rw [h1, h2]
          simp only [← Matrix.mul_add, ← Matrix.add_mul, Matrix.diagonal_add]
        have hdet_eq : ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • B).det =
            ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * dB i) := by
          rw [hmat, conj_diagonal_det hU]
        have hfac_pos : ∀ i : Fin n, 0 < 1 + (C₂ ^ 2 * (n : ℝ) / s) * dB i := fun i => by
          have : 0 ≤ (C₂ ^ 2 * (n : ℝ) / s) * dB i := by positivity [hdB_pos i]
          linarith
        have hprod_pos : 0 < ∏ i : Fin n, (1 + (C₂ ^ 2 * (n : ℝ) / s) * dB i) :=
          Finset.prod_pos fun i _ => hfac_pos i
        have hlog1 := Real.log_le_log (integral_envelopeQ_pos hf.logLaw hB_pd) hdet_B
        rw [Real.log_sqrt (by rw [hdet_eq]; positivity), Real.log_mul (Real.exp_ne_zero _)
          (by rw [hdet_eq]; exact hprod_pos.ne'), Real.log_exp, hdet_eq,
          Real.log_prod (fun i _ => (hfac_pos i).ne')] at hlog1
        linarith
      have hquad_le : (∫ w, quadForm B⁻¹ (P₁.mulVec w) ∂μ) ≤ (I₁.card : ℝ) := by
        have hBinv : B⁻¹ = U * Matrix.diagonal (fun i => (dB i)⁻¹) * U.transpose :=
          conj_diagonal_inv hU (fun i => (hdB_pos i).ne')
        have hpoint : ∀ w : Vec n, quadForm B⁻¹ (P₁.mulVec w) =
            ∑ i ∈ I₁, (ev i + ε)⁻¹ * (dot (U.mulVec (Pi.single i 1)) w) ^ 2 := fun w => by
          rw [hBinv, quadForm_conj_diagonal]
          have hUP : U.transpose.mulVec (P₁.mulVec w) =
              fun i => dP₁ i * U.transpose.mulVec w i := by
            have hmat_UP : U.transpose * P₁ = Matrix.diagonal dP₁ * U.transpose := by
              dsimp [P₁]
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
            rw [Matrix.mulVec_mulVec, hmat_UP, ← Matrix.mulVec_mulVec]
            ext i
            simp [Matrix.mulVec_diagonal]
          rw [hUP]
          have hsum_eq : (∑ i : Fin n, (dB i)⁻¹ * (dP₁ i * U.transpose.mulVec w i) ^ 2) =
              ∑ i ∈ I₁, (ev i + ε)⁻¹ * (U.transpose.mulVec w i) ^ 2 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 1 ≤ q i)]
            have hzero : (∑ i ∈ Finset.univ.filter (fun i => ¬ 1 ≤ q i),
                (dB i)⁻¹ * (dP₁ i * U.transpose.mulVec w i) ^ 2) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hnot : ¬ 1 ≤ q i := (Finset.mem_filter.mp hi).2
              simp [dP₁, hnot]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hmem : 1 ≤ q i := (Finset.mem_filter.mp hi).2
            simp [dB, d₁, dP₁, hmem]
          rw [hsum_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcoord : U.transpose.mulVec w i = dot (U.mulVec (Pi.single i 1)) w := by
            rw [dot_mulVec_transpose]
            simp only [dot]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Pi.single_eq_of_ne hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hcoord]
        simp_rw [hpoint]
        rw [integral_finsetSum _ fun i _ => (hμ.integrable_dot_sq _).const_mul _]
        calc (∑ i ∈ I₁, ∫ w, (ev i + ε)⁻¹ * (dot (U.mulVec (Pi.single i 1)) w) ^ 2 ∂μ)
            = ∑ i ∈ I₁, (ev i + ε)⁻¹ * ∫ w, (dot (U.mulVec (Pi.single i 1)) w) ^ 2 ∂μ := by
              refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
          _ ≤ ∑ i ∈ I₁, (ev i + ε)⁻¹ * ev i := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hq_ev : quadForm Γ (U.mulVec (Pi.single i 1)) = ev i := by
                rw [hdecomp, quadForm_conj_diagonal, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [Pi.single_eq_of_ne hji]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith [hev_nn i]))
              rw [← hq_ev]
              exact hμ.second_moment_le _
          _ ≤ ∑ _i ∈ I₁, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [inv_mul_le_iff₀ (by linarith [hev_nn i])]
              linarith
          _ = (I₁.card : ℝ) := by simp
      linarith
    -- Let `ε → 0⁺`:
    have hcont_sum : ∀ (S : Finset (Fin n)),
        ContinuousAt (fun ε : ℝ => ∑ i ∈ S, Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ i + ε))) 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a t ha ih =>
        have hpos0 : 1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ a + 0) ≠ 0 := by
          have hd1 : 0 ≤ d₁ a := by dsimp [d₁]; split_ifs; exact hev_nn a; exact le_rfl
          have : 0 ≤ (C₂ ^ 2 * (n : ℝ) / s) * (d₁ a + 0) := by positivity
          linarith
        have hlin : ContinuousAt (fun ε : ℝ => 1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ a + ε)) 0 := by
          fun_prop
        have ha_cont : ContinuousAt (fun ε : ℝ => Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ a + ε))) 0 :=
          hlin.log hpos0
        simpa [Finset.sum_insert ha] using ha_cont.fun_add ih
    have hcont_rhs : ContinuousAt (fun ε : ℝ =>
        s / 2 + (1 / 2 : ℝ) * ∑ i : Fin n,
          Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ i + ε)) + (I₁.card : ℝ) / 4) 0 :=
      (continuousAt_const.add (continuousAt_const.mul (hcont_sum Finset.univ))).add continuousAt_const
    have htend_rhs : Tendsto (fun ε : ℝ =>
        s / 2 + (1 / 2 : ℝ) * ∑ i : Fin n,
          Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ i + ε)) + (I₁.card : ℝ) / 4)
        (𝓝[>] (0 : ℝ))
        (𝓝 (s / 2 + (1 / 2 : ℝ) * ∑ i : Fin n,
          Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ i + 0)) + (I₁.card : ℝ) / 4)) :=
      hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
    have hgain1 : diffEntropy (convolveNoise μ f) - diffEntropy (convolveNoise η f) ≤
        s / 2 + (1 / 2 : ℝ) * ∑ i : Fin n,
          Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ i + 0)) + (I₁.card : ℝ) / 4 :=
      ge_of_tendsto htend_rhs (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact hstep_eps ε hε)
    have hlog_sum : (1 / 2 : ℝ) * ∑ i : Fin n,
        Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ i + 0)) ≤
        L + (I₁.card : ℝ) * Real.log (max 1 C₂) := by
      have h1 : (∑ i : Fin n, Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ i + 0))) =
          ∑ i ∈ I₁, Real.log (1 + C₂ ^ 2 * q i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 1 ≤ q i)]
        have hzero : (∑ i ∈ Finset.univ.filter (fun i => ¬ 1 ≤ q i),
            Real.log (1 + (C₂ ^ 2 * (n : ℝ) / s) * (d₁ i + 0))) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hnot : ¬ 1 ≤ q i := (Finset.mem_filter.mp hi).2
          simp [d₁, hnot]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hmem : 1 ≤ q i := (Finset.mem_filter.mp hi).2
        simp only [d₁, hmem, ↓reduceIte, add_zero, q]
        congr 1; ring
      rw [h1]
      have h2 : (∑ i ∈ I₁, Real.log (1 + C₂ ^ 2 * q i)) ≤
          ∑ i ∈ I₁, (2 * Real.log (max 1 C₂) + Real.log (1 + q i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle_arg : 1 + C₂ ^ 2 * q i ≤ (max 1 C₂) ^ 2 * (1 + q i) := by
          have h1le : (1 : ℝ) ≤ (max 1 C₂) ^ 2 := by nlinarith [le_max_left 1 C₂]
          have hC2le : C₂ ^ 2 ≤ (max 1 C₂) ^ 2 :=
            pow_le_pow_left₀ hC₂.le (le_max_right 1 C₂) 2
          nlinarith [hq_nn i]
        calc Real.log (1 + C₂ ^ 2 * q i)
            ≤ Real.log ((max 1 C₂) ^ 2 * (1 + q i)) :=
              Real.log_le_log (by positivity [hq_nn i]) hle_arg
          _ = Real.log ((max 1 C₂) ^ 2) + Real.log (1 + q i) :=
              Real.log_mul (by positivity) (by linarith [hq_nn i])
          _ = 2 * Real.log (max 1 C₂) + Real.log (1 + q i) := by rw [Real.log_pow]; ring
      have h3 : (∑ i ∈ I₁, Real.log (1 + q i)) ≤ ∑ i : Fin n, Real.log (1 + q i) :=
        Finset.sum_le_univ_sum_of_nonneg fun i => Real.log_nonneg (by linarith [hq_nn i])
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
      rw [hL_eq]
      linarith
    have hlogM_nn : 0 ≤ Real.log (max 1 C₂) := Real.log_nonneg (le_max_left 1 C₂)
    have hprod_le : (I₁.card : ℝ) * Real.log (max 1 C₂) ≤ 2 * s * Real.log (max 1 C₂) :=
      mul_le_mul_of_nonneg_right hr_le hlogM_nn
    linarith

/-! ## Section 3: Gaussian Convolution, Orthogonal Invariance, and Block Additivity -/

private theorem gaussLaw_isProbability {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (gaussLaw Γ) := by
  have hm : Measurable (fromEuclid (n := n)) :=
    (WithLp.linearEquiv 2 ℝ (Vec n)).toContinuousLinearEquiv.continuous.measurable
  refine ⟨?_⟩
  rw [gaussLaw, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

private theorem gaussLaw_map_toLp {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) :
    (gaussLaw Γ).map (WithLp.toLp 2) =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Γ := by
  have hm1 : Measurable (WithLp.toLp 2 : Vec n → EuclideanSpace ℝ (Fin n)) :=
    (WithLp.linearEquiv 2 ℝ (Vec n)).symm.toContinuousLinearEquiv.continuous.measurable
  have hm2 : Measurable (fromEuclid (n := n)) :=
    (WithLp.linearEquiv 2 ℝ (Vec n)).toContinuousLinearEquiv.continuous.measurable
  rw [gaussLaw, Measure.map_map hm1 hm2]
  have hid : (WithLp.toLp 2 : Vec n → EuclideanSpace ℝ (Fin n)) ∘ fromEuclid = id := by
    funext x; rfl
  rw [hid, Measure.map_id]

private theorem gaussLaw_integrable_sq {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ.PosSemidef) (i : Fin n) :
    Integrable (fun w : Vec n => w i ^ 2) (gaussLaw Γ) := by
  have hm : Measurable (fromEuclid (n := n)) :=
    (WithLp.linearEquiv 2 ℝ (Vec n)).toContinuousLinearEquiv.continuous.measurable
  have hcont : Continuous (fun w : Vec n => w i ^ 2) := by fun_prop
  rw [gaussLaw, integrable_map_measure hcont.aestronglyMeasurable hm.aemeasurable]
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin n))) hΓ (i := i)
  have hmem : MemLp (id : ℝ → ℝ) (2 : ℝ≥0∞)
      (ProbabilityTheory.gaussianReal 0 (Γ i i).toNNReal) :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hint_sq : Integrable (fun r : ℝ => r ^ 2)
      (ProbabilityTheory.gaussianReal 0 (Γ i i).toNNReal) := by
    have h2 := hmem.integrable_sq
    simpa using h2
  have hcomp := hmp.integrable_comp_of_integrable hint_sq
  exact hcomp.congr (.of_forall fun x => rfl)

private theorem gaussLaw_zero (n : ℕ) :
    gaussLaw (0 : Matrix (Fin n) (Fin n) ℝ) = Measure.dirac 0 := by
  have : IsProbabilityMeasure (gaussLaw (0 : Matrix (Fin n) (Fin n) ℝ)) :=
    gaussLaw_isProbability 0
  refine (MeasurableEquiv.toLp 2 (Vec n)).map_measurableEquiv_injective ?_
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [MeasurableEquiv.coe_toLp, gaussLaw_map_toLp,
    ProbabilityTheory.charFun_multivariateGaussian Matrix.PosSemidef.zero]
  have hm : Measurable (WithLp.toLp 2 : Vec n → EuclideanSpace ℝ (Fin n)) :=
    (WithLp.linearEquiv 2 ℝ (Vec n)).symm.toContinuousLinearEquiv.continuous.measurable
  rw [Measure.map_dirac' hm]
  simp [MeasureTheory.charFun_dirac]

private theorem gaussLaw_conj_orth {n : ℕ} {Γ U : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ.PosSemidef) :
    gaussLaw (U * Γ * U.transpose) = (gaussLaw Γ).map U.mulVec := by
  have hpsd : (U * Γ * U.transpose).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.mul_mul_conjTranspose_same U
  have : IsProbabilityMeasure (gaussLaw (U * Γ * U.transpose)) := gaussLaw_isProbability _
  have : IsProbabilityMeasure (gaussLaw Γ) := gaussLaw_isProbability _
  have hmU : Measurable U.mulVec := U.mulVecLin.continuous_of_finiteDimensional.measurable
  have : IsProbabilityMeasure ((gaussLaw Γ).map U.mulVec) :=
    ⟨by rw [Measure.map_apply hmU MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine (MeasurableEquiv.toLp 2 (Vec n)).map_measurableEquiv_injective ?_
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hmToLp : Measurable (WithLp.toLp 2 : Vec n → EuclideanSpace ℝ (Fin n)) :=
    (WithLp.linearEquiv 2 ℝ (Vec n)).symm.toContinuousLinearEquiv.continuous.measurable
  have hmFromLp : Measurable (fromEuclid (n := n)) :=
    (WithLp.linearEquiv 2 ℝ (Vec n)).toContinuousLinearEquiv.continuous.measurable
  rw [MeasurableEquiv.coe_toLp, gaussLaw_map_toLp,
    ProbabilityTheory.charFun_multivariateGaussian hpsd]
  rw [Measure.map_map hmToLp hmU, gaussLaw, Measure.map_map (hmToLp.comp hmU) hmFromLp]
  rw [MeasureTheory.charFun_apply]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      Complex.exp ((@inner ℝ _ _ x t : ℂ) * Complex.I)) := by fun_prop
  rw [integral_map ((hmToLp.comp hmU).comp hmFromLp).aemeasurable hcont.aestronglyMeasurable]
  -- Rewrite inner product `⟪toLp 2 (U *ᵥ ofLp x), t⟫ = ⟪x, toLp 2 (Uᵀ *ᵥ ofLp t)⟫`
  let t' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (U.transpose.mulVec (WithLp.ofLp t))
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
      @inner ℝ _ _ (WithLp.toLp 2 (U.mulVec (WithLp.ofLp x))) t = @inner ℝ _ _ x t' := fun x => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, t']
    change dot (WithLp.ofLp t) (U.mulVec (WithLp.ofLp x)) =
      dot (U.transpose.mulVec (WithLp.ofLp t)) (WithLp.ofLp x)
    exact dot_mulVec_right U (WithLp.ofLp t) (WithLp.ofLp x)
  have heq_int :
      (∫ x, Complex.exp ((@inner ℝ _ _ (((WithLp.toLp 2 ∘ U.mulVec) ∘ fromEuclid) x) t : ℂ) *
        Complex.I) ∂ProbabilityTheory.multivariateGaussian 0 Γ) =
      MeasureTheory.charFun (ProbabilityTheory.multivariateGaussian 0 Γ) t' := by
    rw [MeasureTheory.charFun_apply]
    congr 1; funext x
    change Complex.exp ((@inner ℝ _ _ (WithLp.toLp 2 (U.mulVec (WithLp.ofLp x))) t : ℂ) *
      Complex.I) = Complex.exp ((@inner ℝ _ _ x t' : ℂ) * Complex.I)
    rw [hinner x]
  rw [heq_int, ProbabilityTheory.charFun_multivariateGaussian hΓ]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  have hquad : dotProduct (WithLp.ofLp t) ((U * Γ * U.transpose).mulVec (WithLp.ofLp t)) =
      dotProduct (WithLp.ofLp t') (Γ.mulVec (WithLp.ofLp t')) := by
    change quadForm (U * Γ * U.transpose) (WithLp.ofLp t) =
      quadForm Γ (U.transpose.mulVec (WithLp.ofLp t))
    calc quadForm (U * Γ * U.transpose) (WithLp.ofLp t)
        = dot (WithLp.ofLp t) (U.mulVec (Γ.mulVec (U.transpose.mulVec (WithLp.ofLp t)))) := by
          simp only [quadForm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = dot (U.transpose.mulVec (WithLp.ofLp t)) (Γ.mulVec (U.transpose.mulVec (WithLp.ofLp t))) :=
          dot_mulVec_right U (WithLp.ofLp t) _
      _ = quadForm Γ (U.transpose.mulVec (WithLp.ofLp t)) := rfl
  simp only [hquad]

private theorem convolveNoise_map_orth {n : ℕ} {μ : Measure (Vec n)}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsOrthogonalMatrix U)
    {f : Vec n → ℝ} (hf : Measurable f) :
    convolveNoise (μ.map U.mulVec) (rotateDensity U f) =
      rotateDensity U (convolveNoise μ f) := by
  have hmU : Measurable U.mulVec := U.mulVecLin.continuous_of_finiteDimensional.measurable
  have hmUt : Measurable U.transpose.mulVec :=
    U.transpose.mulVecLin.continuous_of_finiteDimensional.measurable
  funext y
  change (∫ w, f (U.transpose.mulVec (y - w)) ∂(μ.map U.mulVec)) =
    ∫ w, f (U.transpose.mulVec y - w) ∂μ
  have hmeas : AEStronglyMeasurable (fun w : Vec n => f (U.transpose.mulVec (y - w)))
      (μ.map U.mulVec) :=
    (hf.comp (hmUt.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  rw [integral_map hmU.aemeasurable hmeas]
  congr 1; funext w
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private theorem gaussLaw_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    gaussLaw (Matrix.diagonal d) =
      Measure.pi (fun i : Fin n => ProbabilityTheory.gaussianReal 0 (d i).toNNReal) := by
  have : IsProbabilityMeasure (gaussLaw (Matrix.diagonal d)) := gaussLaw_isProbability _
  rw [← MeasureTheory.charFun_eq_pi_iff]
  intro t
  rw [gaussLaw_map_toLp, ProbabilityTheory.charFun_multivariateGaussian (Matrix.PosSemidef.diagonal hd)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    ProbabilityTheory.charFun_gaussianReal, Real.coe_toNNReal _ (hd _)]
  rw [← Complex.exp_sum]
  congr 1
  have hdot : dotProduct (WithLp.ofLp t) ((Matrix.diagonal d).mulVec (WithLp.ofLp t)) =
      ∑ i : Fin n, d i * (t i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdot]
  push_cast
  simp only [mul_zero, zero_mul, zero_sub, Finset.sum_neg_distrib, ← Finset.sum_div]

private theorem gaussLaw_add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((gaussLaw A).prod (gaussLaw B)).map (fun z : Vec n × Vec n => z.1 + z.2) =
      gaussLaw (A + B) := by
  have : IsProbabilityMeasure (gaussLaw A) := gaussLaw_isProbability A
  have : IsProbabilityMeasure (gaussLaw B) := gaussLaw_isProbability B
  have : IsProbabilityMeasure (gaussLaw (A + B)) := gaussLaw_isProbability (A + B)
  have hm_add : Measurable (fun z : Vec n × Vec n => z.1 + z.2) := measurable_fst.add measurable_snd
  have : IsProbabilityMeasure (((gaussLaw A).prod (gaussLaw B)).map (fun z => z.1 + z.2)) :=
    ⟨by rw [Measure.map_apply hm_add MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine (MeasurableEquiv.toLp 2 (Vec n)).map_measurableEquiv_injective ?_
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hmToLp : Measurable (WithLp.toLp 2 : Vec n → EuclideanSpace ℝ (Fin n)) :=
    (WithLp.linearEquiv 2 ℝ (Vec n)).symm.toContinuousLinearEquiv.continuous.measurable
  rw [MeasurableEquiv.coe_toLp, gaussLaw_map_toLp,
    ProbabilityTheory.charFun_multivariateGaussian (hA.add hB),
    Measure.map_map hmToLp hm_add, MeasureTheory.charFun_apply]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      Complex.exp ((@inner ℝ _ _ x t : ℂ) * Complex.I)) := by fun_prop
  rw [integral_map (hmToLp.comp hm_add).aemeasurable hcont.aestronglyMeasurable]
  have hsplit : (fun z : Vec n × Vec n =>
      Complex.exp ((@inner ℝ _ _ (WithLp.toLp 2 (z.1 + z.2)) t : ℂ) * Complex.I)) =
      fun z =>
        Complex.exp ((@inner ℝ _ _ (WithLp.toLp 2 z.1) t : ℂ) * Complex.I) *
        Complex.exp ((@inner ℝ _ _ (WithLp.toLp 2 z.2) t : ℂ) * Complex.I) := by
    funext ⟨x, y⟩
    rw [← Complex.exp_add]
    congr 1
    have hlin : @inner ℝ _ _ (WithLp.toLp 2 (x + y)) t =
        @inner ℝ _ _ (WithLp.toLp 2 x) t + @inner ℝ _ _ (WithLp.toLp 2 y) t := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
    rw [hlin]; push_cast; ring
  change (∫ z : Vec n × Vec n,
      Complex.exp ((@inner ℝ _ _ (WithLp.toLp 2 (z.1 + z.2)) t : ℂ) * Complex.I)
      ∂((gaussLaw A).prod (gaussLaw B))) = _
  rw [hsplit, integral_prod_mul
    (fun x : Vec n => Complex.exp ((@inner ℝ _ _ (WithLp.toLp 2 x) t : ℂ) * Complex.I))
    (fun y : Vec n => Complex.exp ((@inner ℝ _ _ (WithLp.toLp 2 y) t : ℂ) * Complex.I))]
  have hcf : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef),
      (∫ x : Vec n, Complex.exp ((@inner ℝ _ _ (WithLp.toLp 2 x) t : ℂ) * Complex.I) ∂gaussLaw M) =
      Complex.exp (-((dotProduct (WithLp.ofLp t) (M.mulVec (WithLp.ofLp t)) : ℝ) : ℂ) / 2) := by
    intro M hM
    have h1 : (∫ x : Vec n, Complex.exp ((@inner ℝ _ _ (WithLp.toLp 2 x) t : ℂ) * Complex.I)
        ∂gaussLaw M) = MeasureTheory.charFun ((gaussLaw M).map (WithLp.toLp 2)) t := by
      rw [MeasureTheory.charFun_apply, integral_map hmToLp.aemeasurable hcont.aestronglyMeasurable]
    rw [h1, gaussLaw_map_toLp, ProbabilityTheory.charFun_multivariateGaussian hM]
    simp [neg_div]
  rw [hcf A hA, hcf B hB, ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  have hdot_add : dotProduct (WithLp.ofLp t) ((A + B).mulVec (WithLp.ofLp t)) =
      dotProduct (WithLp.ofLp t) (A.mulVec (WithLp.ofLp t)) +
      dotProduct (WithLp.ofLp t) (B.mulVec (WithLp.ofLp t)) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  rw [hdot_add]; push_cast; ring

private theorem convolveNoise_add_measure {n : ℕ}
    {μ₁ μ₂ : Measure (Vec n)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Vec n → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {M : ℝ} (hf_le : ∀ x, f x ≤ M) :
    convolveNoise ((μ₁.prod μ₂).map (fun z : Vec n × Vec n => z.1 + z.2)) f =
      convolveNoise μ₂ (convolveNoise μ₁ f) := by
  have hm_add : Measurable (fun z : Vec n × Vec n => z.1 + z.2) := measurable_fst.add measurable_snd
  funext y
  change (∫ w, f (y - w) ∂((μ₁.prod μ₂).map (fun z => z.1 + z.2))) =
    ∫ w₂, (∫ w₁, f ((y - w₂) - w₁) ∂μ₁) ∂μ₂
  have hm_f : AEStronglyMeasurable (fun w : Vec n => f (y - w))
      ((μ₁.prod μ₂).map (fun z => z.1 + z.2)) :=
    (hf_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  rw [integral_map hm_add.aemeasurable hm_f]
  have hint : Integrable (fun z : Vec n × Vec n => f (y - (z.1 + z.2))) (μ₁.prod μ₂) :=
    (integrable_const M).mono'
      (hf_meas.comp (measurable_const.sub hm_add)).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (hf_nn _)]; exact hf_le _)
  rw [integral_prod_symm _ hint]
  congr 1; funext w₂; congr 1; funext w₁
  congr 1; abel

private theorem entropy_gain_gaussLaw_mono {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    diffEntropy (convolveNoise (gaussLaw A) f) ≤
      diffEntropy (convolveNoise (gaussLaw (A + B)) f) := by
  have : IsProbabilityMeasure (gaussLaw A) := gaussLaw_isProbability A
  have : IsProbabilityMeasure (gaussLaw B) := gaussLaw_isProbability B
  obtain ⟨z₀, _, hM⟩ := hf.mode
  have hlawA : LogConcaveEntropy278.Law volume (convolveNoise (gaussLaw A) f) :=
    LogConcaveEntropy278.law_noiseOutput (gaussLaw A) hf.law hM hf.moments (gaussLaw_integrable_sq hA)
  have hmomA : LogConcaveEntropy278.Affine.FiniteSecondMoments (convolveNoise (gaussLaw A) f) :=
    LogConcaveEntropy278.finiteSecondMoments_noiseOutput (gaussLaw A) hf.law hf.moments
      (gaussLaw_integrable_sq hA)
  have hmeasA : Measurable (convolveNoise (gaussLaw A) f) := by
    have hm : Measurable (fun p : Vec n × Vec n => f (p.2 - p.1)) :=
      hf.upper.measurable.comp (measurable_snd.sub measurable_fst)
    exact (hm.stronglyMeasurable.integral_prod_left' (μ := gaussLaw A)).measurable
  have hleA : ∀ y : Vec n, convolveNoise (gaussLaw A) f y ≤ f z₀ := fun y => by
    have hint : Integrable (fun w : Vec n => f (y - w)) (gaussLaw A) :=
      (integrable_const (f z₀)).mono'
        (hf.upper.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (.of_forall fun w => by rw [Real.norm_of_nonneg (hf.nonneg _)]; exact hM _)
    calc convolveNoise (gaussLaw A) f y
        ≤ ∫ _w, f z₀ ∂gaussLaw A := integral_mono hint (integrable_const _) fun w => hM _
      _ = f z₀ := by rw [integral_const, probReal_univ, one_smul]
  have hnonneg := LogConcaveEntropy278.entropy_gain_noise_nonneg_of_finiteSecondMoments
    (gaussLaw B) hlawA hmeasA hleA hmomA (gaussLaw_integrable_sq hB)
  have hconv_eq : convolveNoise (gaussLaw (A + B)) f =
      convolveNoise (gaussLaw B) (convolveNoise (gaussLaw A) f) := by
    rw [← gaussLaw_add hA hB]
    exact convolveNoise_add_measure hf.upper.measurable hf.nonneg hM
  rw [diffEntropy, diffEntropy, hconv_eq]
  change LogConcaveEntropy278.entropy volume (convolveNoise (gaussLaw A) f) ≤
    LogConcaveEntropy278.entropy volume (LogConcaveEntropy278.noiseOutput (gaussLaw B)
      (convolveNoise (gaussLaw A) f))
  linarith

private theorem entropy_gain_gaussLaw_nonneg {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    0 ≤ diffEntropy (convolveNoise (gaussLaw A) f) - diffEntropy f := by
  have : IsProbabilityMeasure (gaussLaw A) := gaussLaw_isProbability A
  obtain ⟨_, _, hM⟩ := hf.mode
  exact LogConcaveEntropy278.entropy_gain_noise_nonneg_of_finiteSecondMoments
    (gaussLaw A) hf.law hf.upper.measurable hM hf.moments (gaussLaw_integrable_sq hA)

private theorem isoCubeDensity_split (a b : ℕ) (x : Vec (a + b)) :
    isoCubeDensity (a + b) x =
      isoCubeDensity a (coordSplit a b x).1 * isoCubeDensity b (coordSplit a b x).2 := by
  have hmem : x ∈ isoCube (a + b) ↔
      (coordSplit a b x).1 ∈ isoCube a ∧ (coordSplit a b x).2 ∈ isoCube b := by
    simp only [isoCube, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx
      exact ⟨fun i => hx (finSumFinEquiv (Sum.inl i)), fun j => hx (finSumFinEquiv (Sum.inr j))⟩
    · rintro ⟨h1, h2⟩ k
      obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := a) (n := b)).surjective k
      cases s with
      | inl i => exact h1 i
      | inr j => exact h2 j
  unfold isoCubeDensity
  by_cases hx : x ∈ isoCube (a + b)
  · obtain ⟨h1, h2⟩ := hmem.mp hx
    simp only [hx, h1, h2, ↓reduceIte, pow_add]
  · simp only [hx, ↓reduceIte]
    by_cases h1 : (coordSplit a b x).1 ∈ isoCube a
    · have h2 : (coordSplit a b x).2 ∉ isoCube b := fun h2 => hx (hmem.mpr ⟨h1, h2⟩)
      simp [h1, h2]
    · simp [h1]

private theorem convolveNoise_diagonal_split {a b : ℕ}
    {d₁ : Fin a → ℝ} (hd₁ : ∀ i, 0 ≤ d₁ i)
    {d₂ : Fin b → ℝ} (hd₂ : ∀ j, 0 ≤ d₂ j)
    {f₁ : Vec a → ℝ} {f₂ : Vec b → ℝ} :
    convolveNoise (gaussLaw (Matrix.diagonal (Fin.append d₁ d₂)))
      (fun x : Vec (a + b) => f₁ (coordSplit a b x).1 * f₂ (coordSplit a b x).2) =
    fun x : Vec (a + b) =>
      convolveNoise (gaussLaw (Matrix.diagonal d₁)) f₁ (coordSplit a b x).1 *
      convolveNoise (gaussLaw (Matrix.diagonal d₂)) f₂ (coordSplit a b x).2 := by
  have hd : ∀ k : Fin (a + b), 0 ≤ Fin.append d₁ d₂ k := fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa using hd₁ i
    · simpa using hd₂ j
  rw [gaussLaw_diagonal hd, gaussLaw_diagonal hd₁, gaussLaw_diagonal hd₂]
  -- Split `Measure.pi` along `LogConcaveEntropy278.split a b`:
  let ν₁ : Measure (Vec a) := Measure.pi (fun i => ProbabilityTheory.gaussianReal 0 (d₁ i).toNNReal)
  let ν₂ : Measure (Vec b) := Measure.pi (fun j => ProbabilityTheory.gaussianReal 0 (d₂ j).toNNReal)
  let ν : Measure (Vec (a + b)) :=
    Measure.pi (fun k => ProbabilityTheory.gaussianReal 0 (Fin.append d₁ d₂ k).toNNReal)
  have hmp : MeasurePreserving (LogConcaveEntropy278.split a b) ν (ν₁.prod ν₂) := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => ℝ) finSumFinEquiv).symm
        ν
        (Measure.pi fun s : Fin a ⊕ Fin b =>
          ProbabilityTheory.gaussianReal 0 (Sum.elim d₁ d₂ s).toNNReal) := by
      have heq_m : (fun s : Fin a ⊕ Fin b =>
          ProbabilityTheory.gaussianReal 0 (Sum.elim d₁ d₂ s).toNNReal) =
          (fun k : Fin (a + b) =>
            ProbabilityTheory.gaussianReal 0 (Fin.append d₁ d₂ k).toNNReal) ∘
          finSumFinEquiv := by
        funext s
        cases s <;> simp [finSumFinEquiv]
      rw [heq_m]
      exact (MeasureTheory.measurePreserving_piCongrLeft
        (fun k : Fin (a + b) => ProbabilityTheory.gaussianReal 0 (Fin.append d₁ d₂ k).toNNReal)
        finSumFinEquiv).symm _
    have h2 : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ))
        (Measure.pi fun s : Fin a ⊕ Fin b =>
          ProbabilityTheory.gaussianReal 0 (Sum.elim d₁ d₂ s).toNNReal)
        (ν₁.prod ν₂) :=
      MeasureTheory.measurePreserving_sumPiEquivProdPi
        (fun s : Fin a ⊕ Fin b => ProbabilityTheory.gaussianReal 0 (Sum.elim d₁ d₂ s).toNNReal)
    exact h2.comp h1
  funext y
  change (∫ w, f₁ (coordSplit a b (y - w)).1 * f₂ (coordSplit a b (y - w)).2 ∂ν) =
    (∫ w₁, f₁ ((coordSplit a b y).1 - w₁) ∂ν₁) * (∫ w₂, f₂ ((coordSplit a b y).2 - w₂) ∂ν₂)
  have hsub : ∀ w : Vec (a + b),
      coordSplit a b (y - w) =
        ((coordSplit a b y).1 - (LogConcaveEntropy278.split a b w).1,
         (coordSplit a b y).2 - (LogConcaveEntropy278.split a b w).2) := fun w => by
    ext i <;> rfl
  simp_rw [hsub]
  have hcomp := hmp.integral_comp' (fun p : Vec a × Vec b =>
    f₁ ((coordSplit a b y).1 - p.1) * f₂ ((coordSplit a b y).2 - p.2))
  exact hcomp.trans (integral_prod_mul (fun w₁ => f₁ ((coordSplit a b y).1 - w₁))
    (fun w₂ => f₂ ((coordSplit a b y).2 - w₂)))

private theorem diffEntropy_convolve_diagonal_split {a b : ℕ}
    {d₁ : Fin a → ℝ} (hd₁ : ∀ i, 0 ≤ d₁ i)
    {d₂ : Fin b → ℝ} (hd₂ : ∀ j, 0 ≤ d₂ j)
    {f₁ : Vec a → ℝ} (hf₁ : LogConcaveDensity f₁)
    {f₂ : Vec b → ℝ} (hf₂ : LogConcaveDensity f₂) :
    let f : Vec (a + b) → ℝ := fun x => f₁ (coordSplit a b x).1 * f₂ (coordSplit a b x).2
    diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal (Fin.append d₁ d₂))) f) - diffEntropy f =
      (diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal d₁)) f₁) - diffEntropy f₁) +
      (diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal d₂)) f₂) - diffEntropy f₂) := by
  intro f
  have : IsProbabilityMeasure (gaussLaw (Matrix.diagonal d₁)) := gaussLaw_isProbability _
  have : IsProbabilityMeasure (gaussLaw (Matrix.diagonal d₂)) := gaussLaw_isProbability _
  obtain ⟨_, _, hM₁⟩ := hf₁.mode
  obtain ⟨_, _, hM₂⟩ := hf₂.mode
  have hlaw_g₁ : LogConcaveEntropy278.Law volume (convolveNoise (gaussLaw (Matrix.diagonal d₁)) f₁) :=
    LogConcaveEntropy278.law_noiseOutput _ hf₁.law hM₁ hf₁.moments
      (gaussLaw_integrable_sq (Matrix.PosSemidef.diagonal hd₁))
  have hlaw_g₂ : LogConcaveEntropy278.Law volume (convolveNoise (gaussLaw (Matrix.diagonal d₂)) f₂) :=
    LogConcaveEntropy278.law_noiseOutput _ hf₂.law hM₂ hf₂.moments
      (gaussLaw_integrable_sq (Matrix.PosSemidef.diagonal hd₂))
  have hf_ent : diffEntropy f = diffEntropy f₁ + diffEntropy f₂ := by
    change LogConcaveEntropy278.entropy volume
      ((fun p : Vec a × Vec b => f₁ p.1 * f₂ p.2) ∘ LogConcaveEntropy278.split a b) = _
    rw [LogConcaveEntropy278.entropy_split, LogConcaveEntropy278.entropy_prod hf₁.law hf₂.law]
    rfl
  have hg_ent : diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal (Fin.append d₁ d₂))) f) =
      diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal d₁)) f₁) +
      diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal d₂)) f₂) := by
    rw [convolveNoise_diagonal_split hd₁ hd₂]
    change LogConcaveEntropy278.entropy volume
      ((fun p : Vec a × Vec b =>
          convolveNoise (gaussLaw (Matrix.diagonal d₁)) f₁ p.1 *
          convolveNoise (gaussLaw (Matrix.diagonal d₂)) f₂ p.2) ∘
        LogConcaveEntropy278.split a b) = _
    rw [LogConcaveEntropy278.entropy_split, LogConcaveEntropy278.entropy_prod hlaw_g₁ hlaw_g₂]
    rfl
  linarith

private theorem exists_orth_first_row {m : ℕ} (hm : 1 ≤ m) (v : Vec m) (hv : euclidNorm v = 1) :
    ∃ R : Matrix (Fin m) (Fin m) ℝ, IsOrthogonalMatrix R ∧
      R.transpose.mulVec (Pi.single ⟨0, by omega⟩ 1) = v := by
  let idx : Fin m := ⟨0, by omega⟩
  let e : Vec m := Pi.single idx 1
  have hv2 : euclidNormSq v = 1 := by rw [← euclidNorm_sq, hv, one_pow]
  have he2 : euclidNormSq e = 1 := by
    simp only [euclidNormSq, e]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ idx) h
  by_cases hve : v = e
  · refine ⟨1, by simp [IsOrthogonalMatrix], ?_⟩
    rw [Matrix.transpose_one, Matrix.one_mulVec, hve]
  · let w : Vec m := v - e
    have hw_sq : euclidNormSq w = 2 * (1 - dot v e) := by
      have h1 : euclidNormSq w = euclidNormSq v - 2 * dot v e + euclidNormSq e := by
        simp only [w, euclidNormSq, dot, Pi.sub_apply, sub_sq, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum]
        have hmid : (∑ i : Fin m, 2 * v i * e i) = ∑ i : Fin m, 2 * (v i * e i) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hmid]
      linarith [h1, hv2, he2]
    have hw_pos : 0 < euclidNormSq w := by
      have hne : ∃ i, w i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hve; funext i; exact sub_eq_zero.mp (hall i)
      obtain ⟨i, hi⟩ := hne
      calc 0 < (w i) ^ 2 := sq_pos_of_ne_zero hi
        _ ≤ ∑ j : Fin m, (w j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    have hwe : dot w e = -(1 - dot v e) := by
      have : dot w e = dot v e - dot e e := dot_sub_left v e e
      rw [dot_self, he2] at this
      linarith
    let c : ℝ := 2 / euclidNormSq w
    let R : Matrix (Fin m) (Fin m) ℝ := 1 - Matrix.of fun i j => c * (w i * w j)
    have hRsymm : R.transpose = R := by
      ext i j
      simp only [R, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply,
        mul_comm (w j) (w i)]
      by_cases h : i = j <;> simp [h, eq_comm]
    refine ⟨R, ?_, ?_⟩
    · rw [IsOrthogonalMatrix, hRsymm]
      ext i j
      simp only [Matrix.mul_apply, R, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      have hsum : (∑ k : Fin m,
          ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
          ((if k = j then (1 : ℝ) else 0) - c * (w k * w j))) =
          (if i = j then (1 : ℝ) else 0) - 2 * c * (w i * w j) +
            c ^ 2 * (w i * w j) * euclidNormSq w := by
        have hstep : ∀ k : Fin m,
            ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
            ((if k = j then (1 : ℝ) else 0) - c * (w k * w j)) =
            (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
            (if i = k then c * (w k * w j) else 0) -
            (if k = j then c * (w i * w k) else 0) +
            c ^ 2 * (w i * w j) * (w k) ^ 2 := fun k => by
          by_cases hik : i = k <;> by_cases hkj : k = j
          · simp [hik, hkj]; ring
          · simp [hik, hkj]; ring
          · subst hkj; simp [hik]; ring
          · simp [hik, hkj]; ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [Finset.sum_ite_eq Finset.univ i, Finset.sum_ite_eq Finset.univ i,
          Finset.sum_ite_eq' Finset.univ j, ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte, euclidNormSq]
        ring
      rw [hsum]
      have hc : c ^ 2 * euclidNormSq w = 2 * c := by dsimp [c]; field_simp [hw_pos.ne']
      have hcancel : -2 * c * (w i * w j) + c ^ 2 * (w i * w j) * euclidNormSq w = 0 := by
        have := congrArg (fun t => t * (w i * w j)) hc
        linarith
      linarith
    · rw [hRsymm]
      funext i
      simp only [Matrix.mulVec, dotProduct, R, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      have hsum : (∑ j : Fin m, ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) =
          e i - c * w i * dot w e := by
        have hstep : ∀ j : Fin m,
            ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j =
            (if i = j then e j else 0) - (c * w i) * (w j * e j) := fun j => by
          by_cases hij : i = j <;> simp [hij] <;> ring
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i, ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte, dot]
      change (∑ j : Fin m, ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) = v i
      rw [hsum]
      have hce : c * dot w e = -1 := by
        dsimp [c]; rw [hw_sq, hwe]
        have hne : 1 - dot v e ≠ 0 := by linarith
        field_simp [hne]
      have : e i - c * w i * dot w e = e i - (c * dot w e) * w i := by ring
      rw [this, hce]; simp [w]

/-! ## Section 4: 1D Uniform + Gaussian and One-Diagonal Block Lower Bound -/

private def unif1D (ℓ t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) ℓ then ℓ⁻¹ else 0

private def conv1D (ℓ v t : ℝ) : ℝ :=
  ∫ s : ℝ, unif1D ℓ (t - s) ∂(ProbabilityTheory.gaussianReal 0 v.toNNReal)

private def twoTrans1D (ℓ b t : ℝ) : ℝ :=
  (unif1D ℓ (t - b) + unif1D ℓ (t + b)) / 2

private theorem unif1D_eq_indicator (ℓ : ℝ) :
    unif1D ℓ = (Set.Icc (0 : ℝ) ℓ).indicator (fun _ => ℓ⁻¹) := by
  funext t; simp [unif1D, Set.indicator]

private theorem unif1D_measurable (ℓ : ℝ) : Measurable (unif1D ℓ) := by
  rw [unif1D_eq_indicator]
  exact measurable_const.indicator measurableSet_Icc

private theorem unif1D_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) : 0 ≤ unif1D ℓ t := by
  unfold unif1D; split_ifs <;> positivity

private theorem unif1D_le {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) : unif1D ℓ t ≤ ℓ⁻¹ := by
  unfold unif1D; split_ifs
  · exact le_rfl
  · positivity

private theorem unif1D_law {ℓ : ℝ} (hℓ : 0 < ℓ) :
    LogConcaveEntropy278.Law volume (unif1D ℓ) ∧
    LogConcaveEntropy278.entropy volume (unif1D ℓ) = Real.log ℓ := by
  have hint : Integrable (unif1D ℓ) volume := by
    rw [unif1D_eq_indicator]
    exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hmass : (∫ t : ℝ, unif1D ℓ t) = 1 := by
    rw [unif1D_eq_indicator, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hℓ.le, mul_inv_cancel₀ hℓ.ne']
  have hlog_eq : (fun t : ℝ => unif1D ℓ t * Real.log (unif1D ℓ t)) =
      (Set.Icc (0 : ℝ) ℓ).indicator (fun _ => ℓ⁻¹ * Real.log ℓ⁻¹) := by
    funext t; unfold unif1D
    by_cases ht : t ∈ Set.Icc (0 : ℝ) ℓ <;> simp [ht]
  have hlog_int : Integrable (fun t : ℝ => unif1D ℓ t * Real.log (unif1D ℓ t)) volume := by
    rw [hlog_eq]
    exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hent : LogConcaveEntropy278.entropy volume (unif1D ℓ) = Real.log ℓ := by
    rw [LogConcaveEntropy278.entropy, hlog_eq, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hℓ.le, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul,
      Real.log_inv, neg_neg]
  exact ⟨⟨unif1D_nonneg hℓ, hint, hmass, hlog_int⟩, hent⟩

private theorem gauss1D_law {v : ℝ} (hv : 0 < v) :
    LogConcaveEntropy278.Law volume (ProbabilityTheory.gaussianPDFReal 0 v.toNNReal) ∧
    Integrable (fun x : ℝ => x ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x) volume ∧
    LogConcaveEntropy278.entropy volume (ProbabilityTheory.gaussianPDFReal 0 v.toNNReal) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  have hv₀ : v.toNNReal ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; rw [Real.coe_toNNReal v hv.le] at this; exact hv.ne' this
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  have hmem : MemLp (id : ℝ → ℝ) (2 : ℝ≥0∞) (ProbabilityTheory.gaussianReal 0 v.toNNReal) :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hsq_gauss : Integrable (fun x : ℝ => x ^ 2) (ProbabilityTheory.gaussianReal 0 v.toNNReal) := by
    simpa using hmem.integrable_sq
  have hsq_vol : Integrable (fun x : ℝ => x ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x) volume := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv₀] at hsq_gauss
    have hwd := (integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 v.toNNReal)
      (.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)).mp hsq_gauss
    refine hwd.congr (.of_forall fun x => ?_)
    simp [ProbabilityTheory.toReal_gaussianPDF]
  have hsq_int : (∫ x : ℝ, x ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x) = v := by
    have h1 : (∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v.toNNReal)) =
        ∫ x : ℝ, x ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x := by
      rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv₀]
      congr 1; funext x; simp [smul_eq_mul, mul_comm]
    rw [← h1]
    have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := v.toNNReal)
    rw [ProbabilityTheory.variance_eq_sub hmem] at hvar
    simp only [Pi.pow_apply, id_eq] at hvar
    rw [ProbabilityTheory.integral_id_gaussianReal, zero_pow (by norm_num), sub_zero, hv_coe] at hvar
    exact hvar
  have hpdf_eq : ∀ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2 / (2 * v))) := fun x => by
    rw [ProbabilityTheory.gaussianPDFReal_def, hv_coe]
    simp [sub_zero, neg_div]
  have hlog_eq : ∀ x : ℝ,
      ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x *
        Real.log (ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x) =
      (-Real.log (Real.sqrt (2 * Real.pi * v))) * ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x -
        (2 * v)⁻¹ * (x ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x) := fun x => by
    have h1 : Real.log (ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x) =
        -Real.log (Real.sqrt (2 * Real.pi * v)) - x ^ 2 / (2 * v) := by
      rw [hpdf_eq x, Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
        (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
      ring
    rw [h1]; ring
  have hlog_int : Integrable (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x *
      Real.log (ProbabilityTheory.gaussianPDFReal 0 v.toNNReal x)) volume := by
    simp_rw [hlog_eq]
    exact ((ProbabilityTheory.integrable_gaussianPDFReal 0 v.toNNReal).const_mul _).sub
      (hsq_vol.const_mul _)
  have hlaw : LogConcaveEntropy278.Law volume (ProbabilityTheory.gaussianPDFReal 0 v.toNNReal) :=
    ⟨ProbabilityTheory.gaussianPDFReal_nonneg 0 v.toNNReal,
     ProbabilityTheory.integrable_gaussianPDFReal 0 v.toNNReal,
     ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv₀, hlog_int⟩
  have hent : LogConcaveEntropy278.entropy volume (ProbabilityTheory.gaussianPDFReal 0 v.toNNReal) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) := by
    rw [LogConcaveEntropy278.entropy]
    simp_rw [hlog_eq]
    rw [integral_sub ((ProbabilityTheory.integrable_gaussianPDFReal 0 v.toNNReal).const_mul _)
        (hsq_vol.const_mul _),
      integral_const_mul, integral_const_mul,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv₀, hsq_int, mul_one,
      inv_mul_eq_div, show v / (2 * v) = 1 / 2 by field_simp [hv.ne']]
    rw [Real.log_sqrt (by positivity),
      show 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
    ring
  exact ⟨hlaw, hsq_vol, hent⟩

private theorem twoTrans1D_props {ℓ b : ℝ} (hℓ : 0 < ℓ) (hb : 0 < b) :
    (∀ t, 0 ≤ twoTrans1D ℓ b t) ∧
    (∫ t : ℝ, twoTrans1D ℓ b t) = 1 ∧
    (∫ t : ℝ, |twoTrans1D ℓ b t * Real.log (twoTrans1D ℓ b t)|) ≤ |Real.log ℓ| + Real.log 2 ∧
    LogConcaveEntropy278.entropy volume (twoTrans1D ℓ b) =
      Real.log ℓ + Real.log 2 * min 1 (2 * b / ℓ) := by
  have hnn : ∀ t, 0 ≤ twoTrans1D ℓ b t := fun t => by
    unfold twoTrans1D; linarith [unif1D_nonneg hℓ (t - b), unif1D_nonneg hℓ (t + b)]
  have h1_int : Integrable (fun t : ℝ => unif1D ℓ (t - b)) volume :=
    (unif1D_law hℓ).1.integrable.comp_sub_right b
  have h2_int : Integrable (fun t : ℝ => unif1D ℓ (t + b)) volume :=
    (unif1D_law hℓ).1.integrable.comp_add_right b
  have hmass : (∫ t : ℝ, twoTrans1D ℓ b t) = 1 := by
    unfold twoTrans1D
    rw [integral_div, integral_add h1_int h2_int, integral_sub_right_eq_self (unif1D ℓ) b,
      integral_add_right_eq_self (unif1D ℓ) b, (unif1D_law hℓ).1.mass]
    norm_num
  have hfin_null : ∀ S : Set ℝ, S.Finite → ∀ᵐ t : ℝ, t ∉ S := fun S hS => by
    rw [ae_iff]; simp only [not_not]; exact hS.measure_zero volume
  rcases le_total ℓ (2 * b) with hdisj | hov
  · -- Disjoint case `ℓ ≤ 2 * b`: intervals `(-b, -b + ℓ)` and `(b, b + ℓ)`
    let J₁ : Set ℝ := Set.Ioo (-b) (-b + ℓ)
    let J₂ : Set ℝ := Set.Ioo b (b + ℓ)
    let E : Set ℝ := {-b, -b + ℓ, b, b + ℓ}
    have hE_fin : E.Finite := by
      refine ((Set.finite_singleton _).union ((Set.finite_singleton _).union
        ((Set.finite_singleton _).union (Set.finite_singleton _))))
    have hae : twoTrans1D ℓ b =ᵐ[volume]
        fun t => J₁.indicator (fun _ => (2 * ℓ)⁻¹) t + J₂.indicator (fun _ => (2 * ℓ)⁻¹) t := by
      filter_upwards [hfin_null E hE_fin] with t ht
      have hne1 : t ≠ -b := fun h => ht (by simp [E, h])
      have hne2 : t ≠ -b + ℓ := fun h => ht (by simp [E, h])
      have hne3 : t ≠ b := fun h => ht (by simp [E, h])
      have hne4 : t ≠ b + ℓ := fun h => ht (by simp [E, h])
      unfold twoTrans1D unif1D
      by_cases h1 : t ∈ J₁
      · have h2 : t ∉ J₂ := fun h2 => by linarith [h1.2, h2.1]
        have hm1 : t + b ∈ Set.Icc (0 : ℝ) ℓ := ⟨by linarith [h1.1], by linarith [h1.2]⟩
        have hm2 : t - b ∉ Set.Icc (0 : ℝ) ℓ := fun h => by linarith [h.1, h1.2]
        simp only [hm1, hm2, ↓reduceIte, zero_add, Set.indicator_of_mem h1,
          Set.indicator_of_notMem h2, add_zero]
        field_simp [hℓ.ne']
      · by_cases h2 : t ∈ J₂
        · have hm2 : t - b ∈ Set.Icc (0 : ℝ) ℓ := ⟨by linarith [h2.1], by linarith [h2.2]⟩
          have hm1 : t + b ∉ Set.Icc (0 : ℝ) ℓ := fun h => by linarith [h.2, h2.1]
          simp only [hm1, hm2, ↓reduceIte, add_zero, Set.indicator_of_notMem h1,
            Set.indicator_of_mem h2, zero_add]
          field_simp [hℓ.ne']
        · have hm1 : t + b ∉ Set.Icc (0 : ℝ) ℓ := fun h => h1 ⟨lt_of_le_of_ne (by linarith [h.1]) hne1.symm,
            lt_of_le_of_ne (by linarith [h.2]) hne2⟩
          have hm2 : t - b ∉ Set.Icc (0 : ℝ) ℓ := fun h => h2 ⟨lt_of_le_of_ne (by linarith [h.1]) hne3.symm,
            lt_of_le_of_ne (by linarith [h.2]) hne4⟩
          simp [hm1, hm2, h1, h2]
    have hae_log : (fun t => twoTrans1D ℓ b t * Real.log (twoTrans1D ℓ b t)) =ᵐ[volume]
        fun t => J₁.indicator (fun _ => (2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹) t +
                 J₂.indicator (fun _ => (2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹) t := by
      filter_upwards [hae] with t ht
      rw [ht]
      by_cases h1 : t ∈ J₁
      · have h2 : t ∉ J₂ := fun h2 => by linarith [h1.2, h2.1]
        simp [h1, h2]
      · by_cases h2 : t ∈ J₂
        · simp [h1, h2]
        · simp [h1, h2]
    have hI1 : Integrable (J₁.indicator (fun _ : ℝ => (2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹)) volume :=
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Ioo
    have hI2 : Integrable (J₂.indicator (fun _ : ℝ => (2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹)) volume :=
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Ioo
    have hJ1_len : volume.real J₁ = ℓ := by
      simp [J₁, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hℓ.le]
    have hJ2_len : volume.real J₂ = ℓ := by
      simp [J₂, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hℓ.le]
    have hent : LogConcaveEntropy278.entropy volume (twoTrans1D ℓ b) =
        Real.log ℓ + Real.log 2 * min 1 (2 * b / ℓ) := by
      rw [LogConcaveEntropy278.entropy, integral_congr_ae hae_log, integral_add hI1 hI2,
        integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hJ1_len, hJ2_len]
      have hmin : min 1 (2 * b / ℓ) = 1 := min_eq_left ((one_le_div hℓ).mpr hdisj)
      rw [hmin, mul_one, Real.log_inv, Real.log_mul (by norm_num) hℓ.ne']
      field_simp [hℓ.ne']
      ring
    have habs : (∫ t : ℝ, |twoTrans1D ℓ b t * Real.log (twoTrans1D ℓ b t)|) ≤
        |Real.log ℓ| + Real.log 2 := by
      have hae_abs : (fun t => |twoTrans1D ℓ b t * Real.log (twoTrans1D ℓ b t)|) =ᵐ[volume]
          fun t => J₁.indicator (fun _ => |(2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹|) t +
                   J₂.indicator (fun _ => |(2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹|) t := by
        filter_upwards [hae_log] with t ht
        rw [ht]
        by_cases h1 : t ∈ J₁
        · have h2 : t ∉ J₂ := fun h2 => by linarith [h1.2, h2.1]
          simp [h1, h2]
        · by_cases h2 : t ∈ J₂
          · simp [h1, h2]
          · simp [h1, h2]
      have hA1 : Integrable (J₁.indicator (fun _ : ℝ => |(2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹|)) volume :=
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
          measurableSet_Ioo
      have hA2 : Integrable (J₂.indicator (fun _ : ℝ => |(2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹|)) volume :=
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
          measurableSet_Ioo
      rw [integral_congr_ae hae_abs, integral_add hA1 hA2,
        integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hJ1_len, hJ2_len]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * ℓ)⁻¹), Real.log_inv, abs_neg,
        Real.log_mul (by norm_num) hℓ.ne']
      have htri : |Real.log 2 + Real.log ℓ| ≤ Real.log 2 + |Real.log ℓ| := by
        calc |Real.log 2 + Real.log ℓ| ≤ |Real.log 2| + |Real.log ℓ| := abs_add_le _ _
          _ = Real.log 2 + |Real.log ℓ| := by rw [abs_of_pos (Real.log_pos (by norm_num))]
      have hcalc : ℓ * ((2 * ℓ)⁻¹ * |Real.log 2 + Real.log ℓ|) +
          ℓ * ((2 * ℓ)⁻¹ * |Real.log 2 + Real.log ℓ|) = |Real.log 2 + Real.log ℓ| := by
        field_simp [hℓ.ne']; ring
      linarith
    exact ⟨hnn, hmass, habs, hent⟩
  · -- Overlapping case `2 * b < ℓ`: three intervals `(-b, b)`, `(b, -b + ℓ)`, `(-b + ℓ, b + ℓ)`
    let J₁ : Set ℝ := Set.Ioo (-b) b
    let J₂ : Set ℝ := Set.Ioo b (-b + ℓ)
    let J₃ : Set ℝ := Set.Ioo (-b + ℓ) (b + ℓ)
    let E : Set ℝ := {-b, b, -b + ℓ, b + ℓ}
    have hE_fin : E.Finite :=
      (Set.finite_singleton _).union ((Set.finite_singleton _).union
        ((Set.finite_singleton _).union (Set.finite_singleton _)))
    have hae : twoTrans1D ℓ b =ᵐ[volume]
        fun t => J₁.indicator (fun _ => (2 * ℓ)⁻¹) t +
                 J₂.indicator (fun _ => ℓ⁻¹) t +
                 J₃.indicator (fun _ => (2 * ℓ)⁻¹) t := by
      filter_upwards [hfin_null E hE_fin] with t ht
      have hne1 : t ≠ -b := fun h => ht (by simp [E, h])
      have hne2 : t ≠ b := fun h => ht (by simp [E, h])
      have hne3 : t ≠ -b + ℓ := fun h => ht (by simp [E, h])
      have hne4 : t ≠ b + ℓ := fun h => ht (by simp [E, h])
      unfold twoTrans1D unif1D
      by_cases h1 : t ∈ J₁
      · have h2 : t ∉ J₂ := fun h => by linarith [h1.2, h.1]
        have h3 : t ∉ J₃ := fun h => by linarith [h1.2, h.1, hov]
        have hm1 : t + b ∈ Set.Icc (0 : ℝ) ℓ := ⟨by linarith [h1.1], by linarith [h1.2, hov]⟩
        have hm2 : t - b ∉ Set.Icc (0 : ℝ) ℓ := fun h => by linarith [h.1, h1.2]
        simp only [hm1, hm2, ↓reduceIte, zero_add, Set.indicator_of_mem h1,
          Set.indicator_of_notMem h2, Set.indicator_of_notMem h3, add_zero]
        field_simp [hℓ.ne']
      · by_cases h2 : t ∈ J₂
        · have h3 : t ∉ J₃ := fun h => by linarith [h2.2, h.1]
          have hm1 : t + b ∈ Set.Icc (0 : ℝ) ℓ := ⟨by linarith [h2.1, hb], by linarith [h2.2]⟩
          have hm2 : t - b ∈ Set.Icc (0 : ℝ) ℓ := ⟨by linarith [h2.1], by linarith [h2.2, hb]⟩
          simp only [hm1, hm2, ↓reduceIte, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
            Set.indicator_of_notMem h3, zero_add, add_zero]
          field_simp [hℓ.ne']; ring
        · by_cases h3 : t ∈ J₃
          · have hm1 : t + b ∉ Set.Icc (0 : ℝ) ℓ := fun h => by linarith [h.2, h3.1]
            have hm2 : t - b ∈ Set.Icc (0 : ℝ) ℓ := ⟨by linarith [h3.1, hov], by linarith [h3.2]⟩
            simp only [hm1, hm2, ↓reduceIte, add_zero, Set.indicator_of_notMem h1,
              Set.indicator_of_notMem h2, Set.indicator_of_mem h3, zero_add]
            field_simp [hℓ.ne']
          · have hm1 : t + b ∉ Set.Icc (0 : ℝ) ℓ := fun h => by
              rcases lt_or_gt_of_ne hne2 with hlt | hgt
              · exact h1 ⟨lt_of_le_of_ne (by linarith [h.1]) hne1.symm, hlt⟩
              · exact h2 ⟨hgt, lt_of_le_of_ne (by linarith [h.2]) hne3⟩
            have hm2 : t - b ∉ Set.Icc (0 : ℝ) ℓ := fun h => by
              rcases lt_or_gt_of_ne hne3 with hlt | hgt
              · exact h2 ⟨lt_of_le_of_ne (by linarith [h.1]) hne2.symm, hlt⟩
              · exact h3 ⟨hgt, lt_of_le_of_ne (by linarith [h.2]) hne4⟩
            simp [hm1, hm2, h1, h2, h3]
    have hae_log : (fun t => twoTrans1D ℓ b t * Real.log (twoTrans1D ℓ b t)) =ᵐ[volume]
        fun t => J₁.indicator (fun _ => (2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹) t +
                 J₂.indicator (fun _ => ℓ⁻¹ * Real.log ℓ⁻¹) t +
                 J₃.indicator (fun _ => (2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹) t := by
      filter_upwards [hae] with t ht
      rw [ht]
      by_cases h1 : t ∈ J₁
      · have h2 : t ∉ J₂ := fun h => by linarith [h1.2, h.1]
        have h3 : t ∉ J₃ := fun h => by linarith [h1.2, h.1, hov]
        simp [h1, h2, h3]
      · by_cases h2 : t ∈ J₂
        · have h3 : t ∉ J₃ := fun h => by linarith [h2.2, h.1]
          simp [h1, h2, h3]
        · by_cases h3 : t ∈ J₃
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
    have hI1 : Integrable (J₁.indicator (fun _ : ℝ => (2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹)) volume :=
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Ioo
    have hI2 : Integrable (J₂.indicator (fun _ : ℝ => ℓ⁻¹ * Real.log ℓ⁻¹)) volume :=
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Ioo
    have hI3 : Integrable (J₃.indicator (fun _ : ℝ => (2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹)) volume :=
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Ioo
    have hJ1_len : volume.real J₁ = 2 * b := by
      simp only [J₁, Measure.real, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
      exact ENNReal.toReal_ofReal (by linarith)
    have hJ2_len : volume.real J₂ = ℓ - 2 * b := by
      simp only [J₂, Measure.real, Real.volume_Ioo, show -b + ℓ - b = ℓ - 2 * b by ring]
      exact ENNReal.toReal_ofReal (by linarith)
    have hJ3_len : volume.real J₃ = 2 * b := by
      simp only [J₃, Measure.real, Real.volume_Ioo, show b + ℓ - (-b + ℓ) = 2 * b by ring]
      exact ENNReal.toReal_ofReal (by linarith)
    have hI12 : Integrable (fun t : ℝ =>
        J₁.indicator (fun _ : ℝ => (2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹) t +
        J₂.indicator (fun _ : ℝ => ℓ⁻¹ * Real.log ℓ⁻¹) t) volume := hI1.add hI2
    have hent : LogConcaveEntropy278.entropy volume (twoTrans1D ℓ b) =
        Real.log ℓ + Real.log 2 * min 1 (2 * b / ℓ) := by
      rw [LogConcaveEntropy278.entropy, integral_congr_ae hae_log, integral_add hI12 hI3,
        integral_add hI1 hI2, integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
        integral_indicator measurableSet_Ioo, setIntegral_const, setIntegral_const, setIntegral_const,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hJ1_len, hJ2_len, hJ3_len]
      have hmin : min 1 (2 * b / ℓ) = 2 * b / ℓ := min_eq_right ((div_le_one hℓ).mpr hov)
      rw [hmin, Real.log_inv, Real.log_inv, Real.log_mul (by norm_num) hℓ.ne']
      field_simp [hℓ.ne']
      ring
    have habs : (∫ t : ℝ, |twoTrans1D ℓ b t * Real.log (twoTrans1D ℓ b t)|) ≤
        |Real.log ℓ| + Real.log 2 := by
      have hae_abs : (fun t => |twoTrans1D ℓ b t * Real.log (twoTrans1D ℓ b t)|) =ᵐ[volume]
          fun t => J₁.indicator (fun _ => |(2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹|) t +
                   J₂.indicator (fun _ => |ℓ⁻¹ * Real.log ℓ⁻¹|) t +
                   J₃.indicator (fun _ => |(2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹|) t := by
        filter_upwards [hae_log] with t ht
        rw [ht]
        by_cases h1 : t ∈ J₁
        · have h2 : t ∉ J₂ := fun h => by linarith [h1.2, h.1]
          have h3 : t ∉ J₃ := fun h => by linarith [h1.2, h.1, hov]
          simp [h1, h2, h3]
        · by_cases h2 : t ∈ J₂
          · have h3 : t ∉ J₃ := fun h => by linarith [h2.2, h.1]
            simp [h1, h2, h3]
          · by_cases h3 : t ∈ J₃
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
      have hA1 : Integrable (J₁.indicator (fun _ : ℝ => |(2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹|)) volume :=
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
          measurableSet_Ioo
      have hA2 : Integrable (J₂.indicator (fun _ : ℝ => |ℓ⁻¹ * Real.log ℓ⁻¹|)) volume :=
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
          measurableSet_Ioo
      have hA3 : Integrable (J₃.indicator (fun _ : ℝ => |(2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹|)) volume :=
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
          measurableSet_Ioo
      have hA12 : Integrable (fun t : ℝ =>
          J₁.indicator (fun _ : ℝ => |(2 * ℓ)⁻¹ * Real.log (2 * ℓ)⁻¹|) t +
          J₂.indicator (fun _ : ℝ => |ℓ⁻¹ * Real.log ℓ⁻¹|) t) volume := hA1.add hA2
      rw [integral_congr_ae hae_abs, integral_add hA12 hA3, integral_add hA1 hA2,
        integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
        integral_indicator measurableSet_Ioo, setIntegral_const, setIntegral_const, setIntegral_const,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hJ1_len, hJ2_len, hJ3_len]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * ℓ)⁻¹), Real.log_inv, abs_neg,
        abs_mul, abs_of_pos (inv_pos.mpr hℓ), Real.log_inv, abs_neg,
        Real.log_mul (by norm_num) hℓ.ne']
      have htri : |Real.log 2 + Real.log ℓ| ≤ Real.log 2 + |Real.log ℓ| := by
        calc |Real.log 2 + Real.log ℓ| ≤ |Real.log 2| + |Real.log ℓ| := abs_add_le _ _
          _ = Real.log 2 + |Real.log ℓ| := by rw [abs_of_pos (Real.log_pos (by norm_num))]
      have hratio_le : 2 * b / ℓ ≤ 1 := (div_le_one hℓ).mpr hov
      have hratio_nn : 0 ≤ 2 * b / ℓ := by positivity
      have hcalc : 2 * b * ((2 * ℓ)⁻¹ * |Real.log 2 + Real.log ℓ|) +
          (ℓ - 2 * b) * (ℓ⁻¹ * |Real.log ℓ|) +
          2 * b * ((2 * ℓ)⁻¹ * |Real.log 2 + Real.log ℓ|) =
          (2 * b / ℓ) * |Real.log 2 + Real.log ℓ| + (1 - 2 * b / ℓ) * |Real.log ℓ| := by
        field_simp [hℓ.ne']; ring
      rw [hcalc]
      nlinarith [htri, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    exact ⟨hnn, hmass, habs, hent⟩

private def c_oneD : ℝ :=
  Real.log 2 * (2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2))

private theorem c_oneD_pos : 0 < c_oneD := by
  unfold c_oneD
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private theorem conv1D_law_and_bounds {ℓ v : ℝ} (hℓ : 0 < ℓ) (hv : 0 < v) :
    LogConcaveEntropy278.Law volume (conv1D ℓ v) ∧
    0 ≤ LogConcaveEntropy278.entropy volume (conv1D ℓ v) - Real.log ℓ ∧
    (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) - Real.log ℓ ≤
      LogConcaveEntropy278.entropy volume (conv1D ℓ v) - Real.log ℓ ∧
    c_oneD * min 1 (2 * Real.sqrt v / ℓ) ≤
      LogConcaveEntropy278.entropy volume (conv1D ℓ v) - Real.log ℓ := by
  have hv₀ : v.toNNReal ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; rw [Real.coe_toNNReal v hv.le] at this; exact hv.ne' this
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  -- Transfer via `e1 : Vec 1 ≃ᵐ ℝ` to apply `LogConcaveEntropy278.law_noiseOutput`:
  let e1 : Vec 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he1 : MeasurePreserving e1 volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  let f1 : Vec 1 → ℝ := fun x => unif1D ℓ (e1 x)
  let μ1 : Measure (Vec 1) := (ProbabilityTheory.gaussianReal 0 v.toNNReal).map e1.symm
  have hμ1_prob : IsProbabilityMeasure μ1 :=
    ⟨by rw [Measure.map_apply e1.symm.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf1_law : LogConcaveEntropy278.Law volume f1 := by
    obtain ⟨hl, _⟩ := unif1D_law hℓ
    exact ⟨fun x => hl.nonneg _, he1.integrable_comp_of_integrable hl.integrable,
      (he1.integral_comp' (unif1D ℓ)).trans hl.mass,
      he1.integrable_comp_of_integrable hl.logInt⟩
  have hf1_mom : LogConcaveEntropy278.Affine.FiniteSecondMoments f1 := fun i => by
    fin_cases i
    have hint : Integrable (fun t : ℝ => t ^ 2 * unif1D ℓ t) volume := by
      have hcont : Continuous (fun t : ℝ => t ^ 2 * ℓ⁻¹) := by fun_prop
      have heq : (fun t : ℝ => t ^ 2 * unif1D ℓ t) =
          (Set.Icc (0 : ℝ) ℓ).indicator (fun t => t ^ 2 * ℓ⁻¹) := by
        funext t; unfold unif1D; by_cases ht : t ∈ Set.Icc (0 : ℝ) ℓ <;> simp [ht]
      rw [heq]
      exact (hcont.integrableOn_Icc).integrable_indicator measurableSet_Icc
    exact (he1.integrable_comp_of_integrable hint).congr (.of_forall fun x => rfl)
  have hμ1_sq : ∀ i : Fin 1, Integrable (fun w : Vec 1 => w i ^ 2) μ1 := fun i => by
    fin_cases i
    have hmem := ProbabilityTheory.memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := v.toNNReal)
      2 ENNReal.ofNat_ne_top
    have hsq : Integrable (fun s : ℝ => s ^ 2) (ProbabilityTheory.gaussianReal 0 v.toNNReal) := by
      simpa using hmem.integrable_sq
    have hcont : Continuous (fun w : Vec 1 => w 0 ^ 2) := by fun_prop
    change Integrable (fun w : Vec 1 => w 0 ^ 2)
      ((ProbabilityTheory.gaussianReal 0 v.toNNReal).map e1.symm)
    rw [integrable_map_measure hcont.aestronglyMeasurable e1.symm.measurable.aemeasurable]
    exact hsq.congr (.of_forall fun s => rfl)
  have hconv_eq_e1 : ∀ x : Vec 1,
      LogConcaveEntropy278.noiseOutput μ1 f1 x = conv1D ℓ v (e1 x) := fun x => by
    change (∫ w, unif1D ℓ (e1 (x - w)) ∂μ1) = _
    have hm : AEStronglyMeasurable (fun w : Vec 1 => unif1D ℓ (e1 (x - w))) μ1 :=
      ((unif1D_measurable ℓ).comp (e1.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    rw [integral_map e1.symm.measurable.aemeasurable hm]
    rfl
  have hlaw_conv1 : LogConcaveEntropy278.Law volume (LogConcaveEntropy278.noiseOutput μ1 f1) :=
    LogConcaveEntropy278.law_noiseOutput μ1 hf1_law (fun x => unif1D_le hℓ _) hf1_mom hμ1_sq
  have hlaw_conv : LogConcaveEntropy278.Law volume (conv1D ℓ v) := by
    have hmp := he1.symm
    refine ⟨fun t => ?_, ?_, ?_, ?_⟩
    · have := hlaw_conv1.nonneg (e1.symm t); rwa [hconv_eq_e1, e1.apply_symm_apply] at this
    · exact (hmp.integrable_comp_of_integrable hlaw_conv1.integrable).congr
        (.of_forall fun t => by simp [hconv_eq_e1])
    · have h1 := hmp.integral_comp' (LogConcaveEntropy278.noiseOutput μ1 f1)
      have h2 : (∫ t : ℝ, LogConcaveEntropy278.noiseOutput μ1 f1 (e1.symm t)) =
          ∫ t : ℝ, conv1D ℓ v t := by
        congr 1; funext t; simp [hconv_eq_e1]
      rw [← h2, h1, hlaw_conv1.mass]
    · exact (hmp.integrable_comp_of_integrable hlaw_conv1.logInt).congr
        (.of_forall fun t => by simp [hconv_eq_e1])
  have hent_conv_eq : LogConcaveEntropy278.entropy volume (LogConcaveEntropy278.noiseOutput μ1 f1) =
      LogConcaveEntropy278.entropy volume (conv1D ℓ v) := by
    rw [LogConcaveEntropy278.entropy, LogConcaveEntropy278.entropy]
    congr 1
    rw [← he1.integral_comp' (fun t => conv1D ℓ v t * Real.log (conv1D ℓ v t))]
    congr 1; funext x; simp [hconv_eq_e1]
  have hent_f1_eq : LogConcaveEntropy278.entropy volume f1 = Real.log ℓ := by
    rw [← (unif1D_law hℓ).2, LogConcaveEntropy278.entropy, LogConcaveEntropy278.entropy]
    congr 1
    exact he1.integral_comp' (fun t => unif1D ℓ t * Real.log (unif1D ℓ t))
  have hnonneg : 0 ≤ LogConcaveEntropy278.entropy volume (conv1D ℓ v) - Real.log ℓ := by
    rw [← hent_conv_eq, ← hent_f1_eq]
    exact LogConcaveEntropy278.entropy_gain_noise_nonneg_of_finiteSecondMoments
      μ1 hf1_law ((unif1D_measurable ℓ).comp e1.measurable) (fun x => unif1D_le hℓ _) hf1_mom hμ1_sq
  -- Large-noise bound: rewrite `conv1D ℓ v` as Gaussian density convolved with `Uniform[0, ℓ]`!
  have hlarge : (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) - Real.log ℓ ≤
      LogConcaveEntropy278.entropy volume (conv1D ℓ v) - Real.log ℓ := by
    obtain ⟨hg_law, hg_sq, hg_ent⟩ := gauss1D_law hv
    let g1 : Vec 1 → ℝ := fun x => ProbabilityTheory.gaussianPDFReal 0 v.toNNReal (e1 x)
    let ν1 : Measure (Vec 1) := (LogConcaveEntropy278.densityMeasure volume (unif1D ℓ)).map e1.symm
    have hν1_prob : IsProbabilityMeasure ν1 := by
      have : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure volume (unif1D ℓ)) :=
        (unif1D_law hℓ).1.prob
      exact ⟨by rw [Measure.map_apply e1.symm.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hg1_law : LogConcaveEntropy278.Law volume g1 :=
      ⟨fun x => hg_law.nonneg _, he1.integrable_comp_of_integrable hg_law.integrable,
       (he1.integral_comp' _).trans hg_law.mass, he1.integrable_comp_of_integrable hg_law.logInt⟩
    have hg1_mom : LogConcaveEntropy278.Affine.FiniteSecondMoments g1 := fun i => by
      fin_cases i; exact (he1.integrable_comp_of_integrable hg_sq).congr (.of_forall fun _ => rfl)
    have hg1_le : ∀ x : Vec 1, g1 x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := fun x => by
      change ProbabilityTheory.gaussianPDFReal 0 v.toNNReal (e1 x) ≤ _
      rw [ProbabilityTheory.gaussianPDFReal_def, hv_coe]
      have hexp : Real.exp (-(e1 x - 0) ^ 2 / (2 * v)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(e1 x - 0) ^ 2 / (2 * v))
          ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (Real.sqrt (2 * Real.pi * v))⁻¹ := mul_one _
    have hν1_sq : ∀ i : Fin 1, Integrable (fun w : Vec 1 => w i ^ 2) ν1 := fun i => by
      fin_cases i
      have hcont : Continuous (fun w : Vec 1 => w 0 ^ 2) := by fun_prop
      change Integrable (fun w : Vec 1 => w 0 ^ 2)
        ((LogConcaveEntropy278.densityMeasure volume (unif1D ℓ)).map e1.symm)
      rw [integrable_map_measure hcont.aestronglyMeasurable e1.symm.measurable.aemeasurable]
      rw [(unif1D_law hℓ).1.integrable_iff]
      have hcont2 : Continuous (fun t : ℝ => ℓ⁻¹ * t ^ 2) := by fun_prop
      have heq : (fun t : ℝ => ((fun w : Vec 1 => w 0 ^ 2) ∘ e1.symm) t * unif1D ℓ t) =
          (Set.Icc (0 : ℝ) ℓ).indicator (fun t => ℓ⁻¹ * t ^ 2) := by
        funext t; unfold unif1D; by_cases ht : t ∈ Set.Icc (0 : ℝ) ℓ <;> simp [ht, e1, mul_comm]
      rw [heq]
      exact hcont2.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hconv_symm : ∀ x : Vec 1,
        LogConcaveEntropy278.noiseOutput ν1 g1 x = conv1D ℓ v (e1 x) := fun x => by
      change (∫ w, ProbabilityTheory.gaussianPDFReal 0 v.toNNReal (e1 (x - w)) ∂ν1) = _
      have hm : AEStronglyMeasurable
          (fun w : Vec 1 => ProbabilityTheory.gaussianPDFReal 0 v.toNNReal (e1 (x - w))) ν1 :=
        ((ProbabilityTheory.measurable_gaussianPDFReal 0 v.toNNReal).comp
          (e1.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      rw [integral_map e1.symm.measurable.aemeasurable hm]
      change (∫ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 v.toNNReal (e1 x - u)
          ∂LogConcaveEntropy278.densityMeasure volume (unif1D ℓ)) = _
      rw [(unif1D_law hℓ).1.integral]
      unfold conv1D
      rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv₀]
      simp_rw [smul_eq_mul]
      rw [← integral_sub_left_eq_self
        (fun s => ProbabilityTheory.gaussianPDFReal 0 v.toNNReal s * unif1D ℓ (e1 x - s)) volume (e1 x)]
      congr 1; funext u
      rw [sub_sub_cancel, mul_comm]
    have hgain_g := LogConcaveEntropy278.entropy_gain_noise_nonneg_of_finiteSecondMoments
      ν1 hg1_law ((ProbabilityTheory.measurable_gaussianPDFReal 0 v.toNNReal).comp e1.measurable)
      hg1_le hg1_mom hν1_sq
    have hent_g1 : LogConcaveEntropy278.entropy volume g1 =
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) := by
      rw [← hg_ent, LogConcaveEntropy278.entropy, LogConcaveEntropy278.entropy]
      congr 1
      exact he1.integral_comp' (fun t =>
        ProbabilityTheory.gaussianPDFReal 0 v.toNNReal t *
        Real.log (ProbabilityTheory.gaussianPDFReal 0 v.toNNReal t))
    have hent_out : LogConcaveEntropy278.entropy volume (LogConcaveEntropy278.noiseOutput ν1 g1) =
        LogConcaveEntropy278.entropy volume (conv1D ℓ v) := by
      rw [LogConcaveEntropy278.entropy, LogConcaveEntropy278.entropy]
      congr 1
      rw [← he1.integral_comp' (fun t => conv1D ℓ v t * Real.log (conv1D ℓ v t))]
      congr 1; funext x; simp [hconv_symm]
    linarith
  -- Small-noise bound: condition on `|G| = b` via `conditional_entropy_le`!
  have hsmall : c_oneD * min 1 (2 * Real.sqrt v / ℓ) ≤
      LogConcaveEntropy278.entropy volume (conv1D ℓ v) - Real.log ℓ := by
    obtain ⟨hg_law, _, _⟩ := gauss1D_law hv
    let γ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 v.toNNReal
    have hγ_even : ∀ s : ℝ, γ (-s) = γ s := fun s => by
      simp [γ, ProbabilityTheory.gaussianPDFReal_def]
    let μB : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun b => 2 * γ b)
    have hμB_nn : ∀ b, 0 ≤ μB b := fun b =>
      Set.indicator_nonneg (fun _ _ => mul_nonneg (by norm_num) (hg_law.nonneg _)) b
    have hμB_int : Integrable μB volume :=
      (hg_law.integrable.const_mul 2).integrableOn.integrable_indicator measurableSet_Ioi
    have hμB_mass : (∫ b : ℝ, μB b) = 1 := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul]
      have hsplit : (∫ s : ℝ, γ s) = (∫ s in Set.Iic (0 : ℝ), γ s) + ∫ s in Set.Ioi (0 : ℝ), γ s := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hg_law.integrable.integrableOn hg_law.integrable.integrableOn,
          Set.Iic_union_Ioi, setIntegral_univ]
      have hsym : (∫ s in Set.Iic (0 : ℝ), γ s) = ∫ s in Set.Ioi (0 : ℝ), γ s := by
        have h1 : (∫ s in Set.Iic (0 : ℝ), γ s) = ∫ s in Set.Iio (0 : ℝ), γ s :=
          MeasureTheory.integral_Iic_eq_integral_Iio
        rw [h1, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
          ← integral_neg_eq_self]
        congr 1; funext s
        by_cases hs : 0 < s
        · have hs' : -s < 0 := neg_lt_zero.mpr hs
          simp [Set.mem_Ioi, Set.mem_Iio, hs, hs', hγ_even s]
        · have hs' : ¬ -s < 0 := by linarith
          simp [Set.mem_Ioi, Set.mem_Iio, hs, hs']
      linarith [hg_law.mass]
    have hμB_logInt : Integrable (fun b : ℝ => μB b * Real.log (μB b)) volume := by
      have heq : (fun b : ℝ => μB b * Real.log (μB b)) =
          (Set.Ioi (0 : ℝ)).indicator (fun b => 2 * Real.log 2 * γ b + 2 * (γ b * Real.log (γ b))) := by
        funext b
        by_cases hb : 0 < b
        · simp only [μB, Set.mem_Ioi, hb, Set.indicator_of_mem]
          have hpos : 0 < γ b := ProbabilityTheory.gaussianPDFReal_pos 0 v.toNNReal b hv₀
          rw [Real.log_mul (by norm_num) hpos.ne']; ring
        · simp [μB, Set.mem_Ioi, hb]
      rw [heq]
      exact ((hg_law.integrable.const_mul _).add (hg_law.logInt.const_mul 2)).integrableOn.integrable_indicator
        measurableSet_Ioi
    have hμB_law : LogConcaveEntropy278.Law volume μB :=
      ⟨hμB_nn, hμB_int, hμB_mass, hμB_logInt⟩
    let p : ℝ × ℝ → ℝ := fun z => μB z.1 * twoTrans1D ℓ z.1 z.2
    have hp_meas : Measurable p := by
      have hm1 : Measurable μB :=
        ((ProbabilityTheory.measurable_gaussianPDFReal 0 v.toNNReal).const_mul 2).indicator measurableSet_Ioi
      have hm2 : Measurable (fun z : ℝ × ℝ => twoTrans1D ℓ z.1 z.2) := by
        unfold twoTrans1D
        exact (((unif1D_measurable ℓ).comp (measurable_snd.sub measurable_fst)).add
          ((unif1D_measurable ℓ).comp (measurable_snd.add measurable_fst))).div_const 2
      exact (hm1.comp measurable_fst).mul hm2
    have hp_cond_logInt : Integrable (fun z : ℝ × ℝ =>
        μB z.1 * (twoTrans1D ℓ z.1 z.2 * Real.log (twoTrans1D ℓ z.1 z.2))) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ =>
          μB z.1 * (twoTrans1D ℓ z.1 z.2 * Real.log (twoTrans1D ℓ z.1 z.2))) (volume.prod volume) := by
        have hm1 : Measurable μB :=
          ((ProbabilityTheory.measurable_gaussianPDFReal 0 v.toNNReal).const_mul 2).indicator measurableSet_Ioi
        have hm2 : Measurable (fun z : ℝ × ℝ => twoTrans1D ℓ z.1 z.2) := by
          unfold twoTrans1D
          exact (((unif1D_measurable ℓ).comp (measurable_snd.sub measurable_fst)).add
            ((unif1D_measurable ℓ).comp (measurable_snd.add measurable_fst))).div_const 2
        exact ((hm1.comp measurable_fst).mul (hm2.mul hm2.log)).aestronglyMeasurable
      refine (integrable_prod_iff hmeas).2 ⟨.of_forall fun b => ?_, ?_⟩
      · by_cases hb : 0 < b
        · have hdom : Integrable (fun t : ℝ =>
              (Set.Icc (-b) (b + ℓ)).indicator (fun _ => (|Real.log ℓ| + Real.log 2 + 1) * ℓ⁻¹) t) volume :=
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
              measurableSet_Icc
          have hq_meas : Measurable (twoTrans1D ℓ b) := by
            unfold twoTrans1D
            exact (((unif1D_measurable ℓ).comp (measurable_id.sub measurable_const)).add
              ((unif1D_measurable ℓ).comp (measurable_id.add measurable_const))).div_const 2
          refine (hdom.const_mul (μB b)).mono'
            ((hq_meas.mul hq_meas.log).const_mul (μB b)).aestronglyMeasurable
            (.of_forall fun t => ?_)
          rw [norm_mul, Real.norm_of_nonneg (hμB_nn b), Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (hμB_nn b)
          by_cases ht : t ∈ Set.Icc (-b) (b + ℓ)
          · simp only [Set.indicator_of_mem ht]
            unfold twoTrans1D unif1D
            by_cases h1 : t - b ∈ Set.Icc (0 : ℝ) ℓ <;> by_cases h2 : t + b ∈ Set.Icc (0 : ℝ) ℓ
            · simp only [h1, h2, ↓reduceIte]
              have hval : (ℓ⁻¹ + ℓ⁻¹) / 2 = ℓ⁻¹ := by ring
              rw [hval, abs_mul, abs_of_pos (inv_pos.mpr hℓ), Real.log_inv, abs_neg]
              nlinarith [inv_pos.mpr hℓ, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
            · simp only [h1, h2, ↓reduceIte, add_zero]
              have hval : ℓ⁻¹ / 2 = (2 * ℓ)⁻¹ := by field_simp [hℓ.ne']
              rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * ℓ)⁻¹), Real.log_inv,
                abs_neg, Real.log_mul (by norm_num) hℓ.ne']
              have htri : |Real.log 2 + Real.log ℓ| ≤ Real.log 2 + |Real.log ℓ| := by
                calc |Real.log 2 + Real.log ℓ| ≤ |Real.log 2| + |Real.log ℓ| := abs_add_le _ _
                  _ = Real.log 2 + |Real.log ℓ| := by rw [abs_of_pos (Real.log_pos (by norm_num))]
              have hinv : (2 * ℓ)⁻¹ ≤ ℓ⁻¹ := by
                rw [inv_le_inv₀ (by positivity) hℓ]; linarith
              have hpos_inv : 0 ≤ (2 * ℓ)⁻¹ := by positivity
              have habs_nn : 0 ≤ |Real.log ℓ| := abs_nonneg _
              nlinarith [inv_pos.mpr hℓ, htri, hinv, hpos_inv, habs_nn,
                Real.log_pos (by norm_num : (1 : ℝ) < 2)]
            · simp only [h1, h2, ↓reduceIte, zero_add]
              have hval : ℓ⁻¹ / 2 = (2 * ℓ)⁻¹ := by field_simp [hℓ.ne']
              rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * ℓ)⁻¹), Real.log_inv,
                abs_neg, Real.log_mul (by norm_num) hℓ.ne']
              have htri : |Real.log 2 + Real.log ℓ| ≤ Real.log 2 + |Real.log ℓ| := by
                calc |Real.log 2 + Real.log ℓ| ≤ |Real.log 2| + |Real.log ℓ| := abs_add_le _ _
                  _ = Real.log 2 + |Real.log ℓ| := by rw [abs_of_pos (Real.log_pos (by norm_num))]
              have hinv : (2 * ℓ)⁻¹ ≤ ℓ⁻¹ := by
                rw [inv_le_inv₀ (by positivity) hℓ]; linarith
              have hpos_inv : 0 ≤ (2 * ℓ)⁻¹ := by positivity
              have habs_nn : 0 ≤ |Real.log ℓ| := abs_nonneg _
              nlinarith [inv_pos.mpr hℓ, htri, hinv, hpos_inv, habs_nn,
                Real.log_pos (by norm_num : (1 : ℝ) < 2)]
            · simp [h1, h2]; positivity
          · have h1 : t - b ∉ Set.Icc (0 : ℝ) ℓ := fun h => ht ⟨by linarith [h.1, hb], by linarith [h.2]⟩
            have h2 : t + b ∉ Set.Icc (0 : ℝ) ℓ := fun h => ht ⟨by linarith [h.1], by linarith [h.2, hb]⟩
            simp [twoTrans1D, unif1D, h1, h2, ht]
        · have h0 : μB b = 0 := Set.indicator_of_notMem hb _
          simp [h0]
      · refine (hμB_int.mul_const (|Real.log ℓ| + Real.log 2)).mono'
          (hmeas.norm.integral_prod_right') (.of_forall fun b => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        by_cases hb : 0 < b
        · simp_rw [norm_mul, Real.norm_of_nonneg (hμB_nn b), Real.norm_eq_abs, ← abs_mul,
            integral_const_mul]
          exact mul_le_mul_of_nonneg_left (twoTrans1D_props hℓ hb).2.2.1 (hμB_nn b)
        · have h0 : μB b = 0 := Set.indicator_of_notMem hb _
          simp [h0]
    have hp_law : LogConcaveEntropy278.Law (volume.prod volume) p := by
      refine hμB_law.conditional (fun b hne t => ?_) (.of_forall fun b hne => ?_)
        hp_meas.aestronglyMeasurable hp_cond_logInt
      · exact (twoTrans1D_props hℓ (by
          by_contra h; exact hne (Set.indicator_of_notMem h _))).1 t
      · exact (twoTrans1D_props hℓ (by
          by_contra h; exact hne (Set.indicator_of_notMem h _))).2.1
    have hmf : ∀ᵐ b : ℝ, (∫ t : ℝ, p (b, t)) = μB b := .of_forall fun b => by
      change (∫ t : ℝ, μB b * twoTrans1D ℓ b t) = μB b
      rw [integral_const_mul]
      by_cases hb : 0 < b
      · rw [(twoTrans1D_props hℓ hb).2.1, mul_one]
      · have h0 : μB b = 0 := Set.indicator_of_notMem hb _
        simp [h0]
    have hmg : ∀ᵐ t : ℝ, (∫ b : ℝ, p (b, t)) = conv1D ℓ v t := .of_forall fun t => by
      change (∫ b : ℝ, μB b * twoTrans1D ℓ b t) = conv1D ℓ v t
      have heq_p : (fun b : ℝ => μB b * twoTrans1D ℓ b t) =
          (Set.Ioi (0 : ℝ)).indicator (fun b => γ b * unif1D ℓ (t - b) + γ b * unif1D ℓ (t + b)) := by
        funext b
        by_cases hb : 0 < b
        · simp only [μB, twoTrans1D, Set.mem_Ioi, hb, Set.indicator_of_mem]; ring
        · simp [μB, Set.mem_Ioi, hb]
      rw [heq_p, integral_indicator measurableSet_Ioi]
      have hi1 : Integrable (fun b : ℝ => γ b * unif1D ℓ (t - b)) volume :=
        (hg_law.integrable.mul_const ℓ⁻¹).mono'
          ((ProbabilityTheory.measurable_gaussianPDFReal 0 v.toNNReal).mul
            ((unif1D_measurable ℓ).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
          (.of_forall fun b => by
            rw [Real.norm_of_nonneg (mul_nonneg (hg_law.nonneg b) (unif1D_nonneg hℓ _))]
            exact mul_le_mul_of_nonneg_left (unif1D_le hℓ _) (hg_law.nonneg b))
      have hi2 : Integrable (fun b : ℝ => γ b * unif1D ℓ (t + b)) volume :=
        (hg_law.integrable.mul_const ℓ⁻¹).mono'
          ((ProbabilityTheory.measurable_gaussianPDFReal 0 v.toNNReal).mul
            ((unif1D_measurable ℓ).comp (measurable_const.add measurable_id))).aestronglyMeasurable
          (.of_forall fun b => by
            rw [Real.norm_of_nonneg (mul_nonneg (hg_law.nonneg b) (unif1D_nonneg hℓ _))]
            exact mul_le_mul_of_nonneg_left (unif1D_le hℓ _) (hg_law.nonneg b))
      rw [integral_add hi1.integrableOn hi2.integrableOn]
      have hneg_eq : (∫ b in Set.Ioi (0 : ℝ), γ b * unif1D ℓ (t + b)) =
          ∫ s in Set.Iic (0 : ℝ), γ s * unif1D ℓ (t - s) := by
        rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Ioi,
          ← integral_indicator measurableSet_Iio, ← integral_neg_eq_self]
        congr 1; funext s
        by_cases hs : s < 0
        · have hs' : 0 < -s := neg_pos.mpr hs
          simp [Set.mem_Ioi, Set.mem_Iio, hs, hs', hγ_even s, ← sub_eq_add_neg]
        · have hs' : ¬ 0 < -s := by linarith
          simp [Set.mem_Ioi, Set.mem_Iio, hs, hs']
      rw [hneg_eq, add_comm, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hi1.integrableOn hi1.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
      unfold conv1D
      rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv₀]
      rfl
    have hcond := LogConcaveEntropy278.conditional_entropy_le hp_law hμB_law.logInt hlaw_conv.logInt hmf hmg
    have hcond_eq : (∫ b : ℝ, μB b * LogConcaveEntropy278.entropy volume (fun t => p (b, t) / μB b)) =
        Real.log ℓ + ∫ b : ℝ, μB b * (Real.log 2 * min 1 (2 * b / ℓ)) := by
      have hpt : ∀ b : ℝ,
          μB b * LogConcaveEntropy278.entropy volume (fun t => p (b, t) / μB b) =
          μB b * Real.log ℓ + μB b * (Real.log 2 * min 1 (2 * b / ℓ)) := fun b => by
        by_cases hb : 0 < b
        · have hpos : μB b ≠ 0 := by
            simp only [μB, Set.mem_Ioi, hb, Set.indicator_of_mem]
            exact (mul_pos (by norm_num) (ProbabilityTheory.gaussianPDFReal_pos 0 v.toNNReal b hv₀)).ne'
          have hdiv : (fun t => p (b, t) / μB b) = twoTrans1D ℓ b := by
            funext t; simp [p, mul_div_cancel_left₀ _ hpos]
          rw [hdiv, (twoTrans1D_props hℓ hb).2.2.2, mul_add]
        · have h0 : μB b = 0 := Set.indicator_of_notMem hb _
          simp [h0]
      simp_rw [hpt]
      have hi_min : Integrable (fun b : ℝ => μB b * (Real.log 2 * min 1 (2 * b / ℓ))) volume := by
        have hmeas_m : Measurable (fun b : ℝ => μB b * (Real.log 2 * min 1 (2 * b / ℓ))) := by
          have hm1 : Measurable μB :=
            ((ProbabilityTheory.measurable_gaussianPDFReal 0 v.toNNReal).const_mul 2).indicator measurableSet_Ioi
          exact hm1.mul (measurable_const.mul (measurable_const.min ((measurable_id.const_mul 2).div_const ℓ)))
        refine (hμB_int.mul_const (Real.log 2)).mono' hmeas_m.aestronglyMeasurable (.of_forall fun b => ?_)
        by_cases hb : 0 < b
        · rw [Real.norm_of_nonneg (mul_nonneg (hμB_nn b) (mul_nonneg (Real.log_pos (by norm_num)).le
            (le_min zero_le_one (by positivity))))]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.log_pos (by norm_num)).le
            (min_le_left _ _)) (hμB_nn b)
        · have h0 : μB b = 0 := Set.indicator_of_notMem hb _
          simp [h0]
      rw [integral_add (hμB_int.mul_const _) hi_min, integral_mul_const, hμB_mass, one_mul]
    rw [hcond_eq] at hcond
    -- Lower bound `∫ b, μB b * (log 2 * min 1 (2b / ℓ))` by restricting to `Icc (√v) (2√v)`:
    have hlow_tail : c_oneD * min 1 (2 * Real.sqrt v / ℓ) ≤
        ∫ b : ℝ, μB b * (Real.log 2 * min 1 (2 * b / ℓ)) := by
      let K : Set ℝ := Set.Icc (Real.sqrt v) (2 * Real.sqrt v)
      have hK_int : Integrable (K.indicator (fun _ : ℝ =>
          (2 * (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-2)) *
            (Real.log 2 * min 1 (2 * Real.sqrt v / ℓ)))) volume :=
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
          measurableSet_Icc
      have hi_min : Integrable (fun b : ℝ => μB b * (Real.log 2 * min 1 (2 * b / ℓ))) volume := by
        have hmeas_m : Measurable (fun b : ℝ => μB b * (Real.log 2 * min 1 (2 * b / ℓ))) := by
          have hm1 : Measurable μB :=
            ((ProbabilityTheory.measurable_gaussianPDFReal 0 v.toNNReal).const_mul 2).indicator measurableSet_Ioi
          exact hm1.mul (measurable_const.mul (measurable_const.min ((measurable_id.const_mul 2).div_const ℓ)))
        refine (hμB_int.mul_const (Real.log 2)).mono' hmeas_m.aestronglyMeasurable (.of_forall fun b => ?_)
        by_cases hb : 0 < b
        · rw [Real.norm_of_nonneg (mul_nonneg (hμB_nn b) (mul_nonneg (Real.log_pos (by norm_num)).le
            (le_min zero_le_one (by positivity))))]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.log_pos (by norm_num)).le
            (min_le_left _ _)) (hμB_nn b)
        · have h0 : μB b = 0 := Set.indicator_of_notMem hb _
          simp [h0]
      have hmono := integral_mono hK_int hi_min fun b => by
        by_cases hbK : b ∈ K
        · simp only [Set.indicator_of_mem hbK]
          have hb_pos : 0 < b := lt_of_lt_of_le (Real.sqrt_pos.mpr hv) hbK.1
          have hμB_ge : 2 * (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-2) ≤ μB b := by
            simp only [μB, Set.mem_Ioi, hb_pos, Set.indicator_of_mem, γ,
              ProbabilityTheory.gaussianPDFReal_def, hv_coe, sub_zero]
            have hsq_le : b ^ 2 ≤ 4 * v := by
              have h1 : b ^ 2 ≤ (2 * Real.sqrt v) ^ 2 :=
                pow_le_pow_left₀ hb_pos.le hbK.2 2
              rw [mul_pow, Real.sq_sqrt hv.le] at h1; linarith
            have hexp : Real.exp (-2) ≤ Real.exp (-(b ^ 2 / (2 * v))) := by
              apply Real.exp_le_exp.mpr
              rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
              linarith
            have hneg_div : -b ^ 2 / (2 * v) = -(b ^ 2 / (2 * v)) := by ring
            rw [hneg_div, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (by norm_num)
          have hmin_ge : min 1 (2 * Real.sqrt v / ℓ) ≤ min 1 (2 * b / ℓ) :=
            min_le_min_left 1 (div_le_div_of_nonneg_right (by linarith [hbK.1]) hℓ.le)
          exact mul_le_mul hμB_ge (mul_le_mul_of_nonneg_left hmin_ge (Real.log_pos (by norm_num)).le)
            (mul_nonneg (Real.log_pos (by norm_num)).le (le_min zero_le_one (by positivity)))
            (hμB_nn b)
        · simp only [Set.indicator_of_notMem hbK]
          by_cases hb : 0 < b
          · exact mul_nonneg (hμB_nn b) (mul_nonneg (Real.log_pos (by norm_num)).le
              (le_min zero_le_one (by positivity)))
          · have h0 : μB b = 0 := Set.indicator_of_notMem hb _
            simp [h0]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Icc, show 2 * Real.sqrt v - Real.sqrt v = Real.sqrt v by ring,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg v)] at hmono
      have hsqrt_cancel : Real.sqrt v * (2 * (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-2)) =
          2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv]
        have hne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
        field_simp [hne]
      have hlhs : Real.sqrt v * ((2 * (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-2)) *
          (Real.log 2 * min 1 (2 * Real.sqrt v / ℓ))) = c_oneD * min 1 (2 * Real.sqrt v / ℓ) := by
        rw [← mul_assoc, hsqrt_cancel]; unfold c_oneD; ring
      linarith
    linarith
  exact ⟨hlaw_conv, hnonneg, hlarge, hsmall⟩

private theorem chord_length_expectation (d : ℕ) :
    let m := 1 + d
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    (∫ x : Vec m, isoCubeDensity m x *
      (Real.sqrt (m : ℝ) * (2 * Real.sqrt 3 - (Finset.univ.sup' hne x - Finset.univ.inf' hne x)))) =
      4 * Real.sqrt (3 * (m : ℝ)) / ((m : ℝ) + 1) := by
  intro m hne
  set c : ℝ := Real.sqrt 3
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have h2c : 0 < 2 * c := by positivity
  -- First compute `∫ x in isoCube m, (c - sup' x) = (2 * c) ^ (m + 1) / (m + 1)`:
  have hsup_int : (∫ x in isoCube m, (c - Finset.univ.sup' hne x)) =
      (2 * c) ^ (m + 1) / ((m : ℝ) + 1) := by
    have hpt : ∀ x ∈ isoCube m,
        c - Finset.univ.sup' hne x =
        ∫ t in Set.Icc (-c) c, if (∀ i : Fin m, x i ≤ t) then (1 : ℝ) else 0 := by
      intro x hx
      have hsup_le : Finset.univ.sup' hne x ≤ c :=
        Finset.sup'_le hne x fun i _ => (hx i (Set.mem_univ i)).2
      have hneg_le : -c ≤ Finset.univ.sup' hne x :=
        (hx 0 (Set.mem_univ 0)).1.trans (Finset.le_sup' x (Finset.mem_univ 0))
      have heq : (fun t : ℝ => if (∀ i : Fin m, x i ≤ t) then (1 : ℝ) else 0) =
          (Set.Ici (Finset.univ.sup' hne x)).indicator (fun _ => (1 : ℝ)) := by
        funext t
        have hiff : (∀ i : Fin m, x i ≤ t) ↔ Finset.univ.sup' hne x ≤ t :=
          ⟨fun h => Finset.sup'_le hne x fun i _ => h i,
           fun h i => (Finset.le_sup' x (Finset.mem_univ i)).trans h⟩
        by_cases ht : Finset.univ.sup' hne x ≤ t <;> simp [hiff, ht]
      rw [heq, setIntegral_indicator measurableSet_Ici,
        show Set.Icc (-c) c ∩ Set.Ici (Finset.univ.sup' hne x) =
          Set.Icc (Finset.univ.sup' hne x) c by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]; constructor
          · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨hneg_le.trans h1, h2⟩, h1⟩,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
    rw [setIntegral_congr_fun (isoCube_closed m).measurableSet hpt]
    -- Apply Fubini on `(volume.restrict (isoCube m)).prod (volume.restrict (Set.Icc (-c) c))`:
    let F : Vec m × ℝ → ℝ := fun p => if (∀ i : Fin m, p.1 i ≤ p.2) then 1 else 0
    have hF_meas : Measurable F := by
      have hset : {p : Vec m × ℝ | ∀ i : Fin m, p.1 i ≤ p.2} =
          ⋂ i : Fin m, {p : Vec m × ℝ | p.1 i ≤ p.2} := by ext p; simp
      have hmset : MeasurableSet {p : Vec m × ℝ | ∀ i : Fin m, p.1 i ≤ p.2} := by
        rw [hset]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le ((continuous_apply i).comp continuous_fst).measurable continuous_snd.measurable
      have hF_ind : F = {p : Vec m × ℝ | ∀ i : Fin m, p.1 i ≤ p.2}.indicator (fun _ => (1 : ℝ)) := by
        funext p; simp [F, Set.indicator]
      rw [hF_ind]
      exact measurable_const.indicator hmset
    have hfin1 : IsFiniteMeasure (volume.restrict (isoCube m)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, isoCube_volume]
      exact ENNReal.ofReal_lt_top
    have hfin2 : IsFiniteMeasure (volume.restrict (Set.Icc (-c) c)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hF_int : Integrable F
        ((volume.restrict (isoCube m)).prod (volume.restrict (Set.Icc (-c) c))) :=
      (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable (.of_forall fun p => by
        dsimp [F]; split_ifs <;> norm_num)
    rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
    have hslice : ∀ t ∈ Set.Icc (-c) c,
        (∫ x in isoCube m, F (x, t)) = (t + c) ^ m := by
      intro t ht
      have heq : (fun x : Vec m => F (x, t)) =
          (Set.pi Set.univ fun _ : Fin m => Set.Iic t).indicator (fun _ => (1 : ℝ)) := by
        funext x; simp [F, Set.indicator, Pi.le_def]
      rw [heq, setIntegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Iic)]
      have hinter : isoCube m ∩ Set.pi Set.univ (fun _ : Fin m => Set.Iic t) =
          Set.pi Set.univ (fun _ : Fin m => Set.Icc (-c) t) := by
        ext x; simp only [Set.mem_inter_iff, isoCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
          Set.mem_Iic, true_implies]
        constructor
        · rintro ⟨h1, h2⟩ i; exact ⟨(h1 i).1, h2 i⟩
        · intro h; exact ⟨fun i => ⟨(h i).1, (h i).2.trans ht.2⟩, fun i => (h i).2⟩
      rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        MeasureTheory.volume_pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith [ht.1] : 0 ≤ t + c)]
      exact ENNReal.toReal_ofReal (pow_nonneg (by linarith [ht.1]) m)
    rw [setIntegral_congr_fun measurableSet_Icc hslice, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -c ≤ c)]
    rw [intervalIntegral.integral_comp_add_right (fun u : ℝ => u ^ m) c, integral_pow]
    have hlow : -c + c = 0 := by ring
    have hhi : c + c = 2 * c := by ring
    rw [hlow, hhi, zero_pow (Nat.succ_ne_zero m), sub_zero]
  have hcont_sup_aux : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
      Continuous (fun x : Vec m => s.sup' hs x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
    | @insert a s' ha ih =>
      intro hs
      by_cases hne' : s'.Nonempty
      · have heq : (fun x : Vec m => (insert a s').sup' hs x) =
            fun x => max (x a) (s'.sup' hne' x) := by
          funext x; exact Finset.sup'_insert hne' x
        rw [heq]
        exact (continuous_apply a).max (ih hne')
      · have hs'0 : s' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
        subst hs'0
        simpa using continuous_apply a
  have hcont_inf_aux : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
      Continuous (fun x : Vec m => s.inf' hs x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
    | @insert a s' ha ih =>
      intro hs
      by_cases hne' : s'.Nonempty
      · have heq : (fun x : Vec m => (insert a s').inf' hs x) =
            fun x => min (x a) (s'.inf' hne' x) := by
          funext x; exact Finset.inf'_insert hne' x
        rw [heq]
        exact (continuous_apply a).min (ih hne')
      · have hs'0 : s' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
        subst hs'0
        simpa using continuous_apply a
  have hcont_sup : Continuous (fun x : Vec m => c - Finset.univ.sup' hne x) :=
    continuous_const.sub (hcont_sup_aux Finset.univ hne)
  have hcont_inf : Continuous (fun x : Vec m => Finset.univ.inf' hne x + c) :=
    (hcont_inf_aux Finset.univ hne).add continuous_const
  have hK_comp : IsCompact (isoCube m) := isCompact_univ_pi fun _ => isCompact_Icc
  -- By `x ↦ -x` symmetry, `∫ x in isoCube m, (inf' x + c) = ∫ x in isoCube m, (c - sup' x)`:
  have hinf_int : (∫ x in isoCube m, (Finset.univ.inf' hne x + c)) =
      (2 * c) ^ (m + 1) / ((m : ℝ) + 1) := by
    rw [← hsup_int]
    have hmp_neg : MeasurePreserving (fun x : Vec m => -x) volume volume :=
      Measure.measurePreserving_neg volume
    rw [← integral_indicator (isoCube_closed m).measurableSet,
      ← integral_indicator (isoCube_closed m).measurableSet]
    have hcomp := mp_integral_comp hmp_neg
      (g := (isoCube m).indicator (fun x => c - Finset.univ.sup' hne x))
      ((hcont_sup.continuousOn.integrableOn_compact hK_comp).integrable_indicator
        (isoCube_closed m).measurableSet)
    rw [← hcomp]
    congr 1; funext x
    have hmem : -x ∈ isoCube m ↔ x ∈ isoCube m := by
      simp only [isoCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, Pi.neg_apply, true_implies]
      constructor <;> intro hx i <;> have := hx i <;> constructor <;> linarith
    by_cases hx : x ∈ isoCube m
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
      have hsup_neg : Finset.univ.sup' hne (-x) = -Finset.univ.inf' hne x := by
        apply le_antisymm
        · exact Finset.sup'_le hne _ fun i _ => neg_le_neg (Finset.inf'_le x (Finset.mem_univ i))
        · rw [neg_le]
          exact Finset.le_inf' hne _ fun i _ => neg_le.mp (Finset.le_sup' (-x) (Finset.mem_univ i))
      rw [hsup_neg]; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]
  -- Combine `2 * c - (sup - inf) = (c - sup) + (inf + c)` and factor out `isoCubeDensity m`:
  have hind : (fun x : Vec m => isoCubeDensity m x *
      (Real.sqrt (m : ℝ) * (2 * c - (Finset.univ.sup' hne x - Finset.univ.inf' hne x)))) =
      (isoCube m).indicator (fun x => ((2 * c)⁻¹ ^ m * Real.sqrt (m : ℝ)) *
        ((c - Finset.univ.sup' hne x) + (Finset.univ.inf' hne x + c))) := by
    funext x
    unfold isoCubeDensity
    by_cases hx : x ∈ isoCube m
    · simp only [hx, ↓reduceIte, Set.indicator_of_mem hx]; ring
    · simp only [hx, ↓reduceIte, zero_mul, Set.indicator_of_notMem hx]
  rw [hind, integral_indicator (isoCube_closed m).measurableSet, integral_const_mul,
    integral_add (hcont_sup.continuousOn.integrableOn_compact hK_comp)
      (hcont_inf.continuousOn.integrableOn_compact hK_comp),
    hsup_int, hinf_int]
  have hsqrt3m : Real.sqrt (3 * (m : ℝ)) = c * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul (by norm_num) (m : ℝ)
  rw [hsqrt3m, pow_succ, inv_pow]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hpow : (2 * c) ^ m ≠ 0 := by positivity
  field_simp [hm1, hpow]
  ring

private def C_diag : ℝ :=
  max 1 (Real.log (4 * Real.sqrt 3) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1))

private theorem C_diag_pos : 0 < C_diag :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private def c_diag : ℝ :=
  min (1 / 2 : ℝ)
    (min ((c_oneD / 2) / (4 * Real.sqrt 3))
         ((c_oneD / 2) / Real.log (1 + Real.exp (2 * C_diag + 2))))

private theorem c_diag_pos : 0 < c_diag := by
  unfold c_diag
  have h1 : 0 < c_oneD := c_oneD_pos
  have h2 : 0 < Real.log (1 + Real.exp (2 * C_diag + 2)) :=
    Real.log_pos (by linarith [Real.exp_pos (2 * C_diag + 2)])
  refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))

private theorem combine_large_small_diag {x H : ℝ} (hx : 0 < x)
    (hL : Real.log x - C_diag ≤ H)
    (hS : (c_oneD / 2) * min 1 (x / (4 * Real.sqrt 3)) ≤ H) :
    c_diag * Real.log (1 + x) ≤ H := by
  set M₀ : ℝ := Real.exp (2 * C_diag + 2)
  have hM₀_ge1 : 1 ≤ M₀ := by
    have hC1 : 1 ≤ C_diag := le_max_left _ _
    have h1 := Real.add_one_le_exp (2 * C_diag + 2)
    linarith
  have hlog_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  rcases le_total x M₀ with hxM | hMx
  · rcases le_total x (4 * Real.sqrt 3) with hx4 | h4x
    · have hmin : min 1 (x / (4 * Real.sqrt 3)) = x / (4 * Real.sqrt 3) :=
        min_eq_right ((div_le_one (by positivity)).mpr hx4)
      rw [hmin] at hS
      have hlogx : Real.log (1 + x) ≤ x := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x); linarith
      have hc_le : c_diag ≤ (c_oneD / 2) / (4 * Real.sqrt 3) :=
        (min_le_right _ _).trans (min_le_left _ _)
      calc c_diag * Real.log (1 + x)
          ≤ ((c_oneD / 2) / (4 * Real.sqrt 3)) * Real.log (1 + x) :=
            mul_le_mul_of_nonneg_right hc_le hlog_nn
        _ ≤ ((c_oneD / 2) / (4 * Real.sqrt 3)) * x :=
            mul_le_mul_of_nonneg_left hlogx (by have := c_oneD_pos; positivity)
        _ = (c_oneD / 2) * (x / (4 * Real.sqrt 3)) := by ring
        _ ≤ H := hS
    · have hmin : min 1 (x / (4 * Real.sqrt 3)) = 1 :=
        min_eq_left ((one_le_div (by positivity)).mpr h4x)
      rw [hmin, mul_one] at hS
      have hlog_le : Real.log (1 + x) ≤ Real.log (1 + M₀) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlogM_pos : 0 < Real.log (1 + M₀) := Real.log_pos (by linarith)
      have hc_le : c_diag ≤ (c_oneD / 2) / Real.log (1 + M₀) :=
        (min_le_right _ _).trans (min_le_right _ _)
      calc c_diag * Real.log (1 + x)
          ≤ ((c_oneD / 2) / Real.log (1 + M₀)) * Real.log (1 + x) :=
            mul_le_mul_of_nonneg_right hc_le hlog_nn
        _ ≤ ((c_oneD / 2) / Real.log (1 + M₀)) * Real.log (1 + M₀) :=
            mul_le_mul_of_nonneg_left hlog_le (by have := c_oneD_pos; positivity)
        _ = c_oneD / 2 := div_mul_cancel₀ _ hlogM_pos.ne'
        _ ≤ H := hS
  · have hlog_gt : 2 * C_diag + 2 ≤ Real.log x := by
      have h1 := Real.log_le_log (by positivity) hMx
      rwa [Real.log_exp] at h1
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1x : 1 + x ≤ Real.exp 1 * x := by nlinarith
    have hlog1x : Real.log (1 + x) ≤ Real.log x + 1 := by
      calc Real.log (1 + x) ≤ Real.log (Real.exp 1 * x) := Real.log_le_log (by linarith) h1x
        _ = Real.log (Real.exp 1) + Real.log x := Real.log_mul (Real.exp_ne_zero 1) hx.ne'
        _ = Real.log x + 1 := by rw [Real.log_exp]; ring
    have hc_le : c_diag ≤ 1 / 2 := min_le_left _ _
    calc c_diag * Real.log (1 + x)
        ≤ (1 / 2 : ℝ) * Real.log (1 + x) := mul_le_mul_of_nonneg_right hc_le hlog_nn
      _ ≤ (1 / 2 : ℝ) * (Real.log x + 1) := by linarith
      _ ≤ Real.log x - C_diag := by linarith
      _ ≤ H := hL

private theorem one_diag_block_bound_succ (d : ℕ) {v : ℝ} (hv : 0 < v) :
    let m := 1 + d
    ∃ R : Matrix (Fin m) (Fin m) ℝ, IsOrthogonalMatrix R ∧
      let X := rotateDensity R (isoCubeDensity m)
      let D := Matrix.diagonal (Pi.single (0 : Fin m) v)
      (1 / 2 : ℝ) * Real.log ((m : ℝ) * v) - C_diag ≤
        diffEntropy (convolveNoise (gaussLaw D) X) - diffEntropy X ∧
      c_diag * Real.log (1 + Real.sqrt ((m : ℝ) * v)) ≤
        diffEntropy (convolveNoise (gaussLaw D) X) - diffEntropy X := by
  intro m
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hv₀ : v.toNNReal ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; rw [Real.coe_toNNReal v hv.le] at this; exact hv.ne' this
  let u : Vec m := fun _ => (Real.sqrt (m : ℝ))⁻¹
  have hu_norm : euclidNorm u = 1 := by
    unfold euclidNorm euclidNormSq
    simp only [u, inv_pow, Real.sq_sqrt hm_pos.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne', Real.sqrt_one]
  obtain ⟨R, hR, hRu_raw⟩ := exists_orth_first_row hm u hu_norm
  have hRu : R.transpose.mulVec (Pi.single (0 : Fin m) 1) = u := hRu_raw
  refine ⟨R, hR, ?_⟩
  set X : Vec m → ℝ := rotateDensity R (isoCubeDensity m)
  set d_single : Fin m → ℝ := Pi.single (M := fun _ : Fin m => ℝ) (0 : Fin m) v
  set D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal d_single
  set Y : Vec m → ℝ := convolveNoise (gaussLaw D) X
  have hD_nn : ∀ i : Fin m, 0 ≤ d_single i := fun i => by
    dsimp [d_single]
    by_cases hi : i = 0
    · subst hi; simp [hv.le]
    · simp [Pi.single_eq_of_ne hi]
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.diagonal hD_nn
  have hX_lc : LogConcaveDensity X := hR.rotateDensity_logConcave (isoCubeDensity_logConcave m)
  have : IsProbabilityMeasure (gaussLaw D) := gaussLaw_isProbability D
  obtain ⟨_, _, hMX⟩ := hX_lc.mode
  have hY_law : LogConcaveEntropy278.Law volume Y :=
    LogConcaveEntropy278.law_noiseOutput (gaussLaw D) hX_lc.law hMX hX_lc.moments
      (gaussLaw_integrable_sq hD_psd)
  -- Measure-preserving equivalence `e : Vec m ≃ᵐ Vec d × ℝ` putting `y : Vec d` first, `t : ℝ` second:
  let e : Vec m ≃ᵐ Vec d × ℝ :=
    (LogConcaveEntropy278.split 1 d).trans
      (((MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr (MeasurableEquiv.refl (Vec d))).trans
        MeasurableEquiv.prodComm)
  have he : MeasurePreserving e volume (volume.prod volume) := by
    have h1 : MeasurePreserving (LogConcaveEntropy278.split 1 d) volume (volume.prod volume) :=
      LogConcaveEntropy278.split_preserving 1 d
    have h2 : MeasurePreserving
        ((MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr (MeasurableEquiv.refl (Vec d)))
        (volume.prod volume) (volume.prod volume) :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).prod (MeasurePreserving.id volume)
    exact Measure.measurePreserving_swap.comp (h2.comp h1)
  have he_symm_zero : ∀ (y : Vec d) (t : ℝ), e.symm (y, t) 0 = t := fun y t => by
    have happ := e.apply_symm_apply (y, t)
    have h2 := congrArg Prod.snd happ
    have h0 : finSumFinEquiv (m := 1) (n := d) (Sum.inl 0) = (0 : Fin m) := by ext; rfl
    have hsp := LogConcaveEntropy278.split_coord (e.symm (y, t)) (Sum.inl 0)
    rw [h0] at hsp
    simpa [e] using hsp.symm.trans h2
  have he_symm_succ : ∀ (y : Vec d) (t : ℝ) (b : Fin d),
      e.symm (y, t) (Fin.natAdd 1 b) = y b := fun y t b => by
    have happ := e.apply_symm_apply (y, t)
    have h1 := congrArg (fun p => p.1 b) happ
    have hb : finSumFinEquiv (m := 1) (n := d) (Sum.inr b) = Fin.natAdd 1 b := rfl
    have hsp := LogConcaveEntropy278.split_coord (e.symm (y, t)) (Sum.inr b)
    rw [hb] at hsp
    simpa [e] using hsp.symm.trans h1
  have he_symm_eq : ∀ (y : Vec d) (t : ℝ),
      e.symm (y, t) = t • Pi.single (0 : Fin m) 1 + e.symm (y, 0) := fun y t => by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · have ha : a = 0 := Subsingleton.elim a 0
      subst ha
      have h0 : Fin.castAdd d (0 : Fin 1) = (0 : Fin m) := by ext; rfl
      rw [h0, Pi.add_apply, he_symm_zero y t, he_symm_zero y 0]
      simp
    · have hne : Fin.natAdd 1 b ≠ (0 : Fin m) := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Pi.add_apply, he_symm_succ y t b, he_symm_succ y 0 b]
      simp [Pi.single_eq_of_ne hne]
  have he_sub : ∀ (z w : Vec m),
      e (z - w) = ((e z).1 - (e w).1, (e z).2 - (e w).2) := fun z w => by
    ext j
    · rfl
    · rfl
  -- Pushforward of `gaussLaw D` under `e` is `(dirac 0).prod (gaussianReal 0 v.toNNReal)`:
  have hmp_gauss : MeasurePreserving e (gaussLaw D)
      ((Measure.dirac (0 : Vec d)).prod (ProbabilityTheory.gaussianReal 0 v.toNNReal)) := by
    rw [gaussLaw_diagonal hD_nn]
    let μ_sum : Fin 1 ⊕ Fin d → Measure ℝ :=
      Sum.elim (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 v.toNNReal)
               (fun _ : Fin d => Measure.dirac (0 : ℝ))
    have : ∀ s : Fin 1 ⊕ Fin d, SigmaFinite (μ_sum s) := fun s => by
      cases s <;> dsimp [μ_sum] <;> infer_instance
    have h1 : MeasurePreserving (LogConcaveEntropy278.split 1 d)
        (Measure.pi fun i : Fin m => ProbabilityTheory.gaussianReal 0 (d_single i).toNNReal)
        ((Measure.pi fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 v.toNNReal).prod
         (Measure.pi fun _ : Fin d => Measure.dirac (0 : ℝ))) := by
      have h1a : MeasurePreserving
          (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) (finSumFinEquiv (m := 1) (n := d))).symm
          (Measure.pi fun i : Fin m => ProbabilityTheory.gaussianReal 0 (d_single i).toNNReal)
          (Measure.pi fun s : Fin 1 ⊕ Fin d =>
            ProbabilityTheory.gaussianReal 0 (d_single (finSumFinEquiv s)).toNNReal) :=
        (MeasureTheory.measurePreserving_piCongrLeft
          (fun i : Fin m => ProbabilityTheory.gaussianReal 0 (d_single i).toNNReal)
          finSumFinEquiv).symm _
      have heq_f : (fun s : Fin 1 ⊕ Fin d =>
          ProbabilityTheory.gaussianReal 0 (d_single (finSumFinEquiv s)).toNNReal) = μ_sum := by
        funext s
        cases s with
        | inl a =>
          fin_cases a
          have h0 : finSumFinEquiv (m := 1) (n := d) (Sum.inl 0) = (0 : Fin m) := by ext; rfl
          simp [h0, d_single, μ_sum]
        | inr b =>
          have hne : Fin.natAdd 1 b ≠ (0 : Fin m) := by
            intro h; have := congrArg Fin.val h; simp at this
          have hb : finSumFinEquiv (m := 1) (n := d) (Sum.inr b) = Fin.natAdd 1 b := rfl
          rw [hb]
          simp [d_single, Pi.single_eq_of_ne hne, μ_sum]
      rw [heq_f] at h1a
      have h1b := MeasureTheory.measurePreserving_sumPiEquivProdPi μ_sum
      exact h1b.comp h1a
    have h2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
        (Measure.pi fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 v.toNNReal)
        (ProbabilityTheory.gaussianReal 0 v.toNNReal) := by
      refine ⟨(MeasurableEquiv.funUnique (Fin 1) ℝ).measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable hs]
      have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' s = Set.pi Set.univ (fun _ : Fin 1 => s) := by
        ext x; simp [Set.mem_pi, Unique.forall_iff]
      rw [hpre, Measure.pi_pi]
      simp
    have hdir : (Measure.pi fun _ : Fin d => Measure.dirac (0 : ℝ)) = Measure.dirac (0 : Vec d) := by
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.dirac_apply' (0 : Vec d) (MeasurableSet.univ_pi hs)]
      by_cases hmem : (0 : Vec d) ∈ Set.pi Set.univ s
      · rw [Set.indicator_of_mem hmem]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        have hi0 : (0 : ℝ) ∈ s i := hmem i (Set.mem_univ i)
        rw [Measure.dirac_apply' (0 : ℝ) (hs i), Set.indicator_of_mem hi0]
        rfl
      · rw [Set.indicator_of_notMem hmem]
        have hex : ∃ i : Fin d, (0 : ℝ) ∉ s i := by
          by_contra hall; push Not at hall
          exact hmem fun i _ => hall i
        obtain ⟨i₀, hi₀⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [Measure.dirac_apply' (0 : ℝ) (hs i₀), Set.indicator_of_notMem hi₀]
    rw [hdir] at h1
    exact Measure.measurePreserving_swap.comp ((h2.prod (MeasurePreserving.id _)).comp h1)
  -- Express `X` and `Y` in `(y, t)` coordinates:
  let X_sp : Vec d × ℝ → ℝ := fun z => X (e.symm z)
  let Y_sp : Vec d × ℝ → ℝ := fun z => Y (e.symm z)
  have hX_sp_law : LogConcaveEntropy278.Law (volume.prod volume) X_sp :=
    ⟨fun z => hX_lc.nonneg _, he.symm.integrable_comp_of_integrable hX_lc.law.integrable,
     (he.symm.integral_comp' X).trans hX_lc.law.mass,
     he.symm.integrable_comp_of_integrable hX_lc.law.logInt⟩
  have hY_sp_law : LogConcaveEntropy278.Law (volume.prod volume) Y_sp :=
    ⟨fun z => hY_law.nonneg _, he.symm.integrable_comp_of_integrable hY_law.integrable,
     (he.symm.integral_comp' Y).trans hY_law.mass,
     he.symm.integrable_comp_of_integrable hY_law.logInt⟩
  have hX_ent : diffEntropy X = LogConcaveEntropy278.entropy (volume.prod volume) X_sp := by
    rw [diffEntropy, LogConcaveEntropy278.entropy, LogConcaveEntropy278.entropy]
    congr 1; exact (he.symm.integral_comp' (fun z => X z * Real.log (X z))).symm
  have hY_ent : diffEntropy Y = LogConcaveEntropy278.entropy (volume.prod volume) Y_sp := by
    rw [diffEntropy, LogConcaveEntropy278.entropy, LogConcaveEntropy278.entropy]
    congr 1; exact (he.symm.integral_comp' (fun z => Y z * Real.log (Y z))).symm
  -- Slice endpoints `L y, U y`, length `ℓ y`, and marginal density `p y`:
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let a : Vec d → Vec m := fun y => R.transpose.mulVec (e.symm (y, 0))
  let L : Vec d → ℝ := fun y => Finset.univ.sup' hne fun i => Real.sqrt (m : ℝ) * (-Real.sqrt 3 - a y i)
  let U : Vec d → ℝ := fun y => Finset.univ.inf' hne fun i => Real.sqrt (m : ℝ) * (Real.sqrt 3 - a y i)
  let ℓ : Vec d → ℝ := fun y => max 0 (U y - L y)
  let c_vol : ℝ := (2 * Real.sqrt 3)⁻¹ ^ m
  have hc_vol_pos : 0 < c_vol := by positivity
  let p : Vec d → ℝ := fun y => c_vol * ℓ y
  have hslice_iff : ∀ (y : Vec d) (t : ℝ),
      R.transpose.mulVec (e.symm (y, t)) ∈ isoCube m ↔ t ∈ Set.Icc (L y) (U y) := fun y t => by
    have hlin : R.transpose.mulVec (e.symm (y, t)) = t • u + a y := by
      rw [he_symm_eq y t, Matrix.mulVec_add, Matrix.mulVec_smul, hRu]
    rw [hlin]
    simp only [isoCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, u, L, U, Finset.sup'_le_iff, Finset.le_inf'_iff]
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    constructor
    · intro h
      refine ⟨fun i _ => ?_, fun i _ => ?_⟩
      · have h1 := (h i).1
        have := mul_le_mul_of_nonneg_left (by linarith : -Real.sqrt 3 - a y i ≤ t * (Real.sqrt (m : ℝ))⁻¹) hsq_pos.le
        rwa [mul_comm t, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul] at this
      · have h2 := (h i).2
        have := mul_le_mul_of_nonneg_left (by linarith : t * (Real.sqrt (m : ℝ))⁻¹ ≤ Real.sqrt 3 - a y i) hsq_pos.le
        rwa [mul_comm t, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul] at this
    · rintro ⟨hL, hU⟩ i
      have h1 := hL i (Finset.mem_univ i)
      have h2 := hU i (Finset.mem_univ i)
      have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsq_pos.le)
      have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hsq_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul] at h1' h2'
      rw [mul_comm t]
      constructor <;> linarith
  have hX_sp_eq : ∀ (y : Vec d) (t : ℝ),
      X_sp (y, t) = if t ∈ Set.Icc (L y) (U y) then c_vol else 0 := fun y t => by
    change isoCubeDensity m (R.transpose.mulVec (e.symm (y, t))) = _
    unfold isoCubeDensity
    by_cases ht : t ∈ Set.Icc (L y) (U y)
    · simp only [(hslice_iff y t).mpr ht, ht, ↓reduceIte, c_vol]
    · simp [mt (hslice_iff y t).mp ht, ht]
  have hX_sp_pos : ∀ (y : Vec d), 0 < ℓ y → ∀ t : ℝ,
      X_sp (y, t) = p y * unif1D (ℓ y) (t - L y) := fun y hℓpos t => by
    have hUL : L y < U y := by
      dsimp [ℓ] at hℓpos
      rcases max_choice 0 (U y - L y) with h0 | h1
      · linarith
      · linarith
    have hℓeq : ℓ y = U y - L y := max_eq_right (by linarith)
    rw [hX_sp_eq y t]
    unfold unif1D
    have hiff : t - L y ∈ Set.Icc (0 : ℝ) (ℓ y) ↔ t ∈ Set.Icc (L y) (U y) := by
      simp only [Set.mem_Icc, hℓeq]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ Set.Icc (L y) (U y)
    · simp only [ht, hiff.mpr ht, ↓reduceIte, p]
      rw [mul_assoc, mul_inv_cancel₀ hℓpos.ne', mul_one]
    · simp [ht, mt hiff.mp ht]
  have hX_marg : ∀ y : Vec d, (∫ t : ℝ, X_sp (y, t)) = p y := fun y => by
    have heq : (fun t : ℝ => X_sp (y, t)) = (Set.Icc (L y) (U y)).indicator (fun _ => c_vol) := by
      funext t; rw [hX_sp_eq y t]; simp [Set.indicator]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc]
    by_cases hLU : L y ≤ U y
    · rw [ENNReal.toReal_ofReal (by linarith)]
      have hℓeq : ℓ y = U y - L y := max_eq_right (by linarith)
      simp only [p, hℓeq, mul_comm]
    · push Not at hLU
      rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero, zero_mul]
      have hℓeq : ℓ y = 0 := max_eq_left (by linarith)
      simp [p, hℓeq]
  -- Compute `Y_sp (y, t) = ∫ s, X_sp (y, t - s) ∂(gaussianReal 0 v.toNNReal)`:
  have hY_sp_eq : ∀ (y : Vec d) (t : ℝ),
      Y_sp (y, t) = ∫ s : ℝ, X_sp (y, t - s) ∂(ProbabilityTheory.gaussianReal 0 v.toNNReal) := fun y t => by
    change (∫ w, X (e.symm (y, t) - w) ∂(gaussLaw D)) = _
    have hpt : ∀ w : Vec m, X (e.symm (y, t) - w) = X_sp (y - (e w).1, t - (e w).2) := fun w => by
      dsimp [X_sp]
      congr 1
      have := congrArg e.symm (he_sub (e.symm (y, t)) w)
      simpa using this
    simp_rw [hpt]
    rw [hmp_gauss.integral_comp' (fun q : Vec d × ℝ => X_sp (y - q.1, t - q.2))]
    have hint : Integrable (fun q : Vec d × ℝ => X_sp (y - q.1, t - q.2))
        ((Measure.dirac (0 : Vec d)).prod (ProbabilityTheory.gaussianReal 0 v.toNNReal)) := by
      have hm : Measurable (fun q : Vec d × ℝ => X_sp (y - q.1, t - q.2)) :=
        (hX_lc.upper.measurable.comp e.symm.measurable).comp
          ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
      refine (integrable_const c_vol).mono' hm.aestronglyMeasurable
        (.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (hX_lc.nonneg _)]
      change X_sp (y - q.1, t - q.2) ≤ c_vol
      rw [hX_sp_eq]
      split_ifs
      · exact le_rfl
      · positivity
    rw [integral_prod _ hint, integral_dirac]
    simp only [sub_zero]
  have hY_sp_pos : ∀ (y : Vec d), 0 < ℓ y → ∀ t : ℝ,
      Y_sp (y, t) = p y * conv1D (ℓ y) v (t - L y) := fun y hℓpos t => by
    rw [hY_sp_eq y t]
    simp_rw [hX_sp_pos y hℓpos]
    rw [integral_const_mul]
    unfold conv1D
    congr 2; funext s; congr 1; ring
  have hY_sp_zero : ∀ (y : Vec d), ℓ y = 0 → ∀ t : ℝ, Y_sp (y, t) = 0 := fun y hℓ0 t => by
    have hUL : U y ≤ L y := by
      dsimp [ℓ] at hℓ0; exact sub_nonpos.mp (le_of_le_of_eq (le_max_right 0 (U y - L y)) hℓ0)
    rw [hY_sp_eq y t]
    have hae : (fun s : ℝ => X_sp (y, t - s)) =ᵐ[ProbabilityTheory.gaussianReal 0 v.toNNReal] 0 := by
      have hvol : (fun s : ℝ => X_sp (y, t - s)) =ᵐ[volume] 0 := by
        have hfin : ({t - L y} : Set ℝ).Finite := Set.finite_singleton _
        have hnull : ∀ᵐ s : ℝ, s ≠ t - L y := by
          rw [ae_iff]; simp only [not_not]; exact hfin.measure_zero volume
        filter_upwards [hnull] with s hs
        rw [hX_sp_eq y (t - s)]
        have hnot : t - s ∉ Set.Icc (L y) (U y) := fun h => hs (by linarith [h.1, h.2])
        simp [hnot]
      exact (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 hv₀) hvol
    rw [integral_congr_ae hae]
    simp only [Pi.zero_apply, integral_zero]
  have hY_marg : ∀ y : Vec d, (∫ t : ℝ, Y_sp (y, t)) = p y := fun y => by
    rcases (le_max_left (0 : ℝ) (U y - L y)).eq_or_lt with h0 | hpos
    · have hℓ0 : ℓ y = 0 := h0.symm
      simp_rw [hY_sp_zero y hℓ0, integral_zero]
      simp [p, hℓ0]
    · simp_rw [hY_sp_pos y hpos]
      rw [integral_const_mul, integral_sub_right_eq_self (conv1D (ℓ y) v) (L y),
        (conv1D_law_and_bounds hpos hv).1.mass, mul_one]
  -- Marginal `p` is a `Law` via `law_marginalSnd`:
  have hp_law : LogConcaveEntropy278.Law volume p := by
    let f_split : Vec 1 × Vec d → ℝ := fun q => X (coordJoin q.1 q.2)
    have hf_split_lc : LogConcaveDensity (f_split ∘ coordSplit 1 d) := by
      have heq : f_split ∘ coordSplit 1 d = X := by
        funext x; simp only [Function.comp_apply, f_split, coordJoin_coordSplit]
      rwa [heq]
    have hlaw_snd := law_marginalSnd hf_split_lc
    have hp_eq : (fun y : Vec d => ∫ z : Vec 1, f_split (z, y)) = p := by
      funext y
      rw [← hX_marg y]
      have hmp1 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      rw [← hmp1.integral_comp' (fun t : ℝ => X_sp (y, t))]
      congr 1; funext z
      dsimp [f_split, X_sp]
      congr 1
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · have ha : a = 0 := Subsingleton.elim a 0
        subst ha
        have h0 : Fin.castAdd d (0 : Fin 1) = (0 : Fin m) := by ext; rfl
        rw [h0, he_symm_zero]
        simp [coordJoin, ← h0]
      · rw [he_symm_succ]
        simp [coordJoin]
    rwa [hp_eq] at hlaw_snd
  -- Apply `entropy_chain_rule_of_marginal` to BOTH `X_sp` and `Y_sp`:
  have hchainX := LogConcaveEntropy278.entropy_chain_rule_of_marginal hX_sp_law hp_law.logInt
    (.of_forall hX_marg)
  have hchainY := LogConcaveEntropy278.entropy_chain_rule_of_marginal hY_sp_law hp_law.logInt
    (.of_forall hY_marg)
  have hgain_int : diffEntropy Y - diffEntropy X =
      (∫ y : Vec d, p y * LogConcaveEntropy278.entropy volume (fun t => Y_sp (y, t) / p y)) -
      (∫ y : Vec d, p y * LogConcaveEntropy278.entropy volume (fun t => X_sp (y, t) / p y)) := by
    rw [hX_ent, hY_ent, hchainX, hchainY]; ring
  have hℓ_nn : ∀ y : Vec d, 0 ≤ ℓ y := fun y => le_max_left 0 _
  have hℓ_meas : Measurable ℓ := by
    have hm_a : ∀ i : Fin m, Measurable (fun y : Vec d => a y i) := fun i => by
      have hc : Continuous (fun y : Vec d => R.transpose.mulVec (e.symm (y, (0 : ℝ))) i) := by
        have hc1 : Continuous (fun y : Vec d => e.symm (y, (0 : ℝ))) := by
          refine continuous_pi fun k => Fin.addCases (fun a' => ?_) (fun b' => ?_) k
          · have ha' : a' = 0 := Subsingleton.elim a' 0
            subst ha'
            have h0 : Fin.castAdd d (0 : Fin 1) = (0 : Fin m) := by ext; rfl
            have : (fun y : Vec d => e.symm (y, (0 : ℝ)) (Fin.castAdd d 0)) = fun _ => (0 : ℝ) := by
              funext y; rw [h0, he_symm_zero]
            rw [this]; exact continuous_const
          · have : (fun y : Vec d => e.symm (y, (0 : ℝ)) (Fin.natAdd 1 b')) = fun y => y b' := by
              funext y; rw [he_symm_succ]
            rw [this]; exact continuous_apply b'
        exact (continuous_apply i).comp (R.transpose.mulVecLin.continuous_of_finiteDimensional.comp hc1)
      exact hc.measurable
    have hm_sup : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        Measurable (fun y : Vec d => s.sup' hs fun i => Real.sqrt (m : ℝ) * (-Real.sqrt 3 - a y i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
      | @insert i s' hi ih =>
        intro hs
        by_cases hne' : s'.Nonempty
        · have heq : (fun y : Vec d => (insert i s').sup' hs fun j => Real.sqrt (m : ℝ) * (-Real.sqrt 3 - a y j)) =
              fun y => max (Real.sqrt (m : ℝ) * (-Real.sqrt 3 - a y i))
                (s'.sup' hne' fun j => Real.sqrt (m : ℝ) * (-Real.sqrt 3 - a y j)) := by
            funext y; exact Finset.sup'_insert hne' _
          rw [heq]
          exact ((hm_a i).const_sub (-Real.sqrt 3)).const_mul (Real.sqrt (m : ℝ)) |>.max (ih hne')
        · have hs'0 : s' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
          subst hs'0
          simpa using ((hm_a i).const_sub (-Real.sqrt 3)).const_mul (Real.sqrt (m : ℝ))
    have hm_inf : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        Measurable (fun y : Vec d => s.inf' hs fun i => Real.sqrt (m : ℝ) * (Real.sqrt 3 - a y i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
      | @insert i s' hi ih =>
        intro hs
        by_cases hne' : s'.Nonempty
        · have heq : (fun y : Vec d => (insert i s').inf' hs fun j => Real.sqrt (m : ℝ) * (Real.sqrt 3 - a y j)) =
              fun y => min (Real.sqrt (m : ℝ) * (Real.sqrt 3 - a y i))
                (s'.inf' hne' fun j => Real.sqrt (m : ℝ) * (Real.sqrt 3 - a y j)) := by
            funext y; exact Finset.inf'_insert hne' _
          rw [heq]
          exact ((hm_a i).const_sub (Real.sqrt 3)).const_mul (Real.sqrt (m : ℝ)) |>.min (ih hne')
        · have hs'0 : s' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
          subst hs'0
          simpa using ((hm_a i).const_sub (Real.sqrt 3)).const_mul (Real.sqrt (m : ℝ))
    exact measurable_const.max ((hm_inf Finset.univ hne).sub (hm_sup Finset.univ hne))
  have hint_condX : Integrable (fun y : Vec d =>
      p y * LogConcaveEntropy278.entropy volume (fun t => X_sp (y, t) / p y)) volume := by
    have hk : ∀ᵐ y : Vec d, p y ≠ 0 → (∫ t : ℝ, X_sp (y, t) / p y) = 1 :=
      .of_forall fun y hne => by rw [integral_div, hX_marg y, div_self hne]
    have hlog : (fun z : Vec d × ℝ => p z.1 * (X_sp z / p z.1) * Real.log (p z.1 * (X_sp z / p z.1))) =ᵐ[volume.prod volume]
        fun z => X_sp z * Real.log (X_sp z) := by
      have hm_p : Measurable p := measurable_const.mul hℓ_meas
      have hm_Xsp : Measurable X_sp := hX_lc.upper.measurable.comp e.symm.measurable
      have hms : MeasurableSet {z : Vec d × ℝ |
          p z.1 * (X_sp z / p z.1) * Real.log (p z.1 * (X_sp z / p z.1)) = X_sp z * Real.log (X_sp z)} := by
        have h1 : Measurable (fun z : Vec d × ℝ =>
            p z.1 * (X_sp z / p z.1) * Real.log (p z.1 * (X_sp z / p z.1))) :=
          ((hm_p.comp measurable_fst).mul (hm_Xsp.div (hm_p.comp measurable_fst))).mul
            ((hm_p.comp measurable_fst).mul (hm_Xsp.div (hm_p.comp measurable_fst))).log
        have h2 : Measurable (fun z : Vec d × ℝ => X_sp z * Real.log (X_sp z)) :=
          hm_Xsp.mul hm_Xsp.log
        exact measurableSet_eq_fun h1 h2
      rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae hms]
      filter_upwards with y
      by_cases hp0 : p y = 0
      · have hℓ0 : ℓ y = 0 := (mul_eq_zero.mp hp0).resolve_left hc_vol_pos.ne'
        have hUL : U y ≤ L y := by
          dsimp [ℓ] at hℓ0; exact sub_nonpos.mp (le_of_le_of_eq (le_max_right 0 (U y - L y)) hℓ0)
        have hnull : ∀ᵐ t : ℝ, t ≠ L y := by
          rw [ae_iff]; simp only [not_not]; exact (Set.finite_singleton (L y)).measure_zero volume
        filter_upwards [hnull] with t ht
        have hnot : t ∉ Set.Icc (L y) (U y) := fun h => ht (by linarith [h.1, h.2])
        simp [hp0, hX_sp_eq y t, hnot]
      · filter_upwards with t
        simp [mul_div_cancel₀ _ hp0]
    exact LogConcaveEntropy278.integrable_conditional_entropy hp_law.logInt hk
      (hX_sp_law.logInt.congr hlog.symm)
  have hint_condY : Integrable (fun y : Vec d =>
      p y * LogConcaveEntropy278.entropy volume (fun t => Y_sp (y, t) / p y)) volume := by
    have hk : ∀ᵐ y : Vec d, p y ≠ 0 → (∫ t : ℝ, Y_sp (y, t) / p y) = 1 :=
      .of_forall fun y hne => by rw [integral_div, hY_marg y, div_self hne]
    have hlog : (fun z : Vec d × ℝ => p z.1 * (Y_sp z / p z.1) * Real.log (p z.1 * (Y_sp z / p z.1))) =ᵐ[volume.prod volume]
        fun z => Y_sp z * Real.log (Y_sp z) := by
      filter_upwards with ⟨y, t⟩
      by_cases hp0 : p y = 0
      · have hℓ0 : ℓ y = 0 := (mul_eq_zero.mp hp0).resolve_left hc_vol_pos.ne'
        simp [hp0, hY_sp_zero y hℓ0 t]
      · simp [mul_div_cancel₀ _ hp0]
    exact LogConcaveEntropy278.integrable_conditional_entropy hp_law.logInt hk
      (hY_sp_law.logInt.congr hlog.symm)
  -- Express the gain as `∫ y, Δ y` where `Δ y = p y * (h(conv1D (ℓ y) v) - log (ℓ y))` when `ℓ y > 0`:
  let Δ : Vec d → ℝ := fun y =>
    p y * LogConcaveEntropy278.entropy volume (fun t => Y_sp (y, t) / p y) -
    p y * LogConcaveEntropy278.entropy volume (fun t => X_sp (y, t) / p y)
  have hΔ_int : Integrable Δ volume := hint_condY.sub hint_condX
  have hΔ_eq_gain : (∫ y : Vec d, Δ y) = diffEntropy Y - diffEntropy X := by
    rw [integral_sub hint_condY hint_condX, hgain_int]
  have hΔ_eval : ∀ y : Vec d,
      (ℓ y = 0 → Δ y = 0) ∧
      (0 < ℓ y → Δ y = p y * (LogConcaveEntropy278.entropy volume (conv1D (ℓ y) v) - Real.log (ℓ y))) := by
    intro y
    refine ⟨fun hℓ0 => by simp [Δ, p, hℓ0], fun hℓpos => ?_⟩
    have hp_ne : p y ≠ 0 := (mul_pos hc_vol_pos hℓpos).ne'
    have hX_div : (fun t => X_sp (y, t) / p y) = fun t => unif1D (ℓ y) (t - L y) := by
      funext t; rw [hX_sp_pos y hℓpos t, mul_div_cancel_left₀ _ hp_ne]
    have hY_div : (fun t => Y_sp (y, t) / p y) = fun t => conv1D (ℓ y) v (t - L y) := by
      funext t; rw [hY_sp_pos y hℓpos t, mul_div_cancel_left₀ _ hp_ne]
    have hX_e : LogConcaveEntropy278.entropy volume (fun t => unif1D (ℓ y) (t - L y)) = Real.log (ℓ y) := by
      rw [LogConcaveEntropy278.entropy,
        integral_sub_right_eq_self (fun t => unif1D (ℓ y) t * Real.log (unif1D (ℓ y) t)) (L y)]
      exact (unif1D_law hℓpos).2
    have hY_e : LogConcaveEntropy278.entropy volume (fun t => conv1D (ℓ y) v (t - L y)) =
        LogConcaveEntropy278.entropy volume (conv1D (ℓ y) v) := by
      rw [LogConcaveEntropy278.entropy, LogConcaveEntropy278.entropy]
      congr 1
      exact integral_sub_right_eq_self (fun t => conv1D (ℓ y) v t * Real.log (conv1D (ℓ y) v t)) (L y)
    dsimp [Δ]
    rw [hX_div, hY_div, hX_e, hY_e, mul_sub]
  -- Compute `μ_ℓ := ∫ y, p y * ℓ y = 4 * √(3m) / (m + 1)`:
  have hℓ_on_cube : ∀ (y : Vec d) (t : ℝ),
      R.transpose.mulVec (e.symm (y, t)) ∈ isoCube m →
      let x := R.transpose.mulVec (e.symm (y, t))
      ℓ y = Real.sqrt (m : ℝ) * (2 * Real.sqrt 3 - (Finset.univ.sup' hne x - Finset.univ.inf' hne x)) := by
    intro y t hmem x
    have hx_eq : ∀ i : Fin m, x i = t * (Real.sqrt (m : ℝ))⁻¹ + a y i := fun i => by
      have hlin : R.transpose.mulVec (e.symm (y, t)) = t • u + a y := by
        rw [he_symm_eq y t, Matrix.mulVec_add, Matrix.mulVec_smul, hRu]
      simpa [x, u] using congrFun hlin i
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hU_eq : U y = t + Real.sqrt (m : ℝ) * (Real.sqrt 3 - Finset.univ.sup' hne x) := by
      apply le_antisymm
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne x
        rw [hi₀]
        calc U y ≤ Real.sqrt (m : ℝ) * (Real.sqrt 3 - a y i₀) := Finset.inf'_le _ (Finset.mem_univ i₀)
          _ = t + Real.sqrt (m : ℝ) * (Real.sqrt 3 - x i₀) := by
              rw [hx_eq i₀]; field_simp [hsq_pos.ne']; ring
      · refine Finset.le_inf' hne _ fun i _ => ?_
        have hle : x i ≤ Finset.univ.sup' hne x := Finset.le_sup' x (Finset.mem_univ i)
        have heq : Real.sqrt (m : ℝ) * (Real.sqrt 3 - a y i) =
            t + Real.sqrt (m : ℝ) * (Real.sqrt 3 - x i) := by
          rw [hx_eq i]; field_simp [hsq_pos.ne']; ring
        rw [heq]; nlinarith [hsq_pos]
    have hL_eq : L y = t + Real.sqrt (m : ℝ) * (-Real.sqrt 3 - Finset.univ.inf' hne x) := by
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun i _ => ?_
        have hle : Finset.univ.inf' hne x ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
        have heq : Real.sqrt (m : ℝ) * (-Real.sqrt 3 - a y i) =
            t + Real.sqrt (m : ℝ) * (-Real.sqrt 3 - x i) := by
          rw [hx_eq i]; field_simp [hsq_pos.ne']; ring
        rw [heq]; nlinarith [hsq_pos]
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne x
        rw [hi₀]
        calc t + Real.sqrt (m : ℝ) * (-Real.sqrt 3 - x i₀)
            = Real.sqrt (m : ℝ) * (-Real.sqrt 3 - a y i₀) := by
              rw [hx_eq i₀]; field_simp [hsq_pos.ne']; ring
          _ ≤ L y := Finset.le_sup' (f := fun i : Fin m => Real.sqrt (m : ℝ) * (-Real.sqrt 3 - a y i))
              (Finset.mem_univ i₀)
    have hdiff : U y - L y =
        Real.sqrt (m : ℝ) * (2 * Real.sqrt 3 - (Finset.univ.sup' hne x - Finset.univ.inf' hne x)) := by
      rw [hU_eq, hL_eq]; ring
    have hnn_diff : 0 ≤ U y - L y := by
      have hsup : Finset.univ.sup' hne x ≤ Real.sqrt 3 :=
        Finset.sup'_le hne x fun i _ => (hmem i (Set.mem_univ i)).2
      have hinf : -Real.sqrt 3 ≤ Finset.univ.inf' hne x :=
        Finset.le_inf' hne x fun i _ => (hmem i (Set.mem_univ i)).1
      rw [hdiff]; nlinarith [hsq_pos]
    dsimp [ℓ]; rw [max_eq_right hnn_diff, hdiff]
  have hℓ_bdd : ∀ y : Vec d, ℓ y ≤ 2 * Real.sqrt (3 * (m : ℝ)) := fun y => by
    dsimp [ℓ]
    refine max_le (by positivity) ?_
    have h1 : U y ≤ Real.sqrt (m : ℝ) * (Real.sqrt 3 - a y 0) :=
      Finset.inf'_le (f := fun i : Fin m => Real.sqrt (m : ℝ) * (Real.sqrt 3 - a y i)) (Finset.mem_univ (0 : Fin m))
    have h2 : Real.sqrt (m : ℝ) * (-Real.sqrt 3 - a y 0) ≤ L y :=
      Finset.le_sup' (f := fun i : Fin m => Real.sqrt (m : ℝ) * (-Real.sqrt 3 - a y i)) (Finset.mem_univ (0 : Fin m))
    have h3 : Real.sqrt (3 * (m : ℝ)) = Real.sqrt 3 * Real.sqrt (m : ℝ) := Real.sqrt_mul (by norm_num) _
    linarith
  have hpℓ_int : Integrable (fun y : Vec d => p y * ℓ y) volume := by
    refine (hp_law.integrable.mul_const (2 * Real.sqrt (3 * (m : ℝ)))).mono'
      (hp_law.integrable.aestronglyMeasurable.mul hℓ_meas.aestronglyMeasurable)
      (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp_law.nonneg y) (hℓ_nn y))]
    exact mul_le_mul_of_nonneg_left (hℓ_bdd y) (hp_law.nonneg y)
  set μ_ℓ : ℝ := 4 * Real.sqrt (3 * (m : ℝ)) / ((m : ℝ) + 1)
  have hμ_pos : 0 < μ_ℓ := by positivity
  have hμ_le : μ_ℓ ≤ 4 * Real.sqrt 3 / Real.sqrt (m : ℝ) := by
    dsimp [μ_ℓ]
    rw [Real.sqrt_mul (by norm_num), div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hm_pos)]
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have h1 : 4 * (Real.sqrt 3 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) = 4 * Real.sqrt 3 * (m : ℝ) := by
      calc 4 * (Real.sqrt 3 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ)
          = 4 * Real.sqrt 3 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = 4 * Real.sqrt 3 * (m : ℝ) := by rw [hsq]
    rw [h1]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hpℓ_eq : (∫ y : Vec d, p y * ℓ y) = μ_ℓ := by
    have hjoint_int : Integrable (fun z : Vec d × ℝ => X_sp z * ℓ z.1) (volume.prod volume) := by
      refine (hX_sp_law.integrable.mul_const (2 * Real.sqrt (3 * (m : ℝ)))).mono'
        (hX_sp_law.integrable.aestronglyMeasurable.mul
          (hℓ_meas.comp measurable_fst).aestronglyMeasurable)
        (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hX_sp_law.nonneg z) (hℓ_nn z.1))]
      exact mul_le_mul_of_nonneg_left (hℓ_bdd z.1) (hX_sp_law.nonneg z)
    have h1 : (∫ y : Vec d, p y * ℓ y) = ∫ z : Vec d × ℝ, X_sp z * ℓ z.1 ∂(volume.prod volume) := by
      rw [integral_prod _ hjoint_int]
      congr 1; funext y
      dsimp only
      rw [integral_mul_const, hX_marg y]
    rw [h1]
    have h2 : (fun z : Vec d × ℝ => X_sp z * ℓ z.1) =
        fun z => X (e.symm z) * (Real.sqrt (m : ℝ) * (2 * Real.sqrt 3 -
          (Finset.univ.sup' hne (R.transpose.mulVec (e.symm z)) -
           Finset.univ.inf' hne (R.transpose.mulVec (e.symm z))))) := by
      funext ⟨y, t⟩
      by_cases hmem : R.transpose.mulVec (e.symm (y, t)) ∈ isoCube m
      · rw [hℓ_on_cube y t hmem]
      · have hX0 : X (e.symm (y, t)) = 0 := by
          change isoCubeDensity m (R.transpose.mulVec (e.symm (y, t))) = 0
          unfold isoCubeDensity; simp [hmem]
        change X (e.symm (y, t)) * ℓ y = _
        rw [hX0, zero_mul, zero_mul]
    rw [h2, he.symm.integral_comp' (fun z : Vec m => X z * (Real.sqrt (m : ℝ) * (2 * Real.sqrt 3 -
      (Finset.univ.sup' hne (R.transpose.mulVec z) - Finset.univ.inf' hne (R.transpose.mulVec z)))))]
    -- Orthogonal change of variables `x = Rᵀ z`:
    have htr := LogConcaveEntropy278.Affine.integral_transform hR.toLinearEquiv 0
      (fun x : Vec m => isoCubeDensity m x * (Real.sqrt (m : ℝ) * (2 * Real.sqrt 3 -
        (Finset.univ.sup' hne x - Finset.univ.inf' hne x))))
    have heq_tr : LogConcaveEntropy278.Affine.transform hR.toLinearEquiv 0
        (fun x : Vec m => isoCubeDensity m x * (Real.sqrt (m : ℝ) * (2 * Real.sqrt 3 -
          (Finset.univ.sup' hne x - Finset.univ.inf' hne x)))) =
        fun z : Vec m => X z * (Real.sqrt (m : ℝ) * (2 * Real.sqrt 3 -
          (Finset.univ.sup' hne (R.transpose.mulVec z) - Finset.univ.inf' hne (R.transpose.mulVec z)))) := by
      funext z
      simp only [LogConcaveEntropy278.Affine.transform, sub_zero,
        ← LogConcaveEntropy278.Affine.mat_det, hR.mat_toLinearEquiv, hR.abs_det, div_one]
      rfl
    rw [← heq_tr, htr]
    exact chord_length_expectation d
  -- Large-noise bound: `(1/2) * log (m * v) - C_diag ≤ diffEntropy Y - diffEntropy X`
  have hlarge_block : (1 / 2 : ℝ) * Real.log ((m : ℝ) * v) - C_diag ≤
      diffEntropy Y - diffEntropy X := by
    let g_lb : Vec d → ℝ := fun y =>
      p y * ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) - Real.log μ_ℓ + 1) -
      (p y * ℓ y) / μ_ℓ
    have hg_lb_int : Integrable g_lb volume :=
      (hp_law.integrable.mul_const _).sub (hpℓ_int.div_const μ_ℓ)
    have hg_lb_le : ∀ y : Vec d, g_lb y ≤ Δ y := fun y => by
      rcases (hℓ_nn y).eq_or_lt with hℓ0 | hℓpos
      · have h0 : ℓ y = 0 := hℓ0.symm
        rw [(hΔ_eval y).1 h0]
        simp [g_lb, p, h0]
      · rw [(hΔ_eval y).2 hℓpos]
        have h1 := (conv1D_law_and_bounds hℓpos hv).2.2.1
        have hlog_tan : Real.log (ℓ y) - Real.log μ_ℓ ≤ ℓ y / μ_ℓ - 1 := by
          rw [← Real.log_div hℓpos.ne' hμ_pos.ne']
          exact Real.log_le_sub_one_of_pos (div_pos hℓpos hμ_pos)
        have hpt : (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) - Real.log μ_ℓ + 1 - ℓ y / μ_ℓ ≤
            LogConcaveEntropy278.entropy volume (conv1D (ℓ y) v) - Real.log (ℓ y) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hpt (hp_law.nonneg y)
        dsimp [g_lb]
        have hring : p y * ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) - Real.log μ_ℓ + 1) -
            p y * ℓ y / μ_ℓ =
            p y * ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) - Real.log μ_ℓ + 1 - ℓ y / μ_ℓ) := by
          ring
        linarith
    have hint_lb := integral_mono hg_lb_int hΔ_int hg_lb_le
    rw [hΔ_eq_gain] at hint_lb
    have hg_lb_val : (∫ y : Vec d, g_lb y) =
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) - Real.log μ_ℓ := by
      dsimp [g_lb]
      rw [integral_sub (hp_law.integrable.mul_const _) (hpℓ_int.div_const μ_ℓ),
        integral_mul_const, hp_law.mass, one_mul, integral_div, hpℓ_eq, div_self hμ_pos.ne']
      ring
    rw [hg_lb_val] at hint_lb
    have hlog_μ : Real.log μ_ℓ ≤ Real.log (4 * Real.sqrt 3) - (1 / 2 : ℝ) * Real.log (m : ℝ) := by
      calc Real.log μ_ℓ ≤ Real.log (4 * Real.sqrt 3 / Real.sqrt (m : ℝ)) :=
            Real.log_le_log hμ_pos hμ_le
        _ = Real.log (4 * Real.sqrt 3) - Real.log (Real.sqrt (m : ℝ)) :=
            Real.log_div (by positivity) (Real.sqrt_pos.mpr hm_pos).ne'
        _ = Real.log (4 * Real.sqrt 3) - (1 / 2 : ℝ) * Real.log (m : ℝ) := by
            rw [Real.log_sqrt hm_pos.le]; ring
    have hlog_split : (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) =
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + (1 / 2 : ℝ) * Real.log v := by
      rw [Real.log_mul (by positivity) hv.ne']; ring
    have hlog_mv : (1 / 2 : ℝ) * Real.log ((m : ℝ) * v) =
        (1 / 2 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log v := by
      rw [Real.log_mul hm_pos.ne' hv.ne']; ring
    have hC_ge : Real.log (4 * Real.sqrt 3) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) ≤ C_diag :=
      le_max_right _ _
    linarith
  -- Small-noise bound via Markov on `A = {y | ℓ y ≤ 2 * μ_ℓ}`:
  have hsmall_block : (c_oneD / 2) * min 1 (Real.sqrt ((m : ℝ) * v) / (4 * Real.sqrt 3)) ≤
      diffEntropy Y - diffEntropy X := by
    let A : Set (Vec d) := {y | ℓ y ≤ 2 * μ_ℓ}
    have hA_meas : MeasurableSet A := measurableSet_le hℓ_meas measurable_const
    have hAc_bound : (∫ y in Aᶜ, p y) ≤ 1 / 2 := by
      have h1 : 2 * μ_ℓ * (∫ y in Aᶜ, p y) ≤ ∫ y in Aᶜ, p y * ℓ y := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hp_law.integrable.const_mul _).integrableOn
          hpℓ_int.integrableOn hA_meas.compl fun y hy => ?_
        have hgt : 2 * μ_ℓ < ℓ y := not_le.mp hy
        nlinarith [hp_law.nonneg y]
      have h2 : (∫ y in Aᶜ, p y * ℓ y) ≤ μ_ℓ := by
        rw [← hpℓ_eq]
        exact setIntegral_le_integral hpℓ_int (.of_forall fun y => mul_nonneg (hp_law.nonneg y) (hℓ_nn y))
      nlinarith [hμ_pos]
    have hA_mass : 1 / 2 ≤ ∫ y in A, p y := by
      have hsum := integral_add_compl hA_meas hp_law.integrable
      rw [hp_law.mass] at hsum
      linarith
    let κ : ℝ := c_oneD * min 1 (Real.sqrt ((m : ℝ) * v) / (4 * Real.sqrt 3))
    have hκ_nn : 0 ≤ κ := mul_nonneg c_oneD_pos.le (le_min zero_le_one (by positivity))
    have hind_int : Integrable (A.indicator fun y => p y * κ) volume :=
      (hp_law.integrable.mul_const κ).integrableOn.integrable_indicator hA_meas
    have hind_le : ∀ y : Vec d, A.indicator (fun y => p y * κ) y ≤ Δ y := fun y => by
      rcases (hℓ_nn y).eq_or_lt with hℓ0 | hℓpos
      · have h0 : ℓ y = 0 := hℓ0.symm
        rw [(hΔ_eval y).1 h0]
        by_cases hy : y ∈ A <;> simp [hy, p, h0]
      · rw [(hΔ_eval y).2 hℓpos]
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy]
          have hℓ_le8 : ℓ y ≤ 8 * Real.sqrt 3 / Real.sqrt (m : ℝ) := by
            have hy' : ℓ y ≤ 2 * μ_ℓ := hy
            have h2μ : 2 * (4 * Real.sqrt 3 / Real.sqrt (m : ℝ)) = 8 * Real.sqrt 3 / Real.sqrt (m : ℝ) := by ring
            linarith [hμ_le]
          have hratio : Real.sqrt ((m : ℝ) * v) / (4 * Real.sqrt 3) ≤ 2 * Real.sqrt v / ℓ y := by
            rw [Real.sqrt_mul hm_pos.le, div_le_div_iff₀ (by positivity) hℓpos]
            have h1 := mul_le_mul_of_nonneg_left hℓ_le8 (Real.sqrt_pos.mpr hm_pos).le
            have h2 : Real.sqrt (m : ℝ) * (8 * Real.sqrt 3 / Real.sqrt (m : ℝ)) = 8 * Real.sqrt 3 :=
              mul_div_cancel₀ _ (Real.sqrt_pos.mpr hm_pos).ne'
            rw [h2] at h1
            nlinarith [Real.sqrt_nonneg v]
          have hmin : min 1 (Real.sqrt ((m : ℝ) * v) / (4 * Real.sqrt 3)) ≤
              min 1 (2 * Real.sqrt v / ℓ y) := min_le_min_left 1 hratio
          have h1d := (conv1D_law_and_bounds hℓpos hv).2.2.2
          have hle_pt : κ ≤ LogConcaveEntropy278.entropy volume (conv1D (ℓ y) v) - Real.log (ℓ y) :=
            (mul_le_mul_of_nonneg_left hmin c_oneD_pos.le).trans h1d
          exact mul_le_mul_of_nonneg_left hle_pt (hp_law.nonneg y)
        · rw [Set.indicator_of_notMem hy]
          exact mul_nonneg (hp_law.nonneg y) (conv1D_law_and_bounds hℓpos hv).2.1
    have hmono := integral_mono hind_int hΔ_int hind_le
    rw [hΔ_eq_gain, integral_indicator hA_meas, integral_mul_const] at hmono
    have hhalf : (1 / 2 : ℝ) * κ ≤ (∫ y in A, p y) * κ := mul_le_mul_of_nonneg_right hA_mass hκ_nn
    have hring : (1 / 2 : ℝ) * κ = (c_oneD / 2) * min 1 (Real.sqrt ((m : ℝ) * v) / (4 * Real.sqrt 3)) := by
      dsimp [κ]; ring
    linarith
  have hlog_sqrt : Real.log (Real.sqrt ((m : ℝ) * v)) = (1 / 2 : ℝ) * Real.log ((m : ℝ) * v) := by
    rw [Real.log_sqrt (by positivity)]; ring
  refine ⟨hlarge_block, combine_large_small_diag (Real.sqrt_pos.mpr (by positivity)) ?_ hsmall_block⟩
  rwa [hlog_sqrt]

private theorem one_diag_block_bound {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : 0 < v) :
    ∃ R : Matrix (Fin m) (Fin m) ℝ, IsOrthogonalMatrix R ∧
      let X := rotateDensity R (isoCubeDensity m)
      let D := Matrix.diagonal (Pi.single (⟨0, by omega⟩ : Fin m) v)
      (1 / 2 : ℝ) * Real.log ((m : ℝ) * v) - C_diag ≤
        diffEntropy (convolveNoise (gaussLaw D) X) - diffEntropy X ∧
      c_diag * Real.log (1 + Real.sqrt ((m : ℝ) * v)) ≤
        diffEntropy (convolveNoise (gaussLaw D) X) - diffEntropy X := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = 1 + d := ⟨m - 1, by omega⟩
  exact one_diag_block_bound_succ d hv

/-! ## Section 5: Coordinate Allocation, Lower Bound, and Theorem 7.1 -/

private def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if σ j = i then (1 : ℝ) else 0

private theorem permMatrix_isOrthogonal {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsOrthogonalMatrix (permMatrix σ) := by
  ext i j
  simp only [permMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : σ j ≠ σ i := fun h => hij (σ.injective h).symm
      simp [hij, hne]
  · intro k _ hki
    have : σ i ≠ k := hki.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ (σ i)) h

private theorem permMatrix_conj_diagonal {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :
    permMatrix σ * Matrix.diagonal (d ∘ σ) * (permMatrix σ).transpose = Matrix.diagonal d := by
  ext i k
  simp only [permMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Function.comp_apply]
  have hinner : ∀ l : Fin n,
      (∑ j : Fin n, (if σ j = i then (1 : ℝ) else 0) * if j = l then d (σ j) else 0) =
      if σ l = i then d (σ l) else 0 := fun l => by
    rw [Finset.sum_eq_single l]
    · by_cases h : σ l = i <;> simp [h]
    · intro j _ hjl; simp [hjl]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  simp_rw [hinner]
  rw [Finset.sum_eq_single (σ.symm i)]
  · by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  · intro l _ hl
    have hne : σ l ≠ i := fun h => hl (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ (σ.symm i)) h

private def blockDiagOrth {a b : ℕ} (R₁ : Matrix (Fin a) (Fin a) ℝ)
    (R₂ : Matrix (Fin b) (Fin b) ℝ) : Matrix (Fin (a + b)) (Fin (a + b)) ℝ :=
  (Matrix.fromBlocks R₁ 0 0 R₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem blockDiagOrth_isOrthogonal {a b : ℕ}
    {R₁ : Matrix (Fin a) (Fin a) ℝ} (hR₁ : IsOrthogonalMatrix R₁)
    {R₂ : Matrix (Fin b) (Fin b) ℝ} (hR₂ : IsOrthogonalMatrix R₂) :
    IsOrthogonalMatrix (blockDiagOrth R₁ R₂) := by
  rw [IsOrthogonalMatrix]
  dsimp [blockDiagOrth]
  have hsub_mul :
      (Matrix.fromBlocks R₁ 0 0 R₂).transpose.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (Matrix.fromBlocks R₁ 0 0 R₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      ((Matrix.fromBlocks R₁ 0 0 R₂).transpose * Matrix.fromBlocks R₁ 0 0 R₂).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm :=
    (Matrix.submatrix_mul_equiv (Matrix.fromBlocks R₁ 0 0 R₂).transpose
      (Matrix.fromBlocks R₁ 0 0 R₂) finSumFinEquiv.symm finSumFinEquiv.symm finSumFinEquiv.symm)
  rw [Matrix.transpose_submatrix, hsub_mul]
  have hmul : (Matrix.fromBlocks R₁ 0 0 R₂).transpose * Matrix.fromBlocks R₁ 0 0 R₂ = 1 := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [show R₁.transpose * R₁ = 1 from hR₁, show R₂.transpose * R₂ = 1 from hR₂,
      Matrix.fromBlocks_one]
  rw [hmul]
  ext i j
  simp [Matrix.one_apply]

private theorem rotateDensity_blockDiagOrth_isoCube {a b : ℕ}
    (R₁ : Matrix (Fin a) (Fin a) ℝ) (R₂ : Matrix (Fin b) (Fin b) ℝ) (x : Vec (a + b)) :
    rotateDensity (blockDiagOrth R₁ R₂) (isoCubeDensity (a + b)) x =
      rotateDensity R₁ (isoCubeDensity a) (coordSplit a b x).1 *
      rotateDensity R₂ (isoCubeDensity b) (coordSplit a b x).2 := by
  dsimp [rotateDensity]
  rw [isoCubeDensity_split a b]
  have h1 : (coordSplit a b ((blockDiagOrth R₁ R₂).transpose.mulVec x)).1 =
      R₁.transpose.mulVec (coordSplit a b x).1 := by
    funext i
    change ∑ k : Fin (a + b), blockDiagOrth R₁ R₂ k (finSumFinEquiv (Sum.inl i)) * x k =
      ∑ j : Fin a, R₁ j i * x (finSumFinEquiv (Sum.inl j))
    rw [← Equiv.sum_comp (finSumFinEquiv (m := a) (n := b))]
    rw [Fintype.sum_sum_type]
    have hzero : (∑ j : Fin b,
        blockDiagOrth R₁ R₂ (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inl i)) *
        x (finSumFinEquiv (Sum.inr j))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [blockDiagOrth]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [blockDiagOrth]
  have h2 : (coordSplit a b ((blockDiagOrth R₁ R₂).transpose.mulVec x)).2 =
      R₂.transpose.mulVec (coordSplit a b x).2 := by
    funext i
    change ∑ k : Fin (a + b), blockDiagOrth R₁ R₂ k (finSumFinEquiv (Sum.inr i)) * x k =
      ∑ j : Fin b, R₂ j i * x (finSumFinEquiv (Sum.inr j))
    rw [← Equiv.sum_comp (finSumFinEquiv (m := a) (n := b))]
    rw [Fintype.sum_sum_type]
    have hzero : (∑ j : Fin a,
        blockDiagOrth R₁ R₂ (finSumFinEquiv (Sum.inl j)) (finSumFinEquiv (Sum.inr i)) *
        x (finSumFinEquiv (Sum.inl j))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [blockDiagOrth]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [blockDiagOrth]
  rw [h1, h2]

private theorem take_sum_lt_sum {ms : List ℕ} (hms : ∀ m ∈ ms, 1 ≤ m) {j : ℕ} (hj : j < ms.length) :
    (ms.take j).sum < ms.sum := by
  induction ms generalizing j with
  | nil => simp at hj
  | cons m rest ih =>
    cases j with
    | zero =>
      have hm1 : 1 ≤ m := hms m (by simp)
      simp; omega
    | succ j' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      have hsub := ih (fun x hx => hms x (by simp [hx])) hj
      simp only [List.take_succ_cons, List.sum_cons]
      omega

private theorem block_list_lower_bound
    (B : ℕ → ℝ → ℝ)
    (hB : ∀ {m : ℕ} (hm : 1 ≤ m) {v : ℝ}, 0 < v →
      ∃ R : Matrix (Fin m) (Fin m) ℝ, IsOrthogonalMatrix R ∧
        let X := rotateDensity R (isoCubeDensity m)
        let D := Matrix.diagonal (Pi.single (M := fun _ : Fin m => ℝ) (⟨0, by omega⟩ : Fin m) v)
        B m v ≤ diffEntropy (convolveNoise (gaussLaw D) X) - diffEntropy X) :
    ∀ (ms : List ℕ) (n : ℕ) (d : Fin n → ℝ),
      (∀ i, 0 ≤ d i) →
      (hms : ∀ m ∈ ms, 1 ≤ m) →
      (hsum : ms.sum ≤ n) →
      (∀ (j : Fin ms.length),
        0 < d ⟨(ms.take j.val).sum, (take_sum_lt_sum hms j.isLt).trans_le hsum⟩) →
      ∃ R : Matrix (Fin n) (Fin n) ℝ, IsOrthogonalMatrix R ∧
        let X := rotateDensity R (isoCubeDensity n)
        (∑ j : Fin ms.length,
          B ms[j] (d ⟨(ms.take j.val).sum, (take_sum_lt_sum hms j.isLt).trans_le hsum⟩)) ≤
          diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal d)) X) - diffEntropy X := by
  intro ms
  induction ms with
  | nil =>
    intro n d hd _ _ _
    refine ⟨1, by simp [IsOrthogonalMatrix], ?_⟩
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    have hX : LogConcaveDensity (rotateDensity (1 : Matrix (Fin n) (Fin n) ℝ) (isoCubeDensity n)) :=
      (by simp [IsOrthogonalMatrix] : IsOrthogonalMatrix (1 : Matrix (Fin n) (Fin n) ℝ)).rotateDensity_logConcave
        (isoCubeDensity_logConcave n)
    exact entropy_gain_gaussLaw_nonneg hX (Matrix.PosSemidef.diagonal hd)
  | cons m rest ih =>
    intro n d hd hms hsum hpos
    have hm1 : 1 ≤ m := hms m (by simp)
    have hrest_ms : ∀ x ∈ rest, 1 ≤ x := fun x hx => hms x (by simp [hx])
    have hsum' : m + rest.sum ≤ n := by simpa using hsum
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = m + r := ⟨n - m, by omega⟩
    have hr_sum : rest.sum ≤ r := by omega
    let d₁ : Fin m → ℝ := fun i => d (Fin.castAdd r i)
    let d₂ : Fin r → ℝ := fun j => d (Fin.natAdd m j)
    have hd₁ : ∀ i, 0 ≤ d₁ i := fun i => hd _
    have hd₂ : ∀ j, 0 ≤ d₂ j := fun j => hd _
    have hd_app : d = Fin.append d₁ d₂ := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp [d₁]
      · simp [d₂]
    -- First block `m` with variance `d₁ 0 > 0`:
    have hd1_0_pos : 0 < d₁ ⟨0, by omega⟩ := by
      have h0 := hpos ⟨0, by simp⟩
      simpa [d₁] using h0
    obtain ⟨R₁, hR₁, hB₁⟩ := hB hm1 hd1_0_pos
    have hR₁_full : B m (d₁ ⟨0, by omega⟩) ≤
        diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal d₁))
          (rotateDensity R₁ (isoCubeDensity m))) -
        diffEntropy (rotateDensity R₁ (isoCubeDensity m)) := by
      let d₁_head : Fin m → ℝ := Pi.single (M := fun _ : Fin m => ℝ) ⟨0, by omega⟩ (d₁ ⟨0, by omega⟩)
      let d₁_tail : Fin m → ℝ := fun i => if i = ⟨0, by omega⟩ then 0 else d₁ i
      have hd1_split : Matrix.diagonal d₁ = Matrix.diagonal d₁_head + Matrix.diagonal d₁_tail := by
        rw [Matrix.diagonal_add]
        congr 1; funext i
        dsimp [d₁_head, d₁_tail]
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi; simp
        · simp [hi]
      have hhead_psd : (Matrix.diagonal d₁_head).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i => by
          dsimp [d₁_head]
          by_cases hi : i = ⟨0, by omega⟩
          · subst hi; simp [hd1_0_pos.le]
          · simp [Pi.single_eq_of_ne hi]
      have htail_psd : (Matrix.diagonal d₁_tail).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i => by
          dsimp [d₁_tail]; split_ifs
          · exact le_rfl
          · exact hd₁ i
      have hmono := entropy_gain_gaussLaw_mono
        (hR₁.rotateDensity_logConcave (isoCubeDensity_logConcave m)) hhead_psd htail_psd
      rw [← hd1_split] at hmono
      linarith
    -- Remaining blocks `rest` on `Fin r`:
    have hpos_rest : ∀ j : Fin rest.length,
        0 < d₂ ⟨(rest.take j.val).sum, (take_sum_lt_sum hrest_ms j.isLt).trans_le hr_sum⟩ := fun j => by
      have hj := hpos ⟨j.val + 1, by simp⟩
      have heq_idx : Fin.natAdd m
          ⟨(rest.take j.val).sum, (take_sum_lt_sum hrest_ms j.isLt).trans_le hr_sum⟩ =
          ⟨((m :: rest).take (j.val + 1)).sum,
            (take_sum_lt_sum hms (show j.val + 1 < (m :: rest).length by simp)).trans_le hsum⟩ := by
        ext; simp [List.take_succ_cons]
      simpa only [d₂, heq_idx] using hj
    obtain ⟨R₂, hR₂, hB₂⟩ := ih r d₂ hd₂ hrest_ms hr_sum hpos_rest
    -- Combine via `blockDiagOrth R₁ R₂`:
    refine ⟨blockDiagOrth R₁ R₂, blockDiagOrth_isOrthogonal hR₁ hR₂, ?_⟩
    have hrot_eq : rotateDensity (blockDiagOrth R₁ R₂) (isoCubeDensity (m + r)) =
        fun x => rotateDensity R₁ (isoCubeDensity m) (coordSplit m r x).1 *
                 rotateDensity R₂ (isoCubeDensity r) (coordSplit m r x).2 :=
      funext (rotateDensity_blockDiagOrth_isoCube R₁ R₂)
    have hgain_split :
        diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal d))
          (rotateDensity (blockDiagOrth R₁ R₂) (isoCubeDensity (m + r)))) -
        diffEntropy (rotateDensity (blockDiagOrth R₁ R₂) (isoCubeDensity (m + r))) =
        (diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal d₁))
          (rotateDensity R₁ (isoCubeDensity m))) -
          diffEntropy (rotateDensity R₁ (isoCubeDensity m))) +
        (diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal d₂))
          (rotateDensity R₂ (isoCubeDensity r))) -
          diffEntropy (rotateDensity R₂ (isoCubeDensity r))) := by
      rw [hd_app, hrot_eq]
      exact diffEntropy_convolve_diagonal_split hd₁ hd₂
        (hR₁.rotateDensity_logConcave (isoCubeDensity_logConcave m))
        (hR₂.rotateDensity_logConcave (isoCubeDensity_logConcave r))
    dsimp only
    rw [hgain_split]
    have hsum_split :
        (∑ j : Fin (m :: rest).length,
          B (m :: rest)[j] (d ⟨((m :: rest).take j.val).sum,
            (take_sum_lt_sum hms j.isLt).trans_le hsum⟩)) =
        B m (d₁ ⟨0, by omega⟩) +
        ∑ j : Fin rest.length,
          B rest[j] (d₂ ⟨(rest.take j.val).sum, (take_sum_lt_sum hrest_ms j.isLt).trans_le hr_sum⟩) := by
      let f_s : Fin (rest.length + 1) → ℝ := fun j =>
        B (m :: rest)[j.val] (d ⟨((m :: rest).take j.val).sum,
          (take_sum_lt_sum hms j.isLt).trans_le hsum⟩)
      change (∑ j : Fin (rest.length + 1), f_s j) = _
      rw [Fin.sum_univ_succ]
      congr 1
    rw [hsum_split]
    linarith

private theorem exists_perm_at_positions {n k : ℕ}
    (p idx : Fin k → Fin n) (hp : Function.Injective p) (hidx : Function.Injective idx) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin k, σ (p j) = idx j := by
  classical
  let S : Set (Fin n) := Set.range p
  let T : Set (Fin n) := Set.range idx
  let eST : S ≃ T := (Equiv.ofInjective p hp).symm.trans (Equiv.ofInjective idx hidx)
  have hcardS : Fintype.card S = k := by
    rw [Fintype.card_congr (Equiv.ofInjective p hp).symm, Fintype.card_fin]
  have hcardT : Fintype.card T = k := by
    rw [Fintype.card_congr (Equiv.ofInjective idx hidx).symm, Fintype.card_fin]
  have hcardC : Fintype.card (Sᶜ : Set (Fin n)) = Fintype.card (Tᶜ : Set (Fin n)) := by
    have h1 := Fintype.card_congr (Equiv.Set.sumCompl S)
    have h2 := Fintype.card_congr (Equiv.Set.sumCompl T)
    rw [Fintype.card_sum] at h1 h2
    omega
  let eComp : (Sᶜ : Set (Fin n)) ≃ (Tᶜ : Set (Fin n)) := Fintype.equivOfCardEq hcardC
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl S).symm.trans ((Equiv.sumCongr eST eComp).trans (Equiv.Set.sumCompl T))
  refine ⟨σ, fun j => ?_⟩
  have hmem : p j ∈ S := ⟨j, rfl⟩
  have h1 : (Equiv.Set.sumCompl S).symm (p j) = Sum.inl ⟨p j, hmem⟩ := by
    apply (Equiv.Set.sumCompl S).injective
    simp
  change (Equiv.Set.sumCompl T) ((Equiv.sumCongr eST eComp) ((Equiv.Set.sumCompl S).symm (p j))) = idx j
  rw [h1]
  have h2 : (Equiv.ofInjective p hp).symm ⟨p j, hmem⟩ = j := by
    apply (Equiv.ofInjective p hp).injective
    simp
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl, eST,
    Equiv.trans_apply, h2]
  rfl

private theorem spectral_blocks_lower_bound
    (B : ℕ → ℝ → ℝ)
    (hB : ∀ {m : ℕ} (hm : 1 ≤ m) {v : ℝ}, 0 < v →
      ∃ R : Matrix (Fin m) (Fin m) ℝ, IsOrthogonalMatrix R ∧
        let X := rotateDensity R (isoCubeDensity m)
        let D := Matrix.diagonal (Pi.single (M := fun _ : Fin m => ℝ) (⟨0, by omega⟩ : Fin m) v)
        B m v ≤ diffEntropy (convolveNoise (gaussLaw D) X) - diffEntropy X)
    {n k : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosSemidef)
    (idx : Fin k → Fin n) (hidx : Function.Injective idx)
    (sz : Fin k → ℕ) (hsz_pos : ∀ j, 1 ≤ sz j) (hsz_sum : (∑ j : Fin k, sz j) ≤ n)
    (hev_pos : ∀ j : Fin k, 0 < hΓ.isHermitian.eigenvalues (idx j)) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsOrthogonalMatrix Q ∧
      let X := rotateDensity Q (isoCubeDensity n)
      (∑ j : Fin k, B (sz j) (hΓ.isHermitian.eigenvalues (idx j))) ≤
        diffEntropy (convolveNoise (gaussLaw Γ) X) - diffEntropy X := by
  obtain ⟨hU, hdecomp⟩ := spectral_decomp_real hΓ
  set U : Matrix (Fin n) (Fin n) ℝ := (hΓ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set ev := hΓ.isHermitian.eigenvalues
  let ms : List ℕ := List.ofFn sz
  have hms_len : ms.length = k := List.length_ofFn
  have hms_pos : ∀ m ∈ ms, 1 ≤ m := by
    intro m hm; rw [List.mem_ofFn] at hm; obtain ⟨j, rfl⟩ := hm; exact hsz_pos j
  have hms_sum : ms.sum ≤ n := by
    rw [List.sum_ofFn]; exact hsz_sum
  -- Block start positions `p : Fin k → Fin n` are strictly increasing (hence injective):
  let p : Fin k → Fin n := fun j =>
    ⟨(ms.take j.val).sum, (take_sum_lt_sum hms_pos (by omega)).trans_le hms_sum⟩
  have hp_strict : StrictMono p := fun a b hab => by
    change (ms.take a.val).sum < (ms.take b.val).sum
    have hsplit : ms.take b.val = ms.take a.val ++ (ms.drop a.val).take (b.val - a.val) := by
      rw [← List.take_add, Nat.add_sub_cancel' hab.le]
    rw [hsplit, List.sum_append]
    have hdrop_ne : ((ms.drop a.val).take (b.val - a.val)) ≠ [] := by
      intro h0
      have hlen := congrArg List.length h0
      simp only [List.length_take, List.length_drop, List.length_nil, hms_len] at hlen
      omega
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hdrop_ne
    have hx_mem : x ∈ ms := by
      have : x ∈ (ms.drop a.val).take (b.val - a.val) := by rw [hx]; simp
      exact List.mem_of_mem_drop (List.mem_of_mem_take this)
    have hx1 : 1 ≤ x := hms_pos x hx_mem
    rw [hx, List.sum_cons]; omega
  obtain ⟨σ, hσ⟩ := exists_perm_at_positions p idx hp_strict.injective hidx
  have hpos_ms : ∀ j : Fin ms.length,
      0 < (ev ∘ σ) ⟨(ms.take j.val).sum, (take_sum_lt_sum hms_pos j.isLt).trans_le hms_sum⟩ := fun j => by
    let j' : Fin k := ⟨j.val, by omega⟩
    have hp_eq : p j' = ⟨(ms.take j.val).sum, (take_sum_lt_sum hms_pos j.isLt).trans_le hms_sum⟩ := rfl
    rw [← hp_eq, Function.comp_apply, hσ j']
    exact hev_pos j'
  obtain ⟨R, hR, hgainR⟩ := block_list_lower_bound B hB ms n (ev ∘ σ)
    (fun i => hΓ.eigenvalues_nonneg (σ i)) hms_pos hms_sum hpos_ms
  let W : Matrix (Fin n) (Fin n) ℝ := U * permMatrix σ
  have hW : IsOrthogonalMatrix W := hU.mul (permMatrix_isOrthogonal σ)
  refine ⟨W * R, hW.mul hR, ?_⟩
  -- Relate `Γ = W * Matrix.diagonal (ev ∘ σ) * Wᵀ` and orthogonal invariance of entropy gain:
  have hΓ_W : Γ = W * Matrix.diagonal (ev ∘ σ) * W.transpose := by
    calc Γ = U * Matrix.diagonal ev * U.transpose := hdecomp
      _ = U * (permMatrix σ * Matrix.diagonal (ev ∘ σ) * (permMatrix σ).transpose) * U.transpose := by
          rw [permMatrix_conj_diagonal σ ev]
      _ = W * Matrix.diagonal (ev ∘ σ) * W.transpose := by
          simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
  have hrot_comp : rotateDensity (W * R) (isoCubeDensity n) =
      rotateDensity W (rotateDensity R (isoCubeDensity n)) := by
    funext y
    simp only [rotateDensity, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  have hX_R_lc : LogConcaveDensity (rotateDensity R (isoCubeDensity n)) :=
    hR.rotateDensity_logConcave (isoCubeDensity_logConcave n)
  have hconv_W : convolveNoise (gaussLaw Γ) (rotateDensity (W * R) (isoCubeDensity n)) =
      rotateDensity W (convolveNoise (gaussLaw (Matrix.diagonal (ev ∘ σ)))
        (rotateDensity R (isoCubeDensity n))) := by
    have hdiag_psd : (Matrix.diagonal (ev ∘ σ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => hΓ.eigenvalues_nonneg (σ i)
    rw [hΓ_W, gaussLaw_conj_orth hdiag_psd, hrot_comp]
    exact convolveNoise_map_orth hW hX_R_lc.upper.measurable
  have hlaw_conv : LogConcaveEntropy278.Law volume
      (convolveNoise (gaussLaw (Matrix.diagonal (ev ∘ σ)))
        (rotateDensity R (isoCubeDensity n))) := by
    have : IsProbabilityMeasure (gaussLaw (Matrix.diagonal (ev ∘ σ))) := gaussLaw_isProbability _
    obtain ⟨_, _, hM⟩ := hX_R_lc.mode
    exact LogConcaveEntropy278.law_noiseOutput _ hX_R_lc.law hM hX_R_lc.moments
      (gaussLaw_integrable_sq (Matrix.PosSemidef.diagonal fun i => hΓ.eigenvalues_nonneg (σ i)))
  have hent_conv :
      diffEntropy (convolveNoise (gaussLaw Γ) (rotateDensity (W * R) (isoCubeDensity n))) =
      diffEntropy (convolveNoise (gaussLaw (Matrix.diagonal (ev ∘ σ)))
        (rotateDensity R (isoCubeDensity n))) := by
    rw [hconv_W, diffEntropy, hW.rotateDensity_eq_transform,
      LogConcaveEntropy278.Affine.entropy_transform hW.toLinearEquiv 0 hlaw_conv,
      ← LogConcaveEntropy278.Affine.mat_det, hW.mat_toLinearEquiv, hW.abs_det, Real.log_one, add_zero]
    rfl
  have hent_X : diffEntropy (rotateDensity (W * R) (isoCubeDensity n)) =
      diffEntropy (rotateDensity R (isoCubeDensity n)) := by
    rw [hrot_comp, hW.rotateDensity_diffEntropy hX_R_lc]
  dsimp only
  rw [hent_conv, hent_X]
  -- Match the sum over `Fin k` with the sum over `Fin ms.length`:
  have hsum_eq : (∑ j : Fin k, B (sz j) (ev (idx j))) =
      ∑ j : Fin ms.length,
        B ms[j] ((ev ∘ σ) ⟨(ms.take j.val).sum, (take_sum_lt_sum hms_pos j.isLt).trans_le hms_sum⟩) := by
    let e_len : Fin k ≃ Fin ms.length := finCongr hms_len.symm
    rw [← Equiv.sum_comp e_len]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hms_get : ms[e_len j] = sz j := by simp [ms, e_len]
    have hp_get : (ev ∘ σ) ⟨(ms.take (e_len j).val).sum,
        (take_sum_lt_sum hms_pos (e_len j).isLt).trans_le hms_sum⟩ = ev (idx j) := by
      have hp_eq : p j = ⟨(ms.take (e_len j).val).sum,
          (take_sum_lt_sum hms_pos (e_len j).isLt).trans_le hms_sum⟩ := rfl
      rw [← hp_eq, Function.comp_apply, hσ j]
    rw [hms_get, hp_get]
  rw [hsum_eq]
  exact hgainR

private theorem thm_7_1_lower_mult
    {n : ℕ} (hn : 1 ≤ n)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosSemidef) {s L : ℝ}
    (hspec : IsNoiseSpecParam Γ hΓ s L) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsOrthogonalMatrix Q ∧
      let X := rotateDensity Q (isoCubeDensity n)
      (c_diag / (2 * Real.sqrt 2)) * L ≤
        diffEntropy (convolveNoise (gaussLaw Γ) X) - diffEntropy X := by
  by_cases hΓ0 : Γ = 0
  · subst hΓ0
    simp only [IsNoiseSpecParam, ↓reduceIte] at hspec
    obtain ⟨rfl, rfl⟩ := hspec
    refine ⟨1, by simp [IsOrthogonalMatrix], ?_⟩
    rw [mul_zero]
    exact entropy_gain_gaussLaw_nonneg
      ((by simp [IsOrthogonalMatrix] : IsOrthogonalMatrix (1 : Matrix (Fin n) (Fin n) ℝ)).rotateDensity_logConcave
        (isoCubeDensity_logConcave n)) Matrix.PosSemidef.zero
  · simp only [IsNoiseSpecParam, hΓ0, ↓reduceIte] at hspec
    obtain ⟨hs_pos, hs_eq, hL_eq⟩ := hspec
    set ev := hΓ.isHermitian.eigenvalues
    have hev_nn : ∀ i, 0 ≤ ev i := hΓ.eigenvalues_nonneg
    let q : Fin n → ℝ := fun i => (n : ℝ) * ev i / s
    have hq_nn : ∀ i, 0 ≤ q i := fun i => by positivity [hev_nn i]
    -- Sort eigenvalues in decreasing order via `Tuple.sort (fun i => -ev i)`:
    let τ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -ev i)
    have hτ_anti : ∀ a b : Fin n, a ≤ b → ev (τ b) ≤ ev (τ a) := fun a b hab => by
      have h := Tuple.monotone_sort (fun i : Fin n => -ev i) hab
      simp only [Function.comp_apply, neg_le_neg_iff] at h
      exact h
    let half_n : ℕ := (n + 1) / 2
    let S_top : Finset (Fin n) := Finset.univ.filter fun j => j.val < half_n
    let S₁ : Finset (Fin n) := Finset.univ.filter fun j => j.val < half_n ∧ 0 < ev (τ j)
    -- Show `∑ j ∈ S₁, log (1 + q (τ j)) ≥ L`:
    have hret_sum : L ≤ ∑ j ∈ S₁, Real.log (1 + q (τ j)) := by
      have hlog_anti : ∀ a b : Fin n, a ≤ b →
          Real.log (1 + q (τ b)) ≤ Real.log (1 + q (τ a)) := fun a b hab => by
        refine Real.log_le_log (by linarith [hq_nn (τ b)]) ?_
        have hqle : q (τ b) ≤ q (τ a) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hτ_anti a b hab) (Nat.cast_nonneg n)) hs_pos.le
        linarith
      have htop_ge_bot : (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < half_n),
          Real.log (1 + q (τ j))) ≤ ∑ j ∈ S_top, Real.log (1 + q (τ j)) := by
        let f_map : Fin n → Fin n := fun j => ⟨j.val - half_n, by omega⟩
        have hcard_le : n - half_n ≤ half_n := by dsimp [half_n]; omega
        calc (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < half_n), Real.log (1 + q (τ j)))
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < half_n),
                Real.log (1 + q (τ (f_map j))) := by
              refine Finset.sum_le_sum fun j hj => hlog_anti (f_map j) j ?_
              change j.val - half_n ≤ j.val; omega
          _ = ∑ i ∈ (Finset.univ.filter (fun j : Fin n => ¬ j.val < half_n)).image f_map,
                Real.log (1 + q (τ i)) := by
              symm
              refine Finset.sum_image fun a ha b hb hab => ?_
              have ha' : half_n ≤ a.val := not_lt.mp (Finset.mem_filter.mp ha).2
              have hb' : half_n ≤ b.val := not_lt.mp (Finset.mem_filter.mp hb).2
              have hval := congrArg Fin.val hab
              dsimp [f_map] at hval
              ext; omega
          _ ≤ ∑ i ∈ S_top, Real.log (1 + q (τ i)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ =>
                Real.log_nonneg (by linarith [hq_nn (τ i)]))
              intro i hi
              rw [Finset.mem_image] at hi
              obtain ⟨j, hj, rfl⟩ := hi
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              dsimp [f_map]; omega
      have htotal : (∑ j : Fin n, Real.log (1 + q (τ j))) = 2 * L := by
        rw [Equiv.sum_comp τ (fun i => Real.log (1 + q i)), hL_eq]; ring
      have hsplit : (∑ j ∈ S_top, Real.log (1 + q (τ j))) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < half_n), Real.log (1 + q (τ j))) =
          2 * L := by
        rw [← htotal]
        exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < half_n)
          (fun j => Real.log (1 + q (τ j)))
      have hS₁_eq : (∑ j ∈ S₁, Real.log (1 + q (τ j))) = ∑ j ∈ S_top, Real.log (1 + q (τ j)) := by
        refine Finset.sum_subset (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩) ?_
        intro j hj hnot
        have hj1 : j.val < half_n := (Finset.mem_filter.mp hj).2
        have hj2 : ¬ 0 < ev (τ j) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, h⟩)
        have hev0 : ev (τ j) = 0 := le_antisymm (not_lt.mp hj2) (hev_nn (τ j))
        simp [q, hev0]
      linarith
    -- Define indices `idx` and block sizes `sz` for `j ∈ S₁`:
    let eS := S₁.equivFin
    let k := S₁.card
    let idx : Fin k → Fin n := fun t => τ (eS.symm t).1
    have hidx_inj : Function.Injective idx := fun a b hab => by
      have h1 := τ.injective hab
      have h2 : (eS.symm a : S₁) = eS.symm b := Subtype.ext h1
      exact eS.symm.injective h2
    have hev_pos : ∀ t : Fin k, 0 < ev (idx t) := fun t =>
      (Finset.mem_filter.mp (eS.symm t).2).2.2
    let m_real : Fin k → ℝ := fun t => ((n : ℝ) / s) * (q (idx t) / (1 + q (idx t)))
    have hm_real_pos : ∀ t : Fin k, 0 < m_real t := fun t => by
      have hqp : 0 < q (idx t) := by
        have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        exact div_pos (mul_pos hnp (hev_pos t)) hs_pos
      dsimp [m_real]; positivity
    let sz : Fin k → ℕ := fun t => Nat.ceil (m_real t / 2)
    have hsz_pos : ∀ t : Fin k, 1 ≤ sz t := fun t => by
      have h0 : (0 : ℝ) < m_real t / 2 := half_pos (hm_real_pos t)
      exact Nat.ceil_pos.mpr h0
    -- Check `∑ t, sz t ≤ n`:
    have hsz_sum : (∑ t : Fin k, sz t) ≤ n := by
      by_cases hk0 : k = 0
      · have : (∑ t : Fin k, sz t) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_; exact absurd t.isLt (by omega)
        omega
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have hcard_S₁ : k ≤ half_n := by
          have hsub : S₁ ⊆ S_top := fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
          have hcard_top : S_top.card = half_n := by
            have heq : S_top = Finset.univ.filter (fun j : Fin n => j.val < half_n) := rfl
            have hbi : S_top.card = (Finset.range half_n).card := by
              refine Finset.card_bij (fun j _ => j.val) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                (fun a _ b _ h => Fin.ext h) (fun m hm => ?_)
              have hm' : m < half_n := Finset.mem_range.mp hm
              have hmn : m < n := by dsimp [half_n] at hm'; omega
              exact ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
            rw [hbi, Finset.card_range]
          exact (Finset.card_le_card hsub).trans_eq hcard_top
        have hlt_real : ((∑ t : Fin k, sz t : ℕ) : ℝ) < (n : ℝ) / 2 + (half_n : ℝ) := by
          rw [Nat.cast_sum]
          have h1 : (∑ t : Fin k, (sz t : ℝ)) < ∑ t : Fin k, (m_real t / 2 + 1) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
              fun t _ => Nat.ceil_lt_add_one (half_pos (hm_real_pos t)).le
          have h2 : (∑ t : Fin k, m_real t) ≤ (n : ℝ) := by
            have heq_m : (∑ t : Fin k, m_real t) =
                ((n : ℝ) / s) * ∑ t : Fin k, q (idx t) / (1 + q (idx t)) := by
              rw [Finset.mul_sum]
            rw [heq_m]
            have hsum_q : (∑ t : Fin k, q (idx t) / (1 + q (idx t))) ≤ s := by
              rw [hs_eq]
              have hsub : (∑ t : Fin k, q (idx t) / (1 + q (idx t))) =
                  ∑ i ∈ Finset.univ.image idx, q i / (1 + q i) :=
                (Finset.sum_image (f := fun i => q i / (1 + q i)) (g := idx)
                  fun a _ b _ h => hidx_inj h).symm
              rw [hsub]
              exact Finset.sum_le_univ_sum_of_nonneg fun i =>
                div_nonneg (hq_nn i) (by linarith [hq_nn i])
            have hmul := mul_le_mul_of_nonneg_left hsum_q (by positivity : (0 : ℝ) ≤ (n : ℝ) / s)
            rwa [div_mul_cancel₀ _ hs_pos.ne'] at hmul
          have h3 : (∑ t : Fin k, (m_real t / 2 + 1)) = (∑ t : Fin k, m_real t) / 2 + (k : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hk_le : (k : ℝ) ≤ (half_n : ℝ) := by exact_mod_cast hcard_S₁
          linarith
        have hhalf_le : (n : ℝ) / 2 + (half_n : ℝ) ≤ (n : ℝ) + 1 / 2 := by
          have h2 : 2 * half_n ≤ n + 1 := by dsimp [half_n]; omega
          have h2r : (2 : ℝ) * (half_n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h2
          linarith
        have hlt_n1 : ((∑ t : Fin k, sz t : ℕ) : ℝ) < (n : ℝ) + 1 := by linarith
        have hlt_nat : (∑ t : Fin k, sz t) < n + 1 := by exact_mod_cast hlt_n1
        omega
    -- Apply `spectral_blocks_lower_bound` with `B m v := c_diag * log (1 + √(m * v))`:
    obtain ⟨Q, hQ, hgainQ⟩ := spectral_blocks_lower_bound
      (fun m v => c_diag * Real.log (1 + Real.sqrt ((m : ℝ) * v)))
      (fun {m'} hm' {v} hv => by
        obtain ⟨R, hR, _, h2⟩ := one_diag_block_bound hm' hv
        exact ⟨R, hR, h2⟩)
      hΓ idx hidx_inj sz hsz_pos hsz_sum hev_pos
    refine ⟨Q, hQ, ?_⟩
    -- Lower bound each term `log (1 + √(sz t * ev (idx t))) ≥ (1 / (2 * √2)) * log (1 + q (idx t))`:
    have hterm : ∀ t : Fin k,
        (1 / (2 * Real.sqrt 2)) * Real.log (1 + q (idx t)) ≤
          Real.log (1 + Real.sqrt ((sz t : ℝ) * ev (idx t))) := fun t => by
      have hsz_ge : m_real t / 2 ≤ (sz t : ℝ) := Nat.le_ceil _
      have hprod_ge : q (idx t) ^ 2 / (2 * (1 + q (idx t))) ≤ (sz t : ℝ) * ev (idx t) := by
        have h1 : (m_real t / 2) * ev (idx t) = q (idx t) ^ 2 / (2 * (1 + q (idx t))) := by
          dsimp [m_real, q]; field_simp [hs_pos.ne', (by linarith [hq_nn (idx t)] : 1 + q (idx t) ≠ 0)]
        rw [← h1]
        exact mul_le_mul_of_nonneg_right hsz_ge (hev_pos t).le
      have hsqrt_ge : (1 / Real.sqrt 2) * (Real.sqrt (1 + q (idx t)) - 1) ≤
          Real.sqrt ((sz t : ℝ) * ev (idx t)) := by
        have hq_ineq : Real.sqrt (1 + q (idx t)) - 1 ≤ q (idx t) / Real.sqrt (1 + q (idx t)) := by
          have hden : 0 < Real.sqrt (1 + q (idx t)) := Real.sqrt_pos.mpr (by linarith [hq_nn (idx t)])
          rw [le_div_iff₀ hden, sub_mul, Real.mul_self_sqrt (by linarith [hq_nn (idx t)]), one_mul]
          have h1le : (1 : ℝ) ≤ Real.sqrt (1 + q (idx t)) := by
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (1 + q (idx t)) := Real.sqrt_le_sqrt (by linarith [hq_nn (idx t)])
          linarith
        have hsqrt_id : Real.sqrt (q (idx t) ^ 2 / (2 * (1 + q (idx t)))) =
            (1 / Real.sqrt 2) * (q (idx t) / Real.sqrt (1 + q (idx t))) := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hq_nn (idx t)),
            Real.sqrt_mul (by norm_num)]
          ring
        calc (1 / Real.sqrt 2) * (Real.sqrt (1 + q (idx t)) - 1)
            ≤ (1 / Real.sqrt 2) * (q (idx t) / Real.sqrt (1 + q (idx t))) :=
              mul_le_mul_of_nonneg_left hq_ineq (by positivity)
          _ = Real.sqrt (q (idx t) ^ 2 / (2 * (1 + q (idx t)))) := hsqrt_id.symm
          _ ≤ Real.sqrt ((sz t : ℝ) * ev (idx t)) := Real.sqrt_le_sqrt hprod_ge
      -- Weighted AM-GM gives `(√(1 + q))^α ≤ (1 - α) * 1 + α * √(1 + q) ≤ 1 + √(sz t * ev (idx t))`:
      set α : ℝ := 1 / Real.sqrt 2
      have hα0 : 0 ≤ α := by positivity
      have hα1 : α ≤ 1 := by
        dsimp [α]; rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      have hcomb_le : (1 - α) * 1 + α * Real.sqrt (1 + q (idx t)) ≤
          1 + Real.sqrt ((sz t : ℝ) * ev (idx t)) := by
        have h1 : (1 - α) * 1 + α * Real.sqrt (1 + q (idx t)) =
            1 + α * (Real.sqrt (1 + q (idx t)) - 1) := by ring
        linarith
      have hamgm : (Real.sqrt (1 + q (idx t))) ^ α ≤ (1 - α) * 1 + α * Real.sqrt (1 + q (idx t)) := by
        have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hα1) hα0
          (zero_le_one (α := ℝ)) (Real.sqrt_nonneg (1 + q (idx t))) (by ring : (1 - α) + α = 1)
        simpa [Real.one_rpow] using h
      have hlog_step : α * Real.log (Real.sqrt (1 + q (idx t))) ≤
          Real.log (1 + Real.sqrt ((sz t : ℝ) * ev (idx t))) := by
        have hrpow_pos : 0 < (Real.sqrt (1 + q (idx t))) ^ α :=
          Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by linarith [hq_nn (idx t)])) α
        calc α * Real.log (Real.sqrt (1 + q (idx t)))
            = Real.log ((Real.sqrt (1 + q (idx t))) ^ α) :=
              (Real.log_rpow (Real.sqrt_pos.mpr (by linarith [hq_nn (idx t)])) α).symm
          _ ≤ Real.log (1 + Real.sqrt ((sz t : ℝ) * ev (idx t))) :=
              Real.log_le_log hrpow_pos (hamgm.trans hcomb_le)
      rw [Real.log_sqrt (by linarith [hq_nn (idx t)])] at hlog_step
      have hring : α * (Real.log (1 + q (idx t)) / 2) =
          (1 / (2 * Real.sqrt 2)) * Real.log (1 + q (idx t)) := by dsimp [α]; ring
      linarith
    have hsum_k : L ≤ ∑ t : Fin k, Real.log (1 + q (idx t)) := by
      have heq : (∑ t : Fin k, Real.log (1 + q (idx t))) = ∑ j ∈ S₁, Real.log (1 + q (τ j)) := by
        rw [← Finset.sum_attach S₁]
        exact Equiv.sum_comp eS.symm (fun j : S₁ => Real.log (1 + q (τ j.1)))
      rw [heq]; exact hret_sum
    have hchain : (c_diag / (2 * Real.sqrt 2)) * L ≤
        ∑ t : Fin k, c_diag * Real.log (1 + Real.sqrt ((sz t : ℝ) * ev (idx t))) := by
      calc (c_diag / (2 * Real.sqrt 2)) * L
          ≤ (c_diag / (2 * Real.sqrt 2)) * ∑ t : Fin k, Real.log (1 + q (idx t)) :=
            mul_le_mul_of_nonneg_left hsum_k (by have := c_diag_pos; positivity)
        _ = ∑ t : Fin k, c_diag * ((1 / (2 * Real.sqrt 2)) * Real.log (1 + q (idx t))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        _ ≤ ∑ t : Fin k, c_diag * Real.log (1 + Real.sqrt ((sz t : ℝ) * ev (idx t))) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hterm t) c_diag_pos.le
    exact hchain.trans hgainQ

private theorem thm_7_1_lower_add
    {n : ℕ} (hn : 1 ≤ n)
    {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosSemidef) {s L : ℝ}
    (hspec : IsNoiseSpecParam Γ hΓ s L) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsOrthogonalMatrix Q ∧
      let X := rotateDensity Q (isoCubeDensity n)
      L - (1 + Real.log 8 + 2 * C_diag) * s ≤
        diffEntropy (convolveNoise (gaussLaw Γ) X) - diffEntropy X := by
  by_cases hΓ0 : Γ = 0
  · subst hΓ0
    simp only [IsNoiseSpecParam, ↓reduceIte] at hspec
    obtain ⟨rfl, rfl⟩ := hspec
    refine ⟨1, by simp [IsOrthogonalMatrix], ?_⟩
    simp only [mul_zero, sub_zero]
    exact entropy_gain_gaussLaw_nonneg
      ((by simp [IsOrthogonalMatrix] : IsOrthogonalMatrix (1 : Matrix (Fin n) (Fin n) ℝ)).rotateDensity_logConcave
        (isoCubeDensity_logConcave n)) Matrix.PosSemidef.zero
  · simp only [IsNoiseSpecParam, hΓ0, ↓reduceIte] at hspec
    obtain ⟨hs_pos, hs_eq, hL_eq⟩ := hspec
    set ev := hΓ.isHermitian.eigenvalues
    have hev_nn : ∀ i, 0 ≤ ev i := hΓ.eigenvalues_nonneg
    let q : Fin n → ℝ := fun i => (n : ℝ) * ev i / s
    have hq_nn : ∀ i, 0 ≤ q i := fun i => by positivity [hev_nn i]
    let I₁ : Finset (Fin n) := Finset.univ.filter fun i => 1 ≤ q i
    let r : ℕ := I₁.card
    -- Rank bound `r ≤ 2 * s` and omitted-L bound `(1/2) ∑_{q < 1} log(1 + q) ≤ s`:
    have hr_le : (r : ℝ) ≤ 2 * s := by
      have h1 : (r : ℝ) / 2 ≤ s := by
        rw [hs_eq]
        calc (r : ℝ) / 2 = ∑ _i ∈ I₁, (1 / 2 : ℝ) := by simp [r, div_eq_mul_inv]
          _ ≤ ∑ i ∈ I₁, q i / (1 + q i) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hqi : 1 ≤ q i := (Finset.mem_filter.mp hi).2
              rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
          _ ≤ ∑ i : Fin n, q i / (1 + q i) :=
              Finset.sum_le_univ_sum_of_nonneg fun i =>
                div_nonneg (hq_nn i) (by linarith [hq_nn i])
      linarith
    have homit_le : (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ 1 ≤ q i),
        Real.log (1 + q i) ≤ s := by
      have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ 1 ≤ q i), Real.log (1 + q i)) ≤
          2 * s := by
        rw [hs_eq, Finset.mul_sum]
        calc (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ 1 ≤ q i), Real.log (1 + q i))
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ 1 ≤ q i), q i :=
              Finset.sum_le_sum fun i _ => by
                have := Real.log_le_sub_one_of_pos (by linarith [hq_nn i] : (0 : ℝ) < 1 + q i)
                linarith
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ 1 ≤ q i), 2 * (q i / (1 + q i)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hlt : q i < 1 := not_le.mp (Finset.mem_filter.mp hi).2
              rw [mul_div_assoc', le_div_iff₀ (by linarith [hq_nn i])]
              nlinarith [hq_nn i]
          _ ≤ ∑ i : Fin n, 2 * (q i / (1 + q i)) :=
              Finset.sum_le_univ_sum_of_nonneg fun i =>
                mul_nonneg (by norm_num) (div_nonneg (hq_nn i) (by linarith [hq_nn i]))
      linarith
    have hL_split : L = (1 / 2 : ℝ) * (∑ i ∈ I₁, Real.log (1 + q i)) +
        (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ 1 ≤ q i), Real.log (1 + q i)) := by
      rw [← mul_add, Finset.sum_filter_add_sum_filter_not, hL_eq]
    by_cases hr0 : r = 0
    · have hI₁_empty : I₁ = ∅ := Finset.card_eq_zero.mp hr0
      have hL_le_s : L ≤ s := by
        rw [hL_split, hI₁_empty, Finset.sum_empty, mul_zero, zero_add]
        exact homit_le
      refine ⟨1, by simp [IsOrthogonalMatrix], ?_⟩
      have h0 := entropy_gain_gaussLaw_nonneg
        ((by simp [IsOrthogonalMatrix] : IsOrthogonalMatrix (1 : Matrix (Fin n) (Fin n) ℝ)).rotateDensity_logConcave
          (isoCubeDensity_logConcave n)) hΓ
      have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      nlinarith [h0, hL_le_s, C_diag_pos, hlog8, hs_pos]
    · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr_le_n : r ≤ n := by
        calc r = I₁.card := rfl
          _ ≤ Finset.univ.card := Finset.card_le_univ I₁
          _ = n := Fintype.card_fin n
      let m : ℕ := n / r
      have hm_pos : 1 ≤ m := Nat.div_pos hr_le_n hr_pos
      have hm_sum : r * m ≤ n := Nat.mul_div_le n r
      have hm_ge_real : (n : ℝ) / (4 * s) ≤ (m : ℝ) := by
        have h1 : n < r * (m + 1) := by
          have := Nat.lt_mul_div_succ n (by omega : 0 < r)
          simpa [m, mul_comm] using this
        have h2 : n ≤ r * (2 * m) := by nlinarith [hm_pos]
        have h2r : (n : ℝ) ≤ (r : ℝ) * (2 * (m : ℝ)) := by exact_mod_cast h2
        have h3 : (n : ℝ) ≤ (4 * s) * (m : ℝ) := by nlinarith [hr_le]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      let eI := I₁.equivFin
      let idx : Fin r → Fin n := fun t => (eI.symm t).1
      have hidx_inj : Function.Injective idx := fun a b hab =>
        eI.symm.injective (Subtype.ext hab)
      have hev_pos : ∀ t : Fin r, 0 < ev (idx t) := fun t => by
        have hq1 : 1 ≤ q (idx t) := (Finset.mem_filter.mp (eI.symm t).2).2
        have hpos : 0 < (n : ℝ) * ev (idx t) / s := lt_of_lt_of_le zero_lt_one hq1
        have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hmul : 0 < (n : ℝ) * ev (idx t) := (div_pos_iff_of_pos_right hs_pos).mp hpos
        exact pos_of_mul_pos_right hmul hnp.le
      let sz : Fin r → ℕ := fun _ => m
      have hsz_sum : (∑ t : Fin r, sz t) ≤ n := by
        simp only [sz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact hm_sum
      obtain ⟨Q, hQ, hgainQ⟩ := spectral_blocks_lower_bound
        (fun m' v => (1 / 2 : ℝ) * Real.log ((m' : ℝ) * v) - C_diag)
        (fun {m'} hm' {v} hv => by
          obtain ⟨R, hR, h1, _⟩ := one_diag_block_bound hm' hv
          exact ⟨R, hR, h1⟩)
        hΓ idx hidx_inj sz (fun _ => hm_pos) hsz_sum hev_pos
      refine ⟨Q, hQ, ?_⟩
      have hterm : ∀ t : Fin r,
          (1 / 2 : ℝ) * Real.log (1 + q (idx t)) - ((1 / 2 : ℝ) * Real.log 8 + C_diag) ≤
            (1 / 2 : ℝ) * Real.log ((m : ℝ) * ev (idx t)) - C_diag := fun t => by
        have hq1 : 1 ≤ q (idx t) := (Finset.mem_filter.mp (eI.symm t).2).2
        have hmv : (1 + q (idx t)) / 8 ≤ (m : ℝ) * ev (idx t) := by
          have h1 : (n : ℝ) / (4 * s) * ev (idx t) = q (idx t) / 4 := by
            dsimp [q]; field_simp [hs_pos.ne']
          have h2 : q (idx t) / 4 ≤ (m : ℝ) * ev (idx t) := by
            rw [← h1]; exact mul_le_mul_of_nonneg_right hm_ge_real (hev_pos t).le
          linarith
        have hlog : Real.log (1 + q (idx t)) - Real.log 8 ≤ Real.log ((m : ℝ) * ev (idx t)) := by
          rw [← Real.log_div (by linarith) (by norm_num)]
          exact Real.log_le_log (by linarith) hmv
        linarith
      have hsum_I₁ : (∑ t : Fin r, Real.log (1 + q (idx t))) = ∑ i ∈ I₁, Real.log (1 + q i) := by
        rw [← Finset.sum_attach I₁]
        exact Equiv.sum_comp eI.symm (fun i : I₁ => Real.log (1 + q i.1))
      have hsum_lb : (1 / 2 : ℝ) * (∑ i ∈ I₁, Real.log (1 + q i)) -
          (r : ℝ) * ((1 / 2 : ℝ) * Real.log 8 + C_diag) ≤
          ∑ t : Fin r, ((1 / 2 : ℝ) * Real.log ((m : ℝ) * ev (idx t)) - C_diag) := by
        calc (1 / 2 : ℝ) * (∑ i ∈ I₁, Real.log (1 + q i)) -
              (r : ℝ) * ((1 / 2 : ℝ) * Real.log 8 + C_diag)
            = ∑ t : Fin r, ((1 / 2 : ℝ) * Real.log (1 + q (idx t)) -
                ((1 / 2 : ℝ) * Real.log 8 + C_diag)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_I₁, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ t : Fin r, ((1 / 2 : ℝ) * Real.log ((m : ℝ) * ev (idx t)) - C_diag) :=
              Finset.sum_le_sum fun t _ => hterm t
      have hconst_nn : 0 ≤ (1 / 2 : ℝ) * Real.log 8 + C_diag := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)
        linarith [C_diag_pos]
      have hr_mul : (r : ℝ) * ((1 / 2 : ℝ) * Real.log 8 + C_diag) ≤
          (2 * s) * ((1 / 2 : ℝ) * Real.log 8 + C_diag) :=
        mul_le_mul_of_nonneg_right hr_le hconst_nn
      linarith

/-- **Theorem 7.1 (`th:spectrum`)** from the subgaussian noise-gain bound (`thm_6_2`) and the
determinant envelope bound `(6.4)`. -/
theorem thm_7_1_of_heat_and_det
    {C₆ C₂ : ℝ} (hC₆ : 0 < C₆) (hC₂ : 0 < C₂)
    (hheat : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (μ : Measure (Vec n)) (Γ : Matrix (Fin n) (Fin n) ℝ), IsSubgaussianNoise μ Γ →
        0 ≤ diffEntropy (convolveNoise μ f) - diffEntropy f ∧
        diffEntropy (convolveNoise μ f) - diffEntropy f ≤ C₆ * Real.sqrt ((n : ℝ) * Γ.trace))
    (hdet : ∀ (n : ℕ), 1 ≤ n → ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
      ∀ (Γ : Matrix (Fin n) (Fin n) ℝ), Γ.PosDef → ∀ (s : ℝ), 0 < s →
        (∫ y : Vec n, envelopeQ f Γ y) ≤
          Real.sqrt (Real.exp s * ((1 : Matrix (Fin n) (Fin n) ℝ) + (C₂ ^ 2 * (n : ℝ) / s) • Γ).det)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (Γ : Matrix (Fin n) (Fin n) ℝ) (hΓ : Γ.PosSemidef) (s L : ℝ),
          IsNoiseSpecParam Γ hΓ s L →
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (μ : Measure (Vec n)), IsSubgaussianNoise μ Γ →
              diffEntropy (convolveNoise μ f) - diffEntropy f ≤ L + C * s) ∧
          (∃ (Q : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q ∧
            let X := rotateDensity Q (isoCubeDensity n)
            max (c * L) (L - C * s) ≤
              diffEntropy (convolveNoise (gaussLaw Γ) X) - diffEntropy X) := by
  let c : ℝ := c_diag / (2 * Real.sqrt 2)
  let C_up : ℝ := 1 + 2 * Real.log (max 1 C₂) + C₆ * Real.sqrt 2
  let C_lo : ℝ := 1 + Real.log 8 + 2 * C_diag
  let C : ℝ := max C_up C_lo
  have hc : 0 < c := by have := c_diag_pos; positivity
  have hC : 0 < C := by
    have h1 : 0 < C_lo := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)
      linarith [C_diag_pos]
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  refine ⟨c, C, hc, hC, fun n hn Γ hΓ s L hspec => ?_⟩
  have hs_nn : 0 ≤ s := by
    by_cases hΓ0 : Γ = 0
    · simp only [IsNoiseSpecParam, hΓ0, ↓reduceIte] at hspec; linarith [hspec.1]
    · simp only [IsNoiseSpecParam, hΓ0, ↓reduceIte] at hspec; exact hspec.1.le
  refine ⟨fun f hf μ hμ => ?_, ?_⟩
  · have hup := thm_7_1_upper hC₆ hC₂ hheat hdet hn hΓ hspec hf hμ
    have hC_ge : C_up ≤ C := le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_right hC_ge hs_nn
    linarith
  · by_cases hcmp : c * L ≤ L - C * s
    · obtain ⟨Q, hQ, hadd⟩ := thm_7_1_lower_add hn hΓ hspec
      refine ⟨Q, hQ, ?_⟩
      rw [max_eq_right hcmp]
      have hC_ge : C_lo ≤ C := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hC_ge hs_nn
      linarith
    · obtain ⟨Q, hQ, hmult⟩ := thm_7_1_lower_mult hn hΓ hspec
      refine ⟨Q, hQ, ?_⟩
      rw [max_eq_left (le_of_not_ge hcmp)]
      exact hmult

/-! ## Section 6: Corollary 7.2 (`cor:ranknoise`) from Theorem 7.1 -/

private theorem orthProj_posSemidef {n k : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsOrthProj P k) : P.PosSemidef := by
  have h1 : P = P.transpose * P := by rw [hP.1, hP.2.1]
  rw [h1]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self P

theorem cor_7_2_of_thm_7_1
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hthm : ∀ (n : ℕ), 1 ≤ n →
      ∀ (Γ : Matrix (Fin n) (Fin n) ℝ) (hΓ : Γ.PosSemidef) (s L : ℝ),
        IsNoiseSpecParam Γ hΓ s L →
        (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
          ∀ (μ : Measure (Vec n)), IsSubgaussianNoise μ Γ →
            diffEntropy (convolveNoise μ f) - diffEntropy f ≤ L + C * s) ∧
        (∃ (Q : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q ∧
          let X := rotateDensity Q (isoCubeDensity n)
          max (c * L) (L - C * s) ≤
            diffEntropy (convolveNoise (gaussLaw Γ) X) - diffEntropy X)) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧
      ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (t : ℝ), 0 < t →
          let Γ := t • P_F
          let target := (k : ℝ) * Real.log (1 + Real.sqrt ((n : ℝ) * t / (k : ℝ)))
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (μ : Measure (Vec n)), IsSubgaussianNoise μ Γ →
              diffEntropy (convolveNoise μ f) - diffEntropy f ≤ C' * target ∧
              ((n : ℝ) * t / (k : ℝ) ≥ 1 →
                diffEntropy (convolveNoise μ f) - diffEntropy f ≤
                  (k : ℝ) / 2 * Real.log ((n : ℝ) * t / (k : ℝ)) + C' * (k : ℝ))) ∧
          (∃ (Q : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q ∧
            let X := rotateDensity Q (isoCubeDensity n)
            let gain := diffEntropy (convolveNoise (gaussLaw Γ) X) - diffEntropy X
            c' * target ≤ gain ∧
            ((n : ℝ) * t / (k : ℝ) ≥ 1 →
              (k : ℝ) / 2 * Real.log ((n : ℝ) * t / (k : ℝ)) - C' * (k : ℝ) ≤ gain)) := by
  let c' : ℝ := c / 2
  let C' : ℝ := max (1 + 2 * C) (Real.log 3 / 2 + C)
  have hc' : 0 < c' := by positivity
  have hC' : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c', C', hc', hC', fun n k hk hkn P_F hP t ht => ?_⟩
  have hn : 1 ≤ n := hk.trans hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set Γ : Matrix (Fin n) (Fin n) ℝ := t • P_F
  have hΓ_psd : Γ.PosSemidef := (orthProj_posSemidef hP).smul ht.le
  have hΓ_sq : Γ * Γ = t • Γ := by
    simp only [Γ, Matrix.smul_mul, Matrix.mul_smul, hP.2.1, smul_smul]
  have hΓ_tr : Γ.trace = t * (k : ℝ) := by
    simp only [Γ, Matrix.trace_smul, smul_eq_mul, hP.2.2]
  have hΓ_ne : Γ ≠ 0 := by
    intro h0
    have htr := congrArg Matrix.trace h0
    rw [hΓ_tr, Matrix.trace_zero] at htr
    exact (mul_pos ht hk_pos).ne' htr
  set ev := hΓ_psd.isHermitian.eigenvalues
  have hev_dich : ∀ i : Fin n, ev i = 0 ∨ ev i = t := fun i => by
    let v : Vec n := hΓ_psd.isHermitian.eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := hΓ_psd.isHermitian.eigenvectorBasis.orthonormal.1 i
      have h2 : (hΓ_psd.isHermitian.eigenvectorBasis i : EuclideanSpace ℝ (Fin n)) = 0 := by
        ext j; exact congrFun h0 j
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    have hmv : Γ.mulVec v = ev i • v := hΓ_psd.isHermitian.mulVec_eigenvectorBasis i
    have hsq : (ev i ^ 2) • v = (t * ev i) • v := by
      calc (ev i ^ 2) • v = ev i • (ev i • v) := by rw [sq, mul_smul]
        _ = ev i • Γ.mulVec v := by rw [hmv]
        _ = Γ.mulVec (ev i • v) := by rw [Matrix.mulVec_smul]
        _ = Γ.mulVec (Γ.mulVec v) := by rw [hmv]
        _ = (Γ * Γ).mulVec v := by rw [Matrix.mulVec_mulVec]
        _ = (t • Γ).mulVec v := by rw [hΓ_sq]
        _ = t • Γ.mulVec v := by rw [Matrix.smul_mulVec]
        _ = (t * ev i) • v := by rw [hmv, smul_smul]
    have hdiff : (ev i ^ 2 - t * ev i) • v = 0 := by rw [sub_smul, hsq, sub_self]
    have hcoeff : ev i ^ 2 - t * ev i = 0 := (smul_eq_zero.mp hdiff).resolve_right hv_ne
    have hfac : ev i * (ev i - t) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  set S : Finset (Fin n) := Finset.univ.filter fun i => ev i = t
  have hS_card : (S.card : ℝ) = (k : ℝ) := by
    obtain ⟨hU, hdecomp⟩ := spectral_decomp_real hΓ_psd
    have hsum : (∑ i : Fin n, ev i) = t * (k : ℝ) := by
      rw [← hΓ_tr]
      conv_rhs => rw [hdecomp]
      exact (conj_diagonal_trace hU ev).symm
    have hsum2 : (∑ i : Fin n, ev i) = (S.card : ℝ) * t := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => ev i = t)]
      have h1 : (∑ i ∈ S, ev i) = (S.card : ℝ) * t := by
        calc (∑ i ∈ S, ev i) = ∑ _i ∈ S, t :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = (S.card : ℝ) * t := by simp
      have h2 : (∑ i ∈ Finset.univ.filter (fun i => ¬ ev i = t), ev i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        exact (hev_dich i).resolve_right (Finset.mem_filter.mp hi).2
      rw [h1, h2, add_zero]
    have hmul : (S.card : ℝ) * t = (k : ℝ) * t := by linarith
    exact mul_right_cancel₀ ht.ne' hmul
  set x : ℝ := (n : ℝ) * t / (k : ℝ)
  have hx_pos : 0 < x := by positivity
  set q : ℝ := (x + Real.sqrt (x ^ 2 + 4 * x)) / 2
  have hq_pos : 0 < q := by positivity
  have hq_eq : q ^ 2 = x * (1 + q) := by
    have hsq : Real.sqrt (x ^ 2 + 4 * x) ^ 2 = x ^ 2 + 4 * x := Real.sq_sqrt (by positivity)
    have hq_def : 2 * q = x + Real.sqrt (x ^ 2 + 4 * x) := by dsimp [q]; ring
    nlinarith [hsq, hq_def]
  set s : ℝ := (k : ℝ) * (q / (1 + q))
  have hs_pos : 0 < s := by positivity
  have hnt_div_s : (n : ℝ) * t / s = q := by
    have h1 : (n : ℝ) * t = x * (k : ℝ) := by dsimp [x]; field_simp [hk_pos.ne']
    rw [h1]
    have hden : 0 < 1 + q := by linarith
    have hs_def : s = (k : ℝ) * (q / (1 + q)) := rfl
    rw [hs_def]
    field_simp [hk_pos.ne', hq_pos.ne', hden.ne']
    linarith [hq_eq]
  set L : ℝ := (k : ℝ) / 2 * Real.log (1 + q)
  have hspec : IsNoiseSpecParam Γ hΓ_psd s L := by
    simp only [IsNoiseSpecParam, hΓ_ne, ↓reduceIte]
    refine ⟨hs_pos, ?_, ?_⟩
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => ev i = t)]
      have h1 : (∑ i ∈ S, ((n : ℝ) * ev i / s) / (1 + (n : ℝ) * ev i / s)) =
          (S.card : ℝ) * (q / (1 + q)) := by
        calc (∑ i ∈ S, ((n : ℝ) * ev i / s) / (1 + (n : ℝ) * ev i / s))
            = ∑ _i ∈ S, (q / (1 + q)) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hti : ev i = t := (Finset.mem_filter.mp hi).2
              rw [hti, hnt_div_s]
          _ = (S.card : ℝ) * (q / (1 + q)) := by simp
      have h2 : (∑ i ∈ Finset.univ.filter (fun i => ¬ ev i = t),
          ((n : ℝ) * ev i / s) / (1 + (n : ℝ) * ev i / s)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have h0 : ev i = 0 := (hev_dich i).resolve_right (Finset.mem_filter.mp hi).2
        rw [h0]; simp
      rw [h1, h2, add_zero, hS_card]
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => ev i = t)]
      have h1 : (∑ i ∈ S, Real.log (1 + (n : ℝ) * ev i / s)) =
          (S.card : ℝ) * Real.log (1 + q) := by
        calc (∑ i ∈ S, Real.log (1 + (n : ℝ) * ev i / s))
            = ∑ _i ∈ S, Real.log (1 + q) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hti : ev i = t := (Finset.mem_filter.mp hi).2
              rw [hti, hnt_div_s]
          _ = (S.card : ℝ) * Real.log (1 + q) := by simp
      have h2 : (∑ i ∈ Finset.univ.filter (fun i => ¬ ev i = t),
          Real.log (1 + (n : ℝ) * ev i / s)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have h0 : ev i = 0 := (hev_dich i).resolve_right (Finset.mem_filter.mp hi).2
        rw [h0]; simp
      rw [h1, h2, add_zero, hS_card]
      dsimp [L]; ring
  set target : ℝ := (k : ℝ) * Real.log (1 + Real.sqrt x)
  have htarget_nn : 0 ≤ target := mul_nonneg hk_pos.le (Real.log_nonneg (by linarith [Real.sqrt_nonneg x]))
  have hq_ge_sqrt : Real.sqrt x ≤ q := by
    have h1 : 2 * Real.sqrt x ≤ Real.sqrt (x ^ 2 + 4 * x) := by
      have hsq : (2 * Real.sqrt x) ^ 2 ≤ x ^ 2 + 4 * x := by
        rw [mul_pow, Real.sq_sqrt hx_pos.le]; nlinarith
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
    have hq_def : 2 * q = x + Real.sqrt (x ^ 2 + 4 * x) := by dsimp [q]; ring
    linarith
  have hq_ge_x : x ≤ q := by
    have h1 : x ≤ Real.sqrt (x ^ 2 + 4 * x) :=
      (Real.le_sqrt hx_pos.le (by positivity)).mpr (by nlinarith)
    have hq_def : 2 * q = x + Real.sqrt (x ^ 2 + 4 * x) := by dsimp [q]; ring
    linarith
  have hq_le : q ≤ x + Real.sqrt x := by
    have h1 : Real.sqrt (x ^ 2 + 4 * x) ≤ x + 2 * Real.sqrt x := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq := Real.sq_sqrt hx_pos.le
      nlinarith [Real.sqrt_nonneg x]
    have hq_def : 2 * q = x + Real.sqrt (x ^ 2 + 4 * x) := by dsimp [q]; ring
    linarith
  have hL_ge : (1 / 2 : ℝ) * target ≤ L := by
    have hlog : Real.log (1 + Real.sqrt x) ≤ Real.log (1 + q) :=
      Real.log_le_log (by linarith [Real.sqrt_nonneg x]) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
    have h1 : (1 / 2 : ℝ) * target = (k : ℝ) / 2 * Real.log (1 + Real.sqrt x) := by dsimp [target]; ring
    have hL_def : L = (k : ℝ) / 2 * Real.log (1 + q) := rfl
    linarith
  have hL_le : L ≤ target := by
    have harg : 1 + q ≤ (1 + Real.sqrt x) ^ 2 := by
      have hsq := Real.sq_sqrt hx_pos.le
      nlinarith [hq_le, Real.sqrt_nonneg x]
    have hlog : Real.log (1 + q) ≤ 2 * Real.log (1 + Real.sqrt x) := by
      calc Real.log (1 + q) ≤ Real.log ((1 + Real.sqrt x) ^ 2) :=
            Real.log_le_log (by linarith) harg
        _ = 2 * Real.log (1 + Real.sqrt x) := by rw [Real.log_pow]; ring
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
    have h1 : (k : ℝ) / 2 * (2 * Real.log (1 + Real.sqrt x)) = target := by dsimp [target]; ring
    have hL_def : L = (k : ℝ) / 2 * Real.log (1 + q) := rfl
    linarith
  have hs_le_k : s ≤ (k : ℝ) := by
    have h1 : q / (1 + q) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
    simpa [s] using h2
  have hs_le_2L : s ≤ 2 * L := by
    have hlog : q / (1 + q) ≤ Real.log (1 + q) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 1 + q))
      rw [Real.log_inv] at h1
      have h2 : 1 - (1 + q)⁻¹ = q / (1 + q) := by field_simp [(by linarith : (1 + q) ≠ 0)]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog hk_pos.le
    have h2L : 2 * L = (k : ℝ) * Real.log (1 + q) := by dsimp [L]; ring
    linarith
  obtain ⟨hup_all, ⟨Q, hQ, hlow⟩⟩ := hthm n hn Γ hΓ_psd s L hspec
  refine ⟨fun f hf μ hμ => ?_, ⟨Q, hQ, ?_⟩⟩
  · have hub := hup_all f hf μ hμ
    refine ⟨?_, fun hx1 => ?_⟩
    · have hCs : C * s ≤ C * (2 * target) :=
        mul_le_mul_of_nonneg_left (hs_le_2L.trans (by linarith [hL_le])) hC.le
      calc diffEntropy (convolveNoise μ f) - diffEntropy f
          ≤ L + C * s := hub
        _ ≤ target + C * (2 * target) := add_le_add hL_le hCs
        _ = (1 + 2 * C) * target := by ring
        _ ≤ C' * target := mul_le_mul_of_nonneg_right (le_max_left _ _) htarget_nn
    · have hsqrt_le : Real.sqrt x ≤ x :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have harg : 1 + q ≤ 3 * x := by linarith [hq_le, hsqrt_le, hx1]
      have hlog : Real.log (1 + q) ≤ Real.log 3 + Real.log x := by
        rw [← Real.log_mul (by norm_num) hx_pos.ne']
        exact Real.log_le_log (by linarith) harg
      have hL_ub : L ≤ (k : ℝ) / 2 * Real.log x + (Real.log 3 / 2) * (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
        have h1 : (k : ℝ) / 2 * (Real.log 3 + Real.log x) =
            (k : ℝ) / 2 * Real.log x + (Real.log 3 / 2) * (k : ℝ) := by ring
        have hL_def : L = (k : ℝ) / 2 * Real.log (1 + q) := rfl
        linarith
      have hCs : C * s ≤ C * (k : ℝ) := mul_le_mul_of_nonneg_left hs_le_k hC.le
      have hC'_mul : (Real.log 3 / 2 + C) * (k : ℝ) ≤ C' * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hk_pos.le
      calc diffEntropy (convolveNoise μ f) - diffEntropy f
          ≤ L + C * s := hub
        _ ≤ (k : ℝ) / 2 * Real.log x + (Real.log 3 / 2) * (k : ℝ) + C * (k : ℝ) :=
            add_le_add hL_ub hCs
        _ = (k : ℝ) / 2 * Real.log x + (Real.log 3 / 2 + C) * (k : ℝ) := by ring
        _ ≤ (k : ℝ) / 2 * Real.log x + C' * (k : ℝ) := add_le_add le_rfl hC'_mul
  · refine ⟨?_, fun hx1 => ?_⟩
    · calc c' * target = c * ((1 / 2 : ℝ) * target) := by dsimp [c']; ring
        _ ≤ c * L := mul_le_mul_of_nonneg_left hL_ge hc.le
        _ ≤ max (c * L) (L - C * s) := le_max_left _ _
        _ ≤ _ := hlow
    · have hlog : Real.log x ≤ Real.log (1 + q) :=
        Real.log_le_log hx_pos (by linarith [hq_ge_x])
      have hL_lb : (k : ℝ) / 2 * Real.log x ≤ L :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have hC_le_C' : C ≤ C' := (by linarith : C ≤ 1 + 2 * C).trans (le_max_left _ _)
      have hCs : C * s ≤ C' * (k : ℝ) :=
        (mul_le_mul_of_nonneg_left hs_le_k hC.le).trans
          (mul_le_mul_of_nonneg_right hC_le_C' hk_pos.le)
      calc (k : ℝ) / 2 * Real.log x - C' * (k : ℝ)
          ≤ L - C * s := sub_le_sub hL_lb hCs
        _ ≤ max (c * L) (L - C * s) := le_max_right _ _
        _ ≤ _ := hlow

end ProjectionLoss

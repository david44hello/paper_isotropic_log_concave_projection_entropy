-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.SubspaceRank.Ramp1D

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Classical

namespace ProjectionLoss.SubspaceRank

/-! ## Elementary helpers for `L¹-L^∞` interpolation and `log` ratio -/

private theorem continuous_finset_sum'' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `|Real.log (x / y)| ≤ |x - y| / min x y` for `x, y > 0`. -/
theorem abs_log_div_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log (x / y)| ≤ |x - y| / min x y := by
  have hm : 0 < min x y := lt_min hx hy
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne', ← neg_sub (Real.log x) (Real.log y), ← Real.log_div hx.ne' hy.ne'] at h
    have h1 : (y - x) / x ≤ |x - y| / min x y := by
      have hsub : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self (y - x)
      calc (y - x) / x ≤ |x - y| / x := div_le_div_of_nonneg_right hsub hx.le
        _ ≤ |x - y| / min x y := div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_left x y)
    have h2 : y / x - 1 = (y - x) / x := by field_simp [hx.ne']
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    have h1 : (x - y) / y ≤ |x - y| / min x y := by
      calc (x - y) / y ≤ |x - y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy.le
        _ ≤ |x - y| / min x y := div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_right x y)
    have h2 : x / y - 1 = (x - y) / y := by field_simp [hy.ne']
    linarith

/-- `L¹-L^∞` interpolation for `lpDispNorm` on a probability measure (`1 ≤ p < ∞`). -/
theorem lpDispNorm_le_interp {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p ≠ ∞)
    {π : Measure (Vec n × Vec n)} [IsProbabilityMeasure π]
    {δ : Vec n × Vec n → Vec n} {M E1 : ℝ} (hM : 0 < M) (hE1 : 0 < E1)
    (hm : AEStronglyMeasurable (fun z => euclidNorm (δ z)) π)
    (hinf : ∀ᵐ z ∂π, euclidNorm (δ z) ≤ M)
    (hL1 : (∫ z, euclidNorm (δ z) ∂π) ≤ E1) :
    lpDispNorm p π δ ≤ ENNReal.ofReal (M ^ (1 - 1 / p.toReal) * E1 ^ (1 / p.toReal)) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hfin
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hfin hp
    simpa using this
  unfold lpDispNorm
  rw [eLpNorm_eq_eLpNorm' hp0 hfin, eLpNorm'_eq_lintegral_enorm]
  swap; · exact hm
  have hint_D : Integrable (fun z => euclidNorm (δ z)) π :=
    (integrable_const M).mono' hm (by
      filter_upwards [hinf] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (euclidNorm_nonneg _)]
      exact hz)
  have hle : (∫⁻ z, ‖euclidNorm (δ z)‖ₑ ^ p.toReal ∂π) ≤
      ENNReal.ofReal (M ^ (p.toReal - 1) * E1) := by
    have hpw : ∀ᵐ z ∂π, ‖euclidNorm (δ z)‖ₑ ^ p.toReal ≤
        ENNReal.ofReal (M ^ (p.toReal - 1)) * ENNReal.ofReal (euclidNorm (δ z)) := by
      filter_upwards [hinf] with z hz
      rw [Real.enorm_eq_ofReal (euclidNorm_nonneg _), ENNReal.ofReal_rpow_of_nonneg (euclidNorm_nonneg _) hp_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases (euclidNorm_nonneg (δ z)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hp_pos.ne', mul_zero]
      · have hsplit : euclidNorm (δ z) ^ p.toReal =
            euclidNorm (δ z) ^ (p.toReal - 1) * euclidNorm (δ z) := by
          conv_lhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
          rw [Real.rpow_add hpos, Real.rpow_one]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpos.le hz (by linarith)) hpos.le
    calc (∫⁻ z, ‖euclidNorm (δ z)‖ₑ ^ p.toReal ∂π)
        ≤ ∫⁻ z, ENNReal.ofReal (M ^ (p.toReal - 1)) * ENNReal.ofReal (euclidNorm (δ z)) ∂π :=
            lintegral_mono_ae hpw
      _ = ENNReal.ofReal (M ^ (p.toReal - 1)) * ∫⁻ z, ENNReal.ofReal (euclidNorm (δ z)) ∂π :=
            lintegral_const_mul'' _ hm.aemeasurable.ennreal_ofReal
      _ = ENNReal.ofReal (M ^ (p.toReal - 1)) * ENNReal.ofReal (∫ z, euclidNorm (δ z) ∂π) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_D (.of_forall fun _ => euclidNorm_nonneg _)]
      _ ≤ ENNReal.ofReal (M ^ (p.toReal - 1)) * ENNReal.ofReal E1 :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hL1)
      _ = ENNReal.ofReal (M ^ (p.toReal - 1) * E1) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)).symm
  calc (∫⁻ z, ‖euclidNorm (δ z)‖ₑ ^ p.toReal ∂π) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (M ^ (p.toReal - 1) * E1)) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hle (by positivity)
    _ = ENNReal.ofReal ((M ^ (p.toReal - 1) * E1) ^ (1 / p.toReal)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hM.le _) hE1.le) (by positivity)]
    _ = ENNReal.ofReal (M ^ (1 - 1 / p.toReal) * E1 ^ (1 / p.toReal)) := by
          congr 1
          rw [Real.mul_rpow (Real.rpow_nonneg hM.le _) hE1.le, ← Real.rpow_mul hM.le]
          congr 2
          field_simp [hp_pos.ne']

/-- Triangle inequality for Euclidean `ℓ²` norm of sums on `Fin k`:
`√(∑ i, (u i + v i)^2) ≤ √(∑ i, u i ^ 2) + √(∑ i, v i ^ 2)`. -/
theorem sqrt_sum_add_sq_le {k : ℕ} (u v : Fin k → ℝ) :
    Real.sqrt (∑ i : Fin k, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i : Fin k, u i ^ 2) + Real.sqrt (∑ i : Fin k, v i ^ 2) := by
  have hu : 0 ≤ ∑ i : Fin k, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i : Fin k, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ i : Fin k, u i * v i) ^ 2 ≤ (∑ i : Fin k, u i ^ 2) * (∑ i : Fin k, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hdot : ∑ i : Fin k, u i * v i ≤
      Real.sqrt (∑ i : Fin k, u i ^ 2) * Real.sqrt (∑ i : Fin k, v i ^ 2) := by
    rw [← Real.sqrt_mul hu]
    calc ∑ i : Fin k, u i * v i
        ≤ |∑ i : Fin k, u i * v i| := le_abs_self _
      _ = Real.sqrt ((∑ i : Fin k, u i * v i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ i : Fin k, u i ^ 2) * (∑ i : Fin k, v i ^ 2)) := Real.sqrt_le_sqrt hcs
  have hsq : (∑ i : Fin k, (u i + v i) ^ 2) ≤
      (Real.sqrt (∑ i : Fin k, u i ^ 2) + Real.sqrt (∑ i : Fin k, v i ^ 2)) ^ 2 := by
    have hexp : (∑ i : Fin k, (u i + v i) ^ 2) =
        (∑ i : Fin k, u i ^ 2) + 2 * (∑ i : Fin k, u i * v i) + (∑ i : Fin k, v i ^ 2) := by
      simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith
  calc Real.sqrt (∑ i : Fin k, (u i + v i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i : Fin k, u i ^ 2) + Real.sqrt (∑ i : Fin k, v i ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i : Fin k, u i ^ 2) + Real.sqrt (∑ i : Fin k, v i ^ 2) :=
          Real.sqrt_sq (by positivity)

/-- `√(∑ i, u i ^ 2) ≤ ∑ i, |u i|`. -/
theorem sqrt_sum_sq_le_sum_abs {k : ℕ} (u : Fin k → ℝ) :
    Real.sqrt (∑ i : Fin k, u i ^ 2) ≤ ∑ i : Fin k, |u i| := by
  have hnn : 0 ≤ ∑ i : Fin k, |u i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : (∑ i : Fin k, u i ^ 2) ≤ (∑ i : Fin k, |u i|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← sq_abs]
    have hsingle : |u i| ^ 2 ≤ ∑ j : Fin k, |u i| * |u j| := by
      rw [sq]
      exact Finset.single_le_sum (f := fun j : Fin k => |u i| * |u j|)
        (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    exact hsingle
  calc Real.sqrt (∑ i : Fin k, u i ^ 2)
      ≤ Real.sqrt ((∑ i : Fin k, |u i|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ i : Fin k, |u i| := Real.sqrt_sq hnn

/-! ## Conditioned `k`-block law `(U*, Z*)` for Component 3 -/

/-- Support set of `pZ1 m' a` in `Vec m' × ℝ`. -/
def suppZ1 (m' : ℕ) (a : ℝ) : Set (Vec m' × ℝ) :=
  {p | p.1 ∈ blockBase m' a ∧ chordL m' p.1 - a ≤ p.2 ∧ p.2 ≤ chordR m' p.1 + a}

theorem suppZ1_closed (m' : ℕ) (a : ℝ) : IsClosed (suppZ1 m' a) :=
  (isClosed_le continuous_const ((chordLen_continuous m').comp continuous_fst)).inter
    ((isClosed_le (((chordL_continuous m').comp continuous_fst).sub continuous_const) continuous_snd).inter
      (isClosed_le continuous_snd (((chordR_continuous m').comp continuous_fst).add continuous_const)))

theorem suppZ1_convex (m' : ℕ) (a : ℝ) : Convex ℝ (suppZ1 m' a) := by
  rintro ⟨y₁, z₁⟩ ⟨hb₁, hl₁, hr₁⟩ ⟨y₂, z₂⟩ ⟨hb₂, hl₂, hr₂⟩ s t hs ht hst
  refine ⟨blockBase_convex m' a hb₁ hb₂ hs ht hst, ?_, ?_⟩
  · have hL := (chordL_convex m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
    simp only [smul_eq_mul] at hL
    have ha_sum : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
    change chordL m' (s • y₁ + t • y₂) - a ≤ s * z₁ + t * z₂
    nlinarith
  · have hR := (chordR_concave m').2 (Set.mem_univ y₁) (Set.mem_univ y₂) hs ht hst
    simp only [smul_eq_mul] at hR
    have ha_sum : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
    change s * z₁ + t * z₂ ≤ chordR m' (s • y₁ + t • y₂) + a
    nlinarith

theorem suppZ1_symm (m' : ℕ) (a : ℝ) {p : Vec m' × ℝ} (hp : p ∈ suppZ1 m' a) :
    -p ∈ suppZ1 m' a := by
  rcases p with ⟨y, z'⟩
  rcases hp with ⟨hb, hl, hr⟩
  refine ⟨?_, ?_, ?_⟩
  · change 2 * a ≤ chordLen m' (-y); rw [chordLen_neg]; exact hb
  · change chordL m' (-y) - a ≤ -z'; rw [chordL_neg]; linarith
  · change -z' ≤ chordR m' (-y) + a; rw [chordR_neg]; linarith

theorem suppZ1_perm (m' : ℕ) (a : ℝ) {p : Vec m' × ℝ} (σ : Equiv.Perm (Fin (m' + 1))) :
    toYZ m' (fromYZ m' p.1 p.2 ∘ σ) ∈ suppZ1 m' a ↔ p ∈ suppZ1 m' a := by
  simp only [suppZ1, blockBase, Set.mem_ofPred_eq, chordLen_perm, chordL_perm, chordR_perm,
    toYZ_perm_snd]

/-- Componentwise ramp transport on `k` blocks `Fin k → Vec m' × ℝ`. -/
def T_all (k m' : ℕ) (a : ℝ) (u : Fin k → Vec m' × ℝ) : Fin k → Vec m' × ℝ :=
  fun i => ((u i).1, T_chord m' a (u i).1 (u i).2)

theorem T_all_measurable (k m' : ℕ) (a : ℝ) : Measurable (T_all k m' a) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_fst.comp (measurable_pi_apply i)).prodMk
      ((T_chord_measurable m' a).comp (measurable_pi_apply i))

/-- Cutoff threshold `M_cut = 2000 * a * (1 + k * b)` where `b = a * √(m'+1)`. -/
def M_cut (k m' : ℕ) (a : ℝ) : ℝ :=
  2000 * a * (1 + (k : ℝ) * (a * Real.sqrt ((m' + 1 : ℕ) : ℝ)))

/-- Conditioning set in input variables `(y, z)`. -/
def condSetU (k m' : ℕ) (a : ℝ) : Set (Fin k → Vec m' × ℝ) :=
  {u | (∀ i : Fin k, u i ∈ blockBody m' a) ∧
    (∑ i : Fin k, H_ramp a (B_exc m' a (u i).1 (u i).2)) ≤ M_cut k m' a}

/-- Conditioning set in output variables `(y, z')`. -/
def condSetZ (k m' : ℕ) (a : ℝ) : Set (Fin k → Vec m' × ℝ) :=
  {u' | (∀ i : Fin k, u' i ∈ suppZ1 m' a) ∧
    (∑ i : Fin k, B_exc m' a (u' i).1 (u' i).2) ≤ M_cut k m' a}

theorem condSetU_closed (k m' : ℕ) {a : ℝ} (ha : 0 ≤ a) : IsClosed (condSetU k m' a) := by
  have h1 : IsClosed {u : Fin k → Vec m' × ℝ | ∀ i : Fin k, u i ∈ blockBody m' a} := by
    rw [show {u : Fin k → Vec m' × ℝ | ∀ i : Fin k, u i ∈ blockBody m' a} =
        ⋂ i : Fin k, (fun u => u i) ⁻¹' blockBody m' a by ext u; simp]
    exact isClosed_iInter fun i => (blockBody_compact m' ha).isClosed.preimage (continuous_apply i)
  have hcont_sum : Continuous (fun u : Fin k → Vec m' × ℝ =>
      ∑ i : Fin k, H_ramp a (B_exc m' a (u i).1 (u i).2)) := by
    have hterm : ∀ i : Fin k, Continuous (fun u : Fin k → Vec m' × ℝ =>
        H_ramp a (B_exc m' a (u i).1 (u i).2)) := fun i =>
      (H_ramp_continuous a).comp ((B_exc_continuous m' a).comp (continuous_apply i))
    exact continuous_finset_sum'' Finset.univ fun i _ => hterm i
  exact h1.inter (isClosed_le hcont_sum continuous_const)

theorem condSetZ_closed (k m' : ℕ) (a : ℝ) : IsClosed (condSetZ k m' a) := by
  have h1 : IsClosed {u' : Fin k → Vec m' × ℝ | ∀ i : Fin k, u' i ∈ suppZ1 m' a} := by
    rw [show {u' : Fin k → Vec m' × ℝ | ∀ i : Fin k, u' i ∈ suppZ1 m' a} =
        ⋂ i : Fin k, (fun u' => u' i) ⁻¹' suppZ1 m' a by ext u'; simp]
    exact isClosed_iInter fun i => (suppZ1_closed m' a).preimage (continuous_apply i)
  have hcont_sum : Continuous (fun u' : Fin k → Vec m' × ℝ =>
      ∑ i : Fin k, B_exc m' a (u' i).1 (u' i).2) :=
    continuous_finset_sum'' Finset.univ fun i _ => (B_exc_continuous m' a).comp (continuous_apply i)
  exact h1.inter (isClosed_le hcont_sum continuous_const)

theorem condSetU_convex (k m' : ℕ) {a : ℝ} (ha : 0 < a) : Convex ℝ (condSetU k m' a) := by
  rintro u ⟨hu_b, hu_s⟩ v ⟨hv_b, hv_s⟩ s t hs ht hst
  refine ⟨fun i => blockBody_convex m' a (hu_b i) (hv_b i) hs ht hst, ?_⟩
  have hterm : ∀ i : Fin k,
      H_ramp a (B_exc m' a ((s • u + t • v) i).1 ((s • u + t • v) i).2) ≤
        s * H_ramp a (B_exc m' a (u i).1 (u i).2) + t * H_ramp a (B_exc m' a (v i).1 (v i).2) := by
    intro i
    have hBi : B_exc m' a ((s • u + t • v) i).1 ((s • u + t • v) i).2 ≤
        s * B_exc m' a (u i).1 (u i).2 + t * B_exc m' a (v i).1 (v i).2 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        (B_exc_convex m' a).2 (Set.mem_univ (u i)) (Set.mem_univ (v i)) hs ht hst
    have hBu_mem : B_exc m' a (u i).1 (u i).2 ∈ Set.Icc 0 a :=
      ⟨B_exc_nonneg m' a _ _, B_exc_le_a_of_mem ha.le (hu_b i)⟩
    have hBv_mem : B_exc m' a (v i).1 (v i).2 ∈ Set.Icc 0 a :=
      ⟨B_exc_nonneg m' a _ _, B_exc_le_a_of_mem ha.le (hv_b i)⟩
    have hH_conv := (H_ramp_convexOn ha).2 hBu_mem hBv_mem hs ht hst
    simp only [smul_eq_mul] at hH_conv
    exact (H_ramp_mono ha hBi).trans hH_conv
  calc (∑ i : Fin k, H_ramp a (B_exc m' a ((s • u + t • v) i).1 ((s • u + t • v) i).2))
      ≤ ∑ i : Fin k, (s * H_ramp a (B_exc m' a (u i).1 (u i).2) +
          t * H_ramp a (B_exc m' a (v i).1 (v i).2)) := Finset.sum_le_sum fun i _ => hterm i
    _ = s * (∑ i : Fin k, H_ramp a (B_exc m' a (u i).1 (u i).2)) +
        t * (∑ i : Fin k, H_ramp a (B_exc m' a (v i).1 (v i).2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ s * M_cut k m' a + t * M_cut k m' a :=
        add_le_add (mul_le_mul_of_nonneg_left hu_s hs) (mul_le_mul_of_nonneg_left hv_s ht)
    _ = M_cut k m' a := by rw [← add_mul, hst, one_mul]

theorem condSetZ_convex (k m' : ℕ) (a : ℝ) : Convex ℝ (condSetZ k m' a) := by
  rintro u ⟨hu_b, hu_s⟩ v ⟨hv_b, hv_s⟩ s t hs ht hst
  refine ⟨fun i => suppZ1_convex m' a (hu_b i) (hv_b i) hs ht hst, ?_⟩
  have hterm : ∀ i : Fin k,
      B_exc m' a ((s • u + t • v) i).1 ((s • u + t • v) i).2 ≤
        s * B_exc m' a (u i).1 (u i).2 + t * B_exc m' a (v i).1 (v i).2 := fun i => by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (B_exc_convex m' a).2 (Set.mem_univ (u i)) (Set.mem_univ (v i)) hs ht hst
  calc (∑ i : Fin k, B_exc m' a ((s • u + t • v) i).1 ((s • u + t • v) i).2)
      ≤ ∑ i : Fin k, (s * B_exc m' a (u i).1 (u i).2 + t * B_exc m' a (v i).1 (v i).2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = s * (∑ i : Fin k, B_exc m' a (u i).1 (u i).2) +
        t * (∑ i : Fin k, B_exc m' a (v i).1 (v i).2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ s * M_cut k m' a + t * M_cut k m' a :=
        add_le_add (mul_le_mul_of_nonneg_left hu_s hs) (mul_le_mul_of_nonneg_left hv_s ht)
    _ = M_cut k m' a := by rw [← add_mul, hst, one_mul]

theorem mem_condSetU_iff_T_all {k m' : ℕ} {a : ℝ} (ha : 0 < a) {u : Fin k → Vec m' × ℝ}
    (hu : ∀ i : Fin k, u i ∈ blockBody m' a) :
    u ∈ condSetU k m' a ↔ T_all k m' a u ∈ condSetZ k m' a := by
  have hT_supp : ∀ i : Fin k, T_all k m' a u i ∈ suppZ1 m' a := fun i => by
    have hmem := T_1d_mem_Icc ha (hu i).1 (hu i).2.1 (hu i).2.2
    exact ⟨(hu i).1, hmem.1, hmem.2⟩
  have hsum : (∑ i : Fin k, B_exc m' a (T_all k m' a u i).1 (T_all k m' a u i).2) =
      ∑ i : Fin k, H_ramp a (B_exc m' a (u i).1 (u i).2) :=
    Finset.sum_congr rfl fun i _ => B_exc_T_chord ha (hu i)
  simp only [condSetU, condSetZ, Set.mem_ofPred_eq, hu, hT_supp, true_and, hsum]

/-- Whitening + displacement bounds (`L^∞`, `L¹`, entropy) for the conditioned `k`-block law. -/
private theorem kblock_small_whiten_bounds {k m' : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 20000)
    {FU_star FZ_star : (Fin k → Vec m' × ℝ) → ℝ}
    (hfU_log : LogConcaveDensity (FU_star ∘ (blocksEquiv k m').symm))
    (hfZ_log : LogConcaveDensity (FZ_star ∘ (blocksEquiv k m').symm))
    (hfU_e : IsEvenDensity (FU_star ∘ (blocksEquiv k m').symm))
    (hfZ_e : IsEvenDensity (FZ_star ∘ (blocksEquiv k m').symm))
    (hfU_m : LogConcaveEntropy278.Affine.mean (FU_star ∘ (blocksEquiv k m').symm) = 0)
    (hfZ_m : LogConcaveEntropy278.Affine.mean (FZ_star ∘ (blocksEquiv k m').symm) = 0)
    {v_perp_U σU_sq σZ_sq : ℝ}
    (hv_perp_U : 0 < v_perp_U) (hσU_pos : 0 < σU_sq) (hσZ_pos : 0 < σZ_sq)
    (hcov_U : LogConcaveEntropy278.Affine.cov (FU_star ∘ (blocksEquiv k m').symm) =
      Matrix.diagonal (fun idx : Fin (k * m' + k) => if idx.val < k * m' then v_perp_U else σU_sq))
    (hcov_Z' : LogConcaveEntropy278.Affine.cov (FZ_star ∘ (blocksEquiv k m').symm) =
      Matrix.diagonal (fun idx : Fin (k * m' + k) => if idx.val < k * m' then v_perp_U else σZ_sq))
    (hσU_ge : (1 : ℝ) / 16 ≤ σU_sq)
    (hσZ_diff : |σZ_sq - σU_sq| ≤ 27 * a * (a * Real.sqrt ((m' + 1 : ℕ) : ℝ)))
    (hσZ_ge : (1 : ℝ) / 32 ≤ σZ_sq)
    (hdH_raw : (k : ℝ) * (a * Real.sqrt ((m' + 1 : ℕ) : ℝ)) / 16 ≤
      diffEntropy (FZ_star ∘ (blocksEquiv k m').symm) - diffEntropy (FU_star ∘ (blocksEquiv k m').symm))
    (hμU_prob : IsProbabilityMeasure ((blocksMeasure k m').withDensity fun u => ENNReal.ofReal (FU_star u)))
    (hmap_FU_FZ : ((blocksMeasure k m').withDensity fun u => ENNReal.ofReal (FU_star u)).map (T_all k m' a) =
      (blocksMeasure k m').withDensity fun u' => ENNReal.ofReal (FZ_star u'))
    (hae_Ustar : ∀ᵐ u ∂((blocksMeasure k m').withDensity fun u => ENNReal.ofReal (FU_star u)),
      u ∈ condSetU k m' a)
    (hprob_move : ∀ i : Fin k,
      ((blocksMeasure k m').withDensity fun u => ENNReal.ofReal (FU_star u))
        {u | 0 < B_exc m' a (u i).1 (u i).2} ≤
        ENNReal.ofReal (3 * (a * Real.sqrt ((m' + 1 : ℕ) : ℝ)))) :
    let b := a * Real.sqrt ((m' + 1 : ℕ) : ℝ)
    let d := (k : ℝ) * b
    ∃ (f_blk g_blk : Vec (k * m' + k) → ℝ)
      (π_blk : Measure (Vec (k * m' + k) × Vec (k * m' + k))),
      IsotropicLogConcave f_blk ∧ IsEvenDensity f_blk ∧
      IsotropicLogConcave g_blk ∧ IsEvenDensity g_blk ∧
      IsCoupling π_blk f_blk (LogConcaveEntropy278.densityMeasure volume g_blk) ∧
      (∀ᵐ u ∂π_blk, InRange (diagLastProj (k * m') k) (u.2 - u.1)) ∧
      (∀ᵐ u ∂π_blk, euclidNorm (u.2 - u.1) ≤ 8000 * a * Real.sqrt (1 + d)) ∧
      (∫ u, euclidNorm (u.2 - u.1) ∂π_blk) ≤ 8000 * a * d ∧
      d / 32 ≤ diffEntropy g_blk - diffEntropy f_blk := by
  intro b d
  let fU_star := FU_star ∘ (blocksEquiv k m').symm
  let fZ_star := FZ_star ∘ (blocksEquiv k m').symm
  let μU_star := (blocksMeasure k m').withDensity fun u => ENNReal.ofReal (FU_star u)
  let μZ_star := (blocksMeasure k m').withDensity fun u' => ENNReal.ofReal (FZ_star u')
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((m' + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos m')
  have ha_le_b : a ≤ b := by dsimp only [b]; nlinarith
  have ha_le : a ≤ 1 / 20000 := ha_le_b.trans hb
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hb_pos : 0 < b := mul_pos ha (by linarith)
  have hd_pos : 0 < d := mul_pos hk_pos hb_pos
  set s_perp := Real.sqrt v_perp_U
  set σU := Real.sqrt σU_sq
  set σZ := Real.sqrt σZ_sq
  have hs_perp_pos : 0 < s_perp := Real.sqrt_pos.mpr hv_perp_U
  have hσU_sqrt_pos : 0 < σU := Real.sqrt_pos.mpr hσU_pos
  have hσZ_sqrt_pos : 0 < σZ := Real.sqrt_pos.mpr hσZ_pos
  have hσU_ge_quarter : (1 : ℝ) / 4 ≤ σU := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hσZ_ge_sixth : (1 : ℝ) / 6 ≤ σZ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    exact Real.sqrt_le_sqrt (by linarith)
  let Lf := whitenBlocksEquiv k m' hs_perp_pos hσU_sqrt_pos
  let Lg := whitenBlocksEquiv k m' hs_perp_pos hσZ_sqrt_pos
  let f_blk := LogConcaveEntropy278.Affine.transform Lf 0 fU_star
  let g_blk := LogConcaveEntropy278.Affine.transform Lg 0 fZ_star
  have hf_blk : IsotropicLogConcave f_blk := whitenBlocks_isotropic hfU_log hfU_m hv_perp_U hσU_pos hcov_U
  have hg_blk : IsotropicLogConcave g_blk := whitenBlocks_isotropic hfZ_log hfZ_m hv_perp_U hσZ_pos hcov_Z'
  have hf_blk_e : IsEvenDensity f_blk := even_transform_linear Lf hfU_e
  have hg_blk_e : IsEvenDensity g_blk := even_transform_linear Lg hfZ_e
  have hdH_blk : d / 32 ≤ diffEntropy g_blk - diffEntropy f_blk := by
    rw [whitenBlocks_diffEntropy hfZ_log hs_perp_pos hσZ_sqrt_pos,
      whitenBlocks_diffEntropy hfU_log hs_perp_pos hσU_sqrt_pos]
    have hlog_sub : Real.log σZ - Real.log σU = (1 / 2 : ℝ) * Real.log (σZ_sq / σU_sq) := by
      rw [← Real.log_div hσZ_sqrt_pos.ne' hσU_sqrt_pos.ne',
        show σZ / σU = Real.sqrt (σZ_sq / σU_sq) from (Real.sqrt_div hσZ_pos.le σU_sq).symm,
        Real.log_sqrt (div_pos hσZ_pos hσU_pos).le]
      ring
    have hlog_abs : |Real.log (σZ_sq / σU_sq)| ≤ 864 * a * b := by
      have h1 := abs_log_div_le hσZ_pos hσU_pos
      have hmin_ge : (1 : ℝ) / 32 ≤ min σZ_sq σU_sq := le_min hσZ_ge (by linarith)
      calc |Real.log (σZ_sq / σU_sq)|
          ≤ |σZ_sq - σU_sq| / min σZ_sq σU_sq := h1
        _ ≤ (27 * a * b) / (1 / 32) := div_le_div₀ (by positivity) hσZ_diff (by norm_num) hmin_ge
        _ = 864 * a * b := by ring
    have hlog_le : Real.log σZ - Real.log σU ≤ 432 * a * b := by
      rw [hlog_sub]
      have h2 := (abs_le.mp hlog_abs).2
      linarith
    have hloss : (k : ℝ) * (Real.log σZ - Real.log σU) ≤ d / 32 := by
      have h432 : 432 * a ≤ 1 / 32 := by linarith
      calc (k : ℝ) * (Real.log σZ - Real.log σU)
          ≤ (k : ℝ) * (432 * a * b) := mul_le_mul_of_nonneg_left hlog_le hk_pos.le
        _ = (432 * a) * d := by dsimp only [d]; ring
        _ ≤ (1 / 32) * d := mul_le_mul_of_nonneg_right h432 hd_pos.le
        _ = d / 32 := by ring
    linarith
  let Φ_blk : (Fin k → Vec m' × ℝ) → Vec (k * m' + k) × Vec (k * m' + k) :=
    fun u => (Lf (blocksEquiv k m' u), Lg (blocksEquiv k m' (T_all k m' a u)))
  have hLf_cont : Continuous (Lf : Vec (k * m' + k) → Vec (k * m' + k)) :=
    Lf.toContinuousLinearEquiv.continuous
  have hLg_cont : Continuous (Lg : Vec (k * m' + k) → Vec (k * m' + k)) :=
    Lg.toContinuousLinearEquiv.continuous
  have hΦ_meas : Measurable Φ_blk :=
    (hLf_cont.measurable.comp (blocksEquiv k m').measurable).prodMk
      (hLg_cont.measurable.comp ((blocksEquiv k m').measurable.comp (T_all_measurable k m' a)))
  let π_blk := μU_star.map Φ_blk
  have : IsProbabilityMeasure π_blk := isProb_map hΦ_meas.aemeasurable
  have hmap_blocks_U : μU_star.map (blocksEquiv k m') =
      LogConcaveEntropy278.densityMeasure volume fU_star := by
    ext A hA
    dsimp only [μU_star, LogConcaveEntropy278.densityMeasure]
    rw [Measure.map_apply (blocksEquiv k m').measurable hA,
      withDensity_apply _ ((blocksEquiv k m').measurable hA), withDensity_apply _ hA,
      ← lintegral_indicator ((blocksEquiv k m').measurable hA), ← lintegral_indicator hA]
    have hcomp := (measurePreserving_blocksEquiv k m').lintegral_comp
      (f := A.indicator (fun x => ENNReal.ofReal (fU_star x)))
      ((hfU_log.upper.measurable.ennreal_ofReal).indicator hA)
    rw [← hcomp]
    refine lintegral_congr fun u => ?_
    by_cases hu : blocksEquiv k m' u ∈ A
    · have hpre : u ∈ (blocksEquiv k m') ⁻¹' A := hu
      rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hu]
      simp only [fU_star, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    · have hpre : u ∉ (blocksEquiv k m') ⁻¹' A := hu
      rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hu]
  have hmap_blocks_Z : μZ_star.map (blocksEquiv k m') =
      LogConcaveEntropy278.densityMeasure volume fZ_star := by
    ext A hA
    dsimp only [μZ_star, LogConcaveEntropy278.densityMeasure]
    rw [Measure.map_apply (blocksEquiv k m').measurable hA,
      withDensity_apply _ ((blocksEquiv k m').measurable hA), withDensity_apply _ hA,
      ← lintegral_indicator ((blocksEquiv k m').measurable hA), ← lintegral_indicator hA]
    have hcomp := (measurePreserving_blocksEquiv k m').lintegral_comp
      (f := A.indicator (fun x => ENNReal.ofReal (fZ_star x)))
      ((hfZ_log.upper.measurable.ennreal_ofReal).indicator hA)
    rw [← hcomp]
    refine lintegral_congr fun u' => ?_
    by_cases hu : blocksEquiv k m' u' ∈ A
    · have hpre : u' ∈ (blocksEquiv k m') ⁻¹' A := hu
      rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hu]
      simp only [fZ_star, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    · have hpre : u' ∉ (blocksEquiv k m') ⁻¹' A := hu
      rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hu]
  have hπ_blk : IsCoupling π_blk f_blk (LogConcaveEntropy278.densityMeasure volume g_blk) := by
    refine ⟨inferInstance, ?_, ?_⟩
    · dsimp only [π_blk]
      rw [Measure.map_map continuous_fst.measurable hΦ_meas]
      have hLf0 : Measurable (fun x : Vec (k * m' + k) => Lf x + 0) :=
        (hLf_cont.add continuous_const).measurable
      have hcomp : Prod.fst ∘ Φ_blk = (fun x => Lf x + 0) ∘ (blocksEquiv k m') := by
        funext u; simp [Φ_blk]
      rw [hcomp, ← Measure.map_map hLf0 (blocksEquiv k m').measurable, hmap_blocks_U]
      exact LogConcaveEntropy278.Affine.map_withDensity Lf 0 hfU_log.law
    · dsimp only [π_blk]
      rw [Measure.map_map continuous_snd.measurable hΦ_meas]
      have hLg0 : Measurable (fun x : Vec (k * m' + k) => Lg x + 0) :=
        (hLg_cont.add continuous_const).measurable
      have hcomp : Prod.snd ∘ Φ_blk = (fun x => Lg x + 0) ∘ (blocksEquiv k m' ∘ T_all k m' a) := by
        funext u; simp [Φ_blk]
      rw [hcomp, ← Measure.map_map hLg0 ((blocksEquiv k m').measurable.comp (T_all_measurable k m' a)),
        ← Measure.map_map (blocksEquiv k m').measurable (T_all_measurable k m' a),
        hmap_FU_FZ, hmap_blocks_Z]
      exact LogConcaveEntropy278.Affine.map_withDensity Lg 0 hfZ_log.law
  have hrange_blk : ∀ᵐ z ∂π_blk, InRange (diagLastProj (k * m') k) (z.2 - z.1) := by
    dsimp only [π_blk]
    have hrm : MeasurableSet {z : Vec (k * m' + k) × Vec (k * m' + k) |
        InRange (diagLastProj (k * m') k) (z.2 - z.1)} :=
      (isClosed_eq ((diagLastProj (k * m') k).mulVecLin.continuous_of_finiteDimensional.comp
        (continuous_snd.sub continuous_fst)) (continuous_snd.sub continuous_fst)).measurableSet
    rw [ae_map_iff hΦ_meas.aemeasurable hrm]
    refine Filter.Eventually.of_forall fun u => ?_
    rw [inRange_diagLastProj_iff]
    intro idx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
    change Lg (blocksEquiv k m' (T_all k m' a u)) (Fin.castAdd k (finProdFinEquiv (i, j))) -
      Lf (blocksEquiv k m' u) (Fin.castAdd k (finProdFinEquiv (i, j))) = 0
    have hlt : (Fin.castAdd k (finProdFinEquiv (i, j))).val < k * m' := by
      simp only [Fin.val_castAdd]; exact (finProdFinEquiv (i, j)).isLt
    simp only [Lf, Lg, whitenBlocksEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      hlt, ↓reduceIte, blocksEquiv_apply_castAdd, T_all, sub_self]
  have hinv_diff : |σZ⁻¹ - σU⁻¹| ≤ 1728 * a * b := by
    have hprod_pos : 0 < σU * σZ * (σU + σZ) :=
      mul_pos (mul_pos hσU_sqrt_pos hσZ_sqrt_pos) (add_pos hσU_sqrt_pos hσZ_sqrt_pos)
    have hprod_ge : (1 : ℝ) / 64 ≤ σU * σZ * (σU + σZ) := by
      have h1 : (1 : ℝ) / 24 ≤ σU * σZ := by nlinarith
      have h2 : (5 : ℝ) / 12 ≤ σU + σZ := by linarith
      nlinarith
    have hfrac : |σZ⁻¹ - σU⁻¹| = |σZ_sq - σU_sq| / (σU * σZ * (σU + σZ)) := by
      have heq : σZ⁻¹ - σU⁻¹ = -(σZ_sq - σU_sq) / (σU * σZ * (σU + σZ)) := by
        have h1 : σZ ^ 2 = σZ_sq := Real.sq_sqrt hσZ_pos.le
        have h2 : σU ^ 2 = σU_sq := Real.sq_sqrt hσU_pos.le
        field_simp [hσU_sqrt_pos.ne', hσZ_sqrt_pos.ne', (show σU + σZ ≠ 0 by linarith)]
        nlinarith
      rw [heq, abs_div, abs_neg, abs_of_pos hprod_pos]
    rw [hfrac]
    calc |σZ_sq - σU_sq| / (σU * σZ * (σU + σZ))
        ≤ (27 * a * b) / (1 / 64) := div_le_div₀ (by positivity) hσZ_diff (by norm_num) hprod_ge
      _ = 1728 * a * b := by ring
  have hnorm_split : ∀ u ∈ condSetU k m' a,
      euclidNorm ((Φ_blk u).2 - (Φ_blk u).1) ≤
        6 * Real.sqrt (∑ i : Fin k, (T_chord m' a (u i).1 (u i).2 - (u i).2) ^ 2) +
          6912 * Real.sqrt (k : ℝ) * a * b := by
    intro u hu
    have hsq_eq : euclidNormSq ((Φ_blk u).2 - (Φ_blk u).1) =
        ∑ i : Fin k, (σZ⁻¹ * (T_chord m' a (u i).1 (u i).2 - (u i).2) +
          (σZ⁻¹ - σU⁻¹) * (u i).2) ^ 2 := by
      unfold euclidNormSq
      rw [Fin.sum_univ_add]
      have h1 : (∑ idx : Fin (k * m'), ((Φ_blk u).2 - (Φ_blk u).1) (Fin.castAdd k idx) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
        have hlt : (Fin.castAdd k (finProdFinEquiv (i, j))).val < k * m' := by
          simp only [Fin.val_castAdd]; exact (finProdFinEquiv (i, j)).isLt
        simp only [Pi.sub_apply, Φ_blk, Lf, Lg, whitenBlocksEquiv, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceIte, blocksEquiv_apply_castAdd, T_all,
          sub_self, zero_pow (by norm_num : 2 ≠ 0)]
      have h2 : (∑ i : Fin k, ((Φ_blk u).2 - (Φ_blk u).1) (Fin.natAdd (k * m') i) ^ 2) =
          ∑ i : Fin k, (σZ⁻¹ * (T_chord m' a (u i).1 (u i).2 - (u i).2) +
            (σZ⁻¹ - σU⁻¹) * (u i).2) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnlt : ¬ (Fin.natAdd (k * m') i).val < k * m' := by simp
        simp only [Pi.sub_apply, Φ_blk, Lf, Lg, whitenBlocksEquiv, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, hnlt, ↓reduceIte, blocksEquiv_apply_natAdd, T_all]
        ring
      rw [h1, zero_add, h2]
    unfold euclidNorm
    rw [hsq_eq]
    have htri := sqrt_sum_add_sq_le
      (fun i : Fin k => σZ⁻¹ * (T_chord m' a (u i).1 (u i).2 - (u i).2))
      (fun i : Fin k => (σZ⁻¹ - σU⁻¹) * (u i).2)
    have hpart1 : Real.sqrt (∑ i : Fin k, (σZ⁻¹ * (T_chord m' a (u i).1 (u i).2 - (u i).2)) ^ 2) ≤
        6 * Real.sqrt (∑ i : Fin k, (T_chord m' a (u i).1 (u i).2 - (u i).2) ^ 2) := by
      have hinv6 : σZ⁻¹ ≤ 6 := by rw [inv_le_comm₀ hσZ_sqrt_pos (by norm_num)]; linarith
      have hfactor : (∑ i : Fin k, (σZ⁻¹ * (T_chord m' a (u i).1 (u i).2 - (u i).2)) ^ 2) =
          σZ⁻¹ ^ 2 * ∑ i : Fin k, (T_chord m' a (u i).1 (u i).2 - (u i).2) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hσZ_sqrt_pos).le]
      exact mul_le_mul_of_nonneg_right hinv6 (Real.sqrt_nonneg _)
    have hpart2 : Real.sqrt (∑ i : Fin k, ((σZ⁻¹ - σU⁻¹) * (u i).2) ^ 2) ≤
        6912 * Real.sqrt (k : ℝ) * a * b := by
      have hterm : ∀ i : Fin k, ((σZ⁻¹ - σU⁻¹) * (u i).2) ^ 2 ≤ (6912 * a * b) ^ 2 := by
        intro i
        have hz4 : |(u i).2| ≤ 4 :=
          ((fromYZ_mem_cutCube_iff m' (u i).1 (u i).2).mpr ⟨(hu.1 i).2.1, (hu.1 i).2.2⟩).2
        have habs : |(σZ⁻¹ - σU⁻¹) * (u i).2| ≤ 6912 * a * b := by
          rw [abs_mul]
          calc |σZ⁻¹ - σU⁻¹| * |(u i).2|
              ≤ (1728 * a * b) * 4 := mul_le_mul hinv_diff hz4 (abs_nonneg _) (by positivity)
            _ = 6912 * a * b := by ring
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc Real.sqrt (∑ i : Fin k, ((σZ⁻¹ - σU⁻¹) * (u i).2) ^ 2)
          ≤ Real.sqrt (∑ _i : Fin k, (6912 * a * b) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hterm i)
        _ = Real.sqrt ((k : ℝ) * (6912 * a * b) ^ 2) := by simp
        _ = Real.sqrt (k : ℝ) * (6912 * a * b) := by
            rw [Real.sqrt_mul hk_pos.le, Real.sqrt_sq (by positivity)]
        _ = 6912 * Real.sqrt (k : ℝ) * a * b := by ring
    linarith
  have hLinf_blk : ∀ᵐ z ∂π_blk, euclidNorm (z.2 - z.1) ≤ 8000 * a * Real.sqrt (1 + d) := by
    dsimp only [π_blk]
    have hdm : MeasurableSet {z : Vec (k * m' + k) × Vec (k * m' + k) |
        euclidNorm (z.2 - z.1) ≤ 8000 * a * Real.sqrt (1 + d)} :=
      (isClosed_le (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)) continuous_const).measurableSet
    rw [ae_map_iff hΦ_meas.aemeasurable hdm]
    filter_upwards [hae_Ustar] with u hu
    have hsp := hnorm_split u hu
    have hsum_sq : (∑ i : Fin k, (T_chord m' a (u i).1 (u i).2 - (u i).2) ^ 2) ≤
        2000 * a ^ 2 * (1 + d) := by
      have hterm : ∀ i : Fin k, (T_chord m' a (u i).1 (u i).2 - (u i).2) ^ 2 ≤
          a * H_ramp a (B_exc m' a (u i).1 (u i).2) := by
        intro i
        have hbd := T_chord_sub_bound ha (hu.1 i)
        rw [B_exc_T_chord ha (hu.1 i)] at hbd
        rw [← sq_abs, sq]
        exact mul_le_mul hbd.1 hbd.2.1 (abs_nonneg _) ha.le
      calc (∑ i : Fin k, (T_chord m' a (u i).1 (u i).2 - (u i).2) ^ 2)
          ≤ ∑ i : Fin k, a * H_ramp a (B_exc m' a (u i).1 (u i).2) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = a * ∑ i : Fin k, H_ramp a (B_exc m' a (u i).1 (u i).2) := (Finset.mul_sum _ _ _).symm
        _ ≤ a * M_cut k m' a := mul_le_mul_of_nonneg_left hu.2 ha.le
        _ = 2000 * a ^ 2 * (1 + d) := by unfold M_cut; dsimp only [d, b]; ring
    have h1 : 6 * Real.sqrt (∑ i : Fin k, (T_chord m' a (u i).1 (u i).2 - (u i).2) ^ 2) ≤
        270 * a * Real.sqrt (1 + d) := by
      have hsq2000 : Real.sqrt 2000 ≤ 45 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 45)]; exact Real.sqrt_le_sqrt (by norm_num)
      calc 6 * Real.sqrt (∑ i : Fin k, (T_chord m' a (u i).1 (u i).2 - (u i).2) ^ 2)
          ≤ 6 * Real.sqrt (2000 * a ^ 2 * (1 + d)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_sq) (by norm_num)
        _ = 6 * Real.sqrt 2000 * a * Real.sqrt (1 + d) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq ha.le]; ring
        _ ≤ 6 * 45 * a * Real.sqrt (1 + d) := by
            have : 0 ≤ a * Real.sqrt (1 + d) := by positivity
            nlinarith
        _ = 270 * a * Real.sqrt (1 + d) := by ring
    have h2 : 6912 * Real.sqrt (k : ℝ) * a * b ≤ 6912 * a * Real.sqrt (1 + d) := by
      have hkb_le : Real.sqrt (k : ℝ) * b ≤ Real.sqrt (1 + d) := by
        have hsq : (Real.sqrt (k : ℝ) * b) ^ 2 ≤ 1 + d := by
          rw [mul_pow, Real.sq_sqrt hk_pos.le]
          have hb1 : b ≤ 1 := by linarith
          have : (k : ℝ) * b ^ 2 ≤ d := by dsimp only [d]; nlinarith
          linarith
        calc Real.sqrt (k : ℝ) * b = Real.sqrt ((Real.sqrt (k : ℝ) * b) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (1 + d) := Real.sqrt_le_sqrt hsq
      have : 0 ≤ 6912 * a := by positivity
      calc 6912 * Real.sqrt (k : ℝ) * a * b = (6912 * a) * (Real.sqrt (k : ℝ) * b) := by ring
        _ ≤ (6912 * a) * Real.sqrt (1 + d) := mul_le_mul_of_nonneg_left hkb_le this
        _ = 6912 * a * Real.sqrt (1 + d) := by ring
    have h3 : 270 * a * Real.sqrt (1 + d) + 6912 * a * Real.sqrt (1 + d) ≤ 8000 * a * Real.sqrt (1 + d) := by
      have : 0 ≤ a * Real.sqrt (1 + d) := by positivity
      linarith
    exact hsp.trans (by linarith)
  have hL1_blk : (∫ z, euclidNorm (z.2 - z.1) ∂π_blk) ≤ 8000 * a * d := by
    dsimp only [π_blk]
    have hmeas_en : AEStronglyMeasurable
        (fun z : Vec (k * m' + k) × Vec (k * m' + k) => euclidNorm (z.2 - z.1)) (μU_star.map Φ_blk) :=
      (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
    rw [integral_map hΦ_meas.aemeasurable hmeas_en]
    have hdom_u : ∀ᵐ u ∂μU_star,
        euclidNorm ((Φ_blk u).2 - (Φ_blk u).1) ≤
          (∑ i : Fin k, {v : Fin k → Vec m' × ℝ | 0 < B_exc m' a (v i).1 (v i).2}.indicator
            (fun _ => 6 * a) u) + 6912 * Real.sqrt (k : ℝ) * a * b := by
      filter_upwards [hae_Ustar] with u hu
      have hsp := hnorm_split u hu
      have hsq_abs : Real.sqrt (∑ i : Fin k, (T_chord m' a (u i).1 (u i).2 - (u i).2) ^ 2) ≤
          ∑ i : Fin k, |T_chord m' a (u i).1 (u i).2 - (u i).2| := sqrt_sum_sq_le_sum_abs _
      have h6sum : 6 * (∑ i : Fin k, |T_chord m' a (u i).1 (u i).2 - (u i).2|) ≤
          ∑ i : Fin k, {v : Fin k → Vec m' × ℝ | 0 < B_exc m' a (v i).1 (v i).2}.indicator
            (fun _ => 6 * a) u := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hbd := T_chord_sub_bound ha (hu.1 i)
        by_cases hB : 0 < B_exc m' a (u i).1 (u i).2
        · rw [Set.indicator_of_mem (show u ∈ {v | 0 < B_exc m' a (v i).1 (v i).2} from hB)]
          linarith [hbd.1]
        · have hB0 : B_exc m' a (u i).1 (u i).2 = 0 :=
            le_antisymm (not_lt.mp hB) (B_exc_nonneg m' a _ _)
          rw [hbd.2.2 hB0, sub_self, abs_zero, mul_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) u
      linarith
    have hint_lhs : Integrable (fun u => euclidNorm ((Φ_blk u).2 - (Φ_blk u).1)) μU_star := by
      refine (integrable_const (8000 * a * Real.sqrt (1 + d))).mono'
        ((continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).measurable.comp hΦ_meas).aestronglyMeasurable ?_
      have hinf_u : ∀ᵐ u ∂μU_star, euclidNorm ((Φ_blk u).2 - (Φ_blk u).1) ≤ 8000 * a * Real.sqrt (1 + d) := by
        have hdm : MeasurableSet {z : Vec (k * m' + k) × Vec (k * m' + k) |
            euclidNorm (z.2 - z.1) ≤ 8000 * a * Real.sqrt (1 + d)} :=
          (isClosed_le (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)) continuous_const).measurableSet
        exact (ae_map_iff hΦ_meas.aemeasurable hdm).mp hLinf_blk
      filter_upwards [hinf_u] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (euclidNorm_nonneg _)]; exact hu
    have hint_term : ∀ i : Fin k,
        Integrable ({v : Fin k → Vec m' × ℝ | 0 < B_exc m' a (v i).1 (v i).2}.indicator (fun _ => 6 * a))
          μU_star := fun i =>
      (integrable_const (6 * a)).indicator
        (isOpen_lt continuous_const ((B_exc_continuous m' a).comp (continuous_apply i))).measurableSet
    have hint_rhs : Integrable (fun u =>
        (∑ i : Fin k, {v : Fin k → Vec m' × ℝ | 0 < B_exc m' a (v i).1 (v i).2}.indicator
          (fun _ => 6 * a) u) + 6912 * Real.sqrt (k : ℝ) * a * b) μU_star :=
      (integrable_finsetSum Finset.univ fun i _ => hint_term i).add (integrable_const _)
    have hmono := integral_mono_ae hint_lhs hint_rhs hdom_u
    rw [integral_add (integrable_finsetSum Finset.univ fun i _ => hint_term i) (integrable_const _),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      integral_finsetSum Finset.univ fun i _ => hint_term i] at hmono
    have hsum_le : (∑ i : Fin k, ∫ u, {v : Fin k → Vec m' × ℝ | 0 < B_exc m' a (v i).1 (v i).2}.indicator
        (fun _ => 6 * a) u ∂μU_star) ≤ 18 * a * d := by
      have ht : ∀ i : Fin k, (∫ u, {v : Fin k → Vec m' × ℝ | 0 < B_exc m' a (v i).1 (v i).2}.indicator
          (fun _ => 6 * a) u ∂μU_star) ≤ 18 * a * b := by
        intro i
        have hEm : MeasurableSet {v : Fin k → Vec m' × ℝ | 0 < B_exc m' a (v i).1 (v i).2} :=
          (isOpen_lt continuous_const ((B_exc_continuous m' a).comp (continuous_apply i))).measurableSet
        rw [integral_indicator hEm, setIntegral_const, smul_eq_mul]
        have hpr : μU_star.real {v | 0 < B_exc m' a (v i).1 (v i).2} ≤ 3 * b :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hprob_move i)).trans
            (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
        calc μU_star.real {v | 0 < B_exc m' a (v i).1 (v i).2} * (6 * a)
            ≤ (3 * b) * (6 * a) := mul_le_mul_of_nonneg_right hpr (by positivity)
          _ = 18 * a * b := by ring
      calc (∑ i : Fin k, _) ≤ ∑ _i : Fin k, 18 * a * b := Finset.sum_le_sum fun i _ => ht i
        _ = 18 * a * d := by simp [d]; ring
    have hsqk_le_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (k : ℝ) := Real.sqrt_sq hk_pos.le
    have h6912 : 6912 * Real.sqrt (k : ℝ) * a * b ≤ 6912 * a * d := by
      have : 0 ≤ 6912 * a * b := by positivity
      calc 6912 * Real.sqrt (k : ℝ) * a * b = Real.sqrt (k : ℝ) * (6912 * a * b) := by ring
        _ ≤ (k : ℝ) * (6912 * a * b) := mul_le_mul_of_nonneg_right hsqk_le_k this
        _ = 6912 * a * d := by dsimp only [d]; ring
    have h8000 : 18 * a * d + 6912 * a * d ≤ 8000 * a * d := by
      have had : 0 ≤ a * d := mul_nonneg ha.le hd_pos.le
      calc 18 * a * d + 6912 * a * d = 6930 * (a * d) := by ring
        _ ≤ 8000 * (a * d) := by linarith
        _ = 8000 * a * d := by ring
    linarith
  exact ⟨f_blk, g_blk, π_blk, hf_blk, hf_blk_e, hg_blk, hg_blk_e, hπ_blk,
    hrange_blk, hLinf_blk, hL1_blk, hdH_blk⟩

/-- Unwhitened entropy gain for the conditioned `k`-block law:
`diffEntropy fZ_star - diffEntropy fU_star ≥ k * b / 16`. -/
private theorem kblock_small_entropy_gain {k m' : ℕ} {a ZA : ℝ} (ha : 0 < a)
    (hb100 : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100)
    (hZA_pos : 0 < ZA) (hZA_le : ZA ≤ 1)
    (hμZ1_prob : IsProbabilityMeasure (LogConcaveEntropy278.densityMeasure (volume.prod volume) (pZ1 m' a)))
    (hae_μZ_supp : ∀ᵐ u' ∂(Measure.pi fun _ : Fin k =>
        LogConcaveEntropy278.densityMeasure (volume.prod volume) (pZ1 m' a)),
      ∀ i : Fin k, u' i ∈ suppZ1 m' a)
    (hE_sumB : (∫⁻ u' : Fin k → Vec m' × ℝ,
        ENNReal.ofReal (∑ i : Fin k, B_exc m' a (u' i).1 (u' i).2)
        ∂(Measure.pi fun _ : Fin k =>
          LogConcaveEntropy278.densityMeasure (volume.prod volume) (pZ1 m' a))) ≤
        ENNReal.ofReal (4 * a * ((k : ℝ) * (a * Real.sqrt ((m' + 1 : ℕ) : ℝ)))))
    (hwd_FZ : (blocksMeasure k m').withDensity
        (fun u' => ENNReal.ofReal (if u' ∈ condSetZ k m' a then ZA⁻¹ * prodBlock k m' (pZ1 m' a) u' else 0)) =
      ENNReal.ofReal ZA⁻¹ •
        (Measure.pi fun _ : Fin k =>
          LogConcaveEntropy278.densityMeasure (volume.prod volume) (pZ1 m' a)).restrict (condSetZ k m' a))
    (hFU_mass : (∫ u, (if u ∈ condSetU k m' a then ZA⁻¹ * prodBlock k m' (pU1 m' a) u else 0)
        ∂blocksMeasure k m') = 1)
    (hFZ_mass : (∫ u', (if u' ∈ condSetZ k m' a then ZA⁻¹ * prodBlock k m' (pZ1 m' a) u' else 0)
        ∂blocksMeasure k m') = 1)
    (hFZ_int : Integrable (fun u' => if u' ∈ condSetZ k m' a then ZA⁻¹ * prodBlock k m' (pZ1 m' a) u' else 0)
        (blocksMeasure k m'))
    (hFZ_meas : Measurable (fun u' => if u' ∈ condSetZ k m' a then ZA⁻¹ * prodBlock k m' (pZ1 m' a) u' else 0)) :
    let b := a * Real.sqrt ((m' + 1 : ℕ) : ℝ)
    let d := (k : ℝ) * b
    let FU_star : (Fin k → Vec m' × ℝ) → ℝ := fun u =>
      if u ∈ condSetU k m' a then ZA⁻¹ * prodBlock k m' (pU1 m' a) u else 0
    let FZ_star : (Fin k → Vec m' × ℝ) → ℝ := fun u' =>
      if u' ∈ condSetZ k m' a then ZA⁻¹ * prodBlock k m' (pZ1 m' a) u' else 0
    d / 16 ≤ diffEntropy (FZ_star ∘ (blocksEquiv k m').symm) -
      diffEntropy (FU_star ∘ (blocksEquiv k m').symm) := by
  intro b d FU_star FZ_star
  let μZ1 : Measure (Vec m' × ℝ) := LogConcaveEntropy278.densityMeasure (volume.prod volume) (pZ1 m' a)
  let μZ : Measure (Fin k → Vec m' × ℝ) := Measure.pi fun _ : Fin k => μZ1
  let μZ_star := (blocksMeasure k m').withDensity (fun u' => ENNReal.ofReal (FZ_star u'))
  let fU_star := FU_star ∘ (blocksEquiv k m').symm
  let fZ_star := FZ_star ∘ (blocksEquiv k m').symm
  have hV_pos : 0 < Va m' a := Va_pos m' ha.le hb100
  have hFZ_int' : Integrable FZ_star (blocksMeasure k m') := hFZ_int
  have hFZ_mass' : (∫ u', FZ_star u' ∂blocksMeasure k m') = 1 := hFZ_mass
  have hFZ_meas' : Measurable FZ_star := hFZ_meas
  have hFU_mass' : (∫ u, FU_star u ∂blocksMeasure k m') = 1 := hFU_mass
  have hFZ_nn : ∀ u', 0 ≤ FZ_star u' := fun u' => by
    dsimp only [FZ_star]; split_ifs
    · exact mul_nonneg (inv_pos.mpr hZA_pos).le (Finset.prod_nonneg fun i _ => pZ1_nonneg m' ha hb100 _)
    · exact le_rfl
  have hlog_nn : ∀ p : Vec m' × ℝ, 0 ≤ -(Real.log (S_deriv m' a p.1 p.2)) := fun p =>
    neg_nonneg.mpr (Real.log_nonpos (S'_1d_nonneg ha _ _ _) (S'_1d_le_one ha _ _ _))
  -- Single-block integrability of `-log(S_deriv) * pZ1` (reused 3 times):
  have h1_int : Integrable (fun p : Vec m' × ℝ =>
      -(Real.log (S_deriv m' a p.1 p.2)) * pZ1 m' a p) (volume.prod volume) := by
    let S : Set (Vec m' × ℝ) := blockBase m' a ×ˢ Set.Icc (-4 - a) (4 + a)
    have hS_comp : IsCompact S := (blockBase_compact m' ha.le).prod isCompact_Icc
    have hindS : (fun p : Vec m' × ℝ => -(Real.log (S_deriv m' a p.1 p.2)) * pZ1 m' a p) =
        S.indicator (fun p => (Va m' a)⁻¹ * (-(S_deriv m' a p.1 p.2 * Real.log (S_deriv m' a p.1 p.2)))) := by
      funext p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp, pZ1, if_pos hp.1]; ring
      · rw [Set.indicator_of_notMem hp]
        unfold pZ1; by_cases hy : p.1 ∈ blockBase m' a
        · simp only [hy, ↓reduceIte]
          have hz_out : ¬ (chordL m' p.1 - a ≤ p.2 ∧ p.2 ≤ chordR m' p.1 + a) := by
            intro h; apply hp
            have hL4 : -4 ≤ chordL m' p.1 := le_max_right _ _
            have hR4 : chordR m' p.1 ≤ 4 := min_le_right _ _
            exact ⟨hy, by linarith [h.1], by linarith [h.2]⟩
          rw [S_deriv_eq_zero_of_not_mem ha hz_out, mul_zero, mul_zero]
        · simp [hy]
    rw [hindS]
    exact ((continuous_const.mul
      (Real.continuous_mul_log.comp (S_deriv_continuous m' a)).neg).continuousOn.integrableOn_compact
      hS_comp).integrable_indicator hS_comp.isClosed.measurableSet
  -- Compute `diffEntropy fU_star = log (ZA * (Va m' a)^k)`:
  have hEntU : diffEntropy fU_star = Real.log (ZA * (Va m' a) ^ k) := by
    rw [diffEntropy_of_blocks]
    have hfn : (fun u => FU_star u * Real.log (FU_star u)) =
        fun u => -Real.log (ZA * (Va m' a) ^ k) * FU_star u := by
      funext u
      by_cases hu : u ∈ condSetU k m' a
      · have hval : FU_star u = (ZA * (Va m' a) ^ k)⁻¹ := by
          simp only [FU_star, if_pos hu, prodBlock]
          have h1 : ∀ i : Fin k, pU1 m' a (u i) = (Va m' a)⁻¹ := fun i => by simp [pU1, hu.1 i]
          simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, mul_inv]
        rw [hval, Real.log_inv]; ring
      · simp [FU_star, hu]
    rw [hfn, integral_const_mul, hFU_mass']; ring
  -- Integrability of `-log(S_deriv (u' i)) * FZ_star u'` for each `i`:
  have hint_neg_i : ∀ i : Fin k,
      Integrable (fun u' => -(Real.log (S_deriv m' a (u' i).1 (u' i).2)) * FZ_star u')
        (blocksMeasure k m') := by
    intro i
    have hdom_int : Integrable (fun u' : Fin k → Vec m' × ℝ =>
        ZA⁻¹ * ∏ j : Fin k, if j = i then (-(Real.log (S_deriv m' a (u' j).1 (u' j).2)) * pZ1 m' a (u' j))
          else pZ1 m' a (u' j)) (blocksMeasure k m') :=
      (Integrable.fintype_prod
        (f := fun j p => if j = i then -(Real.log (S_deriv m' a p.1 p.2)) * pZ1 m' a p else pZ1 m' a p)
        fun j => by
          by_cases h : j = i
          · simp only [h, ↓reduceIte]; exact h1_int
          · simp only [h, ↓reduceIte]; exact pZ1_integrable m' ha hb100).const_mul ZA⁻¹
    refine hdom_int.mono'
      (((Real.measurable_log.comp ((S_deriv_continuous m' a).measurable.comp (measurable_pi_apply i))).neg.mul
        hFZ_meas).aestronglyMeasurable) (.of_forall fun u' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hlog_nn _) (hFZ_nn u'))]
    have hprod_eq : (∏ j : Fin k, if j = i then -(Real.log (S_deriv m' a (u' j).1 (u' j).2)) * pZ1 m' a (u' j)
        else pZ1 m' a (u' j)) =
        -(Real.log (S_deriv m' a (u' i).1 (u' i).2)) * prodBlock k m' (pZ1 m' a) u' := by
      unfold prodBlock
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => pZ1 m' a (u' j)) (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [hprod_eq]
    dsimp only [FZ_star]
    by_cases hu : u' ∈ condSetZ k m' a
    · rw [if_pos hu]; exact le_of_eq (by ring)
    · rw [if_neg hu, mul_zero]
      exact mul_nonneg (inv_pos.mpr hZA_pos).le (mul_nonneg (hlog_nn _)
        (Finset.prod_nonneg fun j _ => pZ1_nonneg m' ha hb100 _))
  -- Express `diffEntropy fZ_star - diffEntropy fU_star = ∑ i, ∫ (-log (S_deriv (u' i))) * FZ_star u'`:
  have hEntZ_diff : diffEntropy fZ_star - diffEntropy fU_star =
      ∑ i : Fin k, ∫ u', -(Real.log (S_deriv m' a (u' i).1 (u' i).2)) * FZ_star u'
        ∂blocksMeasure k m' := by
    rw [diffEntropy_of_blocks, hEntU]
    have hfn : (fun u' => FZ_star u' * Real.log (FZ_star u')) =
        fun u' => (-Real.log (ZA * (Va m' a) ^ k) * FZ_star u') +
          ∑ i : Fin k, -(-(Real.log (S_deriv m' a (u' i).1 (u' i).2)) * FZ_star u') := by
      funext u'
      rcases (hFZ_nn u').eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hu : u' ∈ condSetZ k m' a := by
          by_contra hn; simp [FZ_star, hn] at hpos
        have hS_pos : ∀ i : Fin k, 0 < S_deriv m' a (u' i).1 (u' i).2 := by
          intro i
          by_contra hle; push Not at hle
          have hS0 : S_deriv m' a (u' i).1 (u' i).2 = 0 := le_antisymm hle (S'_1d_nonneg ha _ _ _)
          have hp0 : pZ1 m' a (u' i) = 0 := by simp [pZ1, hS0]
          have hprod0 : prodBlock k m' (pZ1 m' a) u' = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) hp0
          simp [FZ_star, hu, hprod0] at hpos
        have hval : FZ_star u' = (ZA * (Va m' a) ^ k)⁻¹ * ∏ i : Fin k, S_deriv m' a (u' i).1 (u' i).2 := by
          simp only [FZ_star, if_pos hu, prodBlock]
          have h1 : ∀ i : Fin k, pZ1 m' a (u' i) = (Va m' a)⁻¹ * S_deriv m' a (u' i).1 (u' i).2 :=
            fun i => by simp [pZ1, (hu.1 i).1]
          simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, inv_pow, mul_inv]
          ring
        rw [hval, Real.log_mul (inv_pos.mpr (by positivity)).ne'
            (Finset.prod_pos fun i _ => hS_pos i).ne',
          Real.log_inv, Real.log_prod fun i _ => (hS_pos i).ne', ← hval, mul_add,
          Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ => by ring
    have hint_pos_i : ∀ i : Fin k,
        Integrable (fun u' => -(-(Real.log (S_deriv m' a (u' i).1 (u' i).2)) * FZ_star u'))
          (blocksMeasure k m') := fun i => (hint_neg_i i).neg
    rw [hfn, integral_add (hFZ_int'.const_mul _)
        (integrable_finsetSum Finset.univ fun i _ => hint_pos_i i),
      integral_const_mul, hFZ_mass', mul_one,
      integral_finsetSum Finset.univ fun i _ => hint_pos_i i]
    simp_rw [integral_neg]
    rw [Finset.sum_neg_distrib]
    ring
  rw [hEntZ_diff]
  -- Bound each block `i`'s contribution from below by `b / 16`!
  have hterm_ge : ∀ i : Fin k,
      b / 16 ≤ ∫ u', -(Real.log (S_deriv m' a (u' i).1 (u' i).2)) * FZ_star u'
        ∂blocksMeasure k m' := by
    intro i
    let A_omit : Set (Fin k → Vec m' × ℝ) :=
      {u' | (∀ j ∈ Finset.univ.erase i, u' j ∈ suppZ1 m' a) ∧
        (∑ j ∈ Finset.univ.erase i, B_exc m' a (u' j).1 (u' j).2) ≤ M_cut k m' a - 2 * a}
    have hA_omit_closed : IsClosed A_omit := by
      have h1 : IsClosed {u' : Fin k → Vec m' × ℝ | ∀ j ∈ Finset.univ.erase i, u' j ∈ suppZ1 m' a} := by
        rw [show {u' : Fin k → Vec m' × ℝ | ∀ j ∈ Finset.univ.erase i, u' j ∈ suppZ1 m' a} =
            ⋂ j : {j : Fin k // j ∈ Finset.univ.erase i}, (fun u' => u' j.1) ⁻¹' suppZ1 m' a by
              ext u'; simp]
        exact isClosed_iInter fun j => (suppZ1_closed m' a).preimage (continuous_apply j.1)
      have h2 : Continuous (fun u' : Fin k → Vec m' × ℝ =>
          ∑ j ∈ Finset.univ.erase i, B_exc m' a (u' j).1 (u' j).2) :=
        continuous_finset_sum'' _ fun j _ => (B_exc_continuous m' a).comp (continuous_apply j)
      exact h1.inter (isClosed_le h2 continuous_const)
    have hA_omit_prob : (1 : ℝ) / 2 ≤ (μZ A_omit).toReal := by
      have hsub : μZ A_omitᶜ ≤
          μZ {u' | ENNReal.ofReal (M_cut k m' a - 2 * a) ≤
            ENNReal.ofReal (∑ j : Fin k, B_exc m' a (u' j).1 (u' j).2)} := by
        refine measure_mono_ae ?_
        filter_upwards [hae_μZ_supp] with u' hu' hnot
        have hgt : M_cut k m' a - 2 * a < ∑ j ∈ Finset.univ.erase i, B_exc m' a (u' j).1 (u' j).2 := by
          by_contra hle; push Not at hle
          exact hnot ⟨fun j _ => hu' j, hle⟩
        have hsum_le : (∑ j ∈ Finset.univ.erase i, B_exc m' a (u' j).1 (u' j).2) ≤
            ∑ j : Fin k, B_exc m' a (u' j).1 (u' j).2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            fun j _ _ => B_exc_nonneg m' a _ _
        exact ENNReal.ofReal_le_ofReal (hgt.le.trans hsum_le)
      have hM2_pos : 0 < M_cut k m' a - 2 * a := by
        unfold M_cut
        have hkb : 0 ≤ (k : ℝ) * (a * Real.sqrt ((m' + 1 : ℕ) : ℝ)) := by positivity
        nlinarith
      have hmk := mul_meas_ge_le_lintegral₀ (μ := μZ)
        ((continuous_finset_sum'' (Finset.univ : Finset (Fin k)) fun j _ =>
          (B_exc_continuous m' a).comp (continuous_apply j)).measurable.ennreal_ofReal).aemeasurable
        (ENNReal.ofReal (M_cut k m' a - 2 * a))
      have h1 : ENNReal.ofReal (M_cut k m' a - 2 * a) * μZ A_omitᶜ ≤ ENNReal.ofReal (4 * a * d) :=
        (mul_le_mul' le_rfl hsub).trans (hmk.trans hE_sumB)
      have h2 : ENNReal.ofReal (4 * a * d) ≤
          ENNReal.ofReal (M_cut k m' a - 2 * a) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul hM2_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold M_cut; dsimp only [d, b]
        have hkb : 0 ≤ (k : ℝ) * (a * Real.sqrt ((m' + 1 : ℕ) : ℝ)) := by positivity
        nlinarith
      have hcomp_le : μZ A_omitᶜ ≤ ENNReal.ofReal (1 / 2) := by
        have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (M_cut k m' a - 2 * a))⁻¹) (h1.trans h2)
        rwa [← mul_assoc, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hM2_pos).ne' ENNReal.ofReal_ne_top,
          one_mul, one_mul] at hmul
      have hunion : μZ A_omit + μZ A_omitᶜ = 1 := by
        rw [measure_add_measure_compl hA_omit_closed.measurableSet, measure_univ]
      have hto := congrArg ENNReal.toReal hunion
      rw [ENNReal.toReal_add (measure_ne_top μZ _) (measure_ne_top μZ _), ENNReal.toReal_one] at hto
      have hc_le : (μZ A_omitᶜ).toReal ≤ 1 / 2 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp_le).trans
          (le_of_eq (ENNReal.toReal_ofReal (by norm_num)))
      linarith
    let e_split : (Fin k → Vec m' × ℝ) ≃ᵐ
        (Vec m' × ℝ) × ({j : Fin k // j ≠ i} → Vec m' × ℝ) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => Vec m' × ℝ) (fun j => j = i)).trans
        ((MeasurableEquiv.piUnique (fun _ : {j : Fin k // j = i} => Vec m' × ℝ)).prodCongr
          (MeasurableEquiv.refl _))
    have he_mp_μZ : MeasurePreserving e_split μZ
        (μZ1.prod (Measure.pi fun _ : {j : Fin k // j ≠ i} => μZ1)) := by
      have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ : Fin k => μZ1) (fun j : Fin k => j = i)
      have h2 : MeasurePreserving
          (MeasurableEquiv.piUnique (fun _ : {j : Fin k // j = i} => Vec m' × ℝ))
          (Measure.pi fun _ : {j : Fin k // j = i} => μZ1) μZ1 :=
        MeasureTheory.measurePreserving_piUnique (fun _ : {j : Fin k // j = i} => μZ1)
      have hpi_eq :
          @Measure.pi {j : Fin k // j = i} (fun _ => Vec m' × ℝ) (Subtype.fintype _) _ (fun _ => μZ1) =
          @Measure.pi {j : Fin k // j = i} (fun _ => Vec m' × ℝ) (Fintype.subtypeEq i) _ (fun _ => μZ1) := by
        congr 1; exact Subsingleton.elim _ _
      rw [hpi_eq] at h1
      exact (h2.prod (MeasurePreserving.id _)).comp h1
    let A_rest : Set ({j : Fin k // j ≠ i} → Vec m' × ℝ) :=
      {w | (∀ j : {j : Fin k // j ≠ i}, w j ∈ suppZ1 m' a) ∧
        (∑ j : {j : Fin k // j ≠ i}, B_exc m' a (w j).1 (w j).2) ≤ M_cut k m' a - 2 * a}
    have hA_rest_meas : MeasurableSet A_rest := by
      have h1 : IsClosed {w : {j : Fin k // j ≠ i} → Vec m' × ℝ | ∀ j, w j ∈ suppZ1 m' a} := by
        rw [show {w : {j : Fin k // j ≠ i} → Vec m' × ℝ | ∀ j, w j ∈ suppZ1 m' a} =
            ⋂ j, (fun w => w j) ⁻¹' suppZ1 m' a by ext w; simp]
        exact isClosed_iInter fun j => (suppZ1_closed m' a).preimage (continuous_apply j)
      have h2 : Continuous (fun w : {j : Fin k // j ≠ i} → Vec m' × ℝ =>
          ∑ j : {j : Fin k // j ≠ i}, B_exc m' a (w j).1 (w j).2) :=
        continuous_finset_sum'' Finset.univ fun j _ => (B_exc_continuous m' a).comp (continuous_apply j)
      exact (h1.inter (isClosed_le h2 continuous_const)).measurableSet
    have hA_omit_pre : A_omit = e_split ⁻¹' (Set.univ ×ˢ A_rest) := by
      ext u'
      simp only [A_omit, A_rest, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_ofPred_eq]
      have hval_rest : ∀ j : {j : Fin k // j ≠ i}, (e_split u').2 j = u' j.1 := fun _ => rfl
      have hb_iff : (∀ j ∈ Finset.univ.erase i, u' j ∈ suppZ1 m' a) ↔
          ∀ j : {j : Fin k // j ≠ i}, (e_split u').2 j ∈ suppZ1 m' a := by
        simp_rw [hval_rest]
        constructor
        · intro h ⟨j, hj⟩; exact h j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        · intro h j hj; exact h ⟨j, (Finset.mem_erase.mp hj).1⟩
      have hsum_eq : (∑ j ∈ Finset.univ.erase i, B_exc m' a (u' j).1 (u' j).2) =
          ∑ j : {j : Fin k // j ≠ i}, B_exc m' a ((e_split u').2 j).1 ((e_split u').2 j).2 := by
        simp_rw [hval_rest]
        rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (fun j => by simp)]
      rw [hb_iff, hsum_eq]
    have hsub_cond : ∀ u' : Fin k → Vec m' × ℝ,
        u' ∈ A_omit → u' i ∈ suppZ1 m' a → u' ∈ condSetZ k m' a := by
      intro u' ⟨h1, h2⟩ hi_supp
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; exact hi_supp
        · exact h1 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hBi : B_exc m' a (u' i).1 (u' i).2 ≤ 2 * a := B_exc_le_two_a ha hi_supp.2.1 hi_supp.2.2
        linarith
    have hlint_le : ENNReal.ofReal (b / 16) ≤
        ∫⁻ u', ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2)) * FZ_star u')
          ∂blocksMeasure k m' := by
      have h1 : (∫⁻ u', ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2))) ∂μZ_star) =
          ∫⁻ u', ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2)) * FZ_star u')
            ∂blocksMeasure k m' := by
        dsimp only [μZ_star]
        have hm_log_i : Measurable (fun u' : Fin k → Vec m' × ℝ =>
            ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2)))) :=
          ((Real.measurable_log.comp ((S_deriv_continuous m' a).measurable.comp
            (measurable_pi_apply i))).neg).ennreal_ofReal
        rw [lintegral_withDensity_eq_lintegral_mul _ hFZ_meas'.ennreal_ofReal hm_log_i]
        refine lintegral_congr fun u' => ?_
        simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hFZ_nn u'), mul_comm]
      rw [← h1]
      dsimp only [μZ_star]
      rw [hwd_FZ, lintegral_smul_measure, smul_eq_mul]
      have hZA_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ZA⁻¹ := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_inv₀ hZA_pos |>.mpr hZA_le)
      have hrest_le : (∫⁻ u' in A_omit, ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2))) ∂μZ) ≤
          ∫⁻ u' in condSetZ k m' a, ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2))) ∂μZ := by
        rw [← lintegral_indicator hA_omit_closed.measurableSet,
          ← lintegral_indicator (condSetZ_closed k m' a).measurableSet]
        refine lintegral_mono_ae ?_
        filter_upwards [hae_μZ_supp] with u' hu'
        by_cases hA : u' ∈ A_omit
        · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (hsub_cond u' hA (hu' i))]
        · rw [Set.indicator_of_notMem hA]; exact zero_le
      have hfactor : (∫⁻ u' in A_omit, ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2))) ∂μZ) =
          (∫⁻ p, ENNReal.ofReal (-(Real.log (S_deriv m' a p.1 p.2))) ∂μZ1) * μZ A_omit := by
        rw [← lintegral_indicator hA_omit_closed.measurableSet]
        have hfn_eq : A_omit.indicator (fun u' : Fin k → Vec m' × ℝ =>
            ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2)))) =
            fun u' => ENNReal.ofReal (-(Real.log (S_deriv m' a (e_split u').1.1 (e_split u').1.2))) *
                A_rest.indicator (fun _ => (1 : ℝ≥0∞)) (e_split u').2 := by
          funext u'
          have h1st : (e_split u').1 = u' i := rfl
          have hmem : u' ∈ A_omit ↔ (e_split u').2 ∈ A_rest := by rw [hA_omit_pre]; simp
          by_cases h : u' ∈ A_omit
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h), mul_one, h1st]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h), mul_zero]
        rw [hfn_eq]
        have hm_q : Measurable (fun q : (Vec m' × ℝ) × ({j : Fin k // j ≠ i} → Vec m' × ℝ) =>
            ENNReal.ofReal (-(Real.log (S_deriv m' a q.1.1 q.1.2))) *
              A_rest.indicator (fun _ => (1 : ℝ≥0∞)) q.2) :=
          ((Real.measurable_log.comp ((S_deriv_continuous m' a).measurable.comp measurable_fst)).neg.ennreal_ofReal).mul
            ((measurable_const.indicator hA_rest_meas).comp measurable_snd)
        have hm_f1 : AEMeasurable (fun p : Vec m' × ℝ =>
            ENNReal.ofReal (-(Real.log (S_deriv m' a p.1 p.2)))) μZ1 :=
          ((Real.measurable_log.comp (S_deriv_continuous m' a).measurable).neg.ennreal_ofReal).aemeasurable
        rw [he_mp_μZ.lintegral_comp hm_q,
          lintegral_prod_mul hm_f1 (measurable_const.indicator hA_rest_meas).aemeasurable,
          lintegral_indicator hA_rest_meas, setLIntegral_one]
        congr 1
        rw [hA_omit_pre, he_mp_μZ.measure_preimage (MeasurableSet.univ.prod hA_rest_meas).nullMeasurableSet,
          Measure.prod_prod, measure_univ, one_mul]
      have hblock_ge : ENNReal.ofReal (b / 8) ≤
          ∫⁻ p, ENNReal.ofReal (-(Real.log (S_deriv m' a p.1 p.2))) ∂μZ1 := by
        dsimp only [μZ1, LogConcaveEntropy278.densityMeasure]
        have hm_log_p : Measurable (fun p : Vec m' × ℝ =>
            ENNReal.ofReal (-(Real.log (S_deriv m' a p.1 p.2)))) :=
          ((Real.measurable_log.comp (S_deriv_continuous m' a).measurable).neg).ennreal_ofReal
        rw [lintegral_withDensity_eq_lintegral_mul _ (pZ1_upper m' ha hb100).measurable.ennreal_ofReal hm_log_p]
        have hprod_eq : (∫⁻ p : Vec m' × ℝ,
            ((fun p : Vec m' × ℝ => ENNReal.ofReal (pZ1 m' a p)) *
             (fun p : Vec m' × ℝ => ENNReal.ofReal (-(Real.log (S_deriv m' a p.1 p.2))))) p ∂(volume.prod volume)) =
            ∫⁻ p : Vec m' × ℝ, ENNReal.ofReal (-(Real.log (S_deriv m' a p.1 p.2)) * pZ1 m' a p)
              ∂(volume.prod volume) :=
          lintegral_congr fun p => by
            simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (pZ1_nonneg m' ha hb100 p), mul_comm]
        rw [hprod_eq, ← ofReal_integral_eq_lintegral_ofReal h1_int
          (.of_forall fun p => mul_nonneg (hlog_nn p) (pZ1_nonneg m' ha hb100 p))]
        exact ENNReal.ofReal_le_ofReal (pZ1_integral_neg_log_S_deriv_ge m' ha hb100)
      have hA_omit_enn : ENNReal.ofReal (1 / 2) ≤ μZ A_omit := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μZ A_omit)]
        exact ENNReal.ofReal_le_ofReal hA_omit_prob
      calc ENNReal.ofReal (b / 16)
          = ENNReal.ofReal (b / 8) * ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ (∫⁻ p, ENNReal.ofReal (-(Real.log (S_deriv m' a p.1 p.2))) ∂μZ1) * μZ A_omit :=
              mul_le_mul' hblock_ge hA_omit_enn
        _ = ∫⁻ u' in A_omit, ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2))) ∂μZ :=
              hfactor.symm
        _ ≤ ∫⁻ u' in condSetZ k m' a, ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2))) ∂μZ :=
              hrest_le
        _ = 1 * ∫⁻ u' in condSetZ k m' a, ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2))) ∂μZ :=
              (one_mul _).symm
        _ ≤ ENNReal.ofReal ZA⁻¹ *
              ∫⁻ u' in condSetZ k m' a, ENNReal.ofReal (-(Real.log (S_deriv m' a (u' i).1 (u' i).2))) ∂μZ :=
              mul_le_mul' hZA_ge1 le_rfl
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_neg_i i)
      (.of_forall fun u' => mul_nonneg (hlog_nn _) (hFZ_nn u'))] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun u' =>
      mul_nonneg (hlog_nn _) (hFZ_nn u'))).mp hlint_le
  calc d / 16 = ∑ _i : Fin k, b / 16 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [d]; ring
    _ ≤ ∑ i : Fin k, ∫ u', -(Real.log (S_deriv m' a (u' i).1 (u' i).2)) * FZ_star u'
          ∂blocksMeasure k m' := Finset.sum_le_sum fun i _ => hterm_ge i

/-- Core `k`-block conditioned construction (unwhitened → whitened) for `0 < b = a √(m'+1) ≤ 1/20000`. -/
theorem kblock_small_witness {k m' : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a)
    (hb : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 20000) :
    let b := a * Real.sqrt ((m' + 1 : ℕ) : ℝ)
    let d := (k : ℝ) * b
    ∃ (f_blk g_blk : Vec (k * m' + k) → ℝ)
      (π_blk : Measure (Vec (k * m' + k) × Vec (k * m' + k))),
      IsotropicLogConcave f_blk ∧ IsEvenDensity f_blk ∧
      IsotropicLogConcave g_blk ∧ IsEvenDensity g_blk ∧
      IsCoupling π_blk f_blk (LogConcaveEntropy278.densityMeasure volume g_blk) ∧
      (∀ᵐ u ∂π_blk, InRange (diagLastProj (k * m') k) (u.2 - u.1)) ∧
      (∀ᵐ u ∂π_blk, euclidNorm (u.2 - u.1) ≤ 8000 * a * Real.sqrt (1 + d)) ∧
      (∫ u, euclidNorm (u.2 - u.1) ∂π_blk) ≤ 8000 * a * d ∧
      d / 32 ≤ diffEntropy g_blk - diffEntropy f_blk := by
  intro b d
  have hb100 : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) ≤ 1 / 100 := hb.trans (by norm_num)
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((m' + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos m')
  have ha_le_b : a ≤ b := by
    dsimp only [b]; nlinarith
  have ha_le : a ≤ 1 / 20000 := ha_le_b.trans hb
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hb_pos : 0 < b := mul_pos ha (by linarith)
  have hd_pos : 0 < d := mul_pos hk_pos hb_pos
  have hM_pos : 0 < M_cut k m' a := by unfold M_cut; positivity
  -- Product probability measures `μU` and `μZ` on `Fin k → Vec m' × ℝ`:
  let μU1 : Measure (Vec m' × ℝ) := LogConcaveEntropy278.densityMeasure (volume.prod volume) (pU1 m' a)
  let μZ1 : Measure (Vec m' × ℝ) := LogConcaveEntropy278.densityMeasure (volume.prod volume) (pZ1 m' a)
  haveI : IsProbabilityMeasure μU1 := ⟨by
    dsimp only [μU1, LogConcaveEntropy278.densityMeasure]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (pU1_integrable m' ha.le) (.of_forall (pU1_nonneg m' ha.le hb100)),
      pU1_mass m' ha.le hb100, ENNReal.ofReal_one]⟩
  haveI : IsProbabilityMeasure μZ1 := ⟨by
    dsimp only [μZ1, LogConcaveEntropy278.densityMeasure]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (pZ1_integrable m' ha hb100) (.of_forall (pZ1_nonneg m' ha hb100)),
      pZ1_mass m' ha hb100, ENNReal.ofReal_one]⟩
  let μU : Measure (Fin k → Vec m' × ℝ) := Measure.pi fun _ : Fin k => μU1
  let μZ : Measure (Fin k → Vec m' × ℝ) := Measure.pi fun _ : Fin k => μZ1
  -- Exact density formulas for `μU` and `μZ` w.r.t. `blocksMeasure k m'`:
  have hμU_wd : μU = (blocksMeasure k m').withDensity
      (fun u => ENNReal.ofReal (prodBlock k m' (pU1 m' a) u)) := by
    refine Measure.pi_eq (μ := fun _ : Fin k => μU1) fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : (Set.pi Set.univ s).indicator (fun u : Fin k → Vec m' × ℝ =>
        ENNReal.ofReal (prodBlock k m' (pU1 m' a) u)) =
        fun u => ENNReal.ofReal (∏ i : Fin k, (s i).indicator (pU1 m' a) (u i)) := by
      funext u
      by_cases hu : u ∈ Set.pi Set.univ s
      · rw [Set.indicator_of_mem hu]; congr 1; unfold prodBlock
        exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hu i (Set.mem_univ i)) _).symm
      · rw [Set.indicator_of_notMem hu]
        simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hu
        obtain ⟨i, hi⟩ := hu
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
    rw [hind, blocksMeasure, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun i => (s i).indicator (pU1 m' a))
        fun i => (pU1_integrable m' ha.le).indicator (hs i))
      (.of_forall fun u => Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => pU1_nonneg m' ha.le hb100 _) _),
      integral_fintype_prod_eq_prod (f := fun i => (s i).indicator (pU1 m' a)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun p =>
        Set.indicator_nonneg (fun _ _ => pU1_nonneg m' ha.le hb100 _) _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [μU1, LogConcaveEntropy278.densityMeasure]
    rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
      ofReal_integral_eq_lintegral_ofReal ((pU1_integrable m' ha.le).indicator (hs i))
        (.of_forall fun p => Set.indicator_nonneg (fun _ _ => pU1_nonneg m' ha.le hb100 _) _)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ s i <;> simp [hp]
  have hμZ_wd : μZ = (blocksMeasure k m').withDensity
      (fun u' => ENNReal.ofReal (prodBlock k m' (pZ1 m' a) u')) := by
    refine Measure.pi_eq (μ := fun _ : Fin k => μZ1) fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : (Set.pi Set.univ s).indicator (fun u' : Fin k → Vec m' × ℝ =>
        ENNReal.ofReal (prodBlock k m' (pZ1 m' a) u')) =
        fun u' => ENNReal.ofReal (∏ i : Fin k, (s i).indicator (pZ1 m' a) (u' i)) := by
      funext u'
      by_cases hu : u' ∈ Set.pi Set.univ s
      · rw [Set.indicator_of_mem hu]; congr 1; unfold prodBlock
        exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hu i (Set.mem_univ i)) _).symm
      · rw [Set.indicator_of_notMem hu]
        simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hu
        obtain ⟨i, hi⟩ := hu
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
    rw [hind, blocksMeasure, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun i => (s i).indicator (pZ1 m' a))
        fun i => (pZ1_integrable m' ha hb100).indicator (hs i))
      (.of_forall fun u' => Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => pZ1_nonneg m' ha hb100 _) _),
      integral_fintype_prod_eq_prod (f := fun i => (s i).indicator (pZ1 m' a)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun p =>
        Set.indicator_nonneg (fun _ _ => pZ1_nonneg m' ha hb100 _) _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [μZ1, LogConcaveEntropy278.densityMeasure]
    rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
      ofReal_integral_eq_lintegral_ofReal ((pZ1_integrable m' ha hb100).indicator (hs i))
        (.of_forall fun p => Set.indicator_nonneg (fun _ _ => pZ1_nonneg m' ha hb100 _) _)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ s i <;> simp [hp]
  -- Exact pushforward `μU.map (T_all k m' a) = μZ`:
  have hμU_map_T : μU.map (T_all k m' a) = μZ := by
    symm
    refine Measure.pi_eq (μ := fun _ : Fin k => μZ1) fun s hs => ?_
    rw [Measure.map_apply (T_all_measurable k m' a) (MeasurableSet.univ_pi hs)]
    have hpre : T_all k m' a ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ fun i : Fin k => (fun p : Vec m' × ℝ => (p.1, T_chord m' a p.1 p.2)) ⁻¹' s i := by
      ext u; simp [T_all, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [μU1, μZ1]
    rw [← map_T_chord_pU1 m' ha hb100,
      Measure.map_apply (measurable_fst.prodMk (T_chord_measurable m' a)) (hs i)]
  -- A.e. support of `μU` and `μZ`:
  have hae_μU_body : ∀ᵐ u ∂μU, ∀ i : Fin k, u i ∈ blockBody m' a := by
    rw [ae_all_iff]
    intro i
    have hqmp := (MeasureTheory.measurePreserving_eval (fun _ : Fin k => μU1) i).quasiMeasurePreserving
    refine hqmp.ae ?_
    rw [ae_iff]
    dsimp only [μU1, LogConcaveEntropy278.densityMeasure]
    change (volume.prod volume).withDensity _ (blockBody m' a)ᶜ = 0
    rw [withDensity_apply _ (blockBody_compact m' ha.le).isClosed.measurableSet.compl]
    refine setLIntegral_eq_zero (blockBody_compact m' ha.le).isClosed.measurableSet.compl fun p hp => by
      have hnp : p ∉ blockBody m' a := hp
      simp [pU1, hnp]
  have hae_μZ_supp : ∀ᵐ u' ∂μZ, ∀ i : Fin k, u' i ∈ suppZ1 m' a := by
    have hsupp_m : MeasurableSet {u' : Fin k → Vec m' × ℝ | ∀ i : Fin k, u' i ∈ suppZ1 m' a} := by
      rw [show {u' : Fin k → Vec m' × ℝ | ∀ i : Fin k, u' i ∈ suppZ1 m' a} =
          ⋂ i : Fin k, (fun u' => u' i) ⁻¹' suppZ1 m' a by ext u'; simp]
      exact MeasurableSet.iInter fun i => (suppZ1_closed m' a).measurableSet.preimage (measurable_pi_apply i)
    rw [← hμU_map_T, ae_map_iff (T_all_measurable k m' a).aemeasurable hsupp_m]
    filter_upwards [hae_μU_body] with u hu i
    have hmem := T_1d_mem_Icc ha (hu i).1 (hu i).2.1 (hu i).2.2
    exact ⟨(hu i).1, hmem.1, hmem.2⟩
  -- Exact equality of conditioning probabilities `μU (condSetU) = μZ (condSetZ)`:
  have hμ_cond_eq : μU (condSetU k m' a) = μZ (condSetZ k m' a) := by
    rw [← hμU_map_T, Measure.map_apply (T_all_measurable k m' a) (condSetZ_closed k m' a).measurableSet]
    refine measure_congr ?_
    filter_upwards [hae_μU_body] with u hu
    exact mem_condSetU_iff_T_all ha hu
  -- Markov bound on `μZ (condSetZ)ᶜ ≤ 1 / 500` and `μZ (condSetZ_omit i) ≥ 1 / 2`!
  have hE_sumB : (∫⁻ u' : Fin k → Vec m' × ℝ,
      ENNReal.ofReal (∑ i : Fin k, B_exc m' a (u' i).1 (u' i).2) ∂μZ) ≤
      ENNReal.ofReal (4 * a * d) := by
    have hnn : ∀ (u' : Fin k → Vec m' × ℝ) (i : Fin k), 0 ≤ B_exc m' a (u' i).1 (u' i).2 :=
      fun _ _ => B_exc_nonneg m' a _ _
    have hsplit_sum : (∫⁻ u' : Fin k → Vec m' × ℝ,
        ENNReal.ofReal (∑ i : Fin k, B_exc m' a (u' i).1 (u' i).2) ∂μZ) =
        ∫⁻ u' : Fin k → Vec m' × ℝ,
          ∑ i : Fin k, ENNReal.ofReal (B_exc m' a (u' i).1 (u' i).2) ∂μZ :=
      lintegral_congr fun u' => ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn u' i)
    rw [hsplit_sum, lintegral_finset_sum_eq Finset.univ
      (f := fun (i : Fin k) (u' : Fin k → Vec m' × ℝ) => ENNReal.ofReal (B_exc m' a (u' i).1 (u' i).2))
      fun i _ => ((B_exc_continuous m' a).measurable.comp (measurable_pi_apply i)).ennreal_ofReal]
    have hterm : ∀ i : Fin k,
        (∫⁻ u', ENNReal.ofReal (B_exc m' a (u' i).1 (u' i).2) ∂μZ) ≤ ENNReal.ofReal (4 * a * b) := by
      intro i
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k => μZ1) i
      rw [hmp.lintegral_comp (f := fun p : Vec m' × ℝ => ENNReal.ofReal (B_exc m' a p.1 p.2))
        (B_exc_continuous m' a).measurable.ennreal_ofReal]
      dsimp only [μZ1, LogConcaveEntropy278.densityMeasure]
      rw [lintegral_withDensity_eq_lintegral_mul _ (pZ1_upper m' ha hb100).measurable.ennreal_ofReal
        (B_exc_continuous m' a).measurable.ennreal_ofReal]
      have hprod_eq : (∫⁻ p : Vec m' × ℝ,
          ((fun p : Vec m' × ℝ => ENNReal.ofReal (pZ1 m' a p)) *
           (fun p : Vec m' × ℝ => ENNReal.ofReal (B_exc m' a p.1 p.2))) p ∂(volume.prod volume)) =
          ∫⁻ p : Vec m' × ℝ, ENNReal.ofReal (B_exc m' a p.1 p.2 * pZ1 m' a p) ∂(volume.prod volume) :=
        lintegral_congr fun p => by
          simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (pZ1_nonneg m' ha hb100 p), mul_comm]
      rw [hprod_eq]
      have hint_B : Integrable (fun p : Vec m' × ℝ => B_exc m' a p.1 p.2 * pZ1 m' a p) (volume.prod volume) := by
        refine ((pZ1_integrable m' ha hb100).const_mul (2 * a)).mono'
          ((B_exc_continuous m' a).measurable.mul (pZ1_upper m' ha hb100).measurable).aestronglyMeasurable
          (.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (B_exc_nonneg m' a _ _) (pZ1_nonneg m' ha hb100 p))]
        rcases (pZ1_nonneg m' ha hb100 p).eq_or_lt with h0 | hpos
        · rw [← h0, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right ?_ hpos.le
          unfold pZ1 at hpos; split_ifs at hpos with hy
          · have hSpos : 0 < S_deriv m' a p.1 p.2 :=
              (mul_pos_iff_of_pos_left (inv_pos.mpr (Va_pos m' ha.le hb100))).mp hpos
            have hI := (S_deriv_pos_iff ha p.1 p.2).mp hSpos
            exact B_exc_le_two_a ha hI.1.le hI.2.le
          · exact absurd hpos (lt_irrefl 0)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_B
        (.of_forall fun p => mul_nonneg (B_exc_nonneg m' a _ _) (pZ1_nonneg m' ha hb100 p))]
      exact ENNReal.ofReal_le_ofReal (pZ1_integral_B_exc_le m' ha hb100)
    calc (∑ i : Fin k, ∫⁻ u', ENNReal.ofReal (B_exc m' a (u' i).1 (u' i).2) ∂μZ)
        ≤ ∑ _i : Fin k, ENNReal.ofReal (4 * a * b) := Finset.sum_le_sum fun i _ => hterm i
      _ = ENNReal.ofReal (4 * a * d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
          congr 1; dsimp only [d]; ring
  have hmarkov_Z : μZ (condSetZ k m' a)ᶜ ≤ ENNReal.ofReal (1 / 500) := by
    have hsub : μZ (condSetZ k m' a)ᶜ ≤
        μZ {u' | ENNReal.ofReal (M_cut k m' a) ≤
          ENNReal.ofReal (∑ i : Fin k, B_exc m' a (u' i).1 (u' i).2)} := by
      refine measure_mono_ae ?_
      filter_upwards [hae_μZ_supp] with u' hu' hnot
      have hgt : M_cut k m' a < ∑ i : Fin k, B_exc m' a (u' i).1 (u' i).2 := by
        by_contra hle; push Not at hle; exact hnot ⟨hu', hle⟩
      exact ENNReal.ofReal_le_ofReal hgt.le
    have hmk := mul_meas_ge_le_lintegral₀ (μ := μZ)
      ((continuous_finset_sum'' (Finset.univ : Finset (Fin k)) fun i _ =>
        (B_exc_continuous m' a).comp (continuous_apply i)).measurable.ennreal_ofReal).aemeasurable
      (ENNReal.ofReal (M_cut k m' a))
    have h1 : ENNReal.ofReal (M_cut k m' a) * μZ (condSetZ k m' a)ᶜ ≤ ENNReal.ofReal (4 * a * d) :=
      (mul_le_mul' le_rfl hsub).trans (hmk.trans hE_sumB)
    have h2 : ENNReal.ofReal (4 * a * d) ≤ ENNReal.ofReal (M_cut k m' a) * ENNReal.ofReal (1 / 500) := by
      rw [← ENNReal.ofReal_mul hM_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold M_cut; dsimp only [d, b]; nlinarith
    have hM_ne0 : ENNReal.ofReal (M_cut k m' a) ≠ 0 := (ENNReal.ofReal_pos.mpr hM_pos).ne'
    have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (M_cut k m' a))⁻¹) (h1.trans h2)
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hM_ne0 ENNReal.ofReal_ne_top,
      one_mul, one_mul] at hmul
  set ZA : ℝ := (μZ (condSetZ k m' a)).toReal
  have hZA_ge : (499 : ℝ) / 500 ≤ ZA := by
    have hunion : μZ (condSetZ k m' a) + μZ (condSetZ k m' a)ᶜ = 1 := by
      rw [measure_add_measure_compl (condSetZ_closed k m' a).measurableSet, measure_univ]
    have hto := congrArg ENNReal.toReal hunion
    rw [ENNReal.toReal_add (measure_ne_top μZ _) (measure_ne_top μZ _), ENNReal.toReal_one] at hto
    have hc_le : (μZ (condSetZ k m' a)ᶜ).toReal ≤ 1 / 500 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov_Z).trans
        (le_of_eq (ENNReal.toReal_ofReal (by norm_num)))
    linarith
  have hZA_le : ZA ≤ 1 := by
    calc ZA = (μZ (condSetZ k m' a)).toReal := rfl
      _ ≤ (μZ Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top μZ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
  have hZA_pos : 0 < ZA := by linarith
  have hZA_ofReal : ENNReal.ofReal ZA = μZ (condSetZ k m' a) :=
    ENNReal.ofReal_toReal (measure_ne_top μZ _)
  -- Define conditioned densities `FU_star`, `FZ_star`, and their `Vec (k * m' + k)` versions!
  let FU_star : (Fin k → Vec m' × ℝ) → ℝ := fun u =>
    if u ∈ condSetU k m' a then ZA⁻¹ * prodBlock k m' (pU1 m' a) u else 0
  let FZ_star : (Fin k → Vec m' × ℝ) → ℝ := fun u' =>
    if u' ∈ condSetZ k m' a then ZA⁻¹ * prodBlock k m' (pZ1 m' a) u' else 0
  let fU_star : Vec (k * m' + k) → ℝ := FU_star ∘ (blocksEquiv k m').symm
  let fZ_star : Vec (k * m' + k) → ℝ := FZ_star ∘ (blocksEquiv k m').symm
  -- Measure identities: `blocksMeasure.withDensity FU_star = ZA⁻¹ • μU.restrict condSetU` (and same for Z)!
  have hFU_nn : ∀ u, 0 ≤ FU_star u := fun u => by
    dsimp only [FU_star]; split_ifs
    · exact mul_nonneg (inv_pos.mpr hZA_pos).le (Finset.prod_nonneg fun i _ => pU1_nonneg m' ha.le hb100 _)
    · exact le_rfl
  have hFZ_nn : ∀ u', 0 ≤ FZ_star u' := fun u' => by
    dsimp only [FZ_star]; split_ifs
    · exact mul_nonneg (inv_pos.mpr hZA_pos).le (Finset.prod_nonneg fun i _ => pZ1_nonneg m' ha hb100 _)
    · exact le_rfl
  have hFU_meas : Measurable FU_star :=
    (measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ =>
      (pU1_upper m' ha.le hb100).measurable.comp (measurable_pi_apply i))).ite
      (condSetU_closed k m' ha.le).measurableSet measurable_const
  have hFZ_meas : Measurable FZ_star :=
    (measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ =>
      (pZ1_upper m' ha hb100).measurable.comp (measurable_pi_apply i))).ite
      (condSetZ_closed k m' a).measurableSet measurable_const
  have hwd_FU : (blocksMeasure k m').withDensity (fun u => ENNReal.ofReal (FU_star u)) =
      ENNReal.ofReal ZA⁻¹ • μU.restrict (condSetU k m' a) := by
    have hm_pU : Measurable (fun u : Fin k → Vec m' × ℝ => ENNReal.ofReal (prodBlock k m' (pU1 m' a) u)) :=
      (Finset.measurable_prod Finset.univ fun i _ =>
        (pU1_upper m' ha.le hb100).measurable.comp (measurable_pi_apply i)).ennreal_ofReal
    ext A hA
    rw [withDensity_apply _ hA, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hA, hμU_wd, withDensity_apply _ (hA.inter (condSetU_closed k m' ha.le).measurableSet),
      ← lintegral_indicator hA, ← lintegral_indicator (hA.inter (condSetU_closed k m' ha.le).measurableSet),
      ← lintegral_const_mul _ (hm_pU.indicator (hA.inter (condSetU_closed k m' ha.le).measurableSet))]
    refine lintegral_congr fun u => ?_
    by_cases h1 : u ∈ A <;> by_cases h2 : u ∈ condSetU k m' a
    · have h12 : u ∈ A ∩ condSetU k m' a := ⟨h1, h2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h12]
      simp only [FU_star, if_pos h2, ENNReal.ofReal_mul (inv_pos.mpr hZA_pos).le]
    · have hn12 : u ∉ A ∩ condSetU k m' a := fun h => h2 h.2
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem hn12]
      simp [FU_star, h2]
    · have hn12 : u ∉ A ∩ condSetU k m' a := fun h => h1 h.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hn12, mul_zero]
    · have hn12 : u ∉ A ∩ condSetU k m' a := fun h => h1 h.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hn12, mul_zero]
  have hwd_FZ : (blocksMeasure k m').withDensity (fun u' => ENNReal.ofReal (FZ_star u')) =
      ENNReal.ofReal ZA⁻¹ • μZ.restrict (condSetZ k m' a) := by
    have hm_pZ : Measurable (fun u' : Fin k → Vec m' × ℝ => ENNReal.ofReal (prodBlock k m' (pZ1 m' a) u')) :=
      (Finset.measurable_prod Finset.univ fun i _ =>
        (pZ1_upper m' ha hb100).measurable.comp (measurable_pi_apply i)).ennreal_ofReal
    ext A hA
    rw [withDensity_apply _ hA, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hA, hμZ_wd, withDensity_apply _ (hA.inter (condSetZ_closed k m' a).measurableSet),
      ← lintegral_indicator hA, ← lintegral_indicator (hA.inter (condSetZ_closed k m' a).measurableSet),
      ← lintegral_const_mul _ (hm_pZ.indicator (hA.inter (condSetZ_closed k m' a).measurableSet))]
    refine lintegral_congr fun u' => ?_
    by_cases h1 : u' ∈ A <;> by_cases h2 : u' ∈ condSetZ k m' a
    · have h12 : u' ∈ A ∩ condSetZ k m' a := ⟨h1, h2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h12]
      simp only [FZ_star, if_pos h2, ENNReal.ofReal_mul (inv_pos.mpr hZA_pos).le]
    · have hn12 : u' ∉ A ∩ condSetZ k m' a := fun h => h2 h.2
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem hn12]
      simp [FZ_star, h2]
    · have hn12 : u' ∉ A ∩ condSetZ k m' a := fun h => h1 h.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hn12, mul_zero]
    · have hn12 : u' ∉ A ∩ condSetZ k m' a := fun h => h1 h.1
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hn12, mul_zero]
  -- Exact masses `∫ FU_star = 1` and `∫ FZ_star = 1`:
  have hFU_int : Integrable FU_star (blocksMeasure k m') := by
    refine ((Integrable.fintype_prod (f := fun (_ : Fin k) => pU1 m' a)
      fun _ => pU1_integrable m' ha.le).const_mul ZA⁻¹).mono' hFU_meas.aestronglyMeasurable
      (.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hFU_nn u)]
    dsimp only [FU_star]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_pos.mpr hZA_pos).le (Finset.prod_nonneg fun i _ => pU1_nonneg m' ha.le hb100 _)
  have hFZ_int : Integrable FZ_star (blocksMeasure k m') := by
    refine ((Integrable.fintype_prod (f := fun (_ : Fin k) => pZ1 m' a)
      fun _ => pZ1_integrable m' ha hb100).const_mul ZA⁻¹).mono' hFZ_meas.aestronglyMeasurable
      (.of_forall fun u' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hFZ_nn u')]
    dsimp only [FZ_star]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_pos.mpr hZA_pos).le (Finset.prod_nonneg fun i _ => pZ1_nonneg m' ha hb100 _)
  have hFU_mass : (∫ u, FU_star u ∂blocksMeasure k m') = 1 := by
    have h1 := congrArg (fun μ : Measure (Fin k → Vec m' × ℝ) => μ Set.univ) hwd_FU
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, hμ_cond_eq, ← hZA_ofReal,
      ← ENNReal.ofReal_mul (inv_pos.mpr hZA_pos).le, inv_mul_cancel₀ hZA_pos.ne',
      ← ofReal_integral_eq_lintegral_ofReal hFU_int (.of_forall hFU_nn)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hFU_nn) zero_le_one).mp h1
  have hFZ_mass : (∫ u', FZ_star u' ∂blocksMeasure k m') = 1 := by
    have h1 := congrArg (fun μ : Measure (Fin k → Vec m' × ℝ) => μ Set.univ) hwd_FZ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, ← hZA_ofReal,
      ← ENNReal.ofReal_mul (inv_pos.mpr hZA_pos).le, inv_mul_cancel₀ hZA_pos.ne',
      ← ofReal_integral_eq_lintegral_ofReal hFZ_int (.of_forall hFZ_nn)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hFZ_nn) zero_le_one).mp h1
  -- Pushforward of `FU_star` under `T_all` equals `FZ_star`!
  have hmap_FU_FZ : ((blocksMeasure k m').withDensity (fun u => ENNReal.ofReal (FU_star u))).map
      (T_all k m' a) = (blocksMeasure k m').withDensity (fun u' => ENNReal.ofReal (FZ_star u')) := by
    rw [hwd_FU, hwd_FZ]
    ext A hA
    rw [Measure.map_apply (T_all_measurable k m' a) hA, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.restrict_apply ((T_all_measurable k m' a) hA),
      Measure.restrict_apply hA]
    congr 1
    rw [← hμU_map_T, Measure.map_apply (T_all_measurable k m' a)
      (hA.inter (condSetZ_closed k m' a).measurableSet)]
    refine measure_congr ?_
    filter_upwards [hae_μU_body] with u hu
    change (T_all k m' a u ∈ A ∧ u ∈ condSetU k m' a) ↔ (T_all k m' a u ∈ A ∧ T_all k m' a u ∈ condSetZ k m' a)
    rw [mem_condSetU_iff_T_all ha hu]
  -- `LogConcaveDensity` of `fU_star` and `fZ_star`!
  have hprodU_log := prodBlock_logConcave k m' (pU1_nonneg m' ha.le hb100) (pU1_mass m' ha.le hb100)
    (pU1_upper m' ha.le hb100) (pU1_concave_log m' ha.le hb100)
  have hprodZ_log := prodBlock_logConcave k m' (pZ1_nonneg m' ha hb100) (pZ1_mass m' ha hb100)
    (pZ1_upper m' ha hb100) (pZ1_concave_log m' ha hb100)
  have hfU_log : LogConcaveDensity fU_star := by
    refine logConcave_of_blocks hFU_nn hFU_mass ?_ ?_
    · -- Upper semicontinuity of `FU_star` = closed indicator * USC!
      have hprod_usc : UpperSemicontinuous (fun u => ZA⁻¹ * prodBlock k m' (pU1 m' a) u) := by
        have h1 : UpperSemicontinuous (prodBlock k m' (pU1 m' a)) := by
          have heq : prodBlock k m' (pU1 m' a) =
              (prodBlock k m' (pU1 m' a) ∘ (blocksEquiv k m').symm) ∘ blocksEquiv k m' := by
            funext u; simp
          rw [heq]
          exact fun u c hc => (blocksEquiv_continuous k m').continuousAt.eventually (hprodU_log.upper _ c hc)
        exact upperSemicontinuous_mul_of_nonneg (fun _ => (inv_pos.mpr hZA_pos).le)
          (fun u => Finset.prod_nonneg fun i _ => pU1_nonneg m' ha.le hb100 _)
          continuous_const.upperSemicontinuous h1
      intro u c hc
      by_cases hu : u ∈ condSetU k m' a
      · have hval : ZA⁻¹ * prodBlock k m' (pU1 m' a) u < c := by simpa [FU_star, hu] using hc
        have hc_pos : 0 < c := (mul_nonneg (inv_pos.mpr hZA_pos).le
          (Finset.prod_nonneg fun i _ => pU1_nonneg m' ha.le hb100 _)).trans_lt hval
        filter_upwards [hprod_usc u c hval] with v hv
        change FU_star v < c
        dsimp only [FU_star]
        by_cases hvm : v ∈ condSetU k m' a
        · simpa [hvm] using hv
        · simpa [hvm] using hc_pos
      · have hc_pos : 0 < c := by simpa [FU_star, hu] using hc
        filter_upwards [(condSetU_closed k m' ha.le).isOpen_compl.mem_nhds hu] with v hv
        have hnv : v ∉ condSetU k m' a := hv
        simpa [FU_star, hnv] using hc_pos
    · have hset : {u | 0 < FU_star u} = condSetU k m' a := by
        ext u; simp only [Set.mem_ofPred_eq, FU_star]
        by_cases hu : u ∈ condSetU k m' a
        · simp only [hu, ↓reduceIte, iff_true]
          have hprod_pos : 0 < prodBlock k m' (pU1 m' a) u :=
            Finset.prod_pos fun i _ => by simp [pU1, hu.1 i, inv_pos.mpr (Va_pos m' ha.le hb100)]
          exact mul_pos (inv_pos.mpr hZA_pos) hprod_pos
        · simp [hu]
      rw [hset]
      refine ⟨condSetU_convex k m' ha, fun u hu v hv s t hs ht hst => ?_⟩
      have hcomb := condSetU_convex k m' ha hu hv hs ht hst
      have hconst : ∀ w ∈ condSetU k m' a, FU_star w = ZA⁻¹ * (Va m' a)⁻¹ ^ k := fun w hw => by
        simp only [FU_star, if_pos hw, prodBlock]
        congr 1
        have : ∀ i : Fin k, pU1 m' a (w i) = (Va m' a)⁻¹ := fun i => by simp [pU1, hw.1 i]
        simp [this]
      change s * Real.log (FU_star u) + t * Real.log (FU_star v) ≤ Real.log (FU_star (s • u + t • v))
      rw [hconst u hu, hconst v hv, hconst _ hcomb, ← add_mul, hst, one_mul]
  have hfZ_log : LogConcaveDensity fZ_star := by
    refine logConcave_of_blocks hFZ_nn hFZ_mass ?_ ?_
    · have hprod_usc : UpperSemicontinuous (fun u' => ZA⁻¹ * prodBlock k m' (pZ1 m' a) u') := by
        have h1 : UpperSemicontinuous (prodBlock k m' (pZ1 m' a)) := by
          have heq : prodBlock k m' (pZ1 m' a) =
              (prodBlock k m' (pZ1 m' a) ∘ (blocksEquiv k m').symm) ∘ blocksEquiv k m' := by
            funext u'; simp
          rw [heq]
          exact fun u' c hc => (blocksEquiv_continuous k m').continuousAt.eventually (hprodZ_log.upper _ c hc)
        exact upperSemicontinuous_mul_of_nonneg (fun _ => (inv_pos.mpr hZA_pos).le)
          (fun u' => Finset.prod_nonneg fun i _ => pZ1_nonneg m' ha hb100 _)
          continuous_const.upperSemicontinuous h1
      intro u' c hc
      by_cases hu : u' ∈ condSetZ k m' a
      · have hval : ZA⁻¹ * prodBlock k m' (pZ1 m' a) u' < c := by simpa [FZ_star, hu] using hc
        have hc_pos : 0 < c := (mul_nonneg (inv_pos.mpr hZA_pos).le
          (Finset.prod_nonneg fun i _ => pZ1_nonneg m' ha hb100 _)).trans_lt hval
        filter_upwards [hprod_usc u' c hval] with v hv
        change FZ_star v < c
        dsimp only [FZ_star]
        by_cases hvm : v ∈ condSetZ k m' a
        · simpa [hvm] using hv
        · simpa [hvm] using hc_pos
      · have hc_pos : 0 < c := by simpa [FZ_star, hu] using hc
        filter_upwards [(condSetZ_closed k m' a).isOpen_compl.mem_nhds hu] with v hv
        have hnv : v ∉ condSetZ k m' a := hv
        simpa [FZ_star, hnv] using hc_pos
    · have hpos_iff : ∀ u' : Fin k → Vec m' × ℝ, 0 < FZ_star u' ↔
          u' ∈ condSetZ k m' a ∧ 0 < prodBlock k m' (pZ1 m' a) u' := fun u' => by
        dsimp only [FZ_star]
        by_cases hu : u' ∈ condSetZ k m' a
        · simp only [hu, ↓reduceIte, true_and, mul_pos_iff_of_pos_left (inv_pos.mpr hZA_pos)]
        · simp [hu]
      have hconc_prod : ConcaveOn ℝ {u' | 0 < prodBlock k m' (pZ1 m' a) u'}
          (fun u' => Real.log (prodBlock k m' (pZ1 m' a) u')) := by
        refine ⟨?_, ?_⟩
        · intro u hu v hv s t hs ht hst
          have h := hprodZ_log.concave.1 (x := blocksEquiv k m' u) (y := blocksEquiv k m' v)
            (by simpa using hu) (by simpa using hv) hs ht hst
          have hlin : (blocksEquiv k m').symm (s • blocksEquiv k m' u + t • blocksEquiv k m' v) =
              s • u + t • v := by
            simp only [blocksEquiv_apply, blocksEquiv_symm_apply, map_add, map_smul,
              LinearEquiv.symm_apply_apply]
          simpa [hlin] using h
        · intro u hu v hv s t hs ht hst
          have h := hprodZ_log.concave.2 (x := blocksEquiv k m' u) (y := blocksEquiv k m' v)
            (by simpa using hu) (by simpa using hv) hs ht hst
          have hlin : (blocksEquiv k m').symm (s • blocksEquiv k m' u + t • blocksEquiv k m' v) =
              s • u + t • v := by
            simp only [blocksEquiv_apply, blocksEquiv_symm_apply, map_add, map_smul,
              LinearEquiv.symm_apply_apply]
          simpa [hlin] using h
      refine ⟨?_, ?_⟩
      · intro u hu v hv s t hs ht hst
        rw [Set.mem_ofPred_eq, hpos_iff] at hu hv ⊢
        exact ⟨condSetZ_convex k m' a hu.1 hv.1 hs ht hst, hconc_prod.1 hu.2 hv.2 hs ht hst⟩
      · intro u hu v hv s t hs ht hst
        rw [Set.mem_ofPred_eq, hpos_iff] at hu hv
        have hcomb_c := condSetZ_convex k m' a hu.1 hv.1 hs ht hst
        have hcomb_p := hconc_prod.1 hu.2 hv.2 hs ht hst
        have hlog_p := hconc_prod.2 hu.2 hv.2 hs ht hst
        simp only [FZ_star, if_pos hu.1, if_pos hv.1, if_pos hcomb_c, smul_eq_mul] at hlog_p ⊢
        rw [Real.log_mul (inv_pos.mpr hZA_pos).ne' hu.2.ne',
          Real.log_mul (inv_pos.mpr hZA_pos).ne' hv.2.ne',
          Real.log_mul (inv_pos.mpr hZA_pos).ne' hcomb_p.ne']
        have hsum_c : s * Real.log ZA⁻¹ + t * Real.log ZA⁻¹ = Real.log ZA⁻¹ := by
          rw [← add_mul, hst, one_mul]
        linarith
  -- `BlockSymmetric` for `FU_star` and `FZ_star`:
  have hFU_sym : BlockSymmetric FU_star := by
    have hprod_sym := prodBlock_symmetric k m' (pU1_even m' a) (pU1_perm m' a)
    refine ⟨?_, ?_, ?_⟩
    · intro u i
      have hmem : Function.update u i (-(u i).1, -(u i).2) ∈ condSetU k m' a ↔ u ∈ condSetU k m' a := by
        unfold condSetU
        have hb_iff : (∀ j : Fin k, Function.update u i (-(u i).1, -(u i).2) j ∈ blockBody m' a) ↔
            ∀ j : Fin k, u j ∈ blockBody m' a := by
          constructor <;> intro h j
          · by_cases hji : j = i
            · subst hji; have hj := h j; simp only [Function.update_self] at hj
              simpa using blockBody_symm m' a hj
            · simpa [Function.update, hji] using h j
          · by_cases hji : j = i
            · subst hji; simp only [Function.update_self]; exact blockBody_symm m' a (h j)
            · simp [Function.update, hji, h j]
        have hsum : (∑ j : Fin k, H_ramp a (B_exc m' a (Function.update u i (-(u i).1, -(u i).2) j).1
            (Function.update u i (-(u i).1, -(u i).2) j).2)) =
            ∑ j : Fin k, H_ramp a (B_exc m' a (u j).1 (u j).2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, B_exc_neg]
          · simp [Function.update, hji]
        simp only [Set.mem_ofPred_eq, hb_iff, hsum]
      dsimp only [FU_star]
      rw [hprod_sym.signFlip u i]
      by_cases hu : u ∈ condSetU k m' a <;> simp [hu, hmem]
    · intro u i σ
      have hmem : Function.update u i (toYZ m' (fromYZ m' (u i).1 (u i).2 ∘ σ)) ∈ condSetU k m' a ↔
          u ∈ condSetU k m' a := by
        unfold condSetU
        have hb_iff : (∀ j : Fin k, Function.update u i (toYZ m' (fromYZ m' (u i).1 (u i).2 ∘ σ)) j ∈ blockBody m' a) ↔
            ∀ j : Fin k, u j ∈ blockBody m' a := by
          constructor <;> intro h j
          · by_cases hji : j = i
            · subst hji; have hj := h j; simp only [Function.update_self] at hj
              simpa only [blockBody, blockBase, Set.mem_ofPred_eq, chordLen_perm, chordL_perm,
                chordR_perm, toYZ_perm_snd] using hj
            · simpa [Function.update, hji] using h j
          · by_cases hji : j = i
            · subst hji; simp only [Function.update_self, blockBody, blockBase, Set.mem_ofPred_eq,
                chordLen_perm, chordL_perm, chordR_perm, toYZ_perm_snd]
              exact h j
            · simp [Function.update, hji, h j]
        have hsum : (∑ j : Fin k, H_ramp a (B_exc m' a
            (Function.update u i (toYZ m' (fromYZ m' (u i).1 (u i).2 ∘ σ)) j).1
            (Function.update u i (toYZ m' (fromYZ m' (u i).1 (u i).2 ∘ σ)) j).2)) =
            ∑ j : Fin k, H_ramp a (B_exc m' a (u j).1 (u j).2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; rw [B_exc_perm]
          · simp [Function.update, hji]
        simp only [Set.mem_ofPred_eq, hb_iff, hsum]
      dsimp only [FU_star]
      rw [hprod_sym.permInBlock u i σ]
      by_cases hu : u ∈ condSetU k m' a <;> simp [hu, hmem]
    · intro u τ
      have hmem : u ∘ τ ∈ condSetU k m' a ↔ u ∈ condSetU k m' a := by
        unfold condSetU
        have hb_iff : (∀ i : Fin k, (u ∘ τ) i ∈ blockBody m' a) ↔ ∀ i : Fin k, u i ∈ blockBody m' a :=
          ⟨fun h i => by simpa using h (τ.symm i), fun h i => h (τ i)⟩
        have hsum : (∑ i : Fin k, H_ramp a (B_exc m' a ((u ∘ τ) i).1 ((u ∘ τ) i).2)) =
            ∑ i : Fin k, H_ramp a (B_exc m' a (u i).1 (u i).2) :=
          Equiv.sum_comp τ (fun i => H_ramp a (B_exc m' a (u i).1 (u i).2))
        simp only [Set.mem_ofPred_eq, hb_iff, hsum]
      dsimp only [FU_star]
      rw [hprod_sym.permBlocks u τ]
      by_cases hu : u ∈ condSetU k m' a <;> simp [hu, hmem]
  have hFZ_sym : BlockSymmetric FZ_star := by
    have hprod_sym := prodBlock_symmetric k m' (pZ1_even m' a) (pZ1_perm m' a)
    refine ⟨?_, ?_, ?_⟩
    · intro u i
      have hmem : Function.update u i (-(u i).1, -(u i).2) ∈ condSetZ k m' a ↔ u ∈ condSetZ k m' a := by
        unfold condSetZ
        have hb_iff : (∀ j : Fin k, Function.update u i (-(u i).1, -(u i).2) j ∈ suppZ1 m' a) ↔
            ∀ j : Fin k, u j ∈ suppZ1 m' a := by
          constructor <;> intro h j
          · by_cases hji : j = i
            · subst hji; have hj := h j; simp only [Function.update_self] at hj
              simpa using suppZ1_symm m' a hj
            · simpa [Function.update, hji] using h j
          · by_cases hji : j = i
            · subst hji; simp only [Function.update_self]; exact suppZ1_symm m' a (h j)
            · simp [Function.update, hji, h j]
        have hsum : (∑ j : Fin k, B_exc m' a (Function.update u i (-(u i).1, -(u i).2) j).1
            (Function.update u i (-(u i).1, -(u i).2) j).2) =
            ∑ j : Fin k, B_exc m' a (u j).1 (u j).2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, B_exc_neg]
          · simp [Function.update, hji]
        simp only [Set.mem_ofPred_eq, hb_iff, hsum]
      dsimp only [FZ_star]
      rw [hprod_sym.signFlip u i]
      by_cases hu : u ∈ condSetZ k m' a <;> simp [hu, hmem]
    · intro u i σ
      have hmem : Function.update u i (toYZ m' (fromYZ m' (u i).1 (u i).2 ∘ σ)) ∈ condSetZ k m' a ↔
          u ∈ condSetZ k m' a := by
        unfold condSetZ
        have hb_iff : (∀ j : Fin k, Function.update u i (toYZ m' (fromYZ m' (u i).1 (u i).2 ∘ σ)) j ∈ suppZ1 m' a) ↔
            ∀ j : Fin k, u j ∈ suppZ1 m' a := by
          constructor <;> intro h j
          · by_cases hji : j = i
            · subst hji; have hj := h j; simp only [Function.update_self] at hj
              exact (suppZ1_perm m' a σ).mp hj
            · simpa [Function.update, hji] using h j
          · by_cases hji : j = i
            · subst hji; simp only [Function.update_self]; exact (suppZ1_perm m' a σ).mpr (h j)
            · simp [Function.update, hji, h j]
        have hsum : (∑ j : Fin k, B_exc m' a
            (Function.update u i (toYZ m' (fromYZ m' (u i).1 (u i).2 ∘ σ)) j).1
            (Function.update u i (toYZ m' (fromYZ m' (u i).1 (u i).2 ∘ σ)) j).2) =
            ∑ j : Fin k, B_exc m' a (u j).1 (u j).2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; rw [B_exc_perm]
          · simp [Function.update, hji]
        simp only [Set.mem_ofPred_eq, hb_iff, hsum]
      dsimp only [FZ_star]
      rw [hprod_sym.permInBlock u i σ]
      by_cases hu : u ∈ condSetZ k m' a <;> simp [hu, hmem]
    · intro u τ
      have hmem : u ∘ τ ∈ condSetZ k m' a ↔ u ∈ condSetZ k m' a := by
        unfold condSetZ
        have hb_iff : (∀ i : Fin k, (u ∘ τ) i ∈ suppZ1 m' a) ↔ ∀ i : Fin k, u i ∈ suppZ1 m' a :=
          ⟨fun h i => by simpa using h (τ.symm i), fun h i => h (τ i)⟩
        have hsum : (∑ i : Fin k, B_exc m' a ((u ∘ τ) i).1 ((u ∘ τ) i).2) =
            ∑ i : Fin k, B_exc m' a (u i).1 (u i).2 :=
          Equiv.sum_comp τ (fun i => B_exc m' a (u i).1 (u i).2)
        simp only [Set.mem_ofPred_eq, hb_iff, hsum]
      dsimp only [FZ_star]
      rw [hprod_sym.permBlocks u τ]
      by_cases hu : u ∈ condSetZ k m' a <;> simp [hu, hmem]
  -- Apply `cov_of_blockSymmetric` to both `fU_star` and `fZ_star`!
  obtain ⟨hfU_e, hfU_m, v_perp_U, σU_sq, hv_perp_U, hσU_pos, hcov_U, hσU_eq, hvpU_eq⟩ :=
    cov_of_blockSymmetric hk hfU_log hFU_sym
  obtain ⟨hfZ_e, hfZ_m, v_perp_Z, σZ_sq, hv_perp_Z, hσZ_pos, hcov_Z, hσZ_eq, hvpZ_eq⟩ :=
    cov_of_blockSymmetric hk hfZ_log hFZ_sym
  -- Expectation transfer under `T_all`: for any `φ` integrable w.r.t. `FZ_star`,
  -- `∫ u', φ u' * FZ_star u' ∂blocksMeasure = ∫ u, φ (T_all u) * FU_star u ∂blocksMeasure`!
  let μU_star := (blocksMeasure k m').withDensity (fun u => ENNReal.ofReal (FU_star u))
  let μZ_star := (blocksMeasure k m').withDensity (fun u' => ENNReal.ofReal (FZ_star u'))
  haveI : IsProbabilityMeasure μU_star := ⟨by
    dsimp only [μU_star]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hFU_int (.of_forall hFU_nn), hFU_mass, ENNReal.ofReal_one]⟩
  haveI : IsProbabilityMeasure μZ_star := ⟨by
    dsimp only [μZ_star]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hFZ_int (.of_forall hFZ_nn), hFZ_mass, ENNReal.ofReal_one]⟩
  have hpush_int : ∀ (φ : (Fin k → Vec m' × ℝ) → ℝ), Continuous φ →
      (∫ u', φ u' * FZ_star u' ∂blocksMeasure k m') =
      ∫ u, φ (T_all k m' a u) * FU_star u ∂blocksMeasure k m' := by
    intro φ hφ
    have h1 : (∫ u', φ u' ∂μZ_star) = ∫ u', φ u' * FZ_star u' ∂blocksMeasure k m' := by
      dsimp only [μZ_star]
      rw [integral_withDensity_eq_integral_toReal_smul hFZ_meas.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun u' => ?_)
      simp [ENNReal.toReal_ofReal (hFZ_nn u'), mul_comm]
    have h2 : (∫ u, φ (T_all k m' a u) ∂μU_star) = ∫ u, φ (T_all k m' a u) * FU_star u ∂blocksMeasure k m' := by
      dsimp only [μU_star]
      rw [integral_withDensity_eq_integral_toReal_smul hFU_meas.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp [ENNReal.toReal_ofReal (hFU_nn u), mul_comm]
    rw [← h1, ← h2]
    dsimp only [μZ_star, μU_star]
    rw [← hmap_FU_FZ, integral_map (T_all_measurable k m' a).aemeasurable hφ.aestronglyMeasurable]
  -- Transverse variances agree (`cov_Z` uses `v_perp_U`)!
  have hcov_Z' : LogConcaveEntropy278.Affine.cov fZ_star =
      Matrix.diagonal (fun idx : Fin (k * m' + k) => if idx.val < k * m' then v_perp_U else σZ_sq) := by
    rw [hcov_Z]
    by_cases hm' : 0 < m'
    · have hveq : v_perp_Z = v_perp_U := by
        rw [hvpZ_eq hm', hvpU_eq hm']
        have hcont : Continuous (fun u : Fin k → Vec m' × ℝ => ((u ⟨0, hk⟩).1 ⟨0, hm'⟩) ^ 2) :=
          ((continuous_apply (⟨0, hm'⟩ : Fin m')).comp (continuous_fst.comp (continuous_apply (⟨0, hk⟩ : Fin k)))).pow 2
        simpa only [T_all] using hpush_int _ hcont
      rw [hveq]
    · have hm0 : m' = 0 := by omega
      ext idx₁ idx₂
      by_cases h12 : idx₁ = idx₂
      · subst h12; simp [hm0]
      · simp [h12]
  -- Exact probability bound on moving in block `i` under `μU_star`:
  have hprob_move : ∀ i : Fin k,
      μU_star {u | 0 < B_exc m' a (u i).1 (u i).2} ≤ ENNReal.ofReal (3 * b) := by
    intro i
    have hEm : MeasurableSet {u : Fin k → Vec m' × ℝ | 0 < B_exc m' a (u i).1 (u i).2} :=
      (isOpen_lt continuous_const ((B_exc_continuous m' a).comp (continuous_apply i))).measurableSet
    dsimp only [μU_star]
    rw [hwd_FU, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hEm]
    have hle1 : μU ({u | 0 < B_exc m' a (u i).1 (u i).2} ∩ condSetU k m' a) ≤
        μU {u | 0 < B_exc m' a (u i).1 (u i).2} := measure_mono Set.inter_subset_left
    have hle2 : μU {u | 0 < B_exc m' a (u i).1 (u i).2} ≤ ENNReal.ofReal (2 * b) := by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k => μU1) i
      have hpre : {u : Fin k → Vec m' × ℝ | 0 < B_exc m' a (u i).1 (u i).2} =
          Function.eval i ⁻¹' {p : Vec m' × ℝ | 0 < B_exc m' a p.1 p.2} := rfl
      rw [hpre, hmp.measure_preimage
        (isOpen_lt continuous_const (B_exc_continuous m' a)).measurableSet.nullMeasurableSet]
      simpa only [b, mul_assoc] using pU1_prob_B_exc_pos m' ha hb100
    have hZA_inv : ZA⁻¹ ≤ 500 / 499 := by
      rw [inv_le_comm₀ hZA_pos (by norm_num)]; linarith
    calc ENNReal.ofReal ZA⁻¹ * μU ({u | 0 < B_exc m' a (u i).1 (u i).2} ∩ condSetU k m' a)
        ≤ ENNReal.ofReal ZA⁻¹ * ENNReal.ofReal (2 * b) :=
          mul_le_mul' le_rfl (hle1.trans hle2)
      _ = ENNReal.ofReal (ZA⁻¹ * (2 * b)) := (ENNReal.ofReal_mul (inv_pos.mpr hZA_pos).le).symm
      _ ≤ ENNReal.ofReal (3 * b) := ENNReal.ofReal_le_ofReal (by nlinarith)
  -- Axial variance bounds: `1/16 ≤ σU_sq ≤ 16`, `|σZ_sq - σU_sq| ≤ 27 * a * b`, `1/32 ≤ σZ_sq`!
  have hσU_ge : (1 : ℝ) / 16 ≤ σU_sq := by
    let i0 : Fin k := ⟨0, hk⟩
    have hfull : (1 : ℝ) / 8 ≤ ∫ u, (u i0).2 ^ 2 ∂μU := by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k => μU1) i0
      have hcont : Continuous (fun p : Vec m' × ℝ => p.2 ^ 2) := continuous_snd.pow 2
      have hcomp_int : (∫ u, (u i0).2 ^ 2 ∂μU) = ∫ p, p.2 ^ 2 ∂μU1 := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
      rw [hcomp_int]
      dsimp only [μU1, LogConcaveEntropy278.densityMeasure]
      rw [integral_withDensity_eq_integral_toReal_smul (pU1_upper m' ha.le hb100).measurable.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hfn : (fun p : Vec m' × ℝ => (ENNReal.ofReal (pU1 m' a p)).toReal • p.2 ^ 2) =
          (blockBody m' a).indicator (fun p => p.2 ^ 2 * (Va m' a)⁻¹) := by
        funext p
        rw [smul_eq_mul, ENNReal.toReal_ofReal (pU1_nonneg m' ha.le hb100 p)]
        by_cases hp : p ∈ blockBody m' a <;> simp [pU1, hp, mul_comm]
      rw [hfn, integral_indicator (blockBody_compact m' ha.le).isClosed.measurableSet,
        integral_mul_const, ← div_eq_mul_inv]
      exact (blockBody_estimates m' ha.le hb100).2.2.1
    have hbd16 : ∀ᵐ u ∂μU, (u i0).2 ^ 2 ≤ 16 := by
      filter_upwards [hae_μU_body] with u hu
      have hz4 : |(u i0).2| ≤ 4 :=
        ((fromYZ_mem_cutCube_iff m' (u i0).1 (u i0).2).mpr ⟨(hu i0).2.1, (hu i0).2.2⟩).2
      rw [← sq_abs]; nlinarith [abs_nonneg (u i0).2]
    have hint_z2 : Integrable (fun u : Fin k → Vec m' × ℝ => (u i0).2 ^ 2) μU :=
      (integrable_const (16 : ℝ)).mono'
        ((continuous_snd.comp (continuous_apply i0)).pow 2).aestronglyMeasurable
        (by filter_upwards [hbd16] with u hu; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hu)
    have hsplit := integral_add_compl (condSetU_closed k m' ha.le).measurableSet hint_z2
    have hcompl_le : (∫ u in (condSetU k m' a)ᶜ, (u i0).2 ^ 2 ∂μU) ≤ 16 / 500 := by
      have h1 : (∫ u in (condSetU k m' a)ᶜ, (u i0).2 ^ 2 ∂μU) ≤
          ∫ _u in (condSetU k m' a)ᶜ, (16 : ℝ) ∂μU :=
        setIntegral_mono_ae_restrict hint_z2.integrableOn (integrableOn_const (measure_ne_top μU _))
          (ae_restrict_of_ae hbd16)
      rw [setIntegral_const, smul_eq_mul] at h1
      have hμU_c : μU.real (condSetU k m' a)ᶜ ≤ 1 / 500 := by
        have hcomp_eq : μU (condSetU k m' a)ᶜ = μZ (condSetZ k m' a)ᶜ := by
          rw [measure_compl (condSetU_closed k m' ha.le).measurableSet (measure_ne_top μU _),
            measure_compl (condSetZ_closed k m' a).measurableSet (measure_ne_top μZ _),
            measure_univ, measure_univ, hμ_cond_eq]
        rw [Measure.real, hcomp_eq]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov_Z).trans
          (le_of_eq (ENNReal.toReal_ofReal (by norm_num)))
      linarith
    have hset_eq : (∫ u in condSetU k m' a, (u i0).2 ^ 2 ∂μU) = ZA * σU_sq := by
      have h1 : σU_sq = ∫ u, (u i0).2 ^ 2 ∂μU_star := by
        rw [hσU_eq]; dsimp only [μU_star, i0]
        rw [integral_withDensity_eq_integral_toReal_smul hFU_meas.ennreal_ofReal
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (.of_forall fun u => ?_)
        simp [ENNReal.toReal_ofReal (hFU_nn u), mul_comm]
      rw [h1]
      dsimp only [μU_star]
      rw [hwd_FU, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hZA_pos).le,
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hZA_pos.ne', one_mul]
    have hge_ZA : (1 : ℝ) / 8 - 16 / 500 ≤ ZA * σU_sq := by linarith
    have hle_σU : ZA * σU_sq ≤ σU_sq := mul_le_of_le_one_left hσU_pos.le hZA_le
    linarith
  have hσZ_diff : |σZ_sq - σU_sq| ≤ 27 * a * b := by
    let i0 : Fin k := ⟨0, hk⟩
    have hσZ_pull : σZ_sq = ∫ u, (T_chord m' a (u i0).1 (u i0).2) ^ 2 * FU_star u ∂blocksMeasure k m' := by
      rw [hσZ_eq]
      exact hpush_int (fun u' => (u' i0).2 ^ 2) ((continuous_snd.comp (continuous_apply i0)).pow 2)
    have hσU_mu : σU_sq = ∫ u, (u i0).2 ^ 2 ∂μU_star := by
      rw [hσU_eq]; dsimp only [μU_star, i0]
      rw [integral_withDensity_eq_integral_toReal_smul hFU_meas.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp [ENNReal.toReal_ofReal (hFU_nn u), mul_comm]
    have hσZ_mu : σZ_sq = ∫ u, (T_chord m' a (u i0).1 (u i0).2) ^ 2 ∂μU_star := by
      rw [hσZ_pull]; dsimp only [μU_star]
      rw [integral_withDensity_eq_integral_toReal_smul hFU_meas.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp [ENNReal.toReal_ofReal (hFU_nn u), mul_comm]
    have hae_Ustar : ∀ᵐ u ∂μU_star, u ∈ condSetU k m' a := by
      dsimp only [μU_star]
      rw [hwd_FU, ae_iff]
      change (ENNReal.ofReal ZA⁻¹ • μU.restrict (condSetU k m' a)) (condSetU k m' a)ᶜ = 0
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (condSetU_closed k m' ha.le).measurableSet.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    have hint1 : Integrable (fun u : Fin k → Vec m' × ℝ => (T_chord m' a (u i0).1 (u i0).2) ^ 2) μU_star := by
      refine (integrable_const (25 : ℝ)).mono'
        (((T_chord_measurable m' a).comp (measurable_pi_apply i0)).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hae_Ustar] with u hu
      have hz4 : |(u i0).2| ≤ 4 :=
        ((fromYZ_mem_cutCube_iff m' (u i0).1 (u i0).2).mpr ⟨(hu.1 i0).2.1, (hu.1 i0).2.2⟩).2
      have htd : |T_chord m' a (u i0).1 (u i0).2 - (u i0).2| ≤ a := (T_chord_sub_bound ha (hu.1 i0)).1
      have ht5 : |T_chord m' a (u i0).1 (u i0).2| ≤ 5 := by
        calc |T_chord m' a (u i0).1 (u i0).2|
            = |(T_chord m' a (u i0).1 (u i0).2 - (u i0).2) + (u i0).2| := by ring_nf
          _ ≤ |T_chord m' a (u i0).1 (u i0).2 - (u i0).2| + |(u i0).2| := abs_add_le _ _
          _ ≤ 5 := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [abs_nonneg (T_chord m' a (u i0).1 (u i0).2)]
    have hint2 : Integrable (fun u : Fin k → Vec m' × ℝ => (u i0).2 ^ 2) μU_star := by
      refine (integrable_const (16 : ℝ)).mono'
        ((continuous_snd.comp (continuous_apply i0)).pow 2).aestronglyMeasurable ?_
      filter_upwards [hae_Ustar] with u hu
      have hz4 : |(u i0).2| ≤ 4 :=
        ((fromYZ_mem_cutCube_iff m' (u i0).1 (u i0).2).mpr ⟨(hu.1 i0).2.1, (hu.1 i0).2.2⟩).2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [abs_nonneg (u i0).2]
    rw [hσZ_mu, hσU_mu, ← integral_sub hint1 hint2]
    let E0 : Set (Fin k → Vec m' × ℝ) := {u | 0 < B_exc m' a (u i0).1 (u i0).2}
    have hE0_meas : MeasurableSet E0 :=
      (isOpen_lt continuous_const ((B_exc_continuous m' a).comp (continuous_apply i0))).measurableSet
    have hdom : ∀ᵐ u ∂μU_star,
        |(T_chord m' a (u i0).1 (u i0).2) ^ 2 - (u i0).2 ^ 2| ≤ E0.indicator (fun _ => 9 * a) u := by
      filter_upwards [hae_Ustar] with u hu
      have hbd := T_chord_sub_bound ha (hu.1 i0)
      by_cases hB : 0 < B_exc m' a (u i0).1 (u i0).2
      · rw [Set.indicator_of_mem (show u ∈ E0 from hB)]
        have hz4 : |(u i0).2| ≤ 4 :=
          ((fromYZ_mem_cutCube_iff m' (u i0).1 (u i0).2).mpr ⟨(hu.1 i0).2.1, (hu.1 i0).2.2⟩).2
        have ht5 : |T_chord m' a (u i0).1 (u i0).2| ≤ 5 := by
          calc |T_chord m' a (u i0).1 (u i0).2|
              = |(T_chord m' a (u i0).1 (u i0).2 - (u i0).2) + (u i0).2| := by ring_nf
            _ ≤ |T_chord m' a (u i0).1 (u i0).2 - (u i0).2| + |(u i0).2| := abs_add_le _ _
            _ ≤ 5 := by linarith
        have hfac : (T_chord m' a (u i0).1 (u i0).2) ^ 2 - (u i0).2 ^ 2 =
            (T_chord m' a (u i0).1 (u i0).2 - (u i0).2) *
              (T_chord m' a (u i0).1 (u i0).2 + (u i0).2) := by ring
        rw [hfac, abs_mul]
        have hsum9 : |T_chord m' a (u i0).1 (u i0).2 + (u i0).2| ≤ 9 :=
          (abs_add_le _ _).trans (by linarith)
        calc |T_chord m' a (u i0).1 (u i0).2 - (u i0).2| * |T_chord m' a (u i0).1 (u i0).2 + (u i0).2|
            ≤ a * 9 := mul_le_mul hbd.1 hsum9 (abs_nonneg _) ha.le
          _ = 9 * a := by ring
      · have hB0 : B_exc m' a (u i0).1 (u i0).2 = 0 :=
          le_antisymm (not_lt.mp hB) (B_exc_nonneg m' a _ _)
        rw [hbd.2.2 hB0, sub_self, abs_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) u
    calc |∫ u, ((T_chord m' a (u i0).1 (u i0).2) ^ 2 - (u i0).2 ^ 2) ∂μU_star|
        ≤ ∫ u, |(T_chord m' a (u i0).1 (u i0).2) ^ 2 - (u i0).2 ^ 2| ∂μU_star :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u, E0.indicator (fun _ => 9 * a) u ∂μU_star :=
          integral_mono_ae (hint1.sub hint2).abs
            ((integrable_const (9 * a)).indicator hE0_meas) hdom
      _ = μU_star.real E0 * (9 * a) := by
          rw [integral_indicator hE0_meas, setIntegral_const, smul_eq_mul]
      _ ≤ (3 * b) * (9 * a) := by
          have hpr : μU_star.real E0 ≤ 3 * b :=
            (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hprob_move i0)).trans
              (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
          exact mul_le_mul_of_nonneg_right hpr (by positivity)
      _ = 27 * a * b := by ring
  have hσZ_ge : (1 : ℝ) / 32 ≤ σZ_sq := by
    have h1 := (abs_le.mp hσZ_diff).1
    have h2 : 27 * a * b ≤ 1 / 32 := by nlinarith
    linarith
  -- Unwhitened entropy gain: `diffEntropy fZ_star - diffEntropy fU_star ≥ d / 16`!
  have hdH_raw : d / 16 ≤ diffEntropy fZ_star - diffEntropy fU_star :=
    kblock_small_entropy_gain ha hb100 hZA_pos hZA_le inferInstance hae_μZ_supp hE_sumB hwd_FZ
      hFU_mass hFZ_mass hFZ_int hFZ_meas
  have hae_Ustar : ∀ᵐ u ∂μU_star, u ∈ condSetU k m' a := by
    dsimp only [μU_star]
    rw [hwd_FU, ae_iff]
    change (ENNReal.ofReal ZA⁻¹ • μU.restrict (condSetU k m' a)) (condSetU k m' a)ᶜ = 0
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (condSetU_closed k m' ha.le).measurableSet.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  exact kblock_small_whiten_bounds hk ha hb hfU_log hfZ_log hfU_e hfZ_e hfU_m hfZ_m
    hv_perp_U hσU_pos hσZ_pos hcov_U hcov_Z' hσU_ge hσZ_diff hσZ_ge hdH_raw
    inferInstance hmap_FU_FZ hae_Ustar hprob_move

/-! ## Component 3 main theorem: small & intermediate displacements (`0 ≤ t ≤ k^(3/2)`) -/

/-- **Component 3**: for all `1 ≤ k ≤ n`, `IsOrthProj P_F k`, `1 ≤ p ≤ ∞`, and `0 ≤ w`
with `t = √(nk) * w ≤ k^(3/2)`, constructs even isotropic log-concave `(f, g)` and coupling `π`
with displacement in `P_F`, `lpDispNorm p π ≤ ENNReal.ofReal w`, and
`diffEntropy g - diffEntropy f ≥ (1 / 1024000) * phiModulus p t`. -/
theorem thm_10_1_lower_small {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {P_F : Matrix (Fin n) (Fin n) ℝ} (hPF : IsOrthProj P_F k)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {w : ℝ} (hw : 0 ≤ w)
    (ht : Real.sqrt ((n : ℝ) * (k : ℝ)) * w ≤ (k : ℝ) ^ ((3 : ℝ) / 2)) :
    ∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
      IsotropicLogConcave f ∧ IsEvenDensity f ∧
      IsotropicLogConcave g ∧ IsEvenDensity g ∧
      IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
      (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
      lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
      (1 / 1024000 : ℝ) * phiModulus p (Real.sqrt ((n : ℝ) * (k : ℝ)) * w) ≤
        diffEntropy g - diffEntropy f := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · -- `w = 0`: take identical isotropic cube laws!
    let f := isoCubeDensity n
    let μ := LogConcaveEntropy278.densityMeasure volume f
    haveI : IsProbabilityMeasure μ := densityMeasure_isProb (isoCubeDensity_logConcave n)
    let diag : Vec n → Vec n × Vec n := fun x => (x, x)
    have hdiag_m : Measurable diag := measurable_id.prodMk measurable_id
    let π := μ.map diag
    have : IsProbabilityMeasure π := isProb_map hdiag_m.aemeasurable
    refine ⟨f, f, π, isoCubeDensity_isotropic n, isoCubeDensity_even n,
      isoCubeDensity_isotropic n, isoCubeDensity_even n, ⟨inferInstance, ?_, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only [π]; rw [Measure.map_map continuous_fst.measurable hdiag_m]
      exact Measure.map_id
    · dsimp only [π]; rw [Measure.map_map continuous_snd.measurable hdiag_m]
      exact Measure.map_id
    · dsimp only [π]
      have hrm : MeasurableSet {z : Vec n × Vec n | InRange P_F (z.2 - z.1)} :=
        (isClosed_eq (P_F.mulVecLin.continuous_of_finiteDimensional.comp
          (continuous_snd.sub continuous_fst)) (continuous_snd.sub continuous_fst)).measurableSet
      rw [ae_map_iff hdiag_m.aemeasurable hrm]
      exact Filter.Eventually.of_forall fun x => by simp [InRange, diag]
    · have hmeas_n : AEStronglyMeasurable (fun z : Vec n × Vec n => euclidNorm (z.2 - z.1)) π :=
        (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
      refine lpDispNorm_le_of_ae_le hp le_rfl hmeas_n ?_
      dsimp only [π]
      have hdm : MeasurableSet {z : Vec n × Vec n | euclidNorm (z.2 - z.1) ≤ 0} :=
        (isClosed_le (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)) continuous_const).measurableSet
      rw [ae_map_iff hdiag_m.aemeasurable hdm]
      exact Filter.Eventually.of_forall fun x => by simp [diag, euclidNorm, euclidNormSq]
    · simp [phiModulus_zero]
  · -- `w > 0`: run `kblock_small_witness` at `d = (1 / 32000) * phiModulus p t`!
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
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_rpos
    have hsqnk_pos : 0 < Real.sqrt ((n : ℝ) * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    set t : ℝ := Real.sqrt ((n : ℝ) * (k : ℝ)) * w
    have ht_pos : 0 < t := mul_pos hsqnk_pos hw_pos
    have hphi_pos : 0 < phiModulus p t := by
      unfold phiModulus
      rw [if_neg (not_le.mpr ht_pos)]
      split_ifs
      · exact ht_pos
      · exact Real.rpow_pos_of_pos ht_pos _
      · exact Real.rpow_pos_of_pos ht_pos _
    have hphi_le_k : phiModulus p t ≤ (k : ℝ) := by
      calc phiModulus p t ≤ phiModulus p ((k : ℝ) ^ ((3 : ℝ) / 2)) := phiModulus_mono hp ht
        _ = (k : ℝ) := phiModulus_k32 hk p
    set d : ℝ := (1 / 32000 : ℝ) * phiModulus p t
    have hd_pos : 0 < d := by positivity
    set b : ℝ := d / (k : ℝ)
    have hb_pos : 0 < b := div_pos hd_pos hk_pos
    have hb_le : b ≤ 1 / 20000 := by
      dsimp only [b, d]
      rw [div_le_iff₀ hk_pos]
      linarith
    set a : ℝ := b / Real.sqrt (m : ℝ)
    have ha_pos : 0 < a := div_pos hb_pos hsqm_pos
    have hab_eq : a * Real.sqrt ((m' + 1 : ℕ) : ℝ) = b := by
      rw [hm'_eq]; dsimp only [a]; field_simp [hsqm_pos.ne']
    have hkd_eq : (k : ℝ) * (a * Real.sqrt ((m' + 1 : ℕ) : ℝ)) = d := by
      rw [hab_eq]; dsimp only [b]; field_simp [hk_pos.ne']
    obtain ⟨f_blk, g_blk, π_blk, hf_blk, hf_blk_e, hg_blk, hg_blk_e, hπ_blk,
      hrange_blk, hLinf_blk, hL1_blk, hdH_blk⟩ :=
      kblock_small_witness (m' := m') hk ha_pos (hab_eq.symm ▸ hb_le)
    rw [hkd_eq] at hLinf_blk hL1_blk hdH_blk
    -- Show `√(nk) * a ≤ 2 * d`!
    have hsqnk_a_le : Real.sqrt ((n : ℝ) * (k : ℝ)) * a ≤ 2 * d := by
      have hsq_le : Real.sqrt ((n : ℝ) * (k : ℝ)) ≤ 2 * (k : ℝ) * Real.sqrt (m : ℝ) := by
        have h1 : (n : ℝ) * (k : ℝ) ≤ (2 * (k : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hm_rpos.le]
          nlinarith
        calc Real.sqrt ((n : ℝ) * (k : ℝ))
            ≤ Real.sqrt ((2 * (k : ℝ) * Real.sqrt (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
          _ = 2 * (k : ℝ) * Real.sqrt (m : ℝ) := Real.sqrt_sq (by positivity)
      have ha_eq : a = d / ((k : ℝ) * Real.sqrt (m : ℝ)) := by
        dsimp only [a, b]; rw [div_div]
      rw [ha_eq]
      calc Real.sqrt ((n : ℝ) * (k : ℝ)) * (d / ((k : ℝ) * Real.sqrt (m : ℝ)))
          ≤ (2 * (k : ℝ) * Real.sqrt (m : ℝ)) * (d / ((k : ℝ) * Real.sqrt (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hsq_le (by positivity)
        _ = 2 * d := by field_simp [hk_pos.ne', hsqm_pos.ne']
    -- Bound `lpDispNorm p π_blk ≤ ENNReal.ofReal w` in BOTH regimes (`d ≤ 1` and `1 < d`)!
    have : IsProbabilityMeasure π_blk := hπ_blk.prob
    have hmeas_norm : AEStronglyMeasurable
        (fun u : Vec (k * m' + k) × Vec (k * m' + k) => euclidNorm (u.2 - u.1)) π_blk :=
      (continuous_euclidNorm.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
    have hdisp_blk : lpDispNorm p π_blk (fun u => u.2 - u.1) ≤ ENNReal.ofReal w := by
      rcases le_or_gt d 1 with hd1 | hdgt1
      · -- Regime `d ≤ 1`:
        have hM_bound : ∀ᵐ u ∂π_blk, euclidNorm (u.2 - u.1) ≤ 16000 * a := by
          filter_upwards [hLinf_blk] with u hu
          have hsq2 : Real.sqrt (1 + d) ≤ 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by linarith)
          calc euclidNorm (u.2 - u.1) ≤ 8000 * a * Real.sqrt (1 + d) := hu
            _ ≤ 8000 * a * 2 := mul_le_mul_of_nonneg_left hsq2 (by positivity)
            _ = 16000 * a := by ring
        by_cases hpinf : p = ∞
        · refine (lpDispNorm_le_of_ae_le hp (by positivity) hmeas_norm hM_bound).trans
            (ENNReal.ofReal_le_ofReal ?_)
          rw [← mul_le_mul_iff_right₀ hsqnk_pos]
          have h1 : Real.sqrt ((n : ℝ) * (k : ℝ)) * (16000 * a) ≤ 32000 * d := by
            calc Real.sqrt ((n : ℝ) * (k : ℝ)) * (16000 * a)
                = 16000 * (Real.sqrt ((n : ℝ) * (k : ℝ)) * a) := by ring
              _ ≤ 16000 * (2 * d) := by linarith
              _ = 32000 * d := by ring
          have h2 : 32000 * d ≤ t := by
            have h32 : 32000 * d = phiModulus p t := by dsimp only [d]; ring
            rw [h32, hpinf]
            by_cases ht1 : t ≤ 1
            · unfold phiModulus; rw [if_neg (not_le.mpr ht_pos), if_pos ht1, if_pos rfl]
            · have ht_gt1 : 1 < t := lt_of_not_ge ht1
              unfold phiModulus; rw [if_neg (not_le.mpr ht_pos), if_neg ht1]
              calc t ^ ((2 : ℝ) / 3) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht_gt1.le (by norm_num)
                _ = t := Real.rpow_one t
          exact h1.trans h2
        · have hL1' : (∫ u, euclidNorm (u.2 - u.1) ∂π_blk) ≤ 16000 * a * d := by
            have had : 0 ≤ a * d := mul_nonneg ha_pos.le hd_pos.le
            calc (∫ u, euclidNorm (u.2 - u.1) ∂π_blk) ≤ 8000 * a * d := hL1_blk
              _ = 8000 * (a * d) := by ring
              _ ≤ 16000 * (a * d) := by linarith
              _ = 16000 * a * d := by ring
          have hinterp := lpDispNorm_le_interp hp hpinf (by positivity : 0 < 16000 * a)
            (by positivity : 0 < 16000 * a * d) hmeas_norm hM_bound hL1'
          refine hinterp.trans (ENNReal.ofReal_le_ofReal ?_)
          have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hpinf
          have hsimp : (16000 * a) ^ (1 - 1 / p.toReal) * (16000 * a * d) ^ (1 / p.toReal) =
              16000 * a * d ^ (1 / p.toReal) := by
            rw [Real.mul_rpow (by positivity) hd_pos.le, ← mul_assoc,
              ← Real.rpow_add (by positivity : 0 < 16000 * a), sub_add_cancel, Real.rpow_one]
          rw [hsimp, ← mul_le_mul_iff_right₀ hsqnk_pos]
          have h1 : Real.sqrt ((n : ℝ) * (k : ℝ)) * (16000 * a * d ^ (1 / p.toReal)) ≤
              32000 * d ^ (1 + 1 / p.toReal) := by
            rw [Real.rpow_add hd_pos, Real.rpow_one]
            calc Real.sqrt ((n : ℝ) * (k : ℝ)) * (16000 * a * d ^ (1 / p.toReal))
                = 16000 * (Real.sqrt ((n : ℝ) * (k : ℝ)) * a) * d ^ (1 / p.toReal) := by ring
              _ ≤ 16000 * (2 * d) * d ^ (1 / p.toReal) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqnk_a_le (by norm_num))
                    (Real.rpow_nonneg hd_pos.le _)
              _ = 32000 * (d * d ^ (1 / p.toReal)) := by ring
          have h2 : 32000 * d ^ (1 + 1 / p.toReal) ≤ t := by
            by_cases ht1 : t ≤ 1
            · have hphi_eq : phiModulus p t = t ^ ((1 : ℝ) / (1 + 1 / p.toReal)) := by
                unfold phiModulus; rw [if_neg (not_le.mpr ht_pos), if_pos ht1, if_neg hpinf]
              have hexp_pos : 0 < 1 + 1 / p.toReal := by positivity
              have hc_pow : ((1 / 32000 : ℝ) ^ (1 + 1 / p.toReal)) ≤ 1 / 32000 := by
                calc (1 / 32000 : ℝ) ^ (1 + 1 / p.toReal)
                    ≤ (1 / 32000 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [div_pos zero_lt_one hp_pos])
                  _ = 1 / 32000 := Real.rpow_one _
              calc 32000 * d ^ (1 + 1 / p.toReal)
                  = 32000 * ((1 / 32000 : ℝ) ^ (1 + 1 / p.toReal) *
                      (t ^ ((1 : ℝ) / (1 + 1 / p.toReal))) ^ (1 + 1 / p.toReal)) := by
                      dsimp only [d]; rw [hphi_eq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht_pos.le _)]
                _ = 32000 * ((1 / 32000 : ℝ) ^ (1 + 1 / p.toReal) * t) := by
                      rw [← Real.rpow_mul ht_pos.le, one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
                _ ≤ 32000 * ((1 / 32000 : ℝ) * t) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_pow ht_pos.le) (by norm_num)
                _ = t := by ring
            · push Not at ht1
              have hphi_eq : phiModulus p t = t ^ ((2 : ℝ) / 3) := by
                unfold phiModulus; rw [if_neg (not_le.mpr ht_pos), if_neg (not_le.mpr ht1)]
              have hd_pow : d ^ (1 + 1 / p.toReal) ≤ d := by
                calc d ^ (1 + 1 / p.toReal) ≤ d ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 (by linarith [div_pos zero_lt_one hp_pos])
                  _ = d := Real.rpow_one d
              calc 32000 * d ^ (1 + 1 / p.toReal)
                  ≤ 32000 * d := mul_le_mul_of_nonneg_left hd_pow (by norm_num)
                _ = t ^ ((2 : ℝ) / 3) := by dsimp only [d]; rw [hphi_eq]; ring
                _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num)
                _ = t := Real.rpow_one t
          exact h1.trans h2
      · -- Regime `1 < d`: `L^∞` bound alone suffices!
        have hM_bound : ∀ᵐ u ∂π_blk, euclidNorm (u.2 - u.1) ≤ 16000 * a * Real.sqrt d := by
          filter_upwards [hLinf_blk] with u hu
          have hsq : Real.sqrt (1 + d) ≤ 2 * Real.sqrt d := by
            have h1 : 1 + d ≤ (2 * Real.sqrt d) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith
            calc Real.sqrt (1 + d) ≤ Real.sqrt ((2 * Real.sqrt d) ^ 2) := Real.sqrt_le_sqrt h1
              _ = 2 * Real.sqrt d := Real.sqrt_sq (by positivity)
          calc euclidNorm (u.2 - u.1) ≤ 8000 * a * Real.sqrt (1 + d) := hu
            _ ≤ 8000 * a * (2 * Real.sqrt d) := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 16000 * a * Real.sqrt d := by ring
        refine (lpDispNorm_le_of_ae_le hp (by positivity) hmeas_norm hM_bound).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [← mul_le_mul_iff_right₀ hsqnk_pos]
        have htgt1 : 1 < t := by
          by_contra hle; push Not at hle
          have hphi1 : phiModulus p t ≤ 1 := by
            calc phiModulus p t ≤ phiModulus p 1 := phiModulus_mono hp hle
              _ = 1 := phiModulus_at_one p
          have : d ≤ 1 / 32000 := by dsimp only [d]; linarith
          linarith
        have hphi_eq : phiModulus p t = t ^ ((2 : ℝ) / 3) := by
          unfold phiModulus; rw [if_neg (not_le.mpr ht_pos), if_neg (not_le.mpr htgt1)]
        have h1 : Real.sqrt ((n : ℝ) * (k : ℝ)) * (16000 * a * Real.sqrt d) ≤
            32000 * d ^ ((3 : ℝ) / 2) := by
          have hd32 : d ^ ((3 : ℝ) / 2) = d * Real.sqrt d := by
            rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
              Real.rpow_add hd_pos, Real.rpow_one]
          rw [hd32]
          calc Real.sqrt ((n : ℝ) * (k : ℝ)) * (16000 * a * Real.sqrt d)
              = 16000 * (Real.sqrt ((n : ℝ) * (k : ℝ)) * a) * Real.sqrt d := by ring
            _ ≤ 16000 * (2 * d) * Real.sqrt d :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqnk_a_le (by norm_num))
                  (Real.sqrt_nonneg d)
            _ = 32000 * (d * Real.sqrt d) := by ring
        have h2 : 32000 * d ^ ((3 : ℝ) / 2) ≤ t := by
          have hc_pow : ((1 / 32000 : ℝ) ^ ((3 : ℝ) / 2)) ≤ 1 / 32000 := by
            calc (1 / 32000 : ℝ) ^ ((3 : ℝ) / 2) ≤ (1 / 32000 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
              _ = 1 / 32000 := Real.rpow_one _
          calc 32000 * d ^ ((3 : ℝ) / 2)
              = 32000 * ((1 / 32000 : ℝ) ^ ((3 : ℝ) / 2) * (t ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) := by
                  dsimp only [d]; rw [hphi_eq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht_pos.le _)]
            _ = 32000 * ((1 / 32000 : ℝ) ^ ((3 : ℝ) / 2) * t) := by
                  rw [← Real.rpow_mul ht_pos.le, show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one]
            _ ≤ 32000 * ((1 / 32000 : ℝ) * t) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_pow ht_pos.le) (by norm_num)
            _ = t := by ring
        exact h1.trans h2
    -- Embed into `Vec n` aligned with `P_F`!
    obtain ⟨f, g, π, hf, hfe, hg, hge, hπ, hrange, hdisp, hdH_eq⟩ :=
      embed_blocks_to_subspace_isotropic hdim hPF hf_blk hf_blk_e hg_blk hg_blk_e hπ_blk hrange_blk hdisp_blk
    refine ⟨f, g, π, hf, hfe, hg, hge, hπ, hrange, hdisp, ?_⟩
    rw [hdH_eq]
    have hconst : (1 / 1024000 : ℝ) * phiModulus p t = d / 32 := by dsimp only [d]; ring
    rw [hconst]
    exact hdH_blk

end ProjectionLoss.SubspaceRank

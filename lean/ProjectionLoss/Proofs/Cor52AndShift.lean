-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.BasicHelpers

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProjectionLoss

/-!
# Deductions from Theorem 5.1: Rotated Frame, Corollary 5.2, and Intro Shift Bound

All three results follow directly from `thm_5_1` with zero additional external inputs.
-/

/-- **Theorem 5.1 (arbitrary orthogonal frame)** from `thm_5_1`. -/
theorem thm_5_1_rotated_of_profile {C : ℝ}
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec d × Vec k → ℝ), IsotropicLogConcave (f ∘ coordSplit d k) →
        shadowIntegral f ≤ (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k)
    {d k : ℕ} (hk : 1 ≤ k) {f : Vec (d + k) → ℝ} (hf : IsotropicLogConcave f)
    {Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ} (hQ : IsOrthogonalMatrix Q) :
    shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
      (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k := by
  have hrot := hQ.rotateDensity_isotropic hf
  have hcomp : (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ∘ coordSplit d k =
      rotateDensity Q f := by
    funext x
    simp only [Function.comp_apply, coordJoin_coordSplit]
  rw [← hcomp] at hrot
  exact hprof d k hk _ hrot

/-- **Corollary 5.2 (`cor:loss`)** from `thm_5_1` (using `LogConcaveEntropy278.kl_loss`). -/
theorem cor_5_2_of_profile {C : ℝ} (hC : 0 < C)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec d × Vec k → ℝ), IsotropicLogConcave (f ∘ coordSplit d k) →
        shadowIntegral f ≤ (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (d k : ℕ), 1 ≤ k →
        ∀ (f : Vec d × Vec k → ℝ), IsotropicLogConcave (f ∘ coordSplit d k) →
          0 ≤ gaussDeficit (f ∘ coordSplit d k) - gaussDeficit (marginalFst f) ∧
          gaussDeficit (f ∘ coordSplit d k) - gaussDeficit (marginalFst f) ≤
            (k : ℝ) / 2 * Real.log (((d + k : ℕ) : ℝ) / (k : ℝ)) + C' * (k : ℝ) := by
  let C' : ℝ := max 1 (Real.log (2 * Real.pi * Real.exp 1) / 2 + Real.log C)
  refine ⟨C', by positivity, fun d k hk f hf => ?_⟩
  have hiso : LogConcaveEntropy278.Isotropic (f ∘ LogConcaveEntropy278.split d k) := hf.toIsotropic
  have hlaw₁ : LogConcaveEntropy278.Law volume (marginalFst f) := law_marginalFst hf.logLaw
  have hlaw₂ : LogConcaveEntropy278.Law volume (fun z : Vec k => ∫ y : Vec d, f (y, z)) :=
    law_marginalSnd hf.logLaw
  obtain ⟨_, _, hMmax⟩ := hf.logLaw.mode
  have hdom : ∀ᵐ z ∂volume.prod volume, f z ≤ shadowProfile f z.1 := .of_forall fun ⟨y, z⟩ => by
    have hbdd : BddAbove (Set.range fun z' : Vec k => f (y, z')) :=
      ⟨_, Set.forall_mem_range.mpr fun z' => by
        simpa only [Function.comp_apply, coordSplit_coordJoin] using hMmax (coordJoin y z')⟩
    exact le_ciSup hbdd z
  have hshad_int : Integrable (shadowProfile f) volume := integrable_shadowProfile hf.logLaw
  have hshad_bound : (∫ y, shadowProfile f y) ≤ (C * Real.sqrt (((d + k : ℕ) : ℝ) / k)) ^ k :=
    hprof d k hk f hf
  have hkl := LogConcaveEntropy278.kl_loss hiso hlaw₁ hlaw₂
    (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) hdom hshad_int hC hk hshad_bound
  obtain ⟨_, _, h0, hub⟩ := hkl
  have ⟨hiso₁, _⟩ := LogConcaveEntropy278.isotropic_marginals hiso hlaw₁ hlaw₂
    (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  have heq : (LogConcaveEntropy278.standardKL (f ∘ LogConcaveEntropy278.split d k)).toReal -
      (LogConcaveEntropy278.standardKL (marginalFst f)).toReal =
      gaussDeficit (f ∘ coordSplit d k) - gaussDeficit (marginalFst f) := by
    rw [hiso.kl_toReal, hiso₁.kl_toReal]
    rfl
  rw [heq] at h0 hub
  refine ⟨h0, hub.trans ?_⟩
  have hle : Real.log (2 * Real.pi * Real.exp 1) / 2 + Real.log C ≤ C' := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
  linarith

/-- Elementary 1D unimodal L¹ shift bound: if `φ : ℝ → ℝ` is nonnegative, integrable,
bounded by `M`, nondecreasing on `(-∞, z₀]`, and nonincreasing on `[z₀, ∞)`, then for all `t`,
`∫ |φ(z + t) - φ(z)| dz ≤ 3 * M * |t|`. -/
private theorem l1_shift_unimodal {φ : ℝ → ℝ} {M z₀ : ℝ}
    (hnn : ∀ z, 0 ≤ φ z) (hint : Integrable φ volume) (hleM : ∀ z, φ z ≤ M)
    (hinc : ∀ x y, x ≤ y → y ≤ z₀ → φ x ≤ φ y)
    (hdec : ∀ x y, z₀ ≤ x → x ≤ y → φ y ≤ φ x)
    (t : ℝ) :
    (∫ z : ℝ, |φ (z + t) - φ z|) ≤ 3 * M * |t| := by
  have hM : 0 ≤ M := (hnn z₀).trans (hleM z₀)
  rcases eq_or_ne t 0 with rfl | htne
  · simp
  -- Reduce to `t > 0` by substituting `z ↦ z - t` when `t < 0`:
  suffices hpos : ∀ s : ℝ, 0 < s → (∫ z : ℝ, |φ (z + s) - φ z|) ≤ 3 * M * s by
    rcases lt_or_gt_of_ne htne with ht | ht
    · have hsub : (∫ z : ℝ, |φ (z + t) - φ z|) = ∫ z : ℝ, |φ (z + (-t)) - φ z| := by
        rw [← integral_add_right_eq_self (fun z => |φ (z + t) - φ z|) (-t)]
        congr 1; funext z
        rw [show z + -t + t = z by ring, abs_sub_comm]
      rw [hsub, abs_of_neg ht]
      exact hpos (-t) (neg_pos.mpr ht)
    · rw [abs_of_pos ht]
      exact hpos t ht
  intro s hs
  have hint_shift : Integrable (fun z : ℝ => φ (z + s)) volume := hint.comp_add_right s
  have hint_abs : Integrable (fun z : ℝ => |φ (z + s) - φ z|) volume :=
    (hint_shift.sub hint).abs
  -- Split `ℝ` into `Iic (z₀ - s)`, `Ioc (z₀ - s) z₀`, and `Ioi z₀`:
  have hsplit1 : (∫ z : ℝ, |φ (z + s) - φ z|) =
      (∫ z in Set.Iic z₀, |φ (z + s) - φ z|) + ∫ z in Set.Ioi z₀, |φ (z + s) - φ z| := by
    have hdisj : Disjoint (Set.Iic z₀) (Set.Ioi z₀) := Set.Iic_disjoint_Ioi le_rfl
    have hunion : Set.Iic z₀ ∪ Set.Ioi z₀ = Set.univ := Set.Iic_union_Ioi
    rw [← setIntegral_union hdisj measurableSet_Ioi hint_abs.integrableOn hint_abs.integrableOn,
      hunion, setIntegral_univ]
  have hsplit2 : (∫ z in Set.Iic z₀, |φ (z + s) - φ z|) =
      (∫ z in Set.Iic (z₀ - s), |φ (z + s) - φ z|) +
      ∫ z in Set.Ioc (z₀ - s) z₀, |φ (z + s) - φ z| := by
    have hdisj : Disjoint (Set.Iic (z₀ - s)) (Set.Ioc (z₀ - s) z₀) :=
      Set.Iic_disjoint_Ioc le_rfl
    have hunion : Set.Iic (z₀ - s) ∪ Set.Ioc (z₀ - s) z₀ = Set.Iic z₀ :=
      Set.Iic_union_Ioc_eq_Iic (by linarith)
    rw [← setIntegral_union hdisj measurableSet_Ioc hint_abs.integrableOn hint_abs.integrableOn,
      hunion]
  -- Piece 1: `z ≤ z₀ - s` => `φ(z) ≤ φ(z + s)`, integral = `∫_{Ioc (z₀ - s) z₀} φ ≤ M * s`
  have h1 : (∫ z in Set.Iic (z₀ - s), |φ (z + s) - φ z|) ≤ M * s := by
    have heq : (∫ z in Set.Iic (z₀ - s), |φ (z + s) - φ z|) =
        ∫ z in Set.Iic (z₀ - s), (φ (z + s) - φ z) := by
      refine setIntegral_congr_fun measurableSet_Iic fun z hz => ?_
      have hle : φ z ≤ φ (z + s) := hinc z (z + s) (by linarith) (by linarith [Set.mem_Iic.mp hz])
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    rw [heq, integral_sub hint_shift.integrableOn hint.integrableOn]
    have hshift : (∫ z in Set.Iic (z₀ - s), φ (z + s)) = ∫ u in Set.Iic z₀, φ u := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
        ← integral_add_right_eq_self (fun u => (Set.Iic z₀).indicator φ u) s]
      congr 1; funext z
      by_cases hz : z ≤ z₀ - s
      · have hz' : z + s ≤ z₀ := by linarith
        simp [Set.mem_Iic, hz, hz']
      · have hz' : ¬ z + s ≤ z₀ := by linarith
        simp [Set.mem_Iic, hz, hz']
    rw [hshift]
    have hunion : Set.Iic (z₀ - s) ∪ Set.Ioc (z₀ - s) z₀ = Set.Iic z₀ :=
      Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hdisj : Disjoint (Set.Iic (z₀ - s)) (Set.Ioc (z₀ - s) z₀) :=
      Set.Iic_disjoint_Ioc le_rfl
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
    have hsub : (∫ u in Set.Iic (z₀ - s), φ u) + (∫ u in Set.Ioc (z₀ - s) z₀, φ u) -
        ∫ z in Set.Iic (z₀ - s), φ z = ∫ u in Set.Ioc (z₀ - s) z₀, φ u := by ring
    rw [hsub]
    calc (∫ u in Set.Ioc (z₀ - s) z₀, φ u)
        ≤ ∫ _u in Set.Ioc (z₀ - s) z₀, M :=
          setIntegral_mono_on hint.integrableOn
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Ioc fun u _ => hleM u
      _ = M * s := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            show z₀ - (z₀ - s) = s by ring, ENNReal.toReal_ofReal hs.le, mul_comm]
  -- Piece 2: `z ∈ Ioc (z₀ - s) z₀` => `|φ(z + s) - φ(z)| ≤ M`, integral `≤ M * s`
  have h2 : (∫ z in Set.Ioc (z₀ - s) z₀, |φ (z + s) - φ z|) ≤ M * s := by
    calc (∫ z in Set.Ioc (z₀ - s) z₀, |φ (z + s) - φ z|)
        ≤ ∫ _z in Set.Ioc (z₀ - s) z₀, M := by
          refine setIntegral_mono_on hint_abs.integrableOn
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Ioc fun z _ => ?_
          rw [abs_le]
          constructor <;> linarith [hnn (z + s), hnn z, hleM (z + s), hleM z]
      _ = M * s := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            show z₀ - (z₀ - s) = s by ring, ENNReal.toReal_ofReal hs.le, mul_comm]
  -- Piece 3: `z > z₀` => `φ(z + s) ≤ φ(z)`, integral = `∫_{Ioc z₀ (z₀ + s)} φ ≤ M * s`
  have h3 : (∫ z in Set.Ioi z₀, |φ (z + s) - φ z|) ≤ M * s := by
    have heq : (∫ z in Set.Ioi z₀, |φ (z + s) - φ z|) =
        ∫ z in Set.Ioi z₀, (φ z - φ (z + s)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      have hle : φ (z + s) ≤ φ z := hdec z (z + s) (Set.mem_Ioi.mp hz).le (by linarith)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [heq, integral_sub hint.integrableOn hint_shift.integrableOn]
    have hshift : (∫ z in Set.Ioi z₀, φ (z + s)) = ∫ u in Set.Ioi (z₀ + s), φ u := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self (fun u => (Set.Ioi (z₀ + s)).indicator φ u) s]
      congr 1; funext z
      by_cases hz : z₀ < z
      · have hz' : z₀ + s < z + s := by linarith
        simp [Set.mem_Ioi, hz, hz']
      · have hz' : ¬ z₀ + s < z + s := by linarith
        simp [Set.mem_Ioi, hz, hz']
    rw [hshift]
    have hunion : Set.Ioc z₀ (z₀ + s) ∪ Set.Ioi (z₀ + s) = Set.Ioi z₀ :=
      Set.Ioc_union_Ioi_eq_Ioi (by linarith)
    have hdisj : Disjoint (Set.Ioc z₀ (z₀ + s)) (Set.Ioi (z₀ + s)) :=
      Set.Ioc_disjoint_Ioi le_rfl
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
    have hsub : (∫ u in Set.Ioc z₀ (z₀ + s), φ u) + (∫ u in Set.Ioi (z₀ + s), φ u) -
        ∫ u in Set.Ioi (z₀ + s), φ u = ∫ u in Set.Ioc z₀ (z₀ + s), φ u := by ring
    rw [hsub]
    calc (∫ u in Set.Ioc z₀ (z₀ + s), φ u)
        ≤ ∫ _u in Set.Ioc z₀ (z₀ + s), M :=
          setIntegral_mono_on hint.integrableOn
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Ioc fun u _ => hleM u
      _ = M * s := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            show z₀ + s - z₀ = s by ring, ENNReal.toReal_ofReal hs.le, mul_comm]
  linarith

/-- Given a unit vector `v ∈ ℝ^n` (`n ≥ 1`), there exists an orthogonal matrix `Q` whose
last row is `v` (equivalently `Qᵀ e_{n-1} = v`), constructed via a Householder reflection. -/
private theorem exists_orth_last_row {n : ℕ} (hn : 1 ≤ n) (v : Vec n) (hv : euclidNorm v = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsOrthogonalMatrix Q ∧
      Q.transpose.mulVec (Pi.single ⟨n - 1, by omega⟩ 1) = v := by
  let idx : Fin n := ⟨n - 1, by omega⟩
  let e : Vec n := Pi.single idx 1
  have hv2 : euclidNormSq v = 1 := by
    rw [← euclidNorm_sq, hv, one_pow]
  have he2 : euclidNormSq e = 1 := by
    simp only [euclidNormSq, e]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ idx) h
  by_cases hve : v = e
  · refine ⟨1, by simp [IsOrthogonalMatrix], ?_⟩
    rw [Matrix.transpose_one, Matrix.one_mulVec, hve]
  · let w : Vec n := v - e
    have hw_sq : euclidNormSq w = 2 * (1 - dot v e) := by
      have h1 : euclidNormSq w = euclidNormSq v - 2 * dot v e + euclidNormSq e := by
        simp only [w, euclidNormSq, dot, Pi.sub_apply, sub_sq, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum]
        have hmid : (∑ i : Fin n, 2 * v i * e i) = ∑ i : Fin n, 2 * (v i * e i) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hmid]
      linarith [h1, hv2, he2]
    have hw_pos : 0 < euclidNormSq w := by
      have hne : ∃ i, w i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hve; funext i; exact sub_eq_zero.mp (hall i)
      obtain ⟨i, hi⟩ := hne
      calc 0 < (w i) ^ 2 := sq_pos_of_ne_zero hi
        _ ≤ ∑ j : Fin n, (w j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    have hwe : dot w e = -(1 - dot v e) := by
      have : dot w e = dot v e - dot e e := dot_sub_left v e e
      rw [dot_self, he2] at this
      linarith
    let c : ℝ := 2 / euclidNormSq w
    let Q : Matrix (Fin n) (Fin n) ℝ :=
      1 - Matrix.of fun i j => c * (w i * w j)
    have hQsymm : Q.transpose = Q := by
      ext i j
      simp only [Q, Matrix.sub_apply, Matrix.one_apply,
        Matrix.transpose_apply, Matrix.of_apply, mul_comm (w j) (w i)]
      by_cases h : i = j <;> simp [h, eq_comm]
    refine ⟨Q, ?_, ?_⟩
    · rw [IsOrthogonalMatrix, hQsymm]
      ext i j
      simp only [Matrix.mul_apply, Q, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      have hsum : (∑ k : Fin n,
          ((if i = k then (1 : ℝ) else 0) - c * (w i * w k)) *
          ((if k = j then (1 : ℝ) else 0) - c * (w k * w j))) =
          (if i = j then (1 : ℝ) else 0) - 2 * c * (w i * w j) +
            c ^ 2 * (w i * w j) * euclidNormSq w := by
        have hstep : ∀ k : Fin n,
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
      have hc : c ^ 2 * euclidNormSq w = 2 * c := by
        dsimp [c]; field_simp [hw_pos.ne']
      have hcancel : -2 * c * (w i * w j) + c ^ 2 * (w i * w j) * euclidNormSq w = 0 := by
        have := congrArg (fun t => t * (w i * w j)) hc
        linarith
      linarith
    · rw [hQsymm]
      funext i
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      have hsum : (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) =
          e i - c * w i * dot w e := by
        have hstep : ∀ j : Fin n,
            ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j =
            (if i = j then e j else 0) - (c * w i) * (w j * e j) := fun j => by
          by_cases hij : i = j <;> simp [hij] <;> ring
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i, ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte, dot]
      change (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - c * (w i * w j)) * e j) = v i
      rw [hsum]
      have hce : c * dot w e = -1 := by
        dsimp [c]
        rw [hw_sq, hwe]
        have hne : 1 - dot v e ≠ 0 := by linarith
        field_simp [hne]
      have : e i - c * w i * dot w e = e i - (c * dot w e) * w i := by ring
      rw [this, hce]
      simp [w]

/-- **Introduction shift bound** (Section 1, after `(1.2)`) from `thm_5_1`. -/
theorem intro_shift_bound_of_profile {C : ℝ} (hC : 0 < C)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec d × Vec k → ℝ), IsotropicLogConcave (f ∘ coordSplit d k) →
        shadowIntegral f ≤ (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (v : Vec n), euclidNorm v = 1 →
        ∀ (t : ℝ),
          (∫ x : Vec n, |f (x + t • v) - f x|) ≤ C' * Real.sqrt (n : ℝ) * |t| := by
  refine ⟨3 * C, by positivity, fun n hn f hf v hv t => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Q, hQ, hQv⟩ := exists_orth_last_row hn v hv
  let g : Vec (d + 1) → ℝ := rotateDensity Q f
  have hg_iso : IsotropicLogConcave g := hQ.rotateDensity_isotropic hf
  let g_sp : Vec d × Vec 1 → ℝ := fun p => g (coordJoin p.1 p.2)
  have hg_sp_iso : IsotropicLogConcave (g_sp ∘ coordSplit d 1) := by
    have : g_sp ∘ coordSplit d 1 = g := by
      funext x; simp only [Function.comp_apply, g_sp, coordJoin_coordSplit]
    rwa [this]
  have hshad := hprof d 1 le_rfl g_sp hg_sp_iso
  -- Change of variables `x = Qᵀ u`:
  let e_last : Vec (d + 1) := Pi.single ⟨d, by omega⟩ 1
  have hchange : (∫ x : Vec (d + 1), |f (x + t • v) - f x|) =
      ∫ u : Vec (d + 1), |g (u + t • e_last) - g u| := by
    have htr := LogConcaveEntropy278.Affine.integral_transform hQ.toLinearEquiv 0
      (fun x => |f (x + t • v) - f x|)
    rw [← htr]
    congr 1; funext u
    simp only [LogConcaveEntropy278.Affine.transform, sub_zero,
      ← LogConcaveEntropy278.Affine.mat_det, hQ.mat_toLinearEquiv, hQ.abs_det, div_one, g,
      rotateDensity, Matrix.mulVec_add, Matrix.mulVec_smul]
    have heq : Q.transpose.mulVec e_last = v := hQv
    rw [heq]
    rfl
  rw [hchange]
  -- Rewrite via `coordSplit d 1` and Fubini:
  let hfn : Vec d × Vec 1 → ℝ := fun p => |g_sp (p.1, p.2 + fun _ => t) - g_sp p|
  have hsp_eq : (∫ u : Vec (d + 1), |g (u + t • e_last) - g u|) =
      ∫ p : Vec d × Vec 1, hfn p ∂volume.prod volume := by
    rw [← LogConcaveEntropy278.integral_split hfn]
    congr 1; funext u
    simp only [hfn, g_sp]
    have hjoin : coordJoin (LogConcaveEntropy278.split d 1 u).1
        ((LogConcaveEntropy278.split d 1 u).2 + fun _ => t) = u + t • e_last := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [coordJoin, Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_last,
          Pi.single_apply]
        have hne : (Fin.castAdd 1 a : Fin (d + 1)) ≠ ⟨d, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [hne, ↓reduceIte, mul_zero, add_zero]
        change u (finSumFinEquiv (Sum.inl a)) = u (Fin.castAdd 1 a)
        simp [finSumFinEquiv]
      · fin_cases b
        have hnat : Fin.natAdd d (⟨0, by omega⟩ : Fin 1) = ⟨d, by omega⟩ := by ext; simp
        rw [coordJoin, Fin.append_right]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_last,
          Pi.single_apply, hnat, ↓reduceIte, mul_one]
        change u (finSumFinEquiv (Sum.inr 0)) + t = u ⟨d, by omega⟩ + t
        simp only [finSumFinEquiv_apply_right, add_left_inj]
        congr 1
    rw [hjoin]
    congr 2
    exact (congrArg g (coordJoin_coordSplit u)).symm
  rw [hsp_eq]
  have hint_hfn : Integrable hfn (volume.prod volume) := by
    have h1 : Integrable g_sp (volume.prod volume) :=
      ((LogConcaveEntropy278.law_split_iff g_sp).mp hg_sp_iso.logLaw.law).integrable
    have h2 : Integrable (fun p : Vec d × Vec 1 => g_sp (p.1, p.2 + fun _ => t)) (volume.prod volume) := by
      have hmp : MeasurePreserving (fun p : Vec d × Vec 1 => (p.1, p.2 + fun _ => t))
          (volume.prod volume) (volume.prod volume) :=
        MeasurePreserving.prod (MeasurePreserving.id volume) (measurePreserving_add_right volume (fun _ => t))
      exact hmp.integrable_comp_of_integrable h1
    exact (h2.sub h1).abs
  rw [integral_prod _ hint_hfn]
  have hshad_int : Integrable (shadowProfile g_sp) volume := integrable_shadowProfile hg_sp_iso.logLaw
  have hslice_le : ∀ᵐ y : Vec d,
      (∫ z : Vec 1, hfn (y, z)) ≤ 3 * shadowProfile g_sp y * |t| := by
    have hlaw_sp := (LogConcaveEntropy278.law_split_iff g_sp).mp hg_sp_iso.logLaw.law
    filter_upwards [hlaw_sp.integrable.prod_right_ae] with y hy_int
    -- Convert `Vec 1` integral to `ℝ` integral via `MeasurableEquiv.funUnique (Fin 1) ℝ`:
    let φ : ℝ → ℝ := fun r => g_sp (y, fun _ => r)
    have hφ_int : Integrable φ volume := by
      have hmp := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
      exact hmp.integrable_comp_of_integrable hy_int
    have h1d_eq : (∫ z : Vec 1, hfn (y, z)) = ∫ r : ℝ, |φ (r + t) - φ r| := by
      have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      rw [← hmp.integral_comp']
      congr 1; funext z
      simp only [hfn, φ, MeasurableEquiv.funUnique_apply]
      have hz1 : (fun _ : Fin 1 => z default + t) = z + fun _ => t := by
        funext i; fin_cases i; rfl
      have hz2 : (fun _ : Fin 1 => z default) = z := by
        funext i; fin_cases i; rfl
      rw [hz1, hz2]
    rw [h1d_eq]
    -- Show `φ` is unimodal with peak `≤ shadowProfile g_sp y`:
    obtain ⟨_, _, hMmax⟩ := hg_sp_iso.logLaw.mode
    have hbdd : BddAbove (Set.range fun z : Vec 1 => g_sp (y, z)) :=
      ⟨_, Set.forall_mem_range.mpr fun z => by
        simpa only [Function.comp_apply, coordSplit_coordJoin] using hMmax (coordJoin y z)⟩
    have hφ_nn : ∀ r, 0 ≤ φ r := fun r => by
      have := hg_sp_iso.logLaw.nonneg (coordJoin y (fun _ => r))
      simpa only [Function.comp_apply, coordSplit_coordJoin] using this
    have hφ_le : ∀ r, φ r ≤ shadowProfile g_sp y := fun r => le_ciSup hbdd (fun _ => r)
    by_cases h0 : shadowProfile g_sp y = 0
    · have hφ0 : ∀ r, φ r = 0 := fun r => le_antisymm (by rw [← h0]; exact hφ_le r) (hφ_nn r)
      simp [hφ0, h0]
    · have hpos : 0 < shadowProfile g_sp y :=
        lt_of_le_of_ne ((hφ_nn 0).trans (hφ_le 0)) (Ne.symm h0)
      -- Attain the supremum at some `z₀` (compact superlevel `{r | shadow/2 ≤ φ r}`):
      have hcomp_sp : IsCompact {x : Vec (d + 1) | shadowProfile g_sp y / 2 ≤ g x} :=
        LogConcaveEntropy278.compact_superlevel hg_iso.logLaw.nonneg hg_iso.logLaw.mass
          hg_iso.logLaw.upper hg_iso.logLaw.concave (half_pos hpos)
      have hcont_line : Continuous (fun r : ℝ => coordJoin y (fun _ : Fin 1 => r)) := by
        refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [coordJoin, Fin.append_left]; exact continuous_const
        · simp only [coordJoin, Fin.append_right]; exact continuous_id
      have hφ_usc : UpperSemicontinuous φ :=
        fun r c hc => hcont_line.continuousAt.eventually (hg_iso.logLaw.upper _ c hc)
      have hne_s : {r : ℝ | shadowProfile g_sp y / 2 ≤ φ r}.Nonempty := by
        obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup (half_lt_self hpos)
        have hz' : shadowProfile g_sp y / 2 ≤ g_sp (y, z) := hz.le
        refine ⟨z 0, ?_⟩
        have : (fun _ : Fin 1 => z 0) = z := by funext i; fin_cases i; rfl
        simpa only [Set.mem_ofPred_eq, φ, this] using hz'
      have hcomp_s : IsCompact {r : ℝ | shadowProfile g_sp y / 2 ≤ φ r} := by
        have hbd : Bornology.IsBounded {r : ℝ | shadowProfile g_sp y / 2 ≤ φ r} := by
          obtain ⟨R, hR⟩ := hcomp_sp.isBounded.exists_norm_le
          refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun r hr => ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 := hR _ hr
          have h2 := norm_le_pi_norm (coordJoin y (fun _ : Fin 1 => r)) (Fin.natAdd d 0)
          simpa only [coordJoin, Fin.append_right] using h2.trans h1
        exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hφ_usc.isClosed_preimage _, hbd⟩
      obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := UpperSemicontinuousOn.exists_isMaxOn hne_s hcomp_s
        (hφ_usc.upperSemicontinuousOn _)
      have hr₀_top : ∀ r, φ r ≤ φ r₀ := fun r => by
        rcases le_total (shadowProfile g_sp y / 2) (φ r) with h | h
        · exact hr₀_max h
        · exact h.trans hr₀_mem
      have hr₀_pos : 0 < φ r₀ := (half_pos hpos).trans_le hr₀_mem
      -- Log-concavity of `φ`:
      have hφ_lc : ConcaveOn ℝ {r : ℝ | 0 < φ r} (fun r => Real.log (φ r)) := by
        refine ⟨?_, ?_⟩
        · intro r₁ hr₁ r₂ hr₂ a b ha hb hab
          have hlin : coordJoin y (fun _ : Fin 1 => a • r₁ + b • r₂) =
              a • coordJoin y (fun _ : Fin 1 => r₁) + b • coordJoin y (fun _ : Fin 1 => r₂) := by
            funext i
            refine Fin.addCases (fun c => ?_) (fun c => ?_) i
            · simp only [coordJoin, Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [← add_mul, hab, one_mul]
            · simp only [coordJoin, Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change 0 < g (coordJoin y (fun _ : Fin 1 => a • r₁ + b • r₂))
          rw [hlin]
          exact hg_iso.logLaw.concave.1 hr₁ hr₂ ha hb hab
        · intro r₁ hr₁ r₂ hr₂ a b ha hb hab
          have hlin : coordJoin y (fun _ : Fin 1 => a • r₁ + b • r₂) =
              a • coordJoin y (fun _ : Fin 1 => r₁) + b • coordJoin y (fun _ : Fin 1 => r₂) := by
            funext i
            refine Fin.addCases (fun c => ?_) (fun c => ?_) i
            · simp only [coordJoin, Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [← add_mul, hab, one_mul]
            · simp only [coordJoin, Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change a • Real.log (φ r₁) + b • Real.log (φ r₂) ≤
            Real.log (g (coordJoin y (fun _ : Fin 1 => a • r₁ + b • r₂)))
          rw [hlin]
          exact hg_iso.logLaw.concave.2 hr₁ hr₂ ha hb hab
      refine l1_shift_unimodal (z₀ := r₀) hφ_nn hφ_int hφ_le ?_ ?_ t
      · intro r₁ r₂ h12 h20
        rcases (hφ_nn r₁).eq_or_lt with h1z | h1p
        · rw [← h1z]; exact hφ_nn r₂
        · rcases h20.eq_or_lt with rfl | h2lt
          · exact hr₀_top r₁
          · set θ := (r₂ - r₁) / (r₀ - r₁)
            have hden : 0 < r₀ - r₁ := by linarith
            have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
            have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
            have hconv : r₂ = (1 - θ) • r₁ + θ • r₀ := by
              simp only [smul_eq_mul, θ]; field_simp [hden.ne']; ring
            have hr₂_pos : 0 < φ r₂ := by
              rw [hconv]; exact hφ_lc.1 h1p hr₀_pos (sub_nonneg.mpr hθ1) hθ0 (by ring)
            have hlog := hφ_lc.2 h1p hr₀_pos (sub_nonneg.mpr hθ1) hθ0 (by ring)
            rw [← hconv] at hlog
            simp only [smul_eq_mul] at hlog
            have hlog1 : Real.log (φ r₁) ≤ Real.log (φ r₀) := Real.log_le_log h1p (hr₀_top r₁)
            have hlog_le : Real.log (φ r₁) ≤ Real.log (φ r₂) := by nlinarith
            exact (Real.log_le_log_iff h1p hr₂_pos).mp hlog_le
      · intro r₁ r₂ h01 h12
        rcases (hφ_nn r₂).eq_or_lt with h2z | h2p
        · rw [← h2z]; exact hφ_nn r₁
        · rcases h01.eq_or_lt with rfl | h0lt
          · exact hr₀_top r₂
          · set θ := (r₁ - r₀) / (r₂ - r₀)
            have hden : 0 < r₂ - r₀ := by linarith
            have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
            have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
            have hconv : r₁ = (1 - θ) • r₀ + θ • r₂ := by
              simp only [smul_eq_mul, θ]; field_simp [hden.ne']; ring
            have hr₁_pos : 0 < φ r₁ := by
              rw [hconv]; exact hφ_lc.1 hr₀_pos h2p (sub_nonneg.mpr hθ1) hθ0 (by ring)
            have hlog := hφ_lc.2 hr₀_pos h2p (sub_nonneg.mpr hθ1) hθ0 (by ring)
            rw [← hconv] at hlog
            simp only [smul_eq_mul] at hlog
            have hlog2 : Real.log (φ r₂) ≤ Real.log (φ r₀) := Real.log_le_log h2p (hr₀_top r₂)
            have hlog_le : Real.log (φ r₂) ≤ Real.log (φ r₁) := by nlinarith
            exact (Real.log_le_log_iff h2p hr₁_pos).mp hlog_le
  have hint_lhs : Integrable (fun y : Vec d => ∫ z : Vec 1, hfn (y, z)) volume :=
    hint_hfn.integral_prod_left
  have hint_rhs : Integrable (fun y : Vec d => 3 * shadowProfile g_sp y * |t|) volume := by
    simpa only [mul_assoc, mul_comm _ |t|] using (hshad_int.const_mul (3 * |t|))
  have hmono := integral_mono_ae hint_lhs hint_rhs hslice_le
  have hrhs_eq : (∫ y : Vec d, 3 * shadowProfile g_sp y * |t|) =
      3 * shadowIntegral g_sp * |t| := by
    have : (fun y : Vec d => 3 * shadowProfile g_sp y * |t|) =
        fun y => (3 * |t|) * shadowProfile g_sp y := by funext y; ring
    rw [this, integral_const_mul, shadowIntegral]; ring
  rw [hrhs_eq] at hmono
  simp only [Nat.cast_one, div_one, pow_one] at hshad
  calc (∫ y : Vec d, ∫ z : Vec 1, hfn (y, z))
      ≤ 3 * shadowIntegral g_sp * |t| := hmono
    _ ≤ 3 * (C * Real.sqrt ((d + 1 : ℕ) : ℝ)) * |t| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshad (by norm_num)) (abs_nonneg t)
    _ = 3 * C * Real.sqrt ((d + 1 : ℕ) : ℝ) * |t| := by ring

end ProjectionLoss

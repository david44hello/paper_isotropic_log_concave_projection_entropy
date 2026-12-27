-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ProjectionLoss.Proofs.SubspaceRank.LinearAlg

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology MatrixOrder Classical

namespace ProjectionLoss.SubspaceRank

theorem continuous_euclidNorm {n : ℕ} : Continuous (euclidNorm (n := n)) := by
  refine Continuous.sqrt ?_
  have hsum : ∀ s : Finset (Fin n), Continuous (fun x : Vec n => ∑ i ∈ s, x i ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).pow 2).add ih
  exact hsum Finset.univ

theorem continuous_dot_left {n : ℕ} (y : Vec n) : Continuous (fun x : Vec n => dot x y) := by
  have hsum : ∀ s : Finset (Fin n), Continuous (fun x : Vec n => ∑ i ∈ s, x i * y i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).mul continuous_const).add ih
  exact hsum Finset.univ

theorem continuous_dot_right {n : ℕ} (u : Vec n) : Continuous (fun x : Vec n => dot u x) := by
  have hsum : ∀ s : Finset (Fin n), Continuous (fun x : Vec n => ∑ i ∈ s, u i * x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_apply a)).add ih
  exact hsum Finset.univ

theorem list_toList_map_sum {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

theorem lintegral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ## Elementary symmetric sums and factorial bounds -/

/-- `j`-th elementary symmetric polynomial of a list of reals. -/
def elemSym : ℕ → List ℝ → ℝ
  | 0, _ => 1
  | _ + 1, [] => 0
  | j + 1, r :: xs => elemSym (j + 1) xs + r * elemSym j xs

theorem elemSym_nonneg {xs : List ℝ} (hxs : ∀ r ∈ xs, 0 ≤ r) :
    ∀ j : ℕ, 0 ≤ elemSym j xs := by
  induction xs with
  | nil =>
    intro j; cases j <;> simp [elemSym]
  | cons r xs ih =>
    intro j
    cases j with
    | zero => simp [elemSym]
    | succ j =>
      simp only [elemSym]
      have hr : 0 ≤ r := hxs r (by simp)
      have hxs' : ∀ a ∈ xs, 0 ≤ a := fun a ha => hxs a (by simp [ha])
      exact add_nonneg (ih hxs' (j + 1)) (mul_nonneg hr (ih hxs' j))

theorem elemSym_mono {xs ys : List ℝ} (hxs : ∀ r ∈ xs, 0 ≤ r)
    (hle : List.Forall₂ (· ≤ ·) xs ys) :
    ∀ j : ℕ, elemSym j xs ≤ elemSym j ys := by
  induction hle with
  | nil => intro j; exact le_rfl
  | @cons a b xs ys hab hxy ih =>
    intro j
    cases j with
    | zero => simp [elemSym]
    | succ j =>
      simp only [elemSym]
      have ha : 0 ≤ a := hxs a (by simp)
      have hxs' : ∀ r ∈ xs, 0 ≤ r := fun r hr => hxs r (by simp [hr])
      have hb : 0 ≤ b := ha.trans hab
      exact add_le_add (ih hxs' (j + 1))
        (mul_le_mul hab (ih hxs' j) (elemSym_nonneg hxs' j) hb)

private theorem pow_add_mul_le_add_pow {S r : ℝ} (hS : 0 ≤ S) (hr : 0 ≤ r) :
    ∀ j : ℕ, S ^ j + (j : ℝ) * r * S ^ (j - 1) ≤ (S + r) ^ j := by
  intro j
  cases j with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp
    | succ m ih =>
      have hstep : (S + r) ^ (m + 2) = (S + r) * (S + r) ^ (m + 1) := by ring
      rw [hstep]
      have h1 : (S + r) * (S ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * r * S ^ m) ≤
          (S + r) * (S + r) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left ih (add_nonneg hS hr)
      have h2 : S ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * r * S ^ (m + 1) ≤
          (S + r) * (S ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * r * S ^ m) := by
        have hrem : 0 ≤ ((m + 1 : ℕ) : ℝ) * r ^ 2 * S ^ m := by positivity
        have hdiff : (S + r) * (S ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * r * S ^ m) -
            (S ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * r * S ^ (m + 1)) =
            ((m + 1 : ℕ) : ℝ) * r ^ 2 * S ^ m := by push_cast; ring
        linarith
      exact h2.trans h1

theorem elemSym_le_sum_pow_div_factorial {xs : List ℝ} (hxs : ∀ r ∈ xs, 0 ≤ r) :
    ∀ j : ℕ, elemSym j xs ≤ xs.sum ^ j / (j.factorial : ℝ) := by
  induction xs with
  | nil =>
    intro j; cases j <;> simp [elemSym]
  | cons r xs ih =>
    intro j
    cases j with
    | zero => simp [elemSym]
    | succ k =>
      simp only [elemSym, List.sum_cons]
      have hr : 0 ≤ r := hxs r (by simp)
      have hxs' : ∀ a ∈ xs, 0 ≤ a := fun a ha => hxs a (by simp [ha])
      have hS : 0 ≤ xs.sum := List.sum_nonneg hxs'
      have h1 := ih hxs' (k + 1)
      have h2 := ih hxs' k
      have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hfac_eq : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      have hcomb : xs.sum ^ (k + 1) / ((k + 1).factorial : ℝ) +
          r * (xs.sum ^ k / (k.factorial : ℝ)) =
          (xs.sum ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * r * xs.sum ^ k) /
            ((k + 1).factorial : ℝ) := by
        rw [hfac_eq]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hk1, hkf]
      calc elemSym (k + 1) xs + r * elemSym k xs
          ≤ xs.sum ^ (k + 1) / ((k + 1).factorial : ℝ) +
              r * (xs.sum ^ k / (k.factorial : ℝ)) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 hr)
        _ = (xs.sum ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * r * xs.sum ^ k) /
              ((k + 1).factorial : ℝ) := hcomb
        _ ≤ (xs.sum + r) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hfac_pos.le
            simpa only [Nat.add_sub_cancel] using pow_add_mul_le_add_pow hS hr (k + 1)
        _ = (r + xs.sum) ^ (k + 1) / ((k + 1).factorial : ℝ) := by rw [add_comm]

theorem pow_div_factorial_le_exp_pow (j : ℕ) :
    (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (j : ℝ) (Nat.cast_nonneg j) j
  exact h

theorem one_div_factorial_le (j : ℕ) (hj : 1 ≤ j) :
    (1 : ℝ) / (j.factorial : ℝ) ≤ (Real.exp 1 / (j : ℝ)) ^ j := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
  have h1 := pow_div_factorial_le_exp_pow j
  rw [div_pow, ← Real.exp_natCast_mul, mul_one]
  rw [div_le_div_iff₀ (by positivity) (pow_pos hjpos j)]
  have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (j.factorial : ℝ))).mp h1
  linarith

/-! ## Projected superlevel sets and zonotope volume induction -/

/-- Projection of the superlevel set `{x | s ≤ f x}` onto the first `d` coordinates. -/
def projSuperlevel (d m : ℕ) (f : Vec (d + m) → ℝ) (s : ℝ) : Set (Vec d) :=
  Prod.fst '' (coordSplit d m '' {x : Vec (d + m) | s ≤ f x})

theorem projSuperlevel_compact {d m : ℕ} {f : Vec (d + m) → ℝ} (hf : LogConcaveDensity f)
    {s : ℝ} (hs : 0 < s) : IsCompact (projSuperlevel d m f s) := by
  have hcomp : IsCompact {x : Vec (d + m) | s ≤ f x} :=
    LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave hs
  have hcont_split : Continuous (coordSplit d m) := by
    refine Continuous.prodMk ?_ ?_ <;> exact continuous_pi fun i => continuous_apply _
  exact (hcomp.image hcont_split).image continuous_fst

theorem projSuperlevel_convex {d m : ℕ} {f : Vec (d + m) → ℝ} (hf : LogConcaveDensity f)
    {s : ℝ} (hs : 0 < s) : Convex ℝ (projSuperlevel d m f s) := by
  have hconv_sup : Convex ℝ {x : Vec (d + m) | s ≤ f x} := by
    intro x hx y hy a b ha hb hab
    have hxpos : 0 < f x := lt_of_lt_of_le hs hx
    have hypos : 0 < f y := lt_of_lt_of_le hs hy
    have hpos : 0 < f (a • x + b • y) := hf.concave.1 hxpos hypos ha hb hab
    have hlog := hf.concave.2 hxpos hypos ha hb hab
    simp only [smul_eq_mul] at hlog
    have hlog_x : Real.log s ≤ Real.log (f x) := Real.log_le_log hs hx
    have hlog_y : Real.log s ≤ Real.log (f y) := Real.log_le_log hs hy
    have hlog_s : Real.log s ≤ Real.log (f (a • x + b • y)) := by
      have hcomb : a * Real.log s + b * Real.log s = Real.log s := by rw [← add_mul, hab, one_mul]
      nlinarith
    exact (Real.log_le_log_iff hs hpos).mp hlog_s
  let L : Vec (d + m) →ₗ[ℝ] Vec d :=
    { toFun := fun x => (coordSplit d m x).1
      map_add' := fun x y => by funext i; rfl
      map_smul' := fun r x => by funext i; rfl }
  have heq : projSuperlevel d m f s = L '' {x : Vec (d + m) | s ≤ f x} := by
    ext y
    simp only [projSuperlevel, Set.mem_image, L, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨coordSplit d m x, ⟨x, hx, rfl⟩, rfl⟩
  rw [heq]
  exact hconv_sup.linear_image L

theorem projSuperlevel_antitone {d m : ℕ} (f : Vec (d + m) → ℝ) :
    Antitone (projSuperlevel d m f) := by
  intro s₁ s₂ hle y hy
  rcases hy with ⟨p, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨coordSplit d m x, ⟨x, hle.trans hx, rfl⟩, rfl⟩

theorem zonotopeAdd_mono {n : ℕ} {K₁ K₂ : Set (Vec n)} (h : K₁ ⊆ K₂) (L : List (Vec n)) :
    zonotopeAdd K₁ L ⊆ zonotopeAdd K₂ L := by
  induction L with
  | nil => exact h
  | cons w L ih =>
    rintro y ⟨x, hx, t, ht, rfl⟩
    exact ⟨x, ih hx, t, ht, rfl⟩

/-- Shadow bound value `M_bound n C₀ m`. -/
def shadowBound (n : ℕ) (C₀ : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 1 else (C₀ * Real.sqrt ((n : ℝ) / (m : ℝ))) ^ m

theorem shadowBound_pos {n : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀) (hn : 1 ≤ n) (m : ℕ) :
    0 < shadowBound n C₀ m := by
  unfold shadowBound
  split_ifs with hm
  · exact zero_lt_one
  · have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    positivity

/-- Cast `IsotropicLogConcave` along a definitional dimension equality. -/
theorem isotropic_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) {f : Vec n₁ → ℝ}
    (hf : IsotropicLogConcave f) :
    IsotropicLogConcave (fun x : Vec n₂ => f (fun i => x (i.cast h))) := by
  subst h; exact hf

/-- Base case (`L = []`) of the zonotope volume integral bound:
`∫_{s > 0} volume (projSuperlevel d m f s) ds ≤ shadowBound (d + m) C₀ m`. -/
theorem lintegral_projSuperlevel_le {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k)
    {d m : ℕ} :
    ∀ {f : Vec (d + m) → ℝ}, IsotropicLogConcave f →
    (∫⁻ s in Set.Ioi (0 : ℝ), volume (projSuperlevel d m f s)) ≤
      ENNReal.ofReal (shadowBound (d + m) C₀ m) := by
  cases m with
  | zero =>
    intro f hf
    simp only [shadowBound, ↓reduceIte, ENNReal.ofReal_one]
    have hset : ∀ s : ℝ, projSuperlevel d 0 f s = {x : Vec d | s ≤ f x} := by
      intro s; ext y
      simp only [projSuperlevel, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hxy : (coordSplit d 0 x).1 = x := by
          funext i; change x (finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin 0)) = x i
          simp [finSumFinEquiv]
        rwa [hxy]
      · intro hy
        refine ⟨coordSplit d 0 y, ⟨y, hy, rfl⟩, ?_⟩
        funext i; change y (finSumFinEquiv (Sum.inl i : Fin d ⊕ Fin 0)) = y i
        simp [finSumFinEquiv]
    simp_rw [hset]
    have hlc := lintegral_eq_lintegral_meas_le volume
      (ae_of_all volume fun x : Vec (d + 0) => hf.logLaw.nonneg x) hf.logLaw.upper.measurable.aemeasurable
    have hmass : (∫⁻ x : Vec (d + 0), ENNReal.ofReal (f x)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf.logLaw.law.integrable
        (ae_of_all volume fun x : Vec (d + 0) => hf.logLaw.nonneg x), hf.logLaw.mass, ENNReal.ofReal_one]
    change (∫⁻ s in Set.Ioi (0 : ℝ), volume {x : Vec (d + 0) | s ≤ f x}) ≤ 1
    rw [← hlc, hmass]
  | succ m' =>
    intro f hf
    let k := m' + 1
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m')
    simp only [shadowBound, Nat.succ_ne_zero, ↓reduceIte]
    let g : Vec d × Vec k → ℝ := fun z => f (coordJoin z.1 z.2)
    have hcomp_g : g ∘ coordSplit d k = f := by
      funext x; dsimp only [Function.comp_apply, g]; rw [coordJoin_coordSplit]
    have hg_log : LogConcaveDensity (g ∘ coordSplit d k) := by rw [hcomp_g]; exact hf.logLaw
    -- For every `s > 0`, `projSuperlevel d k f s = {y | s ≤ shadowProfile g y}`!
    have hset : ∀ s : ℝ, 0 < s →
        projSuperlevel d k f s = {y : Vec d | s ≤ shadowProfile g y} := by
      intro s hs
      have hcomp_f : IsCompact {x : Vec (d + k) | s ≤ f x} :=
        LogConcaveEntropy278.compact_superlevel hf.logLaw.nonneg hf.logLaw.mass
          hf.logLaw.upper hf.logLaw.concave hs
      have hcomp_half : IsCompact {x : Vec (d + k) | s / 2 ≤ f x} :=
        LogConcaveEntropy278.compact_superlevel hf.logLaw.nonneg hf.logLaw.mass
          hf.logLaw.upper hf.logLaw.concave (half_pos hs)
      have hcont_join : Continuous (fun p : Vec d × Vec k => coordJoin p.1 p.2) := by
        refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [coordJoin, Fin.append_left]; exact (continuous_apply a).comp continuous_fst
        · simp only [coordJoin, Fin.append_right]; exact (continuous_apply b).comp continuous_snd
      obtain ⟨_, _, hb⟩ := hf.logLaw.mode
      ext y
      simp only [projSuperlevel, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hbdd : BddAbove (Set.range fun z : Vec k => g ((coordSplit d k x).1, z)) :=
          ⟨_, Set.forall_mem_range.mpr fun z => hb _⟩
        have hle : f x ≤ g ((coordSplit d k x).1, (coordSplit d k x).2) := by
          dsimp only [g]; rw [coordJoin_coordSplit]
        exact hx.trans (hle.trans (le_ciSup hbdd (coordSplit d k x).2))
      · intro hy
        have hne_z : {z : Vec k | s / 2 ≤ g (y, z)}.Nonempty := by
          obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup (show s / 2 < shadowProfile g y by linarith)
          exact ⟨z, hz.le⟩
        have hcont_y : Continuous (fun z : Vec k => coordJoin y z) :=
          hcont_join.comp (continuous_const.prodMk continuous_id)
        have hcomp_z : IsCompact {z : Vec k | s / 2 ≤ g (y, z)} := by
          have hclosed : IsClosed {z : Vec k | s / 2 ≤ g (y, z)} :=
            (hf.logLaw.upper.isClosed_preimage (s / 2)).preimage hcont_y
          obtain ⟨R, hR⟩ := hcomp_half.isBounded.exists_norm_le
          refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed,
            Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun z hz => ?_⟩⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 := hR _ hz
          rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h1)]
          intro j
          have hj := norm_le_pi_norm (coordJoin y z) (Fin.natAdd d j)
          simpa only [coordJoin, Fin.append_right] using hj.trans h1
        have hu_z : UpperSemicontinuous (fun z : Vec k => g (y, z)) :=
          fun z c hc => hcont_y.continuousAt.eventually (hf.logLaw.upper _ c hc)
        obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := UpperSemicontinuousOn.exists_isMaxOn hne_z hcomp_z
          (hu_z.upperSemicontinuousOn _)
        have hmax : ∀ z : Vec k, g (y, z) ≤ g (y, z₀) := fun z => by
          rcases le_total (s / 2) (g (y, z)) with h | h
          · exact hz₀_max h
          · exact h.trans hz₀_mem
        have hsup_le : shadowProfile g y ≤ g (y, z₀) := ciSup_le hmax
        refine ⟨(y, z₀), ⟨coordJoin y z₀, hy.trans hsup_le, coordSplit_coordJoin y z₀⟩, rfl⟩
    have hcongr : (∫⁻ s in Set.Ioi (0 : ℝ), volume (projSuperlevel d k f s)) =
        ∫⁻ s in Set.Ioi (0 : ℝ), volume {y : Vec d | s ≤ shadowProfile g y} :=
      setLIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [hset s hs]
    rw [hcongr]
    have hnn : ∀ y : Vec d, 0 ≤ shadowProfile g y := fun y => by
      obtain ⟨_, _, hb⟩ := hf.logLaw.mode
      have hbdd : BddAbove (Set.range fun z : Vec k => g (y, z)) :=
        ⟨_, Set.forall_mem_range.mpr fun z => hb _⟩
      exact (hf.logLaw.nonneg (coordJoin y 0)).trans (le_ciSup hbdd 0)
    have hlc := lintegral_eq_lintegral_meas_le volume (ae_of_all volume hnn)
      (shadowProfile_upperSemicontinuous hg_log).measurable.aemeasurable
    rw [← hlc, ← ofReal_integral_eq_lintegral_ofReal (integrable_shadowProfile hg_log)
      (ae_of_all volume hnn)]
    have hrot1 := hprof d k hk f hf 1 (by simp [IsOrthogonalMatrix])
    have heq_shad : shadowIntegral (fun z : Vec d × Vec k =>
        rotateDensity 1 f (coordJoin z.1 z.2)) = shadowIntegral g := by
      congr 1; funext y; simp [shadowProfile, rotateDensity, g]
    rw [heq_shad] at hrot1
    exact ENNReal.ofReal_le_ofReal hrot1

/-- Core zonotope volume integral induction from `thm_5_1_rotated`:
for any list `L` of vectors lying in a subspace `W ⊆ Vec d` of dimension `≤ r`,
`∫_{s > 0} |projSuperlevel d m f s + ∑_{v ∈ L} [-v, v]| ds
 ≤ ∑_{j = 0}^r 2^j * elemSym j (L.map euclidNorm) * shadowBound (d + m) C₀ (m + j)`. -/
theorem lintegral_zonotopeAdd_le {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k)
    (len : ℕ) :
    ∀ {d m r : ℕ} (L : List (Vec d)), L.length = len →
      ∀ (f : Vec (d + m) → ℝ), IsotropicLogConcave f →
      ∀ (W : Submodule ℝ (Vec d)), Module.finrank ℝ W ≤ r →
      (∀ v ∈ L, v ∈ W) →
        (∫⁻ s in Set.Ioi (0 : ℝ), volume (zonotopeAdd (projSuperlevel d m f s) L)) ≤
          ENNReal.ofReal (∑ j ∈ Finset.range (r + 1),
            (2 : ℝ) ^ j * elemSym j (L.map euclidNorm) * shadowBound (d + m) C₀ (m + j)) := by
  induction len with
  | zero =>
    intro d m r L hlen f hf W _ _
    cases L with
    | nil =>
      simp only [zonotopeAdd, List.map_nil]
      have hbase := lintegral_projSuperlevel_le hC₀ hprof hf
      refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Finset.sum_range_succ']
      have hrest : (∑ j ∈ Finset.range r,
          (2 : ℝ) ^ (j + 1) * elemSym (j + 1) [] * shadowBound (d + m) C₀ (m + (j + 1))) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [elemSym]
      rw [hrest, zero_add]; simp [elemSym]
    | cons _ _ => simp at hlen
  | succ len ih =>
    intro d m r L hlen f hf W hW hL
    cases L with
    | nil => simp at hlen
    | cons w L' =>
      have hlen' : L'.length = len := by simpa using hlen
      have hL' : ∀ v ∈ L', v ∈ W := fun v hv => hL v (by simp [hv])
      by_cases hw0 : w = 0
      · subst hw0
        have heq_z : ∀ s, zonotopeAdd (projSuperlevel d m f s) (0 :: L') =
            zonotopeAdd (projSuperlevel d m f s) L' := fun s => segAdd_zero _
        simp_rw [heq_z]
        have hih := ih L' hlen' f hf W hW hL'
        refine hih.trans (ENNReal.ofReal_le_ofReal ?_)
        refine Finset.sum_le_sum fun j _ => ?_
        have hnorm0 : euclidNorm (0 : Vec d) = 0 := by simp [euclidNorm, euclidNormSq]
        cases j with
        | zero => simp [elemSym]
        | succ j => simp [elemSym, hnorm0]
      · -- `w ≠ 0` and `w ∈ W`, so `1 ≤ d` and `1 ≤ r`.
        have hw_mem : w ∈ W := hL w (by simp)
        have hd_pos : 1 ≤ d := by
          by_contra hd0
          have hdz : d = 0 := by omega
          subst hdz
          exact hw0 (funext fun i => i.elim0)
        have hr_pos : 1 ≤ r := by
          have h1 : 1 ≤ Module.finrank ℝ W := by
            have hne : Nontrivial W := ⟨⟨⟨w, hw_mem⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
            exact Nat.succ_le_of_lt Module.finrank_pos
          omega
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hw_norm_pos : 0 < euclidNorm w := by
          rw [euclidNorm, Real.sqrt_pos]
          have hex : ∃ i, w i ≠ 0 := by
            by_contra h; push Not at h; exact hw0 (funext h)
          obtain ⟨i, hi⟩ := hex
          exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
            (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i))
        let u : Vec (d' + 1) := (euclidNorm w)⁻¹ • w
        have hu_norm : euclidNorm u = 1 := by
          have h1 : euclidNorm u = (euclidNorm w)⁻¹ * euclidNorm w := by
            simp only [u, euclidNorm, euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
              ← Finset.mul_sum]
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          rw [h1, inv_mul_cancel₀ hw_norm_pos.ne']
        obtain ⟨Qd, hQd, hQd_w⟩ := exists_orth_last_row u hu_norm
        -- Linear projection `π_w : Vec (d' + 1) →ₗ[ℝ] Vec d'` orthogonal to `w`.
        let π_w : Vec (d' + 1) →ₗ[ℝ] Vec d' :=
          { toFun := fun v => (coordSplit d' 1 (Qd.mulVec v)).1
            map_add' := fun x y => by
              funext i
              change (Qd.mulVec (x + y)) (finSumFinEquiv (Sum.inl i)) =
                (Qd.mulVec x) (finSumFinEquiv (Sum.inl i)) +
                  (Qd.mulVec y) (finSumFinEquiv (Sum.inl i))
              rw [Matrix.mulVec_add, Pi.add_apply]
            map_smul' := fun c x => by
              funext i
              change (Qd.mulVec (c • x)) (finSumFinEquiv (Sum.inl i)) =
                c * (Qd.mulVec x) (finSumFinEquiv (Sum.inl i))
              rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
        have hπ_w_zero : π_w w = 0 := by
          have hQ_w : Qd.mulVec w = euclidNorm w • Pi.single ⟨d', by omega⟩ 1 := by
            have h1 := congrArg Qd.mulVec hQd_w
            rw [Matrix.mulVec_mulVec, hQd.mul_transpose, Matrix.one_mulVec] at h1
            have h2 := congrArg (euclidNorm w • ·) h1.symm
            simpa only [u, Matrix.mulVec_smul, smul_smul,
              mul_inv_cancel₀ hw_norm_pos.ne', one_smul] using h2
          funext i
          change (Qd.mulVec w) (finSumFinEquiv (Sum.inl i)) = 0
          rw [hQ_w, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          have hne : (Fin.castAdd 1 i : Fin (d' + 1)) ≠ ⟨d', by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [finSumFinEquiv, hne]
        have hπ_norm_le : ∀ v : Vec (d' + 1), euclidNorm (π_w v) ≤ euclidNorm v := by
          intro v
          rw [← orth_euclidNorm_mulVec hQd v]
          refine Real.sqrt_le_sqrt ?_
          simp only [euclidNormSq, π_w, LinearMap.coe_mk, AddHom.coe_mk]
          have hsum_split : (∑ i : Fin (d' + 1), (Qd.mulVec v) i ^ 2) =
              (∑ i : Fin d', (Qd.mulVec v) (Fin.castAdd 1 i) ^ 2) +
              (Qd.mulVec v) ⟨d', by omega⟩ ^ 2 := by
            rw [Fin.sum_univ_castSucc]
            rfl
          rw [hsum_split]
          have hcast : ∀ i : Fin d',
              (coordSplit d' 1 (Qd.mulVec v)).1 i = (Qd.mulVec v) (Fin.castAdd 1 i) := fun i => by
            change (Qd.mulVec v) (finSumFinEquiv (Sum.inl i)) = _
            simp [finSumFinEquiv]
          simp_rw [hcast]
          linarith [sq_nonneg ((Qd.mulVec v) ⟨d', by omega⟩)]
        have hW_map_rank : Module.finrank ℝ (W.map π_w) ≤ r' := by
          let φ : W →ₗ[ℝ] Vec d' := π_w.domRestrict W
          have hrange : LinearMap.range φ = W.map π_w := by
            ext y; simp [φ]
          have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker φ) := by
            have hw_ker : (⟨w, hw_mem⟩ : W) ∈ LinearMap.ker φ := by
              simp [φ, hπ_w_zero]
            haveI : Nontrivial (LinearMap.ker φ) :=
              ⟨⟨⟨⟨w, hw_mem⟩, hw_ker⟩, 0, fun h => hw0 (congrArg (fun z => z.1.1) h)⟩⟩
            exact Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := LinearMap.ker φ))
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [hrange] at hrn
          omega
        -- Build rotated + reindexed density `f' : Vec (d' + (m + 1)) → ℝ`.
        let Qext : Matrix (Fin ((d' + 1) + m)) (Fin ((d' + 1) + m)) ℝ :=
          Matrix.of fun i j =>
            if hi : i.val < d' + 1 then
              if hj : j.val < d' + 1 then Qd ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
            else
              if i = j then 1 else 0
        have hQext : IsOrthogonalMatrix Qext := by
          unfold IsOrthogonalMatrix
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Qext, Matrix.of_apply,
            Matrix.one_apply]
          by_cases hi : i.val < d' + 1 <;> by_cases hj : j.val < d' + 1
          · have hsum : (∑ t : Fin ((d' + 1) + m),
                (if ht : t.val < d' + 1 then Qd ⟨t.val, ht⟩ ⟨i.val, hi⟩ else 0) *
                (if ht : t.val < d' + 1 then Qd ⟨t.val, ht⟩ ⟨j.val, hj⟩ else 0)) =
                (Qd.transpose * Qd) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
              rw [Fin.sum_univ_add]
              have hsecond : (∑ b : Fin m,
                  (if h : (Fin.natAdd (d' + 1) b).val < d' + 1 then
                    Qd ⟨(Fin.natAdd (d' + 1) b).val, h⟩ ⟨i.val, hi⟩ else 0) *
                  (if h : (Fin.natAdd (d' + 1) b).val < d' + 1 then
                    Qd ⟨(Fin.natAdd (d' + 1) b).val, h⟩ ⟨j.val, hj⟩ else 0)) = 0 :=
                Finset.sum_eq_zero fun b _ => by
                  have hnot : ¬ (Fin.natAdd (d' + 1) b).val < d' + 1 := by
                    rw [Fin.val_natAdd]; omega
                  rw [dif_neg hnot, zero_mul]
              rw [hsecond, add_zero]
              refine Finset.sum_congr rfl fun a _ => ?_
              have ha : (Fin.castAdd m a).val < d' + 1 := a.isLt
              rw [dif_pos ha, dif_pos ha]
              congr 1 <;> congr 1 <;> ext <;> simp
            have hstep : (∑ t : Fin ((d' + 1) + m),
                (if ht : t.val < d' + 1 then
                  if hi' : i.val < d' + 1 then Qd ⟨t.val, ht⟩ ⟨i.val, hi'⟩ else 0
                else if t = i then 1 else 0) *
                (if ht : t.val < d' + 1 then
                  if hj' : j.val < d' + 1 then Qd ⟨t.val, ht⟩ ⟨j.val, hj'⟩ else 0
                else if t = j then 1 else 0)) =
                (Qd.transpose * Qd) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
              rw [← hsum]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases ht : t.val < d' + 1
              · simp [ht, hi, hj]
              · have hti : t ≠ i := fun h => ht (h ▸ hi)
                simp [ht, hti]
            rw [hstep, hQd, Matrix.one_apply]
            have hiff : (⟨i.val, hi⟩ : Fin (d' + 1)) = ⟨j.val, hj⟩ ↔ i = j := by
              simp [Fin.ext_iff]
            simp [hiff]
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp only [hij, ↓reduceIte]
            refine Finset.sum_eq_zero fun t _ => ?_
            by_cases ht : t.val < d' + 1
            · simp [ht, hi, hj]
            · have hti : t ≠ i := fun h => ht (h ▸ hi)
              simp [ht, hti]
          · have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
            simp only [hij, ↓reduceIte]
            refine Finset.sum_eq_zero fun t _ => ?_
            by_cases ht : t.val < d' + 1
            · simp [ht, hi, hj]
            · have htj : t ≠ j := fun h => ht (h ▸ hj)
              simp [ht, htj]
          · have hstep : ∀ t : Fin ((d' + 1) + m),
                (if ht : t.val < d' + 1 then
                  if hi' : i.val < d' + 1 then Qd ⟨t.val, ht⟩ ⟨i.val, hi'⟩ else 0
                else if t = i then (1 : ℝ) else 0) *
                (if ht : t.val < d' + 1 then
                  if hj' : j.val < d' + 1 then Qd ⟨t.val, ht⟩ ⟨j.val, hj'⟩ else 0
                else if t = j then 1 else 0) =
                if t = i ∧ t = j then 1 else 0 := fun t => by
              by_cases ht : t.val < d' + 1
              · have hti : t ≠ i := fun h => hi (h ▸ ht)
                simp [ht, hi, hti]
              · simp only [ht, ↓reduceDIte]
                by_cases hti : t = i <;> by_cases htj : t = j <;> simp [hti, htj]
            simp_rw [hstep]
            by_cases hij : i = j
            · subst hij
              rw [Finset.sum_eq_single i]
              · simp
              · intro t _ hti; simp [hti]
              · intro h; exact absurd (Finset.mem_univ i) h
            · simp only [hij, ↓reduceIte]
              refine Finset.sum_eq_zero fun t _ => ?_
              have : ¬ (t = i ∧ t = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
              simp [this]
        have hdim_eq : (d' + 1) + m = d' + (m + 1) := by omega
        let f' : Vec (d' + (m + 1)) → ℝ :=
          fun x => rotateDensity Qext f (fun i => x (i.cast hdim_eq))
        have hf' : IsotropicLogConcave f' :=
          isotropic_cast hdim_eq (hQext.rotateDensity_isotropic hf)
        -- Key geometric identity: projecting `projSuperlevel (d' + 1) m f s` by `π_w` gives `projSuperlevel d' (m + 1) f' s`.
        have hQext_join : ∀ (v : Vec (d' + 1)) (z : Vec m),
            Qext.mulVec (coordJoin v z) = coordJoin (Qd.mulVec v) z := by
          intro v z
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [coordJoin, Fin.append_left, Matrix.mulVec, dotProduct, Qext, Matrix.of_apply,
              Fin.val_castAdd, a.isLt, ↓reduceDIte]
            rw [Fin.sum_univ_add]
            have h2 : (∑ b : Fin m,
                (if hj : (Fin.natAdd (d' + 1) b).val < d' + 1 then
                  Qd a ⟨(Fin.natAdd (d' + 1) b).val, hj⟩ else 0) *
                  Fin.append v z (Fin.natAdd (d' + 1) b)) = 0 :=
              Finset.sum_eq_zero fun b _ => by
                have hnot : ¬ (Fin.natAdd (d' + 1) b).val < d' + 1 := by rw [Fin.val_natAdd]; omega
                rw [dif_neg hnot, zero_mul]
            rw [h2, add_zero]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [Fin.val_castAdd, c.isLt, ↓reduceDIte, Fin.append_left, Fin.eta]
          · simp only [coordJoin, Fin.append_right, Matrix.mulVec, dotProduct, Qext, Matrix.of_apply]
            have hnot : ¬ (Fin.natAdd (d' + 1) b).val < d' + 1 := by rw [Fin.val_natAdd]; omega
            simp only [hnot, ↓reduceDIte]
            rw [Finset.sum_eq_single (Fin.natAdd (d' + 1) b)]
            · simp [Fin.append_right]
            · intro c _ hc; simp [Ne.symm hc]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hproj_eq : ∀ s : ℝ,
            Prod.fst '' (coordSplit d' 1 '' (Qd.mulVec '' projSuperlevel (d' + 1) m f s)) =
              projSuperlevel d' (m + 1) f' s := by
          intro s
          ext y
          simp only [projSuperlevel, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            let x' : Vec (d' + (m + 1)) := fun i => (Qext.mulVec x) (i.cast hdim_eq.symm)
            have hx'_ge : s ≤ f' x' := by
              have hcast_eq : (fun i : Fin ((d' + 1) + m) => x' (i.cast hdim_eq)) = Qext.mulVec x := by
                funext i; simp [x']
              change s ≤ f (Qext.transpose.mulVec (fun i => x' (i.cast hdim_eq)))
              rw [hcast_eq, Matrix.mulVec_mulVec, hQext, Matrix.one_mulVec]
              exact hx
            refine ⟨coordSplit d' (m + 1) x', ⟨x', hx'_ge, rfl⟩, ?_⟩
            funext i
            change (Qext.mulVec x) ((finSumFinEquiv (Sum.inl i : Fin d' ⊕ Fin (m + 1))).cast hdim_eq.symm) =
              (Qd.mulVec (coordSplit (d' + 1) m x).1) (finSumFinEquiv (Sum.inl i : Fin d' ⊕ Fin 1))
            have hx_join : x = coordJoin (coordSplit (d' + 1) m x).1 (coordSplit (d' + 1) m x).2 :=
              (coordJoin_coordSplit x).symm
            conv_lhs => rw [hx_join, hQext_join]
            have hidx : (finSumFinEquiv (Sum.inl i : Fin d' ⊕ Fin (m + 1))).cast hdim_eq.symm =
                Fin.castAdd m (Fin.castAdd 1 i) := by
              ext; simp [finSumFinEquiv]
            rw [hidx, coordJoin, Fin.append_left]
            simp [finSumFinEquiv]
          · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
            let u_vec : Vec ((d' + 1) + m) := fun i => x' (i.cast hdim_eq)
            let x : Vec ((d' + 1) + m) := Qext.transpose.mulVec u_vec
            have hx : s ≤ f x := hx'
            have hQext_x : Qext.mulVec x = u_vec := by
              simp only [x, Matrix.mulVec_mulVec, hQext.mul_transpose, Matrix.one_mulVec]
            have hsp_x : Qd.mulVec (coordSplit (d' + 1) m x).1 = (coordSplit (d' + 1) m u_vec).1 := by
              have h1 := hQext_join (coordSplit (d' + 1) m x).1 (coordSplit (d' + 1) m x).2
              rw [coordJoin_coordSplit, hQext_x] at h1
              funext i
              have h2 := congrFun h1 (Fin.castAdd m i)
              simp only [coordJoin, Fin.append_left] at h2
              rw [← h2]
              change u_vec (Fin.castAdd m i) = u_vec (finSumFinEquiv (Sum.inl i))
              simp [finSumFinEquiv]
            refine ⟨coordSplit d' 1 (Qd.mulVec (coordSplit (d' + 1) m x).1),
              ⟨Qd.mulVec (coordSplit (d' + 1) m x).1,
                ⟨(coordSplit (d' + 1) m x).1,
                  ⟨coordSplit (d' + 1) m x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
            rw [hsp_x]
            funext i
            change u_vec (finSumFinEquiv (Sum.inl (Fin.castAdd 1 i))) =
              x' (finSumFinEquiv (Sum.inl i))
            dsimp only [u_vec]
            apply congrArg x'; ext; simp [finSumFinEquiv]
        -- Commutation of `π_w` with `zonotopeAdd`:
        have hproj_zono : ∀ (K : Set (Vec (d' + 1))) (M : List (Vec (d' + 1))),
            Prod.fst '' (coordSplit d' 1 '' (Qd.mulVec '' zonotopeAdd K M)) =
              zonotopeAdd (Prod.fst '' (coordSplit d' 1 '' (Qd.mulVec '' K))) (M.map π_w) := by
          intro K M
          induction M with
          | nil => rfl
          | cons v M ihM =>
            simp only [zonotopeAdd, List.map_cons]
            rw [← ihM]
            ext y
            simp only [segAdd, Set.mem_image, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, t, ht, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              refine ⟨π_w x, ⟨coordSplit d' 1 (Qd.mulVec x), ⟨Qd.mulVec x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩,
                t, ht, ?_⟩
              change π_w (x + t • v) = π_w x + t • π_w v
              rw [map_add, map_smul]
            · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, t, ht, rfl⟩
              refine ⟨coordSplit d' 1 (Qd.mulVec (x + t • v)),
                ⟨Qd.mulVec (x + t • v), ⟨x + t • v, ⟨x, hx, t, ht, rfl⟩, rfl⟩, rfl⟩, ?_⟩
              change π_w (x + t • v) = π_w x + t • π_w v
              rw [map_add, map_smul]
        -- Apply `volume_segAdd_eq` pointwise for every `s > 0`!
        have hvol_eq : ∀ s ∈ Set.Ioi (0 : ℝ),
            volume (zonotopeAdd (projSuperlevel (d' + 1) m f s) (w :: L')) =
              volume (zonotopeAdd (projSuperlevel (d' + 1) m f s) L') +
              ENNReal.ofReal (2 * euclidNorm w) *
                volume (zonotopeAdd (projSuperlevel d' (m + 1) f' s) (L'.map π_w)) := by
          intro s hs
          have hcomp_z := zonotopeAdd_compact (projSuperlevel_compact hf.logLaw hs) L'
          have hconv_z := zonotopeAdd_convex (projSuperlevel_convex hf.logLaw hs) L'
          change volume (segAdd (zonotopeAdd (projSuperlevel (d' + 1) m f s) L') w) = _
          rw [volume_segAdd_eq hcomp_z hconv_z hw0 hQd hQd_w, hproj_zono, hproj_eq]
        rw [setLIntegral_congr_fun measurableSet_Ioi hvol_eq]
        -- Measurability via antitonicity!
        have hmeas1 : Measurable fun s : ℝ =>
            volume (zonotopeAdd (projSuperlevel (d' + 1) m f s) L') := by
          have hanti : Antitone fun s : ℝ =>
              volume (zonotopeAdd (projSuperlevel (d' + 1) m f s) L') :=
            fun _ _ h => measure_mono (zonotopeAdd_mono (projSuperlevel_antitone f h) L')
          exact hanti.measurable
        have hmeas2 : Measurable fun s : ℝ =>
            volume (zonotopeAdd (projSuperlevel d' (m + 1) f' s) (L'.map π_w)) := by
          have hanti : Antitone fun s : ℝ =>
              volume (zonotopeAdd (projSuperlevel d' (m + 1) f' s) (L'.map π_w)) :=
            fun _ _ h => measure_mono (zonotopeAdd_mono (projSuperlevel_antitone f' h) _)
          exact hanti.measurable
        rw [lintegral_add_left hmeas1, lintegral_const_mul _ hmeas2]
        -- Apply IH to both terms!
        have hih1 := ih L' hlen' f hf W hW hL'
        have hih2 := ih (L'.map π_w) (by simp [hlen']) f' hf' (W.map π_w) hW_map_rank
          (fun v hv => by
            rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
            exact Submodule.mem_map_of_mem (hL' x hx))
        -- Bound `elemSym` on `L'.map π_w` by `elemSym` on `L'`.
        have hsym_le : ∀ j : ℕ,
            elemSym j ((L'.map π_w).map euclidNorm) ≤ elemSym j (L'.map euclidNorm) := by
          intro j
          refine elemSym_mono (fun r hr => by
            rcases List.mem_map.mp hr with ⟨v, _, rfl⟩; exact euclidNorm_nonneg v) ?_ j
          rw [List.map_map]
          have hfl : List.Forall₂ (fun x y => euclidNorm (π_w x) ≤ euclidNorm y) L' L' :=
            List.forall₂_same.mpr fun v _ => hπ_norm_le v
          exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr hfl)
        have h1_bound : (∫⁻ s in Set.Ioi (0 : ℝ),
            volume (zonotopeAdd (projSuperlevel (d' + 1) m f s) L')) ≤
            ENNReal.ofReal (∑ j ∈ Finset.range (r' + 1 + 1),
              (2 : ℝ) ^ j * elemSym j (L'.map euclidNorm) *
                shadowBound (d' + 1 + m) C₀ (m + j)) := hih1
        have h2_bound : ENNReal.ofReal (2 * euclidNorm w) *
            (∫⁻ s in Set.Ioi (0 : ℝ),
              volume (zonotopeAdd (projSuperlevel d' (m + 1) f' s) (L'.map π_w))) ≤
            ENNReal.ofReal ((2 * euclidNorm w) * ∑ j ∈ Finset.range (r' + 1),
              (2 : ℝ) ^ j * elemSym j (L'.map euclidNorm) *
                shadowBound (d' + 1 + m) C₀ (m + (j + 1))) := by
          calc _ ≤ ENNReal.ofReal (2 * euclidNorm w) *
                ENNReal.ofReal (∑ j ∈ Finset.range (r' + 1),
                  (2 : ℝ) ^ j * elemSym j ((L'.map π_w).map euclidNorm) *
                    shadowBound (d' + (m + 1)) C₀ ((m + 1) + j)) := by gcongr
            _ = ENNReal.ofReal ((2 * euclidNorm w) * ∑ j ∈ Finset.range (r' + 1),
                  (2 : ℝ) ^ j * elemSym j ((L'.map π_w).map euclidNorm) *
                    shadowBound (d' + (m + 1)) C₀ ((m + 1) + j)) :=
                (ENNReal.ofReal_mul (by positivity)).symm
            _ ≤ _ := by
                refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
                refine Finset.sum_le_sum fun j _ => ?_
                have hdim : d' + (m + 1) = d' + 1 + m := by omega
                have hidx : (m + 1) + j = m + (j + 1) := by omega
                rw [hdim, hidx]
                have hsb : 0 ≤ shadowBound (d' + 1 + m) C₀ (m + (j + 1)) :=
                  (shadowBound_pos hC₀ (by omega) _).le
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hsym_le j) (by positivity)) hsb
        have hsum_nn1 : 0 ≤ ∑ j ∈ Finset.range (r' + 1 + 1),
            (2 : ℝ) ^ j * elemSym j (L'.map euclidNorm) *
              shadowBound (d' + 1 + m) C₀ (m + j) :=
          Finset.sum_nonneg fun j _ => mul_nonneg
            (mul_nonneg (by positivity)
              (elemSym_nonneg (fun a ha => by
                rcases List.mem_map.mp ha with ⟨v, _, rfl⟩; exact euclidNorm_nonneg v) j))
            (shadowBound_pos hC₀ (by omega) _).le
        have hsum_nn2 : 0 ≤ (2 * euclidNorm w) * ∑ j ∈ Finset.range (r' + 1),
            (2 : ℝ) ^ j * elemSym j (L'.map euclidNorm) *
              shadowBound (d' + 1 + m) C₀ (m + (j + 1)) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg
            (mul_nonneg (by positivity)
              (elemSym_nonneg (fun a ha => by
                rcases List.mem_map.mp ha with ⟨v, _, rfl⟩; exact euclidNorm_nonneg v) j))
            (shadowBound_pos hC₀ (by omega) _).le)
        refine (add_le_add h1_bound h2_bound).trans ?_
        rw [← ENNReal.ofReal_add hsum_nn1 hsum_nn2]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (n := r' + 1), Finset.mul_sum]
        simp only [List.map_cons, elemSym, pow_zero, one_mul, add_zero]
        have hmid : (∑ j ∈ Finset.range (r' + 1),
            (2 : ℝ) ^ (j + 1) * elemSym (j + 1) (L'.map euclidNorm) *
              shadowBound (d' + 1 + m) C₀ (m + (j + 1))) +
          (∑ j ∈ Finset.range (r' + 1),
            2 * euclidNorm w *
              ((2 : ℝ) ^ j * elemSym j (L'.map euclidNorm) *
                shadowBound (d' + 1 + m) C₀ (m + (j + 1)))) =
          ∑ j ∈ Finset.range (r' + 1),
            (2 : ℝ) ^ (j + 1) *
              (elemSym (j + 1) (L'.map euclidNorm) +
                euclidNorm w * elemSym j (L'.map euclidNorm)) *
              shadowBound (d' + 1 + m) C₀ (m + (j + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith

/-! ## Subspace-restricted envelope `envQ` and its integral bound -/

/-- Subspace-restricted supremum-convolution envelope on `Vec (d + k)` with displacement
confined to the last `k` coordinates `F = {0}^d × ℝ^k`. -/
def envQ (d k : ℕ) (f : Vec (d + k) → ℝ) (p : ℝ≥0∞) (lam : ℝ) (y : Vec (d + k)) : ℝ :=
  if p = ∞ then
    ⨆ v : {v : Vec k // euclidNorm v ≤ lam}, f (y - coordJoin 0 v.1)
  else
    ⨆ v : Vec k, f (y - coordJoin 0 v) * Real.exp (- (euclidNorm v / lam) ^ p.toReal)

theorem envQ_le_mode {d k : ℕ} {f : Vec (d + k) → ℝ} (hf : LogConcaveDensity f)
    {p : ℝ≥0∞} {lam : ℝ} (hlam : 0 < lam) {x₀ : Vec (d + k)} (hx₀ : ∀ x, f x ≤ f x₀)
    (y : Vec (d + k)) : envQ d k f p lam y ≤ f x₀ := by
  unfold envQ
  split_ifs with hpinf
  · have hne : Nonempty {v : Vec k // euclidNorm v ≤ lam} :=
      ⟨⟨0, by simp [euclidNorm, euclidNormSq, hlam.le]⟩⟩
    exact ciSup_le fun v => hx₀ _
  · exact ciSup_le fun v =>
      (mul_le_of_le_one_right (hf.nonneg _) (Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (euclidNorm v / lam) ^ p.toReal :=
          Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg v) hlam.le) _
        linarith))).trans (hx₀ _)

theorem envQ_ge_self {d k : ℕ} {f : Vec (d + k) → ℝ} (hf : LogConcaveDensity f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) (y : Vec (d + k)) :
    f y ≤ envQ d k f p lam y := by
  obtain ⟨x₀, _, hx₀⟩ := hf.mode
  unfold envQ
  split_ifs with hpinf
  · have hbdd : BddAbove (Set.range fun v : {v : Vec k // euclidNorm v ≤ lam} =>
        f (y - coordJoin 0 v.1)) := ⟨f x₀, Set.forall_mem_range.mpr fun v => hx₀ _⟩
    have h0 : coordJoin (0 : Vec d) (0 : Vec k) = 0 := by
      funext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
        simp [coordJoin, Fin.append_left, Fin.append_right]
    have hmem : euclidNorm (0 : Vec k) ≤ lam := by simp [euclidNorm, euclidNormSq, hlam.le]
    simpa only [h0, sub_zero] using le_ciSup hbdd ⟨0, hmem⟩
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpinf
    have hbdd : BddAbove (Set.range fun v : Vec k =>
        f (y - coordJoin 0 v) * Real.exp (- (euclidNorm v / lam) ^ p.toReal)) :=
      ⟨f x₀, Set.forall_mem_range.mpr fun v =>
        (mul_le_of_le_one_right (hf.nonneg _) (Real.exp_le_one_iff.mpr (by
          have : 0 ≤ (euclidNorm v / lam) ^ p.toReal :=
            Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg v) hlam.le) _
          linarith))).trans (hx₀ _)⟩
    have h0 : coordJoin (0 : Vec d) (0 : Vec k) = 0 := by
      funext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
        simp [coordJoin, Fin.append_left, Fin.append_right]
    have hnorm0 : euclidNorm (0 : Vec k) = 0 := by simp [euclidNorm, euclidNormSq]
    simpa only [h0, sub_zero, hnorm0, zero_div, Real.zero_rpow hp_pos.ne', neg_zero,
      Real.exp_zero, mul_one] using le_ciSup hbdd (0 : Vec k)

theorem envQ_nonneg {d k : ℕ} {f : Vec (d + k) → ℝ} (hf : LogConcaveDensity f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) (y : Vec (d + k)) :
    0 ≤ envQ d k f p lam y :=
  (hf.nonneg y).trans (envQ_ge_self hf hp hlam y)

theorem envQ_upperSemicontinuous {d k : ℕ} {f : Vec (d + k) → ℝ} (hf : LogConcaveDensity f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    UpperSemicontinuous (envQ d k f p lam) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro t
  change IsClosed {y : Vec (d + k) | t ≤ envQ d k f p lam y}
  by_cases ht : t ≤ 0
  · have huniv : {y : Vec (d + k) | t ≤ envQ d k f p lam y} = Set.univ := by
      ext y; simp [ht.trans (envQ_nonneg hf hp hlam y)]
    rw [huniv]; exact isClosed_univ
  · push Not at ht
    obtain ⟨x₀, hx₀_pos, hx₀⟩ := hf.mode
    have hcont_euclid : Continuous (euclidNorm (n := k)) := continuous_euclidNorm
    have hcont_join0 : Continuous (fun v : Vec k => coordJoin (0 : Vec d) v) := by
      refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [coordJoin, Fin.append_left]; exact continuous_const
      · simp only [coordJoin, Fin.append_right]; exact continuous_apply b
    by_cases hpinf : p = ∞
    · -- `p = ∞`: `{y | t ≤ envQ y} = {x | t ≤ f x} + coordJoin 0 '' {v | |v| ≤ lam}`.
      have hcomp_x : IsCompact {x : Vec (d + k) | t ≤ f x} :=
        LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave ht
      have hcomp_v : IsCompact {v : Vec k | euclidNorm v ≤ lam} := by
        refine Metric.isCompact_iff_isClosed_bounded.mpr
          ⟨isClosed_le hcont_euclid continuous_const,
            Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨lam, fun v hv => ?_⟩⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hlam.le]
        intro j
        calc |v j| = Real.sqrt (v j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (euclidNormSq v) :=
              Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j))
          _ ≤ lam := hv
      have heq : {y : Vec (d + k) | t ≤ envQ d k f p lam y} =
          (fun q : Vec (d + k) × Vec k => q.1 + coordJoin 0 q.2) ''
            ({x : Vec (d + k) | t ≤ f x} ×ˢ {v : Vec k | euclidNorm v ≤ lam}) := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists, envQ, hpinf,
          ↓reduceIte]
        constructor
        · intro hy
          have hne_v : {v : Vec k | euclidNorm v ≤ lam}.Nonempty :=
            ⟨0, by simp [euclidNorm, euclidNormSq, hlam.le]⟩
          have hu_v : UpperSemicontinuous (fun v : Vec k => f (y - coordJoin 0 v)) :=
            fun v c hc => (continuous_const.sub hcont_join0).continuousAt.eventually
              (hf.upper _ c hc)
          obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := UpperSemicontinuousOn.exists_isMaxOn hne_v hcomp_v
            (hu_v.upperSemicontinuousOn _)
          haveI : Nonempty {v : Vec k // euclidNorm v ≤ lam} :=
            ⟨⟨0, by simp [euclidNorm, euclidNormSq, hlam.le]⟩⟩
          have hsup_le : (⨆ v : {v : Vec k // euclidNorm v ≤ lam}, f (y - coordJoin 0 v.1)) ≤
              f (y - coordJoin 0 v₀) := ciSup_le fun v => hv₀_max v.2
          exact ⟨y - coordJoin 0 v₀, v₀, ⟨hy.trans hsup_le, hv₀_mem⟩, sub_add_cancel _ _⟩
        · rintro ⟨x, v, ⟨hx, hv⟩, rfl⟩
          have hbdd : BddAbove (Set.range fun v' : {v' : Vec k // euclidNorm v' ≤ lam} =>
              f (x + coordJoin 0 v - coordJoin 0 v'.1)) :=
            ⟨f x₀, Set.forall_mem_range.mpr fun _ => hx₀ _⟩
          have h1 : f (x + coordJoin 0 v - coordJoin 0 v) ≤
              ⨆ v' : {v' : Vec k // euclidNorm v' ≤ lam}, f (x + coordJoin 0 v - coordJoin 0 v'.1) :=
            le_ciSup hbdd ⟨v, hv⟩
          rw [add_sub_cancel_right] at h1
          exact hx.trans h1
      rw [heq]
      exact ((hcomp_x.prod hcomp_v).image
        (continuous_fst.add (hcont_join0.comp continuous_snd))).isClosed
    · -- `1 ≤ p < ∞`: both `x = y - coordJoin 0 v` and `v` lie in compact sets!
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpinf
      let R : ℝ := lam * (max 0 (Real.log (f x₀ / (t / 2)))) ^ (1 / p.toReal) + 1
      have hR_pos : 0 < R := by
        dsimp [R]; positivity
      have hcomp_v : IsCompact {v : Vec k | euclidNorm v ≤ R} := by
        refine Metric.isCompact_iff_isClosed_bounded.mpr
          ⟨isClosed_le hcont_euclid continuous_const,
            Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun v hv => ?_⟩⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
        intro j
        calc |v j| = Real.sqrt (v j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (euclidNormSq v) :=
              Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j))
          _ ≤ R := hv
      have hcomp_x : IsCompact {x : Vec (d + k) | t ≤ f x} :=
        LogConcaveEntropy278.compact_superlevel hf.nonneg hf.mass hf.upper hf.concave ht
      let φ_e : Vec k → ℝ := fun v => Real.exp (- (euclidNorm v / lam) ^ p.toReal)
      have hcont_φ : Continuous φ_e :=
        Real.continuous_exp.comp
          (((hcont_euclid.div_const lam).rpow_const fun _ => Or.inr hp_pos.le).neg)
      let S : Set (Vec (d + k) × Vec k) :=
        {q | t ≤ f q.1 * φ_e q.2 ∧ q.1 ∈ {x | t ≤ f x} ∧ euclidNorm q.2 ≤ R}
      have hS_comp : IsCompact S := by
        have hu_prod : UpperSemicontinuous (fun q : Vec (d + k) × Vec k => f q.1 * φ_e q.2) := by
          intro q c hc
          have hφ_pos : 0 < φ_e q.2 := Real.exp_pos _
          have hlt : f q.1 < c / φ_e q.2 := (lt_div_iff₀ hφ_pos).mpr hc
          set b := (f q.1 + c / φ_e q.2) / 2
          have hfb : f q.1 < b := by dsimp [b]; linarith
          have hbc : b * φ_e q.2 < c := by
            have : b < c / φ_e q.2 := by dsimp [b]; linarith
            exact (lt_div_iff₀ hφ_pos).mp this
          have h1 : ∀ᶠ x in 𝓝 q.1, f x < b := hf.upper q.1 b hfb
          have h2 : ∀ᶠ v in 𝓝 q.2, max b 0 * φ_e v < c := by
            have hc_pos : 0 < c := lt_of_le_of_lt (mul_nonneg (hf.nonneg q.1) hφ_pos.le) hc
            have hmb : max b 0 * φ_e q.2 < c := by
              rcases le_total b 0 with hb0 | hb0
              · rw [max_eq_right hb0, zero_mul]; exact hc_pos
              · rw [max_eq_left hb0]; exact hbc
            exact (continuous_const.mul hcont_φ).continuousAt.eventually (Iio_mem_nhds hmb)
          filter_upwards [continuous_fst.continuousAt.eventually h1,
            continuous_snd.continuousAt.eventually h2] with q' hq1 hq2
          calc f q'.1 * φ_e q'.2 ≤ max b 0 * φ_e q'.2 :=
                mul_le_mul_of_nonneg_right (hq1.le.trans (le_max_left _ _)) (Real.exp_pos _).le
            _ < c := hq2
        have hS_closed : IsClosed {q : Vec (d + k) × Vec k | t ≤ f q.1 * φ_e q.2} :=
          hu_prod.isClosed_preimage t
        exact (hcomp_x.prod hcomp_v).of_isClosed_subset
          (hS_closed.inter ((hcomp_x.isClosed.preimage continuous_fst).inter
            ((isClosed_le hcont_euclid continuous_const).preimage continuous_snd)))
          (fun q hq => ⟨hq.2.1, hq.2.2⟩)
      have heq : {y : Vec (d + k) | t ≤ envQ d k f p lam y} =
          (fun q : Vec (d + k) × Vec k => q.1 + coordJoin 0 q.2) '' S := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, S, envQ, hpinf, ↓reduceIte]
        constructor
        · intro hy
          -- Every `v` with `t / 2 ≤ f (y - coordJoin 0 v) * φ_e v` has `euclidNorm v ≤ R`.
          have hbound_v : ∀ v : Vec k, t / 2 ≤ f (y - coordJoin 0 v) * φ_e v →
              euclidNorm v ≤ R := by
            intro v hv
            have h1 : t / 2 ≤ f x₀ * φ_e v :=
              hv.trans (mul_le_mul_of_nonneg_right (hx₀ _) (Real.exp_pos _).le)
            have h2 : (t / 2) / f x₀ ≤ φ_e v := (div_le_iff₀ hx₀_pos).mpr (by linarith)
            have hlog := Real.log_le_log (by positivity) h2
            rw [Real.log_exp] at hlog
            have hpow_le : (euclidNorm v / lam) ^ p.toReal ≤ max 0 (Real.log (f x₀ / (t / 2))) := by
              have hinv : Real.log ((t / 2) / f x₀) = -Real.log (f x₀ / (t / 2)) := by
                rw [Real.log_div (by positivity) hx₀_pos.ne',
                    Real.log_div hx₀_pos.ne' (by positivity)]; ring
              rw [hinv] at hlog
              exact (by linarith : (euclidNorm v / lam) ^ p.toReal ≤ Real.log (f x₀ / (t / 2))).trans
                (le_max_right _ _)
            have hrpow := Real.rpow_le_rpow
              (Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg v) hlam.le) _)
              hpow_le (show (0 : ℝ) ≤ 1 / p.toReal by positivity)
            rw [← Real.rpow_mul (div_nonneg (euclidNorm_nonneg v) hlam.le),
              mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
            have := (div_le_iff₀ hlam).mp hrpow
            dsimp only [R]; linarith
          have hne_v : {v : Vec k | euclidNorm v ≤ R}.Nonempty :=
            ⟨0, by simp [euclidNorm, euclidNormSq, hR_pos.le]⟩
          have hu_v : UpperSemicontinuous (fun v : Vec k => f (y - coordJoin 0 v) * φ_e v) := by
            intro v c hc
            have hφ_pos : 0 < φ_e v := Real.exp_pos _
            set b := (f (y - coordJoin 0 v) + c / φ_e v) / 2
            have hfb : f (y - coordJoin 0 v) < b := by
              have : f (y - coordJoin 0 v) < c / φ_e v := (lt_div_iff₀ hφ_pos).mpr hc
              dsimp [b]; linarith
            have hbc : b * φ_e v < c := by
              have : b < c / φ_e v := by
                have := (lt_div_iff₀ hφ_pos).mpr hc; dsimp [b]; linarith
              exact (lt_div_iff₀ hφ_pos).mp this
            have h1 : ∀ᶠ w in 𝓝 v, f (y - coordJoin 0 w) < b :=
              (continuous_const.sub hcont_join0).continuousAt.eventually (hf.upper _ b hfb)
            have h2 : ∀ᶠ w in 𝓝 v, max b 0 * φ_e w < c := by
              have hc_pos : 0 < c := lt_of_le_of_lt (mul_nonneg (hf.nonneg _) hφ_pos.le) hc
              have hmb : max b 0 * φ_e v < c := by
                rcases le_total b 0 with hb0 | hb0
                · rw [max_eq_right hb0, zero_mul]; exact hc_pos
                · rw [max_eq_left hb0]; exact hbc
              exact (continuous_const.mul hcont_φ).continuousAt.eventually (Iio_mem_nhds hmb)
            filter_upwards [h1, h2] with w hw1 hw2
            calc f (y - coordJoin 0 w) * φ_e w ≤ max b 0 * φ_e w :=
                  mul_le_mul_of_nonneg_right (hw1.le.trans (le_max_left _ _)) (Real.exp_pos _).le
              _ < c := hw2
          obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := UpperSemicontinuousOn.exists_isMaxOn hne_v hcomp_v
            (hu_v.upperSemicontinuousOn _)
          have hge_half : t / 2 ≤ f (y - coordJoin 0 v₀) * φ_e v₀ := by
            obtain ⟨v₁, hv₁⟩ := exists_lt_of_lt_ciSup
              (show t / 2 < ⨆ v : Vec k, f (y - coordJoin 0 v) * φ_e v by linarith)
            exact hv₁.le.trans (hv₀_max (hbound_v v₁ hv₁.le))
          have hsup_le : (⨆ v : Vec k, f (y - coordJoin 0 v) * φ_e v) ≤
              f (y - coordJoin 0 v₀) * φ_e v₀ := by
            refine ciSup_le fun v => ?_
            rcases le_total (t / 2) (f (y - coordJoin 0 v) * φ_e v) with h | h
            · exact hv₀_max (hbound_v v h)
            · exact h.trans hge_half
          have hfx_ge : t ≤ f (y - coordJoin 0 v₀) := by
            have hle1 : φ_e v₀ ≤ 1 := Real.exp_le_one_iff.mpr (by
              have : 0 ≤ (euclidNorm v₀ / lam) ^ p.toReal :=
                Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg v₀) hlam.le) _
              linarith)
            calc t ≤ f (y - coordJoin 0 v₀) * φ_e v₀ := hy.trans hsup_le
              _ ≤ f (y - coordJoin 0 v₀) * 1 :=
                  mul_le_mul_of_nonneg_left hle1 (hf.nonneg _)
              _ = f (y - coordJoin 0 v₀) := mul_one _
          exact ⟨y - coordJoin 0 v₀, v₀, ⟨hy.trans hsup_le, hfx_ge, hv₀_mem⟩, sub_add_cancel _ _⟩
        · rintro ⟨x, v, ⟨hxv, _, _⟩, rfl⟩
          have hbdd : BddAbove (Set.range fun v' : Vec k =>
              f (x + coordJoin 0 v - coordJoin 0 v') * φ_e v') :=
            ⟨f x₀, Set.forall_mem_range.mpr fun v' =>
              (mul_le_of_le_one_right (hf.nonneg _) (Real.exp_le_one_iff.mpr (by
                have : 0 ≤ (euclidNorm v' / lam) ^ p.toReal :=
                  Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg v') hlam.le) _
                linarith))).trans (hx₀ _)⟩
          have h1 : f (x + coordJoin 0 v - coordJoin 0 v) * φ_e v ≤
              ⨆ v' : Vec k, f (x + coordJoin 0 v - coordJoin 0 v') * φ_e v' := le_ciSup hbdd v
          rw [add_sub_cancel_right] at h1
          exact hxv.trans h1
      rw [heq]
      exact (hS_comp.image (continuous_fst.add (hcont_join0.comp continuous_snd))).isClosed

/-- Integral of `(-log t)^β` over `t ∈ (0, 1)` is bounded by `2 * (2 * β)^β` for `β > 0`. -/
theorem lintegral_neg_log_rpow_le {β : ℝ} (hβ : 0 < β) :
    (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log t) ^ β)) ≤
      ENNReal.ofReal (2 * (2 * β) ^ β) := by
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((-Real.log t) ^ β) ≤
        ENNReal.ofReal ((2 * β) ^ β * t ^ (-(1 / 2 : ℝ))) := by
    intro t ht
    refine ENNReal.ofReal_le_ofReal ?_
    have hx : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
    have h1 : (-Real.log t) / (2 * β) ≤ Real.exp ((-Real.log t) / (2 * β)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h2 : ((-Real.log t) / (2 * β)) ^ β ≤ (Real.exp ((-Real.log t) / (2 * β))) ^ β :=
      Real.rpow_le_rpow (by positivity) h1 hβ.le
    rw [Real.div_rpow hx.le (by positivity) β, ← Real.exp_mul,
      show (-Real.log t) / (2 * β) * β = -(1 / 2 : ℝ) * Real.log t by
        field_simp [hβ.ne'],
      mul_comm (-(1 / 2 : ℝ)), ← Real.rpow_def_of_pos ht.1] at h2
    exact ((div_le_iff₀ (by positivity)).mp h2).trans (le_of_eq (mul_comm _ _))
  calc (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log t) ^ β))
      ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((2 * β) ^ β * t ^ (-(1 / 2 : ℝ))) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = ENNReal.ofReal ((2 * β) ^ β) *
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) := by
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * β) ^ β)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ((2 * β) ^ β) * ENNReal.ofReal 2 := by
        gcongr
        have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have hint_on : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint
        rw [← ofReal_integral_eq_lintegral_ofReal hint_on
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => Real.rpow_nonneg ht.1.le _)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by norm_num))]
        norm_num
    _ = ENNReal.ofReal (2 * (2 * β) ^ β) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Master envelope integral bound:
for `1 ≤ k`, `f : Vec (d + k) → ℝ` isotropic log-concave, `1 ≤ p ≤ ∞`, `lam > 0`,
with `u = √((d + k) * k) * lam` and `α = 3/2 - 1/p`:
`∫⁻ y, ENNReal.ofReal (envQ d k f p lam y) ≤ ENNReal.ofReal (1 + ∑_{j=1}^k (C_env * u / j^α)^j)`
where `C_env = 8 * e * √3 * C₀`. -/
theorem lintegral_envQ_le {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprof : ∀ (d k : ℕ), 1 ≤ k →
      ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
      ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
        shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
          (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k)
    {d k : ℕ} (hk : 1 ≤ k) {f : Vec (d + k) → ℝ} (hf : IsotropicLogConcave f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    let u := Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * lam
    let α : ℝ := if p = ∞ then (3 : ℝ) / 2 else (3 : ℝ) / 2 - 1 / p.toReal
    let C_env : ℝ := 8 * Real.exp 1 * Real.sqrt 3 * C₀
    (∫⁻ y : Vec (d + k), ENNReal.ofReal (envQ d k f p lam y)) ≤
      ENNReal.ofReal (1 + ∑ j ∈ Finset.Icc 1 k, (C_env * u / (j : ℝ) ^ α) ^ j) := by
  intro u α C_env
  let W : Submodule ℝ (Vec (d + k)) :=
    { carrier := {x | ∀ i : Fin d, x (Fin.castAdd k i) = 0}
      add_mem' := fun hx hy i => by simp [hx i, hy i]
      zero_mem' := fun i => rfl
      smul_mem' := fun c x hx i => by simp [hx i] }
  have hW_rank : Module.finrank ℝ W ≤ k := by
    let eW : Vec k →ₗ[ℝ] W :=
      { toFun := fun v => ⟨coordJoin 0 v, fun i => by simp [coordJoin, Fin.append_left]⟩
        map_add' := fun v₁ v₂ => by
          ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
            simp [coordJoin, Fin.append_left, Fin.append_right]
        map_smul' := fun c v => by
          ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
            simp [coordJoin, Fin.append_left, Fin.append_right] }
    have hsurj : Function.Surjective eW := by
      rintro ⟨x, hx⟩
      refine ⟨(coordSplit d k x).2, Subtype.ext ?_⟩
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [eW, LinearMap.coe_mk, AddHom.coe_mk, coordJoin, Fin.append_left, Pi.zero_apply]
        exact (hx a).symm
      · simp only [eW, LinearMap.coe_mk, AddHom.coe_mk, coordJoin, Fin.append_right]
        change x (finSumFinEquiv (Sum.inr b)) = x (Fin.natAdd d b)
        simp [finSumFinEquiv]
    have := LinearMap.finrank_le_finrank_of_surjective hsurj
    simpa [Module.finrank_fin_fun] using this
  -- Helper: embedded Rademacher list scaled by `r ≥ 0`.
  let radList (r : ℝ) : List (Vec (d + k)) :=
    (Finset.univ : Finset (Fin k → Bool)).toList.map
      (fun ε => coordJoin (0 : Vec d) (r • rademacherGen k ε))
  have hrad_mem : ∀ (r : ℝ) (v : Vec (d + k)), v ∈ radList r → v ∈ W := by
    intro r v hv
    rcases List.mem_map.mp hv with ⟨ε, _, rfl⟩
    intro i; simp [coordJoin, Fin.append_left]
  have hrad_sum : ∀ {r : ℝ}, 0 ≤ r →
      ((radList r).map euclidNorm).sum = r * (Real.sqrt 3 * Real.sqrt (k : ℝ)) := by
    intro r hr
    rw [List.map_map]
    have hnorm : ∀ ε : Fin k → Bool,
        euclidNorm (coordJoin (0 : Vec d) (r • rademacherGen k ε)) =
          r * euclidNorm (rademacherGen k ε) := by
      intro ε
      simp only [euclidNorm, euclidNormSq]
      rw [Fin.sum_univ_add]
      have h1 : (∑ i : Fin d, (coordJoin (0 : Vec d) (r • rademacherGen k ε)) (Fin.castAdd k i) ^ 2) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [coordJoin, Fin.append_left]
      rw [h1, zero_add]
      have h2 : (∑ j : Fin k, (coordJoin (0 : Vec d) (r • rademacherGen k ε)) (Fin.natAdd d j) ^ 2) =
          r ^ 2 * ∑ j : Fin k, (rademacherGen k ε j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp [coordJoin, Fin.append_right, mul_pow]
      rw [h2, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
    have hfn : (euclidNorm ∘ fun ε => coordJoin (0 : Vec d) (r • rademacherGen k ε)) =
        fun ε => r * euclidNorm (rademacherGen k ε) := funext hnorm
    rw [hfn, list_toList_map_sum, ← Finset.mul_sum, sum_euclidNorm_rademacherGen]
  -- Helper: `{x | s ≤ f x} + coordJoin 0 '' (r • B_2^k) ⊆ zonotopeAdd (projSuperlevel (d+k) 0 f s) (radList r)`.
  have hball_sub : ∀ (s r : ℝ) (hr : 0 ≤ r) (x : Vec (d + k)) (v : Vec k),
      s ≤ f x → euclidNorm v ≤ r →
      x + coordJoin 0 v ∈ zonotopeAdd (projSuperlevel (d + k) 0 f s) (radList r) := by
    intro s r hr x v hx hv
    have hx_mem : x ∈ projSuperlevel (d + k) 0 f s := by
      refine ⟨coordSplit (d + k) 0 x, ⟨x, hx, rfl⟩, ?_⟩
      funext i; change x (finSumFinEquiv (m := d + k) (n := 0) (Sum.inl i)) = x i; simp [finSumFinEquiv]
    -- Auxiliary lemma: `x + ∑_{ε ∈ L} c ε • w ε ∈ zonotopeAdd K (L.map w)`.
    have haux : ∀ (M : List (Fin k → Bool)) (c : (Fin k → Bool) → ℝ)
        (_ : ∀ ε ∈ M, c ε ∈ Set.Icc (-1 : ℝ) 1) (x₀ : Vec (d + k))
        (_ : x₀ ∈ projSuperlevel (d + k) 0 f s),
        x₀ + (M.map fun ε => c ε • coordJoin (0 : Vec d) (r • rademacherGen k ε)).sum ∈
          zonotopeAdd (projSuperlevel (d + k) 0 f s)
            (M.map fun ε => coordJoin (0 : Vec d) (r • rademacherGen k ε)) := by
      intro M c hc x₀ hx₀
      induction M with
      | nil => simpa [zonotopeAdd] using hx₀
      | cons ε M ihM =>
        simp only [List.map_cons, List.sum_cons, zonotopeAdd]
        refine ⟨x₀ + (M.map fun ε' => c ε' • coordJoin (0 : Vec d) (r • rademacherGen k ε')).sum,
          ihM (fun ε' hε' => hc ε' (by simp [hε'])), c ε, hc ε (by simp), ?_⟩
        abel
    rcases hr.eq_or_lt with rfl | hrpos
    · have hv0 : v = 0 := by
        funext i
        have hsq : v i ^ 2 ≤ 0 := by
          calc v i ^ 2 ≤ euclidNormSq v :=
                Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
            _ = euclidNorm v ^ 2 := (euclidNorm_sq v).symm
            _ ≤ 0 ^ 2 := pow_le_pow_left₀ (euclidNorm_nonneg v) hv 2
            _ = 0 := by norm_num
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      have h0 : coordJoin (0 : Vec d) (0 : Vec k) = 0 := by
        funext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
          simp [coordJoin, Fin.append_left, Fin.append_right]
      subst hv0
      rw [h0, add_zero]
      have hsum0 := haux (Finset.univ : Finset (Fin k → Bool)).toList (fun _ => 0)
        (fun _ _ => by norm_num) x hx_mem
      have hsum_zero : ((Finset.univ : Finset (Fin k → Bool)).toList.map
          fun ε => (0 : ℝ) • coordJoin (0 : Vec d) ((0 : ℝ) • rademacherGen k ε)).sum = 0 := by
        rw [list_toList_map_sum]; simp
      rw [hsum_zero, add_zero] at hsum0
      exact hsum0
    · have hv1 : euclidNorm (r⁻¹ • v) ≤ 1 := by
        have h1 : euclidNorm (r⁻¹ • v) = r⁻¹ * euclidNorm v := by
          simp only [euclidNorm, euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hrpos).le]
        rw [h1]
        exact (inv_mul_le_iff₀ hrpos).mpr (by simpa using hv)
      obtain ⟨c, hc, hvc⟩ := ball_subset_rademacher_zonotope (r⁻¹ • v) hv1
      have hsum_eq : coordJoin (0 : Vec d) v =
          ((Finset.univ : Finset (Fin k → Bool)).toList.map
            fun ε => c ε • coordJoin (0 : Vec d) (r • rademacherGen k ε)).sum := by
        have hv_eq : v = ∑ ε : Fin k → Bool, c ε • (r • rademacherGen k ε) := by
          have h1 := congrArg (r • ·) hvc
          rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul, Finset.smul_sum] at h1
          rw [h1]; refine Finset.sum_congr rfl fun ε _ => by rw [smul_comm]
        rw [hv_eq, list_toList_map_sum]
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [coordJoin, Fin.append_left, Pi.zero_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero]
        · simp only [coordJoin, Fin.append_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum_eq]
      exact haux _ c (fun ε _ => hc ε) x hx_mem
  -- Helper: bound on the `j`-th term of `lintegral_zonotopeAdd_le` for `radList r`.
  have hterm_bound : ∀ {r : ℝ} (hr : 0 ≤ r),
      (∫⁻ s in Set.Ioi (0 : ℝ), volume (zonotopeAdd (projSuperlevel (d + k) 0 f s) (radList r))) ≤
        ENNReal.ofReal (1 + ∑ j ∈ Finset.Icc 1 k,
          (2 * Real.exp 1 * Real.sqrt 3 * C₀ * Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * r /
            (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j) := by
    intro r hr
    have h1 := lintegral_zonotopeAdd_le hC₀ hprof (radList r).length (d := d + k) (m := 0) (r := k)
      (radList r) rfl f hf W hW_rank (hrad_mem r)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.zero_add, pow_zero, elemSym, one_mul, shadowBound, ↓reduceIte]
    rw [add_comm]
    refine add_le_add le_rfl ?_
    -- Reindex `Finset.range k` (`j ↦ j + 1`) to `Finset.Icc 1 k`.
    have hbij : (∑ j ∈ Finset.range k,
        (2 : ℝ) ^ (j + 1) * elemSym (j + 1) ((radList r).map euclidNorm) *
          (if j + 1 = 0 then 1 else (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) ^ (j + 1))) =
        ∑ j ∈ Finset.Icc 1 k,
          (2 : ℝ) ^ j * elemSym j ((radList r).map euclidNorm) *
            (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (j : ℝ))) ^ j := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; simp [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; simp
    rw [hbij]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
    have hel : elemSym j ((radList r).map euclidNorm) ≤
        (r * (Real.sqrt 3 * Real.sqrt (k : ℝ))) ^ j / (j.factorial : ℝ) := by
      rw [← hrad_sum hr]
      exact elemSym_le_sum_pow_div_factorial (fun a ha => by
        rcases List.mem_map.mp ha with ⟨v, _, rfl⟩; exact euclidNorm_nonneg v) j
    have hfac : (1 : ℝ) / (j.factorial : ℝ) ≤ (Real.exp 1 / (j : ℝ)) ^ j :=
      one_div_factorial_le j hj1
    have hpow_j : (j : ℝ) ^ ((3 : ℝ) / 2) = (j : ℝ) * Real.sqrt (j : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hjpos.le (by norm_num)]; norm_num
    have hsqrt_div : Real.sqrt (((d + k : ℕ) : ℝ) / (j : ℝ)) =
        Real.sqrt ((d + k : ℕ) : ℝ) / Real.sqrt (j : ℝ) := Real.sqrt_div (by positivity) _
    have hsqrt_mul : Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) =
        Real.sqrt ((d + k : ℕ) : ℝ) * Real.sqrt (k : ℝ) := Real.sqrt_mul (by positivity) _
    calc (2 : ℝ) ^ j * elemSym j ((radList r).map euclidNorm) *
            (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (j : ℝ))) ^ j
        ≤ (2 : ℝ) ^ j * ((r * (Real.sqrt 3 * Real.sqrt (k : ℝ))) ^ j * (1 / (j.factorial : ℝ))) *
            (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (j : ℝ))) ^ j := by
          rw [mul_one_div]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hel (by positivity)) (by positivity)
      _ ≤ (2 : ℝ) ^ j * ((r * (Real.sqrt 3 * Real.sqrt (k : ℝ))) ^ j * (Real.exp 1 / (j : ℝ)) ^ j) *
            (C₀ * Real.sqrt (((d + k : ℕ) : ℝ) / (j : ℝ))) ^ j := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hfac (by positivity)) (by positivity)) (by positivity)
      _ = (2 * Real.exp 1 * Real.sqrt 3 * C₀ * Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * r /
            (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j := by
          rw [hpow_j, hsqrt_div, hsqrt_mul, ← mul_pow, ← mul_pow, ← mul_pow]
          congr 1
          have hsqj : Real.sqrt (j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hjpos).ne'
          field_simp [hjpos.ne', hsqj]
  -- Now split `p = ∞` vs `1 ≤ p < ∞`!
  by_cases hpinf : p = ∞
  · have hα : α = (3 : ℝ) / 2 := by simp [α, hpinf]
    rw [hα]
    have hlc := lintegral_eq_lintegral_meas_le volume
      (ae_of_all volume fun y => envQ_nonneg hf.logLaw hp hlam y)
      (envQ_upperSemicontinuous hf.logLaw hp hlam).measurable.aemeasurable
    rw [hlc]
    have hsub : ∀ s ∈ Set.Ioi (0 : ℝ),
        {y : Vec (d + k) | s ≤ envQ d k f p lam y} ⊆
          zonotopeAdd (projSuperlevel (d + k) 0 f s) (radList lam) := by
      intro s hs y hy
      -- By compactness (same as `envQ_upperSemicontinuous`), the sup is attained on `{|v| ≤ lam}`!
      obtain ⟨x₀, _, hx₀⟩ := hf.logLaw.mode
      have hcont_euclid : Continuous (euclidNorm (n := k)) := continuous_euclidNorm
      have hcont_join0 : Continuous (fun v : Vec k => coordJoin (0 : Vec d) v) := by
        refine continuous_pi fun i => Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [coordJoin, Fin.append_left]; exact continuous_const
        · simp only [coordJoin, Fin.append_right]; exact continuous_apply b
      have hcomp_v : IsCompact {v : Vec k | euclidNorm v ≤ lam} := by
        refine Metric.isCompact_iff_isClosed_bounded.mpr
          ⟨isClosed_le hcont_euclid continuous_const,
            Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨lam, fun v hv => ?_⟩⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hlam.le]
        intro j
        calc |v j| = Real.sqrt (v j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (euclidNormSq v) :=
              Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j))
          _ ≤ lam := hv
      have hu_v : UpperSemicontinuous (fun v : Vec k => f (y - coordJoin 0 v)) :=
        fun v c hc => (continuous_const.sub hcont_join0).continuousAt.eventually
          (hf.logLaw.upper _ c hc)
      obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := UpperSemicontinuousOn.exists_isMaxOn
        ⟨0, by simp [euclidNorm, euclidNormSq, hlam.le]⟩ hcomp_v (hu_v.upperSemicontinuousOn _)
      haveI : Nonempty {v : Vec k // euclidNorm v ≤ lam} :=
        ⟨⟨0, by simp [euclidNorm, euclidNormSq, hlam.le]⟩⟩
      have hsup_le : envQ d k f p lam y ≤ f (y - coordJoin 0 v₀) := by
        simp only [envQ, hpinf, ↓reduceIte]
        exact ciSup_le fun v => hv₀_max v.2
      have hfx : s ≤ f (y - coordJoin 0 v₀) := (Set.mem_ofPred_eq.mp hy).trans hsup_le
      simpa only [sub_add_cancel] using hball_sub s lam hlam.le (y - coordJoin 0 v₀) v₀ hfx hv₀_mem
    have hmono : (∫⁻ s in Set.Ioi (0 : ℝ), volume {y : Vec (d + k) | s ≤ envQ d k f p lam y}) ≤
        ∫⁻ s in Set.Ioi (0 : ℝ), volume (zonotopeAdd (projSuperlevel (d + k) 0 f s) (radList lam)) :=
      setLIntegral_mono' measurableSet_Ioi fun s hs => measure_mono (hsub s hs)
    refine hmono.trans ((hterm_bound hlam.le).trans (ENNReal.ofReal_le_ofReal ?_))
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ j
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    dsimp only [C_env, u]
    have : 0 ≤ Real.exp 1 * Real.sqrt 3 * C₀ * Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * lam := by
      positivity
    linarith
  · -- `1 ≤ p < ∞`: 2D layer-cake over `(s, t) ∈ (0, ∞) × (0, 1)`!
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpinf
    have hp_ge1 : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hpinf hp; simpa using this
    -- Pointwise bound on `ENNReal.ofReal (envQ y)`:
    let A : Set (Vec (d + k) × ℝ × ℝ) :=
      {q | q.2.1 ∈ Set.Ioi (0 : ℝ) ∧ q.2.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        q.1 ∈ zonotopeAdd (projSuperlevel (d + k) 0 f q.2.1)
          (radList (lam * (-Real.log q.2.2) ^ (1 / p.toReal)))}
    -- For fixed `(s, t)`, `A_slice s t = zonotopeAdd ...` is compact, hence measurable!
    -- Bound `envQ y` directly via `∫⁻ t in Ioo 0 1, ∫⁻ s in Ioi 0, indicator (y ∈ zonotopeAdd ...)`:
    have hpt_y : ∀ y : Vec (d + k),
        ENNReal.ofReal (envQ d k f p lam y) ≤
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioi (0 : ℝ),
            (zonotopeAdd (projSuperlevel (d + k) 0 f s)
              (radList (lam * (-Real.log t) ^ (1 / p.toReal)))).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      intro y
      simp only [envQ, hpinf, ↓reduceIte]
      -- Prove `ENNReal.ofReal (⨆ v, ...) ≤ RHS` by showing `∀ v, ENNReal.ofReal (...) ≤ RHS`!
      set RHS : ℝ≥0∞ :=
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioi (0 : ℝ),
          (zonotopeAdd (projSuperlevel (d + k) 0 f s)
            (radList (lam * (-Real.log t) ^ (1 / p.toReal)))).indicator (fun _ => (1 : ℝ≥0∞)) y
      suffices hv_le : ∀ v : Vec k,
          ENNReal.ofReal (f (y - coordJoin 0 v) * Real.exp (- (euclidNorm v / lam) ^ p.toReal)) ≤ RHS by
        by_cases htop : RHS = ⊤
        · rw [htop]; exact le_top
        · rw [ENNReal.ofReal_le_iff_le_toReal htop]
          refine ciSup_le fun v => ?_
          exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (hv_le v)
      intro v
      set a := f (y - coordJoin 0 v)
      set e := Real.exp (- (euclidNorm v / lam) ^ p.toReal)
      have ha : 0 ≤ a := hf.logLaw.nonneg _
      have he_pos : 0 < e := Real.exp_pos _
      have he_le1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (euclidNorm v / lam) ^ p.toReal :=
          Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg v) hlam.le) _
        linarith)
      have hrect : ENNReal.ofReal (a * e) =
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioi (0 : ℝ),
            if s ≤ a ∧ t < e then (1 : ℝ≥0∞) else 0 := by
        have hinner : ∀ t : ℝ, (∫⁻ s in Set.Ioi (0 : ℝ),
            if s ≤ a ∧ t < e then (1 : ℝ≥0∞) else 0) =
            if t < e then ENNReal.ofReal a else 0 := fun t => by
          by_cases ht : t < e
          · simp only [ht, and_true, ↓reduceIte]
            have heq : (fun s : ℝ => if s ≤ a then (1 : ℝ≥0∞) else 0) =
                (Set.Iic a).indicator (fun _ => 1) := by funext s; simp [Set.indicator]
            rw [heq, setLIntegral_indicator measurableSet_Iic, setLIntegral_const, one_mul,
              Set.Iic_inter_Ioi, Real.volume_Ioc, sub_zero]
          · simp [ht]
        simp_rw [hinner]
        have heq2 : (fun t : ℝ => if t < e then ENNReal.ofReal a else 0) =
            (Set.Iio e).indicator (fun _ => ENNReal.ofReal a) := by
          funext t; simp [Set.indicator]
        rw [heq2, setLIntegral_indicator measurableSet_Iio, setLIntegral_const,
          show Set.Iio e ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 e by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans_le he_le1⟩⟩,
          Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul ha]
      rw [hrect]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
      refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
      by_cases hst : s ≤ a ∧ t < e
      · simp only [hst, and_self, ↓reduceIte]
        have hlog_lt : Real.log t < -(euclidNorm v / lam) ^ p.toReal := by
          have := Real.log_lt_log ht.1 hst.2
          rwa [Real.log_exp] at this
        have hpow_le : (euclidNorm v / lam) ^ p.toReal ≤ -Real.log t := by linarith
        have hnorm_le : euclidNorm v ≤ lam * (-Real.log t) ^ (1 / p.toReal) := by
          have hrp := Real.rpow_le_rpow
            (Real.rpow_nonneg (div_nonneg (euclidNorm_nonneg v) hlam.le) _)
            hpow_le (show (0 : ℝ) ≤ 1 / p.toReal by positivity)
          rw [← Real.rpow_mul (div_nonneg (euclidNorm_nonneg v) hlam.le),
            mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrp
          exact ((div_le_iff₀ hlam).mp hrp).trans (le_of_eq (mul_comm _ _))
        have hmem : y ∈ zonotopeAdd (projSuperlevel (d + k) 0 f s)
            (radList (lam * (-Real.log t) ^ (1 / p.toReal))) := by
          simpa only [sub_add_cancel] using
            hball_sub s (lam * (-Real.log t) ^ (1 / p.toReal))
              (mul_nonneg hlam.le (Real.rpow_nonneg (by linarith [Real.log_neg ht.1 ht.2]) _))
              (y - coordJoin 0 v) v hst.1 hnorm_le
        rw [Set.indicator_of_mem hmem]
      · simp [hst]
    -- Integrate `hpt_y` over `y` and swap integrals by Tonelli!
    -- Wait: to apply Tonelli cleanly without proving joint measurability of the uncountable family,
    -- discretize `t ∈ (0, 1)` OR notice `t ↦ zonotopeAdd ... (radList (lam * (-log t)^(1/p)))`
    -- is ANTITONE in `t`!
    -- Even simpler: approximate `t ∈ (0, 1)` by dyadic upper-step functions `t_N(t) ≤ t`!
    -- Wait: for ANY `N ≥ 1`, let `t_N(t) = max (1/N) (⌊N t⌋ / N)`? Even better:
    -- Since `(-log t)^(1/p)` is decreasing in `t`, for `t ∈ (m / 2^N, (m + 1) / 2^N]` (for `m ≥ 1`),
    -- `(-log t)^(1/p) ≤ (-log (m / 2^N))^(1/p)`!
    -- Actually, we can bound the joint indicator DIRECTLY by proving joint measurability!
    -- Wait: IS `(y, s, t) ↦ (y ∈ zonotopeAdd (projSuperlevel ... s) (radList (r t)))` jointly measurable?
    -- YES!! IT IS **CLOSED** IN `Vec (d + k) × Ioi 0 × Ioo 0 1`!!
    -- CHECK: `y ∈ zonotopeAdd K_s (radList (r t))` iff
    -- `∃ (x : Vec (d+k)) (c : (Fin k → Bool) → ℝ), (∀ ε, c ε ∈ [-1, 1]) ∧ s ≤ f x ∧ y = x + r(t) * ∑ c ε • g_ε`!
    -- For any sequence `(y_n, s_n, t_n) → (y, s, t)` in `Vec (d+k) × Ioi 0 × Ioo 0 1`:
    -- `c_n ∈ [-1, 1]^{2^k}` (compact!), `s_n ≥ s/2` eventually so `x_n ∈ {f ≥ s/2}` (compact!),
    -- pass to convergent subsequence `(x_{n_j}, c_{n_j}) → (x, c)`, by `hf.upper` we get `s ≤ f x`,
    -- and `y = x + r(t) * ∑ c ε • g_ε`!!
    -- SO THE SET `{(y, s, t) | ...}` IS RELATIVELY CLOSED IN `Vec (d+k) × Ioi 0 × Ioo 0 1`, HENCE BOREL MEASURABLE!!
    have hjoint_meas : MeasurableSet
        {q : Vec (d + k) × ℝ × ℝ | q.2.1 ∈ Set.Ioi (0 : ℝ) ∧ q.2.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
          q.1 ∈ zonotopeAdd (projSuperlevel (d + k) 0 f q.2.1)
            (radList (lam * (-Real.log q.2.2) ^ (1 / p.toReal)))} := by
      -- Express as countable union over `m : ℕ` of closed sets `s ≥ 1 / (m + 1)` and `t ∈ [1/(m+2), 1 - 1/(m+2)]`!
      let rfun : ℝ → ℝ := fun t => lam * (-Real.log t) ^ (1 / p.toReal)
      let G (m : ℕ) : Set (Vec (d + k) × ℝ × ℝ) :=
        {q | (1 : ℝ) / ((m : ℝ) + 1) ≤ q.2.1 ∧
          q.2.2 ∈ Set.Icc ((1 : ℝ) / ((m : ℝ) + 2)) (1 - (1 : ℝ) / ((m : ℝ) + 2)) ∧
          q.1 ∈ zonotopeAdd (projSuperlevel (d + k) 0 f q.2.1) (radList (rfun q.2.2))}
      have hunion :
          {q : Vec (d + k) × ℝ × ℝ | q.2.1 ∈ Set.Ioi (0 : ℝ) ∧ q.2.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
            q.1 ∈ zonotopeAdd (projSuperlevel (d + k) 0 f q.2.1) (radList (rfun q.2.2))} =
          ⋃ m : ℕ, G m := by
        ext ⟨y, s, t⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, G, Set.mem_Ioi, Set.mem_Ioo, Set.mem_Icc]
        constructor
        · rintro ⟨hs, ⟨ht0, ht1⟩, hmem⟩
          obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hs
          obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt ht0
          obtain ⟨m₃, hm₃⟩ := exists_nat_one_div_lt (sub_pos.mpr ht1)
          refine ⟨max m₁ (max m₂ m₃), ?_, ⟨?_, ?_⟩, hmem⟩
          · have hle : (1 : ℝ) / ((max m₁ (max m₂ m₃) : ℕ) + 1 : ℝ) ≤ 1 / ((m₁ : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by
                have : m₁ ≤ max m₁ (max m₂ m₃) := le_max_left _ _
                exact_mod_cast Nat.add_le_add_right this 1)
            exact hle.trans hm₁.le
          · have hle : (1 : ℝ) / ((max m₁ (max m₂ m₃) : ℕ) + 2 : ℝ) ≤ 1 / ((m₂ : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by
                have : m₂ ≤ max m₁ (max m₂ m₃) := (le_max_left _ _).trans (le_max_right _ _)
                have : m₂ + 1 ≤ max m₁ (max m₂ m₃) + 2 := by omega
                exact_mod_cast this)
            exact hle.trans hm₂.le
          · have hle : (1 : ℝ) / ((max m₁ (max m₂ m₃) : ℕ) + 2 : ℝ) ≤ 1 / ((m₃ : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by
                have : m₃ ≤ max m₁ (max m₂ m₃) := (le_max_right _ _).trans (le_max_right _ _)
                have : m₃ + 1 ≤ max m₁ (max m₂ m₃) + 2 := by omega
                exact_mod_cast this)
            linarith
        · rintro ⟨m, hs, ⟨ht1, ht2⟩, hmem⟩
          refine ⟨lt_of_lt_of_le (by positivity) hs,
            ⟨lt_of_lt_of_le (by positivity) ht1, lt_of_le_of_lt ht2 (by
              have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
              linarith)⟩, hmem⟩
      rw [hunion]
      refine MeasurableSet.iUnion fun m => ?_
      -- Show `G m` is compact (hence closed, hence measurable)!
      -- Parameterize `zonotopeAdd` by `c : (Fin k → Bool) → ℝ` in `[-1, 1]^{2^k}` and `x ∈ {f ≥ 1/(m+1)}`!
      have hG_eq : G m =
          (fun p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) =>
            (p.1.1 + rfun p.1.2.2 • coordJoin (0 : Vec d) (∑ ε, p.2 ε • rademacherGen k ε),
              p.1.2.1, p.1.2.2)) ''
          ({p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) |
            (1 : ℝ) / ((m : ℝ) + 1) ≤ p.1.2.1 ∧ p.1.2.1 ≤ f p.1.1 ∧
            p.1.2.2 ∈ Set.Icc ((1 : ℝ) / ((m : ℝ) + 2)) (1 - (1 : ℝ) / ((m : ℝ) + 2)) ∧
            ∀ ε, p.2 ε ∈ Set.Icc (-1 : ℝ) 1}) := by
        -- Prove characterization of `zonotopeAdd` via `c : (Fin k → Bool) → ℝ`!
        have hzono_char : ∀ (K : Set (Vec (d + k))) (r : ℝ) (M : List (Fin k → Bool)),
            M.Nodup →
            ∀ y : Vec (d + k),
              y ∈ zonotopeAdd K (M.map fun ε => coordJoin (0 : Vec d) (r • rademacherGen k ε)) ↔
              ∃ x ∈ K, ∃ c : (Fin k → Bool) → ℝ, (∀ ε, c ε ∈ Set.Icc (-1 : ℝ) 1) ∧
                y = x + (M.map fun ε => c ε • coordJoin (0 : Vec d) (r • rademacherGen k ε)).sum := by
          intro K r M hnd
          induction M with
          | nil =>
            intro y; simp only [List.map_nil, zonotopeAdd, List.sum_nil, add_zero]
            exact ⟨fun hy => ⟨y, hy, fun _ => 0, fun _ => by norm_num, rfl⟩,
              fun ⟨x, hx, _, _, hxy⟩ => hxy ▸ hx⟩
          | cons ε M ihM =>
            rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
            intro y
            simp only [List.map_cons, zonotopeAdd, segAdd, Set.mem_ofPred_eq, List.sum_cons]
            constructor
            · rintro ⟨z, hz, t, ht, rfl⟩
              obtain ⟨x, hx, c, hc, rfl⟩ := (ihM hnd' z).mp hz
              refine ⟨x, hx, Function.update c ε t, fun ε' => ?_, ?_⟩
              · by_cases h : ε' = ε
                · subst h; simp [ht]
                · simp [h, hc ε']
              · have hmap_eq : (M.map fun ε' => Function.update c ε t ε' •
                    coordJoin (0 : Vec d) (r • rademacherGen k ε')) =
                    M.map fun ε' => c ε' • coordJoin (0 : Vec d) (r • rademacherGen k ε') :=
                  List.map_congr_left fun ε' hε' => by
                    have hne : ε' ≠ ε := fun h => hnot (h ▸ hε')
                    simp [hne]
                rw [Function.update_self, hmap_eq]; abel
            · rintro ⟨x, hx, c, hc, rfl⟩
              refine ⟨x + (M.map fun ε' => c ε' •
                coordJoin (0 : Vec d) (r • rademacherGen k ε')).sum,
                (ihM hnd' _).mpr ⟨x, hx, c, hc, rfl⟩, c ε, hc ε, ?_⟩
              abel
        have hproj0 : ∀ s : ℝ, projSuperlevel (d + k) 0 f s = {x | s ≤ f x} := by
          intro s; ext x
          simp only [projSuperlevel, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
            have : (coordSplit (d + k) 0 x').1 = x' := by
              funext i; change x' (finSumFinEquiv (m := d + k) (n := 0) (Sum.inl i)) = x' i
              simp [finSumFinEquiv]
            rwa [this]
          · intro hx
            refine ⟨coordSplit (d + k) 0 x, ⟨x, hx, rfl⟩, ?_⟩
            funext i; change x (finSumFinEquiv (m := d + k) (n := 0) (Sum.inl i)) = x i
            simp [finSumFinEquiv]
        ext ⟨y, s, t⟩
        simp only [G, Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
        rw [hproj0 s]
        change (_ ∧ _ ∧ y ∈ zonotopeAdd {x | s ≤ f x}
          ((Finset.univ : Finset (Fin k → Bool)).toList.map
            fun ε => coordJoin (0 : Vec d) (rfun t • rademacherGen k ε))) ↔ _
        rw [hzono_char {x | s ≤ f x} (rfun t) _ (Finset.nodup_toList _)]
        have hsum_eq : ∀ (r : ℝ) (c : (Fin k → Bool) → ℝ),
            ((Finset.univ : Finset (Fin k → Bool)).toList.map
              fun ε => c ε • coordJoin (0 : Vec d) (r • rademacherGen k ε)).sum =
            r • coordJoin (0 : Vec d) (∑ ε, c ε • rademacherGen k ε) := by
          intro r c
          rw [list_toList_map_sum]
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp [coordJoin, Fin.append_left]
          · simp only [coordJoin, Fin.append_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun ε _ => by ring
        constructor
        · rintro ⟨hs, ht, x, hx, c, hc, rfl⟩
          exact ⟨x, s, t, c, ⟨hs, hx, ht, hc⟩, by simp [hsum_eq]⟩
        · rintro ⟨x, s', t', c, ⟨hs, hx, ht, hc⟩, heq_p⟩
          rcases Prod.mk.inj heq_p with ⟨rfl, hst⟩
          rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
          exact ⟨hs, ht, x, hx, c, hc, by simp [hsum_eq]⟩
      rw [hG_eq]
      obtain ⟨x₀, _, hx₀⟩ := hf.logLaw.mode
      have hcomp_x : IsCompact {x : Vec (d + k) | (1 : ℝ) / ((m : ℝ) + 1) ≤ f x} :=
        LogConcaveEntropy278.compact_superlevel hf.logLaw.nonneg hf.logLaw.mass
          hf.logLaw.upper hf.logLaw.concave (by positivity)
      have hcomp_s : IsCompact (Set.Icc ((1 : ℝ) / ((m : ℝ) + 1)) (f x₀)) := isCompact_Icc
      have hcomp_t : IsCompact (Set.Icc ((1 : ℝ) / ((m : ℝ) + 2)) (1 - (1 : ℝ) / ((m : ℝ) + 2))) :=
        isCompact_Icc
      have hcomp_c : IsCompact (Set.pi Set.univ fun _ : Fin k → Bool => Set.Icc (-1 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hcomp_dom : IsCompact
          {p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) |
            (1 : ℝ) / ((m : ℝ) + 1) ≤ p.1.2.1 ∧ p.1.2.1 ≤ f p.1.1 ∧
            p.1.2.2 ∈ Set.Icc ((1 : ℝ) / ((m : ℝ) + 2)) (1 - (1 : ℝ) / ((m : ℝ) + 2)) ∧
            ∀ ε, p.2 ε ∈ Set.Icc (-1 : ℝ) 1} := by
        have hbox : IsCompact
            ((({x : Vec (d + k) | (1 : ℝ) / ((m : ℝ) + 1) ≤ f x} ×ˢ
              (Set.Icc ((1 : ℝ) / ((m : ℝ) + 1)) (f x₀) ×ˢ
                Set.Icc ((1 : ℝ) / ((m : ℝ) + 2)) (1 - (1 : ℝ) / ((m : ℝ) + 2))))) ×ˢ
              (Set.pi Set.univ fun _ : Fin k → Bool => Set.Icc (-1 : ℝ) 1)) :=
          (hcomp_x.prod (hcomp_s.prod hcomp_t)).prod hcomp_c
        have hclosed_sf : IsClosed
            {p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) | p.1.2.1 ≤ f p.1.1} := by
          have hu : UpperSemicontinuous
              (fun p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) => f p.1.1 - p.1.2.1) := by
            intro p c hc
            set b := (f p.1.1 + (c + p.1.2.1)) / 2
            have h1 : ∀ᶠ q in 𝓝 p, f q.1.1 < b :=
              (continuous_fst.comp continuous_fst).continuousAt.eventually
                (hf.logLaw.upper p.1.1 b (by dsimp [b]; linarith))
            have h2 : ∀ᶠ q in 𝓝 p, b - c < q.1.2.1 :=
              (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt.eventually
                (Ioi_mem_nhds (by dsimp [b]; linarith))
            filter_upwards [h1, h2] with q hq1 hq2; linarith
          have heq_set : {p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) | p.1.2.1 ≤ f p.1.1} =
              {p | 0 ≤ f p.1.1 - p.1.2.1} := by ext p; simp [sub_nonneg]
          rw [heq_set]
          exact hu.isClosed_preimage 0
        have hclosed_dom : IsClosed
            {p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) |
              (1 : ℝ) / ((m : ℝ) + 1) ≤ p.1.2.1 ∧ p.1.2.1 ≤ f p.1.1 ∧
              p.1.2.2 ∈ Set.Icc ((1 : ℝ) / ((m : ℝ) + 2)) (1 - (1 : ℝ) / ((m : ℝ) + 2)) ∧
              ∀ ε, p.2 ε ∈ Set.Icc (-1 : ℝ) 1} := by
          have h1 : IsClosed {p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) |
              (1 : ℝ) / ((m : ℝ) + 1) ≤ p.1.2.1} :=
            isClosed_le continuous_const (continuous_fst.comp (continuous_snd.comp continuous_fst))
          have h3 : IsClosed {p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) |
              p.1.2.2 ∈ Set.Icc ((1 : ℝ) / ((m : ℝ) + 2)) (1 - (1 : ℝ) / ((m : ℝ) + 2))} :=
            isClosed_Icc.preimage (continuous_snd.comp (continuous_snd.comp continuous_fst))
          have h4 : IsClosed {p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) |
              ∀ ε, p.2 ε ∈ Set.Icc (-1 : ℝ) 1} := by
            have heq4 : {p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) |
                ∀ ε, p.2 ε ∈ Set.Icc (-1 : ℝ) 1} =
                Prod.snd ⁻¹' Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
              ext p
              simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
            rw [heq4]; exact hcomp_c.isClosed.preimage continuous_snd
          exact h1.inter (hclosed_sf.inter (h3.inter h4))
        refine hbox.of_isClosed_subset hclosed_dom ?_
        rintro ⟨⟨x, s, t⟩, c⟩ ⟨hs, hsf, ht, hc⟩
        exact ⟨⟨hs.trans hsf, ⟨hs, hsf.trans (hx₀ x)⟩, ht⟩, fun ε _ => hc ε⟩
      have hcont_map : ContinuousOn
          (fun p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) =>
            (p.1.1 + rfun p.1.2.2 • coordJoin (0 : Vec d) (∑ ε, p.2 ε • rademacherGen k ε),
              p.1.2.1, p.1.2.2))
          {p | (1 : ℝ) / ((m : ℝ) + 1) ≤ p.1.2.1 ∧ p.1.2.1 ≤ f p.1.1 ∧
            p.1.2.2 ∈ Set.Icc ((1 : ℝ) / ((m : ℝ) + 2)) (1 - (1 : ℝ) / ((m : ℝ) + 2)) ∧
            ∀ ε, p.2 ε ∈ Set.Icc (-1 : ℝ) 1} := by
        have hcont_rfun : ContinuousOn rfun
            (Set.Icc ((1 : ℝ) / ((m : ℝ) + 2)) (1 - (1 : ℝ) / ((m : ℝ) + 2))) := by
          refine continuousOn_const.mul ?_
          refine (continuousOn_id.log fun t ht => ?_).neg.rpow_const fun _ _ =>
            Or.inr (by positivity)
          exact (lt_of_lt_of_le (by positivity) ht.1).ne'
        have hcont_lin : Continuous
            (fun c : (Fin k → Bool) → ℝ =>
              coordJoin (0 : Vec d) (∑ ε, c ε • rademacherGen k ε)) := by
          let L : ((Fin k → Bool) → ℝ) →ₗ[ℝ] Vec (d + k) :=
            { toFun := fun c => coordJoin (0 : Vec d) (∑ ε, c ε • rademacherGen k ε)
              map_add' := fun c₁ c₂ => by
                funext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i
                · simp [coordJoin, Fin.append_left]
                · simp [coordJoin, Fin.append_right, add_smul, Finset.sum_add_distrib]
              map_smul' := fun r c => by
                funext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i
                · simp [coordJoin, Fin.append_left]
                · simp only [coordJoin, Fin.append_right, Pi.smul_apply, smul_eq_mul,
                    RingHom.id_apply, Finset.sum_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun ε _ => by ring }
          exact L.continuous_of_finiteDimensional
        refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousOn
          (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn)
        refine (continuous_fst.comp continuous_fst).continuousOn.add ?_
        have hcomp_rfun : ContinuousOn (fun p : (Vec (d + k) × ℝ × ℝ) × ((Fin k → Bool) → ℝ) => rfun p.1.2.2)
            {p | (1 : ℝ) / ((m : ℝ) + 1) ≤ p.1.2.1 ∧ p.1.2.1 ≤ f p.1.1 ∧
              p.1.2.2 ∈ Set.Icc ((1 : ℝ) / ((m : ℝ) + 2)) (1 - (1 : ℝ) / ((m : ℝ) + 2)) ∧
              ∀ ε, p.2 ε ∈ Set.Icc (-1 : ℝ) 1} :=
          hcont_rfun.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn
            (fun p hp => hp.2.2.1)
        exact hcomp_rfun.smul (hcont_lin.comp continuous_snd).continuousOn
      exact (hcomp_dom.image_of_continuousOn hcont_map).isClosed.measurableSet
    -- Now apply Tonelli using `hjoint_meas`!
    let ind : Vec (d + k) × ℝ × ℝ → ℝ≥0∞ :=
      {q : Vec (d + k) × ℝ × ℝ | q.2.1 ∈ Set.Ioi (0 : ℝ) ∧ q.2.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        q.1 ∈ zonotopeAdd (projSuperlevel (d + k) 0 f q.2.1)
          (radList (lam * (-Real.log q.2.2) ^ (1 / p.toReal)))}.indicator (fun _ => 1)
    have hind_meas : Measurable ind := measurable_const.indicator hjoint_meas
    have hton : (∫⁻ y : Vec (d + k), ENNReal.ofReal (envQ d k f p lam y)) ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioi (0 : ℝ),
          volume (zonotopeAdd (projSuperlevel (d + k) 0 f s)
            (radList (lam * (-Real.log t) ^ (1 / p.toReal)))) := by
      calc (∫⁻ y : Vec (d + k), ENNReal.ofReal (envQ d k f p lam y))
          ≤ ∫⁻ y : Vec (d + k), ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioi (0 : ℝ),
              (zonotopeAdd (projSuperlevel (d + k) 0 f s)
                (radList (lam * (-Real.log t) ^ (1 / p.toReal)))).indicator
                (fun _ => (1 : ℝ≥0∞)) y :=
            lintegral_mono hpt_y
        _ = ∫⁻ y : Vec (d + k), ∫⁻ t : ℝ, ∫⁻ s : ℝ, ind (y, s, t) := by
            refine lintegral_congr fun y => ?_
            rw [← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun t => ?_
            by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
            · rw [Set.indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioi]
              refine lintegral_congr fun s => ?_
              by_cases hs : s ∈ Set.Ioi (0 : ℝ)
              · rw [Set.indicator_of_mem hs]
                by_cases hy : y ∈ zonotopeAdd (projSuperlevel (d + k) 0 f s)
                    (radList (lam * (-Real.log t) ^ (1 / p.toReal)))
                · simp only [ind, Set.indicator, Set.mem_ofPred_eq, hs, ht, hy, and_self, ↓reduceIte]
                · simp only [ind, Set.indicator, Set.mem_ofPred_eq, hs, ht, hy, and_false, ↓reduceIte]
              · simp only [ind, Set.indicator, Set.mem_ofPred_eq, hs, false_and, ↓reduceIte]
            · simp only [ind, Set.indicator, Set.mem_ofPred_eq, ht, false_and, and_false, ↓reduceIte,
                lintegral_zero]
        _ = ∫⁻ t : ℝ, ∫⁻ s : ℝ, ∫⁻ y : Vec (d + k), ind (y, s, t) := by
            have h1 : (∫⁻ y : Vec (d + k), ∫⁻ t : ℝ, ∫⁻ s : ℝ, ind (y, s, t)) =
                ∫⁻ t : ℝ, ∫⁻ y : Vec (d + k), ∫⁻ s : ℝ, ind (y, s, t) := by
              have hmeas_yt : Measurable (fun q : Vec (d + k) × ℝ => ∫⁻ s : ℝ, ind (q.1, s, q.2)) := by
                let g3 : (Vec (d + k) × ℝ) × ℝ → ℝ≥0∞ := fun p => ind (p.1.1, p.2, p.1.2)
                have hg3 : Measurable g3 := hind_meas.comp
                  ((continuous_fst.comp continuous_fst).prodMk
                    (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).measurable
                exact hg3.lintegral_prod_right'
              exact lintegral_lintegral_swap hmeas_yt.aemeasurable
            rw [h1]
            refine lintegral_congr fun t => ?_
            have hmeas_ys : Measurable (fun q : Vec (d + k) × ℝ => ind (q.1, q.2, t)) :=
              hind_meas.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).measurable
            exact lintegral_lintegral_swap hmeas_ys.aemeasurable
        _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioi (0 : ℝ),
              volume (zonotopeAdd (projSuperlevel (d + k) 0 f s)
                (radList (lam * (-Real.log t) ^ (1 / p.toReal)))) := by
            rw [← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun t => ?_
            by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
            · rw [Set.indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioi]
              refine lintegral_congr fun s => ?_
              by_cases hs : s ∈ Set.Ioi (0 : ℝ)
              · rw [Set.indicator_of_mem hs]
                have heq : (fun y : Vec (d + k) => ind (y, s, t)) =
                    (zonotopeAdd (projSuperlevel (d + k) 0 f s)
                      (radList (lam * (-Real.log t) ^ (1 / p.toReal)))).indicator (fun _ => 1) := by
                  funext y
                  by_cases hy : y ∈ zonotopeAdd (projSuperlevel (d + k) 0 f s)
                      (radList (lam * (-Real.log t) ^ (1 / p.toReal)))
                  · simp only [ind, Set.indicator, Set.mem_ofPred_eq, hs, ht, hy, and_self, ↓reduceIte]
                  · simp only [ind, Set.indicator, Set.mem_ofPred_eq, hs, ht, hy, and_false, ↓reduceIte]
                have hm_z : MeasurableSet (zonotopeAdd (projSuperlevel (d + k) 0 f s)
                    (radList (lam * (-Real.log t) ^ (1 / p.toReal)))) :=
                  (zonotopeAdd_compact (projSuperlevel_compact (d := d + k) (m := 0) hf.logLaw hs) _).isClosed.measurableSet
                rw [heq, lintegral_indicator hm_z, setLIntegral_const, one_mul]
              · simp only [ind, Set.indicator, Set.mem_ofPred_eq, hs, false_and, ↓reduceIte,
                  lintegral_zero]
            · simp only [ind, Set.indicator, Set.mem_ofPred_eq, ht, false_and, and_false, ↓reduceIte,
                lintegral_zero]
    -- Apply `hterm_bound` inside the `t`-integral, then integrate `(-log t)^(j / p.toReal)`!
    refine hton.trans ?_
    have hstep1 : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioi (0 : ℝ),
          volume (zonotopeAdd (projSuperlevel (d + k) 0 f s)
            (radList (lam * (-Real.log t) ^ (1 / p.toReal))))) ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          (1 + ∑ j ∈ Finset.Icc 1 k,
            ENNReal.ofReal ((2 * Real.exp 1 * Real.sqrt 3 * C₀ * u /
              (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j) *
              ENNReal.ofReal ((-Real.log t) ^ ((j : ℝ) / p.toReal))) := by
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
      have hlog_nn : 0 ≤ -Real.log t := (neg_pos.mpr (Real.log_neg ht.1 ht.2)).le
      have hr_nn : 0 ≤ lam * (-Real.log t) ^ (1 / p.toReal) :=
        mul_nonneg hlam.le (Real.rpow_nonneg hlog_nn _)
      refine (hterm_bound hr_nn).trans ?_
      rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun j _ => by positivity),
        ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
      gcongr with j hj
      have hmul : (2 * Real.exp 1 * Real.sqrt 3 * C₀ * Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) *
            (lam * (-Real.log t) ^ (1 / p.toReal)) / (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j =
          (2 * Real.exp 1 * Real.sqrt 3 * C₀ * u / (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j *
            (-Real.log t) ^ ((j : ℝ) / p.toReal) := by
        dsimp only [u]
        rw [show 2 * Real.exp 1 * Real.sqrt 3 * C₀ * Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) *
              (lam * (-Real.log t) ^ (1 / p.toReal)) / (j : ℝ) ^ ((3 : ℝ) / 2) =
            (2 * Real.exp 1 * Real.sqrt 3 * C₀ * (Real.sqrt (((d + k : ℕ) : ℝ) * (k : ℝ)) * lam) /
              (j : ℝ) ^ ((3 : ℝ) / 2)) * (-Real.log t) ^ (1 / p.toReal) by ring,
          mul_pow, ← Real.rpow_natCast ((-Real.log t) ^ (1 / p.toReal)) j,
          ← Real.rpow_mul hlog_nn, one_div_mul_eq_div]
      rw [hmul, ENNReal.ofReal_mul (by positivity)]
    refine hstep1.trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one,
      lintegral_finset_sum_eq (Finset.Icc 1 k) (f := fun j t =>
        ENNReal.ofReal ((2 * Real.exp 1 * Real.sqrt 3 * C₀ * u / (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j) *
          ENNReal.ofReal ((-Real.log t) ^ ((j : ℝ) / p.toReal)))
        (fun j _ => measurable_const.mul ((((measurable_id.log.neg).pow_const _)).ennreal_ofReal))]
    rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun j _ => by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    gcongr with j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
    have hβ : 0 < (j : ℝ) / p.toReal := div_pos hjpos hp_pos
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmul_le : ENNReal.ofReal ((2 * Real.exp 1 * Real.sqrt 3 * C₀ * u /
          (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j) *
        (∫⁻ a in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log a) ^ ((j : ℝ) / p.toReal))) ≤
        ENNReal.ofReal ((2 * Real.exp 1 * Real.sqrt 3 * C₀ * u / (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j) *
          ENNReal.ofReal (2 * (2 * ((j : ℝ) / p.toReal)) ^ ((j : ℝ) / p.toReal)) := by
      gcongr; exact lintegral_neg_log_rpow_le hβ
    refine hmul_le.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Show `2 * (2 * j / p.toReal)^(j / p.toReal) ≤ (4 * j^(1 / p.toReal))^j`!
    have hfactor : 2 * (2 * ((j : ℝ) / p.toReal)) ^ ((j : ℝ) / p.toReal) ≤
        (4 * (j : ℝ) ^ (1 / p.toReal)) ^ j := by
      have h1 : (2 * ((j : ℝ) / p.toReal)) ^ ((j : ℝ) / p.toReal) ≤
          (2 * (j : ℝ)) ^ ((j : ℝ) / p.toReal) := by
        refine Real.rpow_le_rpow (by positivity) ?_ hβ.le
        have : (j : ℝ) / p.toReal ≤ (j : ℝ) := div_le_self hjpos.le hp_ge1
        linarith
      have h2 : (2 : ℝ) ^ ((j : ℝ) / p.toReal) ≤ (2 : ℝ) ^ (j : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_self hjpos.le hp_ge1)
      have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj1
      have h4 : (2 * (j : ℝ)) ^ ((j : ℝ) / p.toReal) =
          (2 : ℝ) ^ ((j : ℝ) / p.toReal) * ((j : ℝ) ^ (1 / p.toReal)) ^ j := by
        rw [Real.mul_rpow (by norm_num) hjpos.le,
          ← Real.rpow_natCast ((j : ℝ) ^ (1 / p.toReal)) j,
          ← Real.rpow_mul hjpos.le, one_div_mul_eq_div]
      rw [mul_pow, show (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j by rw [← mul_pow]; norm_num]
      calc 2 * (2 * ((j : ℝ) / p.toReal)) ^ ((j : ℝ) / p.toReal)
          ≤ 2 * (2 * (j : ℝ)) ^ ((j : ℝ) / p.toReal) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 2 * ((2 : ℝ) ^ ((j : ℝ) / p.toReal) * ((j : ℝ) ^ (1 / p.toReal)) ^ j) := by rw [h4]
        _ ≤ (2 : ℝ) ^ j * ((2 : ℝ) ^ j * ((j : ℝ) ^ (1 / p.toReal)) ^ j) := by
            rw [← Real.rpow_natCast (2 : ℝ) j] at *
            exact mul_le_mul h3
              (mul_le_mul_of_nonneg_right h2 (by positivity))
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ j * (2 : ℝ) ^ j * ((j : ℝ) ^ (1 / p.toReal)) ^ j := by ring
    calc (2 * Real.exp 1 * Real.sqrt 3 * C₀ * u / (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j *
            (2 * (2 * ((j : ℝ) / p.toReal)) ^ ((j : ℝ) / p.toReal))
        ≤ (2 * Real.exp 1 * Real.sqrt 3 * C₀ * u / (j : ℝ) ^ ((3 : ℝ) / 2)) ^ j *
            (4 * (j : ℝ) ^ (1 / p.toReal)) ^ j :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = (C_env * u / (j : ℝ) ^ α) ^ j := by
          rw [← mul_pow]
          congr 1
          have hα_eq : α = (3 : ℝ) / 2 - 1 / p.toReal := by simp [α, hpinf]
          rw [hα_eq, Real.rpow_sub hjpos]
          dsimp only [C_env]
          have h1 : (j : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hjpos _).ne'
          have h2 : (j : ℝ) ^ (1 / p.toReal) ≠ 0 := (Real.rpow_pos_of_pos hjpos _).ne'
          field_simp [h1, h2]
          ring

/-! ## Elementary numeric bounds on the envelope sum `1 + ∑_{j=1}^k (C_env * u / j^α)^j` -/

/-- For all `x > 0` and `A > 0`, `x * log(A / x) ≤ A / e`. -/
theorem mul_log_div_le_div_exp {x A : ℝ} (hx : 0 < x) (hA : 0 < A) :
    x * Real.log (A / x) ≤ A / Real.exp 1 := by
  have h1 : Real.log (A / (Real.exp 1 * x)) ≤ A / (Real.exp 1 * x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (A / (Real.exp 1 * x)) = Real.log (A / x) - 1 := by
    rw [Real.log_div hA.ne' (by positivity), Real.log_mul (Real.exp_pos 1).ne' hx.ne',
      Real.log_exp, Real.log_div hA.ne' hx.ne']
    ring
  rw [h2] at h1
  have h3 : Real.log (A / x) ≤ A / (Real.exp 1 * x) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hx.le
  have h5 : x * (A / (Real.exp 1 * x)) = A / Real.exp 1 := by field_simp [hx.ne']
  linarith

/-- Regime 1a (`u ≤ 1`, `1/2 ≤ α`):
`Real.log (1 + ∑_{j=1}^k (B * u / j^α)^j) ≤ (4 * B^2 * exp(B^2) + 1) * u`. -/
theorem log_envSum_small {B : ℝ} (hB : 0 < B) {α u : ℝ} (hα : (1 : ℝ) / 2 ≤ α)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (k : ℕ) :
    Real.log (1 + ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j) ≤
      (4 * B ^ 2 * Real.exp (B ^ 2) + 1) * u := by
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j :=
    Finset.sum_nonneg fun j _ => by positivity
  have hlog : Real.log (1 + ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j) ≤
      ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j by linarith)
    linarith
  refine hlog.trans ?_
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      (B * u / (j : ℝ) ^ α) ^ j ≤ u * (B / Real.sqrt (j : ℝ)) ^ j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
    have hjge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have huj : u ^ j ≤ u := by
      calc u ^ j = u * u ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
        _ ≤ u * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hu0.le hu1) hu0.le
        _ = u := mul_one u
    have hjpow : Real.sqrt (j : ℝ) ≤ (j : ℝ) ^ α := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hjge1 hα
    rw [show B * u / (j : ℝ) ^ α = u * (B / (j : ℝ) ^ α) by ring, mul_pow]
    exact mul_le_mul huj (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hB.le (Real.sqrt_pos.mpr hjpos) hjpow) j)
      (by positivity) hu0.le
  calc (∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j)
      ≤ ∑ j ∈ Finset.Icc 1 k, u * (B / Real.sqrt (j : ℝ)) ^ j := Finset.sum_le_sum hterm
    _ = u * ∑ j ∈ Finset.Icc 1 k, (B / Real.sqrt (j : ℝ)) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ u * (4 * B ^ 2 * Real.exp (B ^ 2) + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hu0.le
        let S1 : Finset ℕ := (Finset.Icc 1 k).filter fun j : ℕ => (j : ℝ) < 4 * B ^ 2
        let S2 : Finset ℕ := (Finset.Icc 1 k).filter fun j : ℕ => ¬ (j : ℝ) < 4 * B ^ 2
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) (fun j : ℕ => (j : ℝ) < 4 * B ^ 2)]
        have hS1 : (∑ j ∈ S1, (B / Real.sqrt (j : ℝ)) ^ j) ≤
            4 * B ^ 2 * Real.exp (B ^ 2) := by
          have hcard : (S1.card : ℝ) ≤ 4 * B ^ 2 := by
            have hsub : S1 ⊆ Finset.Icc 1 (Nat.floor (4 * B ^ 2)) := by
              intro j hj
              rcases Finset.mem_filter.mp hj with ⟨hjk, hlt⟩
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjk).1, Nat.le_floor hlt.le⟩
            calc (S1.card : ℝ) ≤ ((Finset.Icc 1 (Nat.floor (4 * B ^ 2))).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
              _ = (Nat.floor (4 * B ^ 2) : ℝ) := by simp
              _ ≤ 4 * B ^ 2 := Nat.floor_le (by positivity)
          have heach : ∀ j ∈ S1, (B / Real.sqrt (j : ℝ)) ^ j ≤ Real.exp (B ^ 2) := by
            intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
            have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
            have hpos_base : 0 < B / Real.sqrt (j : ℝ) := by positivity
            rw [← Real.exp_log (pow_pos hpos_base j), Real.log_pow]
            refine Real.exp_le_exp.mpr ?_
            have hlog_eq : (j : ℝ) * Real.log (B / Real.sqrt (j : ℝ)) =
                (1 / 2 : ℝ) * ((j : ℝ) * Real.log (B ^ 2 / (j : ℝ))) := by
              rw [Real.log_div hB.ne' (Real.sqrt_pos.mpr hjpos).ne',
                Real.log_div (sq_pos_of_pos hB).ne' hjpos.ne',
                Real.log_pow, Real.log_sqrt hjpos.le]
              ring
            rw [hlog_eq]
            have hml := mul_log_div_le_div_exp hjpos (sq_pos_of_pos hB)
            have he1 : (1 : ℝ) ≤ Real.exp 1 := by
              have := Real.add_one_le_exp (1 : ℝ); linarith
            have hdiv : B ^ 2 / Real.exp 1 ≤ B ^ 2 := div_le_self (sq_nonneg B) he1
            linarith
          calc (∑ j ∈ S1, (B / Real.sqrt (j : ℝ)) ^ j)
              ≤ ∑ _j ∈ S1, Real.exp (B ^ 2) := Finset.sum_le_sum heach
            _ = (S1.card : ℝ) * Real.exp (B ^ 2) := by simp
            _ ≤ 4 * B ^ 2 * Real.exp (B ^ 2) :=
                mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
        have hS2 : (∑ j ∈ S2, (B / Real.sqrt (j : ℝ)) ^ j) ≤ 1 := by
          have heach : ∀ j ∈ S2, (B / Real.sqrt (j : ℝ)) ^ j ≤ (1 / 2 : ℝ) ^ j := by
            intro j hj
            have hge : 4 * B ^ 2 ≤ (j : ℝ) := not_lt.mp (Finset.mem_filter.mp hj).2
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
            have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
            refine pow_le_pow_left₀ (by positivity) ?_ j
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hjpos) (by norm_num)]
            have hsq : 2 * B ≤ Real.sqrt (j : ℝ) := by
              rw [← Real.sqrt_sq (show 0 ≤ 2 * B by positivity)]
              exact Real.sqrt_le_sqrt (by linarith)
            linarith
          calc (∑ j ∈ S2, (B / Real.sqrt (j : ℝ)) ^ j)
              ≤ ∑ j ∈ S2, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum heach
            _ ≤ ∑ j ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity)
            _ ≤ 1 := by
                have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ j) =
                    1 - (1 / 2 : ℝ) ^ m := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ihm =>
                    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                      Finset.sum_insert (by simp), ihm]
                    ring
                rw [hgeom k]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
        exact add_le_add hS1 hS2
    _ = (4 * B ^ 2 * Real.exp (B ^ 2) + 1) * u := by ring

/-- Regime 1b (`1 ≤ u`, `1/2 ≤ α ≤ 3/2`, `1 ≤ B`):
`Real.log (1 + ∑_{j=1}^k (B * u / j^α)^j) ≤ (12 * B^2 + 2) * u^(1 / α)`. -/
theorem log_envSum_medium {B : ℝ} (hB : 1 ≤ B) {α u : ℝ} (hα1 : (1 : ℝ) / 2 ≤ α)
    (hα2 : α ≤ (3 : ℝ) / 2) (hu : 1 ≤ u) (k : ℕ) :
    Real.log (1 + ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j) ≤
      (12 * B ^ 2 + 2) * u ^ (1 / α) := by
  have hαpos : 0 < α := by linarith
  have hBpos : 0 < B := by linarith
  have hupos : 0 < u := by linarith
  set A : ℝ := (2 * B * u) ^ (1 / α)
  have hA_pos : 0 < A := by positivity
  have hA_le : A ≤ 4 * B ^ 2 * u ^ (1 / α) := by
    dsimp only [A]
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 * B) hupos.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2B : 1 ≤ 2 * B := by linarith
    have hexp : 1 / α ≤ 2 := by rw [div_le_iff₀ hαpos]; linarith
    calc (2 * B) ^ (1 / α) ≤ (2 * B) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2B hexp
      _ = 4 * B ^ 2 := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
  let S1 : Finset ℕ := (Finset.Icc 1 k).filter fun j : ℕ => (j : ℝ) < A
  let S2 : Finset ℕ := (Finset.Icc 1 k).filter fun j : ℕ => ¬ (j : ℝ) < A
  have hsplit : (∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j) =
      (∑ j ∈ S1, (B * u / (j : ℝ) ^ α) ^ j) + ∑ j ∈ S2, (B * u / (j : ℝ) ^ α) ^ j :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) (fun j : ℕ => (j : ℝ) < A) _).symm
  have hS2 : (∑ j ∈ S2, (B * u / (j : ℝ) ^ α) ^ j) ≤ 1 := by
    have heach : ∀ j ∈ S2, (B * u / (j : ℝ) ^ α) ^ j ≤ (1 / 2 : ℝ) ^ j := by
      intro j hj
      have hge : A ≤ (j : ℝ) := not_lt.mp (Finset.mem_filter.mp hj).2
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      refine pow_le_pow_left₀ (by positivity) ?_ j
      have hpow : 2 * B * u ≤ (j : ℝ) ^ α := by
        have h1 := Real.rpow_le_rpow hA_pos.le hge hαpos.le
        dsimp only [A] at h1
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hαpos.ne', Real.rpow_one] at h1
        exact h1
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hjpos α) (by norm_num)]
      linarith
    calc (∑ j ∈ S2, (B * u / (j : ℝ) ^ α) ^ j)
        ≤ ∑ j ∈ S2, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum heach
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 1 := by
          have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ j) = 1 - (1 / 2 : ℝ) ^ m := by
            intro m; induction m with
            | zero => simp
            | succ m ihm =>
              rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp), ihm]; ring
          rw [hgeom k]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
  have hS1 : (∑ j ∈ S1, (B * u / (j : ℝ) ^ α) ^ j) ≤
      A * Real.exp (α * A) := by
    have hcard : (S1.card : ℝ) ≤ A := by
      have hsub : S1 ⊆ Finset.Icc 1 (Nat.floor A) := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjk, hlt⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjk).1, Nat.le_floor hlt.le⟩
      calc (S1.card : ℝ) ≤ ((Finset.Icc 1 (Nat.floor A)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = (Nat.floor A : ℝ) := by simp
        _ ≤ A := Nat.floor_le hA_pos.le
    have heach : ∀ j ∈ S1, (B * u / (j : ℝ) ^ α) ^ j ≤ Real.exp (α * A) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      have hbase_pos : 0 < B * u / (j : ℝ) ^ α := by positivity
      rw [← Real.exp_log (pow_pos hbase_pos j), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have h1 : B * u / (j : ℝ) ^ α ≤ (A / (j : ℝ)) ^ α := by
        rw [Real.div_rpow hA_pos.le hjpos.le]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hjpos α).le
        dsimp only [A]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hαpos.ne', Real.rpow_one]
        linarith [mul_pos hBpos hupos]
      have hlog : Real.log (B * u / (j : ℝ) ^ α) ≤ α * Real.log (A / (j : ℝ)) := by
        calc Real.log (B * u / (j : ℝ) ^ α)
            ≤ Real.log ((A / (j : ℝ)) ^ α) := Real.log_le_log hbase_pos h1
          _ = α * Real.log (A / (j : ℝ)) := Real.log_rpow (div_pos hA_pos hjpos) α
      have hml := mul_log_div_le_div_exp hjpos hA_pos
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have hdiv : A / Real.exp 1 ≤ A := div_le_self hA_pos.le he1
      calc (j : ℝ) * Real.log (B * u / (j : ℝ) ^ α)
          ≤ (j : ℝ) * (α * Real.log (A / (j : ℝ))) := mul_le_mul_of_nonneg_left hlog hjpos.le
        _ = α * ((j : ℝ) * Real.log (A / (j : ℝ))) := by ring
        _ ≤ α * (A / Real.exp 1) := mul_le_mul_of_nonneg_left hml hαpos.le
        _ ≤ α * A := mul_le_mul_of_nonneg_left hdiv hαpos.le
    calc (∑ j ∈ S1, (B * u / (j : ℝ) ^ α) ^ j)
        ≤ ∑ _j ∈ S1, Real.exp (α * A) := Finset.sum_le_sum heach
      _ = (S1.card : ℝ) * Real.exp (α * A) := by simp
      _ ≤ A * Real.exp (α * A) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have htot : 1 + ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j ≤
      Real.exp ((12 * B ^ 2 + 2) * u ^ (1 / α)) := by
    have h1 : 1 + ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j ≤
        2 + A * Real.exp (α * A) := by linarith
    have hA_exp : A ≤ Real.exp A := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp A)
    have h2 : 2 + A * Real.exp (α * A) ≤ Real.exp (2 + (1 + α) * A) := by
      have hterm1 : (2 : ℝ) ≤ Real.exp 2 / 2 * 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      have h2_le : 2 + A * Real.exp (α * A) ≤ 2 * Real.exp ((1 + α) * A) + Real.exp ((1 + α) * A) := by
        have hA_le_e : A * Real.exp (α * A) ≤ Real.exp ((1 + α) * A) := by
          rw [add_mul, one_mul, Real.exp_add]
          exact mul_le_mul_of_nonneg_right hA_exp (Real.exp_pos _).le
        have h1_le : (1 : ℝ) ≤ Real.exp ((1 + α) * A) :=
          Real.one_le_exp (by positivity)
        linarith
      have h3_le : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      calc 2 + A * Real.exp (α * A)
          ≤ 3 * Real.exp ((1 + α) * A) := by linarith
        _ ≤ Real.exp 2 * Real.exp ((1 + α) * A) :=
            mul_le_mul_of_nonneg_right h3_le (Real.exp_pos _).le
        _ = Real.exp (2 + (1 + α) * A) := (Real.exp_add _ _).symm
    have hu_ge1 : 1 ≤ u ^ (1 / α) := Real.one_le_rpow hu (by positivity)
    have hexp_le : 2 + (1 + α) * A ≤ (12 * B ^ 2 + 2) * u ^ (1 / α) := by
      have h1a : 1 + α ≤ 3 := by linarith
      have hprod : (1 + α) * A ≤ 3 * (4 * B ^ 2 * u ^ (1 / α)) :=
        mul_le_mul h1a hA_le hA_pos.le (by norm_num)
      linarith
    exact (h1.trans h2).trans (Real.exp_le_exp.mpr hexp_le)
  have hlhs_pos : 0 < 1 + ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j := by
    have : 0 ≤ ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  calc Real.log (1 + ∑ j ∈ Finset.Icc 1 k, (B * u / (j : ℝ) ^ α) ^ j)
      ≤ Real.log (Real.exp ((12 * B ^ 2 + 2) * u ^ (1 / α))) := Real.log_le_log hlhs_pos htot
    _ = (12 * B ^ 2 + 2) * u ^ (1 / α) := Real.log_exp _

/-- Regime 2 (`k ≥ 1`, `R ≥ 1`, `u = k^α * R`, `α ≤ 3/2`, `1 ≤ B`):
`Real.log (1 + ∑_{j=1}^k (B * (k^α * R) / j^α)^j) ≤ k * Real.log R + (Real.log B + 3) * k`. -/
theorem log_envSum_large {B : ℝ} (hB : 1 ≤ B) {α R : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ (3 : ℝ) / 2)
    (hR : 1 ≤ R) {k : ℕ} (hk : 1 ≤ k) :
    Real.log (1 + ∑ j ∈ Finset.Icc 1 k, (B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) ^ j) ≤
      (k : ℝ) * Real.log R + (Real.log B + 3) * (k : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hRpos : 0 < R := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      (B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) ^ j ≤
        R ^ k * Real.exp ((Real.log B + 2) * (k : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
    have hbase : 0 < B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α := by positivity
    rw [← Real.exp_log (pow_pos hbase j), Real.log_pow,
      ← Real.exp_log (pow_pos hRpos k), Real.log_pow, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog_eq : Real.log (B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) =
        Real.log B + α * Real.log ((k : ℝ) / (j : ℝ)) + Real.log R := by
      have hrp : ((k : ℝ) / (j : ℝ)) ^ α = (k : ℝ) ^ α / (j : ℝ) ^ α :=
        Real.div_rpow hkpos.le hjpos.le α
      rw [show B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α =
          B * (((k : ℝ) / (j : ℝ)) ^ α) * R by rw [hrp]; ring,
        Real.log_mul (by positivity) hRpos.ne',
        Real.log_mul hBpos.ne' (by positivity),
        Real.log_rpow (div_pos hkpos hjpos)]
    rw [hlog_eq]
    have hml := mul_log_div_le_div_exp hjpos hkpos
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have hk_div : (k : ℝ) / Real.exp 1 ≤ (k : ℝ) := div_le_self hkpos.le he1
    have hjk_r : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR
    have h1 : (j : ℝ) * Real.log B ≤ (k : ℝ) * Real.log B :=
      mul_le_mul_of_nonneg_right hjk_r hlogB_nn
    have h2 : (j : ℝ) * (α * Real.log ((k : ℝ) / (j : ℝ))) ≤ 2 * (k : ℝ) := by
      have : (j : ℝ) * (α * Real.log ((k : ℝ) / (j : ℝ))) =
          α * ((j : ℝ) * Real.log ((k : ℝ) / (j : ℝ))) := by ring
      rw [this]
      calc α * ((j : ℝ) * Real.log ((k : ℝ) / (j : ℝ)))
          ≤ α * ((k : ℝ) / Real.exp 1) := mul_le_mul_of_nonneg_left hml hα0
        _ ≤ α * (k : ℝ) := mul_le_mul_of_nonneg_left hk_div hα0
        _ ≤ 2 * (k : ℝ) := by nlinarith
    have h3 : (j : ℝ) * Real.log R ≤ (k : ℝ) * Real.log R :=
      mul_le_mul_of_nonneg_right hjk_r hlogR_nn
    linarith
  have hsum : (∑ j ∈ Finset.Icc 1 k, (B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) ^ j) ≤
      (k : ℝ) * (R ^ k * Real.exp ((Real.log B + 2) * (k : ℝ))) := by
    calc (∑ j ∈ Finset.Icc 1 k, (B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) ^ j)
        ≤ ∑ _j ∈ Finset.Icc 1 k, R ^ k * Real.exp ((Real.log B + 2) * (k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 k).card : ℝ) * (R ^ k * Real.exp ((Real.log B + 2) * (k : ℝ))) := by simp
      _ = (k : ℝ) * (R ^ k * Real.exp ((Real.log B + 2) * (k : ℝ))) := by simp
  have h1_le : (1 : ℝ) ≤ R ^ k * Real.exp ((Real.log B + 2) * (k : ℝ)) := by
    have hRk : 1 ≤ R ^ k := one_le_pow₀ hR
    have hexp : 1 ≤ Real.exp ((Real.log B + 2) * (k : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by linarith [Real.log_nonneg hB]) hkpos.le)
    nlinarith
  have hk1_exp : (k : ℝ) + 1 ≤ Real.exp (k : ℝ) := by
    have := Real.add_one_le_exp (k : ℝ); linarith
  have htot : 1 + ∑ j ∈ Finset.Icc 1 k, (B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) ^ j ≤
      Real.exp ((k : ℝ) * Real.log R + (Real.log B + 3) * (k : ℝ)) := by
    calc 1 + ∑ j ∈ Finset.Icc 1 k, (B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) ^ j
        ≤ ((k : ℝ) + 1) * (R ^ k * Real.exp ((Real.log B + 2) * (k : ℝ))) := by linarith
      _ ≤ Real.exp (k : ℝ) * (R ^ k * Real.exp ((Real.log B + 2) * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hk1_exp (by positivity)
      _ = Real.exp ((k : ℝ) * Real.log R + (Real.log B + 3) * (k : ℝ)) := by
          rw [← Real.exp_log (pow_pos hRpos k), Real.log_pow, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
  have hlhs_pos : 0 < 1 + ∑ j ∈ Finset.Icc 1 k, (B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) ^ j := by
    have : 0 ≤ ∑ j ∈ Finset.Icc 1 k, (B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) ^ j :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  calc Real.log (1 + ∑ j ∈ Finset.Icc 1 k, (B * ((k : ℝ) ^ α * R) / (j : ℝ) ^ α) ^ j)
      ≤ Real.log (Real.exp ((k : ℝ) * Real.log R + (Real.log B + 3) * (k : ℝ))) :=
        Real.log_le_log hlhs_pos htot
    _ = (k : ℝ) * Real.log R + (Real.log B + 3) * (k : ℝ) := Real.log_exp _

end ProjectionLoss.SubspaceRank

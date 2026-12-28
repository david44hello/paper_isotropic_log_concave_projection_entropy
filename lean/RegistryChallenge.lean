-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

/-!
# Rotated Cubes Attain Sharp Rates for Entropy Deficit Loss Under Projection and Entropy Gain Under Subgaussian Noise

Standalone comparison target (`RegistryChallenge`) for version 1 of the paper.
The 12 targets include both the projection and the noise sharpness examples, the
all-budget Wasserstein order and joint witnesses for both displacement constraints.
Propositions 5.3 and 8.2 require no external mathematical inputs. The remaining ten
theorems use `PublishedInputs`. The proofs with identical names and eight further
results live in `ProjectionLoss.Paper.Statements`, re-exported by `RegistrySolution`.
-/

@[expose] public section
noncomputable section

/-! ## Measure-theoretic relative differential entropy (Tau Ceti / formal-papers conventions) -/

namespace TauCeti

open _root_.MeasureTheory Set Filter
open scoped ENNReal Topology

def recessionConstant (U : ℝ → ℝ) : EReal :=
  limsup (fun s : ℝ ↦ ((U s / s : ℝ) : EReal)) atTop

def internalEnergy {X : Type*} [MeasurableSpace X] (U : ℝ → ℝ) (m μ : Measure X) : EReal :=
  if ∫⁻ x, ENNReal.ofReal (U (μ.rnDeriv m x).toReal) ∂m
      + (recessionConstant U).toENNReal * μ.singularPart m univ = ∞ then ⊤
  else ((∫⁻ x, ENNReal.ofReal (U (μ.rnDeriv m x).toReal) ∂m
      + (recessionConstant U).toENNReal * μ.singularPart m univ : ℝ≥0∞) : EReal)
    - ((∫⁻ x, ENNReal.ofReal (-U (μ.rnDeriv m x).toReal) ∂m
      + (-recessionConstant U).toENNReal * μ.singularPart m univ : ℝ≥0∞) : EReal)

def boltzmannEntropy {X : Type*} [MeasurableSpace X] (m μ : Measure X) : EReal :=
  internalEnergy (fun r ↦ r * Real.log r) m μ

end TauCeti

namespace InformationTheory

open _root_.MeasureTheory

def relDiffEntropy {X : Type*} [MeasurableSpace X] (m μ : Measure X) : EReal :=
  -TauCeti.boltzmannEntropy m μ

end InformationTheory

/-! ## Log-concave entropy, moments, and noise definitions -/

namespace LogConcaveEntropy278

open MeasureTheory Set
open scoped ENNReal

namespace Affine

abbrev Vec (n : ℕ) := Fin n → ℝ

def mean {n : ℕ} (f : Vec n → ℝ) : Vec n := fun i => ∫ x, x i * f x

def cov {n : ℕ} (f : Vec n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, (x - mean f) i * (x - mean f) j * f x

end Affine

open LogConcaveEntropy278.Affine

def entropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  -(∫ x, f x * Real.log (f x) ∂μ)

def densityMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : Measure X :=
  μ.withDensity fun x => ENNReal.ofReal (f x)

def gaussianEntropy (n : ℕ) : ℝ := n / 2 * Real.log (2 * Real.pi * Real.exp 1)

def deficit (n : ℕ) (h : ℝ) : ℝ := gaussianEntropy n - h

def uniform {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : Set X) : X → ℝ :=
  K.indicator (fun _ => (μ.real K)⁻¹)

def noiseJoint {n : ℕ} (f : Vec n → ℝ) (z : Vec n × Vec n) : ℝ := f (z.2 - z.1)

def noiseOutput {n : ℕ} (μ : Measure (Vec n)) (f : Vec n → ℝ) (y : Vec n) : ℝ :=
  ∫ w, noiseJoint f (w, y) ∂μ

def jointMean {n m : ℕ} (p : Vec n × Vec m → ℝ) : Fin n ⊕ Fin m → ℝ :=
  fun i => ∫ z, Sum.elim z.1 z.2 i * p z ∂volume.prod volume

def jointCov {n m : ℕ} (p : Vec n × Vec m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.of fun i j => ∫ z, (Sum.elim z.1 z.2 - jointMean p) i *
    (Sum.elim z.1 z.2 - jointMean p) j * p z ∂volume.prod volume

def split (n k : ℕ) : Vec (n + k) ≃ᵐ Vec n × Vec k :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + k) => ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => ℝ))

end LogConcaveEntropy278

/-! ## Core definitions (`ProjectionLoss`) -/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

instance (priority := high) instAtLeastTwo2 : Nat.AtLeastTwo 2 := inferInstance
instance (priority := high) instAtLeastTwo3 : Nat.AtLeastTwo 3 := inferInstance
instance (priority := high) instAtLeastTwo4 : Nat.AtLeastTwo 4 := inferInstance
instance (priority := high) instAtLeastTwo8 : Nat.AtLeastTwo 8 := inferInstance
instance (priority := high) instAtLeastTwo93 : Nat.AtLeastTwo 93 := inferInstance

abbrev Vec (n : ℕ) := LogConcaveEntropy278.Affine.Vec n

def dot {n : ℕ} (x y : Vec n) : ℝ := ∑ i, x i * y i

def euclidNormSq {n : ℕ} (x : Vec n) : ℝ := ∑ i, x i ^ 2

def euclidNorm {n : ℕ} (x : Vec n) : ℝ := Real.sqrt (euclidNormSq x)

def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : ℝ :=
  dot x (A.mulVec x)

def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

def IsOrthogonalMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q.transpose * Q = 1

def IsOrthProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  P.transpose = P ∧ P * P = P ∧ P.trace = (k : ℝ)

def InRange {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : Prop :=
  P.mulVec x = x

def fromEuclid {n : ℕ} : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Vec n :=
  WithLp.linearEquiv 2 ℝ (Vec n)

def IsConvexBody {n : ℕ} (K : Set (Vec n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

def tiltedExt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Vec n) (Z : ℝ) (x : Vec n) : ℝ :=
  Z⁻¹ * Real.exp (-(quadForm P x) / 2 - dot b x)

structure IsTiltedBodyDensity {n : ℕ} (K : Set (Vec n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (b : Vec n) (Z : ℝ) (ρ : Vec n → ℝ) : Prop where
  body : IsConvexBody K
  psd : P.PosSemidef
  posZ : 0 < Z
  onBody : ∀ x ∈ K, ρ x = tiltedExt P b Z x
  offBody : ∀ x ∉ K, ρ x = 0
  mass : (∫ x, ρ x) = 1

structure LogConcaveDensity {n : ℕ} (f : Vec n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1
  upper : UpperSemicontinuous f
  concave : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))

structure IsotropicLogConcave {n : ℕ} (f : Vec n → ℝ) : Prop where
  logLaw : LogConcaveDensity f
  centered : LogConcaveEntropy278.Affine.mean f = 0
  normalized : LogConcaveEntropy278.Affine.cov f = 1

def IsEvenDensity {n : ℕ} (f : Vec n → ℝ) : Prop :=
  ∀ x, f (-x) = f x

def diffEntropy {n : ℕ} (f : Vec n → ℝ) : ℝ :=
  LogConcaveEntropy278.entropy volume f

def gaussDeficit {n : ℕ} (f : Vec n → ℝ) : ℝ :=
  LogConcaveEntropy278.deficit n (diffEntropy f)

def extEntropy {n : ℕ} (ν : Measure (Vec n)) : EReal :=
  InformationTheory.relDiffEntropy volume ν

def isoCube (n : ℕ) : Set (Vec n) :=
  Set.pi Set.univ (fun _ => Set.Icc (-Real.sqrt 3) (Real.sqrt 3))

def isoCubeDensity (n : ℕ) : Vec n → ℝ :=
  open Classical in
  fun x => if x ∈ isoCube n then (2 * Real.sqrt 3)⁻¹ ^ n else 0

def rotateDensity {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (f : Vec n → ℝ) : Vec n → ℝ :=
  fun y => f (Q.transpose.mulVec y)

def coordSplit (d k : ℕ) : Vec (d + k) → Vec d × Vec k :=
  LogConcaveEntropy278.split d k

def coordJoin {d k : ℕ} (y : Vec d) (z : Vec k) : Vec (d + k) :=
  Fin.append y z

def shadowProfile {d k : ℕ} (f : Vec d × Vec k → ℝ) (y : Vec d) : ℝ :=
  ⨆ z : Vec k, f (y, z)

def shadowIntegral {d k : ℕ} (f : Vec d × Vec k → ℝ) : ℝ :=
  ∫ y : Vec d, shadowProfile f y

def marginalFst {d k : ℕ} (f : Vec d × Vec k → ℝ) (y : Vec d) : ℝ :=
  ∫ z : Vec k, f (y, z)

def fiberSlice {d k : ℕ} (K : Set (Vec d × Vec k)) (y : Vec d) : Set (Vec k) :=
  {z | (y, z) ∈ K}

def baseProj {d k : ℕ} (K : Set (Vec d × Vec k)) : Set (Vec d) :=
  Prod.fst '' K

def fiberVol {d k : ℕ} (K : Set (Vec d × Vec k)) (y : Vec d) : ℝ :=
  volume.real (fiberSlice K y)

structure IsBaseTilt {d : ℕ} (B : Set (Vec d)) (b : Vec d) (Z_B : ℝ) (pB : Vec d → ℝ) : Prop where
  posZ : 0 < Z_B
  onBase : ∀ y ∈ B, pB y = Z_B⁻¹ * Real.exp (-dot b y)
  offBase : ∀ y ∉ B, pB y = 0
  mass : (∫ y, pB y) = 1

def fiberMoment {d k : ℕ} (K : Set (Vec d × Vec k)) (pB : Vec d → ℝ) (j : ℕ) : ℝ :=
  ∫ y : Vec d, (fiberVol K y) ^ j * pB y

def fiberJointDensity {d k : ℕ} (K : Set (Vec d × Vec k)) (pB : Vec d → ℝ) (M1 : ℝ)
    (x : Vec d × Vec k) : ℝ :=
  open Classical in
  if x ∈ K then M1⁻¹ * pB x.1 else 0

def schurResidualCov {d k : ℕ} (p : Vec d × Vec k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  let C := LogConcaveEntropy278.jointCov p
  let C_YY : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => C (.inl i) (.inl j)
  let C_YZ : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i j => C (.inl i) (.inr j)
  let C_ZY : Matrix (Fin k) (Fin d) ℝ := Matrix.of fun i j => C (.inr i) (.inl j)
  let C_ZZ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => C (.inr i) (.inr j)
  C_ZZ - C_ZY * C_YY⁻¹ * C_YZ

def envelopeQ {n : ℕ} (f : Vec n → ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ) (y : Vec n) : ℝ :=
  ⨆ x : Vec n, f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)

structure IsSubgaussianNoise {n : ℕ} (μ : Measure (Vec n))
    (Γ : Matrix (Fin n) (Fin n) ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  psd : Γ.PosSemidef
  mgfInt : ∀ u : Vec n, Integrable (fun w => Real.exp (dot u w)) μ
  mgfBound : ∀ u : Vec n, Real.log (∫ w, Real.exp (dot u w) ∂μ) ≤ quadForm Γ u / 2

def convolveNoise {n : ℕ} (μ : Measure (Vec n)) (f : Vec n → ℝ) : Vec n → ℝ :=
  LogConcaveEntropy278.noiseOutput μ f

def gaussLaw {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) : Measure (Vec n) :=
  (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Γ).map fromEuclid

def subspaceFisher {n : ℕ} (P_F : Matrix (Fin n) (Fin n) ℝ) (g : Vec n → ℝ) : ℝ :=
  ∫ y : Vec n,
    euclidNormSq (fun i : Fin n =>
      deriv (fun s : ℝ => Real.log (g (y + s • P_F.mulVec (Pi.single i 1)))) 0) * g y

def IsNoiseSpecParam {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (hΓ : Γ.PosSemidef)
    (s L : ℝ) : Prop :=
  if Γ = 0 then s = 0 ∧ L = 0
  else
    0 < s ∧
    s = ∑ i : Fin n,
          ((n : ℝ) * hΓ.isHermitian.eigenvalues i / s) /
          (1 + (n : ℝ) * hΓ.isHermitian.eigenvalues i / s) ∧
    L = (1 / 2 : ℝ) * ∑ i : Fin n,
          Real.log (1 + (n : ℝ) * hΓ.isHermitian.eigenvalues i / s)

def phiModulus (p : ℝ≥0∞) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then
    if p = ∞ then t else t ^ ((1 : ℝ) / (1 + 1 / p.toReal))
  else
    t ^ ((2 : ℝ) / 3)

structure IsCoupling {n : ℕ} (π : Measure (Vec n × Vec n))
    (f : Vec n → ℝ) (ν_Y : Measure (Vec n)) : Prop where
  prob : IsProbabilityMeasure π
  fst : π.map Prod.fst = LogConcaveEntropy278.densityMeasure volume f
  snd : π.map Prod.snd = ν_Y

structure HasDensityFiniteFirstMoment {n : ℕ} (ν_Y : Measure (Vec n)) : Prop where
  prob : IsProbabilityMeasure ν_Y
  ac : ν_Y ≪ volume
  firstMoment : Integrable (fun y => euclidNorm y) ν_Y

structure IsotropicTarget {n : ℕ} (ν_Y : Measure (Vec n)) : Prop where
  prob : IsProbabilityMeasure ν_Y
  ac : ν_Y ≪ volume
  secondMoment : Integrable (fun y => euclidNormSq y) ν_Y
  centered : ∀ i : Fin n, (∫ y, y i ∂ν_Y) = 0
  covId : ∀ i j : Fin n, (∫ y, y i * y j ∂ν_Y) = (1 : Matrix (Fin n) (Fin n) ℝ) i j

structure IsCondMean {n : ℕ} (π : Measure (Vec n × Vec n)) (μ_X : Vec n → Vec n) : Prop where
  measurable : Measurable μ_X
  integrable : Integrable (fun z : Vec n × Vec n => euclidNorm (μ_X z.2)) π
  condEq : ∀ (i : Fin n) (A : Set (Vec n)), MeasurableSet A →
    (∫ z in Prod.snd ⁻¹' A, z.1 i ∂π) = ∫ z in Prod.snd ⁻¹' A, μ_X z.2 i ∂π

def lpDispNorm {n : ℕ} (p : ℝ≥0∞) (π : Measure (Vec n × Vec n))
    (δ : Vec n × Vec n → Vec n) : ℝ≥0∞ :=
  eLpNorm (fun z => euclidNorm (δ z)) p π

def wassersteinDist {n : ℕ} (p : ℝ≥0∞) (f g : Vec n → ℝ) : ℝ≥0∞ :=
  ⨅ (π : Measure (Vec n × Vec n))
    (_ : IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g)),
    lpDispNorm p π (fun z => z.2 - z.1)

def dispSecondMoment {n : ℕ} (π : Measure (Vec n × Vec n))
    (δ : Vec n × Vec n → Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ z, δ z i * δ z j ∂π

def IsDispSpecParam {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (s L : ℝ) : Prop :=
  if S = 0 then s = 0 ∧ L = 0
  else
    0 < s ∧
    s = ∑ i : Fin n, min 1 (Real.sqrt ((n : ℝ) * hS.isHermitian.eigenvalues i / s)) ∧
    L = (1 / 2 : ℝ) * ∑ i : Fin n,
          Real.log (1 + (n : ℝ) * hS.isHermitian.eigenvalues i / s)

def IsDispSpecParamTrunc {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (s L : ℝ) : Prop :=
  if S = 0 then s = 0 ∧ L = 0
  else
    0 < s ∧
    s = ∑ i : Fin n,
          min 1 (Real.sqrt ((n : ℝ) * min (hS.isHermitian.eigenvalues i) 1 / s)) ∧
    L = (1 / 2 : ℝ) * ∑ i : Fin n,
          Real.log (1 + (n : ℝ) * min (hS.isHermitian.eigenvalues i) 1 / s)

def LoewnerLE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (B - A).PosSemidef

/-! ## Explicit published and classical inputs (`PublishedInputs`) -/

/-- Liu, Sun & Xiong (2026), `arXiv:2610.10152v2`, §3.2, `(3.14)–(3.20)`. -/
def LiuSunXiongInput : Prop :=
  ∀ (n m q : ℕ), 2 ≤ n → 0 < m → Even q → 2 * n + 20 ≤ q →
    ∀ (u : Fin m → Vec n),
      (∀ i, euclidNorm (u i) = 1) →
      (∀ x : Vec n, x ≠ 0 → ∃ i, 0 < dot (u i) x) →
      ConcaveOn ℝ (Set.univ : Set (Vec m)) fun g =>
        ⨅ ξ : Vec n, Real.log (∫ x : Vec n,
          Real.exp (-(euclidNormSq x) / 2 - dot ξ x -
            ∑ i : Fin m, (max 0 (Real.exp (-g i) * dot (u i) x)) ^ q))

/-- Klartag & Lehec (2024), `arXiv:2412.15044`, `(3), (6)` with Klartag (2006), Lemma 2.7. -/
def KlartagLehecInput : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (m : ℕ), 0 < m → ∀ (g : Vec m → ℝ), LogConcaveDensity g →
      Real.exp (-diffEntropy g) * Real.sqrt (LogConcaveEntropy278.Affine.cov g).det ≤ C₁ ^ m

/-- Letwin (2026), `arXiv:2607.24164`, Theorem 1.2. -/
def LetwinInput : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (g : Vec n → ℝ), IsotropicLogConcave g →
    ∀ (B : Matrix (Fin n) (Fin n) ℝ), B.transpose = B →
      let q : Vec n → ℝ := fun x => quadForm B x
      let mq : ℝ := ∫ x, q x * g x
      (∫ x, (q x - mq) ^ 2 * g x) ≤ 8 * frobNormSq B

/-- Classical convex body boundary geometry (`(n-1)`-dimensional Hausdorff surface measure `dS`
and a.e. unique outer supporting unit normal `ν`; counting measure on endpoints for `n = 1`):
a.e. normal uniqueness and Gauss map (Böröczky, Lutwak, Yang & Zhang 2012, *Adv. Math.* 231,
§2, p. 4; Schneider, *Convex Bodies*, 2nd ed., 2014, §2.2 & §4.2), Lipschitz boundary and
`C¹` Gauss–Green divergence theorem (`divTheorem`: Evans & Gariepy 2015, §5.8), and
radial-shell coarea (`radialShell`: deduced from the rectifiable area formula, Federer 1969,
§3.2.20, via `(x, r) ↦ r x` with Jacobian `r^{n-1} (ν(x)·x)` and monotone convergence;
ordinary FTC/substitution in `n = 1`). -/
structure ConvexBoundaryData {n : ℕ} (K : Set (Vec n)) where
  dS : Measure (Vec n)
  ν : Vec n → Vec n
  isFinite : IsFiniteMeasure dS
  measNu : Measurable ν
  supportFrontier : dS (frontier K)ᶜ = 0
  aeUnit : ∀ᵐ x ∂dS, euclidNorm (ν x) = 1
  aeSupporting : ∀ᵐ x ∂dS, ∀ y ∈ K, dot (ν x) y ≤ dot (ν x) x
  aeRegular : ∀ᵐ x ∂dS, ∀ u : Vec n, euclidNorm u = 1 →
    (∀ y ∈ K, dot u y ≤ dot u x) → u = ν x
  divTheorem : ∀ (W : Set (Vec n)) (F : Vec n → Vec n),
    IsOpen W → K ⊆ W → ContDiffOn ℝ 1 F W →
    (∫ x, dot (ν x) (F x) ∂dS) =
      ∫ x in K, ∑ i : Fin n, fderiv ℝ (fun z => F z i) x (Pi.single i 1)
  radialShell : (0 : Vec n) ∈ interior K →
    ∀ (ρ : Vec n → ℝ), Continuous ρ → (∀ x, 0 ≤ ρ x) →
    ∀ (r₀ : Vec n → ℝ), Measurable r₀ → (∀ x, 0 ≤ r₀ x ∧ r₀ x ≤ 1) →
    ∀ (S : Set (Vec n)), MeasurableSet S → S ⊆ K →
    (∀ x ∈ frontier K, ∀ r : ℝ, r₀ x < r → r ≤ 1 → r • x ∈ S) →
    (∫ x, dot (ν x) x * (∫ r in Set.Ioc (r₀ x) 1, ρ (r • x) * r ^ (n - 1)) ∂dS) ≤
      ∫ x in S, ρ x

/-- Classical assignment of convex boundary data and general affine surface pushforward
(`affineSurfaceIntegral`: deduced from the rectifiable area formula, Federer, *Geometric
Measure Theory*, 1969, §3.2.20, via the tangential Jacobian `|det A| · ‖(Aᵀ)⁻¹ ν_{K'}(y)‖` of
`x = a + A y` and monotone convergence). -/
structure ConvexBoundaryGeometry : Type 1 where
  data : ∀ {n : ℕ}, 0 < n → ∀ {K : Set (Vec n)}, IsConvexBody K → ConvexBoundaryData K
  affineSurfaceIntegral : ∀ {n : ℕ} (hn : 0 < n) {K K' : Set (Vec n)}
    (hK : IsConvexBody K) (hK' : IsConvexBody K')
    (a : Vec n) (A : Matrix (Fin n) (Fin n) ℝ),
    A.det ≠ 0 → K' = {y | a + A.mulVec y ∈ K} →
    let B := data hn hK
    let B' := data hn hK'
    ∀ (φ : Vec n → ℝ≥0∞), Measurable φ →
      (∫⁻ x, φ x ∂B.dS) =
        ∫⁻ y, φ (a + A.mulVec y) *
          ENNReal.ofReal (|A.det| * euclidNorm ((A.transpose)⁻¹.mulVec (B'.ν y))) ∂B'.dS

abbrev EldanState (n : ℕ) :=
  Vec n × (Fin n → Fin n → ℝ) × Vec n ×
    (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × ℝ

def stopTime {Ω : Type} (t : ℝ) (τ : Ω → ℝ≥0∞) (ω : Ω) : ℝ :=
  if τ ω ≤ ENNReal.ofReal t then (τ ω).toReal else t

/-- A family of localization states `(θ_t, H_t, Z_t, f_t, m_t, A_t, L_t, S_t)` measurable on
their pre-explosion domain, with times `τ_k` and `σ_b` satisfying the displayed exit and
hitting inequalities, tilt/moment identities, and stopped `C²` Itô expectation identities
(`ito_formula`) supplied by a local stochastic localization solution (drift/diffusion
coefficients as in equations `(3.3)–(3.4)` of this paper: Eldan 2013, `arXiv:1203.0893`, §2 &
Lemma 2.1 (13) covering fixed `x ∈ K` including boundary points; Song & Zhang 2026,
`arXiv:2610.01447v3`, Def. 4.6, Lemmas 4.7–4.8, proof of Lemma 4.12 p. 29 for inverse-covariance
coefficients in whitened coordinates, and App. A.1 for compact support; Karatzas & Shreve 1991,
Thm. 3.3.6; Revuz & Yor 1999, Thm. IV.3.3). Lean takes these measurable-state and
stopped-expectation consequences directly without demanding a pathwise SDE, Brownian motion,
or filtration. -/
structure EldanLocalizationSystem {n : ℕ} (K : Set (Vec n))
    (P : Matrix (Fin n) (Fin n) ℝ) (b : Vec n) (Z : ℝ) (ρ : Vec n → ℝ) where
  Ω : Type
  instMeas : MeasurableSpace Ω
  prob : Measure Ω
  isProb : IsProbabilityMeasure prob
  τ_k : ℕ → Ω → ℝ≥0∞
  σ_b : ℝ → Ω → ℝ≥0∞
  meas_τ_k : ∀ k, Measurable (τ_k k)
  meas_σ_b : ∀ b_lvl, Measurable (σ_b b_lvl)
  τ_k_mono : ∀ k ω, τ_k k ω ≤ τ_k (k + 1) ω
  τ_k_lt_exp : ∀ k ω, τ_k k ω < ∞ → τ_k k ω < ⨆ j, τ_k j ω
  θ_t : ℝ → Ω → Vec n
  H_t : ℝ → Ω → Matrix (Fin n) (Fin n) ℝ
  Z_t : ℝ → Ω → ℝ
  f_t : ℝ → Ω → Vec n → ℝ
  m_t : ℝ → Ω → Vec n
  A_t : ℝ → Ω → Matrix (Fin n) (Fin n) ℝ
  L_t : ℝ → Ω → Matrix (Fin n) (Fin n) ℝ
  S_t : ℝ → Ω → Fin n → Matrix (Fin n) (Fin n) ℝ
  θ_zero : ∀ ω, θ_t 0 ω = 0
  H_zero : ∀ ω, H_t 0 ω = 0
  f_zero : ∀ ω x, f_t 0 ω x = 1
  m_zero : ∀ ω, m_t 0 ω = 0
  A_zero : ∀ ω, A_t 0 ω = 1
  L_zero : ∀ ω, L_t 0 ω = 1
  H_psd : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω → (H_t t ω).PosSemidef
  A_posDef : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω → (A_t t ω).PosDef
  L_eq_inv : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω → L_t t ω = (A_t t ω)⁻¹
  tiltedDensity : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω →
    IsTiltedBodyDensity K (P + H_t t ω) (b - θ_t t ω) (Z_t t ω)
      (fun x => f_t t ω x * ρ x)
  tiltedExt_eq : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω → ∀ x ∈ K,
    tiltedExt (P + H_t t ω) (b - θ_t t ω) (Z_t t ω) x = f_t t ω x * tiltedExt P b Z x
  mean_eq : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω →
    LogConcaveEntropy278.Affine.mean (fun x => f_t t ω x * ρ x) = m_t t ω
  cov_eq : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω →
    LogConcaveEntropy278.Affine.cov (fun x => f_t t ω x * ρ x) = A_t t ω
  S_symm : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω →
    ∀ i, (S_t t ω i).transpose = S_t t ω i
  S_eq : ∀ t ≥ 0, ∀ ω, ENNReal.ofReal t < ⨆ j, τ_k j ω →
    ∀ i j k,
      S_t t ω i j k = ∫ x,
        ((CFC.sqrt (A_t t ω))⁻¹.mulVec (x - m_t t ω) i) *
        ((CFC.sqrt (A_t t ω))⁻¹.mulVec (x - m_t t ω) j) *
        ((CFC.sqrt (A_t t ω))⁻¹.mulVec (x - m_t t ω) k) *
        (f_t t ω x * ρ x)
  τ_k_exit : ∀ k, ∀ t ≥ 0, ∀ ω, τ_k k ω ≤ ENNReal.ofReal t →
    (k : ℝ) ^ 2 ≤
      euclidNormSq (θ_t (τ_k k ω).toReal ω) + frobNormSq (H_t (τ_k k ω).toReal ω)
  τ_k_bounded : ∀ k, ∃ B_k : ℝ, ∀ s ≥ 0, ∀ ω, ENNReal.ofReal s ≤ τ_k k ω →
    euclidNormSq (θ_t s ω) + frobNormSq (H_t s ω) ≤ (k : ℝ) ^ 2 ∧
    (L_t s ω).trace ≤ B_k ∧ (A_t s ω).trace ≤ B_k
  σ_b_le : ∀ b_lvl, (n : ℝ) < b_lvl → ∀ s ≥ 0, ∀ ω,
    ENNReal.ofReal s ≤ σ_b b_lvl ω → ENNReal.ofReal s < ⨆ j, τ_k j ω →
    (L_t s ω).trace ≤ b_lvl
  σ_b_hit : ∀ b_lvl, (n : ℝ) < b_lvl → ∀ t ≥ 0, ∀ ω,
    σ_b b_lvl ω ≤ ENNReal.ofReal t → σ_b b_lvl ω < ⨆ j, τ_k j ω →
    b_lvl ≤ (L_t (σ_b b_lvl ω).toReal ω).trace
  meas_θ : Measurable (fun p : ℝ × Ω => θ_t p.1 p.2)
  meas_H : Measurable (fun p : ℝ × Ω => H_t p.1 p.2)
  meas_f : ∀ t ≥ 0, Measurable (fun p : Ω × Vec n => f_t t p.1 p.2)
  meas_f_time : ∀ x ∈ K, Measurable (fun p : ℝ × Ω => f_t p.1 p.2 x)
  meas_m : Measurable (fun p : ℝ × Ω => m_t p.1 p.2)
  meas_A : Measurable (fun p : ℝ × Ω => A_t p.1 p.2)
  meas_L : Measurable (fun p : ℝ × Ω => L_t p.1 p.2)
  meas_S : Measurable (fun p : ℝ × Ω => S_t p.1 p.2)
  ito_formula :
    ∀ (x : Vec n), x ∈ K →
    ∀ (τ : Ω → ℝ≥0∞),
      ((∃ k, τ = τ_k k) ∨ (∃ k b_lvl, (n : ℝ) < b_lvl ∧ τ = fun ω => min (τ_k k ω) (σ_b b_lvl ω))) →
    ∀ (Φ : EldanState n → ℝ)
      (DΦ : EldanState n → EldanState n →L[ℝ] ℝ)
      (D2Φ : EldanState n → EldanState n →L[ℝ] (EldanState n →L[ℝ] ℝ)),
      (∀ z, HasFDerivAt Φ (DΦ z) z) →
      (∀ z, HasFDerivAt DΦ (D2Φ z) z) →
      (∀ v w, Continuous (fun z => D2Φ z v w)) →
      ∀ t ≥ 0,
        let state : ℝ → Ω → EldanState n := fun s ω =>
          (θ_t s ω, H_t s ω, m_t s ω, A_t s ω, L_t s ω, f_t s ω x)
        let drift : ℝ → Ω → EldanState n := fun s ω =>
          let L := L_t s ω
          let A := A_t s ω
          let Lsq := CFC.sqrt L
          (L.mulVec (m_t s ω),
           L,
           0,
           -A,
           Lsq * ((1 : Matrix (Fin n) (Fin n) ℝ) + ∑ i : Fin n, S_t s ω i * S_t s ω i) * Lsq,
           0)
        let diff : ℝ → Ω → Fin n → EldanState n := fun s ω i =>
          let Lsq := CFC.sqrt (L_t s ω)
          let Asq := CFC.sqrt (A_t s ω)
          (Lsq.mulVec (Pi.single i 1),
           0,
           Asq.mulVec (Pi.single i 1),
           Asq * S_t s ω i * Asq,
           -(Lsq * S_t s ω i * Lsq),
           f_t s ω x * (Lsq.mulVec (x - m_t s ω) i))
        let gen : ℝ → Ω → ℝ := fun s ω =>
          if ENNReal.ofReal s < τ ω then
            DΦ (state s ω) (drift s ω) +
              (1 / 2 : ℝ) * ∑ i : Fin n, D2Φ (state s ω) (diff s ω i) (diff s ω i)
          else 0
        Integrable (fun ω => Φ (state (stopTime t τ ω) ω)) prob ∧
        (∀ s ∈ Set.Icc 0 t, Integrable (fun ω => gen s ω) prob) ∧
        Integrable (fun s => ∫ ω, gen s ω ∂prob) (volume.restrict (Set.Ioc 0 t)) ∧
        (∫ ω, Φ (state (stopTime t τ ω) ω) ∂prob) =
          (∫ ω, Φ (state 0 ω) ∂prob) +
            ∫ s in Set.Ioc 0 t, (∫ ω, gen s ω ∂prob)

def StochasticLocalizationInput : Prop :=
  ∀ {n : ℕ}, 0 < n →
    ∀ {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ},
      IsTiltedBodyDensity K P b Z ρ →
      LogConcaveEntropy278.Affine.mean ρ = 0 →
      LogConcaveEntropy278.Affine.cov ρ = 1 →
      Nonempty (EldanLocalizationSystem K P b Z ρ)

structure PublishedInputs : Type 1 where
  lsx : LiuSunXiongInput
  kl : KlartagLehecInput
  letwin : LetwinInput
  boundary : ConvexBoundaryGeometry
  localization : StochasticLocalizationInput

/-! ## Compared main theorems (Version 1) -/

/-- **Theorem 3.1 (`th:linear`)**: Centered linear-field boundary estimate on a convex body
`K ⊂ ℝ^n` (`n ≥ 1`) with quadratic-linear tilted density `ρ`, given `PublishedInputs`. -/
theorem thm_3_1
    (inp : PublishedInputs)
    {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Vec n)} {P : Matrix (Fin n) (Fin n) ℝ} {b : Vec n} {Z : ℝ} {ρ : Vec n → ℝ}
    (hρ : IsTiltedBodyDensity K P b Z ρ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    let B := inp.boundary.data hn hρ.body
    let a := LogConcaveEntropy278.Affine.mean ρ
    let C := LogConcaveEntropy278.Affine.cov ρ
    (∫ x, (dot (B.ν x) (M.mulVec (x - a))) ^ 2 / dot (B.ν x) (x - a) *
        tiltedExt P b Z x ∂B.dS) ≤
      93 * frobNormSq ((CFC.sqrt C)⁻¹ * M * CFC.sqrt C) := by
  sorry

/-- **Theorem 4.1 (`th:pairs`)**: Residual covariance determinant bound from fiber volume moment
`M₁`, and projection-to-volume ratio `|B| / |K| ≤ (C √(n/k))^k` for an isotropic convex body
`K ⊂ ℝ^d × ℝ^k` (`k ≥ 1`), given `PublishedInputs`. -/
theorem thm_4_1 (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (d k : ℕ), 1 ≤ k →
        ∀ (K : Set (Vec d × Vec k)), IsConvexBody (coordSplit d k ⁻¹' K) →
        ∀ (b : Vec d) (Z_B : ℝ) (pB : Vec d → ℝ),
          IsBaseTilt (baseProj K) b Z_B pB →
          let M₁ := fiberMoment K pB 1
          let p := fiberJointDensity K pB M₁
          let Sig := schurResidualCov p
          (Sig.det) ^ ((1 : ℝ) / (2 * (k : ℝ))) ≤
            C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ)) * M₁ ^ ((1 : ℝ) / (k : ℝ))) ∧
      (∀ (d k : ℕ), 1 ≤ k →
        ∀ (K : Set (Vec d × Vec k)), IsConvexBody (coordSplit d k ⁻¹' K) →
        IsotropicLogConcave (LogConcaveEntropy278.uniform volume (coordSplit d k ⁻¹' K)) →
        volume.real (baseProj K) / volume.real (coordSplit d k ⁻¹' K) ≤
          (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k) := by
  sorry

/-- **Theorem 5.1 (`th:profile`, arbitrary orthogonal frame)**: Shadow integral bound
`∫_{ℝ^d} sup_{z ∈ ℝ^k} f(Qᵀ(y, z)) dy ≤ (C √(n/k))^k` for every isotropic log-concave density
`f` on `ℝ^(d+k)` (`k ≥ 1`) and every orthogonal rotation `Q`, given `PublishedInputs`. -/
theorem thm_5_1_rotated (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d k : ℕ), 1 ≤ k →
        ∀ (f : Vec (d + k) → ℝ), IsotropicLogConcave f →
        ∀ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q →
          shadowIntegral (fun z : Vec d × Vec k => rotateDensity Q f (coordJoin z.1 z.2)) ≤
            (C * Real.sqrt (((d + k : ℕ) : ℝ) / (k : ℝ))) ^ k := by
  sorry

/-- **Corollary 5.2 (`cor:loss`)**: Coordinate projection deleting the last `k ≥ 1` coordinates
decreases the Gaussian entropy deficit of an isotropic log-concave density on `ℝ^(d+k)` by at
most `(k/2) log((d+k)/k) + C k` (and is nonnegative), given `PublishedInputs`. -/
theorem cor_5_2 (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d k : ℕ), 1 ≤ k →
        ∀ (f : Vec d × Vec k → ℝ), IsotropicLogConcave (f ∘ coordSplit d k) →
          0 ≤ gaussDeficit (f ∘ coordSplit d k) - gaussDeficit (marginalFst f) ∧
          gaussDeficit (f ∘ coordSplit d k) - gaussDeficit (marginalFst f) ≤
            (k : ℝ) / 2 * Real.log (((d + k : ℕ) : ℝ) / (k : ℝ)) + C * (k : ℝ) := by
  sorry

/-- **Proposition 5.3 (`prop:cube`)**: Sharpness on rotated variance-one cubes.
For `n = k m` (`d = k(m - 1)`, `d + k = k m`), there is an orthogonal rotation deleting `k`
coordinates with `R = (√(m/12))^k` and `D(Y, Z) - D(Y) = (k/2) log m + O(k)`.
Uses ZERO external inputs (only Lean's three standard axioms). -/
theorem prop_5_3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k m : ℕ), 1 ≤ k → 1 ≤ m →
        let d := k * (m - 1)
        ∃ (Q : Matrix (Fin (d + k)) (Fin (d + k)) ℝ), IsOrthogonalMatrix Q ∧
          let f : Vec d × Vec k → ℝ :=
            fun z => rotateDensity Q (isoCubeDensity (d + k)) (coordJoin z.1 z.2)
          shadowIntegral f = (Real.sqrt ((m : ℝ) / 12)) ^ k ∧
          |(gaussDeficit (f ∘ coordSplit d k) - gaussDeficit (marginalFst f)) -
              (k : ℝ) / 2 * Real.log (m : ℝ)| ≤ C * (k : ℝ) := by
  sorry

/-- **Theorem 6.2 (`th:heat`)**. Given `PublishedInputs`, for isotropic log-concave
sources in dimension `n ≥ 1`, bound the gain from independent noise with log-MGF at most
`uᵀΓu/2` by (6.5) and the directional Fisher information after Gaussian convolution
with covariance `t P_F` (`k ≥ 1`, `t > 0`) by (6.6). -/
theorem thm_6_2 (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (μ : Measure (Vec n)) (Γ : Matrix (Fin n) (Fin n) ℝ),
          IsSubgaussianNoise μ Γ →
          0 ≤ diffEntropy (convolveNoise μ f) - diffEntropy f ∧
          diffEntropy (convolveNoise μ f) - diffEntropy f ≤
            C * Real.sqrt ((n : ℝ) * Γ.trace)) ∧
      (∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (t : ℝ), 0 < t →
          let g := convolveNoise (gaussLaw (t • P_F)) f
          t * subspaceFisher P_F g ≤ 2 * (diffEntropy g - diffEntropy f) ∧
          2 * (diffEntropy g - diffEntropy f) ≤
            C * Real.sqrt ((n : ℝ) * (k : ℝ) * t)) := by
  sorry

/-- **Theorem 7.1 (`th:spectrum`)**. Given `PublishedInputs`, take `n ≥ 1`, `Γ ⪰ 0` and
`(s,L)` solving (7.1) for Γ. Adding independent noise with log-MGF bounded by `uᵀΓu/2`
to an isotropic log-concave source increases entropy by at most `L + C s`. With Gaussian
noise `N(0,Γ)` a rotated variance-one cube gains at least `max {c L, L - C s}`. -/
theorem thm_7_1 (inp : PublishedInputs) :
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
  sorry

/-- **Theorem 8.1 (`th:modulus`)**: Uniform sharp modulus of continuity of differential entropy
in every Wasserstein distance `1 ≤ p ≤ ∞` (`(8.2)`, `(8.3)` with finite second moment of `ν_Y`,
and `(8.4)`), for both conditional and unconditioned displacements `δ = Y - E[X|Y]` and
`δ = Y - X`, given `PublishedInputs`. -/
theorem thm_8_1 (inp : PublishedInputs) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
        ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
        ∀ (p : ℝ≥0∞), 1 ≤ p →
          (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
            let δ : Vec n × Vec n → Vec n := fun z => z.2 - μ_X z.2
            lpDispNorm p π δ ≠ ∞ →
            extEntropy ν_Y ≤
              ((diffEntropy f + C * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal)) ∧
          (let δ : Vec n × Vec n → Vec n := fun z => z.2 - z.1;
            lpDispNorm p π δ ≠ ∞ →
            extEntropy ν_Y ≤
              ((diffEntropy f + C * phiModulus p ((n : ℝ) * (lpDispNorm p π δ).toReal) : ℝ) : EReal))) ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f : Vec n → ℝ), IsotropicLogConcave f →
        ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
          Integrable (fun y => euclidNormSq y) ν_Y →
        ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
          (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
            let Sig := dispSecondMoment π (fun z => z.2 - μ_X z.2)
            extEntropy ν_Y ≤
              ((diffEntropy f +
                C * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal)) ∧
          (let Sig := dispSecondMoment π (fun z => z.2 - z.1);
            extEntropy ν_Y ≤
              ((diffEntropy f +
                C * (n : ℝ) ^ ((1 : ℝ) / 3) * ((CFC.sqrt Sig).trace) ^ ((2 : ℝ) / 3) : ℝ) : EReal))) ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
        ∀ (p : ℝ≥0∞), 1 ≤ p →
          wassersteinDist p f g ≠ ∞ →
          |diffEntropy g - diffEntropy f| ≤
            C * phiModulus p ((n : ℝ) * (wassersteinDist p f g).toReal)) := by
  sorry

/-- **Proposition 8.2 (`prop:transport-sharp`)**: Simultaneous sharpness of the Wasserstein
entropy modulus across all `1 ≤ p ≤ ∞` using even isotropic log-concave laws (`n ≥ 1`,
`0 < a < a₀`). Uses zero external inputs (only Lean's three standard axioms). -/
theorem prop_8_2 :
    ∃ a₀ c C : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (a : ℝ), 0 < a → a < a₀ →
        ∃ (f g : Vec n → ℝ),
          IsotropicLogConcave f ∧ IsEvenDensity f ∧
          IsotropicLogConcave g ∧ IsEvenDensity g ∧
          c * (n : ℝ) * a ≤ diffEntropy g - diffEntropy f ∧
          ∀ (p : ℝ≥0∞), 1 ≤ p →
            wassersteinDist p f g ≠ ∞ ∧
            phiModulus p ((n : ℝ) * (wassersteinDist p f g).toReal) ≤ C * (n : ℝ) * a := by
  sorry

/-- **Theorem 9.1 (`th:disp`)**. Given `PublishedInputs`, an isotropic log-concave source
and `Σ ⪰ 0`, use (9.1) for general target densities with finite second moment, and its
truncation for isotropic log-concave targets. Each lower example meets the same matrix
budget for both displacements on one coupling. -/
theorem thm_9_1 (inp : PublishedInputs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosSemidef) (s L : ℝ),
          IsDispSpecParam Sig hSig s L →
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
              Integrable (fun y => euclidNormSq y) ν_Y →
            ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
              (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
                LoewnerLE (dispSecondMoment π (fun z => z.2 - μ_X z.2)) Sig →
                extEntropy ν_Y ≤ ((diffEntropy f + L + C * s : ℝ) : EReal)) ∧
              (LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig →
                extEntropy ν_Y ≤ ((diffEntropy f + L + C * s : ℝ) : EReal))) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ LogConcaveDensity g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            Integrable (fun z => euclidNormSq (z.2 - z.1)) π ∧
            LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig ∧
            (∃ M : Vec n → Vec n, IsCondMean π M ∧
              Integrable (fun z => euclidNormSq (z.2 - M z.2)) π ∧
              LoewnerLE (dispSecondMoment π (fun z => z.2 - M z.2)) Sig) ∧
            max (c * (s + L)) (L - C * s) ≤ diffEntropy g - diffEntropy f)) ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∀ (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosSemidef) (s L : ℝ),
          IsDispSpecParamTrunc Sig hSig s L →
          (∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
            ∀ (π : Measure (Vec n × Vec n)),
              IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) →
              (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
                LoewnerLE (dispSecondMoment π (fun z => z.2 - μ_X z.2)) Sig →
                diffEntropy g - diffEntropy f ≤ L + C * s) ∧
              (LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig →
                diffEntropy g - diffEntropy f ≤ L + C * s)) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ IsotropicLogConcave g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            Integrable (fun z => euclidNormSq (z.2 - z.1)) π ∧
            LoewnerLE (dispSecondMoment π (fun z => z.2 - z.1)) Sig ∧
            (∃ M : Vec n → Vec n, IsCondMean π M ∧
              Integrable (fun z => euclidNormSq (z.2 - M z.2)) π ∧
              LoewnerLE (dispSecondMoment π (fun z => z.2 - M z.2)) Sig) ∧
            max (c * (s + L)) (L - C * s) ≤ diffEntropy g - diffEntropy f)) := by
  sorry

/-- **Theorem 10.1 (`th:rank`)**. Given `PublishedInputs`, take an isotropic log-concave
source, a fixed rank-`k` projection, `1 ≤ p ≤ ∞` and `w ≥ 0`. The upper bounds cover
target densities with finite first moment and, for the capped rate, arbitrary isotropic
target densities with finite second moment. In each case one even pair and one coupling
satisfy the range and budget constraints for both displacements. -/
theorem thm_10_1 (inp : PublishedInputs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
          let t := Real.sqrt ((n : ℝ) * (k : ℝ)) * w
          let k32 := (k : ℝ) ^ ((3 : ℝ) / 2)
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (ν_Y : Measure (Vec n)), HasDensityFiniteFirstMoment ν_Y →
            ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
              (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
                (∀ᵐ z ∂π, InRange P_F (z.2 - μ_X z.2)) →
                lpDispNorm p π (fun z => z.2 - μ_X z.2) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal))) ∧
              ((∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) →
                lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal)))) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ IsEvenDensity f ∧
            LogConcaveDensity g ∧ IsEvenDensity g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
            lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
            (∃ M : Vec n → Vec n, IsCondMean π M ∧
              (∀ᵐ z ∂π, InRange P_F (z.2 - M z.2)) ∧
              lpDispNorm p π (fun z => z.2 - M z.2) ≤ ENNReal.ofReal w) ∧
            (t ≤ k32 → c * phiModulus p t ≤ diffEntropy g - diffEntropy f) ∧
            (k32 ≤ t →
              max (c * (k : ℝ)) ((k : ℝ) * Real.log (t / k32) - C * (k : ℝ)) ≤
                diffEntropy g - diffEntropy f))) ∧
      (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (P_F : Matrix (Fin n) (Fin n) ℝ), IsOrthProj P_F k →
        ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
          let t := Real.sqrt ((n : ℝ) * (k : ℝ)) * min w (Real.sqrt (k : ℝ))
          let k32 := (k : ℝ) ^ ((3 : ℝ) / 2)
          (∀ (f : Vec n → ℝ), IsotropicLogConcave f →
            ∀ (ν_Y : Measure (Vec n)), IsotropicTarget ν_Y →
            ∀ (π : Measure (Vec n × Vec n)), IsCoupling π f ν_Y →
              (∀ (μ_X : Vec n → Vec n), IsCondMean π μ_X →
                (∀ᵐ z ∂π, InRange P_F (z.2 - μ_X z.2)) →
                lpDispNorm p π (fun z => z.2 - μ_X z.2) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal))) ∧
              ((∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) →
                lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w →
                (t ≤ k32 → extEntropy ν_Y ≤ ((diffEntropy f + C * phiModulus p t : ℝ) : EReal)) ∧
                (k32 ≤ t → extEntropy ν_Y ≤
                  ((diffEntropy f + (k : ℝ) * Real.log (t / k32) + C * (k : ℝ) : ℝ) : EReal)))) ∧
          (∃ (f g : Vec n → ℝ) (π : Measure (Vec n × Vec n)),
            IsotropicLogConcave f ∧ IsEvenDensity f ∧
            IsotropicLogConcave g ∧ IsEvenDensity g ∧
            IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g) ∧
            (∀ᵐ z ∂π, InRange P_F (z.2 - z.1)) ∧
            lpDispNorm p π (fun z => z.2 - z.1) ≤ ENNReal.ofReal w ∧
            (∃ M : Vec n → Vec n, IsCondMean π M ∧
              (∀ᵐ z ∂π, InRange P_F (z.2 - M z.2)) ∧
              lpDispNorm p π (fun z => z.2 - M z.2) ≤ ENNReal.ofReal w) ∧
            (t ≤ k32 → c * phiModulus p t ≤ diffEntropy g - diffEntropy f) ∧
            (k32 ≤ t →
              max (c * (k : ℝ)) ((k : ℝ) * Real.log (t / k32) - C * (k : ℝ)) ≤
                diffEntropy g - diffEntropy f))) := by
  sorry

/-- **Introduction Wasserstein modulus summary** (Section 1):
Uniformly in `n ≥ 1`, `1 ≤ p ≤ ∞`, `w ≥ 0`, the sharp order of `sup |h(X) - h(Y)|` over
isotropic log-concave pairs with `W_p(X, Y) ≤ w` is `min(Φ_p(n w), n)`. -/
theorem intro_modulus_order (inp : PublishedInputs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (w : ℝ), 0 ≤ w →
        let target := min (phiModulus p ((n : ℝ) * w)) (n : ℝ)
        (∀ (f g : Vec n → ℝ), IsotropicLogConcave f → IsotropicLogConcave g →
          wassersteinDist p f g ≤ ENNReal.ofReal w →
          |diffEntropy g - diffEntropy f| ≤ C * target) ∧
        (∃ (f g : Vec n → ℝ), IsotropicLogConcave f ∧ IsotropicLogConcave g ∧
          wassersteinDist p f g ≤ ENNReal.ofReal w ∧
          c * target ≤ |diffEntropy g - diffEntropy f|) := by
  sorry

end ProjectionLoss

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278
public import ProjectionLoss.Brunn.PDEFoundation.FunctionalInequalities.BrunnMinkowski.Core

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal Topology MatrixOrder

namespace ProjectionLoss

instance (priority := high) instAtLeastTwo2 : Nat.AtLeastTwo 2 := inferInstance
instance (priority := high) instAtLeastTwo3 : Nat.AtLeastTwo 3 := inferInstance
instance (priority := high) instAtLeastTwo4 : Nat.AtLeastTwo 4 := inferInstance
instance (priority := high) instAtLeastTwo8 : Nat.AtLeastTwo 8 := inferInstance
instance (priority := high) instAtLeastTwo93 : Nat.AtLeastTwo 93 := inferInstance

abbrev Vec (n : ℕ) := LogConcaveEntropy278.Affine.Vec n

/-! ## Euclidean vector and matrix operations -/

def dot {n : ℕ} (x y : Vec n) : ℝ := ∑ i, x i * y i

def euclidNormSq {n : ℕ} (x : Vec n) : ℝ := ∑ i, x i ^ 2

def euclidNorm {n : ℕ} (x : Vec n) : ℝ := Real.sqrt (euclidNormSq x)

def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : ℝ :=
  dot x (A.mulVec x)

def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

def IsOrthogonalMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q.transpose * Q = 1

/-- Orthogonal projection matrix onto a `k`-dimensional subspace of `ℝ^n`. -/
def IsOrthProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  P.transpose = P ∧ P * P = P ∧ P.trace = (k : ℝ)

def InRange {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : Prop :=
  P.mulVec x = x

/-- Standard linear equivalence between `Vec n` and `EuclideanSpace ℝ (Fin n)`. -/
def toEuclid {n : ℕ} : Vec n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Vec n)).symm

def fromEuclid {n : ℕ} : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Vec n :=
  WithLp.linearEquiv 2 ℝ (Vec n)

/-! ## Convex bodies and tilted densities (§§2–4) -/

/-- A convex body in `ℝ^n`: compact, convex, with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (Vec n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- Continuous extension of a quadratic-linear tilted density `Z⁻¹ exp(-xᵀPx/2 - b·x)`. -/
def tiltedExt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Vec n) (Z : ℝ) (x : Vec n) : ℝ :=
  Z⁻¹ * Real.exp (-(quadForm P x) / 2 - dot b x)

/-- Probability density `ρ(x) = Z⁻¹ exp(-xᵀPx/2 - b·x)` supported on a convex body `K`,
with `P` symmetric positive semidefinite. -/
structure IsTiltedBodyDensity {n : ℕ} (K : Set (Vec n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (b : Vec n) (Z : ℝ) (ρ : Vec n → ℝ) : Prop where
  body : IsConvexBody K
  psd : P.PosSemidef
  posZ : 0 < Z
  onBody : ∀ x ∈ K, ρ x = tiltedExt P b Z x
  offBody : ∀ x ∉ K, ρ x = 0
  mass : (∫ x, ρ x) = 1

/-! ## Log-concave laws, isotropy, entropy, and cubes (§§1, 5–10) -/

/-- Upper semicontinuous log-concave probability density on `ℝ^n`. -/
structure LogConcaveDensity {n : ℕ} (f : Vec n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1
  upper : UpperSemicontinuous f
  concave : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))

/-- Isotropic log-concave density: zero mean and identity covariance. -/
structure IsotropicLogConcave {n : ℕ} (f : Vec n → ℝ) : Prop where
  logLaw : LogConcaveDensity f
  centered : LogConcaveEntropy278.Affine.mean f = 0
  normalized : LogConcaveEntropy278.Affine.cov f = 1

def IsEvenDensity {n : ℕ} (f : Vec n → ℝ) : Prop :=
  ∀ x, f (-x) = f x

/-- Differential entropy `h(X) = -∫ f log f` in nats. -/
def diffEntropy {n : ℕ} (f : Vec n → ℝ) : ℝ :=
  LogConcaveEntropy278.entropy volume f

/-- Entropy difference `(n/2) log(2πe) - h(X)`. For isotropic log-concave densities this
equals relative entropy to the standard Gaussian by the second-moment identity. -/
def gaussDeficit {n : ℕ} (f : Vec n → ℝ) : ℝ :=
  LogConcaveEntropy278.deficit n (diffEntropy f)

/-- Extended differential entropy `h(Y) ∈ [-∞, ∞]` for a general probability measure `ν`. -/
def extEntropy {n : ℕ} (ν : Measure (Vec n)) : EReal :=
  InformationTheory.relDiffEntropy volume ν

/-- The variance-one isotropic cube `[-√3, √3]^n`. -/
def isoCube (n : ℕ) : Set (Vec n) :=
  Set.pi Set.univ (fun _ => Set.Icc (-Real.sqrt 3) (Real.sqrt 3))

/-- Uniform probability density on the variance-one isotropic cube `[-√3, √3]^n`. -/
def isoCubeDensity (n : ℕ) : Vec n → ℝ :=
  open Classical in
  fun x => if x ∈ isoCube n then (2 * Real.sqrt 3)⁻¹ ^ n else 0

/-- Orthogonal rotation of a density by an orthogonal matrix `Q` (`y ↦ f(Qᵀ y)`). -/
def rotateDensity {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (f : Vec n → ℝ) : Vec n → ℝ :=
  fun y => f (Q.transpose.mulVec y)

/-! ## Projections, shadows, and fiber pairs (§§4–5) -/

/-- Canonical coordinate split `Vec (d + k) → Vec d × Vec k`. -/
def coordSplit (d k : ℕ) : Vec (d + k) → Vec d × Vec k :=
  LogConcaveEntropy278.split d k

/-- Inverse of `coordSplit`. -/
def coordJoin {d k : ℕ} (y : Vec d) (z : Vec k) : Vec (d + k) :=
  Fin.append y z

/-- Fiber supremum (functional projection / shadow) `y ↦ sup_{z ∈ ℝ^k} f(y, z)`. -/
def shadowProfile {d k : ℕ} (f : Vec d × Vec k → ℝ) (y : Vec d) : ℝ :=
  ⨆ z : Vec k, f (y, z)

/-- Integral of the functional projection `R = ∫_{ℝ^d} sup_{z ∈ ℝ^k} f(y, z) dy`. -/
def shadowIntegral {d k : ℕ} (f : Vec d × Vec k → ℝ) : ℝ :=
  ∫ y : Vec d, shadowProfile f y

/-- Marginal density on the first `d` coordinates `y ↦ ∫_{ℝ^k} f(y, z) dz`. -/
def marginalFst {d k : ℕ} (f : Vec d × Vec k → ℝ) (y : Vec d) : ℝ :=
  ∫ z : Vec k, f (y, z)

/-- Fiber slice `K_y = {z ∈ ℝ^k : (y, z) ∈ K}`. -/
def fiberSlice {d k : ℕ} (K : Set (Vec d × Vec k)) (y : Vec d) : Set (Vec k) :=
  {z | (y, z) ∈ K}

/-- Base projection `B = {y ∈ ℝ^d : ∃ z, (y, z) ∈ K}`. -/
def baseProj {d k : ℕ} (K : Set (Vec d × Vec k)) : Set (Vec d) :=
  Prod.fst '' K

/-- Fiber volume `w(y) = |K_y|_k`. -/
def fiberVol {d k : ℕ} (K : Set (Vec d × Vec k)) (y : Vec d) : ℝ :=
  volume.real (fiberSlice K y)

/-- Exponentially tilted probability density `P` on the base `B` with tilt `b`. -/
structure IsBaseTilt {d : ℕ} (B : Set (Vec d)) (b : Vec d) (Z_B : ℝ) (pB : Vec d → ℝ) : Prop where
  posZ : 0 < Z_B
  onBase : ∀ y ∈ B, pB y = Z_B⁻¹ * Real.exp (-dot b y)
  offBase : ∀ y ∉ B, pB y = 0
  mass : (∫ y, pB y) = 1

/-- Moment `M_j = ∫_B w(y)^j dP(y)` of fiber volumes. -/
def fiberMoment {d k : ℕ} (K : Set (Vec d × Vec k)) (pB : Vec d → ℝ) (j : ℕ) : ℝ :=
  ∫ y : Vec d, (fiberVol K y) ^ j * pB y

/-- The §4 weight `M₁⁻¹ 1_K(y,z) pB(y)`. It is a probability density for the base law
of Theorem 4.1 with the positive normalizer `M₁ = fiberMoment K pB 1`. -/
def fiberJointDensity {d k : ℕ} (K : Set (Vec d × Vec k)) (pB : Vec d → ℝ) (M1 : ℝ)
    (x : Vec d × Vec k) : ℝ :=
  open Classical in
  if x ∈ K then M1⁻¹ * pB x.1 else 0

/-- Schur complement of the `Y`-block in the joint covariance of `(Y, Z)`, i.e. the
residual covariance `Σ = Cov(Z - ℓ*(Y))` after best affine prediction of `Z` from `Y`.
When `d = 0`, `C_ZY * C_YY⁻¹ * C_YZ = 0`, so this equals `Cov(Z)`. -/
def schurResidualCov {d k : ℕ} (p : Vec d × Vec k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  let C := LogConcaveEntropy278.jointCov p
  let C_YY : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => C (.inl i) (.inl j)
  let C_YZ : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i j => C (.inl i) (.inr j)
  let C_ZY : Matrix (Fin k) (Fin d) ℝ := Matrix.of fun i j => C (.inr i) (.inl j)
  let C_ZZ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => C (.inr i) (.inr j)
  C_ZZ - C_ZY * C_YY⁻¹ * C_YZ

/-! ## Noise, envelopes, spectrum, and Fisher information (§§6–7) -/

/-- Supremum-convolution envelope `Q_Γ(y) = sup_x f(x) exp(-|Γ^{-1/2}(y - x)|^2 / 4)`. -/
def envelopeQ {n : ℕ} (f : Vec n → ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ) (y : Vec n) : ℝ :=
  ⨆ x : Vec n, f x * Real.exp (-(quadForm Γ⁻¹ (y - x)) / 4)

/-- Marginal law of a noise vector with `log E[e^{u·W}] ≤ uᵀΓu / 2`.
The convolution `convolveNoise` models addition independent of the source. -/
structure IsSubgaussianNoise {n : ℕ} (μ : Measure (Vec n))
    (Γ : Matrix (Fin n) (Fin n) ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  psd : Γ.PosSemidef
  mgfInt : ∀ u : Vec n, Integrable (fun w => Real.exp (dot u w)) μ
  mgfBound : ∀ u : Vec n, Real.log (∫ w, Real.exp (dot u w) ∂μ) ≤ quadForm Γ u / 2

/-- Density of `X + W` where `X` has density `f` and independent `W` has law `μ`. -/
def convolveNoise {n : ℕ} (μ : Measure (Vec n)) (f : Vec n → ℝ) : Vec n → ℝ :=
  LogConcaveEntropy278.noiseOutput μ f

/-- Centered multivariate Gaussian probability measure `N(0, Γ)` on `Vec n`. -/
def gaussLaw {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) : Measure (Vec n) :=
  (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Γ).map fromEuclid

/-- Directional Fisher information `I_F(Y) = E[|∇_F log g(Y)|^2]` along subspace `F`
with orthogonal projection `P_F`, defined via directional derivatives along `P_F e_i ∈ F`
(so `∑_i (∂_{P_F e_i} log g(y))^2 = |∇_F log g(y)|^2` without requiring ambient
differentiability orthogonal to `F`). -/
def subspaceFisher {n : ℕ} (P_F : Matrix (Fin n) (Fin n) ℝ) (g : Vec n → ℝ) : ℝ :=
  ∫ y : Vec n,
    euclidNormSq (fun i : Fin n =>
      deriv (fun s : ℝ => Real.log (g (y + s • P_F.mulVec (Pi.single i 1)))) 0) * g y

/-- Spectral parameters `(s, L)` for noise matrix `Γ ⪰ 0` in §7 (`(7.1)`). -/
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

/-! ## Transport, couplings, Wasserstein `W_p`, and displacement spectra (§§8–10) -/

/-- Modulus function `Φ_p(t)` of `(8.1)` for `1 ≤ p ≤ ∞`. -/
def phiModulus (p : ℝ≥0∞) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then
    if p = ∞ then t else t ^ ((1 : ℝ) / (1 + 1 / p.toReal))
  else
    t ^ ((2 : ℝ) / 3)

/-- A coupling `π` of a density `f` (first marginal) and a probability measure `ν_Y`
(second marginal). -/
structure IsCoupling {n : ℕ} (π : Measure (Vec n × Vec n))
    (f : Vec n → ℝ) (ν_Y : Measure (Vec n)) : Prop where
  prob : IsProbabilityMeasure π
  fst : π.map Prod.fst = LogConcaveEntropy278.densityMeasure volume f
  snd : π.map Prod.snd = ν_Y

/-- A target measure `ν_Y` on `ℝ^n` having a Lebesgue density and finite first moment. -/
structure HasDensityFiniteFirstMoment {n : ℕ} (ν_Y : Measure (Vec n)) : Prop where
  prob : IsProbabilityMeasure ν_Y
  ac : ν_Y ≪ volume
  firstMoment : Integrable (fun y => euclidNorm y) ν_Y

/-- An isotropic target probability measure `ν_Y` on `ℝ^n`: Lebesgue density, finite second
moment, zero mean, and identity covariance (not necessarily log-concave). -/
structure IsotropicTarget {n : ℕ} (ν_Y : Measure (Vec n)) : Prop where
  prob : IsProbabilityMeasure ν_Y
  ac : ν_Y ≪ volume
  secondMoment : Integrable (fun y => euclidNormSq y) ν_Y
  centered : ∀ i : Fin n, (∫ y, y i ∂ν_Y) = 0
  covId : ∀ i j : Fin n, (∫ y, y i * y j ∂ν_Y) = (1 : Matrix (Fin n) (Fin n) ℝ) i j

/-- When `X` is integrable under `π`, these identities characterize a measurable
version `μ_X(y)` of `E[X | Y = y]`. The source law supplies that integrability. -/
structure IsCondMean {n : ℕ} (π : Measure (Vec n × Vec n)) (μ_X : Vec n → Vec n) : Prop where
  measurable : Measurable μ_X
  integrable : Integrable (fun z : Vec n × Vec n => euclidNorm (μ_X z.2)) π
  condEq : ∀ (i : Fin n) (A : Set (Vec n)), MeasurableSet A →
    (∫ z in Prod.snd ⁻¹' A, z.1 i ∂π) = ∫ z in Prod.snd ⁻¹' A, μ_X z.2 i ∂π

/-- Euclidean `L^p` norm `‖δ‖_{L^p(π)} ∈ [0, ∞]` of a displacement `δ : Vec n × Vec n → Vec n`
(essential supremum when `p = ∞`). -/
def lpDispNorm {n : ℕ} (p : ℝ≥0∞) (π : Measure (Vec n × Vec n))
    (δ : Vec n × Vec n → Vec n) : ℝ≥0∞ :=
  eLpNorm (fun z => euclidNorm (δ z)) p π

/-- Euclidean `L^p` Wasserstein distance `W_p(X, Y)` between densities `f` and `g`. -/
def wassersteinDist {n : ℕ} (p : ℝ≥0∞) (f g : Vec n → ℝ) : ℝ≥0∞ :=
  ⨅ (π : Measure (Vec n × Vec n))
    (_ : IsCoupling π f (LogConcaveEntropy278.densityMeasure volume g)),
    lpDispNorm p π (fun z => z.2 - z.1)

/-- Second-moment matrix `Σ = E[δ δᵀ]` of a displacement `δ` under coupling `π`. -/
def dispSecondMoment {n : ℕ} (π : Measure (Vec n × Vec n))
    (δ : Vec n × Vec n → Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ z, δ z i * δ z j ∂π

/-- Spectral parameters `(s, L)` for displacement second-moment matrix `S ⪰ 0` in §9 (`(9.1)`). -/
def IsDispSpecParam {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (s L : ℝ) : Prop :=
  if S = 0 then s = 0 ∧ L = 0
  else
    0 < s ∧
    s = ∑ i : Fin n, min 1 (Real.sqrt ((n : ℝ) * hS.isHermitian.eigenvalues i / s)) ∧
    L = (1 / 2 : ℝ) * ∑ i : Fin n,
          Real.log (1 + (n : ℝ) * hS.isHermitian.eigenvalues i / s)

/-- Spectral parameters `(s, L)` with eigenvalues truncated at `1` (`λ_i ↦ min λ_i 1`),
for the isotropic-target case of Theorem 9.1. -/
def IsDispSpecParamTrunc {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (s L : ℝ) : Prop :=
  if S = 0 then s = 0 ∧ L = 0
  else
    0 < s ∧
    s = ∑ i : Fin n,
          min 1 (Real.sqrt ((n : ℝ) * min (hS.isHermitian.eigenvalues i) 1 / s)) ∧
    L = (1 / 2 : ℝ) * ∑ i : Fin n,
          Real.log (1 + (n : ℝ) * min (hS.isHermitian.eigenvalues i) 1 / s)

/-- Loewner order `A ⪯ B` on real symmetric matrices: `(B - A).PosSemidef`. -/
def LoewnerLE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (B - A).PosSemidef

end ProjectionLoss

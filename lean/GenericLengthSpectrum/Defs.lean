-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Shared Definitions for Generic Length Spectrum Rigidity (version 2)

Canonical definitions shared by all proof modules and compared theorem statements
for *Wolpert's (1979) Length Spectrum Theorem Holds Without Multiplicities for
Generic Negatively Curved Manifolds in Every Dimension*.
-/

@[expose] public section
noncomputable section

namespace GenericLengthSpectrum

/-- The unmarked set of geodesic lengths `{L c | c : C}` of a length map `L : C → ℝ`. -/
def lengthSet {C : Type*} (L : C → ℝ) : Set ℝ :=
  Set.range L

/-- Two length maps have the same unmarked set of lengths. -/
def SameLengthSet {C C' : Type*} (L : C → ℝ) (L' : C' → ℝ) : Prop :=
  lengthSet L' = lengthSet L

/-- A residual subset of a topological space: it contains a countable intersection
of open dense subsets. -/
def IsResidualSet {X : Type*} [TopologicalSpace X] (R : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧ (⋂ n, U n) ⊆ R

/-- Abstract partner-set framework for the Baire reductions of Sections 2 and 12.
Models the open ball `V ∩ C^k` of metrics `G`, a target space of closed manifolds `M`,
a Gromov-Hausdorff distance `dGH : G → M → ℝ`, an isometry relation `Isometric`,
and the partner predicate `HasSameLengthSet`. -/
structure MetricPartnerSystem (G M : Type*) [TopologicalSpace G] where
  HasSameLengthSet : G → M → Prop
  dGH : G → M → ℝ
  dGH_nonneg : ∀ g m, 0 ≤ dGH g m
  Isometric : G → M → Prop
  isometric_of_dGH_zero : ∀ g m, dGH g m = 0 → Isometric g m

/-- The bad set `B(Ms, rho0)` of metrics `g ∈ G` having a partner `m ∈ Ms`
at Gromov-Hausdorff distance `≥ rho0` (Propositions 2.1 and 12.1). -/
def MetricPartnerSystem.badSet {G M : Type*} [TopologicalSpace G]
    (S : MetricPartnerSystem G M) (Ms : Set M) (rho0 : ℝ) : Set G :=
  {g | ∃ m ∈ Ms, S.HasSameLengthSet g m ∧ rho0 ≤ S.dGH g m}

/-- Data for the smooth-metric Baire reduction of Theorem 1.2 (Sections 2 and 12):
a space of smooth metrics `Q` equipped with a continuous embedding `embed k : Q → Ck k`
into each `C^k` metric space `Ck k`, a curvature-derivative predicate `Controlled`,
and the Cheeger compactness families produced from bounded `C^k` balls. -/
structure SmoothReductionData (Q M : Type*) [TopologicalSpace Q] where
  sysQ : MetricPartnerSystem Q M
  Ck : ℕ → Type*
  topCk : ∀ k, TopologicalSpace (Ck k)
  sysCk : ∀ k, @MetricPartnerSystem (Ck k) M (topCk k)
  embed : ∀ k, Q → Ck k
  embed_continuous : ∀ k, @Continuous Q (Ck k) _ (topCk k) (embed k)
  /-- Curvature-derivative bound `max |∇^i R_{g'}| ≤ Φ_i(N_{i+2}(g))` of (1.2). -/
  Controlled : Q → M → Prop
  /-- Countable exhaustion of controlled manifolds by bounds `(q, diam, inj)` indexed by `q : ℕ`. -/
  BoundedGeom : ℕ → M → Prop
  boundedGeom_cover : ∀ m : M, ∃ q : ℕ, BoundedGeom q m
  /-- Every open neighborhood of `h ∈ Q` contains the preimage of a `C^k` open neighborhood
  for sufficiently large `k` (Theorem 1.2 proof: `‖g - h‖_{C^m} < ε_1`). -/
  open_basis_Ck : ∀ (h : Q) (U : Set Q), IsOpen U → h ∈ U →
    ∃ m₀ : ℕ, ∀ k ≥ m₀, ∃ V : Set (Ck k),
      @IsOpen (Ck k) (topCk k) V ∧ embed k h ∈ V ∧ (embed k) ⁻¹' V ⊆ U
  /-- Cheeger compactness on a `C^k` neighborhood `V`: smooth metrics in `V` with
  `BoundedGeom q` and `Controlled` have partners inside a single compact family `Ms`
  whose closure extends to all of `V` by density of smooth metrics. -/
  cheeger_compact_family : ∀ (h : Q) (q j k : ℕ) (V : Set (Ck k)),
    @IsOpen (Ck k) (topCk k) V → embed k h ∈ V →
    (∀ g : Q, embed k g ∈ V → ∃ m : M,
      sysQ.HasSameLengthSet g m ∧ Controlled g m ∧ BoundedGeom q m ∧
      (1 : ℝ) / ((j : ℝ) + 1) ≤ sysQ.dGH g m) →
    ∃ Ms : Set M,
      ∀ x ∈ V, x ∈ @MetricPartnerSystem.badSet (Ck k) M (topCk k) (sysCk k) Ms
        ((1 : ℝ) / ((j : ℝ) + 1))

/-- The bad set `B_{q,j}` of smooth metrics `g ∈ Q` admitting a controlled partner
with geometry bound `q` and `dGH ≥ 1/(j+1)` (proof of Theorem 1.2). -/
def SmoothReductionData.smoothBadSet {Q M : Type*} [TopologicalSpace Q]
    (D : SmoothReductionData Q M) (q j : ℕ) : Set Q :=
  {g | ∃ m : M, D.sysQ.HasSameLengthSet g m ∧ D.Controlled g m ∧
    D.BoundedGeom q m ∧ (1 : ℝ) / ((j : ℝ) + 1) ≤ D.sysQ.dGH g m}

/-- A closed-geodesic length-and-multiplier system for a hyperbolic element `β`
on a surface (`n = 2`), encoding Sections 8–11. -/
structure SurfaceGeodesicCharts (Γ : Type*) [Group Γ] where
  β : Γ
  /-- Positive length `ℓ = L(β) > 0`. -/
  ell : ℝ
  ell_pos : 0 < ell
  /-- Signed contracting multiplier `ν = ± e^{-χ(β)}` with `0 < |ν| < 1`. -/
  nu : ℝ
  nu_ne : nu ≠ 0
  nu_abs_lt : |nu| < 1
  /-- Regularized length `J(v)` on `Γ \ ⟨β⟩`. -/
  J : Γ → ℝ
  /-- Linearizing boundary coordinates `X(v), Y(v)` on `Γ \ ⟨β⟩`. -/
  X : Γ → ℝ
  Y : Γ → ℝ
  X_ne : ∀ v, v ∉ Subgroup.zpowers β → X v ≠ 0
  Y_ne : ∀ v, v ∉ Subgroup.zpowers β → Y v ≠ 0
  /-- Conjugation/shift identities (8.1). -/
  X_shift : ∀ (c d : ℤ) (v : Γ), X (β ^ c * v * β ^ d) = nu ^ d * X v
  Y_shift : ∀ (c d : ℤ) (v : Γ), Y (β ^ c * v * β ^ d) = nu ^ c * Y v
  J_shift : ∀ (c d : ℤ) (v : Γ), J (β ^ c * v * β ^ d) = J v + ((c : ℝ) + (d : ℝ)) * ell

/-- Boundary action and Busemann shift data for equivariance (Proposition 11.3 and
Proposition 24.2). -/
structure BoundaryEquivarianceData (Γ Γ' B B' : Type*)
    [Group Γ] [Group Γ'] [TopologicalSpace B] [TopologicalSpace B'] where
  /-- Boundary action of `Γ` on `B = ∂M̃`. -/
  act : Γ → B → B
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  act_continuous : ∀ g, Continuous (act g)
  act_faithful : ∀ g, (∀ x, act g x = x) → g = 1
  /-- Boundary action of `Γ'` on `B' = ∂S̃`. -/
  act' : Γ' → B' → B'
  act'_one : ∀ x, act' 1 x = x
  act'_mul : ∀ g h x, act' (g * h) x = act' g (act' h x)
  act'_continuous : ∀ g, Continuous (act' g)
  act'_faithful : ∀ g, (∀ x, act' g x = x) → g = 1
  /-- Boundary homeomorphism `F : B ≃ₜ B'`. -/
  F : B ≃ₜ B'
  /-- Busemann shift cocycle `τ_g(θ)` on `B'` and `τ'_a(ζ)` on `B`. -/
  tau' : Γ → B → ℝ
  tau : Γ' → B' → ℝ
  /-- Distinct group elements with the same fixed point and same Busemann shift coincide
  (because `b_θ(x, h x) = ± L(h) ≠ 0` for `h ≠ 1`). -/
  disjoint_cocycle : ∀ (g₁ g₂ : Γ') (θ : B'),
    g₁ ≠ g₂ → act' g₁ θ = act' g₂ θ → tau g₁ θ = tau g₂ θ → False
  /-- Closedness of the coincidence locus `K_g` on the open domain `W a`. -/
  W : Γ → Set B
  K_closed : ∀ (a : Γ) (g : Γ'),
    IsClosed {ζ : W a | F (act a ζ.1) = act' g (F ζ.1) ∧ tau g (F ζ.1) = tau' a ζ.1}

/-- Nonresonance of a family of `d` complex contracting eigenvalues `μ : Fin d → ℂ`:
`0 < ‖μ l‖ < 1` for all `l`, and `∏ l, (μ l) ^ (P l) = 1 → P = 0` for all `P : Fin d → ℤ`. -/
structure NonresonantEigenvalues (d : ℕ) where
  μ : Fin d → ℂ
  norm_pos : ∀ l, 0 < ‖μ l‖
  norm_lt_one : ∀ l, ‖μ l‖ < 1
  nonresonant : ∀ P : Fin d → ℤ, (∏ l : Fin d, (μ l) ^ (P l)) = 1 → P = 0

/-- Exponential instability sum `χ = ∑ l, -log ‖μ l‖` of contracting eigenvalues. -/
def instabilitySum {d : ℕ} (μ : Fin d → ℂ) : ℝ :=
  ∑ l : Fin d, -Real.log ‖μ l‖

/-- High-dimensional marked length & conjugacy data for Theorem 25.1 (`hd-iso`):
models the volume-normalized unit tangent bundle `(SS, m)` with continuous positive
scaling factor `r = (1 + X c)^{-1/2}` whose fiber Jacobian is `r^d`. -/
structure SphericalJacobianData (X : Type*) [MeasurableSpace X] (d : ℕ) where
  μ : MeasureTheory.Measure X
  isProb : MeasureTheory.IsProbabilityMeasure μ
  r : X → ℝ
  r_meas : Measurable r
  r_pos : ∀ x, 0 < r x
  /-- `∫_{SS} r^{-2} dm = 1`, from `r^{-2} = 1 + X c` and `∫ X c dm = 0`. -/
  int_inv_sq : ∫ x, (r x) ^ (-2 : ℝ) ∂μ = 1
  /-- `∫_{SS} r^d dm = 1`, from `∫_{S_x} r^d dv = 1` for each unit sphere diffeomorphism. -/
  int_pow_d : ∫ x, (r x) ^ (d : ℝ) ∂μ = 1
  int_pow_d_integrable : MeasureTheory.Integrable (fun x => (r x) ^ (d : ℝ)) μ
  int_inv_sq_integrable : MeasureTheory.Integrable (fun x => (r x) ^ (-2 : ℝ)) μ

/-- Recursive time ladder `l : ℕ → ℝ` of Lemma 23.6 (`hd-hull`):
`l 0 = 0`, and `l (j + 1) = l j + ((a / 2) * (T - l j) - γ * T) / b`. -/
def hullLadder (a b γ T : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
      let lj := hullLadder a b γ T j
      lj + ((a / 2) * (T - lj) - γ * T) / b

end GenericLengthSpectrum

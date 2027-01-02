-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import GenericLengthSpectrum.Defs
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Registry Challenge Statements for Generic Length Spectrum Rigidity (version 2)

Open statement file for Comparator verification of all 43 compared declarations
covering the algebraic, analytic, dynamical, topological, and measure-theoretic
cores of *Wolpert's (1979) Length Spectrum Theorem Holds Without Multiplicities
for Generic Negatively Curved Manifolds in Every Dimension* (version 2).
-/

@[expose] public section
noncomputable section

open Finset Filter MeasureTheory Real Topology

namespace GenericLengthSpectrum

theorem existsUnique_length_preserving_map {C C' : Type*} {L : C → ℝ} {L' : C' → ℝ}
    (hinj : Function.Injective L) (heq : SameLengthSet L L') :
    ∃! κ : C' → C, (∀ c', L (κ c') = L' c') ∧ Function.Surjective κ := by sorry

theorem kappa_pow {C C' : Type*} {L : C → ℝ} {L' : C' → ℝ}
    {pow : C → ℕ → C} {pow' : C' → ℕ → C'} {κ : C' → C}
    (hinj : Function.Injective L)
    (hκ : ∀ c', L (κ c') = L' c')
    (hpow : ∀ c p, L (pow c p) = (p : ℝ) * L c)
    (hpow' : ∀ c' p, L' (pow' c' p) = (p : ℝ) * L' c')
    (c' : C') (p : ℕ) :
    κ (pow' c' p) = pow (κ c') p := by sorry

theorem primitive_of_kappa_primitive {C C' : Type*} {L : C → ℝ} {L' : C' → ℝ}
    {pow : C → ℕ → C} {pow' : C' → ℕ → C'} {κ : C' → C}
    (hinj : Function.Injective L)
    (hκ : ∀ c', L (κ c') = L' c')
    (hpow : ∀ c p, L (pow c p) = (p : ℝ) * L c)
    (hpow' : ∀ c' p, L' (pow' c' p) = (p : ℝ) * L' c')
    {c' : C'} (hprim : ∀ c p, 2 ≤ p → κ c' ≠ pow c p) :
    ∀ a' p, 2 ≤ p → c' ≠ pow' a' p := by sorry

theorem sameLengthSet_limit {C C' : Type*}
    {L_seq : ℕ → C → ℝ} {L : C → ℝ}
    {L'_seq : ℕ → C' → ℝ} {L' : C' → ℝ}
    (hL_pos : ∀ c, 0 < L c) (hL'_pos : ∀ c', 0 < L' c')
    (hfin : ∀ R : ℝ, {c : C | L c ≤ R}.Finite)
    (hfin' : ∀ R : ℝ, {c' : C' | L' c' ≤ R}.Finite)
    (hratio : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ c, |L_seq i c / L c - 1| ≤ ε)
    (hratio' : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ c', |L'_seq i c' / L' c' - 1| ≤ ε)
    (hsame : ∀ i, SameLengthSet (L_seq i) (L'_seq i)) :
    SameLengthSet L L' := by sorry

theorem theorem_main_from_core {G M : Type*} [TopologicalSpace G]
    (S : MetricPartnerSystem G M)
    (Ms : ℕ → Set M)
    (hcover : ∀ m : M, ∃ n : ℕ, m ∈ Ms n)
    (hcore : ∀ (n i : ℕ),
      IsClosed (S.badSet (Ms n) ((1 : ℝ) / ((i : ℝ) + 1))) ∧
      interior (S.badSet (Ms n) ((1 : ℝ) / ((i : ℝ) + 1))) = ∅) :
    ∃ R : Set G, IsResidualSet R ∧
      (∀ g ∈ R, ∀ m : M, S.HasSameLengthSet g m → S.Isometric g m) := by sorry

theorem dense_of_isResidualSet {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {R : Set X} (hR : IsResidualSet R) : Dense R := by sorry

theorem theorem_smooth_from_core {Q M : Type*} [TopologicalSpace Q]
    (D : SmoothReductionData Q M)
    (hclosed : ∀ q j : ℕ, IsClosed (D.smoothBadSet q j))
    (hcore_all : ∀ (_h : Q) (_q : ℕ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (Ms : Set M) (rho0 : ℝ),
      0 < rho0 →
      @IsClosed (D.Ck k) (D.topCk k)
        (@MetricPartnerSystem.badSet (D.Ck k) M (D.topCk k) (D.sysCk k) Ms rho0) ∧
      @interior (D.Ck k) (D.topCk k)
        (@MetricPartnerSystem.badSet (D.Ck k) M (D.topCk k) (D.sysCk k) Ms rho0) = ∅) :
    ∃ R : Set Q, IsResidualSet R ∧
      (∀ g ∈ R, ∀ m : M, D.sysQ.HasSameLengthSet g m → D.Controlled g m →
        D.sysQ.Isometric g m) := by sorry

theorem high_degree_decay {A e D : ℕ → ℝ} {P C τ : ℝ}
    (hP_pos : 1 ≤ P) (hC_nn : 0 ≤ C) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hA_nn : ∀ n, 0 ≤ A n) (he_nn : ∀ n, 0 ≤ e n) (hD_ge : ∀ n, 1 ≤ D n)
    (hstep : ∀ n, 2 ≤ n → A n - e (n + 1) ≤ D (n + 2) * A (n + 2))
    (hprod_bd : ∀ j l, (∏ i ∈ range l, D (j + 2 * i + 2)) ≤ P)
    (hA_l2 : ∀ j N, ∑ l ∈ range N, (A (j + 2 * l)) ^ 2 ≤ C)
    (he_l2 : ∀ j l, ∑ i ∈ range l, (e (j + 2 * i + 1)) ^ 2 ≤ τ ^ 2)
    {j : ℕ} (hj : 2 ≤ j) :
    A j ≤ P * (Real.sqrt 2 + Real.sqrt C) * Real.sqrt τ := by sorry

theorem solenoidal_norm_le_of_orthog {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f Dp : E} {C m B : ℝ} (hC : 0 < C) (hm : 0 < m)
    (horth : inner ℝ f Dp = 0)
    (happrox : ‖(C * m)⁻¹ • f - Dp‖ ≤ B) :
    ‖f‖ ≤ C * m * B := by sorry

theorem stability_interpolation {m H R ε a₀ C₀ Cbar k : ℝ}
    (hm : 0 < m) (hH : 0 < H) (_hR : 1 ≤ R) (hε : 0 < ε) (ha₀ : 0 < a₀)
    (hC₀ : 1 ≤ C₀) (hCbar : 0 < Cbar) (hk : 2 * Cbar < k)
    (hεR_le : ε * R ≤ m) (hm_le : m ≤ H)
    (hinterp : m ≤ C₀ * (m * (ε * R / m + Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2)) ^ (1 - Cbar / k) *
        H ^ (Cbar / k)) :
    m ≤ (2 * C₀) ^ (k / Cbar) * H ^ (2 * Cbar / k) * (ε * R) ^ (1 - 2 * Cbar / k) +
        (2 * C₀) ^ (k / Cbar) * H * Real.exp (-(a₀ / (4 * Cbar)) * k * R) := by sorry

theorem close_part_a {C_cls : Type*} {L : C_cls → ℝ}
    {Δ B₁ k s C_err : ℝ} {c₁ c₂ : C_cls}
    (hΔ : 0 < Δ) (hB₁ : 0 < B₁) (hk : 0 < k) (hs_pos : 0 < s) (hs_lt1 : s < 1)
    (hs_le_Δsq : s ≤ Δ ^ 2)
    (hsmall : C_err * s ^ ((1 : ℝ) / 4) * ((1 / (4 * B₁ * Real.sqrt k)) * Real.log (1 / s)) <
        Real.exp (-B₁ * Real.sqrt k))
    (hdiff : |L c₁ - L c₂| ≤
        C_err * s * ((1 / (4 * B₁ * Real.sqrt k)) * Real.log (1 / s)))
    (hgap : c₁ ≠ c₂ →
        Δ * Real.exp (-B₁ * Real.sqrt k *
          (((1 / (4 * B₁ * Real.sqrt k)) * Real.log (1 / s)) + 1)) ≤ |L c₁ - L c₂|) :
    c₁ = c₂ := by sorry

theorem close_part_b_absorption {m t C Cstar cstar B₁ k R : ℝ}
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hC : 1 ≤ C) (hCstar : 0 < Cstar) (_hcstar : 0 < cstar)
    (hB₁ : 0 < B₁) (hk : 0 < k) (hR : 1 ≤ R)
    (hk_beat : 8 * B₁ ≤ cstar * Real.sqrt k)
    (hk_ratio : Cstar / k ≤ 1 / 16)
    (htm_le : t + m ≤ 1)
    (hsmall_m1 : C * (m ^ ((1 : ℝ) / 2) * R) ≤ 1 / 4)
    (hsmall_m2 : 4 * C * m ≤ 1 / 4)
    (hstab : m ≤ C * ((t + m ^ 2) * R) ^ (1 - Cstar / k) +
        C * (t + m) ^ (cstar * Real.sqrt k / (4 * B₁))) :
    m ≤ 2 * C * (t * R) ^ (1 - Cstar / k) + 8 * C * t ^ 2 := by sorry

theorem close_part_b_zero {m C Cstar cstar B₁ k R : ℝ}
    (hm : 0 ≤ m) (hC : 1 ≤ C) (hCstar : 0 < Cstar) (hcstar : 0 < cstar)
    (hB₁ : 0 < B₁) (hk : 0 < k) (hR : 1 ≤ R)
    (hk_beat : 8 * B₁ ≤ cstar * Real.sqrt k)
    (hk_ratio : Cstar / k ≤ 1 / 16)
    (hm_le : m ≤ 1)
    (hsmall_m1 : C * (m ^ ((1 : ℝ) / 2) * R) ≤ 1 / 4)
    (hsmall_m2 : 4 * C * m ≤ 1 / 4)
    (hstab : m ≤ C * ((0 + m ^ 2) * R) ^ (1 - Cstar / k) +
        C * (0 + m) ^ (cstar * Real.sqrt k / (4 * B₁))) :
    m = 0 := by sorry

theorem partner_survival_unique {α : Type*} [DecidableEq α]
    {P_star P_eta : Finset α} {match_map : α → α}
    (hcard : P_star.card ≤ P_eta.card)
    (hmaps : ∀ x ∈ P_eta, match_map x ∈ P_star)
    (hinj : Set.InjOn match_map P_eta) :
    ∀ p ∈ P_star, ∃! p_eta, p_eta ∈ P_eta ∧ match_map p_eta = p := by sorry

theorem dyadic_cauchy_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {q : ℕ → E} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ i : ℕ, ‖q (i + 1) - q i‖ ≤ C * r ^ i) :
    ∃ q_lim : E, Tendsto q atTop (nhds q_lim) ∧
      ∀ i : ℕ, ‖q_lim - q i‖ ≤ C * r ^ i / (1 - r) := by sorry

theorem operator_linear_of_solenoidal_injective
    {V E_sol C C' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup E_sol] [Module ℝ E_sol]
    {I_M : E_sol →ₗ[ℝ] (C' → ℝ)} {I_S : V →ₗ[ℝ] (C → ℝ)}
    {κ : C' → C} {T : V → E_sol}
    (hinj : Function.Injective I_M)
    (hT : ∀ φ c', I_M (T φ) c' = I_S φ (κ c')) :
    (∀ φ₁ φ₂, T (φ₁ + φ₂) = T φ₁ + T φ₂) ∧
    (∀ (a : ℝ) (φ : V), T (a • φ) = a • T φ) := by sorry

theorem subgroup_eq_top_of_finiteIndex_meets_conjugacy {Γ : Type*} [Group Γ]
    (H : Subgroup Γ) [Finite (Γ ⧸ H)]
    (hmeet : ∀ g : Γ, ∃ x : Γ, x * g * x⁻¹ ∈ H) :
    H = ⊤ := by sorry

theorem surface_dichotomy_r_eq_one {r : ℕ} {k χ χ' : ℝ}
    (hr_pos : 1 ≤ r) (hk : 0 < k) (hχ : 0 < χ)
    (hgt : (2 / 3 : ℝ) * k * χ < χ')
    (hr2 : r = 2 → χ' ≤ (1 / 2 : ℝ) * k * χ)
    (hr3 : 3 ≤ r → χ' ≤ (2 / (r : ℝ)) * k * χ) :
    r = 1 := by sorry

theorem leading_exponential_match {J J' P P' ν ν' : ℝ} {k : ℕ}
    {ε ε' : ℕ → ℝ} (hk : 1 ≤ k)
    (hP : P ≠ 0) (hP' : P' ≠ 0) (hν : ν ≠ 0) (_hν' : ν' ≠ 0)
    (hν_lt : |ν| < 1) (hν'_lt : |ν'| < 1)
    (hε : Tendsto ε atTop (nhds 0)) (hε' : Tendsto ε' atTop (nhds 0))
    (heq : ∀ᶠ n : ℕ in atTop,
      J' + P' * ν' ^ n * (1 + ε' n) = J + P * (ν ^ k) ^ n * (1 + ε n)) :
    J' = J ∧ ν' = ν ^ k ∧ P' = P := by sorry

theorem surface_excursion_unique {Γ : Type*} [Group Γ] (G : SurfaceGeodesicCharts Γ)
    {v₁ v₂ : Γ} {c d : ℤ} (hrel : v₂ = G.β ^ c * v₁ * G.β ^ d) (hJ : G.J v₂ = G.J v₁) :
    d = -c ∧ v₂ = G.β ^ c * v₁ * G.β ^ (-c) := by sorry

theorem surface_first_or_second_kind {U : Type*}
    {X' Y' Xh Yh : U → ℝ} {ν lam mu : ℝ}
    (hX' : ∀ u, X' u ≠ 0) (hY' : ∀ u, Y' u ≠ 0)
    (hν : ν ≠ 0) (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hpair : ∀ u₁ u₂ : U, ∃ d : ℤ,
      X' u₁ * Y' u₂ = Xh u₁ * ν ^ d * Yh u₂ ∨
      X' u₁ * Y' u₂ = ν ^ (-d) * Xh u₂ * Yh u₁)
    (hclass : ∀ u : U,
      (Xh u = lam⁻¹ * X' u ∧ Yh u = lam * Y' u) ∨
      (Xh u = mu * Y' u ∧ Yh u = mu⁻¹ * X' u)) :
    (∀ u : U, ∃ d : ℤ, Xh u = ν ^ d * (lam⁻¹ * X' u) ∧ Yh u = ν ^ (-d) * (lam * Y' u)) ∨
    (∀ u : U, ∃ d : ℤ, Xh u = ν ^ d * (mu * Y' u) ∧ Yh u = ν ^ (-d) * (mu⁻¹ * X' u)) := by sorry

theorem zpow_tendsto_one_implies_eventually_zero {ν : ℝ} {c : ℕ → ℤ}
    (hν_ne : ν ≠ 0) (hν_lt : |ν| < 1)
    (hlim : Tendsto (fun i : ℕ => ν ^ (c i)) atTop (nhds 1)) :
    ∀ᶠ i : ℕ in atTop, c i = 0 := by sorry

theorem connected_subset_single_of_finite_disjoint_closed_dense
    {X ι : Type*} [TopologicalSpace X] [Nonempty X] (hconn : IsConnected (Set.univ : Set X))
    (K : ι → Set X) (hclosed : ∀ g, IsClosed (K g))
    (hdisj : Pairwise (fun g₁ g₂ => Disjoint (K g₁) (K g₂)))
    (S : Finset ι) (hdense : Dense (⋃ g ∈ S, K g)) :
    ∃ g ∈ S, (Set.univ : Set X) = K g := by sorry

theorem surface_two_arc_glue {Γ Γ' B B' : Type*}
    [Group Γ] [Group Γ'] [TopologicalSpace B] [TopologicalSpace B'] [T2Space B']
    (D : BoundaryEquivarianceData Γ Γ' B B')
    {a : Γ} {g₁ g₂ : Γ'} {A_minus A_inv : B} {A₁ A₂ : Set B}
    (hcov : A₁ ∪ A₂ ∪ {A_minus, A_inv} = Set.univ)
    (hA₁ : ∀ ζ ∈ A₁, D.F (D.act a ζ) = D.act' g₁ (D.F ζ))
    (hA₂ : ∀ ζ ∈ A₂, D.F (D.act a ζ) = D.act' g₂ (D.F ζ))
    (hacc1_m : A_minus ∈ closure A₁) (hacc2_m : A_minus ∈ closure A₂)
    (hacc1_i : A_inv ∈ closure A₁) (hacc2_i : A_inv ∈ closure A₂)
    (hno_fix : ∀ h : Γ', D.act' h (D.F A_minus) = D.F A_minus →
        D.act' h (D.F A_inv) = D.F A_inv → h = 1) :
    g₁ = g₂ ∧ ∀ ζ : B, D.F (D.act a ζ) = D.act' g₁ (D.F ζ) := by sorry

theorem map_theorem_isomorphism {Γ' Γ B' B C' C : Type*}
    [Group Γ'] [Group Γ] [TopologicalSpace B'] [TopologicalSpace B]
    (D : BoundaryEquivarianceData Γ' Γ B' B)
    (ρ_fun : Γ' → Γ)
    (hequi : ∀ a ζ, D.F (D.act a ζ) = D.act' (ρ_fun a) (D.F ζ))
    (L' : Γ' → ℝ) (L : Γ → ℝ)
    (hL_eq : ∀ a : Γ', a ≠ 1 → L (ρ_fun a) = L' a)
    (cls' : {a : Γ' // a ≠ 1} → C') (cls : {g : Γ // g ≠ 1} → C)
    (L_C' : C' → ℝ) (L_C : C → ℝ)
    (hcls'_len : ∀ a : {a : Γ' // a ≠ 1}, L_C' (cls' a) = L' a.1)
    (hcls_len : ∀ g : {g : Γ // g ≠ 1}, L_C (cls g) = L g.1)
    (hcls_conj : ∀ (g₁ g₂ : {g : Γ // g ≠ 1}),
      cls g₁ = cls g₂ → ∃ x : Γ, x * g₁.1 * x⁻¹ = g₂.1 ∨ x * g₁.1 * x⁻¹ = g₂.1⁻¹)
    (hcls'_conj_inv : ∀ (a₁ a₂ : {a : Γ' // a ≠ 1}),
      (∃ x : Γ', x * a₁.1 * x⁻¹ = a₂.1 ∨ x * a₁.1 * x⁻¹ = a₂.1⁻¹) → cls' a₁ = cls' a₂)
    (_hcls_surj : ∀ c : C, ∃ g : {g : Γ // g ≠ 1}, cls g = c)
    (hcls'_surj : Function.Surjective cls')
    (κ : C' → C) (hκ_surj : Function.Surjective κ) (hκ_len : ∀ c', L_C (κ c') = L_C' c')
    (hH2 : Function.Injective L_C)
    (hfin_idx : ∀ H : Subgroup Γ,
      (∀ g : Γ, ∃ x : Γ, x * g * x⁻¹ ∈ H) →
      (∃ _ : Finite (Γ ⧸ H), True)) :
    ∃ ρ : Γ' ≃* Γ,
      (∀ a : Γ', a ≠ 1 → L (ρ a) = L' a) ∧
      (∀ a : {a : Γ' // a ≠ 1}, κ (cls' a) = cls ⟨ρ a.1, (map_ne_one_iff ρ ρ.injective).mpr a.2⟩) ∧
      Function.Bijective κ := by sorry

theorem hd_dichotomy_case_r_ge_2 {d : ℕ} (hd : 1 ≤ d)
    (E : NonresonantEigenvalues d) {μ' : Fin d → ℂ}
    (hμ'_pos : ∀ j, 0 < ‖μ' j‖) {aL : ℝ} (haL : 0 < aL)
    (hμ'_low : ∀ j, aL ≤ -Real.log ‖μ' j‖)
    (p : Fin d → Fin d → ℕ) {N N₂ deg : ℕ}
    (hN : 1 ≤ N) (hN₂ : 1 ≤ N₂) (_hdeg : 1 ≤ deg)
    (hslope : (N₂ : ℝ) / (N : ℝ) ≤ (deg : ℝ) / 2)
    (hrel : ∀ l : Fin d, (∏ j : Fin d, (μ' j) ^ (p l j)) ^ N = (E.μ l) ^ N₂) :
    instabilitySum μ' + aL ≤ (deg : ℝ) * instabilitySum E.μ := by sorry

theorem hd_dichotomy_case_r_eq_1 {d : ℕ}
    (E : NonresonantEigenvalues d) {μ' : Fin d → ℂ}
    (hμ'_pos : ∀ j, 0 < ‖μ' j‖) {aL : ℝ} (haL : 0 < aL)
    (hμ'_low : ∀ j, aL ≤ -Real.log ‖μ' j‖)
    (p : Fin d → Fin d → ℕ) {deg : ℕ} (hdeg : 1 ≤ deg)
    (hrel : ∀ l : Fin d, ∏ j : Fin d, (μ' j) ^ (p l j) = (E.μ l) ^ deg) :
    (∃ σ : Equiv.Perm (Fin d),
      (∀ l : Fin d, μ' (σ l) = (E.μ l) ^ deg) ∧
      instabilitySum μ' = (deg : ℝ) * instabilitySum E.μ) ∨
    instabilitySum μ' + aL ≤ (deg : ℝ) * instabilitySum E.μ := by sorry

theorem hd_choice_pressure_selection {ι C' : Type*} {S_R : Finset ι}
    {pre : ι → C'} {χ : ι → ℝ} {χ' L' : C' → ℝ} {a R C : ℝ}
    (ha : 0 < a)
    (hpress : Real.exp (-1 - a * R / 4) ≤ ∑ c ∈ S_R, Real.exp (-χ c))
    (hvol : ∑ c ∈ S_R, Real.exp (-χ' (pre c)) ≤ 3 * C)
    (hlen : ∀ c ∈ S_R, R - 1 ≤ L' (pre c))
    (hR_large : 3 * C * Real.exp (-a * (R - 1)) < Real.exp (-1 - a * R / 4)) :
    ∃ c ∈ S_R, ¬ (χ' (pre c) + a * L' (pre c) ≤ χ c) := by sorry

theorem hd_single_slope_ge_one {d : ℕ} (E : NonresonantEigenvalues d)
    {l : Fin d} {N N₁ : ℕ} (hN : 1 ≤ N) (hN₁ : 1 ≤ N₁)
    (P : Fin d → ℕ)
    (heq : (E.μ l) ^ N₁ = (∏ j : Fin d, (E.μ j) ^ (P j)) ^ N) :
    N ∣ N₁ ∧ (1 : ℝ) ≤ (N₁ : ℝ) / (N : ℝ) := by sorry

theorem equiv_rel_union_univ {U : Type*} {r₁ r₂ : U → U → Prop}
    (h₁ : Equivalence r₁) (h₂ : Equivalence r₂)
    (hcov : ∀ u₁ u₂, r₁ u₁ u₂ ∨ r₂ u₁ u₂) :
    (∀ u₁ u₂, r₁ u₁ u₂) ∨ (∀ u₁ u₂, r₂ u₁ u₂) := by sorry

theorem hd_gLam_kind2_cancel {Γ : Type*} [Group Γ] (β v₁ v₂ : Γ) (c δ i : ℤ)
    (hv₁ : v₁ = β ^ c * v₂ * β ^ (c - δ)) :
    β ^ c * (v₂ * β ^ (i - δ) * v₁) * β ^ (i - (i - δ) - c) = v₁ * β ^ i * v₂ := by sorry

theorem pliss_exists_good_time {a : ℕ → ℝ} {a₀ S ε : ℝ} {T : ℕ}
    (ha : ∀ j, 0 ≤ a j) (ha₀ : 0 < a₀) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1) (_hT : 1 ≤ T)
    (hsum : ∑ j ∈ range T, a j ≤ S)
    (hslack : S / a₀ < ((Icc (max 1 (Nat.ceil ((1 - ε) * (T : ℝ)))) T).card : ℝ)) :
    ∃ T₁ : ℕ, 1 ≤ T₁ ∧ T₁ ≤ T ∧ (1 - ε) * (T : ℝ) ≤ (T₁ : ℝ) ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ T₁ → ∑ j ∈ Ico (T₁ - s) T₁, a j ≤ a₀ * (s : ℝ) := by sorry

theorem hullLadder_termination_and_contraction {a b γ ε T C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ a * ε / 4) (hT : 0 < T) (hC : 1 ≤ C)
    (hT_large : (4 / (a * ε)) * Real.log C ≤ T) :
    ∃ q : ℕ,
      (1 - ε) * T < hullLadder a b γ T q ∧
      (ε / 2) * T ≤ T - hullLadder a b γ T q ∧
      C * Real.exp (γ * T - a * (T - hullLadder a b γ T q)) ≤ 1 := by sorry

theorem hd_stay_oscillation_transfer {B B' : Type*}
    {G : B → B'} {p' : B' → ℝ}
    {ζ₀ ζ₂ : B} {C_dbl ρ osc_big osc_small osc_tgt : ℝ} {m : ℕ}
    (hC_pos : 0 < C_dbl) (hρ_pos : 0 < ρ)
    (hdiff_le : |p' (G ζ₂) - p' (G ζ₀)| ≤ osc_big)
    (hdbl : C_dbl⁻¹ * ρ ^ m * osc_big ≤ osc_small)
    (himg : osc_small ≤ osc_tgt) :
    |p' (G ζ₂) - p' (G ζ₀)| ≤ C_dbl * ρ ^ (-(m : ℤ)) * osc_tgt := by sorry

theorem exhaustion_single_piece {W ι : Type*}
    {Q : ℕ → Set W} {K : ι → Set W}
    (hmono : ∀ j, Q j ⊆ Q (j + 1))
    (hne : ∀ j, (Q j).Nonempty)
    (hcov : (⋃ j, Q j) = Set.univ)
    (hdisj : Pairwise (fun g₁ g₂ => Disjoint (K g₁) (K g₂)))
    (hpiece : ∀ j, ∃ g : ι, Q j ⊆ K g) :
    ∃ g : ι, K g = Set.univ := by sorry

theorem hd_equi_shift_eq_zero {ℓ Jv : ℝ} {e : ℤ} {L1 L2 : ℕ → ℝ}
    (hℓ : 0 < ℓ)
    (h1 : Tendsto (fun i : ℕ => L1 i - ((i : ℝ) * ℓ + Jv)) atTop (nhds 0))
    (h2 : Tendsto (fun i : ℕ => L2 i - (((i : ℝ) + (e : ℝ)) * ℓ + Jv)) atTop (nhds 0))
    (heq : ∀ᶠ i : ℕ in atTop, L1 i = L2 i) :
    e = 0 := by sorry

theorem hd_Ltwo_iteration {a u D : ℕ → ℝ} {P : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hu_nn : ∀ n, 0 ≤ u n) (hD_ge : ∀ n, 1 ≤ D n)
    (hstep : ∀ n, 2 ≤ n → a n ≤ D (n + 2) * a (n + 2) + u (n + 1))
    (hprod : ∀ j N, (∏ k ∈ range N, D (j + 2 * k + 2)) ≤ P)
    {j : ℕ} (hj : 2 ≤ j) (N : ℕ) :
    a j ≤ P * a (j + 2 * N) + P * ∑ k ∈ range N, u (j + 1 + 2 * k) := by sorry

theorem norm_le_norm_sub_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q p : E} (horth : inner ℝ q p = 0) :
    ‖q‖ ≤ ‖q - p‖ := by sorry

theorem hd_zeros_asymptotic_contradiction {lhs rhs : ℝ → ℝ} {c C₁ C₂ : ℝ}
    (hc : 0 < c)
    (heq : ∀ᶠ lam : ℝ in atTop, lhs lam = rhs lam)
    (hlow : ∀ᶠ lam : ℝ in atTop, c / lam - C₁ * (Real.log lam / lam ^ 2) ≤ lhs lam)
    (hup : ∀ᶠ lam : ℝ in atTop, rhs lam ≤ C₂ * (Real.log lam / lam ^ 2)) :
    False := by sorry

theorem focal_time_constant_of_complement_connected {X : Type*} [TopologicalSpace X]
    {s : X → ℝ} (hs : Continuous s)
    (hconn : ∀ s_star : ℝ, IsConnected {x : X | s x ≠ s_star} ∨ {x : X | s x ≠ s_star} = ∅) :
    ∀ x y : X, s x = s y := by sorry

theorem points_one_form_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ϖ : Fin d → ℝ} {J' : Fin d → E}
    (hind : ∀ i j : Fin d, i ≠ j →
      ∀ a b : ℝ, a • J' i + b • J' j = 0 → a = 0 ∧ b = 0)
    (hsym : ∀ i j : Fin d, ϖ j • J' i = ϖ i • J' j) :
    ∀ i : Fin d, ϖ i = 0 := by sorry

theorem spherical_jacobian_ae_eq_one {X : Type*} [MeasurableSpace X] {d : ℕ} (hd : 1 ≤ d)
    (D : SphericalJacobianData X d) :
    ∀ᵐ x ∂D.μ, D.r x = 1 := by sorry

theorem spherical_jacobian_eq_one_everywhere {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : ℕ} (hd : 1 ≤ d) (D : SphericalJacobianData X d)
    (hr_cont : Continuous D.r)
    (hfull : ∀ U : Set X, IsOpen U → U.Nonempty → D.μ U ≠ 0) :
    ∀ x : X, D.r x = 1 := by sorry

end GenericLengthSpectrum

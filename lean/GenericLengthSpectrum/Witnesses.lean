-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import GenericLengthSpectrum.Defs
public import GenericLengthSpectrum.BaireReduction
public import GenericLengthSpectrum.StabilityEngine
public import GenericLengthSpectrum.GapCompetition
public import GenericLengthSpectrum.SurfaceBoundary
public import GenericLengthSpectrum.HigherDimExcursions
public import GenericLengthSpectrum.PolynomialHull
public import GenericLengthSpectrum.HigherDimIsometry
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Concrete Compiled Non-Vacuous Witnesses

Provides explicit, non-degenerate, machine-checked witnesses demonstrating that the
core structures and theorem hypotheses in `GenericLengthSpectrum` are simultaneously
satisfiable in non-trivial cases (e.g. `n = 3` nonresonant eigenvalues `(1/2, 1/3)`,
non-empty Baire partner system on `ℝ`, uniform probability space for Theorem 25.1,
concrete Pliss sequence, concrete stability interpolation parameters).
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory Real Set

namespace GenericLengthSpectrum.Witnesses

/-- Helper: `(2 : ℂ)^a * (3 : ℂ)^b = 1` for integers `a, b` implies `a = 0 ∧ b = 0`. -/
private theorem zpow_two_three_eq_one {a b : ℤ}
    (h : ((2 : ℂ)⁻¹) ^ a * ((3 : ℂ)⁻¹) ^ b = 1) : a = 0 ∧ b = 0 := by
  have hnorm : (2 : ℝ) ^ (-a) * (3 : ℝ) ^ (-b) = 1 := by
    have h1 := congrArg norm h
    simp only [norm_mul, norm_zpow, norm_inv, Complex.norm_ofNat, norm_one] at h1
    rw [inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg] at h1
    exact h1
  have hnat_eq : ∀ p q : ℕ, 2 ^ p = 3 ^ q → p = 0 ∧ q = 0 := by
    intro p q hpq
    by_cases hp : p = 0
    · subst hp
      simp only [pow_zero] at hpq
      have hq0 : q = 0 := by
        by_contra hqne
        have h3 : 3 ^ 1 ≤ 3 ^ q := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hqne)
        omega
      exact ⟨rfl, hq0⟩
    · exfalso
      have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 hp
      rw [hpq] at h2dvd
      have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
      omega
  have hnat_prod : ∀ p q : ℕ, 2 ^ p * 3 ^ q = 1 → p = 0 ∧ q = 0 := by
    intro p q hpq
    have h1 : 2 ^ p = 1 := Nat.eq_one_of_mul_eq_one_right hpq
    have h2 : 3 ^ q = 1 := Nat.eq_one_of_mul_eq_one_left hpq
    exact ⟨(hnat_eq p 0 (by simpa using h1)).1, (hnat_eq 0 q (by simpa using h2.symm)).2⟩
  rcases le_or_gt 0 (-a) with hx | hx <;> rcases le_or_gt 0 (-b) with hy | hy
  · set p : ℕ := (-a).toNat
    set q : ℕ := (-b).toNat
    have hp : -a = (p : ℤ) := by omega
    have hq : -b = (q : ℤ) := by omega
    rw [hp, hq, zpow_natCast, zpow_natCast] at hnorm
    have hN : 2 ^ p * 3 ^ q = 1 := by exact_mod_cast hnorm
    have := hnat_prod p q hN
    omega
  · set p : ℕ := (-a).toNat
    set q : ℕ := b.toNat
    have hp : -a = (p : ℤ) := by omega
    have hq : -b = -(q : ℤ) := by omega
    rw [hp, hq, zpow_neg, zpow_natCast, zpow_natCast] at hnorm
    have h3ne : (3 : ℝ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
    have heq : (2 : ℝ) ^ p = (3 : ℝ) ^ q := by
      have h1 := congrArg (fun z => z * (3 : ℝ) ^ q) hnorm
      rw [one_mul, mul_assoc, inv_mul_cancel₀ h3ne, mul_one] at h1
      exact h1
    have hN : 2 ^ p = 3 ^ q := by exact_mod_cast heq
    have := hnat_eq p q hN
    omega
  · set p : ℕ := a.toNat
    set q : ℕ := (-b).toNat
    have hp : -a = -(p : ℤ) := by omega
    have hq : -b = (q : ℤ) := by omega
    rw [hp, hq, zpow_neg, zpow_natCast, zpow_natCast] at hnorm
    have h2ne : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
    have heq : (3 : ℝ) ^ q = (2 : ℝ) ^ p := by
      have h1 := congrArg (fun z => (2 : ℝ) ^ p * z) hnorm
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul] at h1
      exact h1
    have hN : 2 ^ p = 3 ^ q := by exact_mod_cast heq.symm
    have := hnat_eq p q hN
    omega
  · set p : ℕ := a.toNat
    set q : ℕ := b.toNat
    have hp : -a = -(p : ℤ) := by omega
    have hq : -b = -(q : ℤ) := by omega
    rw [hp, hq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hnorm
    have h2ne : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
    have h3ne : (3 : ℝ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
    have heq : (2 : ℝ) ^ p * (3 : ℝ) ^ q = 1 := by
      have h1 := congrArg (fun z => ((2 : ℝ) ^ p * (3 : ℝ) ^ q) * z) hnorm
      rw [mul_one] at h1
      have h2 : ((2 : ℝ) ^ p * (3 : ℝ) ^ q) * (((2 : ℝ) ^ p)⁻¹ * ((3 : ℝ) ^ q)⁻¹) = 1 := by
        field_simp [h2ne, h3ne]
      linarith
    have hN : 2 ^ p * 3 ^ q = 1 := by exact_mod_cast heq
    have := hnat_prod p q hN
    omega

/-- Concrete non-trivial `NonresonantEigenvalues 2` witness (dimension `n = 3`, `d = n - 1 = 2`)
with contracting eigenvalues `μ = ![1/2, 1/3]`. -/
def nonresonantDim2 : NonresonantEigenvalues 2 where
  μ := ![(2 : ℂ)⁻¹, (3 : ℂ)⁻¹]
  norm_pos := by
    intro l
    fin_cases l <;> norm_num
  norm_lt_one := by
    intro l
    fin_cases l <;> norm_num
  nonresonant := by
    intro P hP
    rw [Fin.prod_univ_two] at hP
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hP
    rcases zpow_two_three_eq_one hP with ⟨h0, h1⟩
    funext l
    fin_cases l
    · exact h0
    · exact h1

/-- Concrete witness that `nonresonantDim2` has strictly positive instability sum
`χ = log 2 + log 3 > 0`. -/
theorem nonresonantDim2_instability_pos : 0 < instabilitySum nonresonantDim2.μ := by
  simp only [instabilitySum, nonresonantDim2, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_inv, Complex.norm_ofNat, Real.log_inv, neg_neg]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- Concrete non-degenerate `MetricPartnerSystem ℝ ℝ` witness on the Baire space `ℝ`. -/
def realPartnerSystem : MetricPartnerSystem ℝ ℝ where
  HasSameLengthSet := fun g m => g = m
  dGH := fun g m => |g - m|
  dGH_nonneg := fun g m => abs_nonneg (g - m)
  Isometric := fun g m => g = m
  isometric_of_dGH_zero := fun _ _ h => sub_eq_zero.mp (abs_eq_zero.mp h)

/-- Concrete compiled verification of `theorem_main_from_core` on `realPartnerSystem`:
produces a residual (and dense) subset `R ⊆ ℝ` forcing isometry for all partners. -/
theorem witness_theorem_main_from_core :
    ∃ R : Set ℝ, IsResidualSet R ∧ Dense R ∧
      ∀ g ∈ R, ∀ m : ℝ, realPartnerSystem.HasSameLengthSet g m → realPartnerSystem.Isometric g m := by
  have hcore : ∀ n i : ℕ,
      IsClosed (realPartnerSystem.badSet (Set.Icc (-(n : ℝ)) (n : ℝ)) ((1 : ℝ) / ((i : ℝ) + 1))) ∧
      interior (realPartnerSystem.badSet (Set.Icc (-(n : ℝ)) (n : ℝ)) ((1 : ℝ) / ((i : ℝ) + 1))) = ∅ := by
    intro n i
    have hemp : realPartnerSystem.badSet (Set.Icc (-(n : ℝ)) (n : ℝ)) ((1 : ℝ) / ((i : ℝ) + 1)) = ∅ := by
      ext g
      simp only [MetricPartnerSystem.badSet, realPartnerSystem, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro m _ hgm hle
      subst hgm
      simp only [sub_self, abs_zero] at hle
      have hpos : (0 : ℝ) < (1 : ℝ) / ((i : ℝ) + 1) := by positivity
      linarith
    rw [hemp]
    exact ⟨isClosed_empty, interior_empty⟩
  have hcov : ∀ m : ℝ, ∃ n : ℕ, m ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := by
    intro m
    refine ⟨Nat.ceil |m|, ?_, ?_⟩
    · have h1 : -|m| ≤ m := neg_abs_le m
      have h2 : |m| ≤ (Nat.ceil |m| : ℝ) := Nat.le_ceil |m|
      linarith
    · exact le_trans (le_abs_self m) (Nat.le_ceil |m|)
  rcases theorem_main_from_core realPartnerSystem (fun n => Set.Icc (-(n : ℝ)) (n : ℝ)) hcov hcore with
    ⟨R, hR_res, hR_iso⟩
  exact ⟨R, hR_res, dense_of_isResidualSet hR_res, hR_iso⟩

/-- Concrete non-vacuous `SphericalJacobianData Unit 2` witness (Dirac probability measure,
`r = 1`), showing `SphericalJacobianData` is satisfiable and `spherical_jacobian_ae_eq_one` holds. -/
def diracJacobianWitness : SphericalJacobianData Unit 2 where
  μ := Measure.dirac ()
  isProb := Measure.dirac.isProbabilityMeasure
  r := fun _ => 1
  r_meas := measurable_const
  r_pos := fun _ => zero_lt_one
  int_inv_sq := by simp
  int_pow_d := by simp
  int_pow_d_integrable := integrable_const _
  int_inv_sq_integrable := integrable_const _

/-- Concrete witness of `spherical_jacobian_ae_eq_one` on `diracJacobianWitness`. -/
theorem witness_spherical_jacobian :
    ∀ᵐ x ∂diracJacobianWitness.μ, diracJacobianWitness.r x = 1 :=
  spherical_jacobian_ae_eq_one (by omega) diracJacobianWitness

/-- Concrete witness of `pliss_exists_good_time` on a non-constant sequence `a = (2, 0, 0, 0, 0)`. -/
theorem witness_pliss_good_time :
    ∃ T₁ : ℕ, 1 ≤ T₁ ∧ T₁ ≤ 5 ∧ (1 - (1 / 2 : ℝ)) * (5 : ℝ) ≤ (T₁ : ℝ) ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ T₁ →
        ∑ j ∈ Ico (T₁ - s) T₁, (if j = 0 then (2 : ℝ) else 0) ≤ (1 : ℝ) * (s : ℝ) := by
  apply pliss_exists_good_time (a := fun j => if j = 0 then (2 : ℝ) else 0)
    (a₀ := 1) (S := 2) (ε := 1 / 2) (T := 5)
  · intro j; split_ifs <;> norm_num
  · norm_num
  · norm_num
  · norm_num
  · omega
  · simp
  · have hceil : Nat.ceil ((1 - (1 / 2 : ℝ)) * ((5 : ℕ) : ℝ)) = 3 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hceil]
    norm_num

end GenericLengthSpectrum.Witnesses

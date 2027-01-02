-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import GenericLengthSpectrum.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Part II: Higher-Dimensional Excursions, Nonresonance Matrix, and `Λ` (Sections 18–22)

Proves the algebraic, matrix-theoretic, pressure-comparison, and equivalence-relation cores
of Part II (`n ≥ 3`):
1. **Proposition 21.3 (`hd-dichotomy`)**:
   - Nonresonance of `μ` forces any nonnegative integer exponent matrix `(p_{lj})` satisfying
     `∏_j (μ'_j)^{p_{lj}} = μ_l^M` (`M ≥ 1`) to have no nonzero integer vector in its left kernel,
     hence to be invertible over `ℚ`, hence every column has sum `≥ 1`.
   - Case `r ≥ 2`: with slope `N'₂ / N ≤ p / 2`, we prove `χ(β^p) ≥ 2 χ(β') ≥ χ(β') + a L(β')`.
   - Case `r = 1`: either some column sum is `≥ 2` (yielding `χ(β^p) ≥ χ(β') + a L(β')`),
     or every column sum equals `1`, forcing `(p_{lj})` to be a permutation matrix so
     `{μ'_j} = {μ_l^p}` up to permutation and `χ(β^p) = χ(β')`.
2. **Lemma 21.4 (`hd-choice`)**:
   - Pressure-volume inequality: if `∑_{c ∈ S_R} exp(-χ c) ≥ exp(-1 - a R / 4)`,
     `∑_{c ∈ S_R} exp(-χ' (pre c)) ≤ 3 C`, and `L(pre c) ≥ R - 1`, then for sufficiently large `R`
     there exists `c ∈ S_R` for which `χ c ≥ χ' (pre c) + a L(pre c)` fails (yielding (H4)).
3. **Proposition 22.1 (`hd-single`)**:
   - Ruling out `r ≥ 2`: from `μ_l^{N'₁} = μ^{N P}` and nonresonance, `N P = N'₁ e_l`,
     forcing `N'₁ / N` and `N'₂ / N` to be positive integers whose sum is `≤ 2`, hence both `= 1`,
     contradicting `r + 1 ≥ 3` stays whose sum is `≤ 2i + O(1)` with all stays tending to `∞`.
4. **Proposition 22.2 (`hd-gLam`)**:
   - Pure equivalence-relation covering theorem: if `r₁, r₂` are two equivalence relations on `U`
     covering `U × U`, then one of them is the universal relation!
   - Step 3 (`hd-gkind2` cancellation): from `v₁ = β^c v₂ β^e`, `e = c - δ`, and `k = i - δ`,
     the exact group identity `v₁ * β^(δ-c) * β^(i-δ) * v₁ * β^(δ-c) = v₁ * β^i * v₂` holds!
-/

@[expose] public section
noncomputable section

open Finset Matrix Real

namespace GenericLengthSpectrum

/-! ## 1. Proposition 21.3 (`hd-dichotomy`): Nonresonance Matrix Invertibility & Jacobian Bounds -/

/-- Left-kernel nonvanishing from nonresonance (Proposition 21.3):
Let `E : NonresonantEigenvalues d`, let `μ' : Fin d → ℂ` be nonzero target eigenvalues,
let `p : Fin d → Fin d → ℕ`, and let `M : ℕ` with `M ≥ 1` satisfy
`∏ j, (μ' j) ^ (p l j) = (E.μ l) ^ M` for every `l : Fin d`.
Then for every `P : Fin d → ℤ`, `(∀ j, ∑ l, P l * (p l j : ℤ) = 0) → P = 0`. -/
theorem nonresonant_matrix_left_ker_eq_zero {d : ℕ}
    (E : NonresonantEigenvalues d) {μ' : Fin d → ℂ} (hμ'_ne : ∀ j, μ' j ≠ 0)
    (p : Fin d → Fin d → ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hrel : ∀ l : Fin d, ∏ j : Fin d, (μ' j) ^ (p l j) = (E.μ l) ^ M)
    (P : Fin d → ℤ) (hker : ∀ j : Fin d, ∑ l : Fin d, P l * (p l j : ℤ) = 0) :
    P = 0 := by
  -- Compute ∏ l, (E.μ l) ^ ((M : ℤ) * P l) = 1
  have hprod1 : ∏ l : Fin d, (E.μ l) ^ ((M : ℤ) * P l) = 1 := by
    calc ∏ l : Fin d, (E.μ l) ^ ((M : ℤ) * P l)
        = ∏ l : Fin d, ((E.μ l) ^ M) ^ (P l) := by
            refine Finset.prod_congr rfl (fun l _ => ?_)
            rw [← zpow_natCast (E.μ l) M, ← zpow_mul]
      _ = ∏ l : Fin d, (∏ j : Fin d, (μ' j) ^ (p l j)) ^ (P l) := by
            refine Finset.prod_congr rfl (fun l _ => by rw [hrel l])
      _ = ∏ l : Fin d, ∏ j : Fin d, ((μ' j) ^ (p l j)) ^ (P l) := by
            refine Finset.prod_congr rfl (fun l _ => (Finset.prod_zpow _ _ _).symm)
      _ = ∏ j : Fin d, ∏ l : Fin d, (μ' j) ^ (P l * (p l j : ℤ)) := by
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl (fun j _ => Finset.prod_congr rfl (fun l _ => ?_))
            rw [← zpow_natCast (μ' j) (p l j), ← zpow_mul, mul_comm]
      _ = ∏ j : Fin d, (μ' j) ^ (∑ l : Fin d, P l * (p l j : ℤ)) := by
            refine Finset.prod_congr rfl (fun j _ => ?_)
            have hsum_zpow : ∀ (s : Finset (Fin d)) (f : Fin d → ℤ),
                ∏ l ∈ s, (μ' j) ^ (f l) = (μ' j) ^ (∑ l ∈ s, f l) := by
              intro s f
              induction s using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih =>
                rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (hμ'_ne j)]
            exact hsum_zpow Finset.univ (fun l => P l * (p l j : ℤ))
      _ = ∏ j : Fin d, (μ' j) ^ (0 : ℤ) := by
            refine Finset.prod_congr rfl (fun j _ => by rw [hker j])
      _ = 1 := by simp
  have hMP0 : (fun l => (M : ℤ) * P l) = 0 := E.nonresonant (fun l => (M : ℤ) * P l) hprod1
  funext l
  have h1 : (M : ℤ) * P l = 0 := congrFun hMP0 l
  have hMne : (M : ℤ) ≠ 0 := by omega
  exact (mul_eq_zero.mp h1).resolve_left hMne

/-- Every column of an integer matrix with trivial `ℤ`-left-kernel has a nonzero entry
(in fact, a nonnegative matrix with trivial `ℤ`-left-kernel has every column sum `≥ 1`). -/
theorem col_sum_ge_one_of_left_ker_zero {d : ℕ} (p : Fin d → Fin d → ℕ)
    (hker : ∀ P : Fin d → ℤ, (∀ j : Fin d, ∑ l : Fin d, P l * (p l j : ℤ) = 0) → P = 0) :
    ∀ j : Fin d, 1 ≤ ∑ l : Fin d, p l j := by
  -- Actually prove the rational matrix M_rat = (p l j : ℚ) has det ≠ 0,
  -- hence no zero column!
  let A : Matrix (Fin d) (Fin d) ℚ := Matrix.of (fun l j => (p l j : ℚ))
  have hdet_ne : A.det ≠ 0 := by
    intro hdet0
    -- By Matrix.exists_vecMul_eq_zero_iff (or transpose), there exists a nonzero v : Fin d → ℚ
    -- with v ᵥ* A = 0
    have hdetT : Aᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetT with ⟨v, hv_ne, hv0⟩
    -- Clear denominators of v : Fin d → ℚ to obtain a nonzero P : Fin d → ℤ
    let D : ℕ := ∏ l : Fin d, (v l).den
    have hD_pos : 0 < D := Finset.prod_pos (fun l _ => (v l).pos)
    let P : Fin d → ℤ := fun l => (v l).num * ((D / (v l).den : ℕ) : ℤ)
    have hP_rat : ∀ l : Fin d, (P l : ℚ) = (D : ℚ) * v l := by
      intro l
      have hdvd : (v l).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
      have hdiv : ((D / (v l).den : ℕ) : ℚ) * ((v l).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat : ((v l).num : ℚ) / ((v l).den : ℚ) = v l := Rat.num_div_den (v l)
      have hden_ne : ((v l).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v l).den_nz
      calc (P l : ℚ)
          = ((v l).num : ℚ) * ((D / (v l).den : ℕ) : ℚ) := by
              simp only [P, Int.cast_mul, Int.cast_natCast]
        _ = ((v l).num : ℚ) / ((v l).den : ℚ) * (((D / (v l).den : ℕ) : ℚ) * ((v l).den : ℚ)) := by
            rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hden_ne]
        _ = v l * (D : ℚ) := by rw [hrat, hdiv]
        _ = (D : ℚ) * v l := mul_comm _ _
    have hP_ker : ∀ j : Fin d, ∑ l : Fin d, P l * (p l j : ℤ) = 0 := by
      intro j
      have hq : ((∑ l : Fin d, P l * (p l j : ℤ) : ℤ) : ℚ) = 0 := by
        push_cast
        have h1 : ∑ l : Fin d, (P l : ℚ) * (p l j : ℚ) =
            (D : ℚ) * ∑ l : Fin d, (p l j : ℚ) * v l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [hP_rat l]; ring
        rw [h1]
        have h2 : ∑ l : Fin d, (p l j : ℚ) * v l = (Aᵀ *ᵥ v) j := by
          simp [Matrix.mulVec, dotProduct, A, Matrix.transpose_apply]
        rw [h2, hv0, Pi.zero_apply, mul_zero]
      exact_mod_cast hq
    have hP0 : P = 0 := hker P hP_ker
    apply hv_ne
    funext l
    have hPl0 : (P l : ℚ) = 0 := by rw [congrFun hP0 l]; simp
    rw [hP_rat l] at hPl0
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    exact (mul_eq_zero.mp hPl0).resolve_left hD_ne
  -- A matrix with det ≠ 0 has no zero column
  intro j
  by_contra hlt
  have hsum0 : ∑ l : Fin d, p l j = 0 := by omega
  have hcol0 : ∀ l : Fin d, p l j = 0 := fun l =>
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hsum0.le)
  have hAcol0 : ∀ l : Fin d, A l j = 0 := fun l => by simp [A, hcol0 l]
  exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero j hAcol0)

/-- Exact Jacobian identity from the eigenvalue product relation:
if `∏ j, (μ' j) ^ (p l j) = (E.μ l) ^ M`, then
`M * instabilitySum E.μ = ∑ j, (∑ l, p l j : ℝ) * (-log ‖μ' j‖)`. -/
theorem instabilitySum_eq_weighted_col_sum {d : ℕ}
    (E : NonresonantEigenvalues d) {μ' : Fin d → ℂ} (hμ'_pos : ∀ j, 0 < ‖μ' j‖)
    (p : Fin d → Fin d → ℕ) (M : ℕ)
    (hrel : ∀ l : Fin d, ∏ j : Fin d, (μ' j) ^ (p l j) = (E.μ l) ^ M) :
    (M : ℝ) * instabilitySum E.μ =
      ∑ j : Fin d, ((∑ l : Fin d, p l j : ℕ) : ℝ) * (-Real.log ‖μ' j‖) := by
  have hlog : ∀ l : Fin d,
      (M : ℝ) * (-Real.log ‖E.μ l‖) = ∑ j : Fin d, (p l j : ℝ) * (-Real.log ‖μ' j‖) := by
    intro l
    have hnorm : ∏ j : Fin d, ‖μ' j‖ ^ (p l j) = ‖E.μ l‖ ^ M := by
      have h1 := congrArg norm (hrel l)
      simpa [norm_prod, norm_pow] using h1
    have hlog_eq := congrArg Real.log hnorm
    rw [Real.log_prod (fun j _ => pow_ne_zero _ (hμ'_pos j).ne'),
      Real.log_pow] at hlog_eq
    have h2 : ∑ j : Fin d, Real.log (‖μ' j‖ ^ (p l j)) =
        ∑ j : Fin d, (p l j : ℝ) * Real.log ‖μ' j‖ :=
      Finset.sum_congr rfl (fun j _ => Real.log_pow _ _)
    rw [h2] at hlog_eq
    calc (M : ℝ) * (-Real.log ‖E.μ l‖) = -((M : ℝ) * Real.log ‖E.μ l‖) := by ring
      _ = -(∑ j : Fin d, (p l j : ℝ) * Real.log ‖μ' j‖) := by rw [hlog_eq]
      _ = ∑ j : Fin d, (p l j : ℝ) * (-Real.log ‖μ' j‖) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun j _ => by ring)
  calc (M : ℝ) * instabilitySum E.μ
      = ∑ l : Fin d, (M : ℝ) * (-Real.log ‖E.μ l‖) := by
          simp only [instabilitySum, Finset.mul_sum]
    _ = ∑ l : Fin d, ∑ j : Fin d, (p l j : ℝ) * (-Real.log ‖μ' j‖) :=
          Finset.sum_congr rfl (fun l _ => hlog l)
    _ = ∑ j : Fin d, ∑ l : Fin d, (p l j : ℝ) * (-Real.log ‖μ' j‖) := Finset.sum_comm
    _ = ∑ j : Fin d, ((∑ l : Fin d, p l j : ℕ) : ℝ) * (-Real.log ‖μ' j‖) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.sum_mul, Nat.cast_sum]

/-- **Proposition 21.3 (`hd-dichotomy`), Case `r ≥ 2`**:
If `(∏ j, (μ' j)^(p l j))^N = (E.μ l)^N₂` with `1 ≤ N`, `1 ≤ N₂`, `1 ≤ deg`, `N₂ / N ≤ deg / 2`,
and `-log ‖μ' j‖ ≥ aL > 0` for all `j` (with `d ≥ 1`), then
`deg * instabilitySum E.μ ≥ 2 * instabilitySum μ' ≥ instabilitySum μ' + aL`. -/
theorem hd_dichotomy_case_r_ge_2 {d : ℕ} (hd : 1 ≤ d)
    (E : NonresonantEigenvalues d) {μ' : Fin d → ℂ}
    (hμ'_pos : ∀ j, 0 < ‖μ' j‖) {aL : ℝ} (haL : 0 < aL)
    (hμ'_low : ∀ j, aL ≤ -Real.log ‖μ' j‖)
    (p : Fin d → Fin d → ℕ) {N N₂ deg : ℕ}
    (hN : 1 ≤ N) (hN₂ : 1 ≤ N₂) (_hdeg : 1 ≤ deg)
    (hslope : (N₂ : ℝ) / (N : ℝ) ≤ (deg : ℝ) / 2)
    (hrel : ∀ l : Fin d, (∏ j : Fin d, (μ' j) ^ (p l j)) ^ N = (E.μ l) ^ N₂) :
    instabilitySum μ' + aL ≤ (deg : ℝ) * instabilitySum E.μ := by
  have hμ'_ne : ∀ j, μ' j ≠ 0 := fun j => norm_ne_zero_iff.mp (hμ'_pos j).ne'
  -- Rewrite (∏ j, (μ' j)^(p l j))^N = ∏ j, (μ' j)^(N * p l j)
  let q : Fin d → Fin d → ℕ := fun l j => N * p l j
  have hrel_q : ∀ l : Fin d, ∏ j : Fin d, (μ' j) ^ (q l j) = (E.μ l) ^ N₂ := by
    intro l
    rw [← hrel l, ← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun j _ => by simp only [q]; rw [mul_comm, pow_mul])
  have hker_q := nonresonant_matrix_left_ker_eq_zero E hμ'_ne q hN₂ hrel_q
  have hker_p : ∀ P : Fin d → ℤ, (∀ j : Fin d, ∑ l : Fin d, P l * (p l j : ℤ) = 0) → P = 0 := by
    intro P hP
    apply hker_q P
    intro j
    have h1 : ∑ l : Fin d, P l * (q l j : ℤ) = (N : ℤ) * ∑ l : Fin d, P l * (p l j : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by simp only [q, Nat.cast_mul]; ring)
    rw [h1, hP j, mul_zero]
  have hcol := col_sum_ge_one_of_left_ker_zero p hker_p
  have hid := instabilitySum_eq_weighted_col_sum E hμ'_pos q N₂ hrel_q
  have hge_chi' : (N : ℝ) * instabilitySum μ' ≤ (N₂ : ℝ) * instabilitySum E.μ := by
    rw [hid]
    simp only [instabilitySum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hsum_q : ((∑ l : Fin d, q l j : ℕ) : ℝ) = (N : ℝ) * ((∑ l : Fin d, p l j : ℕ) : ℝ) := by
      have : ∑ l : Fin d, q l j = N * ∑ l : Fin d, p l j := by
        simp only [q, Finset.mul_sum]
      rw [this, Nat.cast_mul]
    rw [hsum_q]
    have hc1 : (1 : ℝ) ≤ ((∑ l : Fin d, p l j : ℕ) : ℝ) := by exact_mod_cast hcol j
    have hx_nn : 0 ≤ -Real.log ‖μ' j‖ := le_trans haL.le (hμ'_low j)
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hNx : 0 ≤ (N : ℝ) * (-Real.log ‖μ' j‖) := mul_nonneg hN_nn hx_nn
    have hmul : (N : ℝ) * (-Real.log ‖μ' j‖) ≤
        ((∑ l : Fin d, p l j : ℕ) : ℝ) * ((N : ℝ) * (-Real.log ‖μ' j‖)) :=
      le_mul_of_one_le_left hNx hc1
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2N₂ : 2 * (N₂ : ℝ) ≤ (deg : ℝ) * (N : ℝ) := by
    have := (div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)).mp hslope
    linarith
  have hchi'_ge_aL : aL ≤ instabilitySum μ' := by
    let j0 : Fin d := ⟨0, by omega⟩
    have h1 : -Real.log ‖μ' j0‖ ≤ ∑ j : Fin d, -Real.log ‖μ' j‖ :=
      Finset.single_le_sum (fun j _ => le_trans haL.le (hμ'_low j)) (Finset.mem_univ j0)
    exact le_trans (hμ'_low j0) h1
  have hchi_nn : 0 ≤ instabilitySum E.μ := by
    apply Finset.sum_nonneg
    intro l _
    have := Real.log_nonpos (E.norm_pos l).le (E.norm_lt_one l).le
    linarith
  have h2chi : 2 * instabilitySum μ' ≤ (deg : ℝ) * instabilitySum E.μ := by
    have hNmul : (N : ℝ) * (2 * instabilitySum μ') ≤ (N : ℝ) * ((deg : ℝ) * instabilitySum E.μ) := by
      have h1 : (N : ℝ) * (2 * instabilitySum μ') = 2 * ((N : ℝ) * instabilitySum μ') := by ring
      have h2 : 2 * ((N : ℝ) * instabilitySum μ') ≤ 2 * ((N₂ : ℝ) * instabilitySum E.μ) := by linarith
      have h3 : 2 * ((N₂ : ℝ) * instabilitySum E.μ) = (2 * (N₂ : ℝ)) * instabilitySum E.μ := by ring
      have h4 : (2 * (N₂ : ℝ)) * instabilitySum E.μ ≤ ((deg : ℝ) * (N : ℝ)) * instabilitySum E.μ :=
        mul_le_mul_of_nonneg_right h2N₂ hchi_nn
      linarith
    exact le_of_mul_le_mul_left hNmul hN_pos
  linarith

/-- **Proposition 21.3 (`hd-dichotomy`), Case `r = 1`**:
If `∏ j, (μ' j)^(p l j) = (E.μ l)^deg` (`1 ≤ deg`) and `-log ‖μ' j‖ ≥ aL > 0` for all `j`,
then EITHER:
- `(a)` `(p l j)` is a permutation matrix, so there exists `σ : Equiv.Perm (Fin d)` with
  `μ' (σ l) = (E.μ l) ^ deg` for all `l` and `instabilitySum μ' = deg * instabilitySum E.μ`, OR
- `(b)` `instabilitySum μ' + aL ≤ deg * instabilitySum E.μ`. -/
theorem hd_dichotomy_case_r_eq_1 {d : ℕ}
    (E : NonresonantEigenvalues d) {μ' : Fin d → ℂ}
    (hμ'_pos : ∀ j, 0 < ‖μ' j‖) {aL : ℝ} (haL : 0 < aL)
    (hμ'_low : ∀ j, aL ≤ -Real.log ‖μ' j‖)
    (p : Fin d → Fin d → ℕ) {deg : ℕ} (hdeg : 1 ≤ deg)
    (hrel : ∀ l : Fin d, ∏ j : Fin d, (μ' j) ^ (p l j) = (E.μ l) ^ deg) :
    (∃ σ : Equiv.Perm (Fin d),
      (∀ l : Fin d, μ' (σ l) = (E.μ l) ^ deg) ∧
      instabilitySum μ' = (deg : ℝ) * instabilitySum E.μ) ∨
    instabilitySum μ' + aL ≤ (deg : ℝ) * instabilitySum E.μ := by
  have hμ'_ne : ∀ j, μ' j ≠ 0 := fun j => norm_ne_zero_iff.mp (hμ'_pos j).ne'
  have hker := nonresonant_matrix_left_ker_eq_zero E hμ'_ne p hdeg hrel
  have hcol := col_sum_ge_one_of_left_ker_zero p hker
  have hid := instabilitySum_eq_weighted_col_sum E hμ'_pos p deg hrel
  by_cases hgt : ∃ j₀ : Fin d, 2 ≤ ∑ l : Fin d, p l j₀
  · -- Case (b): some column sum is ≥ 2
    right
    rcases hgt with ⟨j₀, hj₀⟩
    rw [hid]
    have hdiff : aL ≤ ∑ j : Fin d, (((∑ l : Fin d, p l j : ℕ) : ℝ) - 1) * (-Real.log ‖μ' j‖) := by
      have hterm_nn : ∀ j : Fin d, 0 ≤ (((∑ l : Fin d, p l j : ℕ) : ℝ) - 1) * (-Real.log ‖μ' j‖) := by
        intro j
        have hc1 : (1 : ℝ) ≤ ((∑ l : Fin d, p l j : ℕ) : ℝ) := by exact_mod_cast hcol j
        have hx : 0 ≤ -Real.log ‖μ' j‖ := le_trans haL.le (hμ'_low j)
        nlinarith
      have hsingle := Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ j₀)
      have hc2 : (2 : ℝ) ≤ ((∑ l : Fin d, p l j₀ : ℕ) : ℝ) := by exact_mod_cast hj₀
      have hx0 := hμ'_low j₀
      nlinarith
    have hrewrite : ∑ j : Fin d, (((∑ l : Fin d, p l j : ℕ) : ℝ) - 1) * (-Real.log ‖μ' j‖) =
        (∑ j : Fin d, ((∑ l : Fin d, p l j : ℕ) : ℝ) * (-Real.log ‖μ' j‖)) - instabilitySum μ' := by
      simp only [instabilitySum, sub_mul, one_mul, Finset.sum_sub_distrib]
    linarith
  · -- Case (a): every column sum is exactly 1, so p is a permutation matrix
    left
    push Not at hgt
    have hcol1 : ∀ j : Fin d, ∑ l : Fin d, p l j = 1 := fun j =>
      le_antisymm (Nat.lt_succ_iff.mp (hgt j)) (hcol j)
    -- For each j, there is a unique l with p l j = 1 and all other entries 0
    have huniq_col : ∀ j : Fin d, ∃! l : Fin d, p l j = 1 ∧ ∀ l' ≠ l, p l' j = 0 := by
      intro j
      have hex : ∃ l : Fin d, p l j ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have h0 : ∑ l : Fin d, p l j = 0 := Finset.sum_eq_zero (fun l _ => hall0 l)
        have := hcol1 j
        omega
      rcases hex with ⟨l, hl⟩
      have hle1 : p l j ≤ 1 := by
        have := Finset.single_le_sum (f := fun l' => p l' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        rw [hcol1 j] at this; exact this
      have hl1 : p l j = 1 := by omega
      have hrest : ∀ l' ≠ l, p l' j = 0 := by
        intro l' hl'
        have hsum_erase : p l j + ∑ l'' ∈ Finset.univ.erase l, p l'' j = 1 := by
          rw [Finset.add_sum_erase Finset.univ (fun l'' => p l'' j) (Finset.mem_univ l)]
          exact hcol1 j
        have h0 : ∑ l'' ∈ Finset.univ.erase l, p l'' j = 0 := by omega
        have hle0 := Finset.single_le_sum (f := fun l'' => p l'' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hl', Finset.mem_univ l'⟩)
        omega
      refine ⟨l, ⟨hl1, hrest⟩, ?_⟩
      intro l' ⟨hl'1, _⟩
      by_contra hne
      have := hrest l' hne
      omega
    choose f hf _ using huniq_col
    -- f : Fin d → Fin d is surjective (otherwise some row l₀ is all zeros, contradicting hker!)
    have hf_surj : Function.Surjective f := by
      intro l₀
      by_contra hno
      push Not at hno
      -- Row l₀ has all entries 0, so the unit vector e_{l₀} is in the left kernel of p
      let P : Fin d → ℤ := fun l => if l = l₀ then 1 else 0
      have hP0 : P = 0 := by
        apply hker P
        intro j
        have hne : l₀ ≠ f j := fun h => hno j h.symm
        have h0 : p l₀ j = 0 := (hf j).2 l₀ hne
        rw [Finset.sum_eq_single l₀]
        · simp [P, h0]
        · intro l _ hl; simp [P, hl]
        · intro h; exact absurd (Finset.mem_univ l₀) h
      have h1 : P l₀ = 0 := congrFun hP0 l₀
      simp [P] at h1
    have hf_bij : Function.Bijective f :=
      ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
    let σ : Equiv.Perm (Fin d) := (Equiv.ofBijective f hf_bij).symm
    refine ⟨σ, ?_, ?_⟩
    · intro l
      have hrel_l := hrel l
      have hfσ : f (σ l) = l := (Equiv.ofBijective f hf_bij).apply_symm_apply l
      have hprod_single : ∏ j : Fin d, (μ' j) ^ (p l j) = μ' (σ l) := by
        rw [Finset.prod_eq_single (σ l)]
        · have h1 : p l (σ l) = 1 := by
            have h2 := (hf (σ l)).1
            rwa [hfσ] at h2
          rw [h1, pow_one]
        · intro j _ hj
          have hne : l ≠ f j := by
            intro heq
            apply hj
            apply hf_bij.1
            rw [hfσ, heq]
          have h0 : p l j = 0 := (hf j).2 l hne
          rw [h0, pow_zero]
        · intro h; exact absurd (Finset.mem_univ (σ l)) h
      rw [← hprod_single]
      exact hrel_l
    · rw [hid]
      simp only [instabilitySum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hcol1 j]
      simp

/-! ## 2. Lemma 21.4 (`hd-choice`): Pressure-Volume Selection -/

/-- **Lemma 21.4 (`hd-choice`), Step 3 (Pressure vs. Volume Contradiction)**:
Let `S_R` be a finite set of primitive classes on `S` and `pre : S_R → C'` an injective choice
of preimages in `M`. Suppose:
- `exp(-1 - a * R / 4) ≤ ∑ c ∈ S_R, exp(-χ c)` (pressure lower bound),
- `∑ c ∈ S_R, exp(-χ' (pre c)) ≤ 3 * C` (Bowen–Ruelle volume upper bound),
- `R - 1 ≤ L' (pre c)` for every `c ∈ S_R`,
- `R` is large enough that `3 * C * exp(-a * (R - 1)) < exp(-1 - a * R / 4)`.
Then there exists `c ∈ S_R` such that `¬ (χ' (pre c) + a * L' (pre c) ≤ χ c)`. -/
theorem hd_choice_pressure_selection {ι C' : Type*} {S_R : Finset ι}
    {pre : ι → C'} {χ : ι → ℝ} {χ' L' : C' → ℝ} {a R C : ℝ}
    (ha : 0 < a)
    (hpress : Real.exp (-1 - a * R / 4) ≤ ∑ c ∈ S_R, Real.exp (-χ c))
    (hvol : ∑ c ∈ S_R, Real.exp (-χ' (pre c)) ≤ 3 * C)
    (hlen : ∀ c ∈ S_R, R - 1 ≤ L' (pre c))
    (hR_large : 3 * C * Real.exp (-a * (R - 1)) < Real.exp (-1 - a * R / 4)) :
    ∃ c ∈ S_R, ¬ (χ' (pre c) + a * L' (pre c) ≤ χ c) := by
  by_contra hall
  push Not at hall
  have hsum : ∑ c ∈ S_R, Real.exp (-χ c) ≤
      Real.exp (-a * (R - 1)) * ∑ c ∈ S_R, Real.exp (-χ' (pre c)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := hall c hc
    have h2 := hlen c hc
    nlinarith
  have hbd : ∑ c ∈ S_R, Real.exp (-χ c) ≤ 3 * C * Real.exp (-a * (R - 1)) := by
    have := mul_le_mul_of_nonneg_left hvol (Real.exp_pos (-a * (R - 1))).le
    linarith
  linarith

/-! ## 3. Proposition 22.1 (`hd-single`): Ruling Out `r ≥ 2` by Nonresonance -/

/-- **Proposition 22.1 (`hd-single`), Case `r ≥ 2` Integer-Slope Forcing**:
If `E : NonresonantEigenvalues d`, `1 ≤ N`, `1 ≤ N₁`, `P : Fin d → ℕ`, and
`(E.μ l) ^ N₁ = (∏ j, (E.μ j) ^ (P j)) ^ N` for some `l : Fin d`, then `N` divides `N₁`
(so `N₁ / N` is a positive integer `≥ 1`). -/
theorem hd_single_slope_ge_one {d : ℕ} (E : NonresonantEigenvalues d)
    {l : Fin d} {N N₁ : ℕ} (hN : 1 ≤ N) (hN₁ : 1 ≤ N₁)
    (P : Fin d → ℕ)
    (heq : (E.μ l) ^ N₁ = (∏ j : Fin d, (E.μ j) ^ (P j)) ^ N) :
    N ∣ N₁ ∧ (1 : ℝ) ≤ (N₁ : ℝ) / (N : ℝ) := by
  let Q : Fin d → ℤ := fun j => (N : ℤ) * (P j : ℤ) - if j = l then (N₁ : ℤ) else 0
  have hμ_ne : ∀ j, E.μ j ≠ 0 := fun j => norm_ne_zero_iff.mp (E.norm_pos j).ne'
  have hprod1 : ∏ j : Fin d, (E.μ j) ^ (Q j) = 1 := by
    have h1 : ∏ j : Fin d, (E.μ j) ^ (Q j) =
        (∏ j : Fin d, (E.μ j) ^ ((N : ℤ) * (P j : ℤ))) *
        (∏ j : Fin d, (E.μ j) ^ (-(if j = l then (N₁ : ℤ) else 0))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      simp only [Q, sub_eq_add_neg]
      exact zpow_add₀ (hμ_ne j) _ _
    have h2 : ∏ j : Fin d, (E.μ j) ^ ((N : ℤ) * (P j : ℤ)) =
        (∏ j : Fin d, (E.μ j) ^ (P j)) ^ N := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [mul_comm, zpow_mul, zpow_natCast, zpow_natCast]
    have h3 : ∏ j : Fin d, (E.μ j) ^ (-(if j = l then (N₁ : ℤ) else 0)) =
        ((E.μ l) ^ N₁)⁻¹ := by
      rw [Finset.prod_eq_single l]
      · simp [zpow_neg, zpow_natCast]
      · intro j _ hjl; simp [hjl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [h1, h2, h3, ← heq, mul_inv_cancel₀ (pow_ne_zero N₁ (hμ_ne l))]
  have hQ0 : Q = 0 := E.nonresonant Q hprod1
  have hQl : (N : ℤ) * (P l : ℤ) - (N₁ : ℤ) = 0 := by
    simpa [Q] using congrFun hQ0 l
  have hNP : N * P l = N₁ := by omega
  have hdvd : N ∣ N₁ := ⟨P l, hNP.symm⟩
  have hPl_pos : 1 ≤ P l := by
    by_contra h0
    have h0' : P l = 0 := by omega
    rw [h0', mul_zero] at hNP
    omega
  have hge : (1 : ℝ) ≤ (N₁ : ℝ) / (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hN_pos, one_mul]
    exact_mod_cast (show N ≤ N₁ by nlinarith)
  exact ⟨hdvd, hge⟩

/-! ## 4. Proposition 22.2 (`hd-gLam`): Equivalence-Relation Covering and Group Cancellation -/

/-- **Proposition 22.2 (`hd-gLam`), Step 2 (Equivalence-Relation Covering Lemma)**:
If `r₁` and `r₂` are two equivalence relations on a type `U` such that every pair `(u₁, u₂)`
satisfies `r₁ u₁ u₂ ∨ r₂ u₁ u₂`, then either `r₁` holds for ALL pairs or `r₂` holds for ALL pairs. -/
theorem equiv_rel_union_univ {U : Type*} {r₁ r₂ : U → U → Prop}
    (h₁ : Equivalence r₁) (h₂ : Equivalence r₂)
    (hcov : ∀ u₁ u₂, r₁ u₁ u₂ ∨ r₂ u₁ u₂) :
    (∀ u₁ u₂, r₁ u₁ u₂) ∨ (∀ u₁ u₂, r₂ u₁ u₂) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨p₁, p₂, hn1⟩, ⟨p₃, p₄, hn2⟩⟩
  have h12 : r₂ p₁ p₂ := (hcov p₁ p₂).resolve_left hn1
  have h3_r2 : r₂ p₃ p₁ ∨ r₂ p₃ p₂ := by
    by_contra hno
    push Not at hno
    have h31 : r₁ p₃ p₁ := (hcov p₃ p₁).resolve_right hno.1
    have h32 : r₁ p₃ p₂ := (hcov p₃ p₂).resolve_right hno.2
    exact hn1 (h₁.trans (h₁.symm h31) h32)
  have h4_r2 : r₂ p₄ p₁ ∨ r₂ p₄ p₂ := by
    by_contra hno
    push Not at hno
    have h41 : r₁ p₄ p₁ := (hcov p₄ p₁).resolve_right hno.1
    have h42 : r₁ p₄ p₂ := (hcov p₄ p₂).resolve_right hno.2
    exact hn1 (h₁.trans (h₁.symm h41) h42)
  have h31 : r₂ p₃ p₁ := h3_r2.elim id (fun h => h₂.trans h (h₂.symm h12))
  have h41 : r₂ p₄ p₁ := h4_r2.elim id (fun h => h₂.trans h (h₂.symm h12))
  exact hn2 (h₂.trans h31 (h₂.symm h41))

/-- **Proposition 22.2 (`hd-gLam`), Step 3 (`hd-gkind2` Exact Group Cancellation)**:
In any group `Γ`, if `v₁ = β^c * v₂ * β^(c - δ)` and `k = i - δ`, then
`β^c * (v₂ * β^k * v₁) * β^(i - k - c) = v₁ * β^i * v₂`. -/
theorem hd_gLam_kind2_cancel {Γ : Type*} [Group Γ] (β v₁ v₂ : Γ) (c δ i : ℤ)
    (hv₁ : v₁ = β ^ c * v₂ * β ^ (c - δ)) :
    β ^ c * (v₂ * β ^ (i - δ) * v₁) * β ^ (i - (i - δ) - c) = v₁ * β ^ i * v₂ := by
  have hv₂ : v₂ = β ^ (-c) * v₁ * β ^ (δ - c) := by
    rw [hv₁]
    have h1 : β ^ (-c) * (β ^ c * v₂ * β ^ (c - δ)) * β ^ (δ - c) =
        (β ^ (-c) * β ^ c) * v₂ * (β ^ (c - δ) * β ^ (δ - c)) := by group
    rw [h1, ← zpow_add, ← zpow_add]
    have ha : -c + c = 0 := by ring
    have hb : (c - δ) + (δ - c) = 0 := by ring
    rw [ha, hb, zpow_zero, one_mul, mul_one]
  have h1 : i - (i - δ) - c = δ - c := by ring
  rw [h1]
  calc β ^ c * (v₂ * β ^ (i - δ) * v₁) * β ^ (δ - c)
      = (β ^ c * v₂ * β ^ (c - δ)) * (β ^ (δ - c) * β ^ (i - δ)) * v₁ * β ^ (δ - c) := by
          have hcancel : β ^ (c - δ) * β ^ (δ - c) = 1 := by
            rw [← zpow_add]
            have h0 : (c - δ) + (δ - c) = 0 := by ring
            rw [h0, zpow_zero]
          have hassoc : (β ^ c * v₂ * β ^ (c - δ)) * (β ^ (δ - c) * β ^ (i - δ)) * v₁ * β ^ (δ - c) =
              β ^ c * v₂ * (β ^ (c - δ) * β ^ (δ - c)) * β ^ (i - δ) * v₁ * β ^ (δ - c) := by group
          rw [hassoc, hcancel, mul_one]
          group
    _ = v₁ * β ^ (i - c) * v₁ * β ^ (δ - c) := by
          rw [← hv₁, ← zpow_add]
          have h0 : (δ - c) + (i - δ) = i - c := by ring
          rw [h0]
    _ = v₁ * β ^ i * (β ^ (-c) * v₁ * β ^ (δ - c)) := by
          have hsplit : β ^ i * β ^ (-c) = β ^ (i - c) := by
            rw [← zpow_add, sub_eq_add_neg]
          rw [← hsplit]
          simp only [mul_assoc]
    _ = v₁ * β ^ i * v₂ := by rw [← hv₂]

end GenericLengthSpectrum

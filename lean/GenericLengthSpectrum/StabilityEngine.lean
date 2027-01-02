-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import GenericLengthSpectrum.Defs
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite-Regularity Stability Engine (Propositions 3.2 and 13.2)

Proves the three analytic cores of Proposition 3.2 (`stability`, `n = 2`) and
Proposition 13.2 (`hd-stability`, `n ≥ 3`):
1. **High-degree Fourier / spherical-harmonic decay** (Step 2): given `D_j ≥ 1` with
   uniform partial product bound `P ≥ 1`, `D_{j+2} A_{j+2} ≥ A_j - e_{j+1}`,
   `∑ A_j^2 ≤ C`, and `∑ e_j^2 ≤ τ^2`, we prove `P * A_{j+2l} ≥ A_j - P * √l * τ`
   and deduce `A_j ≤ C' * √τ` for all `j ≥ 2`.
2. **Solenoidal orthogonality to potential tensors** (Step 3): in a real inner product
   space, if `⟨f, Dp⟩ = 0` and `‖(1/(C m)) • f - Dp‖ ≤ C₁ √τ`, then `‖f‖ ≤ C C₁ m √τ`.
3. **Two-regime interpolation** (Step 4): from `m ≤ C₀ (m θ^{1/2})^{1-q} H^q` with
   `θ = ε R / m + exp(-a₀ R)` and `q = Cbar / k < 1/2`, we deduce
   `m ≤ C' H^{C_*/k} (ε R)^{1 - C_*/k} + C' H exp(-c_* k R)` with explicit `C_* = 2 Cbar`
   and `c_* = a₀ / (4 Cbar)`.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace GenericLengthSpectrum

/-! ## 1. Step 2: High-Degree Spherical Harmonic / Fourier Decay -/

/-- Inductive step-2 lower bound with Paternain–Salo–Uhlmann constants `D_j ≥ 1`
bounded by a uniform product `P ≥ 1`:
from `D (j + 2 * i + 2) * A (j + 2 * i + 2) ≥ A (j + 2 * i) - e (j + 2 * i + 1)`
and `∏_{i < l} D (j + 2 * i + 2) ≤ P`, we get
`P * A (j + 2 * l) ≥ A j - P * ∑_{i < l} e (j + 2 * i + 1)`. -/
theorem high_degree_telescope {A e D : ℕ → ℝ} {P : ℝ} (j : ℕ)
    (hA_nn : ∀ n, 0 ≤ A n) (he_nn : ∀ n, 0 ≤ e n)
    (hD_ge : ∀ n, 1 ≤ D n)
    (hstep : ∀ n, 2 ≤ n → A n - e (n + 1) ≤ D (n + 2) * A (n + 2))
    (hj : 2 ≤ j) (l : ℕ)
    (hP : (∏ i ∈ range l, D (j + 2 * i + 2)) ≤ P) :
    A j - P * (∑ i ∈ range l, e (j + 2 * i + 1)) ≤ P * A (j + 2 * l) := by
  have hprod_ge_one : ∀ m : ℕ, 1 ≤ ∏ i ∈ range m, D (j + 2 * i + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have hDm := hD_ge (j + 2 * m + 2)
      nlinarith
  have hmain : ∀ m : ℕ,
      A j - (∏ i ∈ range m, D (j + 2 * i + 2)) * (∑ i ∈ range m, e (j + 2 * i + 1)) ≤
      (∏ i ∈ range m, D (j + 2 * i + 2)) * A (j + 2 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      set Pm := ∏ i ∈ range m, D (j + 2 * i + 2)
      set Dm := D (j + 2 * m + 2)
      have hPm1 : 1 ≤ Pm := hprod_ge_one m
      have hDm1 : 1 ≤ Dm := hD_ge _
      have hprod_succ : ∏ i ∈ range (m + 1), D (j + 2 * i + 2) = Pm * Dm :=
        Finset.prod_range_succ _ m
      have hsum_succ : ∑ i ∈ range (m + 1), e (j + 2 * i + 1) =
          (∑ i ∈ range m, e (j + 2 * i + 1)) + e (j + 2 * m + 1) :=
        Finset.sum_range_succ _ m
      have hstep_m : A (j + 2 * m) - e (j + 2 * m + 1) ≤ Dm * A (j + 2 * (m + 1)) := by
        have h1 := hstep (j + 2 * m) (by omega)
        have h2 : j + 2 * m + 2 = j + 2 * (m + 1) := by omega
        rwa [h2] at h1
      have hmul : Pm * (A (j + 2 * m) - e (j + 2 * m + 1)) ≤ Pm * (Dm * A (j + 2 * (m + 1))) :=
        mul_le_mul_of_nonneg_left hstep_m (by linarith)
      have hsum_nn : 0 ≤ ∑ i ∈ range m, e (j + 2 * i + 1) :=
        Finset.sum_nonneg (fun i _ => he_nn _)
      have hPm_le : Pm ≤ Pm * Dm := le_mul_of_one_le_right (by linarith) hDm1
      have h1 : Pm * (∑ i ∈ range m, e (j + 2 * i + 1)) ≤
          (Pm * Dm) * (∑ i ∈ range m, e (j + 2 * i + 1)) :=
        mul_le_mul_of_nonneg_right hPm_le hsum_nn
      have h2 : Pm * e (j + 2 * m + 1) ≤ (Pm * Dm) * e (j + 2 * m + 1) :=
        mul_le_mul_of_nonneg_right hPm_le (he_nn _)
      rw [hprod_succ, hsum_succ]
      nlinarith
  have h1 := hmain l
  have hsum_nn : 0 ≤ ∑ i ∈ range l, e (j + 2 * i + 1) := Finset.sum_nonneg (fun i _ => he_nn _)
  have hA_nn_l : 0 ≤ A (j + 2 * l) := hA_nn _
  have h2 : (∏ i ∈ range l, D (j + 2 * i + 2)) * (∑ i ∈ range l, e (j + 2 * i + 1)) ≤
      P * (∑ i ∈ range l, e (j + 2 * i + 1)) := mul_le_mul_of_nonneg_right hP hsum_nn
  have h3 : (∏ i ∈ range l, D (j + 2 * i + 2)) * A (j + 2 * l) ≤ P * A (j + 2 * l) :=
    mul_le_mul_of_nonneg_right hP hA_nn_l
  linarith

/-- Cauchy–Schwarz bound on the error sum: if `∑_{i < l} e(j+2i+1)^2 ≤ τ^2`, then
`∑_{i < l} e(j+2i+1) ≤ √l * τ`. -/
theorem sum_error_le_sqrt_mul {e : ℕ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (j l : ℕ)
    (he_sq : ∑ i ∈ range l, (e (j + 2 * i + 1)) ^ 2 ≤ τ ^ 2) :
    ∑ i ∈ range l, e (j + 2 * i + 1) ≤ Real.sqrt (l : ℝ) * τ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range l) (fun _ => (1 : ℝ)) (fun i => e (j + 2 * i + 1))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ i ∈ range l, e (j + 2 * i + 1)) ^ 2 ≤ (Real.sqrt (l : ℝ) * τ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg l)]
    exact le_trans hcs (mul_le_mul_of_nonneg_left he_sq (Nat.cast_nonneg l))
  have hrhs_nn : 0 ≤ Real.sqrt (l : ℝ) * τ := mul_nonneg (Real.sqrt_nonneg _) hτ
  exact le_of_sq_le_sq hsq hrhs_nn

/-- **Propositions 3.2 & 13.2, Step 2 (High-Degree Mode Decay)**:
Given `A_n, e_n ≥ 0`, `D_n ≥ 1` with `∏ D ≤ P`, `D_{n+2} A_{n+2} ≥ A_n - e_{n+1}` (`n ≥ 2`),
`∑_{l < N} A(j + 2l)^2 ≤ C` for all `N`, and `∑_{i < l} e(j+2i+1)^2 ≤ τ^2` with `0 < τ ≤ 1`,
we prove `A j ≤ P * (√2 + √C) * √τ` for every `j ≥ 2`.
(In `n = 2`, `D_n = 1` and `P = 1`; in `n ≥ 3`, `P = ∏_{j ≥ 1} D_j` from Paternain–Salo–Uhlmann.) -/
theorem high_degree_decay {A e D : ℕ → ℝ} {P C τ : ℝ}
    (hP_pos : 1 ≤ P) (hC_nn : 0 ≤ C) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hA_nn : ∀ n, 0 ≤ A n) (he_nn : ∀ n, 0 ≤ e n) (hD_ge : ∀ n, 1 ≤ D n)
    (hstep : ∀ n, 2 ≤ n → A n - e (n + 1) ≤ D (n + 2) * A (n + 2))
    (hprod_bd : ∀ j l, (∏ i ∈ range l, D (j + 2 * i + 2)) ≤ P)
    (hA_l2 : ∀ j N, ∑ l ∈ range N, (A (j + 2 * l)) ^ 2 ≤ C)
    (he_l2 : ∀ j l, ∑ i ∈ range l, (e (j + 2 * i + 1)) ^ 2 ≤ τ ^ 2)
    {j : ℕ} (hj : 2 ≤ j) :
    A j ≤ P * (Real.sqrt 2 + Real.sqrt C) * Real.sqrt τ := by
  let N : ℕ := Nat.floor (1 / τ) + 1
  have hN_ge : (1 : ℝ) / τ ≤ (N : ℝ) := by
    have h1 := Nat.lt_floor_add_one (1 / τ)
    push_cast [N]
    linarith
  have hN_le : (N : ℝ) ≤ 2 / τ := by
    have h1 : (Nat.floor (1 / τ) : ℝ) ≤ 1 / τ := Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / τ := (one_le_div hτ_pos).mpr hτ_le
    have hcast : (N : ℝ) = (Nat.floor (1 / τ) : ℝ) + 1 := by simp [N]
    have h2div : (2 : ℝ) / τ = 1 / τ + 1 / τ := by ring
    linarith
  have hN_pos : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hprod_sqrt : Real.sqrt (2 / τ) * τ = Real.sqrt 2 * Real.sqrt τ := by
    have hsq : (Real.sqrt (2 / τ) * τ) ^ 2 = (Real.sqrt 2 * Real.sqrt τ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt hτ_pos.le]
      field_simp
    have hlhs_nn : 0 ≤ Real.sqrt (2 / τ) * τ := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt 2 * Real.sqrt τ := by positivity
    nlinarith
  by_cases hcase : A j ≤ P * Real.sqrt (N : ℝ) * τ
  · have hsqrtN : Real.sqrt (N : ℝ) ≤ Real.sqrt (2 / τ) := Real.sqrt_le_sqrt hN_le
    have h1 : P * Real.sqrt (N : ℝ) * τ ≤ P * (Real.sqrt 2 * Real.sqrt τ) := by
      calc P * Real.sqrt (N : ℝ) * τ
          = P * (Real.sqrt (N : ℝ) * τ) := by ring
        _ ≤ P * (Real.sqrt (2 / τ) * τ) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact mul_le_mul_of_nonneg_right hsqrtN hτ_pos.le
        _ = P * (Real.sqrt 2 * Real.sqrt τ) := by rw [hprod_sqrt]
    have h2 : 0 ≤ P * Real.sqrt C * Real.sqrt τ := by positivity
    linarith
  · push Not at hcase
    -- For every l < N, P * A(j+2l) ≥ A j - P * √N * τ > 0
    have hterm : ∀ l ∈ range N, (A j - P * Real.sqrt (N : ℝ) * τ) ^ 2 ≤ (P * A (j + 2 * l)) ^ 2 := by
      intro l hl
      have hlN : (l : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hl))
      have htel := high_degree_telescope j hA_nn he_nn hD_ge hstep hj l (hprod_bd j l)
      have hcs := sum_error_le_sqrt_mul hτ_pos.le j l (he_l2 j l)
      have hsqrt_le : Real.sqrt (l : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hlN
      have hlow : A j - P * Real.sqrt (N : ℝ) * τ ≤ P * A (j + 2 * l) := by
        have h1 : P * (∑ i ∈ range l, e (j + 2 * i + 1)) ≤ P * (Real.sqrt (N : ℝ) * τ) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact le_trans hcs (mul_le_mul_of_nonneg_right hsqrt_le hτ_pos.le)
        linarith
      have hpos_lhs : 0 ≤ A j - P * Real.sqrt (N : ℝ) * τ := by linarith
      exact pow_le_pow_left₀ hpos_lhs hlow 2
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hrhs_eq : ∑ l ∈ range N, (P * A (j + 2 * l)) ^ 2 =
        P ^ 2 * ∑ l ∈ range N, (A (j + 2 * l)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [hrhs_eq] at hsum
    have hbd : (N : ℝ) * (A j - P * Real.sqrt (N : ℝ) * τ) ^ 2 ≤ P ^ 2 * C :=
      le_trans hsum (mul_le_mul_of_nonneg_left (hA_l2 j N) (sq_nonneg P))
    have hsq_diff : (A j - P * Real.sqrt (N : ℝ) * τ) ^ 2 ≤ (P * Real.sqrt C * Real.sqrt τ) ^ 2 := by
      have hdiv : (A j - P * Real.sqrt (N : ℝ) * τ) ^ 2 ≤ P ^ 2 * C / (N : ℝ) :=
        (le_div_iff₀' hN_pos).mpr hbd
      have hinv : 1 / (N : ℝ) ≤ τ := by
        rw [div_le_iff₀ hN_pos]
        have := (div_le_iff₀ hτ_pos).mp hN_ge
        linarith
      have hdiv2 : P ^ 2 * C / (N : ℝ) ≤ P ^ 2 * C * τ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      calc (A j - P * Real.sqrt (N : ℝ) * τ) ^ 2
          ≤ P ^ 2 * C * τ := le_trans hdiv hdiv2
        _ = (P * Real.sqrt C * Real.sqrt τ) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hC_nn, Real.sq_sqrt hτ_pos.le]
    have hdiff : A j - P * Real.sqrt (N : ℝ) * τ ≤ P * Real.sqrt C * Real.sqrt τ :=
      le_of_sq_le_sq hsq_diff (by positivity)
    have hsqrtN : Real.sqrt (N : ℝ) ≤ Real.sqrt (2 / τ) := Real.sqrt_le_sqrt hN_le
    have h1 : P * Real.sqrt (N : ℝ) * τ ≤ P * (Real.sqrt 2 * Real.sqrt τ) := by
      calc P * Real.sqrt (N : ℝ) * τ
          = P * (Real.sqrt (N : ℝ) * τ) := by ring
        _ ≤ P * (Real.sqrt (2 / τ) * τ) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact mul_le_mul_of_nonneg_right hsqrtN hτ_pos.le
        _ = P * (Real.sqrt 2 * Real.sqrt τ) := by rw [hprod_sqrt]
    linarith

/-! ## 2. Step 3: Solenoidal Orthogonality to Potential Tensors -/

/-- **Propositions 3.2 & 13.2, Step 3 (Solenoidal Orthogonality)**:
In a real inner product space `E`, if a solenoidal tensor `f` is orthogonal to a potential
tensor `Dp` (`⟪f, Dp⟫ = 0`) and `‖(C * m)⁻¹ • f - Dp‖ ≤ B`, then `‖f‖ ≤ C * m * B`. -/
theorem solenoidal_norm_le_of_orthog {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f Dp : E} {C m B : ℝ} (hC : 0 < C) (hm : 0 < m)
    (horth : inner ℝ f Dp = 0)
    (happrox : ‖(C * m)⁻¹ • f - Dp‖ ≤ B) :
    ‖f‖ ≤ C * m * B := by
  have hCm : 0 < C * m := mul_pos hC hm
  set q : E := (C * m)⁻¹ • f - Dp
  have hinner : inner ℝ f q = (C * m)⁻¹ * ‖f‖ ^ 2 := by
    simp only [q, inner_sub_right, inner_smul_right, horth, sub_zero, real_inner_self_eq_norm_sq]
  have hcs : inner ℝ f q ≤ ‖f‖ * ‖q‖ := real_inner_le_norm f q
  have h1 : (C * m)⁻¹ * ‖f‖ ^ 2 ≤ ‖f‖ * B := by
    calc (C * m)⁻¹ * ‖f‖ ^ 2 = inner ℝ f q := hinner.symm
      _ ≤ ‖f‖ * ‖q‖ := hcs
      _ ≤ ‖f‖ * B := mul_le_mul_of_nonneg_left happrox (norm_nonneg f)
  by_cases hf : ‖f‖ = 0
  · rw [hf]
    have hB : 0 ≤ B := le_trans (norm_nonneg q) happrox
    positivity
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
    have h2 : (C * m)⁻¹ * ‖f‖ ≤ B := by
      nlinarith
    have h3 : ‖f‖ ≤ C * m * B := by
      calc ‖f‖ = (C * m) * ((C * m)⁻¹ * ‖f‖) := by field_simp
        _ ≤ (C * m) * B := mul_le_mul_of_nonneg_left h2 hCm.le
    exact h3

/-! ## 3. Step 4: Two-Regime Interpolation -/

/-- **Propositions 3.2 & 13.2, Step 4 (Interpolation between `L^2` and `C^{k-3}`)**:
Let `m > 0`, `H > 0`, `R ≥ 1`, `ε > 0`, `a₀ > 0`, `C₀ ≥ 1`, `Cbar > 0`, `k > 2 * Cbar`,
and `q = Cbar / k ∈ (0, 1/2)`. Suppose `ε * R ≤ m ≤ H` and
`m ≤ C₀ * (m * (ε * R / m + exp(-a₀ * R)) ^ (1/2 : ℝ)) ^ (1 - q) * H ^ q`.
Then with `C_* = 2 * Cbar`, `c_* = a₀ / (4 * Cbar)`, and `C_k = (2 * C₀) ^ (k / Cbar)`,
`m ≤ C_k * H ^ (C_* / k) * (ε * R) ^ (1 - C_* / k) + C_k * H * exp(-c_* * k * R)`.
(Note that `C_*` and `c_*` depend ONLY on `a₀` and `Cbar`, never on `k`, `R`, `ε`, `H`, or `m`,
while `C_k` may depend on `k`, exactly as stated in Propositions 3.2 and 13.2.) -/
theorem stability_interpolation {m H R ε a₀ C₀ Cbar k : ℝ}
    (hm : 0 < m) (hH : 0 < H) (_hR : 1 ≤ R) (hε : 0 < ε) (ha₀ : 0 < a₀)
    (hC₀ : 1 ≤ C₀) (hCbar : 0 < Cbar) (hk : 2 * Cbar < k)
    (hεR_le : ε * R ≤ m) (hm_le : m ≤ H)
    (hinterp : m ≤ C₀ * (m * (ε * R / m + Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2)) ^ (1 - Cbar / k) *
        H ^ (Cbar / k)) :
    m ≤ (2 * C₀) ^ (k / Cbar) * H ^ (2 * Cbar / k) * (ε * R) ^ (1 - 2 * Cbar / k) +
        (2 * C₀) ^ (k / Cbar) * H * Real.exp (-(a₀ / (4 * Cbar)) * k * R) := by
  set q := Cbar / k
  have hk_pos : 0 < k := by linarith
  have hq_pos : 0 < q := div_pos hCbar hk_pos
  have hq_lt : q < 1 / 2 := by
    rw [div_lt_iff₀ hk_pos]
    linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hεR_pos : 0 < ε * R := mul_pos hε (by linarith)
  have hCk_ge : 2 * C₀ ^ 2 ≤ (2 * C₀) ^ (k / Cbar) := by
    have hk_div : (2 : ℝ) ≤ k / Cbar := (le_div_iff₀ hCbar).mpr (by linarith)
    have h2C0 : (1 : ℝ) ≤ 2 * C₀ := by linarith
    calc 2 * C₀ ^ 2 ≤ (2 * C₀) ^ (2 : ℕ) := by nlinarith
      _ = (2 * C₀) ^ (2 : ℝ) := (Real.rpow_two (2 * C₀)).symm
      _ ≤ (2 * C₀) ^ (k / Cbar) := Real.rpow_le_rpow_of_exponent_le h2C0 hk_div
  have hterm1_nn : 0 ≤ (2 * C₀) ^ (k / Cbar) * H ^ (2 * Cbar / k) * (ε * R) ^ (1 - 2 * Cbar / k) := by
    positivity
  have hterm2_nn : 0 ≤ (2 * C₀) ^ (k / Cbar) * H * Real.exp (-(a₀ / (4 * Cbar)) * k * R) := by
    positivity
  by_cases hreg : Real.exp (-a₀ * R) ≤ ε * R / m
  · -- Regime 1: εR/m dominates exp(-a₀R)
    have hθ_le : ε * R / m + Real.exp (-a₀ * R) ≤ 2 * (ε * R / m) := by linarith
    have hθ_sqrt : (ε * R / m + Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2) ≤
        (2 * (ε * R / m)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hθ_le (by norm_num)
    have hinner : m * (ε * R / m + Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 2) * m ^ ((1 : ℝ) / 2) * (ε * R) ^ ((1 : ℝ) / 2) := by
      have h1 : m * (2 * (ε * R / m)) ^ ((1 : ℝ) / 2) =
          (2 : ℝ) ^ ((1 : ℝ) / 2) * m ^ ((1 : ℝ) / 2) * (ε * R) ^ ((1 : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.div_rpow hεR_pos.le hm.le]
        have hm_half : m * (m ^ ((1 : ℝ) / 2))⁻¹ = m ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_neg hm.le, ← Real.rpow_one_add' hm.le (by norm_num)]
          norm_num
        calc m * ((2 : ℝ) ^ ((1 : ℝ) / 2) * ((ε * R) ^ ((1 : ℝ) / 2) / m ^ ((1 : ℝ) / 2)))
            = (2 : ℝ) ^ ((1 : ℝ) / 2) * (m * (m ^ ((1 : ℝ) / 2))⁻¹) * (ε * R) ^ ((1 : ℝ) / 2) := by
              rw [div_eq_mul_inv]; ring
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * m ^ ((1 : ℝ) / 2) * (ε * R) ^ ((1 : ℝ) / 2) := by
              rw [hm_half]
      calc m * (ε * R / m + Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2)
          ≤ m * (2 * (ε * R / m)) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hθ_sqrt hm.le
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * m ^ ((1 : ℝ) / 2) * (ε * R) ^ ((1 : ℝ) / 2) := h1
    have hpow : (m * (ε * R / m + Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2)) ^ (1 - q) ≤
        ((2 : ℝ) ^ ((1 : ℝ) / 2) * m ^ ((1 : ℝ) / 2) * (ε * R) ^ ((1 : ℝ) / 2)) ^ (1 - q) :=
      Real.rpow_le_rpow (by positivity) hinner h1mq_pos.le
    have hexpand : ((2 : ℝ) ^ ((1 : ℝ) / 2) * m ^ ((1 : ℝ) / 2) * (ε * R) ^ ((1 : ℝ) / 2)) ^ (1 - q) =
        (2 : ℝ) ^ ((1 - q) / 2) * m ^ ((1 - q) / 2) * (ε * R) ^ ((1 - q) / 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hm.le, ← Real.rpow_mul hεR_pos.le]
      have h1 : (1 : ℝ) / 2 * (1 - q) = (1 - q) / 2 := by ring
      rw [h1]
    have hm_bound1 : m ≤ C₀ * (2 : ℝ) ^ ((1 - q) / 2) * m ^ ((1 - q) / 2) *
        (ε * R) ^ ((1 - q) / 2) * H ^ q := by
      have h1 := le_trans hinterp (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity))
      rw [hexpand] at h1
      linarith
    -- Divide by m^((1-q)/2) to get m^((1+q)/2) ≤ C₀ * 2^((1-q)/2) * (εR)^((1-q)/2) * H^q
    have hm_pow_pos : 0 < m ^ ((1 - q) / 2) := Real.rpow_pos_of_pos hm _
    have hm_split : m ^ ((1 + q) / 2) * m ^ ((1 - q) / 2) = m := by
      rw [← Real.rpow_add hm]
      have : (1 + q) / 2 + (1 - q) / 2 = 1 := by ring
      rw [this, Real.rpow_one]
    have hm_half : m ^ ((1 + q) / 2) ≤ C₀ * (2 : ℝ) ^ ((1 - q) / 2) *
        (ε * R) ^ ((1 - q) / 2) * H ^ q := by
      have h1 : m ^ ((1 + q) / 2) * m ^ ((1 - q) / 2) ≤
          (C₀ * (2 : ℝ) ^ ((1 - q) / 2) * (ε * R) ^ ((1 - q) / 2) * H ^ q) * m ^ ((1 - q) / 2) := by
        rw [hm_split]; linarith
      exact le_of_mul_le_mul_right h1 hm_pow_pos
    -- Raise both sides to power 2/(1+q)
    have h1pq_pos : 0 < (1 + q) / 2 := by linarith
    have hexp_pos : 0 < 2 / (1 + q) := by positivity
    have hraise := Real.rpow_le_rpow (by positivity) hm_half hexp_pos.le
    have hlhs_m : (m ^ ((1 + q) / 2)) ^ (2 / (1 + q)) = m := by
      rw [← Real.rpow_mul hm.le]
      have : (1 + q) / 2 * (2 / (1 + q)) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [hlhs_m] at hraise
    have hrhs_split : (C₀ * (2 : ℝ) ^ ((1 - q) / 2) * (ε * R) ^ ((1 - q) / 2) * H ^ q) ^ (2 / (1 + q)) =
        C₀ ^ (2 / (1 + q)) * (2 : ℝ) ^ ((1 - q) / (1 + q)) *
        (ε * R) ^ ((1 - q) / (1 + q)) * H ^ (2 * q / (1 + q)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hεR_pos.le, ← Real.rpow_mul hH.le]
      have h1 : (1 - q) / 2 * (2 / (1 + q)) = (1 - q) / (1 + q) := by field_simp
      have h2 : q * (2 / (1 + q)) = 2 * q / (1 + q) := by ring
      rw [h1, h2]
    rw [hrhs_split] at hraise
    -- Bound C₀^(2/(1+q)) ≤ C₀^2 and 2^((1-q)/(1+q)) ≤ 2
    have hC0_le : C₀ ^ (2 / (1 + q)) ≤ C₀ ^ 2 := by
      rw [← Real.rpow_two C₀]
      apply Real.rpow_le_rpow_of_exponent_le hC₀
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h2_le : (2 : ℝ) ^ ((1 - q) / (1 + q)) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 - q) / (1 + q)) ≤ (2 : ℝ) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [div_le_iff₀ (by linarith)]
            linarith
        _ = 2 := Real.rpow_one 2
    -- Replace exponent 2q/(1+q) ≤ 2q = 2 Cbar / k using εR ≤ H
    have hεR_le_H : ε * R ≤ H := le_trans hεR_le hm_le
    have hratio_ge : 1 ≤ H / (ε * R) := (one_le_div hεR_pos).mpr hεR_le_H
    have hexp_le : 2 * q / (1 + q) ≤ 2 * q := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hswap : (ε * R) ^ ((1 - q) / (1 + q)) * H ^ (2 * q / (1 + q)) ≤
        H ^ (2 * q) * (ε * R) ^ (1 - 2 * q) := by
      have hL : (ε * R) ^ ((1 - q) / (1 + q)) * H ^ (2 * q / (1 + q)) =
          (ε * R) * (H / (ε * R)) ^ (2 * q / (1 + q)) := by
        rw [Real.div_rpow hH.le hεR_pos.le]
        have hsub : (ε * R) ^ ((1 - q) / (1 + q)) = (ε * R) / (ε * R) ^ (2 * q / (1 + q)) := by
          have hex : (1 - q) / (1 + q) = 1 - 2 * q / (1 + q) := by field_simp; ring
          rw [hex, Real.rpow_sub hεR_pos, Real.rpow_one]
        rw [hsub]; ring
      have hR_eq : H ^ (2 * q) * (ε * R) ^ (1 - 2 * q) =
          (ε * R) * (H / (ε * R)) ^ (2 * q) := by
        rw [Real.div_rpow hH.le hεR_pos.le, Real.rpow_sub hεR_pos, Real.rpow_one]
        ring
      rw [hL, hR_eq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hratio_ge hexp_le) hεR_pos.le
    have h2q : 2 * q = 2 * Cbar / k := by simp only [q]; ring
    have hfinal1 : m ≤ (2 * C₀) ^ (k / Cbar) * H ^ (2 * Cbar / k) * (ε * R) ^ (1 - 2 * Cbar / k) := by
      have hprod_C : C₀ ^ (2 / (1 + q)) * (2 : ℝ) ^ ((1 - q) / (1 + q)) ≤ (2 * C₀) ^ (k / Cbar) := by
        have := mul_le_mul hC0_le h2_le (by positivity) (by positivity)
        linarith
      calc m ≤ (C₀ ^ (2 / (1 + q)) * (2 : ℝ) ^ ((1 - q) / (1 + q))) *
              ((ε * R) ^ ((1 - q) / (1 + q)) * H ^ (2 * q / (1 + q))) := by
            linarith
        _ ≤ (2 * C₀) ^ (k / Cbar) * (H ^ (2 * q) * (ε * R) ^ (1 - 2 * q)) :=
            mul_le_mul hprod_C hswap (by positivity) (by positivity)
        _ = (2 * C₀) ^ (k / Cbar) * H ^ (2 * Cbar / k) * (ε * R) ^ (1 - 2 * Cbar / k) := by
            rw [h2q]; ring
    linarith
  · -- Regime 2: exp(-a₀R) dominates εR/m
    push Not at hreg
    have hθ_le : ε * R / m + Real.exp (-a₀ * R) ≤ 2 * Real.exp (-a₀ * R) := by linarith
    have hθ_sqrt : (ε * R / m + Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2) ≤
        (2 * Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hθ_le (by norm_num)
    have hinner : m * (ε * R / m + Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2) ≤
        m * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-a₀ * R / 2) := by
      have h1 : (2 * Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2) =
          (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-a₀ * R / 2) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; ring
      calc m * (ε * R / m + Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2)
          ≤ m * (2 * Real.exp (-a₀ * R)) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hθ_sqrt hm.le
        _ = m * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-a₀ * R / 2) := by rw [h1]; ring
    have hpow := Real.rpow_le_rpow (by positivity) hinner h1mq_pos.le
    have hexpand : (m * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (-a₀ * R / 2)) ^ (1 - q) =
        m ^ (1 - q) * (2 : ℝ) ^ ((1 - q) / 2) * Real.exp (-a₀ * (1 - q) * R / 2) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow hm.le (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.exp_mul]
      congr 1
      · congr 2; ring
      · congr 1; ring
    have hm_bound : m ≤ C₀ * (2 : ℝ) ^ ((1 - q) / 2) * m ^ (1 - q) *
        Real.exp (-a₀ * (1 - q) * R / 2) * H ^ q := by
      have h1 := le_trans hinterp (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity))
      rw [hexpand] at h1
      linarith
    -- Divide by m^(1-q) to get m^q ≤ (2 * C₀) * exp(-a₀(1-q)R/2) * H^q
    have hm_split : m ^ q * m ^ (1 - q) = m := by
      rw [← Real.rpow_add hm]
      have : q + (1 - q) = 1 := by ring
      rw [this, Real.rpow_one]
    have h2pow_le : (2 : ℝ) ^ ((1 - q) / 2) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 - q) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hmq : m ^ q ≤ (2 * C₀) * Real.exp (-a₀ * (1 - q) * R / 2) * H ^ q := by
      have h1 : m ^ q * m ^ (1 - q) ≤
          (C₀ * (2 : ℝ) ^ ((1 - q) / 2) * Real.exp (-a₀ * (1 - q) * R / 2) * H ^ q) * m ^ (1 - q) := by
        rw [hm_split]; linarith
      have h2 := le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hm _)
      have h3 : C₀ * (2 : ℝ) ^ ((1 - q) / 2) ≤ 2 * C₀ := by nlinarith
      have h4 : C₀ * (2 : ℝ) ^ ((1 - q) / 2) * Real.exp (-a₀ * (1 - q) * R / 2) * H ^ q ≤
          (2 * C₀) * Real.exp (-a₀ * (1 - q) * R / 2) * H ^ q := by
        have hnn : 0 ≤ Real.exp (-a₀ * (1 - q) * R / 2) * H ^ q := by positivity
        nlinarith
      exact le_trans h2 h4
    -- Raise both sides to power 1/q = k / Cbar
    have hinvq : 1 / q = k / Cbar := by
      simp only [q]
      field_simp
    have hraise := Real.rpow_le_rpow (by positivity) hmq (by positivity : (0 : ℝ) ≤ 1 / q)
    have hlhs_m : (m ^ q) ^ (1 / q) = m := by
      rw [← Real.rpow_mul hm.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    rw [hlhs_m] at hraise
    have hrhs_eq : ((2 * C₀) * Real.exp (-a₀ * (1 - q) * R / 2) * H ^ q) ^ (1 / q) =
        (2 * C₀) ^ (k / Cbar) * H * Real.exp (-a₀ * (1 - q) * R / (2 * q)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.rpow_mul hH.le,
        mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      have hexp_arg : -a₀ * (1 - q) * R / 2 * (1 / q) = -a₀ * (1 - q) * R / (2 * q) := by ring
      rw [hexp_arg, hinvq]
      ring
    rw [hrhs_eq] at hraise
    -- Since q < 1/2, (1 - q) / (2 * q) > 1 / (4 * q) = k / (4 * Cbar)
    have hexp_le : -a₀ * (1 - q) * R / (2 * q) ≤ -(a₀ / (4 * Cbar)) * k * R := by
      have h1 : (1 : ℝ) / 2 ≤ 1 - q := by linarith
      have h2 : a₀ / (4 * Cbar) * k * R = a₀ * (1 / 2) * R / (2 * q) := by
        simp only [q]
        field_simp
        ring
      have h3 : a₀ * (1 / 2) * R / (2 * q) ≤ a₀ * (1 - q) * R / (2 * q) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : 0 ≤ a₀ * R := by positivity
        nlinarith
      have h4 : -a₀ * (1 - q) * R / (2 * q) = -(a₀ * (1 - q) * R / (2 * q)) := by ring
      have h5 : -(a₀ / (4 * Cbar)) * k * R = -(a₀ / (4 * Cbar) * k * R) := by ring
      linarith
    have hfinal2 : m ≤ (2 * C₀) ^ (k / Cbar) * H * Real.exp (-(a₀ / (4 * Cbar)) * k * R) := by
      calc m ≤ (2 * C₀) ^ (k / Cbar) * H * Real.exp (-a₀ * (1 - q) * R / (2 * q)) := hraise
        _ ≤ (2 * C₀) ^ (k / Cbar) * H * Real.exp (-(a₀ / (4 * Cbar)) * k * R) := by
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    linarith

end GenericLengthSpectrum

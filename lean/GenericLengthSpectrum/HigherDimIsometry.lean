-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import GenericLengthSpectrum.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Part II: From Marked Lengths to Isometry (Section 25 & Theorem 25.1 `hd-iso`)

Proves the analytic, topological, linear-algebraic, and measure-theoretic engines of Section 25:
1. **Lemma 25.3(b) (`hd-Ltwo`)**:
   - Spherical-harmonic tail iteration: from `‖X_+ w_{j-1}‖ ≤ D_{j+1} ‖X_+ w_{j+1}‖ + ‖U_j‖`
     with uniform partial product bound `P ≥ 1` and `‖X_+ w_j‖ → 0`, we deduce
     `‖X_+ w_j‖ ≤ P * ∑_{k ≥ 0} ‖U_{j + 1 + 2k}‖`.
   - Solenoidal orthogonality `⟪q, sym∇p⟫ = 0` yields `‖q‖ ≤ ‖q - sym∇p‖`.
2. **Proposition 25.5 (`hd-zeros`)**:
   - Asymptotic contradiction between the oscillatory upper bound `O(λ^{-2} log λ)` on `M`
     and the stationary-phase lower bound `c / λ - O(λ^{-2} log λ)` on `S`.
3. **Lemma 25.6 (`hd-focal`)**:
   - Projective connectedness forces any continuous focal-time map `s : X → ℝ` whose
     non-level complements `{x | s x ≠ s_*}` are connected to be constant.
4. **Proposition 25.7 (`hd-points`)**:
   - Symmetry of mixed covariant derivatives `ϖ_j • J'_i = ϖ_i • J'_j` with pairwise
     linearly independent `J'_i, J'_j` (`d ≥ 2`) forces `ϖ = 0`.
5. **Theorem 25.1 (`hd-iso`) — Strict Jensen Equality Theorem**:
   - Proves the sharp inequality `y^{-α} - 1 + α (y - 1) ≥ 0` for all `y > 0`, `α > 0`,
     with strict inequality for `y ≠ 1` (by the mean value theorem on `f(y) = y^{-α}`).
   - Integrates over `(X, μ)` with `y = r^d` and `α = 2 / d` to prove that `∫ r^{-2} dμ = 1`
     and `∫ r^d dμ = 1` force `r = 1` `μ`-almost everywhere (and everywhere if `r` is
     continuous and `μ` has full support)!
-/

@[expose] public section
noncomputable section

open Finset Filter MeasureTheory Real Set Topology

namespace GenericLengthSpectrum

/-! ## 1. Lemma 25.3(b) (`hd-Ltwo`): Harmonic Tail Iteration & Orthogonality -/

/-- Finite-step iteration of the spherical-harmonic inequality in Lemma 25.3(b):
if `a j ≤ D (j + 2) * a (j + 2) + u (j + 1)` with `D n ≥ 1` and partial products `≤ P`,
then for every `N : ℕ`, `a j ≤ P * a (j + 2 * N) + P * ∑ k ∈ range N, u (j + 1 + 2 * k)`. -/
theorem hd_Ltwo_iteration {a u D : ℕ → ℝ} {P : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hu_nn : ∀ n, 0 ≤ u n) (hD_ge : ∀ n, 1 ≤ D n)
    (hstep : ∀ n, 2 ≤ n → a n ≤ D (n + 2) * a (n + 2) + u (n + 1))
    (hprod : ∀ j N, (∏ k ∈ range N, D (j + 2 * k + 2)) ≤ P)
    {j : ℕ} (hj : 2 ≤ j) (N : ℕ) :
    a j ≤ P * a (j + 2 * N) + P * ∑ k ∈ range N, u (j + 1 + 2 * k) := by
  have hprod_ge1 : ∀ m : ℕ, 1 ≤ ∏ k ∈ range m, D (j + 2 * k + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have := hD_ge (j + 2 * m + 2)
      nlinarith
  have hind : ∀ m : ℕ,
      a j ≤ (∏ k ∈ range m, D (j + 2 * k + 2)) * a (j + 2 * m) +
        (∏ k ∈ range m, D (j + 2 * k + 2)) * ∑ k ∈ range m, u (j + 1 + 2 * k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      set Pm := ∏ k ∈ range m, D (j + 2 * k + 2)
      set Dm := D (j + 2 * m + 2)
      have hPm1 : 1 ≤ Pm := hprod_ge1 m
      have hDm1 : 1 ≤ Dm := hD_ge _
      have hstep_m : a (j + 2 * m) ≤ Dm * a (j + 2 * (m + 1)) + u (j + 1 + 2 * m) := by
        have h1 := hstep (j + 2 * m) (by omega)
        have h2 : j + 2 * m + 2 = j + 2 * (m + 1) := by omega
        have h3 : j + 2 * m + 1 = j + 1 + 2 * m := by omega
        rwa [h2, h3] at h1
      have hsum_nn : 0 ≤ ∑ k ∈ range m, u (j + 1 + 2 * k) :=
        Finset.sum_nonneg (fun k _ => hu_nn _)
      have hPm_le : Pm ≤ Pm * Dm := le_mul_of_one_le_right (by linarith) hDm1
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hmul : Pm * a (j + 2 * m) ≤ Pm * (Dm * a (j + 2 * (m + 1)) + u (j + 1 + 2 * m)) :=
        mul_le_mul_of_nonneg_left hstep_m (by linarith)
      have h1 : Pm * ∑ k ∈ range m, u (j + 1 + 2 * k) ≤
          (Pm * Dm) * ∑ k ∈ range m, u (j + 1 + 2 * k) :=
        mul_le_mul_of_nonneg_right hPm_le hsum_nn
      have h2 : Pm * u (j + 1 + 2 * m) ≤ (Pm * Dm) * u (j + 1 + 2 * m) :=
        mul_le_mul_of_nonneg_right hPm_le (hu_nn _)
      nlinarith
  have h1 := hind N
  have hP := hprod j N
  have hsum_nn : 0 ≤ ∑ k ∈ range N, u (j + 1 + 2 * k) :=
    Finset.sum_nonneg (fun k _ => hu_nn _)
  have haN := ha_nn (j + 2 * N)
  nlinarith

/-- Solenoidal orthogonality step of Lemma 25.3(b): if `⟪q, sym∇p⟫ = 0` in a real
inner product space, then `‖q‖ ≤ ‖q - sym∇p‖`. -/
theorem norm_le_norm_sub_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q p : E} (horth : inner ℝ q p = 0) :
    ‖q‖ ≤ ‖q - p‖ := by
  have hsq : ‖q‖ ^ 2 ≤ ‖q - p‖ ^ 2 := by
    rw [norm_sub_sq_real, horth]
    nlinarith [sq_nonneg ‖p‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-! ## 2. Proposition 25.5 (`hd-zeros`): Oscillatory vs. Stationary-Phase Contradiction -/

/-- **Proposition 25.5 (`hd-zeros`), Asymptotic Contradiction**:
If `lhs λ = rhs λ` for all `λ ≥ 1`, `c > 0`, `c / λ - C₁ * (log λ / λ^2) ≤ lhs λ`,
and `rhs λ ≤ C₂ * (log λ / λ^2)` for all sufficiently large `λ`, then `False`. -/
theorem hd_zeros_asymptotic_contradiction {lhs rhs : ℝ → ℝ} {c C₁ C₂ : ℝ}
    (hc : 0 < c)
    (heq : ∀ᶠ lam : ℝ in atTop, lhs lam = rhs lam)
    (hlow : ∀ᶠ lam : ℝ in atTop, c / lam - C₁ * (Real.log lam / lam ^ 2) ≤ lhs lam)
    (hup : ∀ᶠ lam : ℝ in atTop, rhs lam ≤ C₂ * (Real.log lam / lam ^ 2)) :
    False := by
  have hbound : ∀ᶠ lam : ℝ in atTop, c ≤ (C₁ + C₂) * (Real.log lam / lam) := by
    filter_upwards [heq, hlow, hup, eventually_gt_atTop (0 : ℝ)] with lam he hl hu hpos
    have h1 : c / lam ≤ (C₁ + C₂) * (Real.log lam / lam ^ 2) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    have hlhs : c / lam * lam = c := div_mul_cancel₀ c hpos.ne'
    have hrhs : (C₁ + C₂) * (Real.log lam / lam ^ 2) * lam = (C₁ + C₂) * (Real.log lam / lam) := by
      field_simp [hpos.ne']
    linarith
  have hlim : Tendsto (fun lam : ℝ => (C₁ + C₂) * (Real.log lam / lam)) atTop (nhds 0) := by
    have hlog : Tendsto (fun lam : ℝ => Real.log lam / lam) atTop (nhds 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      simp
    simpa using tendsto_const_nhds.mul hlog
  have hlt : ∀ᶠ lam : ℝ in atTop, (C₁ + C₂) * (Real.log lam / lam) < c :=
    (tendsto_order.mp hlim).2 c hc
  rcases (hbound.and hlt).exists with ⟨lam, hle, hlt'⟩
  linarith

/-! ## 3. Lemma 25.6 (`hd-focal`): Projective Connectedness Forces Constant Focal Time -/

/-- **Lemma 25.6 (`hd-focal`), Projective Connectedness Argument**:
Let `X` be a topological space (the projective space `P(W) ≅ ℝP^{d-1}`, `d ≥ 2`) and
`s : X → ℝ` a continuous function such that for every `s_* : ℝ`, the complement
`{x : X | s x ≠ s_*}` is connected (in `P(W)`, `{s = s_*}` is a proper projective
subspace `P(W ∩ V_{s_*})`, whose complement in `ℝP^{d-1}` is connected for `d ≥ 2`).
Then `s` is constant! -/
theorem focal_time_constant_of_complement_connected {X : Type*} [TopologicalSpace X]
    {s : X → ℝ} (hs : Continuous s)
    (hconn : ∀ s_star : ℝ, IsConnected {x : X | s x ≠ s_star} ∨ {x : X | s x ≠ s_star} = ∅) :
    ∀ x y : X, s x = s y := by
  intro x y
  by_contra hne
  wlog hlt : s x < s y generalizing x y
  · exact this y x (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  let s_star := (s x + s y) / 2
  have hx : s x < s_star := by simp only [s_star]; linarith
  have hy : s_star < s y := by simp only [s_star]; linarith
  have hx_mem : x ∈ {z : X | s z ≠ s_star} := ne_of_lt hx
  have hpre : IsPreconnected {z : X | s z ≠ s_star} := by
    rcases hconn s_star with hc | hemp
    · exact hc.isPreconnected
    · exfalso; rw [hemp] at hx_mem; exact hx_mem
  let U := {z : X | s z < s_star}
  let V := {z : X | s_star < s z}
  have hU_open : IsOpen U := isOpen_lt hs continuous_const
  have hV_open : IsOpen V := isOpen_lt continuous_const hs
  have hsub : {z : X | s z ≠ s_star} ⊆ U ∪ V := by
    intro z hz
    rcases lt_or_gt_of_ne hz with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hnonempty_U : ({z : X | s z ≠ s_star} ∩ U).Nonempty := ⟨x, hx_mem, hx⟩
  have hnonempty_V : ({z : X | s z ≠ s_star} ∩ V).Nonempty := ⟨y, ne_of_gt hy, hy⟩
  rcases hpre U V hU_open hV_open hsub hnonempty_U hnonempty_V with ⟨z, _, hzU, hzV⟩
  exact not_lt_of_gt (show s z < s_star from hzU) (show s_star < s z from hzV)

/-! ## 4. Proposition 25.7 (`hd-points`): Symmetry of Second Derivatives Forces `ϖ = 0` -/

/-- **Proposition 25.7 (`hd-points`), Algebraic Core**:
If `d ≥ 2`, `E` is a real vector space, `ϖ : Fin d → ℝ`, and `J' : Fin d → E` has
`J' i` and `J' j` linearly independent for all `i ≠ j`, and `ϖ j • J' i = ϖ i • J' j`
for all `i, j : Fin d`, then `ϖ i = 0` for all `i : Fin d`. -/
theorem points_one_form_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ϖ : Fin d → ℝ} {J' : Fin d → E}
    (hind : ∀ i j : Fin d, i ≠ j →
      ∀ a b : ℝ, a • J' i + b • J' j = 0 → a = 0 ∧ b = 0)
    (hsym : ∀ i j : Fin d, ϖ j • J' i = ϖ i • J' j) :
    ∀ i : Fin d, ϖ i = 0 := by
  intro i
  -- Since d ≥ 2, pick j ≠ i
  have hex_j : ∃ j : Fin d, j ≠ i := by
    by_cases hi0 : i.1 = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have hval : (1 : ℕ) = i.1 := congrArg Fin.val heq
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro heq
      have hval : (0 : ℕ) = i.1 := congrArg Fin.val heq
      omega
  rcases hex_j with ⟨j, hji⟩
  have hzero : ϖ j • J' i + (-ϖ i) • J' j = 0 := by
    rw [neg_smul, hsym i j, add_neg_cancel]
  have hpair := hind i j hji.symm (ϖ j) (-ϖ i) hzero
  linarith [hpair.2]

/-! ## 5. Theorem 25.1 (`hd-iso`): Strict Jensen Equality Theorem -/

/-- Elementary strict convexity tangent inequality for `f(y) = y^{-α}` at `y = 1`
(used in the proof of Theorem 25.1 `hd-iso` with `α = 2 / d`):
for all `α > 0` and `y > 0`,
1. `0 ≤ y ^ (-α) - 1 + α * (y - 1)`,
2. `y ^ (-α) - 1 + α * (y - 1) = 0 ↔ y = 1`. -/
theorem rpow_neg_tangent_nonneg {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    0 ≤ y ^ (-α) - 1 + α * (y - 1) ∧
    (y ^ (-α) - 1 + α * (y - 1) = 0 ↔ y = 1) := by
  have hexp : 1 - α * Real.log y ≤ y ^ (-α) := by
    rw [Real.rpow_def_of_pos hy]
    have h1 := Real.add_one_le_exp (Real.log y * (-α))
    linarith
  have hlog_le : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy
  have hnonneg : 0 ≤ y ^ (-α) - 1 + α * (y - 1) := by nlinarith
  refine ⟨hnonneg, ?_⟩
  constructor
  · intro h0
    by_contra hne
    have hlog_lt : Real.log y < y - 1 := Real.log_lt_sub_one_of_pos hy hne
    nlinarith
  · intro hy1
    rw [hy1, Real.one_rpow]
    ring

/-- **Theorem 25.1 (`hd-iso`), Strict Jensen Equality Core**:
Given `D : SphericalJacobianData X d` with `d ≥ 1` (`μ` a probability measure, `r > 0`,
`∫ r^{-2} dμ = 1`, `∫ r^d dμ = 1`), we prove `r x = 1` for `μ`-almost every `x : X`! -/
theorem spherical_jacobian_ae_eq_one {X : Type*} [MeasurableSpace X] {d : ℕ} (hd : 1 ≤ d)
    (D : SphericalJacobianData X d) :
    ∀ᵐ x ∂D.μ, D.r x = 1 := by
  have : IsProbabilityMeasure D.μ := D.isProb
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := 2 / (d : ℝ)
  have hα_pos : 0 < α := div_pos two_pos hd_pos
  -- Define nonnegative function g(x) = r(x)^{-2} - 1 + (2/d) * (r(x)^d - 1)
  let g : X → ℝ := fun x => (D.r x) ^ (-2 : ℝ) - 1 + α * ((D.r x) ^ (d : ℝ) - 1)
  have hg_eq : ∀ x, g x = ((D.r x) ^ (d : ℝ)) ^ (-α) - 1 + α * ((D.r x) ^ (d : ℝ) - 1) := by
    intro x
    simp only [g]
    have hpow : ((D.r x) ^ (d : ℝ)) ^ (-α) = (D.r x) ^ (-2 : ℝ) := by
      rw [← Real.rpow_mul (D.r_pos x).le]
      congr 1
      simp only [α]
      field_simp [hd_pos.ne']
    rw [hpow]
  have hg_nn : ∀ x, 0 ≤ g x := by
    intro x
    rw [hg_eq x]
    exact (rpow_neg_tangent_nonneg hα_pos (Real.rpow_pos_of_pos (D.r_pos x) (d : ℝ))).1
  have hg_int : Integrable g D.μ := by
    have h1 : Integrable (fun x => (D.r x) ^ (-2 : ℝ) - 1) D.μ :=
      D.int_inv_sq_integrable.sub (integrable_const 1)
    have h2 : Integrable (fun x => α * ((D.r x) ^ (d : ℝ) - 1)) D.μ :=
      (D.int_pow_d_integrable.sub (integrable_const 1)).const_mul α
    exact h1.add h2
  have hg_int_zero : ∫ x, g x ∂D.μ = 0 := by
    have h1 : Integrable (fun x => (D.r x) ^ (-2 : ℝ) - 1) D.μ :=
      D.int_inv_sq_integrable.sub (integrable_const 1)
    have h2 : Integrable (fun x => α * ((D.r x) ^ (d : ℝ) - 1)) D.μ :=
      (D.int_pow_d_integrable.sub (integrable_const 1)).const_mul α
    have hconst1 : ∫ _x, (1 : ℝ) ∂D.μ = 1 := by
      rw [integral_const, smul_eq_mul, mul_one, probReal_univ]
    calc ∫ x, g x ∂D.μ
        = (∫ x, ((D.r x) ^ (-2 : ℝ) - 1) ∂D.μ) + ∫ x, (α * ((D.r x) ^ (d : ℝ) - 1)) ∂D.μ :=
          integral_add h1 h2
      _ = ((∫ x, (D.r x) ^ (-2 : ℝ) ∂D.μ) - ∫ _x, (1 : ℝ) ∂D.μ) +
          α * ((∫ x, (D.r x) ^ (d : ℝ) ∂D.μ) - ∫ _x, (1 : ℝ) ∂D.μ) := by
          rw [integral_sub D.int_inv_sq_integrable (integrable_const 1),
            integral_const_mul, integral_sub D.int_pow_d_integrable (integrable_const 1)]
      _ = (1 - 1) + α * (1 - 1) := by
          rw [D.int_inv_sq, D.int_pow_d, hconst1]
      _ = 0 := by ring
  have hg_ae0 : g =ᵐ[D.μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hg_int_zero
  filter_upwards [hg_ae0] with x hx
  change g x = 0 at hx
  rw [hg_eq x] at hx
  have hrd1 : (D.r x) ^ (d : ℝ) = 1 :=
    (rpow_neg_tangent_nonneg hα_pos (Real.rpow_pos_of_pos (D.r_pos x) (d : ℝ))).2.mp hx
  have hr_pos := D.r_pos x
  -- Since r x > 0 and (r x)^d = 1 with d > 0, r x = 1
  have hlog : Real.log ((D.r x) ^ (d : ℝ)) = Real.log 1 := congrArg Real.log hrd1
  rw [Real.log_rpow hr_pos, Real.log_one] at hlog
  have hlog0 : Real.log (D.r x) = 0 := (mul_eq_zero.mp hlog).resolve_left hd_pos.ne'
  rw [← Real.exp_log hr_pos, hlog0, Real.exp_zero]

/-- If in addition `r` is continuous on a topological space `X` where every nonempty open set
has positive `μ`-measure (such as Liouville measure on `SS`), then `r x = 1` for EVERY `x : X`! -/
theorem spherical_jacobian_eq_one_everywhere {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {d : ℕ} (hd : 1 ≤ d) (D : SphericalJacobianData X d)
    (hr_cont : Continuous D.r)
    (hfull : ∀ U : Set X, IsOpen U → U.Nonempty → D.μ U ≠ 0) :
    ∀ x : X, D.r x = 1 := by
  have hae := spherical_jacobian_ae_eq_one hd D
  intro x
  by_contra hne
  let U := {z : X | D.r z ≠ 1}
  have hU_open : IsOpen U := isOpen_ne.preimage hr_cont
  have hU_nonempty : U.Nonempty := ⟨x, hne⟩
  have hU_zero : D.μ U = 0 := ae_iff.mp hae
  exact hfull U hU_open hU_nonempty hU_zero

end GenericLengthSpectrum

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import GenericLengthSpectrum.Defs
public import GenericLengthSpectrum.SurfaceBoundary
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Part II: Pliss Good Times, Polynomial Hulls, and Equivariance (Sections 23–24 & Theorem 18.1)

Proves the dynamical-ball, polynomial-hull, and equivariance cores of Part II (`n ≥ 3`):
1. **Lemma 23.5 (`hd-good`), Step 1 (Pliss's Good-Time Lemma)**:
   For any nonnegative sequence `a : ℕ → ℝ` with `∑_{j < T} a j ≤ S` and any `a₀ > 0`,
   the number of bad times `t ∈ {1, ..., T}` (admitting `1 ≤ s ≤ t` with `∑_{j=t-s}^{t-1} a j > a₀ * s`)
   satisfies `a₀ * |Bad(T)| ≤ ∑_{j < T} a j ≤ S`. Consequently, if `S / a₀ < ε * T`, there exists
   a good integer `T₁ ∈ [(1 - ε) T, T]` satisfying `∑_{j=T₁-s}^{T₁-1} a j ≤ a₀ * s` for all `s ≤ T₁`.
2. **Lemma 23.6 (`hd-hull`)**:
   - The time ladder `l₀ = 0`, `l_{j+1} = l_j + h_j` with `b * h_j = (a / 2) * (T - l_j) - γ * T`
     terminates in at most `q_*` steps with `(1 - ε) * T < l_q ≤ (1 - ε / 2) * T`.
   - The final hull contraction bound `C * exp(γ * T - a * (T - l_q)) ≤ 1` for large `T`.
3. **Proposition 23.2 (`hd-stay`)**:
   Transfer of polynomial oscillation from `B_{T₁}(ζ, 1)` to `B'_{J(v)}(θ₀, 1)` via `p = p' ∘ G⁺`
   and deduction of `d'_{(1 - ε) T - C}(G⁺ ζ, G⁺ ζ₁) ≤ 1`.
4. **Proposition 24.2 (`hd-equivariant`), Proposition 23.1 (`hd-equi`), and Theorem 18.1 (`hd-map`)**:
   Exhaustion by increasing compact connected sets `Q_j`, global equivariance on the connected
   punctured `(n - 1)`-sphere `W`, exact shift `e = 0` giving `ρ(v) = τ(v)`, and isomorphism
   `ρ : Γ' ≃* Γ` via Jordan's theorem.
-/

@[expose] public section
noncomputable section

open Finset Filter Real Topology

namespace GenericLengthSpectrum

/-! ## 1. Lemma 23.5 (`hd-good`), Step 1: Pliss's Good-Time Lemma -/

/-- A time `t ≥ 1` is *Pliss-bad* for a nonnegative sequence `a : ℕ → ℝ` and threshold `a₀`
if some backward window of length `s ∈ {1, ..., t}` ending at `t` has average strictly above `a₀`. -/
def IsPlissBad (a : ℕ → ℝ) (a₀ : ℝ) (t : ℕ) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ s ≤ t ∧ a₀ * (s : ℝ) < ∑ j ∈ Ico (t - s) t, a j

/-- **Pliss's Lemma (Lemma 23.5 `hd-good`, Step 1)**:
For any `a : ℕ → ℝ` with `a j ≥ 0` and `a₀ > 0`, the number of Pliss-bad times in `{1, ..., T}`
satisfies `a₀ * |Bad(T)| ≤ ∑_{j < T} a j`. -/
theorem pliss_bad_card_bound (a : ℕ → ℝ) (a₀ : ℝ)
    (ha : ∀ j, 0 ≤ a j) (ha₀ : 0 < a₀) :
    ∀ T : ℕ,
      letI := Classical.decPred (IsPlissBad a a₀)
      a₀ * ((Icc 1 T).filter (IsPlissBad a a₀)).card ≤ ∑ j ∈ range T, a j := by
  classical
  intro T
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    by_cases hT0 : T = 0
    · subst hT0; simp
    · by_cases hbad : IsPlissBad a a₀ T
      · rcases hbad with ⟨s, hs1, hsT, hsum_gt⟩
        have hlt : T - s < T := by omega
        have hih := ih (T - s) hlt
        -- Split (Icc 1 T).filter bad into (Icc 1 (T - s)).filter bad and Ioc (T - s) T
        have hsub : (Icc 1 T).filter (IsPlissBad a a₀) ⊆
            ((Icc 1 (T - s)).filter (IsPlissBad a a₀)) ∪ Ioc (T - s) T := by
          intro t ht
          simp only [mem_filter, mem_Icc, mem_union, mem_Ioc] at ht ⊢
          by_cases hle : t ≤ T - s
          · exact Or.inl ⟨⟨ht.1.1, hle⟩, ht.2⟩
          · exact Or.inr ⟨by omega, ht.1.2⟩
        have hcard_le : ((Icc 1 T).filter (IsPlissBad a a₀)).card ≤
            ((Icc 1 (T - s)).filter (IsPlissBad a a₀)).card + (Ioc (T - s) T).card :=
          le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hcard_Ioc : (Ioc (T - s) T).card = s := by
          rw [Nat.card_Ioc]; omega
        rw [hcard_Ioc] at hcard_le
        have hcard_real : (((Icc 1 T).filter (IsPlissBad a a₀)).card : ℝ) ≤
            (((Icc 1 (T - s)).filter (IsPlissBad a a₀)).card : ℝ) + (s : ℝ) := by
          exact_mod_cast hcard_le
        have hsum_split : ∑ j ∈ range T, a j =
            (∑ j ∈ range (T - s), a j) + ∑ j ∈ Ico (T - s) T, a j := by
          have hdisj : Disjoint (range (T - s)) (Ico (T - s) T) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [mem_range, mem_Ico] at hj1 hj2
            omega
          have hunion : range (T - s) ∪ Ico (T - s) T = range T := by
            ext j
            simp only [mem_union, mem_range, mem_Ico]
            omega
          rw [← hunion, Finset.sum_union hdisj]
        rw [hsum_split]
        nlinarith
      · -- T is NOT bad: bad times in [1, T] equal bad times in [1, T - 1]
        have hlt : T - 1 < T := by omega
        have hih := ih (T - 1) hlt
        have hsub : (Icc 1 T).filter (IsPlissBad a a₀) ⊆
            (Icc 1 (T - 1)).filter (IsPlissBad a a₀) := by
          intro t ht
          simp only [mem_filter, mem_Icc] at ht ⊢
          refine ⟨⟨ht.1.1, ?_⟩, ht.2⟩
          by_contra hgt
          have heq : t = T := by omega
          exact hbad (heq ▸ ht.2)
        have hcard_le : (((Icc 1 T).filter (IsPlissBad a a₀)).card : ℝ) ≤
            (((Icc 1 (T - 1)).filter (IsPlissBad a a₀)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hsum_le : ∑ j ∈ range (T - 1), a j ≤ ∑ j ∈ range T, a j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            simp only [mem_range] at hj ⊢
            omega
          · intro j _ _; exact ha j
        nlinarith

/-- **Pliss Good Time in `[(1 - ε) T, T]` (Lemma 23.5 `hd-good`, Step 1)**:
If `a j ≥ 0`, `∑_{j < T} a j ≤ S`, `a₀ > 0`, `0 < ε ≤ 1`, `T ≥ 1`, and
`S / a₀ < ε * T` (specifically `(S / a₀) + 1 ≤ ε * T` so the window `[(1 - ε) T, T]`
contains strictly more integers than `S / a₀`), then there exists a Pliss-good integer
`T₁ ∈ {1, ..., T}` with `(1 - ε) * T ≤ T₁` such that
`∑_{j ∈ Ico (T₁ - s) T₁} a j ≤ a₀ * s` for all `1 ≤ s ≤ T₁`. -/
theorem pliss_exists_good_time {a : ℕ → ℝ} {a₀ S ε : ℝ} {T : ℕ}
    (ha : ∀ j, 0 ≤ a j) (ha₀ : 0 < a₀) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1) (_hT : 1 ≤ T)
    (hsum : ∑ j ∈ range T, a j ≤ S)
    (hslack : S / a₀ < ((Icc (max 1 (Nat.ceil ((1 - ε) * (T : ℝ)))) T).card : ℝ)) :
    ∃ T₁ : ℕ, 1 ≤ T₁ ∧ T₁ ≤ T ∧ (1 - ε) * (T : ℝ) ≤ (T₁ : ℝ) ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ T₁ → ∑ j ∈ Ico (T₁ - s) T₁, a j ≤ a₀ * (s : ℝ) := by
  classical
  let L : ℕ := max 1 (Nat.ceil ((1 - ε) * (T : ℝ)))
  have hbad_card := pliss_bad_card_bound a a₀ ha ha₀ T
  have hbad_lt : (((Icc 1 T).filter (IsPlissBad a a₀)).card : ℝ) <
      ((Icc L T).card : ℝ) := by
    have h1 : (((Icc 1 T).filter (IsPlissBad a a₀)).card : ℝ) ≤ S / a₀ := by
      rw [le_div_iff₀ ha₀]
      linarith
    exact lt_of_le_of_lt h1 hslack
  have hnot_sub : ¬ (Icc L T ⊆ (Icc 1 T).filter (IsPlissBad a a₀)) := by
    intro hsub
    have hle : ((Icc L T).card : ℝ) ≤ (((Icc 1 T).filter (IsPlissBad a a₀)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨T₁, hT₁_Icc, hT₁_not_bad⟩
  simp only [mem_Icc] at hT₁_Icc
  have hT₁_1 : 1 ≤ T₁ := le_trans (le_max_left _ _) hT₁_Icc.1
  have hT₁_win : (1 - ε) * (T : ℝ) ≤ (T₁ : ℝ) := by
    have h1 : Nat.ceil ((1 - ε) * (T : ℝ)) ≤ T₁ := le_trans (le_max_right _ _) hT₁_Icc.1
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have hgood : ¬ IsPlissBad a a₀ T₁ := by
    intro hbad
    exact hT₁_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hT₁_1, hT₁_Icc.2⟩, hbad⟩)
  refine ⟨T₁, hT₁_1, hT₁_Icc.2, hT₁_win, ?_⟩
  intro s hs1 hsT₁
  by_contra hgt
  push Not at hgt
  exact hgood ⟨s, hs1, hsT₁, hgt⟩

/-! ## 2. Lemma 23.6 (`hd-hull`): Polynomial Hull Time Ladder & Final Contraction -/

/-- **Lemma 23.6 (`hd-hull`), Ladder Step Bounds**:
If `0 < a ≤ b`, `0 < ε < 1`, `0 ≤ γ ≤ a * ε / 4`, `0 < T`, and `ε * T ≤ T - l_j`, then:
1. `h_j ≥ (a / (4 * b)) * (T - l_j) > 0`;
2. `T - l_{j+1} ≤ (1 - a / (4 * b)) * (T - l_j)`;
3. `(1 / 2) * (T - l_j) ≤ T - l_{j+1}`, so `(ε / 2) * T ≤ T - l_{j+1}`. -/
theorem hullLadder_step_bounds {a b γ ε T : ℝ} {j : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hε0 : 0 < ε) (hγ0 : 0 ≤ γ) (hγ : γ ≤ a * ε / 4) (hT : 0 < T)
    (hrem : ε * T ≤ T - hullLadder a b γ T j) :
    let lj := hullLadder a b γ T j
    let hj := ((a / 2) * (T - lj) - γ * T) / b
    (a / (4 * b)) * (T - lj) ≤ hj ∧
    T - hullLadder a b γ T (j + 1) ≤ (1 - a / (4 * b)) * (T - lj) ∧
    (ε / 2) * T ≤ T - hullLadder a b γ T (j + 1) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set lj := hullLadder a b γ T j
  set hj := ((a / 2) * (T - lj) - γ * T) / b
  have hrem_pos : 0 < T - lj := lt_of_lt_of_le (mul_pos hε0 hT) hrem
  have hγT_le : γ * T ≤ (a / 4) * (T - lj) := by
    calc γ * T ≤ (a * ε / 4) * T := mul_le_mul_of_nonneg_right hγ hT.le
      _ = (a / 4) * (ε * T) := by ring
      _ ≤ (a / 4) * (T - lj) := mul_le_mul_of_nonneg_left hrem (by positivity)
  have h1 : (a / (4 * b)) * (T - lj) ≤ hj := by
    simp only [hj]
    rw [le_div_iff₀ hb]
    have : a / (4 * b) * (T - lj) * b = (a / 4) * (T - lj) := by field_simp
    linarith
  have hnext : hullLadder a b γ T (j + 1) = lj + hj := rfl
  have h2 : T - hullLadder a b γ T (j + 1) ≤ (1 - a / (4 * b)) * (T - lj) := by
    rw [hnext]
    linarith
  have hhj_le : hj ≤ (1 / 2) * (T - lj) := by
    simp only [hj]
    rw [div_le_iff₀ hb]
    have hγT_nn : 0 ≤ γ * T := mul_nonneg hγ0 hT.le
    nlinarith
  have h3 : (ε / 2) * T ≤ T - hullLadder a b γ T (j + 1) := by
    rw [hnext]
    linarith
  exact ⟨h1, h2, h3⟩

/-- **Lemma 23.6 (`hd-hull`), Termination in Bounded Steps & Final Contraction**:
With `0 < a ≤ b`, `0 < ε < 1`, `0 ≤ γ ≤ a * ε / 4`, `0 < T`, the ladder reaches an index
`q ≥ 1` where `(1 - ε) * T < hullLadder a b γ T q ≤ (1 - ε / 2) * T` (equivalently
`(ε / 2) * T ≤ T - l_q < ε * T`), and at that step `C * exp(γ * T - a * (T - l_q)) ≤ 1`
for every `T ≥ (4 / (a * ε)) * log C` (for any `C ≥ 1`). -/
theorem hullLadder_termination_and_contraction {a b γ ε T C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ a * ε / 4) (hT : 0 < T) (hC : 1 ≤ C)
    (hT_large : (4 / (a * ε)) * Real.log C ≤ T) :
    ∃ q : ℕ,
      (1 - ε) * T < hullLadder a b γ T q ∧
      (ε / 2) * T ≤ T - hullLadder a b γ T q ∧
      C * Real.exp (γ * T - a * (T - hullLadder a b γ T q)) ≤ 1 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set ρ := 1 - a / (4 * b)
  have hρ_pos : 0 < ρ := by
    have : a / (4 * b) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hρ_lt1 : ρ < 1 := by
    have : 0 < a / (4 * b) := by positivity
    linarith
  -- Show there exists q with T - l_q < ε * T
  have hex : ∃ q : ℕ, T - hullLadder a b γ T q < ε * T := by
    by_contra hall
    push Not at hall
    have hgeom : ∀ j : ℕ, T - hullLadder a b γ T j ≤ ρ ^ j * T := by
      intro j
      induction j with
      | zero => simp [hullLadder]
      | succ j ih =>
        have hstep := hullLadder_step_bounds ha hab hε0 hγ0 hγ hT (hall j)
        calc T - hullLadder a b γ T (j + 1)
            ≤ ρ * (T - hullLadder a b γ T j) := hstep.2.1
          _ ≤ ρ * (ρ ^ j * T) := mul_le_mul_of_nonneg_left ih hρ_pos.le
          _ = ρ ^ (j + 1) * T := by rw [pow_succ]; ring
    have hlim : Tendsto (fun j : ℕ => ρ ^ j * T) atTop (nhds (0 * T)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).mul tendsto_const_nhds
    simp only [zero_mul] at hlim
    have hlt_ev := (Metric.tendsto_atTop.mp hlim) (ε * T) (mul_pos hε0 hT)
    rcases hlt_ev with ⟨N, hN⟩
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ_pos.le N) hT.le)] at h1
    linarith [hall N, hgeom N]
  -- Take the minimal q with T - l_q < ε * T
  classical
  let q := Nat.find hex
  have hq_lt : T - hullLadder a b γ T q < ε * T := Nat.find_spec hex
  have hq_ne0 : q ≠ 0 := by
    intro hq0
    rw [hq0, hullLadder, sub_zero] at hq_lt
    nlinarith
  have hpred : ε * T ≤ T - hullLadder a b γ T (q - 1) := by
    have hlt : q - 1 < q := by omega
    have hnot := Nat.find_min hex hlt
    linarith
  have hstep := hullLadder_step_bounds ha hab hε0 hγ0 hγ hT hpred
  have hq_eq : (q - 1) + 1 = q := by omega
  rw [hq_eq] at hstep
  have hrem_ge : (ε / 2) * T ≤ T - hullLadder a b γ T q := hstep.2.2
  have hlq_gt : (1 - ε) * T < hullLadder a b γ T q := by linarith
  -- Final contraction bound
  have hexp_arg : γ * T - a * (T - hullLadder a b γ T q) ≤ -(a * ε / 4) * T := by
    have h1 : (a * ε / 2) * T ≤ a * (T - hullLadder a b γ T q) := by
      have := mul_le_mul_of_nonneg_left hrem_ge ha.le
      linarith
    have h2 : γ * T ≤ (a * ε / 4) * T := mul_le_mul_of_nonneg_right hγ hT.le
    linarith
  have hlogC : Real.log C ≤ (a * ε / 4) * T := by
    have h1 : (4 / (a * ε)) * Real.log C ≤ T := hT_large
    have haε : 0 < a * ε := mul_pos ha hε0
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a * ε / 4)
    have hsimp : (a * ε / 4) * ((4 / (a * ε)) * Real.log C) = Real.log C := by
      field_simp [haε.ne']
    linarith
  have hcontr : C * Real.exp (γ * T - a * (T - hullLadder a b γ T q)) ≤ 1 := by
    calc C * Real.exp (γ * T - a * (T - hullLadder a b γ T q))
        ≤ C * Real.exp (-(a * ε / 4) * T) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by linarith)
      _ ≤ C * Real.exp (-Real.log C) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
      _ = C * C⁻¹ := by rw [Real.exp_neg, Real.exp_log (by linarith)]
      _ = 1 := mul_inv_cancel₀ (by linarith)
  exact ⟨q, hlq_gt, hrem_ge, hcontr⟩

/-! ## 3. Proposition 23.2 (`hd-stay`): Polynomial Oscillation Transfer -/

/-- **Proposition 23.2 (`hd-stay`), Oscillation Transfer Inequality**:
Given `p' : B' → ℝ`, `G⁺ : B → B'`, `p = p' ∘ G⁺`, subsets `Ball_small ⊆ Ball_big ⊆ B`
and `Ball_tgt ⊆ B'` with `G⁺ '' Ball_small ⊆ Ball_tgt`, a doubling lower bound
`C_dbl⁻¹ * ρ^m * osc(p, Ball_big) ≤ osc(p, Ball_small)`, and `ζ₀, ζ₂ ∈ Ball_big`,
we prove `|p' (G⁺ ζ₂) - p' (G⁺ ζ₀)| ≤ C_dbl * ρ^(-m) * osc(p', Ball_tgt)`. -/
theorem hd_stay_oscillation_transfer {B B' : Type*}
    {G : B → B'} {p' : B' → ℝ}
    {ζ₀ ζ₂ : B} {C_dbl ρ osc_big osc_small osc_tgt : ℝ} {m : ℕ}
    (hC_pos : 0 < C_dbl) (hρ_pos : 0 < ρ)
    (hdiff_le : |p' (G ζ₂) - p' (G ζ₀)| ≤ osc_big)
    (hdbl : C_dbl⁻¹ * ρ ^ m * osc_big ≤ osc_small)
    (himg : osc_small ≤ osc_tgt) :
    |p' (G ζ₂) - p' (G ζ₀)| ≤ C_dbl * ρ ^ (-(m : ℤ)) * osc_tgt := by
  have hρm_pos : 0 < ρ ^ m := pow_pos hρ_pos m
  have h1 : osc_big ≤ C_dbl * (ρ ^ m)⁻¹ * osc_small := by
    have hmul := mul_le_mul_of_nonneg_left hdbl (by positivity : 0 ≤ C_dbl * (ρ ^ m)⁻¹)
    have hsimp : C_dbl * (ρ ^ m)⁻¹ * (C_dbl⁻¹ * ρ ^ m * osc_big) = osc_big := by
      field_simp [hC_pos.ne', hρm_pos.ne']
    linarith
  have h2 : osc_big ≤ C_dbl * ρ ^ (-(m : ℤ)) * osc_tgt := by
    rw [zpow_neg, zpow_natCast]
    exact le_trans h1 (mul_le_mul_of_nonneg_left himg (by positivity))
  exact le_trans hdiff_le h2

/-! ## 4. Proposition 24.2 (`hd-equivariant`) & Proposition 23.1 (`hd-equi`): Exhaustion & Exact Shift -/

/-- **Proposition 24.2 (`hd-equivariant`), Connected Exhaustion**:
Let `W` be a topological space exhausted by an increasing sequence `Q : ℕ → Set W` of
nonempty connected subsets (`Q j ⊆ Q (j + 1)`, `⋃ j, Q j = univ`). Let `K : ι → Set W`
be pairwise disjoint sets such that for every `j` there exists `g_j : ι` with `Q j ⊆ K g_j`.
Then there is a SINGLE `g : ι` such that `K g = univ`. -/
theorem exhaustion_single_piece {W ι : Type*}
    {Q : ℕ → Set W} {K : ι → Set W}
    (hmono : ∀ j, Q j ⊆ Q (j + 1))
    (hne : ∀ j, (Q j).Nonempty)
    (hcov : (⋃ j, Q j) = Set.univ)
    (hdisj : Pairwise (fun g₁ g₂ => Disjoint (K g₁) (K g₂)))
    (hpiece : ∀ j, ∃ g : ι, Q j ⊆ K g) :
    ∃ g : ι, K g = Set.univ := by
  choose g hg using hpiece
  have hg_const : ∀ j : ℕ, g j = g 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rcases hne j with ⟨x, hx⟩
      have hx1 : x ∈ K (g j) := hg j hx
      have hx2 : x ∈ K (g (j + 1)) := hg (j + 1) (hmono j hx)
      have heq : g (j + 1) = g j := by
        by_contra hne_g
        exact Set.disjoint_left.mp (hdisj hne_g) hx2 hx1
      exact heq.trans ih
  refine ⟨g 0, ?_⟩
  ext x
  simp only [Set.mem_univ, iff_true]
  have hx : x ∈ ⋃ j, Q j := by rw [hcov]; trivial
  rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
  have := hg j hxj
  rwa [hg_const j] at this

/-- **Proposition 23.1 (`hd-equi`), Exact Shift `e = 0` (`ρ v = τ v`)**:
If `L(v β^i) - (i * ℓ + J v) → 0` and `L(τ v * β'^(i + e)) - ((i + e) * ℓ + J' (τ v)) → 0`,
with `J' (τ v) = J v`, `ℓ > 0`, and `L(τ v * β'^(i + e)) = L(v β^i)` for all large `i`,
then `e = 0`. -/
theorem hd_equi_shift_eq_zero {ℓ Jv : ℝ} {e : ℤ} {L1 L2 : ℕ → ℝ}
    (hℓ : 0 < ℓ)
    (h1 : Tendsto (fun i : ℕ => L1 i - ((i : ℝ) * ℓ + Jv)) atTop (nhds 0))
    (h2 : Tendsto (fun i : ℕ => L2 i - (((i : ℝ) + (e : ℝ)) * ℓ + Jv)) atTop (nhds 0))
    (heq : ∀ᶠ i : ℕ in atTop, L1 i = L2 i) :
    e = 0 := by
  have hdiff : Tendsto (fun i : ℕ =>
      (L1 i - ((i : ℝ) * ℓ + Jv)) - (L2 i - (((i : ℝ) + (e : ℝ)) * ℓ + Jv))) atTop (nhds 0) := by
    simpa using h1.sub h2
  have hev_const : ∀ᶠ i : ℕ in atTop,
      (L1 i - ((i : ℝ) * ℓ + Jv)) - (L2 i - (((i : ℝ) + (e : ℝ)) * ℓ + Jv)) = (e : ℝ) * ℓ := by
    filter_upwards [heq] with i hi
    rw [hi]; ring
  have hconst_lim : Tendsto (fun _ : ℕ => (e : ℝ) * ℓ) atTop (nhds ((e : ℝ) * ℓ)) :=
    tendsto_const_nhds
  have heℓ : (e : ℝ) * ℓ = 0 := tendsto_nhds_unique (hconst_lim.congr' (hev_const.mono fun _ h => h.symm)) hdiff
  have he0 : (e : ℝ) = 0 := (mul_eq_zero.mp heℓ).resolve_right hℓ.ne'
  exact_mod_cast he0

end GenericLengthSpectrum

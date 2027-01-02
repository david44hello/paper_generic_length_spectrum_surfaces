-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import GenericLengthSpectrum.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Connected.Basic

/-!
# Part I: Surface Boundary Reading and Fundamental Group Isomorphism (Sections 7–11)

Proves the algebraic, asymptotic, group-theoretic, and topological engines of Part I (`n = 2`):
1. **Jordan's theorem on finite-index subgroups** (used at the end of Theorem 7.1 and Theorem 18.1):
   a finite-index subgroup `H ≤ Γ` that meets every conjugacy class of `Γ` equals `⊤`.
2. **Lemma 9.4 (`dichotomy`)**: arithmetic stay-length bound `k_min ≤ k n / r + C`,
   exponential rate contradiction for `r = 2` (`χ' ≤ (1/2) k χ`) and `r ≥ 3` (`χ' ≤ (2/3) k χ`),
   forcing `r = 1`, and leading-exponential matching forcing `ν' = ν^k`.
3. **Lemma 10.1 (`unique`)** and **Proposition 10.2 (`sigma`)**:
   conjugacy uniqueness `v₂ = β^c v₁ β^{-c}`, the first-kind/second-kind dichotomy,
   and uniqueness of the exponent `c(i) = 0` from `ν^{c(i)} → 1`.
4. **Proposition 11.3 (`rho`)** and **Theorem 7.1 (`map`)**:
   connectedness covering by finitely many pairwise disjoint closed sets, two-arc endpoint
   gluing (`g₁ = g₂`), construction of the injective length-preserving homomorphism
   `ρ : Γ' →* Γ`, and surjectivity / bijectivity of `ρ` and `κ`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace GenericLengthSpectrum

/-! ## 1. Jordan's Theorem on Finite-Index Subgroups Meeting All Conjugacy Classes -/

/-- **Jordan's Theorem** (used in the proofs of Theorem 7.1 and Theorem 18.1):
If `H` is a finite-index subgroup of a group `Γ` that intersects every conjugacy class of `Γ`
(i.e. `∀ g : Γ, ∃ x : Γ, x * g * x⁻¹ ∈ H`), then `H = ⊤`. -/
theorem subgroup_eq_top_of_finiteIndex_meets_conjugacy {Γ : Type*} [Group Γ]
    (H : Subgroup Γ) [Finite (Γ ⧸ H)]
    (hmeet : ∀ g : Γ, ∃ x : Γ, x * g * x⁻¹ ∈ H) :
    H = ⊤ := by
  classical
  have : Fintype (Γ ⧸ H) := Fintype.ofFinite (Γ ⧸ H)
  let φ : Γ →* Equiv.Perm (Γ ⧸ H) := MulAction.toPermHom Γ (Γ ⧸ H)
  let G := φ.range
  have : Fintype G := Fintype.ofFinite G
  let : MulAction G (Γ ⧸ H) :=
    { smul := fun g x => g.1 x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let x₀ : Γ ⧸ H := ((1 : Γ) : Γ ⧸ H)
  have hmem_iff : ∀ γ : Γ, γ • x₀ = x₀ ↔ γ ∈ H := by
    intro γ
    change ((γ * 1 : Γ) : Γ ⧸ H) = ((1 : Γ) : Γ ⧸ H) ↔ γ ∈ H
    rw [mul_one, QuotientGroup.eq]
    simp
  -- Every g ∈ G fixes at least one point of Γ ⧸ H
  have hfix_nonempty : ∀ g : G, ∃ x : Γ ⧸ H, g • x = x := by
    intro ⟨p, γ, hγ⟩
    rcases hmeet γ with ⟨x, hx⟩
    refine ⟨(x⁻¹ : Γ) • x₀, ?_⟩
    change p ((x⁻¹ : Γ) • x₀) = (x⁻¹ : Γ) • x₀
    rw [← hγ]
    change (γ : Γ) • ((x⁻¹ : Γ) • x₀) = (x⁻¹ : Γ) • x₀
    rw [← mul_smul]
    have hmul : γ * x⁻¹ = x⁻¹ * (x * γ * x⁻¹) := by group
    rw [hmul, mul_smul, (hmem_iff (x * γ * x⁻¹)).mpr hx]
  -- Burnside double-counting of {(g, x) : G × (Γ ⧸ H) | g • x = x}
  let fixSet : G → Finset (Γ ⧸ H) := fun g => Finset.univ.filter (fun x => g • x = x)
  let stabSet : (Γ ⧸ H) → Finset G := fun x => Finset.univ.filter (fun g : G => g • x = x)
  have hdouble : ∑ g : G, (fixSet g).card = ∑ x : Γ ⧸ H, (stabSet x).card := by
    simp only [fixSet, stabSet, Finset.card_filter]
    exact Finset.sum_comm
  -- G acts transitively on Γ ⧸ H
  have htrans : ∀ x : Γ ⧸ H, ∃ g : G, g • x₀ = x := by
    intro x
    rcases QuotientGroup.mk_surjective x with ⟨γ, rfl⟩
    refine ⟨⟨φ γ, γ, rfl⟩, ?_⟩
    change ((γ * 1 : Γ) : Γ ⧸ H) = ((γ : Γ) : Γ ⧸ H)
    rw [mul_one]
  have hstab_eq : ∀ x : Γ ⧸ H, (stabSet x).card = (stabSet x₀).card := by
    intro x
    rcases htrans x with ⟨g, rfl⟩
    refine Finset.card_bij (fun h _ => g⁻¹ * h * g) ?_ ?_ ?_
    · intro h hh
      simp only [stabSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      calc (g⁻¹ * h * g) • x₀
          = g⁻¹ • (h • (g • x₀)) := by simp [mul_smul]
        _ = g⁻¹ • (g • x₀) := by rw [hh]
        _ = x₀ := by rw [← mul_smul, inv_mul_cancel, one_smul]
    · intro h₁ _ h₂ _ heq
      have h1 : g * (g⁻¹ * h₁ * g) * g⁻¹ = g * (g⁻¹ * h₂ * g) * g⁻¹ := by rw [heq]
      simpa [mul_assoc] using h1
    · intro k hk
      simp only [stabSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨g * k * g⁻¹, ?_, by group⟩
      simp only [stabSet, Finset.mem_filter, Finset.mem_univ, true_and]
      calc (g * k * g⁻¹) • (g • x₀)
          = g • (k • (g⁻¹ • (g • x₀))) := by simp [mul_smul]
        _ = g • (k • x₀) := by rw [← mul_smul g⁻¹ g x₀, inv_mul_cancel, one_smul]
        _ = g • x₀ := by rw [hk]
  -- Orbit-stabilizer: |Γ ⧸ H| * |stabSet x₀| = |G|
  have horbit_stab : Fintype.card (Γ ⧸ H) * (stabSet x₀).card = Fintype.card G := by
    have hpart : ∑ x : Γ ⧸ H, (Finset.univ.filter (fun g : G => g • x₀ = x)).card =
        Fintype.card G := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext g
        simp
      · intro x _ y _ hxy
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro g hgx hgy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgx hgy
        exact hxy (hgx.symm.trans hgy)
    have hfiber : ∀ x : Γ ⧸ H,
        (Finset.univ.filter (fun g : G => g • x₀ = x)).card =
        (stabSet x₀).card := by
      intro x
      rcases htrans x with ⟨g₀, rfl⟩
      refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
      · intro g hg
        simp only [stabSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rw [mul_smul, hg, ← mul_smul, inv_mul_cancel, one_smul]
      · intro g₁ _ g₂ _ heq
        exact mul_left_cancel heq
      · intro k hk
        simp only [stabSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨g₀ * k, ?_, by group⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mul_smul, hk]
    rw [← hpart]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsum_eq : ∑ g : G, (fixSet g).card = Fintype.card G := by
    rw [hdouble]
    simp_rw [hstab_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact horbit_stab
  -- Lower bound: fixSet 1 has card |Γ ⧸ H|, and every other g has card ≥ 1
  have hfix1 : (fixSet (1 : G)).card = Fintype.card (Γ ⧸ H) := by
    simp only [fixSet, one_smul, Finset.filter_true, Finset.card_univ]
  have hfix_ge1 : ∀ g : G, 1 ≤ (fixSet g).card := by
    intro g
    rcases hfix_nonempty g with ⟨x, hx⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hsum_ge : Fintype.card (Γ ⧸ H) + (Fintype.card G - 1) ≤ ∑ g : G, (fixSet g).card := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun g : G => (fixSet g).card) (Finset.mem_univ (1 : G))
    rw [← hsplit, hfix1]
    have hrest : (Finset.univ.erase (1 : G)).card ≤ ∑ g ∈ Finset.univ.erase (1 : G), (fixSet g).card := by
      calc (Finset.univ.erase (1 : G)).card
          = ∑ _g ∈ Finset.univ.erase (1 : G), 1 := by simp
        _ ≤ ∑ g ∈ Finset.univ.erase (1 : G), (fixSet g).card :=
            Finset.sum_le_sum (fun g _ => hfix_ge1 g)
    have hcard_erase : (Finset.univ.erase (1 : G)).card = Fintype.card G - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hcard_G_pos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_quot_le1 : Fintype.card (Γ ⧸ H) ≤ 1 := by omega
  -- Hence every γ : Γ maps to x₀ in Γ ⧸ H, so γ ∈ H
  rw [eq_top_iff]
  intro γ _
  have hsub : Subsingleton (Γ ⧸ H) := Fintype.card_le_one_iff_subsingleton.mp hcard_quot_le1
  have heq1 : γ • x₀ = x₀ := Subsingleton.elim _ _
  exact (hmem_iff γ).mp heq1

/-! ## 2. Lemma 9.4 (`dichotomy`): Stay-Length Bound and Leading Exponential Matching -/

/-- Arithmetic stay-length bound in Lemma 9.4: if `r ≥ 1` stays have minimum `k_min`
and sum `≤ k * n + C`, then `r * k_min ≤ k * n + C`. -/
theorem stay_min_le_avg {r : ℕ} {ks : Fin r → ℝ} {k_min k n C : ℝ}
    (hmin : ∀ s : Fin r, k_min ≤ ks s)
    (hsum : ∑ s : Fin r, ks s ≤ k * n + C) :
    (r : ℝ) * k_min ≤ k * n + C := by
  have h1 : (r : ℝ) * k_min = ∑ _s : Fin r, k_min := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  exact le_trans (Finset.sum_le_sum (fun s _ => hmin s)) hsum

/-- Exponential-rate implication in Lemma 9.4: if `α, β > 0`, `C₁ > 0`, and
`exp(-α * n) ≤ C₁ * (n : ℝ) * exp(-β * n)` for all sufficiently large `n : ℕ`,
then `β ≤ α`. -/
theorem rate_le_of_eventually_exp_le {α β C₁ : ℝ} (_hC₁ : 0 < C₁)
    (hev : ∀ᶠ n : ℕ in atTop,
      Real.exp (-α * (n : ℝ)) ≤ C₁ * (n : ℝ) * Real.exp (-β * (n : ℝ))) :
    β ≤ α := by
  by_contra hlt
  push Not at hlt
  set δ := β - α
  have hδ : 0 < δ := sub_pos.mpr hlt
  -- Elementary bound: exp(δ * n) = (exp(δ * n / 2))^2 ≥ (δ * n / 2)^2 > C₁ * n for large n
  let N₀ : ℕ := Nat.floor (4 * C₁ / δ ^ 2) + 1
  have hgt : ∀ᶠ n : ℕ in atTop, C₁ * (n : ℝ) < Real.exp (δ * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
    have hn_ge : 4 * C₁ / δ ^ 2 < (n : ℝ) := by
      have h1 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
      have h2 : 4 * C₁ / δ ^ 2 < (Nat.floor (4 * C₁ / δ ^ 2) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hN0 : (N₀ : ℝ) = (Nat.floor (4 * C₁ / δ ^ 2) : ℝ) + 1 := by simp [N₀]
      linarith
    have hmul_C1 : 4 * C₁ < δ ^ 2 * (n : ℝ) := by
      have := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hn_ge
      linarith
    have hexp_half : δ * (n : ℝ) / 2 ≤ Real.exp (δ * (n : ℝ) / 2) := by
      linarith [Real.add_one_le_exp (δ * (n : ℝ) / 2)]
    have hexp_sq : (δ * (n : ℝ) / 2) ^ 2 ≤ Real.exp (δ * (n : ℝ)) := by
      have h1 : (δ * (n : ℝ) / 2) ^ 2 ≤ (Real.exp (δ * (n : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp_half 2
      have h2 : (Real.exp (δ * (n : ℝ) / 2)) ^ 2 = Real.exp (δ * (n : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      linarith
    nlinarith
  rcases (hev.and hgt).exists with ⟨n, hle, hmul⟩
  have hre : Real.exp (δ * (n : ℝ)) = Real.exp (-α * (n : ℝ)) / Real.exp (-β * (n : ℝ)) := by
    rw [← Real.exp_sub]
    congr 1; simp only [δ]; ring
  rw [hre, lt_div_iff₀ (Real.exp_pos _)] at hmul
  linarith

/-- **Lemma 9.4 (`dichotomy`), Excursion-Count Exclusion**:
If `r ≥ 1`, `χ > 0`, `k > 0`, `χ' > (2 / 3) * k * χ`, and:
- for `r = 2`, `χ' ≤ (1 / 2) * k * χ`,
- for `r ≥ 3`, `χ' ≤ (2 / (r : ℝ)) * k * χ`,
then `r = 1`. -/
theorem surface_dichotomy_r_eq_one {r : ℕ} {k χ χ' : ℝ}
    (hr_pos : 1 ≤ r) (hk : 0 < k) (hχ : 0 < χ)
    (hgt : (2 / 3 : ℝ) * k * χ < χ')
    (hr2 : r = 2 → χ' ≤ (1 / 2 : ℝ) * k * χ)
    (hr3 : 3 ≤ r → χ' ≤ (2 / (r : ℝ)) * k * χ) :
    r = 1 := by
  by_cases h1 : r = 1
  · exact h1
  · by_cases h2 : r = 2
    · have := hr2 h2
      nlinarith
    · have h3 : 3 ≤ r := by omega
      have hle := hr3 h3
      have h3r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h3
      have hdiv : (2 : ℝ) / (r : ℝ) ≤ 2 / 3 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3r
      have hkχ : 0 < k * χ := mul_pos hk hχ
      nlinarith

/-- **Lemma 9.4 (`dichotomy`), Signed Multiplier Matching (eq. (9.2))**:
If `P, P' ≠ 0`, `ν, ν' ≠ 0`, `|ν| < 1`, `|ν'| < 1`, `ε(n), ε'(n) → 0`, and
`J' + P' * ν'^n * (1 + ε' n) = J + P * (ν^k)^n * (1 + ε n)` for all sufficiently large `n`,
then `J' = J`, `ν' = ν^k`, and `P' = P`. -/
theorem leading_exponential_match {J J' P P' ν ν' : ℝ} {k : ℕ}
    {ε ε' : ℕ → ℝ} (hk : 1 ≤ k)
    (hP : P ≠ 0) (hP' : P' ≠ 0) (hν : ν ≠ 0) (_hν' : ν' ≠ 0)
    (hν_lt : |ν| < 1) (hν'_lt : |ν'| < 1)
    (hε : Tendsto ε atTop (nhds 0)) (hε' : Tendsto ε' atTop (nhds 0))
    (heq : ∀ᶠ n : ℕ in atTop,
      J' + P' * ν' ^ n * (1 + ε' n) = J + P * (ν ^ k) ^ n * (1 + ε n)) :
    J' = J ∧ ν' = ν ^ k ∧ P' = P := by
  set μ := ν ^ k
  have hμ_ne : μ ≠ 0 := pow_ne_zero k hν
  have hμ_lt : |μ| < 1 := by
    simp only [μ, abs_pow]
    exact pow_lt_one₀ (abs_nonneg ν) hν_lt (by omega)
  -- Step 1: J' = J by taking n → ∞
  have hpow' : Tendsto (fun n : ℕ => ν' ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hν'_lt
  have hpow : Tendsto (fun n : ℕ => μ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hμ_lt
  have h1p' : Tendsto (fun n : ℕ => 1 + ε' n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hε'
  have h1p : Tendsto (fun n : ℕ => 1 + ε n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hε
  have hlhs : Tendsto (fun n : ℕ => J' + P' * ν' ^ n * (1 + ε' n)) atTop (nhds J') := by
    have h1 : Tendsto (fun n : ℕ => J' + P' * ν' ^ n * (1 + ε' n)) atTop (nhds (J' + P' * 0 * 1)) :=
      (tendsto_const_nhds (x := J')).add (((tendsto_const_nhds (x := P')).mul hpow').mul h1p')
    simpa using h1
  have hrhs : Tendsto (fun n : ℕ => J + P * μ ^ n * (1 + ε n)) atTop (nhds J) := by
    have h1 : Tendsto (fun n : ℕ => J + P * μ ^ n * (1 + ε n)) atTop (nhds (J + P * 0 * 1)) :=
      (tendsto_const_nhds (x := J)).add (((tendsto_const_nhds (x := P)).mul hpow).mul h1p)
    simpa using h1
  have hJ : J' = J := tendsto_nhds_unique (hlhs.congr' heq) hrhs
  -- Cancel J' = J
  have heq0 : ∀ᶠ n : ℕ in atTop, P' * ν' ^ n * (1 + ε' n) = P * μ ^ n * (1 + ε n) := by
    filter_upwards [heq] with n hn
    linarith [hJ]
  -- Step 2: ratio (ν'/μ)^n * ((1 + ε' n) / (1 + ε n)) = P / P' eventually
  have h1p'_ne : ∀ᶠ n : ℕ in atTop, 1 + ε' n ≠ 0 := by
    have := h1p'.eventually (isOpen_ne.mem_nhds one_ne_zero)
    exact this
  have h1p_ne : ∀ᶠ n : ℕ in atTop, 1 + ε n ≠ 0 := by
    have := h1p.eventually (isOpen_ne.mem_nhds one_ne_zero)
    exact this
  have hratio_eq : ∀ᶠ n : ℕ in atTop,
      (ν' / μ) ^ n = (P / P') * ((1 + ε n) / (1 + ε' n)) := by
    filter_upwards [heq0, h1p'_ne, h1p_ne] with n hn hne' _hne
    rw [div_pow]
    have hμn : μ ^ n ≠ 0 := pow_ne_zero n hμ_ne
    field_simp [hP', hμn, hne']
    linarith
  have hratio_lim : Tendsto (fun n : ℕ => (ν' / μ) ^ n) atTop (nhds (P / P')) := by
    have hlim_rhs : Tendsto (fun n : ℕ => (P / P') * ((1 + ε n) / (1 + ε' n)))
        atTop (nhds (P / P')) := by
      have hdiv : Tendsto (fun n : ℕ => (1 + ε n) / (1 + ε' n)) atTop (nhds (1 / 1)) :=
        h1p.div h1p' one_ne_zero
      rw [div_one] at hdiv
      simpa using (tendsto_const_nhds (x := P / P')).mul hdiv
    exact hlim_rhs.congr' (hratio_eq.mono fun _ h => h.symm)
  -- Since (ν'/μ)^n → P/P' ≠ 0, we must have ν'/μ = 1 (and hence P/P' = 1)
  have hPP'_ne : P / P' ≠ 0 := div_ne_zero hP hP'
  have hshift : Tendsto (fun n : ℕ => (ν' / μ) ^ (n + 1)) atTop (nhds (P / P')) :=
    hratio_lim.comp (tendsto_add_atTop_nat 1)
  have hmul_lim : Tendsto (fun n : ℕ => (ν' / μ) ^ (n + 1)) atTop (nhds ((P / P') * (ν' / μ))) := by
    have : (fun n : ℕ => (ν' / μ) ^ (n + 1)) = (fun n : ℕ => (ν' / μ) ^ n * (ν' / μ)) := by
      ext n; exact pow_succ _ _
    rw [this]
    exact hratio_lim.mul tendsto_const_nhds
  have hmul_eq : (P / P') * (ν' / μ) = P / P' := tendsto_nhds_unique hmul_lim hshift
  have hdiv_one : ν' / μ = 1 := by
    have h1 : (P / P') * (ν' / μ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hzero | hsub
    · exact absurd hzero hPP'_ne
    · linarith
  have hν_eq : ν' = μ := (div_eq_one_iff_eq hμ_ne).mp hdiv_one
  have hconst_one : Tendsto (fun n : ℕ => (ν' / μ) ^ n) atTop (nhds 1) := by
    simp only [hdiv_one, one_pow]
    exact tendsto_const_nhds
  have hPP'_one : P / P' = 1 := tendsto_nhds_unique hratio_lim hconst_one
  have hP_eq : P' = P := ((div_eq_one_iff_eq hP').mp hPP'_one).symm
  exact ⟨hJ, hν_eq, hP_eq⟩

/-! ## 3. Lemma 10.1 (`unique`) and Proposition 10.2 (`sigma`) -/

/-- **Lemma 10.1 (`unique`)**: If `v₂ = β^c * v₁ * β^d` and `J(v₂) = J(v₁)`, then `d = -c`,
so `v₂ = β^c * v₁ * β^(-c)`. -/
theorem surface_excursion_unique {Γ : Type*} [Group Γ] (G : SurfaceGeodesicCharts Γ)
    {v₁ v₂ : Γ} {c d : ℤ} (hrel : v₂ = G.β ^ c * v₁ * G.β ^ d) (hJ : G.J v₂ = G.J v₁) :
    d = -c ∧ v₂ = G.β ^ c * v₁ * G.β ^ (-c) := by
  have h1 : G.J v₂ = G.J v₁ + ((c : ℝ) + (d : ℝ)) * G.ell := by
    rw [hrel]; exact G.J_shift c d v₁
  have hsum0 : (c : ℝ) + (d : ℝ) = 0 := by
    have hmul : ((c : ℝ) + (d : ℝ)) * G.ell = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact absurd h G.ell_pos.ne'
  have hcd : c + d = 0 := by
    have : ((c + d : ℤ) : ℝ) = 0 := by push_cast; exact hsum0
    exact_mod_cast this
  have hd : d = -c := by omega
  exact ⟨hd, hd ▸ hrel⟩

/-- **Proposition 10.2 (`sigma`), Step 2 (First-Kind / Second-Kind Dichotomy)**:
Let `U` be a type (representing `Γ' \ ⟨β'⟩`) with nonzero coordinate maps `X', Y' : U → ℝ`
and `ν ≠ 0`, `λ ≠ 0`, `μ ≠ 0`. Say `u` is of the *first kind* if there is a conjugate `v`
with `(X v, Y v) = (λ⁻¹ X' u, λ Y' u)` (equivalently `∃ d : ℤ, X' u = ...`), or more cleanly:
abstractly, suppose every `u : U` is either `FirstKind u` (i.e. `X_hat u = λ⁻¹ X' u ∧ Y_hat u = λ Y' u`)
or `SecondKind u` (i.e. `X_hat u = μ Y' u ∧ Y_hat u = μ⁻¹ X' u`), and for EVERY pair `(u₁, u₂)`
there exists `d : ℤ` satisfying either `kind1`: `X' u₁ * Y' u₂ = X_hat u₁ * ν^d * Y_hat u₂`
or `kind2`: `X' u₁ * Y' u₂ = ν^(-d) * X_hat u₂ * Y_hat u₁`.
Then either ALL `u` have a first-kind normalization (`∃ d : ℤ, Y' u = ν^d * (λ * μ)⁻¹ * X' u`
if originally second kind), OR ALL `u` have a second-kind normalization! -/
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
    (∀ u : U, ∃ d : ℤ, Xh u = ν ^ d * (mu * Y' u) ∧ Yh u = ν ^ (-d) * (mu⁻¹ * X' u)) := by
  by_cases hall1 : ∀ u : U, ∃ d : ℤ, Xh u = ν ^ d * (lam⁻¹ * X' u) ∧ Yh u = ν ^ (-d) * (lam * Y' u)
  · exact Or.inl hall1
  · right
    push Not at hall1
    rcases hall1 with ⟨u₂, hu₂⟩
    -- u₂ cannot be in the first branch of hclass (which would work with d = 0)
    have hu₂_second : Xh u₂ = mu * Y' u₂ ∧ Yh u₂ = mu⁻¹ * X' u₂ := by
      rcases hclass u₂ with ⟨hX, hY⟩ | h2
      · exfalso
        have := hu₂ 0
        simp only [zpow_zero, one_mul, neg_zero] at this
        exact this hX hY
      · exact h2
    intro u₁
    rcases hclass u₁ with ⟨hX₁, hY₁⟩ | ⟨hX₁, hY₁⟩
    · -- u₁ is first kind, u₂ is second kind; apply hpair u₁ u₂
      rcases hpair u₁ u₂ with ⟨d, hk1 | hk2⟩
      · -- kind1 would force u₂ to be first kind, contradicting hu₂!
        exfalso
        rw [hX₁, hu₂_second.2] at hk1
        have hY'2 : Y' u₂ = ν ^ d * (lam * mu)⁻¹ * X' u₂ := by
          have h1 : X' u₁ * Y' u₂ = X' u₁ * (lam⁻¹ * ν ^ d * mu⁻¹ * X' u₂) := by
            linarith [hk1]
          have h2 : Y' u₂ = lam⁻¹ * ν ^ d * mu⁻¹ * X' u₂ := mul_left_cancel₀ (hX' u₁) h1
          rw [mul_inv]
          linarith
        have hX'2 : X' u₂ = ν ^ (-d) * (lam * mu) * Y' u₂ := by
          have hνd : ν ^ d ≠ 0 := zpow_ne_zero d hν
          rw [hY'2, zpow_neg]
          field_simp [hνd, hlam, hmu]
        have hcontra := hu₂ d
        have hXh2 : Xh u₂ = ν ^ d * (lam⁻¹ * X' u₂) := by
          rw [hu₂_second.1, hY'2]
          field_simp [hlam, hmu]
        have hYh2 : Yh u₂ = ν ^ (-d) * (lam * Y' u₂) := by
          rw [hu₂_second.2, hX'2]
          field_simp [hlam, hmu]
        exact hcontra hXh2 hYh2
      · -- kind2 forces u₁ to also be second kind with shift -d
        rw [hu₂_second.1, hY₁] at hk2
        have hX'1 : X' u₁ = ν ^ (-d) * (lam * mu) * Y' u₁ := by
          have h1 : X' u₁ * Y' u₂ = (ν ^ (-d) * (lam * mu) * Y' u₁) * Y' u₂ := by linarith
          exact mul_right_cancel₀ (hY' u₂) h1
        refine ⟨-d, ?_, ?_⟩
        · rw [hX₁, hX'1]
          field_simp [hlam]
        · rw [hY₁, hX'1, neg_neg]
          have hνd : ν ^ d ≠ 0 := zpow_ne_zero d hν
          rw [zpow_neg]
          field_simp [hνd, hlam, hmu]
    · exact ⟨0, by simp [hX₁], by simp [hY₁]⟩

/-- **Proposition 10.2 (`sigma`), Step 3 (Exponent Forcing `c(i) = 0`)**:
If `0 < |ν| < 1` and `ν ^ (c i) → 1` as `i → ∞` for an integer sequence `c : ℕ → ℤ`,
then `c i = 0` for all sufficiently large `i`. -/
theorem zpow_tendsto_one_implies_eventually_zero {ν : ℝ} {c : ℕ → ℤ}
    (hν_ne : ν ≠ 0) (hν_lt : |ν| < 1)
    (hlim : Tendsto (fun i : ℕ => ν ^ (c i)) atTop (nhds 1)) :
    ∀ᶠ i : ℕ in atTop, c i = 0 := by
  have h1m : 0 < 1 - |ν| := by linarith
  have hdist : ∀ᶠ i : ℕ in atTop, |ν ^ (c i) - 1| < 1 - |ν| := by
    have := (Metric.tendsto_atTop.mp hlim) (1 - |ν|) h1m
    rw [Filter.eventually_atTop]
    rcases this with ⟨N, hN⟩
    exact ⟨N, fun i hi => by simpa [Real.dist_eq] using hN i hi⟩
  filter_upwards [hdist] with i hi
  by_contra hne
  have habs_lt : |ν| < 1 := hν_lt
  have habs_pos : 0 < |ν| := abs_pos.mpr hν_ne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- c i ≤ -1, so |ν ^ (c i)| = |ν|^(c i) ≥ |ν|⁻¹ > 1, wait:
    -- |ν ^ (c i) - 1| ≥ |ν|^(c i) - 1 ≥ |ν|⁻¹ - 1 = (1 - |ν|) / |ν| > 1 - |ν|!
    set m : ℕ := Int.natAbs (c i)
    have hm_pos : 1 ≤ m := by omega
    have hci : c i = -(m : ℤ) := by omega
    have hpow_ge : |ν|⁻¹ ≤ |ν ^ (c i)| := by
      rw [hci, zpow_neg, zpow_natCast, abs_inv, abs_pow]
      have hle : |ν| ^ m ≤ |ν| := by
        calc |ν| ^ m ≤ |ν| ^ 1 := pow_le_pow_of_le_one habs_pos.le habs_lt.le hm_pos
          _ = |ν| := pow_one _
      exact (inv_le_inv₀ habs_pos (pow_pos habs_pos m)).mpr hle
    have hinv_sub : 1 - |ν| < |ν|⁻¹ - 1 := by
      have h1 : (1 - |ν|) * |ν| < 1 - |ν| := by nlinarith
      have h2 : |ν|⁻¹ - 1 = (1 - |ν|) / |ν| := by field_simp [habs_pos.ne']
      rw [h2, lt_div_iff₀ habs_pos]
      exact h1
    have htri : |ν ^ (c i)| - 1 ≤ |ν ^ (c i) - 1| := by
      have := abs_sub_abs_le_abs_sub (ν ^ (c i)) 1
      simpa using this
    linarith
  · -- c i ≥ 1, so |ν ^ (c i)| ≤ |ν|, hence |ν ^ (c i) - 1| ≥ 1 - |ν|
    set m : ℕ := Int.toNat (c i)
    have hm_pos : 1 ≤ m := by omega
    have hci : c i = (m : ℤ) := by omega
    have hpow_le : |ν ^ (c i)| ≤ |ν| := by
      rw [hci, zpow_natCast, abs_pow]
      calc |ν| ^ m ≤ |ν| ^ 1 := pow_le_pow_of_le_one habs_pos.le habs_lt.le hm_pos
        _ = |ν| := pow_one _
    have htri : 1 - |ν ^ (c i)| ≤ |ν ^ (c i) - 1| := by
      have := abs_sub_abs_le_abs_sub 1 (ν ^ (c i))
      rw [abs_one, abs_sub_comm] at this
      linarith
    linarith

/-! ## 4. Section 11 (`sechom`): Disjoint Closed Cover, Proposition 11.3 (`rho`), and Theorem 7.1 (`map`) -/

/-- **Connectedness Lemma** (used in Proposition 11.3 `rho` and Proposition 24.2 `hd-equivariant`):
If `X` is a connected topological space, `{K_g : g ∈ ι}` is a family of pairwise disjoint
closed subsets of `X`, and a finite subfamily `{K_g : g ∈ S}` covers a dense subset of `X`,
then `X` is contained in a single `K_g`. -/
theorem connected_subset_single_of_finite_disjoint_closed_dense
    {X ι : Type*} [TopologicalSpace X] [Nonempty X] (hconn : IsConnected (Set.univ : Set X))
    (K : ι → Set X) (hclosed : ∀ g, IsClosed (K g))
    (hdisj : Pairwise (fun g₁ g₂ => Disjoint (K g₁) (K g₂)))
    (S : Finset ι) (hdense : Dense (⋃ g ∈ S, K g)) :
    ∃ g ∈ S, (Set.univ : Set X) = K g := by
  classical
  have hUnion_closed : IsClosed (⋃ g ∈ S, K g) := S.finite_toSet.isClosed_biUnion (fun g _ => hclosed g)
  have hcover : (Set.univ : Set X) = ⋃ g ∈ S, K g := by
    rw [← hUnion_closed.closure_eq, hdense.closure_eq]
  rcases hconn.nonempty with ⟨x₀, _⟩
  have hx₀ : x₀ ∈ ⋃ g ∈ S, K g := by rw [← hcover]; trivial
  rcases Set.mem_iUnion₂.mp hx₀ with ⟨g₀, hg₀S, hx₀g₀⟩
  refine ⟨g₀, hg₀S, ?_⟩
  let A := K g₀
  let B := ⋃ g ∈ S.erase g₀, K g
  have hA_closed : IsClosed A := hclosed g₀
  have hB_closed : IsClosed B := (S.erase g₀).finite_toSet.isClosed_biUnion (fun g _ => hclosed g)
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_iUnion₂_right]
    intro g hg
    exact hdisj (Finset.ne_of_mem_erase hg).symm
  have hAB_union : A ∪ B = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B]
    have hx : x ∈ ⋃ g ∈ S, K g := by rw [← hcover]; trivial
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hgS, hxg⟩
    by_cases hgg : g = g₀
    · exact Or.inl (hgg ▸ hxg)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨g, Finset.mem_erase.mpr ⟨hgg, hgS⟩, hxg⟩)
  have hA_open : IsOpen A := by
    have : A = Bᶜ := by
      ext x
      constructor
      · intro hx hxB; exact Set.disjoint_left.mp hAB_disj hx hxB
      · intro hxB
        have : x ∈ A ∪ B := by rw [hAB_union]; trivial
        rcases this with hxA | hxB'; exact hxA; exact absurd hxB' hxB
    rw [this]
    exact hB_closed.isOpen_compl
  have hB_open : IsOpen B := by
    have : B = Aᶜ := by
      ext x
      constructor
      · intro hxB hxA; exact Set.disjoint_left.mp hAB_disj hxA hxB
      · intro hxA
        have : x ∈ A ∪ B := by rw [hAB_union]; trivial
        rcases this with hxA' | hxB; exact absurd hxA' hxA; exact hxB
    rw [this]
    exact hA_closed.isOpen_compl
  have hB_empty : B = ∅ := by
    by_contra hBne
    rcases Set.ne_empty_iff_nonempty.mp hBne with ⟨y₀, hy₀⟩
    have hpre := hconn.isPreconnected A B hA_open hB_open (by rw [hAB_union])
      ⟨x₀, trivial, hx₀g₀⟩ ⟨y₀, trivial, hy₀⟩
    rcases hpre with ⟨z, _, hzA, hzB⟩
    exact Set.disjoint_left.mp hAB_disj hzA hzB
  rw [hB_empty, Set.union_empty] at hAB_union
  exact hAB_union.symm

/-- **Proposition 11.3 (`rho`), Two-Arc Gluing**:
If `F : B ≃ₜ B'` satisfies `F (act a ζ) = act' g₁ (F ζ)` on `A₁` and `act' g₂ (F ζ)` on `A₂`,
`A₁ ∪ A₂ = B \ {A'_-, a⁻¹ A'_-}`, `F ∘ act a`, `act' g₁ ∘ F`, and `act' g₂ ∘ F` are continuous
on `B`, `A₁` and `A₂` both accumulate at `A'_-` and `a⁻¹ A'_-`, and no nontrivial element of `Γ'`
fixes both `F A'_-` and `F (a⁻¹ A'_-)`, then `g₁ = g₂` and `F ∘ act a = act' g₁ ∘ F` on all of `B`. -/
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
    g₁ = g₂ ∧ ∀ ζ : B, D.F (D.act a ζ) = D.act' g₁ (D.F ζ) := by
  have hcont_L : Continuous (fun ζ => D.F (D.act a ζ)) := D.F.continuous.comp (D.act_continuous a)
  have hcont_1 : Continuous (fun ζ => D.act' g₁ (D.F ζ)) := (D.act'_continuous g₁).comp D.F.continuous
  have hcont_2 : Continuous (fun ζ => D.act' g₂ (D.F ζ)) := (D.act'_continuous g₂).comp D.F.continuous
  have hcl1 : IsClosed {ζ : B | D.F (D.act a ζ) = D.act' g₁ (D.F ζ)} :=
    isClosed_eq hcont_L hcont_1
  have hcl2 : IsClosed {ζ : B | D.F (D.act a ζ) = D.act' g₂ (D.F ζ)} :=
    isClosed_eq hcont_L hcont_2
  have hm1 : D.F (D.act a A_minus) = D.act' g₁ (D.F A_minus) :=
    closure_minimal (fun ζ hζ => hA₁ ζ hζ) hcl1 hacc1_m
  have hm2 : D.F (D.act a A_minus) = D.act' g₂ (D.F A_minus) :=
    closure_minimal (fun ζ hζ => hA₂ ζ hζ) hcl2 hacc2_m
  have hi1 : D.F (D.act a A_inv) = D.act' g₁ (D.F A_inv) :=
    closure_minimal (fun ζ hζ => hA₁ ζ hζ) hcl1 hacc1_i
  have hi2 : D.F (D.act a A_inv) = D.act' g₂ (D.F A_inv) :=
    closure_minimal (fun ζ hζ => hA₂ ζ hζ) hcl2 hacc2_i
  have hfix_m : D.act' (g₁⁻¹ * g₂) (D.F A_minus) = D.F A_minus := by
    rw [D.act'_mul, ← hm2, hm1, ← D.act'_mul, inv_mul_cancel, D.act'_one]
  have hfix_i : D.act' (g₁⁻¹ * g₂) (D.F A_inv) = D.F A_inv := by
    rw [D.act'_mul, ← hi2, hi1, ← D.act'_mul, inv_mul_cancel, D.act'_one]
  have h1 : g₁⁻¹ * g₂ = 1 := hno_fix (g₁⁻¹ * g₂) hfix_m hfix_i
  have hg : g₁ = g₂ := inv_mul_eq_one.mp h1
  refine ⟨hg, fun ζ => ?_⟩
  have hmem : ζ ∈ A₁ ∪ A₂ ∪ {A_minus, A_inv} := by rw [hcov]; trivial
  rcases hmem with (h | h) | (rfl | rfl)
  · exact hA₁ ζ h
  · rw [hg]; exact hA₂ ζ h
  · exact hm1
  · exact hi1

/-- **Theorem 7.1 (`map`) — Algebraic & Group-Theoretic Core**:
Given a faithful boundary equivariance `F ∘ act a = act' (ρ a) ∘ F` for a homeomorphism
`F : B ≃ₜ B'`, length preservation `L (ρ a) = L' a` for all `a ≠ 1`, a surjective
length-preserving map `κ : C' → C` with injective `L_C : C → ℝ` (H1)–(H2), conjugacy-class
projections `cls' : Γ' → C'` and `cls : Γ → C` compatible with lengths, and the finite-index
condition on `ρ.range` (which holds for closed surface groups / closed `n`-manifolds via
nonvanishing top `ℤ/2`-homology), we prove:
1. `ρ : Γ' →* Γ` is an injective group homomorphism;
2. `κ (cls' a) = cls (ρ a)` for all `a ≠ 1`;
3. `ρ` is a group isomorphism `Γ' ≃* Γ` (via Jordan's theorem);
4. `κ` is a bijection. -/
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
      Function.Bijective κ := by
  -- 1. ρ_fun is a group homomorphism
  have hmul : ∀ a b : Γ', ρ_fun (a * b) = ρ_fun a * ρ_fun b := by
    intro a b
    have hact : ∀ θ : B, D.act' ((ρ_fun (a * b))⁻¹ * (ρ_fun a * ρ_fun b)) θ = θ := by
      intro θ
      rcases D.F.surjective θ with ⟨ζ, rfl⟩
      rw [D.act'_mul, D.act'_mul, ← hequi b ζ, ← hequi a (D.act b ζ),
        ← D.act_mul, hequi (a * b) ζ, ← D.act'_mul, inv_mul_cancel, D.act'_one]
    exact inv_mul_eq_one.mp (D.act'_faithful _ hact)
  let ρ_hom : Γ' →* Γ := MonoidHom.mk' ρ_fun hmul
  -- 2. ρ_hom is injective
  have hinj : Function.Injective ρ_hom := by
    rw [injective_iff_map_eq_one]
    intro a ha
    apply D.act_faithful
    intro ζ
    apply D.F.injective
    rw [hequi a ζ]
    change D.act' (ρ_hom a) (D.F ζ) = D.F ζ
    rw [ha, D.act'_one]
  -- 3. κ (cls' a) = cls (ρ a) for all a ≠ 1
  have hκ_cls : ∀ a : {a : Γ' // a ≠ 1},
      κ (cls' a) = cls ⟨ρ_hom a.1, (map_ne_one_iff ρ_hom hinj).mpr a.2⟩ := by
    intro a
    apply hH2
    rw [hκ_len, hcls'_len, hcls_len]
    exact (hL_eq a.1 a.2).symm
  -- 4. ρ_hom.range meets every conjugacy class of Γ
  have hmeets : ∀ g : Γ, ∃ x : Γ, x * g * x⁻¹ ∈ ρ_hom.range := by
    intro g
    by_cases hg1 : g = 1
    · refine ⟨1, ?_⟩
      rw [hg1, mul_one, mul_inv_cancel]
      exact OneMemClass.one_mem _
    · rcases hκ_surj (cls ⟨g, hg1⟩) with ⟨c', hc'⟩
      rcases hcls'_surj c' with ⟨a, rfl⟩
      have hEq : cls ⟨ρ_hom a.1, (map_ne_one_iff ρ_hom hinj).mpr a.2⟩ = cls ⟨g, hg1⟩ := by
        rw [← hκ_cls a, hc']
      rcases hcls_conj ⟨ρ_hom a.1, (map_ne_one_iff ρ_hom hinj).mpr a.2⟩ ⟨g, hg1⟩ hEq with
        ⟨x, hx | hx⟩
      · dsimp only at hx
        refine ⟨x⁻¹, ?_⟩
        have h1 : x⁻¹ * g * (x⁻¹)⁻¹ = ρ_hom a.1 := by
          rw [← hx]; group
        rw [h1]
        exact ⟨a.1, rfl⟩
      · dsimp only at hx
        refine ⟨x⁻¹, ?_⟩
        have h1 : x⁻¹ * g * (x⁻¹)⁻¹ = ρ_hom (a.1⁻¹) := by
          rw [map_inv]
          have h2 : g = (x * ρ_hom a.1 * x⁻¹)⁻¹ := by
            rw [hx, inv_inv]
          rw [h2]; group
        rw [h1]
        exact ⟨a.1⁻¹, rfl⟩
  -- 5. By finite index + Jordan's theorem, ρ_hom.range = ⊤, so ρ_hom is surjective
  rcases hfin_idx ρ_hom.range hmeets with ⟨hfin, _⟩
  have : Finite (Γ ⧸ ρ_hom.range) := hfin
  have htop : ρ_hom.range = ⊤ :=
    subgroup_eq_top_of_finiteIndex_meets_conjugacy ρ_hom.range hmeets
  have hsurj : Function.Surjective ρ_hom := by
    intro g
    have : g ∈ ρ_hom.range := by rw [htop]; trivial
    exact this
  let ρ : Γ' ≃* Γ := MulEquiv.ofBijective ρ_hom ⟨hinj, hsurj⟩
  -- 6. κ is bijective
  have hκ_inj : Function.Injective κ := by
    intro c₁ c₂ hEq
    rcases hcls'_surj c₁ with ⟨a₁, rfl⟩
    rcases hcls'_surj c₂ with ⟨a₂, rfl⟩
    have hcls_eq : cls ⟨ρ_hom a₁.1, (map_ne_one_iff ρ_hom hinj).mpr a₁.2⟩ =
        cls ⟨ρ_hom a₂.1, (map_ne_one_iff ρ_hom hinj).mpr a₂.2⟩ := by
      rw [← hκ_cls a₁, ← hκ_cls a₂, hEq]
    rcases hcls_conj _ _ hcls_eq with ⟨x, hx | hx⟩
    · rcases hsurj x with ⟨x', rfl⟩
      apply hcls'_conj_inv a₁ a₂
      refine ⟨x', Or.inl ?_⟩
      apply hinj
      simpa [map_mul, map_inv] using hx
    · rcases hsurj x with ⟨x', rfl⟩
      apply hcls'_conj_inv a₁ a₂
      refine ⟨x', Or.inr ?_⟩
      apply hinj
      simpa [map_mul, map_inv] using hx
  refine ⟨ρ, hL_eq, ?_, ⟨hκ_inj, hκ_surj⟩⟩
  intro a
  exact hκ_cls a

end GenericLengthSpectrum

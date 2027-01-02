-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import GenericLengthSpectrum.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Gap Competition, Partner Survival, and Derivative Operator (Sections 4–6 & 14–16)

Proves the analytic and combinatorial cores of:
1. **Lemmas 5.1 & 15.1 (`close` / `hd-close`)**:
   - Part (a): exponential length gaps `Δ * exp(-B₁ √k (R + 1))` force two length-preserving
     maps `κ₁, κ₂` to agree on all classes of length `≤ R = (1 / (4 B₁ √k)) log(1/(t+m))`.
   - Part (b): when `c_* √k ≥ 8 B₁` (`k` beats `√k`) and `C_*/k ≤ 1/16`, absorbing the
     `m`-terms in the stability bound yields `m ≤ 2 C (t R)^{1 - C_*/k} + 8 C t^2`, and in
     particular `m = 0` when `t = 0` (discreteness of the partner set `P(ξ)`).
2. **Lemmas 5.2 & 15.2 (`goodpoint` / `hd-goodpoint`)**:
   - Finite-cardinality pigeonhole survival: if `P(η)` has at least `q` elements, every
     element of `P(η)` is matched to one of the `q` elements of `P(ξ_*)`, and no two
     distinct elements of `P(η)` match the same `p ∈ P(ξ_*)`, then every `p ∈ P(ξ_*)`
     has a unique surviving partner `p_η ∈ P(η)`.
3. **Propositions 6.1 & 16.1 (`T` / `hd-T`)**:
   - Dyadic Cauchy convergence: `‖q(i+1) - q(i)‖ ≤ C * r^i` (`0 ≤ r < 1`) implies `q(i)`
     is Cauchy in any complete normed space and converges to a limit `q_lim` with explicit
     rate bound `‖q_lim - q i‖ ≤ C * r^i / (1 - r)`.
   - Linear operator uniqueness from geodesic-integral injectivity.
-/

@[expose] public section
noncomputable section

open Filter Real Topology

namespace GenericLengthSpectrum

/-! ## 1. Lemmas 5.1 & 15.1 (`close` / `hd-close`) -/

/-- **Lemmas 5.1(a) & 15.1(a) (`close` / `hd-close`)**:
Let `Δ > 0`, `B₁ > 0`, `k > 0`, `s = t + m ∈ (0, 1)`, `R = (1 / (4 B₁ √k)) * log(1 / s)`.
If `s ≤ Δ^2` and `C_err * s^{1/4} * R < exp(-B₁ * √k)`, then any two classes `c₁, c₂`
satisfying `|L c₁ - L c₂| ≤ C_err * s * R` and the gap lower bound
`c₁ ≠ c₂ → Δ * exp(-B₁ * √k * (R + 1)) ≤ |L c₁ - L c₂|` must satisfy `c₁ = c₂`. -/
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
    c₁ = c₂ := by
  by_contra hne
  set R := (1 / (4 * B₁ * Real.sqrt k)) * Real.log (1 / s)
  have hsqrtk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hgap_c := hgap hne
  have hexp_R : Real.exp (-B₁ * Real.sqrt k * (R + 1)) =
      Real.exp (-B₁ * Real.sqrt k) * s ^ ((1 : ℝ) / 4) := by
    have harg : -B₁ * Real.sqrt k * (R + 1) =
        (-B₁ * Real.sqrt k) + ((1 : ℝ) / 4) * Real.log s := by
      simp only [R]
      rw [Real.log_div one_ne_zero hs_pos.ne', Real.log_one, zero_sub]
      field_simp
      ring
    rw [harg, Real.exp_add, Real.rpow_def_of_pos hs_pos, mul_comm (Real.log s)]
  rw [hexp_R] at hgap_c
  have hs_half_le_Δ : s ^ ((1 : ℝ) / 2) ≤ Δ := by
    have h1 := Real.rpow_le_rpow hs_pos.le hs_le_Δsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : (Δ ^ 2) ^ ((1 : ℝ) / 2) = Δ := by
      rw [← Real.rpow_natCast Δ 2, ← Real.rpow_mul hΔ.le]
      norm_num
    linarith
  have hs_34 : s = s ^ ((1 : ℝ) / 2) * s ^ ((1 : ℝ) / 4) * s ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
    norm_num
  have h1 : C_err * s * R < Δ * (Real.exp (-B₁ * Real.sqrt k) * s ^ ((1 : ℝ) / 4)) := by
    have hs14_pos : 0 < s ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hs_pos _
    have hs12_pos : 0 < s ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hs_pos _
    have hstep1 : C_err * s ^ ((1 : ℝ) / 4) * R * s ^ ((1 : ℝ) / 2) * s ^ ((1 : ℝ) / 4) <
        Real.exp (-B₁ * Real.sqrt k) * s ^ ((1 : ℝ) / 2) * s ^ ((1 : ℝ) / 4) := by
      have hmul := mul_lt_mul_of_pos_right hsmall (mul_pos hs12_pos hs14_pos)
      linarith
    have hlhs : C_err * s * R =
        C_err * s ^ ((1 : ℝ) / 4) * R * s ^ ((1 : ℝ) / 2) * s ^ ((1 : ℝ) / 4) := by
      conv_lhs => rw [hs_34]
      ring
    have hrhs : Real.exp (-B₁ * Real.sqrt k) * s ^ ((1 : ℝ) / 2) * s ^ ((1 : ℝ) / 4) ≤
        Δ * (Real.exp (-B₁ * Real.sqrt k) * s ^ ((1 : ℝ) / 4)) := by
      have hnn : 0 ≤ Real.exp (-B₁ * Real.sqrt k) * s ^ ((1 : ℝ) / 4) := by positivity
      nlinarith
    linarith
  linarith

/-- **Lemmas 5.1(b) & 15.1(b), Absorption Step (`close` / `hd-close`)**:
Given `m ≥ 0`, `t ≥ 0`, `C ≥ 1`, `C_* > 0`, `c_* > 0`, `B₁ > 0`, `k > 0`, `R ≥ 1` with:
- `c_* * √k ≥ 8 * B₁` (`k` beats `√k`, so the exponential stability exponent `c_* √k / (4 B₁) ≥ 2`),
- `C_* / k ≤ 1 / 16`,
- `t + m ≤ 1`, `C * (m^(1/2) * R) ≤ 1 / 4`, and `4 * C * m ≤ 1 / 4`,
and the stability inequality
`m ≤ C * ((t + m^2) * R) ^ (1 - C_*/k) + C * (t + m) ^ (c_* * √k / (4 * B₁))`,
we prove `m ≤ 2 * C * (t * R) ^ (1 - C_*/k) + 8 * C * t ^ 2`. -/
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
    m ≤ 2 * C * (t * R) ^ (1 - Cstar / k) + 8 * C * t ^ 2 := by
  set α := 1 - Cstar / k
  have hα_pos : 0 < α := by simp only [α]; linarith
  have hα_le1 : α ≤ 1 := by simp only [α]; have : 0 < Cstar / k := div_pos hCstar hk; linarith
  have hα_ge : (15 : ℝ) / 16 ≤ α := by simp only [α]; linarith
  have hexp_ge2 : (2 : ℝ) ≤ cstar * Real.sqrt k / (4 * B₁) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hterm2 : C * (t + m) ^ (cstar * Real.sqrt k / (4 * B₁)) ≤
      2 * C * t ^ 2 + 2 * C * m ^ 2 := by
    have h1 : (t + m) ^ (cstar * Real.sqrt k / (4 * B₁)) ≤ (t + m) ^ (2 : ℝ) := by
      by_cases htm0 : t + m = 0
      · rw [htm0, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
      · have htm_pos : 0 < t + m := lt_of_le_of_ne (by linarith) (Ne.symm htm0)
        exact Real.rpow_le_rpow_of_exponent_ge htm_pos htm_le hexp_ge2
    rw [Real.rpow_two] at h1
    have h2 : (t + m) ^ 2 ≤ 2 * t ^ 2 + 2 * m ^ 2 := by nlinarith [sq_nonneg (t - m)]
    have h3 : (t + m) ^ (cstar * Real.sqrt k / (4 * B₁)) ≤ 2 * t ^ 2 + 2 * m ^ 2 := le_trans h1 h2
    nlinarith
  have hsubadd : ((t + m ^ 2) * R) ^ α ≤ (t * R) ^ α + (m ^ 2 * R) ^ α := by
    have h1 : (t + m ^ 2) * R = t * R + m ^ 2 * R := by ring
    rw [h1]
    exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) hα_pos.le hα_le1
  have hterm_m1 : C * (m ^ 2 * R) ^ α ≤ (1 / 4) * m := by
    by_cases hm0 : m = 0
    · rw [hm0]
      simp [Real.zero_rpow hα_pos.ne']
    · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
      have hm_le1 : m ≤ 1 := by linarith
      have hm_pow : (m ^ 2) ^ α ≤ m ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast m 2, ← Real.rpow_mul hm_pos.le]
        exact Real.rpow_le_rpow_of_exponent_ge hm_pos hm_le1 (by norm_num; linarith)
      have hR_pow : R ^ α ≤ R := by
        calc R ^ α ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR hα_le1
          _ = R := Real.rpow_one R
      have hprod : (m ^ 2 * R) ^ α ≤ m * (m ^ ((1 : ℝ) / 2) * R) := by
        rw [Real.mul_rpow (sq_nonneg m) (by linarith)]
        have h1 : (m ^ 2) ^ α * R ^ α ≤ m ^ ((3 : ℝ) / 2) * R :=
          mul_le_mul hm_pow hR_pow (by positivity) (by positivity)
        have hsplit : m ^ ((3 : ℝ) / 2) = m * m ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_one_add' hm_pos.le (by norm_num)]
          norm_num
        rw [hsplit] at h1
        linarith
      calc C * (m ^ 2 * R) ^ α ≤ C * (m * (m ^ ((1 : ℝ) / 2) * R)) :=
            mul_le_mul_of_nonneg_left hprod (by linarith)
        _ = m * (C * (m ^ ((1 : ℝ) / 2) * R)) := by ring
        _ ≤ m * (1 / 4) := mul_le_mul_of_nonneg_left hsmall_m1 hm
        _ = (1 / 4) * m := by ring
  have hterm_m2 : 2 * C * m ^ 2 ≤ (1 / 4) * m := by
    nlinarith
  have hcomb : m ≤ C * (t * R) ^ α + (1 / 4) * m + 2 * C * t ^ 2 + (1 / 4) * m := by
    have h1 : C * ((t + m ^ 2) * R) ^ α ≤ C * (t * R) ^ α + C * (m ^ 2 * R) ^ α := by
      have := mul_le_mul_of_nonneg_left hsubadd (by linarith : 0 ≤ C)
      linarith
    linarith
  have hCt2_nn : 0 ≤ C * t ^ 2 := by positivity
  linarith

/-- Immediate corollary of `close_part_b_absorption` when `t = 0` (`ξ = η`): `m = 0`,
so distinct elements of `P(ξ)` have `dist ≥ c₃ Δ(ξ)^2` (Lemmas 5.1(b) & 15.1(b)). -/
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
    m = 0 := by
  have hle := close_part_b_absorption hm (le_refl 0) hC hCstar hcstar hB₁ hk hR
    hk_beat hk_ratio (by linarith) hsmall_m1 hsmall_m2 hstab
  have hα_pos : 0 < 1 - Cstar / k := by linarith
  simp only [zero_mul, Real.zero_rpow hα_pos.ne', mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hle
  linarith

/-! ## 2. Lemmas 5.2 & 15.2 (`goodpoint` / `hd-goodpoint`): Pigeonhole Partner Survival -/

/-- **Lemmas 5.2 & 15.2, Pigeonhole Step**:
Suppose `P_star` is a finite set of cardinality `q`, `P_eta` is a finite set of cardinality
at least `q`, and `match_map : P_eta → P_star` assigns each partner in `P_eta` to a unique
close partner in `P_star` injectively. Then every `p ∈ P_star` has a unique surviving
partner `p_η ∈ P_eta`. -/
theorem partner_survival_unique {α : Type*} [DecidableEq α]
    {P_star P_eta : Finset α} {match_map : α → α}
    (hcard : P_star.card ≤ P_eta.card)
    (hmaps : ∀ x ∈ P_eta, match_map x ∈ P_star)
    (hinj : Set.InjOn match_map P_eta) :
    ∀ p ∈ P_star, ∃! p_eta, p_eta ∈ P_eta ∧ match_map p_eta = p := by
  have hbij : Set.BijOn match_map (P_eta : Set α) (P_star : Set α) := by
    have himg_sub : P_eta.image match_map ⊆ P_star := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hmaps x hx
    have hcard_img : (P_eta.image match_map).card = P_eta.card :=
      Finset.card_image_of_injOn hinj
    have himg_eq : P_eta.image match_map = P_star :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    refine ⟨fun x hx => hmaps x hx, hinj, ?_⟩
    intro y hy
    rw [← himg_eq] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx, hxy⟩
  intro p hp
  rcases hbij.surjOn hp with ⟨p_eta, hp_eta, hmap⟩
  refine ⟨p_eta, ⟨hp_eta, hmap⟩, ?_⟩
  intro q ⟨hq_eta, hq_map⟩
  exact hinj hq_eta hp_eta (hq_map.trans hmap.symm)

/-! ## 3. Propositions 6.1 & 16.1 (`T` / `hd-T`): Dyadic Cauchy Convergence & Linearity -/

/-- **Propositions 6.1 & 16.1 (Dyadic Cauchy Convergence)**:
Let `q : ℕ → E` be a sequence in a complete normed space `E`. If there exist `C ≥ 0` and
`r ∈ [0, 1)` such that `‖q (i + 1) - q i‖ ≤ C * r ^ i` for all `i`, then `q` converges to
a limit `q_lim : E` satisfying `‖q_lim - q i‖ ≤ C * r ^ i / (1 - r)`. -/
theorem dyadic_cauchy_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {q : ℕ → E} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ i : ℕ, ‖q (i + 1) - q i‖ ≤ C * r ^ i) :
    ∃ q_lim : E, Tendsto q atTop (nhds q_lim) ∧
      ∀ i : ℕ, ‖q_lim - q i‖ ≤ C * r ^ i / (1 - r) := by
  have hcauchy : CauchySeq q := by
    refine cauchySeq_of_le_geometric r C hr1 (fun i => ?_)
    rw [dist_eq_norm, norm_sub_rev]
    exact hstep i
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨q_lim, hlim⟩
  refine ⟨q_lim, hlim, fun i => ?_⟩
  have hdist : ∀ k : ℕ, ‖q (i + k) - q i‖ ≤ C * r ^ i / (1 - r) := by
    intro k
    have hsum : ‖q (i + k) - q i‖ ≤ ∑ m ∈ Finset.range k, C * r ^ (i + m) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have htri : ‖q (i + (k + 1)) - q i‖ ≤
            ‖q (i + k) - q i‖ + ‖q (i + k + 1) - q (i + k)‖ := by
          have : q (i + (k + 1)) - q i = (q (i + k) - q i) + (q (i + k + 1) - q (i + k)) := by
            abel_nf
          rw [this]
          exact norm_add_le _ _
        rw [Finset.sum_range_succ]
        linarith [hstep (i + k)]
    have hgeom : ∑ m ∈ Finset.range k, C * r ^ (i + m) ≤ C * r ^ i / (1 - r) := by
      have hfactor : ∑ m ∈ Finset.range k, C * r ^ (i + m) =
          (C * r ^ i) * ∑ m ∈ Finset.range k, r ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => by rw [pow_add]; ring)
      rw [hfactor]
      have hgs : ∑ m ∈ Finset.range k, r ^ m = (1 - r ^ k) / (1 - r) := by
        rw [geom_sum_eq hr1.ne]
        have hnum : r ^ k - 1 = -(1 - r ^ k) := by ring
        have hden : r - 1 = -(1 - r) := by ring
        rw [hnum, hden, neg_div_neg_eq]
      rw [hgs]
      have h1 : (1 - r ^ k) / (1 - r) ≤ 1 / (1 - r) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        have : 0 ≤ r ^ k := pow_nonneg hr0 k
        linarith
      calc (C * r ^ i) * ((1 - r ^ k) / (1 - r))
          ≤ (C * r ^ i) * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C * r ^ i / (1 - r) := by ring
    exact le_trans hsum hgeom
  have hlim_shift : Tendsto (fun k => ‖q (i + k) - q i‖) atTop (nhds ‖q_lim - q i‖) := by
    have h1 : Tendsto (fun k => q (i + k)) atTop (nhds q_lim) := by
      have heq : (fun k => q (i + k)) = (fun k => q (k + i)) := by
        funext k; rw [add_comm]
      rw [heq]
      exact hlim.comp (tendsto_add_atTop_nat i)
    exact (h1.sub_const (q i)).norm
  exact le_of_tendsto hlim_shift (Eventually.of_forall hdist)

/-- **Propositions 6.1 & 16.1 (Uniqueness & Linearity of `T` from Solenoidal Injectivity)**:
If `I_M : E_sol →ₗ[ℝ] (C' → ℝ)` is injective and `I_M (T φ) c' = I_S φ (κ c')` for all `φ, c'`,
then `T` is `ℝ`-linear. -/
theorem operator_linear_of_solenoidal_injective
    {V E_sol C C' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup E_sol] [Module ℝ E_sol]
    {I_M : E_sol →ₗ[ℝ] (C' → ℝ)} {I_S : V →ₗ[ℝ] (C → ℝ)}
    {κ : C' → C} {T : V → E_sol}
    (hinj : Function.Injective I_M)
    (hT : ∀ φ c', I_M (T φ) c' = I_S φ (κ c')) :
    (∀ φ₁ φ₂, T (φ₁ + φ₂) = T φ₁ + T φ₂) ∧
    (∀ (a : ℝ) (φ : V), T (a • φ) = a • T φ) := by
  constructor
  · intro φ₁ φ₂
    apply hinj
    ext c'
    rw [map_add, Pi.add_apply, hT, hT, hT, map_add, Pi.add_apply]
  · intro a φ
    apply hinj
    ext c'
    rw [map_smul, Pi.smul_apply, hT, hT, map_smul, Pi.smul_apply]

end GenericLengthSpectrum

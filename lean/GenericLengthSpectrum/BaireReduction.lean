-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import GenericLengthSpectrum.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Baire.Lemmas

/-!
# Baire Reductions and Length-Set Uniqueness (Sections 1, 2, and 12)

Proves:
1. Unmarked length-set equality + injectivity on `S` yields a unique surjective
   length-preserving map `κ : C' → C` (Introduction, p. 3), preserving powers and primitivity.
2. Closedness of `SameLengthSet` under uniform length-ratio convergence `L_i / L → 1`
   with discrete finite length windows (Sections 2 and 12).
3. Baire reduction of **Theorem 1.1** (`main`) from **Proposition 2.1 / 12.1** (`core` / `hd-core`).
4. Baire reduction of **Theorem 1.2** (`smooth`) from **Proposition 2.1 / 12.1** (`core` / `hd-core`).
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace GenericLengthSpectrum

/-! ## 1. Unmarked Length Sets and Unique Surjective Map `κ` -/

/-- Introduction (p. 3): If different elements of `C` have different lengths (`L` is injective)
and `L'` has the same unmarked set of lengths as `L`, then there is a unique map
`κ : C' → C` satisfying `L (κ c') = L' c'` for all `c'`, and `κ` is surjective. -/
theorem existsUnique_length_preserving_map {C C' : Type*} {L : C → ℝ} {L' : C' → ℝ}
    (hinj : Function.Injective L) (heq : SameLengthSet L L') :
    ∃! κ : C' → C, (∀ c', L (κ c') = L' c') ∧ Function.Surjective κ := by
  have hmem : ∀ c' : C', ∃ c : C, L c = L' c' := by
    intro c'
    have h1 : L' c' ∈ lengthSet L' := ⟨c', rfl⟩
    rw [heq] at h1
    exact h1
  choose κ hκ using hmem
  have hsurj : Function.Surjective κ := by
    intro c
    have h1 : L c ∈ lengthSet L := ⟨c, rfl⟩
    rw [← heq] at h1
    rcases h1 with ⟨c', hc'⟩
    exact ⟨c', hinj ((hκ c').trans hc')⟩
  refine ⟨κ, ⟨hκ, hsurj⟩, ?_⟩
  intro κ' ⟨hκ', _⟩
  funext c'
  exact hinj ((hκ' c').trans (hκ c').symm)

/-- Under injectivity of `L` and power-linearity of lengths `L (pow c p) = p * L c`,
any length-preserving map `κ` automatically commutes with positive powers:
`κ (pow' c' p) = pow (κ c') p` (Remark (H2), Sections 7 and 18). -/
theorem kappa_pow {C C' : Type*} {L : C → ℝ} {L' : C' → ℝ}
    {pow : C → ℕ → C} {pow' : C' → ℕ → C'} {κ : C' → C}
    (hinj : Function.Injective L)
    (hκ : ∀ c', L (κ c') = L' c')
    (hpow : ∀ c p, L (pow c p) = (p : ℝ) * L c)
    (hpow' : ∀ c' p, L' (pow' c' p) = (p : ℝ) * L' c')
    (c' : C') (p : ℕ) :
    κ (pow' c' p) = pow (κ c') p := by
  apply hinj
  rw [hκ, hpow', hpow, hκ]

/-- Under injectivity of `L` and `kappa_pow`, if `κ c'` is primitive
(cannot be written as `pow c p` with `p ≥ 2`), then `c'` is primitive
(Section 9, Lemma 9.3, and Section 18). -/
theorem primitive_of_kappa_primitive {C C' : Type*} {L : C → ℝ} {L' : C' → ℝ}
    {pow : C → ℕ → C} {pow' : C' → ℕ → C'} {κ : C' → C}
    (hinj : Function.Injective L)
    (hκ : ∀ c', L (κ c') = L' c')
    (hpow : ∀ c p, L (pow c p) = (p : ℝ) * L c)
    (hpow' : ∀ c' p, L' (pow' c' p) = (p : ℝ) * L' c')
    {c' : C'} (hprim : ∀ c p, 2 ≤ p → κ c' ≠ pow c p) :
    ∀ a' p, 2 ≤ p → c' ≠ pow' a' p := by
  intro a' p hp hEq
  have h1 : κ c' = pow (κ a') p := by
    rw [hEq]
    exact kappa_pow hinj hκ hpow hpow' a' p
  exact hprim (κ a') p hp h1

/-! ## 2. Closedness of Length-Set Equality Under Uniform Ratio Convergence -/

/-- One-sided limit inclusion of unmarked length sets (Sections 2 and 12):
if `L_i c → L c`, `L'_i / L' → 1` uniformly on `C'`, `L' c' > 0`, bounded-length classes
in `C'` form a finite set, and `L_i c ∈ range L'_i` for all `i`, then `L c ∈ range L'`. -/
theorem length_mem_of_uniform_ratio_tendsto {C' : Type*}
    {L_seq : ℕ → ℝ} {L_lim : ℝ}
    {L'_seq : ℕ → C' → ℝ} {L' : C' → ℝ}
    (hL'_pos : ∀ c', 0 < L' c')
    (hfin : ∀ R : ℝ, {c' : C' | L' c' ≤ R}.Finite)
    (hL_tendsto : Tendsto L_seq atTop (nhds L_lim))
    (hratio : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ c', |L'_seq i c' / L' c' - 1| ≤ ε)
    (hmem : ∀ i, ∃ c', L'_seq i c' = L_seq i) :
    ∃ c' : C', L' c' = L_lim := by
  choose c'_seq hc' using hmem
  -- Get an upper bound M on L_seq i for i ≥ N1
  have hbd_seq : ∃ N₁ M, ∀ i ≥ N₁, L_seq i ≤ M := by
    have h1 := (Metric.tendsto_atTop.mp hL_tendsto) 1 zero_lt_one
    rcases h1 with ⟨N₁, hN₁⟩
    refine ⟨N₁, L_lim + 1, fun i hi => ?_⟩
    have hd := hN₁ i hi
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  rcases hbd_seq with ⟨N₁, M, hM⟩
  -- For i ≥ N2, L'_seq i c' / L' c' ≥ 1/2
  rcases hratio (1 / 2) (by norm_num) with ⟨N₂, hN₂⟩
  let N₀ := max N₁ N₂
  have hS_mem : ∀ i ≥ N₀, c'_seq i ∈ {c' : C' | L' c' ≤ 2 * M} := by
    intro i hi
    have h1 : L_seq i ≤ M := hM i (le_trans (le_max_left _ _) hi)
    have h2 := hN₂ i (le_trans (le_max_right _ _) hi) (c'_seq i)
    have hpos : 0 < L' (c'_seq i) := hL'_pos (c'_seq i)
    have hge : (1 : ℝ) / 2 ≤ L'_seq i (c'_seq i) / L' (c'_seq i) := by
      linarith [(abs_le.mp h2).1]
    have hmul : (1 / 2 : ℝ) * L' (c'_seq i) ≤ L'_seq i (c'_seq i) := by
      rwa [le_div_iff₀ hpos] at hge
    rw [hc' i] at hmul
    show L' (c'_seq i) ≤ 2 * M
    linarith
  -- By finiteness of {c' | L' c' ≤ 2 * M}, some c' appears infinitely often
  have hfin_set : {c' : C' | L' c' ≤ 2 * M}.Finite := hfin (2 * M)
  have hfreq : ∃ c' ∈ {c' : C' | L' c' ≤ 2 * M}, ∃ᶠ i in atTop, c'_seq i = c' := by
    by_contra hnone
    push Not at hnone
    have hAll : ∀ c' ∈ {c' : C' | L' c' ≤ 2 * M}, ∃ K, ∀ i ≥ K, c'_seq i ≠ c' := by
      intro c' hc'm
      exact Filter.eventually_atTop.mp (hnone c' hc'm)
    have hFin : Set.Finite {c' : C' | L' c' ≤ 2 * M} := hfin_set
    choose K hK using hAll
    let S_fin := hFin.toFinset
    let Kmax := max N₀ (S_fin.sup (fun c' => if h : c' ∈ {c' : C' | L' c' ≤ 2 * M} then K c' h else 0))
    have hcK := hS_mem Kmax (le_max_left _ _)
    have hmem_fin : c'_seq Kmax ∈ S_fin := hFin.mem_toFinset.mpr hcK
    have hle : (if h : c'_seq Kmax ∈ {c' : C' | L' c' ≤ 2 * M} then K (c'_seq Kmax) h else 0) ≤
        S_fin.sup (fun c' => if h : c' ∈ {c' : C' | L' c' ≤ 2 * M} then K c' h else 0) :=
      Finset.le_sup (f := fun c' => if h : c' ∈ {c' : C' | L' c' ≤ 2 * M} then K c' h else 0) hmem_fin
    simp only [hcK, dite_true] at hle
    exact hK (c'_seq Kmax) hcK Kmax (le_trans hle (le_max_right _ _)) rfl
  rcases hfreq with ⟨c', _, hc'_freq⟩
  refine ⟨c', ?_⟩
  -- Prove L' c' = L_lim by showing |L' c' - L_lim| < ε for every ε > 0
  by_contra hne
  have hpos_diff : 0 < |L' c' - L_lim| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set δ := |L' c' - L_lim| / 2 with hδ_def
  have hδ_pos : 0 < δ := half_pos hpos_diff
  have hL'_p : 0 < L' c' := hL'_pos c'
  rcases hratio (δ / (2 * L' c')) (by positivity) with ⟨N₃, hN₃⟩
  rcases Metric.tendsto_atTop.mp hL_tendsto (δ / 2) (half_pos hδ_pos) with ⟨N₄, hN₄⟩
  have hfreq_ge := (Filter.frequently_atTop.mp hc'_freq) (max N₃ N₄)
  rcases hfreq_ge with ⟨i, hi, hci⟩
  have h1 := hN₃ i (le_trans (le_max_left _ _) hi) c'
  have h2 := hN₄ i (le_trans (le_max_right _ _) hi)
  rw [Real.dist_eq] at h2
  have h3 : |L'_seq i c' - L' c'| ≤ δ / 2 := by
    have hmul : |L'_seq i c' / L' c' - 1| * L' c' ≤ δ / (2 * L' c') * L' c' :=
      mul_le_mul_of_nonneg_right h1 hL'_p.le
    have hsimp : |L'_seq i c' / L' c' - 1| * L' c' = |L'_seq i c' - L' c'| := by
      calc |L'_seq i c' / L' c' - 1| * L' c'
          = |L'_seq i c' / L' c' - 1| * |L' c'| := by rw [abs_of_pos hL'_p]
        _ = |(L'_seq i c' / L' c' - 1) * L' c'| := (abs_mul _ _).symm
        _ = |L'_seq i c' - L' c'| := by rw [sub_mul, div_mul_cancel₀ _ hL'_p.ne', one_mul]
    have hrhs : δ / (2 * L' c') * L' c' = δ / 2 := by field_simp
    linarith
  have h4 : L'_seq i c' = L_seq i := by rw [← hci]; exact hc' i
  rw [h4] at h3
  have htri : |L' c' - L_lim| ≤ |L' c' - L_seq i| + |L_seq i - L_lim| := by
    have : L' c' - L_lim = (L' c' - L_seq i) + (L_seq i - L_lim) := by ring
    rw [this]
    exact abs_add_le _ _
  rw [abs_sub_comm (L' c') (L_seq i)] at htri
  linarith

/-- Symmetric closedness of `SameLengthSet` under uniform length-ratio convergence
(Sections 2 and 12, p. 5 & p. 22). -/
theorem sameLengthSet_limit {C C' : Type*}
    {L_seq : ℕ → C → ℝ} {L : C → ℝ}
    {L'_seq : ℕ → C' → ℝ} {L' : C' → ℝ}
    (hL_pos : ∀ c, 0 < L c) (hL'_pos : ∀ c', 0 < L' c')
    (hfin : ∀ R : ℝ, {c : C | L c ≤ R}.Finite)
    (hfin' : ∀ R : ℝ, {c' : C' | L' c' ≤ R}.Finite)
    (hratio : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ c, |L_seq i c / L c - 1| ≤ ε)
    (hratio' : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ c', |L'_seq i c' / L' c' - 1| ≤ ε)
    (hsame : ∀ i, SameLengthSet (L_seq i) (L'_seq i)) :
    SameLengthSet L L' := by
  have htendsto : ∀ c, Tendsto (fun i => L_seq i c) atTop (nhds (L c)) := by
    intro c
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hLp := hL_pos c
    rcases hratio (ε / (2 * L c)) (div_pos hε (mul_pos two_pos hLp)) with ⟨N, hN⟩
    refine ⟨N, fun i hi => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN i hi c
    have hmul : |L_seq i c / L c - 1| * L c ≤ ε / (2 * L c) * L c :=
      mul_le_mul_of_nonneg_right h1 hLp.le
    have hsimp : |L_seq i c / L c - 1| * L c = |L_seq i c - L c| := by
      calc |L_seq i c / L c - 1| * L c
          = |L_seq i c / L c - 1| * |L c| := by rw [abs_of_pos hLp]
        _ = |(L_seq i c / L c - 1) * L c| := (abs_mul _ _).symm
        _ = |L_seq i c - L c| := by rw [sub_mul, div_mul_cancel₀ _ hLp.ne', one_mul]
    have hrhs : ε / (2 * L c) * L c = ε / 2 := by field_simp
    linarith
  have htendsto' : ∀ c', Tendsto (fun i => L'_seq i c') atTop (nhds (L' c')) := by
    intro c'
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hLp := hL'_pos c'
    rcases hratio' (ε / (2 * L' c')) (div_pos hε (mul_pos two_pos hLp)) with ⟨N, hN⟩
    refine ⟨N, fun i hi => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN i hi c'
    have hmul : |L'_seq i c' / L' c' - 1| * L' c' ≤ ε / (2 * L' c') * L' c' :=
      mul_le_mul_of_nonneg_right h1 hLp.le
    have hsimp : |L'_seq i c' / L' c' - 1| * L' c' = |L'_seq i c' - L' c'| := by
      calc |L'_seq i c' / L' c' - 1| * L' c'
          = |L'_seq i c' / L' c' - 1| * |L' c'| := by rw [abs_of_pos hLp]
        _ = |(L'_seq i c' / L' c' - 1) * L' c'| := (abs_mul _ _).symm
        _ = |L'_seq i c' - L' c'| := by rw [sub_mul, div_mul_cancel₀ _ hLp.ne', one_mul]
    have hrhs : ε / (2 * L' c') * L' c' = ε / 2 := by field_simp
    linarith
  ext x
  constructor
  · rintro ⟨c', rfl⟩
    apply length_mem_of_uniform_ratio_tendsto hL_pos hfin (htendsto' c') hratio
    intro i
    have hmem : L'_seq i c' ∈ lengthSet (L'_seq i) := ⟨c', rfl⟩
    rw [hsame i] at hmem
    exact hmem
  · rintro ⟨c, rfl⟩
    apply length_mem_of_uniform_ratio_tendsto hL'_pos hfin' (htendsto c) hratio'
    intro i
    have hmem : L_seq i c ∈ lengthSet (L_seq i) := ⟨c, rfl⟩
    rw [← hsame i] at hmem
    exact hmem

/-! ## 3. Baire Reduction for Theorem 1.1 (`main`) -/

/-- A closed set with empty interior has an open dense complement. -/
theorem isOpen_and_dense_compl_of_isClosed_interior_empty {X : Type*} [TopologicalSpace X]
    {B : Set X} (hclosed : IsClosed B) (hint : interior B = ∅) :
    IsOpen Bᶜ ∧ Dense Bᶜ := by
  refine ⟨hclosed.isOpen_compl, ?_⟩
  rw [dense_iff_closure_eq, closure_compl, hint, compl_empty]

/-- **Theorem 1.1 (`main`) Baire Reduction** (Sections 2 & 12):
Given a countable covering `Ms : ℕ → Set M` of all competing manifolds `M` by compact families,
if for every `n, i : ℕ` the bad set `B(Ms n, 1/(i+1))` is closed with empty interior
(Proposition 2.1 / Proposition 12.1), then the complement
`R = ⋂ n, ⋂ i, (B(Ms n, 1/(i+1)))ᶜ` is residual in `G` (and dense if `G` is a `BaireSpace`),
and every `g ∈ R` is isometric to every partner `m : M`. -/
theorem theorem_main_from_core {G M : Type*} [TopologicalSpace G]
    (S : MetricPartnerSystem G M)
    (Ms : ℕ → Set M)
    (hcover : ∀ m : M, ∃ n : ℕ, m ∈ Ms n)
    (hcore : ∀ (n i : ℕ),
      IsClosed (S.badSet (Ms n) ((1 : ℝ) / ((i : ℝ) + 1))) ∧
      interior (S.badSet (Ms n) ((1 : ℝ) / ((i : ℝ) + 1))) = ∅) :
    ∃ R : Set G, IsResidualSet R ∧
      (∀ g ∈ R, ∀ m : M, S.HasSameLengthSet g m → S.Isometric g m) := by
  let enc := Nat.unpair
  let U : ℕ → Set G := fun k => (S.badSet (Ms (enc k).1) ((1 : ℝ) / (((enc k).2 : ℝ) + 1)))ᶜ
  refine ⟨⋂ k, U k, ⟨U, ?_, Subset.rfl⟩, ?_⟩
  · intro k
    have hc := hcore (enc k).1 (enc k).2
    exact isOpen_and_dense_compl_of_isClosed_interior_empty hc.1 hc.2
  · intro g hg m hsame
    apply S.isometric_of_dGH_zero
    rcases hcover m with ⟨n, hm⟩
    have hlt : ∀ i : ℕ, S.dGH g m < (1 : ℝ) / ((i : ℝ) + 1) := by
      intro i
      by_contra hge
      push Not at hge
      have hmem : g ∈ U (Nat.pair n i) := Set.mem_iInter.mp hg (Nat.pair n i)
      have hunp : enc (Nat.pair n i) = (n, i) := Nat.unpair_pair n i
      dsimp only [U] at hmem
      rw [hunp] at hmem
      exact hmem ⟨m, hm, hsame, hge⟩
    have hnonneg : 0 ≤ S.dGH g m := S.dGH_nonneg g m
    by_contra hne
    have hpos : 0 < S.dGH g m := lt_of_le_of_ne hnonneg (Ne.symm hne)
    rcases exists_nat_one_div_lt hpos with ⟨i, hi⟩
    linarith [hlt i]

/-- In any Baire space (such as an open subset of a `C^k` Banach space), every residual set
is dense (Remark after Theorem 1.1). -/
theorem dense_of_isResidualSet {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {R : Set X} (hR : IsResidualSet R) : Dense R := by
  rcases hR with ⟨U, hU, hsub⟩
  have hd : Dense (⋂ n, U n) := dense_iInter_of_isOpen (fun n => (hU n).1) (fun n => (hU n).2)
  exact hd.mono hsub

/-! ## 4. Baire Reduction for Theorem 1.2 (`smooth`) -/

/-- **Theorem 1.2 (`smooth`) Baire Reduction** (Sections 2 & 12):
Given `SmoothReductionData D`, if each smooth bad set `B_{q,j}` is closed (by Cheeger
compactness and continuity of `Φ_i`) and for every `h ∈ Q` and `q : ℕ` there exists `k₀`
such that Proposition 2.1 / 12.1 holds for all `k ≥ k₀` and all compact families `Ms`,
then each `B_{q,j}` has empty interior, so the complement `R = ⋂ q, ⋂ j, B_{q,j}ᶜ` is
residual in `Q` and every `g ∈ R` is isometric to every controlled partner `m : M`. -/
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
        D.sysQ.Isometric g m) := by
  -- First prove each smoothBadSet q j has empty interior
  have hint_empty : ∀ q j : ℕ, interior (D.smoothBadSet q j) = ∅ := by
    intro q j
    ext h
    simp only [mem_empty_iff_false, iff_false]
    intro hh
    -- h is an interior point of smoothBadSet q j
    rcases D.open_basis_Ck h (interior (D.smoothBadSet q j)) isOpen_interior hh with ⟨m₀, hm₀⟩
    rcases hcore_all h q with ⟨k₀, hk₀⟩
    let k := max m₀ k₀
    rcases hm₀ k (le_max_left _ _) with ⟨V, hVopen, hVmem, hVsub⟩
    have hV_bad : ∀ g : Q, D.embed k g ∈ V →
        ∃ m : M, D.sysQ.HasSameLengthSet g m ∧ D.Controlled g m ∧
          D.BoundedGeom q m ∧ (1 : ℝ) / ((j : ℝ) + 1) ≤ D.sysQ.dGH g m := by
      intro g hg
      have h1 : g ∈ interior (D.smoothBadSet q j) := hVsub hg
      exact interior_subset h1
    rcases D.cheeger_compact_family h q j k V hVopen hVmem hV_bad with ⟨Ms, hV_in_bad⟩
    have hrho_pos : (0 : ℝ) < (1 : ℝ) / ((j : ℝ) + 1) := by positivity
    have hck := hk₀ k (le_max_right _ _) Ms ((1 : ℝ) / ((j : ℝ) + 1)) hrho_pos
    have hmem_int : D.embed k h ∈ @interior (D.Ck k) (D.topCk k)
        (@MetricPartnerSystem.badSet (D.Ck k) M (D.topCk k) (D.sysCk k) Ms
          ((1 : ℝ) / ((j : ℝ) + 1))) := by
      let _ := D.topCk k
      exact (@interior_maximal (D.Ck k) (D.topCk k) _ _ hV_in_bad hVopen) hVmem
    rw [hck.2] at hmem_int
    exact hmem_int
  -- Now intersect complements over all (q, j)
  let enc := Nat.unpair
  let U : ℕ → Set Q := fun n => (D.smoothBadSet (enc n).1 (enc n).2)ᶜ
  refine ⟨⋂ n, U n, ⟨U, ?_, Subset.rfl⟩, ?_⟩
  · intro n
    exact isOpen_and_dense_compl_of_isClosed_interior_empty
      (hclosed (enc n).1 (enc n).2) (hint_empty (enc n).1 (enc n).2)
  · intro g hg m hsame hctrl
    apply D.sysQ.isometric_of_dGH_zero
    rcases D.boundedGeom_cover m with ⟨q, hq⟩
    have hlt : ∀ j : ℕ, D.sysQ.dGH g m < (1 : ℝ) / ((j : ℝ) + 1) := by
      intro j
      by_contra hge
      push Not at hge
      have hmem : g ∈ U (Nat.pair q j) := Set.mem_iInter.mp hg (Nat.pair q j)
      have hunp : enc (Nat.pair q j) = (q, j) := Nat.unpair_pair q j
      dsimp only [U] at hmem
      rw [hunp] at hmem
      exact hmem ⟨m, hsame, hctrl, hq, hge⟩
    have hnonneg : 0 ≤ D.sysQ.dGH g m := D.sysQ.dGH_nonneg g m
    by_contra hne
    have hpos : 0 < D.sysQ.dGH g m := lt_of_le_of_ne hnonneg (Ne.symm hne)
    rcases exists_nat_one_div_lt hpos with ⟨j, hj⟩
    linarith [hlt j]

end GenericLengthSpectrum

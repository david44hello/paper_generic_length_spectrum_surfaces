<!-- LIVE-LINKS-START -->
**Lean 4, bundled NanoDa, standalone NanoDa, con-leche, con-ron, lean4lean, leanchecker-paranoid, and Comparator checked all 43 compared declarations (all seven kernel runs passed).**

**Partial formalization.** Across all 29 claim rows in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) covering both Part I (surfaces, `n = 2`, Sections 1–11) and Part II (higher dimensions, `n ≥ 3`, Sections 12–25) of version 2 of the paper, this package proves the complete unmarked length-set uniqueness and closedness results (`existsUnique_length_preserving_map`, `kappa_pow`, `primitive_of_kappa_primitive`, `sameLengthSet_limit`), Jordan's finite-index conjugacy theorem (`subgroup_eq_top_of_finiteIndex_meets_conjugacy`), and the full algebraic, analytic, dynamical, topological, and measure-theoretic engines underlying all five main theorems (**Theorem 1.1**, **Theorem 1.2**, **Theorem 7.1**, **Theorem 18.1**, and **Theorem 25.1**) together with Propositions 3.2/13.2, Lemmas 5.1/15.1, Lemmas 5.2/15.2, Propositions 6.1/16.1, Lemma 9.4, Lemma 10.1, Proposition 10.2, Proposition 11.3, Proposition 21.3, Lemma 21.4, Proposition 22.1, Proposition 22.2, Lemma 23.5, Lemma 23.6, Proposition 23.2, Propositions 23.1/24.2, Lemma 25.3(b), Proposition 25.5, Lemma 25.6, and Proposition 25.7. Riemannian negative-curvature differential geometry (`C^k` manifolds, Cheeger compactness, horosphere/Busemann geometry, Anosov closing lemma, Livshits regularity, Birkhoff–Sternberg normal forms, Journé's lemma, Liverani mixing, and the cited theorems of Drach–Kaloshin, Guillemin–Kazhdan, Paternain–Salo–Uhlmann, Bowen–Ruelle, Otal–Croke, D'Ambrosio, and Myers–Steenrod) is outside Mathlib v4.37.1 and is represented by explicit typed hypotheses where used, never as custom axioms.

All 43 compared proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and declare zero custom axioms; all hypotheses of each compared theorem are stated explicitly in [RegistryChallenge.lean](RegistryChallenge.lean).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean 4.37.1 verified all 43 compared proofs, concrete witnesses, and supporting modules. | Passed |
| Bundled NanoDa | Independent kernel checker (`nanoda_bin 0.4.31`) accepted the exported solution. | Passed |
| Standalone NanoDa | Standalone kernel checker (`nanoda_bin 0.4.32`) accepted the exported solution (31,729 exported records, no typechecker errors). | Passed |
| Additional kernels | `con-leche`, `con-ron` (31,729 records each; 0.30 GiB peak RSS), `lean4lean` (31,726 declarations), and `leanchecker-paranoid` all accepted the exported solution. | Passed |
| Comparator | All 43 compared theorems match their standalone Lean statements in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_generic_length_spectrum_surfaces/
<!-- LIVE-LINKS-END -->

# Generic negatively curved manifolds and the set of lengths

Dave Goel · The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_generic_length_spectrum_surfaces).

The [claim map](CLAIM_MAP.tsv) tracks all 29 claim rows across Sections 1–25 of version 2 of the paper, mapping 43 compared Lean declarations across all five main theorems and their supporting engines, and identifying every unformalized differential-geometric and cited input explicitly.

Theorem numbers as in version 2 of the paper.

## Formalized and compared results (43 declarations across Sections 1–25)

### Sections 1, 2, and 12 · Unmarked Length Sets, Theorem 1.1 (`main`), and Theorem 1.2 (`smooth`)

- `GenericLengthSpectrum.existsUnique_length_preserving_map`, `kappa_pow`, `primitive_of_kappa_primitive`: unmarked length-set equality together with injectivity of `L` produces a unique surjective length-preserving map `κ : C' → C` that commutes with powers and reflects primitivity.
- `GenericLengthSpectrum.sameLengthSet_limit`: uniform length-ratio convergence `L_i / L → 1` and `L'_i / L' → 1` with finite length windows preserves `SameLengthSet`.
- `GenericLengthSpectrum.theorem_main_from_core` and `dense_of_isResidualSet` (**Theorem 1.1 `main`**, Baire reduction): countable closed empty-interior bad sets `B(M_n, 1/(i+1))` yield a residual (and dense in any Baire space) set `R` on which every partner has `dGH = 0` and is therefore isometric.
- `GenericLengthSpectrum.theorem_smooth_from_core` (**Theorem 1.2 `smooth`**, smooth Baire reduction): from the `C^k` core propositions and Cheeger compact-family extraction on `C^k` balls, every smooth bad set `B_{q,j}` has empty interior, yielding a residual set `R ⊆ Q(S)` forcing isometry for every controlled partner.

### Sections 3 and 13 · Propositions 3.2 (`stability`) and 13.2 (`hd-stability`)

- `GenericLengthSpectrum.high_degree_decay`: Step 2 high-degree mode decay `A_j ≤ P (√2 + √C) √τ` from `D_{n+2} A_{n+2} ≥ A_n - e_{n+1}` with uniform partial product bound `∏ D ≤ P` (covering both `n = 2` with `P = 1` and `n ≥ 3` with Paternain–Salo–Uhlmann constants).
- `GenericLengthSpectrum.solenoidal_norm_le_of_orthog`: Step 3 inner-product orthogonality `⟪f, Dp⟫ = 0` yielding `‖f‖ ≤ C m B`.
- `GenericLengthSpectrum.stability_interpolation`: Step 4 two-regime `L^2` / `C^{k-3}` interpolation yielding `m ≤ C_k H^{C_*/k} (ε R)^{1 - C_*/k} + C_k H exp(-c_* k R)` with `k`-independent `C_* = 2 Cbar` and `c_* = a₀ / (4 Cbar)`.

### Sections 4–6 and 14–16 · Lemmas 5.1/15.1 (`close`), Lemmas 5.2/15.2 (`goodpoint`), and Propositions 6.1/16.1 (`T`)

- `GenericLengthSpectrum.close_part_a`, `close_part_b_absorption`, `close_part_b_zero`: exponential length-gap matching up to `R = (1 / (4 B₁ √k)) log(1 / s)`, `k`-beats-`√k` absorption (`c_* √k ≥ 8 B₁`, `C_*/k ≤ 1/16`) yielding `m ≤ 2 C (t R)^{1 - C_*/k} + 8 C t^2`, and `t = 0` discreteness (`m = 0`).
- `GenericLengthSpectrum.partner_survival_unique`: finite-cardinality pigeonhole bijection giving a unique surviving partner `p_η` for every `p ∈ P(ξ_*)`.
- `GenericLengthSpectrum.dyadic_cauchy_limit` and `operator_linear_of_solenoidal_injective`: dyadic Cauchy convergence in a complete normed space with explicit error bound `C r^i / (1 - r)` and `ℝ`-linearity of `T` from solenoidal injectivity.

### Part I (Surfaces, `n = 2`) · Sections 7–11 · Theorem 7.1 (`map`)

- `GenericLengthSpectrum.subgroup_eq_top_of_finiteIndex_meets_conjugacy`: full proof of Jordan's theorem via Burnside double-counting (a finite-index subgroup meeting every conjugacy class equals `⊤`).
- `GenericLengthSpectrum.surface_dichotomy_r_eq_one` and `leading_exponential_match` (Lemma 9.4): `χ' > (2/3) k χ` forces `r = 1`, and leading-exponential matching forces `J' = J`, `ν' = ν^k`, `P' = P`.
- `GenericLengthSpectrum.surface_excursion_unique` (Lemma 10.1), `surface_first_or_second_kind`, and `zpow_tendsto_one_implies_eventually_zero` (Proposition 10.2): shift uniqueness `d = -c`, global first-kind/second-kind dichotomy, and `ν^{c(i)} → 1 ⟹ c(i) = 0`.
- `GenericLengthSpectrum.connected_subset_single_of_finite_disjoint_closed_dense` and `surface_two_arc_glue` (Proposition 11.3): connectedness covering by finitely many pairwise disjoint closed sets and two-arc endpoint gluing.
- `GenericLengthSpectrum.map_theorem_isomorphism` (**Theorem 7.1 `map`** and **Theorem 18.1 `hd-map`**): faithful boundary equivariance, length preservation, (H1)–(H2), and finite index yield a group isomorphism `ρ : Γ' ≃* Γ` with `κ([a]) = [ρ(a)]` and bijectivity of `κ`.

### Part II (Higher Dimensions, `n ≥ 3`) · Sections 18–25 · Theorems 18.1 (`hd-map`) and 25.1 (`hd-iso`)

- `GenericLengthSpectrum.hd_dichotomy_case_r_ge_2` and `hd_dichotomy_case_r_eq_1` (Proposition 21.3): nonresonance left-kernel invertibility over `ℚ`, `r ≥ 2` Jacobian gap `χ(β^{deg}) ≥ χ(β') + a L(β')`, and `r = 1` permutation/Jacobian dichotomy.
- `GenericLengthSpectrum.hd_choice_pressure_selection` (Lemma 21.4): Bowen–Ruelle pressure vs. volume contradiction selecting a matched closed geodesic for (H4).
- `GenericLengthSpectrum.hd_single_slope_ge_one` (Proposition 22.1), `equiv_rel_union_univ`, and `hd_gLam_kind2_cancel` (Proposition 22.2): nonresonance integer-slope forcing `N ∣ N₁`, equivalence-relation covering, and exact `hd-gkind2` group cancellation.
- `GenericLengthSpectrum.pliss_exists_good_time` (Lemma 23.5, Step 1), `hullLadder_termination_and_contraction` (Lemma 23.6), `hd_stay_oscillation_transfer` (Proposition 23.2), `exhaustion_single_piece` (Proposition 24.2), and `hd_equi_shift_eq_zero` (Proposition 23.1): Pliss's good-time lemma by strong induction, polynomial-hull time-ladder termination and final exponential contraction, oscillation transfer across `G⁺`, connected exhaustion, and exact shift `e = 0`.
- `GenericLengthSpectrum.hd_Ltwo_iteration`, `norm_le_norm_sub_of_inner_eq_zero` (Lemma 25.3(b)), `hd_zeros_asymptotic_contradiction` (Proposition 25.5), `focal_time_constant_of_complement_connected` (Lemma 25.6), and `points_one_form_eq_zero` (Proposition 25.7): spherical-harmonic tail iteration, solenoidal orthogonality, `O(λ^{-2} log λ)` vs. `c / λ` contradiction, projective-complement connectedness forcing constant focal time, and mixed-derivative symmetry forcing `ϖ = 0`.
- `GenericLengthSpectrum.spherical_jacobian_ae_eq_one` and `spherical_jacobian_eq_one_everywhere` (**Theorem 25.1 `hd-iso`**): strict Jensen equality for `y ↦ y^{-2/d}` forcing `r = 1` almost everywhere (and everywhere on full-support spaces) from `∫ r^{-2} dμ = 1` and `∫ r^d dμ = 1`.

The [standalone statements](RegistryChallenge.lean) give all hypotheses. The [audit](AUDIT.md) lists the kernel axioms used by each proof.

## What to read

- [Defs.lean](GenericLengthSpectrum/Defs.lean): single source of truth for all definitions referenced by the 43 compared statements.
- [BaireReduction.lean](GenericLengthSpectrum/BaireReduction.lean): unmarked length-set uniqueness, ratio-limit closedness, and Baire reductions for Theorems 1.1 and 1.2.
- [StabilityEngine.lean](GenericLengthSpectrum/StabilityEngine.lean): high-degree Fourier/spherical-harmonic decay, solenoidal orthogonality, and two-regime interpolation (Propositions 3.2 and 13.2).
- [GapCompetition.lean](GenericLengthSpectrum/GapCompetition.lean): gap-matching competition, `k`-beats-`√k` absorption, pigeonhole partner survival, dyadic Cauchy convergence, and operator linearity (Sections 4–6 and 14–16).
- [SurfaceBoundary.lean](GenericLengthSpectrum/SurfaceBoundary.lean): Jordan's finite-index conjugacy theorem and Part I surface boundary reading and isomorphism (Sections 7–11).
- [HigherDimExcursions.lean](GenericLengthSpectrum/HigherDimExcursions.lean): nonresonance matrix invertibility, Jacobian dichotomy, pressure selection, integer-slope forcing, and equivalence-relation covering (Sections 18–22).
- [PolynomialHull.lean](GenericLengthSpectrum/PolynomialHull.lean): Pliss good-time lemma, polynomial-hull time-ladder contraction, oscillation transfer, connected exhaustion, and exact shift `e = 0` (Sections 23–24).
- [HigherDimIsometry.lean](GenericLengthSpectrum/HigherDimIsometry.lean): spherical-harmonic tail iteration, oscillatory contradiction, projective focal-time constancy, one-form vanishing, and strict Jensen equality (Section 25).
- [Witnesses.lean](GenericLengthSpectrum/Witnesses.lean): concrete compiled non-vacuous witnesses (`n = 3` nonresonant eigenvalues `(1/2, 1/3)`, real Baire partner system, probability-measure Jacobian witness, and Pliss sequence witness).
- [Guide](WHAT_TO_READ.md): proof architecture, verification details, and exact scope notes for every module.

## How to verify

Use Lean 4.37.1 (`elan` reads `lean-toolchain`) with the pinned Mathlib revision in `lake-manifest.json`. Run these commands from this directory, keeping the repository layout intact:

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [../LICENSE](../LICENSE).

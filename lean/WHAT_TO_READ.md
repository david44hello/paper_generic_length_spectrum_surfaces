# What to read — `GenericLengthSpectrum` (Lean 4 formalization, version 2)

This guide explains the structure, verification runs, and exact scope of the Lean 4.37.1 formalization accompanying version 2 of *Wolpert's (1979) Length Spectrum Theorem Holds Without Multiplicities for Generic Negatively Curved Manifolds in Every Dimension* ([doi:10.5281/zenodo.25886596](https://doi.org/10.5281/zenodo.25886596)).

Theorem numbers follow version 2 of the paper.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope summary

- **43 compared declarations** (in [RegistryChallenge.lean](RegistryChallenge.lean) and [comparator.json](comparator.json)) across 29 claim rows in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) covering both Part I (surfaces, `n = 2`, Sections 1–11) and Part II (higher dimensions, `n ≥ 3`, Sections 12–25) of version 2 of the paper:
  - **Proved directly without geometric inputs:** unmarked length-set uniqueness, surjectivity, power equivariance, and primitivity (`existsUnique_length_preserving_map`, `kappa_pow`, `primitive_of_kappa_primitive`), closedness of unmarked length-set equality under uniform ratio convergence (`sameLengthSet_limit`), Jordan's theorem on finite-index subgroups meeting every conjugacy class (`subgroup_eq_top_of_finiteIndex_meets_conjugacy`), and Lemma 10.1 (`surface_excursion_unique`).
  - **Analytic, algebraic, dynamical, topological, and measure-theoretic engines proved in full (partial relative to Riemannian negative-curvature differential geometry):** **Theorem 1.1**, **Theorem 1.2**, **Propositions 3.2 & 13.2**, **Lemmas 5.1 & 15.1**, **Lemmas 5.2 & 15.2**, **Propositions 6.1 & 16.1**, **Theorem 7.1**, **Lemma 9.4**, **Proposition 10.2**, **Proposition 11.3**, **Theorem 18.1**, **Proposition 21.3**, **Lemma 21.4**, **Proposition 22.1**, **Proposition 22.2**, **Proposition 23.1**, **Proposition 23.2**, **Lemma 23.5**, **Lemma 23.6**, **Proposition 24.2**, **Theorem 25.1**, **Lemma 25.3(b)**, **Proposition 25.5**, **Lemma 25.6**, and **Proposition 25.7**.
- **Zero custom axioms:** all 43 compared proofs, all witnesses, and all supporting modules use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every compared theorem's hypotheses are stated explicitly in [RegistryChallenge.lean](RegistryChallenge.lean).
- **Explicitly outside Mathlib v4.37.1 (not formalized):** smooth and `C^k` Riemannian manifolds of negative sectional curvature, Cheeger compactness, horosphere and Busemann geometry, the Anosov closing lemma, finite Livshits regularity (Lemmas 3.1/13.1), Birkhoff–Sternberg normal forms (Lemma 17.1), excursion/strand asymptotics (Lemmas 8.1, 9.1–9.3, 9.5, 11.1–11.2, 14.1–14.2, 19.1–19.2, 20.1–20.3, 21.1–21.2, 23.3–23.4, 24.1), Journé leaf regularity (Proposition 25.2), oscillatory fiber decay (Lemma 25.4), and cited theorems (Drach–Kaloshin, Guillemin–Kazhdan, Paternain–Salo–Uhlmann, Bowen–Ruelle, Otal–Croke, Liverani, de la Llave–Marco–Moriyón, D'Ambrosio, and Myers–Steenrod). These boundaries are recorded on every row of [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Module-by-module reading guide

1. **`GenericLengthSpectrum/Defs.lean`** — Single source of truth for all shared definitions referenced by the 43 compared declarations (`lengthSet`, `SameLengthSet`, `IsResidualSet`, `MetricPartnerSystem`, `SmoothReductionData`, `SurfaceGeodesicCharts`, `BoundaryEquivarianceData`, `NonresonantEigenvalues`, `instabilitySum`, `SphericalJacobianData`, `hullLadder`).
2. **`GenericLengthSpectrum/BaireReduction.lean`** — Unmarked length-set uniqueness, surjectivity, power equivariance, primitivity reflection, uniform-ratio limit closedness, and Baire residual reductions for Theorems 1.1 (`main`) and 1.2 (`smooth`).
3. **`GenericLengthSpectrum/StabilityEngine.lean`** — Propositions 3.2 (`stability`) and 13.2 (`hd-stability`): telescoping high-degree Fourier/spherical-harmonic decay with uniform PSU product bound `P`, solenoidal inner-product orthogonality, and two-regime `L^2`/`C^{k-3}` interpolation with explicit `k`-independent `C_* = 2 Cbar` and `c_* = a₀ / (4 Cbar)`.
4. **`GenericLengthSpectrum/GapCompetition.lean`** — Lemmas 5.1/15.1 (`close` / `hd-close`), Lemmas 5.2/15.2 (`goodpoint` / `hd-goodpoint`), and Propositions 6.1/16.1 (`T` / `hd-T`): gap-matching exponent reduction, `k`-beats-`√k` absorption and `t = 0` discreteness, pigeonhole bijection for unique partner survival, dyadic Cauchy convergence in Banach spaces, and `ℝ`-linearity from solenoidal injectivity.
5. **`GenericLengthSpectrum/SurfaceBoundary.lean`** — Part I (`n = 2`, Sections 7–11): Jordan's finite-index conjugacy theorem via Burnside double-counting, stay-length exclusion and leading-exponential matching (Lemma 9.4), excursion uniqueness (Lemma 10.1), first-kind/second-kind global dichotomy and `ν^{c(i)} → 1` forcing (Proposition 10.2), finite disjoint closed cover connectedness and two-arc endpoint gluing (Proposition 11.3), and the group-isomorphism and bijectivity engine `map_theorem_isomorphism` (Theorems 7.1 and 18.1).
6. **`GenericLengthSpectrum/HigherDimExcursions.lean`** — Part II (`n ≥ 3`, Sections 18–22): nonresonance left-kernel invertibility over `ℚ` via rational denominator clearing and matrix determinants, `r ≥ 2` Jacobian gap and `r = 1` permutation/Jacobian dichotomy (Proposition 21.3), Bowen–Ruelle pressure-volume selection (Lemma 21.4), nonresonance integer-slope forcing `N ∣ N₁` (Proposition 22.1), equivalence-relation covering, and exact `hd-gkind2` group cancellation (Proposition 22.2).
7. **`GenericLengthSpectrum/PolynomialHull.lean`** — Part II (`n ≥ 3`, Sections 23–24): Pliss's good-time lemma proved by strong induction (Lemma 23.5, Step 1), recursive time-ladder termination in `(1 - ε) T < l_q ≤ (1 - ε / 2) T` and final exponential contraction (Lemma 23.6), polynomial oscillation transfer (Proposition 23.2), connected exhaustion (Proposition 24.2), and exact shift `e = 0` (Proposition 23.1).
8. **`GenericLengthSpectrum/HigherDimIsometry.lean`** — Part II (`n ≥ 3`, Section 25): spherical-harmonic tail iteration and solenoidal orthogonality (Lemma 25.3(b)), `O(λ^{-2} log λ)` vs. `c / λ` asymptotic contradiction (Proposition 25.5), projective-complement connectedness forcing constant focal time (Lemma 25.6), symmetry of mixed derivatives forcing `ϖ = 0` (Proposition 25.7), and the strict Jensen equality theorem `spherical_jacobian_ae_eq_one` / `spherical_jacobian_eq_one_everywhere` for `y ↦ y^{-2/d}` (Theorem 25.1).
9. **`GenericLengthSpectrum/Witnesses.lean`** — Concrete compiled non-vacuous witnesses: `nonresonantDim2` (`n = 3` eigenvalues `(1/2, 1/3)`), `realPartnerSystem` + `witness_theorem_main_from_core`, `diracJacobianWitness` + `witness_spherical_jacobian`, and `witness_pliss_good_time`.

## Verification runs and commands

All seven kernel runs passed on Lean 4.37.1 (`leanprover/lean4:v4.37.1`, commit `6be762c4573d467cf3159beda61a8e74cc269a36`) with the pinned Mathlib revision in `lake-manifest.json`:

1. **Lean 4.37.1 (`./scripts/check.sh`):** verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean sources for forbidden constructs, builds `GenericLengthSpectrum`, `RegistrySolution`, and `RegistryChallenge`, runs `PrintAxioms.lean`, and verifies `AUDIT.md` matches the kernel axiom reports (all 43 compared declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`).
2. **Module replay (`leanchecker` and `leanchecker-paranoid`):** both accepted `GenericLengthSpectrum` and `RegistrySolution`.
3. **Standard Comparator (`lake --no-cache comparator --config=comparator.json`):** verified all 43 compared declarations in `RegistrySolution` against `RegistryChallenge` (`Your solution is okay!`) using Lean 4.37.1 and bundled NanoDa (`nanoda_bin 0.4.31`).
4. **Bounded seven-kernel paranoid Comparator run:** accepted the exported solution (`31,729` exported records) across all seven kernel runs:
   - `con-leche --jobs=4` (`31,729` records, `0.30 GiB` peak RSS, `5.3s` check wall)
   - `con-ron --jobs=4` (`31,729` records)
   - `lean4lean --import` (`31,726` declarations)
   - `leanchecker-paranoid --from-export`
   - bundled `nanoda_bin` (`0.4.31`)
   - standalone `nanoda_bin` (`0.4.32`)
   - Lean 4.37.1 default kernel

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

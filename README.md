# Wolpert's (1979) Length Spectrum Theorem Holds Without Multiplicities for Generic Negatively Curved Manifolds in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2027-01-02)  
**Permanent record:** https://mathpreprints.org/SKKCH.XSFCH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25886596  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25868989

## Abstract

Wolpert proved in 1979 that a generic closed orientable hyperbolic surface is determined up to isometry, among orientable hyperbolic surfaces, by the lengths of its closed geodesics, counted with multiplicity. We prove a global theorem of this kind in every dimension n ≥ 2 for generic closed connected manifolds of variable negative curvature, using only the set of the lengths, without multiplicities. We do not suppose that the multiplicities of the lengths, the homotopy classes of the geodesics, or the topology of the second manifold are known, and there is no pinching condition. More precisely, let h be a smooth metric of negative curvature on a closed connected manifold S of dimension n ≥ 2, and let J ≥ 1. If k is large in comparison with n, h, and J, then a generic metric of class Cᵏ near h is determined up to isometry by its set of lengths among all closed connected manifolds of dimension n and of class Cᵏ whose sectional curvature lies in the interval [−J, −1/J]. The second manifold can be far away from the first one, and there is no bound on the derivatives of its curvature. We also prove a version for smooth metrics in which the derivatives of the curvature of the second metric are controlled by the first metric in an arbitrary prescribed way. Examples of Vignéras, Sunada, and Leininger–McReynolds–Neumann–Reid show that the word generic cannot be omitted. Earlier rigidity theorems for unmarked lengths in variable curvature that we know compare metrics that are close to each other or joined by a deformation, or suppose that one of them is hyperbolic. In the first stage of the proof we follow a second manifold with the same set of lengths when the first metric is varied, combining the length-gap theorem of Drach and Kaloshin with an elementary finite-regularity stability estimate for integrals over closed geodesics. In the second stage we read the whole boundary at infinity from the closed geodesics that wind many times around one fixed closed geodesic. For surfaces (n = 2) this leads directly to an equivariant homeomorphism of circles at infinity and an isometry by Otal and Croke. For n ≥ 3 we use high-order normal forms at a nonresonant closed geodesic, the integrality of numbers of rounds to force a single excursion, and polynomial hulls of dynamical balls to recover the marked length spectrum; oscillatory test functions then show that the conjugacy preserves zeros of Jacobi fields, and an argument of D'Ambrosio yields the isometry.

## Contents

- `paper/generic_length_spectrum_surfaces_v2.pdf`: the paper (v2, 61 pages).
- `paper/generic_length_spectrum_surfaces_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization files (see `lean/README.md`).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_generic_length_spectrum_surfaces/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_generic_length_spectrum_surfaces/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 15:25:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982637** (`2027-01-01 16:18:49 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_generic_length_spectrum_surfaces/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_generic_length_spectrum_surfaces/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-02 01:40:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982698** (`2027-01-02 02:06:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

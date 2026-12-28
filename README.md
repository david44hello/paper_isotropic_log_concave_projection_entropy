# Rotated Cubes Attain Sharp Rates for Entropy Deficit Loss Under Projection and Entropy Gain Under Subgaussian Noise

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/SBGJD.LFLKZ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25681778  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25681777

## Abstract

Let $X$ have an isotropic log-concave density $f$ on $\mathbb R^n$, taken to be upper semicontinuous. We show that the integral of the supremum of $f$ along the fibers of any orthogonal projection of codimension $k$ ($1\le k\le n$) is at most $(C\sqrt{n/k})^k$ for an absolute constant $C$. Consequently projection decreases the entropy deficit relative to the standard Gaussian by at most $(k/2)\log(n/k)+Ck$. Rotated cubes require the coefficient $1/2$. We determine up to absolute factors the modulus of continuity of entropy in every Wasserstein distance $`W_p`$, uniformly for $1\le p\le\infty$. In particular the sharp exponent for the entropy per coordinate in $`W_2/\sqrt n`$ is $2/3$. We also determine the order of the largest entropy gain from independent subgaussian noise for each prescribed matrix bound on its log moment generating function. Gaussian noise on rotated cubes realizes the order for every spectrum. The proof uses a boundary inequality for linear vector fields applied to the convex body of pairs of points in a common fiber.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_isotropic_log_concave_projection_entropy/tree/main/lean

Lean 4 (`v4.37.1`) checked proofs of versions of all 14 numbered results of version 1 and six related statements (20 library declarations: 4 direct, 1 using the Liu–Sun–Xiong and classical convex boundary geometry hypotheses, and 15 conditional on `PublishedInputs`), with ten compared results against `lean/RegistryChallenge.lean` via `lake comparator` (1 direct: Proposition 8.2; 9 conditional on `PublishedInputs`: all eight theorems and Corollary 5.2), and `nanoda 0.4.32` independently verified the exported proofs. The five cited external inputs passed as explicit theorem hypotheses in `PublishedInputs`—assumed rather than proved in this package—are: (1) Liu–Sun–Xiong (optimized log-integrals), (2) Klartag–Lehec and Klartag (entropy and covariance bounds), (3) Letwin (quadratic variance bound), (4) classical convex boundary geometry, and (5) Eldan and Song–Zhang (stopped expectation identities for stochastic localization). There are no custom axioms (only Lean's standard axioms), no external computations, and no paper-specific premises assumed. Qualifications for Theorems 8.1, 9.1, and 10.1—explicit finite transport cost in Theorem 8.1, explicit finite second moment of a general target (following from the displacement constraint) in Theorem 9.1, ordinary displacement bounds for the lower witnesses in Theorems 9.1 and 10.1 (with the Jensen step to conditional displacement documented outside Lean), and isotropic target density in the capped Theorem 10.1 upper bound—are documented in [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv).

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_isotropic_log_concave_projection_entropy/

## Contents

- `paper/isotropic_log_concave_projection_entropy_v1.pdf`: the paper (v1, 18 pages).
- `paper/isotropic_log_concave_projection_entropy_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`, `licenses/`: repository license and third-party upstream notices.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 proofs and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE). Third-party components under `lean/LogConcaveEntropy278/Port/` and `lean/ProjectionLoss/Brunn/` retain their respective Apache-2.0 licenses; see [`NOTICE`](NOTICE) and `licenses/`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_isotropic_log_concave_projection_entropy/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_isotropic_log_concave_projection_entropy/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (106 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 00:17:28 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 00:17 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_isotropic_log_concave_projection_entropy/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_isotropic_log_concave_projection_entropy/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 11:00:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981830** (`2026-12-27 12:07:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

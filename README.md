# Rotated Cubes Attain Sharp Rates for Entropy Deficit Loss Under Projection and Entropy Gain Under Subgaussian Noise

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/SBGJD.LFLKZ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25681778  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25681777

## Abstract

Let $X$ have an isotropic log-concave density $f$ on $\mathbb R^n$, taken to be upper semicontinuous. We show that the integral of the supremum of $f$ along the fibers of any orthogonal projection of codimension $k$ ($1\le k\le n$) is at most $(C\sqrt{n/k})^k$ for an absolute constant $C$. Consequently projection decreases the entropy deficit relative to the standard Gaussian by at most $(k/2)\log(n/k)+Ck$. Rotated cubes require the coefficient $1/2$. We determine up to absolute factors the modulus of continuity of entropy in every Wasserstein distance $`W_p`$, uniformly for $1\le p\le\infty$. In particular the sharp exponent for the entropy per coordinate in $`W_2/\sqrt n`$ is $2/3$. We also determine the order of the largest entropy gain from independent subgaussian noise for each prescribed matrix bound on its log moment generating function. Gaussian noise on rotated cubes realizes the order for every spectrum. The proof uses a boundary inequality for linear vector fields applied to the convex body of pairs of points in a common fiber.

## Contents

- `paper/isotropic_log_concave_projection_entropy_v1.pdf`: the paper (v1, 18 pages).
- `paper/isotropic_log_concave_projection_entropy_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 11:00:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981830** (`2026-12-27 12:07:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

# Five Laws Cap How Well Passive Quadratic Crystals Convert, Squeeze and Compress Light

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/JDXDV.PJRLF  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25744628  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25744627

## Abstract

Quadratic nonlinear crystals double the frequency of light, squeeze its quantum noise and compress ultrashort pulses. How far can such a device go? We prove five laws for passive media whose quadratic response is lossless and permutation-symmetric. (1) In absorbing structures of any shape, second-harmonic generation with full pump depletion obeys closed-form ceilings strictly below one, set by two-photon absorption, by optical breakdown, or by the volume that the depleted pump field fills. Quantum frequency conversion with a fixed pump obeys a similar ceiling. (2) A degenerate parametric oscillator in a reciprocal medium without trapped lossless modes cannot reach threshold unless the local gain reaches the local loss. Below threshold, in canonical multi-port quantum models, the noise of squeezed and of entangled light has explicit floors, and with vacuum at the ports no squeezing survives if the gain-to-loss ratio is at most twice the thermal photon number. (3) The phase-coherent amplitude of sum-frequency conversion over a finite bandwidth has a closed-form ceiling if the coupling by the pump is below an explicit limit. Apart from a factor for the delay, this ceiling is less than one even in a lossless dielectric. (4) In lossless waveguides, the longitudinal share of the field energy and the material dispersion fix the ratio of group index to effective index. This gives a necessary condition for group-velocity matching and a ceiling for the nonlinear overlap of phase-matched forward modes. (5) In lossless envelope models with dispersion of definite sign, a pulse and its second harmonic have an explicit minimum joint duration at every propagation distance, and three-dimensional light bullets also a minimum volume. All 467 numerical tests respect the laws, and 24 published experiments give context.

## Contents

- `paper/quadratic_nonlinear_optics_five_laws_v1.pdf`: the paper (v1, 48 pages).
- `paper/quadratic_nonlinear_optics_five_laws_v1.tex`: its LaTeX source.
- `paper/fig1_law1_shg.pdf, paper/fig2_law2_qed.pdf, paper/fig3_law3_broadband.pdf, paper/fig4_law4_waveguides.pdf, paper/fig5_law5_bullets.pdf`: the figures.
- `lean/`: partial Lean 4 formalization covering 22 compared statements (35 mapped declarations; start with [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)).
- `LICENSE`: copyright terms.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_quadratic_nonlinear_optics_five_laws/tree/main/lean

Verified by Lean 4, `lake comparator`, and `nanoda 0.4.32` across 22 compared statements (6 direct and 16 conditional; 35 public declarations mapped in [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)), using only Lean's three standard axioms. Theorem 5 (Law 5) and Corollary 1 are closed at the function/PDE level without assuming own-paper PDE steps (taking only cited literature results where stated), while 11 intermediate PDE and operator steps of this paper's own proof in Appendices A–D for Laws 1–4 are supplied as explicit typed hypotheses and remain outside Lean, together with stated printed sub-parts and numerical benchmarks. See [`lean/README.md`](lean/README.md) for the statement table and verification instructions, and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for a guide to the proof.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quadratic_nonlinear_optics_five_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_quadratic_nonlinear_optics_five_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 08:05:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982133** (`2026-12-29 08:17:40 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quadratic_nonlinear_optics_five_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_quadratic_nonlinear_optics_five_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (26 files: `lean/` formalization) | RFC 3161 (DigiCert): `2026-12-29 15:48:14 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted `2026-12-29 15:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The algebraic and integral cores of Theorems 1–5, Corollary 1, and Remark 1 are proved, given cited theorems from the literature and named intermediate PDE/operator steps of this paper's own proof (listed below; zero custom Lean axioms), with stated printed sub-parts and numerical benchmarks outside Lean.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every proof builds from scratch under Lean's kernel with no `sorry` and no custom axioms. | pass |
| nanoda | A second, independent proof checker checked the exported proofs of the 22 compared declarations. | pass |
| Comparator | The 22 theorems that are proved are exactly the ones we state in `RegistryChallenge.lean`. | pass |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_quadratic_nonlinear_optics_five_laws/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.
The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_quadratic_nonlinear_optics_five_laws).

# Five Laws Cap How Well Passive Quadratic Crystals Convert, Squeeze and Compress Light — Lean 4 Formalization

Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization of the algebraic and integral cores of **Theorems 1–5**, **Corollary 1**, and **Remark 1** of Dave Goel (2026), *Five Laws Cap How Well Passive Quadratic Crystals Convert, Squeeze and Compress Light*, version 1 (Zenodo DOI: `10.5281/zenodo.25744628`, concept `10.5281/zenodo.25744627`), given cited literature theorems and named intermediate PDE/operator derivations of Appendices A–D as explicit typed hypotheses, with stated printed sub-parts outside Lean.

## What Is Formalized and Compared

All **35 public declarations** in `QuadraticOpticsLaws/Paper/Statements.lean` (mapped in `CLAIM_MAP.tsv`: **15 direct**, **20 conditional** on named cited literature results and—for Laws 1–4—named intermediate PDE/operator steps of Appendices A–D; zero custom Lean axioms) compile cleanly with zero warnings. **22 headline declarations** (**6 direct**, **16 conditional**) are compared in `RegistryChallenge.lean` via Comparator and `nanoda 0.4.32`, covering the core analytical and integral clauses of **Theorems 1–5** and **Corollary 1** (including multi-region dispersive `WaveguideMaxwellBranch` derivations for Theorem 4A given Appendix D Steps 1–4 global dualities on uninterpreted curl fields, full function-level proofs of Theorems 5A and 5B from ONLY cited isotropic Talenti–Aubin 3D Sobolev and Sz.-Nagy/Weinstein 1D GN with unconditional 1D Agmon and 1D/3D Heisenberg–Weyl proved in Lean, and an unconditional function-level PDE proof of Theorem 5C's Nehari and anisotropic Pohozaev–Virial identities), while **13 companion declarations** (including Remark 1's two-channel inverse-sum tightening, the direct proof of the complex-symmetric Autonne–Takagi numerical radius equality, Cardano root uniqueness, both 2B and 2C spatial-realization integral bridges, the transverse-only Law 4C ceiling, and unconditional function-level component-wise pulse-compression floors) remain in the library.

`QuadraticOpticsLaws/Inputs/Witness.lean` supplies **11 compiled non-vacuous witnesses** and **1 zero-solution type-consistency witness** for `StationaryLightBulletPDEData`, showing that every core input structure (`SHGMaxwellData`, `QFCMaxwellData`, `DegenerateOPOContinuum`, `CanonicalDegenerateQED`, `CanonicalNonDegenerateEPR`, `BroadbandSFGData`, `WaveguideModeData`, `WaveguideMaxwellBranch`, `Envelope1DData`, `Envelope3DData`, `StationaryLightBulletData`, and type consistency of `StationaryLightBulletPDEData`) is simultaneously satisfiable by concrete configurations—including concrete 1-mode degenerate and non-degenerate quantum witnesses that strictly beat vacuum/separability noise (`1/3 < 1`) and saturate Laws 2B and 2C, an uninterpreted-curl witness for `WaveguideMaxwellBranch 1` (`ℰ = 1, P_z = 1/2, v_g = 1`), and nonzero 1D/3D Gaussian envelope pairs (`mrMass1 = 3√(π/2) > 0`, `mrMass3 = 3(√(π/2))³ > 0`).

### Theorem 1 (Law 1) — Depleted-Pump 3D Maxwell-χ⁽²⁾ and QFC Conversion Ceilings (7 compared: 1 direct, 6 conditional)
1. `QuadraticOpticsLaws.theorem1_manley_rowe` — Exact 3D Manley–Rowe identity `P_{2←1} = P_{1→2}` Eq. (49) from lossless permutation symmetry (`SHGMaxwellData`).
2. `QuadraticOpticsLaws.theorem1A_tpa_ceiling` — Scale- and power-invariant TPA conversion ceiling Eq. (7) (`SHGMaxwellData`).
3. `QuadraticOpticsLaws.theorem1B_breakdown_ceiling` — Optical-breakdown conversion ceiling Eq. (9) (`SHGMaxwellData`).
4. `QuadraticOpticsLaws.theorem1C_participation_volume_ceiling` — Loss-weighted participation-volume Cardano ceiling Eq. (11), direct existence/uniqueness of `u*(𝒟) ∈ (0, 1)`, and universal multiplicative inefficiency floor Eq. (12) (`SHGMaxwellData`).
5. `QuadraticOpticsLaws.theorem1D_qfc_ceiling` — Unseeded (`Φ_{in,c} = 0`) bilinear 3D quantum frequency conversion (SFG/DFG) photon ceiling Eq. (13) (`QFCMaxwellData`).
6. `QuadraticOpticsLaws.theorem1E_cavity_saturation` *(direct)* — Constructive single-mode doubly resonant cavity saturation (Eqs. (54)–(55)) attaining `etaCeiling Λ_cav` for 1A (with `C.κ_i1 = 0`), 1B (with `C.γ_TPA = 0`), and 1D, and `etaMaxCardano u_star` for 1C (with `C.γ_TPA = 0`).
7. `QuadraticOpticsLaws.theorem1E_exterior_strict` — Strict inequality `<` for quadratic (1A, 1B, 1D) and Cardano (1C) balances, given the bare-real exterior extinction implication `P_rad1 = 0 → P_in = 0` (Appendix A.7 + Colton & Kress 2019, Thm 6.10).

### Theorem 2 (Law 2) — OPO Threshold, Squeezing Floors & Non-Degenerate EPR Floors (4 compared: 1 direct, 3 conditional)
8. `QuadraticOpticsLaws.theorem2A_opo_threshold` — 3D reciprocal degenerate OPO oscillation threshold (`γ_max ≥ 1`, and `γ_max > 1` for radiative oscillation) starting directly from the single-vector Eq. (14) Takagi bound, plus isotropic Autonne–Takagi ratio for `ε_scalar > 0` (`DegenerateOPOContinuum`; full complex-symmetric `matTakagiRadius G = matOpNorm G` proved directly in `theorem2_takagi_numerical_radius`).
9. `QuadraticOpticsLaws.theorem2B_squeezing_floors` — Canonical multi-port degenerate macroscopic-QED squeezing floors (Cases I & II, Eqs. (16)–(17)) and thermal extinction threshold `γ_can > 2 n_th` (`CanonicalDegenerateQED`, where `h_whitened` implies `h_range`, proved from a spatial realization in `theorem2B_spatial_realization_bridge`).
10. `QuadraticOpticsLaws.theorem2B_single_mode_opo_optima` *(direct algebraic evaluation of Appendix B.5 single-mode formulas)* — Evaluates hardcoded `singleModeOPOVarI/II` at `κ_e = κ_i + g`, proves the Case I sign rewrite for all `κ_e ≥ 0`, and computes algebraic differences from hardcoded `singleModeThresholdI/II` for `r > 1` (derivation from QED, optimality over `κ_e`, and `κ_e → (g - κ_i)⁺` threshold limits outside Lean).
11. `QuadraticOpticsLaws.theorem2C_epr_floors` — Non-degenerate two-frequency Duan–Simon EPR entanglement floors (equal-weight Case II Eq. (21), arbitrary-weight Case I & II Eq. (22), and equal-temperature reduction `F(γ; v, v) = v / (1 + γ)`) (`CanonicalNonDegenerateEPR`, where `h_whitened` implies `h_range_s`/`h_range_i`, proved from a spatial realization in `theorem2C_spatial_realization_bridge`).

### Theorem 3 (Law 3) & Corollary 1 — Causal Broadband SFG/QFC & Lossy QPM Area Bound (3 compared: 1 direct, 2 conditional)
12. `QuadraticOpticsLaws.theorem3_broadband_ceilings` — Complex-frequency broadband SFG/QFC ceilings `η_c ≤ η_BW^sharp ≤ η_BW^closed < 1` Eqs. (26)–(27) for abstract field `η_c` (representing `|S̃_{cs}(ω_s + i Δω)|²` via assumed `h_bal_c`; the `H^∞(ℂ_+)` Cauchy–Poisson contour inequality Eq. (25) is outside Lean) and narrowband limit `a = b = 0` (`BroadbandSFGData`).
13. `QuadraticOpticsLaws.theorem3_sharpness_and_cmt` *(direct)* — Algebraic sharpness witness attaining `η_BW^sharp` and algebraic evaluation of the hardcoded Appendix C.6 lossless CMT formula `S₂₁(i Δω)` at `κ = √(Δω² + |g|²)` giving `|S₂₁(i Δω)|² = etaCeiling (|g|² / Δω²)` (CMT derivation and port-coupling optimality outside Lean).
14. `QuadraticOpticsLaws.corollary1_lossy_qpm_area_bound` — Exact integral evaluation of `L_eff^fwd(α₁, α₂, L)` (both `2α₁ = α₂` and `2α₁ ≠ α₂`), lossy 3D QPM area bound Eqs. (28)–(30), and exact lossless uniform equality `2π η₀ / L` (given Plancherel's identity in `Δβ`).

### Theorem 4 (Law 4) — Exact 3D Vector Waveguide Dispersion, GVM Floor & Overlap Ceiling (4 compared: 1 direct, 3 conditional)
15. `QuadraticOpticsLaws.theorem4A_waveguide_identities` — Assuming `WaveguideMaxwellBranch K` with uninterpreted curl fields (`curl_e_branch`, `curl_h_branch`, `dcurl_e`, `dcurl_h`) and five assumed global integration-by-parts dualities (`h_curl_duality*`, `h_div_E`, `h_div_H`) encapsulating Appendix D Steps 1–4 (building on Monk 2003, Ch. 3; algebraically equivalent modulo `h_maxwell_E`/`h_maxwell_H` and their `β`-derivatives to equipartition, both Poynting pairings, and the variation pairings giving dispersive Hellmann–Feynman), derives electric–magnetic equipartition `∫ μ₀ |h|² = ℰ`, both transverse–longitudinal Poynting pairings, the multi-region undivided dispersive Hellmann–Feynman identity `4 P_z = (dω/dβ)(2 ℰ α)` with `v_g = dω/dβ`, `ζ ∈ [0, 1]`, `α > 0`, Poynting–`ζ` Eq. (32), `v_g` Eq. (33), forward/ZGV/backward trichotomy around `ζ = 1/2`, and `n_g / n_eff = α / (1 - 2ζ)` Eq. (34).
16. `QuadraticOpticsLaws.theorem4B_gvm_floor` *(direct)* — Exact GVM-cancellation identity Eq. (35) and inline necessary fundamental longitudinal-field floor `2 ζ₁ ≥ 1 - (n_{eff,1} α₁) / (n_{eff,2} α₂)` for positive scalars `α₁, α₂` (two-material `α_m` formula and simultaneous tight-confinement limit outside Lean).
17. `QuadraticOpticsLaws.theorem4C_nonlinear_overlap_ceiling` — Exact 3D vector nonlinear-overlap ceiling Eq. (36) in both `n_eff` and `n_g` forms, given forward Poynting identities `hPz1/2`, core energy normalizations, positive core `L⁴` norm `∫_{Ω_c} |e₁|⁴ > 0`, and the Appendix D Step (5) coupled-mode overlap formula defining `η_norm`.
18. `QuadraticOpticsLaws.theorem4C_transverse_dead_longitudinal` — Core dead-longitudinal fraction bound `ζ_e ≤ min(Γ_E, 2ζ)` and transverse energy identity on `WaveguideMaxwellBranch K` (the unnumbered transverse-only overlap ceiling after Eq. (36) is proved in the library declaration `theorem4C_transverse_overlap_ceiling`).

### Theorem 5 (Law 5) — (3+1)D Light-Bullet, 1D Compression & Pohozaev–Virial Floors (4 compared: 2 direct, 2 conditional)
19. `QuadraticOpticsLaws.theorem5_walkoff_gauge_and_C3` *(direct)* — Exact GVM walk-off unitary gauge completion of the square (Regimes 5A & 5B) and closed form `C₃ = S₃^(3/2) = 2 / (3^(3/4) π)`.
20. `QuadraticOpticsLaws.theorem5A_envelope_floors` — Full function-level `(3+1)`D anomalous-dispersion (`s_sign = 1`) light-bullet theorem on `Envelope3DData` given ONLY cited isotropic Talenti–Aubin 3D Sobolev (`IsotropicTalentiSobolev3Holds`): proves Bochner Hölder cubic bounds, anisotropic diagonal rescaling (`J_m = c_{⊥,m}√c_{t,m}`), coupled cubic bound `κ I_cubic ≤ Γ₃ M^(3/4) K_δ^(3/4)`, walk-off-gauged Hamiltonian coercivity `law5Phi3 ≤ E_eff`, energy lower bound, unique upper root `K_max^{(3),root}`, closed-form Young ceiling `K_max^{(3)}`, and (proving 3D Heisenberg–Weyl and Manley–Rowe aggregation unconditionally in Lean) duration & 3D volume floors Eqs. (39)–(40) under finite second moments and coordinatewise `AEStronglyMeasurable` hypotheses.
21. `QuadraticOpticsLaws.theorem5B_envelope_floors` — Full function-level same-sign-dispersion (`σ_1 = σ_2 = σ`, `σ² = 1`) 1D guided cascaded-`χ⁽²⁾` pulse-compression theorem on `Envelope1DData` given ONLY cited isotropic 1D Sz.-Nagy/Weinstein GN (`IsotropicSzNagyGN1Holds`): proves unconditional 1D Agmon, Bochner Hölder cubic bounds, `c_{t,m}`-rescaled 1D GN, coupled cubic bound `κ I_cubic ≤ Γ₁ M^(5/4) K_δ^(1/4)`, walk-off-gauged Hamiltonian coercivity `law5Phi1 ≤ E_eff`, energy lower bound, unique upper root `K_max^{(1),root}`, closed-form Young ceiling `K_max^{(1)}`, and (proving 1D Heisenberg–Weyl and Manley–Rowe aggregation unconditionally in Lean) duration floor Eq. (41).
22. `QuadraticOpticsLaws.theorem5C_pohozaev_virial` *(direct)* — Unconditional function-level proof from a classical `C²` solution `StationaryLightBulletPDEData` of the coupled 3D stationary elliptic light-bullet PDE at `δ = 0`: proves the Nehari identity, transverse Pohozaev identity, temporal Pohozaev identity, and exact 2:1 Pohozaev–Virial equipartition Eq. (42) directly from Mathlib integration by parts (zero external Pohozaev/Nehari hypotheses).

## Cited External Results, Assumed Intermediate Steps of This Paper, and Scope Boundaries

Zero custom Lean axioms are declared anywhere in the project. Every continuum PDE, functional-analysis, or quantum-optics input enters as an explicit typed hypothesis. In addition to cited external theorems (Table 7 of version 1), the conditional declarations explicitly assume intermediate PDE/operator derivations from Appendices A–D of this paper's own proof (full breakdown in [`WHAT_TO_READ.md`](WHAT_TO_READ.md) and `CLAIM_MAP.tsv`):
- **Coupled nonlinear SHG/QFC, reactive-eliminated OPO, and complex-frequency port-domain Poynting balances** (`SHGMaxwellData.h_poynting1/2`, `h_tpa_lb`; `QFCMaxwellData.h_bal_s/c`; `DegenerateOPOContinuum.h_homog_balance`; `BroadbandSFGData.h_bal_s/c`), derived in Appendices A.2, A.6, B.3, and C.2 from Monk (2003, Thms 3.29 & 3.31) and Colton & Kress (2019, Thms 6.6 & 6.9) — Laws 1, 2A, 3.
- **Exterior-incidence bare-real extinction implication** (`h_rellich : P_rad1 = 0 → P_in = 0` in `theorem1E_exterior_strict`), combining Colton & Kress (2019, Thm 6.10) with Appendix A.7's exterior extinction deduction without Maxwell fields — Law 1E.
- **Canonical multi-port macroscopic-QED Langevin/Duan–Simon models plus this paper's adjoint systems, output-variance formulas, and whitened gain bounds `h_whitened`** (`CanonicalDegenerateQED`, `CanonicalNonDegenerateEPR`; Appendices B.5–B.6, building on Gruner & Welsch 1996, Scheel & Buhmann 2008 §2.2, Ciattoni 2024, Duan et al. 2000, Simon 2000; note Eqs. (15) and (18) pseudoinverse definitions of `γ_can`, `γ_ND` are not formalized separately, while spatial realizations are bridged in `theorem2B_spatial_realization_bridge` and `theorem2C_spatial_realization_bridge`) — Laws 2B, 2C.
- **Herglotz–Nevanlinna vacuum-relative passivity** (`BroadbandSFGData.h_pass_s/c`; Bernland et al. 2011; Welters et al. 2014) — Law 3.
- **Plancherel's identity in `Δβ`** (`h_plancherel`; Rudin 1987, Thm 9.13) — Corollary 1.
- **Appendix D Steps 1–4 global waveguide dualities on uninterpreted curl fields** (`WaveguideMaxwellBranch.h_curl_duality*`, `h_div_E`, `h_div_H` on uninterpreted `curl_e_branch`, `curl_h_branch`, `dcurl_e`, `dcurl_h`, encapsulating piecewise-Lipschitz interface/corner jump cancellation, `R → ∞` boundary decay, global `H¹(ℝ²) × H(div; ℝ²)` split, and `∂_β` commuting with `∇_⊥ ×` in graph norm, building on Monk 2003, Ch. 3; modulo `h_maxwell_E`/`h_maxwell_H` and their `β`-derivatives these are algebraically equivalent to equipartition, both Poynting pairings, and the variation pairings giving dispersive Hellmann–Feynman) and **Appendix D Step (5) coupled-mode `η_norm` formula** (`theorem4C_nonlinear_overlap_ceiling` / `theorem4C_transverse_overlap_ceiling`) — Law 4.
- **Reduced-model single-mode formulas entered by definition** — Appendix B.5 single-mode OPO variance/threshold formulas (`singleModeOPOVarI/II`, `singleModeThresholdI/II`) and Appendix C.6 lossless CMT transfer function `S₂₁(i Δω)` — Laws 2B, 3.
- **Cited isotropic Law 5 functional inequalities ONLY** — isotropic sharp 3D Sobolev (`IsotropicTalentiSobolev3Holds`; Talenti 1976 Thm 1; Aubin 1976) in `theorem5A_envelope_floors` and isotropic sharp 1D Gagliardo–Nirenberg (`IsotropicSzNagyGN1Holds`; Sz.-Nagy 1941; Weinstein 1983 Thm B) in `theorem5B_envelope_floors` — Law 5 (Bochner Hölder, anisotropic/1D coordinate rescaling, 1D Agmon, walk-off gauge Hamiltonian coercivity, 1D & 3D Heisenberg–Weyl uncertainty, Manley–Rowe aggregation, component floors, and stationary PDE Nehari/Pohozaev–Virial identities are ALL proved directly in Lean!).
- **Outside Lean:** Section 8's 467 numerical benchmark tests and 24 published experimental comparisons; Table 7's external PDE regularity and Sobolev-trace derivations; the assumed intermediate derivations and reduced-model formulas of Appendices A–D listed above; and the following printed sub-parts of Theorems 1–5 and Remark 1: 1C large- and small-`𝒟` asymptotics, 1E continuum equality characterization ("iff"), Eq. (12) strict looseness, and pulsed SVEA lift, Remark 1's 3-channel max, 2A unpumped-injectivity kernel `(u, v) ≡ 0`, 2B/2C pseudoinverse definitions Eqs. (15) & (18), 2B QED derivation/optimality/threshold limits and `r ≤ 2 n_th` prose note, Law 3 Cauchy–Poisson contour inequality Eq. (25) (Shim et al. 2019), causal-Ohmic equipartition, `H_c ≡ 0` / zero-flux exclusion of nonzero 3D Maxwell attainment of Eq. (26), and CMT derivation/optimality, Law 4B two-material `α_m` formula and simultaneous tight-confinement limit (`Γ_{E,m} → 1`, `n_{eff,m} → n_{c,m}`, `ζ₁ → 0`), Law 4C total-`A_{eff,1}` variant, and Law 5 global `H¹` PDE existence/conservation along `z` & 5C `H²` regularity, `H²→C²` gap, and localized `χ_R` cutoff removal of weighted moments.

For a full module-by-module reading guide and hypothesis audit, see [`WHAT_TO_READ.md`](WHAT_TO_READ.md).

## How to Verify

Install Lean 4 (`elan` with toolchain `leanprover/lean4:v4.37.1` from `lean-toolchain`), then from this directory run:

```bash
./scripts/check.sh --test
./scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator --config comparator.json
```

Expected closing lines:
- `PASS Build, source scan and mapped declaration audit.`
- `Your solution is okay!`

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE`.

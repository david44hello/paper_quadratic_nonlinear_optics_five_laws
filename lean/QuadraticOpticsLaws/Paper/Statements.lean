-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuadraticOpticsLaws.Defs
public import QuadraticOpticsLaws.Proofs.Helpers
public import QuadraticOpticsLaws.Proofs.Law1SHG
public import QuadraticOpticsLaws.Proofs.Law2OPOQED
public import QuadraticOpticsLaws.Proofs.Law3Broadband
public import QuadraticOpticsLaws.Proofs.Law4Waveguide
public import QuadraticOpticsLaws.Proofs.Law5Bullets
public import QuadraticOpticsLaws.Proofs.Law5Analysis

/-!
# QuadraticOpticsLaws.Paper.Statements

Public theorem interface in `namespace QuadraticOpticsLaws` corresponding one-to-one
with `CLAIM_MAP.tsv` for all five main theorems (Theorems 1–5), Corollary 1, and
Remark 1 of *Five Laws Cap How Well Passive Quadratic Crystals Convert, Squeeze and
Compress Light* (Goel 2026, version 1).

All 35 public declarations (22 compared in `RegistryChallenge.lean` plus 13 companion
library declarations) compile with no open goals and no custom kernel postulates.
-/

@[expose] public section

namespace QuadraticOpticsLaws

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-! ## Theorem 1 (Law 1): Depleted-Pump 3D Maxwell-χ⁽²⁾ and QFC Conversion Ceilings -/

/-- Theorem 1 (compared): Exact 3D Manley–Rowe nonlinear power transfer identity Eq. (49).
Assuming `D : SHGMaxwellData` (positive `ω, ε₀`, measurable `Ω_NL ⊆ Ω`, passive lower
eigenvalues `h_eps1, h_eps2`, lossless permutation-symmetric `χ⁽²⁾` on `Ω_NL`, integrability
fields, and the Appendix A.2 weak `H(curl)` Poynting balances `h_poynting1`, `h_poynting2`
derived from Monk 2003, Thms 3.29 & 3.31), proves `P_{2←1} = P_{1→2}`. -/
theorem theorem1_manley_rowe (D : SHGMaxwellData) :
    shgP2from1 D.ω D.ε₀ D.Ω_NL D.chi2_fwd D.E1 D.E2 =
      shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2 :=
  law1_manley_rowe D

/-- Theorem 1(1A) (compared): Two-photon-absorption (TPA) depleted-pump SHG ceiling Eq. (7).
Assuming `D : SHGMaxwellData`, nonnegative `Λ_TPA` and `chi3_TPA ≥ 0` on `Ω_NL`, integrability
`h_int_tpa` and `h_int_prod`, passive TPA power lower bound `h_tpa_lb`, and pointwise material
figure-of-merit bound `‖χ⁽²⁾‖_SHG² ≤ (3/2) Λ_TPA χ⁽³⁾''_TPA ε''_{2,min}` on `Ω_NL` (`h_mat`),
proves `P_{1→2}² ≤ Λ_TPA P_{TPA,1} P_{abs,2}` and `P_{rad,2} ≤ etaCeiling Λ_TPA * P_in`. -/
theorem theorem1A_tpa_ceiling (D : SHGMaxwellData)
    (chi3_TPA : Space3 → ℝ) (Λ_TPA : ℝ) (hΛ : 0 ≤ Λ_TPA)
    (h_chi3_nn : ∀ r ∈ D.Ω_NL, 0 ≤ chi3_TPA r)
    (h_int_tpa : IntegrableOn (fun r => chi3_TPA r * vNormSq (D.E1 r) ^ 2) D.Ω_NL)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (chi3_TPA r) * vNormSq (D.E1 r) *
        (Real.sqrt (D.eps2_min r) * vNorm (D.E2 r))) D.Ω_NL)
    (h_tpa_lb : (3 * D.ω * D.ε₀ / 8) * ∫ r in D.Ω_NL, chi3_TPA r * vNormSq (D.E1 r) ^ 2 ≤ D.P_TPA1)
    (h_mat : ∀ r ∈ D.Ω_NL,
      chi2SHGNorm (D.chi2_fwd r) ^ 2 ≤ (3 / 2 : ℝ) * Λ_TPA * chi3_TPA r * D.eps2_min r) :
    shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2 ^ 2 ≤
        Λ_TPA * D.P_TPA1 * shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2 ∧
      D.P_rad2 ≤ etaCeiling Λ_TPA * D.P_in :=
  law1A_tpa_ceiling D chi3_TPA Λ_TPA hΛ h_chi3_nn h_int_tpa h_int_prod h_tpa_lb h_mat

/-- Theorem 1(1B) (compared): Optical-breakdown depleted-pump SHG ceiling Eq. (9).
Assuming `D : SHGMaxwellData` (including Appendix A.2 Poynting balances `h_poynting1, h_poynting2`),
nonnegative `E_bd` and `Λ_bd`, peak fundamental field bound `|E₁(r)| ≤ E_bd` on `Ω_NL` (`h_peak`),
integrability `h_int_prod`, and pointwise material bound
`‖χ⁽²⁾‖_SHG² E_bd² ≤ 2 Λ_bd ε''_{1,min} ε''_{2,min}` on `Ω_NL` (`h_mat`), proves
`P_{1→2}² ≤ Λ_bd P_{abs,1} P_{abs,2}` and `P_{rad,2} ≤ etaCeiling Λ_bd * P_in`. -/
theorem theorem1B_breakdown_ceiling (D : SHGMaxwellData)
    (E_bd Λ_bd : ℝ) (hEbd : 0 ≤ E_bd) (hΛ : 0 ≤ Λ_bd)
    (h_peak : ∀ r ∈ D.Ω_NL, vNorm (D.E1 r) ≤ E_bd)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (D.eps1_min r) * vNorm (D.E1 r) *
        (Real.sqrt (D.eps2_min r) * vNorm (D.E2 r))) D.Ω_NL)
    (h_mat : ∀ r ∈ D.Ω_NL,
      chi2SHGNorm (D.chi2_fwd r) ^ 2 * E_bd ^ 2 ≤ 2 * Λ_bd * D.eps1_min r * D.eps2_min r) :
    shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2 ^ 2 ≤
        Λ_bd * shgPabs1 D.ω D.ε₀ D.Ω D.eps1_im D.E1 * shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2 ∧
      D.P_rad2 ≤ etaCeiling Λ_bd * D.P_in :=
  law1B_breakdown_ceiling D E_bd Λ_bd hEbd hΛ h_peak h_int_prod h_mat

/-- Theorem 1(1C) (compared): Loss-weighted participation-volume Cardano ceiling Eq. (11)
and universal multiplicative inefficiency floor Eq. (12). Assuming `D : SHGMaxwellData`
(including Appendix A.2 Poynting balances), `𝒟 > 0`, `P_in > 0`, positive participation
integrals `h_mass_pos` and `h_l4_pos`, integrability `h_int_l4` and `h_int_prod`, and pointwise
material bound `h_mat` involving `shgVeff1`, proves `P_{1→2}² ≤ (𝒟 / P_in) P_{abs,1}² P_{abs,2}`,
existence and uniqueness of the Cardano root `u*(𝒟) ∈ (0, 1)`, `P_{rad,2} / P_in ≤ etaMaxCardano u* < 1`,
and `3 · 2^(-2/3) η^(2/3) 𝒟^(-1/3) ≤ 1 - η`. -/
theorem theorem1C_participation_volume_ceiling (D : SHGMaxwellData)
    (𝒟 : ℝ) (h𝒟 : 0 < 𝒟) (hPin_pos : 0 < D.P_in)
    (h_mass_pos : 0 < ∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r))
    (h_l4_pos : 0 < ∫ r in D.Ω_NL, D.eps1_min r ^ 2 * vNormSq (D.E1 r) ^ 2)
    (h_int_l4 : IntegrableOn (fun r => D.eps1_min r ^ 2 * vNormSq (D.E1 r) ^ 2) D.Ω_NL)
    (h_int_prod : IntegrableOn
      (fun r => D.eps1_min r * vNormSq (D.E1 r) *
        (Real.sqrt (D.eps2_min r) * vNorm (D.E2 r))) D.Ω_NL)
    (h_mat : ∀ r ∈ D.Ω_NL,
      chi2SHGNorm (D.chi2_fwd r) ^ 2 ≤
        (𝒟 * D.ω * D.ε₀ * shgVeff1 D.Ω_NL D.eps1_min D.E1 / D.P_in) *
          D.eps1_min r ^ 2 * D.eps2_min r) :
    shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2 ^ 2 ≤
        (𝒟 / D.P_in) * shgPabs1 D.ω D.ε₀ D.Ω D.eps1_im D.E1 ^ 2 *
          shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2 ∧
      (∃! u_star : ℝ, IsCardanoRoot 𝒟 u_star) ∧
      (∀ u_star : ℝ, IsCardanoRoot 𝒟 u_star →
        D.P_rad2 / D.P_in ≤ etaMaxCardano u_star ∧ etaMaxCardano u_star < 1) ∧
      3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (D.P_rad2 / D.P_in) ^ ((2 / 3 : ℝ)) *
          𝒟 ^ (-(1 / 3 : ℝ)) ≤ 1 - D.P_rad2 / D.P_in :=
  law1C_participation_volume_ceiling D 𝒟 h𝒟 hPin_pos h_mass_pos h_l4_pos h_int_l4
    h_int_prod h_mat

/-- Theorem 1(1D) (compared): Bilinear 3D quantum frequency conversion (SFG/DFG) photon ceiling Eq. (13).
Assuming `Q : QFCMaxwellData` (positive `ε₀, ℏ`, measurable `Ω_NL ⊆ Ω`, passive lower
eigenvalues, unseeded Appendix A.6 signal/converted photon balances `h_bal_s`, `h_bal_c`),
`Λ_QFC ≥ 0`, integrability `h_int_prod`, and pointwise coupling bound
`‖G_p(r)‖_op² ≤ Λ_QFC ε''_{s,min} ε''_{c,min}` on `Ω_NL` (`h_mat`), proves
`Φ_{rad,c} ≤ etaCeiling Λ_QFC * Φ_{in,s}`. -/
theorem theorem1D_qfc_ceiling (Q : QFCMaxwellData)
    (Λ_QFC : ℝ) (hΛ : 0 ≤ Λ_QFC)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (Q.eps_s_min r) * vNorm (Q.E_s r) *
        (Real.sqrt (Q.eps_c_min r) * vNorm (Q.E_c r))) Q.Ω_NL)
    (h_mat : ∀ r ∈ Q.Ω_NL,
      matOpNorm (Q.G_p r) ^ 2 ≤ Λ_QFC * Q.eps_s_min r * Q.eps_c_min r) :
    Q.Φ_rad_c ≤ etaCeiling Λ_QFC * Q.Φ_in_s :=
  law1D_qfc_ceiling Q Λ_QFC hΛ h_int_prod h_mat

/-- Theorem 1(1E) (compared): Exact single-mode doubly resonant cavity saturation for all four
conversion ceilings (1A, 1B, 1C, 1D). Assuming positive cavity parameters `(γ_TPA, κ_i1, κ_i2,
κ_is, κ_ic, g, a1_sq, as_sq, P_in)` and Cardano root `IsCardanoRoot (g² P_in / (κ_i1² κ_i2)) u_star`
for 1C, constructs exact critical-coupling `DoublyResonantSHGCavity` and `BilinearQFCCavity`
solutions with zero reflection attaining `etaCeiling Λ_cav` for 1A (with `C.κ_i1 = 0`),
1B (with `C.γ_TPA = 0`), and 1D, and `etaMaxCardano u_star` for 1C (with `C.γ_TPA = 0`). -/
theorem theorem1E_cavity_saturation
    {γ_TPA κ_i1 κ_i2 κ_is κ_ic g a1_sq as_sq P_in u_star : ℝ}
    (hγ : 0 < γ_TPA) (hκ1 : 0 < κ_i1) (hκ2 : 0 < κ_i2)
    (hκs : 0 < κ_is) (hκc : 0 < κ_ic) (hg : 0 < g)
    (ha1 : 0 < a1_sq) (has : 0 < as_sq) (hPin : 0 < P_in)
    (hroot : IsCardanoRoot (g ^ 2 * P_in / (κ_i1 ^ 2 * κ_i2)) u_star) :
    (let Λ_cav := 2 * g ^ 2 / (γ_TPA * κ_i2)
     let κ_e2 := κ_i2 * Real.sqrt (1 + Λ_cav)
     let κ_e1 := γ_TPA * a1_sq + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)
     ∃ C : DoublyResonantSHGCavity,
       C.κ_i1 = 0 ∧ C.κ_i2 = κ_i2 ∧ C.κ_e2 = κ_e2 ∧ C.κ_e1 = κ_e1 ∧
       C.γ_TPA = γ_TPA ∧ C.g = g ∧ Complex.normSq C.a1 = a1_sq ∧
       Complex.normSq ((Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 - C.s_in) = 0 ∧
       4 * C.κ_e2 * Complex.normSq C.a2 = etaCeiling Λ_cav * Complex.normSq C.s_in) ∧
    (let Λ_cav := 2 * g ^ 2 * a1_sq / (κ_i1 * κ_i2)
     let κ_e2 := κ_i2 * Real.sqrt (1 + Λ_cav)
     let κ_e1 := κ_i1 + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)
     ∃ C : DoublyResonantSHGCavity,
       C.κ_i1 = κ_i1 ∧ C.κ_i2 = κ_i2 ∧ C.κ_e2 = κ_e2 ∧ C.κ_e1 = κ_e1 ∧
       C.γ_TPA = 0 ∧ C.g = g ∧ Complex.normSq C.a1 = a1_sq ∧
       Complex.normSq C.s_in = 2 * κ_i1 * Real.sqrt (1 + Λ_cav) * a1_sq ∧
       Complex.normSq ((Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 - C.s_in) = 0 ∧
       4 * C.κ_e2 * Complex.normSq C.a2 = etaCeiling Λ_cav * Complex.normSq C.s_in) ∧
    (let κ_e2 := κ_i2 * ((2 - u_star) / u_star)
     let a1_sq_c := u_star * P_in / (2 * κ_i1)
     let κ_e1 := κ_i1 + 2 * g ^ 2 * a1_sq_c / (κ_i2 + κ_e2)
     ∃ C : DoublyResonantSHGCavity,
       C.κ_i1 = κ_i1 ∧ C.κ_i2 = κ_i2 ∧ C.κ_e2 = κ_e2 ∧ C.κ_e1 = κ_e1 ∧
       C.γ_TPA = 0 ∧ C.g = g ∧ Complex.normSq C.s_in = P_in ∧
       Complex.normSq ((Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 - C.s_in) = 0 ∧
       4 * C.κ_e2 * Complex.normSq C.a2 = etaMaxCardano u_star * P_in) ∧
    (let Λ_cav := g ^ 2 / (κ_is * κ_ic)
     let κ_ec := κ_ic * Real.sqrt (1 + Λ_cav)
     let κ_es := κ_is + g ^ 2 / (κ_ic + κ_ec)
     ∃ C : BilinearQFCCavity,
       C.κ_is = κ_is ∧ C.κ_ic = κ_ic ∧ C.κ_ec = κ_ec ∧ C.κ_es = κ_es ∧ C.g = g ∧
       Complex.normSq ((Real.sqrt (2 * C.κ_es) : ℂ) * C.a_s - C.s_in) = 0 ∧
       2 * C.κ_ec * Complex.normSq C.a_c = etaCeiling Λ_cav * Complex.normSq C.s_in) :=
  ⟨law1E_cavity_saturation_1A hγ hκ2 hg ha1,
   law1E_cavity_saturation_1B hκ1 hκ2 hg ha1,
   law1E_cavity_saturation_1C hκ1 hκ2 hg hPin hroot,
   law1E_cavity_saturation_1D hκs hκc hg has⟩

/-- Theorem 1(1E) (compared): Exterior-incidence strictness obstruction for both quadratic
balances (1A, 1B, 1D) and Cardano balances (1C). Assuming `Λ > 0`, `D > 0`, `IsCardanoRoot D u_star`,
`P_in > 0`, nonnegative powers `P_rad1, P_rad2, P_loss1, P_abs2`, exact power balances `hbal1, hbal2`,
and the bare-real exterior extinction implication `h_rellich : P_rad1 = 0 → P_in = 0` (capturing
Colton–Kress 2019 Thm 6.10 combined with Appendix A.7's exterior extinction deduction without
Maxwell fields), proves strict inequality `P_rad2 < etaCeiling Λ * P_in` under the quadratic
Cauchy–Schwarz bound and `P_rad2 < etaMaxCardano u_star * P_in` under the Cardano bound. -/
theorem theorem1E_exterior_strict
    {Λ D u_star P_in P_rad1 P_rad2 P_1to2 P_loss1 P_abs2 : ℝ}
    (hΛ : 0 < Λ) (hD : 0 < D) (hu : IsCardanoRoot D u_star)
    (hPin : 0 < P_in) (hPr1 : 0 ≤ P_rad1) (hPr2 : 0 ≤ P_rad2)
    (hPl1 : 0 ≤ P_loss1) (hPa2 : 0 ≤ P_abs2)
    (hbal1 : P_in = P_rad1 + P_loss1 + P_1to2)
    (hbal2 : P_rad2 + P_abs2 = P_1to2)
    (h_rellich : P_rad1 = 0 → P_in = 0) :
    (P_1to2 ^ 2 ≤ Λ * P_loss1 * P_abs2 → P_rad2 < etaCeiling Λ * P_in) ∧
    (P_1to2 ^ 2 * P_in ≤ D * P_loss1 ^ 2 * P_abs2 → P_rad2 < etaMaxCardano u_star * P_in) :=
  ⟨fun hcs => law1E_exterior_strict_quadratic hΛ hPin hPr1 hPr2 hPl1 hPa2 hbal1 hbal2 hcs h_rellich,
   fun hcs => law1E_exterior_strict_1C hD hu hPin hPr1 hPr2 hPl1 hPa2 hbal1 hbal2 hcs h_rellich⟩

/-- Theorem 1(1C) (library): Existence and uniqueness of the Cardano root `u*(D) ∈ (0, 1)`
of `D u³ + 2 u - 2 = 0` for all `D > 0`. -/
theorem theorem1_cardano_unique {D : ℝ} (hD : 0 < D) : ∃! u : ℝ, IsCardanoRoot D u :=
  law1C_cardano_unique hD

/-- Remark 1 (library): Multi-constraint inverse-sum tightening when TPA (`Λ_TPA > 0`) and
linear breakdown loss (`Λ_bd > 0`) act simultaneously with `a_T + a_L ≤ 1 - x` and `0 ≤ x - y`. -/
theorem theorem1_multi_constraint_tightening {Λ_TPA Λ_bd x y a_T a_L : ℝ}
    (hLT : 0 < Λ_TPA) (hLB : 0 < Λ_bd)
    (haT : 0 ≤ a_T) (haL : 0 ≤ a_L) (hsum : a_T + a_L ≤ 1 - x)
    (hxy : 0 ≤ x - y)
    (h1 : x ^ 2 ≤ Λ_TPA * a_T * (x - y))
    (h2 : x ^ 2 ≤ Λ_bd * a_L * (x - y)) :
    x ^ 2 ≤ (Λ_TPA⁻¹ + Λ_bd⁻¹)⁻¹ * (1 - x) * (x - y) :=
  law1_multi_constraint_tightening hLT hLB haT haL hsum hxy h1 h2

/-! ## Theorem 2 (Law 2): OPO Threshold, Squeezing Floors & Non-Degenerate EPR Floors -/

/-- Theorem 2(2A) (compared): 3D reciprocal degenerate OPO threshold and isotropic Takagi ratio Eq. (14).
Assuming `O : DegenerateOPOContinuum` (positive `k0`, measurable `Ω_NL ⊆ Ω`, real symmetric PSD
`ε''` on `Ω`, symmetric `G_p` on `Ω_NL`, integrability fields, and Appendix B.3 homogeneous
reactive-elimination balance `h_homog_balance`), `γ_max ≥ 0`, integrability `h_int_prod`, and
the single-vector Eq. (14) pointwise Takagi bound `h_local`
(`‖uᵀ G_p(r) u‖ ≤ γ_max Re(u† ε''(r) u)` on `Ω_NL`, from which the two-vector anisotropic
whitened bilinear bound is proved directly), proves `|P_param| ≤ γ_max P_abs`,
`γ_max < 1 → P_rad = 0 ∧ P_abs = 0`, `0 < P_rad + P_abs → 1 ≤ γ_max`, `0 < P_rad → 1 < γ_max`,
and for every symmetric `3 × 3` matrix `G_p` and positive scalar `ε_scalar > 0` the isotropic
Autonne–Takagi identity `matTakagiRadius G_p / ε_scalar = matOpNorm G_p / ε_scalar`. -/
theorem theorem2A_opo_threshold (O : DegenerateOPOContinuum)
    (γ_max : ℝ) (hγ : 0 ≤ γ_max)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (matQuadForm (O.eps_im r) (O.u r)).re *
        Real.sqrt (matQuadForm (O.eps_im r) (O.v r)).re) O.Ω_NL)
    (h_local : ∀ r ∈ O.Ω_NL, ∀ u : Vec3,
      ‖matSymQuad (O.G_p r) u‖ ≤ γ_max * (matQuadForm (O.eps_im r) u).re) :
    (let P_abs := O.k0 ^ 2 * ∫ r in O.Ω,
       ((matQuadForm (O.eps_im r) (O.u r)).re + (matQuadForm (O.eps_im r) (O.v r)).re)
     let P_param := 2 * O.k0 ^ 2 * (∫ r in O.Ω_NL, matBilinForm (O.G_p r) (O.u r) (O.v r)).im
     |P_param| ≤ γ_max * P_abs ∧
       (γ_max < 1 → O.P_rad = 0 ∧ P_abs = 0) ∧
       (0 < O.P_rad + P_abs → 1 ≤ γ_max) ∧
       (0 < O.P_rad → 1 < γ_max)) ∧
    (∀ (G_p : Matrix (Fin 3) (Fin 3) ℂ) (_ : G_pᵀ = G_p) (ε_scalar : ℝ) (_ : 0 < ε_scalar),
      matTakagiRadius G_p / ε_scalar = matOpNorm G_p / ε_scalar) :=
  ⟨law2A_opo_threshold O γ_max hγ h_int_prod h_local,
   fun G_p hG _ hε => law2A_isotropic_takagi_ratio G_p hG hε⟩

/-- Theorem 2(2B) (compared): Canonical multi-port degenerate macroscopic-QED squeezing floors
Eqs. (16)–(17) and thermal extinction threshold. Assuming `S : CanonicalDegenerateQED N M`
(Hermitian `H0`, PSD Hermitian `B_abs`, symmetric `G`, global range `h_range`, whitened bound
`h_whitened` with `γ_can ≥ 0`, unit-norm ports `hq_unit`, and Appendix B.5 adjoint equations
`h_adj1, h_adj2` and output variance model `degQEDVariance`) and thermal occupation `n_th ≥ 0`,
proves Case I and Case II variance floors and the necessary squeezing condition `2 n_th < γ_can`
in both cases. -/
theorem theorem2B_squeezing_floors {N M : ℕ} (S : CanonicalDegenerateQED N M)
    {n_th : ℝ} (hnth : 0 ≤ n_th) :
    degQEDVariance S 1 (2 * n_th + 1) ≥
        (if S.γ_can ≤ 2 * n_th then 1 else (2 * n_th + 1) / (1 + S.γ_can)) ∧
      degQEDVariance S (2 * n_th + 1) (2 * n_th + 1) ≥ (2 * n_th + 1) / (1 + S.γ_can) ∧
      (degQEDVariance S 1 (2 * n_th + 1) < 1 → 2 * n_th < S.γ_can) ∧
      (degQEDVariance S (2 * n_th + 1) (2 * n_th + 1) < 1 → 2 * n_th < S.γ_can) :=
  law2B_squeezing_floors S hnth

/-- Theorem 2(2B) (compared): Single-mode resonant degenerate OPO optimal out-coupling
`κ_e* = κ_i + g`, attainment of `(2 n_th + 1) / (1 + r)` in Cases I and II, exact sign identity
for Case I for all `κ_e ≥ 0`, and exact threshold comparison margins for `r = g / κ_i > 1`.
Assumes `κ_i > 0`, `g ≥ 0`, `n_th ≥ 0`. -/
theorem theorem2B_single_mode_opo_optima {κ_i g n_th : ℝ}
    (hκ : 0 < κ_i) (hg : 0 ≤ g) (hnth : 0 ≤ n_th) :
    let r := g / κ_i
    let κ_e_opt := κ_i + g
    (κ_e_opt + κ_i - g = 2 * κ_i) ∧
    (singleModeOPOVarI κ_e_opt κ_i g n_th = (2 * n_th + 1) / (1 + r)) ∧
    (singleModeOPOVarII κ_e_opt κ_i g n_th = (2 * n_th + 1) / (1 + r)) ∧
    (∀ κ_e : ℝ, 0 ≤ κ_e →
      singleModeOPOVarI κ_e κ_i g n_th =
        1 + 4 * κ_e * (2 * n_th * κ_i - g) / (κ_e + κ_i + g) ^ 2) ∧
    (1 < r →
      singleModeThresholdI r n_th - (2 * n_th + 1) / (1 + r) = (r - 2 * n_th) / (r ^ 2 * (1 + r)) ∧
      singleModeThresholdII r n_th - (2 * n_th + 1) / (1 + r) = (2 * n_th + 1) / (r * (1 + r))) :=
  law2B_single_mode_opo_optima hκ hg hnth

/-- Theorem 2(2C) (compared): Non-degenerate two-frequency Duan–Simon EPR entanglement floors
Eqs. (21)–(22) and equal-temperature reduction. Assuming `S : CanonicalNonDegenerateEPR Ns Ms Ni Mi`
(Hermitian `H0_s, H0_i`, PSD Hermitian `B_abs_s, B_abs_i`, range inclusions `h_range_s, h_range_i`,
whitened bound `h_whitened` with `γ_ND ≥ 0`, port weights `hqs, hqi`, and Appendix B.6 adjoint
equations `h_adj_s, h_adj_i` and output variances `ndEPRVarCaseI, ndEPRVarCaseII`) and thermal
variances `v_s ≥ 1, v_i ≥ 1`, proves equal-weight Case II (`φ = π/4`), arbitrary-weight Case I
(`min 1 (eprFloorF γ_ND v_s v_i)`), arbitrary-weight Case II (`eprFloorF γ_ND v_s v_i`), and
`eprFloorF γ v v = v / (1 + γ)` for all `γ ≥ 0, v > 0`. -/
theorem theorem2C_epr_floors {Ns Ms Ni Mi : ℕ}
    (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi)
    {v_s v_i : ℝ} (hvs : 1 ≤ v_s) (hvi : 1 ≤ v_i) :
    (S.φ = Real.pi / 4 →
      (v_s + v_i) / (2 * (1 + S.γ_ND)) ≤ ndEPRVarCaseII S v_s v_i) ∧
    min 1 (eprFloorF S.γ_ND v_s v_i) ≤ ndEPRVarCaseI S v_s v_i ∧
    eprFloorF S.γ_ND v_s v_i ≤ ndEPRVarCaseII S v_s v_i ∧
    (∀ {γ v : ℝ}, 0 ≤ γ → 0 < v → eprFloorF γ v v = v / (1 + γ)) :=
  let h := law2C_epr_floors S hvs hvi
  ⟨h.1, h.2.1, h.2.2, fun hγ hv => eprFloorF_eq_temp hγ hv⟩

/-- Theorem 2 (library): Direct proof of the complex-symmetric Autonne–Takagi numerical radius
equality `matTakagiRadius G = matOpNorm G` from Mathlib's Hermitian spectral theorem. -/
theorem theorem2_takagi_numerical_radius {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (hG : Gᵀ = G) :
    matTakagiRadius G = matOpNorm G :=
  matTakagiRadius_eq_matOpNorm G hG

/-- Theorem 2(2B) (library): Exact degenerate Bogoliubov–Maxwell adjoint conservation balance
`P_refl + P_abs = 1 - 2 Im(u† G v)`. -/
theorem theorem2B_adjoint_balance {N M : ℕ} (S : CanonicalDegenerateQED N M) :
    degQEDPrefl S + degQEDPabs S = 1 - 2 * (matBilinForm S.G S.u S.v).im :=
  law2B_adjoint_balance S

/-- Theorem 2(2B) (library): Spatial-realization bridge `γ_can ≤ γ_max` and global range
inclusion `ker(B_abs) ⊆ ker(Gᴴ)` for degenerate passive multi-port realizations, starting
from the single-vector Eq. (14) local Takagi bound `‖uᵀ G_p(r) u‖ ≤ γ_max Re(u† ε''(r) u)`. -/
theorem theorem2B_spatial_realization_bridge {N : ℕ}
    (Ω_NL : Set Space3) (hΩ : MeasurableSet Ω_NL)
    (eps_im G_p : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (h_eps_real : ∀ r ∈ Ω_NL, ∀ u : Vec3, 0 ≤ (matQuadForm (eps_im r) u).re)
    (h_Gp_symm : ∀ r ∈ Ω_NL, (G_p r)ᵀ = G_p r)
    (B_abs G : Matrix (Fin N) (Fin N) ℂ)
    (T : (Fin N → ℂ) → Space3 → Vec3)
    (γ_max : ℝ) (hγ : 0 ≤ γ_max)
    (h_G_rep : ∀ x y : Fin N → ℂ,
      matBilinForm G x y = ∫ r in Ω_NL, matBilinForm (G_p r) (T x r) (vecConj (T (vecConj y) r)))
    (h_B_lb : ∀ x : Fin N → ℂ,
      ∫ r in Ω_NL, (matQuadForm (eps_im r) (T x r)).re ≤ (matQuadForm B_abs x).re)
    (h_int_quad : ∀ x : Fin N → ℂ, IntegrableOn (fun r => (matQuadForm (eps_im r) (T x r)).re) Ω_NL)
    (h_int_G : ∀ x y : Fin N → ℂ,
      IntegrableOn (fun r => matBilinForm (G_p r) (T x r) (vecConj (T (vecConj y) r))) Ω_NL)
    (h_int_prod : ∀ x y : Fin N → ℂ,
      IntegrableOn (fun r =>
        Real.sqrt (matQuadForm (eps_im r) (T x r)).re *
        Real.sqrt (matQuadForm (eps_im r) (vecConj (T (vecConj y) r))).re) Ω_NL)
    (h_eps_conj : ∀ r ∈ Ω_NL, ∀ u : Vec3,
      (matQuadForm (eps_im r) (vecConj u)).re = (matQuadForm (eps_im r) u).re)
    (h_local : ∀ r ∈ Ω_NL, ∀ u : Vec3,
      ‖matSymQuad (G_p r) u‖ ≤ γ_max * (matQuadForm (eps_im r) u).re) :
    (∀ x y : Fin N → ℂ,
      ‖matBilinForm G x y‖ ≤ γ_max *
        Real.sqrt (matQuadForm B_abs x).re * Real.sqrt (matQuadForm (matConj B_abs) y).re) ∧
    (∀ x : Fin N → ℂ, B_abs.mulVec x = 0 → Gᴴ.mulVec x = 0) :=
  law2B_spatial_realization_bridge Ω_NL hΩ eps_im G_p h_eps_real h_Gp_symm B_abs G T γ_max hγ
    h_G_rep h_B_lb h_int_quad h_int_G h_int_prod h_eps_conj h_local

/-- Theorem 2(2C) (library): Exact non-degenerate signal and idler adjoint conservation balances. -/
theorem theorem2C_adjoint_balances {Ns Ms Ni Mi : ℕ}
    (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) :
    let P_param := 4 * (matBilinForm S.G_si S.u_s S.v_i).im
    ndEPR_Rs S + ndEPR_As S = Real.cos S.φ ^ 2 - P_param / 2 ∧
    ndEPR_Ri S + ndEPR_Ai S = Real.sin S.φ ^ 2 - P_param / 2 :=
  law2C_adjoint_balances S

/-- Theorem 2(2C) (library): Compatible spatial-realization bridge for non-degenerate
two-frequency OPOs (Appendix B.6): derives the global whitened gain bound `γ_ND ≤ γ_mat_ND`
and both range inclusions `ker(B_abs_s) ⊆ ker(G_siᴴ)` and `ker(B_abs_i) ⊆ ker(G_siᵀᴴ)`
via 3D Bochner integral Cauchy–Schwarz from the undivided local bound
`‖G_p(r)‖_op ≤ γ_mat_ND √(ε''_{s,min}(r) ε''_{i,min}(r))`. -/
theorem theorem2C_spatial_realization_bridge {Ns Ni : ℕ}
    (Ω_NL : Set Space3) (hΩ : MeasurableSet Ω_NL)
    (eps_im_s eps_im_i G_p : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (eps_s_min eps_i_min : Space3 → ℝ)
    (h_eps_s : HasLowerAbsEigenvalue Ω_NL eps_im_s eps_s_min)
    (h_eps_i : HasLowerAbsEigenvalue Ω_NL eps_im_i eps_i_min)
    (h_eps_i_conj : ∀ r ∈ Ω_NL, ∀ u : Vec3,
      (matQuadForm (eps_im_i r) (vecConj u)).re = (matQuadForm (eps_im_i r) u).re)
    (B_abs_s : Matrix (Fin Ns) (Fin Ns) ℂ) (B_abs_i : Matrix (Fin Ni) (Fin Ni) ℂ)
    (G_si : Matrix (Fin Ns) (Fin Ni) ℂ)
    (T_s : (Fin Ns → ℂ) → Space3 → Vec3) (T_i : (Fin Ni → ℂ) → Space3 → Vec3)
    (γ_mat_ND : ℝ) (hγ : 0 ≤ γ_mat_ND)
    (h_G_rep : ∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ,
      matBilinForm G_si x y =
        ∫ r in Ω_NL, matBilinForm (G_p r) (T_s x r) (vecConj (T_i (vecConj y) r)))
    (h_Bs_lb : ∀ x : Fin Ns → ℂ,
      ∫ r in Ω_NL, (matQuadForm (eps_im_s r) (T_s x r)).re ≤ (matQuadForm B_abs_s x).re)
    (h_Bi_lb : ∀ y : Fin Ni → ℂ,
      ∫ r in Ω_NL, (matQuadForm (eps_im_i r) (T_i y r)).re ≤ (matQuadForm B_abs_i y).re)
    (h_int_quad_s : ∀ x : Fin Ns → ℂ,
      IntegrableOn (fun r => (matQuadForm (eps_im_s r) (T_s x r)).re) Ω_NL)
    (h_int_quad_i : ∀ y : Fin Ni → ℂ,
      IntegrableOn (fun r => (matQuadForm (eps_im_i r) (T_i y r)).re) Ω_NL)
    (h_int_G : ∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ,
      IntegrableOn (fun r => matBilinForm (G_p r) (T_s x r) (vecConj (T_i (vecConj y) r))) Ω_NL)
    (h_int_prod : ∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ,
      IntegrableOn (fun r =>
        Real.sqrt (matQuadForm (eps_im_s r) (T_s x r)).re *
        Real.sqrt (matQuadForm (eps_im_i r) (vecConj (T_i (vecConj y) r))).re) Ω_NL)
    (h_local_ND : ∀ r ∈ Ω_NL,
      matOpNorm (G_p r) ≤ γ_mat_ND * Real.sqrt (eps_s_min r * eps_i_min r)) :
    (∀ x : Fin Ns → ℂ, B_abs_s.mulVec x = 0 → G_siᴴ.mulVec x = 0) ∧
    (∀ y : Fin Ni → ℂ, B_abs_i.mulVec y = 0 → (G_siᵀ)ᴴ.mulVec y = 0) ∧
    (∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ,
      ‖matBilinForm G_si x y‖ ≤ γ_mat_ND *
        Real.sqrt (matQuadForm B_abs_s x).re * Real.sqrt (matQuadForm (matConj B_abs_i) y).re) :=
  law2C_spatial_realization_bridge Ω_NL hΩ eps_im_s eps_im_i G_p eps_s_min eps_i_min
    h_eps_s h_eps_i h_eps_i_conj B_abs_s B_abs_i G_si T_s T_i γ_mat_ND hγ
    h_G_rep h_Bs_lb h_Bi_lb h_int_quad_s h_int_quad_i h_int_G h_int_prod h_local_ND

/-! ## Theorem 3 (Law 3) & Corollary 1: Causal Broadband SFG/QFC and Lossy QPM Area Bound -/

/-- Theorem 3 (compared): Causal complex-frequency broadband SFG/QFC ceilings Eqs. (26)–(27)
and narrowband limit (`a = b = 0`). Assuming `B : BroadbandSFGData` (positive `ω_s, ω_c, Δω,
ε₀, μ₀, ℏ`, measurable `Ω_NL ⊆ Ω_dev`, Herglotz–Nevanlinna vacuum-relative passivity
`h_pass_s, h_pass_c`, integrability fields, and Appendix C.2 complex-frequency balances
`h_bal_s, h_bal_c`), `Λ_BW ≥ 0`, sub-threshold coupling `deltaBW Λ_BW (Δω/ω_c) (Δω/ω_s) < 1`,
integrability `h_int_prod`, and pointwise coupling bound `h_mat`, proves
`B.η_c ≤ etaBWSharp ≤ etaBWClosed < 1` at the complex frequency (`B.η_c = |S₂₁(i Δω)|²`;
the `H^∞(ℂ_+)` Cauchy–Poisson contour inequality Eq. (25) is outside Lean) and the narrowband
limit `etaBWSharp Λ_BW 0 0 = etaBWClosed Λ_BW 0 0 = etaCeiling Λ_BW`. -/
theorem theorem3_broadband_ceilings (B : BroadbandSFGData)
    (Λ_BW : ℝ) (hΛ : 0 ≤ Λ_BW)
    (hδ : deltaBW Λ_BW (B.Δω / B.ω_c) (B.Δω / B.ω_s) < 1)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (B.eps_eff_s_min r) * vNorm (B.E_s r) *
        (Real.sqrt (B.eps_eff_c_min r) * vNorm (B.E_c r))) B.Ω_NL)
    (h_mat : ∀ r ∈ B.Ω_NL,
      matOpNorm (B.G_p r) ^ 2 ≤ Λ_BW * B.eps_eff_s_min r * B.eps_eff_c_min r) :
    let a := B.Δω / B.ω_c
    let b := B.Δω / B.ω_s
    B.η_c ≤ etaBWSharp Λ_BW a b ∧
      etaBWSharp Λ_BW a b ≤ etaBWClosed Λ_BW a b ∧
      etaBWClosed Λ_BW a b < 1 ∧
      (etaBWSharp Λ_BW 0 0 = etaCeiling Λ_BW ∧ etaBWClosed Λ_BW 0 0 = etaCeiling Λ_BW) :=
  let h := law3_broadband_ceilings B Λ_BW hΛ hδ h_int_prod h_mat
  ⟨h.1, h.2.1, h.2.2, law3_narrowband_limit hΛ⟩

/-- Theorem 3 (compared): Exact algebraic sharpness witness for `etaBWSharp Λ a b` and lossless
single-mode coupled-mode (CMT) attainment at optimal port coupling `κ_es = κ_ec = √(Δω² + |g|²)`.
Assuming `Λ > 0`, `a > 0`, `b > 0`, `deltaBW Λ a b < 1`, `Δω > 0`, and `g : ℂ`, proves
existence of `(φ_s, φ_c, I, R)` saturating the complex-frequency balance equations at
`η = etaBWSharp Λ a b ≤ etaBWClosed Λ a b < 1`, and proves `|S₂₁(i Δω)|² = etaCeiling (|g|² / Δω²)`. -/
theorem theorem3_sharpness_and_cmt {Λ a b Δω : ℝ}
    (hΛ : 0 < Λ) (ha : 0 < a) (hb : 0 < b) (hδ : deltaBW Λ a b < 1)
    (hΔ : 0 < Δω) (g : ℂ) :
    (let η := etaBWSharp Λ a b
     ∃ φ_s φ_c I R : ℝ,
       0 < φ_s ∧ 0 < φ_c ∧
       η + φ_c = I + a * R ∧
       1 - φ_s = I - b * R ∧
       I ^ 2 + R ^ 2 = Λ * φ_s * φ_c ∧
       0 < η ∧ η ≤ etaBWClosed Λ a b ∧ etaBWClosed Λ a b < 1) ∧
    (let g2 := Complex.normSq g
     let κ := Real.sqrt (Δω ^ 2 + g2)
     let S21 : ℂ := (-2 * Complex.I * g * (κ : ℂ)) / ((((κ + Δω) ^ 2 + g2 : ℝ) : ℂ))
     Complex.normSq S21 = etaCeiling (g2 / Δω ^ 2)) :=
  ⟨law3_algebraic_sharpness_witness hΛ ha hb hδ, law3_cmt_modal_attainment hΔ g⟩

/-- Theorem 3 (library): Exact algebraic decomposition `epsEff ω_m Δω eps = eps'' + (Δω/ω_m) eps'`
for `ω_m ≠ 0`. -/
theorem theorem3_epsEff_decomp {ω_m Δω : ℝ} (hω : ω_m ≠ 0) (eps : Matrix (Fin 3) (Fin 3) ℂ) :
    let eps_re : Matrix (Fin 3) (Fin 3) ℂ := ((1 / 2 : ℝ) : ℂ) • (eps + epsᴴ)
    let eps_im : Matrix (Fin 3) (Fin 3) ℂ := ((1 : ℂ) / (2 * Complex.I)) • (eps - epsᴴ)
    epsEff ω_m Δω eps = eps_im + ((Δω / ω_m : ℝ) : ℂ) • eps_re :=
  law3_epsEff_decomp hω eps

/-- Theorem 3 (library): Magnetic-energy exclusion (`∫_{Ω_dev} |H_c|² = 0`) whenever the
converted-band effective loss hits its electric lower bound with `Δω > 0, μ₀ > 0`. -/
theorem theorem3_magnetic_exclusion (B : BroadbandSFGData)
    (h_eq :
      (B.Δω * B.μ₀ / (2 * B.ℏ * B.ω_c)) * (∫ r in B.Ω_dev, vNormSq (B.H_c r)) +
        (B.ε₀ / (2 * B.ℏ)) * (∫ r in B.Ω_dev, (matQuadForm (epsEff B.ω_c B.Δω (B.eps_c r)) (B.E_c r)).re) +
        B.φ_wall_c =
      (B.ε₀ / (2 * B.ℏ)) * ∫ r in B.Ω_NL, B.eps_eff_c_min r * vNormSq (B.E_c r)) :
    ∫ r in B.Ω_dev, vNormSq (B.H_c r) = 0 :=
  law3_magnetic_exclusion B h_eq

/-- Corollary 1 (compared): 3D lossy-waveguide QPM area bound and exact effective-length integral.
Assuming `η0 ≥ 0`, `L > 0`, bounded poling modulation `|f(z)| ≤ 1` on `[0, L]` (`hf_le`),
integrability `hf_int`, and Plancherel's identity in `Δβ` (`h_plancherel`, Rudin 1987 Thm 9.13),
proves `∫_0^L exp(-2 α₁ z - α₂(L-z)) dz = qpmLeffFwd α₁ α₂ L` (both `2α₁ = α₂` and `2α₁ ≠ α₂`),
`∫ η_norm(Δβ) d(Δβ) ≤ 2π η0 L_eff^fwd / L²`, and exact lossless uniform equality `2π η0 / L`. -/
theorem corollary1_lossy_qpm_area_bound {η0 α1 α2 L : ℝ} (hη0 : 0 ≤ η0) (hL : 0 < L)
    (f : ℝ → ℂ) (hf_le : ∀ z ∈ Set.Icc (0 : ℝ) L, ‖f z‖ ≤ 1)
    (hf_int : IntegrableOn
      (fun z => ‖f z‖ ^ 2 * Real.exp (-2 * α1 * z - α2 * (L - z))) (Set.Icc (0 : ℝ) L))
    (h_plancherel :
      ∫ Δβ : ℝ, ‖∫ z in Set.Icc (0 : ℝ) L,
        f z * Complex.exp ((-(α1 * z + (1 / 2 : ℝ) * α2 * (L - z)) : ℝ) +
          Complex.I * ((Δβ * z : ℝ) : ℂ))‖ ^ 2 =
      2 * Real.pi * ∫ z in Set.Icc (0 : ℝ) L,
        ‖f z‖ ^ 2 * Real.exp (-2 * α1 * z - α2 * (L - z))) :
    (∫ z in Set.Icc (0 : ℝ) L, Real.exp (-2 * α1 * z - α2 * (L - z)) = qpmLeffFwd α1 α2 L) ∧
    (∫ Δβ : ℝ, qpmEtaNorm η0 α1 α2 L f Δβ) ≤
      2 * Real.pi * η0 * qpmLeffFwd α1 α2 L / L ^ 2 ∧
    ((α1 = 0 ∧ α2 = 0 ∧ ∀ z ∈ Set.Icc (0 : ℝ) L, ‖f z‖ = 1) →
      (∫ Δβ : ℝ, qpmEtaNorm η0 α1 α2 L f Δβ) = 2 * Real.pi * η0 / L) :=
  let h := cor1_lossy_qpm_area_bound hη0 hL f hf_le hf_int h_plancherel
  ⟨cor1_qpmLeffFwd_eq_integral hL, h.1, h.2⟩

/-! ## Theorem 4 (Law 4): Exact 3D Vector Waveguide Dispersion, GVM Floor & Overlap Ceiling -/

/-- Theorem 4(4A) (compared): Exact 3D vector waveguide equipartition, longitudinal-fraction,
Poynting, group-velocity (`v_g = dω/dβ`), and `n_g / n_eff` identities Eqs. (32)–(34).
Assuming `B : WaveguideMaxwellBranch K` (a differentiable guided-mode branch solving the
multi-region 3D vector waveguide Maxwell equations `h_maxwell_E`, `h_maxwell_H` with
`HasDerivAt ω_fn v_g β`, `HasDerivAt (n_reg_fn l) (n_reg_deriv l) ω`, positive indices and
group indices, measurable disjoint region cover `Ω_reg`, integrability fields, `h_E_pos`,
uninterpreted curl fields `curl_e_branch`, `curl_h_branch`, `dcurl_e`, `dcurl_h`, and five
assumed global integration-by-parts dualities `h_curl_duality*`, `h_div_E`, `h_div_H`
encapsulating Appendix D Steps 1–4—building on Monk 2003, Ch. 3, and algebraically equivalent
modulo `h_maxwell_E`/`h_maxwell_H` and their `β`-derivatives to equipartition, both Poynting
pairings, and the variation pairings giving dispersive Hellmann–Feynman), derives
electric–magnetic equipartition `∫ μ₀ |h|² = ℰ`, both transverse–longitudinal Poynting
pairings, the undivided dispersive Hellmann–Feynman identity `4 P_z = v_g (2 ℰ α)` by
differentiating `h_maxwell_E`/`h_maxwell_H` at `β`, and all Theorem 4(4A) conclusions
(`ζ ∈ [0, 1]`, `α > 0`, `2 P_z = (c/n_eff)(1 - 2ζ) ℰ`, `v_g = c(1 - 2ζ)/(n_eff α)`,
forward/ZGV/backward trichotomy around `ζ = 1/2`, and `n_g / n_eff = α / (1 - 2ζ)` for
`ζ ≠ 1/2`). -/
theorem theorem4A_waveguide_identities {K : ℕ} (B : WaveguideMaxwellBranch K) :
    (∫ r : Space2, B.μ₀ * vNormSq (B.h_branch B.β r)) = wgbElectricEnergy B ∧
    0 ≤ wgbZetaLong B ∧ wgbZetaLong B ≤ 1 ∧
      0 < wgbAlphaDisp B ∧
      2 * wgbPoyntingPower B =
        (B.c_light / wgbNeff B) * (1 - 2 * wgbZetaLong B) * wgbElectricEnergy B ∧
      B.v_g = B.c_light * (1 - 2 * wgbZetaLong B) / (wgbNeff B * wgbAlphaDisp B) ∧
      (wgbZetaLong B < 1 / 2 ↔ 0 < wgbPoyntingPower B ∧ 0 < B.v_g) ∧
      (wgbZetaLong B = 1 / 2 ↔ wgbPoyntingPower B = 0 ∧ B.v_g = 0) ∧
      (1 / 2 < wgbZetaLong B ↔ wgbPoyntingPower B < 0 ∧ B.v_g < 0) ∧
      (wgbZetaLong B ≠ 1 / 2 →
        (B.c_light / B.v_g) / wgbNeff B = wgbAlphaDisp B / (1 - 2 * wgbZetaLong B)) :=
  law4A_waveguide_branch_identities B

/-- Theorem 4(4B) (compared): Exact GVM-cancellation identity Eq. (35) and necessary fundamental
longitudinal-field floor (inline prose after Eq. (35)). Assuming positive `neff1, neff2, α1, α2`,
forward-mode fractions `ζ1, ζ2 ∈ [0, 1/2)`, and group-velocity matching `h_gvm`, proves
`(1 - 2 ζ2) / (1 - 2 ζ1) = (neff2 α2) / (neff1 α1)` and `1 - (neff1 α1)/(neff2 α2) ≤ 2 ζ1`. -/
theorem theorem4B_gvm_floor {neff1 neff2 α1 α2 ζ1 ζ2 : ℝ}
    (hn1 : 0 < neff1) (hn2 : 0 < neff2) (hα1 : 0 < α1) (hα2 : 0 < α2)
    (hζ1_nn : 0 ≤ ζ1) (hζ1_lt : ζ1 < 1 / 2) (hζ2_nn : 0 ≤ ζ2) (hζ2_lt : ζ2 < 1 / 2)
    (h_gvm : neff1 * α1 / (1 - 2 * ζ1) = neff2 * α2 / (1 - 2 * ζ2)) :
    (1 - 2 * ζ2) / (1 - 2 * ζ1) = (neff2 * α2) / (neff1 * α1) ∧
      1 - (neff1 * α1) / (neff2 * α2) ≤ 2 * ζ1 :=
  law4B_gvm_floor hn1 hn2 hα1 hα2 hζ1_nn hζ1_lt hζ2_nn hζ2_lt h_gvm

/-- Theorem 4(4C) (compared): Exact 3D vector nonlinear-overlap ceiling Eq. (36) in both `n_eff`
and `n_g` forms. Assuming positive `ω, ε₀, c_light, nc1, nc2, neff1, neff2, α1, α2, ℰ1, ℰ2, Γ1`,
`ζ1, ζ2 < 1/2`, `Γ2 ≥ 0`, `d_SHG ≥ 0`, forward Poynting identities `hPz1, hPz2`, measurable core
`Ω_c`, pointwise tensor bound `h_d_bound`, core energy normalizations `h_e1_core, h_e2_core`,
positive `L⁴` integral `h_e1_l4_pos`, and integrability `h_int_e1_l4, h_int_e2_l2, h_int_prod,
h_int_ov`, proves Eq. (36) and its exact equivalence with the `n_g` form. -/
theorem theorem4C_nonlinear_overlap_ceiling
    {ω ε₀ c_light nc1 nc2 neff1 neff2 α1 α2 ζ1 ζ2 ℰ1 ℰ2 Γ1 Γ2 Pz1 Pz2 d_SHG : ℝ}
    (hω : 0 < ω) (hε₀ : 0 < ε₀) (hc : 0 < c_light)
    (hnc1 : 0 < nc1) (hnc2 : 0 < nc2)
    (hneff1 : 0 < neff1) (hneff2 : 0 < neff2)
    (hα1 : 0 < α1) (hα2 : 0 < α2)
    (hζ1 : ζ1 < 1 / 2) (hζ2 : ζ2 < 1 / 2)
    (hℰ1 : 0 < ℰ1) (hℰ2 : 0 < ℰ2) (hΓ1 : 0 < Γ1) (hΓ2 : 0 ≤ Γ2) (hd : 0 ≤ d_SHG)
    (hPz1 : Pz1 = c_light * (1 - 2 * ζ1) * ℰ1 / (2 * neff1))
    (hPz2 : Pz2 = c_light * (1 - 2 * ζ2) * ℰ2 / (2 * neff2))
    (Ω_c : Set Space2) (hΩ_c : MeasurableSet Ω_c)
    (e1 e2 : Space2 → Vec3)
    (d_tensor : Space2 → Fin 3 → Fin 3 → Fin 3 → ℂ)
    (h_d_bound : ∀ r ∈ Ω_c, chi2SHGNorm (d_tensor r) ≤ d_SHG)
    (h_e1_core : ∫ r in Ω_c, vNormSq (e1 r) = Γ1 * ℰ1 / (ε₀ * nc1 ^ 2))
    (h_e2_core : ∫ r in Ω_c, vNormSq (e2 r) = Γ2 * ℰ2 / (ε₀ * nc2 ^ 2))
    (h_e1_l4_pos : 0 < ∫ r in Ω_c, vNormSq (e1 r) ^ 2)
    (h_int_e1_l4 : IntegrableOn (fun r => vNormSq (e1 r) ^ 2) Ω_c)
    (h_int_e2_l2 : IntegrableOn (fun r => vNormSq (e2 r)) Ω_c)
    (h_int_prod : IntegrableOn (fun r => vNormSq (e1 r) * vNorm (e2 r)) Ω_c)
    (h_int_ov : IntegrableOn (fun r => chi2Contract (d_tensor r) (e1 r) (e1 r) (vecConj (e2 r))) Ω_c) :
    let η_norm := (ω ^ 2 * ε₀ ^ 2) / (4 * Pz1 ^ 2 * Pz2) *
      ‖∫ r in Ω_c, chi2Contract (d_tensor r) (e1 r) (e1 r) (vecConj (e2 r))‖ ^ 2
    let A_eff1 := wgAeff Ω_c e1
    let ng1 := neff1 * α1 / (1 - 2 * ζ1)
    let ng2 := neff2 * α2 / (1 - 2 * ζ2)
    η_norm ≤ (2 * ω ^ 2 * d_SHG ^ 2) / (ε₀ * c_light ^ 3 * nc1 ^ 4 * nc2 ^ 2) *
        (neff1 ^ 2 * neff2 * Γ1 ^ 2 * Γ2) / ((1 - 2 * ζ1) ^ 2 * (1 - 2 * ζ2) * A_eff1) ∧
      (2 * ω ^ 2 * d_SHG ^ 2) / (ε₀ * c_light ^ 3 * nc1 ^ 4 * nc2 ^ 2) *
        (neff1 ^ 2 * neff2 * Γ1 ^ 2 * Γ2) / ((1 - 2 * ζ1) ^ 2 * (1 - 2 * ζ2) * A_eff1) =
      (2 * ω ^ 2 * d_SHG ^ 2) / (ε₀ * c_light ^ 3 * nc1 ^ 4 * nc2 ^ 2) *
        (ng1 ^ 2 * ng2 * Γ1 ^ 2 * Γ2) / (α1 ^ 2 * α2 * A_eff1) :=
  law4C_nonlinear_overlap_ceiling hω hε₀ hc hnc1 hnc2 hneff1 hneff2 hα1 hα2 hζ1 hζ2
    hℰ1 hℰ2 hΓ1 hΓ2 hd hPz1 hPz2 Ω_c hΩ_c e1 e2 d_tensor h_d_bound h_e1_core h_e2_core
    h_e1_l4_pos h_int_e1_l4 h_int_e2_l2 h_int_prod h_int_ov

/-- Theorem 4(4C) (compared): Core dead-longitudinal electric fraction bound `ζ_e ≤ min(Γ_E, 2ζ)`
and exact transverse energy identity on `WaveguideMaxwellBranch K`. Assuming
`B : WaveguideMaxwellBranch K`, core region index `c_idx : Fin K`, and core transverse/longitudinal
integrability `h_int_core_t`, `h_int_core_z`, proves `0 ≤ ζ_e ≤ Γ_{E,c}`, `ζ_e ≤ 2 ζ`, and
`∫_{Ω_c} |e_⊥|² = (Γ_{E,c} - ζ_e) ℰ / (ε₀ n_c²)`. -/
theorem theorem4C_transverse_dead_longitudinal {K : ℕ} (B : WaveguideMaxwellBranch K)
    (c_idx : Fin K)
    (h_int_core_t : IntegrableOn (fun r => vNormSq (vecTransverse (B.e_branch B.β r))) (B.Ω_reg c_idx))
    (h_int_core_z : IntegrableOn (fun r => Complex.normSq (vecLong (B.e_branch B.β r))) (B.Ω_reg c_idx)) :
    let ω := B.ω_fn B.β
    let ζ_e := (B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2 *
      ∫ r in B.Ω_reg c_idx, Complex.normSq (vecLong (B.e_branch B.β r))) / wgbElectricEnergy B
    0 ≤ ζ_e ∧ ζ_e ≤ wgbGammaE B c_idx ∧ ζ_e ≤ 2 * wgbZetaLong B ∧
      ∫ r in B.Ω_reg c_idx, vNormSq (vecTransverse (B.e_branch B.β r)) =
        (wgbGammaE B c_idx - ζ_e) * wgbElectricEnergy B / (B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2) :=
  law4C_branch_transverse_dead_longitudinal B c_idx h_int_core_t h_int_core_z

/-- Theorem 4(4C) (library): Transverse-only `d_⊥` overlap ceiling (unnumbered inline variant
after Eq. (36)) with dead-longitudinal suppression `(Γ_{E,m} - ζ_{e,m})` and transverse
participation area `A_{eff,1,⊥}`. -/
theorem theorem4C_transverse_overlap_ceiling
    {ω ε₀ c_light nc1 nc2 neff1 neff2 α1 α2 ζ1 ζ2 ℰ1 ℰ2 Γ1 Γ2 ζe1 ζe2 Pz1 Pz2 d_perp : ℝ}
    (hω : 0 < ω) (hε₀ : 0 < ε₀) (hc : 0 < c_light)
    (hnc1 : 0 < nc1) (hnc2 : 0 < nc2)
    (hneff1 : 0 < neff1) (hneff2 : 0 < neff2)
    (hα1 : 0 < α1) (hα2 : 0 < α2)
    (hζ1 : ζ1 < 1 / 2) (hζ2 : ζ2 < 1 / 2)
    (hℰ1 : 0 < ℰ1) (hℰ2 : 0 < ℰ2)
    (hΓ1_pos : 0 < Γ1 - ζe1) (hΓ2_nn : 0 ≤ Γ2 - ζe2) (hd : 0 ≤ d_perp)
    (hPz1 : Pz1 = c_light * (1 - 2 * ζ1) * ℰ1 / (2 * neff1))
    (hPz2 : Pz2 = c_light * (1 - 2 * ζ2) * ℰ2 / (2 * neff2))
    (Ω_c : Set Space2) (hΩ_c : MeasurableSet Ω_c)
    (e1 e2 : Space2 → Vec3)
    (d_tensor : Space2 → Fin 3 → Fin 3 → Fin 3 → ℂ)
    (h_d_bound : ∀ r ∈ Ω_c, chi2SHGNorm (d_tensor r) ≤ d_perp)
    (h_e1_perp : ∫ r in Ω_c, vNormSq (vecTransverse (e1 r)) = (Γ1 - ζe1) * ℰ1 / (ε₀ * nc1 ^ 2))
    (h_e2_perp : ∫ r in Ω_c, vNormSq (vecTransverse (e2 r)) = (Γ2 - ζe2) * ℰ2 / (ε₀ * nc2 ^ 2))
    (h_e1_l4_pos : 0 < ∫ r in Ω_c, vNormSq (vecTransverse (e1 r)) ^ 2)
    (h_int_e1_l4 : IntegrableOn (fun r => vNormSq (vecTransverse (e1 r)) ^ 2) Ω_c)
    (h_int_e2_l2 : IntegrableOn (fun r => vNormSq (vecTransverse (e2 r))) Ω_c)
    (h_int_prod : IntegrableOn (fun r => vNormSq (vecTransverse (e1 r)) * vNorm (vecTransverse (e2 r))) Ω_c)
    (h_int_ov : IntegrableOn (fun r => chi2Contract (d_tensor r)
      (vecTransverse (e1 r)) (vecTransverse (e1 r)) (vecConj (vecTransverse (e2 r)))) Ω_c) :
    let η_norm := (ω ^ 2 * ε₀ ^ 2) / (4 * Pz1 ^ 2 * Pz2) *
      ‖∫ r in Ω_c, chi2Contract (d_tensor r)
        (vecTransverse (e1 r)) (vecTransverse (e1 r)) (vecConj (vecTransverse (e2 r)))‖ ^ 2
    let A_eff1_perp := wgAeffPerp Ω_c e1
    η_norm ≤ (2 * ω ^ 2 * d_perp ^ 2) / (ε₀ * c_light ^ 3 * nc1 ^ 4 * nc2 ^ 2) *
      (neff1 ^ 2 * neff2 * (Γ1 - ζe1) ^ 2 * (Γ2 - ζe2)) /
        ((1 - 2 * ζ1) ^ 2 * (1 - 2 * ζ2) * A_eff1_perp) :=
  law4C_transverse_overlap_ceiling hω hε₀ hc hnc1 hnc2 hneff1 hneff2 hα1 hα2 hζ1 hζ2
    hℰ1 hℰ2 hΓ1_pos hΓ2_nn hd hPz1 hPz2 Ω_c hΩ_c e1 e2 d_tensor h_d_bound
    h_e1_perp h_e2_perp h_e1_l4_pos h_int_e1_l4 h_int_e2_l2 h_int_prod h_int_ov

/-- Theorem 4(4A) (library): Exact dispersive derivative identity
`d/dω [ω ε₀ n(ω)²] = ε₀ n (2 n_g - n)` via Mathlib `HasDerivAt`. -/
theorem theorem4A_dispersive_deriv {ε₀ ω n' : ℝ} (n_fn : ℝ → ℝ) (hn : HasDerivAt n_fn n' ω) :
    HasDerivAt (fun w : ℝ => w * (ε₀ * (n_fn w) ^ 2))
      (ε₀ * n_fn ω * (2 * (n_fn ω + ω * n') - n_fn ω)) ω :=
  law4A_dispersive_deriv n_fn hn

/-! ## Theorem 5 (Law 5): (3+1)D Light-Bullet, 1D Compression & Pohozaev–Virial Floors -/

/-- Theorem 5 (compared): Exact GVM walk-off unitary gauge completion of the square (Step 1,
both Regimes 5A and 5B) and closed form `C₃ = S₃^(3/2) = 2 / (3^(3/4) π)`. Assuming `c_t2 > 0`,
`s_sign² = 1`, `δ, t : ℝ`, and `A2_val, A2_deriv : ℂ`, proves gauge invariance `|Ã₂|² = |A₂|²`,
exact square completion `c_t2 |A₂'|² + Re(-i s_sign δ A₂* A₂') = c_t2 |Ã₂'|² - (δ²/(4 c_t2)) |A₂|²`,
and `constC3 = 2 / (3^(3/4) π)`. -/
theorem theorem5_walkoff_gauge_and_C3 {c_t2 δ s_sign t : ℝ} (hct : 0 < c_t2)
    (hs : s_sign ^ 2 = 1) (A2_val A2_deriv : ℂ) :
    (let θ := s_sign * δ / (2 * c_t2)
     let phase : ℂ := Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ))
     let A2_tilde := phase * A2_val
     let A2_tilde_deriv := phase * (A2_deriv + Complex.I * (θ : ℂ) * A2_val)
     Complex.normSq A2_tilde = Complex.normSq A2_val ∧
       c_t2 * Complex.normSq A2_deriv +
           (-Complex.I * ((s_sign * δ : ℝ) : ℂ) * star A2_val * A2_deriv).re =
         c_t2 * Complex.normSq A2_tilde_deriv -
           (δ ^ 2 / (4 * c_t2)) * Complex.normSq A2_val) ∧
    constC3 = 2 / ((3 : ℝ) ^ ((3 / 4 : ℝ)) * Real.pi) :=
  ⟨law5_walkoff_gauge_square hct hs A2_val A2_deriv, law5_constC3_closed_form⟩

/-- Theorem 5(5A) (compared): Full function-level (3+1)D anomalous-dispersion light-bullet
bounds Eqs. (39)–(40). Assuming ONLY the cited isotropic 3D sharp Sobolev inequality
`hTalenti : IsotropicTalentiSobolev3Holds` (Talenti 1976, Thm 1; Aubin 1976) and a
differentiable 3D envelope slice `E : Envelope3DData` (with positive `c_⊥, c_t, κ, mrMass3`),
proves directly in Lean:
(1) the coupled 3D cubic nonlinear bound `κ I_cubic ≤ Γ₃ M^(3/4) K_δ^(3/4)` via Bochner Hölder
    interpolation and anisotropic diagonal coordinate rescaling (`J_m = c_{⊥,m} √c_{t,m}`);
(2) the exact walk-off-gauged Hamiltonian coercivity inequality `law5Phi3 Γ₃ M K_δ ≤ E_eff`;
(3) the universal energy lower bound `-(27/256) Γ₃⁴ M³ ≤ E_eff`, existence and uniqueness of
    the upper root `K_max^{(3),root}`, and `K_δ ≤ K_root ≤ K_max^{(3)}`;
(4) unconditionally (proving 3D Heisenberg–Weyl and Manley–Rowe aggregation in Lean with zero
    uncertainty axioms) the Manley–Rowe-weighted duration floor Eq. (39) and 3D light-bullet
    spatiotemporal volume floor Eq. (40) for every `(cx, cy, ct)` with finite second moments. -/
theorem theorem5A_envelope_floors (hTalenti : IsotropicTalentiSobolev3Holds) (E : Envelope3DData) :
    let J1 := E.c_perp1 * Real.sqrt E.c_t1
    let J2 := E.c_perp2 * Real.sqrt E.c_t2
    let Γ3 := law5Gamma3 E.κ J1 J2
    let M := mrMass3 E.A1 E.A2
    let K_δ := kin3 E.c_perp1 E.c_perp2 E.c_t1 E.c_t2 E.δ E.A2
      E.dA1x E.dA1y E.dA1t E.dA2x E.dA2y E.dA2t
    let H := ham3 E.c_perp1 E.c_perp2 E.c_t1 E.c_t2 E.δ E.Δk E.κ
      E.A1 E.A2 E.dA1x E.dA1y E.dA1t E.dA2x E.dA2y E.dA2t
    let Δk_eff := E.Δk - E.δ ^ 2 / (4 * E.c_t2)
    let E_eff := H + (1 / 2 : ℝ) * max 0 (-Δk_eff) * M
    E.κ * cubicInt3 E.A1 E.A2 ≤ Γ3 * M ^ ((3 / 4 : ℝ)) * K_δ ^ ((3 / 4 : ℝ)) ∧
    law5Phi3 Γ3 M K_δ ≤ E_eff ∧
    -(27 / 256 : ℝ) * Γ3 ^ 4 * M ^ 3 ≤ E_eff ∧
    (∃! K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root →
      K_δ ≤ K_root ∧ K_root ≤ law5Kmax3Closed Γ3 M E_eff) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root →
      ∀ (cx cy ct : ℝ),
        (∀ i : Fin 3,
          let ci : ℝ := ![cx, cy, ct] i
          Integrable (fun ξ : Space3 => (ξ i - ci) ^ 2 * Complex.normSq (E.A1 ξ)) ∧
          Integrable (fun ξ : Space3 => (ξ i - ci) ^ 2 * Complex.normSq (E.A2 ξ)) ∧
          AEStronglyMeasurable (fun ξ : Space3 => (ξ i - ci) * Complex.normSq (E.A1 ξ)) volume ∧
          AEStronglyMeasurable (fun ξ : Space3 => (ξ i - ci) * Complex.normSq (E.A2 ξ)) volume ∧
          AEStronglyMeasurable (fun ξ : Space3 =>
            2 * (ξ i - ci) * (star (E.A1 ξ) * (![E.dA1x, E.dA1y, E.dA1t] i ξ)).re) volume ∧
          AEStronglyMeasurable (fun ξ : Space3 =>
            2 * (ξ i - ci) * (star (walkoffGauge3 E.c_t2 E.δ 1 E.A2 ξ) *
              (![fun η => Complex.exp (Complex.I * (((1 * E.δ / (2 * E.c_t2)) * η 2 : ℝ) : ℂ)) * E.dA2x η,
                 fun η => Complex.exp (Complex.I * (((1 * E.δ / (2 * E.c_t2)) * η 2 : ℝ) : ℂ)) * E.dA2y η,
                 walkoffGaugeDeriv3 E.c_t2 E.δ 1 E.A2 E.dA2t] i ξ)).re) volume ∧
          AEStronglyMeasurable (fun ξ : Space3 =>
            |ξ i - ci| * ‖E.A1 ξ‖ * ‖![E.dA1x, E.dA1y, E.dA1t] i ξ‖) volume ∧
          AEStronglyMeasurable (fun ξ : Space3 =>
            |ξ i - ci| * ‖walkoffGauge3 E.c_t2 E.δ 1 E.A2 ξ‖ *
              ‖![fun η => Complex.exp (Complex.I * (((1 * E.δ / (2 * E.c_t2)) * η 2 : ℝ) : ℂ)) * E.dA2x η,
                 fun η => Complex.exp (Complex.I * (((1 * E.δ / (2 * E.c_t2)) * η 2 : ℝ) : ℂ)) * E.dA2y η,
                 walkoffGaugeDeriv3 E.c_t2 E.δ 1 E.A2 E.dA2t] i ξ‖) volume) →
        let c_pmin := min E.c_perp1 ((1 / 2 : ℝ) * E.c_perp2)
        let c_tmin := min E.c_t1 ((1 / 2 : ℝ) * E.c_t2)
        let wx := mrRms3 E.A1 E.A2 0 cx
        let wy := mrRms3 E.A1 E.A2 1 cy
        let τ_MR := mrRms3 E.A1 E.A2 2 ct
        (1 / 2 : ℝ) * Real.sqrt (c_tmin * M / K_root) ≤ τ_MR ∧
        (3 * Real.sqrt 3 / 8) * c_pmin * c_tmin ^ ((1 / 2 : ℝ)) *
            (M / K_root) ^ ((3 / 2 : ℝ)) ≤ wx * wy * τ_MR) :=
  law5A_envelope_full hTalenti E

/-- Theorem 5(5B) (compared): Full function-level 1D guided cascaded-`χ⁽²⁾` pulse-compression
bounds Eq. (41). Assuming ONLY the cited isotropic 1D sharp Gagliardo–Nirenberg inequality
`hSzNagy : IsotropicSzNagyGN1Holds` (Sz.-Nagy 1941; Weinstein 1983, Thm B) and a differentiable
1D envelope slice `E : Envelope1DData` (with `σ² = 1`, positive `c_t1, c_t2, κ, mrMass1`),
proves directly in Lean:
(1) the coupled 1D cubic nonlinear bound `κ I_cubic ≤ Γ₁ M^(5/4) K_δ^(1/4)` (proving 1D Agmon
    unconditionally from Mathlib FTC and `c_{t,m}`-rescaled 1D GN from `hSzNagy`);
(2) the exact walk-off-gauged Hamiltonian coercivity inequality `law5Phi1 Γ₁ M K_δ ≤ E_eff`;
(3) the universal energy lower bound `-(3 · 2^(1/3)/8) Γ₁^(4/3) M^(5/3) ≤ E_eff`, existence and
    uniqueness of `K_max^{(1),root}`, and `K_δ ≤ K_root ≤ K_max^{(1)}`;
(4) unconditionally (proving 1D Heisenberg–Weyl and Manley–Rowe aggregation in Lean) the
    Manley–Rowe-weighted 1D duration floor Eq. (41) for every `ct` with finite second moments. -/
theorem theorem5B_envelope_floors (hSzNagy : IsotropicSzNagyGN1Holds) (E : Envelope1DData) :
    let Γ1 := law5Gamma1 E.κ E.c_t1 E.c_t2
    let M := mrMass1 E.A1 E.A2
    let K_δ := kin1 E.c_t1 E.c_t2 E.σ E.δ E.A2 E.dA1t E.dA2t
    let H := ham1 E.c_t1 E.c_t2 E.σ E.δ E.Δk E.κ E.A1 E.A2 E.dA1t E.dA2t
    let Δk_eff := -E.σ * E.Δk - E.δ ^ 2 / (4 * E.c_t2)
    let E_eff := (-E.σ * H) + (1 / 2 : ℝ) * max 0 (-Δk_eff) * M
    E.κ * cubicInt1 E.A1 E.A2 ≤ Γ1 * M ^ ((5 / 4 : ℝ)) * K_δ ^ ((1 / 4 : ℝ)) ∧
    law5Phi1 Γ1 M K_δ ≤ E_eff ∧
    -(3 * (2 : ℝ) ^ ((1 / 3 : ℝ)) / 8) * Γ1 ^ ((4 / 3 : ℝ)) * M ^ ((5 / 3 : ℝ)) ≤ E_eff ∧
    (∃! K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root →
      K_δ ≤ K_root ∧ K_root ≤ law5Kmax1Closed Γ1 M E_eff) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root →
      ∀ ct : ℝ,
        Integrable (fun t : ℝ => (t - ct) ^ 2 * Complex.normSq (E.A1 t)) →
        Integrable (fun t : ℝ => (t - ct) ^ 2 * Complex.normSq (E.A2 t)) →
        let c_tmin := min E.c_t1 ((1 / 2 : ℝ) * E.c_t2)
        (1 / 2 : ℝ) * Real.sqrt (c_tmin * M / K_root) ≤ mrRms1 E.A1 E.A2 ct) :=
  law5B_envelope_full hSzNagy E

/-- Theorem 5(5C) (compared): Unconditional function-level (3+1)D stationary light-bullet
Nehari, anisotropic transverse/temporal Pohozaev, and exact 2:1 Pohozaev–Virial equipartition
Eq. (42) at zero walk-off `δ = 0`. Assuming `S : StationaryLightBulletPDEData` (a classical
`C²` solution `(u₁, u₂) : Space3 → ℂ` of the coupled 3D elliptic stationary light-bullet PDE
with finite weighted energy moments), proves directly from Mathlib integration by parts (zero
external Pohozaev/Nehari hypotheses) the Nehari identity, transverse Pohozaev identity, temporal
Pohozaev identity, `K_⊥ = 2 K_t`, `K_⊥ + K_t = μ M₁ + (2μ + Δk) M₂`, `I₃ = (4/3)(K_⊥ + K_t)`,
and `H = -(1/3)(K_⊥ + K_t) + Δk M₂`. -/
theorem theorem5C_pohozaev_virial (S : StationaryLightBulletPDEData) :
    let K_perp :=
      S.c_perp1 * (l2Mass3 (S.du1 0) + l2Mass3 (S.du1 1)) +
      S.c_perp2 * (l2Mass3 (S.du2 0) + l2Mass3 (S.du2 1))
    let K_t := S.c_t1 * l2Mass3 (S.du1 2) + S.c_t2 * l2Mass3 (S.du2 2)
    let M1 := l2Mass3 S.u1
    let M2 := l2Mass3 S.u2
    let I3 := S.κ * cubicReInt3 S.u1 S.u2
    (K_perp + K_t + S.μ * M1 + (2 * S.μ + S.Δk) * M2 = (3 / 2 : ℝ) * I3) ∧
    (K_t + S.μ * M1 + (2 * S.μ + S.Δk) * M2 = I3) ∧
    (-K_perp + K_t - (S.μ * M1 + (2 * S.μ + S.Δk) * M2) + I3 = 0) ∧
    K_perp = 2 * K_t ∧
    K_perp + K_t = S.μ * M1 + (2 * S.μ + S.Δk) * M2 ∧
    I3 = (4 / 3 : ℝ) * (K_perp + K_t) ∧
    K_perp + K_t + S.Δk * M2 - I3 = -(1 / 3 : ℝ) * (K_perp + K_t) + S.Δk * M2 :=
  law5C_stationary_pde_virial S

/-- Theorem 5(5A) (library): Unconditional function-level individual component duration and 3D
volume floors whenever `l2Mass3 u > 0` and `c_⊥ ‖∇_⊥ u‖₂² + c_t ‖∂_t u‖₂² ≤ K_root`. -/
theorem theorem5A_component_floors
    {c_perp c_t K_root cx cy ct : ℝ}
    (hcp : 0 < c_perp) (hct : 0 < c_t) (hKr : 0 < K_root)
    (u dux duy dut : Space3 → ℂ)
    (hux : HasPartialDeriv3 u dux 0) (huy : HasPartialDeriv3 u duy 1) (hut : HasPartialDeriv3 u dut 2)
    (hl2 : Integrable (fun ξ : Space3 => Complex.normSq (u ξ)))
    (hdx : Integrable (fun ξ : Space3 => Complex.normSq (dux ξ)))
    (hdy : Integrable (fun ξ : Space3 => Complex.normSq (duy ξ)))
    (hdt : Integrable (fun ξ : Space3 => Complex.normSq (dut ξ)))
    (hMm : 0 < l2Mass3 u)
    (hK_le : c_perp * l2Mass3 dux + c_perp * l2Mass3 duy + c_t * l2Mass3 dut ≤ K_root)
    (hmom : ∀ i : Fin 3,
      let ci : ℝ := ![cx, cy, ct] i
      Integrable (fun ξ : Space3 => (ξ i - ci) ^ 2 * Complex.normSq (u ξ)) ∧
      AEStronglyMeasurable (fun ξ : Space3 => (ξ i - ci) * Complex.normSq (u ξ)) volume ∧
      AEStronglyMeasurable (fun ξ : Space3 =>
        2 * (ξ i - ci) * (star (u ξ) * (![dux, duy, dut] i ξ)).re) volume ∧
      AEStronglyMeasurable (fun ξ : Space3 =>
        |ξ i - ci| * ‖u ξ‖ * ‖![dux, duy, dut] i ξ‖) volume) :
    (1 / 2 : ℝ) * Real.sqrt (c_t * l2Mass3 u / K_root) ≤ compRms3 u 2 ct ∧
      (c_perp * Real.sqrt c_t) * (3 * l2Mass3 u / (4 * K_root)) ^ ((3 / 2 : ℝ)) ≤
        compRms3 u 0 cx * compRms3 u 1 cy * compRms3 u 2 ct :=
  law5A_envelope_component_floors hcp hct hKr u dux duy dut hux huy hut hl2 hdx hdy hdt hMm hK_le hmom

/-- Theorem 5(5B) (library): Unconditional function-level individual component 1D duration floor
whenever `l2Mass1 u > 0` and `c_t ‖u'‖₂² ≤ K_root`. -/
theorem theorem5B_component_floor
    {c_t K_root ct : ℝ} (hct : 0 < c_t) (hKr : 0 < K_root)
    (u du : ℝ → ℂ) (hderiv : ∀ t : ℝ, HasDerivAt u (du t) t)
    (hl2 : Integrable (fun t : ℝ => Complex.normSq (u t)))
    (hdu2 : Integrable (fun t : ℝ => Complex.normSq (du t)))
    (hmom : Integrable (fun t : ℝ => (t - ct) ^ 2 * Complex.normSq (u t)))
    (hMm : 0 < l2Mass1 u) (hK_le : c_t * l2Mass1 du ≤ K_root) :
    (1 / 2 : ℝ) * Real.sqrt (c_t * l2Mass1 u / K_root) ≤ compRms1 u ct :=
  law5B_envelope_component_floor hct hKr u du hderiv hl2 hdu2 hmom hMm hK_le

end QuadraticOpticsLaws

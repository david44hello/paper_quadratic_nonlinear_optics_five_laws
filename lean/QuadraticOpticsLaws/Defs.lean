-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# QuadraticOpticsLaws.Defs

Shared mathematical definitions for the five variational laws and Corollary 1 of
*Five Laws Cap How Well Passive Quadratic Crystals Convert, Squeeze and Compress Light*
(Goel 2026, version 1).

All definitions used by the compared theorem statements live in this single module,
avoiding tactic blocks inside definitions so that elaborated terms match identically
across `QuadraticOpticsLaws` and `RegistryChallenge`.
-/

@[expose] public section

namespace QuadraticOpticsLaws

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-! ## 1. Vector, Matrix, and Tensor Primitives -/

/-- Three-dimensional real spatial coordinate `ℝ³`. -/
abbrev Space3 : Type := Fin 3 → ℝ

/-- Two-dimensional transverse waveguide cross-section coordinate `ℝ²`. -/
abbrev Space2 : Type := Fin 2 → ℝ

/-- Complex three-component electromagnetic field vector `ℂ³`. -/
abbrev Vec3 : Type := Fin 3 → ℂ

/-- Standard Hermitian inner product `u† · v = ∑ i, conj(u i) * v i` on `ℂⁿ`. -/
def vInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, star (u i) * v i

/-- Squared Euclidean norm `|u|² = ∑ i, |u i|²` on `ℂⁿ`. -/
def vNormSq {n : ℕ} (u : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, Complex.normSq (u i)

/-- Euclidean norm `|u| = √(|u|²)` on `ℂⁿ`. -/
noncomputable def vNorm {n : ℕ} (u : Fin n → ℂ) : ℝ :=
  Real.sqrt (vNormSq u)

/-- Elementwise complex conjugation `u*` of a complex vector. -/
def vecConj {n : ℕ} (u : Fin n → ℂ) : Fin n → ℂ :=
  fun i => star (u i)

/-- Elementwise complex conjugation `A*` of a complex matrix. -/
def matConj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of (fun i j => star (A i j))

/-- Hermitian quadratic form `u† A u` on `ℂⁿ`. -/
def matQuadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) : ℂ :=
  vInner u (A.mulVec u)

/-- Sesquilinear form `u† A v` on `ℂᵐ × ℂⁿ`. -/
def matBilinForm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (u : Fin m → ℂ) (v : Fin n → ℂ) : ℂ :=
  vInner u (A.mulVec v)

/-- Complex symmetric quadratic form `uᵀ A u = ∑ i j, u i * A i j * u j`. -/
def matSymQuad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, u i * A i j * u j

/-- Spectral operator norm `‖A‖_op = sup_{|u|=1} |A u|` on `ℂᵐˣⁿ`. -/
noncomputable def matOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ u : Fin n → ℂ, vNormSq u = 1 ∧ r = vNorm (A.mulVec u) }

/-- Symmetric Takagi numerical radius `sup_{|u|=1} |uᵀ A u|` on `ℂⁿˣⁿ`. -/
noncomputable def matTakagiRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ u : Fin n → ℂ, vNormSq u = 1 ∧ r = ‖matSymQuad A u‖ }

/-- Contraction `∑ i j k, T k i j * u i * v j * w k` of a third-order tensor. -/
def chi2Contract (T : Fin 3 → Fin 3 → Fin 3 → ℂ) (u v w : Vec3) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, T k i j * u i * v j * w k

/-- Pointwise second-harmonic tensor `C`-eigenvalue norm `‖χ⁽²‖_SHG`. -/
noncomputable def chi2SHGNorm (T : Fin 3 → Fin 3 → Fin 3 → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ u v : Vec3, vNormSq u = 1 ∧ vNormSq v = 1 ∧
    r = ‖chi2Contract T u u v‖ }

/-- Universal square-root conversion ceiling `(√(1 + Λ) - 1) / (√(1 + Λ) + 1)`. -/
noncomputable def etaCeiling (Λ : ℝ) : ℝ :=
  (Real.sqrt (1 + Λ) - 1) / (Real.sqrt (1 + Λ) + 1)

/-! ## 2. Law 1: Depleted-Pump 3D Maxwell-χ⁽²⁾ and Quantum Transduction Definitions -/

/-- Linear absorption power at the fundamental frequency `ω`:
`(ω ε₀ / 2) ∫_Ω Re(E₁† ε₁'' E₁) dV`. -/
noncomputable def shgPabs1 (ω ε₀ : ℝ) (Ω : Set Space3)
    (eps1_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (E1 : Space3 → Vec3) : ℝ :=
  (ω * ε₀ / 2) * ∫ r in Ω, (matQuadForm (eps1_im r) (E1 r)).re

/-- Linear absorption power at the second harmonic `2ω`:
`ω ε₀ ∫_Ω Re(E₂† ε₂'' E₂) dV`. -/
noncomputable def shgPabs2 (ω ε₀ : ℝ) (Ω : Set Space3)
    (eps2_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (E2 : Space3 → Vec3) : ℝ :=
  (ω * ε₀) * ∫ r in Ω, (matQuadForm (eps2_im r) (E2 r)).re

/-- Nonlinear power transferred out of the fundamental field:
`+(ω ε₀ / 2) Im ∫_{Ω_NL} ∑ i j k, χ⁽²⁾_{ikj}(ω; 2ω, -ω) E_{1i}* E_{1j}* E_{2k} dV`. -/
noncomputable def shgP1to2 (ω ε₀ : ℝ) (Ω_NL : Set Space3)
    (chi2_rev : Space3 → Fin 3 → Fin 3 → Fin 3 → ℂ) (E1 E2 : Space3 → Vec3) : ℝ :=
  (ω * ε₀ / 2) *
    (∫ r in Ω_NL, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      chi2_rev r i k j * star (E1 r i) * star (E1 r j) * E2 r k).im

/-- Nonlinear power received by the second harmonic field:
`-(ω ε₀ / 2) Im ∫_{Ω_NL} ∑ i j k, χ⁽²⁾_{kij}(2ω; ω, ω) E_{2k}* E_{1i} E_{1j} dV`. -/
noncomputable def shgP2from1 (ω ε₀ : ℝ) (Ω_NL : Set Space3)
    (chi2_fwd : Space3 → Fin 3 → Fin 3 → Fin 3 → ℂ) (E1 E2 : Space3 → Vec3) : ℝ :=
  -(ω * ε₀ / 2) *
    (∫ r in Ω_NL, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      chi2_fwd r k i j * star (E2 r k) * E1 r i * E1 r j).im

/-- Loss-weighted fundamental participation volume `V_{eff,1}` (Eq. (10)). -/
noncomputable def shgVeff1 (Ω_NL : Set Space3) (eps1_min : Space3 → ℝ)
    (E1 : Space3 → Vec3) : ℝ :=
  (∫ r in Ω_NL, eps1_min r * vNormSq (E1 r)) ^ 2 /
    (∫ r in Ω_NL, (eps1_min r) ^ 2 * (vNormSq (E1 r)) ^ 2)

/-- Predicate characterizing the unique positive root `u*(D) ∈ (0, 1)` of
the depressed Cardano cubic `D u³ + 2 u - 2 = 0` for `D > 0`. -/
def IsCardanoRoot (D u : ℝ) : Prop :=
  0 < u ∧ u < 1 ∧ D * u ^ 3 + 2 * u - 2 = 0

/-- Exact Law 1C Cardano efficiency ceiling `1 - (3/2) u + (1/2) u²`. -/
noncomputable def etaMaxCardano (u : ℝ) : ℝ :=
  1 - (3 / 2 : ℝ) * u + (1 / 2 : ℝ) * u ^ 2

/-- Absorptive lower-eigenvalue bound `eps_min(r) |u|² ≤ Re(u† ε''(r) u)` on `Ω`. -/
def HasLowerAbsEigenvalue (Ω : Set Space3)
    (eps_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (eps_min : Space3 → ℝ) : Prop :=
  (∀ r ∈ Ω, 0 ≤ eps_min r) ∧
  (∀ r ∈ Ω, ∀ u : Vec3, eps_min r * vNormSq u ≤ (matQuadForm (eps_im r) u).re)

/-- Full lossless permutation symmetry `χ⁽²⁾_{ikj}(ω; 2ω, -ω) = conj(χ⁽²⁾_{kij}(2ω; ω, ω))`
and intrinsic symmetry `χ⁽²⁾_{kij} = χ⁽²⁾_{kji}` on `Ω_NL` (Eq. (3)). -/
def IsLosslessPermSymm (Ω_NL : Set Space3)
    (chi2_fwd chi2_rev : Space3 → Fin 3 → Fin 3 → Fin 3 → ℂ) : Prop :=
  (∀ r ∈ Ω_NL, ∀ k i j : Fin 3, chi2_fwd r k i j = chi2_fwd r k j i) ∧
  (∀ r ∈ Ω_NL, ∀ k i j : Fin 3, chi2_rev r i k j = star (chi2_fwd r k i j))

/-- Full-wave 3D depleted-pump two-harmonic SHG Maxwell balance data (Theorems 1A–1C, 1E).
Captures the weak `H(curl)` Poynting balances (Monk 2003, Thms 3.29 & 3.31) and
Silver–Müller outgoing radiation nonnegativity (Colton–Kress 2019, Thms 6.6 & 6.9)
explicitly as typed hypotheses. -/
structure SHGMaxwellData where
  ω : ℝ
  ε₀ : ℝ
  hω : 0 < ω
  hε₀ : 0 < ε₀
  Ω : Set Space3
  Ω_NL : Set Space3
  hΩ_meas : MeasurableSet Ω
  hΩ_NL_meas : MeasurableSet Ω_NL
  hΩ_sub : Ω_NL ⊆ Ω
  eps1_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ
  eps2_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ
  eps1_min : Space3 → ℝ
  eps2_min : Space3 → ℝ
  h_eps1 : HasLowerAbsEigenvalue Ω eps1_im eps1_min
  h_eps2 : HasLowerAbsEigenvalue Ω eps2_im eps2_min
  chi2_fwd : Space3 → Fin 3 → Fin 3 → Fin 3 → ℂ
  chi2_rev : Space3 → Fin 3 → Fin 3 → Fin 3 → ℂ
  h_perm : IsLosslessPermSymm Ω_NL chi2_fwd chi2_rev
  E1 : Space3 → Vec3
  E2 : Space3 → Vec3
  P_in : ℝ
  P_rad1 : ℝ
  P_rad2 : ℝ
  P_TPA1 : ℝ
  hP_in : 0 ≤ P_in
  hP_rad1 : 0 ≤ P_rad1
  hP_rad2 : 0 ≤ P_rad2
  hP_TPA1 : 0 ≤ P_TPA1
  h_int_abs1 : IntegrableOn (fun r => (matQuadForm (eps1_im r) (E1 r)).re) Ω
  h_int_abs2 : IntegrableOn (fun r => (matQuadForm (eps2_im r) (E2 r)).re) Ω
  h_int_eps1_norm : IntegrableOn (fun r => eps1_min r * vNormSq (E1 r)) Ω_NL
  h_int_eps2_norm : IntegrableOn (fun r => eps2_min r * vNormSq (E2 r)) Ω_NL
  h_int_nl_fwd : IntegrableOn
    (fun r => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      chi2_fwd r k i j * star (E2 r k) * E1 r i * E1 r j) Ω_NL
  h_int_nl_bound : IntegrableOn
    (fun r => chi2SHGNorm (chi2_fwd r) * vNormSq (E1 r) * vNorm (E2 r)) Ω_NL
  /-- Fundamental Poynting balance Eq. (45) (derived in Appendix A.2 from Monk 2003, Thms 3.29 & 3.31). -/
  h_poynting1 :
    P_in = P_rad1 + shgPabs1 ω ε₀ Ω eps1_im E1 + P_TPA1 +
      shgP1to2 ω ε₀ Ω_NL chi2_rev E1 E2
  /-- Second-harmonic Poynting balance Eq. (46) (derived in Appendix A.2 from Monk 2003, Thms 3.29 & 3.31). -/
  h_poynting2 :
    P_rad2 + shgPabs2 ω ε₀ Ω eps2_im E2 = shgP2from1 ω ε₀ Ω_NL chi2_fwd E1 E2

/-- Bilinear 3D quantum frequency conversion (SFG/DFG) photon-flux balance data (Theorem 1D). -/
structure QFCMaxwellData where
  ε₀ : ℝ
  ℏ : ℝ
  hε₀ : 0 < ε₀
  hℏ : 0 < ℏ
  Ω : Set Space3
  Ω_NL : Set Space3
  hΩ_meas : MeasurableSet Ω
  hΩ_NL_meas : MeasurableSet Ω_NL
  hΩ_sub : Ω_NL ⊆ Ω
  eps_s_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ
  eps_c_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ
  eps_s_min : Space3 → ℝ
  eps_c_min : Space3 → ℝ
  h_eps_s : HasLowerAbsEigenvalue Ω eps_s_im eps_s_min
  h_eps_c : HasLowerAbsEigenvalue Ω eps_c_im eps_c_min
  G_p : Space3 → Matrix (Fin 3) (Fin 3) ℂ
  E_s : Space3 → Vec3
  E_c : Space3 → Vec3
  Φ_in_s : ℝ
  Φ_rad_s : ℝ
  Φ_rad_c : ℝ
  hΦ_in_s : 0 ≤ Φ_in_s
  hΦ_rad_s : 0 ≤ Φ_rad_s
  hΦ_rad_c : 0 ≤ Φ_rad_c
  h_int_s : IntegrableOn (fun r => (matQuadForm (eps_s_im r) (E_s r)).re) Ω
  h_int_c : IntegrableOn (fun r => (matQuadForm (eps_c_im r) (E_c r)).re) Ω
  h_int_s_min : IntegrableOn (fun r => eps_s_min r * vNormSq (E_s r)) Ω_NL
  h_int_c_min : IntegrableOn (fun r => eps_c_min r * vNormSq (E_c r)) Ω_NL
  h_int_cross : IntegrableOn (fun r => matBilinForm (G_p r) (E_c r) (E_s r)) Ω_NL
  h_int_cross_bound : IntegrableOn
    (fun r => matOpNorm (G_p r) * vNorm (E_s r) * vNorm (E_c r)) Ω_NL
  /-- Signal photon-flux balance (Monk 2003, Thms 3.29 & 3.31). -/
  h_bal_s :
    Φ_in_s = Φ_rad_s +
      (ε₀ / (2 * ℏ)) * (∫ r in Ω, (matQuadForm (eps_s_im r) (E_s r)).re) +
      (-(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).im)
  /-- Unseeded converted-band photon-flux balance (`Φ_{in,c} = 0`). -/
  h_bal_c :
    Φ_rad_c + (ε₀ / (2 * ℏ)) * (∫ r in Ω, (matQuadForm (eps_c_im r) (E_c r)).re) =
      -(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).im

/-- Single-mode doubly resonant SHG cavity equations (Eqs. (54)–(55), Theorem 1E). -/
structure DoublyResonantSHGCavity where
  κ_i1 : ℝ
  κ_e1 : ℝ
  κ_i2 : ℝ
  κ_e2 : ℝ
  γ_TPA : ℝ
  g : ℝ
  a1 : ℂ
  a2 : ℂ
  s_in : ℂ
  hκ_i1 : 0 ≤ κ_i1
  hκ_e1 : 0 < κ_e1
  hκ_i2 : 0 < κ_i2
  hκ_e2 : 0 ≤ κ_e2
  hγ_TPA : 0 ≤ γ_TPA
  hg : 0 ≤ g
  h_eq1 :
    -(((κ_i1 + κ_e1 + γ_TPA * Complex.normSq a1 : ℝ) : ℂ) * a1) -
      (2 * g : ℂ) * star a1 * a2 + (Real.sqrt (2 * κ_e1) : ℂ) * s_in = 0
  h_eq2 :
    -(((κ_i2 + κ_e2 : ℝ) : ℂ) * a2) + (g : ℂ) * a1 ^ 2 = 0

/-- Single-mode bilinear QFC cavity equations (Theorem 1E). -/
structure BilinearQFCCavity where
  κ_is : ℝ
  κ_es : ℝ
  κ_ic : ℝ
  κ_ec : ℝ
  g : ℝ
  a_s : ℂ
  a_c : ℂ
  s_in : ℂ
  hκ_is : 0 < κ_is
  hκ_es : 0 < κ_es
  hκ_ic : 0 < κ_ic
  hκ_ec : 0 ≤ κ_ec
  hg : 0 ≤ g
  h_eq_s :
    -(((κ_is + κ_es : ℝ) : ℂ) * a_s) - Complex.I * (g : ℂ) * a_c +
      (Real.sqrt (2 * κ_es) : ℂ) * s_in = 0
  h_eq_c :
    -(((κ_ic + κ_ec : ℝ) : ℂ) * a_c) - Complex.I * (g : ℂ) * a_s = 0

/-! ## 3. Law 2: 3D OPO Threshold and Canonical Macroscopic-QED Definitions -/

/-- Full-wave 3D reciprocal degenerate Bogoliubov–Maxwell continuum balance data (Theorem 2A). -/
structure DegenerateOPOContinuum where
  k0 : ℝ
  hk0 : 0 < k0
  Ω : Set Space3
  Ω_NL : Set Space3
  hΩ_meas : MeasurableSet Ω
  hΩ_NL_meas : MeasurableSet Ω_NL
  hΩ_sub : Ω_NL ⊆ Ω
  eps_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ
  G_p : Space3 → Matrix (Fin 3) (Fin 3) ℂ
  /-- Reciprocity: `ε''` is real symmetric and positive semidefinite a.e. -/
  h_eps_real_symm : ∀ r ∈ Ω, eps_im r = matConj (eps_im r) ∧ (eps_im r).IsHermitian ∧
    ∀ u : Vec3, 0 ≤ (matQuadForm (eps_im r) u).re
  /-- Intrinsic symmetry: `G_p = G_pᵀ` on `Ω_NL`. -/
  h_Gp_symm : ∀ r ∈ Ω_NL, (G_p r)ᵀ = G_p r
  u : Space3 → Vec3
  v : Space3 → Vec3
  P_rad : ℝ
  hP_rad : 0 ≤ P_rad
  h_int_abs_u : IntegrableOn (fun r => (matQuadForm (eps_im r) (u r)).re) Ω
  h_int_abs_v : IntegrableOn (fun r => (matQuadForm (eps_im r) (v r)).re) Ω
  h_int_abs_u_NL : IntegrableOn (fun r => (matQuadForm (eps_im r) (u r)).re) Ω_NL
  h_int_abs_v_NL : IntegrableOn (fun r => (matQuadForm (eps_im r) (v r)).re) Ω_NL
  h_int_param : IntegrableOn (fun r => matBilinForm (G_p r) (u r) (v r)) Ω_NL
  /-- Homogeneous reactive-elimination balance (Appendix B.3, derived from Monk 2003 & Colton–Kress 2019). -/
  h_homog_balance :
    P_rad +
      k0 ^ 2 * (∫ r in Ω, ((matQuadForm (eps_im r) (u r)).re + (matQuadForm (eps_im r) (v r)).re)) +
      2 * k0 ^ 2 * (∫ r in Ω_NL, matBilinForm (G_p r) (u r) (v r)).im = 0

/-- Canonical multi-port degenerate Bogoliubov–Maxwell adjoint system (Theorem 2B, Appendix B.5).
Note: `h_whitened` directly implies `h_range` (proved in `theorem2B_spatial_realization_bridge`). -/
structure CanonicalDegenerateQED (N M : ℕ) where
  H0 : Matrix (Fin N) (Fin N) ℂ
  W : Matrix (Fin N) (Fin M) ℂ
  B_abs : Matrix (Fin N) (Fin N) ℂ
  G : Matrix (Fin N) (Fin N) ℂ
  hH0 : H0.IsHermitian
  hB_abs_herm : B_abs.IsHermitian
  hB_abs_psd : ∀ x : Fin N → ℂ, 0 ≤ (matQuadForm B_abs x).re
  hG_symm : Gᵀ = G
  /-- Global range condition `range(G) ⊆ range(B_abs)` (equivalently `ker(B_abs) ⊆ ker(Gᴴ)`). -/
  h_range : ∀ x : Fin N → ℂ, B_abs.mulVec x = 0 → Gᴴ.mulVec x = 0
  γ_can : ℝ
  hγ_can : 0 ≤ γ_can
  /-- Whitened canonical gain bound `|u† G v| ≤ γ_can √(u† B_abs u) √(v† B_abs* v)`. -/
  h_whitened : ∀ x y : Fin N → ℂ,
    ‖matBilinForm G x y‖ ≤ γ_can *
      Real.sqrt (matQuadForm B_abs x).re * Real.sqrt (matQuadForm (matConj B_abs) y).re
  q1 : Fin M → ℂ
  q2 : Fin M → ℂ
  hq_unit : (vNormSq q1 + vNormSq q2) / 2 = 1
  u : Fin N → ℂ
  v : Fin N → ℂ
  /-- Adjoint Bogoliubov–Maxwell equations (Appendix B.5). -/
  h_adj1 :
    (W * Wᴴ + B_abs - Complex.I • H0).mulVec u - Complex.I • (G.mulVec v) =
      (Real.sqrt 2 : ℂ) • (W.mulVec q1)
  h_adj2 :
    Complex.I • ((matConj G).mulVec u) +
      (matConj (W * Wᴴ) + matConj B_abs + Complex.I • matConj H0).mulVec v =
      (Real.sqrt 2 : ℂ) • ((matConj W).mulVec q2)

/-- Output port reflection weight `P_refl` in Theorem 2B. -/
noncomputable def degQEDPrefl {N M : ℕ} (S : CanonicalDegenerateQED N M) : ℝ :=
  (vNormSq ((Real.sqrt 2 : ℂ) • (S.Wᴴ.mulVec S.u) - S.q1) +
   vNormSq ((Real.sqrt 2 : ℂ) • (S.Wᵀ.mulVec S.v) - S.q2)) / 2

/-- Internal thermal bath absorption weight `P_abs` in Theorem 2B. -/
def degQEDPabs {N M : ℕ} (S : CanonicalDegenerateQED N M) : ℝ :=
  (matQuadForm S.B_abs S.u).re + (matQuadForm (matConj S.B_abs) S.v).re

/-- Output quadrature variance `ΔX_out² = V_{in,e} P_refl + V_{in,i} P_abs` in Theorem 2B. -/
noncomputable def degQEDVariance {N M : ℕ} (S : CanonicalDegenerateQED N M)
    (V_in_e V_in_i : ℝ) : ℝ :=
  V_in_e * degQEDPrefl S + V_in_i * degQEDPabs S

/-- Single-mode resonant OPO Case I output quadrature variance (Step 5 of Theorem 2B). -/
noncomputable def singleModeOPOVarI (κ_e κ_i g n_th : ℝ) : ℝ :=
  ((κ_e - κ_i - g) ^ 2 + 4 * κ_e * κ_i * (2 * n_th + 1)) / (κ_e + κ_i + g) ^ 2

/-- Single-mode resonant OPO Case II output quadrature variance (Step 5 of Theorem 2B). -/
noncomputable def singleModeOPOVarII (κ_e κ_i g n_th : ℝ) : ℝ :=
  (2 * n_th + 1) * (1 - 4 * κ_e * g / (κ_e + κ_i + g) ^ 2)

/-- Exact Case I thermal threshold comparator `V_{I,thr}(r)` for `r = g / κ_i > 1`. -/
noncomputable def singleModeThresholdI (r n_th : ℝ) : ℝ :=
  1 / r + 2 * n_th * (r - 1) / r ^ 2

/-- Exact Case II thermal threshold comparator `V_{II,thr}(r)` for `r = g / κ_i > 1`. -/
noncomputable def singleModeThresholdII (r n_th : ℝ) : ℝ :=
  (2 * n_th + 1) / r

/-- Singularity-free non-degenerate thermal EPR floor function `F(γ; v_s, v_i)` (Eq. (22)). -/
noncomputable def eprFloorF (γ v_s v_i : ℝ) : ℝ :=
  2 * v_s * v_i / (v_s + v_i + Real.sqrt ((v_s - v_i) ^ 2 + 4 * γ ^ 2 * v_s * v_i))

/-- Canonical multi-port non-degenerate two-frequency Bogoliubov–Maxwell adjoint system
(Theorem 2C, Appendix B.6). Note: `h_whitened` directly implies `h_range_s` and `h_range_i`. -/
structure CanonicalNonDegenerateEPR (Ns Ms Ni Mi : ℕ) where
  H0_s : Matrix (Fin Ns) (Fin Ns) ℂ
  H0_i : Matrix (Fin Ni) (Fin Ni) ℂ
  W_s : Matrix (Fin Ns) (Fin Ms) ℂ
  W_i : Matrix (Fin Ni) (Fin Mi) ℂ
  B_abs_s : Matrix (Fin Ns) (Fin Ns) ℂ
  B_abs_i : Matrix (Fin Ni) (Fin Ni) ℂ
  G_si : Matrix (Fin Ns) (Fin Ni) ℂ
  hH0_s : H0_s.IsHermitian
  hH0_i : H0_i.IsHermitian
  hB_s_herm : B_abs_s.IsHermitian
  hB_i_herm : B_abs_i.IsHermitian
  hB_s_psd : ∀ x : Fin Ns → ℂ, 0 ≤ (matQuadForm B_abs_s x).re
  hB_i_psd : ∀ y : Fin Ni → ℂ, 0 ≤ (matQuadForm B_abs_i y).re
  h_range_s : ∀ x : Fin Ns → ℂ, B_abs_s.mulVec x = 0 → G_siᴴ.mulVec x = 0
  h_range_i : ∀ y : Fin Ni → ℂ, B_abs_i.mulVec y = 0 → (G_siᵀ)ᴴ.mulVec y = 0
  γ_ND : ℝ
  hγ_ND : 0 ≤ γ_ND
  h_whitened : ∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ,
    ‖matBilinForm G_si x y‖ ≤ γ_ND *
      Real.sqrt (matQuadForm B_abs_s x).re * Real.sqrt (matQuadForm (matConj B_abs_i) y).re
  φ : ℝ
  q_s : Fin Ms → ℂ
  q_i : Fin Mi → ℂ
  hqs : vNormSq q_s = (Real.cos φ) ^ 2
  hqi : vNormSq q_i = (Real.sin φ) ^ 2
  u_s : Fin Ns → ℂ
  v_i : Fin Ni → ℂ
  /-- Adjoint non-degenerate Bogoliubov–Maxwell equations (Appendix B.6). -/
  h_adj_s :
    (W_s * W_sᴴ + B_abs_s - Complex.I • H0_s).mulVec u_s - Complex.I • (G_si.mulVec v_i) =
      (Real.sqrt 2 : ℂ) • (W_s.mulVec q_s)
  h_adj_i :
    Complex.I • (G_siᴴ.mulVec u_s) +
      (matConj (W_i * W_iᴴ) + matConj B_abs_i + Complex.I • matConj H0_i).mulVec v_i =
      (Real.sqrt 2 : ℂ) • ((matConj W_i).mulVec q_i)

/-- Signal port reflection weight `R_s` in Theorem 2C. -/
noncomputable def ndEPR_Rs {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) : ℝ :=
  vNormSq ((Real.sqrt 2 : ℂ) • (S.W_sᴴ.mulVec S.u_s) - S.q_s)

/-- Idler port reflection weight `R_i` in Theorem 2C. -/
noncomputable def ndEPR_Ri {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) : ℝ :=
  vNormSq ((Real.sqrt 2 : ℂ) • (S.W_iᵀ.mulVec S.v_i) - S.q_i)

/-- Signal internal bath weight `A_s` in Theorem 2C. -/
def ndEPR_As {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) : ℝ :=
  2 * (matQuadForm S.B_abs_s S.u_s).re

/-- Idler internal bath weight `A_i` in Theorem 2C. -/
def ndEPR_Ai {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) : ℝ :=
  2 * (matQuadForm (matConj S.B_abs_i) S.v_i).re

/-- Case I vacuum-port weighted Duan–Simon EPR variance `R_s + R_i + v_s A_s + v_i A_i`. -/
noncomputable def ndEPRVarCaseI {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi)
    (v_s v_i : ℝ) : ℝ :=
  (ndEPR_Rs S + ndEPR_Ri S) + v_s * ndEPR_As S + v_i * ndEPR_Ai S

/-- Case II bandwise-matched weighted Duan–Simon EPR variance `v_s (R_s + A_s) + v_i (R_i + A_i)`. -/
noncomputable def ndEPRVarCaseII {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi)
    (v_s v_i : ℝ) : ℝ :=
  v_s * (ndEPR_Rs S + ndEPR_As S) + v_i * (ndEPR_Ri S + ndEPR_Ai S)

/-! ## 4. Law 3 & Corollary 1: Causal Broadband SFG/QFC and Lossy QPM Definitions -/

/-- Hermitian effective loss tensor `ε_eff(ω̃_m) = (ω̃_m ε - (ω̃_m ε)ᴴ) / (2 i ω_m)` (Eq. (23)). -/
noncomputable def epsEff (ω_m Δω : ℝ) (eps : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 : ℂ) / ((2 : ℂ) * Complex.I * (ω_m : ℂ))) •
    ((((ω_m : ℂ) + (Δω : ℂ) * Complex.I) • eps) -
     (((ω_m : ℂ) + (Δω : ℂ) * Complex.I) • eps)ᴴ)

/-- Bandwidth energy-positivity parameter `δ_bw = ((a + b) / 2) √Λ_BW` (Eq. (24)). -/
noncomputable def deltaBW (Λ a b : ℝ) : ℝ :=
  ((a + b) / 2) * Real.sqrt Λ

/-- Discriminant factor `D_rad = 1 + (1 - ab) Λ - ((a + b)² / 4) Λ²` (Step 5 of Theorem 3). -/
noncomputable def broadbandDrad (Λ a b : ℝ) : ℝ :=
  1 + (1 - a * b) * Λ - (1 / 4 : ℝ) * (a + b) ^ 2 * Λ ^ 2

/-- Exact algebraically sharp complex-frequency broadband ceiling `η_BW^sharp` (Eq. (26)). -/
noncomputable def etaBWSharp (Λ a b : ℝ) : ℝ :=
  ((1 + a ^ 2) * Λ) /
    (2 + (1 - a * b) * Λ + 2 * Real.sqrt (broadbandDrad Λ a b))

/-- Relaxed closed-form complex-frequency broadband ceiling `η_BW^closed` (Eq. (27)). -/
noncomputable def etaBWClosed (Λ a b : ℝ) : ℝ :=
  (Real.sqrt (1 + (1 + a ^ 2) * Λ) - 1) /
    (Real.sqrt (1 + (1 + a ^ 2) * Λ) + 1 - 2 * deltaBW Λ a b)

/-- Complex-frequency port-domain 3D Maxwell broadband SFG/QFC balance data (Theorem 3, Appendix C.2). -/
structure BroadbandSFGData where
  ω_s : ℝ
  ω_c : ℝ
  Δω : ℝ
  ε₀ : ℝ
  μ₀ : ℝ
  ℏ : ℝ
  hω_s : 0 < ω_s
  hω_c : 0 < ω_c
  hΔω : 0 < Δω
  hε₀ : 0 < ε₀
  hμ₀ : 0 < μ₀
  hℏ : 0 < ℏ
  Ω_dev : Set Space3
  Ω_NL : Set Space3
  hΩ_dev_meas : MeasurableSet Ω_dev
  hΩ_NL_meas : MeasurableSet Ω_NL
  hΩ_sub : Ω_NL ⊆ Ω_dev
  eps_s : Space3 → Matrix (Fin 3) (Fin 3) ℂ
  eps_c : Space3 → Matrix (Fin 3) (Fin 3) ℂ
  eps_eff_s_min : Space3 → ℝ
  eps_eff_c_min : Space3 → ℝ
  /-- Herglotz–Nevanlinna vacuum-relative passivity (Bernland et al. 2011; Welters et al. 2014):
  `ε_eff(r, ω̃_m) ⪰ ε_{eff,min} I ⪰ (Δω / ω_m) I`. -/
  h_pass_s : (∀ r ∈ Ω_dev, Δω / ω_s ≤ eps_eff_s_min r) ∧
    (∀ r ∈ Ω_dev, ∀ u : Vec3,
      eps_eff_s_min r * vNormSq u ≤ (matQuadForm (epsEff ω_s Δω (eps_s r)) u).re)
  h_pass_c : (∀ r ∈ Ω_dev, Δω / ω_c ≤ eps_eff_c_min r) ∧
    (∀ r ∈ Ω_dev, ∀ u : Vec3,
      eps_eff_c_min r * vNormSq u ≤ (matQuadForm (epsEff ω_c Δω (eps_c r)) u).re)
  G_p : Space3 → Matrix (Fin 3) (Fin 3) ℂ
  E_s : Space3 → Vec3
  E_c : Space3 → Vec3
  H_s : Space3 → Vec3
  H_c : Space3 → Vec3
  η_c : ℝ
  φ_rad_c_other : ℝ
  φ_rad_s : ℝ
  φ_wall_s : ℝ
  φ_wall_c : ℝ
  hη_c : 0 ≤ η_c
  hφ_rad_c_other : 0 ≤ φ_rad_c_other
  hφ_rad_s : 0 ≤ φ_rad_s
  hφ_wall_s : 0 ≤ φ_wall_s
  hφ_wall_c : 0 ≤ φ_wall_c
  h_int_Hs : IntegrableOn (fun r => vNormSq (H_s r)) Ω_dev
  h_int_Hc : IntegrableOn (fun r => vNormSq (H_c r)) Ω_dev
  h_int_Es : IntegrableOn (fun r => (matQuadForm (epsEff ω_s Δω (eps_s r)) (E_s r)).re) Ω_dev
  h_int_Ec : IntegrableOn (fun r => (matQuadForm (epsEff ω_c Δω (eps_c r)) (E_c r)).re) Ω_dev
  h_int_Es_min : IntegrableOn (fun r => eps_eff_s_min r * vNormSq (E_s r)) Ω_NL
  h_int_Ec_min : IntegrableOn (fun r => eps_eff_c_min r * vNormSq (E_c r)) Ω_NL
  h_int_Z : IntegrableOn (fun r => matBilinForm (G_p r) (E_c r) (E_s r)) Ω_NL
  h_int_Z_bound : IntegrableOn
    (fun r => matOpNorm (G_p r) * vNorm (E_s r) * vNorm (E_c r)) Ω_NL
  /-- Complex-frequency converted-band balance (Appendix C.2, derived from Monk 2003). -/
  h_bal_c :
    (η_c + φ_rad_c_other) +
      ((Δω * μ₀ / (2 * ℏ * ω_c)) * (∫ r in Ω_dev, vNormSq (H_c r)) +
       (ε₀ / (2 * ℏ)) * (∫ r in Ω_dev, (matQuadForm (epsEff ω_c Δω (eps_c r)) (E_c r)).re) +
       φ_wall_c) =
      (-(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).im) +
      (Δω / ω_c) * (-(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).re)
  /-- Complex-frequency signal-band balance (Appendix C.2, derived from Monk 2003). -/
  h_bal_s :
    1 - φ_rad_s -
      ((Δω * μ₀ / (2 * ℏ * ω_s)) * (∫ r in Ω_dev, vNormSq (H_s r)) +
       (ε₀ / (2 * ℏ)) * (∫ r in Ω_dev, (matQuadForm (epsEff ω_s Δω (eps_s r)) (E_s r)).re) +
       φ_wall_s) =
      (-(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).im) -
      (Δω / ω_s) * (-(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).re)

/-- Forward lossy QPM effective length `L_eff^fwd(α₁, α₂, L)` (Corollary 1). -/
noncomputable def qpmLeffFwd (α1 α2 L : ℝ) : ℝ :=
  if 2 * α1 = α2 then L * Real.exp (-α2 * L)
  else (Real.exp (-α2 * L) - Real.exp (-2 * α1 * L)) / (2 * α1 - α2)

/-- Lossy 3D waveguide QPM tuning curve `η_norm(Δβ)` (Corollary 1). -/
noncomputable def qpmEtaNorm (η0 α1 α2 L : ℝ) (f : ℝ → ℂ) (Δβ : ℝ) : ℝ :=
  (η0 / L ^ 2) *
    ‖∫ z in Set.Icc (0 : ℝ) L,
      f z * Complex.exp ((-(α1 * z + (1 / 2 : ℝ) * α2 * (L - z)) : ℝ) +
        Complex.I * ((Δβ * z : ℝ) : ℂ))‖ ^ 2

/-! ## 5. Law 4: Exact 3D Vector Waveguide Dispersion–Confinement–Overlap Definitions -/

/-- Transverse part `(v₀, v₁, 0)` of a 3-vector. -/
def vecTransverse (v : Vec3) : Vec3 :=
  ![v 0, v 1, 0]

/-- Longitudinal `z`-component `v₂` of a 3-vector. -/
def vecLong (v : Vec3) : ℂ :=
  v 2

/-- Cross product `ẑ`-component `(e × h*) · ẑ = e₀ h₁* - e₁ h₀*`. -/
def poyntingZDensity (e h : Vec3) : ℂ :=
  e 0 * star (h 1) - e 1 * star (h 0)

/-- Cross product `ẑ × v = (-v₁, v₀, 0)` on `ℂ³`. -/
def zCross (v : Vec3) : Vec3 :=
  ![-v 1, v 0, 0]

/-- Differentiable guided-mode branch `β ↦ (ω(β), e(β), h(β))` solving the multi-region
3D vector waveguide Maxwell equations on `ℝ²` with uninterpreted curl fields
(`curl_e_branch`, `curl_h_branch`, `dcurl_e`, `dcurl_h`) and five assumed global
integration-by-parts dualities (`h_curl_duality*`, `h_div_E`, `h_div_H`) encapsulating
Appendix D Steps 1–4 (piecewise-Lipschitz interface/corner jump cancellation, `R → ∞`
boundary decay, global `H¹ × H(div)` split, and `∂_β` commuting with `∇_⊥ ×`). -/
structure WaveguideMaxwellBranch (K : ℕ) where
  c_light : ℝ
  ε₀ : ℝ
  μ₀ : ℝ
  β : ℝ
  hc : 0 < c_light
  hε₀ : 0 < ε₀
  hμ₀ : 0 < μ₀
  hβ : 0 < β
  hc_rel : c_light ^ 2 * ε₀ * μ₀ = 1
  ω_fn : ℝ → ℝ
  v_g : ℝ
  hω_pos : 0 < ω_fn β
  hω_deriv : HasDerivAt ω_fn v_g β
  Ω_reg : Fin K → Set Space2
  h_reg_meas : ∀ l : Fin K, MeasurableSet (Ω_reg l)
  h_reg_disj : Pairwise (fun l₁ l₂ : Fin K => Disjoint (Ω_reg l₁) (Ω_reg l₂))
  h_reg_cover : ⋃ l : Fin K, Ω_reg l = Set.univ
  n_reg_fn : Fin K → ℝ → ℝ
  n_reg_deriv : Fin K → ℝ
  hn_reg_deriv : ∀ l : Fin K, HasDerivAt (n_reg_fn l) (n_reg_deriv l) (ω_fn β)
  hn_reg_pos : ∀ l : Fin K, 0 < n_reg_fn l (ω_fn β)
  hng_reg_pos : ∀ l : Fin K, 0 < n_reg_fn l (ω_fn β) + ω_fn β * n_reg_deriv l
  eps_branch : ℝ → Space2 → ℝ
  h_eps_reg : ∀ (l : Fin K) (r : Space2), r ∈ Ω_reg l →
    ∀ b : ℝ, eps_branch b r = ε₀ * (n_reg_fn l (ω_fn b)) ^ 2
  e_branch : ℝ → Space2 → Vec3
  h_branch : ℝ → Space2 → Vec3
  curl_e_branch : ℝ → Space2 → Vec3
  curl_h_branch : ℝ → Space2 → Vec3
  de : Space2 → Vec3
  dh : Space2 → Vec3
  dcurl_e : Space2 → Vec3
  dcurl_h : Space2 → Vec3
  h_de : ∀ (r : Space2) (i : Fin 3), HasDerivAt (fun b => e_branch b r i) (de r i) β
  h_dh : ∀ (r : Space2) (i : Fin 3), HasDerivAt (fun b => h_branch b r i) (dh r i) β
  h_dcurl_e : ∀ (r : Space2) (i : Fin 3), HasDerivAt (fun b => curl_e_branch b r i) (dcurl_e r i) β
  h_dcurl_h : ∀ (r : Space2) (i : Fin 3), HasDerivAt (fun b => curl_h_branch b r i) (dcurl_h r i) β
  /-- Guided-mode Faraday law along the branch: `∇_⊥ × e + i b (ẑ × e) = i ω(b) μ₀ h`. -/
  h_maxwell_E : ∀ (b : ℝ) (r : Space2),
    curl_e_branch b r + (Complex.I * (b : ℂ)) • zCross (e_branch b r) =
      (Complex.I * ((ω_fn b * μ₀ : ℝ) : ℂ)) • h_branch b r
  /-- Guided-mode Ampère–Maxwell law along the branch: `∇_⊥ × h + i b (ẑ × h) = -i ω(b) ε(b) e`. -/
  h_maxwell_H : ∀ (b : ℝ) (r : Space2),
    curl_h_branch b r + (Complex.I * (b : ℂ)) • zCross (h_branch b r) =
      -(Complex.I * ((ω_fn b * eps_branch b r : ℝ) : ℂ)) • e_branch b r
  /-- Assumed Appendix D Steps 1–4 global curl dualities on uninterpreted curl fields
  (encapsulating piecewise-Lipschitz interface/corner jump cancellation, `R → ∞` decay,
  and `∂_β` commuting with `∇_⊥ ×`, building on Monk 2003, Ch. 3). -/
  h_curl_duality :
    ∫ r : Space2, vInner (h_branch β r) (curl_e_branch β r) =
      ∫ r : Space2, vInner (curl_h_branch β r) (e_branch β r)
  h_curl_duality_de :
    ∫ r : Space2, vInner (h_branch β r) (dcurl_e r) =
      ∫ r : Space2, vInner (curl_h_branch β r) (de r)
  h_curl_duality_dh :
    ∫ r : Space2, vInner (e_branch β r) (dcurl_h r) =
      ∫ r : Space2, vInner (curl_e_branch β r) (dh r)
  /-- Assumed Appendix D Step 2 global `H¹(ℝ²) × H(div; ℝ²)` transverse–longitudinal
  integration-by-parts dualities on uninterpreted curl fields (zero interface/corner jumps). -/
  h_div_E :
    ∫ r : Space2, vInner (vecTransverse (h_branch β r)) (vecTransverse (curl_e_branch β r)) =
      ∫ r : Space2, star (vecLong (curl_h_branch β r)) * vecLong (e_branch β r)
  h_div_H :
    ∫ r : Space2, vInner (vecTransverse (e_branch β r)) (vecTransverse (curl_h_branch β r)) =
      ∫ r : Space2, star (vecLong (curl_e_branch β r)) * vecLong (h_branch β r)
  h_reg_int : ∀ l : Fin K, IntegrableOn (fun r => vNormSq (e_branch β r)) (Ω_reg l)
  h_int_E : Integrable (fun r : Space2 => eps_branch β r * vNormSq (e_branch β r))
  h_int_H : Integrable (fun r : Space2 => μ₀ * vNormSq (h_branch β r))
  h_int_Et : Integrable (fun r : Space2 => eps_branch β r * vNormSq (vecTransverse (e_branch β r)))
  h_int_Ht : Integrable (fun r : Space2 => μ₀ * vNormSq (vecTransverse (h_branch β r)))
  h_int_Ez : Integrable (fun r : Space2 => eps_branch β r * Complex.normSq (vecLong (e_branch β r)))
  h_int_Hz : Integrable (fun r : Space2 => μ₀ * Complex.normSq (vecLong (h_branch β r)))
  h_int_Pz_c : Integrable (fun r : Space2 => poyntingZDensity (e_branch β r) (h_branch β r))
  h_int_h_curle : Integrable (fun r : Space2 => vInner (h_branch β r) (curl_e_branch β r))
  h_int_ht_curlet : Integrable (fun r : Space2 =>
    vInner (vecTransverse (h_branch β r)) (vecTransverse (curl_e_branch β r)))
  h_int_et_curlht : Integrable (fun r : Space2 =>
    vInner (vecTransverse (e_branch β r)) (vecTransverse (curl_h_branch β r)))
  h_int_h_dcurle : Integrable (fun r : Space2 => vInner (h_branch β r) (dcurl_e r))
  h_int_e_dcurlh : Integrable (fun r : Space2 => vInner (e_branch β r) (dcurl_h r))
  h_int_h_zc_de : Integrable (fun r : Space2 => vInner (h_branch β r) (zCross (de r)))
  h_int_e_zc_dh : Integrable (fun r : Space2 => vInner (e_branch β r) (zCross (dh r)))
  h_int_h_dh : Integrable (fun r : Space2 => vInner (h_branch β r) (dh r))
  h_int_e_de : Integrable (fun r : Space2 => (eps_branch β r : ℂ) * vInner (e_branch β r) (de r))
  h_E_pos : 0 < ∫ r : Space2, eps_branch β r * vNormSq (e_branch β r)

/-- Modal electric energy `ℰ = ∫_{ℝ²} ε |e|² dA` of a `WaveguideMaxwellBranch`. -/
noncomputable def wgbElectricEnergy {K : ℕ} (B : WaveguideMaxwellBranch K) : ℝ :=
  ∫ r : Space2, B.eps_branch B.β r * vNormSq (B.e_branch B.β r)

/-- Modal Poynting power `P_z = (1/2) Re ∫_{ℝ²} (e_⊥ × h_⊥*) · ẑ dA` of a `WaveguideMaxwellBranch`. -/
noncomputable def wgbPoyntingPower {K : ℕ} (B : WaveguideMaxwellBranch K) : ℝ :=
  (1 / 2 : ℝ) * ∫ r : Space2, (poyntingZDensity (B.e_branch B.β r) (B.h_branch B.β r)).re

/-- Modal effective index `n_eff = c β / ω(β)` of a `WaveguideMaxwellBranch`. -/
noncomputable def wgbNeff {K : ℕ} (B : WaveguideMaxwellBranch K) : ℝ :=
  B.c_light * B.β / B.ω_fn B.β

/-- Region electric energy confinement fraction `Γ_{E,ℓ}` of a `WaveguideMaxwellBranch`. -/
noncomputable def wgbGammaE {K : ℕ} (B : WaveguideMaxwellBranch K) (l : Fin K) : ℝ :=
  (B.ε₀ * (B.n_reg_fn l (B.ω_fn B.β)) ^ 2 * (∫ r in B.Ω_reg l, vNormSq (B.e_branch B.β r))) /
    wgbElectricEnergy B

/-- Material dispersion factor `α = ∑_ℓ Γ_{E,ℓ} (n_{g,ℓ} / n_ℓ)` of a `WaveguideMaxwellBranch`
with `n_{g,ℓ} = n_ℓ(ω) + ω n_ℓ'(ω)`. -/
noncomputable def wgbAlphaDisp {K : ℕ} (B : WaveguideMaxwellBranch K) : ℝ :=
  ∑ l : Fin K, wgbGammaE B l *
    ((B.n_reg_fn l (B.ω_fn B.β) + B.ω_fn B.β * B.n_reg_deriv l) / B.n_reg_fn l (B.ω_fn B.β))

/-- Longitudinal-field energy fraction `ζ` of a `WaveguideMaxwellBranch` (Eq. (31)). -/
noncomputable def wgbZetaLong {K : ℕ} (B : WaveguideMaxwellBranch K) : ℝ :=
  ((∫ r : Space2, B.eps_branch B.β r * Complex.normSq (vecLong (B.e_branch B.β r))) +
   (∫ r : Space2, B.μ₀ * Complex.normSq (vecLong (B.h_branch B.β r)))) /
    (2 * wgbElectricEnergy B)

/-- Multi-region lossless 3D vector dielectric waveguide eigenmode data (Theorem 4).
Integrals are over `ℝ²` (`Space2`), partitioned into `K` piecewise-Lipschitz regions `Ω_ℓ`. -/
structure WaveguideModeData (K : ℕ) where
  c_light : ℝ
  ε₀ : ℝ
  μ₀ : ℝ
  ω : ℝ
  β : ℝ
  hc : 0 < c_light
  hε₀ : 0 < ε₀
  hμ₀ : 0 < μ₀
  hω : 0 < ω
  hβ : 0 < β
  hc_rel : c_light ^ 2 * ε₀ * μ₀ = 1
  Ω_reg : Fin K → Set Space2
  h_reg_meas : ∀ l : Fin K, MeasurableSet (Ω_reg l)
  n_reg : Fin K → ℝ
  n_g_reg : Fin K → ℝ
  hn_reg : ∀ l : Fin K, 0 < n_reg l
  hn_g_reg : ∀ l : Fin K, 0 < n_g_reg l
  eps_fn : Space2 → ℝ
  e : Space2 → Vec3
  h : Space2 → Vec3
  heps_nonneg : ∀ r : Space2, 0 ≤ eps_fn r
  h_reg_int : ∀ l : Fin K, IntegrableOn (fun r => vNormSq (e r)) (Ω_reg l)
  /-- Piecewise partition of electric energy across the `K` material regions. -/
  h_partition_E :
    (∫ r : Space2, eps_fn r * vNormSq (e r)) =
      ∑ l : Fin K, ε₀ * (n_reg l) ^ 2 * (∫ r in Ω_reg l, vNormSq (e r))
  h_int_E : Integrable (fun r : Space2 => eps_fn r * vNormSq (e r))
  h_int_H : Integrable (fun r : Space2 => μ₀ * vNormSq (h r))
  h_int_Ez : Integrable (fun r : Space2 => eps_fn r * Complex.normSq (vecLong (e r)))
  h_int_Hz : Integrable (fun r : Space2 => μ₀ * Complex.normSq (vecLong (h r)))
  h_int_Pz : Integrable (fun r : Space2 => (poyntingZDensity (e r) (h r)).re)
  h_E_pos : 0 < ∫ r : Space2, eps_fn r * vNormSq (e r)
  /-- Global `H_curl,⊥` curl duality equipartition pairing (Step 2 of Theorem 4). -/
  h_equipartition :
    ∫ r : Space2, μ₀ * vNormSq (h r) = ∫ r : Space2, eps_fn r * vNormSq (e r)
  /-- Global `H¹(ℝ²) × H(div; ℝ²)` transverse-longitudinal Poynting pairings (Step 3 of Theorem 4):
  `β ∫ (e_⊥ × h_⊥*)·ẑ = ω (∫ μ₀ |h_⊥|² - ∫ ε |e_z|²)` and
  `β ∫ (e_⊥ × h_⊥*)·ẑ = ω (∫ ε |e_⊥|² - ∫ μ₀ |h_z|²)`. -/
  h_poynting_E :
    β * ∫ r : Space2, (poyntingZDensity (e r) (h r)).re =
      ω * ((∫ r : Space2, μ₀ * vNormSq (vecTransverse (h r))) -
           (∫ r : Space2, eps_fn r * Complex.normSq (vecLong (e r))))
  h_poynting_H :
    β * ∫ r : Space2, (poyntingZDensity (e r) (h r)).re =
      ω * ((∫ r : Space2, eps_fn r * vNormSq (vecTransverse (e r))) -
           (∫ r : Space2, μ₀ * Complex.normSq (vecLong (h r))))

/-- Modal electric energy `ℰ = ∫_{ℝ²} ε |e|² dA`. -/
noncomputable def wgElectricEnergy {K : ℕ} (W : WaveguideModeData K) : ℝ :=
  ∫ r : Space2, W.eps_fn r * vNormSq (W.e r)

/-- Modal Poynting power `P_z = (1/2) Re ∫_{ℝ²} (e_⊥ × h_⊥*) · ẑ dA`. -/
noncomputable def wgPoyntingPower {K : ℕ} (W : WaveguideModeData K) : ℝ :=
  (1 / 2 : ℝ) * ∫ r : Space2, (poyntingZDensity (W.e r) (W.h r)).re

/-- Modal effective index `n_eff = c β / ω`. -/
noncomputable def wgNeff {K : ℕ} (W : WaveguideModeData K) : ℝ :=
  W.c_light * W.β / W.ω

/-- Region electric energy confinement fraction `Γ_{E,ℓ}`. -/
noncomputable def wgGammaE {K : ℕ} (W : WaveguideModeData K) (l : Fin K) : ℝ :=
  (W.ε₀ * (W.n_reg l) ^ 2 * (∫ r in W.Ω_reg l, vNormSq (W.e r))) / wgElectricEnergy W

/-- Material dispersion factor `α = ∑_ℓ Γ_{E,ℓ} (n_{g,ℓ} / n_ℓ)`. -/
noncomputable def wgAlphaDisp {K : ℕ} (W : WaveguideModeData K) : ℝ :=
  ∑ l : Fin K, wgGammaE W l * (W.n_g_reg l / W.n_reg l)

/-- Longitudinal-field energy fraction `ζ = ∫ (ε |e_z|² + μ₀ |h_z|²) / (2 ℰ)` (Eq. (31)). -/
noncomputable def wgZetaLong {K : ℕ} (W : WaveguideModeData K) : ℝ :=
  ((∫ r : Space2, W.eps_fn r * Complex.normSq (vecLong (W.e r))) +
   (∫ r : Space2, W.μ₀ * Complex.normSq (vecLong (W.h r)))) / (2 * wgElectricEnergy W)

/-- Core participation area `A_{eff,1} = (∫_{Ω_c} |e₁|²)² / ∫_{Ω_c} |e₁|⁴`. -/
noncomputable def wgAeff (Ω_c : Set Space2) (e1 : Space2 → Vec3) : ℝ :=
  (∫ r in Ω_c, vNormSq (e1 r)) ^ 2 / (∫ r in Ω_c, (vNormSq (e1 r)) ^ 2)

/-- Core transverse participation area `A_{eff,1,⊥}`. -/
noncomputable def wgAeffPerp (Ω_c : Set Space2) (e1 : Space2 → Vec3) : ℝ :=
  (∫ r in Ω_c, vNormSq (vecTransverse (e1 r))) ^ 2 /
    (∫ r in Ω_c, (vNormSq (vecTransverse (e1 r))) ^ 2)

/-! ## 6. Law 5: (3+1)D Light-Bullet & 1D Cascaded-χ⁽²⁾ Pulse-Compression Definitions -/

/-- Talenti–Aubin sharp 3D Sobolev constant `S₃ = 3^(-1/2) (2 / π)^(2/3)`. -/
noncomputable def talentiS3 : ℝ :=
  (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 / Real.pi) ^ ((2 / 3 : ℝ))

/-- Conservative closed-form 3D Gagliardo–Nirenberg constant `C₃ = S₃^(3/2) = 2 / (3^(3/4) π)`. -/
noncomputable def constC3 : ℝ :=
  talentiS3 ^ ((3 / 2 : ℝ))

/-- Sharp 1D Sz.-Nagy / Weinstein Gagliardo–Nirenberg constant `C₁ = (36 / 125)^(1/4)`. -/
noncomputable def constC1 : ℝ :=
  ((36 : ℝ) / 125) ^ ((1 / 4 : ℝ))

/-- Coupled 3D nonlinear coercivity coefficient `Γ₃` (Theorem 5A). -/
noncomputable def law5Gamma3 (κ J1 J2 : ℝ) : ℝ :=
  min
    (((2 : ℝ) ^ ((3 / 4 : ℝ)) / (3 * Real.sqrt 3)) * κ * constC3 *
      J1 ^ (-(1 / 3 : ℝ)) * J2 ^ (-(1 / 6 : ℝ)))
    ((3 : ℝ) ^ (-(3 / 4 : ℝ)) * κ * constC3 * J1 ^ (-(1 / 2 : ℝ)))

/-- Coupled 1D nonlinear coercivity coefficient `Γ₁` (Theorem 5B). -/
noncomputable def law5Gamma1 (κ ct1 ct2 : ℝ) : ℝ :=
  min
    (((2 : ℝ) ^ ((7 / 12 : ℝ)) / (3 * Real.sqrt 3)) * κ * constC1 *
      ct1 ^ (-(1 / 6 : ℝ)) * ct2 ^ (-(1 / 12 : ℝ)))
    (((3 : ℝ) ^ ((3 / 4 : ℝ)) / (5 : ℝ) ^ ((5 / 4 : ℝ))) * κ * ct1 ^ (-(1 / 4 : ℝ)))

/-- 3D coercivity function `φ₃(K) = K - Γ₃ M^(3/4) K^(3/4)`. -/
noncomputable def law5Phi3 (Γ3 M K : ℝ) : ℝ :=
  K - Γ3 * M ^ ((3 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ))

/-- 1D coercivity function `φ₁(K) = K - Γ₁ M^(5/4) K^(1/4)`. -/
noncomputable def law5Phi1 (Γ1 M K : ℝ) : ℝ :=
  K - Γ1 * M ^ ((5 / 4 : ℝ)) * K ^ ((1 / 4 : ℝ))

/-- Predicate for the unique upper root `K_max^{(3),root} ≥ ((3/4) Γ₃ M^(3/4))⁴`
of `φ₃(K) = E_eff`. -/
def IsLaw5UpperRoot3 (Γ3 M E_eff K : ℝ) : Prop :=
  ((3 / 4 : ℝ) * Γ3 * M ^ ((3 / 4 : ℝ))) ^ 4 ≤ K ∧ law5Phi3 Γ3 M K = E_eff

/-- Predicate for the unique upper root `K_max^{(1),root} ≥ ((1/4) Γ₁ M^(5/4))^(4/3)`
of `φ₁(K) = E_eff`. -/
def IsLaw5UpperRoot1 (Γ1 M E_eff K : ℝ) : Prop :=
  ((1 / 4 : ℝ) * Γ1 * M ^ ((5 / 4 : ℝ))) ^ ((4 / 3 : ℝ)) ≤ K ∧ law5Phi1 Γ1 M K = E_eff

/-- Closed-form Young 3D kinetic ceiling `K_max^{(3)} = 2 E_eff + (27/16) Γ₃⁴ M³`. -/
noncomputable def law5Kmax3Closed (Γ3 M E_eff : ℝ) : ℝ :=
  2 * E_eff + (27 / 16 : ℝ) * Γ3 ^ 4 * M ^ 3

/-- Closed-form Young 1D kinetic ceiling `K_max^{(1)} = 2 E_eff + (3 / 2^(4/3)) Γ₁^(4/3) M^(5/3)`. -/
noncomputable def law5Kmax1Closed (Γ1 M E_eff : ℝ) : ℝ :=
  2 * E_eff + (3 / (2 : ℝ) ^ ((4 / 3 : ℝ))) * Γ1 ^ ((4 / 3 : ℝ)) * M ^ ((5 / 3 : ℝ))

/-- Stationary (3+1)D light-bullet Pohozaev–Virial data at zero walk-off `δ = 0` (Theorem 5C).
Captures the Nehari pairing and localized transverse & temporal Pohozaev identities
(Pohozaev 1965; Hayashi–Ozawa–Tanaka 2013) explicitly as typed hypotheses. -/
structure StationaryLightBulletData where
  K_perp : ℝ
  K_t : ℝ
  M1 : ℝ
  M2 : ℝ
  I3 : ℝ
  μ : ℝ
  Δk : ℝ
  /-- Nehari identity: `K_⊥ + K_t + μ M₁ + (2μ + Δk) M₂ = (3/2) I₃`. -/
  h_nehari : K_perp + K_t + μ * M1 + (2 * μ + Δk) * M2 = (3 / 2 : ℝ) * I3
  /-- Transverse localized Pohozaev identity: `K_t + μ M₁ + (2μ + Δk) M₂ = I₃`. -/
  h_pohozaev_perp : K_t + μ * M1 + (2 * μ + Δk) * M2 = I3
  /-- Temporal localized Pohozaev identity: `-K_⊥ + K_t - (μ M₁ + (2μ + Δk) M₂) + I₃ = 0`. -/
  h_pohozaev_t : -K_perp + K_t - (μ * M1 + (2 * μ + Δk) * M2) + I3 = 0

/-! ### 6(b). Function-Level Law 5 Definitions (Actual `Space3 → ℂ` and `ℝ → ℂ` Envelopes) -/

/-- Partial derivative of `u : Space3 → ℂ` along coordinate `i : Fin 3` equals `du` everywhere. -/
def HasPartialDeriv3 (u du : Space3 → ℂ) (i : Fin 3) : Prop :=
  ∀ ξ : Space3, HasDerivAt (fun s : ℝ => u (Function.update ξ i s)) (du ξ) (ξ i)

/-- Unitary GVM walk-off gauge-shifted 3D envelope `Ã₂(x,y,t) = exp(i θ t) A₂(x,y,t)`
with `θ = s_sign * δ / (2 * c_t2)`. -/
noncomputable def walkoffGauge3 (c_t2 δ s_sign : ℝ) (A2 : Space3 → ℂ) (ξ : Space3) : ℂ :=
  Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * ξ 2 : ℝ) : ℂ)) * A2 ξ

/-- Temporal partial derivative `∂_t Ã₂` of the gauge-shifted 3D envelope. -/
noncomputable def walkoffGaugeDeriv3 (c_t2 δ s_sign : ℝ) (A2 dA2t : Space3 → ℂ) (ξ : Space3) : ℂ :=
  Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * ξ 2 : ℝ) : ℂ)) *
    (dA2t ξ + Complex.I * (((s_sign * δ / (2 * c_t2)) : ℝ) : ℂ) * A2 ξ)

/-- Unitary GVM walk-off gauge-shifted 1D envelope `Ã₂(t) = exp(i θ t) A₂(t)`
with `θ = s_sign * δ / (2 * c_t2)`. -/
noncomputable def walkoffGauge1 (c_t2 δ s_sign : ℝ) (A2 : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * t : ℝ) : ℂ)) * A2 t

/-- Temporal derivative `∂_t Ã₂` of the gauge-shifted 1D envelope. -/
noncomputable def walkoffGaugeDeriv1 (c_t2 δ s_sign : ℝ) (A2 dA2t : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * t : ℝ) : ℂ)) *
    (dA2t t + Complex.I * (((s_sign * δ / (2 * c_t2)) : ℝ) : ℂ) * A2 t)

/-- Component `L²` mass `∫_{ℝ³} |u(ξ)|² dξ`. -/
noncomputable def l2Mass3 (u : Space3 → ℂ) : ℝ :=
  ∫ ξ : Space3, Complex.normSq (u ξ)

/-- Joint Manley–Rowe invariant `M = ∫_{ℝ³} |A₁|² + 2 ∫_{ℝ³} |A₂|²`. -/
noncomputable def mrMass3 (A1 A2 : Space3 → ℂ) : ℝ :=
  l2Mass3 A1 + 2 * l2Mass3 A2

/-- 3D cubic overlap integral `I_cubic = ∫_{ℝ³} |A₁(ξ)|² |A₂(ξ)| dξ`. -/
noncomputable def cubicInt3 (A1 A2 : Space3 → ℂ) : ℝ :=
  ∫ ξ : Space3, Complex.normSq (A1 ξ) * ‖A2 ξ‖

/-- 3D real cubic interaction integral `∫_{ℝ³} Re(A₁(ξ)² A₂(ξ)*) dξ`. -/
noncomputable def cubicReInt3 (A1 A2 : Space3 → ℂ) : ℝ :=
  ∫ ξ : Space3, (A1 ξ ^ 2 * star (A2 ξ)).re

/-- 3D Regime 5A canonical Hamiltonian `H` (anomalous dispersion `β_{2,m} = -2 c_{t,m} < 0`). -/
noncomputable def ham3 (c_p1 c_p2 c_t1 c_t2 δ Δk κ : ℝ)
    (A1 A2 dA1x dA1y dA1t dA2x dA2y dA2t : Space3 → ℂ) : ℝ :=
  ∫ ξ : Space3,
    (c_p1 * (Complex.normSq (dA1x ξ) + Complex.normSq (dA1y ξ)) +
     c_p2 * (Complex.normSq (dA2x ξ) + Complex.normSq (dA2y ξ)) +
     c_t1 * Complex.normSq (dA1t ξ) + c_t2 * Complex.normSq (dA2t ξ) +
     (-Complex.I * (δ : ℂ) * star (A2 ξ) * dA2t ξ).re +
     Δk * Complex.normSq (A2 ξ) - κ * (A1 ξ ^ 2 * star (A2 ξ)).re)

/-- 3D walk-off-shifted kinetic energy `K_δ = K₁ + K₂` along `(x, y, t)`. -/
noncomputable def kin3 (c_p1 c_p2 c_t1 c_t2 δ : ℝ)
    (A2 dA1x dA1y dA1t dA2x dA2y dA2t : Space3 → ℂ) : ℝ :=
  (c_p1 * l2Mass3 dA1x + c_p2 * l2Mass3 dA2x) +
  (c_p1 * l2Mass3 dA1y + c_p2 * l2Mass3 dA2y) +
  (c_t1 * l2Mass3 dA1t + c_t2 * l2Mass3 (walkoffGaugeDeriv3 c_t2 δ 1 A2 dA2t))

/-- 3D Manley–Rowe-weighted RMS width along coordinate `i` about `center`. -/
noncomputable def mrRms3 (A1 A2 : Space3 → ℂ) (i : Fin 3) (center : ℝ) : ℝ :=
  Real.sqrt
    ((∫ ξ : Space3, (ξ i - center) ^ 2 * (Complex.normSq (A1 ξ) + 2 * Complex.normSq (A2 ξ))) /
      mrMass3 A1 A2)

/-- 3D single-component RMS width along coordinate `i` about `center`. -/
noncomputable def compRms3 (u : Space3 → ℂ) (i : Fin 3) (center : ℝ) : ℝ :=
  Real.sqrt ((∫ ξ : Space3, (ξ i - center) ^ 2 * Complex.normSq (u ξ)) / l2Mass3 u)

/-- 1D component `L²` mass `∫_ℝ |u(t)|² dt`. -/
noncomputable def l2Mass1 (u : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ, Complex.normSq (u t)

/-- 1D joint Manley–Rowe invariant `M = ∫_ℝ |A₁|² + 2 ∫_ℝ |A₂|²`. -/
noncomputable def mrMass1 (A1 A2 : ℝ → ℂ) : ℝ :=
  l2Mass1 A1 + 2 * l2Mass1 A2

/-- 1D cubic overlap integral `I_cubic = ∫_ℝ |A₁(t)|² |A₂(t)| dt`. -/
noncomputable def cubicInt1 (A1 A2 : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ, Complex.normSq (A1 t) * ‖A2 t‖

/-- 1D Regime 5B canonical Hamiltonian `H` (`β_{2,m} = 2 σ c_{t,m}`, `σ ∈ {+1, -1}`). -/
noncomputable def ham1 (c_t1 c_t2 σ δ Δk κ : ℝ) (A1 A2 dA1t dA2t : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ,
    ((-σ * c_t1) * Complex.normSq (dA1t t) + (-σ * c_t2) * Complex.normSq (dA2t t) +
     (-Complex.I * (δ : ℂ) * star (A2 t) * dA2t t).re +
     Δk * Complex.normSq (A2 t) - κ * (A1 t ^ 2 * star (A2 t)).re)

/-- 1D walk-off-shifted kinetic energy `K_δ = c_{t,1} ‖∂_t A₁‖₂² + c_{t,2} ‖∂_t Ã₂‖₂²`. -/
noncomputable def kin1 (c_t1 c_t2 σ δ : ℝ) (A2 dA1t dA2t : ℝ → ℂ) : ℝ :=
  c_t1 * l2Mass1 dA1t + c_t2 * l2Mass1 (walkoffGaugeDeriv1 c_t2 δ (-σ) A2 dA2t)

/-- 1D Manley–Rowe-weighted RMS duration about `center`. -/
noncomputable def mrRms1 (A1 A2 : ℝ → ℂ) (center : ℝ) : ℝ :=
  Real.sqrt
    ((∫ t : ℝ, (t - center) ^ 2 * (Complex.normSq (A1 t) + 2 * Complex.normSq (A2 t))) /
      mrMass1 A1 A2)

/-- 1D single-component RMS duration about `center`. -/
noncomputable def compRms1 (u : ℝ → ℂ) (center : ℝ) : ℝ :=
  Real.sqrt ((∫ t : ℝ, (t - center) ^ 2 * Complex.normSq (u t)) / l2Mass1 u)

/-- Cited external theorem (Talenti 1976, Thm 1; Aubin 1976): isotropic sharp 3D Sobolev
inequality `(∫_{ℝ³} |u|⁶)^(1/6) ≤ S₃ (∫_{ℝ³} |∇u|²)^(1/2)`. -/
def IsotropicTalentiSobolev3Holds : Prop :=
  ∀ (u dux duy dut : Space3 → ℂ),
    HasPartialDeriv3 u dux 0 → HasPartialDeriv3 u duy 1 → HasPartialDeriv3 u dut 2 →
    Integrable (fun ξ : Space3 => Complex.normSq (u ξ)) →
    Integrable (fun ξ : Space3 => ‖u ξ‖ ^ (6 : ℕ)) →
    Integrable (fun ξ : Space3 =>
      Complex.normSq (dux ξ) + Complex.normSq (duy ξ) + Complex.normSq (dut ξ)) →
    (∫ ξ : Space3, ‖u ξ‖ ^ (6 : ℕ)) ^ ((1 / 6 : ℝ)) ≤
      talentiS3 * Real.sqrt (∫ ξ : Space3,
        Complex.normSq (dux ξ) + Complex.normSq (duy ξ) + Complex.normSq (dut ξ))

/-- Cited external theorem (Sz.-Nagy 1941; Weinstein 1983, Thm B): isotropic sharp 1D
Gagliardo–Nirenberg inequality `∫_ℝ |u|³ ≤ C₁ (∫_ℝ |u|²)^(5/4) (∫_ℝ |u'|²)^(1/4)`. -/
def IsotropicSzNagyGN1Holds : Prop :=
  ∀ (u du : ℝ → ℂ),
    (∀ t : ℝ, HasDerivAt u (du t) t) →
    Integrable (fun t : ℝ => Complex.normSq (u t)) →
    Integrable (fun t : ℝ => ‖u t‖ ^ (3 : ℕ)) →
    Integrable (fun t : ℝ => Complex.normSq (du t)) →
    ∫ t : ℝ, ‖u t‖ ^ (3 : ℕ) ≤
      constC1 * (∫ t : ℝ, Complex.normSq (u t)) ^ ((5 / 4 : ℝ)) *
        (∫ t : ℝ, Complex.normSq (du t)) ^ ((1 / 4 : ℝ))

/-- Function-level (3+1)D anomalous-dispersion envelope slice data (Theorem 5A). -/
structure Envelope3DData where
  c_perp1 : ℝ
  c_perp2 : ℝ
  c_t1 : ℝ
  c_t2 : ℝ
  δ : ℝ
  Δk : ℝ
  κ : ℝ
  hcp1 : 0 < c_perp1
  hcp2 : 0 < c_perp2
  hct1 : 0 < c_t1
  hct2 : 0 < c_t2
  hκ : 0 < κ
  A1 : Space3 → ℂ
  A2 : Space3 → ℂ
  dA1x : Space3 → ℂ
  dA1y : Space3 → ℂ
  dA1t : Space3 → ℂ
  dA2x : Space3 → ℂ
  dA2y : Space3 → ℂ
  dA2t : Space3 → ℂ
  h_dA1x : HasPartialDeriv3 A1 dA1x 0
  h_dA1y : HasPartialDeriv3 A1 dA1y 1
  h_dA1t : HasPartialDeriv3 A1 dA1t 2
  h_dA2x : HasPartialDeriv3 A2 dA2x 0
  h_dA2y : HasPartialDeriv3 A2 dA2y 1
  h_dA2t : HasPartialDeriv3 A2 dA2t 2
  h_int_A1_l2 : Integrable (fun ξ : Space3 => Complex.normSq (A1 ξ))
  h_int_A2_l2 : Integrable (fun ξ : Space3 => Complex.normSq (A2 ξ))
  h_int_A1_l3 : Integrable (fun ξ : Space3 => ‖A1 ξ‖ ^ (3 : ℕ))
  h_int_A2_l3 : Integrable (fun ξ : Space3 => ‖A2 ξ‖ ^ (3 : ℕ))
  h_int_A1_l4 : Integrable (fun ξ : Space3 => ‖A1 ξ‖ ^ (4 : ℕ))
  h_int_A1_l6 : Integrable (fun ξ : Space3 => ‖A1 ξ‖ ^ (6 : ℕ))
  h_int_A2_l6 : Integrable (fun ξ : Space3 => ‖A2 ξ‖ ^ (6 : ℕ))
  h_int_dA1x : Integrable (fun ξ : Space3 => Complex.normSq (dA1x ξ))
  h_int_dA1y : Integrable (fun ξ : Space3 => Complex.normSq (dA1y ξ))
  h_int_dA1t : Integrable (fun ξ : Space3 => Complex.normSq (dA1t ξ))
  h_int_dA2x : Integrable (fun ξ : Space3 => Complex.normSq (dA2x ξ))
  h_int_dA2y : Integrable (fun ξ : Space3 => Complex.normSq (dA2y ξ))
  h_int_dA2t : Integrable (fun ξ : Space3 => Complex.normSq (dA2t ξ))
  h_int_walkoff : Integrable (fun ξ : Space3 => (-Complex.I * (δ : ℂ) * star (A2 ξ) * dA2t ξ).re)
  h_int_cubic : Integrable (fun ξ : Space3 => Complex.normSq (A1 ξ) * ‖A2 ξ‖)
  h_int_cubic_re : Integrable (fun ξ : Space3 => (A1 ξ ^ 2 * star (A2 ξ)).re)
  hM_pos : 0 < mrMass3 A1 A2

/-- Function-level 1D guided cascaded-`χ⁽²⁾` envelope slice data (Theorem 5B). -/
structure Envelope1DData where
  c_t1 : ℝ
  c_t2 : ℝ
  σ : ℝ
  δ : ℝ
  Δk : ℝ
  κ : ℝ
  hct1 : 0 < c_t1
  hct2 : 0 < c_t2
  hσ : σ ^ 2 = 1
  hκ : 0 < κ
  A1 : ℝ → ℂ
  A2 : ℝ → ℂ
  dA1t : ℝ → ℂ
  dA2t : ℝ → ℂ
  h_dA1t : ∀ t : ℝ, HasDerivAt A1 (dA1t t) t
  h_dA2t : ∀ t : ℝ, HasDerivAt A2 (dA2t t) t
  h_int_A1_l2 : Integrable (fun t : ℝ => Complex.normSq (A1 t))
  h_int_A2_l2 : Integrable (fun t : ℝ => Complex.normSq (A2 t))
  h_int_A1_l3 : Integrable (fun t : ℝ => ‖A1 t‖ ^ (3 : ℕ))
  h_int_A2_l3 : Integrable (fun t : ℝ => ‖A2 t‖ ^ (3 : ℕ))
  h_int_dA1t : Integrable (fun t : ℝ => Complex.normSq (dA1t t))
  h_int_dA2t : Integrable (fun t : ℝ => Complex.normSq (dA2t t))
  h_int_walkoff : Integrable (fun t : ℝ => (-Complex.I * (δ : ℂ) * star (A2 t) * dA2t t).re)
  h_int_cubic : Integrable (fun t : ℝ => Complex.normSq (A1 t) * ‖A2 t‖)
  h_int_cubic_re : Integrable (fun t : ℝ => (A1 t ^ 2 * star (A2 t)).re)
  h_int_A1_dA1 : Integrable (fun t : ℝ => ‖A1 t‖ * ‖dA1t t‖)
  h_int_A1_A2 : Integrable (fun t : ℝ => ‖A1 t‖ * ‖A2 t‖)
  hM_pos : 0 < mrMass1 A1 A2

/-- Function-level stationary (3+1)D light-bullet elliptic PDE solution at zero walk-off `δ = 0`
(Theorem 5C): classical `C²` solution `(u₁, u₂) : Space3 → ℂ` with finite weighted energy moments,
from which Nehari, transverse Pohozaev, and temporal Pohozaev identities are proved directly. -/
structure StationaryLightBulletPDEData where
  c_perp1 : ℝ
  c_perp2 : ℝ
  c_t1 : ℝ
  c_t2 : ℝ
  κ : ℝ
  μ : ℝ
  Δk : ℝ
  u1 : Space3 → ℂ
  u2 : Space3 → ℂ
  du1 : Fin 3 → Space3 → ℂ
  du2 : Fin 3 → Space3 → ℂ
  d2u1 : Fin 3 → Fin 3 → Space3 → ℂ
  d2u2 : Fin 3 → Fin 3 → Space3 → ℂ
  h_du1 : ∀ i : Fin 3, HasPartialDeriv3 u1 (du1 i) i
  h_du2 : ∀ i : Fin 3, HasPartialDeriv3 u2 (du2 i) i
  h_d2u1 : ∀ i j : Fin 3, HasPartialDeriv3 (du1 i) (d2u1 i j) j
  h_d2u2 : ∀ i j : Fin 3, HasPartialDeriv3 (du2 i) (d2u2 i j) j
  h_sym1 : ∀ i j : Fin 3, ∀ ξ : Space3, d2u1 i j ξ = d2u1 j i ξ
  h_sym2 : ∀ i j : Fin 3, ∀ ξ : Space3, d2u2 i j ξ = d2u2 j i ξ
  h_pde1 : ∀ ξ : Space3,
    -(c_perp1 : ℂ) * (d2u1 0 0 ξ + d2u1 1 1 ξ) - (c_t1 : ℂ) * d2u1 2 2 ξ + (μ : ℂ) * u1 ξ =
      (κ : ℂ) * star (u1 ξ) * u2 ξ
  h_pde2 : ∀ ξ : Space3,
    -(c_perp2 : ℂ) * (d2u2 0 0 ξ + d2u2 1 1 ξ) - (c_t2 : ℂ) * d2u2 2 2 ξ +
      ((2 * μ + Δk : ℝ) : ℂ) * u2 ξ = ((κ / 2 : ℝ) : ℂ) * (u1 ξ) ^ 2
  h_int_u1 : Integrable (fun ξ : Space3 => Complex.normSq (u1 ξ))
  h_int_u2 : Integrable (fun ξ : Space3 => Complex.normSq (u2 ξ))
  h_int_du1 : ∀ i : Fin 3, Integrable (fun ξ : Space3 => Complex.normSq (du1 i ξ))
  h_int_du2 : ∀ i : Fin 3, Integrable (fun ξ : Space3 => Complex.normSq (du2 i ξ))
  h_int_cubic_re : Integrable (fun ξ : Space3 => (u1 ξ ^ 2 * star (u2 ξ)).re)
  h_int_neh1_F : ∀ i : Fin 3, Integrable (fun ξ : Space3 => (star (u1 ξ) * du1 i ξ).re)
  h_int_neh2_F : ∀ i : Fin 3, Integrable (fun ξ : Space3 => (star (u2 ξ) * du2 i ξ).re)
  h_int_neh1_d : ∀ i : Fin 3, Integrable (fun ξ : Space3 => (star (u1 ξ) * d2u1 i i ξ).re)
  h_int_neh2_d : ∀ i : Fin 3, Integrable (fun ξ : Space3 => (star (u2 ξ) * d2u2 i i ξ).re)
  h_int_x_u1 : ∀ j : Fin 3, Integrable (fun ξ : Space3 => ξ j * Complex.normSq (u1 ξ))
  h_int_x_u2 : ∀ j : Fin 3, Integrable (fun ξ : Space3 => ξ j * Complex.normSq (u2 ξ))
  h_int_x_u1_du1 : ∀ j : Fin 3, Integrable (fun ξ : Space3 => ξ j * (star (du1 j ξ) * u1 ξ).re)
  h_int_x_u2_du2 : ∀ j : Fin 3, Integrable (fun ξ : Space3 => ξ j * (star (du2 j ξ) * u2 ξ).re)
  h_int_x_du1 : ∀ j k : Fin 3, Integrable (fun ξ : Space3 => ξ j * Complex.normSq (du1 k ξ))
  h_int_x_du2 : ∀ j k : Fin 3, Integrable (fun ξ : Space3 => ξ j * Complex.normSq (du2 k ξ))
  h_int_x_cross1 : ∀ j k : Fin 3, Integrable (fun ξ : Space3 => ξ j * (star (du1 j ξ) * du1 k ξ).re)
  h_int_x_cross2 : ∀ j k : Fin 3, Integrable (fun ξ : Space3 => ξ j * (star (du2 j ξ) * du2 k ξ).re)
  h_int_x_d2u1 : ∀ j k : Fin 3, Integrable (fun ξ : Space3 => ξ j * (star (du1 j ξ) * d2u1 k k ξ).re)
  h_int_x_d2u2 : ∀ j k : Fin 3, Integrable (fun ξ : Space3 => ξ j * (star (du2 j ξ) * d2u2 k k ξ).re)
  h_int_x_mix1 : ∀ j k : Fin 3, Integrable (fun ξ : Space3 => ξ j * (star (du1 k ξ) * d2u1 j k ξ).re)
  h_int_x_mix2 : ∀ j k : Fin 3, Integrable (fun ξ : Space3 => ξ j * (star (du2 k ξ) * d2u2 j k ξ).re)
  h_int_x_cubic : ∀ j : Fin 3, Integrable (fun ξ : Space3 => ξ j * (u1 ξ ^ 2 * star (u2 ξ)).re)
  h_int_x_dcubic1 : ∀ j : Fin 3,
    Integrable (fun ξ : Space3 => ξ j * (u1 ξ * du1 j ξ * star (u2 ξ)).re)
  h_int_x_dcubic2 : ∀ j : Fin 3,
    Integrable (fun ξ : Space3 => ξ j * (u1 ξ ^ 2 * star (du2 j ξ)).re)

end QuadraticOpticsLaws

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
@[expose] public section
namespace QuadraticOpticsLaws
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
abbrev Space3 : Type := Fin 3 → ℝ
abbrev Space2 : Type := Fin 2 → ℝ
abbrev Vec3 : Type := Fin 3 → ℂ
def vInner {n : ℕ} (u v : Fin n → ℂ) : ℂ := ∑ i : Fin n, star (u i) * v i
def vNormSq {n : ℕ} (u : Fin n → ℂ) : ℝ := ∑ i : Fin n, Complex.normSq (u i)
noncomputable def vNorm {n : ℕ} (u : Fin n → ℂ) : ℝ := Real.sqrt (vNormSq u)
def vecConj {n : ℕ} (u : Fin n → ℂ) : Fin n → ℂ := fun i => star (u i)
def matConj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ := Matrix.of (fun i j => star (A i j))
def matQuadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) : ℂ := vInner u (A.mulVec u)
def matBilinForm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (u : Fin m → ℂ) (v : Fin n → ℂ) : ℂ := vInner u (A.mulVec v)
def matSymQuad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) : ℂ := ∑ i : Fin n, ∑ j : Fin n, u i * A i j * u j
noncomputable def matOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ := sSup { r : ℝ | ∃ u : Fin n → ℂ, vNormSq u = 1 ∧ r = vNorm (A.mulVec u) }
noncomputable def matTakagiRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := sSup { r : ℝ | ∃ u : Fin n → ℂ, vNormSq u = 1 ∧ r = ‖matSymQuad A u‖ }
def chi2Contract (T : Fin 3 → Fin 3 → Fin 3 → ℂ) (u v w : Vec3) : ℂ := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, T k i j * u i * v j * w k
noncomputable def chi2SHGNorm (T : Fin 3 → Fin 3 → Fin 3 → ℂ) : ℝ := sSup { r : ℝ | ∃ u v : Vec3, vNormSq u = 1 ∧ vNormSq v = 1 ∧ r = ‖chi2Contract T u u v‖ }
noncomputable def etaCeiling (Λ : ℝ) : ℝ := (Real.sqrt (1 + Λ) - 1) / (Real.sqrt (1 + Λ) + 1)
noncomputable def shgPabs1 (ω ε₀ : ℝ) (Ω : Set Space3) (eps1_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (E1 : Space3 → Vec3) : ℝ := (ω * ε₀ / 2) * ∫ r in Ω, (matQuadForm (eps1_im r) (E1 r)).re
noncomputable def shgPabs2 (ω ε₀ : ℝ) (Ω : Set Space3) (eps2_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (E2 : Space3 → Vec3) : ℝ := (ω * ε₀) * ∫ r in Ω, (matQuadForm (eps2_im r) (E2 r)).re
noncomputable def shgP1to2 (ω ε₀ : ℝ) (Ω_NL : Set Space3) (chi2_rev : Space3 → Fin 3 → Fin 3 → Fin 3 → ℂ) (E1 E2 : Space3 → Vec3) : ℝ := (ω * ε₀ / 2) * (∫ r in Ω_NL, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, chi2_rev r i k j * star (E1 r i) * star (E1 r j) * E2 r k).im
noncomputable def shgP2from1 (ω ε₀ : ℝ) (Ω_NL : Set Space3) (chi2_fwd : Space3 → Fin 3 → Fin 3 → Fin 3 → ℂ) (E1 E2 : Space3 → Vec3) : ℝ := -(ω * ε₀ / 2) * (∫ r in Ω_NL, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, chi2_fwd r k i j * star (E2 r k) * E1 r i * E1 r j).im
noncomputable def shgVeff1 (Ω_NL : Set Space3) (eps1_min : Space3 → ℝ) (E1 : Space3 → Vec3) : ℝ := (∫ r in Ω_NL, eps1_min r * vNormSq (E1 r)) ^ 2 / (∫ r in Ω_NL, (eps1_min r) ^ 2 * (vNormSq (E1 r)) ^ 2)
def IsCardanoRoot (D u : ℝ) : Prop := 0 < u ∧ u < 1 ∧ D * u ^ 3 + 2 * u - 2 = 0
noncomputable def etaMaxCardano (u : ℝ) : ℝ := 1 - (3 / 2 : ℝ) * u + (1 / 2 : ℝ) * u ^ 2
def HasLowerAbsEigenvalue (Ω : Set Space3) (eps_im : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (eps_min : Space3 → ℝ) : Prop := (∀ r ∈ Ω, 0 ≤ eps_min r) ∧ (∀ r ∈ Ω, ∀ u : Vec3, eps_min r * vNormSq u ≤ (matQuadForm (eps_im r) u).re)
def IsLosslessPermSymm (Ω_NL : Set Space3) (chi2_fwd chi2_rev : Space3 → Fin 3 → Fin 3 → Fin 3 → ℂ) : Prop := (∀ r ∈ Ω_NL, ∀ k i j : Fin 3, chi2_fwd r k i j = chi2_fwd r k j i) ∧ (∀ r ∈ Ω_NL, ∀ k i j : Fin 3, chi2_rev r i k j = star (chi2_fwd r k i j))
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
  h_int_nl_fwd : IntegrableOn (fun r => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, chi2_fwd r k i j * star (E2 r k) * E1 r i * E1 r j) Ω_NL
  h_int_nl_bound : IntegrableOn (fun r => chi2SHGNorm (chi2_fwd r) * vNormSq (E1 r) * vNorm (E2 r)) Ω_NL
  h_poynting1 : P_in = P_rad1 + shgPabs1 ω ε₀ Ω eps1_im E1 + P_TPA1 + shgP1to2 ω ε₀ Ω_NL chi2_rev E1 E2
  h_poynting2 : P_rad2 + shgPabs2 ω ε₀ Ω eps2_im E2 = shgP2from1 ω ε₀ Ω_NL chi2_fwd E1 E2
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
  h_int_cross_bound : IntegrableOn (fun r => matOpNorm (G_p r) * vNorm (E_s r) * vNorm (E_c r)) Ω_NL
  h_bal_s : Φ_in_s = Φ_rad_s + (ε₀ / (2 * ℏ)) * (∫ r in Ω, (matQuadForm (eps_s_im r) (E_s r)).re) + (-(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).im)
  h_bal_c : Φ_rad_c + (ε₀ / (2 * ℏ)) * (∫ r in Ω, (matQuadForm (eps_c_im r) (E_c r)).re) = -(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).im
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
  h_eq1 : -(((κ_i1 + κ_e1 + γ_TPA * Complex.normSq a1 : ℝ) : ℂ) * a1) - (2 * g : ℂ) * star a1 * a2 + (Real.sqrt (2 * κ_e1) : ℂ) * s_in = 0
  h_eq2 : -(((κ_i2 + κ_e2 : ℝ) : ℂ) * a2) + (g : ℂ) * a1 ^ 2 = 0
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
  h_eq_s : -(((κ_is + κ_es : ℝ) : ℂ) * a_s) - Complex.I * (g : ℂ) * a_c + (Real.sqrt (2 * κ_es) : ℂ) * s_in = 0
  h_eq_c : -(((κ_ic + κ_ec : ℝ) : ℂ) * a_c) - Complex.I * (g : ℂ) * a_s = 0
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
  h_eps_real_symm : ∀ r ∈ Ω, eps_im r = matConj (eps_im r) ∧ (eps_im r).IsHermitian ∧ ∀ u : Vec3, 0 ≤ (matQuadForm (eps_im r) u).re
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
  h_homog_balance : P_rad + k0 ^ 2 * (∫ r in Ω, ((matQuadForm (eps_im r) (u r)).re + (matQuadForm (eps_im r) (v r)).re)) + 2 * k0 ^ 2 * (∫ r in Ω_NL, matBilinForm (G_p r) (u r) (v r)).im = 0
structure CanonicalDegenerateQED (N M : ℕ) where
  H0 : Matrix (Fin N) (Fin N) ℂ
  W : Matrix (Fin N) (Fin M) ℂ
  B_abs : Matrix (Fin N) (Fin N) ℂ
  G : Matrix (Fin N) (Fin N) ℂ
  hH0 : H0.IsHermitian
  hB_abs_herm : B_abs.IsHermitian
  hB_abs_psd : ∀ x : Fin N → ℂ, 0 ≤ (matQuadForm B_abs x).re
  hG_symm : Gᵀ = G
  h_range : ∀ x : Fin N → ℂ, B_abs.mulVec x = 0 → Gᴴ.mulVec x = 0
  γ_can : ℝ
  hγ_can : 0 ≤ γ_can
  h_whitened : ∀ x y : Fin N → ℂ, ‖matBilinForm G x y‖ ≤ γ_can * Real.sqrt (matQuadForm B_abs x).re * Real.sqrt (matQuadForm (matConj B_abs) y).re
  q1 : Fin M → ℂ
  q2 : Fin M → ℂ
  hq_unit : (vNormSq q1 + vNormSq q2) / 2 = 1
  u : Fin N → ℂ
  v : Fin N → ℂ
  h_adj1 : (W * Wᴴ + B_abs - Complex.I • H0).mulVec u - Complex.I • (G.mulVec v) = (Real.sqrt 2 : ℂ) • (W.mulVec q1)
  h_adj2 : Complex.I • ((matConj G).mulVec u) + (matConj (W * Wᴴ) + matConj B_abs + Complex.I • matConj H0).mulVec v = (Real.sqrt 2 : ℂ) • ((matConj W).mulVec q2)
noncomputable def degQEDPrefl {N M : ℕ} (S : CanonicalDegenerateQED N M) : ℝ := (vNormSq ((Real.sqrt 2 : ℂ) • (S.Wᴴ.mulVec S.u) - S.q1) + vNormSq ((Real.sqrt 2 : ℂ) • (S.Wᵀ.mulVec S.v) - S.q2)) / 2
def degQEDPabs {N M : ℕ} (S : CanonicalDegenerateQED N M) : ℝ := (matQuadForm S.B_abs S.u).re + (matQuadForm (matConj S.B_abs) S.v).re
noncomputable def degQEDVariance {N M : ℕ} (S : CanonicalDegenerateQED N M) (V_in_e V_in_i : ℝ) : ℝ := V_in_e * degQEDPrefl S + V_in_i * degQEDPabs S
noncomputable def singleModeOPOVarI (κ_e κ_i g n_th : ℝ) : ℝ := ((κ_e - κ_i - g) ^ 2 + 4 * κ_e * κ_i * (2 * n_th + 1)) / (κ_e + κ_i + g) ^ 2
noncomputable def singleModeOPOVarII (κ_e κ_i g n_th : ℝ) : ℝ := (2 * n_th + 1) * (1 - 4 * κ_e * g / (κ_e + κ_i + g) ^ 2)
noncomputable def singleModeThresholdI (r n_th : ℝ) : ℝ := 1 / r + 2 * n_th * (r - 1) / r ^ 2
noncomputable def singleModeThresholdII (r n_th : ℝ) : ℝ := (2 * n_th + 1) / r
noncomputable def eprFloorF (γ v_s v_i : ℝ) : ℝ := 2 * v_s * v_i / (v_s + v_i + Real.sqrt ((v_s - v_i) ^ 2 + 4 * γ ^ 2 * v_s * v_i))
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
  h_whitened : ∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ, ‖matBilinForm G_si x y‖ ≤ γ_ND * Real.sqrt (matQuadForm B_abs_s x).re * Real.sqrt (matQuadForm (matConj B_abs_i) y).re
  φ : ℝ
  q_s : Fin Ms → ℂ
  q_i : Fin Mi → ℂ
  hqs : vNormSq q_s = (Real.cos φ) ^ 2
  hqi : vNormSq q_i = (Real.sin φ) ^ 2
  u_s : Fin Ns → ℂ
  v_i : Fin Ni → ℂ
  h_adj_s : (W_s * W_sᴴ + B_abs_s - Complex.I • H0_s).mulVec u_s - Complex.I • (G_si.mulVec v_i) = (Real.sqrt 2 : ℂ) • (W_s.mulVec q_s)
  h_adj_i : Complex.I • (G_siᴴ.mulVec u_s) + (matConj (W_i * W_iᴴ) + matConj B_abs_i + Complex.I • matConj H0_i).mulVec v_i = (Real.sqrt 2 : ℂ) • ((matConj W_i).mulVec q_i)
noncomputable def ndEPR_Rs {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) : ℝ := vNormSq ((Real.sqrt 2 : ℂ) • (S.W_sᴴ.mulVec S.u_s) - S.q_s)
noncomputable def ndEPR_Ri {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) : ℝ := vNormSq ((Real.sqrt 2 : ℂ) • (S.W_iᵀ.mulVec S.v_i) - S.q_i)
def ndEPR_As {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) : ℝ := 2 * (matQuadForm S.B_abs_s S.u_s).re
def ndEPR_Ai {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) : ℝ := 2 * (matQuadForm (matConj S.B_abs_i) S.v_i).re
noncomputable def ndEPRVarCaseI {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) (v_s v_i : ℝ) : ℝ := (ndEPR_Rs S + ndEPR_Ri S) + v_s * ndEPR_As S + v_i * ndEPR_Ai S
noncomputable def ndEPRVarCaseII {Ns Ms Ni Mi : ℕ} (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) (v_s v_i : ℝ) : ℝ := v_s * (ndEPR_Rs S + ndEPR_As S) + v_i * (ndEPR_Ri S + ndEPR_Ai S)
noncomputable def epsEff (ω_m Δω : ℝ) (eps : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ := ((1 : ℂ) / ((2 : ℂ) * Complex.I * (ω_m : ℂ))) • ((((ω_m : ℂ) + (Δω : ℂ) * Complex.I) • eps) - (((ω_m : ℂ) + (Δω : ℂ) * Complex.I) • eps)ᴴ)
noncomputable def deltaBW (Λ a b : ℝ) : ℝ := ((a + b) / 2) * Real.sqrt Λ
noncomputable def broadbandDrad (Λ a b : ℝ) : ℝ := 1 + (1 - a * b) * Λ - (1 / 4 : ℝ) * (a + b) ^ 2 * Λ ^ 2
noncomputable def etaBWSharp (Λ a b : ℝ) : ℝ := ((1 + a ^ 2) * Λ) / (2 + (1 - a * b) * Λ + 2 * Real.sqrt (broadbandDrad Λ a b))
noncomputable def etaBWClosed (Λ a b : ℝ) : ℝ := (Real.sqrt (1 + (1 + a ^ 2) * Λ) - 1) / (Real.sqrt (1 + (1 + a ^ 2) * Λ) + 1 - 2 * deltaBW Λ a b)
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
  h_pass_s : (∀ r ∈ Ω_dev, Δω / ω_s ≤ eps_eff_s_min r) ∧ (∀ r ∈ Ω_dev, ∀ u : Vec3, eps_eff_s_min r * vNormSq u ≤ (matQuadForm (epsEff ω_s Δω (eps_s r)) u).re)
  h_pass_c : (∀ r ∈ Ω_dev, Δω / ω_c ≤ eps_eff_c_min r) ∧ (∀ r ∈ Ω_dev, ∀ u : Vec3, eps_eff_c_min r * vNormSq u ≤ (matQuadForm (epsEff ω_c Δω (eps_c r)) u).re)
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
  h_int_Z_bound : IntegrableOn (fun r => matOpNorm (G_p r) * vNorm (E_s r) * vNorm (E_c r)) Ω_NL
  h_bal_c : (η_c + φ_rad_c_other) + ((Δω * μ₀ / (2 * ℏ * ω_c)) * (∫ r in Ω_dev, vNormSq (H_c r)) + (ε₀ / (2 * ℏ)) * (∫ r in Ω_dev, (matQuadForm (epsEff ω_c Δω (eps_c r)) (E_c r)).re) + φ_wall_c) = (-(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).im) + (Δω / ω_c) * (-(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).re)
  h_bal_s : 1 - φ_rad_s - ((Δω * μ₀ / (2 * ℏ * ω_s)) * (∫ r in Ω_dev, vNormSq (H_s r)) + (ε₀ / (2 * ℏ)) * (∫ r in Ω_dev, (matQuadForm (epsEff ω_s Δω (eps_s r)) (E_s r)).re) + φ_wall_s) = (-(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).im) - (Δω / ω_s) * (-(ε₀ / (2 * ℏ)) * (∫ r in Ω_NL, matBilinForm (G_p r) (E_c r) (E_s r)).re)
noncomputable def qpmLeffFwd (α1 α2 L : ℝ) : ℝ := if 2 * α1 = α2 then L * Real.exp (-α2 * L) else (Real.exp (-α2 * L) - Real.exp (-2 * α1 * L)) / (2 * α1 - α2)
noncomputable def qpmEtaNorm (η0 α1 α2 L : ℝ) (f : ℝ → ℂ) (Δβ : ℝ) : ℝ := (η0 / L ^ 2) * ‖∫ z in Set.Icc (0 : ℝ) L, f z * Complex.exp ((-(α1 * z + (1 / 2 : ℝ) * α2 * (L - z)) : ℝ) + Complex.I * ((Δβ * z : ℝ) : ℂ))‖ ^ 2
def vecTransverse (v : Vec3) : Vec3 := ![v 0, v 1, 0]
def vecLong (v : Vec3) : ℂ := v 2
def poyntingZDensity (e h : Vec3) : ℂ := e 0 * star (h 1) - e 1 * star (h 0)
def zCross (v : Vec3) : Vec3 := ![-v 1, v 0, 0]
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
  h_eps_reg : ∀ (l : Fin K) (r : Space2), r ∈ Ω_reg l → ∀ b : ℝ, eps_branch b r = ε₀ * (n_reg_fn l (ω_fn b)) ^ 2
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
  h_maxwell_E : ∀ (b : ℝ) (r : Space2), curl_e_branch b r + (Complex.I * (b : ℂ)) • zCross (e_branch b r) = (Complex.I * ((ω_fn b * μ₀ : ℝ) : ℂ)) • h_branch b r
  h_maxwell_H : ∀ (b : ℝ) (r : Space2), curl_h_branch b r + (Complex.I * (b : ℂ)) • zCross (h_branch b r) = -(Complex.I * ((ω_fn b * eps_branch b r : ℝ) : ℂ)) • e_branch b r
  h_curl_duality : ∫ r : Space2, vInner (h_branch β r) (curl_e_branch β r) = ∫ r : Space2, vInner (curl_h_branch β r) (e_branch β r)
  h_curl_duality_de : ∫ r : Space2, vInner (h_branch β r) (dcurl_e r) = ∫ r : Space2, vInner (curl_h_branch β r) (de r)
  h_curl_duality_dh : ∫ r : Space2, vInner (e_branch β r) (dcurl_h r) = ∫ r : Space2, vInner (curl_e_branch β r) (dh r)
  h_div_E : ∫ r : Space2, vInner (vecTransverse (h_branch β r)) (vecTransverse (curl_e_branch β r)) = ∫ r : Space2, star (vecLong (curl_h_branch β r)) * vecLong (e_branch β r)
  h_div_H : ∫ r : Space2, vInner (vecTransverse (e_branch β r)) (vecTransverse (curl_h_branch β r)) = ∫ r : Space2, star (vecLong (curl_e_branch β r)) * vecLong (h_branch β r)
  h_reg_int : ∀ l : Fin K, IntegrableOn (fun r => vNormSq (e_branch β r)) (Ω_reg l)
  h_int_E : Integrable (fun r : Space2 => eps_branch β r * vNormSq (e_branch β r))
  h_int_H : Integrable (fun r : Space2 => μ₀ * vNormSq (h_branch β r))
  h_int_Et : Integrable (fun r : Space2 => eps_branch β r * vNormSq (vecTransverse (e_branch β r)))
  h_int_Ht : Integrable (fun r : Space2 => μ₀ * vNormSq (vecTransverse (h_branch β r)))
  h_int_Ez : Integrable (fun r : Space2 => eps_branch β r * Complex.normSq (vecLong (e_branch β r)))
  h_int_Hz : Integrable (fun r : Space2 => μ₀ * Complex.normSq (vecLong (h_branch β r)))
  h_int_Pz_c : Integrable (fun r : Space2 => poyntingZDensity (e_branch β r) (h_branch β r))
  h_int_h_curle : Integrable (fun r : Space2 => vInner (h_branch β r) (curl_e_branch β r))
  h_int_ht_curlet : Integrable (fun r : Space2 => vInner (vecTransverse (h_branch β r)) (vecTransverse (curl_e_branch β r)))
  h_int_et_curlht : Integrable (fun r : Space2 => vInner (vecTransverse (e_branch β r)) (vecTransverse (curl_h_branch β r)))
  h_int_h_dcurle : Integrable (fun r : Space2 => vInner (h_branch β r) (dcurl_e r))
  h_int_e_dcurlh : Integrable (fun r : Space2 => vInner (e_branch β r) (dcurl_h r))
  h_int_h_zc_de : Integrable (fun r : Space2 => vInner (h_branch β r) (zCross (de r)))
  h_int_e_zc_dh : Integrable (fun r : Space2 => vInner (e_branch β r) (zCross (dh r)))
  h_int_h_dh : Integrable (fun r : Space2 => vInner (h_branch β r) (dh r))
  h_int_e_de : Integrable (fun r : Space2 => (eps_branch β r : ℂ) * vInner (e_branch β r) (de r))
  h_E_pos : 0 < ∫ r : Space2, eps_branch β r * vNormSq (e_branch β r)
noncomputable def wgbElectricEnergy {K : ℕ} (B : WaveguideMaxwellBranch K) : ℝ := ∫ r : Space2, B.eps_branch B.β r * vNormSq (B.e_branch B.β r)
noncomputable def wgbPoyntingPower {K : ℕ} (B : WaveguideMaxwellBranch K) : ℝ := (1 / 2 : ℝ) * ∫ r : Space2, (poyntingZDensity (B.e_branch B.β r) (B.h_branch B.β r)).re
noncomputable def wgbNeff {K : ℕ} (B : WaveguideMaxwellBranch K) : ℝ := B.c_light * B.β / B.ω_fn B.β
noncomputable def wgbGammaE {K : ℕ} (B : WaveguideMaxwellBranch K) (l : Fin K) : ℝ := (B.ε₀ * (B.n_reg_fn l (B.ω_fn B.β)) ^ 2 * (∫ r in B.Ω_reg l, vNormSq (B.e_branch B.β r))) / wgbElectricEnergy B
noncomputable def wgbAlphaDisp {K : ℕ} (B : WaveguideMaxwellBranch K) : ℝ := ∑ l : Fin K, wgbGammaE B l * ((B.n_reg_fn l (B.ω_fn B.β) + B.ω_fn B.β * B.n_reg_deriv l) / B.n_reg_fn l (B.ω_fn B.β))
noncomputable def wgbZetaLong {K : ℕ} (B : WaveguideMaxwellBranch K) : ℝ := ((∫ r : Space2, B.eps_branch B.β r * Complex.normSq (vecLong (B.e_branch B.β r))) + (∫ r : Space2, B.μ₀ * Complex.normSq (vecLong (B.h_branch B.β r)))) / (2 * wgbElectricEnergy B)
noncomputable def wgAeff (Ω_c : Set Space2) (e1 : Space2 → Vec3) : ℝ := (∫ r in Ω_c, vNormSq (e1 r)) ^ 2 / (∫ r in Ω_c, (vNormSq (e1 r)) ^ 2)
noncomputable def wgAeffPerp (Ω_c : Set Space2) (e1 : Space2 → Vec3) : ℝ := (∫ r in Ω_c, vNormSq (vecTransverse (e1 r))) ^ 2 / (∫ r in Ω_c, (vNormSq (vecTransverse (e1 r))) ^ 2)
noncomputable def talentiS3 : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 / Real.pi) ^ ((2 / 3 : ℝ))
noncomputable def constC3 : ℝ := talentiS3 ^ ((3 / 2 : ℝ))
noncomputable def constC1 : ℝ := ((36 : ℝ) / 125) ^ ((1 / 4 : ℝ))
noncomputable def law5Gamma3 (κ J1 J2 : ℝ) : ℝ := min (((2 : ℝ) ^ ((3 / 4 : ℝ)) / (3 * Real.sqrt 3)) * κ * constC3 * J1 ^ (-(1 / 3 : ℝ)) * J2 ^ (-(1 / 6 : ℝ))) ((3 : ℝ) ^ (-(3 / 4 : ℝ)) * κ * constC3 * J1 ^ (-(1 / 2 : ℝ)))
noncomputable def law5Gamma1 (κ ct1 ct2 : ℝ) : ℝ := min (((2 : ℝ) ^ ((7 / 12 : ℝ)) / (3 * Real.sqrt 3)) * κ * constC1 * ct1 ^ (-(1 / 6 : ℝ)) * ct2 ^ (-(1 / 12 : ℝ))) (((3 : ℝ) ^ ((3 / 4 : ℝ)) / (5 : ℝ) ^ ((5 / 4 : ℝ))) * κ * ct1 ^ (-(1 / 4 : ℝ)))
noncomputable def law5Phi3 (Γ3 M K : ℝ) : ℝ := K - Γ3 * M ^ ((3 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ))
noncomputable def law5Phi1 (Γ1 M K : ℝ) : ℝ := K - Γ1 * M ^ ((5 / 4 : ℝ)) * K ^ ((1 / 4 : ℝ))
def IsLaw5UpperRoot3 (Γ3 M E_eff K : ℝ) : Prop := ((3 / 4 : ℝ) * Γ3 * M ^ ((3 / 4 : ℝ))) ^ 4 ≤ K ∧ law5Phi3 Γ3 M K = E_eff
def IsLaw5UpperRoot1 (Γ1 M E_eff K : ℝ) : Prop := ((1 / 4 : ℝ) * Γ1 * M ^ ((5 / 4 : ℝ))) ^ ((4 / 3 : ℝ)) ≤ K ∧ law5Phi1 Γ1 M K = E_eff
noncomputable def law5Kmax3Closed (Γ3 M E_eff : ℝ) : ℝ := 2 * E_eff + (27 / 16 : ℝ) * Γ3 ^ 4 * M ^ 3
noncomputable def law5Kmax1Closed (Γ1 M E_eff : ℝ) : ℝ := 2 * E_eff + (3 / (2 : ℝ) ^ ((4 / 3 : ℝ))) * Γ1 ^ ((4 / 3 : ℝ)) * M ^ ((5 / 3 : ℝ))
def HasPartialDeriv3 (u du : Space3 → ℂ) (i : Fin 3) : Prop := ∀ ξ : Space3, HasDerivAt (fun s : ℝ => u (Function.update ξ i s)) (du ξ) (ξ i)
noncomputable def walkoffGauge3 (c_t2 δ s_sign : ℝ) (A2 : Space3 → ℂ) (ξ : Space3) : ℂ := Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * ξ 2 : ℝ) : ℂ)) * A2 ξ
noncomputable def walkoffGaugeDeriv3 (c_t2 δ s_sign : ℝ) (A2 dA2t : Space3 → ℂ) (ξ : Space3) : ℂ := Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * ξ 2 : ℝ) : ℂ)) * (dA2t ξ + Complex.I * (((s_sign * δ / (2 * c_t2)) : ℝ) : ℂ) * A2 ξ)
noncomputable def walkoffGauge1 (c_t2 δ s_sign : ℝ) (A2 : ℝ → ℂ) (t : ℝ) : ℂ := Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * t : ℝ) : ℂ)) * A2 t
noncomputable def walkoffGaugeDeriv1 (c_t2 δ s_sign : ℝ) (A2 dA2t : ℝ → ℂ) (t : ℝ) : ℂ := Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * t : ℝ) : ℂ)) * (dA2t t + Complex.I * (((s_sign * δ / (2 * c_t2)) : ℝ) : ℂ) * A2 t)
noncomputable def l2Mass3 (u : Space3 → ℂ) : ℝ := ∫ ξ : Space3, Complex.normSq (u ξ)
noncomputable def mrMass3 (A1 A2 : Space3 → ℂ) : ℝ := l2Mass3 A1 + 2 * l2Mass3 A2
noncomputable def cubicInt3 (A1 A2 : Space3 → ℂ) : ℝ := ∫ ξ : Space3, Complex.normSq (A1 ξ) * ‖A2 ξ‖
noncomputable def cubicReInt3 (A1 A2 : Space3 → ℂ) : ℝ := ∫ ξ : Space3, (A1 ξ ^ 2 * star (A2 ξ)).re
noncomputable def ham3 (c_p1 c_p2 c_t1 c_t2 δ Δk κ : ℝ) (A1 A2 dA1x dA1y dA1t dA2x dA2y dA2t : Space3 → ℂ) : ℝ := ∫ ξ : Space3, (c_p1 * (Complex.normSq (dA1x ξ) + Complex.normSq (dA1y ξ)) + c_p2 * (Complex.normSq (dA2x ξ) + Complex.normSq (dA2y ξ)) + c_t1 * Complex.normSq (dA1t ξ) + c_t2 * Complex.normSq (dA2t ξ) + (-Complex.I * (δ : ℂ) * star (A2 ξ) * dA2t ξ).re + Δk * Complex.normSq (A2 ξ) - κ * (A1 ξ ^ 2 * star (A2 ξ)).re)
noncomputable def kin3 (c_p1 c_p2 c_t1 c_t2 δ : ℝ) (A2 dA1x dA1y dA1t dA2x dA2y dA2t : Space3 → ℂ) : ℝ := (c_p1 * l2Mass3 dA1x + c_p2 * l2Mass3 dA2x) + (c_p1 * l2Mass3 dA1y + c_p2 * l2Mass3 dA2y) + (c_t1 * l2Mass3 dA1t + c_t2 * l2Mass3 (walkoffGaugeDeriv3 c_t2 δ 1 A2 dA2t))
noncomputable def mrRms3 (A1 A2 : Space3 → ℂ) (i : Fin 3) (center : ℝ) : ℝ := Real.sqrt ((∫ ξ : Space3, (ξ i - center) ^ 2 * (Complex.normSq (A1 ξ) + 2 * Complex.normSq (A2 ξ))) / mrMass3 A1 A2)
noncomputable def compRms3 (u : Space3 → ℂ) (i : Fin 3) (center : ℝ) : ℝ := Real.sqrt ((∫ ξ : Space3, (ξ i - center) ^ 2 * Complex.normSq (u ξ)) / l2Mass3 u)
noncomputable def l2Mass1 (u : ℝ → ℂ) : ℝ := ∫ t : ℝ, Complex.normSq (u t)
noncomputable def mrMass1 (A1 A2 : ℝ → ℂ) : ℝ := l2Mass1 A1 + 2 * l2Mass1 A2
noncomputable def cubicInt1 (A1 A2 : ℝ → ℂ) : ℝ := ∫ t : ℝ, Complex.normSq (A1 t) * ‖A2 t‖
noncomputable def ham1 (c_t1 c_t2 σ δ Δk κ : ℝ) (A1 A2 dA1t dA2t : ℝ → ℂ) : ℝ := ∫ t : ℝ, ((-σ * c_t1) * Complex.normSq (dA1t t) + (-σ * c_t2) * Complex.normSq (dA2t t) + (-Complex.I * (δ : ℂ) * star (A2 t) * dA2t t).re + Δk * Complex.normSq (A2 t) - κ * (A1 t ^ 2 * star (A2 t)).re)
noncomputable def kin1 (c_t1 c_t2 σ δ : ℝ) (A2 dA1t dA2t : ℝ → ℂ) : ℝ := c_t1 * l2Mass1 dA1t + c_t2 * l2Mass1 (walkoffGaugeDeriv1 c_t2 δ (-σ) A2 dA2t)
noncomputable def mrRms1 (A1 A2 : ℝ → ℂ) (center : ℝ) : ℝ := Real.sqrt ((∫ t : ℝ, (t - center) ^ 2 * (Complex.normSq (A1 t) + 2 * Complex.normSq (A2 t))) / mrMass1 A1 A2)
noncomputable def compRms1 (u : ℝ → ℂ) (center : ℝ) : ℝ := Real.sqrt ((∫ t : ℝ, (t - center) ^ 2 * Complex.normSq (u t)) / l2Mass1 u)
def IsotropicTalentiSobolev3Holds : Prop := ∀ (u dux duy dut : Space3 → ℂ), HasPartialDeriv3 u dux 0 → HasPartialDeriv3 u duy 1 → HasPartialDeriv3 u dut 2 → Integrable (fun ξ : Space3 => Complex.normSq (u ξ)) → Integrable (fun ξ : Space3 => ‖u ξ‖ ^ (6 : ℕ)) → Integrable (fun ξ : Space3 => Complex.normSq (dux ξ) + Complex.normSq (duy ξ) + Complex.normSq (dut ξ)) → (∫ ξ : Space3, ‖u ξ‖ ^ (6 : ℕ)) ^ ((1 / 6 : ℝ)) ≤ talentiS3 * Real.sqrt (∫ ξ : Space3, Complex.normSq (dux ξ) + Complex.normSq (duy ξ) + Complex.normSq (dut ξ))
def IsotropicSzNagyGN1Holds : Prop := ∀ (u du : ℝ → ℂ), (∀ t : ℝ, HasDerivAt u (du t) t) → Integrable (fun t : ℝ => Complex.normSq (u t)) → Integrable (fun t : ℝ => ‖u t‖ ^ (3 : ℕ)) → Integrable (fun t : ℝ => Complex.normSq (du t)) → ∫ t : ℝ, ‖u t‖ ^ (3 : ℕ) ≤ constC1 * (∫ t : ℝ, Complex.normSq (u t)) ^ ((5 / 4 : ℝ)) * (∫ t : ℝ, Complex.normSq (du t)) ^ ((1 / 4 : ℝ))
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
  h_pde1 : ∀ ξ : Space3, -(c_perp1 : ℂ) * (d2u1 0 0 ξ + d2u1 1 1 ξ) - (c_t1 : ℂ) * d2u1 2 2 ξ + (μ : ℂ) * u1 ξ = (κ : ℂ) * star (u1 ξ) * u2 ξ
  h_pde2 : ∀ ξ : Space3, -(c_perp2 : ℂ) * (d2u2 0 0 ξ + d2u2 1 1 ξ) - (c_t2 : ℂ) * d2u2 2 2 ξ + ((2 * μ + Δk : ℝ) : ℂ) * u2 ξ = ((κ / 2 : ℝ) : ℂ) * (u1 ξ) ^ 2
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
  h_int_x_dcubic1 : ∀ j : Fin 3, Integrable (fun ξ : Space3 => ξ j * (u1 ξ * du1 j ξ * star (u2 ξ)).re)
  h_int_x_dcubic2 : ∀ j : Fin 3, Integrable (fun ξ : Space3 => ξ j * (u1 ξ ^ 2 * star (du2 j ξ)).re)

/-- Theorem 1 (compared): Exact 3D Manley–Rowe nonlinear power transfer identity Eq. (49). Assuming `D : SHGMaxwellData` (positive `ω, ε₀`, measurable `Ω_NL ⊆ Ω`, passive lower eigenvalues `h_eps1, h_eps2`, lossless permutation-symmetric `χ⁽²⁾` on `Ω_NL`, integrability fields, and the Appendix A.2 weak `H(curl)` Poynting balances `h_poynting1`, `h_poynting2` derived from Monk 2003, Thms 3.29 & 3.31), proves `P_{2←1} = P_{1→2}`. -/
theorem theorem1_manley_rowe (D : SHGMaxwellData) :
    shgP2from1 D.ω D.ε₀ D.Ω_NL D.chi2_fwd D.E1 D.E2 =
      shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2 := by
  sorry
/-- Theorem 1(1A) (compared): Two-photon-absorption (TPA) depleted-pump SHG ceiling Eq. (7). Assuming `D : SHGMaxwellData`, nonnegative `Λ_TPA` and `chi3_TPA ≥ 0` on `Ω_NL`, integrability `h_int_tpa` and `h_int_prod`, passive TPA power lower bound `h_tpa_lb`, and pointwise material figure-of-merit bound `‖χ⁽²⁾‖_SHG² ≤ (3/2) Λ_TPA χ⁽³⁾''_TPA ε''_{2,min}` on `Ω_NL` (`h_mat`), proves `P_{1→2}² ≤ Λ_TPA P_{TPA,1} P_{abs,2}` and `P_{rad,2} ≤ etaCeiling Λ_TPA * P_in`. -/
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
      D.P_rad2 ≤ etaCeiling Λ_TPA * D.P_in := by
  sorry
/-- Theorem 1(1B) (compared): Optical-breakdown depleted-pump SHG ceiling Eq. (9). Assuming `D : SHGMaxwellData` (including Appendix A.2 Poynting balances `h_poynting1, h_poynting2`), nonnegative `E_bd` and `Λ_bd`, peak fundamental field bound `|E₁(r)| ≤ E_bd` on `Ω_NL` (`h_peak`), integrability `h_int_prod`, and pointwise material bound `‖χ⁽²⁾‖_SHG² E_bd² ≤ 2 Λ_bd ε''_{1,min} ε''_{2,min}` on `Ω_NL` (`h_mat`), proves `P_{1→2}² ≤ Λ_bd P_{abs,1} P_{abs,2}` and `P_{rad,2} ≤ etaCeiling Λ_bd * P_in`. -/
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
      D.P_rad2 ≤ etaCeiling Λ_bd * D.P_in := by
  sorry
/-- Theorem 1(1C) (compared): Loss-weighted participation-volume Cardano ceiling Eq. (11) and universal multiplicative inefficiency floor Eq. (12). Assuming `D : SHGMaxwellData` (including Appendix A.2 Poynting balances), `𝒟 > 0`, `P_in > 0`, positive participation integrals `h_mass_pos` and `h_l4_pos`, integrability `h_int_l4` and `h_int_prod`, and pointwise material bound `h_mat` involving `shgVeff1`, proves `P_{1→2}² ≤ (𝒟 / P_in) P_{abs,1}² P_{abs,2}`, existence and uniqueness of the Cardano root `u*(𝒟) ∈ (0, 1)`, `P_{rad,2} / P_in ≤ etaMaxCardano u* < 1`, and `3 · 2^(-2/3) η^(2/3) 𝒟^(-1/3) ≤ 1 - η`. -/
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
          𝒟 ^ (-(1 / 3 : ℝ)) ≤ 1 - D.P_rad2 / D.P_in := by
  sorry
/-- Theorem 1(1D) (compared): Bilinear 3D quantum frequency conversion (SFG/DFG) photon ceiling Eq. (13). Assuming `Q : QFCMaxwellData` (positive `ε₀, ℏ`, measurable `Ω_NL ⊆ Ω`, passive lower eigenvalues, unseeded Appendix A.6 signal/converted photon balances `h_bal_s`, `h_bal_c`), `Λ_QFC ≥ 0`, integrability `h_int_prod`, and pointwise coupling bound `‖G_p(r)‖_op² ≤ Λ_QFC ε''_{s,min} ε''_{c,min}` on `Ω_NL` (`h_mat`), proves `Φ_{rad,c} ≤ etaCeiling Λ_QFC * Φ_{in,s}`. -/
theorem theorem1D_qfc_ceiling (Q : QFCMaxwellData)
    (Λ_QFC : ℝ) (hΛ : 0 ≤ Λ_QFC)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (Q.eps_s_min r) * vNorm (Q.E_s r) *
        (Real.sqrt (Q.eps_c_min r) * vNorm (Q.E_c r))) Q.Ω_NL)
    (h_mat : ∀ r ∈ Q.Ω_NL,
      matOpNorm (Q.G_p r) ^ 2 ≤ Λ_QFC * Q.eps_s_min r * Q.eps_c_min r) :
    Q.Φ_rad_c ≤ etaCeiling Λ_QFC * Q.Φ_in_s := by
  sorry
/-- Theorem 1(1E) (compared): Exact single-mode doubly resonant cavity saturation for all four conversion ceilings (1A, 1B, 1C, 1D). Assuming positive cavity parameters `(γ_TPA, κ_i1, κ_i2, κ_is, κ_ic, g, a1_sq, as_sq, P_in)` and Cardano root `IsCardanoRoot (g² P_in / (κ_i1² κ_i2)) u_star` for 1C, constructs exact critical-coupling `DoublyResonantSHGCavity` and `BilinearQFCCavity` solutions with zero reflection attaining `etaCeiling Λ_cav` for 1A (with `C.κ_i1 = 0`), 1B (with `C.γ_TPA = 0`), and 1D, and `etaMaxCardano u_star` for 1C (with `C.γ_TPA = 0`). -/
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
       2 * C.κ_ec * Complex.normSq C.a_c = etaCeiling Λ_cav * Complex.normSq C.s_in) := by
  sorry
/-- Theorem 1(1E) (compared): Exterior-incidence strictness obstruction for both quadratic balances (1A, 1B, 1D) and Cardano balances (1C). Assuming `Λ > 0`, `D > 0`, `IsCardanoRoot D u_star`, `P_in > 0`, nonnegative powers `P_rad1, P_rad2, P_loss1, P_abs2`, exact power balances `hbal1, hbal2`, and the bare-real exterior extinction implication `h_rellich : P_rad1 = 0 → P_in = 0` (capturing Colton–Kress 2019 Thm 6.10 combined with Appendix A.7's exterior extinction deduction without Maxwell fields), proves strict inequality `P_rad2 < etaCeiling Λ * P_in` under the quadratic Cauchy–Schwarz bound and `P_rad2 < etaMaxCardano u_star * P_in` under the Cardano bound. -/
theorem theorem1E_exterior_strict
    {Λ D u_star P_in P_rad1 P_rad2 P_1to2 P_loss1 P_abs2 : ℝ}
    (hΛ : 0 < Λ) (hD : 0 < D) (hu : IsCardanoRoot D u_star)
    (hPin : 0 < P_in) (hPr1 : 0 ≤ P_rad1) (hPr2 : 0 ≤ P_rad2)
    (hPl1 : 0 ≤ P_loss1) (hPa2 : 0 ≤ P_abs2)
    (hbal1 : P_in = P_rad1 + P_loss1 + P_1to2)
    (hbal2 : P_rad2 + P_abs2 = P_1to2)
    (h_rellich : P_rad1 = 0 → P_in = 0) :
    (P_1to2 ^ 2 ≤ Λ * P_loss1 * P_abs2 → P_rad2 < etaCeiling Λ * P_in) ∧
    (P_1to2 ^ 2 * P_in ≤ D * P_loss1 ^ 2 * P_abs2 → P_rad2 < etaMaxCardano u_star * P_in) := by
  sorry
/-- Theorem 2(2A) (compared): 3D reciprocal degenerate OPO threshold and isotropic Takagi ratio Eq. (14). Assuming `O : DegenerateOPOContinuum` (positive `k0`, measurable `Ω_NL ⊆ Ω`, real symmetric PSD `ε''` on `Ω`, symmetric `G_p` on `Ω_NL`, integrability fields, and Appendix B.3 homogeneous reactive-elimination balance `h_homog_balance`), `γ_max ≥ 0`, integrability `h_int_prod`, and the single-vector Eq. (14) pointwise Takagi bound `h_local` (`‖uᵀ G_p(r) u‖ ≤ γ_max Re(u† ε''(r) u)` on `Ω_NL`, from which the two-vector anisotropic whitened bilinear bound is proved directly), proves `|P_param| ≤ γ_max P_abs`, `γ_max < 1 → P_rad = 0 ∧ P_abs = 0`, `0 < P_rad + P_abs → 1 ≤ γ_max`, `0 < P_rad → 1 < γ_max`, and for every symmetric `3 × 3` matrix `G_p` and positive scalar `ε_scalar > 0` the isotropic Autonne–Takagi identity `matTakagiRadius G_p / ε_scalar = matOpNorm G_p / ε_scalar`. -/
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
      matTakagiRadius G_p / ε_scalar = matOpNorm G_p / ε_scalar) := by
  sorry
/-- Theorem 2(2B) (compared): Canonical multi-port degenerate macroscopic-QED squeezing floors Eqs. (16)–(17) and thermal extinction threshold. Assuming `S : CanonicalDegenerateQED N M` (Hermitian `H0`, PSD Hermitian `B_abs`, symmetric `G`, global range `h_range`, whitened bound `h_whitened` with `γ_can ≥ 0`, unit-norm ports `hq_unit`, and Appendix B.5 adjoint equations `h_adj1, h_adj2` and output variance model `degQEDVariance`) and thermal occupation `n_th ≥ 0`, proves Case I and Case II variance floors and the necessary squeezing condition `2 n_th < γ_can` in both cases. -/
theorem theorem2B_squeezing_floors {N M : ℕ} (S : CanonicalDegenerateQED N M)
    {n_th : ℝ} (hnth : 0 ≤ n_th) :
    degQEDVariance S 1 (2 * n_th + 1) ≥
        (if S.γ_can ≤ 2 * n_th then 1 else (2 * n_th + 1) / (1 + S.γ_can)) ∧
      degQEDVariance S (2 * n_th + 1) (2 * n_th + 1) ≥ (2 * n_th + 1) / (1 + S.γ_can) ∧
      (degQEDVariance S 1 (2 * n_th + 1) < 1 → 2 * n_th < S.γ_can) ∧
      (degQEDVariance S (2 * n_th + 1) (2 * n_th + 1) < 1 → 2 * n_th < S.γ_can) := by
  sorry
/-- Theorem 2(2B) (compared): Single-mode resonant degenerate OPO optimal out-coupling `κ_e* = κ_i + g`, attainment of `(2 n_th + 1) / (1 + r)` in Cases I and II, exact sign identity for Case I for all `κ_e ≥ 0`, and exact threshold comparison margins for `r = g / κ_i > 1`. Assumes `κ_i > 0`, `g ≥ 0`, `n_th ≥ 0`. -/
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
      singleModeThresholdII r n_th - (2 * n_th + 1) / (1 + r) = (2 * n_th + 1) / (r * (1 + r))) := by
  sorry
/-- Theorem 2(2C) (compared): Non-degenerate two-frequency Duan–Simon EPR entanglement floors Eqs. (21)–(22) and equal-temperature reduction. Assuming `S : CanonicalNonDegenerateEPR Ns Ms Ni Mi` (Hermitian `H0_s, H0_i`, PSD Hermitian `B_abs_s, B_abs_i`, range inclusions `h_range_s, h_range_i`, whitened bound `h_whitened` with `γ_ND ≥ 0`, port weights `hqs, hqi`, and Appendix B.6 adjoint equations `h_adj_s, h_adj_i` and output variances `ndEPRVarCaseI, ndEPRVarCaseII`) and thermal variances `v_s ≥ 1, v_i ≥ 1`, proves equal-weight Case II (`φ = π/4`), arbitrary-weight Case I (`min 1 (eprFloorF γ_ND v_s v_i)`), arbitrary-weight Case II (`eprFloorF γ_ND v_s v_i`), and `eprFloorF γ v v = v / (1 + γ)` for all `γ ≥ 0, v > 0`. -/
theorem theorem2C_epr_floors {Ns Ms Ni Mi : ℕ}
    (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi)
    {v_s v_i : ℝ} (hvs : 1 ≤ v_s) (hvi : 1 ≤ v_i) :
    (S.φ = Real.pi / 4 →
      (v_s + v_i) / (2 * (1 + S.γ_ND)) ≤ ndEPRVarCaseII S v_s v_i) ∧
    min 1 (eprFloorF S.γ_ND v_s v_i) ≤ ndEPRVarCaseI S v_s v_i ∧
    eprFloorF S.γ_ND v_s v_i ≤ ndEPRVarCaseII S v_s v_i ∧
    (∀ {γ v : ℝ}, 0 ≤ γ → 0 < v → eprFloorF γ v v = v / (1 + γ)) := by
  sorry
/-- Theorem 3 (compared): Causal complex-frequency broadband SFG/QFC ceilings Eqs. (26)–(27) and narrowband limit (`a = b = 0`). Assuming `B : BroadbandSFGData` (positive `ω_s, ω_c, Δω, ε₀, μ₀, ℏ`, measurable `Ω_NL ⊆ Ω_dev`, Herglotz–Nevanlinna vacuum-relative passivity `h_pass_s, h_pass_c`, integrability fields, and Appendix C.2 complex-frequency balances `h_bal_s, h_bal_c`), `Λ_BW ≥ 0`, sub-threshold coupling `deltaBW Λ_BW (Δω/ω_c) (Δω/ω_s) < 1`, integrability `h_int_prod`, and pointwise coupling bound `h_mat`, proves `B.η_c ≤ etaBWSharp ≤ etaBWClosed < 1` at the complex frequency (`B.η_c = |S₂₁(i Δω)|²`; the `H^∞(ℂ_+)` Cauchy–Poisson contour inequality Eq. (25) is outside Lean) and the narrowband limit `etaBWSharp Λ_BW 0 0 = etaBWClosed Λ_BW 0 0 = etaCeiling Λ_BW`. -/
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
      (etaBWSharp Λ_BW 0 0 = etaCeiling Λ_BW ∧ etaBWClosed Λ_BW 0 0 = etaCeiling Λ_BW) := by
  sorry
/-- Theorem 3 (compared): Exact algebraic sharpness witness for `etaBWSharp Λ a b` and lossless single-mode coupled-mode (CMT) attainment at optimal port coupling `κ_es = κ_ec = √(Δω² + |g|²)`. Assuming `Λ > 0`, `a > 0`, `b > 0`, `deltaBW Λ a b < 1`, `Δω > 0`, and `g : ℂ`, proves existence of `(φ_s, φ_c, I, R)` saturating the complex-frequency balance equations at `η = etaBWSharp Λ a b ≤ etaBWClosed Λ a b < 1`, and proves `|S₂₁(i Δω)|² = etaCeiling (|g|² / Δω²)`. -/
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
     Complex.normSq S21 = etaCeiling (g2 / Δω ^ 2)) := by
  sorry
/-- Corollary 1 (compared): 3D lossy-waveguide QPM area bound and exact effective-length integral. Assuming `η0 ≥ 0`, `L > 0`, bounded poling modulation `|f(z)| ≤ 1` on `[0, L]` (`hf_le`), integrability `hf_int`, and Plancherel's identity in `Δβ` (`h_plancherel`, Rudin 1987 Thm 9.13), proves `∫_0^L exp(-2 α₁ z - α₂(L-z)) dz = qpmLeffFwd α₁ α₂ L` (both `2α₁ = α₂` and `2α₁ ≠ α₂`), `∫ η_norm(Δβ) d(Δβ) ≤ 2π η0 L_eff^fwd / L²`, and exact lossless uniform equality `2π η0 / L`. -/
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
      (∫ Δβ : ℝ, qpmEtaNorm η0 α1 α2 L f Δβ) = 2 * Real.pi * η0 / L) := by
  sorry
/-- Theorem 4(4A) (compared): Exact 3D vector waveguide equipartition, longitudinal-fraction, Poynting, group-velocity (`v_g = dω/dβ`), and `n_g / n_eff` identities Eqs. (32)–(34). Assuming `B : WaveguideMaxwellBranch K` (a differentiable guided-mode branch solving the multi-region 3D vector waveguide Maxwell equations `h_maxwell_E`, `h_maxwell_H` with `HasDerivAt ω_fn v_g β`, `HasDerivAt (n_reg_fn l) (n_reg_deriv l) ω`, positive indices and group indices, measurable disjoint region cover `Ω_reg`, integrability fields, `h_E_pos`, uninterpreted curl fields `curl_e_branch`, `curl_h_branch`, `dcurl_e`, `dcurl_h`, and five assumed global integration-by-parts dualities `h_curl_duality*`, `h_div_E`, `h_div_H` encapsulating Appendix D Steps 1–4—building on Monk 2003, Ch. 3, and algebraically equivalent modulo `h_maxwell_E`/`h_maxwell_H` and their `β`-derivatives to equipartition, both Poynting pairings, and the variation pairings giving dispersive Hellmann–Feynman), derives electric–magnetic equipartition `∫ μ₀ |h|² = ℰ`, both transverse–longitudinal Poynting pairings, the undivided dispersive Hellmann–Feynman identity `4 P_z = v_g (2 ℰ α)` by differentiating `h_maxwell_E`/`h_maxwell_H` at `β`, and all Theorem 4(4A) conclusions (`ζ ∈ [0, 1]`, `α > 0`, `2 P_z = (c/n_eff)(1 - 2ζ) ℰ`, `v_g = c(1 - 2ζ)/(n_eff α)`, forward/ZGV/backward trichotomy around `ζ = 1/2`, and `n_g / n_eff = α / (1 - 2ζ)` for `ζ ≠ 1/2`). -/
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
        (B.c_light / B.v_g) / wgbNeff B = wgbAlphaDisp B / (1 - 2 * wgbZetaLong B)) := by
  sorry
/-- Theorem 4(4B) (compared): Exact GVM-cancellation identity Eq. (35) and necessary fundamental longitudinal-field floor (inline prose after Eq. (35)). Assuming positive `neff1, neff2, α1, α2`, forward-mode fractions `ζ1, ζ2 ∈ [0, 1/2)`, and group-velocity matching `h_gvm`, proves `(1 - 2 ζ2) / (1 - 2 ζ1) = (neff2 α2) / (neff1 α1)` and `1 - (neff1 α1)/(neff2 α2) ≤ 2 ζ1`. -/
theorem theorem4B_gvm_floor {neff1 neff2 α1 α2 ζ1 ζ2 : ℝ}
    (hn1 : 0 < neff1) (hn2 : 0 < neff2) (hα1 : 0 < α1) (hα2 : 0 < α2)
    (hζ1_nn : 0 ≤ ζ1) (hζ1_lt : ζ1 < 1 / 2) (hζ2_nn : 0 ≤ ζ2) (hζ2_lt : ζ2 < 1 / 2)
    (h_gvm : neff1 * α1 / (1 - 2 * ζ1) = neff2 * α2 / (1 - 2 * ζ2)) :
    (1 - 2 * ζ2) / (1 - 2 * ζ1) = (neff2 * α2) / (neff1 * α1) ∧
      1 - (neff1 * α1) / (neff2 * α2) ≤ 2 * ζ1 := by
  sorry
/-- Theorem 4(4C) (compared): Exact 3D vector nonlinear-overlap ceiling Eq. (36) in both `n_eff` and `n_g` forms. Assuming positive `ω, ε₀, c_light, nc1, nc2, neff1, neff2, α1, α2, ℰ1, ℰ2, Γ1`, `ζ1, ζ2 < 1/2`, `Γ2 ≥ 0`, `d_SHG ≥ 0`, forward Poynting identities `hPz1, hPz2`, measurable core `Ω_c`, pointwise tensor bound `h_d_bound`, core energy normalizations `h_e1_core, h_e2_core`, positive `L⁴` integral `h_e1_l4_pos`, and integrability `h_int_e1_l4, h_int_e2_l2, h_int_prod, h_int_ov`, proves Eq. (36) and its exact equivalence with the `n_g` form. -/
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
        (ng1 ^ 2 * ng2 * Γ1 ^ 2 * Γ2) / (α1 ^ 2 * α2 * A_eff1) := by
  sorry
/-- Theorem 4(4C) (compared): Core dead-longitudinal electric fraction bound `ζ_e ≤ min(Γ_E, 2ζ)` and exact transverse energy identity on `WaveguideMaxwellBranch K`. Assuming `B : WaveguideMaxwellBranch K`, core region index `c_idx : Fin K`, and core transverse/longitudinal integrability `h_int_core_t`, `h_int_core_z`, proves `0 ≤ ζ_e ≤ Γ_{E,c}`, `ζ_e ≤ 2 ζ`, and `∫_{Ω_c} |e_⊥|² = (Γ_{E,c} - ζ_e) ℰ / (ε₀ n_c²)`. -/
theorem theorem4C_transverse_dead_longitudinal {K : ℕ} (B : WaveguideMaxwellBranch K)
    (c_idx : Fin K)
    (h_int_core_t : IntegrableOn (fun r => vNormSq (vecTransverse (B.e_branch B.β r))) (B.Ω_reg c_idx))
    (h_int_core_z : IntegrableOn (fun r => Complex.normSq (vecLong (B.e_branch B.β r))) (B.Ω_reg c_idx)) :
    let ω := B.ω_fn B.β
    let ζ_e := (B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2 *
      ∫ r in B.Ω_reg c_idx, Complex.normSq (vecLong (B.e_branch B.β r))) / wgbElectricEnergy B
    0 ≤ ζ_e ∧ ζ_e ≤ wgbGammaE B c_idx ∧ ζ_e ≤ 2 * wgbZetaLong B ∧
      ∫ r in B.Ω_reg c_idx, vNormSq (vecTransverse (B.e_branch B.β r)) =
        (wgbGammaE B c_idx - ζ_e) * wgbElectricEnergy B / (B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2) := by
  sorry
/-- Theorem 5 (compared): Exact GVM walk-off unitary gauge completion of the square (Step 1, both Regimes 5A and 5B) and closed form `C₃ = S₃^(3/2) = 2 / (3^(3/4) π)`. Assuming `c_t2 > 0`, `s_sign² = 1`, `δ, t : ℝ`, and `A2_val, A2_deriv : ℂ`, proves gauge invariance `|Ã₂|² = |A₂|²`, exact square completion `c_t2 |A₂'|² + Re(-i s_sign δ A₂* A₂') = c_t2 |Ã₂'|² - (δ²/(4 c_t2)) |A₂|²`, and `constC3 = 2 / (3^(3/4) π)`. -/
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
    constC3 = 2 / ((3 : ℝ) ^ ((3 / 4 : ℝ)) * Real.pi) := by
  sorry
/-- Theorem 5(5A) (compared): Full function-level (3+1)D anomalous-dispersion light-bullet bounds Eqs. (39)–(40). Assuming ONLY the cited isotropic 3D sharp Sobolev inequality `hTalenti : IsotropicTalentiSobolev3Holds` (Talenti 1976, Thm 1; Aubin 1976) and a differentiable 3D envelope slice `E : Envelope3DData` (with positive `c_⊥, c_t, κ, mrMass3`), proves directly in Lean: (1) the coupled 3D cubic nonlinear bound `κ I_cubic ≤ Γ₃ M^(3/4) K_δ^(3/4)` via Bochner Hölder interpolation and anisotropic diagonal coordinate rescaling (`J_m = c_{⊥,m} √c_{t,m}`); (2) the exact walk-off-gauged Hamiltonian coercivity inequality `law5Phi3 Γ₃ M K_δ ≤ E_eff`; (3) the universal energy lower bound `-(27/256) Γ₃⁴ M³ ≤ E_eff`, existence and uniqueness of the upper root `K_max^{(3),root}`, and `K_δ ≤ K_root ≤ K_max^{(3)}`; (4) unconditionally (proving 3D Heisenberg–Weyl and Manley–Rowe aggregation in Lean with zero uncertainty axioms) the Manley–Rowe-weighted duration floor Eq. (39) and 3D light-bullet spatiotemporal volume floor Eq. (40) for every `(cx, cy, ct)` with finite second moments. -/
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
            (M / K_root) ^ ((3 / 2 : ℝ)) ≤ wx * wy * τ_MR) := by
  sorry
/-- Theorem 5(5B) (compared): Full function-level 1D guided cascaded-`χ⁽²⁾` pulse-compression bounds Eq. (41). Assuming ONLY the cited isotropic 1D sharp Gagliardo–Nirenberg inequality `hSzNagy : IsotropicSzNagyGN1Holds` (Sz.-Nagy 1941; Weinstein 1983, Thm B) and a differentiable 1D envelope slice `E : Envelope1DData` (with `σ² = 1`, positive `c_t1, c_t2, κ, mrMass1`), proves directly in Lean: (1) the coupled 1D cubic nonlinear bound `κ I_cubic ≤ Γ₁ M^(5/4) K_δ^(1/4)` (proving 1D Agmon unconditionally from Mathlib FTC and `c_{t,m}`-rescaled 1D GN from `hSzNagy`); (2) the exact walk-off-gauged Hamiltonian coercivity inequality `law5Phi1 Γ₁ M K_δ ≤ E_eff`; (3) the universal energy lower bound `-(3 · 2^(1/3)/8) Γ₁^(4/3) M^(5/3) ≤ E_eff`, existence and uniqueness of `K_max^{(1),root}`, and `K_δ ≤ K_root ≤ K_max^{(1)}`; (4) unconditionally (proving 1D Heisenberg–Weyl and Manley–Rowe aggregation in Lean) the Manley–Rowe-weighted 1D duration floor Eq. (41) for every `ct` with finite second moments. -/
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
        (1 / 2 : ℝ) * Real.sqrt (c_tmin * M / K_root) ≤ mrRms1 E.A1 E.A2 ct) := by
  sorry
/-- Theorem 5(5C) (compared): Unconditional function-level (3+1)D stationary light-bullet Nehari, anisotropic transverse/temporal Pohozaev, and exact 2:1 Pohozaev–Virial equipartition Eq. (42) at zero walk-off `δ = 0`. Assuming `S : StationaryLightBulletPDEData` (a classical `C²` solution `(u₁, u₂) : Space3 → ℂ` of the coupled 3D elliptic stationary light-bullet PDE with finite weighted energy moments), proves directly from Mathlib integration by parts (zero external Pohozaev/Nehari hypotheses) the Nehari identity, transverse Pohozaev identity, temporal Pohozaev identity, `K_⊥ = 2 K_t`, `K_⊥ + K_t = μ M₁ + (2μ + Δk) M₂`, `I₃ = (4/3)(K_⊥ + K_t)`, and `H = -(1/3)(K_⊥ + K_t) + Δk M₂`. -/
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
    K_perp + K_t + S.Δk * M2 - I3 = -(1 / 3 : ℝ) * (K_perp + K_t) + S.Δk * M2 := by
  sorry
end QuadraticOpticsLaws

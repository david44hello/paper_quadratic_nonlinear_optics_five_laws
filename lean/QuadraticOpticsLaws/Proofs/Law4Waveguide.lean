-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuadraticOpticsLaws.Proofs.Helpers

/-!
# QuadraticOpticsLaws.Proofs.Law4Waveguide

Complete Lean 4 proofs of Theorem 4 (Laws 4A, 4B, 4C) of
*Five Laws Cap How Well Passive Quadratic Crystals Convert, Squeeze and Compress Light*
(Goel 2026, version 1):
- (4A) Exact 3D vector waveguide Poynting–longitudinal identity `2 P_z = (c / n_eff)(1 - 2 ζ) ℰ`,
  `ζ ∈ [0, 1]`, dispersive derivative `∂(ω ε_ℓ)/∂ω = ε₀ n_ℓ (2 n_{g,ℓ} - n_ℓ)`,
  group-velocity law `v_g = c (1 - 2 ζ) / (n_eff α)`, forward / ZGV / backward-wave trichotomy,
  and group-index identity `n_g / n_eff = α / (1 - 2 ζ)` for `ζ ≠ 1/2`;
- (4B) Exact GVM-cancellation equation and necessary fundamental longitudinal-field floor
  `2 ζ₁ ≥ 1 - (n_{eff,1} α₁) / (n_{eff,2} α₂)` for forward modes;
- (4C) Exact 3D vector nonlinear-overlap ceiling (Eq. (44), both `n_eff` and `n_g` forms)
  and the transverse Type-0 dead-longitudinal-energy ceiling with `ζ_{e,m} ≤ min(Γ_{E,m}, 2 ζ_m)`.
-/

@[expose] public section

namespace QuadraticOpticsLaws

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-! ## 1. Law 4A: Equipartition, Poynting–Longitudinal Identity, and Backward-Wave Trichotomy -/

/-- Exact decomposition `|v|² = |v_⊥|² + |v_z|²` for every `v : Vec3`. -/
lemma vNormSq_transverse_add_long (v : Vec3) :
    vNormSq v = vNormSq (vecTransverse v) + Complex.normSq (vecLong v) := by
  simp [vNormSq, vecTransverse, vecLong, Fin.sum_univ_three]

/-- Exact dispersive derivative `∂/∂ω (ω ε₀ n(ω)²) = ε₀ n(ω) (2 n_g(ω) - n(ω))`
where `n_g(ω) = n(ω) + ω n'(ω)` (Step 4 of Theorem 4). -/
theorem law4A_dispersive_deriv {ε₀ ω n' : ℝ} (n_fn : ℝ → ℝ)
    (hn : HasDerivAt n_fn n' ω) :
    HasDerivAt (fun w : ℝ => w * (ε₀ * (n_fn w) ^ 2))
      (ε₀ * n_fn ω * (2 * (n_fn ω + ω * n') - n_fn ω)) ω := by
  have hsq : HasDerivAt (fun w : ℝ => (n_fn w) ^ 2) (2 * n_fn ω * n') ω := by
    have hmul := hn.mul hn
    convert hmul using 1
    · ext w; exact sq (n_fn w)
    · ring
  have heps : HasDerivAt (fun w : ℝ => ε₀ * (n_fn w) ^ 2) (ε₀ * (2 * n_fn ω * n')) ω :=
    hsq.const_mul ε₀
  have hprod := (hasDerivAt_id ω).mul heps
  convert hprod using 1
  · ext w; rfl
  · simp only [id_eq]; ring

/-- Theorem 4 (4A): Exact Poynting–longitudinal identity, `ζ ∈ [0, 1]`, group-velocity law,
backward-wave trichotomy, and group-index identity (`ζ ≠ 1/2`). -/
theorem law4A_waveguide_identities {K : ℕ} (W : WaveguideModeData K)
    (h_int_et : Integrable (fun r : Space2 => W.eps_fn r * vNormSq (vecTransverse (W.e r))))
    (h_int_ht : Integrable (fun r : Space2 => W.μ₀ * vNormSq (vecTransverse (W.h r))))
    (v_g : ℝ)
    -- Undivided dispersive Hellmann–Feynman energy-velocity identity `4 P_z = v_g (2 ℰ α)`
    -- along a graph-norm differentiable guided branch (Appendix D.4).
    (h_hf : 4 * wgPoyntingPower W = v_g * (2 * wgElectricEnergy W * wgAlphaDisp W)) :
    0 ≤ wgZetaLong W ∧ wgZetaLong W ≤ 1 ∧
      0 < wgAlphaDisp W ∧
      2 * wgPoyntingPower W =
        (W.c_light / wgNeff W) * (1 - 2 * wgZetaLong W) * wgElectricEnergy W ∧
      v_g = W.c_light * (1 - 2 * wgZetaLong W) / (wgNeff W * wgAlphaDisp W) ∧
      (wgZetaLong W < 1 / 2 ↔ 0 < wgPoyntingPower W ∧ 0 < v_g) ∧
      (wgZetaLong W = 1 / 2 ↔ wgPoyntingPower W = 0 ∧ v_g = 0) ∧
      (1 / 2 < wgZetaLong W ↔ wgPoyntingPower W < 0 ∧ v_g < 0) ∧
      (wgZetaLong W ≠ 1 / 2 → (W.c_light / v_g) / wgNeff W = wgAlphaDisp W / (1 - 2 * wgZetaLong W)) := by
  set ℰ := wgElectricEnergy W
  set Pz := wgPoyntingPower W
  set neff := wgNeff W
  set α := wgAlphaDisp W
  set ζ := wgZetaLong W
  have hℰ_pos : 0 < ℰ := W.h_E_pos
  have hneff_pos : 0 < neff := by unfold neff wgNeff; positivity [W.hc, W.hβ, W.hω]
  -- Decompose total electric and magnetic energies into transverse + longitudinal
  have hE_split : ℰ = (∫ r : Space2, W.eps_fn r * vNormSq (vecTransverse (W.e r))) +
      (∫ r : Space2, W.eps_fn r * Complex.normSq (vecLong (W.e r))) := by
    rw [← integral_add h_int_et W.h_int_Ez]
    unfold ℰ wgElectricEnergy
    refine integral_congr_ae (Filter.Eventually.of_forall (fun r => ?_))
    dsimp only; rw [vNormSq_transverse_add_long (W.e r), mul_add]
  have hH_split : ℰ = (∫ r : Space2, W.μ₀ * vNormSq (vecTransverse (W.h r))) +
      (∫ r : Space2, W.μ₀ * Complex.normSq (vecLong (W.h r))) := by
    rw [← integral_add h_int_ht W.h_int_Hz]
    have h1 : (∫ r : Space2, W.μ₀ * vNormSq (W.h r)) = ℰ := W.h_equipartition
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun r => ?_))
    dsimp only; rw [vNormSq_transverse_add_long (W.h r), mul_add]
  -- ζ ∈ [0, 1]
  have hEz_nn : 0 ≤ ∫ r : Space2, W.eps_fn r * Complex.normSq (vecLong (W.e r)) :=
    integral_nonneg (fun r => mul_nonneg (W.heps_nonneg r) (Complex.normSq_nonneg _))
  have hHz_nn : 0 ≤ ∫ r : Space2, W.μ₀ * Complex.normSq (vecLong (W.h r)) :=
    integral_nonneg (fun r => mul_nonneg W.hμ₀.le (Complex.normSq_nonneg _))
  have hEt_nn : 0 ≤ ∫ r : Space2, W.eps_fn r * vNormSq (vecTransverse (W.e r)) :=
    integral_nonneg (fun r => mul_nonneg (W.heps_nonneg r) (vNormSq_nonneg _))
  have hHt_nn : 0 ≤ ∫ r : Space2, W.μ₀ * vNormSq (vecTransverse (W.h r)) :=
    integral_nonneg (fun r => mul_nonneg W.hμ₀.le (vNormSq_nonneg _))
  have hζ_nn : 0 ≤ ζ := div_nonneg (add_nonneg hEz_nn hHz_nn) (by linarith)
  have hζ_le1 : ζ ≤ 1 := by
    unfold ζ wgZetaLong
    rw [div_le_one (by linarith)]
    linarith [hE_split, hH_split]
  -- α > 0 since ∑ Γ_E = 1, each Γ_E ≥ 0, and each n_{g,ℓ} / n_ℓ > 0
  have hsum_Γ : ∑ l : Fin K, wgGammaE W l = 1 := by
    unfold wgGammaE
    rw [← Finset.sum_div, ← W.h_partition_E]
    exact div_self hℰ_pos.ne'
  have hα_pos : 0 < α := by
    unfold α wgAlphaDisp
    have hK_ne : K ≠ 0 := by
      intro h0; subst h0; simp at hsum_Γ
    have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hK_ne⟩, Finset.mem_univ _⟩
    obtain ⟨l0, _, hl0_min⟩ := Finset.exists_min_image Finset.univ
      (fun l : Fin K => W.n_g_reg l / W.n_reg l) hne
    have hmin_pos : 0 < W.n_g_reg l0 / W.n_reg l0 := div_pos (W.hn_g_reg l0) (W.hn_reg l0)
    have hle : (W.n_g_reg l0 / W.n_reg l0) * ∑ l : Fin K, wgGammaE W l ≤
        ∑ l : Fin K, wgGammaE W l * (W.n_g_reg l / W.n_reg l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun l _ => ?_)
      have hΓ_nn : 0 ≤ wgGammaE W l := by
        unfold wgGammaE
        have h_int_nn : 0 ≤ ∫ r in W.Ω_reg l, vNormSq (W.e r) :=
          setIntegral_nonneg (W.h_reg_meas l) (fun _ _ => vNormSq_nonneg _)
        exact div_nonneg (mul_nonneg (mul_nonneg W.hε₀.le (sq_nonneg _)) h_int_nn) hℰ_pos.le
      have := mul_le_mul_of_nonneg_left (hl0_min l (Finset.mem_univ l)) hΓ_nn
      linarith
    rw [hsum_Γ, mul_one] at hle
    linarith
  -- Step 3: Exact Poynting identity `2 P_z = (c / n_eff) (1 - 2 ζ) ℰ`
  have hPz_id : 2 * Pz = (W.c_light / neff) * (1 - 2 * ζ) * ℰ := by
    have hsum_P : 2 * W.β * (2 * Pz) = 2 * W.ω * (1 - 2 * ζ) * ℰ := by
      have hPz_int : 2 * Pz = ∫ r : Space2, (poyntingZDensity (W.e r) (W.h r)).re := by
        unfold Pz wgPoyntingPower; ring
      have h2ζℰ : 2 * ζ * ℰ =
          (∫ r : Space2, W.eps_fn r * Complex.normSq (vecLong (W.e r))) +
          (∫ r : Space2, W.μ₀ * Complex.normSq (vecLong (W.h r))) := by
        unfold ζ wgZetaLong
        rw [show wgElectricEnergy W = ℰ from rfl]
        field_simp [hℰ_pos.ne']
      rw [hPz_int]
      have hadd := congrArg₂ (· + ·) W.h_poynting_E W.h_poynting_H
      linear_combination hadd - W.ω * hE_split - W.ω * hH_split + 2 * W.ω * h2ζℰ
    have hcoeff : W.c_light / neff = W.ω / W.β := by
      unfold neff wgNeff; field_simp [W.hc.ne', W.hβ.ne', W.hω.ne']
    rw [hcoeff]
    field_simp [W.hβ.ne']
    linarith [hsum_P]
  -- Step 4: Exact group velocity `v_g = c (1 - 2 ζ) / (n_eff α)`
  have hvg_id : v_g = W.c_light * (1 - 2 * ζ) / (neff * α) := by
    have h4Pz : 4 * Pz = 2 * (W.c_light / neff) * (1 - 2 * ζ) * ℰ := by linarith [hPz_id]
    have hden_ne : 2 * ℰ * α ≠ 0 := by positivity
    have h1 : v_g * (2 * ℰ * α) = 2 * (W.c_light / neff) * (1 - 2 * ζ) * ℰ := by linarith [h_hf, h4Pz]
    field_simp [hneff_pos.ne', hα_pos.ne', hℰ_pos.ne'] at h1 ⊢
    nlinarith [h1]
  have hpos_Pz_fac : 0 < (W.c_light / neff) * ℰ := by positivity [W.hc]
  have hpos_vg_fac : 0 < W.c_light / (neff * α) := by positivity [W.hc]
  have hPz_rew : Pz = ((W.c_light / neff) * ℰ / 2) * (1 - 2 * ζ) := by linarith [hPz_id]
  have hvg_rew : v_g = (W.c_light / (neff * α)) * (1 - 2 * ζ) := by
    rw [hvg_id]; ring
  refine ⟨hζ_nn, hζ_le1, hα_pos, hPz_id, hvg_id, ?_, ?_, ?_, ?_⟩
  · -- Forward trichotomy: `ζ < 1/2 ↔ P_z > 0 ∧ v_g > 0`
    constructor
    · intro hlt
      have h1 : 0 < 1 - 2 * ζ := by linarith
      exact ⟨by rw [hPz_rew]; positivity, by rw [hvg_rew]; positivity⟩
    · rintro ⟨hPz_pos, _⟩
      rw [hPz_rew] at hPz_pos
      have h1 : 0 < 1 - 2 * ζ := pos_of_mul_pos_right hPz_pos (by positivity)
      linarith
  · -- ZGV trichotomy: `ζ = 1/2 ↔ P_z = 0 ∧ v_g = 0`
    constructor
    · intro heq
      have h0 : 1 - 2 * ζ = 0 := by linarith
      exact ⟨by rw [hPz_rew, h0, mul_zero], by rw [hvg_rew, h0, mul_zero]⟩
    · rintro ⟨hPz0, _⟩
      rw [hPz_rew] at hPz0
      rcases mul_eq_zero.mp hPz0 with hbad | h0
      · linarith [show 0 < (W.c_light / neff) * ℰ / 2 by positivity]
      · linarith
  · -- Backward trichotomy: `1/2 < ζ ↔ P_z < 0 ∧ v_g < 0`
    constructor
    · intro hgt
      have hneg : 1 - 2 * ζ < 0 := by linarith
      exact ⟨by rw [hPz_rew]; exact mul_neg_of_pos_of_neg (by positivity) hneg,
             by rw [hvg_rew]; exact mul_neg_of_pos_of_neg hpos_vg_fac hneg⟩
    · rintro ⟨hPz_neg, _⟩
      rw [hPz_rew] at hPz_neg
      have hneg : 1 - 2 * ζ < 0 := neg_of_mul_neg_right hPz_neg (by positivity)
      linarith
  · -- Group-index identity `n_g / n_eff = α / (1 - 2 ζ)` for `ζ ≠ 1/2`
    intro hne
    have h1m2_ne : 1 - 2 * ζ ≠ 0 := by intro h; apply hne; linarith
    have hvg_ne : v_g ≠ 0 := by
      rw [hvg_rew]; exact mul_ne_zero hpos_vg_fac.ne' h1m2_ne
    rw [hvg_id]
    field_simp [W.hc.ne', hneff_pos.ne', hα_pos.ne', h1m2_ne, hvg_ne]

/-! ## 2. Law 4B: Exact GVM-Cancellation Confinement / Longitudinal-Field Budget Floor -/

/-- Theorem 4 (4B): For two forward modes (`ζ₁, ζ₂ ∈ [0, 1/2)`), exact group-velocity
matching `n_{g,1} = n_{g,2}` requires `(1 - 2 ζ₂)/(1 - 2 ζ₁) = (n_{eff,2} α₂)/(n_{eff,1} α₁)`
and hence the necessary fundamental longitudinal-field floor
`2 ζ₁ ≥ 1 - (n_{eff,1} α₁) / (n_{eff,2} α₂)`. -/
theorem law4B_gvm_floor {neff1 neff2 α1 α2 ζ1 ζ2 : ℝ}
    (hn1 : 0 < neff1) (hn2 : 0 < neff2) (hα1 : 0 < α1) (hα2 : 0 < α2)
    (_hζ1_nn : 0 ≤ ζ1) (hζ1_lt : ζ1 < 1 / 2) (hζ2_nn : 0 ≤ ζ2) (hζ2_lt : ζ2 < 1 / 2)
    (h_gvm : neff1 * α1 / (1 - 2 * ζ1) = neff2 * α2 / (1 - 2 * ζ2)) :
    (1 - 2 * ζ2) / (1 - 2 * ζ1) = (neff2 * α2) / (neff1 * α1) ∧
      1 - (neff1 * α1) / (neff2 * α2) ≤ 2 * ζ1 := by
  have h1m1 : 0 < 1 - 2 * ζ1 := by linarith
  have h1m2 : 0 < 1 - 2 * ζ2 := by linarith
  have hcross : neff1 * α1 * (1 - 2 * ζ2) = neff2 * α2 * (1 - 2 * ζ1) := by
    field_simp [h1m1.ne', h1m2.ne'] at h_gvm
    linarith
  have hratio : (1 - 2 * ζ2) / (1 - 2 * ζ1) = (neff2 * α2) / (neff1 * α1) := by
    field_simp [h1m1.ne', hn1.ne', hα1.ne']
    linarith [hcross]
  have hle1 : 1 - 2 * ζ2 ≤ 1 := by linarith
  have h1m1_le : 1 - 2 * ζ1 ≤ (neff1 * α1) / (neff2 * α2) := by
    rw [le_div_iff₀ (mul_pos hn2 hα2)]
    have := mul_le_mul_of_nonneg_left hle1 (mul_pos hn1 hα1).le
    linarith [hcross]
  exact ⟨hratio, by linarith⟩

/-! ## 3. Law 4C: Exact 3D Vector Nonlinear-Overlap & Transverse Dead-Longitudinal Ceilings -/

/-- Theorem 4 (4C): Exact 3D vector nonlinear-overlap ceiling (Eq. (44), in both `n_eff` and `n_g`
forms) directly on 2D Bochner integrals over the nonlinear core `Ω_c`. -/
theorem law4C_nonlinear_overlap_ceiling
    {ω ε₀ c_light nc1 nc2 neff1 neff2 α1 α2 ζ1 ζ2 ℰ1 ℰ2 Γ1 Γ2 Pz1 Pz2 d_SHG : ℝ}
    (hω : 0 < ω) (hε₀ : 0 < ε₀) (hc : 0 < c_light)
    (hnc1 : 0 < nc1) (hnc2 : 0 < nc2)
    (hneff1 : 0 < neff1) (hneff2 : 0 < neff2)
    (hα1 : 0 < α1) (hα2 : 0 < α2)
    (hζ1 : ζ1 < 1 / 2) (hζ2 : ζ2 < 1 / 2)
    (hℰ1 : 0 < ℰ1) (hℰ2 : 0 < ℰ2) (hΓ1 : 0 < Γ1) (_hΓ2 : 0 ≤ Γ2) (_hd : 0 ≤ d_SHG)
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
  dsimp only
  have h1m1 : 0 < 1 - 2 * ζ1 := by linarith
  have h1m2 : 0 < 1 - 2 * ζ2 := by linarith
  have hPz1_pos : 0 < Pz1 := by rw [hPz1]; positivity
  have hPz2_pos : 0 < Pz2 := by rw [hPz2]; positivity
  have hI1_pos : 0 < ∫ r in Ω_c, vNormSq (e1 r) := by rw [h_e1_core]; positivity
  have hAeff_pos : 0 < wgAeff Ω_c e1 := div_pos (sq_pos_of_pos hI1_pos) h_e1_l4_pos
  -- Integral Cauchy–Schwarz on `Ω_c`
  have h_ov_le : ‖∫ r in Ω_c, chi2Contract (d_tensor r) (e1 r) (e1 r) (vecConj (e2 r))‖ ≤
      d_SHG * ∫ r in Ω_c, vNormSq (e1 r) * vNorm (e2 r) := by
    rw [← integral_const_mul]
    refine le_trans (norm_integral_le_integral_norm _)
      (setIntegral_mono_on h_int_ov.norm (h_int_prod.const_mul d_SHG) hΩ_c ?_)
    intro r hr
    have h1 := chi2Contract_le_shgNorm (d_tensor r) (e1 r) (vecConj (e2 r))
    rw [vNorm_vecConj] at h1
    have h2 := mul_le_mul_of_nonneg_right (h_d_bound r hr) (mul_nonneg (vNormSq_nonneg (e1 r)) (vNorm_nonneg (e2 r)))
    linarith
  have hcs := integral_mul_sq_le h_int_e1_l4
    (h_int_e2_l2.congr (Filter.Eventually.of_forall (fun r => (vNorm_sq (e2 r)).symm))) h_int_prod
  have hcs' : (∫ r in Ω_c, vNormSq (e1 r) * vNorm (e2 r)) ^ 2 ≤
      (∫ r in Ω_c, vNormSq (e1 r) ^ 2) * (∫ r in Ω_c, vNormSq (e2 r)) := by
    simpa only [vNorm_sq] using hcs
  have h_ov_sq : ‖∫ r in Ω_c, chi2Contract (d_tensor r) (e1 r) (e1 r) (vecConj (e2 r))‖ ^ 2 ≤
      d_SHG ^ 2 * ((∫ r in Ω_c, vNormSq (e1 r) ^ 2) * (∫ r in Ω_c, vNormSq (e2 r))) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) h_ov_le 2
    rw [mul_pow] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hcs' (sq_nonneg d_SHG))
  -- Replace `∫ |e₁|⁴` by `(∫ |e₁|²)² / A_eff1`
  have h_l4_eq : ∫ r in Ω_c, vNormSq (e1 r) ^ 2 = (∫ r in Ω_c, vNormSq (e1 r)) ^ 2 / wgAeff Ω_c e1 := by
    unfold wgAeff
    field_simp [hI1_pos.ne', h_e1_l4_pos.ne']
  constructor
  · have hmul := mul_le_mul_of_nonneg_left h_ov_sq
      (by positivity : 0 ≤ (ω ^ 2 * ε₀ ^ 2) / (4 * Pz1 ^ 2 * Pz2))
    refine le_trans hmul ?_
    rw [h_l4_eq, h_e1_core, h_e2_core, hPz1, hPz2]
    have heq :
        ω ^ 2 * ε₀ ^ 2 / (4 * (c_light * (1 - 2 * ζ1) * ℰ1 / (2 * neff1)) ^ 2 *
          (c_light * (1 - 2 * ζ2) * ℰ2 / (2 * neff2))) *
        (d_SHG ^ 2 * (((Γ1 * ℰ1 / (ε₀ * nc1 ^ 2)) ^ 2 / wgAeff Ω_c e1) *
          (Γ2 * ℰ2 / (ε₀ * nc2 ^ 2)))) =
        2 * ω ^ 2 * d_SHG ^ 2 / (ε₀ * c_light ^ 3 * nc1 ^ 4 * nc2 ^ 2) *
          (neff1 ^ 2 * neff2 * Γ1 ^ 2 * Γ2) / ((1 - 2 * ζ1) ^ 2 * (1 - 2 * ζ2) * wgAeff Ω_c e1) := by
      field_simp [hε₀.ne', hc.ne', hnc1.ne', hnc2.ne', hneff1.ne', hneff2.ne',
        h1m1.ne', h1m2.ne', hℰ1.ne', hℰ2.ne', hAeff_pos.ne']
      ring
    linarith
  · field_simp [hε₀.ne', hc.ne', hnc1.ne', hnc2.ne', hneff1.ne', hneff2.ne',
      hα1.ne', hα2.ne', h1m1.ne', h1m2.ne', hAeff_pos.ne']

/-- Theorem 4 (4C) — Core-only longitudinal electric fraction bound `ζ_{e,m} ≤ min(Γ_{E,m}, 2 ζ_m)`
and exact transverse energy identity `∫_{Ω_c} |e_⊥|² = (Γ_{E,m} - ζ_{e,m}) ℰ_m / (ε₀ n_c²)`. -/
theorem law4C_transverse_dead_longitudinal {K : ℕ} (W : WaveguideModeData K) (c_idx : Fin K)
    (hΩ_meas : MeasurableSet (W.Ω_reg c_idx))
    (heps_core : ∀ r ∈ W.Ω_reg c_idx, W.eps_fn r = W.ε₀ * (W.n_reg c_idx) ^ 2)
    (h_int_core_t : IntegrableOn (fun r => vNormSq (vecTransverse (W.e r))) (W.Ω_reg c_idx))
    (h_int_core_z : IntegrableOn (fun r => Complex.normSq (vecLong (W.e r))) (W.Ω_reg c_idx)) :
    let ζ_e := (W.ε₀ * (W.n_reg c_idx) ^ 2 * ∫ r in W.Ω_reg c_idx, Complex.normSq (vecLong (W.e r))) /
      wgElectricEnergy W
    0 ≤ ζ_e ∧ ζ_e ≤ wgGammaE W c_idx ∧ ζ_e ≤ 2 * wgZetaLong W ∧
      ∫ r in W.Ω_reg c_idx, vNormSq (vecTransverse (W.e r)) =
        (wgGammaE W c_idx - ζ_e) * wgElectricEnergy W / (W.ε₀ * (W.n_reg c_idx) ^ 2) := by
  dsimp only
  set ℰ := wgElectricEnergy W
  have hℰ_pos : 0 < ℰ := W.h_E_pos
  have hcn_pos : 0 < W.ε₀ * (W.n_reg c_idx) ^ 2 := mul_pos W.hε₀ (sq_pos_of_pos (W.hn_reg c_idx))
  set Iz := ∫ r in W.Ω_reg c_idx, Complex.normSq (vecLong (W.e r))
  set It := ∫ r in W.Ω_reg c_idx, vNormSq (vecTransverse (W.e r))
  set Iall := ∫ r in W.Ω_reg c_idx, vNormSq (W.e r)
  have hsplit : Iall = It + Iz := by
    unfold Iall It Iz
    rw [← integral_add h_int_core_t h_int_core_z]
    exact setIntegral_congr_fun hΩ_meas (fun r _ => vNormSq_transverse_add_long (W.e r))
  have hIt_nn : 0 ≤ It := setIntegral_nonneg hΩ_meas (fun r _ => vNormSq_nonneg _)
  have hIz_nn : 0 ≤ Iz := setIntegral_nonneg hΩ_meas (fun r _ => Complex.normSq_nonneg _)
  set ζ_e := (W.ε₀ * (W.n_reg c_idx) ^ 2 * Iz) / ℰ
  have hζe_nn : 0 ≤ ζ_e := div_nonneg (mul_nonneg hcn_pos.le hIz_nn) hℰ_pos.le
  have hζe_le_Γ : ζ_e ≤ wgGammaE W c_idx := by
    unfold ζ_e wgGammaE
    apply div_le_div_of_nonneg_right _ hℰ_pos.le
    exact mul_le_mul_of_nonneg_left (by linarith [hsplit]) hcn_pos.le
  have hζe_le_2ζ : ζ_e ≤ 2 * wgZetaLong W := by
    unfold ζ_e wgZetaLong
    have hHz_nn : 0 ≤ ∫ r : Space2, W.μ₀ * Complex.normSq (vecLong (W.h r)) :=
      integral_nonneg (fun r => mul_nonneg W.hμ₀.le (Complex.normSq_nonneg _))
    have hEz_le : W.ε₀ * (W.n_reg c_idx) ^ 2 * Iz ≤
        ∫ r : Space2, W.eps_fn r * Complex.normSq (vecLong (W.e r)) := by
      have h1 : W.ε₀ * (W.n_reg c_idx) ^ 2 * Iz =
          ∫ r in W.Ω_reg c_idx, W.eps_fn r * Complex.normSq (vecLong (W.e r)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun hΩ_meas (fun r hr => by rw [heps_core r hr])
      rw [h1]
      exact setIntegral_le_integral W.h_int_Ez
        (Filter.Eventually.of_forall (fun r => mul_nonneg (W.heps_nonneg r) (Complex.normSq_nonneg _)))
    have hrew : 2 * (((∫ r : Space2, W.eps_fn r * Complex.normSq (vecLong (W.e r))) +
        (∫ r : Space2, W.μ₀ * Complex.normSq (vecLong (W.h r)))) / (2 * ℰ)) =
        ((∫ r : Space2, W.eps_fn r * Complex.normSq (vecLong (W.e r))) +
         (∫ r : Space2, W.μ₀ * Complex.normSq (vecLong (W.h r)))) / ℰ := by
      field_simp [hℰ_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hℰ_pos.le
  have hIt_eq : It = (wgGammaE W c_idx - ζ_e) * ℰ / (W.ε₀ * (W.n_reg c_idx) ^ 2) := by
    unfold ζ_e wgGammaE
    rw [show wgElectricEnergy W = ℰ from rfl]
    change It = ((W.ε₀ * W.n_reg c_idx ^ 2 * Iall) / ℰ - (W.ε₀ * W.n_reg c_idx ^ 2 * Iz) / ℰ) *
      ℰ / (W.ε₀ * W.n_reg c_idx ^ 2)
    field_simp [hℰ_pos.ne', W.hε₀.ne', (W.hn_reg c_idx).ne']
    linarith [hsplit]
  exact ⟨hζe_nn, hζe_le_Γ, hζe_le_2ζ, hIt_eq⟩

/-- Theorem 4 (4C) — Transverse-only `d_⊥` overlap ceiling (Eq. (45)) with dead-longitudinal
suppression `(Γ_{E,m} - ζ_{e,m})` and transverse participation area `A_{eff,1,⊥}`:
immediate specialization of `law4C_nonlinear_overlap_ceiling` to `vecTransverse ∘ e1`, `vecTransverse ∘ e2`. -/
theorem law4C_transverse_overlap_ceiling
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
        ((1 - 2 * ζ1) ^ 2 * (1 - 2 * ζ2) * A_eff1_perp) := by
  exact (law4C_nonlinear_overlap_ceiling hω hε₀ hc hnc1 hnc2 hneff1 hneff2 hα1 hα2 hζ1 hζ2
    hℰ1 hℰ2 hΓ1_pos hΓ2_nn hd hPz1 hPz2 Ω_c hΩ_c
    (fun r => vecTransverse (e1 r)) (fun r => vecTransverse (e2 r))
    d_tensor h_d_bound h_e1_perp h_e2_perp h_e1_l4_pos h_int_e1_l4 h_int_e2_l2 h_int_prod h_int_ov).1

/-! ## 4. Equipartition, Poynting Pairings, & Dispersive Hellmann–Feynman on `WaveguideMaxwellBranch` -/

lemma vInner_zCross_antisymm (u v : Vec3) :
    vInner (zCross u) v + vInner u (zCross v) = 0 := by
  simp [vInner, zCross, Fin.sum_univ_three]

lemma vInner_zCross_eq_poynting (e h : Vec3) :
    vInner h (zCross e) = poyntingZDensity e h := by
  simp [vInner, zCross, poyntingZDensity, Fin.sum_univ_three]
  ring

lemma vInner_zCross_transverse_E (e h : Vec3) :
    vInner (vecTransverse h) (vecTransverse (zCross e)) = poyntingZDensity e h := by
  simp [vInner, vecTransverse, zCross, poyntingZDensity, Fin.sum_univ_three]
  ring

lemma vInner_zCross_transverse_H (e h : Vec3) :
    vInner (vecTransverse e) (vecTransverse (zCross h)) = -star (poyntingZDensity e h) := by
  simp [vInner, vecTransverse, zCross, poyntingZDensity, Fin.sum_univ_three]
  ring

lemma vecTransverse_add (u v : Vec3) : vecTransverse (u + v) = vecTransverse u + vecTransverse v := by
  ext i; fin_cases i <;> simp [vecTransverse]

lemma vecTransverse_smul (c : ℂ) (v : Vec3) : vecTransverse (c • v) = c • vecTransverse v := by
  ext i; fin_cases i <;> simp [vecTransverse]

/-- Helper: finite-union partition integral of `f` over `⋃ l : Fin K, Ω_reg l = univ`. -/
lemma integral_eq_sum_setIntegral_partition {K : ℕ} (Ω_reg : Fin K → Set Space2)
    (hmeas : ∀ l : Fin K, MeasurableSet (Ω_reg l))
    (hdisj : Pairwise (fun l₁ l₂ : Fin K => Disjoint (Ω_reg l₁) (Ω_reg l₂)))
    (hcover : ⋃ l : Fin K, Ω_reg l = Set.univ)
    {f : Space2 → ℝ} (hf : Integrable f) :
    (∫ r : Space2, f r) = ∑ l : Fin K, ∫ r in Ω_reg l, f r := by
  have h1 : (∫ r : Space2, f r) = ∫ r in (⋃ l ∈ (Finset.univ : Finset (Fin K)), Ω_reg l), f r := by
    have huniv : (⋃ l ∈ (Finset.univ : Finset (Fin K)), Ω_reg l) = Set.univ := by
      simpa using hcover
    rw [huniv, setIntegral_univ]
  rw [h1]
  exact integral_biUnion_finset (Finset.univ : Finset (Fin K)) (fun l _ => hmeas l)
    (fun l₁ _ l₂ _ hne => hdisj hne) (fun l _ => hf.integrableOn)

/-- Derivation of Appendix D Steps 2, 3, and 4 from `WaveguideMaxwellBranch`:
given uninterpreted curl fields and the five assumed global integration-by-parts dualities
of Appendix D Steps 1–4, derives electric–magnetic equipartition (`∫ μ₀ |h|² = ℰ`),
both Poynting–`ζ` pairings, the undivided dispersive Hellmann–Feynman identity
`4 P_z = v_g (2 ℰ α)` with `v_g = dω/dβ` and `n_{g,ℓ} = n_ℓ + ω n_ℓ'`, and all
conclusions of Theorem 4(4A). -/
theorem law4A_waveguide_branch_identities {K : ℕ} (B : WaveguideMaxwellBranch K) :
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
  set ω := B.ω_fn B.β
  set e := B.e_branch B.β
  set h := B.h_branch B.β
  set ce := B.curl_e_branch B.β
  set ch := B.curl_h_branch B.β
  set eps := B.eps_branch B.β
  -- Regionwise permittivity nonnegativity & energy partition
  have heps_nn : ∀ r : Space2, 0 ≤ eps r := by
    intro r
    have hmem : r ∈ ⋃ l : Fin K, B.Ω_reg l := by rw [B.h_reg_cover]; trivial
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmem
    rw [show eps r = B.ε₀ * (B.n_reg_fn l ω) ^ 2 from B.h_eps_reg l r hl B.β]
    positivity [B.hε₀]
  have hpart_E : (∫ r : Space2, eps r * vNormSq (e r)) =
      ∑ l : Fin K, B.ε₀ * (B.n_reg_fn l ω) ^ 2 * ∫ r in B.Ω_reg l, vNormSq (e r) := by
    rw [integral_eq_sum_setIntegral_partition B.Ω_reg B.h_reg_meas B.h_reg_disj B.h_reg_cover B.h_int_E]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (B.h_reg_meas l) (fun r hr => by
      rw [B.h_eps_reg l r hr B.β])
  -- Step 2: PROVE Equipartition `∫ μ₀ |h|² = ∫ ε |e|²` from Maxwell + curl duality!
  have h_equip : (∫ r : Space2, B.μ₀ * vNormSq (h r)) = ∫ r : Space2, eps r * vNormSq (e r) := by
    have hE_pair : ∀ r : Space2,
        vInner (h r) (ce r) + (Complex.I * (B.β : ℂ)) * poyntingZDensity (e r) (h r) =
          (Complex.I * (ω : ℂ)) * ((B.μ₀ * vNormSq (h r) : ℝ) : ℂ) := by
      intro r
      have h1 := congrArg (vInner (h r)) (B.h_maxwell_E B.β r)
      rw [vInner_add_right, vInner_smul_right, vInner_smul_right, vInner_zCross_eq_poynting,
        vInner_self] at h1
      convert h1 using 1
      push_cast; ring
    have hH_pair : ∀ r : Space2,
        vInner (ch r) (e r) =
          (Complex.I * (ω : ℂ)) * ((eps r * vNormSq (e r) : ℝ) : ℂ) -
            (Complex.I * (B.β : ℂ)) * poyntingZDensity (e r) (h r) := by
      intro r
      have hch_eq : ch r = -(Complex.I * ((ω * eps r : ℝ) : ℂ)) • e r -
          (Complex.I * (B.β : ℂ)) • zCross (h r) := by
        have h1 := B.h_maxwell_H B.β r
        exact eq_sub_of_add_eq h1
      rw [hch_eq, vInner_sub_left, vInner_smul_left, vInner_smul_left, vInner_self]
      have hzc : vInner (zCross (h r)) (e r) = -poyntingZDensity (e r) (h r) := by
        have h1 := vInner_zCross_antisymm (h r) (e r)
        have h2 := vInner_zCross_eq_poynting (e r) (h r)
        linear_combination h1 - h2
      rw [hzc]
      simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    have hint1 : (∫ r : Space2, vInner (h r) (ce r)) +
        (Complex.I * (B.β : ℂ)) * ∫ r : Space2, poyntingZDensity (e r) (h r) =
        (Complex.I * (ω : ℂ)) * ((∫ r : Space2, B.μ₀ * vNormSq (h r) : ℝ) : ℂ) := by
      have h1 := congrArg (fun f : Space2 → ℂ => ∫ r : Space2, f r) (funext hE_pair)
      have hPz_mul : Integrable (fun r : Space2 => (Complex.I * (B.β : ℂ)) * poyntingZDensity (e r) (h r)) :=
        B.h_int_Pz_c.const_mul _
      rw [integral_add B.h_int_h_curle hPz_mul,
        integral_const_mul, integral_const_mul,
        show (∫ r : Space2, ((B.μ₀ * vNormSq (h r) : ℝ) : ℂ)) = ((∫ r : Space2, B.μ₀ * vNormSq (h r) : ℝ) : ℂ) from
          Complex.ofRealCLM.integral_comp_comm B.h_int_H] at h1
      exact h1
    have hint2 : (∫ r : Space2, vInner (ch r) (e r)) =
        (Complex.I * (ω : ℂ)) * ((∫ r : Space2, eps r * vNormSq (e r) : ℝ) : ℂ) -
        (Complex.I * (B.β : ℂ)) * ∫ r : Space2, poyntingZDensity (e r) (h r) := by
      have h1 := congrArg (fun f : Space2 → ℂ => ∫ r : Space2, f r) (funext hH_pair)
      have hiE : Integrable (fun r : Space2 => (Complex.I * (ω : ℂ)) * ((eps r * vNormSq (e r) : ℝ) : ℂ)) :=
        B.h_int_E.ofReal.const_mul _
      have hPz_mul : Integrable (fun r : Space2 => (Complex.I * (B.β : ℂ)) * poyntingZDensity (e r) (h r)) :=
        B.h_int_Pz_c.const_mul _
      rw [integral_sub hiE hPz_mul,
        integral_const_mul, integral_const_mul,
        show (∫ r : Space2, ((eps r * vNormSq (e r) : ℝ) : ℂ)) = ((∫ r : Space2, eps r * vNormSq (e r) : ℝ) : ℂ) from
          Complex.ofRealCLM.integral_comp_comm B.h_int_E] at h1
      exact h1
    have hcomb : (Complex.I * (ω : ℂ)) * ((∫ r : Space2, B.μ₀ * vNormSq (h r) : ℝ) : ℂ) =
        (Complex.I * (ω : ℂ)) * ((∫ r : Space2, eps r * vNormSq (e r) : ℝ) : ℂ) := by
      have hd := B.h_curl_duality
      linear_combination -hint1 + hd + hint2
    have hIω_ne : (Complex.I * (ω : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr B.hω_pos.ne')
    have hEqC := mul_left_cancel₀ hIω_ne hcomb
    exact Complex.ofReal_injective hEqC
  -- Step 3: PROVE BOTH Poynting–`ζ` pairings (`h_poynting_E` and `h_poynting_H`)!
  have h_poynting_E :
      B.β * ∫ r : Space2, (poyntingZDensity (e r) (h r)).re =
        ω * ((∫ r : Space2, B.μ₀ * vNormSq (vecTransverse (h r))) -
             (∫ r : Space2, eps r * Complex.normSq (vecLong (e r)))) := by
    have hpt : ∀ r : Space2,
        vInner (vecTransverse (h r)) (vecTransverse (ce r)) +
          (Complex.I * (B.β : ℂ)) * poyntingZDensity (e r) (h r) =
        (Complex.I * (ω : ℂ)) * ((B.μ₀ * vNormSq (vecTransverse (h r)) : ℝ) : ℂ) := by
      intro r
      have h1 := congrArg (fun v => vInner (vecTransverse (h r)) (vecTransverse v)) (B.h_maxwell_E B.β r)
      rw [vecTransverse_add, vecTransverse_smul, vecTransverse_smul, vInner_add_right,
        vInner_smul_right, vInner_smul_right, vInner_zCross_transverse_E, vInner_self] at h1
      convert h1 using 1; push_cast; ring
    have hlong : ∀ r : Space2,
        star (vecLong (ch r)) * vecLong (e r) =
          (Complex.I * (ω : ℂ)) * ((eps r * Complex.normSq (vecLong (e r)) : ℝ) : ℂ) := by
      intro r
      have h1 := congrArg vecLong (B.h_maxwell_H B.β r)
      simp [vecLong, zCross] at h1
      have hch2 : ch r 2 = -(Complex.I * ((ω * eps r : ℝ) : ℂ)) * e r 2 := by simpa [ch, ω, eps, e] using h1
      change star (ch r 2) * e r 2 = _
      rw [hch2]
      simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      have hns : ((starRingEnd ℂ) (e r 2) * e r 2) = ((Complex.normSq (e r 2) : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc -(-Complex.I * ↑(ω * eps r)) * (starRingEnd ℂ) (e r 2) * e r 2
          = Complex.I * ↑(ω * eps r) * ((starRingEnd ℂ) (e r 2) * e r 2) := by ring
        _ = (Complex.I * (ω : ℂ)) * ((eps r * Complex.normSq (vecLong (e r)) : ℝ) : ℂ) := by
            rw [hns]; simp only [vecLong]; push_cast; ring
    have hint1 := congrArg (fun f : Space2 → ℂ => ∫ r : Space2, f r) (funext hpt)
    have hPz_mul : Integrable (fun r : Space2 => (Complex.I * (B.β : ℂ)) * poyntingZDensity (e r) (h r)) :=
      B.h_int_Pz_c.const_mul _
    rw [integral_add B.h_int_ht_curlet hPz_mul,
      integral_const_mul, integral_const_mul,
      show (∫ r : Space2, ((B.μ₀ * vNormSq (vecTransverse (h r)) : ℝ) : ℂ)) =
        ((∫ r : Space2, B.μ₀ * vNormSq (vecTransverse (h r)) : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm B.h_int_Ht, B.h_div_E] at hint1
    have hint2 : (∫ r : Space2, star (vecLong (ch r)) * vecLong (e r)) =
        (Complex.I * (ω : ℂ)) * ((∫ r : Space2, eps r * Complex.normSq (vecLong (e r)) : ℝ) : ℂ) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hlong), integral_const_mul,
        show (∫ r : Space2, ((eps r * Complex.normSq (vecLong (e r)) : ℝ) : ℂ)) =
          ((∫ r : Space2, eps r * Complex.normSq (vecLong (e r)) : ℝ) : ℂ) from
          Complex.ofRealCLM.integral_comp_comm B.h_int_Ez]
    rw [hint2] at hint1
    have him := congrArg Complex.im hint1
    have hre_int : (∫ r : Space2, poyntingZDensity (e r) (h r)).re =
        ∫ r : Space2, (poyntingZDensity (e r) (h r)).re :=
      (Complex.reCLM.integral_comp_comm B.h_int_Pz_c).symm
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero] at him
    rw [hre_int] at him
    linarith
  have h_poynting_H :
      B.β * ∫ r : Space2, (poyntingZDensity (e r) (h r)).re =
        ω * ((∫ r : Space2, eps r * vNormSq (vecTransverse (e r))) -
             (∫ r : Space2, B.μ₀ * Complex.normSq (vecLong (h r)))) := by
    have hpt : ∀ r : Space2,
        vInner (vecTransverse (e r)) (vecTransverse (ch r)) -
          (Complex.I * (B.β : ℂ)) * star (poyntingZDensity (e r) (h r)) =
        -(Complex.I * (ω : ℂ)) * ((eps r * vNormSq (vecTransverse (e r)) : ℝ) : ℂ) := by
      intro r
      have h1 := congrArg (fun v => vInner (vecTransverse (e r)) (vecTransverse v)) (B.h_maxwell_H B.β r)
      rw [vecTransverse_add, vecTransverse_smul, vecTransverse_smul, vInner_add_right,
        vInner_smul_right, vInner_smul_right, vInner_zCross_transverse_H, vInner_self] at h1
      convert h1 using 1 <;> (push_cast; ring)
    have hlong : ∀ r : Space2,
        star (vecLong (ce r)) * vecLong (h r) =
          -(Complex.I * (ω : ℂ)) * ((B.μ₀ * Complex.normSq (vecLong (h r)) : ℝ) : ℂ) := by
      intro r
      have h1 := congrArg vecLong (B.h_maxwell_E B.β r)
      simp [vecLong, zCross] at h1
      have hce2 : ce r 2 = (Complex.I * ((ω * B.μ₀ : ℝ) : ℂ)) * h r 2 := by simpa [ce, ω, h] using h1
      change star (ce r 2) * h r 2 = _
      rw [hce2]
      simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      have hns : ((starRingEnd ℂ) (h r 2) * h r 2) = ((Complex.normSq (h r 2) : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc -Complex.I * ↑(ω * B.μ₀) * (starRingEnd ℂ) (h r 2) * h r 2
          = -Complex.I * ↑(ω * B.μ₀) * ((starRingEnd ℂ) (h r 2) * h r 2) := by ring
        _ = -(Complex.I * (ω : ℂ)) * ((B.μ₀ * Complex.normSq (vecLong (h r)) : ℝ) : ℂ) := by
            rw [hns]; simp only [vecLong]; push_cast; ring
    have hint1 := congrArg (fun f : Space2 → ℂ => ∫ r : Space2, f r) (funext hpt)
    have hconj_int : Integrable (fun r : Space2 => star (poyntingZDensity (e r) (h r))) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp B.h_int_Pz_c
    have hconj_mul : Integrable (fun r : Space2 =>
        (Complex.I * (B.β : ℂ)) * star (poyntingZDensity (e r) (h r))) := hconj_int.const_mul _
    rw [integral_sub B.h_int_et_curlht hconj_mul,
      integral_const_mul, integral_const_mul,
      show (∫ r : Space2, ((eps r * vNormSq (vecTransverse (e r)) : ℝ) : ℂ)) =
        ((∫ r : Space2, eps r * vNormSq (vecTransverse (e r)) : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm B.h_int_Et, B.h_div_H] at hint1
    have hint2 : (∫ r : Space2, star (vecLong (ce r)) * vecLong (h r)) =
        -(Complex.I * (ω : ℂ)) * ((∫ r : Space2, B.μ₀ * Complex.normSq (vecLong (h r)) : ℝ) : ℂ) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hlong), integral_const_mul,
        show (∫ r : Space2, ((B.μ₀ * Complex.normSq (vecLong (h r)) : ℝ) : ℂ)) =
          ((∫ r : Space2, B.μ₀ * Complex.normSq (vecLong (h r)) : ℝ) : ℂ) from
          Complex.ofRealCLM.integral_comp_comm B.h_int_Hz]
    rw [hint2] at hint1
    have hre_conj : (∫ r : Space2, star (poyntingZDensity (e r) (h r))).re =
        ∫ r : Space2, (poyntingZDensity (e r) (h r)).re := by
      have hc := (Complex.reCLM.integral_comp_comm hconj_int).symm
      rw [Complex.reCLM_apply] at hc
      rw [hc]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun r => ?_))
      simp only [Complex.reCLM_apply, Complex.star_def, Complex.conj_re]
    have him := congrArg Complex.im hint1
    simp only [Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero] at him
    rw [hre_conj] at him
    linarith
  -- Step 4: PROVE Undivided Dispersive Hellmann–Feynman `4 P_z = v_g * (2 ℰ α)` by differentiating Maxwell at `β`!
  -- First differentiate `h_maxwell_E` and `h_maxwell_H` pointwise at `β` using `HasDerivAt.unique` + `law4A_dispersive_deriv`!
  have hd_maxwell_E : ∀ r : Space2,
      B.dcurl_e r + Complex.I • zCross (e r) + (Complex.I * (B.β : ℂ)) • zCross (B.de r) =
        (Complex.I * ((B.v_g * B.μ₀ : ℝ) : ℂ)) • h r + (Complex.I * ((ω * B.μ₀ : ℝ) : ℂ)) • B.dh r := by
    intro r; ext i
    have hL : HasDerivAt
        (fun b => B.curl_e_branch b r i + (Complex.I * (b : ℂ)) * zCross (B.e_branch b r) i)
        (B.dcurl_e r i + Complex.I * zCross (e r) i + (Complex.I * (B.β : ℂ)) * zCross (B.de r) i) B.β := by
      have hzc : HasDerivAt (fun b => zCross (B.e_branch b r) i) (zCross (B.de r) i) B.β := by
        fin_cases i
        · have hneg := (B.h_de r 1).neg
          have hf : (-(fun b => B.e_branch b r 1)) = (fun b => zCross (B.e_branch b r) 0) := by
            ext b; simp [Pi.neg_apply, zCross]
          rwa [hf] at hneg
        · simpa [zCross] using B.h_de r 0
        · simpa [zCross] using hasDerivAt_const B.β (0 : ℂ)
      have hb : HasDerivAt (fun b : ℝ => Complex.I * (b : ℂ)) Complex.I B.β := by
        have h1 : HasDerivAt (fun b : ℝ => (b : ℂ)) ((1 : ℝ) : ℂ) B.β := (hasDerivAt_id' B.β).ofReal_comp
        have h2 := h1.const_mul Complex.I
        have hv : Complex.I * ((1 : ℝ) : ℂ) = Complex.I := by simp
        rwa [hv] at h2
      have hprod := hb.mul hzc
      have hsum := (B.h_dcurl_e r i).add hprod
      have hfun : ((fun b => B.curl_e_branch b r i) +
          ((fun b : ℝ => Complex.I * (b : ℂ)) * (fun b => zCross (B.e_branch b r) i))) =
          (fun b => B.curl_e_branch b r i + (Complex.I * (b : ℂ)) * zCross (B.e_branch b r) i) := rfl
      have hval : B.dcurl_e r i + (Complex.I * zCross (e r) i + Complex.I * (B.β : ℂ) * zCross (B.de r) i) =
          B.dcurl_e r i + Complex.I * zCross (e r) i + (Complex.I * (B.β : ℂ)) * zCross (B.de r) i := by ring
      rwa [hfun, hval] at hsum
    have hR : HasDerivAt
        (fun b => (Complex.I * ((B.ω_fn b * B.μ₀ : ℝ) : ℂ)) * B.h_branch b r i)
        ((Complex.I * ((B.v_g * B.μ₀ : ℝ) : ℂ)) * h r i +
          (Complex.I * ((ω * B.μ₀ : ℝ) : ℂ)) * B.dh r i) B.β := by
      have hωμ : HasDerivAt (fun b : ℝ => Complex.I * ((B.ω_fn b * B.μ₀ : ℝ) : ℂ))
          (Complex.I * ((B.v_g * B.μ₀ : ℝ) : ℂ)) B.β :=
        ((B.hω_deriv.mul_const B.μ₀).ofReal_comp).const_mul Complex.I
      have hm := hωμ.mul (B.h_dh r i)
      have hfun : ((fun b : ℝ => Complex.I * ((B.ω_fn b * B.μ₀ : ℝ) : ℂ)) *
          (fun b => B.h_branch b r i)) =
          (fun b => (Complex.I * ((B.ω_fn b * B.μ₀ : ℝ) : ℂ)) * B.h_branch b r i) := rfl
      rwa [hfun] at hm
    have heq_fn : (fun b => B.curl_e_branch b r i + (Complex.I * (b : ℂ)) * zCross (B.e_branch b r) i) =
        (fun b => (Complex.I * ((B.ω_fn b * B.μ₀ : ℝ) : ℂ)) * B.h_branch b r i) := by
      ext b; exact congrFun (B.h_maxwell_E b r) i
    rw [heq_fn] at hL
    have hu := hL.unique hR
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hu
  -- Define pointwise dispersive weight `deps_dω r = ∂_ω(ω ε_ℓ)` on each region `Ω_ℓ`
  have hex_reg : ∀ r : Space2, ∃ l : Fin K, r ∈ B.Ω_reg l := fun r =>
    Set.mem_iUnion.mp (by rw [B.h_reg_cover]; trivial)
  let deps_dω : Space2 → ℝ := fun r =>
    let l := Classical.choose (hex_reg r)
    B.ε₀ * B.n_reg_fn l ω * (2 * (B.n_reg_fn l ω + ω * B.n_reg_deriv l) - B.n_reg_fn l ω)
  have hdeps_on : ∀ (l : Fin K) (r : Space2), r ∈ B.Ω_reg l →
      deps_dω r = B.ε₀ * B.n_reg_fn l ω * (2 * (B.n_reg_fn l ω + ω * B.n_reg_deriv l) - B.n_reg_fn l ω) := by
    intro l r hr
    dsimp only [deps_dω]
    have hch := Classical.choose_spec (hex_reg r)
    have heq : Classical.choose (hex_reg r) = l := by
      by_contra hne
      exact Set.disjoint_left.mp (B.h_reg_disj hne) hch hr
    rw [heq]
  have hd_maxwell_H : ∀ r : Space2,
      B.dcurl_h r + Complex.I • zCross (h r) + (Complex.I * (B.β : ℂ)) • zCross (B.dh r) =
        -(Complex.I * ((B.v_g * deps_dω r : ℝ) : ℂ)) • e r -
          (Complex.I * ((ω * eps r : ℝ) : ℂ)) • B.de r := by
    intro r
    obtain ⟨l, hl⟩ := hex_reg r
    have hdωε : HasDerivAt (fun b : ℝ => B.ω_fn b * B.eps_branch b r) (B.v_g * deps_dω r) B.β := by
      have h1 := (law4A_dispersive_deriv (ε₀ := B.ε₀) (B.n_reg_fn l) (B.hn_reg_deriv l)).comp B.β B.hω_deriv
      have hfun : ((fun w : ℝ => w * (B.ε₀ * (B.n_reg_fn l w) ^ 2)) ∘ B.ω_fn) =
          (fun b : ℝ => B.ω_fn b * B.eps_branch b r) := by
        ext b; simp only [Function.comp_apply, B.h_eps_reg l r hl b]
      rw [hfun, show B.ε₀ * B.n_reg_fn l (B.ω_fn B.β) *
          (2 * (B.n_reg_fn l (B.ω_fn B.β) + B.ω_fn B.β * B.n_reg_deriv l) - B.n_reg_fn l (B.ω_fn B.β)) =
          deps_dω r from (hdeps_on l r hl).symm, mul_comm] at h1
      exact h1
    ext i
    have hL : HasDerivAt
        (fun b => B.curl_h_branch b r i + (Complex.I * (b : ℂ)) * zCross (B.h_branch b r) i)
        (B.dcurl_h r i + Complex.I * zCross (h r) i + (Complex.I * (B.β : ℂ)) * zCross (B.dh r) i) B.β := by
      have hzc : HasDerivAt (fun b => zCross (B.h_branch b r) i) (zCross (B.dh r) i) B.β := by
        fin_cases i
        · have hneg := (B.h_dh r 1).neg
          have hf : (-(fun b => B.h_branch b r 1)) = (fun b => zCross (B.h_branch b r) 0) := by
            ext b; simp [Pi.neg_apply, zCross]
          rwa [hf] at hneg
        · simpa [zCross] using B.h_dh r 0
        · simpa [zCross] using hasDerivAt_const B.β (0 : ℂ)
      have hb : HasDerivAt (fun b : ℝ => Complex.I * (b : ℂ)) Complex.I B.β := by
        have h1 : HasDerivAt (fun b : ℝ => (b : ℂ)) ((1 : ℝ) : ℂ) B.β := (hasDerivAt_id' B.β).ofReal_comp
        have h2 := h1.const_mul Complex.I
        have hv : Complex.I * ((1 : ℝ) : ℂ) = Complex.I := by simp
        rwa [hv] at h2
      have hsum := (B.h_dcurl_h r i).add (hb.mul hzc)
      have hfun : ((fun b => B.curl_h_branch b r i) +
          ((fun b : ℝ => Complex.I * (b : ℂ)) * (fun b => zCross (B.h_branch b r) i))) =
          (fun b => B.curl_h_branch b r i + (Complex.I * (b : ℂ)) * zCross (B.h_branch b r) i) := rfl
      have hval : B.dcurl_h r i + (Complex.I * zCross (h r) i + Complex.I * (B.β : ℂ) * zCross (B.dh r) i) =
          B.dcurl_h r i + Complex.I * zCross (h r) i + (Complex.I * (B.β : ℂ)) * zCross (B.dh r) i := by ring
      rwa [hfun, hval] at hsum
    have hR : HasDerivAt
        (fun b => -(Complex.I * ((B.ω_fn b * B.eps_branch b r : ℝ) : ℂ)) * B.e_branch b r i)
        (-(Complex.I * ((B.v_g * deps_dω r : ℝ) : ℂ)) * e r i -
          (Complex.I * ((ω * eps r : ℝ) : ℂ)) * B.de r i) B.β := by
      have hωε : HasDerivAt (fun b : ℝ => -(Complex.I * ((B.ω_fn b * B.eps_branch b r : ℝ) : ℂ)))
          (-(Complex.I * ((B.v_g * deps_dω r : ℝ) : ℂ))) B.β :=
        (hdωε.ofReal_comp.const_mul Complex.I).neg
      have hm := hωε.mul (B.h_de r i)
      have hfun : ((fun b : ℝ => -(Complex.I * ((B.ω_fn b * B.eps_branch b r : ℝ) : ℂ))) *
          (fun b => B.e_branch b r i)) =
          (fun b => -(Complex.I * ((B.ω_fn b * B.eps_branch b r : ℝ) : ℂ)) * B.e_branch b r i) := rfl
      have hval : -(Complex.I * ((B.v_g * deps_dω r : ℝ) : ℂ)) * e r i +
          -(Complex.I * ((ω * eps r : ℝ) : ℂ)) * B.de r i =
          -(Complex.I * ((B.v_g * deps_dω r : ℝ) : ℂ)) * e r i -
            (Complex.I * ((ω * eps r : ℝ) : ℂ)) * B.de r i := by ring
      rwa [hfun, hval] at hm
    have heq_fn : (fun b => B.curl_h_branch b r i + (Complex.I * (b : ℂ)) * zCross (B.h_branch b r) i) =
        (fun b => -(Complex.I * ((B.ω_fn b * B.eps_branch b r : ℝ) : ℂ)) * B.e_branch b r i) := by
      ext b; simpa [Pi.neg_apply, neg_smul] using congrFun (B.h_maxwell_H b r) i
    rw [heq_fn] at hL
    have hu := hL.unique hR
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, neg_mul] using hu
  -- Compute `∫ deps_dω |e|² = ∑_ℓ ε₀ n_ℓ (2 n_{g,ℓ} - n_ℓ) ∫_{Ω_ℓ} |e|²`
  have hdeps_int : Integrable (fun r : Space2 => deps_dω r * vNormSq (e r)) := by
    rw [← integrableOn_univ, ← B.h_reg_cover]
    have hfin : (⋃ l : Fin K, B.Ω_reg l) = ⋃ l ∈ (Finset.univ : Finset (Fin K)), B.Ω_reg l := by simp
    rw [hfin]
    refine integrableOn_finset_iUnion.mpr (fun l _ => ?_)
    have h1 : IntegrableOn (fun r =>
        (B.ε₀ * B.n_reg_fn l ω * (2 * (B.n_reg_fn l ω + ω * B.n_reg_deriv l) - B.n_reg_fn l ω)) *
          vNormSq (e r)) (B.Ω_reg l) :=
      (B.h_reg_int l).const_mul _
    exact IntegrableOn.congr_fun h1 (fun r hr => by rw [hdeps_on l r hr]) (B.h_reg_meas l)
  have hpart_dE : (∫ r : Space2, deps_dω r * vNormSq (e r)) =
      ∑ l : Fin K, B.ε₀ * B.n_reg_fn l ω *
        (2 * (B.n_reg_fn l ω + ω * B.n_reg_deriv l) - B.n_reg_fn l ω) *
        ∫ r in B.Ω_reg l, vNormSq (e r) := by
    rw [integral_eq_sum_setIntegral_partition B.Ω_reg B.h_reg_meas B.h_reg_disj B.h_reg_cover hdeps_int]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (B.h_reg_meas l) (fun r hr => by rw [hdeps_on l r hr])
  -- Pair `hd_maxwell_E` with `h`, pair `hd_maxwell_H` with `e`, use curl self-adjointness, and subtract!
  have h_hf : 4 * wgbPoyntingPower B = B.v_g * (2 * wgbElectricEnergy B * wgbAlphaDisp B) := by
    have hE1 : ∀ r : Space2,
        vInner (h r) (B.dcurl_e r) + Complex.I * poyntingZDensity (e r) (h r) +
          (Complex.I * (B.β : ℂ)) * vInner (h r) (zCross (B.de r)) =
        (Complex.I * (B.v_g : ℂ)) * ((B.μ₀ * vNormSq (h r) : ℝ) : ℂ) +
          (Complex.I * ((ω * B.μ₀ : ℝ) : ℂ)) * vInner (h r) (B.dh r) := by
      intro r
      have h1 := congrArg (vInner (h r)) (hd_maxwell_E r)
      rw [vInner_add_right, vInner_add_right, vInner_add_right,
        vInner_smul_right, vInner_smul_right, vInner_smul_right, vInner_smul_right,
        vInner_zCross_eq_poynting, vInner_self] at h1
      convert h1 using 1; push_cast; ring
    have hE2 : ∀ r : Space2,
        vInner (ch r) (B.de r) =
          (Complex.I * (ω : ℂ)) * ((eps r : ℂ) * vInner (e r) (B.de r)) -
            (Complex.I * (B.β : ℂ)) * vInner (h r) (zCross (B.de r)) := by
      intro r
      have hch_eq : ch r = -(Complex.I * ((ω * eps r : ℝ) : ℂ)) • e r -
          (Complex.I * (B.β : ℂ)) • zCross (h r) := eq_sub_of_add_eq (B.h_maxwell_H B.β r)
      rw [hch_eq, vInner_sub_left, vInner_smul_left, vInner_smul_left]
      have hzc := vInner_zCross_antisymm (h r) (B.de r)
      have hzc' : vInner (zCross (h r)) (B.de r) = -vInner (h r) (zCross (B.de r)) :=
        eq_neg_of_add_eq_zero_left hzc
      rw [hzc']
      simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    have hH1 : ∀ r : Space2,
        vInner (e r) (B.dcurl_h r) - Complex.I * star (poyntingZDensity (e r) (h r)) +
          (Complex.I * (B.β : ℂ)) * vInner (e r) (zCross (B.dh r)) =
        -(Complex.I * (B.v_g : ℂ)) * ((deps_dω r * vNormSq (e r) : ℝ) : ℂ) -
          (Complex.I * (ω : ℂ)) * ((eps r : ℂ) * vInner (e r) (B.de r)) := by
      intro r
      have h1 := congrArg (vInner (e r)) (hd_maxwell_H r)
      rw [vInner_add_right, vInner_add_right, vInner_sub_right,
        vInner_smul_right, vInner_smul_right, vInner_smul_right, vInner_smul_right,
        vInner_self] at h1
      have hzc_eh : vInner (e r) (zCross (h r)) = -star (poyntingZDensity (e r) (h r)) := by
        simpa [vecTransverse, zCross, vInner, poyntingZDensity, Fin.sum_univ_three] using
          vInner_zCross_transverse_H (e r) (h r)
      rw [hzc_eh] at h1
      convert h1 using 1 <;> (push_cast; ring)
    have hH2 : ∀ r : Space2,
        vInner (ce r) (B.dh r) =
          -(Complex.I * ((ω * B.μ₀ : ℝ) : ℂ)) * vInner (h r) (B.dh r) -
            (Complex.I * (B.β : ℂ)) * vInner (e r) (zCross (B.dh r)) := by
      intro r
      have hce_eq : ce r = (Complex.I * ((ω * B.μ₀ : ℝ) : ℂ)) • h r -
          (Complex.I * (B.β : ℂ)) • zCross (e r) := eq_sub_of_add_eq (B.h_maxwell_E B.β r)
      rw [hce_eq, vInner_sub_left, vInner_smul_left, vInner_smul_left]
      have hzc' : vInner (zCross (e r)) (B.dh r) = -vInner (e r) (zCross (B.dh r)) :=
        eq_neg_of_add_eq_zero_left (vInner_zCross_antisymm (e r) (B.dh r))
      rw [hzc']
      simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    -- Integrate all four identities
    have hconj_int : Integrable (fun r : Space2 => star (poyntingZDensity (e r) (h r))) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp B.h_int_Pz_c
    have iE1 := congrArg (fun f : Space2 → ℂ => ∫ r : Space2, f r) (funext hE1)
    have iE2 := congrArg (fun f : Space2 → ℂ => ∫ r : Space2, f r) (funext hE2)
    have iH1 := congrArg (fun f : Space2 → ℂ => ∫ r : Space2, f r) (funext hH1)
    have iH2 := congrArg (fun f : Space2 → ℂ => ∫ r : Space2, f r) (funext hH2)
    have kIPz : Integrable (fun r => Complex.I * poyntingZDensity (e r) (h r)) := B.h_int_Pz_c.const_mul Complex.I
    have kIPzC : Integrable (fun r => Complex.I * star (poyntingZDensity (e r) (h r))) := hconj_int.const_mul Complex.I
    have kHde : Integrable (fun r => (Complex.I * (B.β : ℂ)) * vInner (h r) (zCross (B.de r))) := B.h_int_h_zc_de.const_mul _
    have kEdh : Integrable (fun r => (Complex.I * (B.β : ℂ)) * vInner (e r) (zCross (B.dh r))) := B.h_int_e_zc_dh.const_mul _
    have kVgH : Integrable (fun r => (Complex.I * (B.v_g : ℂ)) * ((B.μ₀ * vNormSq (h r) : ℝ) : ℂ)) := B.h_int_H.ofReal.const_mul _
    have kVgE : Integrable (fun r => -(Complex.I * (B.v_g : ℂ)) * ((deps_dω r * vNormSq (e r) : ℝ) : ℂ)) := hdeps_int.ofReal.const_mul _
    have kHdh : Integrable (fun r => (Complex.I * ((ω * B.μ₀ : ℝ) : ℂ)) * vInner (h r) (B.dh r)) := B.h_int_h_dh.const_mul _
    have kHdhN : Integrable (fun r => -(Complex.I * ((ω * B.μ₀ : ℝ) : ℂ)) * vInner (h r) (B.dh r)) := B.h_int_h_dh.const_mul _
    have kEde : Integrable (fun r => (Complex.I * (ω : ℂ)) * ((eps r : ℂ) * vInner (e r) (B.de r))) := B.h_int_e_de.const_mul _
    have fE1a : Integrable (fun r => vInner (h r) (B.dcurl_e r) + Complex.I * poyntingZDensity (e r) (h r)) :=
      B.h_int_h_dcurle.add kIPz
    have fH1a : Integrable (fun r => vInner (e r) (B.dcurl_h r) - Complex.I * star (poyntingZDensity (e r) (h r))) :=
      B.h_int_e_dcurlh.sub kIPzC
    have hofH : (∫ r : Space2, ((B.μ₀ * vNormSq (h r) : ℝ) : ℂ)) =
        ((∫ r : Space2, B.μ₀ * vNormSq (h r) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm B.h_int_H
    have hofD : (∫ r : Space2, ((deps_dω r * vNormSq (e r) : ℝ) : ℂ)) =
        ((∫ r : Space2, deps_dω r * vNormSq (e r) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hdeps_int
    rw [integral_add fE1a kHde, integral_add B.h_int_h_dcurle kIPz,
      integral_add kVgH kHdh,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at iE1
    rw [hofH] at iE1
    rw [integral_sub kEde kHde, integral_const_mul, integral_const_mul] at iE2
    rw [integral_add fH1a kEdh, integral_sub B.h_int_e_dcurlh kIPzC,
      integral_sub kVgE kEde,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at iH1
    rw [hofD] at iH1
    rw [integral_sub kHdhN kEdh, integral_const_mul, integral_const_mul] at iH2
    have hcomb : Complex.I * ((∫ r : Space2, poyntingZDensity (e r) (h r)) +
          ∫ r : Space2, star (poyntingZDensity (e r) (h r))) =
        Complex.I * ((B.v_g : ℂ) *
          (((∫ r : Space2, deps_dω r * vNormSq (e r)) +
            ∫ r : Space2, B.μ₀ * vNormSq (h r) : ℝ) : ℂ)) := by
      have hd1 := B.h_curl_duality_de
      have hd2 := B.h_curl_duality_dh
      push_cast
      linear_combination iE1 - iH1 - hd1 - iE2 + hd2 + iH2
    have hcancel := mul_left_cancel₀ Complex.I_ne_zero hcomb
    have hre_pz : ((∫ r : Space2, poyntingZDensity (e r) (h r)) +
        ∫ r : Space2, star (poyntingZDensity (e r) (h r))).re =
        4 * wgbPoyntingPower B := by
      have hc1 := (Complex.reCLM.integral_comp_comm B.h_int_Pz_c).symm
      have hc2 := (Complex.reCLM.integral_comp_comm hconj_int).symm
      rw [Complex.reCLM_apply] at hc1 hc2
      rw [Complex.add_re, hc1, hc2]
      have hsame : (∫ r : Space2, Complex.reCLM (star (poyntingZDensity (e r) (h r)))) =
          ∫ r : Space2, Complex.reCLM (poyntingZDensity (e r) (h r)) :=
        integral_congr_ae (Filter.Eventually.of_forall (fun r => by
          simp only [Complex.reCLM_apply, Complex.star_def, Complex.conj_re]))
      rw [hsame]
      unfold wgbPoyntingPower; simp only [Complex.reCLM_apply]; ring
    have hre := congrArg Complex.re hcancel
    rw [hre_pz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, sub_zero] at hre
    -- Simplify `∫ deps_dω |e|² + ∫ μ₀ |h|² = 2 * ℰ * α` using `hpart_dE`, `h_equip`, and `hpart_E`!
    have h2Eα : (∫ r : Space2, deps_dω r * vNormSq (e r)) +
        (∫ r : Space2, B.μ₀ * vNormSq (h r)) =
        2 * wgbElectricEnergy B * wgbAlphaDisp B := by
      rw [hpart_dE, h_equip, hpart_E, ← Finset.sum_add_distrib]
      unfold wgbAlphaDisp wgbGammaE
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      have hℰ_ne : wgbElectricEnergy B ≠ 0 := B.h_E_pos.ne'
      have hn_ne : B.n_reg_fn l ω ≠ 0 := (B.hn_reg_pos l).ne'
      field_simp [hℰ_ne, hn_ne]
      ring
    rwa [h2Eα] at hre
  -- Assemble `WaveguideModeData K` with PROVED `h_equipartition`, `h_poynting_E`, `h_poynting_H`!
  let W : WaveguideModeData K := {
    c_light := B.c_light
    ε₀ := B.ε₀
    μ₀ := B.μ₀
    ω := ω
    β := B.β
    hc := B.hc
    hε₀ := B.hε₀
    hμ₀ := B.hμ₀
    hω := B.hω_pos
    hβ := B.hβ
    hc_rel := B.hc_rel
    Ω_reg := B.Ω_reg
    h_reg_meas := B.h_reg_meas
    n_reg := fun l => B.n_reg_fn l ω
    n_g_reg := fun l => B.n_reg_fn l ω + ω * B.n_reg_deriv l
    hn_reg := B.hn_reg_pos
    hn_g_reg := B.hng_reg_pos
    eps_fn := eps
    e := e
    h := h
    heps_nonneg := heps_nn
    h_reg_int := B.h_reg_int
    h_partition_E := hpart_E
    h_int_E := B.h_int_E
    h_int_H := B.h_int_H
    h_int_Ez := B.h_int_Ez
    h_int_Hz := B.h_int_Hz
    h_int_Pz := Complex.reCLM.integrable_comp B.h_int_Pz_c
    h_E_pos := B.h_E_pos
    h_equipartition := h_equip
    h_poynting_E := h_poynting_E
    h_poynting_H := h_poynting_H
  }
  have hid := law4A_waveguide_identities W B.h_int_Et B.h_int_Ht B.v_g h_hf
  exact ⟨h_equip, hid⟩

/-- Theorem 4(4C) on `WaveguideMaxwellBranch K` — Core dead-longitudinal electric fraction bound
`ζ_{e,c} ≤ min(Γ_{E,c}, 2 ζ)` and exact transverse energy identity
`∫_{Ω_c} |e_⊥|² = (Γ_{E,c} - ζ_{e,c}) ℰ / (ε₀ n_c²)`, without requiring `WaveguideModeData`. -/
theorem law4C_branch_transverse_dead_longitudinal {K : ℕ} (B : WaveguideMaxwellBranch K)
    (c_idx : Fin K)
    (h_int_core_t : IntegrableOn (fun r => vNormSq (vecTransverse (B.e_branch B.β r))) (B.Ω_reg c_idx))
    (h_int_core_z : IntegrableOn (fun r => Complex.normSq (vecLong (B.e_branch B.β r))) (B.Ω_reg c_idx)) :
    let ω := B.ω_fn B.β
    let ζ_e := (B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2 *
      ∫ r in B.Ω_reg c_idx, Complex.normSq (vecLong (B.e_branch B.β r))) / wgbElectricEnergy B
    0 ≤ ζ_e ∧ ζ_e ≤ wgbGammaE B c_idx ∧ ζ_e ≤ 2 * wgbZetaLong B ∧
      ∫ r in B.Ω_reg c_idx, vNormSq (vecTransverse (B.e_branch B.β r)) =
        (wgbGammaE B c_idx - ζ_e) * wgbElectricEnergy B / (B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2) := by
  dsimp only
  set ω := B.ω_fn B.β
  set e := B.e_branch B.β
  set h := B.h_branch B.β
  set eps := B.eps_branch B.β
  set ℰ := wgbElectricEnergy B
  have hℰ_pos : 0 < ℰ := B.h_E_pos
  have hΩ_meas : MeasurableSet (B.Ω_reg c_idx) := B.h_reg_meas c_idx
  have heps_core : ∀ r ∈ B.Ω_reg c_idx, eps r = B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2 :=
    fun r hr => B.h_eps_reg c_idx r hr B.β
  have heps_nn : ∀ r : Space2, 0 ≤ eps r := by
    intro r
    have hmem : r ∈ ⋃ l : Fin K, B.Ω_reg l := by rw [B.h_reg_cover]; trivial
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmem
    rw [show eps r = B.ε₀ * (B.n_reg_fn l ω) ^ 2 from B.h_eps_reg l r hl B.β]
    positivity [B.hε₀]
  have hcn_pos : 0 < B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2 :=
    mul_pos B.hε₀ (sq_pos_of_pos (B.hn_reg_pos c_idx))
  set Iz := ∫ r in B.Ω_reg c_idx, Complex.normSq (vecLong (e r))
  set It := ∫ r in B.Ω_reg c_idx, vNormSq (vecTransverse (e r))
  set Iall := ∫ r in B.Ω_reg c_idx, vNormSq (e r)
  have hsplit : Iall = It + Iz := by
    unfold Iall It Iz
    rw [← integral_add h_int_core_t h_int_core_z]
    exact setIntegral_congr_fun hΩ_meas (fun r _ => vNormSq_transverse_add_long (e r))
  have hIt_nn : 0 ≤ It := setIntegral_nonneg hΩ_meas (fun r _ => vNormSq_nonneg _)
  have hIz_nn : 0 ≤ Iz := setIntegral_nonneg hΩ_meas (fun r _ => Complex.normSq_nonneg _)
  set ζ_e := (B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2 * Iz) / ℰ
  have hζe_nn : 0 ≤ ζ_e := div_nonneg (mul_nonneg hcn_pos.le hIz_nn) hℰ_pos.le
  have hζe_le_Γ : ζ_e ≤ wgbGammaE B c_idx := by
    unfold ζ_e wgbGammaE
    apply div_le_div_of_nonneg_right _ hℰ_pos.le
    exact mul_le_mul_of_nonneg_left (by linarith [hsplit]) hcn_pos.le
  have hζe_le_2ζ : ζ_e ≤ 2 * wgbZetaLong B := by
    unfold ζ_e wgbZetaLong
    have hHz_nn : 0 ≤ ∫ r : Space2, B.μ₀ * Complex.normSq (vecLong (h r)) :=
      integral_nonneg (fun r => mul_nonneg B.hμ₀.le (Complex.normSq_nonneg _))
    have hEz_le : B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2 * Iz ≤
        ∫ r : Space2, eps r * Complex.normSq (vecLong (e r)) := by
      have h1 : B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2 * Iz =
          ∫ r in B.Ω_reg c_idx, eps r * Complex.normSq (vecLong (e r)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun hΩ_meas (fun r hr => by rw [heps_core r hr])
      rw [h1]
      exact setIntegral_le_integral B.h_int_Ez
        (Filter.Eventually.of_forall (fun r => mul_nonneg (heps_nn r) (Complex.normSq_nonneg _)))
    have hrew : 2 * (((∫ r : Space2, eps r * Complex.normSq (vecLong (e r))) +
        (∫ r : Space2, B.μ₀ * Complex.normSq (vecLong (h r)))) / (2 * ℰ)) =
        ((∫ r : Space2, eps r * Complex.normSq (vecLong (e r))) +
         (∫ r : Space2, B.μ₀ * Complex.normSq (vecLong (h r)))) / ℰ := by
      field_simp [hℰ_pos.ne']
    rw [show wgbElectricEnergy B = ℰ from rfl, hrew]
    exact div_le_div_of_nonneg_right (by linarith) hℰ_pos.le
  have hIt_eq : It = (wgbGammaE B c_idx - ζ_e) * ℰ / (B.ε₀ * (B.n_reg_fn c_idx ω) ^ 2) := by
    unfold ζ_e wgbGammaE
    rw [show wgbElectricEnergy B = ℰ from rfl]
    change It = ((B.ε₀ * B.n_reg_fn c_idx ω ^ 2 * Iall) / ℰ -
        (B.ε₀ * B.n_reg_fn c_idx ω ^ 2 * Iz) / ℰ) *
      ℰ / (B.ε₀ * B.n_reg_fn c_idx ω ^ 2)
    field_simp [hℰ_pos.ne', B.hε₀.ne', (B.hn_reg_pos c_idx).ne']
    rw [mul_div_cancel_left₀ _ (B.hn_reg_pos c_idx).ne']
    linarith [hsplit]
  exact ⟨hζe_nn, hζe_le_Γ, hζe_le_2ζ, hIt_eq⟩

end QuadraticOpticsLaws

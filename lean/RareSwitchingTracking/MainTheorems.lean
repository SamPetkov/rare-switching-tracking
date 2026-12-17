import Mathlib.Analysis.Real.Sqrt
import RareSwitchingTracking.CounterWitness
import RareSwitchingTracking.FrontierCurves
import RareSwitchingTracking.SignCounters

/-!
# Main asymptotic theorems and classical reset translation

Assembles the core theorems of the paper from the finite-`r` inequalities and analytic curves
proved in `PosteriorCover`, `FrontierCurves`, `CounterWitness`, and `SignCounters`:

- `finite_state_bayes_scale_lower`: finite-state Bayes-scale lower bound `e ≥ (1 - δ) r L / D`
  (finite-state counterpart of Proposition 7 / `prop:bayes`, eq. (3)),
- `universal_quadratic_lower`, `universal_upper_witness` (Corollary 8 / `cor:upper`), and
  `universal_nearly_bayes_coefficient` (**Theorem 1 / `thm:universal`**),
- `sandwich_covering_lower` (**Proposition 13 / `prop:sandwich`**, eq. (6)),
- `general_fixed_point_lower`, `general_fixed_above_threshold`, and
  `general_fixed_below_threshold` (**Theorem 3 / `thm:general-fixed`**),
- `large_tolerance_outer_endpoint` (**Corollary 16 / `cor:endpoint`**),
- `reset_kernel_translation` (**Proposition 27 / `prop:HCreset`**, exact algebraic reduction),
- `floor_from_hellman_cover` (**Proposition 12 / `prop:floor`**),
- `competitive_divergence_below_inv_a` and `competitive_counter_above_inv_a`
  (**Proposition 17 / `prop:compet`**).
-/

namespace RareSwitchingTracking

/-! ### 1. Shared rare-switching scale and band-parameter helpers -/

lemma logScale_ge_of_le_exp_neg {r M : ℝ} (hr0 : 0 < r) (hrM : r ≤ Real.exp (-M)) :
    M ≤ logScale r := by
  have h1 : Real.exp M ≤ 1 / r := by
    rw [le_div_iff₀ hr0]
    have hmul := mul_le_mul_of_nonneg_left hrM (Real.exp_pos M).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hlog := Real.log_le_log (Real.exp_pos M) h1
  rwa [Real.log_exp] at hlog

lemma r_mul_logScale_le_two_div {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r * logScale r ≤ 2 / logScale r := by
  have hL_pos : 0 < logScale r := logScale_pos hr0 hr1
  have hsq : (logScale r) ^ 2 / 2 ≤ Real.exp (logScale r) := by
    have := sq_div_two_le_psi hL_pos.le
    unfold psi at this
    linarith
  have hexpL : Real.exp (logScale r) = 1 / r := Real.exp_log (one_div_pos.mpr hr0)
  rw [hexpL] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq hr0.le
  rw [mul_one_div_cancel hr0.ne'] at hmul
  rw [le_div_iff₀ hL_pos]
  linarith

/-- Uniform posterior-band parameters: given `C > 0`, `κ ∈ (0, 1/2)`, and `η ∈ (0, 1)`, for all
sufficiently small `r` and every `StationaryDevice c r m` with `mapError ≤ C r L`, the band
`[A, B] = [-(1 - κ) L, -κ L]` satisfies `A < B < -a`, `r < sigmoid A`, and `c₀ > 1 - η`. -/
lemma band_parameters (c : Channel) {C κ η : ℝ}
    (hC : 0 < C) (hκ0 : 0 < κ) (hκ_half : κ < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ r_band : ℝ, 0 < r_band ∧ r_band ≤ 1 / 4 ∧
      ∀ (r : ℝ) (hr0 : 0 < r), r < r_band →
        let L := logScale r
        let A := -(1 - κ) * L
        let B := -κ * L
        1 < L ∧ A < B ∧ B < -c.a ∧ r < sigmoid A ∧
        ∀ (m : ℕ) (dev : StationaryDevice c r m),
          dev.mapError ≤ C * (r * L) →
          1 - η < 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r) := by
  obtain ⟨X₁, hX₁_gt1, hX₁⟩ := exists_lin_div_exp_lt hκ0 (show 0 < η / (4 * C) by positivity)
  let L_req : ℝ := max X₁ (max (c.a / κ + 1) (8 * C / η + 1))
  let r_band : ℝ := min (Real.exp (-L_req)) (1 / 4)
  refine ⟨r_band, lt_min (Real.exp_pos _) (by linarith), min_le_right _ _, ?_⟩
  intro r hr0 hr_lt
  have hr_exp : r ≤ Real.exp (-L_req) := le_trans hr_lt.le (min_le_left _ _)
  have hr4 : r < 1 / 4 := lt_of_lt_of_le hr_lt (min_le_right _ _)
  have hL_ge : L_req ≤ logScale r := logScale_ge_of_le_exp_neg hr0 hr_exp
  have hL_X1 : X₁ ≤ logScale r := le_trans (le_max_left _ _) hL_ge
  have hL_gt1 : 1 < logScale r := lt_of_lt_of_le hX₁_gt1 hL_X1
  have hL_pos : 0 < logScale r := by linarith
  have hL_a : c.a / κ + 1 ≤ logScale r :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hL_C : 8 * C / η + 1 ≤ logScale r :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
  let L := logScale r
  let A := -(1 - κ) * L
  let B := -κ * L
  have hAB : A < B := by
    dsimp only [A, B]
    nlinarith
  have hBa : B < -c.a := by
    dsimp only [B]
    have hmul := mul_lt_mul_of_pos_left (show c.a / κ < L by linarith) hκ0
    rw [mul_div_cancel₀ _ hκ0.ne'] at hmul
    linarith
  obtain ⟨hexp_gt1, hlin_lt⟩ := hX₁ L hL_X1
  have hsig_ge : r * (Real.exp (κ * L) / 2) ≤ sigmoid A := by
    unfold sigmoid
    have hnegA : -A = (1 - κ) * L := by dsimp only [A]; ring
    rw [hnegA]
    have h1le : 1 ≤ Real.exp ((1 - κ) * L) := Real.one_le_exp (by nlinarith)
    have hsum_le : 1 + Real.exp ((1 - κ) * L) ≤ 2 * Real.exp ((1 - κ) * L) := by linarith
    have hinv_le : (2 * Real.exp ((1 - κ) * L))⁻¹ ≤ (1 + Real.exp ((1 - κ) * L))⁻¹ :=
      inv_anti₀ (by linarith [Real.exp_pos ((1 - κ) * L)]) hsum_le
    have hprod : r * (Real.exp (κ * L) / 2) * (2 * Real.exp ((1 - κ) * L)) = 1 := by
      have h1 : r * (Real.exp (κ * L) / 2) * (2 * Real.exp ((1 - κ) * L)) =
          r * (Real.exp (κ * L) * Real.exp ((1 - κ) * L)) := by ring
      rw [h1, ← Real.exp_add]
      have harg : κ * L + (1 - κ) * L = L := by ring
      rw [harg]
      dsimp only [L]
      unfold logScale
      rw [Real.exp_log (one_div_pos.mpr hr0), mul_one_div_cancel hr0.ne']
    have hEq : r * (Real.exp (κ * L) / 2) = (2 * Real.exp ((1 - κ) * L))⁻¹ := by
      rw [inv_eq_one_div, eq_div_iff (by positivity)]
      exact hprod
    linarith
  have hsig_gt : r < sigmoid A := by
    have h1 : r < r * (Real.exp (κ * L) / 2) := by nlinarith
    exact lt_of_lt_of_le h1 hsig_ge
  refine ⟨hL_gt1, hAB, hBa, hsig_gt, ?_⟩
  intro m dev herr
  have hsub_ge : r * (Real.exp (κ * L) / 2 - 1) ≤ sigmoid A - r := by linarith
  have hsub_pos : 0 < r * (Real.exp (κ * L) / 2 - 1) := mul_pos hr0 (by linarith)
  have hterm1 : 2 * dev.mapError < η / 2 := by
    have hrL := r_mul_logScale_le_two_div hr0 (by linarith)
    have h1 : 2 * dev.mapError ≤ 2 * (C * (r * L)) := by linarith
    have h2 : 2 * (C * (r * L)) ≤ 2 * (C * (2 / L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrL hC.le) (by linarith)
    have h3 : 4 * C / L < η / 2 := by
      rw [div_lt_iff₀ hL_pos]
      have hmul := mul_lt_mul_of_pos_left (show 8 * C / η < L by linarith) hη0
      rw [mul_div_cancel₀ _ hη0.ne'] at hmul
      linarith
    have hrew : 2 * (C * (2 / L)) = 4 * C / L := by ring
    linarith
  have hterm2 : 2 * dev.mapError / (sigmoid A - r) < η / 2 := by
    have h1 : 2 * dev.mapError / (sigmoid A - r) ≤
        2 * (C * (r * L)) / (r * (Real.exp (κ * L) / 2 - 1)) := by
      have hnum : 2 * dev.mapError ≤ 2 * (C * (r * L)) := by linarith
      have ha := div_le_div_of_nonneg_right hnum (sub_pos.mpr hsig_gt).le
      have hb := div_le_div_of_nonneg_left (show 0 ≤ 2 * (C * (r * L)) by positivity) hsub_pos hsub_ge
      exact le_trans ha hb
    have h2 : 2 * (C * (r * L)) / (r * (Real.exp (κ * L) / 2 - 1)) =
        2 * C * (L / (Real.exp (κ * L) / 2 - 1)) := by
      field_simp [hr0.ne', (show Real.exp (κ * L) / 2 - 1 ≠ 0 by linarith)] <;> ring
    have h3 : 2 * C * (L / (Real.exp (κ * L) / 2 - 1)) < 2 * C * (η / (4 * C)) :=
      mul_lt_mul_of_pos_left hlin_lt (by positivity)
    have h4 : 2 * C * (η / (4 * C)) = η / 2 := by field_simp [hC.ne'] <;> ring
    linarith
  linarith

/-! ### 2. Finite-state Bayes-scale lower bound (eq. (3) / finite-state Prop. 7) -/

/-- **Finite-state Bayes-scale lower bound** (finite-state counterpart of eq. (3) and
Proposition 7 / `prop:bayes`): for every `δ > 0`, eventually every stationary `m`-state device
satisfies `e ≥ (1 - δ) r L / D`. -/
theorem finite_state_bayes_scale_lower (c : Channel) :
    ∀ δ > 0, ∃ r₀ > 0, ∀ (r : ℝ), 0 < r → r < r₀ →
      ∀ (m : ℕ) (dev : StationaryDevice c r m),
        (1 - δ) * (r * logScale r / c.D) ≤ dev.mapError := by
  intro δ hδ
  by_cases hbig : 1 ≤ δ
  · refine ⟨1 / 2, by linarith, fun r hr0 hr_lt m dev => ?_⟩
    have hL_pos : 0 < logScale r := logScale_pos hr0 (by linarith)
    have hnn : 0 ≤ r * logScale r / c.D := div_nonneg (mul_pos hr0 hL_pos).le c.D_pos.le
    have hnp : (1 - δ) * (r * logScale r / c.D) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn
    exact le_trans hnp dev.mapError_nonneg
  · push_neg at hbig
    let κ : ℝ := δ / 8
    let η : ℝ := δ / 4
    obtain ⟨r_band, hr_band_pos, hr_band_4, hband⟩ := band_parameters c
      (C := 1 / c.D) (κ := κ) (η := η) (one_div_pos.mpr c.D_pos)
      (by dsimp only [κ]; linarith) (by dsimp only [κ]; linarith)
      (by dsimp only [η]; linarith) (by dsimp only [η]; linarith)
    let L_req : ℝ := 4 * c.D / δ + 1
    refine ⟨min r_band (Real.exp (-L_req)), lt_min hr_band_pos (Real.exp_pos _),
      fun r hr0 hr_lt m dev => ?_⟩
    have hr_lt_b : r < r_band := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hr_exp : r ≤ Real.exp (-L_req) := le_trans hr_lt.le (min_le_right _ _)
    have hr_half : r < 1 / 2 := lt_of_lt_of_le hr_lt_b (by linarith)
    have hL_ge : L_req ≤ logScale r := logScale_ge_of_le_exp_neg hr0 hr_exp
    by_contra hlt
    push_neg at hlt
    have herr_le : dev.mapError ≤ (1 / c.D) * (r * logScale r) := by
      have h1 : (1 - δ) * (r * logScale r / c.D) ≤ 1 * (r * logScale r / c.D) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (div_nonneg (mul_pos hr0 (logScale_pos hr0 (by linarith))).le c.D_pos.le)
      have h2 : 1 * (r * logScale r / c.D) = (1 / c.D) * (r * logScale r) := by ring
      linarith
    obtain ⟨hL_gt1, hAB, hBa, hsig_gt, hc₀_wrap⟩ := hband r hr0 hr_lt_b
    have hc₀_gt := hc₀_wrap m dev herr_le
    have hc₀_pos : 0 < 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid (-(1 - κ) * logScale r) - r) := by
      dsimp only [η] at hc₀_gt
      linarith
    have harea := dev.finite_state_area_lower hr0 hr_half hAB hBa hsig_gt hc₀_pos
    set L := logScale r
    set c₀ := 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid (-(1 - κ) * L) - r)
    have hL_pos : 0 < L := by linarith
    have hH_eq : -κ * L - -(1 - κ) * L = (1 - 2 * κ) * L := by ring
    rw [hH_eq] at harea
    have hrhs_le : 2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) ≤
        2 * c.D + 2 * (1 - δ) * L := by
      have hD := c.D_pos
      have h1 : (1 - 2 * r) * dev.mapError ≤ dev.mapError := by
        nlinarith [dev.mapError_nonneg]
      have h2 : 2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) ≤
          2 * c.D / r * (r + dev.mapError) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : 2 * c.D / r * (r + dev.mapError) ≤
          2 * c.D / r * (r + (1 - δ) * (r * L / c.D)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : 2 * c.D / r * (r + (1 - δ) * (r * L / c.D)) = 2 * c.D + 2 * (1 - δ) * L := by
        field_simp [hr0.ne', c.D_pos.ne'] <;> ring
      linarith
    have hDL : c.D < (δ / 4) * L := by
      have h1 : 4 * c.D / δ < L := by dsimp only [L, L_req] at hL_ge ⊢; linarith
      have hmul := mul_lt_mul_of_pos_left h1 hδ
      rw [mul_div_cancel₀ _ hδ.ne'] at hmul
      linarith
    have hlhs_gt : (1 - δ / 2) * (2 * L) < 2 * c₀ * ((1 - 2 * κ) * L) := by
      have h1 : 1 - δ / 4 < c₀ := hc₀_gt
      have h2 : 1 - 2 * κ = 1 - δ / 4 := by dsimp only [κ]; ring
      have h3 : 1 - δ / 2 ≤ (1 - δ / 4) * (1 - δ / 4) := by nlinarith
      have h4 : (1 - δ / 4) * (1 - δ / 4) < c₀ * (1 - 2 * κ) := by
        rw [h2]
        exact mul_lt_mul_of_pos_right h1 (by linarith)
      have h5 : (1 - δ / 2) * (2 * L) < (c₀ * (1 - 2 * κ)) * (2 * L) :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt h3 h4) (by linarith)
      have hrew : (c₀ * (1 - 2 * κ)) * (2 * L) = 2 * c₀ * ((1 - 2 * κ) * L) := by ring
      linarith
    have harea' : 2 * c₀ * ((1 - 2 * κ) * L) ≤ 2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := harea
    have hδL : 0 < δ * L := mul_pos hδ hL_pos
    have h1 : (1 - δ / 2) * (2 * L) = 2 * L - δ * L := by ring
    have h2 : 2 * (1 - δ) * L = 2 * L - 2 * δ * L := by ring
    linarith only [harea', hrhs_le, hDL, hlhs_gt, hδL, h1, h2]

/-! ### 3. Theorem 1 (`thm:universal`) and Corollary 8 (`cor:upper`) -/

/-- Exact quadratic-cover coefficient `2 / (a + ε + √(ε² + 2 a ε))` from Corollary 5 / Section 4. -/
noncomputable def quadLowerCoeff (c : Channel) (ε : ℝ) : ℝ :=
  2 / (c.a + ε + Real.sqrt (ε ^ 2 + 2 * c.a * ε))

lemma quadLowerCoeff_pos (c : Channel) {ε : ℝ} (hε : 0 < ε) : 0 < quadLowerCoeff c ε := by
  unfold quadLowerCoeff
  have h1 := c.a_pos
  have h2 := Real.sqrt_nonneg (ε ^ 2 + 2 * c.a * ε)
  positivity

lemma quadLowerCoeff_identity (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    let u := 2 / quadLowerCoeff c ε
    c.a < u ∧ (u - c.a) ^ 2 / (2 * u) = ε := by
  intro u
  have hden_pos : 0 < c.a + ε + Real.sqrt (ε ^ 2 + 2 * c.a * ε) := by
    have := Real.sqrt_nonneg (ε ^ 2 + 2 * c.a * ε)
    linarith [c.a_pos]
  have hu_eq : u = c.a + ε + Real.sqrt (ε ^ 2 + 2 * c.a * ε) := by
    dsimp only [u, quadLowerCoeff]
    field_simp [hden_pos.ne'] <;> ring
  have hu_gt : c.a < u := by
    rw [hu_eq]
    have := Real.sqrt_nonneg (ε ^ 2 + 2 * c.a * ε)
    linarith
  refine ⟨hu_gt, ?_⟩
  have hu_pos : 0 < u := lt_trans c.a_pos hu_gt
  rw [div_eq_iff (by linarith)]
  have hsq : Real.sqrt (ε ^ 2 + 2 * c.a * ε) ^ 2 = ε ^ 2 + 2 * c.a * ε :=
    Real.sq_sqrt (by have := c.a_pos; positivity)
  rw [hu_eq]
  nlinarith

/-- **Quadratic fixed-tolerance lower bound** (Corollary 5 / Section 4):
for every fixed `ε > 0`, benchmark `e_B(r) ~ r L / D`, and `δ > 0`, eventually every feasible
stationary `m`-state device satisfies `m / L ≥ 2 / (a + ε + √(ε² + 2 a ε)) - δ`. -/
theorem universal_quadratic_lower (c : Channel) {ε : ℝ} (hε : 0 < ε)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∀ δ > 0, ∃ r₀ > 0, ∀ (r : ℝ), 0 < r → r < r₀ →
      ∀ (m : ℕ) (dev : StationaryDevice c r m),
        dev.mapError ≤ (1 + ε) * eB r →
        quadLowerCoeff c ε - δ ≤ (m : ℝ) / logScale r := by
  intro δ hδ
  let qε := quadLowerCoeff c ε
  have hqε_pos : 0 < qε := quadLowerCoeff_pos c hε
  by_cases hbig : qε ≤ δ
  · refine ⟨1 / 2, by linarith, fun r hr0 hr_lt m dev _ => ?_⟩
    have hL_pos : 0 < logScale r := logScale_pos hr0 (by linarith)
    have hnn : 0 ≤ (m : ℝ) / logScale r := div_nonneg (Nat.cast_nonneg m) hL_pos.le
    linarith
  · push_neg at hbig
    let q0 : ℝ := qε - δ / 2
    have hq0_pos : 0 < q0 := by dsimp only [q0]; linarith
    have hq0_lt : q0 < qε := by dsimp only [q0]; linarith
    set u := 2 / qε
    have ⟨hu_gt_a, hu_eq_ε⟩ := quadLowerCoeff_identity c hε
    change c.a < u at hu_gt_a
    change (u - c.a) ^ 2 / (2 * u) = ε at hu_eq_ε
    have hu_pos : 0 < u := lt_trans c.a_pos hu_gt_a
    have h2q0_gt : u < 2 / q0 := div_lt_div_of_pos_left two_pos hq0_pos hq0_lt
    -- Pick `κ > 0` small enough so `u0 = 2 (1 - 2κ) / q0 > u`, giving a strict gap above `ε`.
    let κ1 : ℝ := (2 / q0 - u) / (4 * (2 / q0))
    have hκ1_pos : 0 < κ1 := div_pos (sub_pos.mpr h2q0_gt) (by positivity)
    have hκ1_lt : κ1 < 1 / 4 := by
      dsimp only [κ1]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    let u0 : ℝ := 2 * (1 - 2 * κ1) / q0
    have hu0_gt_u : u < u0 := by
      dsimp only [u0, κ1]
      have h2q : 2 / q0 ≠ 0 := (div_pos two_pos hq0_pos).ne'
      have hrew : 2 * (1 - 2 * ((2 / q0 - u) / (4 * (2 / q0)))) / q0 = (2 / q0 + u) / 2 := by
        field_simp [hq0_pos.ne', h2q] <;> ring
      rw [hrew]
      linarith
    have hu0_gt_a : c.a < u0 := lt_trans hu_gt_a hu0_gt_u
    have hu0_pos : 0 < u0 := lt_trans c.a_pos hu0_gt_a
    have hgap_pos : 0 < (u0 - c.a) ^ 2 / (2 * u0) - ε := by
      rw [← hu_eq_ε]
      have hnum : 0 < (u0 - u) * (u0 * u - c.a ^ 2) := by
        have h1 : 0 < u0 - u := sub_pos.mpr hu0_gt_u
        have h2 : c.a ^ 2 < u0 * u := by nlinarith [c.a_pos]
        exact mul_pos h1 (sub_pos.mpr h2)
      have hdiff : (u0 - c.a) ^ 2 / (2 * u0) - (u - c.a) ^ 2 / (2 * u) =
          (u0 - u) * (u0 * u - c.a ^ 2) / (2 * u0 * u) := by
        field_simp [(lt_trans c.a_pos hu0_gt_a).ne', hu_pos.ne'] <;> ring
      rw [hdiff]
      exact div_pos hnum (by positivity)
    let gap := (u0 - c.a) ^ 2 / (2 * u0) - ε
    -- Choose `κ ≤ κ1`, `η`, `τ` so `(1 - η)(1 - 2κ)(1 + ε + gap) > (1 + ε)(1 + τ) + gap / 4`.
    let θ : ℝ := min (1 / 4) (gap / (8 * (1 + ε + gap)))
    have hθ_pos : 0 < θ := lt_min (by linarith) (div_pos hgap_pos (by positivity))
    let κ : ℝ := min κ1 (θ / 2)
    have hκ_pos : 0 < κ := lt_min hκ1_pos (by positivity)
    have hκ_half : κ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let η : ℝ := θ
    have hη_pos : 0 < η := hθ_pos
    have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let τ : ℝ := min (1 / 2) (gap / (4 * (1 + ε)))
    have hτ_pos : 0 < τ := lt_min (by linarith) (div_pos hgap_pos (by positivity))
    obtain ⟨r_eB, hr_eB_pos, heB⟩ := heB_asymp τ hτ_pos
    let C : ℝ := 2 * (1 + ε) / c.D
    have hC_pos : 0 < C := by have := c.D_pos; positivity
    obtain ⟨r_band, hr_band_pos, hr_band_4, hband⟩ :=
      band_parameters c hC_pos hκ_pos hκ_half hη_pos hη_lt1
    let L_req : ℝ := max (4 / δ + 1) (4 * c.D / gap + 1)
    refine ⟨min r_eB (min r_band (Real.exp (-L_req))),
      lt_min hr_eB_pos (lt_min hr_band_pos (Real.exp_pos _)), fun r hr0 hr_lt m dev hfeas => ?_⟩
    have hr_eB : r < r_eB := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hr_b : r < r_band := lt_of_lt_of_le hr_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hr_exp : r ≤ Real.exp (-L_req) :=
      le_trans hr_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
    have hr_half : r < 1 / 2 := lt_of_lt_of_le hr_b (by linarith)
    obtain ⟨hL_gt1, hAB, hBa, hsig_gt, hc₀_wrap⟩ := hband r hr0 hr_b
    have hL_ge : L_req ≤ logScale r := logScale_ge_of_le_exp_neg hr0 hr_exp
    set L := logScale r
    have hL_pos : 0 < L := by linarith
    -- Check `eB r ≤ (1 + τ) * (r * L / D)` and `dev.mapError ≤ C * (r * L)`.
    have heB_ub : eB r ≤ (1 + τ) * (r * L / c.D) := by
      have h := (abs_le.mp (heB r hr0 hr_eB)).2
      exact (div_le_iff₀ (div_pos (mul_pos hr0 hL_pos) c.D_pos)).mp (by linarith)
    have herr_le : dev.mapError ≤ C * (r * L) := by
      have h1 : (1 + ε) * eB r ≤ (1 + ε) * ((1 + τ) * (r * L / c.D)) :=
        mul_le_mul_of_nonneg_left heB_ub (by linarith)
      have h2 : 1 + τ ≤ 2 := by linarith [min_le_left (1 / 2) (gap / (4 * (1 + ε)))]
      have h3 : (1 + ε) * ((1 + τ) * (r * L / c.D)) ≤ C * (r * L) := by
        dsimp only [C]
        have hnn : 0 ≤ (1 + ε) * (r * L / c.D) := by have := c.D_pos; positivity
        have hrew1 : (1 + ε) * ((1 + τ) * (r * L / c.D)) = (1 + τ) * ((1 + ε) * (r * L / c.D)) := by ring
        have hrew2 : 2 * (1 + ε) / c.D * (r * L) = 2 * ((1 + ε) * (r * L / c.D)) := by ring
        nlinarith only [h2, hnn, hrew1, hrew2]
      linarith
    by_contra hmlt
    push_neg at hmlt
    have hc₀_gt := hc₀_wrap m dev herr_le
    set c₀ := 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid (-(1 - κ) * L) - r)
    have hc₀_pos : 0 < c₀ := by linarith only [hc₀_gt, hη_lt1]
    have hquad := dev.quadratic_covering_inequality hr0 hr_half hAB hBa hsig_gt hc₀_pos
    set H := -κ * L - -(1 - κ) * L
    have hH_eq : H = (1 - 2 * κ) * L := by dsimp only [H]; ring
    have hH_pos : 0 < H := by rw [hH_eq]; exact mul_pos (by linarith only [hκ_half]) hL_pos
    have hm2_pos : 0 < (m + 2 : ℝ) := by positivity
    -- `(m + 2) / L ≤ q0`, so `ur := 2 H / (m + 2) ≥ u0 > a`.
    have hm2_le : (m + 2 : ℝ) / L ≤ q0 := by
      have h2L : 2 / L < δ / 2 := by
        have hL1 : 4 / δ < L := by
          have : 4 / δ + 1 ≤ L := le_trans (le_max_left _ _) hL_ge
          linarith only [this]
        rw [div_lt_iff₀ hL_pos]
        have hmul := mul_lt_mul_of_pos_left hL1 hδ
        rw [mul_div_cancel₀ _ hδ.ne'] at hmul
        linarith only [hmul]
      have hsplit : (m + 2 : ℝ) / L = (m : ℝ) / L + 2 / L := by ring
      dsimp only [q0]
      linarith only [hmlt, h2L, hsplit]
    let ur : ℝ := 2 * H / (m + 2 : ℝ)
    have hur_ge : u0 ≤ ur := by
      have h1 : 1 - 2 * κ1 ≤ 1 - 2 * κ := by linarith only [min_le_left κ1 (θ / 2)]
      have h2 : 2 * (1 - 2 * κ1) ≤ 2 * (1 - 2 * κ) := by linarith only [h1]
      have h3 : (m + 2 : ℝ) / L > 0 := div_pos hm2_pos hL_pos
      have hrew : ur = 2 * (1 - 2 * κ) / ((m + 2 : ℝ) / L) := by
        dsimp only [ur]
        rw [hH_eq]
        field_simp [hm2_pos.ne', hL_pos.ne'] <;> ring
      rw [hrew]
      exact le_trans (div_le_div_of_nonneg_right h2 hq0_pos.le)
        (div_le_div_of_nonneg_left (show 0 ≤ 2 * (1 - 2 * κ) by linarith only [hκ_half]) h3 hm2_le)
    have hur_gt_a : c.a < ur := lt_of_lt_of_le hu0_gt_a hur_ge
    have hur_pos : 0 < ur := lt_trans c.a_pos hur_gt_a
    have hquad_mono : (u0 - c.a) ^ 2 / (2 * u0) ≤ (ur - c.a) ^ 2 / (2 * ur) := by
      have hdiff : (ur - c.a) ^ 2 / (2 * ur) - (u0 - c.a) ^ 2 / (2 * u0) =
          (ur - u0) * (ur * u0 - c.a ^ 2) / (2 * ur * u0) := by
        field_simp [hur_pos.ne', hu0_pos.ne'] <;> ring
      have hnn : 0 ≤ (ur - u0) * (ur * u0 - c.a ^ 2) / (2 * ur * u0) := by
        apply div_nonneg _ (by positivity)
        have h1 : 0 ≤ ur - u0 := sub_nonneg.mpr hur_ge
        have h2 : c.a ^ 2 ≤ ur * u0 := by nlinarith only [c.a_pos, hu0_gt_a, hur_gt_a]
        exact mul_nonneg h1 (sub_nonneg.mpr h2)
      linarith only [hdiff, hnn]
    have hLHS_ge : 2 * c₀ * H * (1 + ε + gap) ≤
        2 * c₀ * H + c₀ / (2 * (m + 2 : ℝ)) * (max (2 * H - c.a * (m + 2 : ℝ)) 0) ^ 2 := by
      have hpos_diff : 0 ≤ 2 * H - c.a * (m + 2 : ℝ) := by
        have := (lt_div_iff₀ hm2_pos).mp hur_gt_a
        linarith only [this]
      rw [max_eq_left hpos_diff]
      have hrew : 2 * c₀ * H + c₀ / (2 * (m + 2 : ℝ)) * (2 * H - c.a * (m + 2 : ℝ)) ^ 2 =
          2 * c₀ * H * (1 + (ur - c.a) ^ 2 / (2 * ur)) := by
        dsimp only [ur]
        field_simp [hm2_pos.ne', hH_pos.ne'] <;> ring
      rw [hrew]
      have hge_fac : 1 + ε + gap ≤ 1 + (ur - c.a) ^ 2 / (2 * ur) := by dsimp only [gap]; linarith only [hquad_mono]
      exact mul_le_mul_of_nonneg_left hge_fac (by positivity)
    have hRHS_le : 2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) ≤
        2 * L * (c.D / L + (1 + ε) * (1 + τ)) := by
      have hD := c.D_pos
      have h1 : (1 - 2 * r) * dev.mapError ≤ dev.mapError := by nlinarith only [hr0, dev.mapError_nonneg]
      have h2 : 2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) ≤
          2 * c.D / r * (r + (1 + ε) * ((1 + τ) * (r * L / c.D))) :=
        mul_le_mul_of_nonneg_left (by
          have := mul_le_mul_of_nonneg_left heB_ub (show 0 ≤ 1 + ε by linarith only [hε])
          linarith only [h1, hfeas, this]) (by positivity)
      have h3 : 2 * c.D / r * (r + (1 + ε) * ((1 + τ) * (r * L / c.D))) =
          2 * L * (c.D / L + (1 + ε) * (1 + τ)) := by
        field_simp [hr0.ne', c.D_pos.ne', hL_pos.ne'] <;> ring
      linarith only [h2, h3]
    -- Compare `(1 - η) (1 - 2 κ) (1 + ε + gap)` against `c.D / L + (1 + ε) (1 + τ)`.
    have hLHS_strict : 2 * L * ((1 - η) * (1 - 2 * κ) * (1 + ε + gap)) < 2 * c₀ * H * (1 + ε + gap) := by
      rw [hH_eq]
      have h1 : (1 - η) * (1 - 2 * κ) < c₀ * (1 - 2 * κ) :=
        mul_lt_mul_of_pos_right hc₀_gt (by linarith only [hκ_half])
      have h2 := mul_lt_mul_of_pos_right h1 (show 0 < 2 * L * (1 + ε + gap) by positivity)
      have hL1 : 2 * L * ((1 - η) * (1 - 2 * κ) * (1 + ε + gap)) =
          (1 - η) * (1 - 2 * κ) * (2 * L * (1 + ε + gap)) := by ring
      have hR1 : 2 * c₀ * ((1 - 2 * κ) * L) * (1 + ε + gap) =
          c₀ * (1 - 2 * κ) * (2 * L * (1 + ε + gap)) := by ring
      linarith only [h2, hL1, hR1]
    have hcontra : c.D / L + (1 + ε) * (1 + τ) ≤ (1 - η) * (1 - 2 * κ) * (1 + ε + gap) := by
      have h1 : c.D / L < gap / 4 := by
        have hL2 : 4 * c.D / gap < L := by
          have : 4 * c.D / gap + 1 ≤ L := le_trans (le_max_right _ _) hL_ge
          linarith only [this]
        rw [div_lt_iff₀ hL_pos]
        have hmul := mul_lt_mul_of_pos_left hL2 hgap_pos
        rw [mul_div_cancel₀ _ hgap_pos.ne'] at hmul
        linarith only [hmul]
      have h2 : (1 + ε) * τ ≤ gap / 4 := by
        have hτle : τ ≤ gap / (4 * (1 + ε)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hτle (show 0 ≤ 1 + ε by linarith only [hε])
        have hcancel : (1 + ε) * (gap / (4 * (1 + ε))) = gap / 4 := by
          field_simp [(show 1 + ε ≠ 0 by linarith only [hε])] <;> ring
        linarith only [hmul, hcancel]
      have h3 : 1 - 2 * θ ≤ (1 - η) * (1 - 2 * κ) := by
        have hκθ : 2 * κ ≤ θ := by linarith only [min_le_right κ1 (θ / 2)]
        have h1' : (1 - θ) * (1 - θ) ≤ (1 - η) * (1 - 2 * κ) := by
          dsimp only [η]
          nlinarith only [hκθ, hη_lt1]
        have hsq : (1 - θ) * (1 - θ) - (1 - 2 * θ) = θ ^ 2 := by ring
        linarith only [h1', hsq, sq_nonneg θ]
      have h4 : 2 * θ * (1 + ε + gap) ≤ gap / 4 := by
        have hθle : θ ≤ gap / (8 * (1 + ε + gap)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hθle (show 0 ≤ 2 * (1 + ε + gap) by positivity)
        have hcancel : gap / (8 * (1 + ε + gap)) * (2 * (1 + ε + gap)) = gap / 4 := by
          field_simp [(show 1 + ε + gap ≠ 0 by positivity)] <;> ring
        linarith only [hmul, hcancel]
      have h5 : (1 - 2 * θ) * (1 + ε + gap) ≤ (1 - η) * (1 - 2 * κ) * (1 + ε + gap) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have hring1 : (1 + ε) * (1 + τ) = 1 + ε + (1 + ε) * τ := by ring
      have hring2 : (1 - 2 * θ) * (1 + ε + gap) = 1 + ε + gap - 2 * θ * (1 + ε + gap) := by ring
      linarith only [h1, h2, h4, h5, hring1, hring2, hgap_pos]
    have hmul_contra : 2 * L * (c.D / L + (1 + ε) * (1 + τ)) ≤
        2 * L * ((1 - η) * (1 - 2 * κ) * (1 + ε + gap)) :=
      mul_le_mul_of_nonneg_left hcontra (by linarith only [hL_pos])
    have hquad' : 2 * c₀ * H + c₀ / (2 * (m + 2 : ℝ)) * (max (2 * H - c.a * (m + 2 : ℝ)) 0) ^ 2 ≤
        2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := hquad
    linarith only [hquad', hLHS_ge, hRHS_le, hLHS_strict, hmul_contra]

/-- **Corollary 8 (`cor:upper`):** the deterministic saturating counter (`λ = 1`, `n = ⌈L / a⌉`)
achieves `(2 n + 1) / L ≤ 2 / a + δ` and sign-error `≤ (1 + ε) e_B(r)` for all sufficiently small `r`. -/
theorem universal_upper_witness (c : Channel) {ε : ℝ} (hε : 0 < ε)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∀ δ > 0, ∃ r₀ > 0, ∀ (r : ℝ), 0 < r → r < r₀ →
      let cp := saturatingCounterParam c
      let n := Nat.ceil (logScale r / c.a)
      (2 * (n : ℝ) + 1) / logScale r ≤ 2 / c.a + δ ∧
      ∀ (μP μM : Fin (2 * n + 1) → ℝ),
        (∀ i, 0 ≤ μP i) → (∀ i, 0 ≤ μM i) →
        (∑ i : Fin (2 * n + 1), μP i = 1) →
        (∑ i : Fin (2 * n + 1), μM i = 1) →
        (∀ j, μP j = ∑ i : Fin (2 * n + 1), ((1 - r) * μP i + r * μM i) * cp.plusKernel n i j) →
        (∀ j, μM j = ∑ i : Fin (2 * n + 1), ((1 - r) * μM i + r * μP i) * cp.minusKernel n i j) →
        (1 / 2) * ((∑ i : Fin (2 * n + 1), μP i * signLoss n i.val) +
          (∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val))) ≤ (1 + ε) * eB r := by
  intro δ hδ
  let cp := saturatingCounterParam c
  obtain ⟨K, hK_pos, hbd⟩ := cp.counter_asymptotic_error_bound
  let τ : ℝ := ε / (2 * (1 + ε))
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨r1, hr1_pos, heB⟩ := heB_asymp τ hτ_pos
  let L_req : ℝ := max (3 / δ + 1) (2 * c.D * K / ε + 1)
  refine ⟨min r1 (min (Real.exp (-L_req)) (1 / 4)),
    lt_min hr1_pos (lt_min (Real.exp_pos _) (by linarith)), fun r hr0 hr_lt => ?_⟩
  have hr_lt1 : r < r1 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_exp : r ≤ Real.exp (-L_req) :=
    le_trans hr_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr4 : r ≤ 1 / 4 := le_trans hr_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hL_ge : L_req ≤ logScale r := logScale_ge_of_le_exp_neg hr0 hr_exp
  have hL_pos : 0 < logScale r := logScale_pos hr0 (by linarith)
  have hcp_b : cp.b = c.a := saturatingCounterParam_b c
  have hcp_bg : cp.b * cp.g = c.D := saturatingCounterParam_bg c
  obtain ⟨_, ⟨_, hn_lt⟩, herr⟩ := hbd r hr0 hr4
  rw [hcp_bg] at herr
  rw [hcp_b] at hn_lt herr
  refine ⟨?_, ?_⟩
  · have h3L : 3 / logScale r ≤ δ := by
      have hL1 : 3 / δ ≤ logScale r := by
        have : 3 / δ + 1 ≤ logScale r := le_trans (le_max_left _ _) hL_ge
        linarith
      rw [div_le_iff₀ hL_pos]
      have := mul_le_mul_of_nonneg_left hL1 hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at this
      linarith
    have hnum : 2 * (Nat.ceil (logScale r / c.a) : ℝ) + 1 ≤ 2 * (logScale r / c.a) + 3 := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hL_pos.le
    have hR : (2 * (logScale r / c.a) + 3) / logScale r = 2 / c.a + 3 / logScale r := by
      field_simp [hL_pos.ne', c.a_pos.ne'] <;> ring
    linarith
  · intro μP μM hμP_nn hμM_nn hμP_sum hμM_sum hstatP hstatM
    have h1 := herr μP μM hμP_nn hμM_nn hμP_sum hμM_sum hstatP hstatM
    have heB_lb : (1 - τ) * (r * logScale r / c.D) ≤ eB r := by
      have h := (abs_le.mp (heB r hr0 hr_lt1)).1
      exact (le_div_iff₀ (div_pos (mul_pos hr0 hL_pos) c.D_pos)).mp (by linarith)
    have hKL : K / logScale r ≤ ε / (2 * c.D) := by
      have hL2 : 2 * c.D * K / ε ≤ logScale r := by
        have : 2 * c.D * K / ε + 1 ≤ logScale r := le_trans (le_max_right _ _) hL_ge
        linarith
      rw [div_le_div_iff₀ hL_pos (by linarith [c.D_pos])]
      have hmul := mul_le_mul_of_nonneg_left hL2 hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at hmul
      linarith
    have h2 : r * logScale r / c.D + K * r ≤ (1 + ε) * ((1 - τ) * (r * logScale r / c.D)) := by
      have hLHS : r * logScale r / c.D + K * r = (1 / c.D + K / logScale r) * (r * logScale r) := by
        field_simp [hL_pos.ne', c.D_pos.ne'] <;> ring
      have hRHS : (1 + ε) * ((1 - τ) * (r * logScale r / c.D)) =
          (1 / c.D + ε / (2 * c.D)) * (r * logScale r) := by
        dsimp only [τ]
        field_simp [c.D_pos.ne', (show 1 + ε ≠ 0 by linarith)] <;> ring
      rw [hLHS, hRHS]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_pos hr0 hL_pos).le
    have h3 : (1 + ε) * ((1 - τ) * (r * logScale r / c.D)) ≤ (1 + ε) * eB r :=
      mul_le_mul_of_nonneg_left heB_lb (by linarith)
    linarith

/-- **Theorem 1 (`thm:universal`, Universal nearly-Bayes state coefficient):**
for every `δ > 0`, there exists `ε₀ > 0` such that for every fixed `ε ∈ (0, ε₀)` and every
benchmark `e_B(r) ~ r L / D`, there exists `r₀ > 0` such that at all `r ∈ (0, r₀)`:
1. every stationary `m`-state device with `mapError ≤ (1 + ε) e_B(r)` satisfies
   `m / L ≥ 2 / a - δ`, and
2. the deterministic saturating counter (`λ = 1`, `n = ⌈L / a⌉`) achieves
   `(2 n + 1) / L ≤ 2 / a + δ` with sign-error `≤ (1 + ε) e_B(r)`. -/
theorem universal_nearly_bayes_coefficient (c : Channel)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ (ε : ℝ), 0 < ε → ε < ε₀ →
      ∃ r₀ > 0, ∀ (r : ℝ), 0 < r → r < r₀ →
        (∀ (m : ℕ) (dev : StationaryDevice c r m),
          dev.mapError ≤ (1 + ε) * eB r → 2 / c.a - δ ≤ (m : ℝ) / logScale r) ∧
        (let cp := saturatingCounterParam c
         let n := Nat.ceil (logScale r / c.a)
         (2 * (n : ℝ) + 1) / logScale r ≤ 2 / c.a + δ ∧
         ∀ (μP μM : Fin (2 * n + 1) → ℝ),
           (∀ i, 0 ≤ μP i) → (∀ i, 0 ≤ μM i) →
           (∑ i : Fin (2 * n + 1), μP i = 1) →
           (∑ i : Fin (2 * n + 1), μM i = 1) →
           (∀ j, μP j = ∑ i : Fin (2 * n + 1), ((1 - r) * μP i + r * μM i) * cp.plusKernel n i j) →
           (∀ j, μM j = ∑ i : Fin (2 * n + 1), ((1 - r) * μM i + r * μP i) * cp.minusKernel n i j) →
           (1 / 2) * ((∑ i : Fin (2 * n + 1), μP i * signLoss n i.val) +
             (∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val))) ≤ (1 + ε) * eB r) := by
  intro δ hδ
  let ε₀ : ℝ := min c.a (c.a ^ 3 * δ ^ 2 / 192)
  have hε₀_pos : 0 < ε₀ := lt_min c.a_pos (by have := c.a_pos; positivity)
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_lt => ?_⟩
  have hε_a : ε ≤ c.a := le_trans hε_lt.le (min_le_left _ _)
  have hε_d : ε ≤ c.a ^ 3 * δ ^ 2 / 192 := le_trans hε_lt.le (min_le_right _ _)
  have hq_near : 2 / c.a - δ / 2 ≤ quadLowerCoeff c ε := by
    let t := ε + Real.sqrt (ε ^ 2 + 2 * c.a * ε)
    have ht_nn : 0 ≤ t := add_nonneg hε.le (Real.sqrt_nonneg _)
    have hsq1 : ε ≤ Real.sqrt (3 * c.a * ε) := by
      have h1 : ε ^ 2 ≤ 3 * c.a * ε := by nlinarith
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
        _ ≤ Real.sqrt (3 * c.a * ε) := Real.sqrt_le_sqrt h1
    have hsq2 : Real.sqrt (ε ^ 2 + 2 * c.a * ε) ≤ Real.sqrt (3 * c.a * ε) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hsq3 : Real.sqrt (3 * c.a * ε) ≤ c.a ^ 2 * δ / 8 := by
      have h1 : 3 * c.a * ε ≤ (c.a ^ 2 * δ / 8) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hε_d (show 0 ≤ 3 * c.a by linarith [c.a_pos])
        have hrew : 3 * c.a * (c.a ^ 3 * δ ^ 2 / 192) = (c.a ^ 2 * δ / 8) ^ 2 := by ring
        linarith
      rw [← Real.sqrt_sq (show 0 ≤ c.a ^ 2 * δ / 8 by have := c.a_pos; positivity)]
      exact Real.sqrt_le_sqrt h1
    have ht_le : t ≤ c.a ^ 2 * δ / 4 := by dsimp only [t]; linarith
    have hdiff : 2 / c.a - quadLowerCoeff c ε = 2 * t / (c.a * (c.a + t)) := by
      unfold quadLowerCoeff
      have hadd : c.a + ε + Real.sqrt (ε ^ 2 + 2 * c.a * ε) = c.a + t := by dsimp only [t]; ring
      rw [hadd]
      field_simp [c.a_pos.ne', (show c.a + t ≠ 0 by linarith [c.a_pos])] <;> ring
    have hden_ge : c.a ^ 2 ≤ c.a * (c.a + t) := by nlinarith [c.a_pos]
    have h1 : 2 * t / (c.a * (c.a + t)) ≤ 2 * t / c.a ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos c.a_pos) hden_ge
    have h2 : 2 * t / c.a ^ 2 ≤ δ / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos c.a_pos)]
      linarith
    linarith
  obtain ⟨r1, hr1_pos, hlo⟩ := universal_quadratic_lower c hε eB heB_asymp (δ / 2) (by linarith)
  obtain ⟨r2, hr2_pos, hhi⟩ := universal_upper_witness c hε eB heB_asymp δ hδ
  refine ⟨min r1 r2, lt_min hr1_pos hr2_pos, fun r hr0 hr_lt => ?_⟩
  have hr1 : r < r1 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr2 : r < r2 := lt_of_lt_of_le hr_lt (min_le_right _ _)
  refine ⟨fun m dev hfeas => ?_, hhi r hr0 hr2⟩
  have h1 := hlo r hr0 hr1 m dev hfeas
  linarith

/-! ### 4. Proposition 13 (`prop:sandwich`): covering-inequality fixed-tolerance lower bound -/

/-- **Proposition 13 (`prop:sandwich`, eq. (6), integrated covering lower bound):**
for every fixed `ε > 0`, benchmark `e_B(r) ~ r L / D`, and `δ > 0`, eventually every feasible
stationary `m`-state device satisfies `m / L ≥ 2 / (a + z_ε) - δ`, where `ψ(z_ε) / (a + z_ε) = ε`. -/
theorem sandwich_covering_lower (c : Channel) {ε : ℝ} (hε : 0 < ε)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∀ δ > 0, ∃ r₀ > 0, ∀ (r : ℝ), 0 < r → r < r₀ →
      ∀ (m : ℕ) (dev : StationaryDevice c r m),
        dev.mapError ≤ (1 + ε) * eB r →
        2 / (c.a + zEps c hε) - δ ≤ (m : ℝ) / logScale r := by
  intro δ hδ
  let qε : ℝ := 2 / (c.a + zEps c hε)
  have haz_pos : 0 < c.a + zEps c hε := add_pos c.a_pos (zEps_pos c hε)
  have hqε_pos : 0 < qε := div_pos two_pos haz_pos
  by_cases hbig : qε ≤ δ
  · refine ⟨1 / 2, by linarith, fun r hr0 hr_lt m dev _ => ?_⟩
    have hL_pos : 0 < logScale r := logScale_pos hr0 (by linarith)
    have hnn : 0 ≤ (m : ℝ) / logScale r := div_nonneg (Nat.cast_nonneg m) hL_pos.le
    linarith
  · push_neg at hbig
    let q0 : ℝ := qε - δ / 2
    have hq0_pos : 0 < q0 := by dsimp only [q0]; linarith
    have hq0_lt : q0 < qε := by dsimp only [q0]; linarith
    have h2q0_gt : c.a + zEps c hε < 2 / q0 := by
      have h := div_lt_div_of_pos_left two_pos hq0_pos hq0_lt
      have hrew : 2 / qε = c.a + zEps c hε := by dsimp only [qε]; field_simp [haz_pos.ne'] <;> ring
      linarith
    let κ1 : ℝ := (2 / q0 - (c.a + zEps c hε)) / (4 * (2 / q0))
    have hκ1_pos : 0 < κ1 := div_pos (sub_pos.mpr h2q0_gt) (by positivity)
    have hκ1_lt : κ1 < 1 / 4 := by
      dsimp only [κ1]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    let h0 : ℝ := 2 * (1 - 2 * κ1) / q0
    have hh0_gt : c.a + zEps c hε < h0 := by
      dsimp only [h0, κ1]
      have h2q : 2 / q0 ≠ 0 := (div_pos two_pos hq0_pos).ne'
      have hrew : 2 * (1 - 2 * ((2 / q0 - (c.a + zEps c hε)) / (4 * (2 / q0)))) / q0 =
          (2 / q0 + (c.a + zEps c hε)) / 2 := by
        field_simp [hq0_pos.ne', h2q] <;> ring
      rw [hrew]
      linarith
    let z0 : ℝ := h0 - c.a
    have hz0_gt : zEps c hε < z0 := by dsimp only [z0]; linarith
    have hz0_pos : 0 < z0 := lt_trans (zEps_pos c hε) hz0_gt
    have hgap_pos : 0 < psi z0 / (c.a + z0) - ε := by
      rw [← psi_zEps_div c hε]
      exact sub_pos.mpr (psi_div_add_strictMonoOn c.a_pos (zEps_pos c hε).le hz0_pos.le hz0_gt)
    let gap := psi z0 / (c.a + z0) - ε
    let θ : ℝ := min (1 / 4) (gap / (8 * (1 + ε + gap)))
    have hθ_pos : 0 < θ := lt_min (by linarith) (div_pos hgap_pos (by positivity))
    let κ : ℝ := min κ1 (θ / 2)
    have hκ_pos : 0 < κ := lt_min hκ1_pos (by positivity)
    have hκ_half : κ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let η : ℝ := θ
    have hη_pos : 0 < η := hθ_pos
    have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let τ : ℝ := min (1 / 2) (gap / (4 * (1 + ε)))
    have hτ_pos : 0 < τ := lt_min (by linarith) (div_pos hgap_pos (by positivity))
    obtain ⟨r_eB, hr_eB_pos, heB⟩ := heB_asymp τ hτ_pos
    let C : ℝ := 2 * (1 + ε) / c.D
    have hC_pos : 0 < C := by have := c.D_pos; positivity
    obtain ⟨r_band, hr_band_pos, hr_band_4, hband⟩ :=
      band_parameters c hC_pos hκ_pos hκ_half hη_pos hη_lt1
    let L_req : ℝ := max (4 / δ + 1) (4 * c.D / gap + 1)
    refine ⟨min r_eB (min r_band (Real.exp (-L_req))),
      lt_min hr_eB_pos (lt_min hr_band_pos (Real.exp_pos _)), fun r hr0 hr_lt m dev hfeas => ?_⟩
    have hr_eB : r < r_eB := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hr_b : r < r_band := lt_of_lt_of_le hr_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hr_exp : r ≤ Real.exp (-L_req) :=
      le_trans hr_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
    have hr_half : r < 1 / 2 := lt_of_lt_of_le hr_b (by linarith)
    obtain ⟨hL_gt1, hAB, hBa, hsig_gt, hc₀_wrap⟩ := hband r hr0 hr_b
    have hL_ge : L_req ≤ logScale r := logScale_ge_of_le_exp_neg hr0 hr_exp
    set L := logScale r
    have hL_pos : 0 < L := by linarith
    have heB_ub : eB r ≤ (1 + τ) * (r * L / c.D) := by
      have h := (abs_le.mp (heB r hr0 hr_eB)).2
      exact (div_le_iff₀ (div_pos (mul_pos hr0 hL_pos) c.D_pos)).mp (by linarith)
    have herr_le : dev.mapError ≤ C * (r * L) := by
      have h1 : (1 + ε) * eB r ≤ (1 + ε) * ((1 + τ) * (r * L / c.D)) :=
        mul_le_mul_of_nonneg_left heB_ub (by linarith)
      have h2 : 1 + τ ≤ 2 := by linarith [min_le_left (1 / 2) (gap / (4 * (1 + ε)))]
      have h3 : (1 + ε) * ((1 + τ) * (r * L / c.D)) ≤ C * (r * L) := by
        dsimp only [C]
        have hnn : 0 ≤ (1 + ε) * (r * L / c.D) := by have := c.D_pos; positivity
        have hrew1 : (1 + ε) * ((1 + τ) * (r * L / c.D)) = (1 + τ) * ((1 + ε) * (r * L / c.D)) := by ring
        have hrew2 : 2 * (1 + ε) / c.D * (r * L) = 2 * ((1 + ε) * (r * L / c.D)) := by ring
        nlinarith only [h2, hnn, hrew1, hrew2]
      linarith
    by_contra hmlt
    push_neg at hmlt
    have hc₀_gt := hc₀_wrap m dev herr_le
    set c₀ := 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid (-(1 - κ) * L) - r)
    have hc₀_pos : 0 < c₀ := by linarith only [hc₀_gt, hη_lt1]
    have hcov := dev.posterior_covering_inequality hr0 hr_half hAB hBa hsig_gt hc₀_pos
    set H := -κ * L - -(1 - κ) * L
    have hH_eq : H = (1 - 2 * κ) * L := by dsimp only [H]; ring
    have hH_pos : 0 < H := by rw [hH_eq]; exact mul_pos (by linarith only [hκ_half]) hL_pos
    have hm2_pos : 0 < (m + 2 : ℝ) := by positivity
    have hm2_le : (m + 2 : ℝ) / L ≤ q0 := by
      have h2L : 2 / L < δ / 2 := by
        have hL1 : 4 / δ < L := by
          have : 4 / δ + 1 ≤ L := le_trans (le_max_left _ _) hL_ge
          linarith only [this]
        rw [div_lt_iff₀ hL_pos]
        have hmul := mul_lt_mul_of_pos_left hL1 hδ
        rw [mul_div_cancel₀ _ hδ.ne'] at hmul
        linarith only [hmul]
      have hsplit : (m + 2 : ℝ) / L = (m : ℝ) / L + 2 / L := by ring
      dsimp only [q0]
      linarith only [hmlt, h2L, hsplit]
    let hr_gap : ℝ := 2 * H / (m + 2 : ℝ)
    have hhr_ge : h0 ≤ hr_gap := by
      have h1 : 1 - 2 * κ1 ≤ 1 - 2 * κ := by linarith only [min_le_left κ1 (θ / 2)]
      have h2 : 2 * (1 - 2 * κ1) ≤ 2 * (1 - 2 * κ) := by linarith only [h1]
      have hrew : hr_gap = 2 * (1 - 2 * κ) / ((m + 2 : ℝ) / L) := by
        dsimp only [hr_gap]; rw [hH_eq]; field_simp [hm2_pos.ne', hL_pos.ne'] <;> ring
      rw [hrew]
      exact le_trans (div_le_div_of_nonneg_right h2 hq0_pos.le)
        (div_le_div_of_nonneg_left (show 0 ≤ 2 * (1 - 2 * κ) by linarith only [hκ_half]) (div_pos hm2_pos hL_pos) hm2_le)
    let zr : ℝ := hr_gap - c.a
    have hzr_ge : z0 ≤ zr := by dsimp only [zr, z0]; linarith only [hhr_ge]
    have hzr_pos : 0 < zr := lt_of_lt_of_le hz0_pos hzr_ge
    have hpsi_mono : psi z0 / (c.a + z0) ≤ psi zr / (c.a + zr) :=
      (psi_div_add_strictMonoOn c.a_pos).monotoneOn hz0_pos.le hzr_pos.le hzr_ge
    have hLHS_ge : 2 * c₀ * H * (1 + ε + gap) ≤
        2 * c₀ * H + c₀ * (m + 2 : ℝ) * psi (max (2 * H / (m + 2 : ℝ) - c.a) 0) := by
      have hmax_eq : max (2 * H / (m + 2 : ℝ) - c.a) 0 = zr :=
        max_eq_left hzr_pos.le
      rw [hmax_eq]
      have hazr : c.a + zr = 2 * H / (m + 2 : ℝ) := by dsimp only [zr, hr_gap]; ring
      have hrew : 2 * c₀ * H + c₀ * (m + 2 : ℝ) * psi zr =
          2 * c₀ * H * (1 + psi zr / (c.a + zr)) := by
        rw [hazr]
        field_simp [hm2_pos.ne', hH_pos.ne'] <;> ring
      rw [hrew]
      have hge_fac : 1 + ε + gap ≤ 1 + psi zr / (c.a + zr) := by dsimp only [gap]; linarith only [hpsi_mono]
      exact mul_le_mul_of_nonneg_left hge_fac (by positivity)
    have hRHS_le : 2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) ≤
        2 * L * (c.D / L + (1 + ε) * (1 + τ)) := by
      have hD := c.D_pos
      have h1 : (1 - 2 * r) * dev.mapError ≤ dev.mapError := by nlinarith only [hr0, dev.mapError_nonneg]
      have h2 : 2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) ≤
          2 * c.D / r * (r + (1 + ε) * ((1 + τ) * (r * L / c.D))) :=
        mul_le_mul_of_nonneg_left (by
          have := mul_le_mul_of_nonneg_left heB_ub (show 0 ≤ 1 + ε by linarith only [hε])
          linarith only [h1, hfeas, this]) (by positivity)
      have h3 : 2 * c.D / r * (r + (1 + ε) * ((1 + τ) * (r * L / c.D))) =
          2 * L * (c.D / L + (1 + ε) * (1 + τ)) := by
        field_simp [hr0.ne', c.D_pos.ne', hL_pos.ne'] <;> ring
      linarith only [h2, h3]
    have hLHS_strict : 2 * L * ((1 - η) * (1 - 2 * κ) * (1 + ε + gap)) < 2 * c₀ * H * (1 + ε + gap) := by
      rw [hH_eq]
      have h1 : (1 - η) * (1 - 2 * κ) < c₀ * (1 - 2 * κ) :=
        mul_lt_mul_of_pos_right hc₀_gt (by linarith only [hκ_half])
      have h2 := mul_lt_mul_of_pos_right h1 (show 0 < 2 * L * (1 + ε + gap) by positivity)
      have hL1 : 2 * L * ((1 - η) * (1 - 2 * κ) * (1 + ε + gap)) =
          (1 - η) * (1 - 2 * κ) * (2 * L * (1 + ε + gap)) := by ring
      have hR1 : 2 * c₀ * ((1 - 2 * κ) * L) * (1 + ε + gap) =
          c₀ * (1 - 2 * κ) * (2 * L * (1 + ε + gap)) := by ring
      linarith only [h2, hL1, hR1]
    have hcontra : c.D / L + (1 + ε) * (1 + τ) ≤ (1 - η) * (1 - 2 * κ) * (1 + ε + gap) := by
      have h1 : c.D / L < gap / 4 := by
        have hL2 : 4 * c.D / gap < L := by
          have : 4 * c.D / gap + 1 ≤ L := le_trans (le_max_right _ _) hL_ge
          linarith only [this]
        rw [div_lt_iff₀ hL_pos]
        have hmul := mul_lt_mul_of_pos_left hL2 hgap_pos
        rw [mul_div_cancel₀ _ hgap_pos.ne'] at hmul
        linarith only [hmul]
      have h2 : (1 + ε) * τ ≤ gap / 4 := by
        have hτle : τ ≤ gap / (4 * (1 + ε)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hτle (show 0 ≤ 1 + ε by linarith only [hε])
        have hcancel : (1 + ε) * (gap / (4 * (1 + ε))) = gap / 4 := by
          field_simp [(show 1 + ε ≠ 0 by linarith only [hε])] <;> ring
        linarith only [hmul, hcancel]
      have h3 : 1 - 2 * θ ≤ (1 - η) * (1 - 2 * κ) := by
        have hκθ : 2 * κ ≤ θ := by linarith only [min_le_right κ1 (θ / 2)]
        have h1' : (1 - θ) * (1 - θ) ≤ (1 - η) * (1 - 2 * κ) := by dsimp only [η]; nlinarith only [hκθ, hη_lt1]
        have hsq : (1 - θ) * (1 - θ) - (1 - 2 * θ) = θ ^ 2 := by ring
        linarith only [h1', hsq, sq_nonneg θ]
      have h4 : 2 * θ * (1 + ε + gap) ≤ gap / 4 := by
        have hθle : θ ≤ gap / (8 * (1 + ε + gap)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hθle (show 0 ≤ 2 * (1 + ε + gap) by positivity)
        have hcancel : gap / (8 * (1 + ε + gap)) * (2 * (1 + ε + gap)) = gap / 4 := by
          field_simp [(show 1 + ε + gap ≠ 0 by positivity)] <;> ring
        linarith only [hmul, hcancel]
      have h5 : (1 - 2 * θ) * (1 + ε + gap) ≤ (1 - η) * (1 - 2 * κ) * (1 + ε + gap) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have hring1 : (1 + ε) * (1 + τ) = 1 + ε + (1 + ε) * τ := by ring
      have hring2 : (1 - 2 * θ) * (1 + ε + gap) = 1 + ε + gap - 2 * θ * (1 + ε + gap) := by ring
      linarith only [h1, h2, h4, h5, hring1, hring2, hgap_pos]
    have hmul_contra : 2 * L * (c.D / L + (1 + ε) * (1 + τ)) ≤
        2 * L * ((1 - η) * (1 - 2 * κ) * (1 + ε + gap)) :=
      mul_le_mul_of_nonneg_left hcontra (by linarith only [hL_pos])
    have hcov' : 2 * c₀ * H + c₀ * (m + 2 : ℝ) * psi (max (2 * H / (m + 2 : ℝ) - c.a) 0) ≤
        2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := hcov
    linarith only [hcov', hLHS_ge, hRHS_le, hLHS_strict, hmul_contra]

/-! ### 5. Theorem 3 (`thm:general-fixed`): general fixed-tolerance frontier -/

/-- **Unified point-certificate lower bound** (Theorem 3 / `thm:general-fixed`, Section 6):
for every fixed `ε > 0`, benchmark `e_B(r) ~ r L / D`, and `δ > 0`, eventually every feasible
stationary `m`-state device satisfies `m / L ≥ 2 / b̂_ε - δ`. -/
theorem general_fixed_point_lower (c : Channel) {ε : ℝ} (hε : 0 < ε)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∀ δ > 0, ∃ r₀ > 0, ∀ (r : ℝ), 0 < r → r < r₀ →
      ∀ (m : ℕ) (dev : StationaryDevice c r m),
        dev.mapError ≤ (1 + ε) * eB r →
        2 / bHat c hε - δ ≤ (m : ℝ) / logScale r := by
  intro δ hδ
  have hb_mem := bHat_mem_Ioo c hε
  have hb_pos : 0 < bHat c hε := lt_trans c.a_pos hb_mem.1
  let qε : ℝ := 2 / bHat c hε
  have hqε_pos : 0 < qε := div_pos two_pos hb_pos
  by_cases hbig : qε ≤ δ
  · refine ⟨1 / 2, by linarith, fun r hr0 hr_lt m dev _ => ?_⟩
    have hL_pos : 0 < logScale r := logScale_pos hr0 (by linarith)
    have hnn : 0 ≤ (m : ℝ) / logScale r := div_nonneg (Nat.cast_nonneg m) hL_pos.le
    linarith
  · push_neg at hbig
    let q0 : ℝ := qε - δ / 2
    have hq0_pos : 0 < q0 := by dsimp only [q0]; linarith
    have hq0_lt : q0 < qε := by dsimp only [q0]; linarith
    have h2q0_gt : bHat c hε < 2 / q0 := by
      have h := div_lt_div_of_pos_left two_pos hq0_pos hq0_lt
      have hrew : 2 / qε = bHat c hε := by dsimp only [qε]; field_simp [hb_pos.ne'] <;> ring
      linarith
    let κ1 : ℝ := (2 / q0 - bHat c hε) / (4 * (2 / q0))
    have hκ1_pos : 0 < κ1 := div_pos (sub_pos.mpr h2q0_gt) (by positivity)
    have hκ1_lt : κ1 < 1 / 4 := by
      dsimp only [κ1]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    let h0_raw : ℝ := 2 * (1 - 2 * κ1) / q0
    have hh0_raw_gt : bHat c hε < h0_raw := by
      dsimp only [h0_raw, κ1]
      have h2q : 2 / q0 ≠ 0 := (div_pos two_pos hq0_pos).ne'
      have hrew : 2 * (1 - 2 * ((2 / q0 - bHat c hε) / (4 * (2 / q0)))) / q0 =
          (2 / q0 + bHat c hε) / 2 := by
        field_simp [hq0_pos.ne', h2q] <;> ring
      rw [hrew]
      linarith
    let h0 : ℝ := min h0_raw ((bHat c hε + 2 * c.a) / 2)
    have hh0_gt : bHat c hε < h0 := lt_min hh0_raw_gt (by linarith [hb_mem.2])
    have hh0_lt_2a : h0 < 2 * c.a := lt_of_le_of_lt (min_le_right _ _) (by linarith [hb_mem.2])
    have hh0_ge_a : c.a ≤ h0 := le_trans hb_mem.1.le hh0_gt.le
    have hgap_pos : 0 < upsilonStar c h0 / h0 - (1 + ε) := by
      rw [← upsilonStar_bHat_div c hε]
      exact sub_pos.mpr (upsilonStar_div_id_strictMonoOn c
        ⟨hb_mem.1.le, hb_mem.2⟩ ⟨hh0_ge_a, hh0_lt_2a⟩ hh0_gt)
    let gap := upsilonStar c h0 / h0 - (1 + ε)
    let θ : ℝ := min (1 / 4) (gap / (8 * (1 + ε + gap)))
    have hθ_pos : 0 < θ := lt_min (by linarith) (div_pos hgap_pos (by positivity))
    let κ : ℝ := min κ1 (θ / 2)
    have hκ_pos : 0 < κ := lt_min hκ1_pos (by positivity)
    have hκ_half : κ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let η : ℝ := θ
    have hη_pos : 0 < η := hθ_pos
    have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let τ : ℝ := min (1 / 2) (gap / (4 * (1 + ε)))
    have hτ_pos : 0 < τ := lt_min (by linarith) (div_pos hgap_pos (by positivity))
    obtain ⟨r_eB, hr_eB_pos, heB⟩ := heB_asymp τ hτ_pos
    let C : ℝ := 2 * (1 + ε) / c.D
    have hC_pos : 0 < C := by have := c.D_pos; positivity
    obtain ⟨r_band, hr_band_pos, hr_band_4, hband⟩ :=
      band_parameters c hC_pos hκ_pos hκ_half hη_pos hη_lt1
    let L_req : ℝ := max (4 / δ + 1) (4 * c.D / gap + 1)
    refine ⟨min r_eB (min r_band (Real.exp (-L_req))),
      lt_min hr_eB_pos (lt_min hr_band_pos (Real.exp_pos _)), fun r hr0 hr_lt m dev hfeas => ?_⟩
    have hr_eB : r < r_eB := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hr_b : r < r_band := lt_of_lt_of_le hr_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hr_exp : r ≤ Real.exp (-L_req) :=
      le_trans hr_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
    have hr_half : r < 1 / 2 := lt_of_lt_of_le hr_b (by linarith)
    obtain ⟨hL_gt1, hAB, hBa, hsig_gt, hc₀_wrap⟩ := hband r hr0 hr_b
    have hL_ge : L_req ≤ logScale r := logScale_ge_of_le_exp_neg hr0 hr_exp
    set L := logScale r
    have hL_pos : 0 < L := by linarith
    have heB_ub : eB r ≤ (1 + τ) * (r * L / c.D) := by
      have h := (abs_le.mp (heB r hr0 hr_eB)).2
      exact (div_le_iff₀ (div_pos (mul_pos hr0 hL_pos) c.D_pos)).mp (by linarith)
    have herr_le : dev.mapError ≤ C * (r * L) := by
      have h1 : (1 + ε) * eB r ≤ (1 + ε) * ((1 + τ) * (r * L / c.D)) :=
        mul_le_mul_of_nonneg_left heB_ub (by linarith)
      have h2 : 1 + τ ≤ 2 := by linarith [min_le_left (1 / 2) (gap / (4 * (1 + ε)))]
      have h3 : (1 + ε) * ((1 + τ) * (r * L / c.D)) ≤ C * (r * L) := by
        dsimp only [C]
        have hnn : 0 ≤ (1 + ε) * (r * L / c.D) := by have := c.D_pos; positivity
        have hrew1 : (1 + ε) * ((1 + τ) * (r * L / c.D)) = (1 + τ) * ((1 + ε) * (r * L / c.D)) := by ring
        have hrew2 : 2 * (1 + ε) / c.D * (r * L) = 2 * ((1 + ε) * (r * L / c.D)) := by ring
        nlinarith only [h2, hnn, hrew1, hrew2]
      linarith
    by_contra hmlt
    push_neg at hmlt
    have hc₀_gt := hc₀_wrap m dev herr_le
    set c₀ := 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid (-(1 - κ) * L) - r)
    have hc₀_pos : 0 < c₀ := by linarith only [hc₀_gt, hη_lt1]
    obtain ⟨hhr_lt_2a, hpt⟩ :=
      point_certificate_covering_inequality dev hr0 hr_half hAB hBa hsig_gt hc₀_pos
    set H := -κ * L - -(1 - κ) * L
    have hH_eq : H = (1 - 2 * κ) * L := by dsimp only [H]; ring
    have hH_pos : 0 < H := by rw [hH_eq]; exact mul_pos (by linarith only [hκ_half]) hL_pos
    have hm2_pos : 0 < (m + 2 : ℝ) := by positivity
    have hm2_le : (m + 2 : ℝ) / L ≤ q0 := by
      have h2L : 2 / L < δ / 2 := by
        have hL1 : 4 / δ < L := by
          have : 4 / δ + 1 ≤ L := le_trans (le_max_left _ _) hL_ge
          linarith only [this]
        rw [div_lt_iff₀ hL_pos]
        have hmul := mul_lt_mul_of_pos_left hL1 hδ
        rw [mul_div_cancel₀ _ hδ.ne'] at hmul
        linarith only [hmul]
      have hsplit : (m + 2 : ℝ) / L = (m : ℝ) / L + 2 / L := by ring
      dsimp only [q0]
      linarith only [hmlt, h2L, hsplit]
    let hr_gap : ℝ := 2 * H / (m + 2 : ℝ)
    have hhr_ge_h0 : h0 ≤ hr_gap := by
      have h1 : 1 - 2 * κ1 ≤ 1 - 2 * κ := by linarith only [min_le_left κ1 (θ / 2)]
      have h2 : 2 * (1 - 2 * κ1) ≤ 2 * (1 - 2 * κ) := by linarith only [h1]
      have hrew : hr_gap = 2 * (1 - 2 * κ) / ((m + 2 : ℝ) / L) := by
        dsimp only [hr_gap]; rw [hH_eq]; field_simp [hm2_pos.ne', hL_pos.ne'] <;> ring
      have hraw : h0_raw ≤ hr_gap := by
        rw [hrew]
        exact le_trans (div_le_div_of_nonneg_right h2 hq0_pos.le)
          (div_le_div_of_nonneg_left (show 0 ≤ 2 * (1 - 2 * κ) by linarith only [hκ_half]) (div_pos hm2_pos hL_pos) hm2_le)
      exact le_trans (min_le_left _ _) hraw
    have hups_mono : upsilonStar c h0 / h0 ≤ upsilonStar c hr_gap / hr_gap :=
      (upsilonStar_div_id_strictMonoOn c).monotoneOn
        ⟨hh0_ge_a, hh0_lt_2a⟩ ⟨le_trans hh0_ge_a hhr_ge_h0, hhr_lt_2a⟩ hhr_ge_h0
    have hLHS_ge : 2 * c₀ * H * (1 + ε + gap) ≤
        c₀ * (m + 2 : ℝ) * upsilonStar c (2 * H / (m + 2 : ℝ)) := by
      change 2 * c₀ * H * (1 + ε + gap) ≤ c₀ * (m + 2 : ℝ) * upsilonStar c hr_gap
      have hrew : c₀ * (m + 2 : ℝ) * upsilonStar c hr_gap =
          2 * c₀ * H * (upsilonStar c hr_gap / hr_gap) := by
        have hhr_pos : 0 < hr_gap := div_pos (by linarith only [hH_pos]) hm2_pos
        dsimp only [hr_gap] at hhr_pos ⊢
        field_simp [hm2_pos.ne', hH_pos.ne'] <;> ring
      rw [hrew]
      have hge_fac : 1 + ε + gap ≤ upsilonStar c hr_gap / hr_gap := by dsimp only [gap]; linarith only [hups_mono]
      exact mul_le_mul_of_nonneg_left hge_fac (by positivity)
    have hRHS_le : 2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) ≤
        2 * L * (c.D / L + (1 + ε) * (1 + τ)) := by
      have hD := c.D_pos
      have h1 : (1 - 2 * r) * dev.mapError ≤ dev.mapError := by nlinarith only [hr0, dev.mapError_nonneg]
      have h2 : 2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) ≤
          2 * c.D / r * (r + (1 + ε) * ((1 + τ) * (r * L / c.D))) :=
        mul_le_mul_of_nonneg_left (by
          have := mul_le_mul_of_nonneg_left heB_ub (show 0 ≤ 1 + ε by linarith only [hε])
          linarith only [h1, hfeas, this]) (by positivity)
      have h3 : 2 * c.D / r * (r + (1 + ε) * ((1 + τ) * (r * L / c.D))) =
          2 * L * (c.D / L + (1 + ε) * (1 + τ)) := by
        field_simp [hr0.ne', c.D_pos.ne', hL_pos.ne'] <;> ring
      linarith only [h2, h3]
    have hLHS_strict : 2 * L * ((1 - η) * (1 - 2 * κ) * (1 + ε + gap)) < 2 * c₀ * H * (1 + ε + gap) := by
      rw [hH_eq]
      have h1 : (1 - η) * (1 - 2 * κ) < c₀ * (1 - 2 * κ) :=
        mul_lt_mul_of_pos_right hc₀_gt (by linarith only [hκ_half])
      have h2 := mul_lt_mul_of_pos_right h1 (show 0 < 2 * L * (1 + ε + gap) by positivity)
      have hL1 : 2 * L * ((1 - η) * (1 - 2 * κ) * (1 + ε + gap)) =
          (1 - η) * (1 - 2 * κ) * (2 * L * (1 + ε + gap)) := by ring
      have hR1 : 2 * c₀ * ((1 - 2 * κ) * L) * (1 + ε + gap) =
          c₀ * (1 - 2 * κ) * (2 * L * (1 + ε + gap)) := by ring
      linarith only [h2, hL1, hR1]
    have hcontra : c.D / L + (1 + ε) * (1 + τ) ≤ (1 - η) * (1 - 2 * κ) * (1 + ε + gap) := by
      have h1 : c.D / L < gap / 4 := by
        have hL2 : 4 * c.D / gap < L := by
          have : 4 * c.D / gap + 1 ≤ L := le_trans (le_max_right _ _) hL_ge
          linarith only [this]
        rw [div_lt_iff₀ hL_pos]
        have hmul := mul_lt_mul_of_pos_left hL2 hgap_pos
        rw [mul_div_cancel₀ _ hgap_pos.ne'] at hmul
        linarith only [hmul]
      have h2 : (1 + ε) * τ ≤ gap / 4 := by
        have hτle : τ ≤ gap / (4 * (1 + ε)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hτle (show 0 ≤ 1 + ε by linarith only [hε])
        have hcancel : (1 + ε) * (gap / (4 * (1 + ε))) = gap / 4 := by
          field_simp [(show 1 + ε ≠ 0 by linarith only [hε])] <;> ring
        linarith only [hmul, hcancel]
      have h3 : 1 - 2 * θ ≤ (1 - η) * (1 - 2 * κ) := by
        have hκθ : 2 * κ ≤ θ := by linarith only [min_le_right κ1 (θ / 2)]
        have h1' : (1 - θ) * (1 - θ) ≤ (1 - η) * (1 - 2 * κ) := by dsimp only [η]; nlinarith only [hκθ, hη_lt1]
        have hsq : (1 - θ) * (1 - θ) - (1 - 2 * θ) = θ ^ 2 := by ring
        linarith only [h1', hsq, sq_nonneg θ]
      have h4 : 2 * θ * (1 + ε + gap) ≤ gap / 4 := by
        have hθle : θ ≤ gap / (8 * (1 + ε + gap)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hθle (show 0 ≤ 2 * (1 + ε + gap) by positivity)
        have hcancel : gap / (8 * (1 + ε + gap)) * (2 * (1 + ε + gap)) = gap / 4 := by
          field_simp [(show 1 + ε + gap ≠ 0 by positivity)] <;> ring
        linarith only [hmul, hcancel]
      have h5 : (1 - 2 * θ) * (1 + ε + gap) ≤ (1 - η) * (1 - 2 * κ) * (1 + ε + gap) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have hring1 : (1 + ε) * (1 + τ) = 1 + ε + (1 + ε) * τ := by ring
      have hring2 : (1 - 2 * θ) * (1 + ε + gap) = 1 + ε + gap - 2 * θ * (1 + ε + gap) := by ring
      linarith only [h1, h2, h4, h5, hring1, hring2, hgap_pos]
    have hmul_contra : 2 * L * (c.D / L + (1 + ε) * (1 + τ)) ≤
        2 * L * ((1 - η) * (1 - 2 * κ) * (1 + ε + gap)) :=
      mul_le_mul_of_nonneg_left hcontra (by linarith only [hL_pos])
    have hpt' : c₀ * (m + 2 : ℝ) * upsilonStar c (2 * H / (m + 2 : ℝ)) ≤
        2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := hpt
    linarith only [hpt', hLHS_ge, hRHS_le, hLHS_strict, hmul_contra]

/-- **Theorem 3 (`thm:general-fixed`, Part (i)):** for every fixed `ε ≥ ε_η^*` and benchmark
`e_B(r) ~ r L / D`, the general controller frontier is exact and equals `2 / b_ε`:
1. every feasible stationary `m`-state device eventually satisfies `m / L ≥ 2 / b_ε - δ`, and
2. a constant-acceptance causal counter eventually achieves `(2 n + 1) / L ≤ 2 / b_ε + δ` with
   sign-error `≤ (1 + ε) e_B(r)`. -/
theorem general_fixed_above_threshold (c : Channel) {ε : ℝ} (hge : epsStar c ≤ ε)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    let hε : 0 < ε := lt_of_lt_of_le (epsStar_pos c) hge
    ∀ δ > 0, ∃ (cp : CounterParam c) (r₀ : ℝ), 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r < r₀ →
        (∀ (m : ℕ) (dev : StationaryDevice c r m),
          dev.mapError ≤ (1 + ε) * eB r → 2 / bEps c hε - δ ≤ (m : ℝ) / logScale r) ∧
        (let n := Nat.ceil (logScale r / cp.b)
         (2 * (n : ℝ) + 1) / logScale r ≤ 2 / bEps c hε + δ ∧
         ∀ (μP μM : Fin (2 * n + 1) → ℝ),
           (∀ i, 0 ≤ μP i) → (∀ i, 0 ≤ μM i) →
           (∑ i : Fin (2 * n + 1), μP i = 1) →
           (∑ i : Fin (2 * n + 1), μM i = 1) →
           (∀ j, μP j = ∑ i : Fin (2 * n + 1), ((1 - r) * μP i + r * μM i) * cp.plusKernel n i j) →
           (∀ j, μM j = ∑ i : Fin (2 * n + 1), ((1 - r) * μM i + r * μP i) * cp.minusKernel n i j) →
           (1 / 2) * ((∑ i : Fin (2 * n + 1), μP i * signLoss n i.val) +
             (∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val))) ≤ (1 + ε) * eB r) := by
  intro hε δ hδ
  obtain ⟨r1, hr1_pos, hlo⟩ := general_fixed_point_lower c hε eB heB_asymp δ hδ
  obtain ⟨cp, r2, hr2_pos, hhi⟩ := sign_counter_frontier_upper c hε eB heB_asymp δ hδ
  refine ⟨cp, min r1 r2, lt_min hr1_pos hr2_pos, fun r hr0 hr_lt => ?_⟩
  have hr1 : r < r1 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr2 : r < r2 := lt_of_lt_of_le hr_lt (min_le_right _ _)
  refine ⟨fun m dev hfeas => ?_, hhi r hr0 hr2⟩
  have h1 := hlo r hr0 hr1 m dev hfeas
  rwa [bHat_eq_bEps_of_ge c hε hge] at h1

/-- **Theorem 3 (`thm:general-fixed`, Part (ii)):** for every fixed `0 < ε < ε_η^*` and benchmark
`e_B(r) ~ r L / D`, eventually every feasible stationary `m`-state device satisfies
`m / L ≥ 2 (ϰ_η - 1 - ε) / (a ϰ_η) - δ`. -/
theorem general_fixed_below_threshold (c : Channel) {ε : ℝ} (hε : 0 < ε) (hlt : ε < epsStar c)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∀ δ > 0, ∃ r₀ > 0, ∀ (r : ℝ), 0 < r → r < r₀ →
      ∀ (m : ℕ) (dev : StationaryDevice c r m),
        dev.mapError ≤ (1 + ε) * eB r →
        2 * (kappa c - 1 - ε) / (c.a * kappa c) - δ ≤ (m : ℝ) / logScale r := by
  intro δ hδ
  obtain ⟨r₀, hr₀_pos, hlo⟩ := general_fixed_point_lower c hε eB heB_asymp δ hδ
  have heq : 2 / bHat c hε = 2 * (kappa c - 1 - ε) / (c.a * kappa c) := by
    rw [bHat_eq_linear_of_lt c hε hlt]
    have ha : c.a ≠ 0 := c.a_pos.ne'
    have hk : kappa c ≠ 0 := (kappa_pos c).ne'
    have hden_ne : kappa c - 1 - ε ≠ 0 := by
      have hb_pos : 0 < bHat c hε := lt_trans c.a_pos (bHat_mem_Ioo c hε).1
      rw [bHat_eq_linear_of_lt c hε hlt] at hb_pos
      intro h0
      rw [h0, div_zero] at hb_pos
      exact lt_irrefl 0 hb_pos
    field_simp <;> ring
  refine ⟨r₀, hr₀_pos, fun r hr0 hr_lt m dev hfeas => ?_⟩
  have h1 := hlo r hr0 hr_lt m dev hfeas
  rwa [heq] at h1

/-! ### 6. Corollary 16 (`cor:endpoint`): Large-tolerance outer endpoint `1 / a` -/

/-- **Corollary 16 (`cor:endpoint`, Large-tolerance outer endpoint):**
for every `δ > 0` and benchmark `e_B(r) ~ r L / D`, there exists `E > 0` such that for every
fixed `ε > E`, there exists `cp : CounterParam c` and `r₀ > 0` such that at all `r ∈ (0, r₀)`:
1. every feasible stationary `m`-state device satisfies `m / L ≥ 1 / a`, and
2. `cp` achieves `(2 n + 1) / L ≤ 1 / a + δ` with sign-error `≤ (1 + ε) e_B(r)`. -/
theorem large_tolerance_outer_endpoint (c : Channel)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∀ δ > 0, ∃ E > 0, ∀ (ε : ℝ) (hε : 0 < ε), E < ε →
      ∃ (cp : CounterParam c) (r₀ : ℝ), 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r < r₀ →
          (∀ (m : ℕ) (dev : StationaryDevice c r m),
            dev.mapError ≤ (1 + ε) * eB r → 1 / c.a ≤ (m : ℝ) / logScale r) ∧
          (let n := Nat.ceil (logScale r / cp.b)
           (2 * (n : ℝ) + 1) / logScale r ≤ 1 / c.a + δ ∧
           ∀ (μP μM : Fin (2 * n + 1) → ℝ),
             (∀ i, 0 ≤ μP i) → (∀ i, 0 ≤ μM i) →
             (∑ i : Fin (2 * n + 1), μP i = 1) →
             (∑ i : Fin (2 * n + 1), μM i = 1) →
             (∀ j, μP j = ∑ i : Fin (2 * n + 1), ((1 - r) * μP i + r * μM i) * cp.plusKernel n i j) →
             (∀ j, μM j = ∑ i : Fin (2 * n + 1), ((1 - r) * μM i + r * μP i) * cp.minusKernel n i j) →
             (1 / 2) * ((∑ i : Fin (2 * n + 1), μP i * signLoss n i.val) +
               (∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val))) ≤ (1 + ε) * eB r) := by
  intro δ hδ
  let δb : ℝ := min c.a (c.a ^ 2 * δ / 2)
  have hδb_pos : 0 < δb := lt_min c.a_pos (by have := c.a_pos; positivity)
  obtain ⟨E, hE_pos, hEb⟩ := bEps_near_two_a c hδb_pos
  refine ⟨E, hE_pos, fun ε hε hE => ?_⟩
  have hgap : 0 < 2 / bHat c hε - 1 / c.a := sub_pos.mpr (inv_a_lt_two_div_bHat c hε)
  obtain ⟨r1, hr1_pos, hlo⟩ := general_fixed_point_lower c hε eB heB_asymp _ hgap
  obtain ⟨cp, r2, hr2_pos, hhi⟩ := sign_counter_frontier_upper c hε eB heB_asymp (δ / 2) (by linarith)
  have h2b_le : 2 / bEps c hε ≤ 1 / c.a + δ / 2 := by
    have hb_gt : 2 * c.a - δb < bEps c hε := hEb ε hε hE
    have hden_ge : c.a ≤ 2 * c.a - δb := by linarith [min_le_left c.a (c.a ^ 2 * δ / 2)]
    have hden_pos : 0 < 2 * c.a - δb := lt_of_lt_of_le c.a_pos hden_ge
    have h1 : 2 / bEps c hε ≤ 2 / (2 * c.a - δb) :=
      div_le_div_of_nonneg_left (by linarith) hden_pos hb_gt.le
    have hdiff : 2 / (2 * c.a - δb) - 1 / c.a = δb / (c.a * (2 * c.a - δb)) := by
      field_simp [c.a_pos.ne', hden_pos.ne'] <;> ring
    have h2 : δb / (c.a * (2 * c.a - δb)) ≤ δb / c.a ^ 2 :=
      div_le_div_of_nonneg_left hδb_pos.le (sq_pos_of_pos c.a_pos)
        (by nlinarith [c.a_pos])
    have h3 : δb / c.a ^ 2 ≤ δ / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos c.a_pos)]
      have := min_le_right c.a (c.a ^ 2 * δ / 2)
      linarith
    linarith
  refine ⟨cp, min r1 r2, lt_min hr1_pos hr2_pos, fun r hr0 hr_lt => ?_⟩
  have hr1 : r < r1 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr2 : r < r2 := lt_of_lt_of_le hr_lt (min_le_right _ _)
  refine ⟨fun m dev hfeas => ?_, ?_⟩
  · have h := hlo r hr0 hr1 m dev hfeas
    linarith
  · obtain ⟨hsize, herr⟩ := hhi r hr0 hr2
    exact ⟨by linarith, herr⟩

/-! ### 7. Proposition 27 (`prop:HCreset` algebraic translation), Proposition 12 (`prop:floor`),
and Proposition 17 (`prop:compet`) -/

/-- **Proposition 27 (`prop:HCreset`, exact algebraic reset-kernel translation):**
for every `StationaryDevice c r m` (`0 < r < 1/2`), letting `π_s = 2 μ_s`,
`f_s = (1 - r) π_s + r π_{1-s}`, `μ = (π_0 + π_1) / 2`, and `K'_o(y, z) = 2r μ(z) + ρ K_o(y, z)`:
1. `π_s = f_s Q_s` and `f_s = 2r μ + ρ f_s Q_s` (`s = 0, 1`),
2. `f_0` and `f_1` are stationary distributions of the static reset kernels `(Q'_0, Q'_1)`,
3. `f_0 - f_1 = ρ (π_0 - π_1)`, and
4. `(1 / 2) ∑_y min(f_0(y), f_1(y)) = r + ρ e`. -/
theorem reset_kernel_translation {c : Channel} {r : ℝ} {m : ℕ}
    (dev : StationaryDevice c r m) (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    let ρ := 1 - 2 * r
    let π0 : Fin m → ℝ := fun i => 2 * dev.μ0 i
    let π1 : Fin m → ℝ := fun i => 2 * dev.μ1 i
    let f0 : Fin m → ℝ := fun i => (1 - r) * π0 i + r * π1 i
    let f1 : Fin m → ℝ := fun i => (1 - r) * π1 i + r * π0 i
    let μ : Fin m → ℝ := fun i => (π0 i + π1 i) / 2
    let Q0 : Fin m → Fin m → ℝ := fun i j => c.p * dev.K0 i j + c.q * dev.K1 i j
    let Q1 : Fin m → Fin m → ℝ := fun i j => c.q * dev.K0 i j + c.p * dev.K1 i j
    let Q0' : Fin m → Fin m → ℝ := fun i j =>
      c.p * (2 * r * μ j + ρ * dev.K0 i j) + c.q * (2 * r * μ j + ρ * dev.K1 i j)
    let Q1' : Fin m → Fin m → ℝ := fun i j =>
      c.q * (2 * r * μ j + ρ * dev.K0 i j) + c.p * (2 * r * μ j + ρ * dev.K1 i j)
    (∑ i : Fin m, f0 i = 1) ∧ (∑ i : Fin m, f1 i = 1) ∧
    (∀ j, π0 j = ∑ i : Fin m, f0 i * Q0 i j) ∧
    (∀ j, π1 j = ∑ i : Fin m, f1 i * Q1 i j) ∧
    (∀ j, f0 j = 2 * r * μ j + ρ * ∑ i : Fin m, f0 i * Q0 i j) ∧
    (∀ j, f1 j = 2 * r * μ j + ρ * ∑ i : Fin m, f1 i * Q1 i j) ∧
    (∀ j, f0 j = ∑ i : Fin m, f0 i * Q0' i j) ∧
    (∀ j, f1 j = ∑ i : Fin m, f1 i * Q1' i j) ∧
    (∀ i, f0 i - f1 i = ρ * (π0 i - π1 i)) ∧
    (1 / 2) * ∑ i : Fin m, min (f0 i) (f1 i) = r + ρ * dev.mapError := by
  intro ρ π0 π1 f0 f1 μ Q0 Q1 Q0' Q1'
  have hπ0_sum : ∑ i : Fin m, π0 i = 1 := by
    dsimp only [π0]; rw [← Finset.mul_sum, dev.hμ0_sum]; ring
  have hπ1_sum : ∑ i : Fin m, π1 i = 1 := by
    dsimp only [π1]; rw [← Finset.mul_sum, dev.hμ1_sum]; ring
  have hf0_sum : ∑ i : Fin m, f0 i = 1 := by
    calc ∑ i : Fin m, f0 i
        = (∑ i : Fin m, (1 - r) * π0 i) + (∑ i : Fin m, r * π1 i) := Finset.sum_add_distrib
      _ = (1 - r) * (∑ i : Fin m, π0 i) + r * (∑ i : Fin m, π1 i) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = (1 - r) * 1 + r * 1 := by rw [hπ0_sum, hπ1_sum]
      _ = 1 := by ring
  have hf1_sum : ∑ i : Fin m, f1 i = 1 := by
    calc ∑ i : Fin m, f1 i
        = (∑ i : Fin m, (1 - r) * π1 i) + (∑ i : Fin m, r * π0 i) := Finset.sum_add_distrib
      _ = (1 - r) * (∑ i : Fin m, π1 i) + r * (∑ i : Fin m, π0 i) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = (1 - r) * 1 + r * 1 := by rw [hπ1_sum, hπ0_sum]
      _ = 1 := by ring
  have hstep0 : ∀ j, π0 j = ∑ i : Fin m, f0 i * Q0 i j := by
    intro j
    dsimp only [π0, f0, π1, Q0]
    rw [dev.hstat0 j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hstep1 : ∀ j, π1 j = ∑ i : Fin m, f1 i * Q1 i j := by
    intro j
    dsimp only [π1, f1, π0, Q1]
    rw [dev.hstat1 j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hres0 : ∀ j, f0 j = 2 * r * μ j + ρ * ∑ i : Fin m, f0 i * Q0 i j := by
    intro j
    rw [← hstep0 j]
    dsimp only [f0, μ, ρ]
    ring
  have hres1 : ∀ j, f1 j = 2 * r * μ j + ρ * ∑ i : Fin m, f1 i * Q1 i j := by
    intro j
    rw [← hstep1 j]
    dsimp only [f1, μ, ρ]
    ring
  have hQ0'_eq : ∀ i j, Q0' i j = 2 * r * μ j + ρ * Q0 i j := by
    intro i j
    have hpq : c.p + c.q = 1 := c.p_add_q
    dsimp only [Q0', Q0]
    calc c.p * (2 * r * μ j + ρ * dev.K0 i j) + c.q * (2 * r * μ j + ρ * dev.K1 i j)
        = (c.p + c.q) * (2 * r * μ j) + ρ * (c.p * dev.K0 i j + c.q * dev.K1 i j) := by ring
      _ = 2 * r * μ j + ρ * (c.p * dev.K0 i j + c.q * dev.K1 i j) := by rw [hpq, one_mul]
  have hQ1'_eq : ∀ i j, Q1' i j = 2 * r * μ j + ρ * Q1 i j := by
    intro i j
    have hpq : c.p + c.q = 1 := c.p_add_q
    dsimp only [Q1', Q1]
    calc c.q * (2 * r * μ j + ρ * dev.K0 i j) + c.p * (2 * r * μ j + ρ * dev.K1 i j)
        = (c.p + c.q) * (2 * r * μ j) + ρ * (c.q * dev.K0 i j + c.p * dev.K1 i j) := by ring
      _ = 2 * r * μ j + ρ * (c.q * dev.K0 i j + c.p * dev.K1 i j) := by rw [hpq, one_mul]
  have hstat0' : ∀ j, f0 j = ∑ i : Fin m, f0 i * Q0' i j := by
    intro j
    rw [hres0 j]
    have hrew : ∀ i : Fin m, f0 i * Q0' i j = f0 i * (2 * r * μ j) + ρ * (f0 i * Q0 i j) := by
      intro i; rw [hQ0'_eq i j]; ring
    rw [Finset.sum_congr rfl fun i _ => hrew i, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hf0_sum, one_mul]
  have hstat1' : ∀ j, f1 j = ∑ i : Fin m, f1 i * Q1' i j := by
    intro j
    rw [hres1 j]
    have hrew : ∀ i : Fin m, f1 i * Q1' i j = f1 i * (2 * r * μ j) + ρ * (f1 i * Q1 i j) := by
      intro i; rw [hQ1'_eq i j]; ring
    rw [Finset.sum_congr rfl fun i _ => hrew i, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hf1_sum, one_mul]
  have hdiff : ∀ i, f0 i - f1 i = ρ * (π0 i - π1 i) := by
    intro i
    dsimp only [f0, f1, ρ]
    ring
  have herr : (1 / 2) * ∑ i : Fin m, min (f0 i) (f1 i) = r + ρ * dev.mapError := by
    have hterm : ∀ i : Fin m,
        min (f0 i) (f1 i) = 2 * (r * (dev.μ0 i + dev.μ1 i) + ρ * min (dev.μ0 i) (dev.μ1 i)) := by
      intro i
      dsimp only [f0, f1, π0, π1, ρ]
      by_cases hle : dev.μ0 i ≤ dev.μ1 i
      · have hf_le : (1 - r) * (2 * dev.μ0 i) + r * (2 * dev.μ1 i) ≤
            (1 - r) * (2 * dev.μ1 i) + r * (2 * dev.μ0 i) := by nlinarith
        rw [min_eq_left hf_le, min_eq_left hle]
        ring
      · push_neg at hle
        have hf_ge : (1 - r) * (2 * dev.μ1 i) + r * (2 * dev.μ0 i) ≤
            (1 - r) * (2 * dev.μ0 i) + r * (2 * dev.μ1 i) := by nlinarith
        rw [min_eq_right hf_ge, min_eq_right hle.le]
        ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_add : ∑ i : Fin m, (dev.μ0 i + dev.μ1 i) = 1 := by
      rw [Finset.sum_add_distrib, dev.hμ0_sum, dev.hμ1_sum]
      ring
    rw [hsum_add]
    unfold StationaryDevice.mapError
    ring
  exact ⟨hf0_sum, hf1_sum, hstep0, hstep1, hres0, hres1, hstat0', hstat1', hdiff, herr⟩

/-- **Proposition 12 (`prop:floor`):** finite-`r` logarithmic refinement
`m ≥ 1 + (L - log L - log (2 C)) / a` deduced from the Hellman–Cover reset inequality
`r + (1 - 2r) e ≥ (1 + R^{m-1})⁻¹`. (The asymptotic floor `m / L ≥ 1 / a` also holds
unconditionally from `large_tolerance_outer_endpoint` / `general_fixed_point_lower`.) -/
theorem floor_from_hellman_cover (c : Channel) {C r e : ℝ} {m : ℕ}
    (hC : 0 < C) (hr0 : 0 < r) (hr1 : r < 1 / 2) (hm : 1 ≤ m)
    (hCrL_half : C * r * logScale r ≤ 1 / 2)
    (hfeas : r + (1 - 2 * r) * e ≤ C * r * logScale r)
    (hHC : (1 + c.R ^ (m - 1))⁻¹ ≤ r + (1 - 2 * r) * e) :
    1 + (logScale r - Real.log (logScale r) - Real.log (2 * C)) / c.a ≤ (m : ℝ) := by
  have hL_pos : 0 < logScale r := logScale_pos hr0 (by linarith)
  have hCrL_pos : 0 < C * r * logScale r := mul_pos (mul_pos hC hr0) hL_pos
  have h1Rm_pos : 0 < 1 + c.R ^ (m - 1) := add_pos zero_lt_one (pow_pos c.R_pos _)
  have hinv_le : (1 + c.R ^ (m - 1))⁻¹ ≤ C * r * logScale r := le_trans hHC hfeas
  have hrec : 1 / (C * r * logScale r) ≤ 1 + c.R ^ (m - 1) := by
    rw [one_div, inv_le_iff_one_le_mul₀ hCrL_pos]
    have hmul := mul_le_mul_of_nonneg_left hinv_le h1Rm_pos.le
    rw [mul_inv_cancel₀ h1Rm_pos.ne'] at hmul
    linarith
  have hRm_ge : 1 / (2 * C * r * logScale r) ≤ c.R ^ (m - 1) := by
    have h2 : 1 ≤ 1 / (2 * C * r * logScale r) := by
      rw [one_le_div (by positivity)]
      linarith
    have hsplit : 1 / (C * r * logScale r) - 1 / (2 * C * r * logScale r) =
        1 / (2 * C * r * logScale r) := by
      field_simp [hC.ne', hr0.ne', hL_pos.ne'] <;> ring
    linarith
  have hlog := Real.log_le_log (by positivity) hRm_ge
  rw [Real.log_pow, Nat.cast_sub hm, Nat.cast_one] at hlog
  have hlog_lhs : Real.log (1 / (2 * C * r * logScale r)) =
      logScale r - Real.log (logScale r) - Real.log (2 * C) := by
    have hrew : 1 / (2 * C * r * logScale r) = (1 / r) / ((2 * C) * logScale r) := by
      field_simp [hC.ne', hr0.ne', hL_pos.ne'] <;> ring
    rw [hrew, Real.log_div (one_div_pos.mpr hr0).ne' (by positivity),
      Real.log_mul (by positivity) hL_pos.ne']
    unfold logScale
    ring
  rw [hlog_lhs] at hlog
  change logScale r - Real.log (logScale r) - Real.log (2 * C) ≤ ((m : ℝ) - 1) * c.a at hlog
  have hdiv : (logScale r - Real.log (logScale r) - Real.log (2 * C)) / c.a ≤ (m : ℝ) - 1 :=
    (div_le_iff₀ c.a_pos).mpr hlog
  linarith

/-- **Proposition 17 (`prop:compet`, Part (i)):**
for any budget coefficient `M < 1 / a` and benchmark `e_B(r) ~ r L / D`, the competitive ratio
`e / e_B` diverges uniformly over all stationary devices with `m ≤ M L`.
(Proved unconditionally from Lemma 15 / `point_certificate_covering_inequality`, without relying on
an external Hellman–Cover premise.) -/
theorem competitive_divergence_below_inv_a (c : Channel) {M : ℝ} (hM : M < 1 / c.a)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∀ K > 0, ∃ r₀ > 0, ∀ (r : ℝ), 0 < r → r < r₀ →
      ∀ (m : ℕ) (dev : StationaryDevice c r m),
        (m : ℝ) ≤ M * logScale r → K * eB r < dev.mapError := by
  intro K hK
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hM'_lt : M' < 1 / c.a := max_lt hM (one_div_pos.mpr c.a_pos)
  have haM'_lt : c.a * M' < 1 := by
    have := mul_lt_mul_of_pos_left hM'_lt c.a_pos
    rwa [mul_one_div_cancel c.a_pos.ne'] at this
  let κ : ℝ := (1 - c.a * M') / 4
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hκ_half : κ < 1 / 2 := by dsimp only [κ]; nlinarith [c.a_pos]
  have hgap_pos : 0 < (1 - 2 * κ) / c.a - M' := by
    rw [sub_pos, lt_div_iff₀ c.a_pos]
    dsimp only [κ]
    linarith
  obtain ⟨r_eB, hr_eB_pos, heB⟩ := heB_asymp (1 / 2) (by linarith)
  let C : ℝ := 2 * K / c.D
  have hC_pos : 0 < C := by have := c.D_pos; positivity
  obtain ⟨r_band, hr_band_pos, hr_band_4, hband⟩ :=
    band_parameters c hC_pos hκ_pos hκ_half (η := 1 / 2) (by linarith) (by linarith)
  let L_req : ℝ := 2 / ((1 - 2 * κ) / c.a - M') + 1
  refine ⟨min r_eB (min r_band (Real.exp (-L_req))),
    lt_min hr_eB_pos (lt_min hr_band_pos (Real.exp_pos _)), fun r hr0 hr_lt m dev hm_le => ?_⟩
  have hr_eB : r < r_eB := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_b : r < r_band := lt_of_lt_of_le hr_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_exp : r ≤ Real.exp (-L_req) :=
    le_trans hr_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hr_half : r < 1 / 2 := lt_of_lt_of_le hr_b (by linarith)
  obtain ⟨hL_gt1, hAB, hBa, hsig_gt, hc₀_wrap⟩ := hband r hr0 hr_b
  have hL_ge : L_req ≤ logScale r := logScale_ge_of_le_exp_neg hr0 hr_exp
  set L := logScale r
  have hL_pos : 0 < L := by linarith
  by_contra hle
  push_neg at hle
  have heB_ub : eB r ≤ 2 * (r * L / c.D) := by
    have h := (abs_le.mp (heB r hr0 hr_eB)).2
    have h1 := (div_le_iff₀ (div_pos (mul_pos hr0 hL_pos) c.D_pos)).mp (by linarith : eB r / (r * L / c.D) ≤ 2)
    exact h1
  have herr_le : dev.mapError ≤ C * (r * L) := by
    have h1 : K * eB r ≤ K * (2 * (r * L / c.D)) := mul_le_mul_of_nonneg_left heB_ub hK.le
    have h2 : K * (2 * (r * L / c.D)) = C * (r * L) := by dsimp only [C]; ring
    linarith
  have hc₀_gt := hc₀_wrap m dev herr_le
  have hc₀_pos : 0 < 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid (-(1 - κ) * L) - r) := by
    linarith
  have hlt2a := (point_certificate_covering_inequality dev hr0 hr_half hAB hBa hsig_gt hc₀_pos).1
  have hH_eq : -κ * L - -(1 - κ) * L = (1 - 2 * κ) * L := by ring
  rw [hH_eq] at hlt2a
  have hm2_pos : 0 < (m + 2 : ℝ) := by positivity
  have hlt_m : (1 - 2 * κ) / c.a * L < (m : ℝ) + 2 := by
    have h1 := (div_lt_iff₀ hm2_pos).mp hlt2a
    have h2 : (1 - 2 * κ) * L < c.a * ((m : ℝ) + 2) := by linarith
    have h3 := (div_lt_iff₀ c.a_pos).mpr (by linarith : (1 - 2 * κ) * L < ((m : ℝ) + 2) * c.a)
    have hrew : (1 - 2 * κ) * L / c.a = (1 - 2 * κ) / c.a * L := by ring
    linarith
  have hm_le' : (m : ℝ) ≤ M' * L :=
    le_trans hm_le (mul_le_mul_of_nonneg_right (le_max_left M 0) hL_pos.le)
  have hL_big : 2 < ((1 - 2 * κ) / c.a - M') * L := by
    have h1 : 2 / ((1 - 2 * κ) / c.a - M') < L := by dsimp only [L_req] at hL_ge; linarith
    have hmul := mul_lt_mul_of_pos_left h1 hgap_pos
    rwa [mul_div_cancel₀ _ hgap_pos.ne'] at hmul
  linarith

/-- **Proposition 17 (`prop:compet`, Part (ii)):**
for every budget coefficient `M > 1 / a` and benchmark `e_B(r) ~ r L / D`, there exists a
constant-acceptance causal counter `cp` and finite competitive bound `C_comp > 0` such that
eventually `2 n + 1 ≤ M L` and every stationary joint law of `cp` has sign-error `≤ C_comp e_B(r)`. -/
theorem competitive_counter_above_inv_a (c : Channel) {M : ℝ} (hM : 1 / c.a < M)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∃ (cp : CounterParam c) (C_comp r₀ : ℝ), 0 < C_comp ∧ 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r < r₀ →
        let n := Nat.ceil (logScale r / cp.b)
        (2 * (n : ℝ) + 1) ≤ M * logScale r ∧
        ∀ (μP μM : Fin (2 * n + 1) → ℝ),
          (∀ i, 0 ≤ μP i) → (∀ i, 0 ≤ μM i) →
          (∑ i : Fin (2 * n + 1), μP i = 1) →
          (∑ i : Fin (2 * n + 1), μM i = 1) →
          (∀ j, μP j = ∑ i : Fin (2 * n + 1), ((1 - r) * μP i + r * μM i) * cp.plusKernel n i j) →
          (∀ j, μM j = ∑ i : Fin (2 * n + 1), ((1 - r) * μM i + r * μP i) * cp.minusKernel n i j) →
          (1 / 2) * ((∑ i : Fin (2 * n + 1), μP i * signLoss n i.val) +
            (∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val))) ≤ C_comp * eB r := by
  have hM_pos : 0 < M := lt_trans (one_div_pos.mpr c.a_pos) hM
  have h2M_lt : 2 / M < 2 * c.a := by
    rw [div_lt_iff₀ hM_pos]
    have hmul := mul_lt_mul_of_pos_left hM c.a_pos
    rw [mul_one_div_cancel c.a_pos.ne'] at hmul
    linarith
  let b : ℝ := max c.a ((2 / M + 2 * c.a) / 2)
  have hb_ge_a : c.a ≤ b := le_max_left _ _
  have hb_lt_2a : b < 2 * c.a := max_lt (by linarith [c.a_pos]) (by linarith)
  have hb_pos : 0 < b := lt_of_lt_of_le c.a_pos hb_ge_a
  have h2M_lt_b : 2 / M < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have h2b_lt_M : 2 / b < M := by
    rw [div_lt_iff₀ hb_pos]
    have := (div_lt_iff₀ hM_pos).mp h2M_lt_b
    linarith
  let lam : ℝ := c.R * Real.exp (-b)
  have hlam_gt : c.q / c.p < lam := by
    dsimp only [lam]
    rw [div_lt_iff₀ c.p_pos]
    linarith [c.p_mul_R_mul_exp_neg_gt_q hb_lt_2a]
  have hlam_le : lam ≤ 1 := by
    dsimp only [lam]
    have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -b ≤ -c.a by linarith)) c.R_pos.le
    rw [c.exp_neg_a] at h1
    have : c.R * (c.q / c.p) = 1 := by
      unfold Channel.R
      field_simp [c.p_pos.ne', c.q_pos.ne']
    linarith
  let cp : CounterParam c := ⟨lam, hlam_gt, hlam_le⟩
  have hcp_b : cp.b = b := by
    unfold CounterParam.b CounterParam.LambdaPlus
    dsimp only [cp, lam]
    have h1 : c.R / (c.R * Real.exp (-b)) = Real.exp b := by
      rw [Real.exp_neg]
      field_simp [c.R_pos.ne', (Real.exp_pos b).ne'] <;> ring
    rw [h1, Real.log_exp]
  obtain ⟨K, hK_pos, hbd⟩ := cp.counter_asymptotic_error_bound
  let C_comp : ℝ := 4 * c.D / (cp.b * cp.g)
  have hC_comp_pos : 0 < C_comp := by
    have h1 := c.D_pos; have h2 := cp.b_pos; have h3 := cp.g_pos; positivity
  obtain ⟨r1, hr1_pos, heB⟩ := heB_asymp (1 / 2) (by linarith)
  let L_req : ℝ := max (3 / (M - 2 / b) + 1) (K * (cp.b * cp.g) + 1)
  refine ⟨cp, C_comp, min r1 (min (Real.exp (-L_req)) (1 / 4)),
    hC_comp_pos, lt_min hr1_pos (lt_min (Real.exp_pos _) (by linarith)), fun r hr0 hr_lt => ?_⟩
  have hr_lt1 : r < r1 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_exp : r ≤ Real.exp (-L_req) :=
    le_trans hr_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr4 : r ≤ 1 / 4 := le_trans hr_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hL_ge : L_req ≤ logScale r := logScale_ge_of_le_exp_neg hr0 hr_exp
  have hL_pos : 0 < logScale r := logScale_pos hr0 (by linarith)
  obtain ⟨_, ⟨_, hn_lt⟩, herr⟩ := hbd r hr0 hr4
  refine ⟨?_, ?_⟩
  · have h3L : 3 ≤ (M - 2 / b) * logScale r := by
      have hL1 : 3 / (M - 2 / b) ≤ logScale r := by
        have : 3 / (M - 2 / b) + 1 ≤ logScale r := le_trans (le_max_left _ _) hL_ge
        linarith
      have hmul := mul_le_mul_of_nonneg_left hL1 (sub_pos.mpr h2b_lt_M).le
      rwa [mul_div_cancel₀ _ (sub_pos.mpr h2b_lt_M).ne'] at hmul
    have hnum : 2 * (Nat.ceil (logScale r / cp.b) : ℝ) + 1 ≤ 2 * (logScale r / b) + 3 := by
      rw [hcp_b] at hn_lt ⊢
      linarith
    have hrew : 2 * (logScale r / b) + (M - 2 / b) * logScale r = M * logScale r := by ring
    linarith
  · intro μP μM hμP_nn hμM_nn hμP_sum hμM_sum hstatP hstatM
    have h1 := herr μP μM hμP_nn hμM_nn hμP_sum hμM_sum hstatP hstatM
    have heB_lb : (1 / 2) * (r * logScale r / c.D) ≤ eB r := by
      have h := (abs_le.mp (heB r hr0 hr_lt1)).1
      exact (le_div_iff₀ (div_pos (mul_pos hr0 hL_pos) c.D_pos)).mp (by linarith)
    have hKL : K * r ≤ r * logScale r / (cp.b * cp.g) := by
      have hL2 : K * (cp.b * cp.g) ≤ logScale r := by
        have : K * (cp.b * cp.g) + 1 ≤ logScale r := le_trans (le_max_right _ _) hL_ge
        linarith
      rw [le_div_iff₀ (mul_pos cp.b_pos cp.g_pos)]
      have hmul := mul_le_mul_of_nonneg_left hL2 hr0.le
      linarith
    have h2 : 2 * (r * logScale r / (cp.b * cp.g)) = C_comp * ((1 / 2) * (r * logScale r / c.D)) := by
      dsimp only [C_comp]
      field_simp [c.D_pos.ne', cp.b_pos.ne', cp.g_pos.ne'] <;> ring
    have h3 : C_comp * ((1 / 2) * (r * logScale r / c.D)) ≤ C_comp * eB r :=
      mul_le_mul_of_nonneg_left heB_lb hC_comp_pos.le
    linarith

end RareSwitchingTracking

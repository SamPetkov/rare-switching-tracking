import Mathlib.Topology.Order.IntermediateValue
import RareSwitchingTracking.PosteriorCover

/-!
# Fixed-tolerance frontier curves and point-certificate covering inequality

Formalizes the real-analytic core of Sections 5–6:
- Proposition 11 (`prop:fixed-tol-upper`, analytic root `b_ε` of `Γ(b_ε) = D / (1 + ε)`),
- Proposition 13 (`prop:sandwich`, analytic root `z_ε` of `ψ(z_ε) / (a + z_ε) = ε`),
- Lemma 14 (`lem:upsilon`: strict convexity of `Υ`, unique `ζ_η`, tangent matching at `h_η`,
  convexity and monotonicity of `Υ_*`, `ε_η^* > 0`, and piecewise characterization of `b̂_ε`),
- Lemma 15 (`lem:point`, `point_certificate_covering_inequality`),
- Lemma 18 (`lem:convex`: exact second derivative `J''(χ) = z(z + q) / (χ³ (z - q)³) > 0`
  and strict monotonicity of `J` on `(1 / (2a), 1 / a]`).
-/

namespace RareSwitchingTracking

/-! ### 1. The counter-frontier function `Γ(b)` and unique root `b_ε` (Proposition 11) -/

lemma Gamma_at_a (c : Channel) : Gamma c c.a = c.D := by
  unfold Gamma Channel.D Channel.d
  rw [c.p_mul_R_mul_exp_neg_a]
  ring

lemma Gamma_at_two_a (c : Channel) : Gamma c (2 * c.a) = 0 := by
  unfold Gamma
  rw [c.p_mul_R_mul_exp_neg_two_a]
  ring

lemma Gamma_pos (c : Channel) {b : ℝ} (hb0 : 0 < b) (hb2 : b < 2 * c.a) :
    0 < Gamma c b := by
  unfold Gamma
  exact mul_pos hb0 (sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hb2))

lemma hasDerivAt_Gamma (c : Channel) (b : ℝ) :
    HasDerivAt (Gamma c) (c.p * c.R * Real.exp (-b) * (1 - b) - c.q) b := by
  have hexp : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-u))
      (-(c.p * c.R * Real.exp (-b))) b := by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-b) * -1) b := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-b)).comp b (hasDerivAt_id b).neg
    have h2 : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-u))
        ((c.p * c.R) * (Real.exp (-b) * -1)) b := h1.const_mul (c.p * c.R)
    convert h2 using 1
    ring
  have hfac : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-u) - c.q)
      (-(c.p * c.R * Real.exp (-b))) b := by
    have h : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-u) - c.q)
        (-(c.p * c.R * Real.exp (-b)) - 0) b := hexp.sub (hasDerivAt_const b c.q)
    convert h using 1
    ring
  have hmul : HasDerivAt (Gamma c)
      (1 * (c.p * c.R * Real.exp (-b) - c.q) + b * (-(c.p * c.R * Real.exp (-b)))) b :=
    (hasDerivAt_id b).mul hfac
  convert hmul using 1
  ring

lemma Gamma_deriv_neg (c : Channel) {b : ℝ} (hb : c.a ≤ b) :
    c.p * c.R * Real.exp (-b) * (1 - b) - c.q < 0 := by
  by_cases h1 : 1 ≤ b
  · have hnn : 0 ≤ c.p * c.R * Real.exp (-b) :=
      mul_nonneg (mul_nonneg c.p_pos.le c.R_pos.le) (Real.exp_pos _).le
    have hnp : c.p * c.R * Real.exp (-b) * (1 - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnn (by linarith)
    linarith [c.q_pos]
  · push_neg at h1
    let g : ℝ → ℝ := fun u => c.p * c.R * Real.exp (-u) * (1 - u) - c.q
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (c.p * c.R * Real.exp (-u) * (u - 2)) u := by
      intro u
      have hA : HasDerivAt (fun t : ℝ => c.p * c.R * Real.exp (-t))
          (-(c.p * c.R * Real.exp (-u))) u := by
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * -1) u := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
        have h : HasDerivAt (fun t : ℝ => c.p * c.R * Real.exp (-t))
            ((c.p * c.R) * (Real.exp (-u) * -1)) u := h1.const_mul (c.p * c.R)
        convert h using 1
        ring
      have hB : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
        have h : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) u :=
          (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
        convert h using 1
        ring
      have htot : HasDerivAt g
          ((-(c.p * c.R * Real.exp (-u))) * (1 - u) + (c.p * c.R * Real.exp (-u)) * (-1) - 0) u :=
        (hA.mul hB).sub (hasDerivAt_const u c.q)
      convert htot using 1
      ring
    have hg_anti : AntitoneOn g (Set.Icc c.a 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc c.a 1)
      · exact (continuous_iff_continuousAt.mpr fun u => (hg_deriv u).continuousAt).continuousOn
      · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hg_deriv u).deriv]
        have hpos : 0 ≤ c.p * c.R * Real.exp (-u) :=
          mul_nonneg (mul_nonneg c.p_pos.le c.R_pos.le) (Real.exp_pos _).le
        exact mul_nonpos_of_nonneg_of_nonpos hpos (by linarith [hu.2])
    have hga : g c.a < 0 := by
      dsimp only [g]
      rw [c.p_mul_R_mul_exp_neg_a]
      have hd := c.d_lt_p_mul_a
      unfold Channel.d at hd
      linarith
    have hle : g b ≤ g c.a := hg_anti ⟨le_rfl, by linarith⟩ ⟨hb, h1.le⟩ hb
    exact lt_of_le_of_lt hle hga

lemma Gamma_strictAntiOn (c : Channel) : StrictAntiOn (Gamma c) (Set.Icc c.a (2 * c.a)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc c.a (2 * c.a))
  · exact (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_Gamma c u).continuousAt).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_Gamma c u).deriv]
    exact Gamma_deriv_neg c hu.1.le

/-- **Proposition 11 (`prop:fixed-tol-upper`, analytic root part):**
for every `ε > 0`, there is a unique `b_ε ∈ (a, 2a)` with `Γ(b_ε) = D / (1 + ε)`. -/
theorem existsUnique_bEps (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    ∃! b : ℝ, b ∈ Set.Ioo c.a (2 * c.a) ∧ Gamma c b = c.D / (1 + ε) := by
  have hcont : ContinuousOn (Gamma c) (Set.Icc c.a (2 * c.a)) :=
    (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_Gamma c u).continuousAt).continuousOn
  have hab : c.a ≤ 2 * c.a := by linarith [c.a_pos]
  have htarget_pos : 0 < c.D / (1 + ε) := div_pos c.D_pos (by linarith)
  have htarget_lt : c.D / (1 + ε) < c.D := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [c.D_pos]
  have hmem : c.D / (1 + ε) ∈ Set.Icc (Gamma c (2 * c.a)) (Gamma c c.a) := by
    rw [Gamma_at_two_a, Gamma_at_a]
    exact ⟨htarget_pos.le, htarget_lt.le⟩
  obtain ⟨b, hbIcc, hGb⟩ := intermediate_value_Icc' hab hcont hmem
  have hb_gt : c.a < b := by
    apply lt_of_le_of_ne hbIcc.1
    intro heq
    rw [← heq, Gamma_at_a] at hGb
    linarith
  have hb_lt : b < 2 * c.a := by
    apply lt_of_le_of_ne hbIcc.2
    intro heq
    rw [heq, Gamma_at_two_a] at hGb
    linarith
  refine ⟨b, ⟨⟨hb_gt, hb_lt⟩, hGb⟩, ?_⟩
  intro b' ⟨hb'Ioo, hGb'⟩
  exact (Gamma_strictAntiOn c).injOn ⟨hb'Ioo.1.le, hb'Ioo.2.le⟩ hbIcc (hGb'.trans hGb.symm)

/-- The unique root `b_ε ∈ (a, 2a)` of `Γ(b_ε) = D / (1 + ε)`. -/
noncomputable def bEps (c : Channel) {ε : ℝ} (hε : 0 < ε) : ℝ :=
  (existsUnique_bEps c hε).choose

lemma bEps_mem_Ioo (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    bEps c hε ∈ Set.Ioo c.a (2 * c.a) :=
  (existsUnique_bEps c hε).choose_spec.1.1

lemma Gamma_bEps (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    Gamma c (bEps c hε) = c.D / (1 + ε) :=
  (existsUnique_bEps c hε).choose_spec.1.2

lemma bEps_unique (c : Channel) {ε : ℝ} (hε : 0 < ε) {b : ℝ}
    (hb : b ∈ Set.Ioo c.a (2 * c.a)) (hGb : Gamma c b = c.D / (1 + ε)) :
    b = bEps c hε :=
  (existsUnique_bEps c hε).choose_spec.2 b ⟨hb, hGb⟩

/-- As `ε → ∞`, `b_ε ↑ 2a` (used in Corollary 16 / `cor:endpoint`). -/
lemma bEps_near_two_a (c : Channel) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : ℝ, 0 < E ∧ ∀ ε : ℝ, (hε : 0 < ε) → E < ε → 2 * c.a - δ < bEps c hε := by
  let b' : ℝ := max (2 * c.a - δ / 2) (3 / 2 * c.a)
  have hb'_gt : c.a < b' := by
    have : 3 / 2 * c.a ≤ b' := le_max_right _ _
    linarith [c.a_pos]
  have hb'_lt : b' < 2 * c.a := by
    apply max_lt <;> linarith [c.a_pos]
  have hGb'_pos : 0 < Gamma c b' := Gamma_pos c (by linarith [c.a_pos]) hb'_lt
  refine ⟨c.D / Gamma c b', div_pos c.D_pos hGb'_pos, ?_⟩
  intro ε hε hE
  have hlt : Gamma c (bEps c hε) < Gamma c b' := by
    rw [Gamma_bEps c hε, div_lt_iff₀ (by linarith)]
    have hmul := mul_lt_mul_of_pos_right hE hGb'_pos
    rw [div_mul_cancel₀ c.D hGb'_pos.ne'] at hmul
    linarith
  have hb_gt : b' < bEps c hε := by
    by_contra hle
    push_neg at hle
    have := (Gamma_strictAntiOn c).antitoneOn ⟨(bEps_mem_Ioo c hε).1.le, (bEps_mem_Ioo c hε).2.le⟩
      ⟨hb'_gt.le, hb'_lt.le⟩ hle
    linarith
  have : 2 * c.a - δ / 2 ≤ b' := le_max_left _ _
  linarith

/-! ### 2. Unique root `z_ε > 0` of `ψ(z) / (a + z) = ε` (Proposition 13) -/

/-- **Proposition 13 (`prop:sandwich`, analytic root part):**
for each `ε > 0`, `ψ(z) / (a + z) = ε` has a unique root `z_ε > 0`. -/
theorem existsUnique_zEps (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    ∃! z : ℝ, 0 < z ∧ psi z / (c.a + z) = ε := by
  let f : ℝ → ℝ := fun z => psi z / (c.a + z)
  let Z : ℝ := 2 * ε * (c.a + 1) + 1
  have hZ1 : 1 ≤ Z := by
    dsimp only [Z]
    have ha := c.a_pos
    have : 0 < 2 * ε * (c.a + 1) := by positivity
    linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hf_cont : ContinuousOn f (Set.Icc 0 Z) := by
    apply ContinuousOn.div
    · exact ((Real.continuous_exp.sub continuous_const).sub continuous_id).continuousOn
    · exact (continuous_const.add continuous_id).continuousOn
    · intro z hz
      linarith [c.a_pos, hz.1]
  have hf0 : f 0 = 0 := by simp [f, psi_zero]
  have hfZ : ε ≤ f Z := by
    dsimp only [f]
    have hden_pos : 0 < c.a + Z := by linarith [c.a_pos]
    rw [le_div_iff₀ hden_pos]
    have hsq : Z ^ 2 / 2 ≤ psi Z := sq_div_two_le_psi hZ0
    have haZ : c.a + Z ≤ (c.a + 1) * Z := by nlinarith [c.a_pos]
    have h1 : ε * (c.a + Z) ≤ ε * ((c.a + 1) * Z) := mul_le_mul_of_nonneg_left haZ hε.le
    have h2 : ε * ((c.a + 1) * Z) ≤ Z ^ 2 / 2 := by
      have : 2 * ε * (c.a + 1) ≤ Z := by dsimp only [Z]; linarith
      nlinarith
    linarith
  have hmem : ε ∈ Set.Icc (f 0) (f Z) := by
    rw [hf0]
    exact ⟨hε.le, hfZ⟩
  obtain ⟨z, hzIcc, hfz⟩ := intermediate_value_Icc hZ0 hf_cont hmem
  have hz_pos : 0 < z := by
    apply lt_of_le_of_ne hzIcc.1
    intro heq
    rw [← heq, hf0] at hfz
    linarith
  refine ⟨z, ⟨hz_pos, hfz⟩, ?_⟩
  intro z' ⟨hz'_pos, hfz'⟩
  exact (psi_div_add_strictMonoOn c.a_pos).injOn hz'_pos.le hz_pos.le (hfz'.trans hfz.symm)

/-- The unique root `z_ε > 0` of `ψ(z_ε) / (a + z_ε) = ε`. -/
noncomputable def zEps (c : Channel) {ε : ℝ} (hε : 0 < ε) : ℝ :=
  (existsUnique_zEps c hε).choose

lemma zEps_pos (c : Channel) {ε : ℝ} (hε : 0 < ε) : 0 < zEps c hε :=
  (existsUnique_zEps c hε).choose_spec.1.1

lemma psi_zEps_div (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    psi (zEps c hε) / (c.a + zEps c hε) = ε :=
  (existsUnique_zEps c hε).choose_spec.1.2

/-! ### 3. Lemma 14 (`lem:upsilon`): `Υ`, `ζ_η`, `ϰ_η`, `ε_η^*`, `Υ_*`, and `b̂_ε` -/

/-- Exact first derivative `Υ'(h) = D y / (y - q)²` where `y = p R e^{-h}`. -/
noncomputable def UpsilonDeriv (c : Channel) (h : ℝ) : ℝ :=
  c.D * (c.p * c.R * Real.exp (-h)) / (c.p * c.R * Real.exp (-h) - c.q) ^ 2

lemma UpsilonDeriv_pos (c : Channel) {h : ℝ} (hh : h < 2 * c.a) : 0 < UpsilonDeriv c h := by
  unfold UpsilonDeriv
  have hy : 0 < c.p * c.R * Real.exp (-h) :=
    mul_pos (mul_pos c.p_pos c.R_pos) (Real.exp_pos _)
  have hden : 0 < c.p * c.R * Real.exp (-h) - c.q :=
    sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hh)
  have hD := c.D_pos
  positivity

lemma hasDerivAt_Upsilon (c : Channel) {h : ℝ} (hh : h < 2 * c.a) :
    HasDerivAt (Upsilon c) (UpsilonDeriv c h) h := by
  have hden_ne : c.p * c.R * Real.exp (-h) - c.q ≠ 0 :=
    (sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hh)).ne'
  have hy : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-u) - c.q)
      (-(c.p * c.R * Real.exp (-h))) h := by
    have h0 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-h) * -1) h := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_id h).neg
    have h1 : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-u))
        ((c.p * c.R) * (Real.exp (-h) * -1)) h := h0.const_mul (c.p * c.R)
    have h2 : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-u) - c.q)
        ((c.p * c.R) * (Real.exp (-h) * -1) - 0) h := h1.sub (hasDerivAt_const h c.q)
    convert h2 using 1
    ring
  have hq : HasDerivAt (Upsilon c)
      ((0 * (c.p * c.R * Real.exp (-h) - c.q) - c.D * (-(c.p * c.R * Real.exp (-h)))) /
        (c.p * c.R * Real.exp (-h) - c.q) ^ 2) h :=
    (hasDerivAt_const h c.D).div hy hden_ne
  unfold UpsilonDeriv
  convert hq using 1
  ring

/-- Exact tangent inequality for `Υ`: `Υ(h₀) + Υ'(h₀) (h - h₀) ≤ Υ(h)` on `(-∞, 2a)`,
with strict inequality whenever `h ≠ h₀`. -/
lemma Upsilon_tangent_le (c : Channel) {h h₀ : ℝ} (hh : h < 2 * c.a) (hh₀ : h₀ < 2 * c.a) :
    Upsilon c h₀ + UpsilonDeriv c h₀ * (h - h₀) ≤ Upsilon c h := by
  set y := c.p * c.R * Real.exp (-h)
  set y₀ := c.p * c.R * Real.exp (-h₀)
  set u := h - h₀
  have hy_gt : c.q < y := c.p_mul_R_mul_exp_neg_gt_q hh
  have hy₀_gt : c.q < y₀ := c.p_mul_R_mul_exp_neg_gt_q hh₀
  have hy_sub : 0 < y - c.q := sub_pos.mpr hy_gt
  have hy₀_sub : 0 < y₀ - c.q := sub_pos.mpr hy₀_gt
  have hy₀_pos : 0 < y₀ := lt_trans c.q_pos hy₀_gt
  have hy_rel : y = y₀ * Real.exp (-u) := by
    dsimp only [y, y₀, u]
    rw [mul_assoc (c.p * c.R), ← Real.exp_add]
    congr 2
    ring
  have hterm1 : 0 ≤ y₀ * Real.exp (-u) * (Real.exp u - 1 - u) := by
    have h1 : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
    exact mul_nonneg (mul_nonneg hy₀_pos.le (Real.exp_pos _).le) h1
  have hterm2 : 0 ≤ c.q * (Real.exp (-u) - 1 + u) := by
    have h1 : 0 ≤ Real.exp (-u) - 1 + u := by linarith [Real.add_one_le_exp (-u)]
    exact mul_nonneg c.q_pos.le h1
  have hnum : 0 ≤ (y₀ - c.q) * (y₀ - y) - y₀ * (y - c.q) * u := by
    have heu : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add]
      simp
    have hid : (y₀ - c.q) * (y₀ - y) - y₀ * (y - c.q) * u =
        y₀ * (y₀ * Real.exp (-u) * (Real.exp u - 1 - u) + c.q * (Real.exp (-u) - 1 + u)) := by
      rw [hy_rel]
      calc (y₀ - c.q) * (y₀ - y₀ * Real.exp (-u)) - y₀ * (y₀ * Real.exp (-u) - c.q) * u
          = y₀ * (y₀ * 1 - y₀ * Real.exp (-u) - y₀ * Real.exp (-u) * u +
              c.q * (Real.exp (-u) - 1 + u)) := by ring
        _ = y₀ * (y₀ * (Real.exp (-u) * Real.exp u) - y₀ * Real.exp (-u) -
              y₀ * Real.exp (-u) * u + c.q * (Real.exp (-u) - 1 + u)) := by rw [heu]
        _ = y₀ * (y₀ * Real.exp (-u) * (Real.exp u - 1 - u) + c.q * (Real.exp (-u) - 1 + u)) := by
            ring
    rw [hid]
    exact mul_nonneg hy₀_pos.le (add_nonneg hterm1 hterm2)
  have hdiff : Upsilon c h - (Upsilon c h₀ + UpsilonDeriv c h₀ * u) =
      c.D * ((y₀ - c.q) * (y₀ - y) - y₀ * (y - c.q) * u) / ((y - c.q) * (y₀ - c.q) ^ 2) := by
    unfold Upsilon UpsilonDeriv
    change c.D / (y - c.q) - (c.D / (y₀ - c.q) + c.D * y₀ / (y₀ - c.q) ^ 2 * u) = _
    field_simp [hy_sub.ne', hy₀_sub.ne'] <;> ring
  have hnn : 0 ≤ Upsilon c h - (Upsilon c h₀ + UpsilonDeriv c h₀ * u) := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg c.D_pos.le hnum) (mul_nonneg hy_sub.le (sq_nonneg _))
  linarith

lemma Upsilon_tangent_lt (c : Channel) {h h₀ : ℝ}
    (hh : h < 2 * c.a) (hh₀ : h₀ < 2 * c.a) (hne : h ≠ h₀) :
    Upsilon c h₀ + UpsilonDeriv c h₀ * (h - h₀) < Upsilon c h := by
  set y := c.p * c.R * Real.exp (-h)
  set y₀ := c.p * c.R * Real.exp (-h₀)
  set u := h - h₀
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  have hy_gt : c.q < y := c.p_mul_R_mul_exp_neg_gt_q hh
  have hy₀_gt : c.q < y₀ := c.p_mul_R_mul_exp_neg_gt_q hh₀
  have hy_sub : 0 < y - c.q := sub_pos.mpr hy_gt
  have hy₀_sub : 0 < y₀ - c.q := sub_pos.mpr hy₀_gt
  have hy₀_pos : 0 < y₀ := lt_trans c.q_pos hy₀_gt
  have hy_rel : y = y₀ * Real.exp (-u) := by
    dsimp only [y, y₀, u]
    rw [mul_assoc (c.p * c.R), ← Real.exp_add]
    congr 2
    ring
  have hterm1 : 0 < y₀ * Real.exp (-u) * (Real.exp u - 1 - u) := by
    have h1 : 0 < Real.exp u - 1 - u := by linarith [Real.add_one_lt_exp hu]
    exact mul_pos (mul_pos hy₀_pos (Real.exp_pos _)) h1
  have hterm2 : 0 < c.q * (Real.exp (-u) - 1 + u) := by
    have h1 : 0 < Real.exp (-u) - 1 + u := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hu)]
    exact mul_pos c.q_pos h1
  have hnum : 0 < (y₀ - c.q) * (y₀ - y) - y₀ * (y - c.q) * u := by
    have heu : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add]
      simp
    have hid : (y₀ - c.q) * (y₀ - y) - y₀ * (y - c.q) * u =
        y₀ * (y₀ * Real.exp (-u) * (Real.exp u - 1 - u) + c.q * (Real.exp (-u) - 1 + u)) := by
      rw [hy_rel]
      calc (y₀ - c.q) * (y₀ - y₀ * Real.exp (-u)) - y₀ * (y₀ * Real.exp (-u) - c.q) * u
          = y₀ * (y₀ * 1 - y₀ * Real.exp (-u) - y₀ * Real.exp (-u) * u +
              c.q * (Real.exp (-u) - 1 + u)) := by ring
        _ = y₀ * (y₀ * (Real.exp (-u) * Real.exp u) - y₀ * Real.exp (-u) -
              y₀ * Real.exp (-u) * u + c.q * (Real.exp (-u) - 1 + u)) := by rw [heu]
        _ = y₀ * (y₀ * Real.exp (-u) * (Real.exp u - 1 - u) + c.q * (Real.exp (-u) - 1 + u)) := by
            ring
    rw [hid]
    exact mul_pos hy₀_pos (add_pos hterm1 hterm2)
  have hdiff : Upsilon c h - (Upsilon c h₀ + UpsilonDeriv c h₀ * u) =
      c.D * ((y₀ - c.q) * (y₀ - y) - y₀ * (y - c.q) * u) / ((y - c.q) * (y₀ - c.q) ^ 2) := by
    unfold Upsilon UpsilonDeriv
    change c.D / (y - c.q) - (c.D / (y₀ - c.q) + c.D * y₀ / (y₀ - c.q) ^ 2 * u) = _
    field_simp [hy_sub.ne', hy₀_sub.ne'] <;> ring
  have hpos : 0 < Upsilon c h - (Upsilon c h₀ + UpsilonDeriv c h₀ * u) := by
    rw [hdiff]
    exact div_pos (mul_pos c.D_pos hnum) (mul_pos hy_sub (sq_pos_of_pos hy₀_sub))
  linarith

/-- **Lemma 14 (`lem:upsilon`, Part 1):** `Υ` is strictly convex on `[0, 2a)`. -/
theorem Upsilon_strictConvexOn (c : Channel) :
    StrictConvexOn ℝ (Set.Ico 0 (2 * c.a)) (Upsilon c) := by
  refine ⟨convex_Ico 0 (2 * c.a), ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let m := a * x + b * y
  have hm_lt : m < 2 * c.a := by
    have h1 : a * x < a * (2 * c.a) := mul_lt_mul_of_pos_left hx.2 ha
    have h2 : b * y < b * (2 * c.a) := mul_lt_mul_of_pos_left hy.2 hb
    have h3 : a * (2 * c.a) + b * (2 * c.a) = 2 * c.a := by
      calc a * (2 * c.a) + b * (2 * c.a) = (a + b) * (2 * c.a) := by ring
        _ = 2 * c.a := by rw [hab, one_mul]
    dsimp only [m]
    linarith
  have hxm : x ≠ m := by
    intro h
    have : b * (x - y) = 0 := by
      dsimp only [m] at h
      calc b * (x - y) = (a + b) * x - (a * x + b * y) := by ring
        _ = 1 * x - x := by rw [hab, ← h]
        _ = 0 := by ring
    rcases mul_eq_zero.mp this with hb0 | hxy0
    · linarith
    · exact hxy (sub_eq_zero.mp hxy0)
  have hym : y ≠ m := by
    intro h
    have : a * (y - x) = 0 := by
      dsimp only [m] at h
      calc a * (y - x) = (a + b) * y - (a * x + b * y) := by ring
        _ = 1 * y - y := by rw [hab, ← h]
        _ = 0 := by ring
    rcases mul_eq_zero.mp this with ha0 | hxy0
    · linarith
    · exact hxy (sub_eq_zero.mp hxy0).symm
  have h1 := Upsilon_tangent_lt c hx.2 hm_lt hxm
  have h2 := Upsilon_tangent_lt c hy.2 hm_lt hym
  have hlin : a * (x - m) + b * (y - m) = 0 := by
    dsimp only [m]
    calc a * (x - (a * x + b * y)) + b * (y - (a * x + b * y))
        = (1 - (a + b)) * (a * x + b * y) := by ring
      _ = 0 := by rw [hab]; ring
  have hcomb : a * (Upsilon c m + UpsilonDeriv c m * (x - m)) +
      b * (Upsilon c m + UpsilonDeriv c m * (y - m)) <
      a * Upsilon c x + b * Upsilon c y :=
    add_lt_add (mul_lt_mul_of_pos_left h1 ha) (mul_lt_mul_of_pos_left h2 hb)
  have hsimp : a * (Upsilon c m + UpsilonDeriv c m * (x - m)) +
      b * (Upsilon c m + UpsilonDeriv c m * (y - m)) = Upsilon c m := by
    have : a * (Upsilon c m + UpsilonDeriv c m * (x - m)) +
        b * (Upsilon c m + UpsilonDeriv c m * (y - m)) =
        (a + b) * Upsilon c m + UpsilonDeriv c m * (a * (x - m) + b * (y - m)) := by ring
    rw [this, hab, hlin]
    ring
  simp only [smul_eq_mul]
  linarith

lemma UpsilonDeriv_strictMonoOn (c : Channel) :
    StrictMonoOn (UpsilonDeriv c) (Set.Ico 0 (2 * c.a)) := by
  intro x hx y hy hxy
  have h1 := Upsilon_tangent_lt c hy.2 hx.2 (ne_of_gt hxy)
  have h2 := Upsilon_tangent_lt c hx.2 hy.2 (ne_of_lt hxy)
  have hsum : (UpsilonDeriv c x - UpsilonDeriv c y) * (y - x) < 0 := by linarith
  have hpos : 0 < y - x := sub_pos.mpr hxy
  nlinarith

/-- **Lemma 14 (`lem:upsilon`, Part 2):** unique root `ζ_η ∈ (0, a)` of `ζ + e^{ζ - a} = 1`. -/
theorem existsUnique_zeta (c : Channel) :
    ∃! ζ : ℝ, ζ ∈ Set.Ioo 0 c.a ∧ ζ + Real.exp (ζ - c.a) = 1 := by
  let φ : ℝ → ℝ := fun ζ => ζ + Real.exp (ζ - c.a)
  have hmono : StrictMono φ := by
    intro x y hxy
    have hexp : Real.exp (x - c.a) < Real.exp (y - c.a) := Real.exp_lt_exp.mpr (by linarith)
    dsimp only [φ]
    linarith
  have hcont : ContinuousOn φ (Set.Icc 0 c.a) :=
    (continuous_id.add (Real.continuous_exp.comp (continuous_id.sub continuous_const))).continuousOn
  have hφ0 : φ 0 < 1 := by
    dsimp only [φ]
    rw [zero_add, zero_sub, c.exp_neg_a, div_lt_one c.p_pos]
    exact c.q_lt_p
  have hφa : 1 < φ c.a := by
    dsimp only [φ]
    rw [sub_self, Real.exp_zero]
    linarith [c.a_pos]
  obtain ⟨ζ, hζIcc, hφζ⟩ := intermediate_value_Icc c.a_pos.le hcont ⟨hφ0.le, hφa.le⟩
  have hζ_pos : 0 < ζ := by
    apply lt_of_le_of_ne hζIcc.1
    intro heq
    rw [← heq] at hφζ
    linarith
  have hζ_lt : ζ < c.a := by
    apply lt_of_le_of_ne hζIcc.2
    intro heq
    rw [heq] at hφζ
    linarith
  refine ⟨ζ, ⟨⟨hζ_pos, hζ_lt⟩, hφζ⟩, ?_⟩
  intro ζ' ⟨_, hφζ'⟩
  exact hmono.injective (hφζ'.trans hφζ.symm)

/-- The unique root `ζ_η ∈ (0, a)` of `ζ + e^{ζ - a} = 1`. -/
noncomputable def zeta (c : Channel) : ℝ :=
  (existsUnique_zeta c).choose

lemma zeta_mem_Ioo (c : Channel) : zeta c ∈ Set.Ioo 0 c.a :=
  (existsUnique_zeta c).choose_spec.1.1

lemma zeta_pos (c : Channel) : 0 < zeta c := (zeta_mem_Ioo c).1

lemma zeta_lt_a (c : Channel) : zeta c < c.a := (zeta_mem_Ioo c).2

lemma zeta_eq (c : Channel) : zeta c + Real.exp (zeta c - c.a) = 1 :=
  (existsUnique_zeta c).choose_spec.1.2

lemma one_sub_zeta_pos (c : Channel) : 0 < 1 - zeta c := by
  have h := zeta_eq c
  have : 1 - zeta c = Real.exp (zeta c - c.a) := by linarith
  rw [this]
  exact Real.exp_pos _

/-- Tangent contact point `h_η = a + ζ_η ∈ (a, 2a)`. -/
noncomputable def hEta (c : Channel) : ℝ := c.a + zeta c

lemma hEta_mem_Ioo (c : Channel) : hEta c ∈ Set.Ioo c.a (2 * c.a) := by
  unfold hEta
  exact ⟨by linarith [zeta_pos c], by linarith [zeta_lt_a c]⟩

/-- Tangent slope `ϰ_η = D (1 - ζ_η) / (q ζ_η²)` from Theorem 3 (`thm:general-fixed`). -/
noncomputable def kappa (c : Channel) : ℝ :=
  c.D * (1 - zeta c) / (c.q * (zeta c) ^ 2)

lemma kappa_pos (c : Channel) : 0 < kappa c := by
  unfold kappa
  have h1 := c.D_pos
  have h2 := one_sub_zeta_pos c
  have h3 := c.q_pos
  have h4 := zeta_pos c
  positivity

/-- Channel tolerance threshold `ε_η^* = D (1 - ζ_η) / (q ζ_η (a + ζ_η)) - 1`
from Theorem 3 (`thm:general-fixed`). -/
noncomputable def epsStar (c : Channel) : ℝ :=
  c.D * (1 - zeta c) / (c.q * zeta c * (c.a + zeta c)) - 1

/-- Value of `y(h_η) = p R e^{-h_η} = q / (1 - ζ_η)`. -/
lemma y_at_hEta (c : Channel) :
    c.p * c.R * Real.exp (-hEta c) = c.q / (1 - zeta c) := by
  have hexp_z : Real.exp (zeta c - c.a) = 1 - zeta c := by linarith [zeta_eq c]
  have hneg : -hEta c = -(2 * c.a) - (zeta c - c.a) := by unfold hEta; ring
  rw [hneg, Real.exp_sub, hexp_z, ← mul_div_assoc, c.p_mul_R_mul_exp_neg_two_a]

/-- **Lemma 14 (`lem:upsilon`, Part 3):** `Υ(h_η) = ϰ_η ζ_η` and `Υ'(h_η) = ϰ_η`. -/
theorem Upsilon_at_hEta (c : Channel) : Upsilon c (hEta c) = kappa c * zeta c := by
  unfold Upsilon kappa
  rw [y_at_hEta c]
  have h1z : 1 - zeta c ≠ 0 := (one_sub_zeta_pos c).ne'
  have hq : c.q ≠ 0 := c.q_pos.ne'
  have hz : zeta c ≠ 0 := (zeta_pos c).ne'
  have hsub : c.q / (1 - zeta c) - c.q = c.q * zeta c / (1 - zeta c) := by
    field_simp <;> ring
  rw [hsub]
  field_simp <;> ring

theorem UpsilonDeriv_at_hEta (c : Channel) : UpsilonDeriv c (hEta c) = kappa c := by
  unfold UpsilonDeriv kappa
  rw [y_at_hEta c]
  have h1z : 1 - zeta c ≠ 0 := (one_sub_zeta_pos c).ne'
  have hq : c.q ≠ 0 := c.q_pos.ne'
  have hz : zeta c ≠ 0 := (zeta_pos c).ne'
  have hsub : c.q / (1 - zeta c) - c.q = c.q * zeta c / (1 - zeta c) := by
    field_simp <;> ring
  rw [hsub]
  field_simp <;> ring

lemma one_add_epsStar_eq (c : Channel) :
    1 + epsStar c = Upsilon c (hEta c) / hEta c := by
  rw [Upsilon_at_hEta c]
  unfold epsStar hEta kappa
  have hq : c.q ≠ 0 := c.q_pos.ne'
  have hz : zeta c ≠ 0 := (zeta_pos c).ne'
  have hha : c.a + zeta c ≠ 0 := by linarith [c.a_pos, zeta_pos c]
  field_simp <;> ring

/-- The convexified point-certificate lower envelope `Υ_*` from Section 6. -/
noncomputable def upsilonStar (c : Channel) (h : ℝ) : ℝ :=
  if h ≤ c.a then 0
  else if h ≤ hEta c then kappa c * (h - c.a)
  else Upsilon c h

lemma upsilonStar_zero (c : Channel) : upsilonStar c 0 = 0 := by
  unfold upsilonStar
  simp [c.a_pos.le]

lemma upsilonStar_eq_zero_of_le_a (c : Channel) {h : ℝ} (hh : h ≤ c.a) :
    upsilonStar c h = 0 := by
  unfold upsilonStar
  simp [hh]

lemma upsilonStar_eq_linear (c : Channel) {h : ℝ} (h1 : c.a ≤ h) (h2 : h ≤ hEta c) :
    upsilonStar c h = kappa c * (h - c.a) := by
  unfold upsilonStar
  by_cases heq : h = c.a
  · subst heq
    simp
  · have hnot : ¬ (h ≤ c.a) := fun hle => heq (le_antisymm hle h1)
    simp [hnot, h2]

lemma upsilonStar_eq_Upsilon (c : Channel) {h : ℝ} (h1 : hEta c ≤ h) :
    upsilonStar c h = Upsilon c h := by
  unfold upsilonStar
  have hnot1 : ¬ (h ≤ c.a) := by linarith [(hEta_mem_Ioo c).1]
  by_cases heq : h = hEta c
  · subst heq
    simp only [hnot1, le_refl, ↓reduceIte]
    rw [Upsilon_at_hEta c]
    unfold hEta
    ring
  · have hnot2 : ¬ (h ≤ hEta c) := fun hle => heq (le_antisymm hle h1)
    simp [hnot1, hnot2]

lemma upsilonStar_nonneg (c : Channel) {h : ℝ} (hh : h < 2 * c.a) :
    0 ≤ upsilonStar c h := by
  unfold upsilonStar
  split_ifs with h1 h2
  · exact le_rfl
  · exact mul_nonneg (kappa_pos c).le (by linarith)
  · exact (Upsilon_pos c hh).le

lemma upsilonStar_le_Upsilon (c : Channel) {h : ℝ} (hh : h < 2 * c.a) :
    upsilonStar c h ≤ Upsilon c h := by
  unfold upsilonStar
  split_ifs with h1 h2
  · exact (Upsilon_pos c hh).le
  · have htan := Upsilon_tangent_le c hh (hEta_mem_Ioo c).2
    rw [Upsilon_at_hEta c, UpsilonDeriv_at_hEta c] at htan
    have heq : kappa c * zeta c + kappa c * (h - hEta c) = kappa c * (h - c.a) := by
      unfold hEta
      ring
    linarith
  · exact le_rfl

/-- Explicit supporting line at every `h₀ ∈ [0, 2a)` for `Υ_*`. -/
lemma upsilonStar_supporting_line (c : Channel) {h₀ : ℝ} (hh₀ : h₀ ∈ Set.Ico 0 (2 * c.a)) :
    ∃ m : ℝ, ∀ h ∈ Set.Ico 0 (2 * c.a),
      upsilonStar c h₀ + m * (h - h₀) ≤ upsilonStar c h := by
  by_cases h1 : h₀ ≤ c.a
  · refine ⟨0, fun h hh => ?_⟩
    rw [upsilonStar_eq_zero_of_le_a c h1, zero_mul, add_zero]
    exact upsilonStar_nonneg c hh.2
  · push_neg at h1
    by_cases h2 : h₀ ≤ hEta c
    · refine ⟨kappa c, fun h hh => ?_⟩
      rw [upsilonStar_eq_linear c h1.le h2]
      have hlin : kappa c * (h₀ - c.a) + kappa c * (h - h₀) = kappa c * (h - c.a) := by ring
      rw [hlin]
      by_cases ha : h ≤ c.a
      · rw [upsilonStar_eq_zero_of_le_a c ha]
        exact mul_nonpos_of_nonneg_of_nonpos (kappa_pos c).le (by linarith)
      · push_neg at ha
        by_cases hb : h ≤ hEta c
        · rw [upsilonStar_eq_linear c ha.le hb]
        · push_neg at hb
          rw [upsilonStar_eq_Upsilon c hb.le]
          have htan := Upsilon_tangent_le c hh.2 (hEta_mem_Ioo c).2
          rw [Upsilon_at_hEta c, UpsilonDeriv_at_hEta c] at htan
          have heq : kappa c * zeta c + kappa c * (h - hEta c) = kappa c * (h - c.a) := by
            unfold hEta
            ring
          linarith
    · push_neg at h2
      refine ⟨UpsilonDeriv c h₀, fun h hh => ?_⟩
      rw [upsilonStar_eq_Upsilon c h2.le]
      have hslope : kappa c < UpsilonDeriv c h₀ := by
        rw [← UpsilonDeriv_at_hEta c]
        exact UpsilonDeriv_strictMonoOn c
          ⟨by linarith [c.a_pos, (hEta_mem_Ioo c).1], (hEta_mem_Ioo c).2⟩ hh₀ h2
      by_cases hb : hEta c ≤ h
      · rw [upsilonStar_eq_Upsilon c hb]
        exact Upsilon_tangent_le c hh.2 hh₀.2
      · push_neg at hb
        have hat : Upsilon c h₀ + UpsilonDeriv c h₀ * (hEta c - h₀) ≤ kappa c * zeta c := by
          have := Upsilon_tangent_le c (hEta_mem_Ioo c).2 hh₀.2
          rwa [Upsilon_at_hEta c] at this
        have hlin_le : Upsilon c h₀ + UpsilonDeriv c h₀ * (h - h₀) ≤ kappa c * (h - c.a) := by
          have hstep : Upsilon c h₀ + UpsilonDeriv c h₀ * (h - h₀) =
              (Upsilon c h₀ + UpsilonDeriv c h₀ * (hEta c - h₀)) -
              UpsilonDeriv c h₀ * (hEta c - h) := by ring
          have hdiff : kappa c * (hEta c - h) ≤ UpsilonDeriv c h₀ * (hEta c - h) :=
            mul_le_mul_of_nonneg_right hslope.le (by linarith)
          have hka : kappa c * zeta c - kappa c * (hEta c - h) = kappa c * (h - c.a) := by
            unfold hEta
            ring
          linarith
        by_cases ha : h ≤ c.a
        · rw [upsilonStar_eq_zero_of_le_a c ha]
          have : kappa c * (h - c.a) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (kappa_pos c).le (by linarith)
          linarith
        · push_neg at ha
          rw [upsilonStar_eq_linear c ha.le hb.le]
          exact hlin_le

/-- **Lemma 14 (`lem:upsilon`, Part 4):** `Υ_*` is convex on `[0, 2a)` and satisfies finite Jensen. -/
theorem upsilonStar_convexOn (c : Channel) :
    ConvexOn ℝ (Set.Ico 0 (2 * c.a)) (upsilonStar c) := by
  refine ⟨convex_Ico 0 (2 * c.a), ?_⟩
  intro x hx y hy a b ha hb hab
  have hm : a * x + b * y ∈ Set.Ico 0 (2 * c.a) := by
    simpa only [smul_eq_mul] using convex_Ico (0 : ℝ) (2 * c.a) hx hy ha hb hab
  obtain ⟨m, hm_sup⟩ := upsilonStar_supporting_line c hm
  have h1 := hm_sup x hx
  have h2 := hm_sup y hy
  have hlin : a * (x - (a * x + b * y)) + b * (y - (a * x + b * y)) = 0 := by
    calc a * (x - (a * x + b * y)) + b * (y - (a * x + b * y))
        = (1 - (a + b)) * (a * x + b * y) := by ring
      _ = 0 := by rw [hab]; ring
  have hcomb : a * (upsilonStar c (a * x + b * y) + m * (x - (a * x + b * y))) +
      b * (upsilonStar c (a * x + b * y) + m * (y - (a * x + b * y))) ≤
      a * upsilonStar c x + b * upsilonStar c y :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hsimp : a * (upsilonStar c (a * x + b * y) + m * (x - (a * x + b * y))) +
      b * (upsilonStar c (a * x + b * y) + m * (y - (a * x + b * y))) =
      upsilonStar c (a * x + b * y) := by
    have : a * (upsilonStar c (a * x + b * y) + m * (x - (a * x + b * y))) +
        b * (upsilonStar c (a * x + b * y) + m * (y - (a * x + b * y))) =
        (a + b) * upsilonStar c (a * x + b * y) +
        m * (a * (x - (a * x + b * y)) + b * (y - (a * x + b * y))) := by ring
    rw [this, hab, hlin]
    ring
  simp only [smul_eq_mul]
  linarith

lemma upsilonStar_sum_le {ι : Type*} (c : Channel) (s : Finset ι) (w h : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hh : ∀ i ∈ s, h i ∈ Set.Ico 0 (2 * c.a)) :
    upsilonStar c (∑ i ∈ s, w i * h i) ≤ ∑ i ∈ s, w i * upsilonStar c (h i) := by
  let hbar := ∑ i ∈ s, w i * h i
  have hbar_ge : 0 ≤ hbar := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hh i hi).1
  have hbar_lt : hbar < 2 * c.a := by
    by_cases hs : s.Nonempty
    · have hne : ∃ i ∈ s, 0 < w i := by
        by_contra hall
        push_neg at hall
        have hzero : ∑ i ∈ s, w i = 0 :=
          Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw i hi)
        linarith
      obtain ⟨i0, hi0, hwi0⟩ := hne
      have hlt : ∑ i ∈ s, w i * h i < ∑ i ∈ s, w i * (2 * c.a) := by
        apply Finset.sum_lt_sum
        · intro i hi
          exact mul_le_mul_of_nonneg_left (hh i hi).2.le (hw i hi)
        · exact ⟨i0, hi0, mul_lt_mul_of_pos_left (hh i0 hi0).2 hwi0⟩
      rw [← Finset.sum_mul, hsum, one_mul] at hlt
      exact hlt
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      rw [hs, Finset.sum_empty] at hsum
      linarith
  obtain ⟨m, hm⟩ := upsilonStar_supporting_line c ⟨hbar_ge, hbar_lt⟩
  have hterm : ∀ i ∈ s, w i * (upsilonStar c hbar + m * (h i - hbar)) ≤
      w i * upsilonStar c (h i) := fun i hi =>
    mul_le_mul_of_nonneg_left (hm (h i) (hh i hi)) (hw i hi)
  have hle := Finset.sum_le_sum hterm
  have hlhs : ∑ i ∈ s, w i * (upsilonStar c hbar + m * (h i - hbar)) = upsilonStar c hbar := by
    have hrew : ∀ i ∈ s, w i * (upsilonStar c hbar + m * (h i - hbar)) =
        (upsilonStar c hbar - m * hbar) * w i + m * (w i * h i) := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum]
    dsimp only [hbar]
    ring
  linarith

/-- **Lemma 14 (`lem:upsilon`, Part 5):** `Υ(h)/h` and `Υ_*(h)/h` are strictly increasing on `[a, 2a)`,
`Υ_*(h)/h` is nondecreasing on `(0, 2a)`, `ε_η^* > 0`, and `Υ_*(h)/h → ∞` as `h ↑ 2a`. -/
lemma Upsilon_div_id_strictMonoOn (c : Channel) :
    StrictMonoOn (fun h : ℝ => Upsilon c h / h) (Set.Ico c.a (2 * c.a)) := by
  intro x hx y hy hxy
  dsimp only
  have hx0 : 0 < x := lt_of_lt_of_le c.a_pos hx.1
  have hy0 : 0 < y := lt_trans hx0 hxy
  have hGx : Gamma c y < Gamma c x :=
    Gamma_strictAntiOn c ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hxy
  have hGy_pos : 0 < Gamma c y := Gamma_pos c hy0 hy.2
  have hEq : ∀ h : ℝ, h ≠ 0 → Upsilon c h / h = c.D / Gamma c h := by
    intro h hh
    rw [Upsilon_eq_D_mul_div_Gamma c hh]
    field_simp <;> ring
  rw [hEq x hx0.ne', hEq y hy0.ne']
  exact div_lt_div_of_pos_left c.D_pos hGy_pos hGx

lemma upsilonStar_div_id_strictMonoOn (c : Channel) :
    StrictMonoOn (fun h : ℝ => upsilonStar c h / h) (Set.Ico c.a (2 * c.a)) := by
  intro x hx y hy hxy
  dsimp only
  have hx0 : 0 < x := lt_of_lt_of_le c.a_pos hx.1
  have hy0 : 0 < y := lt_trans hx0 hxy
  have hlin_lt : ∀ u v : ℝ, c.a ≤ u → u < v → v ≤ hEta c →
      upsilonStar c u / u < upsilonStar c v / v := by
    intro u v hu huv hv
    have hu0 : 0 < u := lt_of_lt_of_le c.a_pos hu
    have hv0 : 0 < v := lt_trans hu0 huv
    rw [upsilonStar_eq_linear c hu (le_trans huv.le hv),
      upsilonStar_eq_linear c (le_trans hu huv.le) hv]
    rw [div_lt_div_iff₀ hu0 hv0]
    have : kappa c * (v - c.a) * u - kappa c * (u - c.a) * v = kappa c * c.a * (v - u) := by ring
    have hpos : 0 < kappa c * c.a * (v - u) :=
      mul_pos (mul_pos (kappa_pos c) c.a_pos) (sub_pos.mpr huv)
    linarith
  by_cases hyh : y ≤ hEta c
  · exact hlin_lt x y hx.1 hxy hyh
  · push_neg at hyh
    by_cases hxh : hEta c ≤ x
    · rw [upsilonStar_eq_Upsilon c hxh, upsilonStar_eq_Upsilon c hyh.le]
      exact Upsilon_div_id_strictMonoOn c hx hy hxy
    · push_neg at hxh
      have h1 : upsilonStar c x / x < upsilonStar c (hEta c) / hEta c :=
        hlin_lt x (hEta c) hx.1 hxh le_rfl
      have h2 : upsilonStar c (hEta c) / hEta c < upsilonStar c y / y := by
        rw [upsilonStar_eq_Upsilon c le_rfl, upsilonStar_eq_Upsilon c hyh.le]
        exact Upsilon_div_id_strictMonoOn c
          ⟨(hEta_mem_Ioo c).1.le, (hEta_mem_Ioo c).2⟩ hy hyh
      exact lt_trans h1 h2

lemma upsilonStar_div_id_monoOn (c : Channel) :
    MonotoneOn (fun h : ℝ => upsilonStar c h / h) (Set.Ioo 0 (2 * c.a)) := by
  intro x hx y hy hxy
  dsimp only
  by_cases hya : y ≤ c.a
  · rw [upsilonStar_eq_zero_of_le_a c (le_trans hxy hya),
      upsilonStar_eq_zero_of_le_a c hya, zero_div, zero_div]
  · push_neg at hya
    by_cases hxa : x ≤ c.a
    · rw [upsilonStar_eq_zero_of_le_a c hxa, zero_div]
      exact div_nonneg (upsilonStar_nonneg c hy.2) hy.1.le
    · push_neg at hxa
      exact (upsilonStar_div_id_strictMonoOn c).monotoneOn ⟨hxa.le, hx.2⟩ ⟨hya.le, hy.2⟩ hxy

lemma epsStar_pos (c : Channel) : 0 < epsStar c := by
  have h1 : Upsilon c c.a / c.a < Upsilon c (hEta c) / hEta c :=
    Upsilon_div_id_strictMonoOn c ⟨le_rfl, by linarith [c.a_pos]⟩
      ⟨(hEta_mem_Ioo c).1.le, (hEta_mem_Ioo c).2⟩ (hEta_mem_Ioo c).1
  rw [Upsilon_at_a c, div_self c.a_pos.ne', ← one_add_epsStar_eq c] at h1
  linarith

lemma upsilonStar_continuousOn (c : Channel) :
    ContinuousOn (upsilonStar c) (Set.Ico 0 (2 * c.a)) := by
  unfold upsilonStar
  have hU : ContinuousOn (Upsilon c) (Set.Ico 0 (2 * c.a)) := fun x hx =>
    (hasDerivAt_Upsilon c hx.2).continuousAt.continuousWithinAt
  have hL : ContinuousOn (fun x : ℝ => kappa c * (x - c.a)) (Set.Ico 0 (2 * c.a)) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hmid : ContinuousOn (fun x : ℝ =>
      if x ≤ hEta c then kappa c * (x - c.a) else Upsilon c x) (Set.Ico 0 (2 * c.a)) := by
    apply continuousOn_if_le_const hL hU
    rw [Upsilon_at_hEta c]
    unfold hEta
    ring
  apply continuousOn_if_le_const continuous_const.continuousOn hmid
  simp [(hEta_mem_Ioo c).1.le]

/-- `Υ_*(h) / h → +∞` as `h ↑ 2a` (constructive lower bound without limits). -/
lemma upsilonStar_div_id_unbounded (c : Channel) (M : ℝ) :
    ∃ h ∈ Set.Ioo (hEta c) (2 * c.a), M < upsilonStar c h / h := by
  have hgap : 0 < 2 * c.a - hEta c := sub_pos.mpr (hEta_mem_Ioo c).2
  let M' : ℝ := max M 1 + 1
  have hM' : 0 < M' := by
    have : (1 : ℝ) ≤ max M 1 := le_max_right _ _
    dsimp only [M']
    linarith
  let δ : ℝ := min ((2 * c.a - hEta c) / 2)
    (min (1 / 2) (c.D / (4 * c.a * c.q * M')))
  have hδ_pos : 0 < δ := by
    apply lt_min (by linarith)
    apply lt_min (by linarith)
    have h1 := c.D_pos
    have h2 := c.a_pos
    have h3 := c.q_pos
    positivity
  have hδ_half : δ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_gap : δ < 2 * c.a - hEta c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_M : δ ≤ c.D / (4 * c.a * c.q * M') := le_trans (min_le_right _ _) (min_le_right _ _)
  let h : ℝ := 2 * c.a - δ
  have hh_gt : hEta c < h := by dsimp only [h]; linarith
  have hh_lt : h < 2 * c.a := by dsimp only [h]; linarith
  have hh_pos : 0 < h := lt_trans (lt_trans c.a_pos (hEta_mem_Ioo c).1) hh_gt
  refine ⟨h, ⟨hh_gt, hh_lt⟩, ?_⟩
  rw [upsilonStar_eq_Upsilon c hh_gt.le]
  unfold Upsilon
  -- Upper bound `exp δ - 1 ≤ 2 δ` for `0 < δ ≤ 1/2`.
  have hexp_ub : Real.exp δ - 1 ≤ 2 * δ := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have h2 : (1 - δ) * Real.exp δ ≤ 1 := by
      calc (1 - δ) * Real.exp δ
          ≤ Real.exp (-δ) * Real.exp δ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have h3 : (1 - δ) * (Real.exp δ - 1) ≤ δ := by linarith
    nlinarith
  have hden_eq : c.p * c.R * Real.exp (-h) - c.q = c.q * (Real.exp δ - 1) := by
    have h1 : -h = -(2 * c.a) + δ := by dsimp only [h]; ring
    rw [h1, Real.exp_add, ← mul_assoc, c.p_mul_R_mul_exp_neg_two_a]
    ring
  have hden_pos : 0 < c.p * c.R * Real.exp (-h) - c.q :=
    sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hh_lt)
  have hq_pos := c.q_pos
  have ha_pos := c.a_pos
  have hden_ub : (c.p * c.R * Real.exp (-h) - c.q) * h ≤ 4 * c.a * c.q * δ := by
    rw [hden_eq]
    have h1 : c.q * (Real.exp δ - 1) ≤ c.q * (2 * δ) :=
      mul_le_mul_of_nonneg_left hexp_ub c.q_pos.le
    have h2 : c.q * (Real.exp δ - 1) * h ≤ c.q * (2 * δ) * (2 * c.a) :=
      mul_le_mul h1 hh_lt.le hh_pos.le (by positivity)
    linarith
  have hM'_le : M' ≤ c.D / (c.p * c.R * Real.exp (-h) - c.q) / h := by
    rw [div_div, le_div_iff₀ (mul_pos hden_pos hh_pos)]
    have hmul := mul_le_mul_of_nonneg_left hδ_M (show 0 ≤ 4 * c.a * c.q * M' by positivity)
    have hcancel : 4 * c.a * c.q * M' * (c.D / (4 * c.a * c.q * M')) = c.D :=
      mul_div_cancel₀ c.D (show 4 * c.a * c.q * M' ≠ 0 by positivity)
    rw [hcancel] at hmul
    have h1 : M' * ((c.p * c.R * Real.exp (-h) - c.q) * h) ≤ M' * (4 * c.a * c.q * δ) :=
      mul_le_mul_of_nonneg_left hden_ub hM'.le
    have h2 : M' * (4 * c.a * c.q * δ) = 4 * c.a * c.q * M' * δ := by ring
    linarith
  have : M < M' := by
    have : M ≤ max M 1 := le_max_left _ _
    dsimp only [M']
    linarith
  linarith

/-- Unique root `b̂_ε ∈ (a, 2a)` of `Υ_*(b̂_ε) = (1 + ε) b̂_ε` (Section 6, lines 670–682). -/
theorem existsUnique_bHat (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    ∃! b : ℝ, b ∈ Set.Ioo c.a (2 * c.a) ∧ upsilonStar c b = (1 + ε) * b := by
  obtain ⟨hhi, hhhi_mem, hhhi_gt⟩ := upsilonStar_div_id_unbounded c (1 + ε)
  have hcont : ContinuousOn (fun h : ℝ => upsilonStar c h / h) (Set.Icc c.a hhi) := by
    apply ContinuousOn.div
    · exact (upsilonStar_continuousOn c).mono (fun h hh =>
        ⟨le_trans c.a_pos.le hh.1, lt_of_le_of_lt hh.2 hhhi_mem.2⟩)
    · exact continuous_id.continuousOn
    · intro h hh
      linarith [c.a_pos, hh.1]
  have ha_le : c.a ≤ hhi := le_trans (hEta_mem_Ioo c).1.le hhhi_mem.1.le
  have hval_a : upsilonStar c c.a / c.a = 0 := by
    rw [upsilonStar_eq_zero_of_le_a c le_rfl, zero_div]
  obtain ⟨b, hbIcc, hfb⟩ := intermediate_value_Icc ha_le hcont
    ⟨by rw [hval_a]; linarith, hhhi_gt.le⟩
  dsimp only at hfb
  have hb_pos : 0 < b := lt_of_lt_of_le c.a_pos hbIcc.1
  have hb_gt : c.a < b := by
    apply lt_of_le_of_ne hbIcc.1
    intro heq
    rw [← heq, hval_a] at hfb
    linarith
  have hb_lt : b < 2 * c.a := lt_of_le_of_lt hbIcc.2 hhhi_mem.2
  have hmul : upsilonStar c b = (1 + ε) * b := (div_eq_iff hb_pos.ne').mp hfb
  refine ⟨b, ⟨⟨hb_gt, hb_lt⟩, hmul⟩, ?_⟩
  intro b' ⟨hb'Ioo, hb'eq⟩
  have hb'pos : 0 < b' := lt_trans c.a_pos hb'Ioo.1
  have hfb' : upsilonStar c b' / b' = 1 + ε := (div_eq_iff hb'pos.ne').mpr hb'eq
  exact (upsilonStar_div_id_strictMonoOn c).injOn ⟨hb'Ioo.1.le, hb'Ioo.2⟩ ⟨hb_gt.le, hb_lt⟩
    (hfb'.trans hfb.symm)

/-- The point-certificate root `b̂_ε ∈ (a, 2a)`. -/
noncomputable def bHat (c : Channel) {ε : ℝ} (hε : 0 < ε) : ℝ :=
  (existsUnique_bHat c hε).choose

lemma bHat_mem_Ioo (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    bHat c hε ∈ Set.Ioo c.a (2 * c.a) :=
  (existsUnique_bHat c hε).choose_spec.1.1

lemma upsilonStar_bHat (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    upsilonStar c (bHat c hε) = (1 + ε) * bHat c hε :=
  (existsUnique_bHat c hε).choose_spec.1.2

lemma upsilonStar_bHat_div (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    upsilonStar c (bHat c hε) / bHat c hε = 1 + ε := by
  have hb0 : 0 < bHat c hε := lt_trans c.a_pos (bHat_mem_Ioo c hε).1
  exact (div_eq_iff hb0.ne').mpr (upsilonStar_bHat c hε)

lemma bHat_unique (c : Channel) {ε : ℝ} (hε : 0 < ε) {b : ℝ}
    (hb : b ∈ Set.Ioo c.a (2 * c.a)) (heq : upsilonStar c b = (1 + ε) * b) :
    b = bHat c hε :=
  (existsUnique_bHat c hε).choose_spec.2 b ⟨hb, heq⟩

/-- Above the threshold `ε ≥ ε_η^*`, `b̂_ε = b_ε` (exact match with Theorem 3 (i)). -/
theorem bHat_eq_bEps_of_ge (c : Channel) {ε : ℝ} (hε : 0 < ε) (hge : epsStar c ≤ ε) :
    bHat c hε = bEps c hε := by
  symm
  apply bHat_unique c hε (bEps_mem_Ioo c hε)
  have hb_ge : hEta c ≤ bEps c hε := by
    by_contra hlt
    push_neg at hlt
    have hU : Upsilon c (bEps c hε) / bEps c hε < Upsilon c (hEta c) / hEta c :=
      Upsilon_div_id_strictMonoOn c ⟨(bEps_mem_Ioo c hε).1.le, (bEps_mem_Ioo c hε).2⟩
        ⟨(hEta_mem_Ioo c).1.le, (hEta_mem_Ioo c).2⟩ hlt
    have hb0 : 0 < bEps c hε := lt_trans c.a_pos (bEps_mem_Ioo c hε).1
    have hval : Upsilon c (bEps c hε) / bEps c hε = 1 + ε := by
      rw [Upsilon_eq_D_mul_div_Gamma c hb0.ne', Gamma_bEps c hε]
      have h1e : 1 + ε ≠ 0 := by linarith
      field_simp [c.D_pos.ne', hb0.ne', h1e] <;> ring
    rw [hval, ← one_add_epsStar_eq c] at hU
    linarith
  rw [upsilonStar_eq_Upsilon c hb_ge]
  have hb0 : 0 < bEps c hε := lt_trans c.a_pos (bEps_mem_Ioo c hε).1
  rw [Upsilon_eq_D_mul_div_Gamma c hb0.ne', Gamma_bEps c hε]
  have h1e : 1 + ε ≠ 0 := by linarith
  field_simp [c.D_pos.ne', hb0.ne', h1e] <;> ring

/-- Below the threshold `0 < ε < ε_η^*`, `b̂_ε = a ϰ_η / (ϰ_η - 1 - ε) ∈ (a, h_η)`
(exact match with Theorem 3 (ii)). -/
theorem bHat_eq_linear_of_lt (c : Channel) {ε : ℝ} (hε : 0 < ε) (hlt : ε < epsStar c) :
    bHat c hε = c.a * kappa c / (kappa c - 1 - ε) := by
  have hk_gt : 1 + ε < kappa c := by
    have h1 : 1 + epsStar c = kappa c * zeta c / (c.a + zeta c) := by
      rw [one_add_epsStar_eq c, Upsilon_at_hEta c]
      rfl
    have hlt1 : zeta c / (c.a + zeta c) < 1 := by
      rw [div_lt_one (by linarith [c.a_pos, zeta_pos c])]
      linarith [c.a_pos]
    have hmul : kappa c * (zeta c / (c.a + zeta c)) < kappa c * 1 :=
      mul_lt_mul_of_pos_left hlt1 (kappa_pos c)
    rw [← mul_div_assoc, mul_one, ← h1] at hmul
    linarith
  have hden_pos : 0 < kappa c - 1 - ε := by linarith
  let b := c.a * kappa c / (kappa c - 1 - ε)
  have hb_gt : c.a < b := by
    dsimp only [b]
    rw [lt_div_iff₀ hden_pos]
    nlinarith [c.a_pos]
  have hb_lt_hEta : b < hEta c := by
    dsimp only [b]
    rw [div_lt_iff₀ hden_pos]
    have h1 : (1 + epsStar c) * hEta c = kappa c * zeta c := by
      rw [one_add_epsStar_eq c, Upsilon_at_hEta c, div_mul_cancel₀ _
        (show hEta c ≠ 0 by linarith [c.a_pos, (hEta_mem_Ioo c).1])]
    have h2 : (1 + ε) * hEta c < kappa c * zeta c := by
      have hh0 : 0 < hEta c := lt_trans c.a_pos (hEta_mem_Ioo c).1
      nlinarith
    have h3 : hEta c = c.a + zeta c := rfl
    have hrew : hEta c * (kappa c - 1 - ε) - c.a * kappa c =
        kappa c * zeta c - (1 + ε) * hEta c := by
      rw [h3]
      ring
    linarith
  symm
  apply bHat_unique c hε ⟨hb_gt, lt_trans hb_lt_hEta (hEta_mem_Ioo c).2⟩
  rw [upsilonStar_eq_linear c hb_gt.le hb_lt_hEta.le]
  dsimp only [b]
  field_simp [hden_pos.ne'] <;> ring

lemma inv_a_lt_two_div_bHat (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    1 / c.a < 2 / bHat c hε := by
  have hb0 : 0 < bHat c hε := lt_trans c.a_pos (bHat_mem_Ioo c hε).1
  rw [div_lt_div_iff₀ c.a_pos hb0]
  linarith [(bHat_mem_Ioo c hε).2]

/-! ### 4. Lemma 15 (`lem:point`, Point-certificate covering inequality) -/

/-- **Lemma 15 (`lem:point`, Point-certificate covering inequality).**
Under the hypotheses of Lemma 4, every gap of both covers has length `< 2a`, in particular
`2H / (m + 2) < 2a`, and
`(2D / r) (r + ρ e) ≥ c₀ (m + 2) Υ_*(2H / (m + 2))`. -/
theorem point_certificate_covering_inequality {c : Channel} {r : ℝ} {m : ℕ}
    (dev : StationaryDevice c r m)
    (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {A B : ℝ} (hAB : A < B) (hBa : B < -c.a) (htstar : r < sigmoid A)
    (hc₀ : 0 < 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r)) :
    let c₀ := 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r)
    let H := B - A
    2 * H / (m + 2 : ℝ) < 2 * c.a ∧
      c₀ * (m + 2 : ℝ) * upsilonStar c (2 * H / (m + 2 : ℝ)) ≤
        2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := by
  intro c₀ H
  have hH : 0 < H := sub_pos.mpr hAB
  let sM := Finset.univ.filter (fun i : Fin m => dev.v i < 1 / 2)
  let sP := Finset.univ.filter (fun i : Fin m => 1 / 2 < dev.v i)
  have hdisj : Disjoint sM sP := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith
  have hcard_sum : sM.card + sP.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc (sM ∪ sP).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  obtain ⟨gM, ptM, hgM1, hgM_le, hptM0, hptMg, hincM, hlt2aM, hptM⟩ :=
    single_cover_point_lower c sM
      (fun i => 2 / r * (dev.pi i * dev.v i))
      (fun i => logit (dev.v i))
      (fun i _ => mul_nonneg (by positivity) (mul_nonneg (dev.pi_nonneg i) (dev.v_pos hr0 hr1 i).le))
      hAB hc₀ (fun x hx => dev.cover_minus_lower hr0 hr1 hAB hBa htstar hx)
  obtain ⟨gP, ptP, hgP1, hgP_le, hptP0, hptPg, hincP, hlt2aP, hptP⟩ :=
    single_cover_point_lower c sP
      (fun i => 2 / r * (dev.pi i * (1 - dev.v i)))
      (fun i => -logit (dev.v i))
      (fun i _ => mul_nonneg (by positivity)
        (mul_nonneg (dev.pi_nonneg i) (by linarith [dev.v_lt_one hr0 hr1 i])))
      hAB hc₀ (fun x hx => dev.cover_plus_lower hr0 hr1 hAB hBa htstar hx)
  have hbud := dev.cover_weight_budget hr0 hr1
  have htotal : c₀ *
      ((∑ k ∈ Finset.range gM,
          if c.a < ptM (k + 1) - ptM k then Upsilon c (ptM (k + 1) - ptM k) else 0) +
       (∑ k ∈ Finset.range gP,
          if c.a < ptP (k + 1) - ptP k then Upsilon c (ptP (k + 1) - ptP k) else 0)) ≤
      2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := by
    have hmul := mul_le_mul_of_nonneg_left hbud c.D_pos.le
    have hEq : c.D * (2 / r * (r + (1 - 2 * r) * dev.mapError)) =
        2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := by ring
    linarith
  let g : ℕ := gM + gP
  have hg_pos : 0 < (g : ℝ) := by
    have : 0 < g := by omega
    exact_mod_cast this
  have hg_le : (g : ℝ) ≤ (m + 2 : ℝ) := by
    have : g ≤ m + 2 := by omega
    exact_mod_cast this
  have hm2_pos : 0 < (m + 2 : ℝ) := by positivity
  let hlen : Fin g → ℝ := fun idx =>
    if h : idx.val < gM then ptM (idx.val + 1) - ptM idx.val
    else ptP (idx.val - gM + 1) - ptP (idx.val - gM)
  have hlen_Ico : ∀ idx : Fin g, hlen idx ∈ Set.Ico 0 (2 * c.a) := by
    intro idx
    dsimp only [hlen]
    split_ifs with hlt
    · exact ⟨sub_nonneg.mpr (hincM idx.val hlt).le, hlt2aM idx.val hlt⟩
    · have hk : idx.val - gM < gP := by omega
      exact ⟨sub_nonneg.mpr (hincP (idx.val - gM) hk).le, hlt2aP (idx.val - gM) hk⟩
  have hsum_split : ∀ f : ℝ → ℝ,
      ∑ idx : Fin g, f (hlen idx) =
        (∑ k ∈ Finset.range gM, f (ptM (k + 1) - ptM k)) +
        (∑ k ∈ Finset.range gP, f (ptP (k + 1) - ptP k)) := by
    intro f
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_bij (fun (k : Fin gM) _ => k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr k.isLt
      · intro k₁ _ k₂ _ heq; exact Fin.ext heq
      · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro k _; simp [hlen, k.isLt]
    · refine Finset.sum_bij (fun (k : Fin gP) _ => k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr k.isLt
      · intro k₁ _ k₂ _ heq; exact Fin.ext heq
      · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro k _
        have hnot : ¬ (gM + k.val < gM) := by omega
        simp [hlen, hnot, Nat.add_sub_cancel_left]
  have hsum_hlen : ∑ idx : Fin g, hlen idx = 2 * H := by
    have h := hsum_split id
    simp only [id_eq] at h
    rw [h, Finset.sum_range_sub ptM gM, Finset.sum_range_sub ptP gP,
      hptM0, hptMg, hptP0, hptPg]
    dsimp only [H]
    ring
  have h2H_g_lt : 2 * H / (g : ℝ) < 2 * c.a := by
    rw [div_lt_iff₀ hg_pos, ← hsum_hlen]
    have hne : (Finset.univ : Finset (Fin g)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc ∑ idx : Fin g, hlen idx
        < ∑ _idx : Fin g, (2 * c.a) := Finset.sum_lt_sum_of_nonempty hne
          fun idx _ => (hlen_Ico idx).2
      _ = 2 * c.a * (g : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h2H_m2_lt : 2 * H / (m + 2 : ℝ) < 2 * c.a := by
    have hdiv_le : 2 * H / (m + 2 : ℝ) ≤ 2 * H / (g : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hg_pos hg_le
    exact lt_of_le_of_lt hdiv_le h2H_g_lt
  refine ⟨h2H_m2_lt, ?_⟩
  -- Compare `upsilonStar` against wide-gap `Upsilon`, apply Jensen, then replace `g` by `m + 2`.
  have hstep1 : ∑ idx : Fin g, upsilonStar c (hlen idx) ≤
      (∑ k ∈ Finset.range gM,
          if c.a < ptM (k + 1) - ptM k then Upsilon c (ptM (k + 1) - ptM k) else 0) +
      (∑ k ∈ Finset.range gP,
          if c.a < ptP (k + 1) - ptP k then Upsilon c (ptP (k + 1) - ptP k) else 0) := by
    rw [← hsum_split (fun h => if c.a < h then Upsilon c h else 0)]
    apply Finset.sum_le_sum
    intro idx _
    split_ifs with hwide
    · exact upsilonStar_le_Upsilon c (hlen_Ico idx).2
    · push_neg at hwide
      rw [upsilonStar_eq_zero_of_le_a c hwide]
  have hsum_w : ∑ _idx : Fin g, (1 / (g : ℝ)) = 1 := by
    simp [hg_pos.ne']
  have hjensen := upsilonStar_sum_le c (Finset.univ : Finset (Fin g))
    (fun _ => 1 / (g : ℝ)) hlen
    (fun _ _ => by positivity) hsum_w (fun idx _ => hlen_Ico idx)
  have havg : ∑ idx : Fin g, (1 / (g : ℝ)) * hlen idx = 2 * H / (g : ℝ) := by
    rw [← Finset.mul_sum, hsum_hlen]
    ring
  rw [havg, ← Finset.mul_sum] at hjensen
  have hg_jensen : (g : ℝ) * upsilonStar c (2 * H / (g : ℝ)) ≤
      ∑ idx : Fin g, upsilonStar c (hlen idx) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hg_pos.le
    have hcancel : (g : ℝ) * (1 / (g : ℝ) * ∑ idx : Fin g, upsilonStar c (hlen idx)) =
        ∑ idx : Fin g, upsilonStar c (hlen idx) := by
      field_simp [hg_pos.ne'] <;> ring
    linarith
  have hmono_g : (m + 2 : ℝ) * upsilonStar c (2 * H / (m + 2 : ℝ)) ≤
      (g : ℝ) * upsilonStar c (2 * H / (g : ℝ)) := by
    have hdiv_le : 2 * H / (m + 2 : ℝ) ≤ 2 * H / (g : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hg_pos hg_le
    have hrat := upsilonStar_div_id_monoOn c
      ⟨div_pos (by linarith) hm2_pos, h2H_m2_lt⟩
      ⟨div_pos (by linarith) hg_pos, h2H_g_lt⟩
      hdiv_le
    dsimp only at hrat
    have hmul := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ 2 * H by linarith)
    have hL : 2 * H * (upsilonStar c (2 * H / (m + 2 : ℝ)) / (2 * H / (m + 2 : ℝ))) =
        (m + 2 : ℝ) * upsilonStar c (2 * H / (m + 2 : ℝ)) := by
      field_simp [hH.ne', hm2_pos.ne'] <;> ring
    have hR : 2 * H * (upsilonStar c (2 * H / (g : ℝ)) / (2 * H / (g : ℝ))) =
        (g : ℝ) * upsilonStar c (2 * H / (g : ℝ)) := by
      field_simp [hH.ne', hg_pos.ne'] <;> ring
    linarith
  have hc_mul := mul_le_mul_of_nonneg_left (le_trans hmono_g (le_trans hg_jensen hstep1)) hc₀.le
  linarith

/-! ### 5. Lemma 18 (`lem:convex`): convexity and strict decrease of `J(χ)` -/

lemma J_den_pos (c : Channel) {χ : ℝ} (hχ : 1 / (2 * c.a) < χ) :
    0 < c.p * c.R * Real.exp (-(1 / χ)) - c.q := by
  have hχ0 : 0 < χ := lt_trans (div_pos one_pos (by linarith [c.a_pos])) hχ
  have hlt : 1 / χ < 2 * c.a := by
    rw [div_lt_iff₀ hχ0]
    have h1 := mul_lt_mul_of_pos_left hχ (show 0 < 2 * c.a by linarith [c.a_pos])
    rw [mul_div_cancel₀ _ (show 2 * c.a ≠ 0 by linarith [c.a_pos])] at h1
    linarith
  exact sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hlt)

lemma J_pos (c : Channel) {χ : ℝ} (hχ : 1 / (2 * c.a) < χ) : 0 < J c χ := by
  have hχ0 : 0 < χ := lt_trans (div_pos one_pos (by linarith [c.a_pos])) hχ
  unfold J
  exact div_pos hχ0 (J_den_pos c hχ)

lemma J_at_inv_a (c : Channel) : J c (1 / c.a) = 1 / c.D := by
  unfold J Channel.D Channel.d
  rw [one_div_one_div, c.p_mul_R_mul_exp_neg_a]
  have ha : c.a ≠ 0 := c.a_pos.ne'
  have hd : c.p - c.q ≠ 0 := c.d_pos.ne'
  field_simp <;> ring

lemma D_mul_J_inv_bEps (c : Channel) {ε : ℝ} (hε : 0 < ε) :
    c.D * J c (1 / bEps c hε) = 1 + ε := by
  have hb0 : 0 < bEps c hε := lt_trans c.a_pos (bEps_mem_Ioo c hε).1
  have hG := Gamma_bEps c hε
  unfold Gamma at hG
  have hden_ne : c.p * c.R * Real.exp (-bEps c hε) - c.q ≠ 0 :=
    (sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q (bEps_mem_Ioo c hε).2)).ne'
  unfold J
  rw [one_div_one_div]
  have h1 : c.D * (1 / bEps c hε / (c.p * c.R * Real.exp (-bEps c hε) - c.q)) =
      c.D / (bEps c hε * (c.p * c.R * Real.exp (-bEps c hε) - c.q)) := by
    field_simp [hb0.ne', hden_ne] <;> ring
  rw [h1, hG]
  have h1e : 1 + ε ≠ 0 := by linarith
  field_simp [c.D_pos.ne', h1e] <;> ring

/-- Exact first derivative `J'(χ) = (z - q - z / χ) / (z - q)²` where `z = p R e^{-1/χ}`. -/
noncomputable def JDeriv (c : Channel) (χ : ℝ) : ℝ :=
  let z := c.p * c.R * Real.exp (-(1 / χ))
  (z - c.q - z / χ) / (z - c.q) ^ 2

lemma hasDerivAt_J (c : Channel) {χ : ℝ} (hχ : 1 / (2 * c.a) < χ) :
    HasDerivAt (J c) (JDeriv c χ) χ := by
  have hχ0 : 0 < χ := lt_trans (div_pos one_pos (by linarith [c.a_pos])) hχ
  have hden_ne : c.p * c.R * Real.exp (-(1 / χ)) - c.q ≠ 0 := (J_den_pos c hχ).ne'
  have hinv : HasDerivAt (fun u : ℝ => -(1 / u)) (1 / χ ^ 2) χ := by
    have h1 : HasDerivAt (fun u : ℝ => -(u⁻¹)) (-(-(χ ^ 2)⁻¹)) χ := (hasDerivAt_inv hχ0.ne').neg
    have heq : (fun u : ℝ => -(u⁻¹)) = (fun u : ℝ => -(1 / u)) := by
      ext u
      rw [one_div]
    rw [heq] at h1
    convert h1 using 1
    field_simp [hχ0.ne'] <;> ring
  have hz : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-(1 / u)) - c.q)
      (c.p * c.R * Real.exp (-(1 / χ)) / χ ^ 2) χ := by
    have h0 : HasDerivAt (fun u : ℝ => Real.exp (-(1 / u)))
        (Real.exp (-(1 / χ)) * (1 / χ ^ 2)) χ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-(1 / χ))).comp χ hinv
    have h1 : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-(1 / u)))
        ((c.p * c.R) * (Real.exp (-(1 / χ)) * (1 / χ ^ 2))) χ := h0.const_mul (c.p * c.R)
    have h2 : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-(1 / u)) - c.q)
        ((c.p * c.R) * (Real.exp (-(1 / χ)) * (1 / χ ^ 2)) - 0) χ := h1.sub (hasDerivAt_const χ c.q)
    convert h2 using 1
    ring
  have hq : HasDerivAt (J c)
      ((1 * (c.p * c.R * Real.exp (-(1 / χ)) - c.q) -
          χ * (c.p * c.R * Real.exp (-(1 / χ)) / χ ^ 2)) /
        (c.p * c.R * Real.exp (-(1 / χ)) - c.q) ^ 2) χ :=
    (hasDerivAt_id χ).div hz hden_ne
  unfold JDeriv
  convert hq using 1
  field_simp [hχ0.ne', hden_ne] <;> ring

/-- **Lemma 18 (`lem:convex`):** for `χ > 1 / (2a)` and `z = p R e^{-1/χ}`,
`J''(χ) = z (z + q) / (χ³ (z - q)³) > 0`. -/
theorem J_second_deriv_eq (c : Channel) {χ : ℝ} (hχ : 1 / (2 * c.a) < χ) :
    let z := c.p * c.R * Real.exp (-(1 / χ))
    HasDerivAt (JDeriv c) (z * (z + c.q) / (χ ^ 3 * (z - c.q) ^ 3)) χ ∧
      0 < z * (z + c.q) / (χ ^ 3 * (z - c.q) ^ 3) := by
  intro z
  have hχ0 : 0 < χ := lt_trans (div_pos one_pos (by linarith [c.a_pos])) hχ
  have hden_pos : 0 < z - c.q := J_den_pos c hχ
  have hz_pos : 0 < z := lt_trans c.q_pos (by linarith)
  have hinv : HasDerivAt (fun u : ℝ => -(1 / u)) (1 / χ ^ 2) χ := by
    have h1 : HasDerivAt (fun u : ℝ => -(u⁻¹)) (-(-(χ ^ 2)⁻¹)) χ := (hasDerivAt_inv hχ0.ne').neg
    have heq : (fun u : ℝ => -(u⁻¹)) = (fun u : ℝ => -(1 / u)) := by
      ext u
      rw [one_div]
    rw [heq] at h1
    convert h1 using 1
    field_simp [hχ0.ne'] <;> ring
  have hzf : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-(1 / u))) (z / χ ^ 2) χ := by
    have h0 : HasDerivAt (fun u : ℝ => Real.exp (-(1 / u)))
        (Real.exp (-(1 / χ)) * (1 / χ ^ 2)) χ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-(1 / χ))).comp χ hinv
    have h1 : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-(1 / u)))
        ((c.p * c.R) * (Real.exp (-(1 / χ)) * (1 / χ ^ 2))) χ := h0.const_mul (c.p * c.R)
    convert h1 using 1
    dsimp only [z]
    ring
  have hzdiv : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-(1 / u)) / u)
      ((z / χ ^ 2 * χ - z * 1) / χ ^ 2) χ :=
    hzf.div (hasDerivAt_id χ) hχ0.ne'
  have hnum : HasDerivAt (fun u : ℝ =>
        c.p * c.R * Real.exp (-(1 / u)) - c.q - c.p * c.R * Real.exp (-(1 / u)) / u)
      (z / χ ^ 2 - 0 - (z / χ ^ 2 * χ - z * 1) / χ ^ 2) χ :=
    (hzf.sub (hasDerivAt_const χ c.q)).sub hzdiv
  have hsub : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-(1 / u)) - c.q) (z / χ ^ 2) χ := by
    have h : HasDerivAt (fun u : ℝ => c.p * c.R * Real.exp (-(1 / u)) - c.q) (z / χ ^ 2 - 0) χ :=
      hzf.sub (hasDerivAt_const χ c.q)
    convert h using 1
    ring
  have hsq : HasDerivAt (fun u : ℝ => (c.p * c.R * Real.exp (-(1 / u)) - c.q) ^ 2)
      (2 * (z - c.q) * (z / χ ^ 2)) χ := by
    have h : HasDerivAt
        (fun u : ℝ => (c.p * c.R * Real.exp (-(1 / u)) - c.q) *
          (c.p * c.R * Real.exp (-(1 / u)) - c.q))
        ((z / χ ^ 2) * (c.p * c.R * Real.exp (-(1 / χ)) - c.q) +
          (c.p * c.R * Real.exp (-(1 / χ)) - c.q) * (z / χ ^ 2)) χ := hsub.mul hsub
    have heq : (fun u : ℝ => (c.p * c.R * Real.exp (-(1 / u)) - c.q) *
        (c.p * c.R * Real.exp (-(1 / u)) - c.q)) =
        (fun u : ℝ => (c.p * c.R * Real.exp (-(1 / u)) - c.q) ^ 2) := by
      ext u
      ring
    rw [heq] at h
    convert h using 1
    dsimp only [z]
    ring
  have hq : HasDerivAt (JDeriv c)
      (((z / χ ^ 2 - 0 - (z / χ ^ 2 * χ - z * 1) / χ ^ 2) *
          (c.p * c.R * Real.exp (-(1 / χ)) - c.q) ^ 2 -
        (c.p * c.R * Real.exp (-(1 / χ)) - c.q - c.p * c.R * Real.exp (-(1 / χ)) / χ) *
          (2 * (z - c.q) * (z / χ ^ 2))) /
        ((c.p * c.R * Real.exp (-(1 / χ)) - c.q) ^ 2) ^ 2) χ :=
    hnum.div hsq (pow_ne_zero 2 hden_pos.ne')
  refine ⟨?_, ?_⟩
  · convert hq using 1
    change z * (z + c.q) / (χ ^ 3 * (z - c.q) ^ 3) =
      ((z / χ ^ 2 - 0 - (z / χ ^ 2 * χ - z * 1) / χ ^ 2) * (z - c.q) ^ 2 -
        (z - c.q - z / χ) * (2 * (z - c.q) * (z / χ ^ 2))) / ((z - c.q) ^ 2) ^ 2
    field_simp [hχ0.ne', hden_pos.ne'] <;> ring
  · have hqpos := c.q_pos
    positivity

lemma JDeriv_at_inv_a_neg (c : Channel) :
    JDeriv c (1 / c.a) = (c.p - c.q - c.p * c.a) / (c.p - c.q) ^ 2 ∧
      JDeriv c (1 / c.a) < 0 := by
  have heq : JDeriv c (1 / c.a) = (c.p - c.q - c.p * c.a) / (c.p - c.q) ^ 2 := by
    unfold JDeriv
    dsimp only
    rw [one_div_one_div, c.p_mul_R_mul_exp_neg_a, one_div, div_inv_eq_mul]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hd := c.d_lt_p_mul_a
  unfold Channel.d at hd
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos c.d_pos)

/-- `J` is strictly decreasing on `(1 / (2a), 1 / a]` (used in Theorem 24 / `thm:sharp`). -/
theorem J_strictAntiOn (c : Channel) :
    StrictAntiOn (J c) (Set.Ioc (1 / (2 * c.a)) (1 / c.a)) := by
  have hJD_mono : StrictMonoOn (JDeriv c) (Set.Ioc (1 / (2 * c.a)) (1 / c.a)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc (1 / (2 * c.a)) (1 / c.a))
    · intro χ hχ
      exact (J_second_deriv_eq c hχ.1).1.continuousAt.continuousWithinAt
    · intro χ hχ
      rw [interior_Ioc] at hχ
      rw [(J_second_deriv_eq c hχ.1).1.deriv]
      exact (J_second_deriv_eq c hχ.1).2
  apply strictAntiOn_of_deriv_neg (convex_Ioc (1 / (2 * c.a)) (1 / c.a))
  · intro χ hχ
    exact (hasDerivAt_J c hχ.1).continuousAt.continuousWithinAt
  · intro χ hχ
    rw [interior_Ioc] at hχ
    rw [(hasDerivAt_J c hχ.1).deriv]
    have hlt : JDeriv c χ < JDeriv c (1 / c.a) :=
      hJD_mono ⟨hχ.1, hχ.2.le⟩ ⟨by
        rw [div_lt_div_iff₀ (by linarith [c.a_pos]) c.a_pos]
        linarith [c.a_pos], le_rfl⟩ hχ.2
    exact lt_trans hlt (JDeriv_at_inv_a_neg c).2

end RareSwitchingTracking

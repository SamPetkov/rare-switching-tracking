import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import RareSwitchingTracking.Parameters

/-!
# Posterior-covering converse (Section 2)

Formalizes:
- the exact BSC call-function gain identity (`bsc_call_gain_eq`),
- the explicit `C¹` antiderivative of the BSC kernel `k`,
- finite-state stationary recursive controllers (`StationaryDevice`),
- the two posterior covers, their area budget, and gap bounds,
- Lemma 4 (`lem:cover`, `posterior_covering_inequality`),
- Corollary 5 (`cor:quad`, `quadratic_covering_inequality`),
- the raw point-certificate gap inequality feeding Lemma 15 (`lem:point`).
-/

namespace RareSwitchingTracking

/-- Log-odds map `logit v = log (v / (1 - v))`. -/
noncomputable def logit (v : ℝ) : ℝ := Real.log (v / (1 - v))

/-- Logistic inverse `sigmoid x = (1 + e^{-x})⁻¹`. -/
noncomputable def sigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

lemma sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  unfold sigmoid
  exact inv_pos.mpr (by linarith [Real.exp_pos (-x)])

lemma sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  unfold sigmoid
  have h1 : 1 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  exact inv_lt_one_of_one_lt₀ h1

lemma sigmoid_mono {x y : ℝ} (hxy : x ≤ y) : sigmoid x ≤ sigmoid y := by
  unfold sigmoid
  have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 < 1 + Real.exp (-y) := by linarith [Real.exp_pos (-y)]
  exact inv_anti₀ hpos (by linarith)

lemma logit_sigmoid (x : ℝ) : logit (sigmoid x) = x := by
  unfold logit sigmoid
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 1 + Real.exp (-x) ≠ 0 := by linarith
  have h1 : (1 + Real.exp (-x))⁻¹ / (1 - (1 + Real.exp (-x))⁻¹) = Real.exp x := by
    have heq : 1 - (1 + Real.exp (-x))⁻¹ = Real.exp (-x) / (1 + Real.exp (-x)) := by
      field_simp <;> ring
    rw [heq, inv_eq_one_div, div_div_div_cancel_right₀ hden, one_div, ← Real.exp_neg, neg_neg]
  rw [h1, Real.log_exp]

lemma exp_logit_sub_logit {v t : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    Real.exp (logit v - logit t) = v * (1 - t) / (t * (1 - v)) := by
  unfold logit
  have hv' : 0 < 1 - v := by linarith
  have ht' : 0 < 1 - t := by linarith
  rw [Real.exp_sub, Real.exp_log (div_pos hv0 hv'), Real.exp_log (div_pos ht0 ht')]
  field_simp <;> ring

/-- The BSC call-gain kernel `k(s)` from Section 2. -/
noncomputable def bscKernel (c : Channel) (s : ℝ) : ℝ :=
  if s < -c.a then 0
  else if s ≤ 0 then c.p - c.q * Real.exp (-s)
  else if s ≤ c.a then c.p * Real.exp (-s) - c.q
  else 0

lemma bscKernel_nonneg (c : Channel) (s : ℝ) : 0 ≤ bscKernel c s := by
  unfold bscKernel
  split_ifs with h1 h2 h3
  · exact le_rfl
  · have hle : -s ≤ c.a := by linarith
    have hexp : Real.exp (-s) ≤ c.R := by
      calc Real.exp (-s) ≤ Real.exp c.a := Real.exp_le_exp.mpr hle
        _ = c.R := c.exp_a
    have hq := mul_le_mul_of_nonneg_left hexp c.q_pos.le
    have hqr : c.q * c.R = c.p := by
      unfold Channel.R
      exact mul_div_cancel₀ c.p c.q_pos.ne'
    linarith
  · have hle : -c.a ≤ -s := by linarith
    have hexp : c.q / c.p ≤ Real.exp (-s) := by
      calc c.q / c.p = Real.exp (-c.a) := c.exp_neg_a.symm
        _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr hle
    have hp := mul_le_mul_of_nonneg_left hexp c.p_pos.le
    have hpq : c.p * (c.q / c.p) = c.q := mul_div_cancel₀ c.q c.p_pos.ne'
    linarith
  · exact le_rfl

lemma bscKernel_eq_zero_of_le_neg_a (c : Channel) {s : ℝ} (hs : s ≤ -c.a) :
    bscKernel c s = 0 := by
  unfold bscKernel
  by_cases hlt : s < -c.a
  · simp [hlt]
  · have heq : s = -c.a := by linarith
    subst heq
    have hneg : -c.a ≤ 0 := by linarith [c.a_pos]
    simp only [lt_irrefl, ↓reduceIte, hneg, neg_neg, c.exp_a, Channel.R]
    field_simp [c.q_pos.ne'] <;> ring

lemma bscKernel_eq_zero_of_ge_a (c : Channel) {s : ℝ} (hs : c.a ≤ s) :
    bscKernel c s = 0 := by
  unfold bscKernel
  have h1 : ¬ (s < -c.a) := by linarith [c.a_pos]
  have h2 : ¬ (s ≤ 0) := by linarith [c.a_pos]
  simp only [h1, h2, ↓reduceIte]
  by_cases hle : s ≤ c.a
  · have heq : s = c.a := le_antisymm hle hs
    subst heq
    simp only [le_refl, ↓reduceIte, c.exp_neg_a]
    field_simp [c.p_pos.ne'] <;> ring
  · simp [hle]

lemma bscKernel_eq_of_Icc_neg (c : Channel) {s : ℝ} (h1 : -c.a ≤ s) (h2 : s ≤ 0) :
    bscKernel c s = c.p - c.q * Real.exp (-s) := by
  unfold bscKernel
  have hlt : ¬ (s < -c.a) := not_lt.mpr h1
  simp [hlt, h2]

lemma bscKernel_eq_of_Icc_pos (c : Channel) {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ c.a) :
    bscKernel c s = c.p * Real.exp (-s) - c.q := by
  unfold bscKernel
  have hlt : ¬ (s < -c.a) := by linarith [c.a_pos]
  by_cases hz : s = 0
  · subst hz
    simp [hlt]
  · have hpos : ¬ (s ≤ 0) := by
      intro hle
      exact hz (le_antisymm hle h1)
    simp [hlt, hpos, h2]

/-- Key algebraic monotonicity replacing the gap ODE in Lemma 4 (`lem:cover`):
for any right-hand center `z ≥ x ≥ x₀`, `e^{-x} k(z - x)` is nondecreasing in `x`. -/
lemma exp_neg_mul_bscKernel_mono (c : Channel) {z x₀ x : ℝ} (hx : x₀ ≤ x) (hxz : x ≤ z) :
    Real.exp (-x₀) * bscKernel c (z - x₀) ≤ Real.exp (-x) * bscKernel c (z - x) := by
  by_cases h : z - x₀ ≤ c.a
  · have h0 : 0 ≤ z - x := by linarith
    have h1 : z - x ≤ c.a := by linarith
    have h2 : 0 ≤ z - x₀ := by linarith
    rw [bscKernel_eq_of_Icc_pos c h2 h, bscKernel_eq_of_Icc_pos c h0 h1]
    have he1 : Real.exp (-x₀) * Real.exp (-(z - x₀)) = Real.exp (-z) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he2 : Real.exp (-x) * Real.exp (-(z - x)) = Real.exp (-z) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hsub : Real.exp (-x) ≤ Real.exp (-x₀) := Real.exp_le_exp.mpr (by linarith)
    have hq : c.q * Real.exp (-x) ≤ c.q * Real.exp (-x₀) :=
      mul_le_mul_of_nonneg_left hsub c.q_pos.le
    calc Real.exp (-x₀) * (c.p * Real.exp (-(z - x₀)) - c.q)
        = c.p * (Real.exp (-x₀) * Real.exp (-(z - x₀))) - c.q * Real.exp (-x₀) := by ring
      _ = c.p * Real.exp (-z) - c.q * Real.exp (-x₀) := by rw [he1]
      _ ≤ c.p * Real.exp (-z) - c.q * Real.exp (-x) := by linarith
      _ = c.p * (Real.exp (-x) * Real.exp (-(z - x))) - c.q * Real.exp (-x) := by rw [he2]
      _ = Real.exp (-x) * (c.p * Real.exp (-(z - x)) - c.q) := by ring
  · push_neg at h
    rw [bscKernel_eq_zero_of_ge_a c h.le, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (bscKernel_nonneg c _)

/-- Exact BSC call-function gain identity (Section 2, and `checks/check_bsc_gain.py`). -/
theorem bsc_call_gain_eq (c : Channel) {v t : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    max (c.p * v - t * (c.q + c.d * v)) 0 +
      max (c.q * v - t * (c.p - c.d * v)) 0 -
      max (v - t) 0 =
    v * (1 - t) * bscKernel c (logit v - logit t) := by
  have hpq : c.p + c.q = 1 := c.p_add_q
  have hd : c.d = c.p - c.q := rfl
  have hv' : 0 < 1 - v := by linarith
  have ht' : 0 < 1 - t := by linarith
  have h1_eq : c.p * v - t * (c.q + c.d * v) = c.p * v * (1 - t) - c.q * t * (1 - v) := by
    rw [hd]
    ring
  have h2_eq : c.q * v - t * (c.p - c.d * v) = c.q * v * (1 - t) - c.p * t * (1 - v) := by
    rw [hd]
    ring
  have h3_eq : v - t = v * (1 - t) - t * (1 - v) := by ring
  set s := logit v - logit t
  have hexp_s : Real.exp s = v * (1 - t) / (t * (1 - v)) :=
    exp_logit_sub_logit hv0 hv1 ht0 ht1
  have hexp_neg_s : Real.exp (-s) = t * (1 - v) / (v * (1 - t)) := by
    rw [Real.exp_neg, hexp_s, inv_div]
  have htv_pos : 0 < t * (1 - v) := mul_pos ht0 hv'
  have hvt_pos : 0 < v * (1 - t) := mul_pos hv0 ht'
  rw [h1_eq, h2_eq, h3_eq]
  by_cases hs1 : s < -c.a
  · have hlt : Real.exp s < Real.exp (-c.a) := Real.exp_lt_exp.mpr hs1
    rw [hexp_s, c.exp_neg_a] at hlt
    have hmul : c.p * v * (1 - t) < c.q * t * (1 - v) := by
      have hdiv := (div_lt_div_iff₀ htv_pos c.p_pos).mp hlt
      linarith
    have h1 : c.p * v * (1 - t) - c.q * t * (1 - v) ≤ 0 := by linarith
    have h2 : c.q * v * (1 - t) - c.p * t * (1 - v) ≤ 0 := by
      have : c.q * v * (1 - t) < c.p * v * (1 - t) := by
        rw [mul_assoc, mul_assoc]
        exact mul_lt_mul_of_pos_right c.q_lt_p hvt_pos
      have : c.q * t * (1 - v) < c.p * t * (1 - v) := by
        rw [mul_assoc, mul_assoc]
        exact mul_lt_mul_of_pos_right c.q_lt_p htv_pos
      linarith
    have h3 : v * (1 - t) - t * (1 - v) ≤ 0 := by
      have : Real.exp s < 1 := lt_trans (Real.exp_lt_exp.mpr hs1) (by
        rw [c.exp_neg_a, div_lt_one c.p_pos]
        exact c.q_lt_p)
      rw [hexp_s, div_lt_one htv_pos] at this
      linarith
    rw [max_eq_right h1, max_eq_right h2, max_eq_right h3,
      bscKernel_eq_zero_of_le_neg_a c hs1.le]
    ring
  · push_neg at hs1
    by_cases hs2 : s ≤ 0
    · have hge : Real.exp (-c.a) ≤ Real.exp s := Real.exp_le_exp.mpr hs1
      rw [hexp_s, c.exp_neg_a] at hge
      have hmul1 : c.q * t * (1 - v) ≤ c.p * v * (1 - t) := by
        have := (div_le_div_iff₀ c.p_pos htv_pos).mp hge
        linarith
      have hle1 : Real.exp s ≤ 1 := by
        calc Real.exp s ≤ Real.exp 0 := Real.exp_le_exp.mpr hs2
          _ = 1 := Real.exp_zero
      rw [hexp_s, div_le_one htv_pos] at hle1
      have h2 : c.q * v * (1 - t) - c.p * t * (1 - v) ≤ 0 := by
        have hq : c.q * v * (1 - t) ≤ c.q * t * (1 - v) := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left hle1 c.q_pos.le
        have hqp : c.q * t * (1 - v) ≤ c.p * t * (1 - v) := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right c.q_lt_p.le htv_pos.le
        linarith
      rw [max_eq_left (by linarith), max_eq_right h2, max_eq_right (by linarith),
        bscKernel_eq_of_Icc_neg c hs1 hs2, hexp_neg_s]
      field_simp [hvt_pos.ne'] <;> ring
    · push_neg at hs2
      by_cases hs3 : s ≤ c.a
      · have hge1 : 1 ≤ Real.exp s := Real.one_le_exp hs2.le
        rw [hexp_s, one_le_div htv_pos] at hge1
        have hleR : Real.exp s ≤ c.R := by
          calc Real.exp s ≤ Real.exp c.a := Real.exp_le_exp.mpr hs3
            _ = c.R := c.exp_a
        rw [hexp_s, Channel.R] at hleR
        have hmul2 : c.q * v * (1 - t) ≤ c.p * t * (1 - v) := by
          have := (div_le_div_iff₀ htv_pos c.q_pos).mp hleR
          linarith
        have h1 : 0 ≤ c.p * v * (1 - t) - c.q * t * (1 - v) := by
          have hp : c.p * t * (1 - v) ≤ c.p * v * (1 - t) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left hge1 c.p_pos.le
          have hqp : c.q * t * (1 - v) ≤ c.p * t * (1 - v) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right c.q_lt_p.le htv_pos.le
          linarith
        rw [max_eq_left h1, max_eq_right (by linarith), max_eq_left (by linarith),
          bscKernel_eq_of_Icc_pos c hs2.le hs3, hexp_neg_s]
        have hsub : c.p * v * (1 - t) - c.q * t * (1 - v) - (v * (1 - t) - t * (1 - v)) =
            c.p * t * (1 - v) - c.q * v * (1 - t) := by
          have : c.p - 1 = -c.q := by linarith
          have : 1 - c.q = c.p := by linarith
          nlinarith
        have hrhs : v * (1 - t) * (c.p * (t * (1 - v) / (v * (1 - t))) - c.q) =
            c.p * t * (1 - v) - c.q * v * (1 - t) := by
          field_simp [hvt_pos.ne'] <;> ring
        linarith
      · push_neg at hs3
        have hgtR : c.R < Real.exp s := by
          calc c.R = Real.exp c.a := c.exp_a.symm
            _ < Real.exp s := Real.exp_lt_exp.mpr hs3
        rw [hexp_s, Channel.R] at hgtR
        have hmul2 : c.p * t * (1 - v) < c.q * v * (1 - t) := by
          have := (div_lt_div_iff₀ c.q_pos htv_pos).mp hgtR
          linarith
        have hge1 : 1 ≤ Real.exp s := Real.one_le_exp hs2.le
        rw [hexp_s, one_le_div htv_pos] at hge1
        have h1 : 0 ≤ c.p * v * (1 - t) - c.q * t * (1 - v) := by
          have hp : c.p * t * (1 - v) ≤ c.p * v * (1 - t) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left hge1 c.p_pos.le
          have hqp : c.q * t * (1 - v) ≤ c.p * t * (1 - v) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right c.q_lt_p.le htv_pos.le
          linarith
        rw [max_eq_left h1, max_eq_left (by linarith), max_eq_left (by linarith),
          bscKernel_eq_zero_of_ge_a c hs3.le, mul_zero]
        nlinarith

/-- Explicit continuous antiderivative `K(s) = ∫_{-∞}^s k(u) du` of `bscKernel c`. -/
noncomputable def bscKernelAntideriv (c : Channel) (s : ℝ) : ℝ :=
  if s ≤ -c.a then 0
  else if s ≤ 0 then c.p * (s + c.a) + c.q * Real.exp (-s) - c.p
  else if s ≤ c.a then c.p * c.a + c.q - c.p * Real.exp (-s) - c.q * s
  else c.D

lemma bscKernelAntideriv_continuous (c : Channel) : Continuous (bscKernelAntideriv c) := by
  unfold bscKernelAntideriv
  have hpiece2 : Continuous (fun s : ℝ => c.p * (s + c.a) + c.q * Real.exp (-s) - c.p) := by
    have h1 : Continuous (fun s : ℝ => c.p * (s + c.a)) :=
      continuous_const.mul (continuous_id.add continuous_const)
    have h2 : Continuous (fun s : ℝ => c.q * Real.exp (-s)) :=
      continuous_const.mul (Real.continuous_exp.comp continuous_neg)
    exact (h1.add h2).sub continuous_const
  have hpiece3 : Continuous (fun s : ℝ => c.p * c.a + c.q - c.p * Real.exp (-s) - c.q * s) := by
    have h1 : Continuous (fun s : ℝ => c.p * Real.exp (-s)) :=
      continuous_const.mul (Real.continuous_exp.comp continuous_neg)
    have h2 : Continuous (fun s : ℝ => c.q * s) := continuous_const.mul continuous_id
    exact (continuous_const.sub h1).sub h2
  have h34 : ContinuousOn (fun s : ℝ =>
      if s ≤ c.a then c.p * c.a + c.q - c.p * Real.exp (-s) - c.q * s else c.D) Set.univ := by
    apply continuousOn_if_le_const hpiece3.continuousOn continuous_const.continuousOn
    rw [c.exp_neg_a]
    unfold Channel.D Channel.d
    field_simp [c.p_pos.ne'] <;> ring
  have h234 : ContinuousOn (fun s : ℝ =>
      if s ≤ 0 then c.p * (s + c.a) + c.q * Real.exp (-s) - c.p
      else if s ≤ c.a then c.p * c.a + c.q - c.p * Real.exp (-s) - c.q * s else c.D) Set.univ := by
    apply continuousOn_if_le_const hpiece2.continuousOn h34
    simp [c.a_pos.le]
  apply continuousOn_univ.mp
  apply continuousOn_if_le_const continuous_const.continuousOn h234
  have hneg : -c.a ≤ 0 := by linarith [c.a_pos]
  simp only [hneg, ↓reduceIte, neg_neg, c.exp_a, Channel.R]
  field_simp [c.q_pos.ne'] <;> ring

lemma bscKernelAntideriv_bounds (c : Channel) (s : ℝ) :
    0 ≤ bscKernelAntideriv c s ∧ bscKernelAntideriv c s ≤ c.D := by
  let f2 : ℝ → ℝ := fun u => c.p * (u + c.a) + c.q * Real.exp (-u) - c.p
  let f3 : ℝ → ℝ := fun u => c.p * c.a + c.q - c.p * Real.exp (-u) - c.q * u
  have hf2_deriv : ∀ u : ℝ, HasDerivAt f2 (c.p - c.q * Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => c.p * (x + c.a)) c.p u := by
      have h : HasDerivAt (fun x : ℝ => c.p * (x + c.a)) (c.p * (1 + 0)) u :=
        ((hasDerivAt_id u).add (hasDerivAt_const u c.a)).const_mul c.p
      convert h using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => c.q * Real.exp (-x)) (-c.q * Real.exp (-u)) u := by
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * -1) u := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      have h : HasDerivAt (fun x : ℝ => c.q * Real.exp (-x)) (c.q * (Real.exp (-u) * -1)) u :=
        hexp.const_mul c.q
      convert h using 1
      ring
    have h3 : HasDerivAt f2 (c.p + -c.q * Real.exp (-u) - 0) u :=
      (h1.add h2).sub (hasDerivAt_const u c.p)
    convert h3 using 1
    ring
  have hf3_deriv : ∀ u : ℝ, HasDerivAt f3 (c.p * Real.exp (-u) - c.q) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => c.p * Real.exp (-x)) (-c.p * Real.exp (-u)) u := by
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * -1) u := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      have h : HasDerivAt (fun x : ℝ => c.p * Real.exp (-x)) (c.p * (Real.exp (-u) * -1)) u :=
        hexp.const_mul c.p
      convert h using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => c.q * x) c.q u := by
      have h : HasDerivAt (fun x : ℝ => c.q * x) (c.q * 1) u := (hasDerivAt_id u).const_mul c.q
      convert h using 1
      ring
    have h3 : HasDerivAt f3 (0 - -c.p * Real.exp (-u) - c.q) u :=
      ((hasDerivAt_const u (c.p * c.a + c.q)).sub h1).sub h2
    convert h3 using 1
    ring
  have hf2_mono : MonotoneOn f2 (Set.Icc (-c.a) 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-c.a) 0)
    · exact (continuous_iff_continuousAt.mpr fun u => (hf2_deriv u).continuousAt).continuousOn
    · exact fun u _ => (hf2_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hf2_deriv u).deriv]
      have := bscKernel_nonneg c u
      rwa [bscKernel_eq_of_Icc_neg c hu.1.le hu.2.le] at this
  have hf3_mono : MonotoneOn f3 (Set.Icc 0 c.a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c.a)
    · exact (continuous_iff_continuousAt.mpr fun u => (hf3_deriv u).continuousAt).continuousOn
    · exact fun u _ => (hf3_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hf3_deriv u).deriv]
      have := bscKernel_nonneg c u
      rwa [bscKernel_eq_of_Icc_pos c hu.1.le hu.2.le] at this
  have hf2_left : f2 (-c.a) = 0 := by
    dsimp only [f2]
    rw [neg_neg, c.exp_a, Channel.R]
    field_simp [c.q_pos.ne'] <;> ring
  have hf2_zero : f2 0 = f3 0 := by
    dsimp only [f2, f3]
    simp
  have hf3_right : f3 c.a = c.D := by
    dsimp only [f3]
    rw [c.exp_neg_a]
    unfold Channel.D Channel.d
    field_simp [c.p_pos.ne'] <;> ring
  have hmid_lo : 0 ≤ f2 0 := by
    calc (0 : ℝ) = f2 (-c.a) := hf2_left.symm
      _ ≤ f2 0 :=
        hf2_mono ⟨le_rfl, by linarith [c.a_pos]⟩ ⟨by linarith [c.a_pos], le_rfl⟩ (by linarith [c.a_pos])
  have hmid_hi : f3 0 ≤ c.D := by
    rw [← hf3_right]
    exact hf3_mono ⟨le_rfl, c.a_pos.le⟩ ⟨c.a_pos.le, le_rfl⟩ c.a_pos.le
  unfold bscKernelAntideriv
  split_ifs with h1 h2 h3
  · exact ⟨le_rfl, c.D_pos.le⟩
  · push_neg at h1
    have hlo : f2 (-c.a) ≤ f2 s :=
      hf2_mono ⟨le_rfl, by linarith [c.a_pos]⟩ ⟨h1.le, h2⟩ h1.le
    have hhi : f2 s ≤ f2 0 :=
      hf2_mono ⟨h1.le, h2⟩ ⟨by linarith [c.a_pos], le_rfl⟩ h2
    exact ⟨by linarith, by linarith⟩
  · push_neg at h1 h2
    have hlo : f3 0 ≤ f3 s :=
      hf3_mono ⟨le_rfl, c.a_pos.le⟩ ⟨h2.le, h3⟩ h2.le
    have hhi : f3 s ≤ f3 c.a :=
      hf3_mono ⟨h2.le, h3⟩ ⟨c.a_pos.le, le_rfl⟩ h3
    exact ⟨by linarith, by linarith⟩
  · exact ⟨c.D_pos.le, le_rfl⟩

/-- Exact total area of `bscKernel`: `K(a) - K(-a) = D`. -/
theorem bscKernel_total_area (c : Channel) :
    bscKernelAntideriv c c.a - bscKernelAntideriv c (-c.a) = c.D := by
  have h1 : bscKernelAntideriv c (-c.a) = 0 := by
    unfold bscKernelAntideriv
    simp
  have h2 : bscKernelAntideriv c c.a = c.D := by
    unfold bscKernelAntideriv
    have hna : ¬ (c.a ≤ -c.a) := by linarith [c.a_pos]
    have hnz : ¬ (c.a ≤ 0) := by linarith [c.a_pos]
    simp only [hna, hnz, le_refl, ↓reduceIte, c.exp_neg_a]
    unfold Channel.D Channel.d
    field_simp [c.p_pos.ne'] <;> ring
  linarith

/-- Derivative of `x ↦ -K(z - x)` on any open interval avoiding `{z - a, z, z + a}`. -/
lemma hasDerivAt_neg_bscKernelAntideriv_of_no_break (c : Channel) (z t₁ t₂ x : ℝ)
    (hx : x ∈ Set.Ioo t₁ t₂)
    (hb1 : ¬ (t₁ < z - c.a ∧ z - c.a < t₂))
    (hb2 : ¬ (t₁ < z ∧ z < t₂))
    (hb3 : ¬ (t₁ < z + c.a ∧ z + c.a < t₂)) :
    HasDerivAt (fun u : ℝ => -bscKernelAntideriv c (z - u)) (bscKernel c (z - x)) x := by
  have hmem : Set.Ioo t₁ t₂ ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
  by_cases hc1 : t₂ ≤ z - c.a
  · have hev : (fun u : ℝ => -bscKernelAntideriv c (z - u)) =ᶠ[nhds x] (fun _ => -c.D) := by
      filter_upwards [hmem] with u hu
      have hgt : c.a < z - u := by linarith [hu.2]
      unfold bscKernelAntideriv
      have h1 : ¬ (z - u ≤ -c.a) := by linarith [c.a_pos]
      have h2 : ¬ (z - u ≤ 0) := by linarith [c.a_pos]
      have h3 : ¬ (z - u ≤ c.a) := by linarith
      simp [h1, h2, h3]
    have hder : HasDerivAt (fun _ : ℝ => -c.D) 0 x := hasDerivAt_const x (-c.D)
    rw [bscKernel_eq_zero_of_ge_a c (by linarith [hx.2])]
    exact hder.congr_of_eventuallyEq hev
  · push_neg at hc1
    have hge1 : z - c.a ≤ t₁ := by
      by_contra hlt
      push_neg at hlt
      exact hb1 ⟨hlt, hc1⟩
    by_cases hc2 : t₂ ≤ z
    · let g : ℝ → ℝ := fun u => -(c.p * c.a + c.q - c.p * Real.exp (-(z - u)) - c.q * (z - u))
      have hev : (fun u : ℝ => -bscKernelAntideriv c (z - u)) =ᶠ[nhds x] g := by
        filter_upwards [hmem] with u hu
        have hpos : 0 < z - u := by linarith [hu.2]
        have hle : z - u ≤ c.a := by linarith [hu.1]
        unfold bscKernelAntideriv
        have h1 : ¬ (z - u ≤ -c.a) := by linarith [c.a_pos]
        have h2 : ¬ (z - u ≤ 0) := by linarith
        simp [g, h1, h2, hle]
      have hder : HasDerivAt g (c.p * Real.exp (-(z - x)) - c.q) x := by
        have hlin : HasDerivAt (fun u : ℝ => -(z - u)) 1 x := by
          have h : HasDerivAt (fun u : ℝ => -(z - u)) (-(0 - 1)) x :=
            ((hasDerivAt_const x z).sub (hasDerivAt_id x)).neg
          convert h using 1
          ring
        have hexp : HasDerivAt (fun u : ℝ => c.p * Real.exp (-(z - u)))
            (c.p * Real.exp (-(z - x))) x := by
          have he : HasDerivAt (fun u : ℝ => Real.exp (-(z - u))) (Real.exp (-(z - x)) * 1) x := by
            simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-(z - x))).comp x hlin
          have h : HasDerivAt (fun u : ℝ => c.p * Real.exp (-(z - u)))
              (c.p * (Real.exp (-(z - x)) * 1)) x := he.const_mul c.p
          convert h using 1
          ring
        have hq : HasDerivAt (fun u : ℝ => c.q * (z - u)) (-c.q) x := by
          have h : HasDerivAt (fun u : ℝ => c.q * (z - u)) (c.q * (0 - 1)) x :=
            ((hasDerivAt_const x z).sub (hasDerivAt_id x)).const_mul c.q
          convert h using 1
          ring
        have htot : HasDerivAt g (-((0 - c.p * Real.exp (-(z - x))) - (-c.q))) x :=
          (((hasDerivAt_const x (c.p * c.a + c.q)).sub hexp).sub hq).neg
        convert htot using 1
        ring
      rw [bscKernel_eq_of_Icc_pos c (by linarith [hx.2]) (by linarith [hx.1])]
      exact hder.congr_of_eventuallyEq hev
    · push_neg at hc2
      have hge2 : z ≤ t₁ := by
        by_contra hlt
        push_neg at hlt
        exact hb2 ⟨hlt, hc2⟩
      by_cases hc3 : t₂ ≤ z + c.a
      · let g : ℝ → ℝ := fun u => -(c.p * (z - u + c.a) + c.q * Real.exp (-(z - u)) - c.p)
        have hev : (fun u : ℝ => -bscKernelAntideriv c (z - u)) =ᶠ[nhds x] g := by
          filter_upwards [hmem] with u hu
          have h1 : ¬ (z - u ≤ -c.a) := by linarith [hu.2]
          have h2 : z - u ≤ 0 := by linarith [hu.1]
          unfold bscKernelAntideriv
          simp [g, h1, h2]
        have hder : HasDerivAt g (c.p - c.q * Real.exp (-(z - x))) x := by
          have hlin1 : HasDerivAt (fun u : ℝ => c.p * (z - u + c.a)) (-c.p) x := by
            have h : HasDerivAt (fun u : ℝ => c.p * (z - u + c.a)) (c.p * (0 - 1 + 0)) x :=
              (((hasDerivAt_const x z).sub (hasDerivAt_id x)).add (hasDerivAt_const x c.a)).const_mul c.p
            convert h using 1
            ring
          have hlin2 : HasDerivAt (fun u : ℝ => -(z - u)) 1 x := by
            have h : HasDerivAt (fun u : ℝ => -(z - u)) (-(0 - 1)) x :=
              ((hasDerivAt_const x z).sub (hasDerivAt_id x)).neg
            convert h using 1
            ring
          have hexp : HasDerivAt (fun u : ℝ => c.q * Real.exp (-(z - u)))
              (c.q * Real.exp (-(z - x))) x := by
            have he : HasDerivAt (fun u : ℝ => Real.exp (-(z - u))) (Real.exp (-(z - x)) * 1) x := by
              simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-(z - x))).comp x hlin2
            have h : HasDerivAt (fun u : ℝ => c.q * Real.exp (-(z - u)))
                (c.q * (Real.exp (-(z - x)) * 1)) x := he.const_mul c.q
            convert h using 1
            ring
          have htot : HasDerivAt g (-((-c.p + c.q * Real.exp (-(z - x))) - 0)) x :=
            ((hlin1.add hexp).sub (hasDerivAt_const x c.p)).neg
          convert htot using 1
          ring
        rw [bscKernel_eq_of_Icc_neg c (by linarith [hx.2]) (by linarith [hx.1])]
        exact hder.congr_of_eventuallyEq hev
      · push_neg at hc3
        have hge3 : z + c.a ≤ t₁ := by
          by_contra hlt
          push_neg at hlt
          exact hb3 ⟨hlt, hc3⟩
        have hev : (fun u : ℝ => -bscKernelAntideriv c (z - u)) =ᶠ[nhds x] (fun _ => 0) := by
          filter_upwards [hmem] with u hu
          have hle : z - u ≤ -c.a := by linarith [hu.1]
          unfold bscKernelAntideriv
          simp [hle]
        have hder : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
        rw [bscKernel_eq_zero_of_le_neg_a c (by linarith [hx.1])]
        exact hder.congr_of_eventuallyEq hev

/-- Elementary sorted partition of `[A, B]` avoiding all points of a finite set `S`. -/
lemma exists_sorted_partition (S : Finset ℝ) {A B : ℝ} (hAB : A < B) :
    ∃ (g : ℕ) (pt : ℕ → ℝ),
      1 ≤ g ∧
      g ≤ (S.filter fun z => A < z ∧ z < B).card + 1 ∧
      pt 0 = A ∧
      pt g = B ∧
      (∀ k < g, pt k < pt (k + 1)) ∧
      (∀ k < g, ∀ z ∈ S, ¬ (pt k < z ∧ z < pt (k + 1))) := by
  have haux : ∀ n : ℕ, ∀ A B : ℝ, A < B →
      (S.filter fun z => A < z ∧ z < B).card ≤ n →
      ∃ (g : ℕ) (pt : ℕ → ℝ),
        1 ≤ g ∧
        g ≤ (S.filter fun z => A < z ∧ z < B).card + 1 ∧
        pt 0 = A ∧
        pt g = B ∧
        (∀ k < g, pt k < pt (k + 1)) ∧
        (∀ k < g, ∀ z ∈ S, ¬ (pt k < z ∧ z < pt (k + 1))) := by
    intro n
    induction n with
    | zero =>
      intro A B hAB hcard
      have hemp : S.filter (fun z => A < z ∧ z < B) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine ⟨1, fun k => if k = 0 then A else B, le_rfl, by omega, rfl, by simp, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simpa using hAB
      · intro k hk z hz hbt
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hbt
        have hmem : z ∈ S.filter (fun z => A < z ∧ z < B) :=
          Finset.mem_filter.mpr ⟨hz, hbt⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty z hmem
    | succ n ih =>
      intro A B hAB hcard
      let I := S.filter (fun z => A < z ∧ z < B)
      by_cases hI : I.Nonempty
      · obtain ⟨x0, hx0_mem, hx0_min⟩ := Finset.exists_min_image I id hI
        have hx0_filt := Finset.mem_filter.mp hx0_mem
        have hx0A : A < x0 := hx0_filt.2.1
        have hx0B : x0 < B := hx0_filt.2.2
        have hsub : S.filter (fun z => x0 < z ∧ z < B) ⊆ I.erase x0 := by
          intro z hz
          have hzf := Finset.mem_filter.mp hz
          exact Finset.mem_erase.mpr ⟨ne_of_gt hzf.2.1,
            Finset.mem_filter.mpr ⟨hzf.1, lt_trans hx0A hzf.2.1, hzf.2.2⟩⟩
        have hcard_lt : (S.filter fun z => x0 < z ∧ z < B).card ≤ I.card - 1 := by
          have hc1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hx0_mem] at hc1
          exact hc1
        dsimp only [I] at hcard_lt
        have hcard_n : (S.filter fun z => x0 < z ∧ z < B).card ≤ n := by omega
        obtain ⟨g', pt', hg'1, hg'card, hpt'0, hpt'g, hinc', hfree'⟩ :=
          ih x0 B hx0B hcard_n
        let pt : ℕ → ℝ := fun k => match k with | 0 => A | k + 1 => pt' k
        refine ⟨g' + 1, pt, by omega, ?_, rfl, hpt'g, ?_, ?_⟩
        · have hIpos : 1 ≤ (S.filter fun z => A < z ∧ z < B).card := Finset.card_pos.mpr hI
          omega
        · intro k hk
          cases k with
          | zero =>
            dsimp only [pt]
            rw [hpt'0]
            exact hx0A
          | succ k =>
            exact hinc' k (by omega)
        · intro k hk z hz hbt
          cases k with
          | zero =>
            dsimp only [pt] at hbt
            rw [hpt'0] at hbt
            have hzI : z ∈ I := Finset.mem_filter.mpr ⟨hz, hbt.1, lt_trans hbt.2 hx0B⟩
            have hle : x0 ≤ z := hx0_min z hzI
            linarith [hbt.2]
          | succ k =>
            exact hfree' k (by omega) z hz hbt
      · rw [Finset.not_nonempty_iff_eq_empty] at hI
        refine ⟨1, fun k => if k = 0 then A else B, le_rfl, by omega, rfl, by simp, ?_, ?_⟩
        · intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          simpa using hAB
        · intro k hk z hz hbt
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hbt
          have hmem : z ∈ I := Finset.mem_filter.mpr ⟨hz, hbt⟩
          rw [hI] at hmem
          exact Finset.notMem_empty z hmem
  exact haux _ A B hAB le_rfl

lemma sorted_partition_le {g : ℕ} {pt : ℕ → ℝ} (hinc : ∀ k < g, pt k < pt (k + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ g) : pt i ≤ pt j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h
      exact le_rfl
    · have hij' : i ≤ j := by omega
      exact le_trans (ih hij' (by omega)) (hinc j (by omega)).le

/-- Integral lower bound via the explicit antiderivative on any subinterval `[u, v]`
where a positive kernel sum `F` dominates a smooth function `φ'`. -/
lemma cover_antideriv_subinterval_ge {ι : Type*} (c : Channel) (s : Finset ι)
    (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (u v : ℝ) (huv : u < v) (φ φ' : ℝ → ℝ)
    (hφ : ∀ x : ℝ, HasDerivAt φ (φ' x) x)
    (hdom : ∀ x ∈ Set.Ioo u v, φ' x ≤ ∑ i ∈ s, w i * bscKernel c (z i - x)) :
    φ v - φ u ≤ (∑ i ∈ s, w i * (-bscKernelAntideriv c (z i - v))) -
      (∑ i ∈ s, w i * (-bscKernelAntideriv c (z i - u))) := by
  let F : ℝ → ℝ := fun x => ∑ i ∈ s, w i * bscKernel c (z i - x)
  let ℱ : ℝ → ℝ := fun x => ∑ i ∈ s, w i * (-bscKernelAntideriv c (z i - x))
  let Bset : Finset ℝ := s.biUnion fun i => {z i - c.a, z i, z i + c.a}
  obtain ⟨m, pt, hm1, _, hpt0, hptm, hinc, hfree⟩ := exists_sorted_partition Bset huv
  have hℱ_cont : Continuous ℱ := by
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul
      ((bscKernelAntideriv_continuous c).comp (continuous_const.sub continuous_id)).neg
  have hstep : ∀ k < m, φ (pt (k + 1)) - φ (pt k) ≤ ℱ (pt (k + 1)) - ℱ (pt k) := by
    intro k hk
    have hlt : pt k < pt (k + 1) := hinc k hk
    have hlo : u ≤ pt k := by
      rw [← hpt0]
      exact sorted_partition_le hinc (Nat.zero_le k) (by omega)
    have hhi : pt (k + 1) ≤ v := by
      rw [← hptm]
      exact sorted_partition_le hinc (by omega) le_rfl
    have hderiv_sub : ∀ x ∈ Set.Ioo (pt k) (pt (k + 1)),
        HasDerivAt (fun t => ℱ t - φ t) (F x - φ' x) x := by
      intro x hx
      have hℱd : HasDerivAt ℱ (F x) x := by
        have hterm : ∀ i ∈ s, HasDerivAt (fun t => w i * (-bscKernelAntideriv c (z i - t)))
            (w i * bscKernel c (z i - x)) x := by
          intro i hi
          have hb1 : ¬ (pt k < z i - c.a ∧ z i - c.a < pt (k + 1)) :=
            hfree k hk (z i - c.a) (Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩)
          have hb2 : ¬ (pt k < z i ∧ z i < pt (k + 1)) :=
            hfree k hk (z i) (Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩)
          have hb3 : ¬ (pt k < z i + c.a ∧ z i + c.a < pt (k + 1)) :=
            hfree k hk (z i + c.a) (Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩)
          exact (hasDerivAt_neg_bscKernelAntideriv_of_no_break c (z i) (pt k) (pt (k + 1)) x
            hx hb1 hb2 hb3).const_mul (w i)
        exact HasDerivAt.fun_sum hterm
      exact hℱd.sub (hφ x)
    have hmono : MonotoneOn (fun t => ℱ t - φ t) (Set.Icc (pt k) (pt (k + 1))) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (pt k) (pt (k + 1)))
      · exact (hℱ_cont.sub (continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt)).continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv_sub x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv_sub x hx).deriv]
        have hxuv : x ∈ Set.Ioo u v := ⟨lt_of_le_of_lt hlo hx.1, lt_of_lt_of_le hx.2 hhi⟩
        linarith [hdom x hxuv]
    have hge := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    linarith
  have hsum_le : ∑ k ∈ Finset.range m, (φ (pt (k + 1)) - φ (pt k)) ≤
      ∑ k ∈ Finset.range m, (ℱ (pt (k + 1)) - ℱ (pt k)) :=
    Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
  rw [Finset.sum_range_sub (fun k => φ (pt k)) m, Finset.sum_range_sub (fun k => ℱ (pt k)) m,
    hpt0, hptm] at hsum_le
  exact hsum_le

/-- Single-cover area lower bound (Lemma 4 / `lem:cover` gap penalty). -/
lemma single_cover_psi_lower {ι : Type*} (c : Channel) (s : Finset ι)
    (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {A B c₀ : ℝ} (hAB : A < B) (hc₀ : 0 < c₀)
    (hcover : ∀ x ∈ Set.Icc A B, c₀ ≤ ∑ i ∈ s, w i * bscKernel c (z i - x)) :
    ∃ (g : ℕ) (pt : ℕ → ℝ),
      1 ≤ g ∧ g ≤ s.card + 1 ∧ pt 0 = A ∧ pt g = B ∧
      (∀ k < g, pt k < pt (k + 1)) ∧
      (∀ k < g, ∀ i ∈ s, ¬ (pt k < z i ∧ z i < pt (k + 1))) ∧
      c₀ * (B - A) + c₀ * ∑ k ∈ Finset.range g, psi (max (pt (k + 1) - pt k - c.a) 0) ≤
        c.D * ∑ i ∈ s, w i := by
  let S : Finset ℝ := s.image z
  obtain ⟨g, pt, hg1, hgcard, hpt0, hptg, hinc, hfree⟩ := exists_sorted_partition S hAB
  have hg_le : g ≤ s.card + 1 := by
    have h1 : (S.filter fun x => A < x ∧ x < B).card ≤ S.card := Finset.card_filter_le _ _
    have h2 : S.card ≤ s.card := Finset.card_image_le
    omega
  let ℱ : ℝ → ℝ := fun x => ∑ i ∈ s, w i * (-bscKernelAntideriv c (z i - x))
  have hℱ_tot : ℱ B - ℱ A ≤ c.D * ∑ i ∈ s, w i := by
    have hsub : ℱ B - ℱ A =
        ∑ i ∈ s, w i * (bscKernelAntideriv c (z i - A) - bscKernelAntideriv c (z i - B)) := by
      dsimp only [ℱ]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsub, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hA := bscKernelAntideriv_bounds c (z i - A)
    have hB := bscKernelAntideriv_bounds c (z i - B)
    have hdiff : bscKernelAntideriv c (z i - A) - bscKernelAntideriv c (z i - B) ≤ c.D := by
      linarith [hA.2, hB.1]
    have := mul_le_mul_of_nonneg_left hdiff (hw i hi)
    linarith
  have hgap : ∀ k < g,
      c₀ * (pt (k + 1) - pt k) + c₀ * psi (max (pt (k + 1) - pt k - c.a) 0) ≤
        ℱ (pt (k + 1)) - ℱ (pt k) := by
    intro k hk
    have hlt : pt k < pt (k + 1) := hinc k hk
    have hlo : A ≤ pt k := by
      rw [← hpt0]
      exact sorted_partition_le hinc (Nat.zero_le k) (by omega)
    have hhi : pt (k + 1) ≤ B := by
      rw [← hptg]
      exact sorted_partition_le hinc (by omega) le_rfl
    have hlin_bound : ∀ u v : ℝ, pt k ≤ u → u < v → v ≤ pt (k + 1) →
        c₀ * (v - u) ≤ ℱ v - ℱ u := by
      intro u v hu huv hv
      have h := cover_antideriv_subinterval_ge c s w z hw u v huv
        (fun t => c₀ * t) (fun _ => c₀)
        (fun t => by
          have h : HasDerivAt (fun u : ℝ => c₀ * u) (c₀ * 1) t := (hasDerivAt_id t).const_mul c₀
          convert h using 1
          ring)
        (fun x hx => hcover x ⟨le_trans hlo (le_trans hu hx.1.le),
          le_trans hx.2.le (le_trans hv hhi)⟩)
      dsimp only [ℱ]
      linarith
    by_cases hwide : pt (k + 1) - pt k ≤ c.a
    · rw [max_eq_right (by linarith), psi_zero, mul_zero, add_zero]
      exact hlin_bound (pt k) (pt (k + 1)) le_rfl hlt le_rfl
    · push_neg at hwide
      rw [max_eq_left (by linarith)]
      let x0 := pt k + c.a
      have hx0_gt : pt k < x0 := by linarith [c.a_pos]
      have hx0_lt : x0 < pt (k + 1) := by linarith
      have hpart1 : c₀ * c.a ≤ ℱ x0 - ℱ (pt k) := by
        have := hlin_bound (pt k) x0 le_rfl hx0_gt hx0_lt.le
        have hx0_sub : x0 - pt k = c.a := by dsimp only [x0]; ring
        rwa [hx0_sub] at this
      have hexp_dom : ∀ x ∈ Set.Ioo x0 (pt (k + 1)),
          c₀ * Real.exp (x - x0) ≤ ∑ i ∈ s, w i * bscKernel c (z i - x) := by
        intro x hx
        have hF0 : c₀ ≤ ∑ i ∈ s, w i * bscKernel c (z i - x0) :=
          hcover x0 ⟨le_trans hlo hx0_gt.le, le_trans hx0_lt.le hhi⟩
        have hterm : ∀ i ∈ s,
            w i * (Real.exp (-x0) * bscKernel c (z i - x0)) ≤
              w i * (Real.exp (-x) * bscKernel c (z i - x)) := by
          intro i hi
          apply mul_le_mul_of_nonneg_left _ (hw i hi)
          have hno : ¬ (pt k < z i ∧ z i < pt (k + 1)) :=
            hfree k hk (z i) (Finset.mem_image_of_mem z hi)
          by_cases hzl : z i ≤ pt k
          · have h1 : z i - x0 ≤ -c.a := by dsimp only [x0]; linarith
            rw [bscKernel_eq_zero_of_le_neg_a c h1, mul_zero]
            exact mul_nonneg (Real.exp_pos _).le (bscKernel_nonneg c _)
          · push_neg at hzl
            have hzr : pt (k + 1) ≤ z i := by
              by_contra hlt'
              push_neg at hlt'
              exact hno ⟨hzl, hlt'⟩
            exact exp_neg_mul_bscKernel_mono c hx.1.le (le_trans hx.2.le hzr)
        have hsum_exp := Finset.sum_le_sum hterm
        have hL : ∑ i ∈ s, w i * (Real.exp (-x0) * bscKernel c (z i - x0)) =
            Real.exp (-x0) * ∑ i ∈ s, w i * bscKernel c (z i - x0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have hR : ∑ i ∈ s, w i * (Real.exp (-x) * bscKernel c (z i - x)) =
            Real.exp (-x) * ∑ i ∈ s, w i * bscKernel c (z i - x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hL, hR] at hsum_exp
        have h1 : Real.exp (-x0) * c₀ ≤ Real.exp (-x) * ∑ i ∈ s, w i * bscKernel c (z i - x) :=
          le_trans (mul_le_mul_of_nonneg_left hF0 (Real.exp_pos _).le) hsum_exp
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
        have he1 : Real.exp x * (Real.exp (-x0) * c₀) = c₀ * Real.exp (x - x0) := by
          rw [show Real.exp x * (Real.exp (-x0) * c₀) = c₀ * (Real.exp x * Real.exp (-x0)) by ring,
            ← Real.exp_add, sub_eq_add_neg]
        have he2 : Real.exp x * (Real.exp (-x) * ∑ i ∈ s, w i * bscKernel c (z i - x)) =
            ∑ i ∈ s, w i * bscKernel c (z i - x) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        linarith
      have hpart2 : c₀ * (Real.exp (pt (k + 1) - x0) - 1) ≤ ℱ (pt (k + 1)) - ℱ x0 := by
        have h := cover_antideriv_subinterval_ge c s w z hw x0 (pt (k + 1)) hx0_lt
          (fun t => c₀ * Real.exp (t - x0)) (fun t => c₀ * Real.exp (t - x0))
          (fun t => by
            have hlin : HasDerivAt (fun u : ℝ => u - x0) 1 t := by
              have h : HasDerivAt (fun u : ℝ => u - x0) (1 - 0) t :=
                (hasDerivAt_id t).sub (hasDerivAt_const t x0)
              convert h using 1
              ring
            have he : HasDerivAt (fun u : ℝ => Real.exp (u - x0)) (Real.exp (t - x0) * 1) t := by
              simpa only [Function.comp_def] using (Real.hasDerivAt_exp (t - x0)).comp t hlin
            have h : HasDerivAt (fun u : ℝ => c₀ * Real.exp (u - x0))
                (c₀ * (Real.exp (t - x0) * 1)) t := he.const_mul c₀
            convert h using 1
            ring)
          hexp_dom
        have hx00 : c₀ * Real.exp (x0 - x0) = c₀ := by simp
        dsimp only [ℱ]
        linarith
      have hsub : pt (k + 1) - x0 = pt (k + 1) - pt k - c.a := by dsimp only [x0]; ring
      rw [hsub] at hpart2
      unfold psi
      linarith
  refine ⟨g, pt, hg1, hg_le, hpt0, hptg, hinc, ?_, ?_⟩
  · intro k hk i hi
    exact hfree k hk (z i) (Finset.mem_image_of_mem z hi)
  · have hsum_gap := Finset.sum_le_sum fun k hk => hgap k (Finset.mem_range.mp hk)
    rw [Finset.sum_range_sub (fun k => ℱ (pt k)) g, hpt0, hptg, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub pt g, hpt0, hptg] at hsum_gap
    linarith

/-- Single-cover point-certificate bound (core of Lemma 15 / `lem:point`):
every gap has length `< 2a`, and `c₀ * ∑_{h > a} Υ(h) ≤ D * ∑ w_i`. -/
lemma single_cover_point_lower {ι : Type*} (c : Channel) (s : Finset ι)
    (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {A B c₀ : ℝ} (hAB : A < B) (hc₀ : 0 < c₀)
    (hcover : ∀ x ∈ Set.Icc A B, c₀ ≤ ∑ i ∈ s, w i * bscKernel c (z i - x)) :
    ∃ (g : ℕ) (pt : ℕ → ℝ),
      1 ≤ g ∧ g ≤ s.card + 1 ∧ pt 0 = A ∧ pt g = B ∧
      (∀ k < g, pt k < pt (k + 1)) ∧
      (∀ k < g, pt (k + 1) - pt k < 2 * c.a) ∧
      c₀ * ∑ k ∈ Finset.range g,
        (if c.a < pt (k + 1) - pt k then Upsilon c (pt (k + 1) - pt k) else 0) ≤
        c.D * ∑ i ∈ s, w i := by
  let S : Finset ℝ := s.image z
  obtain ⟨g, pt, hg1, hgcard, hpt0, hptg, hinc, hfree⟩ := exists_sorted_partition S hAB
  have hg_le : g ≤ s.card + 1 := by
    have h1 : (S.filter fun x => A < x ∧ x < B).card ≤ S.card := Finset.card_filter_le _ _
    have h2 : S.card ≤ s.card := Finset.card_image_le
    omega
  have hlt2a : ∀ k < g, pt (k + 1) - pt k < 2 * c.a := by
    intro k hk
    by_contra hge
    push_neg at hge
    let x := pt k + c.a
    have hlo : A ≤ x := by
      have : A ≤ pt k := by
        rw [← hpt0]
        exact sorted_partition_le hinc (Nat.zero_le k) (by omega)
      linarith [c.a_pos]
    have hhi : x ≤ B := by
      have : pt (k + 1) ≤ B := by
        rw [← hptg]
        exact sorted_partition_le hinc (by omega) le_rfl
      linarith [c.a_pos]
    have hzero : ∑ i ∈ s, w i * bscKernel c (z i - x) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hno : ¬ (pt k < z i ∧ z i < pt (k + 1)) :=
        hfree k hk (z i) (Finset.mem_image_of_mem z hi)
      by_cases hzl : z i ≤ pt k
      · rw [bscKernel_eq_zero_of_le_neg_a c (by dsimp only [x]; linarith), mul_zero]
      · push_neg at hzl
        have hzr : pt (k + 1) ≤ z i := by
          by_contra hlt'
          push_neg at hlt'
          exact hno ⟨hzl, hlt'⟩
        rw [bscKernel_eq_zero_of_ge_a c (by dsimp only [x]; linarith), mul_zero]
    have hge_c0 := hcover x ⟨hlo, hhi⟩
    linarith
  -- Per-center disjoint-window charging: for each `i ∈ s`, at most one wide gap has `k(z_i - x_h) > 0`.
  have hcharge : ∀ i ∈ s,
      ∑ k ∈ Finset.range g,
        (if c.a < pt (k + 1) - pt k
         then Upsilon c (pt (k + 1) - pt k) * bscKernel c (z i - (pt k + c.a))
         else 0) ≤ c.D := by
    intro i hi
    let term : ℕ → ℝ := fun k =>
      if c.a < pt (k + 1) - pt k
      then Upsilon c (pt (k + 1) - pt k) * bscKernel c (z i - (pt k + c.a))
      else 0
    have hterm_le : ∀ k ∈ Finset.range g, term k ≤ c.D := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      dsimp only [term]
      split_ifs with hwide
      · have hlt := hlt2a k hk'
        have hUps_pos : 0 < Upsilon c (pt (k + 1) - pt k) := Upsilon_pos c hlt
        have hno : ¬ (pt k < z i ∧ z i < pt (k + 1)) :=
          hfree k hk' (z i) (Finset.mem_image_of_mem z hi)
        by_cases hzl : z i ≤ pt k
        · rw [bscKernel_eq_zero_of_le_neg_a c (by linarith), mul_zero]
          exact c.D_pos.le
        · push_neg at hzl
          have hzr : pt (k + 1) ≤ z i := by
            by_contra hlt'
            push_neg at hlt'
            exact hno ⟨hzl, hlt'⟩
          by_cases hfar : pt k + 2 * c.a ≤ z i
          · rw [bscKernel_eq_zero_of_ge_a c (by linarith), mul_zero]
            exact c.D_pos.le
          · push_neg at hfar
            have h0 : 0 ≤ z i - (pt k + c.a) := by linarith
            have ha : z i - (pt k + c.a) ≤ c.a := by linarith
            rw [bscKernel_eq_of_Icc_pos c h0 ha]
            have hexp_le : Real.exp (-(z i - (pt k + c.a))) ≤
                c.R * Real.exp (-(pt (k + 1) - pt k)) := by
              rw [← c.exp_a, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              linarith
            have hk_le : c.p * Real.exp (-(z i - (pt k + c.a))) - c.q ≤
                c.p * c.R * Real.exp (-(pt (k + 1) - pt k)) - c.q := by
              have := mul_le_mul_of_nonneg_left hexp_le c.p_pos.le
              linarith
            have hmul := mul_le_mul_of_nonneg_left hk_le hUps_pos.le
            have hden : c.p * c.R * Real.exp (-(pt (k + 1) - pt k)) - c.q ≠ 0 :=
              (sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hlt)).ne'
            have hcancel : Upsilon c (pt (k + 1) - pt k) *
                (c.p * c.R * Real.exp (-(pt (k + 1) - pt k)) - c.q) = c.D := by
              unfold Upsilon
              exact div_mul_cancel₀ c.D hden
            linarith
      · exact c.D_pos.le
    have huniq : ∀ k₁ ∈ Finset.range g, ∀ k₂ ∈ Finset.range g,
        term k₁ ≠ 0 → term k₂ ≠ 0 → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ hne₁ hne₂
      have hk₁' := Finset.mem_range.mp hk₁
      have hk₂' := Finset.mem_range.mp hk₂
      have hwin : ∀ k < g, term k ≠ 0 →
          c.a < pt (k + 1) - pt k ∧ pt (k + 1) ≤ z i ∧ z i < pt k + 2 * c.a := by
        intro k hk hne
        dsimp only [term] at hne
        by_cases hwide : c.a < pt (k + 1) - pt k
        · simp only [hwide, ↓reduceIte] at hne
          have hkne : bscKernel c (z i - (pt k + c.a)) ≠ 0 := right_ne_zero_of_mul hne
          have hno : ¬ (pt k < z i ∧ z i < pt (k + 1)) :=
            hfree k hk (z i) (Finset.mem_image_of_mem z hi)
          have hgt : pt k < z i := by
            by_contra hle
            push_neg at hle
            exact hkne (bscKernel_eq_zero_of_le_neg_a c (by linarith))
          have hge : pt (k + 1) ≤ z i := by
            by_contra hlt'
            push_neg at hlt'
            exact hno ⟨hgt, hlt'⟩
          have hlt2 : z i < pt k + 2 * c.a := by
            by_contra hge'
            push_neg at hge'
            exact hkne (bscKernel_eq_zero_of_ge_a c (by linarith))
          exact ⟨hwide, hge, hlt2⟩
        · simp [hwide] at hne
      have hw1 := hwin k₁ hk₁' hne₁
      have hw2 := hwin k₂ hk₂' hne₂
      by_contra hneq
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · have hle : pt (k₁ + 1) ≤ pt k₂ :=
          sorted_partition_le hinc (by omega) (by omega)
        linarith [hw1.1, hw1.2.2, hw2.1, hw2.2.1]
      · have hle : pt (k₂ + 1) ≤ pt k₁ :=
          sorted_partition_le hinc (by omega) (by omega)
        linarith [hw1.1, hw1.2.1, hw2.1, hw2.2.2]
    by_cases hex : ∃ k ∈ Finset.range g, term k ≠ 0
    · obtain ⟨k0, hk0, hne0⟩ := hex
      have hsum_eq : ∑ k ∈ Finset.range g, term k = term k0 := by
        apply Finset.sum_eq_single k0
        · intro k hk hne
          by_contra htk
          exact hne (huniq k hk k0 hk0 htk hne0)
        · intro hnot
          exact absurd hk0 hnot
      rw [hsum_eq]
      exact hterm_le k0 hk0
    · push_neg at hex
      rw [Finset.sum_eq_zero hex]
      exact c.D_pos.le
  refine ⟨g, pt, hg1, hg_le, hpt0, hptg, hinc, hlt2a, ?_⟩
  have h1 : ∑ i ∈ s, w i *
      (∑ k ∈ Finset.range g,
        if c.a < pt (k + 1) - pt k
        then Upsilon c (pt (k + 1) - pt k) * bscKernel c (z i - (pt k + c.a))
        else 0) ≤ c.D * ∑ i ∈ s, w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have := mul_le_mul_of_nonneg_left (hcharge i hi) (hw i hi)
    linarith
  have hswap : ∑ i ∈ s, w i *
      (∑ k ∈ Finset.range g,
        if c.a < pt (k + 1) - pt k
        then Upsilon c (pt (k + 1) - pt k) * bscKernel c (z i - (pt k + c.a))
        else 0) =
      ∑ k ∈ Finset.range g,
        (if c.a < pt (k + 1) - pt k
         then Upsilon c (pt (k + 1) - pt k) * (∑ i ∈ s, w i * bscKernel c (z i - (pt k + c.a)))
         else 0) := by
    calc ∑ i ∈ s, w i *
          (∑ k ∈ Finset.range g,
            if c.a < pt (k + 1) - pt k
            then Upsilon c (pt (k + 1) - pt k) * bscKernel c (z i - (pt k + c.a))
            else 0)
        = ∑ i ∈ s, ∑ k ∈ Finset.range g,
            (if c.a < pt (k + 1) - pt k
             then Upsilon c (pt (k + 1) - pt k) * (w i * bscKernel c (z i - (pt k + c.a)))
             else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          split_ifs <;> ring
      _ = ∑ k ∈ Finset.range g, ∑ i ∈ s,
            (if c.a < pt (k + 1) - pt k
             then Upsilon c (pt (k + 1) - pt k) * (w i * bscKernel c (z i - (pt k + c.a)))
             else 0) := Finset.sum_comm
      _ = ∑ k ∈ Finset.range g,
            (if c.a < pt (k + 1) - pt k
             then Upsilon c (pt (k + 1) - pt k) * (∑ i ∈ s, w i * bscKernel c (z i - (pt k + c.a)))
             else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          split_ifs
          · rw [Finset.mul_sum]
          · simp
  have hlow : c₀ * ∑ k ∈ Finset.range g,
        (if c.a < pt (k + 1) - pt k then Upsilon c (pt (k + 1) - pt k) else 0) ≤
      ∑ k ∈ Finset.range g,
        (if c.a < pt (k + 1) - pt k
         then Upsilon c (pt (k + 1) - pt k) * (∑ i ∈ s, w i * bscKernel c (z i - (pt k + c.a)))
         else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    split_ifs with hwide
    · have hUps : 0 ≤ Upsilon c (pt (k + 1) - pt k) := (Upsilon_pos c (hlt2a k hk')).le
      have hlo : A ≤ pt k + c.a := by
        have : A ≤ pt k := by
          rw [← hpt0]
          exact sorted_partition_le hinc (Nat.zero_le k) (by omega)
        linarith [c.a_pos]
      have hhi : pt k + c.a ≤ B := by
        have : pt (k + 1) ≤ B := by
          rw [← hptg]
          exact sorted_partition_le hinc (by omega) le_rfl
        linarith
      have hF := hcover (pt k + c.a) ⟨hlo, hhi⟩
      have := mul_le_mul_of_nonneg_left hF hUps
      linarith
    · simp
  linarith

/-- A finite-state stationary homogeneous recursive controller with independent private
randomization (Section 1.1), including reducible kernels and stationary recurrent mixtures. -/
structure StationaryDevice (c : Channel) (r : ℝ) (m : ℕ) where
  K0 : Fin m → Fin m → ℝ
  K1 : Fin m → Fin m → ℝ
  hK0_nonneg : ∀ i j, 0 ≤ K0 i j
  hK1_nonneg : ∀ i j, 0 ≤ K1 i j
  hK0_stoch : ∀ i, ∑ j : Fin m, K0 i j = 1
  hK1_stoch : ∀ i, ∑ j : Fin m, K1 i j = 1
  μ0 : Fin m → ℝ
  μ1 : Fin m → ℝ
  hμ0_nonneg : ∀ i, 0 ≤ μ0 i
  hμ1_nonneg : ∀ i, 0 ≤ μ1 i
  hμ0_sum : ∑ i : Fin m, μ0 i = 1 / 2
  hμ1_sum : ∑ i : Fin m, μ1 i = 1 / 2
  hstat0 : ∀ j, μ0 j = ∑ i : Fin m,
    (c.q * ((1 - r) * μ0 i + r * μ1 i) * K1 i j +
     c.p * ((1 - r) * μ0 i + r * μ1 i) * K0 i j)
  hstat1 : ∀ j, μ1 j = ∑ i : Fin m,
    (c.p * (r * μ0 i + (1 - r) * μ1 i) * K1 i j +
     c.q * (r * μ0 i + (1 - r) * μ1 i) * K0 i j)

namespace StationaryDevice

variable {c : Channel} {r : ℝ} {m : ℕ}

/-- State occupancy probability `π_i = μ_0(i) + μ_1(i)`. -/
def pi (dev : StationaryDevice c r m) (i : Fin m) : ℝ := dev.μ0 i + dev.μ1 i

/-- Stationary MAP error `e = ∑_i min(μ_0(i), μ_1(i))`. -/
def mapError (dev : StationaryDevice c r m) : ℝ :=
  ∑ i : Fin m, min (dev.μ0 i) (dev.μ1 i)

/-- Post-observation posterior `θ_i = μ_1(i) / π_i` (0 on unoccupied states). -/
noncomputable def theta (dev : StationaryDevice c r m) (i : Fin m) : ℝ :=
  dev.μ1 i / dev.pi i

/-- Predicted pre-observation posterior `v_i = r + (1 - 2r) θ_i`. -/
noncomputable def v (dev : StationaryDevice c r m) (i : Fin m) : ℝ :=
  r + (1 - 2 * r) * dev.theta i

/-- Swapping hidden labels `0 ↔ 1` yields a symmetric `StationaryDevice` with the same MAP error. -/
def swap (dev : StationaryDevice c r m) : StationaryDevice c r m where
  K0 := dev.K1
  K1 := dev.K0
  hK0_nonneg := dev.hK1_nonneg
  hK1_nonneg := dev.hK0_nonneg
  hK0_stoch := dev.hK1_stoch
  hK1_stoch := dev.hK0_stoch
  μ0 := dev.μ1
  μ1 := dev.μ0
  hμ0_nonneg := dev.hμ1_nonneg
  hμ1_nonneg := dev.hμ0_nonneg
  hμ0_sum := dev.hμ1_sum
  hμ1_sum := dev.hμ0_sum
  hstat0 := fun j => by
    have h := dev.hstat1 j
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    ring
  hstat1 := fun j => by
    have h := dev.hstat0 j
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma mapError_swap (dev : StationaryDevice c r m) : dev.swap.mapError = dev.mapError := by
  unfold mapError swap
  apply Finset.sum_congr rfl
  intro i _
  exact min_comm _ _

lemma pi_nonneg (dev : StationaryDevice c r m) (i : Fin m) : 0 ≤ dev.pi i :=
  add_nonneg (dev.hμ0_nonneg i) (dev.hμ1_nonneg i)

lemma pi_sum (dev : StationaryDevice c r m) : ∑ i : Fin m, dev.pi i = 1 := by
  unfold pi
  rw [Finset.sum_add_distrib, dev.hμ0_sum, dev.hμ1_sum]
  ring

lemma mapError_nonneg (dev : StationaryDevice c r m) : 0 ≤ dev.mapError :=
  Finset.sum_nonneg fun i _ => le_min (dev.hμ0_nonneg i) (dev.hμ1_nonneg i)

lemma theta_nonneg (dev : StationaryDevice c r m) (i : Fin m) : 0 ≤ dev.theta i :=
  div_nonneg (dev.hμ1_nonneg i) (dev.pi_nonneg i)

lemma theta_le_one (dev : StationaryDevice c r m) (i : Fin m) : dev.theta i ≤ 1 := by
  unfold theta pi
  by_cases h : dev.μ0 i + dev.μ1 i = 0
  · rw [h, div_zero]
    linarith
  · have hpos : 0 < dev.μ0 i + dev.μ1 i :=
      lt_of_le_of_ne (add_nonneg (dev.hμ0_nonneg i) (dev.hμ1_nonneg i)) (Ne.symm h)
    rw [div_le_one hpos]
    linarith [dev.hμ0_nonneg i]

lemma pi_mul_theta (dev : StationaryDevice c r m) (i : Fin m) :
    dev.pi i * dev.theta i = dev.μ1 i := by
  unfold theta pi
  by_cases h : dev.μ0 i + dev.μ1 i = 0
  · have h1 : dev.μ1 i = 0 := by linarith [dev.hμ0_nonneg i, dev.hμ1_nonneg i]
    simp [h, h1]
  · exact mul_div_cancel₀ _ h

lemma pi_mul_v (dev : StationaryDevice c r m) (i : Fin m) :
    dev.pi i * dev.v i = r * dev.μ0 i + (1 - r) * dev.μ1 i := by
  unfold v
  have h1 : dev.pi i * (r + (1 - 2 * r) * dev.theta i) =
      r * dev.pi i + (1 - 2 * r) * (dev.pi i * dev.theta i) := by ring
  rw [h1, dev.pi_mul_theta i]
  unfold pi
  ring

lemma pi_mul_one_sub_v (dev : StationaryDevice c r m) (i : Fin m) :
    dev.pi i * (1 - dev.v i) = (1 - r) * dev.μ0 i + r * dev.μ1 i := by
  have h1 : dev.pi i * (1 - dev.v i) = dev.pi i - dev.pi i * dev.v i := by ring
  rw [h1, dev.pi_mul_v i]
  unfold pi
  ring

lemma v_pos (dev : StationaryDevice c r m) (hr0 : 0 < r) (hr1 : r < 1 / 2) (i : Fin m) :
    0 < dev.v i := by
  unfold v
  have h1 : 0 ≤ (1 - 2 * r) * dev.theta i :=
    mul_nonneg (by linarith) (dev.theta_nonneg i)
  linarith

lemma v_lt_one (dev : StationaryDevice c r m) (hr0 : 0 < r) (hr1 : r < 1 / 2) (i : Fin m) :
    dev.v i < 1 := by
  unfold v
  have h1 : (1 - 2 * r) * dev.theta i ≤ 1 - 2 * r := by
    have := mul_le_mul_of_nonneg_left (dev.theta_le_one i) (show 0 ≤ 1 - 2 * r by linarith)
    linarith
  linarith

lemma swap_pi (dev : StationaryDevice c r m) (i : Fin m) : dev.swap.pi i = dev.pi i := by
  unfold swap pi
  ring

lemma swap_v (dev : StationaryDevice c r m) {i : Fin m} (hpi : 0 < dev.pi i) :
    dev.swap.v i = 1 - dev.v i := by
  have h1 : dev.pi i * dev.swap.v i = dev.pi i * (1 - dev.v i) := by
    rw [dev.pi_mul_one_sub_v i, ← dev.swap_pi i, dev.swap.pi_mul_v i]
    unfold swap
    ring
  exact mul_left_cancel₀ hpi.ne' h1

/-- Exact identity `∑_i π_i min(v_i, 1 - v_i) = r + (1 - 2r) e` (Section 2 area budget). -/
lemma sum_pi_min_v (dev : StationaryDevice c r m) (hr1 : r < 1 / 2) :
    ∑ i : Fin m, dev.pi i * min (dev.v i) (1 - dev.v i) =
      r + (1 - 2 * r) * dev.mapError := by
  have hterm : ∀ i : Fin m, dev.pi i * min (dev.v i) (1 - dev.v i) =
      r * dev.pi i + (1 - 2 * r) * min (dev.μ0 i) (dev.μ1 i) := by
    intro i
    rw [mul_min_of_nonneg _ _ (dev.pi_nonneg i), dev.pi_mul_v i, dev.pi_mul_one_sub_v i]
    have hρ : 0 ≤ 1 - 2 * r := by linarith
    by_cases h : dev.μ0 i ≤ dev.μ1 i
    · have hle : r * dev.μ0 i + (1 - r) * dev.μ1 i ≥ (1 - r) * dev.μ0 i + r * dev.μ1 i := by
        nlinarith
      rw [min_eq_right hle, min_eq_left h]
      unfold pi
      ring
    · push_neg at h
      have hle : r * dev.μ0 i + (1 - r) * dev.μ1 i ≤ (1 - r) * dev.μ0 i + r * dev.μ1 i := by
        nlinarith
      rw [min_eq_left hle, min_eq_right h.le]
      unfold pi
      ring
  calc ∑ i : Fin m, dev.pi i * min (dev.v i) (1 - dev.v i)
      = ∑ i : Fin m, (r * dev.pi i + (1 - 2 * r) * min (dev.μ0 i) (dev.μ1 i)) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = r * (∑ i : Fin m, dev.pi i) + (1 - 2 * r) * dev.mapError := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rfl
    _ = r + (1 - 2 * r) * dev.mapError := by
        rw [dev.pi_sum, mul_one]

/-- Stationarity + subadditivity of `(·)_+` gives the one-step call-function inequality
(replacing Jensen on `𝔼[U | Y_t]` cleanly in finite state). -/
lemma stationary_call_gain_ge_switching (dev : StationaryDevice c r m)
    (hr0 : 0 < r) (hr1 : r < 1 / 2) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ i : Fin m, (max (dev.μ1 i - t * dev.pi i) 0 -
        dev.pi i * max (dev.v i - t) 0) ≤
      ∑ i : Fin m, dev.pi i * dev.v i * (1 - t) * bscKernel c (logit (dev.v i) - logit t) := by
  have hsub_add : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ),
      max (∑ i ∈ s, f i) 0 ≤ ∑ i ∈ s, max (f i) 0 := by
    intro ι s f
    apply max_le
    · exact Finset.sum_le_sum fun i _ => le_max_left _ _
    · exact Finset.sum_nonneg fun i _ => le_max_right _ _
  have h1 : ∀ j : Fin m, max (dev.μ1 j - t * dev.pi j) 0 ≤
      ∑ i : Fin m,
        (dev.K1 i j * max (dev.pi i * (c.p * dev.v i - t * (c.q + c.d * dev.v i))) 0 +
         dev.K0 i j * max (dev.pi i * (c.q * dev.v i - t * (c.p - c.d * dev.v i))) 0) := by
    intro j
    have heq : dev.μ1 j - t * dev.pi j =
        ∑ i : Fin m,
          (dev.K1 i j * (dev.pi i * (c.p * dev.v i - t * (c.q + c.d * dev.v i))) +
           dev.K0 i j * (dev.pi i * (c.q * dev.v i - t * (c.p - c.d * dev.v i)))) := by
      unfold pi
      rw [dev.hstat0 j, dev.hstat1 j, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hv := dev.pi_mul_v i
      have h1v := dev.pi_mul_one_sub_v i
      have hpq : c.p + c.q = 1 := c.p_add_q
      have hq_eq : c.q = 1 - c.p := by linarith
      have hd_eq : c.d = 2 * c.p - 1 := by unfold Channel.d; linarith
      rw [← hv, ← h1v, hq_eq, hd_eq]
      unfold pi
      ring
    rw [heq]
    calc max (∑ i : Fin m,
            (dev.K1 i j * (dev.pi i * (c.p * dev.v i - t * (c.q + c.d * dev.v i))) +
             dev.K0 i j * (dev.pi i * (c.q * dev.v i - t * (c.p - c.d * dev.v i))))) 0
        ≤ ∑ i : Fin m, max
            (dev.K1 i j * (dev.pi i * (c.p * dev.v i - t * (c.q + c.d * dev.v i))) +
             dev.K0 i j * (dev.pi i * (c.q * dev.v i - t * (c.p - c.d * dev.v i)))) 0 :=
          hsub_add Finset.univ _
      _ ≤ ∑ i : Fin m,
            (dev.K1 i j * max (dev.pi i * (c.p * dev.v i - t * (c.q + c.d * dev.v i))) 0 +
             dev.K0 i j * max (dev.pi i * (c.q * dev.v i - t * (c.p - c.d * dev.v i))) 0) := by
          apply Finset.sum_le_sum
          intro i _
          have hadd : ∀ a b : ℝ, max (a + b) 0 ≤ max a 0 + max b 0 := fun a b =>
            max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
              (add_nonneg (le_max_right _ _) (le_max_right _ _))
          have hm1 : max (dev.K1 i j * (dev.pi i * (c.p * dev.v i - t * (c.q + c.d * dev.v i)))) 0 =
              dev.K1 i j * max (dev.pi i * (c.p * dev.v i - t * (c.q + c.d * dev.v i))) 0 := by
            symm
            rw [mul_max_of_nonneg _ _ (dev.hK1_nonneg i j), mul_zero]
          have hm0 : max (dev.K0 i j * (dev.pi i * (c.q * dev.v i - t * (c.p - c.d * dev.v i)))) 0 =
              dev.K0 i j * max (dev.pi i * (c.q * dev.v i - t * (c.p - c.d * dev.v i))) 0 := by
            symm
            rw [mul_max_of_nonneg _ _ (dev.hK0_nonneg i j), mul_zero]
          rw [← hm1, ← hm0]
          exact hadd _ _
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  have hswap : ∑ j : Fin m, ∑ i : Fin m,
        (dev.K1 i j * max (dev.pi i * (c.p * dev.v i - t * (c.q + c.d * dev.v i))) 0 +
         dev.K0 i j * max (dev.pi i * (c.q * dev.v i - t * (c.p - c.d * dev.v i))) 0) =
      ∑ i : Fin m, dev.pi i *
        (max (c.p * dev.v i - t * (c.q + c.d * dev.v i)) 0 +
         max (c.q * dev.v i - t * (c.p - c.d * dev.v i)) 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      dev.hK1_stoch i, dev.hK0_stoch i, one_mul, one_mul]
    symm
    rw [mul_add, mul_max_of_nonneg _ _ (dev.pi_nonneg i),
      mul_max_of_nonneg _ _ (dev.pi_nonneg i), mul_zero]
  rw [hswap] at hsum
  have hdiff : ∑ i : Fin m, (max (dev.μ1 i - t * dev.pi i) 0 -
        dev.pi i * max (dev.v i - t) 0) ≤
      ∑ i : Fin m, dev.pi i *
        (max (c.p * dev.v i - t * (c.q + c.d * dev.v i)) 0 +
         max (c.q * dev.v i - t * (c.p - c.d * dev.v i)) 0 -
         max (dev.v i - t) 0) := by
    rw [Finset.sum_sub_distrib]
    have hrew : ∑ i : Fin m, dev.pi i *
          (max (c.p * dev.v i - t * (c.q + c.d * dev.v i)) 0 +
           max (c.q * dev.v i - t * (c.p - c.d * dev.v i)) 0 -
           max (dev.v i - t) 0) =
        (∑ i : Fin m, dev.pi i *
          (max (c.p * dev.v i - t * (c.q + c.d * dev.v i)) 0 +
           max (c.q * dev.v i - t * (c.p - c.d * dev.v i)) 0)) -
        (∑ i : Fin m, dev.pi i * max (dev.v i - t) 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  refine le_trans hdiff (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  rw [bsc_call_gain_eq c (dev.v_pos hr0 hr1 i) (dev.v_lt_one hr0 hr1 i) ht0 ht1]
  ring

/-- Switching-loss lower bound (Section 2, lines 216–219). -/
lemma switching_loss_lower (dev : StationaryDevice c r m)
    (hr0 : 0 < r) (hr1 : r < 1 / 2) {t : ℝ} (hrt : r < t) (ht : t < 1 / 2) :
    r * (1 / 2 - dev.mapError - dev.mapError / (t - r)) ≤
      ∑ i : Fin m, (max (dev.μ1 i - t * dev.pi i) 0 - dev.pi i * max (dev.v i - t) 0) := by
  have htr : 0 < t - r := sub_pos.mpr hrt
  have hge_half_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.μ0 i ≤ dev.μ1 i), (dev.μ1 i - dev.μ0 i) =
        1 / 2 - dev.mapError := by
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m => dev.μ0 i ≤ dev.μ1 i) (fun i => dev.μ1 i)).symm
    have hsplit_e := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m => dev.μ0 i ≤ dev.μ1 i) (fun i => min (dev.μ0 i) (dev.μ1 i))).symm
    have he1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.μ0 i ≤ dev.μ1 i),
        min (dev.μ0 i) (dev.μ1 i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.μ0 i ≤ dev.μ1 i), dev.μ0 i :=
      Finset.sum_congr rfl fun i hi => min_eq_left (Finset.mem_filter.mp hi).2
    have he2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (dev.μ0 i ≤ dev.μ1 i)),
        min (dev.μ0 i) (dev.μ1 i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (dev.μ0 i ≤ dev.μ1 i)), dev.μ1 i :=
      Finset.sum_congr rfl fun i hi =>
        min_eq_right (le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2))
    rw [dev.hμ1_sum] at hsplit1
    have hmap : dev.mapError =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.μ0 i ≤ dev.μ1 i), dev.μ0 i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (dev.μ0 i ≤ dev.μ1 i)), dev.μ1 i) := by
      unfold mapError
      rw [hsplit_e, he1, he2]
    rw [Finset.sum_sub_distrib]
    linarith
  have hadverse_mass :
      (t - r) * ∑ i ∈ Finset.univ.filter
          (fun i : Fin m => ¬ (dev.μ0 i ≤ dev.μ1 i) ∧ (t - r) * dev.pi i < dev.μ1 i), dev.pi i ≤
        dev.mapError := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter
            (fun i : Fin m => ¬ (dev.μ0 i ≤ dev.μ1 i) ∧ (t - r) * dev.pi i < dev.μ1 i),
          (t - r) * dev.pi i
        ≤ ∑ i ∈ Finset.univ.filter
            (fun i : Fin m => ¬ (dev.μ0 i ≤ dev.μ1 i) ∧ (t - r) * dev.pi i < dev.μ1 i),
          min (dev.μ0 i) (dev.μ1 i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hf := (Finset.mem_filter.mp hi).2
          rw [min_eq_right (le_of_lt (not_le.mp hf.1))]
          exact hf.2.le
      _ ≤ ∑ i : Fin m, min (dev.μ0 i) (dev.μ1 i) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro i
          exact le_min (dev.hμ0_nonneg i) (dev.hμ1_nonneg i)
  have hterm : ∀ i : Fin m,
      (if dev.μ0 i ≤ dev.μ1 i then r * (dev.μ1 i - dev.μ0 i)
       else if (t - r) * dev.pi i < dev.μ1 i then -r * dev.pi i
       else 0) ≤
      max (dev.μ1 i - t * dev.pi i) 0 - dev.pi i * max (dev.v i - t) 0 := by
    intro i
    have hprod : dev.pi i * max (dev.v i - t) 0 =
        max (r * dev.μ0 i + (1 - r) * dev.μ1 i - t * dev.pi i) 0 := by
      rw [mul_max_of_nonneg _ _ (dev.pi_nonneg i), mul_sub, dev.pi_mul_v i,
        mul_comm (dev.pi i) t, mul_zero]
    rw [hprod]
    split_ifs with h1 h2
    · have ha : 0 ≤ dev.μ1 i - t * dev.pi i := by
        unfold pi
        nlinarith [dev.hμ0_nonneg i, dev.hμ1_nonneg i]
      have hb : 0 ≤ r * dev.μ0 i + (1 - r) * dev.μ1 i - t * dev.pi i := by
        unfold pi
        nlinarith [dev.hμ0_nonneg i, dev.hμ1_nonneg i]
      rw [max_eq_left ha, max_eq_left hb]
      ring_nf
      exact le_rfl
    · have hlip : max (r * dev.μ0 i + (1 - r) * dev.μ1 i - t * dev.pi i) 0 -
          max (dev.μ1 i - t * dev.pi i) 0 ≤ r * dev.pi i := by
        have hdiff : (r * dev.μ0 i + (1 - r) * dev.μ1 i - t * dev.pi i) -
            (dev.μ1 i - t * dev.pi i) ≤ r * dev.pi i := by
          unfold pi
          nlinarith [dev.hμ0_nonneg i, dev.hμ1_nonneg i]
        have hmax1 : r * dev.μ0 i + (1 - r) * dev.μ1 i - t * dev.pi i ≤
            max (dev.μ1 i - t * dev.pi i) 0 + r * dev.pi i :=
          by linarith [le_max_left (dev.μ1 i - t * dev.pi i) 0]
        have hmax2 : (0 : ℝ) ≤ max (dev.μ1 i - t * dev.pi i) 0 + r * dev.pi i :=
          add_nonneg (le_max_right _ _) (mul_nonneg hr0.le (dev.pi_nonneg i))
        linarith [max_le hmax1 hmax2]
      linarith
    · push_neg at h1 h2
      have ha : dev.μ1 i - t * dev.pi i ≤ 0 := by
        nlinarith [dev.pi_nonneg i]
      have hb : r * dev.μ0 i + (1 - r) * dev.μ1 i - t * dev.pi i ≤ 0 := by
        unfold pi at h2 ⊢
        nlinarith [dev.hμ0_nonneg i, dev.hμ1_nonneg i]
      rw [max_eq_right ha, max_eq_right hb]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hsplit : ∑ i : Fin m,
        (if dev.μ0 i ≤ dev.μ1 i then r * (dev.μ1 i - dev.μ0 i)
         else if (t - r) * dev.pi i < dev.μ1 i then -r * dev.pi i
         else 0) =
      r * (∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.μ0 i ≤ dev.μ1 i), (dev.μ1 i - dev.μ0 i)) -
      r * (∑ i ∈ Finset.univ.filter
        (fun i : Fin m => ¬ (dev.μ0 i ≤ dev.μ1 i) ∧ (t - r) * dev.pi i < dev.μ1 i), dev.pi i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h1 : dev.μ0 i ≤ dev.μ1 i
    · simp [h1]
    · by_cases h2 : (t - r) * dev.pi i < dev.μ1 i
      · simp [h1, h2]
      · simp [h1, h2]
  rw [hsplit, hge_half_sum] at hsum
  have hdiv : ∑ i ∈ Finset.univ.filter
        (fun i : Fin m => ¬ (dev.μ0 i ≤ dev.μ1 i) ∧ (t - r) * dev.pi i < dev.μ1 i), dev.pi i ≤
      dev.mapError / (t - r) :=
    (le_div_iff₀' htr).mpr hadverse_mass
  have hrmul := mul_le_mul_of_nonneg_left hdiv hr0.le
  linarith

/-- Minus-side posterior cover `F_-(x) ≥ c` on `[A, B]` whenever `A < B < -a` and
`t_* = sigmoid A > r`. -/
lemma cover_minus_lower (dev : StationaryDevice c r m)
    (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {A B : ℝ} (hAB : A < B) (hBa : B < -c.a) (htstar : r < sigmoid A)
    {x : ℝ} (hx : x ∈ Set.Icc A B) :
    1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.v i < 1 / 2),
        (2 / r * (dev.pi i * dev.v i)) * bscKernel c (logit (dev.v i) - x) := by
  let t := sigmoid x
  have ht0 : 0 < t := sigmoid_pos x
  have ht1 : t < 1 := sigmoid_lt_one x
  have ht_ge : sigmoid A ≤ t := sigmoid_mono hx.1
  have hrt : r < t := lt_of_lt_of_le htstar ht_ge
  have ht_half : t < 1 / 2 := by
    have hneg : x < 0 := lt_of_le_of_lt hx.2 (by linarith [c.a_pos])
    have hexp : 1 < Real.exp (-x) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hneg.ne)]
    unfold t sigmoid
    rw [inv_eq_one_div, div_lt_iff₀ (by linarith)]
    linarith
  have hsw := dev.switching_loss_lower hr0 hr1 hrt ht_half
  have hgain := dev.stationary_call_gain_ge_switching hr0 hr1 ht0 ht1
  have hcomb := le_trans hsw hgain
  rw [logit_sigmoid x] at hcomb
  -- Drop nonnegative factor `1 - t ≤ 1` and restrict to `v_i < 1/2` (others have `logit v_i - x > a`).
  have hdrop : ∑ i : Fin m, dev.pi i * dev.v i * (1 - t) * bscKernel c (logit (dev.v i) - x) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.v i < 1 / 2),
        dev.pi i * dev.v i * bscKernel c (logit (dev.v i) - x) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hv
    · have hnn : 0 ≤ dev.pi i * dev.v i * bscKernel c (logit (dev.v i) - x) :=
        mul_nonneg (mul_nonneg (dev.pi_nonneg i) (dev.v_pos hr0 hr1 i).le) (bscKernel_nonneg c _)
      have h1t : 1 - t ≤ 1 := by linarith
      nlinarith
    · push_neg at hv
      have hlogit_nn : 0 ≤ logit (dev.v i) := by
        unfold logit
        apply Real.log_nonneg
        rw [one_le_div (by linarith [dev.v_lt_one hr0 hr1 i])]
        linarith
      have hge_a : c.a ≤ logit (dev.v i) - x := by linarith [hx.2]
      rw [bscKernel_eq_zero_of_ge_a c hge_a, mul_zero]
  have hcomb2 : r * (1 / 2 - dev.mapError - dev.mapError / (t - r)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.v i < 1 / 2),
        dev.pi i * dev.v i * bscKernel c (logit (dev.v i) - x) :=
    le_trans hcomb hdrop
  have hdiv_mono : dev.mapError / (t - r) ≤ dev.mapError / (sigmoid A - r) := by
    exact div_le_div_of_nonneg_left dev.mapError_nonneg (sub_pos.mpr htstar) (by linarith)
  have hcomb3 : r * (1 / 2 - dev.mapError - dev.mapError / (sigmoid A - r)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.v i < 1 / 2),
        dev.pi i * dev.v i * bscKernel c (logit (dev.v i) - x) := by
    have : 1 / 2 - dev.mapError - dev.mapError / (sigmoid A - r) ≤
        1 / 2 - dev.mapError - dev.mapError / (t - r) := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left this hr0.le) hcomb2
  have hscale := mul_le_mul_of_nonneg_left hcomb3 (show (0 : ℝ) ≤ 2 / r by positivity)
  have hlhs : 2 / r * (r * (1 / 2 - dev.mapError - dev.mapError / (sigmoid A - r))) =
      1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r) := by
    field_simp [hr0.ne'] <;> ring
  have hrhs : 2 / r * (∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.v i < 1 / 2),
        dev.pi i * dev.v i * bscKernel c (logit (dev.v i) - x)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.v i < 1 / 2),
        (2 / r * (dev.pi i * dev.v i)) * bscKernel c (logit (dev.v i) - x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

/-- Plus-side posterior cover `F_+(x) ≥ c` on `[A, B]` by label-swap symmetry. -/
lemma cover_plus_lower (dev : StationaryDevice c r m)
    (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {A B : ℝ} (hAB : A < B) (hBa : B < -c.a) (htstar : r < sigmoid A)
    {x : ℝ} (hx : x ∈ Set.Icc A B) :
    1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => 1 / 2 < dev.v i),
        (2 / r * (dev.pi i * (1 - dev.v i))) * bscKernel c (-logit (dev.v i) - x) := by
  have hswap := dev.swap.cover_minus_lower hr0 hr1 hAB hBa htstar hx
  rw [dev.mapError_swap] at hswap
  refine le_trans hswap (le_of_eq ?_)
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hpi : dev.pi i = 0
  · have hpi' : dev.swap.pi i = 0 := by rw [dev.swap_pi i, hpi]
    simp [hpi, hpi']
  · have hpi_pos : 0 < dev.pi i := lt_of_le_of_ne (dev.pi_nonneg i) (Ne.symm hpi)
    have hsv : dev.swap.v i = 1 - dev.v i := dev.swap_v hpi_pos
    have hiff : dev.swap.v i < 1 / 2 ↔ 1 / 2 < dev.v i := by
      rw [hsv]
      constructor <;> intro h <;> linarith
    have hlog : logit (dev.swap.v i) = -logit (dev.v i) := by
      rw [hsv]
      unfold logit
      have h1 : 1 - (1 - dev.v i) = dev.v i := by ring
      rw [h1, Real.log_div (by linarith [dev.v_lt_one hr0 hr1 i]) (dev.v_pos hr0 hr1 i).ne',
        Real.log_div (dev.v_pos hr0 hr1 i).ne' (by linarith [dev.v_lt_one hr0 hr1 i])]
      ring
    simp only [hiff, dev.swap_pi i, hlog]
    rw [hsv]

/-- Combined weight budget of the two covers (Section 2, eq. lines 229–231). -/
lemma cover_weight_budget (dev : StationaryDevice c r m)
    (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => dev.v i < 1 / 2),
        2 / r * (dev.pi i * dev.v i)) +
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => 1 / 2 < dev.v i),
        2 / r * (dev.pi i * (1 - dev.v i))) ≤
      2 / r * (r + (1 - 2 * r) * dev.mapError) := by
  rw [← dev.sum_pi_min_v hr1, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h1 : dev.v i < 1 / 2
  · have h2 : ¬ (1 / 2 < dev.v i) := by linarith
    have hmin : min (dev.v i) (1 - dev.v i) = dev.v i := min_eq_left (by linarith)
    simp only [h1, h2, hmin, ↓reduceIte, add_zero, le_refl]
  · by_cases h2 : 1 / 2 < dev.v i
    · have hmin : min (dev.v i) (1 - dev.v i) = 1 - dev.v i := min_eq_right (by linarith)
      simp only [h1, h2, hmin, ↓reduceIte, zero_add, le_refl]
    · simp only [h1, h2, ↓reduceIte, add_zero]
      exact mul_nonneg (by positivity)
        (mul_nonneg (dev.pi_nonneg i) (le_min (dev.v_pos hr0 hr1 i).le
          (by linarith [dev.v_lt_one hr0 hr1 i])))

/-- **Lemma 4 (`lem:cover`, Posterior-covering inequality).**
For every stationary `m`-state device of MAP error `e`, if `A < B < -a`, `H = B - A`,
`t_* = (1 + e^{-A})^{-1} > r`, and `c₀ = 1 - 2e - 2e / (t_* - r) > 0`, then
`(2D / r) (r + ρ e) ≥ 2 c₀ H + c₀ (m + 2) ψ([2H / (m + 2) - a]_+)`. -/
theorem posterior_covering_inequality (dev : StationaryDevice c r m)
    (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {A B : ℝ} (hAB : A < B) (hBa : B < -c.a) (htstar : r < sigmoid A)
    (hc₀ : 0 < 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r)) :
    let c₀ := 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r)
    let H := B - A
    2 * c₀ * H + c₀ * (m + 2 : ℝ) * psi (max (2 * H / (m + 2 : ℝ) - c.a) 0) ≤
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
  obtain ⟨gM, ptM, hgM1, hgM_le, hptM0, hptMg, hincM, _, hareaM⟩ :=
    single_cover_psi_lower c sM
      (fun i => 2 / r * (dev.pi i * dev.v i))
      (fun i => logit (dev.v i))
      (fun i _ => mul_nonneg (by positivity) (mul_nonneg (dev.pi_nonneg i) (dev.v_pos hr0 hr1 i).le))
      hAB hc₀ (fun x hx => dev.cover_minus_lower hr0 hr1 hAB hBa htstar hx)
  obtain ⟨gP, ptP, hgP1, hgP_le, hptP0, hptPg, hincP, _, hareaP⟩ :=
    single_cover_psi_lower c sP
      (fun i => 2 / r * (dev.pi i * (1 - dev.v i)))
      (fun i => -logit (dev.v i))
      (fun i _ => mul_nonneg (by positivity)
        (mul_nonneg (dev.pi_nonneg i) (by linarith [dev.v_lt_one hr0 hr1 i])))
      hAB hc₀ (fun x hx => dev.cover_plus_lower hr0 hr1 hAB hBa htstar hx)
  have hbud := dev.cover_weight_budget hr0 hr1
  have htotal : 2 * c₀ * H + c₀ *
      ((∑ k ∈ Finset.range gM, psi (max (ptM (k + 1) - ptM k - c.a) 0)) +
       (∑ k ∈ Finset.range gP, psi (max (ptP (k + 1) - ptP k - c.a) 0))) ≤
      2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := by
    have hmul := mul_le_mul_of_nonneg_left hbud c.D_pos.le
    have hEq : c.D * (2 / r * (r + (1 - 2 * r) * dev.mapError)) =
        2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := by ring
    dsimp only [H]
    linarith
  -- Combine all `g = gM + gP` gaps and apply Jensen + `psi_gap_antitoneOn`.
  let g : ℕ := gM + gP
  have hg_pos : 0 < (g : ℝ) := by
    have : 2 ≤ g := by omega
    exact_mod_cast (show 0 < g by omega)
  have hg_le : (g : ℝ) ≤ (m + 2 : ℝ) := by
    have : g ≤ m + 2 := by omega
    exact_mod_cast this
  let hlen : Fin g → ℝ := fun idx =>
    if h : idx.val < gM then ptM (idx.val + 1) - ptM idx.val
    else ptP (idx.val - gM + 1) - ptP (idx.val - gM)
  have hsum_split : ∀ f : ℝ → ℝ,
      ∑ idx : Fin g, f (hlen idx) =
        (∑ k ∈ Finset.range gM, f (ptM (k + 1) - ptM k)) +
        (∑ k ∈ Finset.range gP, f (ptP (k + 1) - ptP k)) := by
    intro f
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_bij (fun (k : Fin gM) _ => k.val) ?_ ?_ ?_ ?_
      · intro k _
        exact Finset.mem_range.mpr k.isLt
      · intro k₁ _ k₂ _ heq
        exact Fin.ext heq
      · intro k hk
        exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro k _
        simp [hlen, k.isLt]
    · refine Finset.sum_bij (fun (k : Fin gP) _ => k.val) ?_ ?_ ?_ ?_
      · intro k _
        exact Finset.mem_range.mpr k.isLt
      · intro k₁ _ k₂ _ heq
        exact Fin.ext heq
      · intro k hk
        exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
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
  have hsum_w : ∑ _idx : Fin g, (1 / (g : ℝ)) = 1 := by
    simp [hg_pos.ne']
  have hjensen := psi_sum_le (Finset.univ : Finset (Fin g))
    (fun _ => 1 / (g : ℝ))
    (fun idx => max (hlen idx - c.a) 0)
    (fun _ _ => by positivity)
    hsum_w
  have havg_ge : max (2 * H / (g : ℝ) - c.a) 0 ≤
      ∑ idx : Fin g, (1 / (g : ℝ)) * max (hlen idx - c.a) 0 := by
    apply max_le
    · calc 2 * H / (g : ℝ) - c.a
          = ∑ idx : Fin g, (1 / (g : ℝ)) * (hlen idx - c.a) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_hlen]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hg_pos.ne'] <;> ring
        _ ≤ ∑ idx : Fin g, (1 / (g : ℝ)) * max (hlen idx - c.a) 0 :=
            Finset.sum_le_sum fun idx _ =>
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · exact Finset.sum_nonneg fun idx _ => mul_nonneg (by positivity) (le_max_right _ _)
  have hpsi_mono : psi (max (2 * H / (g : ℝ) - c.a) 0) ≤
      psi (∑ idx : Fin g, (1 / (g : ℝ)) * max (hlen idx - c.a) 0) :=
    psi_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (le_max_right _ _))
      (Set.mem_Ici.mpr (le_trans (le_max_right _ _) havg_ge)) havg_ge
  have hg_psi : (g : ℝ) * psi (max (2 * H / (g : ℝ) - c.a) 0) ≤
      ∑ idx : Fin g, psi (max (hlen idx - c.a) 0) := by
    have h1 := le_trans hpsi_mono hjensen
    rw [← Finset.mul_sum] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hg_pos.le
    have hcancel : (g : ℝ) * (1 / (g : ℝ) * ∑ idx : Fin g, psi (max (hlen idx - c.a) 0)) =
        ∑ idx : Fin g, psi (max (hlen idx - c.a) 0) := by
      field_simp [hg_pos.ne'] <;> ring
    linarith
  have hanti := psi_gap_antitoneOn hH c.a_pos (Set.mem_Ioi.mpr hg_pos)
    (Set.mem_Ioi.mpr (by positivity)) hg_le
  have hcomb_psi : (m + 2 : ℝ) * psi (max (2 * H / (m + 2 : ℝ) - c.a) 0) ≤
      (∑ k ∈ Finset.range gM, psi (max (ptM (k + 1) - ptM k - c.a) 0)) +
      (∑ k ∈ Finset.range gP, psi (max (ptP (k + 1) - ptP k - c.a) 0)) := by
    rw [← hsum_split (fun h => psi (max (h - c.a) 0))]
    exact le_trans hanti hg_psi
  have hc_mul := mul_le_mul_of_nonneg_left hcomb_psi hc₀.le
  linarith

/-- **Corollary 5 (`cor:quad`, Quadratic posterior-covering inequality).** -/
theorem quadratic_covering_inequality (dev : StationaryDevice c r m)
    (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {A B : ℝ} (hAB : A < B) (hBa : B < -c.a) (htstar : r < sigmoid A)
    (hc₀ : 0 < 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r)) :
    let c₀ := 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r)
    let H := B - A
    2 * c₀ * H + c₀ / (2 * (m + 2 : ℝ)) * (max (2 * H - c.a * (m + 2 : ℝ)) 0) ^ 2 ≤
      2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := by
  intro c₀ H
  have hcov := dev.posterior_covering_inequality hr0 hr1 hAB hBa htstar hc₀
  have hm2 : 0 < (m + 2 : ℝ) := by positivity
  have hsq := sq_div_two_le_psi (le_max_right (2 * H / (m + 2 : ℝ) - c.a) 0)
  have hident : c₀ / (2 * (m + 2 : ℝ)) * (max (2 * H - c.a * (m + 2 : ℝ)) 0) ^ 2 =
      c₀ * (m + 2 : ℝ) * ((max (2 * H / (m + 2 : ℝ) - c.a) 0) ^ 2 / 2) := by
    have hmax : max (2 * H - c.a * (m + 2 : ℝ)) 0 =
        (m + 2 : ℝ) * max (2 * H / (m + 2 : ℝ) - c.a) 0 := by
      symm
      rw [mul_max_of_nonneg _ _ hm2.le, mul_zero]
      congr 1
      field_simp [hm2.ne'] <;> ring
    rw [hmax]
    field_simp [hm2.ne'] <;> ring
  have hle : c₀ * (m + 2 : ℝ) * ((max (2 * H / (m + 2 : ℝ) - c.a) 0) ^ 2 / 2) ≤
      c₀ * (m + 2 : ℝ) * psi (max (2 * H / (m + 2 : ℝ) - c.a) 0) :=
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hc₀.le hm2.le)
  dsimp only [c₀, H] at hcov hle hident ⊢
  linarith

/-- Finite-state area-only lower bound (finite-state counterpart of eq. (3) / `eq:full-filter-area`):
dropping the nonnegative gap penalty in Lemma 4 gives `2 c₀ H ≤ (2D / r) (r + ρ e)`. -/
theorem finite_state_area_lower (dev : StationaryDevice c r m)
    (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {A B : ℝ} (hAB : A < B) (hBa : B < -c.a) (htstar : r < sigmoid A)
    (hc₀ : 0 < 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r)) :
    let c₀ := 1 - 2 * dev.mapError - 2 * dev.mapError / (sigmoid A - r)
    2 * c₀ * (B - A) ≤ 2 * c.D / r * (r + (1 - 2 * r) * dev.mapError) := by
  intro c₀
  have hcov := dev.posterior_covering_inequality hr0 hr1 hAB hBa htstar hc₀
  have hnn : 0 ≤ c₀ * (m + 2 : ℝ) * psi (max (2 * (B - A) / (m + 2 : ℝ) - c.a) 0) :=
    mul_nonneg (mul_nonneg hc₀.le (by positivity)) (psi_nonneg _)
  dsimp only [c₀] at hcov hnn ⊢
  linarith

end StationaryDevice

end RareSwitchingTracking

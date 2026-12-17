import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Channel parameters and core analytic functions

Section 1.1 conventions (`p = 1 - η`, `q = η`, `R = p / q`, `a = log R`,
`D = (p - q) * a`), together with the elementary functions `psi`, `Gamma`,
`Upsilon`, and `J` and their foundational inequalities used across the paper.
-/

namespace RareSwitchingTracking

/-- A fixed binary symmetric channel with crossover probability `η ∈ (0, 1/2)`. -/
structure Channel where
  η : ℝ
  hη_pos : 0 < η
  hη_lt : η < 1 / 2

namespace Channel

/-- Correct-observation probability `p = 1 - η`. -/
def p (c : Channel) : ℝ := 1 - c.η

/-- Error probability `q = η`. -/
def q (c : Channel) : ℝ := c.η

/-- Channel bias `d = p - q = 1 - 2η`. -/
def d (c : Channel) : ℝ := c.p - c.q

/-- Likelihood ratio `R = p / q`. -/
noncomputable def R (c : Channel) : ℝ := c.p / c.q

/-- Log-likelihood step `a = log (p / q)`. -/
noncomputable def a (c : Channel) : ℝ := Real.log c.R

/-- Symmetric Kullback-Leibler divergence `D = (p - q) * log (p / q)`. -/
noncomputable def D (c : Channel) : ℝ := c.d * c.a

lemma q_pos (c : Channel) : 0 < c.q := c.hη_pos

lemma q_lt_half (c : Channel) : c.q < 1 / 2 := c.hη_lt

lemma half_lt_p (c : Channel) : 1 / 2 < c.p := by
  unfold p
  linarith [c.hη_lt]

lemma p_pos (c : Channel) : 0 < c.p := by
  linarith [c.half_lt_p]

lemma p_lt_one (c : Channel) : c.p < 1 := by
  unfold p
  linarith [c.hη_pos]

lemma p_add_q (c : Channel) : c.p + c.q = 1 := by
  unfold p q
  ring

lemma q_lt_p (c : Channel) : c.q < c.p := by
  linarith [c.q_lt_half, c.half_lt_p]

lemma d_pos (c : Channel) : 0 < c.d := by
  unfold d
  linarith [c.q_lt_p]

lemma d_lt_one (c : Channel) : c.d < 1 := by
  unfold d
  linarith [c.p_lt_one, c.q_pos]

lemma one_lt_R (c : Channel) : 1 < c.R := by
  unfold R
  rw [one_lt_div c.q_pos]
  exact c.q_lt_p

lemma R_pos (c : Channel) : 0 < c.R := by
  linarith [c.one_lt_R]

lemma a_pos (c : Channel) : 0 < c.a :=
  Real.log_pos c.one_lt_R

lemma D_pos (c : Channel) : 0 < c.D :=
  mul_pos c.d_pos c.a_pos

lemma exp_a (c : Channel) : Real.exp c.a = c.R :=
  Real.exp_log c.R_pos

lemma exp_neg_a (c : Channel) : Real.exp (-c.a) = c.q / c.p := by
  rw [Real.exp_neg, c.exp_a, R, inv_div]

lemma p_mul_R_mul_exp_neg_a (c : Channel) :
    c.p * c.R * Real.exp (-c.a) = c.p := by
  rw [c.exp_neg_a, R]
  have hp : c.p ≠ 0 := c.p_pos.ne'
  have hq : c.q ≠ 0 := c.q_pos.ne'
  field_simp

lemma p_mul_R_mul_exp_neg_two_a (c : Channel) :
    c.p * c.R * Real.exp (-(2 * c.a)) = c.q := by
  have h1 : -(2 * c.a) = (-c.a) + (-c.a) := by ring
  rw [h1, Real.exp_add, c.exp_neg_a, R]
  have hp : c.p ≠ 0 := c.p_pos.ne'
  have hq : c.q ≠ 0 := c.q_pos.ne'
  field_simp

lemma p_mul_R_mul_exp_neg_gt_q (c : Channel) {h : ℝ} (hh : h < 2 * c.a) :
    c.q < c.p * c.R * Real.exp (-h) := by
  have h1 : -(2 * c.a) < -h := by linarith
  have h2 : Real.exp (-(2 * c.a)) < Real.exp (-h) := Real.exp_lt_exp.mpr h1
  have hpr : 0 < c.p * c.R := mul_pos c.p_pos c.R_pos
  calc c.q = c.p * c.R * Real.exp (-(2 * c.a)) := c.p_mul_R_mul_exp_neg_two_a.symm
    _ < c.p * c.R * Real.exp (-h) := mul_lt_mul_of_pos_left h2 hpr

/-- Strict channel inequality `p - q < p * log (p / q)` used for `Γ'(a) < 0` and `J'(1/a) < 0`. -/
lemma d_lt_p_mul_a (c : Channel) : c.d < c.p * c.a := by
  have hqp_pos : 0 < c.q / c.p := div_pos c.q_pos c.p_pos
  have hqp_ne : c.q / c.p ≠ 1 := by
    intro h
    have heq : c.q = c.p := (div_eq_one_iff_eq c.p_pos.ne').mp h
    linarith [c.q_lt_p]
  have hlog : Real.log (c.q / c.p) < c.q / c.p - 1 :=
    Real.log_lt_sub_one_of_pos hqp_pos hqp_ne
  have hneg : Real.log (c.q / c.p) = -c.a := by
    unfold a R
    rw [Real.log_div c.q_pos.ne' c.p_pos.ne', Real.log_div c.p_pos.ne' c.q_pos.ne']
    ring
  rw [hneg] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog c.p_pos
  have hrhs : c.p * (c.q / c.p - 1) = -c.d := by
    unfold d
    have hp : c.p ≠ 0 := c.p_pos.ne'
    field_simp
    ring
  rw [hrhs] at hmul
  linarith

end Channel

/-- Log-rate scale `L(r) = log (1 / r)`. -/
noncomputable def logScale (r : ℝ) : ℝ := Real.log (1 / r)

lemma logScale_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < logScale r := by
  unfold logScale
  apply Real.log_pos
  rw [one_lt_div hr0]
  exact hr1

lemma exp_neg_logScale {r : ℝ} (hr0 : 0 < r) : Real.exp (-logScale r) = r := by
  unfold logScale
  rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hr0), one_div, inv_inv]

/-- The gap-penalty function `ψ(x) = e^x - 1 - x` from Lemma 4 (`lem:cover`). -/
noncomputable def psi (x : ℝ) : ℝ := Real.exp x - 1 - x

lemma psi_zero : psi 0 = 0 := by
  simp [psi]

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  unfold psi
  linarith [Real.add_one_le_exp x]

lemma psi_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < psi x := by
  unfold psi
  linarith [Real.add_one_lt_exp hx]

lemma psi_strictMonoOn : StrictMonoOn psi (Set.Ici 0) := by
  intro x hx y hy hxy
  have hh : 0 < y - x := sub_pos.mpr hxy
  have h1 : (y - x) + 1 < Real.exp (y - x) := Real.add_one_lt_exp hh.ne'
  have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h3 : Real.exp y = Real.exp x * Real.exp (y - x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold psi
  nlinarith

lemma psi_tangent_le (x x₀ : ℝ) :
    psi x₀ + (Real.exp x₀ - 1) * (x - x₀) ≤ psi x := by
  have h1 : (x - x₀) + 1 ≤ Real.exp (x - x₀) := Real.add_one_le_exp (x - x₀)
  have h2 : 0 < Real.exp x₀ := Real.exp_pos x₀
  have h3 : Real.exp x = Real.exp x₀ * Real.exp (x - x₀) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold psi
  nlinarith

lemma psi_convexOn : ConvexOn ℝ Set.univ psi := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let m := a * x + b * y
  have hx := psi_tangent_le x m
  have hy := psi_tangent_le y m
  have hlin : a * (x - m) + b * (y - m) = 0 := by
    dsimp only [m]
    calc a * (x - (a * x + b * y)) + b * (y - (a * x + b * y))
        = (1 - (a + b)) * (a * x + b * y) := by ring
      _ = 0 := by rw [hab]; ring
  have hcomb : a * (psi m + (Real.exp m - 1) * (x - m)) +
      b * (psi m + (Real.exp m - 1) * (y - m)) ≤ a * psi x + b * psi y :=
    add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hsimp : a * (psi m + (Real.exp m - 1) * (x - m)) +
      b * (psi m + (Real.exp m - 1) * (y - m)) = psi m := by
    have : a * (psi m + (Real.exp m - 1) * (x - m)) +
        b * (psi m + (Real.exp m - 1) * (y - m)) =
        (a + b) * psi m + (Real.exp m - 1) * (a * (x - m) + b * (y - m)) := by ring
    rw [this, hab, hlin]
    ring
  simp only [smul_eq_mul]
  linarith

/-- Finite-sum Jensen inequality for `Real.exp`, proved directly from `1 + u ≤ e^u`. -/
lemma exp_sum_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    Real.exp (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * Real.exp (x i) := by
  let m := ∑ i ∈ s, w i * x i
  have hterm : ∀ i ∈ s, w i * (Real.exp m * (1 + (x i - m))) ≤ w i * Real.exp (x i) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    have h1 : 1 + (x i - m) ≤ Real.exp (x i - m) := by
      linarith [Real.add_one_le_exp (x i - m)]
    have h2 : Real.exp m * Real.exp (x i - m) = Real.exp (x i) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
  have hle := Finset.sum_le_sum hterm
  have hlhs : ∑ i ∈ s, w i * (Real.exp m * (1 + (x i - m))) = Real.exp m := by
    have hrew : ∀ i ∈ s, w i * (Real.exp m * (1 + (x i - m))) =
        Real.exp m * ((1 - m) * w i + w i * x i) := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    dsimp only [m]
    ring
  linarith

/-- Finite-sum Jensen inequality for `ψ(x) = e^x - 1 - x`. -/
lemma psi_sum_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    psi (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * psi (x i) := by
  have hexp := exp_sum_le s w x hw hsum
  have hrhs : ∑ i ∈ s, w i * psi (x i) =
      (∑ i ∈ s, w i * Real.exp (x i)) - (∑ i ∈ s, w i) - ∑ i ∈ s, w i * x i := by
    simp only [psi, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hrhs, hsum]
  unfold psi
  linarith

/-- Quadratic lower bound `x^2 / 2 ≤ ψ(x)` for `x ≥ 0` (used in Corollary 5 / `cor:quad`). -/
lemma sq_div_two_le_psi {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ psi x := by
  let f : ℝ → ℝ := fun t => psi t - t ^ 2 / 2
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.exp t - 1 - t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => Real.exp u - 1 - u) (Real.exp t - 0 - 1) t :=
      ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun u : ℝ => u * u / 2) ((1 * t + t * 1) / 2) t :=
      ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
    have h3 : HasDerivAt (fun u : ℝ => Real.exp u - 1 - u - u * u / 2)
        ((Real.exp t - 0 - 1) - (1 * t + t * 1) / 2) t := h1.sub h2
    have hfeq : (fun u : ℝ => Real.exp u - 1 - u - u * u / 2) = f := by
      ext u
      simp [f, psi, sq]
    rw [hfeq] at h3
    convert h3 using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      linarith [Real.add_one_le_exp t]
  have h0 : f 0 ≤ f x := hmono Set.self_mem_Ici hx hx
  have hf0 : f 0 = 0 := by simp [f, psi]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

/-- Derivative helper for Proposition 13 (`prop:sandwich`): `z ↦ ψ(z) / (a + z)` is strictly
increasing on `[0, ∞)` for `a > 0`. -/
lemma psi_div_add_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun z : ℝ => psi z / (a + z)) (Set.Ici 0) := by
  let f : ℝ → ℝ := fun z => psi z / (a + z)
  have hderiv : ∀ z : ℝ, 0 ≤ z →
      HasDerivAt f (((Real.exp z - 1) * (a + z) - psi z) / (a + z) ^ 2) z := by
    intro z hz
    have hden : a + z ≠ 0 := by linarith
    have hnum : HasDerivAt psi (Real.exp z - 1) z := by
      have h : HasDerivAt psi (Real.exp z - 0 - 1) z :=
        ((Real.hasDerivAt_exp z).sub (hasDerivAt_const z (1 : ℝ))).sub (hasDerivAt_id z)
      convert h using 1
      ring
    have hadd : HasDerivAt (fun u : ℝ => a + u) 1 z := by
      have h : HasDerivAt (fun u : ℝ => a + u) (0 + 1) z :=
        (hasDerivAt_const z a).add (hasDerivAt_id z)
      convert h using 1
      ring
    have hq : HasDerivAt f (((Real.exp z - 1) * (a + z) - psi z * 1) / (a + z) ^ 2) z :=
      hnum.div hadd hden
    convert hq using 1
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro z hz
    exact (hderiv z hz).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hpos : 0 < z := hz
    rw [(hderiv z hpos.le).deriv]
    apply div_pos _ (sq_pos_of_pos (by linarith))
    have h1 : 1 < Real.exp z := by linarith [Real.add_one_lt_exp hpos.ne']
    have h2 : 1 - z < Real.exp (-z) := by
      have := Real.add_one_lt_exp (neg_ne_zero.mpr hpos.ne')
      linarith
    have h3 : Real.exp z * Real.exp (-z) = 1 := by
      rw [← Real.exp_add]
      simp
    have h4 : 0 < Real.exp z * (Real.exp (-z) - (1 - z)) :=
      mul_pos (Real.exp_pos z) (by linarith)
    have h5 : 0 < a * (Real.exp z - 1) := mul_pos ha (by linarith)
    have hid : (Real.exp z - 1) * (a + z) - psi z =
        a * (Real.exp z - 1) + Real.exp z * (Real.exp (-z) - (1 - z)) := by
      unfold psi
      calc (Real.exp z - 1) * (a + z) - (Real.exp z - 1 - z)
          = a * (Real.exp z - 1) + (1 - Real.exp z + z * Real.exp z) := by ring
        _ = a * (Real.exp z - 1) + (Real.exp z * Real.exp (-z) - Real.exp z + z * Real.exp z) := by
            rw [h3]
        _ = a * (Real.exp z - 1) + Real.exp z * (Real.exp (-z) - (1 - z)) := by ring
    rw [hid]
    linarith

/-- Gap-count monotonicity used at the end of Lemma 4 (`lem:cover`): for `H > 0` and `a > 0`,
`g ↦ g * ψ(max (2H/g - a) 0)` is antitone on `(0, ∞)`. -/
lemma psi_gap_antitoneOn {H a : ℝ} (hH : 0 < H) (ha : 0 < a) :
    AntitoneOn (fun g : ℝ => g * psi (max (2 * H / g - a) 0)) (Set.Ioi 0) := by
  let g0 : ℝ := 2 * H / a
  have hg0 : 0 < g0 := div_pos (by linarith) ha
  let φ : ℝ → ℝ := fun g => g * psi (2 * H / g - a)
  have hφ_deriv : ∀ g : ℝ, 0 < g →
      HasDerivAt φ (Real.exp (2 * H / g - a) * (1 - (2 * H / g - a) - a) + a - 1) g := by
    intro g hg
    have hinv : HasDerivAt (fun u : ℝ => 2 * H / u - a) (-(2 * H) / g ^ 2) g := by
      have h1 : HasDerivAt (fun u : ℝ => u⁻¹) (-(g ^ 2)⁻¹) g := hasDerivAt_inv hg.ne'
      have h2 : HasDerivAt (fun u : ℝ => (2 * H) * u⁻¹) ((2 * H) * (-(g ^ 2)⁻¹)) g :=
        h1.const_mul (2 * H)
      have h3 : HasDerivAt (fun u : ℝ => (2 * H) * u⁻¹ - a) ((2 * H) * (-(g ^ 2)⁻¹) - 0) g :=
        h2.sub (hasDerivAt_const g a)
      have heq : (fun u : ℝ => (2 * H) * u⁻¹ - a) = (fun u : ℝ => 2 * H / u - a) := by
        ext u
        rw [div_eq_mul_inv]
      rw [heq] at h3
      convert h3 using 1
      rw [div_eq_mul_inv]
      ring
    have hpsi : HasDerivAt psi (Real.exp (2 * H / g - a) - 1) (2 * H / g - a) := by
      have h : HasDerivAt psi (Real.exp (2 * H / g - a) - 0 - 1) (2 * H / g - a) :=
        ((Real.hasDerivAt_exp (2 * H / g - a)).sub
          (hasDerivAt_const (2 * H / g - a) (1 : ℝ))).sub (hasDerivAt_id (2 * H / g - a))
      convert h using 1
      ring
    have hcomp : HasDerivAt (fun u : ℝ => psi (2 * H / u - a))
        ((Real.exp (2 * H / g - a) - 1) * (-(2 * H) / g ^ 2)) g := by
      simpa only [Function.comp_def] using hpsi.comp g hinv
    have hmul : HasDerivAt φ (1 * psi (2 * H / g - a) +
        g * ((Real.exp (2 * H / g - a) - 1) * (-(2 * H) / g ^ 2))) g :=
      (hasDerivAt_id g).mul hcomp
    convert hmul using 1
    unfold psi
    set E := Real.exp (2 * H / g - a)
    have hgne : g ≠ 0 := hg.ne'
    field_simp
    ring
  have hφ_anti : AntitoneOn φ (Set.Ioc 0 g0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 g0)
    · intro g hg
      exact (hφ_deriv g hg.1).continuousAt.continuousWithinAt
    · intro g hg
      rw [interior_Ioc] at hg
      exact (hφ_deriv g hg.1).differentiableAt.differentiableWithinAt
    · intro g hg
      rw [interior_Ioc] at hg
      rw [(hφ_deriv g hg.1).deriv]
      set x := 2 * H / g - a
      have hx : 0 ≤ x := by
        dsimp only [x]
        have hlt : g < 2 * H / a := hg.2
        have : a * g < 2 * H := by
          have := mul_lt_mul_of_pos_left hlt ha
          rwa [mul_div_cancel₀ _ ha.ne'] at this
        have hdiv : a < 2 * H / g := (lt_div_iff₀ hg.1).mpr (by linarith)
        linarith
      have h1 : 1 - x ≤ Real.exp (-x) := by
        have := Real.add_one_le_exp (-x)
        linarith
      have h2 : Real.exp x * (1 - x) ≤ 1 := by
        calc Real.exp x * (1 - x)
            ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
          _ = 1 := by rw [← Real.exp_add]; simp
      have h3 : 0 ≤ a * (Real.exp x - 1) :=
        mul_nonneg ha.le (by linarith [Real.one_le_exp hx])
      have hid : Real.exp x * (1 - x - a) + a - 1 =
          (Real.exp x * (1 - x) - 1) - a * (Real.exp x - 1) := by ring
      rw [hid]
      linarith
  intro g1 hg1 g2 hg2 h12
  dsimp only
  have hg1' : 0 < g1 := hg1
  have hg2' : 0 < g2 := hg2
  by_cases h2 : g2 ≤ g0
  · have h1 : g1 ≤ g0 := le_trans h12 h2
    have hm1 : 0 ≤ 2 * H / g1 - a := by
      have : a * g1 ≤ 2 * H := by
        have := mul_le_mul_of_nonneg_left h1 ha.le
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      have : a ≤ 2 * H / g1 := (le_div_iff₀ hg1').mpr (by linarith)
      linarith
    have hm2 : 0 ≤ 2 * H / g2 - a := by
      have : a * g2 ≤ 2 * H := by
        have := mul_le_mul_of_nonneg_left h2 ha.le
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      have : a ≤ 2 * H / g2 := (le_div_iff₀ hg2').mpr (by linarith)
      linarith
    rw [max_eq_left hm1, max_eq_left hm2]
    exact hφ_anti ⟨hg1', h1⟩ ⟨hg2', h2⟩ h12
  · push Not at h2
    have hm2 : 2 * H / g2 - a ≤ 0 := by
      have : 2 * H < a * g2 := by
        have := mul_lt_mul_of_pos_left h2 ha
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      have : 2 * H / g2 < a := (div_lt_iff₀ hg2').mpr (by linarith)
      linarith
    rw [max_eq_right hm2, psi_zero, mul_zero]
    exact mul_nonneg hg1'.le (psi_nonneg _)

/-- The counter-frontier function `Γ(b) = b * (p * R * e^{-b} - q)` (Section 1.1 & Prop. 11). -/
noncomputable def Gamma (c : Channel) (b : ℝ) : ℝ :=
  b * (c.p * c.R * Real.exp (-b) - c.q)

/-- The point-certificate function `Υ(h) = D / (p * R * e^{-h} - q)` (Section 6 & Lemma 14). -/
noncomputable def Upsilon (c : Channel) (h : ℝ) : ℝ :=
  c.D / (c.p * c.R * Real.exp (-h) - c.q)

/-- The counter tradeoff function `J(χ) = χ / (p * R * e^{-1/χ} - q)` (Lemma 18 & Theorem 24). -/
noncomputable def J (c : Channel) (χ : ℝ) : ℝ :=
  χ / (c.p * c.R * Real.exp (-(1 / χ)) - c.q)

lemma Upsilon_eq_D_mul_div_Gamma (c : Channel) {h : ℝ} (hh : h ≠ 0) :
    Upsilon c h = c.D * h / Gamma c h := by
  unfold Upsilon Gamma
  field_simp

lemma Upsilon_pos (c : Channel) {h : ℝ} (hh : h < 2 * c.a) : 0 < Upsilon c h := by
  unfold Upsilon
  exact div_pos c.D_pos (sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hh))

lemma Upsilon_at_a (c : Channel) : Upsilon c c.a = c.a := by
  unfold Upsilon Channel.D Channel.d
  rw [c.p_mul_R_mul_exp_neg_a]
  have hd : c.p - c.q ≠ 0 := c.d_pos.ne'
  field_simp

/-- Elementary sublinear logarithm bound: `log x / x < ε` for sufficiently large `x`. -/
lemma exists_log_div_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x → Real.log x / x < ε := by
  let t : ℝ := ε / 2
  have ht : 0 < t := by positivity
  let X : ℝ := max 2 (2 * |Real.log t| / ε + 1)
  refine ⟨X, ?_, ?_⟩
  · have : (2 : ℝ) ≤ X := le_max_left _ _
    linarith
  · intro x hx
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hx0 : 0 < x := by linarith
    have hX2 : 2 * |Real.log t| / ε + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hlog_mul : Real.log (t * x) ≤ t * x - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos ht hx0)
    rw [Real.log_mul ht.ne' hx0.ne'] at hlog_mul
    have hlogx : Real.log x < t * x + |Real.log t| := by
      have hneg : -Real.log t ≤ |Real.log t| := neg_le_abs _
      linarith
    have hdiv1 : Real.log x / x < t + |Real.log t| / x := by
      rw [div_lt_iff₀ hx0]
      have : (t + |Real.log t| / x) * x = t * x + |Real.log t| := by
        field_simp [hx0.ne']
      linarith
    have hdiv2 : |Real.log t| / x < ε / 2 := by
      rw [div_lt_iff₀ hx0]
      have hmul : 2 * |Real.log t| + ε ≤ ε * x := by
        have := mul_le_mul_of_nonneg_left hX2 hε.le
        have hsimp : ε * (2 * |Real.log t| / ε + 1) = 2 * |Real.log t| + ε := by
          field_simp [hε.ne']
        linarith
      linarith
    dsimp only [t] at hdiv1
    linarith

/-- Elementary exponential dominance: for `κ > 0`, `x / (exp (κ * x) / 2 - 1) < ε` eventually. -/
lemma exists_lin_div_exp_lt {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x →
      1 < Real.exp (κ * x) / 2 ∧ x / (Real.exp (κ * x) / 2 - 1) < ε := by
  let X : ℝ := max 2 (max (2 / κ) (8 / (κ ^ 2 * ε) + 2 / κ))
  refine ⟨X, ?_, ?_⟩
  · have : (2 : ℝ) ≤ X := le_max_left _ _
    linarith
  · intro x hx
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hx0 : 0 < x := by linarith
    have hx_k : 2 / κ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hx_e : 8 / (κ ^ 2 * ε) + 2 / κ ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hkx : 0 ≤ κ * x := mul_nonneg hκ.le hx0.le
    have hexp : 1 + κ * x + (κ * x) ^ 2 / 2 ≤ Real.exp (κ * x) := by
      have := sq_div_two_le_psi hkx
      unfold psi at this
      linarith
    have hkx_ge2 : 2 ≤ κ * x := by
      have := mul_le_mul_of_nonneg_left hx_k hκ.le
      rwa [mul_div_cancel₀ _ hκ.ne'] at this
    have hden_ge : (κ * x) ^ 2 / 4 ≤ Real.exp (κ * x) / 2 - 1 := by
      nlinarith
    have hden_pos : 0 < Real.exp (κ * x) / 2 - 1 := by
      have : 0 < (κ * x) ^ 2 / 4 := by positivity
      linarith
    refine ⟨by linarith, ?_⟩
    rw [div_lt_iff₀ hden_pos]
    have h1 : 8 / (κ ^ 2 * ε) < x := by
      have : 0 < 2 / κ := div_pos two_pos hκ
      linarith
    have h2 : 8 < κ ^ 2 * ε * x := by
      have hke : 0 < κ ^ 2 * ε := by positivity
      have := mul_lt_mul_of_pos_left h1 hke
      rwa [mul_div_cancel₀ _ hke.ne'] at this
    have h3 : x < ε * ((κ * x) ^ 2 / 4) := by
      have : ε * ((κ * x) ^ 2 / 4) = x * (κ ^ 2 * ε * x) / 4 := by ring
      rw [this]
      nlinarith
    calc x < ε * ((κ * x) ^ 2 / 4) := h3
      _ ≤ ε * (Real.exp (κ * x) / 2 - 1) := mul_le_mul_of_nonneg_left hden_ge hε.le

/-- Elementary gluing lemma on `ℝ`: gluing two continuous-on functions at a threshold `x₀`
where they agree preserves `ContinuousOn`. -/
lemma continuousOn_if_le_const {S : Set ℝ} {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (heq : f x₀ = g x₀) :
    ContinuousOn (fun x => if x ≤ x₀ then f x else g x) S := by
  rw [Metric.continuousOn_iff] at hf hg ⊢
  intro x hx ε hε
  by_cases hlt : x < x₀
  · obtain ⟨δ, hδ, h⟩ := hf x hx ε hε
    refine ⟨min δ (x₀ - x), lt_min hδ (sub_pos.mpr hlt), ?_⟩
    intro y hy hdist
    have hy_lt : y < x₀ := by
      have h1 : |y - x| < x₀ - x := by
        rw [← Real.dist_eq]
        exact lt_of_lt_of_le hdist (min_le_right _ _)
      linarith [(abs_lt.mp h1).2]
    simp only [hlt.le, hy_lt.le, ↓reduceIte]
    exact h y hy (lt_of_lt_of_le hdist (min_le_left _ _))
  · by_cases hgt : x₀ < x
    · obtain ⟨δ, hδ, h⟩ := hg x hx ε hε
      refine ⟨min δ (x - x₀), lt_min hδ (sub_pos.mpr hgt), ?_⟩
      intro y hy hdist
      have hy_gt : x₀ < y := by
        have h1 : |y - x| < x - x₀ := by
          rw [← Real.dist_eq]
          exact lt_of_lt_of_le hdist (min_le_right _ _)
        linarith [(abs_lt.mp h1).1]
      have hx_not : ¬ (x ≤ x₀) := not_le.mpr hgt
      have hy_not : ¬ (y ≤ x₀) := not_le.mpr hy_gt
      simp only [hx_not, hy_not, ↓reduceIte]
      exact h y hy (lt_of_lt_of_le hdist (min_le_left _ _))
    · have hxeq : x = x₀ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hxeq
      obtain ⟨δ₁, hδ₁, h₁⟩ := hf x hx ε hε
      obtain ⟨δ₂, hδ₂, h₂⟩ := hg x hx ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
      intro y hy hdist
      by_cases hyx : y ≤ x
      · simp only [hyx, le_refl, ↓reduceIte]
        exact h₁ y hy (lt_of_lt_of_le hdist (min_le_left _ _))
      · simp only [hyx, le_refl, ↓reduceIte, heq]
        exact h₂ y hy (lt_of_lt_of_le hdist (min_le_right _ _))

end RareSwitchingTracking

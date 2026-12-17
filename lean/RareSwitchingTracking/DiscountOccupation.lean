import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import RareSwitchingTracking.ArmPassage

/-!
# Geometric interruption and stationary wrong-arm occupation (Section 8)

Formalizes:
- constructive Thomas-algorithm solver for the discounted arm resolvent `(I - (1 - r) P) D = 1`,
- monotonicity `1 ≤ D_1 ≤ ⋯ ≤ D_n ≤ 1 / r` and comparison principles,
- **Lemma 20 (`lem:discount`, `discount_sandwich`, eq. (10))**: `T_n / (1 - r + r T_n) ≤ D_n ≤ T_n`,
- exact one-state equality (`n = 1`, checked in `checks/check_memory_discount.py`),
- interior reflected truncation comparison `D_m ≥ D_m^{ref}` (Section 9, line 1060),
- **Corollary 21 (`cor:discount-limit`)**: subcritical and supercritical discounted passage limits,
- **Proposition 22 (`prop:last-switch`, `stationary_last_switch_identity`, eq. (12))**:
  exact convergent last-switch series decomposition,
- **Proposition 23 (`prop:occupation`, `wrong_arm_occupation_bound`, eq. (13))**:
  actual switch-law wrong-arm occupation lower bound.
-/

namespace RareSwitchingTracking

namespace InhomogeneousArm

variable {c : Channel} {n : ℕ}

/-- Prefix truncation of an arm to `1, …, m` (`1 ≤ m ≤ n`), reflected at `m` (Section 9). -/
def truncate (arm : InhomogeneousArm c n) (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    InhomogeneousArm c m where
  hn := hm1
  u := arm.u
  v := arm.v
  hu_pos := fun i hi => arm.hu_pos i (by omega)
  hu_le := fun i hi => arm.hu_le i (by omega)
  hv_pos := fun i hi1 him => arm.hv_pos i hi1 (le_trans him hmn)
  hv_le := fun i hi1 him => arm.hv_le i hi1 (le_trans him hmn)

/-- Tridiagonal inward coefficient `b_i = (1 - r) p v_i` of `(I - (1 - r) P)`. -/
def discB (arm : InhomogeneousArm c n) (r : ℝ) (i : ℕ) : ℝ :=
  (1 - r) * c.p * arm.v i

/-- Tridiagonal outward coefficient `c_i = (1 - r) q u_i` (`i < n`), zero at `n`. -/
def discC (arm : InhomogeneousArm c n) (r : ℝ) (i : ℕ) : ℝ :=
  if i < n then (1 - r) * c.q * arm.u i else 0

/-- Tridiagonal diagonal coefficient `a_i = r + b_i + c_i` of `(I - (1 - r) P)`. -/
def discA (arm : InhomogeneousArm c n) (r : ℝ) (i : ℕ) : ℝ :=
  r + arm.discB r i + arm.discC r i

lemma discB_pos (arm : InhomogeneousArm c n) {r : ℝ} (hr1 : r < 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) : 0 < arm.discB r i := by
  unfold discB
  exact mul_pos (mul_pos (sub_pos.mpr hr1) c.p_pos) (arm.hv_pos i hi1 hin)

lemma discC_nonneg (arm : InhomogeneousArm c n) {r : ℝ} (hr1 : r < 1) (i : ℕ) :
    0 ≤ arm.discC r i := by
  unfold discC
  split_ifs with hlt
  · exact mul_nonneg (mul_nonneg (sub_pos.mpr hr1).le c.q_pos.le) (arm.hu_pos i hlt).le
  · exact le_rfl

lemma discA_le_one (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) : arm.discA r i ≤ 1 := by
  unfold discA discB discC
  have hpq : c.p + c.q = 1 := c.p_add_q
  have hv1 : arm.v i ≤ 1 := arm.hv_le i hi1 hin
  split_ifs with hlt
  · have hu1 : arm.u i ≤ 1 := arm.hu_le i hlt
    have h1 : c.p * arm.v i + c.q * arm.u i ≤ 1 := by nlinarith [c.p_pos, c.q_pos]
    nlinarith
  · have h1 : c.p * arm.v i ≤ 1 := by nlinarith [c.p_pos, c.q_pos]
    nlinarith

/-- Forward Thomas-algorithm sweep `(α_k, β_k)` for `(I - (1 - r) P) D = 1` with `D_0 = 0`. -/
noncomputable def thomasPair (arm : InhomogeneousArm c n) (r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
    let prev := arm.thomasPair r k
    let den := arm.discA r (k + 1) - arm.discB r (k + 1) * prev.1
    (arm.discC r (k + 1) / den, (1 + arm.discB r (k + 1) * prev.2) / den)

lemma thomasPair_props (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ k ≤ n,
      0 ≤ (arm.thomasPair r k).1 ∧ (arm.thomasPair r k).1 < 1 ∧ 0 ≤ (arm.thomasPair r k).2 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [thomasPair]
  | succ k ih =>
    intro hk
    obtain ⟨hα0, hα1, hβ0⟩ := ih (by omega)
    have hb_pos : 0 < arm.discB r (k + 1) := arm.discB_pos hr1 (by omega) hk
    have hc_nn : 0 ≤ arm.discC r (k + 1) := arm.discC_nonneg hr1 (k + 1)
    let den := arm.discA r (k + 1) - arm.discB r (k + 1) * (arm.thomasPair r k).1
    have hden_eq : den = r + arm.discB r (k + 1) * (1 - (arm.thomasPair r k).1) +
        arm.discC r (k + 1) := by
      dsimp only [den]
      unfold discA
      ring
    have hden_gt : arm.discC r (k + 1) < den := by
      rw [hden_eq]
      have : 0 < arm.discB r (k + 1) * (1 - (arm.thomasPair r k).1) :=
        mul_pos hb_pos (sub_pos.mpr hα1)
      linarith
    have hden_pos : 0 < den := lt_of_le_of_lt hc_nn hden_gt
    simp only [thomasPair]
    refine ⟨div_nonneg hc_nn hden_pos.le, (div_lt_one hden_pos).mpr hden_gt, ?_⟩
    exact div_nonneg (by nlinarith) hden_pos.le

lemma thomasPair_top_fst (arm : InhomogeneousArm c n) (r : ℝ) :
    (arm.thomasPair r n).1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by have := arm.hn; omega)
  simp only [thomasPair, discC, lt_irrefl, ↓reduceIte, zero_div]

/-- Backward sweep `d ↦ D_{n - d}` for the discounted hitting time. -/
noncomputable def discountBack (arm : InhomogeneousArm c n) (r : ℝ) : ℕ → ℝ
  | 0 => (arm.thomasPair r n).2
  | d + 1 =>
    let i := n - (d + 1)
    (arm.thomasPair r i).1 * arm.discountBack r d + (arm.thomasPair r i).2

/-- Discounted hitting time `D_i^{(r)} = 𝔼_i ∑_{t < τ_0} (1 - r)^t` solving `(I - (1 - r) P) D = 1`
with `D_0 = 0` (Section 8, line 884). -/
noncomputable def discountTime (arm : InhomogeneousArm c n) (r : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ n then arm.discountBack r (n - i) else 0

lemma discountTime_zero (arm : InhomogeneousArm c n) (r : ℝ) :
    arm.discountTime r 0 = 0 := by
  unfold discountTime
  simp

/-- Exact discounted resolvent equation `a_i D_i - b_i D_{i-1} - c_i D_{i+1} = 1`
for every `1 ≤ i ≤ n` (Section 8, eq. line 906). -/
theorem discountTime_eq (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    arm.discA r i * arm.discountTime r i -
      arm.discB r i * arm.discountTime r (i - 1) -
      arm.discC r i * arm.discountTime r (i + 1) = 1 := by
  -- First verify the backward relation `D_k = α_k D_{k+1} + β_k` for all `k ≤ n`.
  have hrel : ∀ k ≤ n,
      arm.discountTime r k =
        (arm.thomasPair r k).1 * arm.discountTime r (k + 1) + (arm.thomasPair r k).2 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [discountTime, thomasPair]
    · by_cases hkn : k = n
      · subst hkn
        rw [arm.thomasPair_top_fst r, zero_mul, zero_add]
        unfold discountTime
        simp [hk0, discountBack]
      · have hklt : k < n := lt_of_le_of_ne hk hkn
        have hstep : n - k = (n - (k + 1)) + 1 := by omega
        have hsub : n - (n - (k + 1) + 1) = k := by omega
        have hk1_ne : k + 1 ≠ 0 := by omega
        have hk1_le : k + 1 ≤ n := by omega
        unfold discountTime
        simp only [hk0, hk, hk1_ne, hk1_le, ↓reduceIte]
        rw [hstep]
        simp only [discountBack, hsub]
  -- Now plug `D_{i-1} = α_{i-1} D_i + β_{i-1}` and `D_i = α_i D_{i+1} + β_i` into the `i`-th row.
  have hprev := hrel (i - 1) (by omega)
  have hsub1 : i - 1 + 1 = i := by omega
  rw [hsub1] at hprev
  have hcur := hrel i hin
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hk_prev : i - 1 = k := by omega
  have hα_lt : (arm.thomasPair r k).1 < 1 := (arm.thomasPair_props hr0 hr1 k (by omega)).2.1
  have hb_pos : 0 < arm.discB r i := arm.discB_pos hr1 hi1 hin
  have hc_nn : 0 ≤ arm.discC r i := arm.discC_nonneg hr1 i
  let den := arm.discA r i - arm.discB r i * (arm.thomasPair r k).1
  have hden_pos : 0 < den := by
    dsimp only [den]
    unfold discA
    have : 0 < arm.discB r i * (1 - (arm.thomasPair r k).1) := mul_pos hb_pos (sub_pos.mpr hα_lt)
    linarith
  have hαi : (arm.thomasPair r i).1 = arm.discC r i / den := by
    dsimp only [den]
    rw [hk]
    rfl
  have hβi : (arm.thomasPair r i).2 = (1 + arm.discB r i * (arm.thomasPair r k).2) / den := by
    dsimp only [den]
    rw [hk]
    rfl
  rw [hprev, hk_prev]
  have hmid : arm.discA r i * arm.discountTime r i -
      arm.discB r i * ((arm.thomasPair r k).1 * arm.discountTime r i + (arm.thomasPair r k).2) -
      arm.discC r i * arm.discountTime r (i + 1) =
      den * arm.discountTime r i - arm.discB r i * (arm.thomasPair r k).2 -
      arm.discC r i * arm.discountTime r (i + 1) := by
    dsimp only [den]
    ring
  rw [hmid, hcur, hαi, hβi]
  field_simp [hden_pos.ne'] <;> ring

/-- Maximum-principle comparison lemma for `(I - (1 - r) P)`: nonnegative residual implies
nonnegative solution. -/
lemma discount_nonneg_of_res_nonneg (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hres : ∀ i, 1 ≤ i → i ≤ n →
      0 ≤ arm.discA r i * x i - arm.discB r i * x (i - 1) - arm.discC r i * x (i + 1)) :
    ∀ i ≤ n, 0 ≤ x i := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, arm.hn⟩⟩
  obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image (Finset.Icc 1 n) x hne
  have hi0 := Finset.mem_Icc.mp hi0_mem
  have hmin_nn : 0 ≤ x i0 := by
    by_contra hlt
    push_neg at hlt
    have hprev_ge : x i0 ≤ x (i0 - 1) := by
      by_cases h1 : i0 = 1
      · subst h1
        rw [Nat.sub_self, hx0]
        exact hlt.le
      · exact hi0_min (i0 - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hnext_term : arm.discC r i0 * (x i0 - x (i0 + 1)) ≤ 0 := by
      by_cases hlt_n : i0 < n
      · have hge : x i0 ≤ x (i0 + 1) := hi0_min (i0 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        exact mul_nonpos_of_nonneg_of_nonpos (arm.discC_nonneg hr1 i0) (by linarith)
      · have h0 : arm.discC r i0 = 0 := by unfold discC; simp [hlt_n]
        rw [h0, zero_mul]
    have hprev_term : arm.discB r i0 * (x i0 - x (i0 - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (arm.discB_pos hr1 hi0.1 hi0.2).le (by linarith)
    have hrew : arm.discA r i0 * x i0 - arm.discB r i0 * x (i0 - 1) -
        arm.discC r i0 * x (i0 + 1) =
        r * x i0 + arm.discB r i0 * (x i0 - x (i0 - 1)) +
        arm.discC r i0 * (x i0 - x (i0 + 1)) := by
      unfold discA
      ring
    have hri0 : r * x i0 < 0 := mul_neg_of_pos_of_neg hr0 hlt
    have h0 := hres i0 hi0.1 hi0.2
    linarith
  intro i hi
  by_cases hi0' : i = 0
  · subst hi0'
    rw [hx0]
  · exact le_trans hmin_nn (hi0_min i (Finset.mem_Icc.mpr ⟨by omega, hi⟩))

lemma discountTime_unique (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (D : ℕ → ℝ) (hD0 : D 0 = 0)
    (hDeq : ∀ i, 1 ≤ i → i ≤ n →
      arm.discA r i * D i - arm.discB r i * D (i - 1) - arm.discC r i * D (i + 1) = 1) :
    ∀ i ≤ n, D i = arm.discountTime r i := by
  have h1 : ∀ i ≤ n, 0 ≤ D i - arm.discountTime r i := by
    apply arm.discount_nonneg_of_res_nonneg hr0 hr1 (fun i => D i - arm.discountTime r i)
    · rw [hD0, arm.discountTime_zero, sub_self]
    · intro i hi1 hin
      have ha := hDeq i hi1 hin
      have hb := arm.discountTime_eq hr0 hr1 hi1 hin
      linarith
  have h2 : ∀ i ≤ n, 0 ≤ arm.discountTime r i - D i := by
    apply arm.discount_nonneg_of_res_nonneg hr0 hr1 (fun i => arm.discountTime r i - D i)
    · rw [arm.discountTime_zero, hD0, sub_self]
    · intro i hi1 hin
      have ha := hDeq i hi1 hin
      have hb := arm.discountTime_eq hr0 hr1 hi1 hin
      linarith
  intro i hi
  linarith [h1 i hi, h2 i hi]

lemma discountTime_nonneg (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {i : ℕ} (hi : i ≤ n) : 0 ≤ arm.discountTime r i := by
  apply arm.discount_nonneg_of_res_nonneg hr0 hr1 (arm.discountTime r) (arm.discountTime_zero r) _ i hi
  intro j hj1 hjn
  rw [arm.discountTime_eq hr0 hr1 hj1 hjn]
  exact zero_le_one

lemma discountTime_ge_one (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) : 1 ≤ arm.discountTime r i := by
  have heq := arm.discountTime_eq hr0 hr1 hi1 hin
  have hD_nn : 0 ≤ arm.discountTime r i := arm.discountTime_nonneg hr0 hr1 hin
  have hprev_nn : 0 ≤ arm.discB r i * arm.discountTime r (i - 1) :=
    mul_nonneg (arm.discB_pos hr1 hi1 hin).le (arm.discountTime_nonneg hr0 hr1 (by omega))
  have hnext_nn : 0 ≤ arm.discC r i * arm.discountTime r (i + 1) := by
    by_cases hlt : i < n
    · exact mul_nonneg (arm.discC_nonneg hr1 i) (arm.discountTime_nonneg hr0 hr1 (by omega))
    · have : arm.discC r i = 0 := by unfold discC; simp [hlt]
      rw [this, zero_mul]
  have ha1 : arm.discA r i ≤ 1 := arm.discA_le_one hr0 hr1 hi1 hin
  have : arm.discA r i * arm.discountTime r i ≤ arm.discountTime r i := by nlinarith
  linarith

lemma discountTime_le_inv_r (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {i : ℕ} (hi : i ≤ n) : arm.discountTime r i ≤ 1 / r := by
  let x : ℕ → ℝ := fun k => (if k = 0 then 0 else 1 / r) - arm.discountTime r k
  have hx : ∀ k ≤ n, 0 ≤ x k := by
    apply arm.discount_nonneg_of_res_nonneg hr0 hr1 x
    · simp [x, arm.discountTime_zero]
    · intro k hk1 hkn
      have heq := arm.discountTime_eq hr0 hr1 hk1 hkn
      have hk_ne : k ≠ 0 := by omega
      have hres_const : 1 ≤ arm.discA r k * (1 / r) -
          arm.discB r k * (if k - 1 = 0 then 0 else 1 / r) -
          arm.discC r k * (if k + 1 = 0 then 0 else 1 / r) := by
        have hk1_ne : k + 1 ≠ 0 := by omega
        simp only [hk1_ne, ↓reduceIte]
        unfold discA
        by_cases hprev0 : k - 1 = 0
        · simp only [hprev0, ↓reduceIte, mul_zero]
          have hb : 0 ≤ arm.discB r k * (1 / r) :=
            mul_nonneg (arm.discB_pos hr1 hk1 hkn).le (by positivity)
          have h1 : (r + arm.discB r k + arm.discC r k) * (1 / r) - arm.discC r k * (1 / r) =
              1 + arm.discB r k * (1 / r) := by
            field_simp [hr0.ne'] <;> ring
          linarith
        · simp only [hprev0, ↓reduceIte]
          have h1 : (r + arm.discB r k + arm.discC r k) * (1 / r) - arm.discB r k * (1 / r) -
              arm.discC r k * (1 / r) = 1 := by
            field_simp [hr0.ne'] <;> ring
          linarith
      dsimp only [x]
      simp only [hk_ne, ↓reduceIte]
      linarith
  by_cases hi0 : i = 0
  · subst hi0
    rw [arm.discountTime_zero]
    positivity
  · have h := hx i hi
    dsimp only [x] at h
    simp only [hi0, ↓reduceIte] at h
    linarith

/-- Monotonicity of discounted hitting times along the arm: `D_0 ≤ D_1 ≤ ⋯ ≤ D_n`
(Section 8, eq. line 900). -/
theorem discountTime_mono_step (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ i, 1 ≤ i → i ≤ n → arm.discountTime r (i - 1) ≤ arm.discountTime r i := by
  have hback : ∀ d : ℕ, d < n →
      arm.discountTime r (n - d - 1) ≤ arm.discountTime r (n - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have heq := arm.discountTime_eq hr0 hr1 arm.hn le_rfl
      have hc0 : arm.discC r n = 0 := by unfold discC; simp
      rw [hc0, zero_mul, sub_zero] at heq
      unfold discA at heq
      rw [hc0, add_zero] at heq
      have h1 : arm.discB r n * (arm.discountTime r n - arm.discountTime r (n - 1)) =
          1 - r * arm.discountTime r n := by linarith
      have hrD : r * arm.discountTime r n ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (arm.discountTime_le_inv_r hr0 hr1 le_rfl) hr0.le
        rwa [mul_one_div_cancel hr0.ne'] at this
      have hb_pos := arm.discB_pos hr1 arm.hn le_rfl
      nlinarith
    | succ d ih =>
      intro hd
      let i := n - (d + 1)
      have hi1 : 1 ≤ i := by dsimp only [i]; omega
      have hin : i < n := by dsimp only [i]; omega
      have hnext_le : arm.discountTime r i ≤ arm.discountTime r (i + 1) := by
        have h := ih (by omega)
        have he1 : n - d = i + 1 := by dsimp only [i]; omega
        have he2 : n - d - 1 = i := by dsimp only [i]; omega
        rwa [he2, he1] at h
      have heq := arm.discountTime_eq hr0 hr1 hi1 hin.le
      have h1 : arm.discB r i * (arm.discountTime r i - arm.discountTime r (i - 1)) =
          (1 - r * arm.discountTime r i) +
          arm.discC r i * (arm.discountTime r (i + 1) - arm.discountTime r i) := by
        unfold discA at heq
        linarith
      have hrD : r * arm.discountTime r i ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (arm.discountTime_le_inv_r hr0 hr1 hin.le) hr0.le
        rwa [mul_one_div_cancel hr0.ne'] at this
      have hc_term : 0 ≤ arm.discC r i * (arm.discountTime r (i + 1) - arm.discountTime r i) :=
        mul_nonneg (arm.discC_nonneg hr1 i) (by linarith)
      have hb_pos := arm.discB_pos hr1 hi1 hin.le
      nlinarith
  intro i hi1 hin
  have h := hback (n - i) (by omega)
  have heq : n - (n - i) = i := by omega
  rwa [heq] at h

lemma discountTime_mono (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : arm.discountTime r i ≤ arm.discountTime r j := by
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
      have hstep := arm.discountTime_mono_step hr0 hr1 (j + 1) (by omega) hj
      rw [Nat.add_sub_cancel] at hstep
      exact le_trans (ih hij' (by omega)) hstep

/-- Undiscounted comparison lemma for `(I - P)`: nonnegative residual implies nonnegative vector. -/
lemma undiscounted_nonneg_of_res_nonneg (arm : InhomogeneousArm c n) (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hres : ∀ i, 1 ≤ i → i ≤ n →
      0 ≤ c.p * arm.v i * (x i - x (i - 1)) -
        (if i < n then c.q * arm.u i * (x (i + 1) - x i) else 0)) :
    ∀ i ≤ n, 0 ≤ x i := by
  have hdiff : ∀ d : ℕ, d < n → 0 ≤ x (n - d) - x (n - d - 1) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have h := hres n arm.hn le_rfl
      simp only [lt_irrefl, ↓reduceIte, sub_zero] at h
      have hpv := mul_pos c.p_pos (arm.hv_pos n arm.hn le_rfl)
      nlinarith
    | succ d ih =>
      intro hd
      let i := n - (d + 1)
      have hi1 : 1 ≤ i := by dsimp only [i]; omega
      have hin : i < n := by dsimp only [i]; omega
      have hnext : 0 ≤ x (i + 1) - x i := by
        have h := ih (by omega)
        have he1 : n - d = i + 1 := by dsimp only [i]; omega
        have he2 : n - d - 1 = i := by dsimp only [i]; omega
        rwa [he2, he1] at h
      have h := hres i hi1 hin.le
      simp only [hin, ↓reduceIte] at h
      have hqu : 0 ≤ c.q * arm.u i * (x (i + 1) - x i) :=
        mul_nonneg (mul_nonneg c.q_pos.le (arm.hu_pos i hin).le) hnext
      have hpv := mul_pos c.p_pos (arm.hv_pos i hi1 hin.le)
      nlinarith
  intro i hi
  induction i with
  | zero =>
    rw [hx0]
  | succ i ih =>
    have hstep := hdiff (n - (i + 1)) (by omega)
    have heq : n - (n - (i + 1)) = i + 1 := by omega
    rw [heq, Nat.add_sub_cancel] at hstep
    linarith [ih (by omega)]

/-- **Lemma 20 (`lem:discount`, eq. (10) / `eq:discount`):**
for `0 < r < 1`, `T_n / (1 - r + r T_n) ≤ D_n^{(r)} ≤ T_n`. -/
theorem discount_sandwich (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    arm.endpointTime / (1 - r + r * arm.endpointTime) ≤ arm.discountTime r n ∧
      arm.discountTime r n ≤ arm.endpointTime := by
  have hω : 0 < 1 - r := sub_pos.mpr hr1
  -- Rewrite the discounted equation in `(I - P)` form: `(I - P) D = ω⁻¹ (1 - r D)`.
  have hD_IP : ∀ i, 1 ≤ i → i ≤ n →
      c.p * arm.v i * (arm.discountTime r i - arm.discountTime r (i - 1)) -
        (if i < n then c.q * arm.u i * (arm.discountTime r (i + 1) - arm.discountTime r i) else 0) =
      (1 - r * arm.discountTime r i) / (1 - r) := by
    intro i hi1 hin
    have heq := arm.discountTime_eq hr0 hr1 hi1 hin
    unfold discA discB discC at heq
    rw [eq_div_iff hω.ne']
    split_ifs at heq ⊢ <;> linarith
  have hT_IP : ∀ i, 1 ≤ i → i ≤ n →
      c.p * arm.v i * (arm.hittingTime i - arm.hittingTime (i - 1)) -
        (if i < n then c.q * arm.u i * (arm.hittingTime (i + 1) - arm.hittingTime i) else 0) = 1 := by
    intro i hi1 hin
    rw [arm.hittingTime_step hi1]
    split_ifs with hlt
    · have hnext := arm.hittingTime_step (i := i + 1) (by omega)
      rw [Nat.add_sub_cancel] at hnext
      rw [hnext]
      exact arm.stepDiff_rec hi1 hlt
    · have heq : i = n := le_antisymm hin (not_lt.mp hlt)
      subst heq
      rw [sub_zero]
      exact arm.stepDiff_top
  constructor
  · -- Lower bound: apply `(I - P)` comparison to `x_i = D_i - ((1 - r D_n) / (1 - r)) T_i`.
    let α := (1 - r * arm.discountTime r n) / (1 - r)
    have hcomp : ∀ i ≤ n, 0 ≤ arm.discountTime r i - α * arm.hittingTime i := by
      apply arm.undiscounted_nonneg_of_res_nonneg (fun i => arm.discountTime r i - α * arm.hittingTime i)
      · rw [arm.discountTime_zero, arm.hittingTime_zero, mul_zero, sub_self]
      · intro i hi1 hin
        have h1 := hD_IP i hi1 hin
        have h2 := hT_IP i hi1 hin
        have hlin : c.p * arm.v i * ((arm.discountTime r i - α * arm.hittingTime i) -
              (arm.discountTime r (i - 1) - α * arm.hittingTime (i - 1))) -
            (if i < n then c.q * arm.u i * ((arm.discountTime r (i + 1) - α * arm.hittingTime (i + 1)) -
              (arm.discountTime r i - α * arm.hittingTime i)) else 0) =
            (1 - r * arm.discountTime r i) / (1 - r) - α := by
          split_ifs at h1 h2 ⊢
          · calc c.p * arm.v i * ((arm.discountTime r i - α * arm.hittingTime i) -
                    (arm.discountTime r (i - 1) - α * arm.hittingTime (i - 1))) -
                  c.q * arm.u i * ((arm.discountTime r (i + 1) - α * arm.hittingTime (i + 1)) -
                    (arm.discountTime r i - α * arm.hittingTime i))
                = (c.p * arm.v i * (arm.discountTime r i - arm.discountTime r (i - 1)) -
                    c.q * arm.u i * (arm.discountTime r (i + 1) - arm.discountTime r i)) -
                  α * (c.p * arm.v i * (arm.hittingTime i - arm.hittingTime (i - 1)) -
                    c.q * arm.u i * (arm.hittingTime (i + 1) - arm.hittingTime i)) := by ring
              _ = (1 - r * arm.discountTime r i) / (1 - r) - α * 1 := by rw [h1, h2]
              _ = (1 - r * arm.discountTime r i) / (1 - r) - α := by ring
          · calc c.p * arm.v i * ((arm.discountTime r i - α * arm.hittingTime i) -
                    (arm.discountTime r (i - 1) - α * arm.hittingTime (i - 1))) - 0
                = (c.p * arm.v i * (arm.discountTime r i - arm.discountTime r (i - 1)) - 0) -
                  α * (c.p * arm.v i * (arm.hittingTime i - arm.hittingTime (i - 1)) - 0) := by ring
              _ = (1 - r * arm.discountTime r i) / (1 - r) - α * 1 := by rw [h1, h2]
              _ = (1 - r * arm.discountTime r i) / (1 - r) - α := by ring
        rw [hlin]
        dsimp only [α]
        have hmono := arm.discountTime_mono hr0 hr1 hin le_rfl
        have hdiff : (1 - r * arm.discountTime r i) / (1 - r) -
            (1 - r * arm.discountTime r n) / (1 - r) =
            r * (arm.discountTime r n - arm.discountTime r i) / (1 - r) := by
          field_simp [hω.ne'] <;> ring
        rw [hdiff]
        exact div_nonneg (mul_nonneg hr0.le (by linarith)) hω.le
    have hn_ge := hcomp n le_rfl
    have hden_pos : 0 < 1 - r + r * arm.endpointTime :=
      add_pos hω (mul_pos hr0 arm.endpointTime_pos)
    rw [div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hn_ge hω.le
    have hsimp : (1 - r) * (arm.discountTime r n - α * arm.hittingTime n) =
        (1 - r) * arm.discountTime r n - (1 - r * arm.discountTime r n) * arm.endpointTime := by
      dsimp only [α, endpointTime]
      field_simp [hω.ne'] <;> ring
    linarith
  · -- Upper bound: apply `(I - P)` comparison to `x_i = T_i - D_i`.
    have hcomp : ∀ i ≤ n, 0 ≤ arm.hittingTime i - arm.discountTime r i := by
      apply arm.undiscounted_nonneg_of_res_nonneg (fun i => arm.hittingTime i - arm.discountTime r i)
      · rw [arm.hittingTime_zero, arm.discountTime_zero, sub_self]
      · intro i hi1 hin
        have h1 := hD_IP i hi1 hin
        have h2 := hT_IP i hi1 hin
        have hlin : c.p * arm.v i * ((arm.hittingTime i - arm.discountTime r i) -
              (arm.hittingTime (i - 1) - arm.discountTime r (i - 1))) -
            (if i < n then c.q * arm.u i * ((arm.hittingTime (i + 1) - arm.discountTime r (i + 1)) -
              (arm.hittingTime i - arm.discountTime r i)) else 0) =
            1 - (1 - r * arm.discountTime r i) / (1 - r) := by
          split_ifs at h1 h2 ⊢ <;> linarith
        rw [hlin]
        have hD1 := arm.discountTime_ge_one hr0 hr1 hi1 hin
        have hdiff : 1 - (1 - r * arm.discountTime r i) / (1 - r) =
            r * (arm.discountTime r i - 1) / (1 - r) := by
          field_simp [hω.ne'] <;> ring
        rw [hdiff]
        exact div_nonneg (mul_nonneg hr0.le (by linarith)) hω.le
    have h := hcomp n le_rfl
    unfold endpointTime
    linarith

/-- Exact one-state equality `D_1^{(r)} = T_1 / (1 - r + r T_1)` (`checks/check_memory_discount.py`). -/
theorem discount_eq_one_state (arm : InhomogeneousArm c 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    arm.discountTime r 1 = arm.endpointTime / (1 - r + r * arm.endpointTime) := by
  have heq := arm.discountTime_eq hr0 hr1 le_rfl le_rfl
  rw [arm.discountTime_zero, mul_zero, sub_zero] at heq
  have hc0 : arm.discC r 1 = 0 := by unfold discC; simp
  rw [hc0, zero_mul, sub_zero] at heq
  unfold discA discB at heq
  rw [hc0, add_zero] at heq
  have hT1 : arm.endpointTime = 1 / (c.p * arm.v 1) := by
    unfold endpointTime hittingTime stepDiff
    simp [arm.intervalTerm_diag 1]
  have hpv : c.p * arm.v 1 ≠ 0 := (mul_pos c.p_pos (arm.hv_pos 1 le_rfl le_rfl)).ne'
  have hden1 : r + (1 - r) * c.p * arm.v 1 ≠ 0 := by
    have : 0 < (1 - r) * c.p * arm.v 1 :=
      mul_pos (mul_pos (sub_pos.mpr hr1) c.p_pos) (arm.hv_pos 1 le_rfl le_rfl)
    linarith
  have hden2 : 1 - r + r * arm.endpointTime ≠ 0 := by
    have : 0 < 1 - r + r * arm.endpointTime :=
      add_pos (sub_pos.mpr hr1) (mul_pos hr0 arm.endpointTime_pos)
    exact this.ne'
  have hD : arm.discountTime r 1 = 1 / (r + (1 - r) * c.p * arm.v 1) :=
    (eq_div_iff hden1).mpr (by linarith)
  rw [hT1] at hden2
  rw [hD, hT1, div_eq_div_iff hden1 hden2, one_mul]
  have hp : c.p ≠ 0 := c.p_pos.ne'
  have hv : arm.v 1 ≠ 0 := (arm.hv_pos 1 le_rfl le_rfl).ne'
  field_simp <;> ring

/-- **Interior reflected truncation comparison** (Section 9, line 1060 & `checks/check_memory_barrier.py`):
for every `1 ≤ m ≤ n`, `D_m^{(r)} ≥ D_m^{(r), ref}`. -/
theorem discount_ge_reflected (arm : InhomogeneousArm c n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (arm.truncate m hm1 hmn).discountTime r m ≤ arm.discountTime r m := by
  let armR := arm.truncate m hm1 hmn
  have hcomp : ∀ j ≤ m, 0 ≤ arm.discountTime r j - armR.discountTime r j := by
    apply armR.discount_nonneg_of_res_nonneg hr0 hr1
      (fun j => arm.discountTime r j - armR.discountTime r j)
    · rw [arm.discountTime_zero, armR.discountTime_zero, sub_self]
    · intro j hj1 hjm
      have hfull := arm.discountTime_eq hr0 hr1 hj1 (le_trans hjm hmn)
      have href := armR.discountTime_eq hr0 hr1 hj1 hjm
      have hb_eq : armR.discB r j = arm.discB r j := rfl
      by_cases hlt : j < m
      · have hc_eq : armR.discC r j = arm.discC r j := by
          unfold discC armR truncate
          have hjn : j < n := lt_of_lt_of_le hlt hmn
          simp [hlt, hjn]
        have ha_eq : armR.discA r j = arm.discA r j := by
          unfold discA
          rw [hb_eq, hc_eq]
        rw [ha_eq, hb_eq, hc_eq] at href ⊢
        have hdiff_eq : arm.discA r j * (arm.discountTime r j - armR.discountTime r j) -
            arm.discB r j * (arm.discountTime r (j - 1) - armR.discountTime r (j - 1)) -
            arm.discC r j * (arm.discountTime r (j + 1) - armR.discountTime r (j + 1)) =
            (arm.discA r j * arm.discountTime r j - arm.discB r j * arm.discountTime r (j - 1) -
              arm.discC r j * arm.discountTime r (j + 1)) -
            (arm.discA r j * armR.discountTime r j - arm.discB r j * armR.discountTime r (j - 1) -
              arm.discC r j * armR.discountTime r (j + 1)) := by ring
        rw [hdiff_eq, hfull, href, sub_self]
      · have hjm_eq : j = m := le_antisymm hjm (not_lt.mp hlt)
        have hcR : armR.discC r j = 0 := by unfold discC; rw [hjm_eq]; simp
        have haR : armR.discA r j = r + arm.discB r j := by
          unfold discA
          rw [hb_eq, hcR, add_zero]
        have hfull_rew : (r + arm.discB r j) * arm.discountTime r j -
            arm.discB r j * arm.discountTime r (j - 1) =
            1 + arm.discC r j * (arm.discountTime r (j + 1) - arm.discountTime r j) := by
          unfold discA at hfull
          have hre : (r + arm.discB r j + arm.discC r j) * arm.discountTime r j -
              arm.discB r j * arm.discountTime r (j - 1) -
              arm.discC r j * arm.discountTime r (j + 1) =
              ((r + arm.discB r j) * arm.discountTime r j -
                arm.discB r j * arm.discountTime r (j - 1)) -
              arm.discC r j * (arm.discountTime r (j + 1) - arm.discountTime r j) := by ring
          linarith
        rw [haR, hb_eq, hcR, zero_mul, sub_zero]
        have href_rew : (r + arm.discB r j) * armR.discountTime r j -
            arm.discB r j * armR.discountTime r (j - 1) = 1 := by
          rw [haR, hb_eq, hcR, zero_mul, sub_zero] at href
          exact href
        have hextra : 0 ≤ arm.discC r j * (arm.discountTime r (j + 1) - arm.discountTime r j) := by
          by_cases hjn_lt : j < n
          · have hmono := arm.discountTime_mono_step hr0 hr1 (j + 1) (by omega) hjn_lt
            rw [Nat.add_sub_cancel] at hmono
            exact mul_nonneg (arm.discC_nonneg hr1 j) (by linarith)
          · have hc0 : arm.discC r j = 0 := by unfold discC; simp [hjn_lt]
            rw [hc0, zero_mul]
        have hdiff_eq : (r + arm.discB r j) * (arm.discountTime r j - armR.discountTime r j) -
            arm.discB r j * (arm.discountTime r (j - 1) - armR.discountTime r (j - 1)) =
            ((r + arm.discB r j) * arm.discountTime r j -
              arm.discB r j * arm.discountTime r (j - 1)) -
            ((r + arm.discB r j) * armR.discountTime r j -
              arm.discB r j * armR.discountTime r (j - 1)) := by ring
        linarith
  linarith [hcomp m le_rfl]

/-- **Corollary 21 (`cor:discount-limit`, Part 1 — subcritical `b < 2a`, eq. (11)):**
if `n_m → ∞`, `r_m n_m → 0`, and `Ξ_{n_m} / n_m → b < 2a`, then
`liminf D_{n_m}^{(r_m)} / n_m ≥ 1 / (p R e^{-b} - q)`. -/
theorem discount_limit_subcritical (c : Channel) {b : ℝ} (hb : b < 2 * c.a)
    (nSeq : ℕ → ℕ) (rSeq : ℕ → ℝ) (arms : ∀ m, InhomogeneousArm c (nSeq m))
    (hr_pos : ∀ m, 0 < rSeq m) (hr_lt : ∀ m, rSeq m < 1)
    (hn_top : ∀ N : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, N ≤ nSeq m)
    (hrn_zero : ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, rSeq m * (nSeq m : ℝ) ≤ ε)
    (hXi_lim : ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, |(arms m).Xi / (nSeq m : ℝ) - b| ≤ ε) :
    ∀ δ > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      1 / (c.p * c.R * Real.exp (-b) - c.q) - δ ≤
        (arms m).discountTime (rSeq m) (nSeq m) / (nSeq m : ℝ) := by
  intro δ hδ
  let L0 : ℝ := 1 / (c.p * c.R * Real.exp (-b) - c.q)
  have hL0_pos : 0 < L0 := div_pos one_pos (sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hb))
  by_cases hbigδ : L0 ≤ δ
  · refine ⟨0, fun m _ => ?_⟩
    have hn_pos : 0 < (nSeq m : ℝ) := by exact_mod_cast (show 0 < nSeq m by have := (arms m).hn; omega)
    have hnn : 0 ≤ (arms m).discountTime (rSeq m) (nSeq m) / (nSeq m : ℝ) :=
      div_nonneg ((arms m).discountTime_nonneg (hr_pos m) (hr_lt m) le_rfl) hn_pos.le
    linarith
  · push_neg at hbigδ
    let ξ : ℝ := L0 - δ / 2
    have hξ_pos : 0 < ξ := by dsimp only [ξ]; linarith
    obtain ⟨m1, hm1⟩ := arm_passage_subcritical c hb nSeq arms hn_top hXi_lim (δ / 2) (by linarith)
    let ε_rn : ℝ := δ / (2 * ξ * (L0 - δ))
    have hε_rn : 0 < ε_rn := by
      have : 0 < L0 - δ := sub_pos.mpr hbigδ
      positivity
    obtain ⟨m2, hm2⟩ := hrn_zero ε_rn hε_rn
    refine ⟨max m1 m2, fun m hm => ?_⟩
    have hT := hm1 m (le_trans (le_max_left _ _) hm)
    have hrn := hm2 m (le_trans (le_max_right _ _) hm)
    have hrm_pos := hr_pos m
    have hn_pos : 0 < (nSeq m : ℝ) := by exact_mod_cast (show 0 < nSeq m by have := (arms m).hn; omega)
    have hsand := ((arms m).discount_sandwich (hr_pos m) (hr_lt m)).1
    have hden_pos : 0 < 1 - rSeq m + rSeq m * (arms m).endpointTime :=
      add_pos (sub_pos.mpr (hr_lt m)) (mul_pos (hr_pos m) (arms m).endpointTime_pos)
    have hstep1 : ξ / (1 + rSeq m * (nSeq m : ℝ) * ξ) ≤
        (arms m).endpointTime / (1 - rSeq m + rSeq m * (arms m).endpointTime) / (nSeq m : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (mul_pos hden_pos hn_pos)]
      have hξn : ξ * (nSeq m : ℝ) ≤ (arms m).endpointTime := by
        dsimp only [ξ, L0] at hT ⊢
        exact (le_div_iff₀ hn_pos).mp hT
      have hdiff : (arms m).endpointTime * (1 + rSeq m * (nSeq m : ℝ) * ξ) -
          ξ * ((1 - rSeq m + rSeq m * (arms m).endpointTime) * (nSeq m : ℝ)) =
          ((arms m).endpointTime - ξ * (nSeq m : ℝ)) + rSeq m * ξ * (nSeq m : ℝ) := by ring
      have hnn : 0 ≤ rSeq m * ξ * (nSeq m : ℝ) := by positivity
      linarith
    have hstep2 : L0 - δ ≤ ξ / (1 + rSeq m * (nSeq m : ℝ) * ξ) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hrn (mul_nonneg hξ_pos.le (sub_pos.mpr hbigδ).le)
      have hcancel : ε_rn * (ξ * (L0 - δ)) = δ / 2 := by
        dsimp only [ε_rn]
        have h1 : L0 - δ ≠ 0 := (sub_pos.mpr hbigδ).ne'
        field_simp [hξ_pos.ne', h1] <;> ring
      dsimp only [ξ] at hmul hcancel ⊢
      nlinarith
    have hstep3 := div_le_div_of_nonneg_right hsand hn_pos.le
    linarith

/-- **Corollary 21 (`cor:discount-limit`, Part 2 — supercritical `b ≥ 2a`):**
if `n_m → ∞`, `r_m n_m → 0`, and `Ξ_{n_m} / n_m → b ≥ 2a`, then `D_{n_m}^{(r_m)} / n_m → +∞`. -/
theorem discount_limit_supercritical (c : Channel) {b : ℝ} (hb : 2 * c.a ≤ b)
    (nSeq : ℕ → ℕ) (rSeq : ℕ → ℝ) (arms : ∀ m, InhomogeneousArm c (nSeq m))
    (hr_pos : ∀ m, 0 < rSeq m) (hr_lt : ∀ m, rSeq m < 1)
    (hn_top : ∀ N : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, N ≤ nSeq m)
    (hrn_zero : ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, rSeq m * (nSeq m : ℝ) ≤ ε)
    (hXi_lim : ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, |(arms m).Xi / (nSeq m : ℝ) - b| ≤ ε) :
    ∀ C : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      C ≤ (arms m).discountTime (rSeq m) (nSeq m) / (nSeq m : ℝ) := by
  intro C
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let ξ : ℝ := 2 * C'
  have hξ_pos : 0 < ξ := by positivity
  obtain ⟨m1, hm1⟩ := arm_passage_supercritical c hb nSeq arms hn_top hXi_lim ξ
  obtain ⟨m2, hm2⟩ := hrn_zero (1 / ξ) (one_div_pos.mpr hξ_pos)
  refine ⟨max m1 m2, fun m hm => ?_⟩
  have hT := hm1 m (le_trans (le_max_left _ _) hm)
  have hrn := hm2 m (le_trans (le_max_right _ _) hm)
  have hrm_pos := hr_pos m
  have hn_pos : 0 < (nSeq m : ℝ) := by exact_mod_cast (show 0 < nSeq m by have := (arms m).hn; omega)
  have hsand := ((arms m).discount_sandwich (hr_pos m) (hr_lt m)).1
  have hden_pos : 0 < 1 - rSeq m + rSeq m * (arms m).endpointTime :=
    add_pos (sub_pos.mpr (hr_lt m)) (mul_pos (hr_pos m) (arms m).endpointTime_pos)
  have hstep1 : ξ / (1 + rSeq m * (nSeq m : ℝ) * ξ) ≤
      (arms m).endpointTime / (1 - rSeq m + rSeq m * (arms m).endpointTime) / (nSeq m : ℝ) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (mul_pos hden_pos hn_pos)]
    have hξn : ξ * (nSeq m : ℝ) ≤ (arms m).endpointTime := (le_div_iff₀ hn_pos).mp hT
    have hdiff : (arms m).endpointTime * (1 + rSeq m * (nSeq m : ℝ) * ξ) -
        ξ * ((1 - rSeq m + rSeq m * (arms m).endpointTime) * (nSeq m : ℝ)) =
        ((arms m).endpointTime - ξ * (nSeq m : ℝ)) + rSeq m * ξ * (nSeq m : ℝ) := by ring
    have hnn : 0 ≤ rSeq m * ξ * (nSeq m : ℝ) := by positivity
    linarith
  have hstep2 : C' ≤ ξ / (1 + rSeq m * (nSeq m : ℝ) * ξ) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hrn hξ_pos.le
    rw [one_div_mul_cancel hξ_pos.ne'] at hmul
    dsimp only [ξ] at hmul ⊢
    nlinarith
  have hstep3 := div_le_div_of_nonneg_right hsand hn_pos.le
  have hC_le : C ≤ C' := le_max_left C 1
  linarith

end InhomogeneousArm

/-! ### Proposition 22 (`prop:last-switch`): Exact last-switch resolvent series -/

/-- Matrix-vector action `(K f)(i) = ∑_j K(i, j) f(j)` on `Fin m`. -/
def matVec {m : ℕ} (K : Fin m → Fin m → ℝ) (f : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin m, K i j * f j

/-- Iterated action `K^k f` on `Fin m`. -/
def iterMatVec {m : ℕ} (K : Fin m → Fin m → ℝ) : ℕ → (Fin m → ℝ) → (Fin m → ℝ)
  | 0, f => f
  | k + 1, f => matVec K (iterMatVec K k f)

lemma iterMatVec_nonneg {m : ℕ} (K : Fin m → Fin m → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∀ k i, 0 ≤ iterMatVec K k f i := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro i
    unfold iterMatVec matVec
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (ih j)

lemma iterMatVec_le_one {m : ℕ} (K : Fin m → Fin m → ℝ)
    (hK_nn : ∀ i j, 0 ≤ K i j) (hK_stoch : ∀ i, ∑ j : Fin m, K i j = 1)
    (f : Fin m → ℝ) (hf : ∀ i, f i ≤ 1) :
    ∀ k i, iterMatVec K k f i ≤ 1 := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro i
    calc ∑ j : Fin m, K i j * iterMatVec K k f j
        ≤ ∑ j : Fin m, K i j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hK_nn i j)
      _ = 1 := by simp [hK_stoch i]

lemma one_side_last_switch_partial {m : ℕ} {r : ℝ}
    (K : Fin m → Fin m → ℝ) (μ μOther f : Fin m → ℝ)
    (hstat : ∀ j : Fin m, μ j = ∑ i : Fin m, ((1 - r) * μ i + r * μOther i) * K i j) :
    ∀ N : ℕ,
      ∑ i : Fin m, μ i * f i =
        (∑ k ∈ Finset.range N, r * (1 - r) ^ k * ∑ i : Fin m, μOther i * iterMatVec K (k + 1) f i) +
        (1 - r) ^ N * ∑ i : Fin m, μ i * iterMatVec K N f i := by
  have hstep : ∀ g : Fin m → ℝ,
      ∑ i : Fin m, μ i * g i =
        (1 - r) * (∑ i : Fin m, μ i * matVec K g i) +
        r * (∑ i : Fin m, μOther i * matVec K g i) := by
    intro g
    calc ∑ j : Fin m, μ j * g j
        = ∑ j : Fin m, (∑ i : Fin m, ((1 - r) * μ i + r * μOther i) * K i j) * g j :=
          Finset.sum_congr rfl fun j _ => by rw [hstat j]
      _ = ∑ j : Fin m, ∑ i : Fin m, (((1 - r) * μ i + r * μOther i) * K i j) * g j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
      _ = ∑ i : Fin m, ∑ j : Fin m, (((1 - r) * μ i + r * μOther i) * K i j) * g j :=
          Finset.sum_comm
      _ = ∑ i : Fin m, ((1 - r) * μ i + r * μOther i) * matVec K g i := by
          apply Finset.sum_congr rfl
          intro i _
          unfold matVec
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (1 - r) * (∑ i : Fin m, μ i * matVec K g i) +
          r * (∑ i : Fin m, μOther i * matVec K g i) := by
          simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  intro N
  induction N with
  | zero =>
    simp [iterMatVec]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hs := hstep (iterMatVec K N f)
    rw [hs]
    dsimp only [iterMatVec]
    rw [pow_succ]
    ring

/-- **Proposition 22 (`prop:last-switch`, eq. (12) / `eq:stationary`):**
exact convergent last-switch series decomposition for any stationary finite-state joint law. -/
theorem stationary_last_switch_identity {m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (Kp Km : Fin m → Fin m → ℝ)
    (hKp_nn : ∀ i j, 0 ≤ Kp i j) (hKm_nn : ∀ i j, 0 ≤ Km i j)
    (hKp_stoch : ∀ i, ∑ j : Fin m, Kp i j = 1) (hKm_stoch : ∀ i, ∑ j : Fin m, Km i j = 1)
    (μP μM fp fm : Fin m → ℝ)
    (hμP_nn : ∀ i, 0 ≤ μP i) (hμM_nn : ∀ i, 0 ≤ μM i)
    (hμP_sum : ∑ i : Fin m, μP i = 1) (hμM_sum : ∑ i : Fin m, μM i = 1)
    (hfp_nn : ∀ i, 0 ≤ fp i) (hfp_le : ∀ i, fp i ≤ 1)
    (hfm_nn : ∀ i, 0 ≤ fm i) (hfm_le : ∀ i, fm i ≤ 1)
    (hstatP : ∀ j : Fin m, μP j = ∑ i : Fin m, ((1 - r) * μP i + r * μM i) * Kp i j)
    (hstatM : ∀ j : Fin m, μM j = ∑ i : Fin m, ((1 - r) * μM i + r * μP i) * Km i j) :
    HasSum
      (fun k : ℕ =>
        (r / 2) * (1 - r) ^ k *
          ((∑ i : Fin m, μM i * iterMatVec Kp (k + 1) fp i) +
           (∑ i : Fin m, μP i * iterMatVec Km (k + 1) fm i)))
      ((1 / 2) * ((∑ i : Fin m, μP i * fp i) + (∑ i : Fin m, μM i * fm i))) := by
  have h1Side : ∀ (K : Fin m → Fin m → ℝ) (μ μOther f : Fin m → ℝ),
      (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j : Fin m, K i j = 1) →
      (∀ i, 0 ≤ μ i) → (∀ i, 0 ≤ μOther i) → (∑ i : Fin m, μ i = 1) →
      (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
      (∀ j, μ j = ∑ i : Fin m, ((1 - r) * μ i + r * μOther i) * K i j) →
      HasSum (fun k : ℕ => r * (1 - r) ^ k * ∑ i : Fin m, μOther i * iterMatVec K (k + 1) f i)
        (∑ i : Fin m, μ i * f i) := by
    intro K μ μOther f hKnn hKst hμnn hμOnn hμsum hfnn hfle hst
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart := one_side_last_switch_partial K μ μOther f hst
      have hrem_zero : Filter.Tendsto
          (fun N : ℕ => (1 - r) ^ N * ∑ i : Fin m, μ i * iterMatVec K N f i)
          Filter.atTop (nhds 0) := by
        apply squeeze_zero
        · intro N
          exact mul_nonneg (pow_nonneg (by linarith) N)
            (Finset.sum_nonneg fun i _ => mul_nonneg (hμnn i) (iterMatVec_nonneg K hKnn f hfnn N i))
        · intro N
          have hle1 : ∑ i : Fin m, μ i * iterMatVec K N f i ≤ 1 := by
            calc ∑ i : Fin m, μ i * iterMatVec K N f i
                ≤ ∑ i : Fin m, μ i * 1 := Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left (iterMatVec_le_one K hKnn hKst f hfle N i) (hμnn i)
              _ = 1 := by simp [hμsum]
          have := mul_le_mul_of_nonneg_left hle1 (pow_nonneg (show 0 ≤ 1 - r by linarith) N)
          linarith
        · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
      have hrew : (fun N : ℕ => ∑ k ∈ Finset.range N,
            r * (1 - r) ^ k * ∑ i : Fin m, μOther i * iterMatVec K (k + 1) f i) =
          (fun N : ℕ => (∑ i : Fin m, μ i * f i) -
            (1 - r) ^ N * ∑ i : Fin m, μ i * iterMatVec K N f i) := by
        ext N
        linarith [hpart N]
      rw [hrew]
      simpa using (tendsto_const_nhds (x := ∑ i : Fin m, μ i * f i)).sub hrem_zero
    · intro k
      exact mul_nonneg (mul_nonneg hr0.le (pow_nonneg (by linarith) k))
        (Finset.sum_nonneg fun i _ => mul_nonneg (hμOnn i) (iterMatVec_nonneg K hKnn f hfnn (k + 1) i))
  have hP := h1Side Kp μP μM fp hKp_nn hKp_stoch hμP_nn hμM_nn hμP_sum hfp_nn hfp_le hstatP
  have hM := h1Side Km μM μP fm hKm_nn hKm_stoch hμM_nn hμP_nn hμM_sum hfm_nn hfm_le hstatM
  have hcomb := (hP.add hM).mul_left (1 / 2)
  have hfun : (fun k : ℕ =>
        (1 / 2) * (r * (1 - r) ^ k * (∑ i : Fin m, μM i * iterMatVec Kp (k + 1) fp i) +
          r * (1 - r) ^ k * (∑ i : Fin m, μP i * iterMatVec Km (k + 1) fm i))) =
      (fun k : ℕ =>
        (r / 2) * (1 - r) ^ k *
          ((∑ i : Fin m, μM i * iterMatVec Kp (k + 1) fp i) +
           (∑ i : Fin m, μP i * iterMatVec Km (k + 1) fm i))) := by
    ext k
    ring
  rwa [hfun] at hcomb

/-! ### Proposition 23 (`prop:occupation`): Stationary wrong-arm occupation lower bound -/

/-- One-sided wrong-arm occupation lower bound (core of Proposition 23 / `prop:occupation`):
given a stationary kernel `K` on `Fin m` with an embedded wrong-decision arm `emb` matching
`arm : InhomogeneousArm c N`, for any threshold `1 ≤ n₀ ≤ N`,
`⟨μ, f⟩ ≥ (r / (1 - r)) * (∑_{k=n₀}^N μ_other(emb k)) * (D_{n₀}^{(r)} - 1)`. -/
theorem wrong_arm_occupation_one_side {c : Channel} {m N : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (arm : InhomogeneousArm c N)
    (K : Fin m → Fin m → ℝ) (hK_nn : ∀ i j, 0 ≤ K i j)
    (μ μOther f : Fin m → ℝ)
    (hμ_nn : ∀ i, 0 ≤ μ i) (hμO_nn : ∀ i, 0 ≤ μOther i) (hf_nn : ∀ i, 0 ≤ f i)
    (hstat : ∀ j : Fin m, μ j = ∑ i : Fin m, ((1 - r) * μ i + r * μOther i) * K i j)
    (emb : ℕ → Fin m)
    (hemb_inj : ∀ i j, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → emb i = emb j → i = j)
    (hf_arm : ∀ k, 1 ≤ k → k ≤ N → 1 ≤ f (emb k))
    (hK_arm : ∀ k, 1 ≤ k → k ≤ N →
      ∀ D : ℕ → ℝ, D 0 = 0 →
        ∑ j : Fin m, K (emb k) j *
            (∑ l ∈ Finset.Icc 1 N, if j = emb l then D l else 0) =
          (1 - c.p * arm.v k - (if k < N then c.q * arm.u k else 0)) * D k +
          c.p * arm.v k * D (k - 1) +
          (if k < N then c.q * arm.u k * D (k + 1) else 0))
    {n₀ : ℕ} (hn₀1 : 1 ≤ n₀) (hn₀N : n₀ ≤ N) :
    (r / (1 - r)) * (∑ k ∈ Finset.Icc n₀ N, μOther (emb k)) *
        (arm.discountTime r n₀ - 1) ≤
      ∑ i : Fin m, μ i * f i := by
  have hω : 0 < 1 - r := sub_pos.mpr hr1
  let Dtilde : Fin m → ℝ := fun j =>
    ∑ l ∈ Finset.Icc 1 N, if j = emb l then arm.discountTime r l else 0
  have hDtilde_nn : ∀ j : Fin m, 0 ≤ Dtilde j := fun j =>
    Finset.sum_nonneg fun l hl => by
      split_ifs
      · exact arm.discountTime_nonneg hr0 hr1 (Finset.mem_Icc.mp hl).2
      · exact le_rfl
  have hDtilde_emb : ∀ k, 1 ≤ k → k ≤ N → Dtilde (emb k) = arm.discountTime r k := by
    intro k hk1 hkN
    dsimp only [Dtilde]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l hl hne
      have hl' := Finset.mem_Icc.mp hl
      have : emb k ≠ emb l := fun heq => hne (hemb_inj k l hk1 hkN hl'.1 hl'.2 heq).symm
      simp [this]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hk1, hkN⟩) hnot
  have hKD_arm : ∀ k, 1 ≤ k → k ≤ N →
      matVec K Dtilde (emb k) = (arm.discountTime r k - 1) / (1 - r) := by
    intro k hk1 hkN
    unfold matVec
    rw [hK_arm k hk1 hkN (arm.discountTime r) (arm.discountTime_zero r)]
    have heq := arm.discountTime_eq hr0 hr1 hk1 hkN
    unfold InhomogeneousArm.discA InhomogeneousArm.discB InhomogeneousArm.discC at heq
    rw [eq_div_iff hω.ne']
    split_ifs at heq ⊢ <;> linarith
  -- Pointwise dominance `f i ≥ Dtilde i - (1 - r) * (K Dtilde) i` for ALL `i : Fin m`.
  have hdom : ∀ i : Fin m, Dtilde i - (1 - r) * matVec K Dtilde i ≤ f i := by
    intro i
    by_cases hex : ∃ k ∈ Finset.Icc 1 N, i = emb k
    · obtain ⟨k, hk, rfl⟩ := hex
      have hk' := Finset.mem_Icc.mp hk
      rw [hDtilde_emb k hk'.1 hk'.2, hKD_arm k hk'.1 hk'.2, mul_div_cancel₀ _ hω.ne']
      linarith [hf_arm k hk'.1 hk'.2]
    · push_neg at hex
      have hD0 : Dtilde i = 0 := by
        apply Finset.sum_eq_zero
        intro l hl
        simp [hex l hl]
      have hKD_nn : 0 ≤ matVec K Dtilde i :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hK_nn i j) (hDtilde_nn j)
      rw [hD0]
      nlinarith [hf_nn i]
  -- Pair with `μ` and apply the stationary equation `μ - (1 - r) μ K = r μOther K`.
  have hpair : r * ∑ i : Fin m, μOther i * matVec K Dtilde i ≤ ∑ i : Fin m, μ i * f i := by
    have h1 : ∑ i : Fin m, μ i * (Dtilde i - (1 - r) * matVec K Dtilde i) ≤
        ∑ i : Fin m, μ i * f i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdom i) (hμ_nn i)
    have hid : ∑ i : Fin m, μ i * (Dtilde i - (1 - r) * matVec K Dtilde i) =
        r * ∑ i : Fin m, μOther i * matVec K Dtilde i := by
      have hstep : ∑ i : Fin m, μ i * Dtilde i =
          (1 - r) * (∑ i : Fin m, μ i * matVec K Dtilde i) +
          r * (∑ i : Fin m, μOther i * matVec K Dtilde i) := by
        calc ∑ j : Fin m, μ j * Dtilde j
            = ∑ j : Fin m, (∑ i : Fin m, ((1 - r) * μ i + r * μOther i) * K i j) * Dtilde j :=
              Finset.sum_congr rfl fun j _ => by rw [hstat j]
          _ = ∑ j : Fin m, ∑ i : Fin m, (((1 - r) * μ i + r * μOther i) * K i j) * Dtilde j := by
              apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
          _ = ∑ i : Fin m, ∑ j : Fin m, (((1 - r) * μ i + r * μOther i) * K i j) * Dtilde j :=
              Finset.sum_comm
          _ = ∑ i : Fin m, ((1 - r) * μ i + r * μOther i) * matVec K Dtilde i := by
              apply Finset.sum_congr rfl; intro i _; unfold matVec; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = (1 - r) * (∑ i : Fin m, μ i * matVec K Dtilde i) +
              r * (∑ i : Fin m, μOther i * matVec K Dtilde i) := by
              simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsub : ∑ i : Fin m, μ i * (Dtilde i - (1 - r) * matVec K Dtilde i) =
          (∑ i : Fin m, μ i * Dtilde i) - (1 - r) * ∑ i : Fin m, μ i * matVec K Dtilde i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsub, hstep]
      ring
    linarith
  -- Restrict the nonnegative RHS sum to `{emb k | k ∈ [n₀, N]}` and use monotonicity of `D`.
  have hsub_sum : ∑ k ∈ Finset.Icc n₀ N, μOther (emb k) * matVec K Dtilde (emb k) ≤
      ∑ i : Fin m, μOther i * matVec K Dtilde i := by
    have hinj : Set.InjOn emb (Finset.Icc n₀ N : Set ℕ) := by
      intro k1 hk1 k2 hk2 heq
      have h1 := Finset.mem_Icc.mp hk1
      have h2 := Finset.mem_Icc.mp hk2
      exact hemb_inj k1 k2 (le_trans hn₀1 h1.1) h1.2 (le_trans hn₀1 h2.1) h2.2 heq
    rw [← Finset.sum_image (f := fun i => μOther i * matVec K Dtilde i) hinj]
    apply Finset.sum_le_univ_sum_of_nonneg
    intro i
    exact mul_nonneg (hμO_nn i) (Finset.sum_nonneg fun j _ => mul_nonneg (hK_nn i j) (hDtilde_nn j))
  have hmono_arm : (∑ k ∈ Finset.Icc n₀ N, μOther (emb k)) * ((arm.discountTime r n₀ - 1) / (1 - r)) ≤
      ∑ k ∈ Finset.Icc n₀ N, μOther (emb k) * matVec K Dtilde (emb k) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    rw [hKD_arm k (le_trans hn₀1 hk'.1) hk'.2]
    have hDmono := arm.discountTime_mono hr0 hr1 hk'.1 hk'.2
    have hdiv_le : (arm.discountTime r n₀ - 1) / (1 - r) ≤ (arm.discountTime r k - 1) / (1 - r) :=
      div_le_div_of_nonneg_right (by linarith) hω.le
    exact mul_le_mul_of_nonneg_left hdiv_le (hμO_nn (emb k))
  have hmul_r := mul_le_mul_of_nonneg_left (le_trans hmono_arm hsub_sum) hr0.le
  have hlhs_eq : r * ((∑ k ∈ Finset.Icc n₀ N, μOther (emb k)) * ((arm.discountTime r n₀ - 1) / (1 - r))) =
      (r / (1 - r)) * (∑ k ∈ Finset.Icc n₀ N, μOther (emb k)) * (arm.discountTime r n₀ - 1) := by
    ring
  linarith

/-- **Proposition 23 (`prop:occupation`, eq. (13) / `eq:occupation`, two-sided average).** -/
theorem wrong_arm_occupation_bound {c : Channel} {m Np Nm : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (armP : InhomogeneousArm c Np) (armM : InhomogeneousArm c Nm)
    (Kp Km : Fin m → Fin m → ℝ)
    (hKp_nn : ∀ i j, 0 ≤ Kp i j) (hKm_nn : ∀ i j, 0 ≤ Km i j)
    (μP μM fp fm : Fin m → ℝ)
    (hμP_nn : ∀ i, 0 ≤ μP i) (hμM_nn : ∀ i, 0 ≤ μM i)
    (hfp_nn : ∀ i, 0 ≤ fp i) (hfm_nn : ∀ i, 0 ≤ fm i)
    (hstatP : ∀ j : Fin m, μP j = ∑ i : Fin m, ((1 - r) * μP i + r * μM i) * Kp i j)
    (hstatM : ∀ j : Fin m, μM j = ∑ i : Fin m, ((1 - r) * μM i + r * μP i) * Km i j)
    (embP embM : ℕ → Fin m)
    (hembP_inj : ∀ i j, 1 ≤ i → i ≤ Np → 1 ≤ j → j ≤ Np → embP i = embP j → i = j)
    (hembM_inj : ∀ i j, 1 ≤ i → i ≤ Nm → 1 ≤ j → j ≤ Nm → embM i = embM j → i = j)
    (hfp_arm : ∀ k, 1 ≤ k → k ≤ Np → 1 ≤ fp (embP k))
    (hfm_arm : ∀ k, 1 ≤ k → k ≤ Nm → 1 ≤ fm (embM k))
    (hKp_arm : ∀ k, 1 ≤ k → k ≤ Np →
      ∀ D : ℕ → ℝ, D 0 = 0 →
        ∑ j : Fin m, Kp (embP k) j *
            (∑ l ∈ Finset.Icc 1 Np, if j = embP l then D l else 0) =
          (1 - c.p * armP.v k - (if k < Np then c.q * armP.u k else 0)) * D k +
          c.p * armP.v k * D (k - 1) +
          (if k < Np then c.q * armP.u k * D (k + 1) else 0))
    (hKm_arm : ∀ k, 1 ≤ k → k ≤ Nm →
      ∀ D : ℕ → ℝ, D 0 = 0 →
        ∑ j : Fin m, Km (embM k) j *
            (∑ l ∈ Finset.Icc 1 Nm, if j = embM l then D l else 0) =
          (1 - c.p * armM.v k - (if k < Nm then c.q * armM.u k else 0)) * D k +
          c.p * armM.v k * D (k - 1) +
          (if k < Nm then c.q * armM.u k * D (k + 1) else 0))
    {nP nM : ℕ} (hnP1 : 1 ≤ nP) (hnPN : nP ≤ Np) (hnM1 : 1 ≤ nM) (hnMN : nM ≤ Nm) :
    (r / (2 * (1 - r))) *
        ((∑ k ∈ Finset.Icc nP Np, μM (embP k)) * (armP.discountTime r nP - 1) +
         (∑ k ∈ Finset.Icc nM Nm, μP (embM k)) * (armM.discountTime r nM - 1)) ≤
      (1 / 2) * ((∑ i : Fin m, μP i * fp i) + (∑ i : Fin m, μM i * fm i)) := by
  have hP := wrong_arm_occupation_one_side hr0 hr1 armP Kp hKp_nn μP μM fp hμP_nn hμM_nn hfp_nn
    hstatP embP hembP_inj hfp_arm hKp_arm hnP1 hnPN
  have hM := wrong_arm_occupation_one_side hr0 hr1 armM Km hKm_nn μM μP fm hμM_nn hμP_nn hfm_nn
    hstatM embM hembM_inj hfm_arm hKm_arm hnM1 hnMN
  have hL : (r / (2 * (1 - r))) *
        ((∑ k ∈ Finset.Icc nP Np, μM (embP k)) * (armP.discountTime r nP - 1) +
         (∑ k ∈ Finset.Icc nM Nm, μP (embM k)) * (armM.discountTime r nM - 1)) =
      (1 / 2) * ((r / (1 - r)) * (∑ k ∈ Finset.Icc nP Np, μM (embP k)) * (armP.discountTime r nP - 1) +
        (r / (1 - r)) * (∑ k ∈ Finset.Icc nM Nm, μP (embM k)) * (armM.discountTime r nM - 1)) := by
    rw [mul_comm (2 : ℝ) (1 - r), ← div_div]
    ring
  linarith

end RareSwitchingTracking

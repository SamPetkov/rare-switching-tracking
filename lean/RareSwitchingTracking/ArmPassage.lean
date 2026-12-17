import Mathlib.Algebra.Field.GeomSum
import Mathlib.Order.Interval.Finset.Nat
import RareSwitchingTracking.Parameters

/-!
# Sharp passage time for an inhomogeneous observation-driven arm (Section 7)

Formalizes **Theorem 19 (`thm:arm`)** in full:
- exact first-step recurrence, uniqueness, and interval-product expansion (eq. (8) / `eq:interval`),
- exact exponential reparameterization and individual-rate control `T_n ≥ 1 / (p v_i)`,
- length-`k` window counting and Jensen lower bound (eq. (9) / `eq:jensen`),
- subcritical passage lower bound (`b < 2a`, eq. (7) / `eq:passage`),
- supercritical divergence (`b ≥ 2a`, `T_n / n → ∞`),
- exact homogeneous closed-form sharpness identity (`u_i = 1, v_i = λ`, line 868).
-/

namespace RareSwitchingTracking

/-- An inhomogeneous observation-driven arm of length `n ≥ 1` with outward acceptances
`u 0, …, u (n - 1) ∈ (0, 1]` and inward acceptances `v 1, …, v n ∈ (0, 1]` (Section 7). -/
structure InhomogeneousArm (c : Channel) (n : ℕ) where
  hn : 1 ≤ n
  u : ℕ → ℝ
  v : ℕ → ℝ
  hu_pos : ∀ i < n, 0 < u i
  hu_le : ∀ i < n, u i ≤ 1
  hv_pos : ∀ i, 1 ≤ i → i ≤ n → 0 < v i
  hv_le : ∀ i, 1 ≤ i → i ≤ n → v i ≤ 1

namespace InhomogeneousArm

variable {c : Channel} {n : ℕ}

/-- Per-edge log-likelihood increment `β_l = a + log u_{l-1} - log v_l` for `1 ≤ l ≤ n`. -/
noncomputable def beta (arm : InhomogeneousArm c n) (l : ℕ) : ℝ :=
  c.a + Real.log (arm.u (l - 1)) - Real.log (arm.v l)

/-- Total arm log-ratio `Ξ_n = ∑_{l=1}^n β_l` (Section 7, eq. line 799). -/
noncomputable def Xi (arm : InhomogeneousArm c n) : ℝ :=
  ∑ l ∈ Finset.Icc 1 n, arm.beta l

lemma exp_beta (arm : InhomogeneousArm c n) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    Real.exp (arm.beta l) = c.p * arm.u (l - 1) / (c.q * arm.v l) := by
  unfold beta
  have hu : 0 < arm.u (l - 1) := arm.hu_pos (l - 1) (by omega)
  have hv : 0 < arm.v l := arm.hv_pos l hl1 hln
  rw [Real.exp_sub, Real.exp_add, c.exp_a, Real.exp_log hu, Real.exp_log hv]
  unfold Channel.R
  field_simp [c.q_pos.ne', hv.ne'] <;> ring

lemma exp_Xi (arm : InhomogeneousArm c n) :
    Real.exp arm.Xi = ∏ l ∈ Finset.Icc 1 n, (c.p * arm.u (l - 1) / (c.q * arm.v l)) := by
  unfold Xi
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro l hl
  have h := Finset.mem_Icc.mp hl
  exact arm.exp_beta h.1 h.2

/-- Exact interval summand `(q^{j-i} / p^{j-i+1}) (∏_{l=i}^{j-1} u_l) / (∏_{l=i}^j v_l)`
from eq. (8) (`eq:interval`). -/
noncomputable def intervalTerm (arm : InhomogeneousArm c n) (i j : ℕ) : ℝ :=
  (c.q ^ (j - i) / c.p ^ (j - i + 1)) *
    ((∏ l ∈ Finset.Ico i j, arm.u l) / (∏ l ∈ Finset.Icc i j, arm.v l))

lemma intervalTerm_pos (arm : InhomogeneousArm c n) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    0 < arm.intervalTerm i j := by
  unfold intervalTerm
  have h1 : 0 < c.q ^ (j - i) := pow_pos c.q_pos _
  have h2 : 0 < c.p ^ (j - i + 1) := pow_pos c.p_pos _
  have h3 : 0 < ∏ l ∈ Finset.Ico i j, arm.u l :=
    Finset.prod_pos fun l hl => arm.hu_pos l (by have := Finset.mem_Ico.mp hl; omega)
  have h4 : 0 < ∏ l ∈ Finset.Icc i j, arm.v l :=
    Finset.prod_pos fun l hl => by
      have := Finset.mem_Icc.mp hl
      exact arm.hv_pos l (by omega) (by omega)
  positivity

lemma intervalTerm_diag (arm : InhomogeneousArm c n) (i : ℕ) :
    arm.intervalTerm i i = 1 / (c.p * arm.v i) := by
  unfold intervalTerm
  simp only [Nat.sub_self, pow_zero, zero_add, pow_one, Finset.Ico_self, Finset.prod_empty,
    Finset.Icc_self, Finset.prod_singleton]
  ring

lemma intervalTerm_step (arm : InhomogeneousArm c n) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    arm.intervalTerm i j = (c.q * arm.u i / (c.p * arm.v i)) * arm.intervalTerm (i + 1) j := by
  unfold intervalTerm
  have hsub : j - i = (j - (i + 1)) + 1 := by omega
  have hIco : Finset.Ico i j = insert i (Finset.Ico (i + 1) j) := by
    ext l
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hIco_not : i ∉ Finset.Ico (i + 1) j := by
    simp only [Finset.mem_Ico]
    omega
  have hIcc : Finset.Icc i j = insert i (Finset.Icc (i + 1) j) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hIcc_not : i ∉ Finset.Icc (i + 1) j := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsub, pow_succ, show j - (i + 1) + 1 + 1 = (j - (i + 1) + 1) + 1 by omega, pow_succ,
    hIco, Finset.prod_insert hIco_not, hIcc, Finset.prod_insert hIcc_not]
  have hp : c.p ≠ 0 := c.p_pos.ne'
  have hv : arm.v i ≠ 0 := (arm.hv_pos i hi (by omega)).ne'
  have hp_pow : c.p ^ (j - (i + 1) + 1) ≠ 0 := (pow_pos c.p_pos _).ne'
  have hv_prod : (∏ l ∈ Finset.Icc (i + 1) j, arm.v l) ≠ 0 :=
    (Finset.prod_pos fun l hl => by
      have := Finset.mem_Icc.mp hl
      exact arm.hv_pos l (by omega) (by omega)).ne'
  field_simp <;> ring

/-- Step difference `d_i = ∑_{j=i}^n intervalTerm(i, j)` for `1 ≤ i ≤ n`. -/
noncomputable def stepDiff (arm : InhomogeneousArm c n) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc i n, arm.intervalTerm i j

/-- Opposite-sign mean hitting time of zero from state `k ∈ {0, …, n}`. -/
noncomputable def hittingTime (arm : InhomogeneousArm c n) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, arm.stepDiff i

/-- Endpoint mean hitting time `T_n = t_n`. -/
noncomputable def endpointTime (arm : InhomogeneousArm c n) : ℝ :=
  arm.hittingTime n

lemma hittingTime_zero (arm : InhomogeneousArm c n) : arm.hittingTime 0 = 0 := by
  unfold hittingTime
  simp

lemma hittingTime_step (arm : InhomogeneousArm c n) {i : ℕ} (hi : 1 ≤ i) :
    arm.hittingTime i - arm.hittingTime (i - 1) = arm.stepDiff i := by
  unfold hittingTime
  have hIcc : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : i ∉ Finset.Icc 1 (i - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnot]
  ring

/-- `stepDiff` solves the exact first-step recurrence (Section 7, line 821). -/
lemma stepDiff_top (arm : InhomogeneousArm c n) :
    c.p * arm.v n * arm.stepDiff n = 1 := by
  unfold stepDiff
  rw [Finset.Icc_self, Finset.sum_singleton, arm.intervalTerm_diag n]
  have hp : c.p ≠ 0 := c.p_pos.ne'
  have hv : arm.v n ≠ 0 := (arm.hv_pos n arm.hn le_rfl).ne'
  field_simp <;> ring

lemma stepDiff_rec (arm : InhomogeneousArm c n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    c.p * arm.v i * arm.stepDiff i - c.q * arm.u i * arm.stepDiff (i + 1) = 1 := by
  unfold stepDiff
  have hIcc : Finset.Icc i n = insert i (Finset.Icc (i + 1) n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : i ∉ Finset.Icc (i + 1) n := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnot, arm.intervalTerm_diag i]
  have hsum : ∑ j ∈ Finset.Icc (i + 1) n, arm.intervalTerm i j =
      (c.q * arm.u i / (c.p * arm.v i)) * ∑ j ∈ Finset.Icc (i + 1) n, arm.intervalTerm (i + 1) j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_Icc.mp hj
    exact arm.intervalTerm_step hi1 (by omega) h.2
  rw [hsum]
  have hp : c.p ≠ 0 := c.p_pos.ne'
  have hv : arm.v i ≠ 0 := (arm.hv_pos i hi1 hin.le).ne'
  field_simp <;> ring

/-- Uniqueness of the first-step hitting-time recurrence on `{0, …, n}`. -/
theorem hittingTime_unique (arm : InhomogeneousArm c n) (t : ℕ → ℝ)
    (ht0 : t 0 = 0)
    (ht_rec : ∀ i, 1 ≤ i → i < n →
      c.p * arm.v i * (t i - t (i - 1)) - c.q * arm.u i * (t (i + 1) - t i) = 1)
    (ht_top : c.p * arm.v n * (t n - t (n - 1)) = 1) :
    ∀ k ≤ n, t k = arm.hittingTime k := by
  have hdiff : ∀ d : ℕ, d < n → t (n - d) - t (n - d - 1) = arm.stepDiff (n - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have h1 := arm.stepDiff_top
      have hpos : c.p * arm.v n ≠ 0 := (mul_pos c.p_pos (arm.hv_pos n arm.hn le_rfl)).ne'
      exact mul_left_cancel₀ hpos (ht_top.trans h1.symm)
    | succ d ih =>
      intro hd
      let i := n - (d + 1)
      have hi1 : 1 ≤ i := by dsimp only [i]; omega
      have hin : i < n := by dsimp only [i]; omega
      have hi_next : i + 1 = n - d := by dsimp only [i]; omega
      have hnext := ih (by omega)
      have hsub_next : n - d - 1 = i := by omega
      rw [hsub_next, ← hi_next] at hnext
      have h1 := ht_rec i hi1 hin
      have h2 := arm.stepDiff_rec hi1 hin
      rw [hnext] at h1
      have hpos : c.p * arm.v i ≠ 0 := (mul_pos c.p_pos (arm.hv_pos i hi1 hin.le)).ne'
      apply mul_left_cancel₀ hpos
      linarith
  intro k hk
  induction k with
  | zero =>
    rw [ht0, arm.hittingTime_zero]
  | succ k ih =>
    have hstep_t := hdiff (n - (k + 1)) (by omega)
    have heq : n - (n - (k + 1)) = k + 1 := by omega
    rw [heq, Nat.add_sub_cancel] at hstep_t
    have hstep_arm := arm.hittingTime_step (i := k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep_arm
    have hk_eq := ih (by omega)
    linarith

/-- **Exact interval expansion** (eq. (8) / `eq:interval`). -/
theorem endpointTime_eq_interval_sum (arm : InhomogeneousArm c n) :
    arm.endpointTime = ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc i n, arm.intervalTerm i j :=
  rfl

/-- Exact exponential reparameterization of each interval summand (Section 7, line 832). -/
theorem intervalTerm_reparam (arm : InhomogeneousArm c n) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    arm.intervalTerm i j =
      (1 / (c.p * arm.u (i - 1))) *
        Real.exp ((∑ l ∈ Finset.Icc i j, arm.beta l) - c.a * (2 * ((j - i + 1 : ℕ) : ℝ) - 1)) := by
  have hu0 : 0 < arm.u (i - 1) := arm.hu_pos (i - 1) (by omega)
  have hprod_beta : Real.exp (∑ l ∈ Finset.Icc i j, arm.beta l) =
      ∏ l ∈ Finset.Icc i j, (c.p * arm.u (l - 1) / (c.q * arm.v l)) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro l hl
    have h := Finset.mem_Icc.mp hl
    exact arm.exp_beta (by omega) (by omega)
  have hcard : (Finset.Icc i j).card = j - i + 1 := by
    rw [Nat.card_Icc]
    omega
  have hprod_split :
      ∏ l ∈ Finset.Icc i j, (c.p * arm.u (l - 1) / (c.q * arm.v l)) =
        (c.p / c.q) ^ (j - i + 1) * arm.u (i - 1) *
          ((∏ l ∈ Finset.Ico i j, arm.u l) / (∏ l ∈ Finset.Icc i j, arm.v l)) := by
    have h1 : ∏ l ∈ Finset.Icc i j, (c.p * arm.u (l - 1) / (c.q * arm.v l)) =
        (∏ _l ∈ Finset.Icc i j, (c.p / c.q)) *
        ((∏ l ∈ Finset.Icc i j, arm.u (l - 1)) / (∏ l ∈ Finset.Icc i j, arm.v l)) := by
      rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro l _
      ring
    rw [h1, Finset.prod_const, hcard]
    have hu_shift : ∏ l ∈ Finset.Icc i j, arm.u (l - 1) =
        arm.u (i - 1) * ∏ l ∈ Finset.Ico i j, arm.u l := by
      have hIcc : Finset.Icc i j = insert i (Finset.Icc (i + 1) j) := by
        ext l
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : i ∉ Finset.Icc (i + 1) j := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert hnot]
      congr 1
      refine Finset.prod_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
      · intro l hl
        have := Finset.mem_Icc.mp hl
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro l1 hl1 l2 hl2 heq
        have := (Finset.mem_Icc.mp hl1).1
        have := (Finset.mem_Icc.mp hl2).1
        omega
      · intro m hm
        have := Finset.mem_Ico.mp hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l _
        rfl
    rw [hu_shift]
    ring
  have hexp_a : Real.exp (-(c.a * (2 * ((j - i + 1 : ℕ) : ℝ) - 1))) =
      (c.q / c.p) ^ (2 * (j - i + 1) - 1) := by
    have hnat : 2 * ((j - i + 1 : ℕ) : ℝ) - 1 = ((2 * (j - i + 1) - 1 : ℕ) : ℝ) := by
      have hge : 1 ≤ 2 * (j - i + 1) := by omega
      rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hnat, ← neg_mul, mul_comm (-c.a), Real.exp_nat_mul, c.exp_neg_a]
  rw [sub_eq_add_neg, Real.exp_add, hprod_beta, hprod_split, hexp_a]
  unfold intervalTerm
  have hpow_comb : (c.p / c.q) ^ (j - i + 1) * (c.q / c.p) ^ (2 * (j - i + 1) - 1) =
      (c.q / c.p) ^ (j - i) := by
    have hexp_eq : 2 * (j - i + 1) - 1 = (j - i + 1) + (j - i) := by omega
    rw [hexp_eq, pow_add (c.q / c.p), ← mul_assoc, ← mul_pow]
    have hcancel : (c.p / c.q) * (c.q / c.p) = 1 := by
      field_simp [c.p_pos.ne', c.q_pos.ne'] <;> ring
    rw [hcancel, one_pow, one_mul]
  have hp_ne : c.p ≠ 0 := c.p_pos.ne'
  have hq_ne : c.q ≠ 0 := c.q_pos.ne'
  have hu_ne : arm.u (i - 1) ≠ 0 := hu0.ne'
  have hstep : (1 / (c.p * arm.u (i - 1))) *
      ((c.p / c.q) ^ (j - i + 1) * arm.u (i - 1) *
        ((∏ l ∈ Finset.Ico i j, arm.u l) / (∏ l ∈ Finset.Icc i j, arm.v l)) *
        (c.q / c.p) ^ (2 * (j - i + 1) - 1)) =
      (1 / c.p) * ((c.p / c.q) ^ (j - i + 1) * (c.q / c.p) ^ (2 * (j - i + 1) - 1)) *
        ((∏ l ∈ Finset.Ico i j, arm.u l) / (∏ l ∈ Finset.Icc i j, arm.v l)) := by
    field_simp <;> ring
  rw [hstep, hpow_comb, div_pow, pow_succ]
  have hp_pow : c.p ^ (j - i) ≠ 0 := (pow_pos c.p_pos _).ne'
  field_simp <;> ring

lemma intervalTerm_ge_exp (arm : InhomogeneousArm c n) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    (1 / c.p) *
        Real.exp ((∑ l ∈ Finset.Icc i j, arm.beta l) - c.a * (2 * ((j - i + 1 : ℕ) : ℝ) - 1)) ≤
      arm.intervalTerm i j := by
  rw [arm.intervalTerm_reparam hi hij hj]
  have hu0 : 0 < arm.u (i - 1) := arm.hu_pos (i - 1) (by omega)
  have hu1 : arm.u (i - 1) ≤ 1 := arm.hu_le (i - 1) (by omega)
  have h1 : 1 / c.p ≤ 1 / (c.p * arm.u (i - 1)) :=
    div_le_div_of_nonneg_left zero_le_one (mul_pos c.p_pos hu0) (by nlinarith [c.p_pos])
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Individual-rate control `1 / (p v_i) ≤ T_n` (Section 7, line 836). -/
lemma endpointTime_ge_inv_pv (arm : InhomogeneousArm c n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    1 / (c.p * arm.v i) ≤ arm.endpointTime := by
  rw [arm.endpointTime_eq_interval_sum]
  have hi_mem : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi1, hin⟩
  have hii_mem : i ∈ Finset.Icc i n := Finset.mem_Icc.mpr ⟨le_rfl, hin⟩
  have h1 : arm.intervalTerm i i ≤ ∑ j ∈ Finset.Icc i n, arm.intervalTerm i j :=
    Finset.single_le_sum
      (fun j hj => (arm.intervalTerm_pos hi1 (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le)
      hii_mem
  have h2 : ∑ j ∈ Finset.Icc i n, arm.intervalTerm i j ≤
      ∑ i' ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc i' n, arm.intervalTerm i' j :=
    Finset.single_le_sum
      (fun i' hi' => Finset.sum_nonneg fun j hj =>
        (arm.intervalTerm_pos (Finset.mem_Icc.mp hi').1
          (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le)
      hi_mem
  rw [arm.intervalTerm_diag i] at h1
  exact le_trans h1 h2

lemma endpointTime_pos (arm : InhomogeneousArm c n) : 0 < arm.endpointTime := by
  have h := arm.endpointTime_ge_inv_pv le_rfl arm.hn
  have hpos : 0 < 1 / (c.p * arm.v 1) :=
    div_pos one_pos (mul_pos c.p_pos (arm.hv_pos 1 le_rfl arm.hn))
  exact lt_of_lt_of_le hpos h

/-- Uniform upper bound on every `β_l`: `β_l ≤ max 0 (a + log (p T_n))` (Section 7, line 839). -/
lemma beta_le_max_log_endpointTime (arm : InhomogeneousArm c n) {l : ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n) :
    arm.beta l ≤ max 0 (c.a + Real.log (c.p * arm.endpointTime)) := by
  apply le_trans _ (le_max_right 0 _)
  unfold beta
  have hu_le : Real.log (arm.u (l - 1)) ≤ 0 :=
    Real.log_nonpos (arm.hu_pos (l - 1) (by omega)).le (arm.hu_le (l - 1) (by omega))
  have hv_pos : 0 < arm.v l := arm.hv_pos l hl1 hln
  have hinv_le : 1 / arm.v l ≤ c.p * arm.endpointTime := by
    have h := arm.endpointTime_ge_inv_pv hl1 hln
    have hmul := mul_le_mul_of_nonneg_left h c.p_pos.le
    have hlhs : c.p * (1 / (c.p * arm.v l)) = 1 / arm.v l := by
      field_simp [c.p_pos.ne', hv_pos.ne'] <;> ring
    linarith
  have hlog_le : -Real.log (arm.v l) ≤ Real.log (c.p * arm.endpointTime) := by
    have h1 : -Real.log (arm.v l) = Real.log (1 / arm.v l) := by
      rw [one_div, Real.log_inv]
    rw [h1]
    exact Real.log_le_log (one_div_pos.mpr hv_pos) hinv_le
  linarith

/-- Length-`k` window-counting lower bound (Section 7, line 846):
for any `1 ≤ k ≤ n` and any `M ≥ 0` bounding `β_l ≤ M`,
`∑_{i=1}^{n-k+1} ∑_{l=i}^{i+k-1} β_l ≥ k Ξ_n - k(k-1) M`. -/
lemma window_sum_beta_ge (arm : InhomogeneousArm c n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {M : ℝ} (hM : ∀ l, 1 ≤ l → l ≤ n → arm.beta l ≤ M) :
    (k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M ≤
      ∑ i ∈ Finset.Icc 1 (n - k + 1), ∑ l ∈ Finset.Icc i (i + k - 1), arm.beta l := by
  let mult : ℕ → ℕ := fun l =>
    ((Finset.Icc 1 (n - k + 1)).filter fun i => i ≤ l ∧ l ≤ i + k - 1).card
  have hswap : ∀ f : ℕ → ℝ,
      ∑ i ∈ Finset.Icc 1 (n - k + 1), ∑ l ∈ Finset.Icc i (i + k - 1), f l =
        ∑ l ∈ Finset.Icc 1 n, (mult l : ℝ) * f l := by
    intro f
    have h1 : ∀ i ∈ Finset.Icc 1 (n - k + 1),
        ∑ l ∈ Finset.Icc i (i + k - 1), f l =
          ∑ l ∈ Finset.Icc 1 n, if i ≤ l ∧ l ≤ i + k - 1 then f l else 0 := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      rw [← Finset.sum_filter]
      congr 1
      ext l
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hmult_le : ∀ l, mult l ≤ k := by
    intro l
    dsimp only [mult]
    have hsub : ((Finset.Icc 1 (n - k + 1)).filter fun i => i ≤ l ∧ l ≤ i + k - 1) ⊆
        Finset.Ico (l + 1 - k) (l + 1) := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    calc ((Finset.Icc 1 (n - k + 1)).filter fun i => i ≤ l ∧ l ≤ i + k - 1).card
        ≤ (Finset.Ico (l + 1 - k) (l + 1)).card := Finset.card_le_card hsub
      _ = (l + 1) - (l + 1 - k) := Nat.card_Ico _ _
      _ ≤ k := by omega
  have hsum_mult : ∑ l ∈ Finset.Icc 1 n, (mult l : ℝ) = (k : ℝ) * ((n - k + 1 : ℕ) : ℝ) := by
    have h := hswap (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h
    have hlen : ∀ i ∈ Finset.Icc 1 (n - k + 1), (i + k - 1 + 1 - i : ℕ) = k := by
      intro i _; omega
    have hcast : ∑ i ∈ Finset.Icc 1 (n - k + 1), (((i + k - 1 + 1 - i : ℕ) : ℝ)) =
        ((n - k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [hlen i hi]]
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : n - k + 1 + 1 - 1 = n - k + 1 := by omega
      rw [this]
    linarith
  have hsum_omit : ∑ l ∈ Finset.Icc 1 n, ((k : ℝ) - (mult l : ℝ)) =
      (k : ℝ) * ((k : ℝ) - 1) := by
    rw [Finset.sum_sub_distrib, hsum_mult]
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have h1 : n + 1 - 1 = n := by omega
    rw [h1, Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
    ring
  rw [hswap arm.beta]
  have homit_le : ∑ l ∈ Finset.Icc 1 n, ((k : ℝ) - (mult l : ℝ)) * arm.beta l ≤
      (k : ℝ) * ((k : ℝ) - 1) * M := by
    calc ∑ l ∈ Finset.Icc 1 n, ((k : ℝ) - (mult l : ℝ)) * arm.beta l
        ≤ ∑ l ∈ Finset.Icc 1 n, ((k : ℝ) - (mult l : ℝ)) * M := by
          apply Finset.sum_le_sum
          intro l hl
          have h := Finset.mem_Icc.mp hl
          have hnn : 0 ≤ (k : ℝ) - (mult l : ℝ) := by
            have : (mult l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmult_le l
            linarith
          exact mul_le_mul_of_nonneg_left (hM l h.1 h.2) hnn
      _ = (∑ l ∈ Finset.Icc 1 n, ((k : ℝ) - (mult l : ℝ))) * M := (Finset.sum_mul _ _ _).symm
      _ = (k : ℝ) * ((k : ℝ) - 1) * M := by rw [hsum_omit]
  have hdecomp : ∑ l ∈ Finset.Icc 1 n, (mult l : ℝ) * arm.beta l =
      (k : ℝ) * arm.Xi - ∑ l ∈ Finset.Icc 1 n, ((k : ℝ) - (mult l : ℝ)) * arm.beta l := by
    unfold Xi
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  linarith

/-- **Jensen passage lower bound** (eq. (9) / `eq:jensen`):
for every `1 ≤ K ≤ n` and every `M` with `∀ l ∈ [1, n], β_l ≤ M`,
`T_n ≥ ∑_{k=1}^K ((n - k + 1) / p) exp(-a(2k - 1) + (k Ξ_n - k(k - 1) M) / (n - k + 1))`. -/
theorem endpointTime_jensen_lower (arm : InhomogeneousArm c n) {K : ℕ}
    (hK1 : 1 ≤ K) (hKn : K ≤ n) {M : ℝ} (hM : ∀ l, 1 ≤ l → l ≤ n → arm.beta l ≤ M) :
    ∑ k ∈ Finset.Icc 1 K,
        (((n - k + 1 : ℕ) : ℝ) / c.p) *
          Real.exp (-c.a * (2 * (k : ℝ) - 1) +
            ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ)) ≤
      arm.endpointTime := by
  -- Group interval pairs `(i, j)` by length `k = j - i + 1` and restrict to `k ≤ K`.
  have hgroup : ∑ k ∈ Finset.Icc 1 K, ∑ i ∈ Finset.Icc 1 (n - k + 1),
        arm.intervalTerm i (i + k - 1) ≤ arm.endpointTime := by
    rw [arm.endpointTime_eq_interval_sum]
    have hinner : ∀ k ∈ Finset.Icc 1 K,
        ∑ i ∈ Finset.Icc 1 (n - k + 1), arm.intervalTerm i (i + k - 1) =
          ∑ i ∈ Finset.Icc 1 n, if i + k - 1 ≤ n then arm.intervalTerm i (i + k - 1) else 0 := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    rw [← Finset.sum_filter]
    have hbij : ∑ k ∈ (Finset.Icc 1 K).filter (fun k => i + k - 1 ≤ n),
          arm.intervalTerm i (i + k - 1) =
        ∑ j ∈ (Finset.Icc i n).filter (fun j => j - i + 1 ≤ K), arm.intervalTerm i j := by
      refine Finset.sum_bij (fun k _ => i + k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have h := Finset.mem_filter.mp hk
        have hkI := Finset.mem_Icc.mp h.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h.2⟩, by omega⟩
      · intro k1 hk1 k2 hk2 heq
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk1).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk2).1
        omega
      · intro j hj
        have h := Finset.mem_filter.mp hj
        have hjI := Finset.mem_Icc.mp h.1
        refine ⟨j - i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h.2⟩, by omega⟩,
          by omega⟩
      · intro k _
        rfl
    rw [hbij]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro j hj _
    have hj' := Finset.mem_Icc.mp hj
    exact (arm.intervalTerm_pos hi'.1 hj'.1 hj'.2).le
  refine le_trans ?_ hgroup
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  have hkn : k ≤ n := le_trans hk'.2 hKn
  have hm_pos : 0 < ((n - k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k + 1 by omega)
  let s := Finset.Icc 1 (n - k + 1)
  have hs_card : (s.card : ℝ) = ((n - k + 1 : ℕ) : ℝ) := by
    dsimp only [s]
    rw [Nat.card_Icc]
    have : n - k + 1 + 1 - 1 = n - k + 1 := by omega
    rw [this]
  have hw_sum : ∑ _i ∈ s, (1 / ((n - k + 1 : ℕ) : ℝ)) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, hs_card]
    field_simp [hm_pos.ne'] <;> ring
  have hjensen := exp_sum_le s
    (fun _ => 1 / ((n - k + 1 : ℕ) : ℝ))
    (fun i => (∑ l ∈ Finset.Icc i (i + k - 1), arm.beta l) - c.a * (2 * (k : ℝ) - 1))
    (fun _ _ => by positivity)
    hw_sum
  have havg_ge : -c.a * (2 * (k : ℝ) - 1) +
      ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ) ≤
      ∑ i ∈ s, (1 / ((n - k + 1 : ℕ) : ℝ)) *
        ((∑ l ∈ Finset.Icc i (i + k - 1), arm.beta l) - c.a * (2 * (k : ℝ) - 1)) := by
    have hwin := arm.window_sum_beta_ge hk'.1 hkn hM
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, hs_card]
    have h1 := mul_le_mul_of_nonneg_left hwin (show 0 ≤ 1 / ((n - k + 1 : ℕ) : ℝ) by positivity)
    have hL : 1 / ((n - k + 1 : ℕ) : ℝ) *
        ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) =
        ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ) := by ring
    have hR : 1 / ((n - k + 1 : ℕ) : ℝ) *
        ((∑ i ∈ s, ∑ l ∈ Finset.Icc i (i + k - 1), arm.beta l) -
          ((n - k + 1 : ℕ) : ℝ) * (c.a * (2 * (k : ℝ) - 1))) =
        1 / ((n - k + 1 : ℕ) : ℝ) * (∑ i ∈ s, ∑ l ∈ Finset.Icc i (i + k - 1), arm.beta l) -
          c.a * (2 * (k : ℝ) - 1) := by
      field_simp [hm_pos.ne'] <;> ring
    linarith
  have hstep1 := le_trans (Real.exp_le_exp.mpr havg_ge) hjensen
  rw [← Finset.mul_sum] at hstep1
  have hmul := mul_le_mul_of_nonneg_left hstep1 (div_nonneg hm_pos.le c.p_pos.le)
  have hcancel : (((n - k + 1 : ℕ) : ℝ) / c.p) *
      (1 / ((n - k + 1 : ℕ) : ℝ) * ∑ i ∈ s,
        Real.exp ((∑ l ∈ Finset.Icc i (i + k - 1), arm.beta l) - c.a * (2 * (k : ℝ) - 1))) =
      ∑ i ∈ s, (1 / c.p) *
        Real.exp ((∑ l ∈ Finset.Icc i (i + k - 1), arm.beta l) - c.a * (2 * (k : ℝ) - 1)) := by
    rw [← Finset.mul_sum]
    field_simp [hm_pos.ne', c.p_pos.ne'] <;> ring
  rw [hcancel] at hmul
  refine le_trans hmul (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_Icc.mp hi
  have hlen : (i + k - 1) - i + 1 = k := by omega
  have hge := arm.intervalTerm_ge_exp (j := i + k - 1) hi'.1 (by omega) (by omega)
  rwa [hlen] at hge

/-- `K = 1` specialization used in Section 9 (line 1072):
`T_n / n ≥ (1 / p) exp(Ξ_n / n - a)`. -/
lemma endpointTime_div_ge_exp_one (arm : InhomogeneousArm c n) :
    (1 / c.p) * Real.exp (arm.Xi / (n : ℝ) - c.a) ≤ arm.endpointTime / (n : ℝ) := by
  have hn1 := arm.hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hJ := arm.endpointTime_jensen_lower le_rfl arm.hn
    (M := max 0 (c.a + Real.log (c.p * arm.endpointTime)))
    (fun l hl1 hln => arm.beta_le_max_log_endpointTime hl1 hln)
  rw [Finset.Icc_self, Finset.sum_singleton] at hJ
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at hJ
  have harg : -c.a * (2 * (1 : ℝ) - 1) +
      ((1 : ℝ) * arm.Xi - (1 : ℝ) * ((1 : ℝ) - 1) *
        max 0 (c.a + Real.log (c.p * arm.endpointTime))) / (n : ℝ) =
      arm.Xi / (n : ℝ) - c.a := by ring
  rw [Nat.cast_one, harg] at hJ
  rw [le_div_iff₀ hn_pos]
  have : (1 / c.p) * Real.exp (arm.Xi / (n : ℝ) - c.a) * (n : ℝ) =
      ((n : ℝ) / c.p) * Real.exp (arm.Xi / (n : ℝ) - c.a) := by ring
  linarith

end InhomogeneousArm

/-- Exact geometric sum identity for the finite-`K` passage sum (Section 7, line 863). -/
lemma arm_geom_sum_eq (c : Channel) {b : ℝ} (hb : b < 2 * c.a) (K : ℕ) :
    (1 / c.p) * ∑ k ∈ Finset.Icc 1 K, Real.exp ((k : ℝ) * b - c.a * (2 * (k : ℝ) - 1)) =
      (1 - Real.exp ((K : ℝ) * (b - 2 * c.a))) / (c.p * c.R * Real.exp (-b) - c.q) := by
  have hshift : ∑ k ∈ Finset.Icc 1 K, Real.exp ((k : ℝ) * b - c.a * (2 * (k : ℝ) - 1)) =
      Real.exp (b - c.a) * ∑ m ∈ Finset.range K, (Real.exp (b - 2 * c.a)) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k1 hk1 k2 hk2 heq
      have := (Finset.mem_Icc.mp hk1).1
      have := (Finset.mem_Icc.mp hk2).1
      omega
    · intro m hm
      have := Finset.mem_range.mp hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hk1, Nat.cast_one]
      congr 1
      ring
  have hlt1 : Real.exp (b - 2 * c.a) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hne1 : Real.exp (b - 2 * c.a) ≠ 1 := ne_of_lt hlt1
  rw [hshift, geom_sum_eq hne1, ← Real.exp_nat_mul]
  have hden_pos : 0 < c.p * c.R * Real.exp (-b) - c.q :=
    sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hb)
  have h1sub_pos : 0 < 1 - Real.exp (b - 2 * c.a) := sub_pos.mpr hlt1
  have hden_rel : c.p * (1 - Real.exp (b - 2 * c.a)) =
      Real.exp (b - c.a) * (c.p * c.R * Real.exp (-b) - c.q) := by
    have h1 : Real.exp (b - c.a) * Real.exp (-b) = c.q / c.p := by
      rw [← Real.exp_add]
      have : b - c.a + -b = -c.a := by ring
      rw [this, c.exp_neg_a]
    have h2 : Real.exp (b - c.a) * (c.p * c.R * Real.exp (-b)) = c.p := by
      calc Real.exp (b - c.a) * (c.p * c.R * Real.exp (-b))
          = c.p * c.R * (Real.exp (b - c.a) * Real.exp (-b)) := by ring
        _ = c.p * c.R * (c.q / c.p) := by rw [h1]
        _ = c.p := by unfold Channel.R; field_simp [c.p_pos.ne', c.q_pos.ne'] <;> ring
    have h3 : Real.exp (b - c.a) * c.q = c.p * Real.exp (b - 2 * c.a) := by
      have he : Real.exp (b - 2 * c.a) = Real.exp (b - c.a) * Real.exp (-c.a) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, c.exp_neg_a]
      field_simp [c.p_pos.ne'] <;> ring
    linarith
  have hsub_ne : Real.exp (b - 2 * c.a) - 1 ≠ 0 := sub_ne_zero.mpr hne1
  rw [show (Real.exp ((K : ℝ) * (b - 2 * c.a)) - 1) / (Real.exp (b - 2 * c.a) - 1) =
      (1 - Real.exp ((K : ℝ) * (b - 2 * c.a))) / (1 - Real.exp (b - 2 * c.a)) by
    field_simp [hsub_ne, h1sub_pos.ne'] <;> ring]
  have hmul_eq : (1 / c.p * (Real.exp (b - c.a) *
      ((1 - Real.exp ((K : ℝ) * (b - 2 * c.a))) / (1 - Real.exp (b - 2 * c.a))))) *
      (c.p * c.R * Real.exp (-b) - c.q) = 1 - Real.exp ((K : ℝ) * (b - 2 * c.a)) := by
    have hre : 1 / c.p * (Real.exp (b - c.a) *
        ((1 - Real.exp ((K : ℝ) * (b - 2 * c.a))) / (1 - Real.exp (b - 2 * c.a)))) *
        (c.p * c.R * Real.exp (-b) - c.q) =
        (1 - Real.exp ((K : ℝ) * (b - 2 * c.a))) *
        (Real.exp (b - c.a) * (c.p * c.R * Real.exp (-b) - c.q)) /
        (c.p * (1 - Real.exp (b - 2 * c.a))) := by
      field_simp [c.p_pos.ne', h1sub_pos.ne'] <;> ring
    rw [hre, ← hden_rel, mul_div_cancel_right₀ _ (mul_pos c.p_pos h1sub_pos).ne']
  exact (eq_div_iff hden_pos.ne').mpr hmul_eq

/-- **Theorem 19 (`thm:arm`, Part 1 — subcritical `b < 2a`, eq. (7) / `eq:passage`):**
if `n_m → ∞` and `Ξ_{n_m} / n_m → b < 2a`, then `liminf_{m → ∞} T_{n_m} / n_m ≥ 1 / (p R e^{-b} - q)`. -/
theorem arm_passage_subcritical (c : Channel) {b : ℝ} (hb : b < 2 * c.a)
    (nSeq : ℕ → ℕ) (arms : ∀ m, InhomogeneousArm c (nSeq m))
    (hn_top : ∀ N : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, N ≤ nSeq m)
    (hXi_lim : ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, |(arms m).Xi / (nSeq m : ℝ) - b| ≤ ε) :
    ∀ δ > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      1 / (c.p * c.R * Real.exp (-b) - c.q) - δ ≤ (arms m).endpointTime / (nSeq m : ℝ) := by
  intro δ hδ
  let L0 : ℝ := 1 / (c.p * c.R * Real.exp (-b) - c.q)
  have hL0_pos : 0 < L0 := div_pos one_pos (sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hb))
  -- Choose `K` large enough that `1 - exp(K(b - 2a)) ≥ 1 - δ / (3 L0)` and `K ≥ 1`.
  have hgap : 0 < 2 * c.a - b := sub_pos.mpr hb
  let K : ℕ := max 1 (Nat.ceil ((3 * L0 / δ) / (2 * c.a - b)) + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_ge : (3 * L0 / δ) / (2 * c.a - b) < (K : ℝ) := by
    have h1 : (Nat.ceil ((3 * L0 / δ) / (2 * c.a - b)) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 1 _
    have h2 : (3 * L0 / δ) / (2 * c.a - b) ≤ Nat.ceil ((3 * L0 / δ) / (2 * c.a - b)) :=
      Nat.le_ceil _
    linarith
  have hexpK_le : Real.exp ((K : ℝ) * (b - 2 * c.a)) ≤ δ / (3 * L0) := by
    have h1 : 3 * L0 / δ < (K : ℝ) * (2 * c.a - b) := by
      have := mul_lt_mul_of_pos_right hK_ge hgap
      rwa [div_mul_cancel₀ _ hgap.ne'] at this
    have h2 : 1 + (K : ℝ) * (2 * c.a - b) ≤ Real.exp ((K : ℝ) * (2 * c.a - b)) := by
      linarith [Real.add_one_le_exp ((K : ℝ) * (2 * c.a - b))]
    have h3 : 3 * L0 / δ < Real.exp ((K : ℝ) * (2 * c.a - b)) := by linarith
    have hneg : (K : ℝ) * (b - 2 * c.a) = -((K : ℝ) * (2 * c.a - b)) := by ring
    rw [hneg, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_lt_mul_of_pos_left h3 (show 0 < δ / (3 * L0) by positivity)
    have hcancel : δ / (3 * L0) * (3 * L0 / δ) = 1 := by field_simp [hδ.ne', hL0_pos.ne'] <;> ring
    linarith
  let SK : ℝ := (1 / c.p) * ∑ k ∈ Finset.Icc 1 K, Real.exp ((k : ℝ) * b - c.a * (2 * (k : ℝ) - 1))
  have hSK_eq : SK = (1 - Real.exp ((K : ℝ) * (b - 2 * c.a))) * L0 := by
    dsimp only [SK, L0]
    rw [arm_geom_sum_eq c hb K]
    ring
  have hSK_ge : L0 - δ / 3 ≤ SK := by
    rw [hSK_eq]
    have hmul := mul_le_mul_of_nonneg_right hexpK_le hL0_pos.le
    have hcancel : δ / (3 * L0) * L0 = δ / 3 := by field_simp [hL0_pos.ne'] <;> ring
    linarith
  have hSK_pos : 0 < SK := by
    rw [hSK_eq]
    apply mul_pos _ hL0_pos
    have : Real.exp ((K : ℝ) * (b - 2 * c.a)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < K by omega))
        (by linarith))
    linarith
  -- Choose a small multiplicative tolerance `γ ∈ (0, 1/2)` so `(1 - γ)^2 SK ≥ SK - δ / 2`.
  let γ : ℝ := min (1 / 4) (δ / (6 * SK))
  have hγ_pos : 0 < γ := lt_min (by linarith) (by positivity)
  have hγ_le4 : γ ≤ 1 / 4 := min_le_left _ _
  have hγ_SK : γ ≤ δ / (6 * SK) := min_le_right _ _
  -- Error budget in the exponent: choose `ε_exp > 0` with `1 - γ ≤ exp (-ε_exp)`.
  let ε_exp : ℝ := γ / 2
  have hε_exp : 0 < ε_exp := by positivity
  have hexp_ge_1sub : 1 - γ ≤ Real.exp (-ε_exp) := by
    have h1 := Real.add_one_le_exp (-ε_exp)
    dsimp only [ε_exp] at h1 ⊢
    linarith
  -- Split exponent error `ε_exp` across `Ξ/n - b`, `(n - k + 1)/n`, and `M/n`:
  let ε_b : ℝ := ε_exp / (3 * (K : ℝ))
  have hε_b : 0 < ε_b := by
    have : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    positivity
  obtain ⟨m1, hm1⟩ := hXi_lim ε_b hε_b
  -- Need `log (c.p * L0 * n) / n` small for large `n`.
  let K2 : ℝ := max 1 ((K : ℝ) * (K : ℝ))
  have hK2_pos : 0 < K2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨Xlog, _, hXlog⟩ := exists_log_div_lt (ε := ε_exp / (12 * K2)) (by positivity)
  let N_req : ℕ := max (2 * K + 2)
    (max (Nat.ceil ((K : ℝ) / γ) + 1)
      (max (Nat.ceil Xlog + 1)
        (max (Nat.ceil (12 * K2 * (|c.a| + |Real.log (c.p * L0)| + 1) / ε_exp) + 1)
          (Nat.ceil (6 * (K : ℝ) * (|b| + ε_b + 1) * (K : ℝ) / ε_exp) + 1))))
  obtain ⟨m2, hm2⟩ := hn_top N_req
  refine ⟨max m1 m2, fun m hm => ?_⟩
  have hm1' : m1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m := le_trans (le_max_right _ _) hm
  let n := nSeq m
  let arm := arms m
  have hn_ge : N_req ≤ n := hm2 m hm2'
  have hn_pos : 0 < (n : ℝ) := by
    have : 2 * K + 2 ≤ n := le_trans (le_max_left _ _) hn_ge
    exact_mod_cast (show 0 < n by omega)
  by_cases hbig : L0 ≤ arm.endpointTime / (n : ℝ)
  · linarith
  · push_neg at hbig
    -- Case `T_n / n < L0`: then `M_n ≤ max 0 (a + log(p L0 n))`, apply `endpointTime_jensen_lower`.
    have hTn_le : arm.endpointTime ≤ L0 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hbig |>.le
    let M : ℝ := max 0 (c.a + Real.log (c.p * L0 * (n : ℝ)))
    have hM_bound : ∀ l, 1 ≤ l → l ≤ n → arm.beta l ≤ M := by
      intro l hl1 hln
      have h1 := arm.beta_le_max_log_endpointTime hl1 hln
      refine le_trans h1 (max_le_max_left 0 ?_)
      have hlog : Real.log (c.p * arm.endpointTime) ≤ Real.log (c.p * L0 * (n : ℝ)) := by
        apply Real.log_le_log (mul_pos c.p_pos arm.endpointTime_pos)
        have := mul_le_mul_of_nonneg_left hTn_le c.p_pos.le
        linarith
      linarith
    have hK_le_n : K ≤ n := by
      have : 2 * K + 2 ≤ n := le_trans (le_max_left _ _) hn_ge
      omega
    have hJ := arm.endpointTime_jensen_lower hK1 hK_le_n hM_bound
    have hXi_near := hm1 m hm1'
    -- Bound each term `k ∈ [1, K]` cleanly from below by `(1 - γ) * (1 - γ) * n * exp(kb - a(2k-1)) / p`.
    have hM_div : 2 * K2 * M / (n : ℝ) ≤ ε_exp / 3 := by
      have hM_le : M ≤ (|c.a| + |Real.log (c.p * L0)| + 1) + Real.log (n : ℝ) := by
        dsimp only [M]
        apply max_le
        · have hlogn : 0 ≤ Real.log (n : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
          have h1 : 0 ≤ |c.a| := abs_nonneg _
          have h2 : 0 ≤ |Real.log (c.p * L0)| := abs_nonneg _
          linarith
        · rw [Real.log_mul (mul_pos c.p_pos hL0_pos).ne' hn_pos.ne']
          have h1 : c.a ≤ |c.a| := le_abs_self _
          have h2 : Real.log (c.p * L0) ≤ |Real.log (c.p * L0)| := le_abs_self _
          linarith
      have hX_le : Xlog ≤ (n : ℝ) := by
        have h1 : Nat.ceil Xlog + 1 ≤ n :=
          le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_ge
        have h2 : Xlog ≤ Nat.ceil Xlog := Nat.le_ceil _
        have h3 : (Nat.ceil Xlog : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      have hlog_div : Real.log (n : ℝ) / (n : ℝ) < ε_exp / (12 * K2) := hXlog (n : ℝ) hX_le
      have hconst_div : 2 * K2 * (|c.a| + |Real.log (c.p * L0)| + 1) / (n : ℝ) ≤ ε_exp / 6 := by
        have h1 : Nat.ceil (12 * K2 * (|c.a| + |Real.log (c.p * L0)| + 1) / ε_exp) + 1 ≤ n :=
          le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))) hn_ge
        have h2 : 12 * K2 * (|c.a| + |Real.log (c.p * L0)| + 1) / ε_exp ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le h1)
        rw [div_le_iff₀ hn_pos]
        have hmul := mul_le_mul_of_nonneg_left h2 hε_exp.le
        have hcancel : ε_exp * (12 * K2 * (|c.a| + |Real.log (c.p * L0)| + 1) / ε_exp) =
            12 * K2 * (|c.a| + |Real.log (c.p * L0)| + 1) := by field_simp [hε_exp.ne'] <;> ring
        linarith
      have hlog_part : 2 * K2 * (Real.log (n : ℝ) / (n : ℝ)) ≤ ε_exp / 6 := by
        have := mul_le_mul_of_nonneg_left hlog_div.le (by positivity : 0 ≤ 2 * K2)
        have hcancel : 2 * K2 * (ε_exp / (12 * K2)) = ε_exp / 6 := by field_simp [hK2_pos.ne'] <;> ring
        linarith
      have hsplit : 2 * K2 * M / (n : ℝ) ≤
          2 * K2 * (|c.a| + |Real.log (c.p * L0)| + 1) / (n : ℝ) +
          2 * K2 * (Real.log (n : ℝ) / (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ 2 * K2)
        have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
        have hrhs : 2 * K2 * ((|c.a| + |Real.log (c.p * L0)| + 1) + Real.log (n : ℝ)) / (n : ℝ) =
            2 * K2 * (|c.a| + |Real.log (c.p * L0)| + 1) / (n : ℝ) +
            2 * K2 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
        linarith
      linarith
    have hterm_ge : ∀ k ∈ Finset.Icc 1 K,
        (1 - γ) * (1 - γ) * (1 / c.p) * Real.exp ((k : ℝ) * b - c.a * (2 * (k : ℝ) - 1)) ≤
          (((n - k + 1 : ℕ) : ℝ) / c.p) *
            Real.exp (-c.a * (2 * (k : ℝ) - 1) +
              ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ)) /
            (n : ℝ) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hkn : k ≤ n := le_trans hk'.2 hK_le_n
      have hn_half : (n : ℝ) / 2 ≤ ((n - k + 1 : ℕ) : ℝ) := by
        have : 2 * K + 2 ≤ n := le_trans (le_max_left _ _) hn_ge
        have hsub : n ≤ 2 * (n - k + 1) := by omega
        have hcast : (n : ℝ) ≤ 2 * ((n - k + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
        linarith
      have hmk_pos : 0 < ((n - k + 1 : ℕ) : ℝ) := by linarith
      have hratio_ge : 1 - γ ≤ ((n - k + 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have hK_γ : (K : ℝ) / γ ≤ (n : ℝ) := by
          have h1 : Nat.ceil ((K : ℝ) / γ) + 1 ≤ n :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le h1)
        have hk_le_γn : (k : ℝ) ≤ γ * (n : ℝ) := by
          have h1 : (K : ℝ) ≤ γ * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hK_γ hγ_pos.le
            rwa [mul_div_cancel₀ _ hγ_pos.ne'] at this
          have h2 : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
          linarith
        have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
        linarith
      have hexp_arg : (k : ℝ) * b - ε_exp ≤
          ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ) := by
        -- Compare `k * Ξ / (n - k + 1)` with `k * Ξ / n`, and bound `k(k-1) M / (n - k + 1)`.
        have hXi_abs : |arm.Xi / (n : ℝ)| ≤ |b| + ε_b := by
          have h1 : arm.Xi / (n : ℝ) = b + (arm.Xi / (n : ℝ) - b) := by ring
          rw [h1]
          exact le_trans (abs_add_le _ _) (by linarith)
        have hXi_diff : |arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ)| ≤
            (|b| + ε_b) * (2 * (K : ℝ) / (n : ℝ)) := by
          have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
          have hdiff : arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ) =
              (arm.Xi / (n : ℝ)) * (((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ)) := by
            rw [hcast]
            have hne : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := by linarith
            field_simp [hn_pos.ne', hne] <;> ring
          rw [hdiff, abs_mul]
          have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
            linarith
          have hfac : |((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ)| ≤ 2 * (K : ℝ) / (n : ℝ) := by
            rw [abs_of_nonneg (div_nonneg hk1_nn hmk_pos.le)]
            have hk_le : (k : ℝ) - 1 ≤ (K : ℝ) := by
              have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
              linarith
            calc ((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ)
                ≤ (K : ℝ) / ((n : ℝ) / 2) := by
                  have h1 := div_le_div_of_nonneg_right hk_le hmk_pos.le
                  exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by linarith) hn_half)
              _ = 2 * (K : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne'] <;> ring
          exact mul_le_mul hXi_abs hfac (abs_nonneg _) (by positivity)
        have hpart1 : (k : ℝ) * (arm.Xi / (n : ℝ) - b) ≥ -(ε_exp / 3) := by
          have h1 : -(ε_b) ≤ arm.Xi / (n : ℝ) - b := (abs_le.mp hXi_near).1
          have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
          have hk_nn : 0 ≤ (k : ℝ) := by positivity
          have h2 : -(K : ℝ) * ε_b ≤ (k : ℝ) * (arm.Xi / (n : ℝ) - b) := by
            nlinarith only [h1, hk_le, hk_nn, hε_b]
          have h3 : (K : ℝ) * ε_b = ε_exp / 3 := by
            dsimp only [ε_b]
            have hKp : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
            field_simp [hKp] <;> ring
          linarith
        have hpart2 : (k : ℝ) * |arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ)| ≤
            ε_exp / 3 := by
          have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
          have h1 : (k : ℝ) * |arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ)| ≤
              (K : ℝ) * ((|b| + ε_b) * (2 * (K : ℝ) / (n : ℝ))) :=
            mul_le_mul hk_le hXi_diff (abs_nonneg _) (by positivity)
          have hN_big : 6 * (K : ℝ) * (|b| + ε_b + 1) * (K : ℝ) / ε_exp ≤ (n : ℝ) := by
            have hceil : Nat.ceil (6 * (K : ℝ) * (|b| + ε_b + 1) * (K : ℝ) / ε_exp) + 1 ≤ n :=
              le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _)))) hn_ge
            exact le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le hceil)
          have h2 : (K : ℝ) * ((|b| + ε_b) * (2 * (K : ℝ) / (n : ℝ))) ≤ ε_exp / 3 := by
            have hmul := mul_le_mul_of_nonneg_left hN_big hε_exp.le
            have hcancel : ε_exp * (6 * (K : ℝ) * (|b| + ε_b + 1) * (K : ℝ) / ε_exp) =
                6 * (K : ℝ) * (|b| + ε_b + 1) * (K : ℝ) := by field_simp [hε_exp.ne'] <;> ring
            rw [hcancel] at hmul
            have hKnn : 0 ≤ (K : ℝ) * (K : ℝ) := by positivity
            have hrew : (K : ℝ) * ((|b| + ε_b) * (2 * (K : ℝ) / (n : ℝ))) =
                (2 * (K : ℝ) * (|b| + ε_b) * (K : ℝ)) / (n : ℝ) := by ring
            rw [hrew, div_le_iff₀ hn_pos]
            have hdiff_k : 6 * (K : ℝ) * (|b| + ε_b + 1) * (K : ℝ) -
                6 * (K : ℝ) * (|b| + ε_b) * (K : ℝ) = 6 * ((K : ℝ) * (K : ℝ)) := by ring
            linarith only [hmul, hKnn, hdiff_k]
          exact le_trans h1 h2
        have hpart3 : (k : ℝ) * ((k : ℝ) - 1) * M / ((n - k + 1 : ℕ) : ℝ) ≤ ε_exp / 3 := by
          have hMnn : 0 ≤ M := le_max_left 0 _
          have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
            linarith
          have hkk_le : (k : ℝ) * ((k : ℝ) - 1) ≤ K2 := by
            have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
            have h1 : (k : ℝ) * ((k : ℝ) - 1) ≤ (K : ℝ) * (K : ℝ) := by
              nlinarith only [hk_le, hk1_nn, hk_nn]
            exact le_trans h1 (le_max_right 1 _)
          have hnum_le : (k : ℝ) * ((k : ℝ) - 1) * M ≤ K2 * M :=
            mul_le_mul_of_nonneg_right hkk_le hMnn
          calc (k : ℝ) * ((k : ℝ) - 1) * M / ((n - k + 1 : ℕ) : ℝ)
              ≤ K2 * M / ((n : ℝ) / 2) := by
                have h1 := div_le_div_of_nonneg_right hnum_le hmk_pos.le
                exact le_trans h1 (div_le_div_of_nonneg_left (mul_nonneg hK2_pos.le hMnn)
                  (by linarith) hn_half)
            _ = 2 * K2 * M / (n : ℝ) := by field_simp [hn_pos.ne'] <;> ring
            _ ≤ ε_exp / 3 := hM_div
        have hrew : ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ) =
            (k : ℝ) * b + (k : ℝ) * (arm.Xi / (n : ℝ) - b) +
            (k : ℝ) * (arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ)) -
            (k : ℝ) * ((k : ℝ) - 1) * M / ((n - k + 1 : ℕ) : ℝ) := by ring
        have habs_lo : -|arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ)| ≤
            arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ) := neg_abs_le _
        have hmul_lo := mul_le_mul_of_nonneg_left habs_lo (by positivity : 0 ≤ (k : ℝ))
        linarith
      have hexp_ge : (1 - γ) * Real.exp ((k : ℝ) * b - c.a * (2 * (k : ℝ) - 1)) ≤
          Real.exp (-c.a * (2 * (k : ℝ) - 1) +
            ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ)) := by
        calc (1 - γ) * Real.exp ((k : ℝ) * b - c.a * (2 * (k : ℝ) - 1))
            ≤ Real.exp (-ε_exp) * Real.exp ((k : ℝ) * b - c.a * (2 * (k : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right hexp_ge_1sub (Real.exp_pos _).le
          _ = Real.exp (-c.a * (2 * (k : ℝ) - 1) + ((k : ℝ) * b - ε_exp)) := by
              rw [← Real.exp_add]
              congr 1
              ring
          _ ≤ Real.exp (-c.a * (2 * (k : ℝ) - 1) +
                ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
      have hcomb := mul_le_mul hratio_ge hexp_ge
        (mul_nonneg (by linarith only [hγ_le4]) (Real.exp_pos _).le)
        (div_nonneg hmk_pos.le hn_pos.le)
      have hdiv_p := div_le_div_of_nonneg_right hcomb c.p_pos.le
      have hL : (1 - γ) * ((1 - γ) * Real.exp ((k : ℝ) * b - c.a * (2 * (k : ℝ) - 1))) / c.p =
          (1 - γ) * (1 - γ) * (1 / c.p) * Real.exp ((k : ℝ) * b - c.a * (2 * (k : ℝ) - 1)) := by
        ring
      have hR : ((n - k + 1 : ℕ) : ℝ) / (n : ℝ) *
          Real.exp (-c.a * (2 * (k : ℝ) - 1) +
            ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ)) / c.p =
          (((n - k + 1 : ℕ) : ℝ) / c.p) *
          Real.exp (-c.a * (2 * (k : ℝ) - 1) +
            ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ)) /
          (n : ℝ) := by ring
      linarith only [hdiv_p, hL, hR]
    have hsum_ge := Finset.sum_le_sum hterm_ge
    have hdiv_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ) (d : ℝ),
        ∑ x ∈ s, f x / d = (∑ x ∈ s, f x) / d := fun s f d => by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [hdiv_sum] at hsum_ge
    have hLHS_eq : ∑ k ∈ Finset.Icc 1 K,
        (1 - γ) * (1 - γ) * (1 / c.p) * Real.exp ((k : ℝ) * b - c.a * (2 * (k : ℝ) - 1)) =
        (1 - γ) * (1 - γ) * SK := by
      dsimp only [SK]
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hLHS_eq] at hsum_ge
    have hT_ge : (1 - γ) * (1 - γ) * SK ≤ arm.endpointTime / (n : ℝ) :=
      le_trans hsum_ge (div_le_div_of_nonneg_right hJ hn_pos.le)
    have h1 : (1 - 2 * γ) * SK ≤ (1 - γ) * (1 - γ) * SK := by
      have hsq : 0 ≤ γ ^ 2 * SK := by positivity
      have hid : (1 - γ) * (1 - γ) * SK - (1 - 2 * γ) * SK = γ ^ 2 * SK := by ring
      linarith only [hsq, hid]
    have h2 : 2 * γ * SK ≤ δ / 3 := by
      have := mul_le_mul_of_nonneg_right hγ_SK hSK_pos.le
      have hcancel : δ / (6 * SK) * SK = δ / 6 := by field_simp [hSK_pos.ne'] <;> ring
      linarith
    linarith

/-- **Theorem 19 (`thm:arm`, Part 2 — supercritical `b ≥ 2a`):**
if `n_m → ∞` and `Ξ_{n_m} / n_m → b ≥ 2a`, then `T_{n_m} / n_m → +∞`. -/
theorem arm_passage_supercritical (c : Channel) {b : ℝ} (hb : 2 * c.a ≤ b)
    (nSeq : ℕ → ℕ) (arms : ∀ m, InhomogeneousArm c (nSeq m))
    (hn_top : ∀ N : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, N ≤ nSeq m)
    (hXi_lim : ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, |(arms m).Xi / (nSeq m : ℝ) - b| ≤ ε) :
    ∀ C : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, C ≤ (arms m).endpointTime / (nSeq m : ℝ) := by
  intro C
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  -- Pick `K` large enough that `(K / (4 p)) * exp (a - 1) > C'`.
  let K : ℕ := max 1 (Nat.ceil (4 * c.p * C' / Real.exp (c.a - 1)) + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_big : 4 * c.p * C' / Real.exp (c.a - 1) < (K : ℝ) := by
    have h1 : (Nat.ceil (4 * c.p * C' / Real.exp (c.a - 1)) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 1 _
    linarith [Nat.le_ceil (4 * c.p * C' / Real.exp (c.a - 1))]
  let ε_b : ℝ := 1 / (3 * (K : ℝ))
  have hε_b : 0 < ε_b := by
    have : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    positivity
  obtain ⟨m1, hm1⟩ := hXi_lim ε_b hε_b
  let K2 : ℝ := max 1 ((K : ℝ) * (K : ℝ))
  have hK2_pos : 0 < K2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨Xlog, _, hXlog⟩ := exists_log_div_lt (ε := 1 / (12 * K2)) (by positivity)
  let N_req : ℕ := max (2 * K + 2)
    (max (Nat.ceil Xlog + 1)
      (max (Nat.ceil (12 * K2 * (|c.a| + |Real.log (c.p * C')| + 1)) + 1)
        (Nat.ceil (6 * (K : ℝ) * (|b| + ε_b + 1) * (K : ℝ)) + 1)))
  obtain ⟨m2, hm2⟩ := hn_top N_req
  refine ⟨max m1 m2, fun m hm => ?_⟩
  have hm1' : m1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m := le_trans (le_max_right _ _) hm
  let n := nSeq m
  let arm := arms m
  have hn_ge : N_req ≤ n := hm2 m hm2'
  have hn_pos : 0 < (n : ℝ) := by
    have : 2 * K + 2 ≤ n := le_trans (le_max_left _ _) hn_ge
    exact_mod_cast (show 0 < n by omega)
  by_contra hlt
  push_neg at hlt
  have hlt' : arm.endpointTime / (n : ℝ) < C' :=
    lt_of_lt_of_le hlt (le_max_left C 1)
  have hTn_le : arm.endpointTime ≤ C' * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlt' |>.le
  let M : ℝ := max 0 (c.a + Real.log (c.p * C' * (n : ℝ)))
  have hM_bound : ∀ l, 1 ≤ l → l ≤ n → arm.beta l ≤ M := by
    intro l hl1 hln
    have h1 := arm.beta_le_max_log_endpointTime hl1 hln
    refine le_trans h1 (max_le_max_left 0 ?_)
    have hlog : Real.log (c.p * arm.endpointTime) ≤ Real.log (c.p * C' * (n : ℝ)) := by
      apply Real.log_le_log (mul_pos c.p_pos arm.endpointTime_pos)
      have := mul_le_mul_of_nonneg_left hTn_le c.p_pos.le
      linarith
    linarith
  have hK_le_n : K ≤ n := by
    have : 2 * K + 2 ≤ n := le_trans (le_max_left _ _) hn_ge
    omega
  have hJ := arm.endpointTime_jensen_lower hK1 hK_le_n hM_bound
  have hXi_near := hm1 m hm1'
  have hM_div : 2 * K2 * M / (n : ℝ) ≤ 1 / 3 := by
    have hM_le : M ≤ (|c.a| + |Real.log (c.p * C')| + 1) + Real.log (n : ℝ) := by
      dsimp only [M]
      apply max_le
      · have hlogn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
        have h1 : 0 ≤ |c.a| := abs_nonneg _
        have h2 : 0 ≤ |Real.log (c.p * C')| := abs_nonneg _
        linarith
      · rw [Real.log_mul (mul_pos c.p_pos hC'_pos).ne' hn_pos.ne']
        have h1 : c.a ≤ |c.a| := le_abs_self _
        have h2 : Real.log (c.p * C') ≤ |Real.log (c.p * C')| := le_abs_self _
        linarith
    have hX_le : Xlog ≤ (n : ℝ) := by
      have h1 : Nat.ceil Xlog + 1 ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le h1)
    have hlog_div : Real.log (n : ℝ) / (n : ℝ) < 1 / (12 * K2) := hXlog (n : ℝ) hX_le
    have hconst_div : 2 * K2 * (|c.a| + |Real.log (c.p * C')| + 1) / (n : ℝ) ≤ 1 / 6 := by
      have h1 : Nat.ceil (12 * K2 * (|c.a| + |Real.log (c.p * C')| + 1)) + 1 ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_ge
      have h2 : 12 * K2 * (|c.a| + |Real.log (c.p * C')| + 1) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le h1)
      rw [div_le_iff₀ hn_pos]
      linarith
    have hlog_part : 2 * K2 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left hlog_div.le (by positivity : 0 ≤ 2 * K2)
      have hcancel : 2 * K2 * (1 / (12 * K2)) = 1 / 6 := by field_simp [hK2_pos.ne'] <;> ring
      linarith
    have hsplit : 2 * K2 * M / (n : ℝ) ≤
        2 * K2 * (|c.a| + |Real.log (c.p * C')| + 1) / (n : ℝ) +
        2 * K2 * (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ 2 * K2)
      have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
      have hrhs : 2 * K2 * ((|c.a| + |Real.log (c.p * C')| + 1) + Real.log (n : ℝ)) / (n : ℝ) =
          2 * K2 * (|c.a| + |Real.log (c.p * C')| + 1) / (n : ℝ) +
          2 * K2 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      linarith
    linarith
  have hterm_ge : ∀ k ∈ Finset.Icc 1 K,
      Real.exp (c.a - 1) / (2 * c.p) ≤
        (((n - k + 1 : ℕ) : ℝ) / c.p) *
          Real.exp (-c.a * (2 * (k : ℝ) - 1) +
            ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ)) /
          (n : ℝ) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hkn : k ≤ n := le_trans hk'.2 hK_le_n
    have hn_half : (n : ℝ) / 2 ≤ ((n - k + 1 : ℕ) : ℝ) := by
      have : 2 * K + 2 ≤ n := le_trans (le_max_left _ _) hn_ge
      have hsub : n ≤ 2 * (n - k + 1) := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n - k + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
      linarith
    have hmk_pos : 0 < ((n - k + 1 : ℕ) : ℝ) := by linarith
    have hXi_abs : |arm.Xi / (n : ℝ)| ≤ |b| + ε_b := by
      have h1 : arm.Xi / (n : ℝ) = b + (arm.Xi / (n : ℝ) - b) := by ring
      rw [h1]
      exact le_trans (abs_add_le _ _) (by linarith)
    have hXi_diff : |arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ)| ≤
        (|b| + ε_b) * (2 * (K : ℝ) / (n : ℝ)) := by
      have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
      have hdiff : arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ) =
          (arm.Xi / (n : ℝ)) * (((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ)) := by
        rw [hcast]
        have hne : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hn_pos.ne', hne] <;> ring
      rw [hdiff, abs_mul]
      have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
        linarith
      have hfac : |((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ)| ≤ 2 * (K : ℝ) / (n : ℝ) := by
        rw [abs_of_nonneg (div_nonneg hk1_nn hmk_pos.le)]
        have hk_le : (k : ℝ) - 1 ≤ (K : ℝ) := by
          have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
          linarith
        calc ((k : ℝ) - 1) / ((n - k + 1 : ℕ) : ℝ)
            ≤ (K : ℝ) / ((n : ℝ) / 2) := by
              have h1 := div_le_div_of_nonneg_right hk_le hmk_pos.le
              exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by linarith) hn_half)
          _ = 2 * (K : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne'] <;> ring
      exact mul_le_mul hXi_abs hfac (abs_nonneg _) (by positivity)
    have hpart1 : -(1 / 3 : ℝ) ≤ (k : ℝ) * (arm.Xi / (n : ℝ) - b) := by
      have h1 : -ε_b ≤ arm.Xi / (n : ℝ) - b := (abs_le.mp hXi_near).1
      have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
      have hk_nn : 0 ≤ (k : ℝ) := by positivity
      have h2 : -(K : ℝ) * ε_b ≤ (k : ℝ) * (arm.Xi / (n : ℝ) - b) := by nlinarith
      have h3 : (K : ℝ) * ε_b = 1 / 3 := by
        dsimp only [ε_b]
        have hKp : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
        field_simp [hKp] <;> ring
      linarith
    have hpart2 : (k : ℝ) * |arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ)| ≤ 1 / 3 := by
      have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
      have h1 : (k : ℝ) * |arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ)| ≤
          (K : ℝ) * ((|b| + ε_b) * (2 * (K : ℝ) / (n : ℝ))) :=
        mul_le_mul hk_le hXi_diff (abs_nonneg _) (by positivity)
      have hN_big : 6 * (K : ℝ) * (|b| + ε_b + 1) * (K : ℝ) ≤ (n : ℝ) := by
        have hceil : Nat.ceil (6 * (K : ℝ) * (|b| + ε_b + 1) * (K : ℝ)) + 1 ≤ n :=
          le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_ge
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le hceil)
      have h2 : (K : ℝ) * ((|b| + ε_b) * (2 * (K : ℝ) / (n : ℝ))) ≤ 1 / 3 := by
        have hKnn : 0 ≤ (K : ℝ) * (K : ℝ) := by positivity
        have hrew : (K : ℝ) * ((|b| + ε_b) * (2 * (K : ℝ) / (n : ℝ))) =
            (2 * (K : ℝ) * (|b| + ε_b) * (K : ℝ)) / (n : ℝ) := by ring
        rw [hrew, div_le_iff₀ hn_pos]
        nlinarith
      exact le_trans h1 h2
    have hpart3 : (k : ℝ) * ((k : ℝ) - 1) * M / ((n - k + 1 : ℕ) : ℝ) ≤ 1 / 3 := by
      have hMnn : 0 ≤ M := le_max_left 0 _
      have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
        linarith
      have hkk_le : (k : ℝ) * ((k : ℝ) - 1) ≤ K2 := by
        have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
        have h1 : (k : ℝ) * ((k : ℝ) - 1) ≤ (K : ℝ) * (K : ℝ) := by nlinarith
        exact le_trans h1 (le_max_right 1 _)
      have hnum_le : (k : ℝ) * ((k : ℝ) - 1) * M ≤ K2 * M :=
        mul_le_mul_of_nonneg_right hkk_le hMnn
      calc (k : ℝ) * ((k : ℝ) - 1) * M / ((n - k + 1 : ℕ) : ℝ)
          ≤ K2 * M / ((n : ℝ) / 2) := by
            have h1 := div_le_div_of_nonneg_right hnum_le hmk_pos.le
            exact le_trans h1 (div_le_div_of_nonneg_left (mul_nonneg hK2_pos.le hMnn)
              (by linarith) hn_half)
        _ = 2 * K2 * M / (n : ℝ) := by field_simp [hn_pos.ne'] <;> ring
        _ ≤ 1 / 3 := hM_div
    have hexp_arg : c.a - 1 ≤
        -c.a * (2 * (k : ℝ) - 1) +
          ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ) := by
      have hrew : ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ) =
          (k : ℝ) * b + (k : ℝ) * (arm.Xi / (n : ℝ) - b) +
          (k : ℝ) * (arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ)) -
          (k : ℝ) * ((k : ℝ) - 1) * M / ((n - k + 1 : ℕ) : ℝ) := by ring
      have habs_lo : -|arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ)| ≤
          arm.Xi / ((n - k + 1 : ℕ) : ℝ) - arm.Xi / (n : ℝ) := neg_abs_le _
      have hmul_lo := mul_le_mul_of_nonneg_left habs_lo (by positivity : 0 ≤ (k : ℝ))
      have hkb : (k : ℝ) * (2 * c.a) ≤ (k : ℝ) * b :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      linarith
    have hratio : (1 / 2 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      linarith
    have hexp_ge : Real.exp (c.a - 1) ≤
        Real.exp (-c.a * (2 * (k : ℝ) - 1) +
          ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr hexp_arg
    have hcomb := mul_le_mul hratio hexp_ge (Real.exp_pos _).le (by linarith)
    have hdiv_p := div_le_div_of_nonneg_right hcomb c.p_pos.le
    have hL : (1 / 2 : ℝ) * Real.exp (c.a - 1) / c.p = Real.exp (c.a - 1) / (2 * c.p) := by ring
    have hR : ((n - k + 1 : ℕ) : ℝ) / (n : ℝ) *
        Real.exp (-c.a * (2 * (k : ℝ) - 1) +
          ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ)) / c.p =
        (((n - k + 1 : ℕ) : ℝ) / c.p) *
        Real.exp (-c.a * (2 * (k : ℝ) - 1) +
          ((k : ℝ) * arm.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((n - k + 1 : ℕ) : ℝ)) /
        (n : ℝ) := by ring
    linarith
  have hsum_ge := Finset.sum_le_sum hterm_ge
  have hdiv_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ) (d : ℝ),
      ∑ x ∈ s, f x / d = (∑ x ∈ s, f x) / d := fun s f d => by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hdiv_sum] at hsum_ge
  have hcard : K + 1 - 1 = K := by omega
  rw [hcard] at hsum_ge
  have hT_ge : (K : ℝ) * (Real.exp (c.a - 1) / (2 * c.p)) ≤ arm.endpointTime / (n : ℝ) :=
    le_trans hsum_ge (div_le_div_of_nonneg_right hJ hn_pos.le)
  have hcontr : C' < (K : ℝ) * (Real.exp (c.a - 1) / (2 * c.p)) := by
    have hmul := mul_lt_mul_of_pos_right hK_big (Real.exp_pos (c.a - 1))
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hmul
    have hdiv := div_lt_div_of_pos_right hmul (show 0 < 2 * c.p by linarith [c.p_pos])
    have hL : 4 * c.p * C' / (2 * c.p) = 2 * C' := by field_simp [c.p_pos.ne'] <;> ring
    have hR : (K : ℝ) * Real.exp (c.a - 1) / (2 * c.p) =
        (K : ℝ) * (Real.exp (c.a - 1) / (2 * c.p)) := by ring
    linarith
  linarith

/-- **Theorem 19 (`thm:arm`, Part 3 — exact homogeneous sharpness identity, line 868):**
for `u_i = 1`, `v_i = λ ∈ (q/p, 1]`, and `g = p λ - q > 0`,
`T_n = n / g - (q / g²) (1 - (q / (p λ))^n)` and `Ξ_n = n log (R / λ)`. -/
def homogeneousArm (c : Channel) (n : ℕ) (hn : 1 ≤ n)
    {lam : ℝ} (hlam_gt : c.q / c.p < lam) (hlam_le : lam ≤ 1) :
    InhomogeneousArm c n where
  hn := hn
  u := fun _ => 1
  v := fun _ => lam
  hu_pos := fun _ _ => one_pos
  hu_le := fun _ _ => le_rfl
  hv_pos := fun _ _ _ => lt_trans (div_pos c.q_pos c.p_pos) hlam_gt
  hv_le := fun _ _ _ => hlam_le

theorem homogeneousArm_Xi (c : Channel) (n : ℕ) (hn : 1 ≤ n)
    {lam : ℝ} (hlam_gt : c.q / c.p < lam) (hlam_le : lam ≤ 1) :
    (homogeneousArm c n hn hlam_gt hlam_le).Xi = (n : ℝ) * Real.log (c.R / lam) := by
  unfold InhomogeneousArm.Xi InhomogeneousArm.beta homogeneousArm
  have hlam_pos : 0 < lam := lt_trans (div_pos c.q_pos c.p_pos) hlam_gt
  have hconst : c.a + Real.log 1 - Real.log lam = Real.log (c.R / lam) := by
    rw [Real.log_one, add_zero, Channel.a, Real.log_div c.R_pos.ne' hlam_pos.ne']
  simp only [hconst, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]

theorem homogeneousArm_exact (c : Channel) (n : ℕ) (hn : 1 ≤ n)
    {lam : ℝ} (hlam_gt : c.q / c.p < lam) (hlam_le : lam ≤ 1) :
    let g := c.p * lam - c.q
    (homogeneousArm c n hn hlam_gt hlam_le).endpointTime =
      (n : ℝ) / g - c.q / g ^ 2 * (1 - (c.q / (c.p * lam)) ^ n) := by
  intro g
  have hlam_pos : 0 < lam := lt_trans (div_pos c.q_pos c.p_pos) hlam_gt
  have hplam : 0 < c.p * lam := mul_pos c.p_pos hlam_pos
  have hg_pos : 0 < g := by
    dsimp only [g]
    have h := mul_lt_mul_of_pos_right hlam_gt c.p_pos
    rw [div_mul_cancel₀ c.q c.p_pos.ne'] at h
    linarith
  let r0 : ℝ := c.q / (c.p * lam)
  have hr0_lt : r0 < 1 := (div_lt_one hplam).mpr (by dsimp only [g] at hg_pos; linarith)
  have hr0_ne : r0 ≠ 1 := ne_of_lt hr0_lt
  have h1sub : 1 - r0 = g / (c.p * lam) := by
    dsimp only [r0, g]
    field_simp [c.p_pos.ne', hlam_pos.ne'] <;> ring
  -- Evaluate `stepDiff i` explicitly via `geom_sum_eq`.
  have hstep : ∀ i, 1 ≤ i → i ≤ n →
      (homogeneousArm c n hn hlam_gt hlam_le).stepDiff i =
        (1 - r0 ^ (n - i + 1)) / g := by
    intro i hi1 hin
    unfold InhomogeneousArm.stepDiff InhomogeneousArm.intervalTerm homogeneousArm
    simp only [Finset.prod_const_one, Finset.prod_const, Nat.card_Icc]
    have hsum_eq : ∑ j ∈ Finset.Icc i n,
          c.q ^ (j - i) / c.p ^ (j - i + 1) * (1 / lam ^ (j + 1 - i)) =
        (1 / (c.p * lam)) * ∑ m ∈ Finset.range (n - i + 1), r0 ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
      · intro j hj
        have := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq
        have := (Finset.mem_Icc.mp hj1).1
        have := (Finset.mem_Icc.mp hj2).1
        omega
      · intro m hm
        have := Finset.mem_range.mp hm
        exact ⟨i + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hsub : j + 1 - i = (j - i) + 1 := by omega
        rw [hsub]
        dsimp only [r0]
        rw [div_pow, mul_pow, pow_succ, pow_succ]
        have hp_pow : c.p ^ (j - i) ≠ 0 := (pow_pos c.p_pos _).ne'
        have hlam_pow : lam ^ (j - i) ≠ 0 := (pow_pos hlam_pos _).ne'
        field_simp [c.p_pos.ne', hlam_pos.ne', hp_pow, hlam_pow] <;> ring
    rw [hsum_eq, geom_sum_eq hr0_ne]
    have hsub_ne : r0 - 1 ≠ 0 := sub_ne_zero.mpr hr0_ne
    have h1sub_ne : 1 - r0 ≠ 0 := (sub_pos.mpr hr0_lt).ne'
    have hrew : (r0 ^ (n - i + 1) - 1) / (r0 - 1) = (1 - r0 ^ (n - i + 1)) / (1 - r0) := by
      field_simp [hsub_ne, h1sub_ne] <;> ring
    rw [hrew, h1sub]
    field_simp [c.p_pos.ne', hlam_pos.ne', hg_pos.ne'] <;> ring
  unfold InhomogeneousArm.endpointTime InhomogeneousArm.hittingTime
  rw [Finset.sum_congr rfl fun i hi => hstep i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2]
  simp only [sub_div, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have h1 : n + 1 - 1 = n := by omega
  rw [h1]
  have hrev : ∑ i ∈ Finset.Icc 1 n, r0 ^ (n - i + 1) / g =
      (r0 / g) * ∑ m ∈ Finset.range n, r0 ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_Icc.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i1 hi1 i2 hi2 heq
      have := (Finset.mem_Icc.mp hi1).2
      have := (Finset.mem_Icc.mp hi2).2
      omega
    · intro m hm
      have := Finset.mem_range.mp hm
      exact ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i _
      rw [pow_succ]
      ring
  rw [hrev, geom_sum_eq hr0_ne]
  have hsub_ne : r0 - 1 ≠ 0 := sub_ne_zero.mpr hr0_ne
  have h1sub_ne : 1 - r0 ≠ 0 := (sub_pos.mpr hr0_lt).ne'
  have hrew : (r0 ^ n - 1) / (r0 - 1) = (1 - r0 ^ n) / (1 - r0) := by
    field_simp [hsub_ne, h1sub_ne] <;> ring
  rw [hrew, h1sub]
  dsimp only [r0]
  field_simp [c.p_pos.ne', hlam_pos.ne', hg_pos.ne'] <;> ring

/-- **Theorem 19 (`thm:arm`, Part 3 — asymptotic sharpness for every `b ∈ [a, 2a)`):**
with `λ = R e^{-b} ∈ (q/p, 1]`, the homogeneous arm has `Ξ_n / n = b` and
`|T_n / n - 1 / (p R e^{-b} - q)| ≤ q / ((p R e^{-b} - q)² n)`. -/
theorem homogeneousArm_sharp (c : Channel) {b : ℝ} (hba : c.a ≤ b) (hb2 : b < 2 * c.a) :
    let lam := c.R * Real.exp (-b)
    ∃ (hlam_gt : c.q / c.p < lam) (hlam_le : lam ≤ 1),
      ∀ (n : ℕ) (hn : 1 ≤ n),
        (homogeneousArm c n hn hlam_gt hlam_le).Xi / (n : ℝ) = b ∧
        |(homogeneousArm c n hn hlam_gt hlam_le).endpointTime / (n : ℝ) -
            1 / (c.p * c.R * Real.exp (-b) - c.q)| ≤
          c.q / ((c.p * c.R * Real.exp (-b) - c.q) ^ 2 * (n : ℝ)) := by
  intro lam
  have hlam_gt : c.q / c.p < lam := by
    dsimp only [lam]
    have h1 := c.p_mul_R_mul_exp_neg_gt_q hb2
    rw [div_lt_iff₀ c.p_pos]
    linarith
  have hlam_le : lam ≤ 1 := by
    dsimp only [lam]
    have h1 : Real.exp (-b) ≤ Real.exp (-c.a) := Real.exp_le_exp.mpr (by linarith)
    have h2 : c.R * Real.exp (-b) ≤ c.R * Real.exp (-c.a) :=
      mul_le_mul_of_nonneg_left h1 c.R_pos.le
    rw [c.exp_neg_a] at h2
    have : c.R * (c.q / c.p) = 1 := by
      unfold Channel.R
      field_simp [c.p_pos.ne', c.q_pos.ne']
    linarith
  refine ⟨hlam_gt, hlam_le, fun n hn => ?_⟩
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.log (c.R / lam) = b := by
    dsimp only [lam]
    have h1 : c.R / (c.R * Real.exp (-b)) = Real.exp b := by
      rw [Real.exp_neg]
      field_simp [c.R_pos.ne', (Real.exp_pos b).ne'] <;> ring
    rw [h1, Real.log_exp]
  constructor
  · rw [homogeneousArm_Xi c n hn hlam_gt hlam_le, hlog]
    field_simp [hn_pos.ne'] <;> ring
  · have hex := homogeneousArm_exact c n hn hlam_gt hlam_le
    dsimp only at hex
    set g := c.p * lam - c.q
    have hg_eq : g = c.p * c.R * Real.exp (-b) - c.q := by dsimp only [g, lam]; ring
    have hg_pos : 0 < g := by rw [hg_eq]; exact sub_pos.mpr (c.p_mul_R_mul_exp_neg_gt_q hb2)
    have hlam_pos : 0 < lam := lt_trans (div_pos c.q_pos c.p_pos) hlam_gt
    have hr0_nn : 0 ≤ c.q / (c.p * lam) := div_nonneg c.q_pos.le (mul_pos c.p_pos hlam_pos).le
    have hr0_le1 : c.q / (c.p * lam) ≤ 1 := by
      rw [div_le_one (mul_pos c.p_pos hlam_pos)]
      dsimp only [g] at hg_pos
      linarith
    have hpow_nn : 0 ≤ (c.q / (c.p * lam)) ^ n := pow_nonneg hr0_nn n
    have hpow_le1 : (c.q / (c.p * lam)) ^ n ≤ 1 := pow_le_one₀ hr0_nn hr0_le1
    rw [← hg_eq, hex]
    have hdiff : ((n : ℝ) / g - c.q / g ^ 2 * (1 - (c.q / (c.p * lam)) ^ n)) / (n : ℝ) - 1 / g =
        -(c.q / (g ^ 2 * (n : ℝ)) * (1 - (c.q / (c.p * lam)) ^ n)) := by
      field_simp [hn_pos.ne', hg_pos.ne'] <;> ring
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg c.q_pos.le (by positivity))
      (by linarith))]
    have : c.q / (g ^ 2 * (n : ℝ)) * (1 - (c.q / (c.p * lam)) ^ n) ≤
        c.q / (g ^ 2 * (n : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg c.q_pos.le (by positivity))
    linarith

end RareSwitchingTracking

import RareSwitchingTracking.CounterWitness
import RareSwitchingTracking.DiscountOccupation
import RareSwitchingTracking.FrontierCurves

/-!
# Sharp tradeoff within symmetric sign-decoded birth–death counters (Section 9)

Formalizes Section 9 in full:
- inhomogeneous symmetric birth–death counters on `{-n, …, n}` with arbitrary acceptances
  `u_0, …, u_{n-1}, v_1, …, v_n ∈ (0, 1]`,
- one-step kernel stochastic order (checked in `checks/check_memory_barrier.py`),
- exact edge cut balance `p u_{i-1} ν_{i-1} - q v_i ν_i = r ∑_{k=i}^n (μ_k - μ_{-k})`,
- stationary stochastic tail dominance `μ_+ ⪰_st μ_-` via the discrete maximum principle,
- prefix barrier product bound `ν_i ≤ ν_0 exp(Ξ_i)` and first-mass threshold `i`,
- **Theorem 24 (`thm:sharp`)**: sharp tradeoff `liminf E_r / (r L) ≥ J(χ)` for `χ ∈ (1/(2a), 1/a]`
  and divergence `E_r / (r L) → ∞` for `χ ≤ 1/(2a)`, with attainment by constant-acceptance counters,
- **Theorem 2 (`thm:counter`) / Corollary 25 (`cor:bd`)**: restricted fixed-tolerance frontier
  `lim_{r ↓ 0} m_ε^{BD}(r) / L = 2 / b_ε`.
-/

namespace RareSwitchingTracking

/-- A symmetric inhomogeneous observation-driven birth–death counter on `{-n, …, n}`
(Section 9, lines 987–996), parameterized by its positive-arm acceptances `arm`. -/
structure SymmetricCounter (c : Channel) (n : ℕ) where
  arm : InhomogeneousArm c n

namespace SymmetricCounter

variable {c : Channel} {n : ℕ}

/-- Plus-sign upward transition probability `k → k + 1` on `k ∈ {0, …, 2n}` (zero at `2n`). -/
def upProb (sc : SymmetricCounter c n) (k : ℕ) : ℝ :=
  if k < n then c.p * sc.arm.v (n - k)
  else if k < 2 * n then c.p * sc.arm.u (k - n)
  else 0

/-- Plus-sign downward transition probability `k → k - 1` on `k ∈ {0, …, 2n}` (zero at `0`). -/
def downProb (sc : SymmetricCounter c n) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k ≤ n then c.q * sc.arm.u (n - k)
  else c.q * sc.arm.v (k - n)

lemma upProb_nonneg (sc : SymmetricCounter c n) (k : ℕ) : 0 ≤ sc.upProb k := by
  unfold upProb
  split_ifs with h1 h2
  · exact mul_nonneg c.p_pos.le (sc.arm.hv_pos (n - k) (by omega) (by omega)).le
  · exact mul_nonneg c.p_pos.le (sc.arm.hu_pos (k - n) (by omega)).le
  · exact le_rfl

lemma upProb_le_p (sc : SymmetricCounter c n) (k : ℕ) : sc.upProb k ≤ c.p := by
  unfold upProb
  split_ifs with h1 h2
  · have := sc.arm.hv_le (n - k) (by omega) (by omega)
    nlinarith [c.p_pos]
  · have := sc.arm.hu_le (k - n) (by omega)
    nlinarith [c.p_pos]
  · exact c.p_pos.le

lemma downProb_le_q (sc : SymmetricCounter c n) {k : ℕ} (hk : k ≤ 2 * n) :
    sc.downProb k ≤ c.q := by
  unfold downProb
  split_ifs with h1 h2
  · exact c.q_pos.le
  · have := sc.arm.hu_le (n - k) (by omega)
    nlinarith [c.q_pos]
  · have := sc.arm.hv_le (k - n) (by omega) (by omega)
    nlinarith [c.q_pos]

lemma downProb_nonneg_of_le (sc : SymmetricCounter c n) {k : ℕ} (hk : k ≤ 2 * n) :
    0 ≤ sc.downProb k := by
  unfold downProb
  split_ifs with h1 h2
  · exact le_rfl
  · exact mul_nonneg c.q_pos.le (sc.arm.hu_pos (n - k) (by omega)).le
  · exact mul_nonneg c.q_pos.le (sc.arm.hv_pos (k - n) (by omega) (by omega)).le

lemma upProb_add_downProb_le_one (sc : SymmetricCounter c n) {k : ℕ} (hk : k ≤ 2 * n) :
    sc.upProb k + sc.downProb k ≤ 1 := by
  have hpq : c.p + c.q = 1 := c.p_add_q
  linarith [sc.upProb_le_p k, sc.downProb_le_q hk]

/-- Plus-sign transition kernel `K_+(i, j)` on `Fin (2n + 1)`. -/
def plusKernel (sc : SymmetricCounter c n) (i j : Fin (2 * n + 1)) : ℝ :=
  if j.val = i.val + 1 then sc.upProb i.val
  else if j.val + 1 = i.val then sc.downProb i.val
  else if j = i then 1 - sc.upProb i.val - sc.downProb i.val
  else 0

/-- Minus-sign transition kernel `K_-(i, j) = K_+(refl i, refl j)` on `Fin (2n + 1)`. -/
def minusKernel (sc : SymmetricCounter c n) (i j : Fin (2 * n + 1)) : ℝ :=
  sc.plusKernel (reflIdx n i) (reflIdx n j)

lemma plusKernel_nonneg (sc : SymmetricCounter c n) (i j : Fin (2 * n + 1)) :
    0 ≤ sc.plusKernel i j := by
  unfold plusKernel
  split_ifs
  · exact sc.upProb_nonneg i.val
  · exact sc.downProb_nonneg_of_le (by omega)
  · linarith [sc.upProb_add_downProb_le_one (k := i.val) (by omega)]
  · exact le_rfl

lemma minusKernel_nonneg (sc : SymmetricCounter c n) (i j : Fin (2 * n + 1)) :
    0 ≤ sc.minusKernel i j :=
  sc.plusKernel_nonneg _ _

/-- Exact tail sum `∑_{j ≥ cut} K_+(i, j)` for any state `i` and threshold `cut`. -/
lemma plusKernel_tail_sum (sc : SymmetricCounter c n) (i : Fin (2 * n + 1)) (cut : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => cut ≤ j.val), sc.plusKernel i j =
      if cut ≤ i.val then
        if cut = i.val then 1 - sc.downProb i.val else 1
      else if cut = i.val + 1 then sc.upProb i.val
      else 0 := by
  have hrow : ∀ f : Fin (2 * n + 1) → ℝ,
      ∑ j : Fin (2 * n + 1), sc.plusKernel i j * f j =
        (1 - sc.upProb i.val - sc.downProb i.val) * f i +
        (if h : i.val < 2 * n then sc.upProb i.val * f ⟨i.val + 1, by omega⟩ else 0) +
        (if h : 0 < i.val then sc.downProb i.val * f ⟨i.val - 1, by omega⟩ else 0) := by
    intro f
    have hsplit : ∀ j : Fin (2 * n + 1),
        sc.plusKernel i j * f j =
          (if j = i then (1 - sc.upProb i.val - sc.downProb i.val) * f i else 0) +
          (if j.val = i.val + 1 then sc.upProb i.val * f j else 0) +
          (if j.val + 1 = i.val then sc.downProb i.val * f j else 0) := by
      intro j
      unfold plusKernel
      by_cases hup : j.val = i.val + 1
      · have hne : j ≠ i := fun h => by subst h; omega
        have hnd : ¬ (i.val + 1 + 1 = i.val) := by omega
        simp [hup, hne, hnd]
      · by_cases hdn : j.val + 1 = i.val
        · have hne : j ≠ i := fun h => by subst h; omega
          simp [hup, hdn, hne]
        · by_cases heq : j = i
          · subst heq; simp [hup, hdn]
          · simp [hup, hdn, heq]
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp
      · by_cases hlt : i.val < 2 * n
        · rw [dif_pos hlt]
          let j0 : Fin (2 * n + 1) := ⟨i.val + 1, by omega⟩
          rw [Finset.sum_eq_single j0]
          · simp [j0]
          · intro j _ hne
            have : ¬ (j.val = i.val + 1) := fun h => hne (Fin.ext h)
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ j0) hnot
        · rw [dif_neg hlt]
          apply Finset.sum_eq_zero; intro j _
          have : ¬ (j.val = i.val + 1) := by omega
          simp [this]
    · by_cases hpos : 0 < i.val
      · rw [dif_pos hpos]
        let j0 : Fin (2 * n + 1) := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single j0]
        · have : j0.val + 1 = i.val := by dsimp only [j0]; omega
          simp [this, j0]
        · intro j _ hne
          have : ¬ (j.val + 1 = i.val) := fun h => hne (Fin.ext (by dsimp only [j0]; omega))
          simp [this]
        · intro hnot; exact absurd (Finset.mem_univ j0) hnot
      · rw [dif_neg hpos]
        apply Finset.sum_eq_zero; intro j _
        have : ¬ (j.val + 1 = i.val) := by omega
        simp [this]
  have h1 := hrow (fun j => if cut ≤ j.val then 1 else 0)
  have hlhs : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => cut ≤ j.val), sc.plusKernel i j =
      ∑ j : Fin (2 * n + 1), sc.plusKernel i j * (if cut ≤ j.val then 1 else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [hlhs, h1]
  by_cases hlt : i.val < 2 * n <;> by_cases hpos : 0 < i.val
  · simp only [hlt, hpos, ↓reduceDIte]
    split_ifs <;> first | omega | ring
  · have hi0 : i.val = 0 := by omega
    have hdn0 : sc.downProb i.val = 0 := by unfold downProb; simp [hi0]
    simp only [hlt, hpos, ↓reduceDIte, hdn0]
    split_ifs <;> first | omega | ring
  · have hi2n : i.val = 2 * n := by omega
    have hup0 : sc.upProb i.val = 0 := by
      unfold upProb
      have hnot : ¬ (2 * n < n) := by omega
      simp [hi2n, hnot]
    simp only [hlt, hpos, ↓reduceDIte, hup0]
    split_ifs <;> first | omega | ring
  · have hi0 : i.val = 0 := by omega
    have hi2n : i.val = 2 * n := by omega
    have hdn0 : sc.downProb i.val = 0 := by unfold downProb; simp [hi0]
    have hup0 : sc.upProb i.val = 0 := by
      unfold upProb
      have hnot : ¬ (2 * n < n) := by omega
      simp [hi2n, hnot]
    simp only [hlt, hpos, ↓reduceDIte, hdn0, hup0]
    split_ifs <;> first | omega | ring

/-- One-step kernel state monotonicity: `K_+(i + 1, ·) ⪰_st K_+(i, ·)`
(Section 9 line 1024 & `checks/check_memory_barrier.py`). -/
theorem kernel_state_order (sc : SymmetricCounter c n) (i : Fin (2 * n + 1)) (hi : i.val < 2 * n)
    (cut : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => cut ≤ j.val), sc.plusKernel i j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => cut ≤ j.val),
        sc.plusKernel ⟨i.val + 1, by omega⟩ j := by
  rw [sc.plusKernel_tail_sum i cut, sc.plusKernel_tail_sum ⟨i.val + 1, by omega⟩ cut]
  dsimp only
  have hup := sc.upProb_le_p i.val
  have hdn := sc.downProb_le_q (k := i.val + 1) (by omega)
  have hup_nn := sc.upProb_nonneg i.val
  have hdn_nn := sc.downProb_nonneg_of_le (k := i.val) (by omega)
  have hup_nn' := sc.upProb_nonneg (i.val + 1)
  have hdn_nn' := sc.downProb_nonneg_of_le (k := i.val + 1) (by omega)
  have hpq : c.p + c.q = 1 := c.p_add_q
  split_ifs <;> first | omega | linarith

/-- One-step kernel sign dominance: `K_+(i, ·) ⪰_st K_-(i, ·)`
(Section 9 line 1026 & `checks/check_memory_barrier.py`). -/
theorem kernel_sign_order (sc : SymmetricCounter c n) (i : Fin (2 * n + 1)) (cut : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => cut ≤ j.val), sc.minusKernel i j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => cut ≤ j.val), sc.plusKernel i j := by
  -- Express minus tail sum via plus tail sum at `reflIdx n i` (using `∑_j K_+ = 1`).
  have htot : ∑ j : Fin (2 * n + 1), sc.plusKernel (reflIdx n i) j = 1 := by
    have h := sc.plusKernel_tail_sum (reflIdx n i) 0
    have hall : Finset.univ.filter (fun j : Fin (2 * n + 1) => 0 ≤ j.val) = Finset.univ := by
      ext j; simp
    rw [hall] at h
    rw [h]
    by_cases h0 : (reflIdx n i).val = 0
    · have hdn0 : sc.downProb 0 = 0 := by unfold downProb; simp
      simp [h0, hdn0]
    · simp [Ne.symm h0]
  have hminus_tail :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => cut ≤ j.val), sc.minusKernel i j =
        1 - ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => 2 * n + 1 - cut ≤ j.val),
          sc.plusKernel (reflIdx n i) j := by
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => cut ≤ j.val), sc.minusKernel i j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) => ¬ (2 * n + 1 - cut ≤ j.val)),
          sc.plusKernel (reflIdx n i) j := by
      unfold minusKernel
      refine Finset.sum_bij (fun j _ => reflIdx n j) ?_ ?_ ?_ ?_
      · intro j hj
        have := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [reflIdx]; omega⟩
      · intro j1 _ j2 _ heq
        have := congrArg (reflIdx n) heq
        simpa [reflIdx_involutive] using this
      · intro j hj
        have := (Finset.mem_filter.mp hj).2
        refine ⟨reflIdx n j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [reflIdx]; omega⟩,
          reflIdx_involutive n j⟩
      · intro j _; rfl
    rw [hbij]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (2 * n + 1) => 2 * n + 1 - cut ≤ j.val) (fun j => sc.plusKernel (reflIdx n i) j)
    linarith
  rw [hminus_tail, sc.plusKernel_tail_sum i cut,
    sc.plusKernel_tail_sum (reflIdx n i) (2 * n + 1 - cut)]
  have hqp : c.q < c.p := c.q_lt_p
  -- Check `downProb (refl i) ≤ upProb i` and `downProb i ≤ upProb (refl i)`.
  have h1 : sc.downProb (reflIdx n i).val ≤ sc.upProb i.val := by
    unfold downProb upProb reflIdx
    dsimp only
    by_cases hi0 : i.val = 2 * n
    · have hnot : ¬ (2 * n < n) := by omega
      simp [hi0, hnot]
    · by_cases hin : i.val < n
      · have hne : 2 * n - i.val ≠ 0 := by omega
        have hnot : ¬ (2 * n - i.val ≤ n) := by omega
        have hsub : 2 * n - i.val - n = n - i.val := by omega
        simp only [hne, hnot, hin, hsub, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right hqp.le (sc.arm.hv_pos (n - i.val) (by omega) (by omega)).le
      · have hne : 2 * n - i.val ≠ 0 := by omega
        have hle : 2 * n - i.val ≤ n := by omega
        have hlt2n : i.val < 2 * n := by omega
        have hsub : n - (2 * n - i.val) = i.val - n := by omega
        simp only [hne, hle, hin, hlt2n, hsub, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right hqp.le (sc.arm.hu_pos (i.val - n) (by omega)).le
  have h2 : sc.downProb i.val ≤ sc.upProb (reflIdx n i).val := by
    unfold downProb upProb reflIdx
    dsimp only
    by_cases hi0 : i.val = 0
    · have hnot1 : ¬ (2 * n < n) := by omega
      have hnot2 : ¬ (2 * n < 2 * n) := by omega
      simp [hi0, hnot1, hnot2]
    · by_cases hin : i.val ≤ n
      · have hnot : ¬ (2 * n - i.val < n) := by omega
        have hlt2n : 2 * n - i.val < 2 * n := by omega
        have hsub : 2 * n - i.val - n = n - i.val := by omega
        simp only [hi0, hin, hnot, hlt2n, hsub, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right hqp.le (sc.arm.hu_pos (n - i.val) (by omega)).le
      · have hlt : 2 * n - i.val < n := by omega
        have hsub : n - (2 * n - i.val) = i.val - n := by omega
        simp only [hi0, hin, hlt, hsub, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right hqp.le (sc.arm.hv_pos (i.val - n) (by omega) (by omega)).le
  have hr_val : (reflIdx n i).val = 2 * n - i.val := rfl
  rw [hr_val] at h1 h2 ⊢
  by_cases hcut : cut ≤ 2 * n
  · split_ifs <;> first | omega | linarith
  · have hsub0 : 2 * n + 1 - cut = 0 := by omega
    have hdn0 : sc.downProb 0 = 0 := by unfold downProb; simp
    have hup_nn := sc.upProb_nonneg i.val
    have hnot1 : ¬ (cut ≤ i.val) := by omega
    simp only [hsub0, hnot1, Nat.zero_le, ↓reduceIte]
    by_cases heq : 0 = 2 * n - i.val
    · rw [if_pos heq, ← heq, hdn0]
      split_ifs <;> linarith
    · rw [if_neg heq]
      split_ifs <;> linarith

/-- A symmetric stationary law `μ` for `sc` at switching rate `r` (Section 9, line 1017). -/
structure StationaryLaw (sc : SymmetricCounter c n) (r : ℝ) where
  μ : Fin (2 * n + 1) → ℝ
  hμ_nn : ∀ i, 0 ≤ μ i
  hμ_sum : ∑ i : Fin (2 * n + 1), μ i = 1
  hstat : ∀ j : Fin (2 * n + 1),
    μ j = ∑ i : Fin (2 * n + 1),
      ((1 - r) * μ i + r * μ (reflIdx n i)) * sc.plusKernel i j

namespace StationaryLaw

variable {sc : SymmetricCounter c n} {r : ℝ}

/-- Pre-update conditional mass `ν_i = (1 - r) μ_i + r μ_{-i}`. -/
def nu (sl : sc.StationaryLaw r) (i : Fin (2 * n + 1)) : ℝ :=
  (1 - r) * sl.μ i + r * sl.μ (reflIdx n i)

/-- Sign-decoded stationary error `E_r = ∑_{i < 0} μ_i + μ_0 / 2` (Section 9, line 1021). -/
noncomputable def signError (sl : sc.StationaryLaw r) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) => i.val < n), sl.μ i) +
    sl.μ ⟨n, by omega⟩ / 2

lemma signError_nonneg (sl : sc.StationaryLaw r) : 0 ≤ sl.signError := by
  unfold signError
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) => i.val < n), sl.μ i :=
    Finset.sum_nonneg fun i _ => sl.hμ_nn i
  have h2 := sl.hμ_nn ⟨n, by omega⟩
  linarith

lemma nu_nonneg (sl : sc.StationaryLaw r) (hr0 : 0 < r) (hr1 : r < 1) (i : Fin (2 * n + 1)) :
    0 ≤ sl.nu i := by
  unfold nu
  exact add_nonneg (mul_nonneg (by linarith) (sl.hμ_nn i)) (mul_nonneg hr0.le (sl.hμ_nn _))

lemma nu_zero_le_two_error (sl : sc.StationaryLaw r) :
    sl.nu ⟨n, by omega⟩ ≤ 2 * sl.signError := by
  have hrefl : reflIdx n ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
    ext
    simp only [reflIdx]
    omega
  have hnu0 : sl.nu ⟨n, by omega⟩ = sl.μ ⟨n, by omega⟩ := by
    unfold nu
    rw [hrefl]
    ring
  rw [hnu0]
  unfold signError
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) => i.val < n), sl.μ i :=
    Finset.sum_nonneg fun i _ => sl.hμ_nn i
  linarith

/-- Tail difference `z_j = ∑_{k ≥ j} (μ_k - μ_{-k})` for `0 ≤ j ≤ 2n + 1`. -/
def tailDiff (sl : sc.StationaryLaw r) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val),
    (sl.μ k - sl.μ (reflIdx n k))

lemma tailDiff_zero (sl : sc.StationaryLaw r) : sl.tailDiff 0 = 0 := by
  unfold tailDiff
  have hall : Finset.univ.filter (fun k : Fin (2 * n + 1) => 0 ≤ k.val) = Finset.univ := by
    ext k; simp
  rw [hall, Finset.sum_sub_distrib]
  have href : ∑ k : Fin (2 * n + 1), sl.μ (reflIdx n k) = ∑ k : Fin (2 * n + 1), sl.μ k := by
    refine Finset.sum_bij (fun k _ => reflIdx n k) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k1 _ k2 _ heq
      have := congrArg (reflIdx n) heq
      simpa [reflIdx_involutive] using this
    · intro k _; exact ⟨reflIdx n k, Finset.mem_univ _, reflIdx_involutive n k⟩
    · intro k _; rfl
  rw [href, sub_self]

lemma tailDiff_top (sl : sc.StationaryLaw r) : sl.tailDiff (2 * n + 1) = 0 := by
  unfold tailDiff
  apply Finset.sum_eq_zero
  intro k hk
  have := (Finset.mem_filter.mp hk).2
  omega

lemma tailDiff_symm (sl : sc.StationaryLaw r) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * n) :
    sl.tailDiff (2 * n + 1 - j) = sl.tailDiff j := by
  have h0 := sl.tailDiff_zero
  unfold tailDiff at h0 ⊢
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin (2 * n + 1) => 2 * n + 1 - j ≤ k.val))
      (Finset.univ.filter (fun k : Fin (2 * n + 1) => ¬ (2 * n + 1 - j ≤ k.val))) :=
    Finset.disjoint_filter_filter_not _ _ _
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin (2 * n + 1) => 2 * n + 1 - j ≤ k.val) (fun k => sl.μ k - sl.μ (reflIdx n k))
  have hall : Finset.univ.filter (fun k : Fin (2 * n + 1) => 0 ≤ k.val) = Finset.univ := by
    ext k; simp
  rw [hall] at h0
  have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => ¬ (2 * n + 1 - j ≤ k.val)),
        (sl.μ k - sl.μ (reflIdx n k)) =
      -(∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val),
        (sl.μ k - sl.μ (reflIdx n k))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => reflIdx n k) ?_ ?_ ?_ ?_
    · intro k hk
      have := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [reflIdx]; omega⟩
    · intro k1 _ k2 _ heq
      have := congrArg (reflIdx n) heq
      simpa [reflIdx_involutive] using this
    · intro k hk
      have := (Finset.mem_filter.mp hk).2
      refine ⟨reflIdx n k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [reflIdx]; omega⟩,
        reflIdx_involutive n k⟩
    · intro k _
      rw [reflIdx_involutive]
      ring
  linarith

lemma tailDiff_step (sl : sc.StationaryLaw r) (k : Fin (2 * n + 1)) :
    sl.tailDiff k.val - sl.tailDiff (k.val + 1) = sl.μ k - sl.μ (reflIdx n k) := by
  unfold tailDiff
  have hset : Finset.univ.filter (fun j : Fin (2 * n + 1) => k.val ≤ j.val) =
      insert k (Finset.univ.filter (fun j : Fin (2 * n + 1) => k.val + 1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hle
      by_cases heq : j.val = k.val
      · left; exact Fin.ext heq
      · right; omega
    · rintro (rfl | hge)
      · exact le_rfl
      · omega
  have hnot : k ∉ Finset.univ.filter (fun j : Fin (2 * n + 1) => k.val + 1 ≤ j.val) := by
    simp only [Finset.mem_filter]
    omega
  rw [hset, Finset.sum_insert hnot]
  ring

/-- **Exact edge cut balance** (Section 9, eq. line 1036 & `checks/check_memory_barrier.py`):
for every edge `(j - 1, j)` with `1 ≤ j ≤ 2n`,
`upProb(j - 1) ν_{j - 1} - downProb(j) ν_j = r * tailDiff(j)`. -/
theorem edge_cut_balance (sl : sc.StationaryLaw r) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * n) :
    sc.upProb (j - 1) * sl.nu ⟨j - 1, by omega⟩ - sc.downProb j * sl.nu ⟨j, by omega⟩ =
      r * sl.tailDiff j := by
  have hsum_mu : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val), sl.μ k =
      ∑ i : Fin (2 * n + 1), sl.nu i *
        (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val), sc.plusKernel i k) := by
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val), sl.μ k
        = ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val),
            ∑ i : Fin (2 * n + 1), sl.nu i * sc.plusKernel i k :=
          Finset.sum_congr rfl fun k _ => sl.hstat k
      _ = ∑ i : Fin (2 * n + 1),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val),
              sl.nu i * sc.plusKernel i k := Finset.sum_comm
      _ = ∑ i : Fin (2 * n + 1), sl.nu i *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val),
              sc.plusKernel i k) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum]
  have hsum_rhs : ∑ i : Fin (2 * n + 1), sl.nu i *
        (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val), sc.plusKernel i k) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) => j ≤ i.val), sl.nu i) +
        sc.upProb (j - 1) * sl.nu ⟨j - 1, by omega⟩ -
        sc.downProb j * sl.nu ⟨j, by omega⟩ := by
    have hterm : ∀ i : Fin (2 * n + 1),
        sl.nu i * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val),
          sc.plusKernel i k) =
        (if j ≤ i.val then sl.nu i else 0) +
        (if i = ⟨j - 1, by omega⟩ then sc.upProb (j - 1) * sl.nu i else 0) -
        (if i = ⟨j, by omega⟩ then sc.downProb j * sl.nu i else 0) := by
      intro i
      rw [sc.plusKernel_tail_sum i j]
      by_cases h1 : j ≤ i.val
      · by_cases heq : j = i.val
        · have hi1 : i = ⟨j, by omega⟩ := Fin.ext heq.symm
          have hne : i ≠ ⟨j - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_pos h1, if_pos heq, if_pos h1, if_neg hne, if_pos hi1, heq]
          ring
        · have hne1 : i ≠ ⟨j, by omega⟩ := fun h => heq (congrArg Fin.val h).symm
          have hne2 : i ≠ ⟨j - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [h1, heq, hne1, hne2]
      · by_cases hup : j = i.val + 1
        · have hi2 : i = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hne1 : i ≠ ⟨j, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hj1' : j - 1 = i.val := by omega
          rw [if_neg h1, if_pos hup, if_neg h1, if_pos hi2, if_neg hne1, hj1']
          ring
        · have hne1 : i ≠ ⟨j, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : i ≠ ⟨j - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [h1, hup, hne1, hne2]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_filter]
    simp
  have hdiff : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val), sl.μ k) -
      (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) => j ≤ k.val), sl.nu k) =
      r * sl.tailDiff j := by
    unfold tailDiff nu
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  linarith

/-- **Stationary stochastic tail dominance** `μ_+ ⪰_st μ_-` (`tailDiff j ≥ 0` for all `j`),
proved directly from exact cut balance via the discrete maximum principle (Section 9, line 1031). -/
theorem stationary_tail_order (sl : sc.StationaryLaw r) (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ∀ j : ℕ, 0 ≤ sl.tailDiff j := by
  have hne : (Finset.Icc 1 (2 * n)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := sc.arm.hn; omega⟩⟩
  obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image (Finset.Icc 1 (2 * n)) sl.tailDiff hne
  have hj0 := Finset.mem_Icc.mp hj0_mem
  have hmin_nn : 0 ≤ sl.tailDiff j0 := by
    by_contra hlt
    push_neg at hlt
    have hprev_ge : sl.tailDiff j0 ≤ sl.tailDiff (j0 - 1) := by
      by_cases h1 : j0 = 1
      · subst h1
        rw [Nat.sub_self, sl.tailDiff_zero]
        exact hlt.le
      · exact hj0_min (j0 - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hnext_ge : sl.tailDiff j0 ≤ sl.tailDiff (j0 + 1) := by
      by_cases h2 : j0 = 2 * n
      · subst h2
        rw [sl.tailDiff_top]
        exact hlt.le
      · exact hj0_min (j0 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    -- Combine cut balance at `j0` and at `j' = 2n + 1 - j0`.
    let j' := 2 * n + 1 - j0
    have hj'1 : 1 ≤ j' := by dsimp only [j']; omega
    have hj'2 : j' ≤ 2 * n := by dsimp only [j']; omega
    have hbal1 := sl.edge_cut_balance hj0.1 hj0.2
    have hbal2 := sl.edge_cut_balance hj'1 hj'2
    rw [sl.tailDiff_symm hj0.1 hj0.2] at hbal2
    -- Identify the common positive coefficients `α, β` across the reflected edge pair.
    have hpair : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        sc.upProb (j0 - 1) = c.p * α ∧ sc.downProb j0 = c.q * β ∧
        sc.upProb (j' - 1) = c.p * β ∧ sc.downProb j' = c.q * α := by
      by_cases hle : j0 ≤ n
      · refine ⟨sc.arm.v (n - (j0 - 1)), sc.arm.u (n - j0),
          (sc.arm.hv_pos _ (by omega) (by omega)).le, (sc.arm.hu_pos _ (by omega)).le, ?_, ?_, ?_, ?_⟩
        · unfold upProb
          have : j0 - 1 < n := by omega
          simp [this]
        · unfold downProb
          have hne0 : j0 ≠ 0 := by omega
          simp [hne0, hle]
        · unfold upProb
          have h1 : ¬ (j' - 1 < n) := by dsimp only [j']; omega
          have h2 : j' - 1 < 2 * n := by dsimp only [j']; omega
          have hsub : j' - 1 - n = n - j0 := by dsimp only [j']; omega
          simp [h1, h2, hsub]
        · unfold downProb
          have hne0 : j' ≠ 0 := by dsimp only [j']; omega
          have hnot : ¬ (j' ≤ n) := by dsimp only [j']; omega
          have hsub : j' - n = n - (j0 - 1) := by dsimp only [j']; omega
          simp [hne0, hnot, hsub]
      · push_neg at hle
        refine ⟨sc.arm.u (j0 - 1 - n), sc.arm.v (j0 - n),
          (sc.arm.hu_pos _ (by omega)).le, (sc.arm.hv_pos _ (by omega) (by omega)).le, ?_, ?_, ?_, ?_⟩
        · unfold upProb
          have h1 : ¬ (j0 - 1 < n) := by omega
          have h2 : j0 - 1 < 2 * n := by omega
          simp [h1, h2]
        · unfold downProb
          have hne0 : j0 ≠ 0 := by omega
          have hnot : ¬ (j0 ≤ n) := by omega
          simp [hne0, hnot]
        · unfold upProb
          have h1 : j' - 1 < n := by dsimp only [j']; omega
          have hsub : n - (j' - 1) = j0 - n := by dsimp only [j']; omega
          simp [h1, hsub]
        · unfold downProb
          have hne0 : j' ≠ 0 := by dsimp only [j']; omega
          have hle' : j' ≤ n := by dsimp only [j']; omega
          have hsub : n - j' = j0 - 1 - n := by dsimp only [j']; omega
          simp [hne0, hle', hsub]
    obtain ⟨α, β, hα, hβ, hu1, hd1, hu2, hd2⟩ := hpair
    -- Identify the reflected indices `⟨j' - 1, _⟩ = reflIdx n ⟨j0, _⟩` and `⟨j', _⟩ = reflIdx n ⟨j0 - 1, _⟩`.
    let idxA : Fin (2 * n + 1) := ⟨j0 - 1, by omega⟩
    let idxB : Fin (2 * n + 1) := ⟨j0, by omega⟩
    have hrefB : (⟨j' - 1, by omega⟩ : Fin (2 * n + 1)) = reflIdx n idxB := by
      ext; dsimp only [idxB, j', reflIdx]; omega
    have hrefA : (⟨j', by omega⟩ : Fin (2 * n + 1)) = reflIdx n idxA := by
      ext; dsimp only [idxA, j', reflIdx]; omega
    rw [hu1, hd1] at hbal1
    rw [hu2, hd2, hrefB, hrefA] at hbal2
    -- Express `ν(k) - ν(refl k) = (1 - 2r) (μ(k) - μ(refl k))` via `tailDiff_step`.
    have hΔA : sl.nu idxA - sl.nu (reflIdx n idxA) =
        (1 - 2 * r) * (sl.tailDiff (j0 - 1) - sl.tailDiff j0) := by
      have hstep := sl.tailDiff_step idxA
      have hval : idxA.val = j0 - 1 := rfl
      have heq : idxA.val + 1 = j0 := by omega
      rw [heq, hval] at hstep
      unfold nu
      rw [reflIdx_involutive, hstep]
      ring
    have hΔB : sl.nu idxB - sl.nu (reflIdx n idxB) =
        (1 - 2 * r) * (sl.tailDiff j0 - sl.tailDiff (j0 + 1)) := by
      have hstep := sl.tailDiff_step idxB
      have hval : idxB.val = j0 := rfl
      rw [hval] at hstep
      unfold nu
      rw [reflIdx_involutive, hstep]
      ring
    have hpq : c.p + c.q = 1 := c.p_add_q
    have hsA_nn : 0 ≤ sl.nu idxA + sl.nu (reflIdx n idxA) :=
      add_nonneg (sl.nu_nonneg hr0 (by linarith) _) (sl.nu_nonneg hr0 (by linarith) _)
    have hsB_nn : 0 ≤ sl.nu idxB + sl.nu (reflIdx n idxB) :=
      add_nonneg (sl.nu_nonneg hr0 (by linarith) _) (sl.nu_nonneg hr0 (by linarith) _)
    have hident : 2 * r * sl.tailDiff j0 =
        ((c.p - c.q) / 2) * (α * (sl.nu idxA + sl.nu (reflIdx n idxA)) +
          β * (sl.nu idxB + sl.nu (reflIdx n idxB))) +
        ((1 - 2 * r) / 2) * α * (sl.tailDiff (j0 - 1) - sl.tailDiff j0) +
        ((1 - 2 * r) / 2) * β * (sl.tailDiff (j0 + 1) - sl.tailDiff j0) := by
      have hadd : r * sl.tailDiff j0 + r * sl.tailDiff j0 =
          (c.p * α * sl.nu idxA - c.q * β * sl.nu idxB) +
          (c.p * β * sl.nu (reflIdx n idxB) - c.q * α * sl.nu (reflIdx n idxA)) := by
        dsimp only [idxA, idxB]
        linarith
      have hsum : 2 * r * sl.tailDiff j0 =
          α * (c.p * sl.nu idxA - c.q * sl.nu (reflIdx n idxA)) +
          β * (c.p * sl.nu (reflIdx n idxB) - c.q * sl.nu idxB) := by
        have h2 : 2 * r * sl.tailDiff j0 = r * sl.tailDiff j0 + r * sl.tailDiff j0 := by ring
        rw [h2, hadd]
        ring
      have hq_eq : c.q = 1 - c.p := by linarith
      have h1 : c.p * sl.nu idxA - c.q * sl.nu (reflIdx n idxA) =
          ((c.p - c.q) / 2) * (sl.nu idxA + sl.nu (reflIdx n idxA)) +
          (1 / 2) * (sl.nu idxA - sl.nu (reflIdx n idxA)) := by
        rw [hq_eq]
        ring
      have h2 : c.p * sl.nu (reflIdx n idxB) - c.q * sl.nu idxB =
          ((c.p - c.q) / 2) * (sl.nu idxB + sl.nu (reflIdx n idxB)) -
          (1 / 2) * (sl.nu idxB - sl.nu (reflIdx n idxB)) := by
        rw [hq_eq]
        ring
      rw [hsum, h1, h2, hΔA, hΔB]
      ring
    have hrhs_nn : 0 ≤ ((c.p - c.q) / 2) * (α * (sl.nu idxA + sl.nu (reflIdx n idxA)) +
          β * (sl.nu idxB + sl.nu (reflIdx n idxB))) +
        ((1 - 2 * r) / 2) * α * (sl.tailDiff (j0 - 1) - sl.tailDiff j0) +
        ((1 - 2 * r) / 2) * β * (sl.tailDiff (j0 + 1) - sl.tailDiff j0) := by
      have ht1 : 0 ≤ ((c.p - c.q) / 2) * (α * (sl.nu idxA + sl.nu (reflIdx n idxA)) +
          β * (sl.nu idxB + sl.nu (reflIdx n idxB))) :=
        mul_nonneg (by linarith [c.q_lt_p]) (add_nonneg (mul_nonneg hα hsA_nn) (mul_nonneg hβ hsB_nn))
      have ht2 : 0 ≤ ((1 - 2 * r) / 2) * α * (sl.tailDiff (j0 - 1) - sl.tailDiff j0) :=
        mul_nonneg (mul_nonneg (by linarith) hα) (by linarith)
      have ht3 : 0 ≤ ((1 - 2 * r) / 2) * β * (sl.tailDiff (j0 + 1) - sl.tailDiff j0) :=
        mul_nonneg (mul_nonneg (by linarith) hβ) (by linarith)
      linarith
    have hlhs_neg : 2 * r * sl.tailDiff j0 < 0 := mul_neg_of_pos_of_neg (by linarith) hlt
    linarith
  intro j
  by_cases hj0' : j = 0
  · subst hj0'; rw [sl.tailDiff_zero]
  · by_cases hj2 : j ≤ 2 * n
    · exact le_trans hmin_nn (hj0_min j (Finset.mem_Icc.mpr ⟨by omega, hj2⟩))
    · have hzero : sl.tailDiff j = 0 := by
        unfold tailDiff
        apply Finset.sum_eq_zero
        intro k hk
        have := (Finset.mem_filter.mp hk).2
        omega
      rw [hzero]

/-- **Prefix barrier product bound** (Section 9, line 1040 & `checks/check_memory_barrier.py`):
for every `i ≤ n`, `ν(n + i) ≤ ν(n) * exp(∑_{j=1}^i β_j)`. -/
theorem prefix_barrier_bound (sl : sc.StationaryLaw r) (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ∀ i (hi : i ≤ n), sl.nu ⟨n + i, by omega⟩ ≤
      sl.nu ⟨n, by omega⟩ * Real.exp (∑ j ∈ Finset.Icc 1 i, sc.arm.beta j) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp
  | succ i ih =>
    intro hi
    have hbal := sl.edge_cut_balance (j := n + i + 1) (by omega) (by omega)
    have htail := sl.stationary_tail_order hr0 hr1 (n + i + 1)
    have hup_eq : sc.upProb (n + i + 1 - 1) = c.p * sc.arm.u i := by
      rw [Nat.add_sub_cancel]
      unfold upProb
      have h1 : ¬ (n + i < n) := by omega
      have h2 : n + i < 2 * n := by omega
      simp only [h1, h2, Nat.add_sub_cancel_left, ↓reduceIte]
    have hdn_eq : sc.downProb (n + i + 1) = c.q * sc.arm.v (i + 1) := by
      unfold downProb
      have h1 : n + i + 1 ≠ 0 := by omega
      have h2 : ¬ (n + i + 1 ≤ n) := by omega
      have h3 : n + i + 1 - n = i + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
    rw [hup_eq, hdn_eq] at hbal
    have hqv_pos : 0 < c.q * sc.arm.v (i + 1) :=
      mul_pos c.q_pos (sc.arm.hv_pos (i + 1) (by omega) hi)
    have hidx_prev : (⟨n + i + 1 - 1, by omega⟩ : Fin (2 * n + 1)) = ⟨n + i, by omega⟩ := by
      ext; dsimp only; omega
    have hidx_cur : (⟨n + i + 1, by omega⟩ : Fin (2 * n + 1)) = ⟨n + (i + 1), by omega⟩ := by
      ext; dsimp only; omega
    rw [hidx_prev, hidx_cur] at hbal
    have hstep_le : sl.nu ⟨n + (i + 1), by omega⟩ ≤
        (c.p * sc.arm.u i / (c.q * sc.arm.v (i + 1))) * sl.nu ⟨n + i, by omega⟩ := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hqv_pos]
      have hrt : 0 ≤ r * sl.tailDiff (n + i + 1) := mul_nonneg hr0.le htail
      linarith
    have hexp_step : Real.exp (sc.arm.beta (i + 1)) =
        c.p * sc.arm.u i / (c.q * sc.arm.v (i + 1)) := by
      have := sc.arm.exp_beta (l := i + 1) (by omega) hi
      simpa using this
    have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : i + 1 ∉ Finset.Icc 1 i := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, Real.exp_add, hexp_step]
    have hih := ih (by omega)
    have hratio_nn : 0 ≤ c.p * sc.arm.u i / (c.q * sc.arm.v (i + 1)) :=
      div_nonneg (mul_nonneg c.p_pos.le (sc.arm.hu_pos i (by omega)).le) hqv_pos.le
    calc sl.nu ⟨n + (i + 1), by omega⟩
        ≤ (c.p * sc.arm.u i / (c.q * sc.arm.v (i + 1))) * sl.nu ⟨n + i, by omega⟩ := hstep_le
      _ ≤ (c.p * sc.arm.u i / (c.q * sc.arm.v (i + 1))) *
            (sl.nu ⟨n, by omega⟩ * Real.exp (∑ j ∈ Finset.Icc 1 i, sc.arm.beta j)) :=
          mul_le_mul_of_nonneg_left hih hratio_nn
      _ = sl.nu ⟨n, by omega⟩ *
            (c.p * sc.arm.u i / (c.q * sc.arm.v (i + 1)) *
              Real.exp (∑ j ∈ Finset.Icc 1 i, sc.arm.beta j)) := by ring

/-- **First-mass barrier threshold and occupation bridge** (Section 9, lines 1041–1065):
given `δ ∈ (0, 1)` with `2 E_r + δ < 1`, there exists `i ∈ {1, …, n}` with:
1. switch-time weight `w = ∑_{j=i}^n μ(n + j) ≥ 1 - 2 E_r - δ`,
2. positive error `0 < E_r` and barrier `Xi_i ≥ log ((1 - r) δ / (2 n E_r))`,
3. reflected discounted occupation bound `E_r ≥ (r w / (1 - r)) (D_i^{ref} - 1)`. -/
theorem barrier_occupation_bridge (sl : sc.StationaryLaw r) (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_small : 2 * sl.signError + δ < 1) :
    ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n),
      let armR := sc.arm.truncate i hi1 hin
      let w := ∑ k ∈ Finset.Icc i n, if h : k ≤ n then sl.μ ⟨n + k, by omega⟩ else 0
      0 < sl.signError ∧
      1 - 2 * sl.signError - δ ≤ w ∧
      Real.log ((1 - r) * δ / (2 * (n : ℝ) * sl.signError)) ≤ armR.Xi ∧
      (r / (1 - r)) * w * (armR.discountTime r i - 1) ≤ sl.signError := by
  let cum : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc 1 k, if h : j ≤ n then sl.μ ⟨n + j, by omega⟩ else 0
  have hcum_n : 1 - 2 * sl.signError ≤ cum n := by
    have hsplit_all : ∑ x : Fin (2 * n + 1), sl.μ x =
        (∑ x ∈ Finset.univ.filter (fun x : Fin (2 * n + 1) => x.val < n), sl.μ x) +
        sl.μ ⟨n, by omega⟩ + cum n := by
      have hpos_eq : cum n =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * n + 1) => n < x.val), sl.μ x := by
        dsimp only [cum]
        refine Finset.sum_bij (fun j hj => (⟨n + j, by have := (Finset.mem_Icc.mp hj).2; omega⟩ : Fin (2 * n + 1)))
          ?_ ?_ ?_ ?_
        · intro j hj
          have := Finset.mem_Icc.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro j1 hj1 j2 hj2 heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          refine ⟨x.val - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          ext; dsimp only; omega
        · intro j hj
          have hj' := (Finset.mem_Icc.mp hj).2
          simp [hj']
      rw [hpos_eq]
      have htri : ∀ x : Fin (2 * n + 1),
          sl.μ x = (if x.val < n then sl.μ x else 0) +
            (if x = ⟨n, by omega⟩ then sl.μ x else 0) +
            (if n < x.val then sl.μ x else 0) := by
        intro x
        by_cases h1 : x.val < n
        · have h2 : x ≠ ⟨n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          have h3 : ¬ (n < x.val) := by omega
          simp [h1, h2, h3]
        · by_cases h2 : x.val = n
          · have heq : x = ⟨n, by omega⟩ := Fin.ext h2
            have h3 : ¬ (n < x.val) := by omega
            simp [h1, heq, h3]
          · have hne : x ≠ ⟨n, by omega⟩ := fun h => h2 (congrArg Fin.val h)
            have h3 : n < x.val := by omega
            simp [h1, hne, h3]
      rw [Finset.sum_congr rfl fun x _ => htri x, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Finset.sum_filter]
        · simp
      · rw [Finset.sum_filter]
    rw [sl.hμ_sum] at hsplit_all
    unfold signError
    have hnn : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * n + 1) => x.val < n), sl.μ x :=
      Finset.sum_nonneg fun x _ => sl.hμ_nn x
    linarith
  let S := (Finset.Icc 1 n).filter (fun k => δ ≤ cum k)
  have hS_ne : S.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨sc.arm.hn, le_rfl⟩,
    by linarith⟩⟩
  obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image S id hS_ne
  have hk0_filt := Finset.mem_filter.mp hk0_mem
  have hk0_Icc := Finset.mem_Icc.mp hk0_filt.1
  have hcum_k0 : δ ≤ cum k0 := hk0_filt.2
  have hcum_prev : cum (k0 - 1) < δ := by
    by_cases h1 : k0 = 1
    · subst h1
      simp [cum, hδ0]
    · by_contra hge
      push_neg at hge
      have hmem : k0 - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
      have hle := hk0_min (k0 - 1) hmem
      dsimp only [id] at hle
      omega
  have hk0_ne : (Finset.Icc 1 k0).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk0_Icc.1⟩⟩
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image (Finset.Icc 1 k0)
    (fun j => if h : j ≤ n then sl.μ ⟨n + j, by omega⟩ else 0) hk0_ne
  have hi_Icc := Finset.mem_Icc.mp hi_mem
  have hi1 : 1 ≤ i := hi_Icc.1
  have hin : i ≤ n := le_trans hi_Icc.2 hk0_Icc.2
  have hμi_ge : δ / (n : ℝ) ≤ sl.μ ⟨n + i, by omega⟩ := by
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := sc.arm.hn; omega)
    rw [div_le_iff₀ hn_pos]
    have hsum_le : cum k0 ≤ (k0 : ℝ) * sl.μ ⟨n + i, by omega⟩ := by
      dsimp only [cum]
      calc ∑ j ∈ Finset.Icc 1 k0, (if h : j ≤ n then sl.μ ⟨n + j, by omega⟩ else 0)
          ≤ ∑ _j ∈ Finset.Icc 1 k0, sl.μ ⟨n + i, by omega⟩ := by
            apply Finset.sum_le_sum
            intro j hj
            have hmax := hi_max j hj
            simpa [hin] using hmax
        _ = (k0 : ℝ) * sl.μ ⟨n + i, by omega⟩ := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : k0 + 1 - 1 = k0 := by omega
            rw [this]
    have hk0_le : (k0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk0_Icc.2
    have hμi_nn := sl.hμ_nn ⟨n + i, by omega⟩
    nlinarith
  have hw_ge : 1 - 2 * sl.signError - δ ≤
      ∑ k ∈ Finset.Icc i n, if h : k ≤ n then sl.μ ⟨n + k, by omega⟩ else 0 := by
    have hsplit : cum n = cum (i - 1) +
        ∑ k ∈ Finset.Icc i n, if h : k ≤ n then sl.μ ⟨n + k, by omega⟩ else 0 := by
      dsimp only [cum]
      have hdisj : Disjoint (Finset.Icc 1 (i - 1)) (Finset.Icc i n) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have := (Finset.mem_Icc.mp h1).2
        have := (Finset.mem_Icc.mp h2).1
        omega
      have hunion : Finset.Icc 1 n = Finset.Icc 1 (i - 1) ∪ Finset.Icc i n := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hcum_mono : cum (i - 1) ≤ cum (k0 - 1) := by
      dsimp only [cum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        have := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      · intro j _ _
        split_ifs
        · exact sl.hμ_nn _
        · exact le_rfl
    linarith
  -- Barrier bound `(1 - r) δ / n ≤ ν(n + i) ≤ 2 E_r exp(Xi_i)`.
  have hnu_ge : (1 - r) * (δ / (n : ℝ)) ≤ sl.nu ⟨n + i, by omega⟩ := by
    unfold nu
    have h1 := mul_le_mul_of_nonneg_left hμi_ge (show 0 ≤ 1 - r by linarith)
    have h2 : 0 ≤ r * sl.μ (reflIdx n ⟨n + i, by omega⟩) := mul_nonneg hr0.le (sl.hμ_nn _)
    linarith
  have hbar := sl.prefix_barrier_bound hr0 hr1 i hin
  have hnu0 := sl.nu_zero_le_two_error
  have hbar_E : (1 - r) * (δ / (n : ℝ)) ≤
      2 * sl.signError * Real.exp (sc.arm.truncate i hi1 hin).Xi := by
    have hXi_eq : (sc.arm.truncate i hi1 hin).Xi = ∑ j ∈ Finset.Icc 1 i, sc.arm.beta j := rfl
    rw [hXi_eq]
    have h1 := mul_le_mul_of_nonneg_right hnu0 (Real.exp_pos (∑ j ∈ Finset.Icc 1 i, sc.arm.beta j)).le
    linarith
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := sc.arm.hn; omega)
  have hE_pos : 0 < sl.signError := by
    by_contra hle
    push_neg at hle
    have h0 : sl.signError = 0 := le_antisymm hle sl.signError_nonneg
    rw [h0] at hbar_E
    have hpos : 0 < (1 - r) * (δ / (n : ℝ)) := mul_pos (by linarith) (div_pos hδ0 hn_pos)
    linarith
  have hXi_lb : Real.log ((1 - r) * δ / (2 * (n : ℝ) * sl.signError)) ≤
      (sc.arm.truncate i hi1 hin).Xi := by
    have h1r : 0 < 1 - r := by linarith
    have harg_pos : 0 < (1 - r) * δ / (2 * (n : ℝ) * sl.signError) := by positivity
    rw [← Real.exp_le_exp, Real.exp_log harg_pos, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hbar_E hn_pos.le
    have hL : (n : ℝ) * ((1 - r) * (δ / (n : ℝ))) = (1 - r) * δ := by
      field_simp [hn_pos.ne'] <;> ring
    have hR : (n : ℝ) * (2 * sl.signError * Real.exp (sc.arm.truncate i hi1 hin).Xi) =
        Real.exp (sc.arm.truncate i hi1 hin).Xi * (2 * (n : ℝ) * sl.signError) := by ring
    linarith
  -- Occupation bound via `wrong_arm_occupation_one_side` on `minusKernel` + `discount_ge_reflected`.
  have hocc : (r / (1 - r)) *
      (∑ k ∈ Finset.Icc i n, if h : k ≤ n then sl.μ ⟨n + k, by omega⟩ else 0) *
      ((sc.arm.truncate i hi1 hin).discountTime r i - 1) ≤ sl.signError := by
    let μM : Fin (2 * n + 1) → ℝ := fun x => sl.μ (reflIdx n x)
    let fM : Fin (2 * n + 1) → ℝ := fun x => if n < x.val then 1 else 0
    let emb : ℕ → Fin (2 * n + 1) := fun k =>
      if h : k ≤ n then ⟨n + k, by omega⟩ else ⟨0, by omega⟩
    have hstatM : ∀ j : Fin (2 * n + 1),
        μM j = ∑ x : Fin (2 * n + 1), ((1 - r) * μM x + r * sl.μ x) * sc.minusKernel x j := by
      intro j
      dsimp only [μM, minusKernel]
      rw [sl.hstat (reflIdx n j)]
      refine Finset.sum_bij (fun x _ => reflIdx n x) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x1 _ x2 _ heq
        have := congrArg (reflIdx n) heq
        simpa [reflIdx_involutive] using this
      · intro x _; exact ⟨reflIdx n x, Finset.mem_univ _, reflIdx_involutive n x⟩
      · intro x _; rw [reflIdx_involutive]
    have hKm_arm : ∀ k, 1 ≤ k → k ≤ n →
        ∀ D : ℕ → ℝ, D 0 = 0 →
          ∑ j : Fin (2 * n + 1), sc.minusKernel (emb k) j *
              (∑ l ∈ Finset.Icc 1 n, if j = emb l then D l else 0) =
            (1 - c.p * sc.arm.v k - (if k < n then c.q * sc.arm.u k else 0)) * D k +
            c.p * sc.arm.v k * D (k - 1) +
            (if k < n then c.q * sc.arm.u k * D (k + 1) else 0) := by
      intro k hk1 hkn D hD0
      let i0 : Fin (2 * n + 1) := ⟨n - k, by omega⟩
      have hi0_val : i0.val = n - k := rfl
      have href_emb : reflIdx n (emb k) = i0 := by
        ext; dsimp only [emb, reflIdx, i0]; simp only [hkn, ↓reduceDIte]; omega
      have hup_i0 : sc.upProb i0.val = c.p * sc.arm.v k := by
        unfold upProb
        have hlt : i0.val < n := by dsimp only [i0]; omega
        have hsub : n - i0.val = k := by dsimp only [i0]; omega
        simp [hlt, hsub]
      have hdn_i0 : sc.downProb i0.val = if k < n then c.q * sc.arm.u k else 0 := by
        unfold downProb
        by_cases hlt : k < n
        · have hne0 : i0.val ≠ 0 := by dsimp only [i0]; omega
          have hle : i0.val ≤ n := by dsimp only [i0]; omega
          have hsub : n - i0.val = k := by dsimp only [i0]; omega
          simp [hlt, hne0, hle, hsub]
        · have hi00 : i0.val = 0 := by dsimp only [i0]; omega
          simp [hlt, hi00]
      let g : Fin (2 * n + 1) → ℝ := fun j => ∑ l ∈ Finset.Icc 1 n, if j = emb l then D l else 0
      have hg_eval : ∀ l (hl : l ≤ n), g ⟨n + l, by omega⟩ = D l := by
        intro l hl
        dsimp only [g]
        by_cases hl0 : l = 0
        · subst hl0
          rw [hD0]
          apply Finset.sum_eq_zero
          intro m hm
          have hm' := Finset.mem_Icc.mp hm
          have hne : (⟨n, by omega⟩ : Fin (2 * n + 1)) ≠ emb m := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp only [emb] at hv
            simp only [hm'.2, ↓reduceDIte] at hv
            omega
          simp [hne]
        · rw [Finset.sum_eq_single l]
          · dsimp only [emb]; simp only [hl, ↓reduceDIte, ↓reduceIte]
          · intro m hm hne
            have hm' := Finset.mem_Icc.mp hm
            have hneq : (⟨n + l, by omega⟩ : Fin (2 * n + 1)) ≠ emb m := by
              intro heq
              have hv := congrArg Fin.val heq
              dsimp only [emb] at hv
              simp only [hm'.2, ↓reduceDIte] at hv
              omega
            simp [hneq]
          · intro hnot
            exact absurd (Finset.mem_Icc.mpr ⟨by omega, hl⟩) hnot
      have hbij_g : ∑ j : Fin (2 * n + 1), sc.minusKernel (emb k) j * g j =
          ∑ j : Fin (2 * n + 1), sc.plusKernel i0 j * g (reflIdx n j) := by
        unfold minusKernel
        rw [href_emb]
        refine Finset.sum_bij (fun j _ => reflIdx n j) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j1 _ j2 _ heq
          have := congrArg (reflIdx n) heq
          simpa [reflIdx_involutive] using this
        · intro j _; exact ⟨reflIdx n j, Finset.mem_univ _, reflIdx_involutive n j⟩
        · intro j _; rw [reflIdx_involutive]
      -- Expand `plusKernel i0` into its three neighbors `{i0, i0 + 1, i0 - 1}`.
      have h3 : ∑ j : Fin (2 * n + 1), sc.plusKernel i0 j * g (reflIdx n j) =
          (1 - sc.upProb i0.val - sc.downProb i0.val) * g (reflIdx n i0) +
          sc.upProb i0.val * g (reflIdx n ⟨i0.val + 1, by omega⟩) +
          (if h : 0 < i0.val then sc.downProb i0.val * g (reflIdx n ⟨i0.val - 1, by omega⟩) else 0) := by
        have hsplit : ∀ j : Fin (2 * n + 1),
            sc.plusKernel i0 j * g (reflIdx n j) =
              (if j = i0 then (1 - sc.upProb i0.val - sc.downProb i0.val) * g (reflIdx n i0) else 0) +
              (if j.val = i0.val + 1 then sc.upProb i0.val * g (reflIdx n j) else 0) +
              (if j.val + 1 = i0.val then sc.downProb i0.val * g (reflIdx n j) else 0) := by
          intro j
          unfold plusKernel
          by_cases hup : j.val = i0.val + 1
          · have hne : j ≠ i0 := fun h => by subst h; omega
            have hnd : ¬ (i0.val + 1 + 1 = i0.val) := by omega
            simp [hup, hne, hnd]
          · by_cases hdn : j.val + 1 = i0.val
            · have hne : j ≠ i0 := fun h => by subst h; omega
              simp [hup, hdn, hne]
            · by_cases heq : j = i0
              · subst heq; simp [hup, hdn]
              · simp [hup, hdn, heq]
        rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · simp
          · let j1 : Fin (2 * n + 1) := ⟨i0.val + 1, by omega⟩
            rw [Finset.sum_eq_single j1]
            · simp [j1]
            · intro j _ hne
              have : ¬ (j.val = i0.val + 1) := fun h => hne (Fin.ext h)
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ j1) hnot
        · by_cases hpos : 0 < i0.val
          · rw [dif_pos hpos]
            let j2 : Fin (2 * n + 1) := ⟨i0.val - 1, by omega⟩
            rw [Finset.sum_eq_single j2]
            · have : j2.val + 1 = i0.val := by dsimp only [j2]; omega
              simp [this, j2]
            · intro j _ hne
              have : ¬ (j.val + 1 = i0.val) := fun h => hne (Fin.ext (by dsimp only [j2]; omega))
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ j2) hnot
          · rw [dif_neg hpos]
            apply Finset.sum_eq_zero; intro j _
            have : ¬ (j.val + 1 = i0.val) := by omega
            simp [this]
      rw [hbij_g, h3, hup_i0, hdn_i0]
      have hr0' : reflIdx n i0 = ⟨n + k, by omega⟩ := by ext; dsimp only [i0, reflIdx]; omega
      have hr1' : reflIdx n ⟨i0.val + 1, by omega⟩ = ⟨n + (k - 1), by omega⟩ := by
        ext; dsimp only [i0, reflIdx]; omega
      rw [hr0', hr1', hg_eval k hkn, hg_eval (k - 1) (by omega)]
      by_cases hkn_lt : k < n
      · have hpos : 0 < i0.val := by dsimp only [i0]; omega
        rw [dif_pos hpos]
        simp only [hkn_lt, ↓reduceIte]
        have hr2' : reflIdx n ⟨i0.val - 1, by omega⟩ = ⟨n + (k + 1), by omega⟩ := by
          ext; dsimp only [i0, reflIdx]; omega
        rw [hr2', hg_eval (k + 1) hkn_lt]
      · have hnot : ¬ (0 < i0.val) := by dsimp only [i0]; omega
        rw [dif_neg hnot]
        simp only [hkn_lt, ↓reduceIte]
    have hocc_full := wrong_arm_occupation_one_side hr0 (by linarith) sc.arm sc.minusKernel
      sc.minusKernel_nonneg μM sl.μ fM (fun x => sl.hμ_nn _) sl.hμ_nn
      (fun x => by dsimp only [fM]; split_ifs <;> linarith) hstatM emb
      (fun a b ha1 han hb1 hbn heq => by
        have hv := congrArg Fin.val heq
        dsimp only [emb] at hv
        simp only [han, hbn, ↓reduceDIte] at hv
        omega)
      (fun k hk1 hkn => by
        dsimp only [fM, emb]
        simp only [hkn, ↓reduceDIte]
        have hlt : n < n + k := by omega
        simp [hlt])
      hKm_arm hi1 hin
    have hfM_le : ∑ x : Fin (2 * n + 1), μM x * fM x ≤ sl.signError := by
      have hbij : ∑ x : Fin (2 * n + 1), μM x * fM x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * n + 1) => x.val < n), sl.μ x := by
        dsimp only [μM, fM]
        have hfilt : ∑ x : Fin (2 * n + 1), sl.μ (reflIdx n x) * (if n < x.val then 1 else 0) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * n + 1) => n < x.val), sl.μ (reflIdx n x) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> ring
        rw [hfilt]
        refine Finset.sum_bij (fun x _ => reflIdx n x) ?_ ?_ ?_ ?_
        · intro x hx
          have := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [reflIdx]; omega⟩
        · intro x1 _ x2 _ heq
          have := congrArg (reflIdx n) heq
          simpa [reflIdx_involutive] using this
        · intro x hx
          have := (Finset.mem_filter.mp hx).2
          refine ⟨reflIdx n x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [reflIdx]; omega⟩,
            reflIdx_involutive n x⟩
        · intro x _; rfl
      rw [hbij]
      unfold signError
      linarith [sl.hμ_nn ⟨n, by omega⟩]
    have hemb_sum : ∑ k ∈ Finset.Icc i n, sl.μ (emb k) =
        ∑ k ∈ Finset.Icc i n, if h : k ≤ n then sl.μ ⟨n + k, by omega⟩ else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [emb]
      simp [(Finset.mem_Icc.mp hk).2]
    rw [hemb_sum] at hocc_full
    have href := sc.arm.discount_ge_reflected hr0 (by linarith) hi1 hin
    have hw_nn : 0 ≤ ∑ k ∈ Finset.Icc i n, if h : k ≤ n then sl.μ ⟨n + k, by omega⟩ else 0 :=
      Finset.sum_nonneg fun k _ => by split_ifs; exact sl.hμ_nn _; exact le_rfl
    have hmon := mul_le_mul_of_nonneg_left (show (sc.arm.truncate i hi1 hin).discountTime r i - 1 ≤
        sc.arm.discountTime r i - 1 by linarith)
      (mul_nonneg (div_nonneg hr0.le (show 0 ≤ 1 - r by linarith)) hw_nn)
    linarith
  exact ⟨i, hi1, hin, hE_pos, hw_ge, hXi_lb, hocc⟩

end StationaryLaw

end SymmetricCounter

/-! ### Theorem 24 (`thm:sharp`): Sharp tradeoff within symmetric sign-decoded counters -/

/-- Shared finite-`N` lower-bound step for Theorem 24 (`thm:sharp`):
if `T_i^{ref} ≤ C_T L`, `Xi_i ≥ (1 - α) L`, and `s = i / L`, then `s` is bounded below
by an explicit positive `s₀`, and for every fixed `N ≥ 1` and sufficiently large `L`,
`T_i^{ref} / L` dominates the length-`N²` geometric passage sum at `u = s / (1 - α)`. -/
private lemma counter_passage_finite_N_step (c : Channel) {C_T α γ₀ : ℝ}
    (hCT : 0 < C_T) (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) (hγ0 : 0 < γ₀) (hγ_half : γ₀ ≤ 1 / 4)
    (N : ℕ) (hN1 : 1 ≤ N) :
    let s0 : ℝ := Real.exp (-c.a) / (8 * c.p * C_T)
    ∃ L₀ : ℝ, 1 < L₀ ∧ ∀ (L : ℝ) (i : ℕ) (armR : InhomogeneousArm c i),
      L₀ ≤ L →
      armR.endpointTime ≤ C_T * L →
      (1 - α) * L ≤ armR.Xi →
      let s := (i : ℝ) / L
      let u := s / (1 - α)
      s0 ≤ s ∧
      (1 - γ₀) ^ 2 * (1 - α) *
          ((u / c.p) * ∑ k ∈ Finset.Icc 1 (N * N),
            Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1))) ≤
        armR.endpointTime / L := by
  intro s0
  have hs0_pos : 0 < s0 := by
    dsimp only [s0]
    have h1 := Real.exp_pos (-c.a)
    have h2 := c.p_pos
    positivity
  let K : ℕ := N * N
  have hK1 : 1 ≤ K := Nat.mul_pos hN1 hN1
  let K2 : ℝ := max 1 ((K : ℝ) * (K : ℝ))
  have hK2_pos : 0 < K2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε_exp : ℝ := γ₀ / 2
  have hε_exp : 0 < ε_exp := by positivity
  obtain ⟨Xlog, _, hXlog⟩ := exists_log_div_lt (ε := s0 * ε_exp / (4 * K2)) (by positivity)
  let L₀ : ℝ := max 2
    (max Xlog
      (max (2 * (K : ℝ) / (s0 * γ₀) + 1)
        (4 * K2 * (|c.a| + |Real.log (c.p * C_T)| + 1) / (s0 * ε_exp) + 1)))
  refine ⟨L₀, lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro L i armR hL hT_le hXi_ge s u
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < L := by linarith
  have hi_pos : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by have := armR.hn; omega)
  have hs_pos : 0 < s := div_pos hi_pos hL_pos
  -- Step 1: Rule out small `s = i / L` via `K = 1` Jensen bound.
  have hs_ge_s0 : s0 ≤ s := by
    have hp_pos := c.p_pos
    have h1 := armR.endpointTime_div_ge_exp_one
    have hXi_div : (1 - α) / s ≤ armR.Xi / (i : ℝ) := by
      dsimp only [s]
      rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hi_pos]
      exact hXi_ge
    have hT_div : armR.endpointTime / (i : ℝ) ≤ C_T / s := by
      dsimp only [s]
      rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hi_pos]
      exact hT_le
    have h2 : (1 / c.p) * Real.exp ((1 - α) / s - c.a) ≤ C_T / s :=
      le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
        (le_trans h1 hT_div)
    have harg_nn : 0 ≤ (1 - α) / s := div_nonneg (by linarith) hs_pos.le
    have hquad : ((1 - α) / s) ^ 2 / 2 ≤ Real.exp ((1 - α) / s) := by
      have := sq_div_two_le_psi harg_nn
      unfold psi at this
      linarith
    have hexp_split : Real.exp ((1 - α) / s - c.a) = Real.exp (-c.a) * Real.exp ((1 - α) / s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split] at h2
    have h3 : Real.exp (-c.a) * (((1 - α) / s) ^ 2 / 2) / c.p ≤ C_T / s := by
      have := mul_le_mul_of_nonneg_left hquad (Real.exp_pos (-c.a)).le
      have h4 := div_le_div_of_nonneg_right this c.p_pos.le
      have h5 : (1 / c.p) * (Real.exp (-c.a) * Real.exp ((1 - α) / s)) =
          Real.exp (-c.a) * Real.exp ((1 - α) / s) / c.p := by ring
      linarith
    have h1α : (1 / 4 : ℝ) ≤ (1 - α) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h3 (mul_pos c.p_pos (sq_pos_of_pos hs_pos)).le
    have hL_simp : Real.exp (-c.a) * (((1 - α) / s) ^ 2 / 2) / c.p * (c.p * s ^ 2) =
        Real.exp (-c.a) * (1 - α) ^ 2 / 2 := by
      field_simp [c.p_pos.ne', hs_pos.ne'] <;> ring
    have hR_simp : C_T / s * (c.p * s ^ 2) = c.p * C_T * s := by
      field_simp [hs_pos.ne'] <;> ring
    rw [hL_simp, hR_simp] at hmul
    have h4 : Real.exp (-c.a) / 8 ≤ c.p * C_T * s := by
      have := mul_le_mul_of_nonneg_left h1α (Real.exp_pos (-c.a)).le
      linarith
    dsimp only [s0]
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hs_ge_s0, ?_⟩
  -- Step 2: Apply `endpointTime_jensen_lower` at length `K = N * N`.
  have hi_ge : s0 * L ≤ (i : ℝ) := by
    have := mul_le_mul_of_nonneg_right hs_ge_s0 hL_pos.le
    dsimp only [s] at this
    rwa [div_mul_cancel₀ _ hL_pos.ne'] at this
  have hK_over_i : (K : ℝ) / (i : ℝ) ≤ γ₀ / 2 := by
    have hL_K : 2 * (K : ℝ) / (s0 * γ₀) ≤ L := by
      have h1 : 2 * (K : ℝ) / (s0 * γ₀) + 1 ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
      linarith
    have h1 : 2 * (K : ℝ) ≤ γ₀ * (s0 * L) := by
      have hmul := mul_le_mul_of_nonneg_left hL_K (mul_pos hs0_pos hγ0).le
      rw [mul_div_cancel₀ _ (mul_pos hs0_pos hγ0).ne'] at hmul
      linarith
    rw [div_le_iff₀ hi_pos]
    nlinarith
  have hK_le_i : K ≤ i := by
    have h1 : (K : ℝ) ≤ (i : ℝ) / 2 := by
      have h2 := (div_le_iff₀ hi_pos).mp hK_over_i
      nlinarith
    have h2 : (K : ℝ) ≤ (i : ℝ) := by linarith
    exact_mod_cast h2
  let M : ℝ := max 0 (c.a + Real.log (c.p * C_T * L))
  have hM_bound : ∀ l, 1 ≤ l → l ≤ i → armR.beta l ≤ M := by
    intro l hl1 hli
    refine le_trans (armR.beta_le_max_log_endpointTime hl1 hli) (max_le_max_left 0 ?_)
    have hlog : Real.log (c.p * armR.endpointTime) ≤ Real.log (c.p * C_T * L) := by
      apply Real.log_le_log (mul_pos c.p_pos armR.endpointTime_pos)
      have := mul_le_mul_of_nonneg_left hT_le c.p_pos.le
      linarith
    linarith
  have hJ := armR.endpointTime_jensen_lower hK1 hK_le_i hM_bound
  have hM_div : 2 * K2 * M / (i : ℝ) ≤ ε_exp := by
    have hM_le : M ≤ (|c.a| + |Real.log (c.p * C_T)| + 1) + Real.log L := by
      dsimp only [M]
      apply max_le
      · have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
        have h1 : 0 ≤ |c.a| := abs_nonneg _
        have h2 : 0 ≤ |Real.log (c.p * C_T)| := abs_nonneg _
        linarith
      · rw [Real.log_mul (mul_pos c.p_pos hCT).ne' hL_pos.ne']
        have h1 : c.a ≤ |c.a| := le_abs_self _
        have h2 : Real.log (c.p * C_T) ≤ |Real.log (c.p * C_T)| := le_abs_self _
        linarith
    have hX_le : Xlog ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hlog_div : Real.log L / L < s0 * ε_exp / (4 * K2) := hXlog L hX_le
    have hL_const : 4 * K2 * (|c.a| + |Real.log (c.p * C_T)| + 1) / (s0 * ε_exp) ≤ L := by
      have h1 : 4 * K2 * (|c.a| + |Real.log (c.p * C_T)| + 1) / (s0 * ε_exp) + 1 ≤ L :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
      linarith
    have h1 : 2 * K2 * (|c.a| + |Real.log (c.p * C_T)| + 1) / (s0 * L) ≤ ε_exp / 2 := by
      rw [div_le_iff₀ (mul_pos hs0_pos hL_pos)]
      have hmul := mul_le_mul_of_nonneg_left hL_const (mul_pos hs0_pos hε_exp).le
      rw [mul_div_cancel₀ _ (mul_pos hs0_pos hε_exp).ne'] at hmul
      linarith
    have h2 : 2 * K2 * (Real.log L / (s0 * L)) ≤ ε_exp / 2 := by
      have hrew : Real.log L / (s0 * L) = (Real.log L / L) / s0 := by field_simp [hs0_pos.ne', hL_pos.ne'] <;> ring
      rw [hrew]
      have hdiv := div_le_div_of_nonneg_right hlog_div.le hs0_pos.le
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * K2)
      have hcancel : 2 * K2 * (s0 * ε_exp / (4 * K2) / s0) = ε_exp / 2 := by
        field_simp [hs0_pos.ne', hK2_pos.ne'] <;> ring
      linarith
    have hM_nn : 0 ≤ M := le_max_left 0 _
    have hstep1 : 2 * K2 * M / (i : ℝ) ≤ 2 * K2 * M / (s0 * L) :=
      div_le_div_of_nonneg_left (mul_nonneg (by positivity) hM_nn) (mul_pos hs0_pos hL_pos) hi_ge
    have hstep2 : 2 * K2 * M / (s0 * L) ≤
        2 * K2 * (|c.a| + |Real.log (c.p * C_T)| + 1) / (s0 * L) +
        2 * K2 * (Real.log L / (s0 * L)) := by
      have hm := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ 2 * K2)
      have hd := div_le_div_of_nonneg_right hm (mul_pos hs0_pos hL_pos).le
      have hrhs : 2 * K2 * ((|c.a| + |Real.log (c.p * C_T)| + 1) + Real.log L) / (s0 * L) =
          2 * K2 * (|c.a| + |Real.log (c.p * C_T)| + 1) / (s0 * L) +
          2 * K2 * (Real.log L / (s0 * L)) := by ring
      linarith
    linarith
  have hexp_ge_1sub : 1 - γ₀ ≤ Real.exp (-ε_exp) := by
    have := Real.add_one_le_exp (-ε_exp)
    dsimp only [ε_exp] at this ⊢
    linarith
  have hterm_ge : ∀ k ∈ Finset.Icc 1 K,
      (1 - γ₀) ^ 2 * (s / c.p) * Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) ≤
        (((i - k + 1 : ℕ) : ℝ) / c.p) *
          Real.exp (-c.a * (2 * (k : ℝ) - 1) +
            ((k : ℝ) * armR.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((i - k + 1 : ℕ) : ℝ)) / L := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hki : k ≤ i := le_trans hk'.2 hK_le_i
    have hcast : ((i - k + 1 : ℕ) : ℝ) = (i : ℝ) - (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hki, Nat.cast_one]
    have hik_ratio : 1 - γ₀ ≤ ((i - k + 1 : ℕ) : ℝ) / (i : ℝ) := by
      rw [le_div_iff₀ hi_pos, hcast]
      have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
      have hKi : (K : ℝ) ≤ (γ₀ / 2) * (i : ℝ) := (div_le_iff₀ hi_pos).mp hK_over_i
      linarith
    have hik_half : (i : ℝ) / 2 ≤ ((i - k + 1 : ℕ) : ℝ) := by
      have h1 := (le_div_iff₀ hi_pos).mp hik_ratio
      nlinarith
    have hik_pos : 0 < ((i - k + 1 : ℕ) : ℝ) := by linarith
    -- Key monotonicity: `i - k + 1 ≤ i` and `Xi ≥ (1 - α) L > 0` imply `k Xi / (i - k + 1) ≥ k / u`.
    have hXi_term : (k : ℝ) / u ≤ (k : ℝ) * armR.Xi / ((i - k + 1 : ℕ) : ℝ) := by
      have hik_le : ((i - k + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
        linarith
      have hXi_pos : 0 < armR.Xi := lt_of_lt_of_le (mul_pos (by linarith) hL_pos) hXi_ge
      have h1 : (k : ℝ) * armR.Xi / (i : ℝ) ≤ (k : ℝ) * armR.Xi / ((i - k + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) hXi_pos.le) hik_pos hik_le
      have h2 : (k : ℝ) / u ≤ (k : ℝ) * armR.Xi / (i : ℝ) := by
        dsimp only [u, s]
        have hrew : (k : ℝ) / ((i : ℝ) / L / (1 - α)) = (k : ℝ) * ((1 - α) * L) / (i : ℝ) := by
          field_simp [hL_pos.ne', hi_pos.ne', (show 1 - α ≠ 0 by linarith)] <;> ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXi_ge (by positivity)) hi_pos.le
      exact le_trans h2 h1
    have hM_term : (k : ℝ) * ((k : ℝ) - 1) * M / ((i - k + 1 : ℕ) : ℝ) ≤ ε_exp := by
      have hMnn : 0 ≤ M := le_max_left 0 _
      have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
        linarith
      have hkk_le : (k : ℝ) * ((k : ℝ) - 1) ≤ K2 := by
        have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk'.2
        exact le_trans (by nlinarith) (le_max_right 1 _)
      calc (k : ℝ) * ((k : ℝ) - 1) * M / ((i - k + 1 : ℕ) : ℝ)
          ≤ K2 * M / ((i : ℝ) / 2) := by
            have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkk_le hMnn) hik_pos.le
            exact le_trans h1 (div_le_div_of_nonneg_left (mul_nonneg hK2_pos.le hMnn)
              (by linarith) hik_half)
        _ = 2 * K2 * M / (i : ℝ) := by field_simp [hi_pos.ne'] <;> ring
        _ ≤ ε_exp := hM_div
    have hexp_le : (1 - γ₀) * Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) ≤
        Real.exp (-c.a * (2 * (k : ℝ) - 1) +
          ((k : ℝ) * armR.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((i - k + 1 : ℕ) : ℝ)) := by
      calc (1 - γ₀) * Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1))
          ≤ Real.exp (-ε_exp) * Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hexp_ge_1sub (Real.exp_pos _).le
        _ = Real.exp (-c.a * (2 * (k : ℝ) - 1) + ((k : ℝ) / u - ε_exp)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-c.a * (2 * (k : ℝ) - 1) +
              ((k : ℝ) * armR.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((i - k + 1 : ℕ) : ℝ)) := by
            apply Real.exp_le_exp.mpr
            rw [sub_div]
            linarith
    have hmul := mul_le_mul hik_ratio hexp_le
      (mul_nonneg (by linarith) (Real.exp_pos _).le) (by linarith)
    have hscale := mul_le_mul_of_nonneg_left hmul (div_nonneg hs_pos.le c.p_pos.le)
    have hL_eq : s / c.p * ((1 - γ₀) * ((1 - γ₀) * Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)))) =
        (1 - γ₀) ^ 2 * (s / c.p) * Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) := by ring
    have hR_eq : s / c.p * (((i - k + 1 : ℕ) : ℝ) / (i : ℝ) *
        Real.exp (-c.a * (2 * (k : ℝ) - 1) +
          ((k : ℝ) * armR.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((i - k + 1 : ℕ) : ℝ))) =
        (((i - k + 1 : ℕ) : ℝ) / c.p) *
          Real.exp (-c.a * (2 * (k : ℝ) - 1) +
            ((k : ℝ) * armR.Xi - (k : ℝ) * ((k : ℝ) - 1) * M) / ((i - k + 1 : ℕ) : ℝ)) / L := by
      dsimp only [s]
      field_simp [hL_pos.ne', hi_pos.ne', c.p_pos.ne'] <;> ring
    linarith
  have hsum := Finset.sum_le_sum hterm_ge
  have hdiv_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ) (d : ℝ),
      ∑ x ∈ s, f x / d = (∑ x ∈ s, f x) / d := fun s f d => by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hdiv_sum] at hsum
  have hLHS : ∑ k ∈ Finset.Icc 1 K,
        (1 - γ₀) ^ 2 * (s / c.p) * Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) =
      (1 - γ₀) ^ 2 * (1 - α) * ((u / c.p) * ∑ k ∈ Finset.Icc 1 K,
        Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1))) := by
    rw [← Finset.mul_sum]
    have hsu : (1 - α) * u = s := by
      dsimp only [u]
      exact mul_div_cancel₀ s (by linarith)
    calc (1 - γ₀) ^ 2 * (s / c.p) * ∑ k ∈ Finset.Icc 1 K, Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1))
        = (1 - γ₀) ^ 2 * (((1 - α) * u) / c.p) *
            ∑ k ∈ Finset.Icc 1 K, Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) := by rw [hsu]
      _ = _ := by ring
  rw [hLHS] at hsum
  exact le_trans hsum (div_le_div_of_nonneg_right hJ hL_pos.le)

/-- Uniform single-`r` version of Theorem 24 (`thm:sharp`, Part 1):
for `χ ∈ (1/(2a), 1/a]` and `η_tol > 0`, there exist `γ > 0` and `r₀ > 0` such that
every symmetric sign-decoded counter at any `r ∈ (0, r₀)` with `n / L ≤ χ + γ`
satisfies `E_r / (r L) ≥ J(χ) - η_tol`. -/
theorem sharp_sign_counter_uniform (c : Channel) {χ : ℝ}
    (hχ_lo : 1 / (2 * c.a) < χ) (hχ_hi : χ ≤ 1 / c.a)
    {η_tol : ℝ} (hη_tol : 0 < η_tol) :
    ∃ (γ r₀ : ℝ), 0 < γ ∧ 0 < r₀ ∧
      ∀ (r : ℝ) (hr0 : 0 < r) (hr_lt : r < r₀) (hr_half : r < 1 / 2)
        (n : ℕ) (sc : SymmetricCounter c n) (sl : sc.StationaryLaw r),
        (n : ℝ) / logScale r ≤ χ + γ →
        J c χ - η_tol ≤ sl.signError / (r * logScale r) := by
  have hJ_pos : 0 < J c χ := J_pos c hχ_lo
  by_cases hbig : J c χ ≤ η_tol
  · refine ⟨1, 1 / 4, one_pos, by linarith, fun r hr0 _ hr1 n sc sl _ => ?_⟩
    have hL := logScale_pos hr0 (by linarith)
    have hnn : 0 ≤ sl.signError / (r * logScale r) :=
      div_nonneg sl.signError_nonneg (mul_pos hr0 hL).le
    linarith
  · push_neg at hbig
    let C : ℝ := J c χ - η_tol
    have hC_pos : 0 < C := sub_pos.mpr hbig
    let τ : ℝ := η_tol / (8 * J c χ)
    have hτ_pos : 0 < τ := by positivity
    let δ : ℝ := min (1 / 8) (τ / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
    let γ₀ : ℝ := min (1 / 8) (τ / 4)
    have hγ₀_pos : 0 < γ₀ := lt_min (by linarith) (by positivity)
    have hγ₀_le : γ₀ ≤ 1 / 8 := min_le_left _ _
    let C_T : ℝ := 4 * C
    have hCT_pos : 0 < C_T := by positivity
    let s0 : ℝ := Real.exp (-c.a) / (8 * c.p * C_T)
    have hs0_pos : 0 < s0 := by
      have h1 := Real.exp_pos (-c.a)
      have h2 := c.p_pos
      positivity
    let N : ℕ := max 1 (max (Nat.ceil (8 * c.p * C_T / (s0 * Real.exp (c.a - 1))) + 1)
      (Nat.ceil (1 / γ₀) + 1))
    have hN1 : 1 ≤ N := le_max_left _ _
    have hχ'_ex : ∃ χ' : ℝ, χ < χ' ∧
        (∀ u : ℝ, 1 / (2 * c.a) < u → u ≤ χ' → J c χ - η_tol / 8 ≤ J c u) := by
      by_cases htop : χ = 1 / c.a
      · have hcont : ContinuousAt (fun x : ℝ => (1 / c.a) / (c.p * c.R * Real.exp (-(1 / x)) - c.q))
            (1 / c.a) := by
          apply ContinuousAt.div continuousAt_const
          · have hinv : ContinuousAt (fun x : ℝ => -(1 / x)) (1 / c.a) :=
              (continuousAt_const.div continuousAt_id (one_div_pos.mpr c.a_pos).ne').neg
            exact (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hinv)).sub
              continuousAt_const
          · rw [one_div_one_div, c.p_mul_R_mul_exp_neg_a]
            exact c.d_pos.ne'
        have hval : (1 / c.a) / (c.p * c.R * Real.exp (-(1 / (1 / c.a))) - c.q) = J c χ := by
          rw [htop]
          rfl
        have hε := Metric.continuousAt_iff.mp hcont (η_tol / 8) (by positivity)
        obtain ⟨ρ, hρ_pos, hρ⟩ := hε
        refine ⟨1 / c.a + ρ / 2, by rw [htop]; linarith, fun u hu_lo hu_hi => ?_⟩
        by_cases hule : u ≤ 1 / c.a
        · have hge := (J_strictAntiOn c).antitoneOn ⟨hu_lo, hule⟩
            ⟨by rw [htop] at hχ_lo; exact hχ_lo, le_rfl⟩ hule
          rw [htop]
          linarith
        · push_neg at hule
          have hdist : dist (1 / c.a + ρ / 2) (1 / c.a) < ρ := by
            rw [Real.dist_eq, show (1 / c.a + ρ / 2) - 1 / c.a = ρ / 2 by ring,
              abs_of_pos (by linarith)]
            linarith
          have hnear := hρ hdist
          rw [hval, Real.dist_eq] at hnear
          have hlow : J c χ - η_tol / 8 ≤
              (1 / c.a) / (c.p * c.R * Real.exp (-(1 / (1 / c.a + ρ / 2))) - c.q) := by
            linarith [(abs_lt.mp hnear).1]
          have hden_le : c.p * c.R * Real.exp (-(1 / u)) - c.q ≤
              c.p * c.R * Real.exp (-(1 / (1 / c.a + ρ / 2))) - c.q := by
            have hu0 : 0 < u := lt_trans (one_div_pos.mpr c.a_pos) hule
            have hinv_le : 1 / (1 / c.a + ρ / 2) ≤ 1 / u :=
              one_div_le_one_div_of_le hu0 hu_hi
            have hexp := Real.exp_le_exp.mpr (show -(1 / u) ≤ -(1 / (1 / c.a + ρ / 2)) by linarith)
            have := mul_le_mul_of_nonneg_left hexp (mul_pos c.p_pos c.R_pos).le
            linarith
          have hJu_ge : (1 / c.a) / (c.p * c.R * Real.exp (-(1 / (1 / c.a + ρ / 2))) - c.q) ≤ J c u := by
            unfold J
            have hden_u : 0 < c.p * c.R * Real.exp (-(1 / u)) - c.q := J_den_pos c hu_lo
            calc (1 / c.a) / (c.p * c.R * Real.exp (-(1 / (1 / c.a + ρ / 2))) - c.q)
                ≤ (1 / c.a) / (c.p * c.R * Real.exp (-(1 / u)) - c.q) :=
                  div_le_div_of_nonneg_left (one_div_pos.mpr c.a_pos).le hden_u hden_le
              _ ≤ u / (c.p * c.R * Real.exp (-(1 / u)) - c.q) :=
                  div_le_div_of_nonneg_right hule.le hden_u.le
          linarith
      · have hχ_lt : χ < 1 / c.a := lt_of_le_of_ne hχ_hi htop
        have hcont := (hasDerivAt_J c hχ_lo).continuousAt
        obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont (η_tol / 8) (by positivity)
        let χ' := min (1 / c.a) (χ + ρ / 2)
        have hχ'_gt : χ < χ' := lt_min hχ_lt (by linarith)
        have hχ'_le : χ' ≤ 1 / c.a := min_le_left _ _
        have hdist : dist χ' χ < ρ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hχ'_gt)]
          have : χ' ≤ χ + ρ / 2 := min_le_right _ _
          linarith
        have hnear := hρ hdist
        rw [Real.dist_eq] at hnear
        have hJχ' : J c χ - η_tol / 8 ≤ J c χ' := by linarith [(abs_lt.mp hnear).1]
        refine ⟨χ', hχ'_gt, fun u hu_lo hu_hi => ?_⟩
        have hanti := (J_strictAntiOn c).antitoneOn ⟨hu_lo, le_trans hu_hi hχ'_le⟩
          ⟨lt_trans hχ_lo hχ'_gt, hχ'_le⟩ hu_hi
        linarith
    obtain ⟨χ', hχ'_gt, hJ_lower⟩ := hχ'_ex
    have hχ_pos : 0 < χ := lt_trans (div_pos one_pos (by linarith [c.a_pos])) hχ_lo
    let α : ℝ := min (1 / 4) (min (τ / 4) ((χ' - χ) / (4 * χ')))
    have hα_pos : 0 < α := lt_min (by linarith) (lt_min (by positivity)
      (div_pos (sub_pos.mpr hχ'_gt) (by linarith)))
    have hα_half : α ≤ 1 / 2 := le_trans (min_le_left _ _) (by linarith)
    let γ : ℝ := (χ' - χ) / 4
    have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hχ'_gt) (by linarith)
    have hχ_ratio : (χ + γ) / (1 - α) ≤ χ' := by
      rw [div_le_iff₀ (by linarith)]
      have hα_le : α ≤ (χ' - χ) / (4 * χ') := le_trans (min_le_right _ _) (min_le_right _ _)
      have h1 : α * χ' ≤ (χ' - χ) / 4 := by
        have := mul_le_mul_of_nonneg_right hα_le (by linarith : 0 ≤ χ')
        have hcancel : (χ' - χ) / (4 * χ') * χ' = (χ' - χ) / 4 := by
          field_simp [show χ' ≠ 0 by linarith] <;> ring
        linarith
      dsimp only [γ]
      linarith
    obtain ⟨L₀, hL₀1, hstepN⟩ := counter_passage_finite_N_step c hCT_pos hα_pos hα_half
      hγ₀_pos (le_trans hγ₀_le (by linarith)) N hN1
    obtain ⟨Xlog_b, _, hXlog_b⟩ := exists_log_div_lt (ε := α / 4) (by positivity)
    let L_req : ℝ := max L₀
      (max Xlog_b
        (max (4 / (δ * C) + 1)
          (max (1 / (γ₀ * C) + 1)
            (2 * (|Real.log (4 * (χ + γ + 1) * C / δ)| + 1) / α + 1))))
    have hL_req_pos : 0 < L_req := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    let L_req2 : ℝ := max L_req (max (8 * C / γ₀ + 1) (8 * C / δ + 1))
    refine ⟨γ, min (Real.exp (-L_req2)) (1 / 4), hγ_pos, lt_min (Real.exp_pos _) (by linarith), ?_⟩
    intro r hr0 hr_lt hr1 n sc sl hn_le_ratio
    by_contra hlt
    push_neg at hlt
    let L := logScale r
    have hr_exp : r ≤ Real.exp (-L_req2) := le_trans hr_lt.le (min_le_left _ _)
    have hr4 : r ≤ 1 / 4 := le_trans hr_lt.le (min_le_right _ _)
    have hL_ge2 : L_req2 ≤ L := by
      have h1 : Real.exp L_req2 ≤ 1 / r := by
        rw [le_div_iff₀ hr0]
        have hmul := mul_le_mul_of_nonneg_left hr_exp (Real.exp_pos L_req2).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        linarith
      have hlog := Real.log_le_log (Real.exp_pos L_req2) h1
      rwa [Real.log_exp] at hlog
    have hL_ge : L_req ≤ L := le_trans (le_max_left _ _) hL_ge2
    have hL_pos : 0 < L := lt_of_lt_of_le hL_req_pos hL_ge
    have hrL_le : r * L ≤ 2 / L := by
      have hsq : L ^ 2 / 2 ≤ Real.exp L := by
        have := sq_div_two_le_psi hL_pos.le
        unfold psi at this
        linarith
      have hexpL : Real.exp L = 1 / r := Real.exp_log (one_div_pos.mpr hr0)
      rw [hexpL] at hsq
      have h1 := mul_le_mul_of_nonneg_left hsq hr0.le
      rw [mul_one_div_cancel hr0.ne'] at h1
      rw [le_div_iff₀ hL_pos]
      linarith
    have hE_lt : sl.signError < C * (r * L) := (div_lt_iff₀ (mul_pos hr0 hL_pos)).mp hlt
    have h2E_lt : 2 * sl.signError < δ := by
      have hL_d : 8 * C / δ ≤ L := by
        have : 8 * C / δ + 1 ≤ L :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge2
        linarith
      have hC_rL : C * (r * L) ≤ δ / 4 := by
        have h1 : C * (r * L) ≤ C * (2 / L) := mul_le_mul_of_nonneg_left hrL_le hC_pos.le
        have h2 : C * (2 / L) ≤ δ / 4 := by
          rw [show C * (2 / L) = 2 * C / L by ring, div_le_iff₀ hL_pos]
          have := mul_le_mul_of_nonneg_left hL_d hδ_pos.le
          rw [mul_div_cancel₀ _ hδ_pos.ne'] at this
          linarith
        linarith
      linarith
    have hδ_small : 2 * sl.signError + δ < 1 := by linarith only [h2E_lt, hδ_le]
    obtain ⟨i, hi1, hin, hE_pos, hw_ge, hXi_lb, hocc⟩ :=
      sl.barrier_occupation_bridge hr0 hr1 hδ_pos hδ_small
    let armR := sc.arm.truncate i hi1 hin
    let w := ∑ k ∈ Finset.Icc i n, if h : k ≤ n then sl.μ ⟨n + k, by omega⟩ else 0
    have hw_lb : 1 - 2 * δ ≤ w := by linarith only [hw_ge, h2E_lt]
    have hw_pos : 0 < w := by linarith only [hw_lb, hδ_le]
    have hD_le : armR.discountTime r i ≤ 1 + C * L / w := by
      have h1 : (r / (1 - r)) * w * (armR.discountTime r i - 1) ≤ C * (r * L) :=
        le_trans hocc hE_lt.le
      have h2 : r * w * (armR.discountTime r i - 1) ≤ C * (r * L) := by
        have hge : r * w ≤ (r / (1 - r)) * w := by
          have : r ≤ r / (1 - r) := by
            rw [le_div_iff₀ (by linarith only [hr1])]
            nlinarith only [hr0]
          exact mul_le_mul_of_nonneg_right this hw_pos.le
        have hD1 := armR.discountTime_ge_one hr0 (by linarith only [hr1]) hi1 le_rfl
        have := mul_le_mul_of_nonneg_right hge (show 0 ≤ armR.discountTime r i - 1 by linarith only [hD1])
        exact le_trans this h1
      have h3 : w * (armR.discountTime r i - 1) ≤ C * L := by
        have hmul : r * (w * (armR.discountTime r i - 1)) ≤ r * (C * L) := by
          calc r * (w * (armR.discountTime r i - 1))
              = r * w * (armR.discountTime r i - 1) := by ring
            _ ≤ C * (r * L) := h2
            _ = r * (C * L) := by ring
        exact le_of_mul_le_mul_left hmul hr0
      have h4 : armR.discountTime r i - 1 ≤ C * L / w := (le_div_iff₀' hw_pos).mpr h3
      linarith only [h4]
    have hD_over_L : armR.discountTime r i / L ≤ (1 + γ₀) * (C / (1 - 2 * δ)) := by
      have h1 : 1 / L ≤ γ₀ * C := by
        have hL_g : 1 / (γ₀ * C) ≤ L := by
          have : 1 / (γ₀ * C) + 1 ≤ L :=
            le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
          linarith only [this]
        rw [div_le_iff₀ hL_pos]
        have := mul_le_mul_of_nonneg_left hL_g (mul_pos hγ₀_pos hC_pos).le
        rw [mul_div_cancel₀ _ (mul_pos hγ₀_pos hC_pos).ne'] at this
        linarith only [this]
      have h2 : C / w ≤ C / (1 - 2 * δ) :=
        div_le_div_of_nonneg_left hC_pos.le (by linarith only [hδ_le]) hw_lb
      have h3 : (1 + C * L / w) / L = 1 / L + C / w := by field_simp [hL_pos.ne', hw_pos.ne'] <;> ring
      have h4 : armR.discountTime r i / L ≤ 1 / L + C / w := by
        rw [← h3]
        exact div_le_div_of_nonneg_right hD_le hL_pos.le
      have h5 : γ₀ * C ≤ γ₀ * (C / (1 - 2 * δ)) := by
        have : C ≤ C / (1 - 2 * δ) := by
          rw [le_div_iff₀ (by linarith only [hδ_le])]
          nlinarith only [hC_pos, hδ_pos]
        exact mul_le_mul_of_nonneg_left this hγ₀_pos.le
      have hring : (1 + γ₀) * (C / (1 - 2 * δ)) = C / (1 - 2 * δ) + γ₀ * (C / (1 - 2 * δ)) := by ring
      linarith only [h1, h2, h4, h5, hring]
    have hrD_le : r * armR.discountTime r i ≤ γ₀ / 2 := by
      have hL_g : 8 * C / γ₀ ≤ L := by
        have : 8 * C / γ₀ + 1 ≤ L :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge2
        linarith only [this]
      have hD_le2 : armR.discountTime r i ≤ 2 * C * L := by
        have h1 := mul_le_mul_of_nonneg_right hD_over_L hL_pos.le
        rw [div_mul_cancel₀ _ hL_pos.ne'] at h1
        have h2 : (1 + γ₀) * (C / (1 - 2 * δ)) ≤ 2 * C := by
          have h12 : 1 + γ₀ ≤ 3 / 2 := by linarith only [hγ₀_le]
          have h34 : 3 / 4 ≤ 1 - 2 * δ := by linarith only [hδ_le]
          have hdiv : C / (1 - 2 * δ) ≤ C / (3 / 4) :=
            div_le_div_of_nonneg_left hC_pos.le (by norm_num) h34
          have hdiv_nn : 0 ≤ C / (1 - 2 * δ) := div_nonneg hC_pos.le (by linarith only [hδ_le])
          nlinarith only [h12, hdiv, hdiv_nn]
        have := mul_le_mul_of_nonneg_right h2 hL_pos.le
        exact le_trans h1 this
      have h1 : r * armR.discountTime r i ≤ 2 * C * (r * L) := by
        have := mul_le_mul_of_nonneg_left hD_le2 hr0.le
        have hring : r * (2 * C * L) = 2 * C * (r * L) := by ring
        linarith only [this, hring]
      have h2 : 2 * C * (r * L) ≤ 2 * C * (2 / L) := mul_le_mul_of_nonneg_left hrL_le (by positivity)
      have h3 : 2 * C * (2 / L) ≤ γ₀ / 2 := by
        rw [show 2 * C * (2 / L) = 4 * C / L by ring, div_le_iff₀ hL_pos]
        have := mul_le_mul_of_nonneg_left hL_g hγ₀_pos.le
        rw [mul_div_cancel₀ _ hγ₀_pos.ne'] at this
        linarith only [this]
      linarith only [h1, h2, h3]
    have hT_over_L : armR.endpointTime / L ≤ (1 + γ₀) / (1 - γ₀ / 2) * (C / (1 - 2 * δ)) := by
      have hsand := (armR.discount_sandwich hr0 (by linarith only [hr1])).1
      have hden_pos : 0 < 1 - r + r * armR.endpointTime :=
        add_pos (by linarith only [hr1]) (mul_pos hr0 armR.endpointTime_pos)
      have hrearr : (1 - r * armR.discountTime r i) * armR.endpointTime ≤
          (1 - r) * armR.discountTime r i := by
        have h1 := (div_le_iff₀ hden_pos).mp hsand
        have hring : (1 - r * armR.discountTime r i) * armR.endpointTime -
            (1 - r) * armR.discountTime r i =
            armR.endpointTime - armR.discountTime r i * (1 - r + r * armR.endpointTime) := by ring
        linarith only [h1, hring]
      have h1 : (1 - γ₀ / 2) * armR.endpointTime ≤ armR.discountTime r i := by
        have hA : (1 - γ₀ / 2) * armR.endpointTime ≤
            (1 - r * armR.discountTime r i) * armR.endpointTime :=
          mul_le_mul_of_nonneg_right (by linarith only [hrD_le]) armR.endpointTime_pos.le
        have hB : (1 - r) * armR.discountTime r i ≤ armR.discountTime r i := by
          have := armR.discountTime_nonneg hr0 (by linarith only [hr1]) le_rfl
          nlinarith only [hr0, this]
        linarith only [hrearr, hA, hB]
      have h2 : armR.endpointTime / L ≤ (armR.discountTime r i / L) / (1 - γ₀ / 2) := by
        rw [le_div_iff₀ (by linarith only [hγ₀_le]), div_mul_eq_mul_div,
          div_le_div_iff_of_pos_right hL_pos, mul_comm]
        exact h1
      have h3 := div_le_div_of_nonneg_right hD_over_L (show 0 ≤ 1 - γ₀ / 2 by linarith only [hγ₀_le])
      have h4 : (1 + γ₀) * (C / (1 - 2 * δ)) / (1 - γ₀ / 2) =
          (1 + γ₀) / (1 - γ₀ / 2) * (C / (1 - 2 * δ)) := by ring
      linarith only [h2, h3, h4]
    have hT_le_CT : armR.endpointTime ≤ C_T * L := by
      rw [← div_le_iff₀ hL_pos]
      have hfac : (1 + γ₀) / (1 - γ₀ / 2) * (C / (1 - 2 * δ)) ≤ 4 * C := by
        have h1 : (1 + γ₀) / (1 - γ₀ / 2) ≤ 2 := by
          rw [div_le_iff₀ (by linarith only [hγ₀_le])]
          linarith only [hγ₀_le]
        have h2 : C / (1 - 2 * δ) ≤ 2 * C := by
          rw [div_le_iff₀ (by linarith only [hδ_le])]
          nlinarith only [hC_pos, hδ_le]
        have h3 : 0 ≤ C / (1 - 2 * δ) := div_nonneg hC_pos.le (by linarith only [hδ_le])
        have hmul := mul_le_mul h1 h2 h3 (by norm_num)
        linarith only [hmul]
      exact le_trans hT_over_L hfac
    have hn_le_χγ : (n : ℝ) ≤ (χ + γ) * L := (div_le_iff₀ hL_pos).mp hn_le_ratio
    have hXi_ge : (1 - α) * L ≤ armR.Xi := by
      have hratio_ge : (1 / r) / (4 * (χ + γ + 1) * C * L ^ 2 / δ) ≤
          (1 - r) * δ / (2 * (n : ℝ) * sl.signError) := by
        have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := sc.arm.hn; omega)
        have hden_le : 2 * (n : ℝ) * sl.signError ≤ 2 * (χ + γ + 1) * C * r * L ^ 2 := by
          have h1 : (n : ℝ) ≤ (χ + γ + 1) * L := by
            have hring : (χ + γ + 1) * L = (χ + γ) * L + L := by ring
            linarith only [hn_le_χγ, hL_pos, hring]
          have h2 : sl.signError ≤ C * (r * L) := hE_lt.le
          have h3 : (n : ℝ) * sl.signError ≤ ((χ + γ + 1) * L) * (C * (r * L)) :=
            mul_le_mul h1 h2 sl.signError_nonneg (by positivity)
          have hring : 2 * (((χ + γ + 1) * L) * (C * (r * L))) =
              2 * (χ + γ + 1) * C * r * L ^ 2 := by ring
          linarith only [h3, hring]
        have h1r_ge : (1 / 2 : ℝ) ≤ 1 - r := by linarith only [hr4]
        have hden_pos1 : 0 < 4 * (χ + γ + 1) * C * L ^ 2 / δ := by positivity
        have hden_pos2 : 0 < 2 * (n : ℝ) * sl.signError := by positivity
        rw [div_div, div_le_div_iff₀ (mul_pos hr0 hden_pos1) hden_pos2]
        have h1 : (2 * (n : ℝ) * sl.signError) ≤
            (1 - r) * δ * (r * (4 * (χ + γ + 1) * C * L ^ 2 / δ)) := by
          have hcancel : (1 - r) * δ * (r * (4 * (χ + γ + 1) * C * L ^ 2 / δ)) =
              2 * (1 - r) * (2 * (χ + γ + 1) * C * r * L ^ 2) := by field_simp [hδ_pos.ne'] <;> ring
          rw [hcancel]
          have hnn : 0 ≤ 2 * (χ + γ + 1) * C * r * L ^ 2 := by positivity
          nlinarith only [hden_le, h1r_ge, hnn]
        linarith only [h1]
      have hlog_ge := Real.log_le_log (by positivity) hratio_ge
      rw [Real.log_div (one_div_pos.mpr hr0).ne' (by positivity)] at hlog_ge
      have hlog_sub : Real.log (4 * (χ + γ + 1) * C * L ^ 2 / δ) ≤ α * L := by
        have hsplit : Real.log (4 * (χ + γ + 1) * C * L ^ 2 / δ) =
            Real.log (4 * (χ + γ + 1) * C / δ) + 2 * Real.log L := by
          have hrew : 4 * (χ + γ + 1) * C * L ^ 2 / δ =
              (4 * (χ + γ + 1) * C / δ) * L ^ 2 := by ring
          rw [hrew, Real.log_mul (by positivity) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow,
            Nat.cast_ofNat]
        rw [hsplit]
        have hX_le : Xlog_b ≤ L :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
        have hlogL : Real.log L / L < α / 4 := hXlog_b L hX_le
        have h2logL : 2 * Real.log L ≤ α / 2 * L := by
          have := (div_lt_iff₀ hL_pos).mp hlogL
          linarith only [this]
        have hconst : Real.log (4 * (χ + γ + 1) * C / δ) ≤ α / 2 * L := by
          have hL_c : 2 * (|Real.log (4 * (χ + γ + 1) * C / δ)| + 1) / α ≤ L := by
            have : 2 * (|Real.log (4 * (χ + γ + 1) * C / δ)| + 1) / α + 1 ≤ L :=
              le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
            linarith only [this]
          have hmul := mul_le_mul_of_nonneg_left hL_c hα_pos.le
          rw [mul_div_cancel₀ _ hα_pos.ne'] at hmul
          have habs : Real.log (4 * (χ + γ + 1) * C / δ) ≤ |Real.log (4 * (χ + γ + 1) * C / δ)| :=
            le_abs_self _
          linarith only [hmul, habs]
        linarith only [h2logL, hconst]
      change logScale r - Real.log (4 * (χ + γ + 1) * C * L ^ 2 / δ) ≤ _ at hlog_ge
      have hring : (1 - α) * L = L - α * L := by ring
      linarith only [hXi_lb, hlog_ge, hlog_sub, hring]
    have ⟨hs_ge_s0, hT_lb⟩ := hstepN L i armR (le_trans (le_max_left _ _) hL_ge) hT_le_CT hXi_ge
    let s := (i : ℝ) / L
    let u := s / (1 - α)
    have hs_le : s ≤ χ + γ := by
      dsimp only [s]
      rw [div_le_iff₀ hL_pos]
      have hi_le : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
      linarith only [hi_le, hn_le_χγ]
    have hu_le : u ≤ χ' := le_trans (div_le_div_of_nonneg_right hs_le (by linarith only [hα_half])) hχ_ratio
    have hu_ge_s0 : s0 ≤ u := by
      dsimp only [u]
      rw [le_div_iff₀ (by linarith only [hα_half])]
      nlinarith only [hs_ge_s0, hα_pos, hs0_pos]
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    by_cases hcase : 2 * c.a - 1 / (N : ℝ) ≤ 1 / u
    · have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 (N * N) := fun k hk =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_mul_self N)⟩
      have hsum_ge : (N : ℝ) * Real.exp (c.a - 1) ≤
          ∑ k ∈ Finset.Icc 1 (N * N), Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) := by
        calc (N : ℝ) * Real.exp (c.a - 1)
            = ∑ _k ∈ Finset.Icc 1 N, Real.exp (c.a - 1) := by
              simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              have : N + 1 - 1 = N := by omega
              rw [this]
          _ ≤ ∑ k ∈ Finset.Icc 1 N, Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) := by
              apply Finset.sum_le_sum
              intro k hk
              apply Real.exp_le_exp.mpr
              have hk' := Finset.mem_Icc.mp hk
              have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk'.2
              have h1 : (k : ℝ) * (2 * c.a - 1 / (N : ℝ)) ≤ (k : ℝ) * (1 / u) :=
                mul_le_mul_of_nonneg_left hcase (by positivity)
              have h2 : (k : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
                rw [mul_one_div, div_le_one hN_pos]
                exact hk_le
              have hrew : (k : ℝ) / u = (k : ℝ) * (1 / u) := by ring
              have hring1 : (k : ℝ) * (2 * c.a - 1 / (N : ℝ)) =
                  2 * c.a * (k : ℝ) - (k : ℝ) * (1 / (N : ℝ)) := by ring
              have hring2 : c.a * (2 * (k : ℝ) - 1) = 2 * c.a * (k : ℝ) - c.a := by ring
              linarith only [h1, h2, hrew, hring1, hring2]
          _ ≤ ∑ k ∈ Finset.Icc 1 (N * N), Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
      have hN_big : 8 * c.p * C_T / (s0 * Real.exp (c.a - 1)) < (N : ℝ) := by
        have h1 : (Nat.ceil (8 * c.p * C_T / (s0 * Real.exp (c.a - 1))) : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast le_trans (le_max_left _ _) (le_max_right 1 _)
        linarith only [h1, Nat.le_ceil (8 * c.p * C_T / (s0 * Real.exp (c.a - 1)))]
      have hprod_gt : C_T < (1 - γ₀) ^ 2 * (1 - α) * ((u / c.p) * ((N : ℝ) * Real.exp (c.a - 1))) := by
        have h1 : 8 * c.p * C_T < (N : ℝ) * (s0 * Real.exp (c.a - 1)) := by
          have := mul_lt_mul_of_pos_right hN_big (mul_pos hs0_pos (Real.exp_pos (c.a - 1)))
          rwa [div_mul_cancel₀ _ (mul_pos hs0_pos (Real.exp_pos (c.a - 1))).ne'] at this
        have h2 : 8 * C_T < (u / c.p) * ((N : ℝ) * Real.exp (c.a - 1)) := by
          have hsu : s0 * ((N : ℝ) * Real.exp (c.a - 1)) ≤ u * ((N : ℝ) * Real.exp (c.a - 1)) :=
            mul_le_mul_of_nonneg_right hu_ge_s0 (by positivity)
          have h1' : 8 * c.p * C_T < s0 * ((N : ℝ) * Real.exp (c.a - 1)) := by
            have hring : (N : ℝ) * (s0 * Real.exp (c.a - 1)) = s0 * ((N : ℝ) * Real.exp (c.a - 1)) := by ring
            linarith only [h1, hring]
          have hdiv := div_lt_div_of_pos_right (lt_of_lt_of_le h1' hsu) c.p_pos
          have hL' : 8 * c.p * C_T / c.p = 8 * C_T := by field_simp [c.p_pos.ne'] <;> ring
          have hR' : u * ((N : ℝ) * Real.exp (c.a - 1)) / c.p =
              (u / c.p) * ((N : ℝ) * Real.exp (c.a - 1)) := by ring
          linarith only [hdiv, hL', hR']
        have hfac : (1 / 4 : ℝ) ≤ (1 - γ₀) ^ 2 * (1 - α) := by
          have h1' : (1 / 2 : ℝ) ≤ (1 - γ₀) ^ 2 := by nlinarith only [hγ₀_le]
          have h2' : (1 / 2 : ℝ) ≤ 1 - α := by linarith only [hα_half]
          nlinarith only [h1', h2']
        nlinarith only [h2, hfac, hCT_pos]
      have hge := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ge
        (div_nonneg (lt_of_lt_of_le hs0_pos hu_ge_s0).le c.p_pos.le))
        (mul_nonneg (sq_nonneg (1 - γ₀)) (show 0 ≤ 1 - α by linarith only [hα_half]))
      have hT_div_CT : armR.endpointTime / L ≤ C_T := (div_le_iff₀ hL_pos).mpr hT_le_CT
      exact not_lt.mpr hT_div_CT (lt_of_lt_of_le hprod_gt (le_trans hge hT_lb))
    · push_neg at hcase
      have hu_pos : 0 < u := lt_of_lt_of_le hs0_pos hu_ge_s0
      have hinvu_lt : 1 / u < 2 * c.a := lt_trans hcase (by linarith only [one_div_pos.mpr hN_pos])
      have hu_gt : 1 / (2 * c.a) < u := by
        have h := (div_lt_iff₀ hu_pos).mp hinvu_lt
        rw [div_lt_iff₀ (by linarith only [c.a_pos])]
        linarith only [h]
      have hgeom := arm_geom_sum_eq c hinvu_lt (N * N)
      have hsum_eq : (u / c.p) * ∑ k ∈ Finset.Icc 1 (N * N),
            Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) =
          J c u * (1 - Real.exp (((N * N : ℕ) : ℝ) * (1 / u - 2 * c.a))) := by
        have hrew : ∑ k ∈ Finset.Icc 1 (N * N), Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) =
            ∑ k ∈ Finset.Icc 1 (N * N), Real.exp ((k : ℝ) * (1 / u) - c.a * (2 * (k : ℝ) - 1)) := by
          apply Finset.sum_congr rfl; intro k _; congr 1; ring
        rw [hrew]
        have hscale : (u / c.p) * ∑ k ∈ Finset.Icc 1 (N * N),
              Real.exp ((k : ℝ) * (1 / u) - c.a * (2 * (k : ℝ) - 1)) =
            u * ((1 / c.p) * ∑ k ∈ Finset.Icc 1 (N * N),
              Real.exp ((k : ℝ) * (1 / u) - c.a * (2 * (k : ℝ) - 1))) := by ring
        rw [hscale, hgeom]
        unfold J
        ring
      have hexpN : Real.exp (((N * N : ℕ) : ℝ) * (1 / u - 2 * c.a)) ≤ γ₀ := by
        have hN_γ : 1 / γ₀ < (N : ℝ) := by
          have h1 : (Nat.ceil (1 / γ₀) : ℝ) + 1 ≤ (N : ℝ) := by
            exact_mod_cast le_trans (le_max_right _ _) (le_max_right 1 _)
          linarith only [h1, Nat.le_ceil (1 / γ₀)]
        have harg : ((N * N : ℕ) : ℝ) * (1 / u - 2 * c.a) ≤ -(N : ℝ) := by
          rw [Nat.cast_mul]
          have h1 : (N : ℝ) * (1 / u - 2 * c.a) ≤ -1 := by
            have := mul_le_mul_of_nonneg_left (show 1 / u - 2 * c.a ≤ -(1 / (N : ℝ)) by linarith only [hcase])
              hN_pos.le
            have hcancel : (N : ℝ) * -(1 / (N : ℝ)) = -1 := by field_simp [hN_pos.ne'] <;> ring
            linarith only [this, hcancel]
          nlinarith only [h1, hN_pos]
        calc Real.exp (((N * N : ℕ) : ℝ) * (1 / u - 2 * c.a))
            ≤ Real.exp (-(N : ℝ)) := Real.exp_le_exp.mpr harg
          _ ≤ 1 / (N : ℝ) := by
              rw [Real.exp_neg, inv_eq_one_div]
              exact one_div_le_one_div_of_le hN_pos (by linarith only [Real.add_one_le_exp (N : ℝ)])
          _ ≤ γ₀ := by
              rw [div_le_iff₀ hN_pos]
              have := mul_lt_mul_of_pos_left hN_γ hγ₀_pos
              rw [mul_one_div_cancel hγ₀_pos.ne'] at this
              linarith only [this]
      have hJu_ge : J c χ - η_tol / 8 ≤ J c u := hJ_lower u hu_gt hu_le
      have hJu_pos : 0 < J c u := J_pos c hu_gt
      have hLB : (1 - γ₀) ^ 3 * (1 - α) * (J c χ - η_tol / 8) ≤ armR.endpointTime / L := by
        rw [hsum_eq] at hT_lb
        have h1 : (1 - γ₀) * (J c χ - η_tol / 8) ≤
            J c u * (1 - Real.exp (((N * N : ℕ) : ℝ) * (1 / u - 2 * c.a))) := by
          have hA : 1 - γ₀ ≤ 1 - Real.exp (((N * N : ℕ) : ℝ) * (1 / u - 2 * c.a)) := by linarith only [hexpN]
          have hB : (J c χ - η_tol / 8) * (1 - γ₀) ≤
              J c u * (1 - Real.exp (((N * N : ℕ) : ℝ) * (1 / u - 2 * c.a))) :=
            mul_le_mul hJu_ge hA (by linarith only [hγ₀_le]) hJu_pos.le
          linarith only [hB]
        have h2 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (sq_nonneg (1 - γ₀)) (show 0 ≤ 1 - α by linarith only [hα_half]))
        have hrew : (1 - γ₀) ^ 2 * (1 - α) * ((1 - γ₀) * (J c χ - η_tol / 8)) =
            (1 - γ₀) ^ 3 * (1 - α) * (J c χ - η_tol / 8) := by ring
        linarith only [hT_lb, h2, hrew]
      have hprod_lb : (1 - 3 * γ₀ - α) * (J c χ - η_tol / 8) ≤
          (1 - γ₀) ^ 3 * (1 - α) * (J c χ - η_tol / 8) := by
        have h1 : 1 - 3 * γ₀ ≤ (1 - γ₀) ^ 3 := by
          have h1a : (1 - γ₀) ^ 3 - (1 - 3 * γ₀) = γ₀ ^ 2 * (3 - γ₀) := by ring
          have h1b : 0 ≤ γ₀ ^ 2 * (3 - γ₀) := mul_nonneg (sq_nonneg _) (by linarith only [hγ₀_le])
          linarith only [h1a, h1b]
        have h2 : 1 - 3 * γ₀ - α ≤ (1 - γ₀) ^ 3 * (1 - α) := by
          nlinarith only [h1, hα_pos, hα_half, hγ₀_pos]
        exact mul_le_mul_of_nonneg_right h2 (by linarith only [hbig, hη_tol])
      have hLHS_big : J c χ - 3 * η_tol / 4 < (1 - 3 * γ₀ - α) * (J c χ - η_tol / 8) := by
        have hγτ : γ₀ ≤ τ / 4 := min_le_right _ _
        have hατ : α ≤ τ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hsum_τ : 3 * γ₀ + α ≤ τ := by linarith only [hγτ, hατ]
        have hτJ : τ * J c χ = η_tol / 8 := by dsimp only [τ]; field_simp [hJ_pos.ne'] <;> ring
        have hmul : (3 * γ₀ + α) * (J c χ - η_tol / 8) ≤ η_tol / 8 := by
          have h1 : (3 * γ₀ + α) * (J c χ - η_tol / 8) ≤ τ * J c χ :=
            mul_le_mul hsum_τ (by linarith only [hη_tol]) (by linarith only [hbig, hη_tol]) hτ_pos.le
          linarith only [h1, hτJ]
        have hring : (1 - 3 * γ₀ - α) * (J c χ - η_tol / 8) =
            (J c χ - η_tol / 8) - (3 * γ₀ + α) * (J c χ - η_tol / 8) := by ring
        linarith only [hmul, hη_tol, hring]
      have hRHS_small : (1 + γ₀) / (1 - γ₀ / 2) * (C / (1 - 2 * δ)) ≤ J c χ - 3 * η_tol / 4 := by
        have hδτ : δ ≤ τ / 4 := min_le_right _ _
        have hγτ : γ₀ ≤ τ / 4 := min_le_right _ _
        have hfac1 : (1 + γ₀) / (1 - γ₀ / 2) ≤ 1 + 2 * γ₀ := by
          rw [div_le_iff₀ (by linarith only [hγ₀_le])]
          nlinarith only [hγ₀_pos, hγ₀_le]
        have hfac2 : 1 / (1 - 2 * δ) ≤ 1 + 4 * δ := by
          rw [div_le_iff₀ (by linarith only [hδ_le])]
          nlinarith only [hδ_pos, hδ_le]
        have hprod_fac : (1 + γ₀) / (1 - γ₀ / 2) * (1 / (1 - 2 * δ)) ≤ 1 + 2 * τ := by
          have h1 : (1 + γ₀) / (1 - γ₀ / 2) * (1 / (1 - 2 * δ)) ≤ (1 + 2 * γ₀) * (1 + 4 * δ) :=
            mul_le_mul hfac1 hfac2 (div_nonneg zero_le_one (by linarith only [hδ_le]))
              (by linarith only [hγ₀_pos])
          have h2 : (1 + 2 * γ₀) * (1 + 4 * δ) = 1 + 2 * γ₀ + 4 * δ + 8 * γ₀ * δ := by ring
          have h3 : 8 * γ₀ * δ ≤ δ := by nlinarith only [hγ₀_le, hδ_pos]
          linarith only [h1, h2, h3, hγτ, hδτ, hτ_pos]
        have hrew : (1 + γ₀) / (1 - γ₀ / 2) * (C / (1 - 2 * δ)) =
            ((1 + γ₀) / (1 - γ₀ / 2) * (1 / (1 - 2 * δ))) * C := by ring
        rw [hrew]
        have h1 : ((1 + γ₀) / (1 - γ₀ / 2) * (1 / (1 - 2 * δ))) * C ≤ (1 + 2 * τ) * C :=
          mul_le_mul_of_nonneg_right hprod_fac hC_pos.le
        have hτJ : 2 * τ * J c χ = η_tol / 4 := by dsimp only [τ]; field_simp [hJ_pos.ne'] <;> ring
        have h2 : 2 * τ * C ≤ η_tol / 4 := by
          have : 2 * τ * C ≤ 2 * τ * J c χ :=
            mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith only [hη_tol]) (by linarith only [hτ_pos])
          linarith only [this, hτJ]
        have hring : (1 + 2 * τ) * C = C + 2 * τ * C := by ring
        dsimp only [C] at h1 h2 hring ⊢
        linarith only [h1, h2, hring]
      linarith only [hT_over_L, hLB, hprod_lb, hLHS_big, hRHS_small]

/-- **Theorem 24 (`thm:sharp`, Part 1 — subcritical `χ ∈ (1/(2a), 1/a]`, eq. (14) / `eq:sharp`):**
along any sequence `r_m ↓ 0` with `n_m / L_m → χ ∈ (1/(2a), 1/a]`,
`liminf E_{r_m} / (r_m L_m) ≥ J(χ)`. -/
theorem sharp_sign_counter_tradeoff (c : Channel) {χ : ℝ}
    (hχ_lo : 1 / (2 * c.a) < χ) (hχ_hi : χ ≤ 1 / c.a)
    (rSeq : ℕ → ℝ) (nSeq : ℕ → ℕ)
    (scSeq : ∀ m, SymmetricCounter c (nSeq m))
    (slSeq : ∀ m, (scSeq m).StationaryLaw (rSeq m))
    (hr_pos : ∀ m, 0 < rSeq m) (hr_lt : ∀ m, rSeq m < 1 / 2)
    (hr_zero : ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, rSeq m ≤ ε)
    (hn_lim : ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, |(nSeq m : ℝ) / logScale (rSeq m) - χ| ≤ ε) :
    ∀ η_tol > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      J c χ - η_tol ≤ (slSeq m).signError / (rSeq m * logScale (rSeq m)) := by
  intro η_tol hη_tol
  obtain ⟨γ, r₀, hγ_pos, hr₀_pos, hunif⟩ := sharp_sign_counter_uniform c hχ_lo hχ_hi hη_tol
  obtain ⟨m1, hm1⟩ := hr_zero (r₀ / 2) (by linarith)
  obtain ⟨m2, hm2⟩ := hn_lim γ hγ_pos
  refine ⟨max m1 m2, fun m hm => ?_⟩
  have hr_lt0 : rSeq m < r₀ := lt_of_le_of_lt (hm1 m (le_trans (le_max_left _ _) hm)) (by linarith)
  have hn_le : (nSeq m : ℝ) / logScale (rSeq m) ≤ χ + γ := by
    have h := hm2 m (le_trans (le_max_right _ _) hm)
    linarith [(abs_le.mp h).2]
  exact hunif (rSeq m) (hr_pos m) hr_lt0 (hr_lt m) (nSeq m) (scSeq m) (slSeq m) hn_le

/-- **Theorem 24 (`thm:sharp`, Part 2 — supercritical `χ ≤ 1 / (2a)`):**
if `r_m ↓ 0` and `n_m / L_m → χ ≤ 1 / (2a)`, then `E_{r_m} / (r_m L_m) → +∞`. -/
theorem sharp_sign_counter_supercritical (c : Channel) {χ : ℝ} (hχ_hi : χ ≤ 1 / (2 * c.a))
    (rSeq : ℕ → ℝ) (nSeq : ℕ → ℕ)
    (scSeq : ∀ m, SymmetricCounter c (nSeq m))
    (slSeq : ∀ m, (scSeq m).StationaryLaw (rSeq m))
    (hr_pos : ∀ m, 0 < rSeq m) (hr_lt : ∀ m, rSeq m < 1 / 2)
    (hr_zero : ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, rSeq m ≤ ε)
    (hn_lim : ∀ ε > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, |(nSeq m : ℝ) / logScale (rSeq m) - χ| ≤ ε) :
    ∀ C : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      C ≤ (slSeq m).signError / (rSeq m * logScale (rSeq m)) := by
  intro C
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let C_T : ℝ := 4 * C'
  have hCT_pos : 0 < C_T := by positivity
  let s0 : ℝ := Real.exp (-c.a) / (8 * c.p * C_T)
  have hs0_pos : 0 < s0 := by
    have h1 := Real.exp_pos (-c.a)
    have h2 := c.p_pos
    positivity
  let N : ℕ := max 1 (max (Nat.ceil (1 / c.a) + 1)
    (Nat.ceil (8 * c.p * C_T / (s0 * Real.exp (c.a - 1))) + 1))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2a_sub_pos : 0 < 2 * c.a - 1 / (N : ℝ) := by
    have h1 : 1 / c.a < (N : ℝ) := by
      have : (Nat.ceil (1 / c.a) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_max_right 1 _)
      linarith [Nat.le_ceil (1 / c.a)]
    have h2 : 1 / (N : ℝ) < c.a := by
      rw [div_lt_iff₀ hN_pos]
      have := mul_lt_mul_of_pos_left h1 c.a_pos
      rwa [mul_one_div_cancel c.a_pos.ne'] at this
    linarith [c.a_pos]
  -- Choose `χ' = 1 / (2a - 1/N) > 1 / (2a) ≥ χ`, then pick `α, γ > 0` so `(χ + γ)/(1 - α) ≤ χ'`.
  let χ' : ℝ := 1 / (2 * c.a - 1 / (N : ℝ))
  have hχ'_gt : χ < χ' := by
    have hlt : 1 / (2 * c.a) < χ' :=
      one_div_lt_one_div_of_lt h2a_sub_pos (by linarith [one_div_pos.mpr hN_pos])
    linarith
  have hχ'_pos : 0 < χ' := one_div_pos.mpr h2a_sub_pos
  let α : ℝ := min (1 / 4) ((χ' - χ) / (4 * χ'))
  have hα_pos : 0 < α := lt_min (by linarith) (div_pos (sub_pos.mpr hχ'_gt) (by linarith))
  have hα_half : α ≤ 1 / 2 := le_trans (min_le_left _ _) (by linarith)
  let γ : ℝ := (χ' - χ) / 4
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hχ'_gt) (by linarith)
  have hχ_ratio : (χ + γ) / (1 - α) ≤ χ' := by
    rw [div_le_iff₀ (by linarith)]
    have hα_le : α ≤ (χ' - χ) / (4 * χ') := min_le_right _ _
    have h1 : α * χ' ≤ (χ' - χ) / 4 := by
      have := mul_le_mul_of_nonneg_right hα_le hχ'_pos.le
      have hcancel : (χ' - χ) / (4 * χ') * χ' = (χ' - χ) / 4 := by field_simp [hχ'_pos.ne'] <;> ring
      linarith
    dsimp only [γ]
    linarith
  let δ : ℝ := 1 / 8
  let γ₀ : ℝ := 1 / 8
  obtain ⟨L₀, hL₀1, hstepN⟩ := counter_passage_finite_N_step c hCT_pos hα_pos hα_half
    (show 0 < γ₀ by dsimp only [γ₀]; linarith)
    (show γ₀ ≤ 1 / 4 by dsimp only [γ₀]; linarith) N hN1
  obtain ⟨Xlog_b, _, hXlog_b⟩ := exists_log_div_lt (ε := α / 4) (by positivity)
  let L_req : ℝ := max L₀
    (max Xlog_b
      (max (64 * C' + 1)
        (2 * (|Real.log (4 * (max χ 0 + γ + 1) * C' / δ)| + 1) / α + 1)))
  obtain ⟨m1, hm1⟩ := hr_zero (min (Real.exp (-L_req)) (1 / 4))
    (lt_min (Real.exp_pos _) (by linarith))
  obtain ⟨m2, hm2⟩ := hn_lim γ hγ_pos
  refine ⟨max m1 m2, fun m hm => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hlt' : (slSeq m).signError / (rSeq m * logScale (rSeq m)) < C' :=
    lt_of_lt_of_le hlt (le_max_left C 1)
  let r := rSeq m
  let n := nSeq m
  let L := logScale r
  let sc := scSeq m
  let sl := slSeq m
  have hr0 : 0 < r := hr_pos m
  have hr1 : r < 1 / 2 := hr_lt m
  have hr_le : r ≤ min (Real.exp (-L_req)) (1 / 4) := hm1 m (le_trans (le_max_left _ _) hm)
  have hr_exp : r ≤ Real.exp (-L_req) := le_trans hr_le (min_le_left _ _)
  have hr4 : r ≤ 1 / 4 := le_trans hr_le (min_le_right _ _)
  have hL_ge : L_req ≤ L := by
    have h1 : Real.exp L_req ≤ 1 / r := by
      rw [le_div_iff₀ hr0]
      have hmul := mul_le_mul_of_nonneg_left hr_exp (Real.exp_pos L_req).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have hlog := Real.log_le_log (Real.exp_pos L_req) h1
    rwa [Real.log_exp] at hlog
  have hL_pos : 0 < L := lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hL_ge
  have hrL_le : r * L ≤ 2 / L := by
    have hsq : L ^ 2 / 2 ≤ Real.exp L := by
      have := sq_div_two_le_psi hL_pos.le
      unfold psi at this
      linarith
    have hexpL : Real.exp L = 1 / r := Real.exp_log (one_div_pos.mpr hr0)
    rw [hexpL] at hsq
    have h1 := mul_le_mul_of_nonneg_left hsq hr0.le
    rw [mul_one_div_cancel hr0.ne'] at h1
    rw [le_div_iff₀ hL_pos]
    linarith
  have hE_lt : sl.signError < C' * (r * L) := (div_lt_iff₀ (mul_pos hr0 hL_pos)).mp hlt'
  have hL_64 : 64 * C' ≤ L := by
    have : 64 * C' + 1 ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
    linarith
  have hCrL_le : C' * (r * L) ≤ 1 / 32 := by
    have h1 : C' * (r * L) ≤ C' * (2 / L) := mul_le_mul_of_nonneg_left hrL_le hC'_pos.le
    have h2 : C' * (2 / L) ≤ 1 / 32 := by
      rw [show C' * (2 / L) = 2 * C' / L by ring, div_le_iff₀ hL_pos]
      linarith only [hL_64]
    linarith only [h1, h2]
  have hδ_small : 2 * sl.signError + δ < 1 := by dsimp only [δ]; linarith only [hE_lt, hCrL_le]
  obtain ⟨i, hi1, hin, hE_pos, hw_ge, hXi_lb, hocc⟩ :=
    sl.barrier_occupation_bridge hr0 hr1 (show 0 < δ by dsimp only [δ]; norm_num) hδ_small
  let armR := sc.arm.truncate i hi1 hin
  let w := ∑ k ∈ Finset.Icc i n, if h : k ≤ n then sl.μ ⟨n + k, by omega⟩ else 0
  have hw_lb : 3 / 4 ≤ w := by dsimp only [δ] at hw_ge; linarith only [hw_ge, hE_lt, hCrL_le]
  have hw_pos : 0 < w := by linarith only [hw_lb]
  have hD_le : armR.discountTime r i ≤ 1 + C' * L / w := by
    have h1 : (r / (1 - r)) * w * (armR.discountTime r i - 1) ≤ C' * (r * L) :=
      le_trans hocc hE_lt.le
    have hge : r * w ≤ (r / (1 - r)) * w := by
      have : r ≤ r / (1 - r) := by rw [le_div_iff₀ (by linarith only [hr1])]; nlinarith only [hr0]
      exact mul_le_mul_of_nonneg_right this hw_pos.le
    have hD1 := armR.discountTime_ge_one hr0 (by linarith only [hr1]) hi1 le_rfl
    have h2 : r * (w * (armR.discountTime r i - 1)) ≤ r * (C' * L) := by
      have hmul := mul_le_mul_of_nonneg_right hge (show 0 ≤ armR.discountTime r i - 1 by linarith only [hD1])
      calc r * (w * (armR.discountTime r i - 1))
          = r * w * (armR.discountTime r i - 1) := by ring
        _ ≤ (r / (1 - r)) * w * (armR.discountTime r i - 1) := hmul
        _ ≤ C' * (r * L) := h1
        _ = r * (C' * L) := by ring
    have h3 : w * (armR.discountTime r i - 1) ≤ C' * L := le_of_mul_le_mul_left h2 hr0
    have h4 : armR.discountTime r i - 1 ≤ C' * L / w := (le_div_iff₀' hw_pos).mpr h3
    linarith only [h4]
  have hD_le2 : armR.discountTime r i ≤ 2 * C' * L := by
    have h1 : C' * L / w ≤ C' * L / (3 / 4) :=
      div_le_div_of_nonneg_left (mul_nonneg hC'_pos.le hL_pos.le) (by norm_num) hw_lb
    have hC'_ge1 : 1 ≤ C' := le_max_right C 1
    have hCL_ge : 64 ≤ C' * L := by nlinarith only [hC'_ge1, hL_64]
    linarith only [hD_le, h1, hCL_ge]
  have hT_le_CT : armR.endpointTime ≤ C_T * L := by
    have hsand := (armR.discount_sandwich hr0 (by linarith only [hr1])).1
    have hden_pos : 0 < 1 - r + r * armR.endpointTime :=
      add_pos (by linarith only [hr1]) (mul_pos hr0 armR.endpointTime_pos)
    have hrearr : (1 - r * armR.discountTime r i) * armR.endpointTime ≤
        (1 - r) * armR.discountTime r i := by
      have h1 := (div_le_iff₀ hden_pos).mp hsand
      have hring : (1 - r * armR.discountTime r i) * armR.endpointTime -
          (1 - r) * armR.discountTime r i =
          armR.endpointTime - armR.discountTime r i * (1 - r + r * armR.endpointTime) := by ring
      linarith only [h1, hring]
    have hrD : r * armR.discountTime r i ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hD_le2 hr0.le
      have hring : r * (2 * C' * L) = 2 * (C' * (r * L)) := by ring
      linarith only [hmul, hring, hCrL_le]
    have h1 : (1 / 2 : ℝ) * armR.endpointTime ≤ armR.discountTime r i := by
      have hA : (1 / 2 : ℝ) * armR.endpointTime ≤
          (1 - r * armR.discountTime r i) * armR.endpointTime :=
        mul_le_mul_of_nonneg_right (by linarith only [hrD]) armR.endpointTime_pos.le
      have hB : (1 - r) * armR.discountTime r i ≤ armR.discountTime r i := by
        have := armR.discountTime_nonneg hr0 (by linarith only [hr1]) le_rfl
        nlinarith only [hr0, this]
      linarith only [hrearr, hA, hB]
    dsimp only [C_T]
    linarith only [h1, hD_le2]
  have hn_le_χγ : (n : ℝ) ≤ (χ + γ) * L := by
    have h := hm2 m (le_trans (le_max_right _ _) hm)
    have h1 : (n : ℝ) / L - χ ≤ γ := (abs_le.mp h).2
    exact (div_le_iff₀ hL_pos).mp (by linarith only [h1])
  have hXi_ge : (1 - α) * L ≤ armR.Xi := by
    have hχm : χ ≤ max χ 0 := le_max_left _ _
    have hden_pos1 : 0 < 4 * (max χ 0 + γ + 1) * C' * L ^ 2 / δ := by
      have : 0 ≤ max χ 0 := le_max_right _ _
      dsimp only [δ]
      positivity
    have hratio_ge : (1 / r) / (4 * (max χ 0 + γ + 1) * C' * L ^ 2 / δ) ≤
        (1 - r) * δ / (2 * (n : ℝ) * sl.signError) := by
      have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := sc.arm.hn; omega)
      have hden_le : 2 * (n : ℝ) * sl.signError ≤ 2 * (max χ 0 + γ + 1) * C' * r * L ^ 2 := by
        have h1 : (n : ℝ) ≤ (max χ 0 + γ + 1) * L := by nlinarith only [hn_le_χγ, hχm, hL_pos]
        have h2 : sl.signError ≤ C' * (r * L) := hE_lt.le
        have h3 : (n : ℝ) * sl.signError ≤ ((max χ 0 + γ + 1) * L) * (C' * (r * L)) :=
          mul_le_mul h1 h2 sl.signError_nonneg (by have : 0 ≤ max χ 0 := le_max_right _ _; positivity)
        have hring : 2 * (((max χ 0 + γ + 1) * L) * (C' * (r * L))) =
            2 * (max χ 0 + γ + 1) * C' * r * L ^ 2 := by ring
        linarith only [h3, hring]
      rw [div_div, div_le_div_iff₀ (mul_pos hr0 hden_pos1) (by positivity)]
      have hcancel : (1 - r) * δ * (r * (4 * (max χ 0 + γ + 1) * C' * L ^ 2 / δ)) =
          2 * (1 - r) * (2 * (max χ 0 + γ + 1) * C' * r * L ^ 2) := by
        dsimp only [δ]; field_simp <;> ring
      have hnn : 0 ≤ 2 * (max χ 0 + γ + 1) * C' * r * L ^ 2 := by
        have : 0 ≤ max χ 0 := le_max_right _ _; positivity
      rw [hcancel]
      nlinarith only [hden_le, hr4, hnn]
    have hlog_ge := Real.log_le_log (by positivity) hratio_ge
    rw [Real.log_div (one_div_pos.mpr hr0).ne' hden_pos1.ne'] at hlog_ge
    have hlog_sub : Real.log (4 * (max χ 0 + γ + 1) * C' * L ^ 2 / δ) ≤ α * L := by
      have hrew : 4 * (max χ 0 + γ + 1) * C' * L ^ 2 / δ =
          (4 * (max χ 0 + γ + 1) * C' / δ) * L ^ 2 := by ring
      have hpos_c : 0 < 4 * (max χ 0 + γ + 1) * C' / δ := by
        have : 0 ≤ max χ 0 := le_max_right _ _
        dsimp only [δ]; positivity
      rw [hrew, Real.log_mul hpos_c.ne' (pow_ne_zero 2 hL_pos.ne'), Real.log_pow, Nat.cast_ofNat]
      have hX_le : Xlog_b ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
      have hlogL : Real.log L / L < α / 4 := hXlog_b L hX_le
      have h2logL : 2 * Real.log L ≤ α / 2 * L := by
        have := (div_lt_iff₀ hL_pos).mp hlogL
        linarith only [this]
      have hconst : Real.log (4 * (max χ 0 + γ + 1) * C' / δ) ≤ α / 2 * L := by
        have hL_c : 2 * (|Real.log (4 * (max χ 0 + γ + 1) * C' / δ)| + 1) / α ≤ L := by
          have : 2 * (|Real.log (4 * (max χ 0 + γ + 1) * C' / δ)| + 1) / α + 1 ≤ L :=
            le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
          linarith only [this]
        have hmul := mul_le_mul_of_nonneg_left hL_c hα_pos.le
        rw [mul_div_cancel₀ _ hα_pos.ne'] at hmul
        linarith only [hmul, le_abs_self (Real.log (4 * (max χ 0 + γ + 1) * C' / δ))]
      linarith only [h2logL, hconst]
    change logScale r - Real.log (4 * (max χ 0 + γ + 1) * C' * L ^ 2 / δ) ≤ _ at hlog_ge
    have hring : (1 - α) * L = L - α * L := by ring
    linarith only [hXi_lb, hlog_ge, hlog_sub, hring]
  have ⟨hs_ge_s0, hT_lb⟩ := hstepN L i armR (le_trans (le_max_left _ _) hL_ge) hT_le_CT hXi_ge
  let s := (i : ℝ) / L
  let u := s / (1 - α)
  have hu_ge_s0 : s0 ≤ u := by
    dsimp only [u]; rw [le_div_iff₀ (by linarith only [hα_half])]; nlinarith only [hs_ge_s0, hα_pos, hs0_pos]
  have hu_pos : 0 < u := lt_of_lt_of_le hs0_pos hu_ge_s0
  have hu_le : u ≤ χ' := by
    have hs_le : s ≤ χ + γ := by
      dsimp only [s]; rw [div_le_iff₀ hL_pos]
      have hi_le : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
      linarith only [hi_le, hn_le_χγ]
    exact le_trans (div_le_div_of_nonneg_right hs_le (by linarith only [hα_half])) hχ_ratio
  have hcase : 2 * c.a - 1 / (N : ℝ) ≤ 1 / u := by
    rw [le_div_iff₀ hu_pos]
    have hmul := mul_le_mul_of_nonneg_left hu_le h2a_sub_pos.le
    dsimp only [χ'] at hmul
    rw [mul_one_div_cancel h2a_sub_pos.ne'] at hmul
    linarith only [hmul]
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 (N * N) := fun k hk =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_mul_self N)⟩
  have hsum_ge : (N : ℝ) * Real.exp (c.a - 1) ≤
      ∑ k ∈ Finset.Icc 1 (N * N), Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) := by
    calc (N : ℝ) * Real.exp (c.a - 1)
        = ∑ _k ∈ Finset.Icc 1 N, Real.exp (c.a - 1) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : N + 1 - 1 = N := by omega
          rw [this]
      _ ≤ ∑ k ∈ Finset.Icc 1 N, Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) := by
          apply Finset.sum_le_sum
          intro k hk
          apply Real.exp_le_exp.mpr
          have hk' := Finset.mem_Icc.mp hk
          have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk'.2
          have h1 : (k : ℝ) * (2 * c.a - 1 / (N : ℝ)) ≤ (k : ℝ) * (1 / u) :=
            mul_le_mul_of_nonneg_left hcase (by positivity)
          have h2 : (k : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
            rw [mul_one_div, div_le_one hN_pos]
            exact hk_le
          have hrew : (k : ℝ) / u = (k : ℝ) * (1 / u) := by ring
          have hring1 : (k : ℝ) * (2 * c.a - 1 / (N : ℝ)) =
              2 * c.a * (k : ℝ) - (k : ℝ) * (1 / (N : ℝ)) := by ring
          have hring2 : c.a * (2 * (k : ℝ) - 1) = 2 * c.a * (k : ℝ) - c.a := by ring
          linarith only [h1, h2, hrew, hring1, hring2]
      _ ≤ ∑ k ∈ Finset.Icc 1 (N * N), Real.exp ((k : ℝ) / u - c.a * (2 * (k : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  have hN_big : 8 * c.p * C_T / (s0 * Real.exp (c.a - 1)) < (N : ℝ) := by
    have h1 : (Nat.ceil (8 * c.p * C_T / (s0 * Real.exp (c.a - 1))) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right 1 _)
    linarith only [h1, Nat.le_ceil (8 * c.p * C_T / (s0 * Real.exp (c.a - 1)))]
  have hprod_gt : C_T < (1 - γ₀) ^ 2 * (1 - α) * ((u / c.p) * ((N : ℝ) * Real.exp (c.a - 1))) := by
    have h1 : 8 * c.p * C_T < (N : ℝ) * (s0 * Real.exp (c.a - 1)) := by
      have := mul_lt_mul_of_pos_right hN_big (mul_pos hs0_pos (Real.exp_pos (c.a - 1)))
      rwa [div_mul_cancel₀ _ (mul_pos hs0_pos (Real.exp_pos (c.a - 1))).ne'] at this
    have h2 : 8 * C_T < (u / c.p) * ((N : ℝ) * Real.exp (c.a - 1)) := by
      have hsu : s0 * ((N : ℝ) * Real.exp (c.a - 1)) ≤ u * ((N : ℝ) * Real.exp (c.a - 1)) :=
        mul_le_mul_of_nonneg_right hu_ge_s0 (by positivity)
      have h1' : 8 * c.p * C_T < s0 * ((N : ℝ) * Real.exp (c.a - 1)) := by
        have hring : (N : ℝ) * (s0 * Real.exp (c.a - 1)) = s0 * ((N : ℝ) * Real.exp (c.a - 1)) := by ring
        linarith only [h1, hring]
      have hdiv := div_lt_div_of_pos_right (lt_of_lt_of_le h1' hsu) c.p_pos
      have hL' : 8 * c.p * C_T / c.p = 8 * C_T := by field_simp [c.p_pos.ne'] <;> ring
      have hR' : u * ((N : ℝ) * Real.exp (c.a - 1)) / c.p =
          (u / c.p) * ((N : ℝ) * Real.exp (c.a - 1)) := by ring
      linarith only [hdiv, hL', hR']
    have hfac : (1 / 4 : ℝ) ≤ (1 - γ₀) ^ 2 * (1 - α) := by
      have h1' : (1 / 2 : ℝ) ≤ (1 - γ₀) ^ 2 := by dsimp only [γ₀]; norm_num
      have h2' : (1 / 2 : ℝ) ≤ 1 - α := by linarith only [hα_half]
      nlinarith only [h1', h2']
    nlinarith only [h2, hfac, hCT_pos]
  have hge := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ge
    (div_nonneg hu_pos.le c.p_pos.le))
    (mul_nonneg (sq_nonneg (1 - γ₀)) (show 0 ≤ 1 - α by linarith only [hα_half]))
  have hT_div_CT : armR.endpointTime / L ≤ C_T := (div_le_iff₀ hL_pos).mpr hT_le_CT
  exact not_lt.mpr hT_div_CT (lt_of_lt_of_le hprod_gt (le_trans hge hT_lb))

/-- **Theorem 2 (`thm:counter`) / Corollary 25 (`cor:bd`, Uniform Lower Bound):**
for every fixed `ε > 0`, every benchmark `e_B(r) ~ r L / D`, and every `δ > 0`, there exists
`r₀ > 0` such that every feasible symmetric sign-decoded counter at `r ∈ (0, r₀)`
(with `E_r ≤ (1 + ε) e_B(r)`) has `(2 n + 1) / L ≥ 2 / b_ε - δ`. -/
theorem sign_counter_frontier_lower (c : Channel) {ε : ℝ} (hε : 0 < ε)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∀ δ > 0, ∃ r₀ > 0, ∀ (r : ℝ) (hr0 : 0 < r) (hr_lt : r < r₀) (hr_half : r < 1 / 2)
      (n : ℕ) (sc : SymmetricCounter c n) (sl : sc.StationaryLaw r),
      sl.signError ≤ (1 + ε) * eB r →
      2 / bEps c hε - δ ≤ (2 * (n : ℝ) + 1) / logScale r := by
  intro δ hδ
  have hb_mem := bEps_mem_Ioo c hε
  have hb_pos : 0 < bEps c hε := lt_trans c.a_pos hb_mem.1
  have hinv_b_lo : 1 / (2 * c.a) < 1 / bEps c hε :=
    one_div_lt_one_div_of_lt hb_pos hb_mem.2
  have hinv_b_hi : 1 / bEps c hε < 1 / c.a :=
    one_div_lt_one_div_of_lt c.a_pos hb_mem.1
  let χ0 : ℝ := max (1 / bEps c hε - δ / 2) ((1 / (2 * c.a) + 1 / bEps c hε) / 2)
  have hχ0_lo : 1 / (2 * c.a) < χ0 :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hχ0_lt : χ0 < 1 / bEps c hε := max_lt (by linarith) (by linarith)
  have hχ0_hi : χ0 ≤ 1 / c.a := le_trans hχ0_lt.le hinv_b_hi.le
  have hJ_gt : J c (1 / bEps c hε) < J c χ0 :=
    J_strictAntiOn c ⟨hχ0_lo, hχ0_hi⟩ ⟨hinv_b_lo, hinv_b_hi.le⟩ hχ0_lt
  have hJ_val : J c (1 / bEps c hε) = (1 + ε) / c.D := by
    have h := D_mul_J_inv_bEps c hε
    exact (eq_div_iff c.D_pos.ne').mpr (by linarith)
  have hgap : 0 < J c χ0 - (1 + ε) / c.D := by linarith
  let η_tol : ℝ := (J c χ0 - (1 + ε) / c.D) / 3
  have hη_tol : 0 < η_tol := by positivity
  obtain ⟨γ, r1, hγ_pos, hr1_pos, hunif⟩ := sharp_sign_counter_uniform c hχ0_lo hχ0_hi hη_tol
  let τ : ℝ := c.D * η_tol / (1 + ε)
  have hD := c.D_pos
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨r2, hr2_pos, heB⟩ := heB_asymp τ hτ_pos
  refine ⟨min r1 r2, lt_min hr1_pos hr2_pos, fun r hr0 hr_lt hr_half n sc sl hfeas => ?_⟩
  have hr_lt1 : r < r1 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_lt2 : r < r2 := lt_of_lt_of_le hr_lt (min_le_right _ _)
  have hL_pos : 0 < logScale r := logScale_pos hr0 (by linarith)
  by_contra hlt
  push_neg at hlt
  have hn_le : (n : ℝ) / logScale r ≤ χ0 + γ := by
    have h1 : (n : ℝ) / logScale r < 1 / bEps c hε - δ / 2 := by
      have : (2 * (n : ℝ)) / logScale r < 2 / bEps c hε - δ := by
        have hpos : 0 < 1 / logScale r := one_div_pos.mpr hL_pos
        have hrew : (2 * (n : ℝ) + 1) / logScale r = (2 * (n : ℝ)) / logScale r + 1 / logScale r := by
          ring
        linarith
      have hrew : (2 * (n : ℝ)) / logScale r = 2 * ((n : ℝ) / logScale r) := by ring
      have h2b : 2 / bEps c hε = 2 * (1 / bEps c hε) := by ring
      linarith
    have h2 : 1 / bEps c hε - δ / 2 ≤ χ0 := le_max_left _ _
    linarith
  have hE_lb := hunif r hr0 hr_lt1 hr_half n sc sl hn_le
  have heB_near := heB r hr0 hr_lt2
  have heB_ub : eB r / (r * logScale r / c.D) ≤ 1 + τ := by linarith [(abs_le.mp heB_near).2]
  have hrLD_pos : 0 < r * logScale r / c.D := div_pos (mul_pos hr0 hL_pos) c.D_pos
  have heB_le : eB r ≤ (1 + τ) * (r * logScale r / c.D) := (div_le_iff₀ hrLD_pos).mp heB_ub
  have hE_ub : sl.signError / (r * logScale r) ≤ (1 + ε) / c.D + η_tol := by
    rw [div_le_iff₀ (mul_pos hr0 hL_pos)]
    have h1 : (1 + ε) * eB r ≤ (1 + ε) * ((1 + τ) * (r * logScale r / c.D)) :=
      mul_le_mul_of_nonneg_left heB_le (by linarith)
    have h2 : (1 + ε) * ((1 + τ) * (r * logScale r / c.D)) =
        ((1 + ε) / c.D + η_tol) * (r * logScale r) := by
      dsimp only [τ]
      field_simp [c.D_pos.ne', (show 1 + ε ≠ 0 by linarith)] <;> ring
    linarith
  dsimp only [η_tol] at hE_lb hE_ub
  linarith

/-- **Theorem 2 (`thm:counter`) / Corollary 25 (`cor:bd`, Matching Upper Bound):**
for every fixed `ε > 0`, every benchmark `e_B(r) ~ r L / D`, and every `δ > 0`, there is a
constant-acceptance counter parameter `cp : CounterParam c` and `r₀ > 0` such that at every
`r ∈ (0, r₀)` with `n = ⌈L / cp.b⌉`, `(2n + 1) / L ≤ 2 / b_ε + δ` and every stationary joint
law of `cp` achieves `e_s ≤ (1 + ε) e_B(r)`. -/
theorem sign_counter_frontier_upper (c : Channel) {ε : ℝ} (hε : 0 < ε)
    (eB : ℝ → ℝ)
    (heB_asymp : ∀ τ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      |eB r / (r * logScale r / c.D) - 1| ≤ τ) :
    ∀ δ > 0, ∃ (cp : CounterParam c) (r₀ : ℝ), 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r < r₀ →
        let n := Nat.ceil (logScale r / cp.b)
        (2 * (n : ℝ) + 1) / logScale r ≤ 2 / bEps c hε + δ ∧
        ∀ (μP μM : Fin (2 * n + 1) → ℝ),
          (∀ i, 0 ≤ μP i) → (∀ i, 0 ≤ μM i) →
          (∑ i : Fin (2 * n + 1), μP i = 1) →
          (∑ i : Fin (2 * n + 1), μM i = 1) →
          (∀ j, μP j = ∑ i : Fin (2 * n + 1), ((1 - r) * μP i + r * μM i) * cp.plusKernel n i j) →
          (∀ j, μM j = ∑ i : Fin (2 * n + 1), ((1 - r) * μM i + r * μP i) * cp.minusKernel n i j) →
          (1 / 2) * ((∑ i : Fin (2 * n + 1), μP i * signLoss n i.val) +
            (∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val))) ≤ (1 + ε) * eB r := by
  intro δ hδ
  have hb_mem := bEps_mem_Ioo c hε
  have hb_pos : 0 < bEps c hε := lt_trans c.a_pos hb_mem.1
  -- Pick `b ∈ [a, b_ε)` close enough to `b_ε` that `2 / b ≤ 2 / b_ε + δ / 2`.
  let b : ℝ := max c.a (bEps c hε / (1 + δ * bEps c hε / 4))
  have hb_ge_a : c.a ≤ b := le_max_left _ _
  have hb_lt_bEps : b < bEps c hε := by
    apply max_lt hb_mem.1
    rw [div_lt_iff₀ (by positivity)]
    have : 0 < δ * bEps c hε / 4 := by positivity
    nlinarith
  have hb_lt_2a : b < 2 * c.a := lt_trans hb_lt_bEps hb_mem.2
  have hb_pos' : 0 < b := lt_of_lt_of_le c.a_pos hb_ge_a
  have h2b_le : 2 / b ≤ 2 / bEps c hε + δ / 2 := by
    have hge : bEps c hε / (1 + δ * bEps c hε / 4) ≤ b := le_max_right _ _
    have h1 : 2 / b ≤ 2 / (bEps c hε / (1 + δ * bEps c hε / 4)) :=
      div_le_div_of_nonneg_left (by linarith) (div_pos hb_pos (by positivity)) hge
    have h2 : 2 / (bEps c hε / (1 + δ * bEps c hε / 4)) = 2 / bEps c hε + δ / 2 := by
      field_simp [hb_pos.ne'] <;> ring
    linarith
  -- Construct `cp : CounterParam c` with `λ = R e^{-b}` so `cp.b = b` and `cp.b * cp.g = Γ(b)`.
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
  have hG_gt : c.D / (1 + ε) < cp.b * cp.g := by
    rw [← cp.Gamma_b_eq, hcp_b, ← Gamma_bEps c hε]
    exact Gamma_strictAntiOn c ⟨hb_ge_a, hb_lt_2a.le⟩ ⟨hb_mem.1.le, hb_mem.2.le⟩ hb_lt_bEps
  have hslack : 0 < (1 + ε) / c.D - 1 / (cp.b * cp.g) := by
    have hbg_pos : 0 < cp.b * cp.g := mul_pos cp.b_pos cp.g_pos
    rw [sub_pos, div_lt_div_iff₀ hbg_pos c.D_pos, one_mul]
    have h1 := (div_lt_iff₀ (show 0 < 1 + ε by linarith)).mp hG_gt
    linarith
  obtain ⟨K, hK_pos, hbd⟩ := cp.counter_asymptotic_error_bound
  let τ : ℝ := c.D * ((1 + ε) / c.D - 1 / (cp.b * cp.g)) / (2 * (1 + ε))
  have hD := c.D_pos
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨r1, hr1_pos, heB⟩ := heB_asymp τ hτ_pos
  let L_req : ℝ := max (6 / δ + 1) (2 * K / ((1 + ε) / c.D - 1 / (cp.b * cp.g)) + 1)
  refine ⟨cp, min r1 (min (Real.exp (-L_req)) (1 / 4)),
    lt_min hr1_pos (lt_min (Real.exp_pos _) (by linarith)), ?_⟩
  intro r hr0 hr_lt
  have hr_lt1 : r < r1 := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_exp : r ≤ Real.exp (-L_req) := le_trans hr_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr4 : r ≤ 1 / 4 := le_trans hr_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hL_ge : L_req ≤ logScale r := by
    have h1 : Real.exp L_req ≤ 1 / r := by
      rw [le_div_iff₀ hr0]
      have hmul := mul_le_mul_of_nonneg_left hr_exp (Real.exp_pos L_req).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have hlog := Real.log_le_log (Real.exp_pos L_req) h1
    rwa [Real.log_exp] at hlog
  have hL_pos : 0 < logScale r := logScale_pos hr0 (by linarith)
  obtain ⟨_, ⟨_, hn_lt⟩, herr⟩ := hbd r hr0 hr4
  refine ⟨?_, ?_⟩
  · have h3L : 3 / logScale r ≤ δ / 2 := by
      have hL1 : 6 / δ ≤ logScale r := by
        have : 6 / δ + 1 ≤ logScale r := le_trans (le_max_left _ _) hL_ge
        linarith
      rw [div_le_iff₀ hL_pos]
      have := mul_le_mul_of_nonneg_left hL1 hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at this
      linarith
    have h1 : (2 * (Nat.ceil (logScale r / cp.b) : ℝ) + 1) / logScale r ≤
        2 / cp.b + 3 / logScale r := by
      have hnum : 2 * (Nat.ceil (logScale r / cp.b) : ℝ) + 1 ≤ 2 * (logScale r / cp.b) + 3 := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum hL_pos.le
      have hR : (2 * (logScale r / cp.b) + 3) / logScale r = 2 / cp.b + 3 / logScale r := by
        field_simp [hL_pos.ne', cp.b_pos.ne'] <;> ring
      linarith
    rw [hcp_b] at h1 ⊢
    linarith
  · intro μP μM hμP_nn hμM_nn hμP_sum hμM_sum hstatP hstatM
    have h1 := herr μP μM hμP_nn hμM_nn hμP_sum hμM_sum hstatP hstatM
    have heB_near := heB r hr0 hr_lt1
    have heB_lb : 1 - τ ≤ eB r / (r * logScale r / c.D) := by linarith [(abs_le.mp heB_near).1]
    have hrLD_pos : 0 < r * logScale r / c.D := div_pos (mul_pos hr0 hL_pos) c.D_pos
    have heB_ge : (1 - τ) * (r * logScale r / c.D) ≤ eB r := (le_div_iff₀ hrLD_pos).mp heB_lb
    have hKL : K / logScale r ≤ ((1 + ε) / c.D - 1 / (cp.b * cp.g)) / 2 := by
      have hL2 : 2 * K / ((1 + ε) / c.D - 1 / (cp.b * cp.g)) ≤ logScale r := by
        have : 2 * K / ((1 + ε) / c.D - 1 / (cp.b * cp.g)) + 1 ≤ logScale r :=
          le_trans (le_max_right _ _) hL_ge
        linarith
      rw [div_le_iff₀ hL_pos]
      have := mul_le_mul_of_nonneg_left hL2 hslack.le
      rw [mul_div_cancel₀ _ hslack.ne'] at this
      linarith
    have h2 : r * logScale r / (cp.b * cp.g) + K * r ≤
        (1 + ε) * ((1 - τ) * (r * logScale r / c.D)) := by
      have hLHS : r * logScale r / (cp.b * cp.g) + K * r =
          (1 / (cp.b * cp.g) + K / logScale r) * (r * logScale r) := by
        field_simp [hL_pos.ne', cp.b_pos.ne', cp.g_pos.ne'] <;> ring
      have hRHS : (1 + ε) * ((1 - τ) * (r * logScale r / c.D)) =
          ((1 + ε) / c.D - ((1 + ε) / c.D - 1 / (cp.b * cp.g)) / 2) * (r * logScale r) := by
        dsimp only [τ]
        field_simp [c.D_pos.ne', (show 1 + ε ≠ 0 by linarith)] <;> ring
      rw [hLHS, hRHS]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_pos hr0 hL_pos).le
    have h3 : (1 + ε) * ((1 - τ) * (r * logScale r / c.D)) ≤ (1 + ε) * eB r :=
      mul_le_mul_of_nonneg_left heB_ge (by linarith)
    linarith

end RareSwitchingTracking

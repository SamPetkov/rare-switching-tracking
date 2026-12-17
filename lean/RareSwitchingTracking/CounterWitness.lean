import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import RareSwitchingTracking.Parameters

/-!
# Causal counter witness with controlled adaptation (Sections 3 & 5)

Formalizes the `λ`-randomized saturating counter on `{-n, …, n}` (for `λ ∈ (q/p, 1]`,
specializing at `λ = 1` to the deterministic saturating counter of Proposition 6):
- frozen-state stationary weights, detailed balance, and frozen sign-error bound `e₀ ≤ C₀ Λ_+^{-n}`,
- explicit algebraic Poisson solution `G_+` satisfying `(I - P_+) G_+ = h_+ - e₀`,
- exact uniform Poisson range bounds `-2n e₀ / g ≤ G_+(y) ≤ n / g + C_λ` (eq. (2) / `eq:poisson-bounds`),
- exact stationary switching identity `r + ρ e_s - e₀ = r 𝔼[G_{-S}(Y) - G_S(Y)]`,
- finite-`n` error bound (eq. (5) / `eq:random-counter-bound`),
- explicit non-asymptotic and asymptotic error bounds at `n = ⌈L / b⌉`
  (Proposition 6 / `prop:counter` and Proposition 10 / `prop:random-counter`).
-/

namespace RareSwitchingTracking

/-- Reflection of state index `k ∈ {0, …, 2n}` across the origin `n`. -/
def reflIdx (n : ℕ) (k : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * n - k.val, by omega⟩

lemma reflIdx_involutive (n : ℕ) (k : Fin (2 * n + 1)) :
    reflIdx n (reflIdx n k) = k := by
  ext
  simp only [reflIdx]
  omega

/-- Sign-rule loss `h_+(i) = 1_{i < 0} + (1/2) 1_{i = 0}` on `k = i + n ∈ {0, …, 2n}`. -/
noncomputable def signLoss (n : ℕ) (k : ℕ) : ℝ :=
  if k < n then 1 else if k = n then 1 / 2 else 0

lemma signLoss_nonneg (n k : ℕ) : 0 ≤ signLoss n k := by
  unfold signLoss
  split_ifs <;> linarith

lemma signLoss_le_one (n k : ℕ) : signLoss n k ≤ 1 := by
  unfold signLoss
  split_ifs <;> linarith

lemma signLoss_refl (n : ℕ) (k : Fin (2 * n + 1)) :
    signLoss n (reflIdx n k).val = 1 - signLoss n k.val := by
  change signLoss n (2 * n - k.val) = 1 - signLoss n k.val
  unfold signLoss
  by_cases h1 : k.val < n
  · have h2 : ¬ (2 * n - k.val < n) := by omega
    have h3 : ¬ (2 * n - k.val = n) := by omega
    simp [h1, h2, h3]
  · by_cases h2 : k.val = n
    · have h3 : ¬ (2 * n - n < n) := by omega
      have h4 : 2 * n - n = n := by omega
      rw [h2]
      simp only [h3, h4, lt_irrefl, eq_self_iff_true, ↓reduceIte]
      ring
    · have h3 : 2 * n - k.val < n := by omega
      simp [h1, h2, h3]

/-- Parameters for the `λ`-randomized saturating counter (`λ ∈ (q/p, 1]`). -/
structure CounterParam (c : Channel) where
  lam : ℝ
  hlam_gt : c.q / c.p < lam
  hlam_le : lam ≤ 1

namespace CounterParam

variable {c : Channel}

lemma lam_pos (cp : CounterParam c) : 0 < cp.lam :=
  lt_trans (div_pos c.q_pos c.p_pos) cp.hlam_gt

/-- Outward drift parameter `g = λ p - q > 0`. -/
def g (cp : CounterParam c) : ℝ := cp.lam * c.p - c.q

lemma g_pos (cp : CounterParam c) : 0 < cp.g := by
  unfold g
  have h := mul_lt_mul_of_pos_right cp.hlam_gt c.p_pos
  rw [div_mul_cancel₀ c.q c.p_pos.ne'] at h
  linarith

/-- Positive-arm geometric ratio `Λ_+ = R / λ > 1`. -/
noncomputable def LambdaPlus (cp : CounterParam c) : ℝ := c.R / cp.lam

/-- Negative-arm geometric ratio `Λ_- = λ R > 1`. -/
noncomputable def LambdaMinus (cp : CounterParam c) : ℝ := cp.lam * c.R

lemma one_lt_LambdaMinus (cp : CounterParam c) : 1 < cp.LambdaMinus := by
  unfold LambdaMinus Channel.R
  have h := cp.g_pos
  unfold g at h
  rw [← mul_div_assoc, one_lt_div c.q_pos]
  linarith

lemma LambdaMinus_pos (cp : CounterParam c) : 0 < cp.LambdaMinus :=
  lt_trans zero_lt_one cp.one_lt_LambdaMinus

lemma LambdaMinus_le_LambdaPlus (cp : CounterParam c) : cp.LambdaMinus ≤ cp.LambdaPlus := by
  unfold LambdaMinus LambdaPlus
  rw [le_div_iff₀ cp.lam_pos]
  have hsq : cp.lam * cp.lam ≤ 1 := by nlinarith [cp.lam_pos, cp.hlam_le]
  have := mul_le_mul_of_nonneg_left hsq c.R_pos.le
  linarith

lemma one_lt_LambdaPlus (cp : CounterParam c) : 1 < cp.LambdaPlus :=
  lt_of_lt_of_le cp.one_lt_LambdaMinus cp.LambdaMinus_le_LambdaPlus

lemma LambdaPlus_pos (cp : CounterParam c) : 0 < cp.LambdaPlus :=
  lt_trans zero_lt_one cp.one_lt_LambdaPlus

/-- Rate exponent `b = log Λ_+ = log (R / λ) ∈ [a, 2a)`. -/
noncomputable def b (cp : CounterParam c) : ℝ := Real.log cp.LambdaPlus

lemma b_pos (cp : CounterParam c) : 0 < cp.b :=
  Real.log_pos cp.one_lt_LambdaPlus

lemma exp_b (cp : CounterParam c) : Real.exp cp.b = cp.LambdaPlus :=
  Real.exp_log cp.LambdaPlus_pos

lemma b_ge_a (cp : CounterParam c) : c.a ≤ cp.b := by
  unfold b Channel.a LambdaPlus
  apply Real.log_le_log c.R_pos
  rw [le_div_iff₀ cp.lam_pos]
  nlinarith [c.R_pos, cp.hlam_le]

lemma b_lt_two_a (cp : CounterParam c) : cp.b < 2 * c.a := by
  have h1 : cp.LambdaPlus < c.R ^ 2 := by
    unfold LambdaPlus Channel.R
    rw [div_lt_iff₀ cp.lam_pos]
    have hq := c.q_pos
    have hp := c.p_pos
    have hlam : c.q < cp.lam * c.p := by linarith [cp.g_pos, show cp.g = cp.lam * c.p - c.q from rfl]
    have hmul : c.p / c.q < c.p / c.q * (c.p / c.q) * cp.lam := by
      have hratio : 1 < (c.p / c.q) * cp.lam := by
        rw [mul_comm, ← mul_div_assoc, one_lt_div hq]
        exact hlam
      have hpos : 0 < c.p / c.q := div_pos hp hq
      nlinarith
    simpa [sq] using hmul
  have hlog : Real.log cp.LambdaPlus < Real.log (c.R ^ 2) :=
    Real.log_lt_log cp.LambdaPlus_pos h1
  rw [Real.log_pow] at hlog
  simpa [b, Channel.a] using hlog

lemma Gamma_b_eq (cp : CounterParam c) : Gamma c cp.b = cp.b * cp.g := by
  unfold Gamma g
  have hexp : Real.exp (-cp.b) = cp.lam / c.R := by
    rw [Real.exp_neg, cp.exp_b, LambdaPlus, inv_div]
  rw [hexp]
  have hR : c.R ≠ 0 := c.R_pos.ne'
  field_simp <;> ring

/-- The walk constant `C_λ = 1 / (√(λ p) - √q)²` from Section 5 (line 449). -/
noncomputable def CLam (cp : CounterParam c) : ℝ :=
  1 / (Real.sqrt (cp.lam * c.p) - Real.sqrt c.q) ^ 2

lemma sqrt_sub_pos (cp : CounterParam c) : 0 < Real.sqrt (cp.lam * c.p) - Real.sqrt c.q := by
  have hlt : c.q < cp.lam * c.p := by linarith [cp.g_pos, show cp.g = cp.lam * c.p - c.q from rfl]
  exact sub_pos.mpr (Real.sqrt_lt_sqrt c.q_pos.le hlt)

lemma CLam_pos (cp : CounterParam c) : 0 < cp.CLam := by
  unfold CLam
  exact div_pos one_pos (sq_pos_of_pos cp.sqrt_sub_pos)

/-- Plus-fixed upward step probability `k → k + 1` (for `k < 2n`, zero at `2n`). -/
def upProb (cp : CounterParam c) (n k : ℕ) : ℝ :=
  if k < n then cp.lam * c.p else if k < 2 * n then c.p else 0

/-- Plus-fixed downward step probability `k → k - 1` (for `0 < k ≤ 2n`, zero at `0`). -/
def downProb (cp : CounterParam c) (n k : ℕ) : ℝ :=
  if k = 0 then 0 else if k ≤ n then c.q else cp.lam * c.q

lemma upProb_pos (cp : CounterParam c) {n k : ℕ} (hk : k < 2 * n) : 0 < cp.upProb n k := by
  unfold upProb
  split_ifs with h1
  · exact mul_pos cp.lam_pos c.p_pos
  · exact c.p_pos

lemma upProb_nonneg (cp : CounterParam c) (n k : ℕ) : 0 ≤ cp.upProb n k := by
  unfold upProb
  split_ifs
  · exact mul_nonneg cp.lam_pos.le c.p_pos.le
  · exact c.p_pos.le
  · exact le_rfl

lemma downProb_nonneg (cp : CounterParam c) (n k : ℕ) : 0 ≤ cp.downProb n k := by
  unfold downProb
  split_ifs
  · exact le_rfl
  · exact c.q_pos.le
  · exact mul_nonneg cp.lam_pos.le c.q_pos.le

lemma upProb_add_downProb_le_one (cp : CounterParam c) (n k : ℕ) :
    cp.upProb n k + cp.downProb n k ≤ 1 := by
  have hpq : c.p + c.q = 1 := c.p_add_q
  have hlp : cp.lam * c.p ≤ c.p := by nlinarith [cp.hlam_le, c.p_pos]
  have hlq : cp.lam * c.q ≤ c.q := by nlinarith [cp.hlam_le, c.q_pos]
  unfold upProb downProb
  split_ifs <;> linarith [c.p_pos, c.q_pos]

/-- Full plus-fixed transition matrix `P_+(i, j)` on `Fin (2n + 1)`. -/
def plusKernel (cp : CounterParam c) (n : ℕ) (i j : Fin (2 * n + 1)) : ℝ :=
  if j.val = i.val + 1 then cp.upProb n i.val
  else if j.val + 1 = i.val then cp.downProb n i.val
  else if j = i then 1 - cp.upProb n i.val - cp.downProb n i.val
  else 0

/-- Full minus-fixed transition matrix `P_-(i, j) = P_+(refl i, refl j)` on `Fin (2n + 1)`. -/
def minusKernel (cp : CounterParam c) (n : ℕ) (i j : Fin (2 * n + 1)) : ℝ :=
  cp.plusKernel n (reflIdx n i) (reflIdx n j)

lemma plusKernel_nonneg (cp : CounterParam c) (n : ℕ) (i j : Fin (2 * n + 1)) :
    0 ≤ cp.plusKernel n i j := by
  unfold plusKernel
  split_ifs
  · exact cp.upProb_nonneg n i.val
  · exact cp.downProb_nonneg n i.val
  · linarith [cp.upProb_add_downProb_le_one n i.val]
  · exact le_rfl

/-- Exact action of `(I - P_+)` on any function `G : Fin (2n + 1) → ℝ`. -/
lemma sub_plusKernel_apply (cp : CounterParam c) (n : ℕ) (G : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) :
    G i - ∑ j : Fin (2 * n + 1), cp.plusKernel n i j * G j =
      (if h : i.val < 2 * n then cp.upProb n i.val * (G i - G ⟨i.val + 1, by omega⟩) else 0) +
      (if h : 0 < i.val then cp.downProb n i.val * (G i - G ⟨i.val - 1, by omega⟩) else 0) := by
  -- Evaluate the sum over the at most three neighbors `{i, i + 1, i - 1}`.
  have hsum : ∑ j : Fin (2 * n + 1), cp.plusKernel n i j * G j =
      (1 - cp.upProb n i.val - cp.downProb n i.val) * G i +
      (if h : i.val < 2 * n then cp.upProb n i.val * G ⟨i.val + 1, by omega⟩ else 0) +
      (if h : 0 < i.val then cp.downProb n i.val * G ⟨i.val - 1, by omega⟩ else 0) := by
    let term : Fin (2 * n + 1) → ℝ := fun j => cp.plusKernel n i j * G j
    have h1 : ∀ j : Fin (2 * n + 1),
        term j =
          (if j = i then (1 - cp.upProb n i.val - cp.downProb n i.val) * G i else 0) +
          (if j.val = i.val + 1 then cp.upProb n i.val * G j else 0) +
          (if j.val + 1 = i.val then cp.downProb n i.val * G j else 0) := by
      intro j
      dsimp only [term]
      unfold plusKernel
      by_cases hup : j.val = i.val + 1
      · have hne : j ≠ i := fun h => by subst h; omega
        have hnd : ¬ (i.val + 1 + 1 = i.val) := by omega
        simp [hup, hne, hnd]
      · by_cases hdn : j.val + 1 = i.val
        · have hne : j ≠ i := fun h => by subst h; omega
          simp [hup, hdn, hne]
        · by_cases heq : j = i
          · subst heq
            simp [hup, hdn]
          · simp [hup, hdn, heq]
    have hsplit : ∑ j : Fin (2 * n + 1), term j =
        (∑ j : Fin (2 * n + 1),
          if j = i then (1 - cp.upProb n i.val - cp.downProb n i.val) * G i else 0) +
        (∑ j : Fin (2 * n + 1), if j.val = i.val + 1 then cp.upProb n i.val * G j else 0) +
        (∑ j : Fin (2 * n + 1), if j.val + 1 = i.val then cp.downProb n i.val * G j else 0) := by
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsplit]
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
          · intro hnot
            exact absurd (Finset.mem_univ j0) hnot
        · rw [dif_neg hlt]
          apply Finset.sum_eq_zero
          intro j _
          have : ¬ (j.val = i.val + 1) := by omega
          simp [this]
    · by_cases hpos : 0 < i.val
      · rw [dif_pos hpos]
        let j0 : Fin (2 * n + 1) := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single j0]
        · have hj0 : j0.val + 1 = i.val := by dsimp only [j0]; omega
          simp [hj0, j0]
        · intro j _ hne
          have : ¬ (j.val + 1 = i.val) := fun h => hne (Fin.ext (by dsimp only [j0]; omega))
          simp [this]
        · intro hnot
          exact absurd (Finset.mem_univ j0) hnot
      · rw [dif_neg hpos]
        apply Finset.sum_eq_zero
        intro j _
        have : ¬ (j.val + 1 = i.val) := by omega
        simp [this]
  rw [hsum]
  by_cases hlt : i.val < 2 * n <;> by_cases hpos : 0 < i.val
  · simp only [hlt, hpos, ↓reduceDIte]
    ring
  · have hi0 : i.val = 0 := by omega
    have hdn0 : cp.downProb n i.val = 0 := by unfold downProb; simp [hi0]
    simp only [hlt, hpos, ↓reduceDIte, hdn0]
    ring
  · have hi2n : i.val = 2 * n := by omega
    have hup0 : cp.upProb n i.val = 0 := by
      unfold upProb
      have hnot : ¬ (2 * n < n) := by omega
      simp [hi2n, hnot]
    simp only [hlt, hpos, ↓reduceDIte, hup0]
    ring
  · have hi0 : i.val = 0 := by omega
    have hi2n : i.val = 2 * n := by omega
    have hdn0 : cp.downProb n i.val = 0 := by unfold downProb; simp [hi0]
    have hup0 : cp.upProb n i.val = 0 := by
      unfold upProb
      have hnot : ¬ (2 * n < n) := by omega
      simp [hi2n, hnot]
    simp only [hlt, hpos, ↓reduceDIte, hdn0, hup0]
    ring

lemma plusKernel_stoch (cp : CounterParam c) (n : ℕ) (i : Fin (2 * n + 1)) :
    ∑ j : Fin (2 * n + 1), cp.plusKernel n i j = 1 := by
  have h := cp.sub_plusKernel_apply n (fun _ => 1) i
  simp only [mul_one, sub_self, mul_zero, dite_eq_ite, ite_self, add_zero] at h
  linarith

/-- Unnormalized frozen-`+` invariant weights: `w(k) = Λ_-^k` (`k ≤ n`),
`w(k) = Λ_-^n Λ_+^{k - n}` (`k ≥ n`). -/
noncomputable def frozenWeight (cp : CounterParam c) (n k : ℕ) : ℝ :=
  if k ≤ n then cp.LambdaMinus ^ k else cp.LambdaMinus ^ n * cp.LambdaPlus ^ (k - n)

lemma frozenWeight_pos (cp : CounterParam c) (n k : ℕ) : 0 < cp.frozenWeight n k := by
  unfold frozenWeight
  split_ifs
  · exact pow_pos cp.LambdaMinus_pos k
  · exact mul_pos (pow_pos cp.LambdaMinus_pos n) (pow_pos cp.LambdaPlus_pos (k - n))

/-- Exact detailed balance for `frozenWeight`: `w(k) upProb(k) = w(k + 1) downProb(k + 1)`. -/
lemma frozenWeight_detailed_balance (cp : CounterParam c) {n k : ℕ} (hk : k < 2 * n) :
    cp.frozenWeight n k * cp.upProb n k =
      cp.frozenWeight n (k + 1) * cp.downProb n (k + 1) := by
  unfold frozenWeight upProb downProb
  by_cases h1 : k < n
  · have hle1 : k ≤ n := h1.le
    have hle2 : k + 1 ≤ n := h1
    have hne : k + 1 ≠ 0 := by omega
    simp only [hle1, hle2, h1, hne, ↓reduceIte, pow_succ]
    unfold LambdaMinus Channel.R
    field_simp [c.q_pos.ne'] <;> ring
  · have hge : n ≤ k := not_lt.mp h1
    have hnot2 : ¬ (k + 1 ≤ n) := by omega
    have hne : k + 1 ≠ 0 := by omega
    have hsub : k + 1 - n = (k - n) + 1 := by omega
    by_cases heq : k = n
    · subst heq
      simp only [le_refl, h1, hk, hnot2, hne, hsub, Nat.sub_self, zero_add, pow_one, ↓reduceIte]
      unfold LambdaPlus Channel.R
      have hq : c.q ≠ 0 := c.q_pos.ne'
      have hlam : cp.lam ≠ 0 := cp.lam_pos.ne'
      field_simp <;> ring
    · have hnot1 : ¬ (k ≤ n) := by omega
      simp only [hnot1, h1, hk, hnot2, hne, hsub, pow_succ, ↓reduceIte]
      unfold LambdaPlus Channel.R
      field_simp [c.q_pos.ne', cp.lam_pos.ne'] <;> ring

/-- Geometric growth lower bound `w(j + 1) ≥ Λ_- w(j)` for all `j < 2n`. -/
lemma frozenWeight_step_ge (cp : CounterParam c) (n j : ℕ) :
    cp.LambdaMinus * cp.frozenWeight n j ≤ cp.frozenWeight n (j + 1) := by
  unfold frozenWeight
  by_cases h1 : j < n
  · have hle1 : j ≤ n := h1.le
    have hle2 : j + 1 ≤ n := h1
    simp only [hle1, hle2, ↓reduceIte, pow_succ]
    linarith
  · have hnot2 : ¬ (j + 1 ≤ n) := by omega
    have hsub : j + 1 - n = (j - n) + 1 := by omega
    by_cases heq : j = n
    · subst heq
      simp only [le_refl, hnot2, hsub, Nat.sub_self, zero_add, pow_one, ↓reduceIte]
      have hle := cp.LambdaMinus_le_LambdaPlus
      have hpos := pow_pos cp.LambdaMinus_pos j
      nlinarith
    · have hnot1 : ¬ (j ≤ n) := by omega
      simp only [hnot1, hnot2, hsub, pow_succ, ↓reduceIte]
      have hle := cp.LambdaMinus_le_LambdaPlus
      have hpos := mul_pos (pow_pos cp.LambdaMinus_pos n) (pow_pos cp.LambdaPlus_pos (j - n))
      nlinarith

lemma frozenWeight_ratio_le (cp : CounterParam c) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    cp.frozenWeight n j * cp.LambdaMinus ^ (k - j) ≤ cp.frozenWeight n k := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj
    simp
  | succ k ih =>
    by_cases h : j = k + 1
    · subst h
      simp
    · have hjk' : j ≤ k := by omega
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ]
      calc cp.frozenWeight n j * (cp.LambdaMinus ^ (k - j) * cp.LambdaMinus)
          = cp.LambdaMinus * (cp.frozenWeight n j * cp.LambdaMinus ^ (k - j)) := by ring
        _ ≤ cp.LambdaMinus * cp.frozenWeight n k :=
            mul_le_mul_of_nonneg_left (ih hjk') cp.LambdaMinus_pos.le
        _ ≤ cp.frozenWeight n (k + 1) := cp.frozenWeight_step_ge n k

/-- Normalization constant `Z = ∑_{k=0}^{2n} w(k)`. -/
noncomputable def frozenNorm (cp : CounterParam c) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 * n + 1), cp.frozenWeight n k

lemma frozenNorm_pos (cp : CounterParam c) (n : ℕ) : 0 < cp.frozenNorm n := by
  unfold frozenNorm
  have hmem : 2 * n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have hle : cp.frozenWeight n (2 * n) ≤ ∑ k ∈ Finset.range (2 * n + 1), cp.frozenWeight n k :=
    Finset.single_le_sum (fun k _ => (cp.frozenWeight_pos n k).le) hmem
  exact lt_of_lt_of_le (cp.frozenWeight_pos n (2 * n)) hle

/-- Frozen-`+` sign-rule error `e₀ = (∑_{k=0}^{2n} w(k) h_+(k)) / Z`. -/
noncomputable def frozenError (cp : CounterParam c) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (2 * n + 1), cp.frozenWeight n k * signLoss n k) / cp.frozenNorm n

lemma frozenError_nonneg (cp : CounterParam c) (n : ℕ) : 0 ≤ cp.frozenError n := by
  unfold frozenError
  exact div_nonneg
    (Finset.sum_nonneg fun k _ => mul_nonneg (cp.frozenWeight_pos n k).le (signLoss_nonneg n k))
    (cp.frozenNorm_pos n).le

lemma frozenError_num_le (cp : CounterParam c) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), cp.frozenWeight n k * signLoss n k ≤
      (1 / 2 + 1 / (cp.LambdaMinus - 1)) * cp.LambdaMinus ^ n := by
  have hsplit : ∑ k ∈ Finset.range (2 * n + 1), cp.frozenWeight n k * signLoss n k =
      (∑ k ∈ Finset.range n, cp.LambdaMinus ^ k) + (1 / 2) * cp.LambdaMinus ^ n := by
    have hzero : ∀ k ∈ Finset.range (2 * n + 1), n < k → cp.frozenWeight n k * signLoss n k = 0 := by
      intro k _ hk
      unfold signLoss
      have h1 : ¬ (k < n) := by omega
      have h2 : ¬ (k = n) := by omega
      simp [h1, h2]
    have htrunc : ∑ k ∈ Finset.range (2 * n + 1), cp.frozenWeight n k * signLoss n k =
        ∑ k ∈ Finset.range (n + 1), cp.frozenWeight n k * signLoss n k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hnot
      exact hzero k hk (by simp only [Finset.mem_range] at hk hnot; omega)
    rw [htrunc, Finset.sum_range_succ]
    have hn_term : cp.frozenWeight n n * signLoss n n = (1 / 2) * cp.LambdaMinus ^ n := by
      unfold frozenWeight signLoss
      simp
      ring
    rw [hn_term]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hlt : k < n := Finset.mem_range.mp hk
    unfold frozenWeight signLoss
    simp [hlt, hlt.le]
  rw [hsplit]
  have hne : cp.LambdaMinus ≠ 1 := ne_of_gt cp.one_lt_LambdaMinus
  have hsub_pos : 0 < cp.LambdaMinus - 1 := sub_pos.mpr cp.one_lt_LambdaMinus
  rw [geom_sum_eq hne]
  have hle : (cp.LambdaMinus ^ n - 1) / (cp.LambdaMinus - 1) ≤
      cp.LambdaMinus ^ n / (cp.LambdaMinus - 1) :=
    div_le_div_of_nonneg_right (by linarith) hsub_pos.le
  have hring : (1 / 2 + 1 / (cp.LambdaMinus - 1)) * cp.LambdaMinus ^ n =
      cp.LambdaMinus ^ n / (cp.LambdaMinus - 1) + 1 / 2 * cp.LambdaMinus ^ n := by ring
  linarith

/-- **Frozen sign-error bound** (Sections 3 & 5, lines 274 & 431):
`e₀ ≤ (1/2 + 1 / (Λ_- - 1)) / Λ_+^n`. -/
theorem frozen_error_bound (cp : CounterParam c) {n : ℕ} (hn : 1 ≤ n) :
    cp.frozenError n ≤ (1 / 2 + 1 / (cp.LambdaMinus - 1)) / cp.LambdaPlus ^ n := by
  unfold frozenError
  have hnum := cp.frozenError_num_le n
  have hnorm_ge : cp.LambdaMinus ^ n * cp.LambdaPlus ^ n ≤ cp.frozenNorm n := by
    unfold frozenNorm
    have hmem : 2 * n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (fun k _ => (cp.frozenWeight_pos n k).le) hmem
    have hval : cp.frozenWeight n (2 * n) = cp.LambdaMinus ^ n * cp.LambdaPlus ^ n := by
      unfold frozenWeight
      have hnot : ¬ (2 * n ≤ n) := by omega
      have hsub : 2 * n - n = n := by omega
      simp [hnot, hsub]
    rwa [hval] at hle
  have hpos_den : 0 < cp.LambdaMinus ^ n * cp.LambdaPlus ^ n :=
    mul_pos (pow_pos cp.LambdaMinus_pos n) (pow_pos cp.LambdaPlus_pos n)
  calc (∑ k ∈ Finset.range (2 * n + 1), cp.frozenWeight n k * signLoss n k) / cp.frozenNorm n
      ≤ ((1 / 2 + 1 / (cp.LambdaMinus - 1)) * cp.LambdaMinus ^ n) /
          (cp.LambdaMinus ^ n * cp.LambdaPlus ^ n) := by
        have h1 := div_le_div_of_nonneg_right hnum (cp.frozenNorm_pos n).le
        have hnn : 0 ≤ (1 / 2 + 1 / (cp.LambdaMinus - 1)) * cp.LambdaMinus ^ n := by
          have : 0 < cp.LambdaMinus - 1 := sub_pos.mpr cp.one_lt_LambdaMinus
          have : 0 < cp.LambdaMinus ^ n := pow_pos cp.LambdaMinus_pos n
          positivity
        exact le_trans h1 (div_le_div_of_nonneg_left hnn hpos_den hnorm_ge)
    _ = (1 / 2 + 1 / (cp.LambdaMinus - 1)) / cp.LambdaPlus ^ n := by
        have hLm : cp.LambdaMinus ^ n ≠ 0 := (pow_pos cp.LambdaMinus_pos n).ne'
        have hLp : cp.LambdaPlus ^ n ≠ 0 := (pow_pos cp.LambdaPlus_pos n).ne'
        field_simp <;> ring

/-- Step difference `d_k = (∑_{j=0}^k w(j) (h_+(j) - e₀)) / (w(k) upProb(k))` for the
exact algebraic Poisson solution. -/
noncomputable def poissonDiff (cp : CounterParam c) (n k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j * (signLoss n j - cp.frozenError n)) /
    (cp.frozenWeight n k * cp.upProb n k)

/-- Explicit algebraic Poisson solution `G_+(y) = ∑_{k=y}^{2n-1} d_k` on `Fin (2n + 1)`. -/
noncomputable def poissonSolution (cp : CounterParam c) (n : ℕ) (y : Fin (2 * n + 1)) : ℝ :=
  ∑ k ∈ Finset.Ico y.val (2 * n), cp.poissonDiff n k

lemma poissonSolution_top (cp : CounterParam c) (n : ℕ) :
    cp.poissonSolution n ⟨2 * n, by omega⟩ = 0 := by
  unfold poissonSolution
  simp

lemma poissonSolution_step (cp : CounterParam c) {n : ℕ} (y : Fin (2 * n + 1))
    (hy : y.val < 2 * n) :
    cp.poissonSolution n y - cp.poissonSolution n ⟨y.val + 1, by omega⟩ =
      cp.poissonDiff n y.val := by
  unfold poissonSolution
  dsimp only
  have h1 : Finset.Ico y.val (2 * n) = insert y.val (Finset.Ico (y.val + 1) (2 * n)) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot : y.val ∉ Finset.Ico (y.val + 1) (2 * n) := by
    simp only [Finset.mem_Ico]
    omega
  rw [h1, Finset.sum_insert hnot]
  ring

/-- **Exact Poisson equation** `(I - P_+) G_+ = h_+ - e₀` at every state `y ∈ {-n, …, n}`
(Sections 3 & 5 and `checks/check_counter.py`). -/
theorem poisson_equation (cp : CounterParam c) (n : ℕ) (y : Fin (2 * n + 1)) :
    cp.poissonSolution n y - ∑ j : Fin (2 * n + 1), cp.plusKernel n y j * cp.poissonSolution n j =
      signLoss n y.val - cp.frozenError n := by
  rw [cp.sub_plusKernel_apply n (cp.poissonSolution n) y]
  have hcenter : ∑ j ∈ Finset.range (2 * n + 1),
      cp.frozenWeight n j * (signLoss n j - cp.frozenError n) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    unfold frozenError
    change (∑ x ∈ Finset.range (2 * n + 1), cp.frozenWeight n x * signLoss n x) -
      cp.frozenNorm n * ((∑ x ∈ Finset.range (2 * n + 1), cp.frozenWeight n x * signLoss n x) /
        cp.frozenNorm n) = 0
    rw [mul_div_cancel₀ _ (cp.frozenNorm_pos n).ne', sub_self]
  have hw_pos : 0 < cp.frozenWeight n y.val := cp.frozenWeight_pos n y.val
  by_cases hlt : y.val < 2 * n <;> by_cases hpos : 0 < y.val
  · simp only [hlt, hpos, ↓reduceDIte]
    have hd1 : cp.poissonSolution n y - cp.poissonSolution n ⟨y.val + 1, by omega⟩ =
        cp.poissonDiff n y.val := cp.poissonSolution_step y hlt
    have hd2 : cp.poissonSolution n y - cp.poissonSolution n ⟨y.val - 1, by omega⟩ =
        -cp.poissonDiff n (y.val - 1) := by
      have hstep := cp.poissonSolution_step (n := n) ⟨y.val - 1, by omega⟩ (by dsimp only; omega)
      have heq : (⟨y.val - 1 + 1, by omega⟩ : Fin (2 * n + 1)) = y := by
        apply Fin.ext
        dsimp only
        omega
      rw [heq] at hstep
      linarith
    rw [hd1, hd2]
    have hdb := cp.frozenWeight_detailed_balance (n := n) (k := y.val - 1) (by omega)
    have hsub1 : y.val - 1 + 1 = y.val := by omega
    rw [hsub1] at hdb
    have hup_ne1 : cp.frozenWeight n y.val * cp.upProb n y.val ≠ 0 :=
      (mul_pos hw_pos (cp.upProb_pos hlt)).ne'
    have hup_ne2 : cp.frozenWeight n (y.val - 1) * cp.upProb n (y.val - 1) ≠ 0 :=
      (mul_pos (cp.frozenWeight_pos n (y.val - 1)) (cp.upProb_pos (by omega))).ne'
    have hmul : cp.frozenWeight n y.val *
        (cp.upProb n y.val * cp.poissonDiff n y.val +
         cp.downProb n y.val * (-cp.poissonDiff n (y.val - 1))) =
        cp.frozenWeight n y.val * (signLoss n y.val - cp.frozenError n) := by
      unfold poissonDiff
      have hA : cp.frozenWeight n y.val * (cp.upProb n y.val *
          ((∑ j ∈ Finset.range (y.val + 1), cp.frozenWeight n j * (signLoss n j - cp.frozenError n)) /
            (cp.frozenWeight n y.val * cp.upProb n y.val))) =
          ∑ j ∈ Finset.range (y.val + 1), cp.frozenWeight n j * (signLoss n j - cp.frozenError n) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hup_ne1]
      have hB : cp.frozenWeight n y.val * (cp.downProb n y.val *
          ((∑ j ∈ Finset.range (y.val - 1 + 1),
              cp.frozenWeight n j * (signLoss n j - cp.frozenError n)) /
            (cp.frozenWeight n (y.val - 1) * cp.upProb n (y.val - 1)))) =
          ∑ j ∈ Finset.range y.val, cp.frozenWeight n j * (signLoss n j - cp.frozenError n) := by
        rw [← mul_assoc, ← hdb, hsub1, mul_div_cancel₀ _ hup_ne2]
      have hlin : cp.frozenWeight n y.val *
          (cp.upProb n y.val * ((∑ j ∈ Finset.range (y.val + 1),
              cp.frozenWeight n j * (signLoss n j - cp.frozenError n)) /
            (cp.frozenWeight n y.val * cp.upProb n y.val)) +
           cp.downProb n y.val * (-((∑ j ∈ Finset.range (y.val - 1 + 1),
              cp.frozenWeight n j * (signLoss n j - cp.frozenError n)) /
            (cp.frozenWeight n (y.val - 1) * cp.upProb n (y.val - 1))))) =
          cp.frozenWeight n y.val * (cp.upProb n y.val *
            ((∑ j ∈ Finset.range (y.val + 1),
                cp.frozenWeight n j * (signLoss n j - cp.frozenError n)) /
              (cp.frozenWeight n y.val * cp.upProb n y.val))) -
          cp.frozenWeight n y.val * (cp.downProb n y.val *
            ((∑ j ∈ Finset.range (y.val - 1 + 1),
                cp.frozenWeight n j * (signLoss n j - cp.frozenError n)) /
              (cp.frozenWeight n (y.val - 1) * cp.upProb n (y.val - 1)))) := by ring
      rw [hlin, hA, hB, Finset.sum_range_succ]
      ring
    exact mul_left_cancel₀ hw_pos.ne' hmul
  · simp only [hlt, hpos, ↓reduceDIte, add_zero]
    have hy0 : y.val = 0 := by omega
    rw [cp.poissonSolution_step y hlt]
    unfold poissonDiff
    rw [hy0]
    simp only [zero_add, Finset.sum_range_one]
    have hup_pos : 0 < cp.upProb n 0 := cp.upProb_pos (by omega)
    have hw0_pos : 0 < cp.frozenWeight n 0 := cp.frozenWeight_pos n 0
    field_simp [hup_pos.ne', hw0_pos.ne'] <;> ring
  · simp only [hlt, hpos, ↓reduceDIte, zero_add]
    have hy2n : y.val = 2 * n := by omega
    have hd2 : cp.poissonSolution n y - cp.poissonSolution n ⟨y.val - 1, by omega⟩ =
        -cp.poissonDiff n (y.val - 1) := by
      have hstep := cp.poissonSolution_step (n := n) ⟨y.val - 1, by omega⟩ (by dsimp only; omega)
      have heq : (⟨y.val - 1 + 1, by omega⟩ : Fin (2 * n + 1)) = y := by
        apply Fin.ext
        dsimp only
        omega
      rw [heq] at hstep
      linarith
    rw [hd2]
    have hdb := cp.frozenWeight_detailed_balance (n := n) (k := 2 * n - 1) (by omega)
    have hsub1 : 2 * n - 1 + 1 = 2 * n := by omega
    rw [hsub1] at hdb
    have hup_ne : cp.frozenWeight n (2 * n - 1) * cp.upProb n (2 * n - 1) ≠ 0 :=
      (mul_pos (cp.frozenWeight_pos n (2 * n - 1)) (cp.upProb_pos (by omega))).ne'
    have hmul : cp.frozenWeight n (2 * n) * (cp.downProb n (2 * n) * (-cp.poissonDiff n (2 * n - 1))) =
        cp.frozenWeight n (2 * n) * (signLoss n (2 * n) - cp.frozenError n) := by
      unfold poissonDiff
      rw [hsub1]
      have h1 : cp.frozenWeight n (2 * n) * (cp.downProb n (2 * n) *
          (-((∑ j ∈ Finset.range (2 * n), cp.frozenWeight n j * (signLoss n j - cp.frozenError n)) /
            (cp.frozenWeight n (2 * n - 1) * cp.upProb n (2 * n - 1))))) =
          -(cp.frozenWeight n (2 * n) * cp.downProb n (2 * n) *
            ((∑ j ∈ Finset.range (2 * n), cp.frozenWeight n j * (signLoss n j - cp.frozenError n)) /
              (cp.frozenWeight n (2 * n - 1) * cp.upProb n (2 * n - 1)))) := by ring
      rw [h1, ← hdb, mul_div_cancel₀ _ hup_ne]
      rw [Finset.sum_range_succ] at hcenter
      linarith
    rw [hy2n] at hw_pos ⊢
    exact mul_left_cancel₀ hw_pos.ne' hmul
  · have hn0 : n = 0 := by omega
    have hy0 : y.val = 0 := by omega
    simp only [hlt, hpos, ↓reduceDIte, add_zero]
    rw [hn0] at hcenter
    simp only [mul_zero, zero_add, Finset.sum_range_one] at hcenter
    rw [hy0]
    have hw0 : cp.frozenWeight n 0 ≠ 0 := (cp.frozenWeight_pos n 0).ne'
    rw [hn0] at hw0 ⊢
    exact (mul_eq_zero.mp hcenter).resolve_left hw0 |>.symm

/-- Weight-prefix ratio bound `(∑_{j=0}^k w(j)) / (w(k) upProb(k)) ≤ 1 / g` for all `k < 2n`. -/
lemma frozenWeight_prefix_ratio_le (cp : CounterParam c) {n k : ℕ} (hk : k < 2 * n) :
    (∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j) /
      (cp.frozenWeight n k * cp.upProb n k) ≤ 1 / cp.g := by
  have hw_pos := cp.frozenWeight_pos n k
  have hup_pos := cp.upProb_pos hk
  have hLm_gt := cp.one_lt_LambdaMinus
  have hLm_pos := cp.LambdaMinus_pos
  have hinv_lt : cp.LambdaMinus⁻¹ < 1 := inv_lt_one_of_one_lt₀ hLm_gt
  have hinv_ne : cp.LambdaMinus⁻¹ ≠ 1 := ne_of_lt hinv_lt
  -- Sum `w(j) / w(k) ≤ ∑_{m=0}^k Λ_-^{-m} ≤ 1 / (1 - Λ_-^{-1}) = λ p / g`.
  have hsum_le : ∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j ≤
      cp.frozenWeight n k * (cp.lam * c.p / cp.g) := by
    have h1 : ∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j ≤
        cp.frozenWeight n k * ∑ j ∈ Finset.range (k + 1), (cp.LambdaMinus⁻¹) ^ (k - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hr := cp.frozenWeight_ratio_le n hjk
      have hpow_pos : 0 < cp.LambdaMinus ^ (k - j) := pow_pos hLm_pos (k - j)
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
      exact hr
    have hrev : ∑ j ∈ Finset.range (k + 1), (cp.LambdaMinus⁻¹) ^ (k - j) =
        ∑ m ∈ Finset.range (k + 1), (cp.LambdaMinus⁻¹) ^ m := by
      refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
      · intro j hj
        have : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq
        have h1' : j1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
        have h2' : j2 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
        omega
      · intro m hm
        have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rfl
    rw [hrev, geom_sum_eq hinv_ne] at h1
    have hgeom_le : ((cp.LambdaMinus⁻¹) ^ (k + 1) - 1) / (cp.LambdaMinus⁻¹ - 1) ≤
        cp.lam * c.p / cp.g := by
      have hden_pos : 0 < 1 - cp.LambdaMinus⁻¹ := sub_pos.mpr hinv_lt
      have hrew : ((cp.LambdaMinus⁻¹) ^ (k + 1) - 1) / (cp.LambdaMinus⁻¹ - 1) =
          (1 - (cp.LambdaMinus⁻¹) ^ (k + 1)) / (1 - cp.LambdaMinus⁻¹) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [hrew]
      have hnum_le : 1 - (cp.LambdaMinus⁻¹) ^ (k + 1) ≤ 1 := by
        have : 0 ≤ (cp.LambdaMinus⁻¹) ^ (k + 1) := pow_nonneg (inv_nonneg.mpr hLm_pos.le) _
        linarith
      have hstep := div_le_div_of_nonneg_right hnum_le hden_pos.le
      have hident : 1 / (1 - cp.LambdaMinus⁻¹) = cp.lam * c.p / cp.g := by
        rw [div_eq_div_iff hden_pos.ne' cp.g_pos.ne', one_mul]
        unfold LambdaMinus Channel.R g
        have hp : c.p ≠ 0 := c.p_pos.ne'
        have hq : c.q ≠ 0 := c.q_pos.ne'
        have hlam : cp.lam ≠ 0 := cp.lam_pos.ne'
        field_simp <;> ring
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hgeom_le hw_pos.le)
  have hup_ge : cp.lam * c.p ≤ cp.upProb n k := by
    unfold upProb
    split_ifs with h1
    · exact le_rfl
    · nlinarith [cp.hlam_le, c.p_pos]
  rw [div_le_div_iff₀ (mul_pos hw_pos hup_pos) cp.g_pos]
  have h1 : (∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j) * cp.g ≤
      cp.frozenWeight n k * (cp.lam * c.p) := by
    have hmul := mul_le_mul_of_nonneg_right hsum_le cp.g_pos.le
    have hcancel : cp.frozenWeight n k * (cp.lam * c.p / cp.g) * cp.g =
        cp.frozenWeight n k * (cp.lam * c.p) := by
      field_simp [cp.g_pos.ne'] <;> ring
    linarith
  have h2 : cp.frozenWeight n k * (cp.lam * c.p) ≤ cp.frozenWeight n k * cp.upProb n k :=
    mul_le_mul_of_nonneg_left hup_ge hw_pos.le
  linarith

/-- **Uniform Poisson bounds** (eq. (2) / `eq:poisson-bounds` and Section 5 line 453):
`-2 n e₀ / g ≤ G_+(y) ≤ n / g + C_λ` for every state `y ∈ {-n, …, n}`. -/
theorem poisson_bounds (cp : CounterParam c) (n : ℕ) (y : Fin (2 * n + 1)) :
    -(2 * (n : ℝ) * cp.frozenError n / cp.g) ≤ cp.poissonSolution n y ∧
      cp.poissonSolution n y ≤ (n : ℝ) / cp.g + cp.CLam := by
  have hg := cp.g_pos
  have he0 := cp.frozenError_nonneg n
  -- Step 1: Lower bound `-e₀ / g ≤ d_k` for every `k < 2n`.
  have hdiff_lo : ∀ k < 2 * n, -(cp.frozenError n / cp.g) ≤ cp.poissonDiff n k := by
    intro k hk
    unfold poissonDiff
    have hden_pos := mul_pos (cp.frozenWeight_pos n k) (cp.upProb_pos hk)
    have hnum_ge : -(cp.frozenError n * ∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j) ≤
        ∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j * (signLoss n j - cp.frozenError n) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro j _
      have hwj := (cp.frozenWeight_pos n j).le
      have hsl := signLoss_nonneg n j
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum_ge hden_pos.le
    have hrat := cp.frozenWeight_prefix_ratio_le hk
    have hmul := mul_le_mul_of_nonneg_left hrat he0
    have hrew1 : -(cp.frozenError n * ∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j) /
        (cp.frozenWeight n k * cp.upProb n k) =
        -(cp.frozenError n * ((∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j) /
          (cp.frozenWeight n k * cp.upProb n k))) := by ring
    have hrew2 : cp.frozenError n * (1 / cp.g) = cp.frozenError n / cp.g := by ring
    linarith
  -- Step 2: Upper bound on negative half (`k < n`): `d_k ≤ 1 / g`.
  have hdiff_hi_neg : ∀ k < n, cp.poissonDiff n k ≤ 1 / cp.g := by
    intro k hk
    unfold poissonDiff
    have hden_pos := mul_pos (cp.frozenWeight_pos n k) (cp.upProb_pos (n := n) (k := k) (by omega))
    have hnum_le : ∑ j ∈ Finset.range (k + 1),
          cp.frozenWeight n j * (signLoss n j - cp.frozenError n) ≤
        ∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j := by
      apply Finset.sum_le_sum
      intro j _
      have hwj := (cp.frozenWeight_pos n j).le
      have hsl := signLoss_le_one n j
      nlinarith
    exact le_trans (div_le_div_of_nonneg_right hnum_le hden_pos.le)
      (cp.frozenWeight_prefix_ratio_le (by omega))
  -- Step 3: Upper bound on nonnegative half (`n ≤ k < 2n`): `d_k ≤ C_0 / p * Λ_+^{-(k - n)}`.
  have hdiff_hi_pos : ∀ k : ℕ, n ≤ k → k < 2 * n →
      cp.poissonDiff n k ≤
        ((1 / 2 + 1 / (cp.LambdaMinus - 1)) / c.p) * (cp.LambdaPlus⁻¹) ^ (k - n) := by
    intro k hnk hk2n
    unfold poissonDiff
    have hnum_le : ∑ j ∈ Finset.range (k + 1),
          cp.frozenWeight n j * (signLoss n j - cp.frozenError n) ≤
        (1 / 2 + 1 / (cp.LambdaMinus - 1)) * cp.LambdaMinus ^ n := by
      have h1 : ∑ j ∈ Finset.range (k + 1),
            cp.frozenWeight n j * (signLoss n j - cp.frozenError n) ≤
          ∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j * signLoss n j := by
        apply Finset.sum_le_sum
        intro j _
        have hwj := (cp.frozenWeight_pos n j).le
        nlinarith
      have h2 : ∑ j ∈ Finset.range (k + 1), cp.frozenWeight n j * signLoss n j ≤
          ∑ j ∈ Finset.range (2 * n + 1), cp.frozenWeight n j * signLoss n j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun j _ _ => mul_nonneg (cp.frozenWeight_pos n j).le (signLoss_nonneg n j))
      exact le_trans (le_trans h1 h2) (cp.frozenError_num_le n)
    have hden_eq : cp.frozenWeight n k * cp.upProb n k =
        cp.LambdaMinus ^ n * cp.LambdaPlus ^ (k - n) * c.p := by
      unfold frozenWeight upProb
      have hnot : ¬ (k < n) := not_lt.mpr hnk
      by_cases heq : k = n
      · subst heq
        simp [hk2n]
      · have hnotle : ¬ (k ≤ n) := by omega
        simp [hnot, hnotle, hk2n]
    have hden_pos : 0 < cp.frozenWeight n k * cp.upProb n k :=
      mul_pos (cp.frozenWeight_pos n k) (cp.upProb_pos hk2n)
    have hdiv := div_le_div_of_nonneg_right hnum_le hden_pos.le
    rw [hden_eq] at hdiv ⊢
    refine le_trans hdiv (le_of_eq ?_)
    have hLm : cp.LambdaMinus ^ n ≠ 0 := (pow_pos cp.LambdaMinus_pos n).ne'
    have hLp : cp.LambdaPlus ^ (k - n) ≠ 0 := (pow_pos cp.LambdaPlus_pos (k - n)).ne'
    rw [inv_pow]
    field_simp [hLm, hLp, c.p_pos.ne'] <;> ring
  -- Step 4: Algebraic comparison of the positive-arm sum against `C_λ`.
  have hCalg_le_CLam :
      ((1 / 2 + 1 / (cp.LambdaMinus - 1)) / c.p) * (1 / (1 - cp.LambdaPlus⁻¹)) ≤ cp.CLam := by
    have hlam_pos := cp.lam_pos
    have hp_pos := c.p_pos
    have hq_pos := c.q_pos
    have h1 : 1 / (cp.LambdaMinus - 1) = c.q / cp.g := by
      unfold LambdaMinus Channel.R g
      field_simp [c.q_pos.ne', cp.g_pos.ne'] <;> ring
    have h2 : c.p * (1 - cp.LambdaPlus⁻¹) = c.p - cp.lam * c.q := by
      unfold LambdaPlus Channel.R
      field_simp [c.p_pos.ne', c.q_pos.ne', cp.lam_pos.ne'] <;> ring
    have h3 : cp.g ≤ c.p - cp.lam * c.q := by
      unfold g
      have hpq : c.p + c.q = 1 := c.p_add_q
      have : (c.p - cp.lam * c.q) - (cp.lam * c.p - c.q) = (1 - cp.lam) * (c.p + c.q) := by ring
      rw [hpq, mul_one] at this
      linarith [cp.hlam_le]
    have hden_pos : 0 < c.p - cp.lam * c.q := lt_of_lt_of_le cp.g_pos h3
    have hL_eq : ((1 / 2 + 1 / (cp.LambdaMinus - 1)) / c.p) * (1 / (1 - cp.LambdaPlus⁻¹)) =
        (cp.lam * c.p + c.q) / (2 * cp.g * (c.p - cp.lam * c.q)) := by
      rw [h1]
      have hinv_ne : 1 - cp.LambdaPlus⁻¹ ≠ 0 :=
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ cp.one_lt_LambdaPlus)).ne'
      have hprod : c.p * (1 - cp.LambdaPlus⁻¹) = c.p - cp.lam * c.q := h2
      have hlhs : ((1 / 2 + c.q / cp.g) / c.p) * (1 / (1 - cp.LambdaPlus⁻¹)) =
          (1 / 2 + c.q / cp.g) / (c.p * (1 - cp.LambdaPlus⁻¹)) := by
        field_simp [c.p_pos.ne', hinv_ne] <;> ring
      rw [hlhs, hprod]
      have hg_ne : cp.g ≠ 0 := cp.g_pos.ne'
      have hden_ne : c.p - cp.lam * c.q ≠ 0 := hden_pos.ne'
      field_simp
      unfold g
      ring
    rw [hL_eq]
    have hstep1 : (cp.lam * c.p + c.q) / (2 * cp.g * (c.p - cp.lam * c.q)) ≤
        (cp.lam * c.p + c.q) / (2 * cp.g ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : 2 * cp.g ^ 2 = 2 * cp.g * cp.g := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hstep2 : (cp.lam * c.p + c.q) / (2 * cp.g ^ 2) ≤ cp.CLam := by
      unfold CLam
      have hsq_pos : 0 < (Real.sqrt (cp.lam * c.p) - Real.sqrt c.q) ^ 2 :=
        sq_pos_of_pos cp.sqrt_sub_pos
      have hdiff_sq : (Real.sqrt (cp.lam * c.p) - Real.sqrt c.q) *
          (Real.sqrt (cp.lam * c.p) + Real.sqrt c.q) = cp.g := by
        unfold g
        have h1' : Real.sqrt (cp.lam * c.p) ^ 2 = cp.lam * c.p :=
          Real.sq_sqrt (mul_nonneg cp.lam_pos.le c.p_pos.le)
        have h2' : Real.sqrt c.q ^ 2 = c.q := Real.sq_sqrt c.q_pos.le
        nlinarith
      have hsum_sq : (Real.sqrt (cp.lam * c.p) + Real.sqrt c.q) ^ 2 =
          cp.lam * c.p + c.q + 2 * (Real.sqrt (cp.lam * c.p) * Real.sqrt c.q) := by
        have h1' : Real.sqrt (cp.lam * c.p) ^ 2 = cp.lam * c.p :=
          Real.sq_sqrt (mul_nonneg cp.lam_pos.le c.p_pos.le)
        have h2' : Real.sqrt c.q ^ 2 = c.q := Real.sq_sqrt c.q_pos.le
        nlinarith
      have hCLam_eq : 1 / (Real.sqrt (cp.lam * c.p) - Real.sqrt c.q) ^ 2 =
          (Real.sqrt (cp.lam * c.p) + Real.sqrt c.q) ^ 2 / cp.g ^ 2 := by
        rw [div_eq_div_iff hsq_pos.ne' (pow_ne_zero 2 cp.g_pos.ne'), one_mul, ← hdiff_sq]
        ring
      rw [hCLam_eq, hsum_sq]
      have hnn : 0 ≤ Real.sqrt (cp.lam * c.p) * Real.sqrt c.q :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlpq : 0 ≤ cp.lam * c.p + c.q := by positivity
      nlinarith [sq_pos_of_pos cp.g_pos]
    exact le_trans hstep1 hstep2
  -- Combine Steps 1–4.
  constructor
  · unfold poissonSolution
    have hcard : ((Finset.Ico y.val (2 * n)).card : ℝ) ≤ 2 * (n : ℝ) := by
      have hc : (Finset.Ico y.val (2 * n)).card ≤ 2 * n := by
        rw [Nat.card_Ico]
        omega
      exact_mod_cast hc
    calc -(2 * (n : ℝ) * cp.frozenError n / cp.g)
        = (2 * (n : ℝ)) * (-(cp.frozenError n / cp.g)) := by ring
      _ ≤ ((Finset.Ico y.val (2 * n)).card : ℝ) * (-(cp.frozenError n / cp.g)) := by
          have : -(cp.frozenError n / cp.g) ≤ 0 := neg_nonpos.mpr (div_nonneg he0 hg.le)
          nlinarith
      _ = ∑ _k ∈ Finset.Ico y.val (2 * n), -(cp.frozenError n / cp.g) := by
          simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico y.val (2 * n), cp.poissonDiff n k :=
          Finset.sum_le_sum fun k hk => hdiff_lo k (Finset.mem_Ico.mp hk).2
  · unfold poissonSolution
    -- Bound each term in `Ico y (2n)` by a nonnegative majorant over `range (2n)`.
    let maj : ℕ → ℝ := fun k =>
      if k < n then 1 / cp.g
      else ((1 / 2 + 1 / (cp.LambdaMinus - 1)) / c.p) * (cp.LambdaPlus⁻¹) ^ (k - n)
    have hmaj_nn : ∀ k, 0 ≤ maj k := by
      intro k
      dsimp only [maj]
      split_ifs
      · positivity
      · have : 0 < cp.LambdaMinus - 1 := sub_pos.mpr cp.one_lt_LambdaMinus
        have : 0 < cp.LambdaPlus := cp.LambdaPlus_pos
        have : 0 < c.p := c.p_pos
        positivity
    have hterm_le : ∀ k ∈ Finset.Ico y.val (2 * n), cp.poissonDiff n k ≤ maj k := by
      intro k hk
      have hk2n := (Finset.mem_Ico.mp hk).2
      dsimp only [maj]
      split_ifs with hkn
      · exact hdiff_hi_neg k hkn
      · exact hdiff_hi_pos k (not_lt.mp hkn) hk2n
    have hsub : Finset.Ico y.val (2 * n) ⊆ Finset.range (2 * n) := by
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have h1 : ∑ k ∈ Finset.Ico y.val (2 * n), cp.poissonDiff n k ≤
        ∑ k ∈ Finset.range (2 * n), maj k :=
      le_trans (Finset.sum_le_sum hterm_le)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hmaj_nn k)
    have hsplit : ∑ k ∈ Finset.range (2 * n), maj k =
        (∑ k ∈ Finset.range n, (1 / cp.g)) +
        ∑ k ∈ Finset.Ico n (2 * n),
          ((1 / 2 + 1 / (cp.LambdaMinus - 1)) / c.p) * (cp.LambdaPlus⁻¹) ^ (k - n) := by
      have hdisj : Disjoint (Finset.range n) (Finset.Ico n (2 * n)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have := Finset.mem_range.mp hk1
        have := (Finset.mem_Ico.mp hk2).1
        omega
      have hunion : Finset.range (2 * n) = Finset.range n ∪ Finset.Ico n (2 * n) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        simp [maj, Finset.mem_range.mp hk]
      · apply Finset.sum_congr rfl
        intro k hk
        have hnot : ¬ (k < n) := by have := (Finset.mem_Ico.mp hk).1; omega
        simp [maj, hnot]
    have hpart1 : ∑ _k ∈ Finset.range n, (1 / cp.g) = (n : ℝ) / cp.g := by
      simp [nsmul_eq_mul, div_eq_mul_inv]
    have hpart2 : ∑ k ∈ Finset.Ico n (2 * n),
          ((1 / 2 + 1 / (cp.LambdaMinus - 1)) / c.p) * (cp.LambdaPlus⁻¹) ^ (k - n) ≤ cp.CLam := by
      rw [← Finset.mul_sum]
      have hshift : ∑ k ∈ Finset.Ico n (2 * n), (cp.LambdaPlus⁻¹) ^ (k - n) =
          ∑ m ∈ Finset.range n, (cp.LambdaPlus⁻¹) ^ m := by
        refine Finset.sum_bij (fun k _ => k - n) ?_ ?_ ?_ ?_
        · intro k hk
          have := Finset.mem_Ico.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro k1 hk1 k2 hk2 heq
          have := (Finset.mem_Ico.mp hk1).1
          have := (Finset.mem_Ico.mp hk2).1
          omega
        · intro m hm
          have := Finset.mem_range.mp hm
          exact ⟨n + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _
          rfl
      rw [hshift]
      have hinv_lt : cp.LambdaPlus⁻¹ < 1 := inv_lt_one_of_one_lt₀ cp.one_lt_LambdaPlus
      have hinv_ne : cp.LambdaPlus⁻¹ ≠ 1 := ne_of_lt hinv_lt
      rw [geom_sum_eq hinv_ne]
      have hden_pos : 0 < 1 - cp.LambdaPlus⁻¹ := sub_pos.mpr hinv_lt
      have hgeom_le : ((cp.LambdaPlus⁻¹) ^ n - 1) / (cp.LambdaPlus⁻¹ - 1) ≤
          1 / (1 - cp.LambdaPlus⁻¹) := by
        have hrew : ((cp.LambdaPlus⁻¹) ^ n - 1) / (cp.LambdaPlus⁻¹ - 1) =
            (1 - (cp.LambdaPlus⁻¹) ^ n) / (1 - cp.LambdaPlus⁻¹) := by
          field_simp [hden_pos.ne', (sub_ne_zero.mpr hinv_ne)] <;> ring
        rw [hrew]
        apply div_le_div_of_nonneg_right _ hden_pos.le
        have : 0 ≤ (cp.LambdaPlus⁻¹) ^ n := pow_nonneg (inv_nonneg.mpr cp.LambdaPlus_pos.le) n
        linarith
      have hpref_nn : 0 ≤ (1 / 2 + 1 / (cp.LambdaMinus - 1)) / c.p := by
        have : 0 < cp.LambdaMinus - 1 := sub_pos.mpr cp.one_lt_LambdaMinus
        have : 0 < c.p := c.p_pos
        positivity
      exact le_trans (mul_le_mul_of_nonneg_left hgeom_le hpref_nn) hCalg_le_CLam
    linarith

/-- **Exact stationary Poisson switching identity** (Sections 3 & 5, eq. line 457):
for ANY stationary conditional laws `μ_+, μ_-` of the `λ`-counter with switching rate `r`,
`r + (1 - 2r) e_s - e₀ = (r / 2) (⟨μ_+, G_- - G_+⟩ + ⟨μ_-, G_+ - G_-⟩)`. -/
theorem counter_poisson_switch_identity (cp : CounterParam c) (n : ℕ) (r : ℝ)
    (μP μM : Fin (2 * n + 1) → ℝ)
    (hμP_sum : ∑ i : Fin (2 * n + 1), μP i = 1)
    (hμM_sum : ∑ i : Fin (2 * n + 1), μM i = 1)
    (hstatP : ∀ j : Fin (2 * n + 1),
      μP j = ∑ i : Fin (2 * n + 1), ((1 - r) * μP i + r * μM i) * cp.plusKernel n i j)
    (hstatM : ∀ j : Fin (2 * n + 1),
      μM j = ∑ i : Fin (2 * n + 1), ((1 - r) * μM i + r * μP i) * cp.minusKernel n i j) :
    let eS := (1 / 2) * ((∑ i : Fin (2 * n + 1), μP i * signLoss n i.val) +
      (∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val)))
    let Gp := cp.poissonSolution n
    let Gm := fun i => cp.poissonSolution n (reflIdx n i)
    r + (1 - 2 * r) * eS - cp.frozenError n =
      (r / 2) * ((∑ i : Fin (2 * n + 1), μP i * (Gm i - Gp i)) +
        (∑ i : Fin (2 * n + 1), μM i * (Gp i - Gm i))) := by
  intro eS Gp Gm
  let νP : Fin (2 * n + 1) → ℝ := fun i => (1 - r) * μP i + r * μM i
  let νM : Fin (2 * n + 1) → ℝ := fun i => (1 - r) * μM i + r * μP i
  have hνP_sum : ∑ i : Fin (2 * n + 1), νP i = 1 := by
    dsimp only [νP]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμP_sum, hμM_sum]
    ring
  have hνM_sum : ∑ i : Fin (2 * n + 1), νM i = 1 := by
    dsimp only [νM]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμM_sum, hμP_sum]
    ring
  -- Plus-sign pairing: `⟨ν_+, h_+ - e₀⟩ = ⟨ν_+ - μ_+, G_+⟩ = r ⟨μ_- - μ_+, G_+⟩`.
  have hpairP : ∑ i : Fin (2 * n + 1), νP i * (signLoss n i.val - cp.frozenError n) =
      r * ∑ i : Fin (2 * n + 1), (μM i - μP i) * Gp i := by
    have h1 : ∑ i : Fin (2 * n + 1), νP i * (signLoss n i.val - cp.frozenError n) =
        ∑ i : Fin (2 * n + 1), νP i * (Gp i - ∑ j : Fin (2 * n + 1), cp.plusKernel n i j * Gp j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [cp.poisson_equation n i]
    rw [h1]
    have h2 : ∑ i : Fin (2 * n + 1), νP i * (Gp i - ∑ j : Fin (2 * n + 1), cp.plusKernel n i j * Gp j) =
        (∑ i : Fin (2 * n + 1), νP i * Gp i) - ∑ j : Fin (2 * n + 1), μP j * Gp j := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      calc ∑ i : Fin (2 * n + 1), νP i * ∑ j : Fin (2 * n + 1), cp.plusKernel n i j * Gp j
          = ∑ i : Fin (2 * n + 1), ∑ j : Fin (2 * n + 1), (νP i * cp.plusKernel n i j) * Gp j := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = ∑ j : Fin (2 * n + 1), ∑ i : Fin (2 * n + 1), (νP i * cp.plusKernel n i j) * Gp j :=
            Finset.sum_comm
        _ = ∑ j : Fin (2 * n + 1), (∑ i : Fin (2 * n + 1), νP i * cp.plusKernel n i j) * Gp j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.sum_mul]
        _ = ∑ j : Fin (2 * n + 1), μP j * Gp j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← hstatP j]
    rw [h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [νP]
    ring
  -- Minus-sign pairing (by reflection of `poisson_equation`):
  have hpoissM : ∀ i : Fin (2 * n + 1),
      Gm i - ∑ j : Fin (2 * n + 1), cp.minusKernel n i j * Gm j =
        (1 - signLoss n i.val) - cp.frozenError n := by
    intro i
    have h := cp.poisson_equation n (reflIdx n i)
    rw [signLoss_refl n i] at h
    rw [← h]
    dsimp only [Gm, minusKernel]
    congr 1
    refine Finset.sum_bij (fun j _ => reflIdx n j) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j1 _ j2 _ heq
      have := congrArg (reflIdx n) heq
      simpa [reflIdx_involutive] using this
    · intro j _
      exact ⟨reflIdx n j, Finset.mem_univ _, reflIdx_involutive n j⟩
    · intro j _
      rfl
  have hpairM : ∑ i : Fin (2 * n + 1), νM i * ((1 - signLoss n i.val) - cp.frozenError n) =
      r * ∑ i : Fin (2 * n + 1), (μP i - μM i) * Gm i := by
    have h1 : ∑ i : Fin (2 * n + 1), νM i * ((1 - signLoss n i.val) - cp.frozenError n) =
        ∑ i : Fin (2 * n + 1), νM i * (Gm i - ∑ j : Fin (2 * n + 1), cp.minusKernel n i j * Gm j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hpoissM i]
    rw [h1]
    have h2 : ∑ i : Fin (2 * n + 1), νM i * (Gm i - ∑ j : Fin (2 * n + 1), cp.minusKernel n i j * Gm j) =
        (∑ i : Fin (2 * n + 1), νM i * Gm i) - ∑ j : Fin (2 * n + 1), μM j * Gm j := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      calc ∑ i : Fin (2 * n + 1), νM i * ∑ j : Fin (2 * n + 1), cp.minusKernel n i j * Gm j
          = ∑ i : Fin (2 * n + 1), ∑ j : Fin (2 * n + 1), (νM i * cp.minusKernel n i j) * Gm j := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = ∑ j : Fin (2 * n + 1), ∑ i : Fin (2 * n + 1), (νM i * cp.minusKernel n i j) * Gm j :=
            Finset.sum_comm
        _ = ∑ j : Fin (2 * n + 1), (∑ i : Fin (2 * n + 1), νM i * cp.minusKernel n i j) * Gm j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.sum_mul]
        _ = ∑ j : Fin (2 * n + 1), μM j * Gm j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← hstatM j]
    rw [h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [νM]
    ring
  -- Average the two pairings.
  have hlhs : (1 / 2) * ((∑ i : Fin (2 * n + 1), νP i * (signLoss n i.val - cp.frozenError n)) +
      (∑ i : Fin (2 * n + 1), νM i * ((1 - signLoss n i.val) - cp.frozenError n))) =
      r + (1 - 2 * r) * eS - cp.frozenError n := by
    have hP : ∑ i : Fin (2 * n + 1), νP i * (signLoss n i.val - cp.frozenError n) =
        (1 - r) * (∑ i : Fin (2 * n + 1), μP i * signLoss n i.val) +
        r * (∑ i : Fin (2 * n + 1), μM i * signLoss n i.val) - cp.frozenError n := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hνP_sum, one_mul]
      congr 1
      dsimp only [νP]
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hM : ∑ i : Fin (2 * n + 1), νM i * ((1 - signLoss n i.val) - cp.frozenError n) =
        (1 - r) * (∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val)) +
        r * (∑ i : Fin (2 * n + 1), μP i * (1 - signLoss n i.val)) - cp.frozenError n := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hνM_sum, one_mul]
      congr 1
      dsimp only [νM]
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hμM_sum, hμP_sum]
      ring
    have hcompP : ∑ i : Fin (2 * n + 1), μP i * (1 - signLoss n i.val) =
        1 - ∑ i : Fin (2 * n + 1), μP i * signLoss n i.val := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hμP_sum]
    have hcompM : ∑ i : Fin (2 * n + 1), μM i * signLoss n i.val =
        1 - ∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val) := by
      have h : ∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val) =
          1 - ∑ i : Fin (2 * n + 1), μM i * signLoss n i.val := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hμM_sum]
      linarith
    rw [hP, hM, hcompP, hcompM]
    dsimp only [eS]
    ring
  have hrhs : (1 / 2) * (r * (∑ i : Fin (2 * n + 1), (μM i - μP i) * Gp i) +
      r * (∑ i : Fin (2 * n + 1), (μP i - μM i) * Gm i)) =
      (r / 2) * ((∑ i : Fin (2 * n + 1), μP i * (Gm i - Gp i)) +
        (∑ i : Fin (2 * n + 1), μM i * (Gp i - Gm i))) := by
    have h1 : (∑ i : Fin (2 * n + 1), (μM i - μP i) * Gp i) +
        (∑ i : Fin (2 * n + 1), (μP i - μM i) * Gm i) =
        (∑ i : Fin (2 * n + 1), μP i * (Gm i - Gp i)) +
        (∑ i : Fin (2 * n + 1), μM i * (Gp i - Gm i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc (1 / 2) * (r * (∑ i : Fin (2 * n + 1), (μM i - μP i) * Gp i) +
          r * (∑ i : Fin (2 * n + 1), (μP i - μM i) * Gm i))
        = (r / 2) * ((∑ i : Fin (2 * n + 1), (μM i - μP i) * Gp i) +
            (∑ i : Fin (2 * n + 1), (μP i - μM i) * Gm i)) := by ring
      _ = (r / 2) * ((∑ i : Fin (2 * n + 1), μP i * (Gm i - Gp i)) +
            (∑ i : Fin (2 * n + 1), μM i * (Gp i - Gm i))) := by rw [h1]
  rw [← hlhs, hpairP, hpairM, hrhs]

/-- **Finite-`n` counter error bound** (eq. (5) / `eq:random-counter-bound` and Proposition 6/10). -/
theorem counter_stationary_error_bound (cp : CounterParam c) (n : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1 / 2)
    (μP μM : Fin (2 * n + 1) → ℝ)
    (hμP_nn : ∀ i, 0 ≤ μP i) (hμM_nn : ∀ i, 0 ≤ μM i)
    (hμP_sum : ∑ i : Fin (2 * n + 1), μP i = 1)
    (hμM_sum : ∑ i : Fin (2 * n + 1), μM i = 1)
    (hstatP : ∀ j : Fin (2 * n + 1),
      μP j = ∑ i : Fin (2 * n + 1), ((1 - r) * μP i + r * μM i) * cp.plusKernel n i j)
    (hstatM : ∀ j : Fin (2 * n + 1),
      μM j = ∑ i : Fin (2 * n + 1), ((1 - r) * μM i + r * μP i) * cp.minusKernel n i j) :
    let eS := (1 / 2) * ((∑ i : Fin (2 * n + 1), μP i * signLoss n i.val) +
      (∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val)))
    eS ≤ (cp.frozenError n + r * ((n : ℝ) / cp.g + cp.CLam - 1 +
      2 * (n : ℝ) * cp.frozenError n / cp.g)) / (1 - 2 * r) := by
  intro eS
  have hid := cp.counter_poisson_switch_identity n r μP μM hμP_sum hμM_sum hstatP hstatM
  let B := (n : ℝ) / cp.g + cp.CLam + 2 * (n : ℝ) * cp.frozenError n / cp.g
  have hdiffP : ∀ i : Fin (2 * n + 1),
      cp.poissonSolution n (reflIdx n i) - cp.poissonSolution n i ≤ B := by
    intro i
    have h1 := (cp.poisson_bounds n (reflIdx n i)).2
    have h2 := (cp.poisson_bounds n i).1
    dsimp only [B]
    linarith
  have hdiffM : ∀ i : Fin (2 * n + 1),
      cp.poissonSolution n i - cp.poissonSolution n (reflIdx n i) ≤ B := by
    intro i
    have h1 := (cp.poisson_bounds n i).2
    have h2 := (cp.poisson_bounds n (reflIdx n i)).1
    dsimp only [B]
    linarith
  have hsumP : ∑ i : Fin (2 * n + 1),
      μP i * (cp.poissonSolution n (reflIdx n i) - cp.poissonSolution n i) ≤ B := by
    calc ∑ i : Fin (2 * n + 1),
          μP i * (cp.poissonSolution n (reflIdx n i) - cp.poissonSolution n i)
        ≤ ∑ i : Fin (2 * n + 1), μP i * B :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiffP i) (hμP_nn i)
      _ = B := by rw [← Finset.sum_mul, hμP_sum, one_mul]
  have hsumM : ∑ i : Fin (2 * n + 1),
      μM i * (cp.poissonSolution n i - cp.poissonSolution n (reflIdx n i)) ≤ B := by
    calc ∑ i : Fin (2 * n + 1),
          μM i * (cp.poissonSolution n i - cp.poissonSolution n (reflIdx n i))
        ≤ ∑ i : Fin (2 * n + 1), μM i * B :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiffM i) (hμM_nn i)
      _ = B := by rw [← Finset.sum_mul, hμM_sum, one_mul]
  have hsw_le : r + (1 - 2 * r) * eS - cp.frozenError n ≤ r * B := by
    dsimp only [eS] at hid ⊢
    have hmul : (r / 2) *
        ((∑ i : Fin (2 * n + 1), μP i * (cp.poissonSolution n (reflIdx n i) - cp.poissonSolution n i)) +
         (∑ i : Fin (2 * n + 1), μM i * (cp.poissonSolution n i - cp.poissonSolution n (reflIdx n i)))) ≤
        (r / 2) * (B + B) :=
      mul_le_mul_of_nonneg_left (add_le_add hsumP hsumM) (by linarith)
    linarith
  have hρ : 0 < 1 - 2 * r := by linarith
  rw [le_div_iff₀ hρ]
  dsimp only [B] at hsw_le
  linarith

/-- **Propositions 6 & 10 (`prop:counter` and `prop:random-counter`, quantitative upper curve):**
for fixed channel `c` and acceptance `λ ∈ (q/p, 1]`, there is an explicit constant `K`
independent of `r` such that for every `r ∈ (0, 1/4]` and `n = ⌈log(1/r) / b⌉`, every
stationary joint law of the `(2n + 1)`-state `λ`-counter satisfies
`e_s ≤ r L / (b g) + K r`. -/
theorem counter_asymptotic_error_bound (cp : CounterParam c) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      let n := Nat.ceil (logScale r / cp.b)
      1 ≤ n ∧
      (logScale r / cp.b ≤ (n : ℝ) ∧ (n : ℝ) < logScale r / cp.b + 1) ∧
      ∀ (μP μM : Fin (2 * n + 1) → ℝ),
        (∀ i, 0 ≤ μP i) → (∀ i, 0 ≤ μM i) →
        (∑ i : Fin (2 * n + 1), μP i = 1) →
        (∑ i : Fin (2 * n + 1), μM i = 1) →
        (∀ j, μP j = ∑ i : Fin (2 * n + 1), ((1 - r) * μP i + r * μM i) * cp.plusKernel n i j) →
        (∀ j, μM j = ∑ i : Fin (2 * n + 1), ((1 - r) * μM i + r * μP i) * cp.minusKernel n i j) →
        (1 / 2) * ((∑ i : Fin (2 * n + 1), μP i * signLoss n i.val) +
          (∑ i : Fin (2 * n + 1), μM i * (1 - signLoss n i.val))) ≤
          r * logScale r / (cp.b * cp.g) + K * r := by
  let C0 : ℝ := 1 / 2 + 1 / (cp.LambdaMinus - 1)
  have hC0 : 0 < C0 := by
    have : 0 < cp.LambdaMinus - 1 := sub_pos.mpr cp.one_lt_LambdaMinus
    positivity
  let K : ℝ := 2 * (C0 + 1 / cp.g + cp.CLam + 2 * (1 / cp.b + 1) / cp.g +
    2 * C0 * (1 / cp.b + 1) / cp.g)
  have hK_pos : 0 < K := by
    have h1 := cp.g_pos
    have h2 := cp.CLam_pos
    have h3 := cp.b_pos
    positivity
  refine ⟨K, hK_pos, ?_⟩
  intro r hr0 hr4
  have hr1 : r < 1 / 2 := by linarith
  have hL_pos : 0 < logScale r := logScale_pos hr0 (by linarith)
  let n := Nat.ceil (logScale r / cp.b)
  have hLb_pos : 0 < logScale r / cp.b := div_pos hL_pos cp.b_pos
  have hn_ge : logScale r / cp.b ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < logScale r / cp.b + 1 := Nat.ceil_lt_add_one hLb_pos.le
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : (n : ℝ) = 0 := by exact_mod_cast h0
    linarith)
  refine ⟨hn1, ⟨hn_ge, hn_lt⟩, ?_⟩
  intro μP μM hμP_nn hμM_nn hμP_sum hμM_sum hstatP hstatM
  have hbd := cp.counter_stationary_error_bound n hr0 hr1 μP μM hμP_nn hμM_nn hμP_sum hμM_sum
    hstatP hstatM
  -- Bound `e₀ ≤ C0 * r` since `Λ_+^n = exp (n b) ≥ exp L = 1 / r`.
  have he0_le : cp.frozenError n ≤ C0 * r := by
    have hf := cp.frozen_error_bound hn1
    have hLp_ge : 1 / r ≤ cp.LambdaPlus ^ n := by
      rw [← cp.exp_b, ← Real.exp_nat_mul]
      have hnb : logScale r ≤ (n : ℝ) * cp.b := (div_le_iff₀ cp.b_pos).mp hn_ge
      calc 1 / r = Real.exp (logScale r) := (Real.exp_log (one_div_pos.mpr hr0)).symm
        _ ≤ Real.exp ((n : ℝ) * cp.b) := Real.exp_le_exp.mpr hnb
    have hdiv_le : C0 / cp.LambdaPlus ^ n ≤ C0 / (1 / r) :=
      div_le_div_of_nonneg_left hC0.le (one_div_pos.mpr hr0) hLp_ge
    have hdiv_eq : C0 / (1 / r) = C0 * r := by field_simp [hr0.ne'] <;> ring
    change cp.frozenError n ≤ C0 / cp.LambdaPlus ^ n at hf
    exact le_trans hf (by linarith)
  -- Elementary bound `r * log (1 / r) ≤ 1`.
  have hrL_le : r * logScale r ≤ 1 := by
    have h1 : logScale r ≤ 1 / r - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hr0)
    have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
    have h3 : r * (1 / r - 1) = 1 - r := by field_simp [hr0.ne'] <;> ring
    linarith
  have hrn_le : r * (n : ℝ) ≤ 1 / cp.b + 1 := by
    have h1 := mul_le_mul_of_nonneg_left hn_lt.le hr0.le
    have h2 : r * (logScale r / cp.b + 1) = (r * logScale r) / cp.b + r := by ring
    have h3 : (r * logScale r) / cp.b ≤ 1 / cp.b :=
      div_le_div_of_nonneg_right hrL_le cp.b_pos.le
    linarith
  have hρ_ge : (1 / 2 : ℝ) ≤ 1 - 2 * r := by linarith
  have hρ_pos : 0 < 1 - 2 * r := by linarith
  -- Bound the numerator of `hbd` cleanly.
  have hnum_le : cp.frozenError n + r * ((n : ℝ) / cp.g + cp.CLam - 1 +
        2 * (n : ℝ) * cp.frozenError n / cp.g) ≤
      (1 - 2 * r) * (r * logScale r / (cp.b * cp.g)) +
        (1 - 2 * r) * (K * r) := by
    have hng_le : r * ((n : ℝ) / cp.g) ≤ r * logScale r / (cp.b * cp.g) + r * (1 / cp.g) := by
      have h1 := mul_le_mul_of_nonneg_left hn_lt.le (div_nonneg hr0.le cp.g_pos.le)
      have hL : r / cp.g * (n : ℝ) = r * ((n : ℝ) / cp.g) := by ring
      have hR : r / cp.g * (logScale r / cp.b + 1) =
          r * logScale r / (cp.b * cp.g) + r * (1 / cp.g) := by ring
      linarith
    have h2rne : r * (2 * (n : ℝ) * cp.frozenError n / cp.g) ≤
        2 * C0 * (1 / cp.b + 1) / cp.g * r := by
      have h1 : 2 * (n : ℝ) * cp.frozenError n ≤ 2 * (n : ℝ) * (C0 * r) :=
        mul_le_mul_of_nonneg_left he0_le (by positivity)
      have h2 : 2 * (n : ℝ) * (C0 * r) = 2 * C0 * (r * (n : ℝ)) := by ring
      have h3 : 2 * C0 * (r * (n : ℝ)) ≤ 2 * C0 * (1 / cp.b + 1) :=
        mul_le_mul_of_nonneg_left hrn_le (by positivity)
      have h13 : 2 * (n : ℝ) * cp.frozenError n ≤ 2 * C0 * (1 / cp.b + 1) := by linarith
      have h4 := div_le_div_of_nonneg_right h13 cp.g_pos.le
      have h5 := mul_le_mul_of_nonneg_left h4 hr0.le
      have hR : r * (2 * C0 * (1 / cp.b + 1) / cp.g) =
          2 * C0 * (1 / cp.b + 1) / cp.g * r := by ring
      linarith
    have h2r_extra : 2 * r * (r * logScale r / (cp.b * cp.g)) ≤
        2 * (1 / cp.b + 1) / cp.g * r := by
      have h1 : r * logScale r / (cp.b * cp.g) ≤ 1 / (cp.b * cp.g) :=
        div_le_div_of_nonneg_right hrL_le (mul_pos cp.b_pos cp.g_pos).le
      have h2 : 1 / (cp.b * cp.g) ≤ (1 / cp.b + 1) / cp.g := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right (by linarith) cp.g_pos.le
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (show 0 ≤ 2 * r by linarith)
      have hR : 2 * r * ((1 / cp.b + 1) / cp.g) = 2 * (1 / cp.b + 1) / cp.g * r := by ring
      linarith
    have hKr_ge : (C0 + 1 / cp.g + cp.CLam + 2 * (1 / cp.b + 1) / cp.g +
        2 * C0 * (1 / cp.b + 1) / cp.g) * r ≤ (1 - 2 * r) * (K * r) := by
      have hK_half : K / 2 = C0 + 1 / cp.g + cp.CLam + 2 * (1 / cp.b + 1) / cp.g +
          2 * C0 * (1 / cp.b + 1) / cp.g := by dsimp only [K]; ring
      have h1 := mul_le_mul_of_nonneg_right hρ_ge (mul_nonneg hK_pos.le hr0.le)
      have hL : (1 / 2 : ℝ) * (K * r) = (K / 2) * r := by ring
      rw [hK_half] at hL
      linarith
    have hsplit_num : cp.frozenError n + r * ((n : ℝ) / cp.g + cp.CLam - 1 +
          2 * (n : ℝ) * cp.frozenError n / cp.g) =
        cp.frozenError n + r * ((n : ℝ) / cp.g) + r * cp.CLam - r +
          r * (2 * (n : ℝ) * cp.frozenError n / cp.g) := by ring
    have hsplit_rhs : (1 - 2 * r) * (r * logScale r / (cp.b * cp.g)) =
        r * logScale r / (cp.b * cp.g) - 2 * r * (r * logScale r / (cp.b * cp.g)) := by ring
    linarith
  dsimp only at hbd
  refine le_trans hbd ((div_le_iff₀ hρ_pos).mpr ?_)
  have : (r * logScale r / (cp.b * cp.g) + K * r) * (1 - 2 * r) =
      (1 - 2 * r) * (r * logScale r / (cp.b * cp.g)) + (1 - 2 * r) * (K * r) := by ring
  linarith

end CounterParam

/-- Deterministic saturating counter (`λ = 1`) parameter bundle for Proposition 6 (`prop:counter`). -/
def saturatingCounterParam (c : Channel) : CounterParam c where
  lam := 1
  hlam_gt := (div_lt_one c.p_pos).mpr c.q_lt_p
  hlam_le := le_rfl

lemma saturatingCounterParam_b (c : Channel) : (saturatingCounterParam c).b = c.a := by
  unfold CounterParam.b CounterParam.LambdaPlus saturatingCounterParam Channel.a
  simp

lemma saturatingCounterParam_g (c : Channel) : (saturatingCounterParam c).g = c.d := by
  unfold CounterParam.g saturatingCounterParam Channel.d
  simp

lemma saturatingCounterParam_bg (c : Channel) :
    (saturatingCounterParam c).b * (saturatingCounterParam c).g = c.D := by
  rw [saturatingCounterParam_b, saturatingCounterParam_g]
  unfold Channel.D
  ring

end RareSwitchingTracking

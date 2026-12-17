import Mathlib.Tactic.NormNum
import RareSwitchingTracking.MainTheorems

/-!
# Exact rational finite examples matching the repository verification scripts

Kernel-checked rational instantiations (proved via elementary arithmetic and `norm_num`)
cross-checked against `checks/check_bsc_gain.py`,
`checks/check_counter.py`, and `checks/check_memory_discount.py`:

1. **Three-state randomized stationary controller** (`checks/check_bsc_gain.py`, lines 24–33):
   `η = 1/4`, `r = 1/10`, `μ_0 = (152, 51, 32) / 470`, `μ_1 = (32, 51, 152) / 470`,
   verified as an instance of `StationaryDevice` with exact MAP error `23 / 94` and
   reset-translated error `139 / 470`.
2. **Concrete BSC call-gain identity** (`checks/check_bsc_gain.py`):
   `η = 1/4`, `v = 3/10`, `t = 1/2`, giving exact gain `1 / 40` and kernel value `1 / 6`.
3. **One-state discounted passage identity** (`checks/check_memory_discount.py`, lines 47–68):
   `η = 1/4`, `u_0 = 2/3`, `v_1 = 3/5`, `r = 1/7` (`T_1 = 20 / 9`, `D_1 = 70 / 37`) and the
   singular acceptance fixture `v_1 = 10⁻⁶` (`T_1 = 4000000 / 3`, `D_1 = 14000000 / 2000009`).
4. **Three-state saturating counter Poisson witness** (`checks/check_counter.py`, lines 49–53):
   `n = 1`, `η = 1/5`, `λ = 1`, with exact frozen error `e_0 = 1 / 7` and exact Poisson values
   `G_+(0) = 25 / 14`, `G_+(1) = 5 / 7`, `G_+(2) = 0`.
-/

namespace RareSwitchingTracking

namespace FiniteExamples

/-! ### Helper combinators for `Fin 3` -/

private lemma forall_fin3 {P : Fin 3 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) (i : Fin 3) : P i := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma sum_fin3 (f : Fin 3 → ℝ) :
    ∑ j : Fin 3, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  rw [Fin.sum_univ_three]
  rfl

/-! ### 1. Exact 3-state randomized stationary device (`checks/check_bsc_gain.py`) -/

/-- Channel `η = 1/4` (`p = 3/4, q = 1/4, R = 3`) used in `checks/check_bsc_gain.py`
and `checks/check_memory_discount.py`. -/
noncomputable def channelQuarter : Channel where
  η := 1 / 4
  hη_pos := by norm_num
  hη_lt := by norm_num

/-- Observation-0 transition kernel `K_0` from `checks/check_bsc_gain.py`. -/
noncomputable def K0ThreeState (i j : Fin 3) : ℝ :=
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => 1
  | 2, 1 => 3 / 4
  | 2, 2 => 1 / 4
  | _, _ => 0

/-- Observation-1 transition kernel `K_1` from `checks/check_bsc_gain.py`. -/
noncomputable def K1ThreeState (i j : Fin 3) : ℝ :=
  match i.val, j.val with
  | 0, 0 => 1 / 4
  | 0, 1 => 3 / 4
  | 1, 2 => 1
  | 2, 2 => 1
  | _, _ => 0

/-- Stationary joint vector `μ_0 = (152, 51, 32) / 470` from `checks/check_bsc_gain.py`. -/
noncomputable def mu0ThreeState (i : Fin 3) : ℝ :=
  match i.val with
  | 0 => 152 / 470
  | 1 => 51 / 470
  | _ => 32 / 470

/-- Stationary joint vector `μ_1 = (32, 51, 152) / 470` from `checks/check_bsc_gain.py`. -/
noncomputable def mu1ThreeState (i : Fin 3) : ℝ :=
  match i.val with
  | 0 => 32 / 470
  | 1 => 51 / 470
  | _ => 152 / 470

/-- Verified `StationaryDevice` instance for the 3-state randomized fixture (`η = 1/4, r = 1/10`). -/
noncomputable def threeStateFixture : StationaryDevice channelQuarter (1 / 10) 3 where
  K0 := K0ThreeState
  K1 := K1ThreeState
  hK0_nonneg := fun i j => by
    rcases i with ⟨_ | _ | _ | k, hk⟩ <;> rcases j with ⟨_ | _ | _ | l, hl⟩ <;>
      first | omega | (dsimp only [K0ThreeState]; norm_num)
  hK1_nonneg := fun i j => by
    rcases i with ⟨_ | _ | _ | k, hk⟩ <;> rcases j with ⟨_ | _ | _ | l, hl⟩ <;>
      first | omega | (dsimp only [K1ThreeState]; norm_num)
  hK0_stoch := forall_fin3
    (by rw [sum_fin3]; dsimp only [K0ThreeState]; norm_num)
    (by rw [sum_fin3]; dsimp only [K0ThreeState]; norm_num)
    (by rw [sum_fin3]; dsimp only [K0ThreeState]; norm_num)
  hK1_stoch := forall_fin3
    (by rw [sum_fin3]; dsimp only [K1ThreeState]; norm_num)
    (by rw [sum_fin3]; dsimp only [K1ThreeState]; norm_num)
    (by rw [sum_fin3]; dsimp only [K1ThreeState]; norm_num)
  μ0 := mu0ThreeState
  μ1 := mu1ThreeState
  hμ0_nonneg := fun i => by
    rcases i with ⟨_ | _ | _ | k, hk⟩ <;>
      first | omega | (dsimp only [mu0ThreeState]; norm_num)
  hμ1_nonneg := fun i => by
    rcases i with ⟨_ | _ | _ | k, hk⟩ <;>
      first | omega | (dsimp only [mu1ThreeState]; norm_num)
  hμ0_sum := by
    rw [sum_fin3]
    dsimp only [mu0ThreeState]
    norm_num
  hμ1_sum := by
    rw [sum_fin3]
    dsimp only [mu1ThreeState]
    norm_num
  hstat0 := forall_fin3
    (by rw [sum_fin3]; dsimp only [mu0ThreeState, mu1ThreeState, K0ThreeState, K1ThreeState,
        channelQuarter, Channel.p, Channel.q]; norm_num)
    (by rw [sum_fin3]; dsimp only [mu0ThreeState, mu1ThreeState, K0ThreeState, K1ThreeState,
        channelQuarter, Channel.p, Channel.q]; norm_num)
    (by rw [sum_fin3]; dsimp only [mu0ThreeState, mu1ThreeState, K0ThreeState, K1ThreeState,
        channelQuarter, Channel.p, Channel.q]; norm_num)
  hstat1 := forall_fin3
    (by rw [sum_fin3]; dsimp only [mu0ThreeState, mu1ThreeState, K0ThreeState, K1ThreeState,
        channelQuarter, Channel.p, Channel.q]; norm_num)
    (by rw [sum_fin3]; dsimp only [mu0ThreeState, mu1ThreeState, K0ThreeState, K1ThreeState,
        channelQuarter, Channel.p, Channel.q]; norm_num)
    (by rw [sum_fin3]; dsimp only [mu0ThreeState, mu1ThreeState, K0ThreeState, K1ThreeState,
        channelQuarter, Channel.p, Channel.q]; norm_num)

/-- Exact stationary MAP error `23 / 94` of the 3-state randomized fixture
(`checks/check_bsc_gain.py`, line 33), together with its reset-translated error `139 / 470`. -/
theorem threeStateFixture_mapError :
    threeStateFixture.mapError = 23 / 94 ∧
      (1 / 10 : ℝ) + (1 - 2 * (1 / 10 : ℝ)) * threeStateFixture.mapError = 139 / 470 := by
  have hmap : threeStateFixture.mapError = 23 / 94 := by
    unfold StationaryDevice.mapError threeStateFixture
    dsimp only
    rw [sum_fin3]
    change min (152 / 470 : ℝ) (32 / 470) + min (51 / 470) (51 / 470) +
      min (32 / 470) (152 / 470) = 23 / 94
    rw [min_eq_right (by norm_num : (32 / 470 : ℝ) ≤ 152 / 470), min_self,
      min_eq_left (by norm_num : (32 / 470 : ℝ) ≤ 152 / 470)]
    norm_num
  refine ⟨hmap, ?_⟩
  rw [hmap]
  norm_num

/-! ### 2. Concrete BSC call-gain evaluation (`checks/check_bsc_gain.py`) -/

/-- Exact evaluation of the BSC call-gain identity at `η = 1/4, v = 3/10, t = 1/2`. -/
theorem bsc_gain_concrete_ex :
    max (channelQuarter.p * (3 / 10) - (1 / 2) * (channelQuarter.q + channelQuarter.d * (3 / 10))) 0 +
      max (channelQuarter.q * (3 / 10) - (1 / 2) * (channelQuarter.p - channelQuarter.d * (3 / 10))) 0 -
      max ((3 / 10 : ℝ) - 1 / 2) 0 = 1 / 40 ∧
    bscKernel channelQuarter (logit (3 / 10) - logit (1 / 2)) = 1 / 6 := by
  have hgain :
      max (channelQuarter.p * (3 / 10) - (1 / 2) * (channelQuarter.q + channelQuarter.d * (3 / 10))) 0 +
        max (channelQuarter.q * (3 / 10) - (1 / 2) * (channelQuarter.p - channelQuarter.d * (3 / 10))) 0 -
        max ((3 / 10 : ℝ) - 1 / 2) 0 = 1 / 40 := by
    dsimp only [channelQuarter, Channel.p, Channel.q, Channel.d]
    rw [max_eq_left (by norm_num), max_eq_right (by norm_num), max_eq_right (by norm_num)]
    norm_num
  have hid := bsc_call_gain_eq channelQuarter (v := 3 / 10) (t := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hgain, ?_⟩
  linarith

/-! ### 3. Exact 1-state discounted passage fixtures (`checks/check_memory_discount.py`) -/

/-- Regular 1-state arm from `checks/check_memory_discount.py` (`η = 1/4, u_0 = 2/3, v_1 = 3/5`). -/
noncomputable def oneStateArmRegular : InhomogeneousArm channelQuarter 1 where
  hn := le_rfl
  u := fun _ => 2 / 3
  v := fun _ => 3 / 5
  hu_pos := fun _ _ => by norm_num
  hu_le := fun _ _ => by norm_num
  hv_pos := fun _ _ _ => by norm_num
  hv_le := fun _ _ _ => by norm_num

/-- Singular 1-state arm from `checks/check_memory_discount.py` (`v_1 = 10⁻⁶`). -/
noncomputable def oneStateArmSingular : InhomogeneousArm channelQuarter 1 where
  hn := le_rfl
  u := fun _ => 2 / 3
  v := fun _ => 1 / 1000000
  hu_pos := fun _ _ => by norm_num
  hu_le := fun _ _ => by norm_num
  hv_pos := fun _ _ _ => by norm_num
  hv_le := fun _ _ _ => by norm_num

/-- Exact values `T_1 = 20 / 9` and `D_1^{(1/7)} = 70 / 37` matching
`checks/check_memory_discount.py`. -/
theorem discount_one_state_regular_ex :
    oneStateArmRegular.endpointTime = 20 / 9 ∧
      oneStateArmRegular.discountTime (1 / 7) 1 = 70 / 37 := by
  have hT : oneStateArmRegular.endpointTime = 20 / 9 := by
    unfold InhomogeneousArm.endpointTime InhomogeneousArm.hittingTime InhomogeneousArm.stepDiff
    simp only [Finset.Icc_self, Finset.sum_singleton, oneStateArmRegular.intervalTerm_diag 1]
    dsimp only [oneStateArmRegular, channelQuarter, Channel.p]
    norm_num
  have hD := oneStateArmRegular.discount_eq_one_state (r := 1 / 7) (by norm_num) (by norm_num)
  rw [hT] at hD
  refine ⟨hT, ?_⟩
  rw [hD]
  norm_num

/-- Exact singular-acceptance values `T_1 = 4000000 / 3` and
`D_1^{(1/7)} = 14000000 / 2000009` matching `checks/check_memory_discount.py`. -/
theorem discount_one_state_singular_ex :
    oneStateArmSingular.endpointTime = 4000000 / 3 ∧
      oneStateArmSingular.discountTime (1 / 7) 1 = 14000000 / 2000009 := by
  have hT : oneStateArmSingular.endpointTime = 4000000 / 3 := by
    unfold InhomogeneousArm.endpointTime InhomogeneousArm.hittingTime InhomogeneousArm.stepDiff
    simp only [Finset.Icc_self, Finset.sum_singleton, oneStateArmSingular.intervalTerm_diag 1]
    dsimp only [oneStateArmSingular, channelQuarter, Channel.p]
    norm_num
  have hD := oneStateArmSingular.discount_eq_one_state (r := 1 / 7) (by norm_num) (by norm_num)
  rw [hT] at hD
  refine ⟨hT, ?_⟩
  rw [hD]
  norm_num

/-! ### 4. Exact 3-state saturating counter Poisson witness (`checks/check_counter.py`) -/

/-- Channel `η = 1/5` (`p = 4/5, q = 1/5, R = 4`) from `checks/check_counter.py`. -/
noncomputable def channelFifth : Channel where
  η := 1 / 5
  hη_pos := by norm_num
  hη_lt := by norm_num

/-- Exact frozen error `e_0 = 1 / 7` and Poisson solution `(25/14, 5/7, 0)` for the `n = 1`
saturating counter (`λ = 1, η = 1/5`) from `checks/check_counter.py`. -/
theorem saturating_counter_n1_ex :
    let cp := saturatingCounterParam channelFifth
    cp.frozenError 1 = 1 / 7 ∧
    cp.poissonSolution 1 ⟨0, by omega⟩ = 25 / 14 ∧
    cp.poissonSolution 1 ⟨1, by omega⟩ = 5 / 7 ∧
    cp.poissonSolution 1 ⟨2, by omega⟩ = 0 := by
  intro cp
  have hLp : cp.LambdaPlus = 4 := by
    dsimp only [cp, saturatingCounterParam, CounterParam.LambdaPlus, channelFifth,
      Channel.R, Channel.p, Channel.q]
    norm_num
  have hLm : cp.LambdaMinus = 4 := by
    dsimp only [cp, saturatingCounterParam, CounterParam.LambdaMinus, channelFifth,
      Channel.R, Channel.p, Channel.q]
    norm_num
  have hw0 : cp.frozenWeight 1 0 = 1 := by
    unfold CounterParam.frozenWeight
    simp [hLm]
  have hw1 : cp.frozenWeight 1 1 = 4 := by
    unfold CounterParam.frozenWeight
    simp [hLm]
  have hw2 : cp.frozenWeight 1 2 = 16 := by
    unfold CounterParam.frozenWeight
    simp [hLm, hLp]
    norm_num
  have hnorm : cp.frozenNorm 1 = 21 := by
    unfold CounterParam.frozenNorm
    rw [show 2 * 1 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, hw0, hw1, hw2]
    norm_num
  have hsl0 : signLoss 1 0 = 1 := by unfold signLoss; simp
  have hsl1 : signLoss 1 1 = 1 / 2 := by unfold signLoss; simp
  have hsl2 : signLoss 1 2 = 0 := by unfold signLoss; simp
  have he0 : cp.frozenError 1 = 1 / 7 := by
    unfold CounterParam.frozenError
    rw [show 2 * 1 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, hw0, hw1, hw2, hnorm, hsl0, hsl1, hsl2]
    norm_num
  have hup0 : cp.upProb 1 0 = 4 / 5 := by
    unfold CounterParam.upProb
    simp only [Nat.zero_lt_one, ↓reduceIte]
    dsimp only [cp, saturatingCounterParam, channelFifth, Channel.p]
    norm_num
  have hup1 : cp.upProb 1 1 = 4 / 5 := by
    unfold CounterParam.upProb
    have h1 : ¬ (1 < 1) := by omega
    have h2 : 1 < 2 * 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    dsimp only [cp, saturatingCounterParam, channelFifth, Channel.p]
    norm_num
  have hd0 : cp.poissonDiff 1 0 = 15 / 14 := by
    unfold CounterParam.poissonDiff
    rw [show 0 + 1 = 1 by rfl, Finset.sum_range_one, hw0, hup0, he0, hsl0]
    norm_num
  have hd1 : cp.poissonDiff 1 1 = 5 / 7 := by
    unfold CounterParam.poissonDiff
    rw [show 1 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
      hw0, hw1, hup1, he0, hsl0, hsl1]
    norm_num
  have hIco02 : Finset.Ico 0 (2 * 1) = {0, 1} := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hIco12 : Finset.Ico 1 (2 * 1) = {1} := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  refine ⟨he0, ?_, ?_, cp.poissonSolution_top 1⟩
  · unfold CounterParam.poissonSolution
    dsimp only
    rw [hIco02, Finset.sum_pair (by omega : (0 : ℕ) ≠ 1), hd0, hd1]
    norm_num
  · unfold CounterParam.poissonSolution
    dsimp only
    rw [hIco12, Finset.sum_singleton, hd1]

end FiniteExamples

end RareSwitchingTracking

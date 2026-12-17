# Scope of the Lean proofs

This guide connects the statements in the repository to the declarations in the Lean library. The final section identifies the arguments and inputs that still need separate justification.

## 1. Theorem-by-theorem correspondence (`paper/main.tex`)

All numbered statements (`Theorem`, `Lemma`, `Proposition`, `Corollary`, `Remark`) in `paper/main.tex` share a single counter (`1` through `28`). Every statement is mapped below.

| # | Paper label & statement (`paper/main.tex`) | Scope | Lean declaration(s) & module |
|---:|---|---|---|
| 1 | `thm:universal` (L105) — Universal nearly-Bayes state coefficient `2 / a` | Formalized (given `eB ~ r L / D`) | `universal_nearly_bayes_coefficient`, `universal_quadratic_lower` (`MainTheorems.lean`) |
| 2 | `thm:counter` (L127) — Sharp fixed-tolerance frontier `2 / b_ε` for sign-decoded counters | Formalized (given `eB ~ r L / D`) | `sign_counter_frontier_lower`, `sign_counter_frontier_upper` (`SignCounters.lean`) |
| 3 | `thm:general-fixed` (L142) — General fixed-tolerance frontier above `ε_η^*` and lower bound below | Formalized (given `eB ~ r L / D`) | `general_fixed_point_lower`, `general_fixed_above_threshold`, `general_fixed_below_threshold` (`MainTheorems.lean`) |
| 4 | `lem:cover` (L181) — Posterior-covering inequality | Formalized | `StationaryDevice.posterior_covering_inequality`, `bsc_call_gain_eq`, `bscKernel_total_area` (`PosteriorCover.lean`) |
| 5 | `cor:quad` (L248) — Quadratic posterior-covering inequality | Formalized | `StationaryDevice.quadratic_covering_inequality` (`PosteriorCover.lean`) |
| 6 | `prop:counter` (L267) — Deterministic saturating counter (`λ = 1`) upper bound | Formalized (for every stationary joint law) | `CounterParam.frozen_error_bound`, `CounterParam.poisson_equation`, `CounterParam.poisson_bounds`, `CounterParam.counter_poisson_switch_identity`, `CounterParam.counter_stationary_error_bound`, `CounterParam.counter_asymptotic_error_bound`, `saturatingCounterParam` (`CounterWitness.lean`) |
| 7 | `prop:bayes` (L329) — Bayes scale `e_B(r) ~ r L / D` | Partial (finite-state lower bound formalized; infinite-past filter outside scope) | `StationaryDevice.finite_state_area_lower` (`PosteriorCover.lean`), `finite_state_bayes_scale_lower` (`MainTheorems.lean`) |
| 8 | `cor:upper` (L358) — Saturating counter upper bound `limsup m_ε / L ≤ 2 / a` | Formalized (given `eB ~ r L / D`) | `universal_upper_witness` (`MainTheorems.lean`) |
| 9 | `lem:attain` (L382) — Compact attainment of `e_m(r, η)` | Outside Lean scope (bypassed by universal quantification over `StationaryDevice`) | — |
| 10 | `prop:random-counter` (L420) — `λ`-randomized counter upper curve `r L / (b g) + O(r)` | Formalized (for every stationary joint law) | `CounterParam.counter_asymptotic_error_bound`, `CounterParam.counter_stationary_error_bound` (`CounterWitness.lean`) |
| 11 | `prop:fixed-tol-upper` (L478) — Unique root `b_ε ∈ (a, 2a)` and upper curve `2 / b_ε` | Formalized (given `eB ~ r L / D`) | `existsUnique_bEps`, `bEps` (`FrontierCurves.lean`); `sign_counter_frontier_upper` (`SignCounters.lean`) |
| 12 | `prop:floor` (L521) — Floor `m ≥ 1 + (L - log L - log(2C)) / a` and `liminf m_ε / L ≥ 1 / a` | Formalized (log-refinement conditional on Hellman–Cover reset premise; `1 / a` floor also unconditional via Lemma 15) | `floor_from_hellman_cover`, `large_tolerance_outer_endpoint` (`MainTheorems.lean`) |
| 13 | `prop:sandwich` (L544) — Root `z_ε` and covering sandwich `2 / (a + z_ε) ≤ … ≤ 2 / b_ε` | Formalized (given `eB ~ r L / D`) | `existsUnique_zEps`, `zEps` (`FrontierCurves.lean`); `sandwich_covering_lower` (`MainTheorems.lean`); `sign_counter_frontier_upper` (`SignCounters.lean`) |
| 14 | `lem:upsilon` (L583) — Strict convexity of `Υ`, unique `ζ_η`, tangent matching, `Υ_*`, `ε_η^* > 0`, `b̂_ε` | Formalized | `Upsilon_strictConvexOn`, `existsUnique_zeta`, `Upsilon_at_hEta`, `UpsilonDeriv_at_hEta`, `upsilonStar_convexOn`, `epsStar_pos`, `existsUnique_bHat`, `bHat_eq_bEps_of_ge`, `bHat_eq_linear_of_lt` (`FrontierCurves.lean`) |
| 15 | `lem:point` (L616) — Point-certificate covering inequality | Formalized | `point_certificate_covering_inequality` (`FrontierCurves.lean`) |
| 16 | `cor:endpoint` (L737) — Large-tolerance outer endpoint `1 / a` | Formalized (given `eB ~ r L / D`) | `bEps_near_two_a`, `inv_a_lt_two_div_bHat` (`FrontierCurves.lean`); `large_tolerance_outer_endpoint` (`MainTheorems.lean`) |
| 17 | `prop:compet` (L752) — Competitive divergence for `M < 1 / a` and finite competitive counter for `M > 1 / a` | Formalized (Part (i) proved unconditionally via Lemma 15; Part (ii) via `CounterWitness`) | `competitive_divergence_below_inv_a`, `competitive_counter_above_inv_a` (`MainTheorems.lean`) |
| 18 | `lem:convex` (L766) — Exact `J''(χ) = z (z + q) / (χ³ (z - q)³) > 0` and strict decrease of `J` | Formalized | `J_second_deriv_eq`, `JDeriv_at_inv_a_neg`, `J_strictAntiOn`, `D_mul_J_inv_bEps` (`FrontierCurves.lean`) |
| 19 | `thm:arm` (L791) — Sharp passage time of an inhomogeneous arm (eqs. (7)–(9) and homogeneous sharpness) | Formalized | `InhomogeneousArm.hittingTime_unique`, `InhomogeneousArm.endpointTime_eq_interval_sum`, `InhomogeneousArm.endpointTime_jensen_lower`, `arm_passage_subcritical`, `arm_passage_supercritical`, `homogeneousArm_exact`, `homogeneousArm_sharp` (`ArmPassage.lean`) |
| 20 | `lem:discount` (L889) — Discounted passage sandwich `T_n / (1 - r + r T_n) ≤ D_n^{(r)} ≤ T_n` (eq. (10)) | Formalized | `InhomogeneousArm.discount_sandwich`, `InhomogeneousArm.discount_eq_one_state`, `InhomogeneousArm.discount_ge_reflected` (`DiscountOccupation.lean`) |
| 21 | `cor:discount-limit` (L914) — Discounted passage asymptotic limits (eq. (11)) | Formalized | `InhomogeneousArm.discount_limit_subcritical`, `InhomogeneousArm.discount_limit_supercritical` (`DiscountOccupation.lean`) |
| 22 | `prop:last-switch` (L935) — Convergent last-switch resolvent series (eq. (12)) | Formalized | `stationary_last_switch_identity` (`DiscountOccupation.lean`) |
| 23 | `prop:occupation` (L954) — Stationary wrong-arm occupation lower bound (eq. (13)) | Formalized | `wrong_arm_occupation_one_side`, `wrong_arm_occupation_bound` (`DiscountOccupation.lean`) |
| 24 | `thm:sharp` (L998) — Sharp tradeoff `J(χ)` for symmetric sign-decoded counters (eq. (14)) | Formalized | `SymmetricCounter.kernel_state_order`, `SymmetricCounter.kernel_sign_order`, `SymmetricCounter.StationaryLaw.edge_cut_balance`, `SymmetricCounter.StationaryLaw.stationary_tail_order`, `SymmetricCounter.StationaryLaw.prefix_barrier_bound`, `SymmetricCounter.StationaryLaw.barrier_occupation_bridge`, `sharp_sign_counter_uniform`, `sharp_sign_counter_tradeoff`, `sharp_sign_counter_supercritical` (`SignCounters.lean`) |
| 25 | `cor:bd` (L1099) — Restricted fixed-tolerance state frontier `2 / b_ε` | Formalized (given `eB ~ r L / D`) | `sign_counter_frontier_lower`, `sign_counter_frontier_upper` (`SignCounters.lean`) |
| 26 | `rem:numerics` (L1121) — Numerical optimization remark on open frontier | Outside Lean scope (empirical numerical experiment; not used in any proof) | — |
| 27 | `prop:HCreset` (L1220) — Reset-kernel reduction to static Hellman–Cover bound | Partial (exact algebraic reset-kernel translation & error identity formalized; external 1970 static Hellman–Cover theorem not re-proved) | `reset_kernel_translation` (`MainTheorems.lean`) |
| 28 | `prop:horizon` (L1256) — Fixed-parameter geometric-horizon equivalence `lim_{h ↓ 0} E_m(h) = e_m(r, η)` | Outside Lean scope | — |

---

## 2. Exact rational fixtures (`FiniteExamples.lean` vs `checks/*.py`)

| Python check script | Exact rational fixture | Lean declaration (`FiniteExamples.lean`) |
|---|---|---|
| `checks/check_bsc_gain.py` (L24–33) | 3-state randomized stationary device (`η = 1/4, r = 1/10`), `e = 23/94`, `r + ρ e = 139/470` | `threeStateFixture`, `threeStateFixture_mapError` |
| `checks/check_bsc_gain.py` (L14–23) | Concrete BSC call-gain identity at `η = 1/4, v = 3/10, t = 1/2` (gain `1/40`, kernel `1/6`) | `bsc_gain_concrete_ex` |
| `checks/check_memory_discount.py` (L47–68) | Regular (`v_1 = 3/5`: `T_1 = 20/9, D_1 = 70/37`) and singular (`v_1 = 10⁻⁶`: `T_1 = 4000000/3, D_1 = 14000000/2000009`) 1-state arms at `r = 1/7` | `discount_one_state_regular_ex`, `discount_one_state_singular_ex` |
| `checks/check_counter.py` (L49–53) | `n = 1` saturating counter (`η = 1/5, λ = 1`): `e_0 = 1/7`, `G_+ = (25/14, 5/7, 0)` | `saturating_counter_n1_ex` |

---

## 3. Explicit scope boundaries (items outside Lean scope)

The following components of `paper/main.tex` are intentionally **not** formalized in `lean/` and are stated honestly here:

1. **Infinite-past causal Bayes filter (`prop:bayes`, measure-theoretic construction):** Constructing the two-sided stationary hidden-Markov process on `ℤ`, the infinite-past causal Bayes posterior `θ_t = Pr(S_t = 1 | O_{-∞:t})`, its martingale convergence, and the infinite-memory full-filter lower bound `e_B(r) ~ r L / D` is left outside Lean scope. The finite-state area lower bound (`finite_state_bayes_scale_lower`) and the saturating-counter upper bound (`CounterParam.counter_asymptotic_error_bound`) are formalized, and all asymptotic frontier theorems take any benchmark function `eB : ℝ → ℝ` satisfying `eB(r) / (r L / D) → 1` as an explicit hypothesis.
2. **Stationary law existence / coalescing-block causal realization (`prop:counter`, `prop:random-counter`):** Existence and uniqueness of the stationary distribution of a finite irreducible Markov chain (Perron–Frobenius) and causal measurability from the infinite past via coalescing blocks are not re-proved in Lean. Instead, the counter upper-bound theorems (`counter_stationary_error_bound`, `counter_asymptotic_error_bound`, `universal_upper_witness`, `sign_counter_frontier_upper`, `competitive_counter_above_inv_a`) quantify universally over *every* stationary joint law `(μP, μM)` of the explicit finite-state counter kernels.
3. **Compact attainment of `e_m(r, η)` (`lem:attain`):** Compactness of the space of finite-state stochastic kernels and stationary pairs is not formalized. All lower-bound theorems instead quantify universally over all feasible `StationaryDevice c r m` instances directly, avoiding any dependence on attainment.
4. **Classical static Hellman–Cover theorem (`prop:HCreset` external citation):** The static finite-memory hypothesis-testing lower bound of Hellman and Cover (1970), `P_error ≥ (1 + R^{m-1})⁻¹`, is not re-proved. `reset_kernel_translation` formalizes the paper's complete algebraic reduction (`π_s = f_s Q_s`, `f_s = 2r μ + ρ f_s Q_s`, stationarity under the static reset kernel `Q'_s`, and `(1/2) ∑ min(f_0, f_1) = r + ρ e`), and `floor_from_hellman_cover` derives Proposition 12's exact logarithmic refinement from that inequality as an explicit hypothesis. The asymptotic `1 / a` floor (`large_tolerance_outer_endpoint`) and divergence below `1 / a` (`competitive_divergence_below_inv_a`) are proved unconditionally via Lemma 15 (`point_certificate_covering_inequality`).
5. **Fixed-parameter geometric-horizon equivalence (`prop:horizon`, Appendix A.2):** Uses sequential compactness of finite kernel-occupation pairs and Abel-mean convergence on irreducible periodic classes for fixed `(r, η, m)`.
6. **Numerical experiments (`rem:numerics`, `checks/check_thresholds.py`):** Floating-point bisection and multistart local optimization over small automata are empirical supplements outside formal proof scope.

---

## 4. Module map

| File | Role |
|---|---|
| `lean/RareSwitchingTracking/Parameters.lean` | `Channel` parameters (`p, q, d, R, a, D`), `logScale`, `psi`, `Gamma`, `Upsilon`, `J`, Jensen & monotonicity helpers |
| `lean/RareSwitchingTracking/PosteriorCover.lean` | `logit`, `sigmoid`, `bscKernel`, explicit `C¹` antiderivative, `StationaryDevice`, Lemma 4, Corollary 5, finite-state area bound |
| `lean/RareSwitchingTracking/FrontierCurves.lean` | `bEps` (Prop. 11), `zEps` (Prop. 13), Lemma 14 (`Υ`, `ζ_η`, `ϰ_η`, `ε_η^*`, `Υ_*`, `b̂_ε`), Lemma 15, Lemma 18 (`J'' > 0`) |
| `lean/RareSwitchingTracking/CounterWitness.lean` | `CounterParam`, detailed balance, frozen error, explicit Poisson solution & range bounds, switching identity, Props. 6 & 10 |
| `lean/RareSwitchingTracking/ArmPassage.lean` | `InhomogeneousArm`, interval expansion (eq. 8), window Jensen (eq. 9), subcritical/supercritical & homogeneous sharpness (Thm. 19) |
| `lean/RareSwitchingTracking/DiscountOccupation.lean` | Constructive Thomas solver for `discountTime`, Lemma 20, Cor. 21, Prop. 22 (`HasSum`), Prop. 23 |
| `lean/RareSwitchingTracking/SignCounters.lean` | `SymmetricCounter`, kernel order, cut balance, tail dominance via discrete max principle, barrier bridge, Thm. 24, Thm. 2 / Cor. 25 |
| `lean/RareSwitchingTracking/MainTheorems.lean` | Finite-state Prop. 7, Thm. 1, Cor. 8, Prop. 13, Thm. 3, Cor. 16, Prop. 27 algebraic translation, Prop. 12, Prop. 17 |
| `lean/RareSwitchingTracking/FiniteExamples.lean` | Kernel-checked rational fixtures cross-checked against `checks/*.py` (zero `native_decide`) |
| `lean/RareSwitchingTracking.lean` | Imports all nine proof modules |
| `lean/CheckAxioms.lean` | Prints the axioms of 66 declarations |

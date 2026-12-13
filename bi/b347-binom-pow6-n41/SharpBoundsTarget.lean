import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.NatFactorial

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b347-binom-pow6-n41/ (exclude .lake/) -/


namespace SharpBounds

/-- Binomial 6th-Power Sum Σ C(41, k)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (41 + 1), (((Nat.choose 41 k) : ℝ) ^ 6))

private noncomputable def summand (j : ℕ) : ℝ := ((Nat.choose 41 j : ℝ)^6)

private theorem pref_0 : (Finset.range 0).sum summand = 0 := by rw [Finset.range_zero, Finset.sum_empty]

private theorem pref_4 : (Finset.range 4).sum summand = 1467382441696082190104242 := by
  rw [Finset.sum_range_succ summand 3, Finset.sum_range_succ summand 2, Finset.sum_range_succ summand 1, Finset.sum_range_succ summand 0, pref_0]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_8 : (Finset.range 8).sum summand = 129130996100644020299747444491263388189776690 := by
  rw [Finset.sum_range_succ summand 7, Finset.sum_range_succ summand 6, Finset.sum_range_succ summand 5, Finset.sum_range_succ summand 4, pref_4]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_12 : (Finset.range 12).sum summand = 996656804135964774163889042593940684553397549462577793108 := by
  rw [Finset.sum_range_succ summand 11, Finset.sum_range_succ summand 10, Finset.sum_range_succ summand 9, Finset.sum_range_succ summand 8, pref_8]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_16 : (Finset.range 16).sum summand = 67087520098503486359551408010914057088762493037124092606783211604 := by
  rw [Finset.sum_range_succ summand 15, Finset.sum_range_succ summand 14, Finset.sum_range_succ summand 13, Finset.sum_range_succ summand 12, pref_12]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_20 : (Finset.range 20).sum summand = 296052948627774790326744219356904317524959254013709950212506823093460 := by
  rw [Finset.sum_range_succ summand 19, Finset.sum_range_succ summand 18, Finset.sum_range_succ summand 17, Finset.sum_range_succ summand 16, pref_16]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_24 : (Finset.range 24).sum summand = 1338670340760342761090093465349637361275855556909768459357487431093460 := by
  rw [Finset.sum_range_succ summand 23, Finset.sum_range_succ summand 22, Finset.sum_range_succ summand 21, Finset.sum_range_succ summand 20, pref_20]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_28 : (Finset.range 28).sum summand = 1352068736718808804522855196143833104595136539173798472887685596393812 := by
  rw [Finset.sum_range_succ summand 27, Finset.sum_range_succ summand 26, Finset.sum_range_succ summand 25, Finset.sum_range_succ summand 24, pref_24]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_32 : (Finset.range 32).sum summand = 1352068766888510006890392791925411464388605390160678156906034486128980 := by
  rw [Finset.sum_range_succ summand 31, Finset.sum_range_succ summand 30, Finset.sum_range_succ summand 29, Finset.sum_range_succ summand 28, pref_28]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_36 : (Finset.range 36).sum summand = 1352068766888510008740272872265425945841831748976495998094462872567414 := by
  rw [Finset.sum_range_succ summand 35, Finset.sum_range_succ summand 34, Finset.sum_range_succ summand 33, Finset.sum_range_succ summand 32, pref_32]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_40 : (Finset.range 40).sum summand = 1352068766888510008740272872265426122965999668585096718049989504082678 := by
  rw [Finset.sum_range_succ summand 39, Finset.sum_range_succ summand 38, Finset.sum_range_succ summand 37, Finset.sum_range_succ summand 36, pref_36]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_42 : (Finset.range 42).sum summand = 1352068766888510008740272872265426122965999668585096718049994254186920 := by
  rw [Finset.sum_range_succ summand 41, Finset.sum_range_succ summand 40, pref_40]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

theorem target_bound : target_pred (1352068766888510008740272872265426122965999668585096718049994254186920) := by
  change (1352068766888510008740272872265426122965999668585096718049994254186920 : ℝ) ≤ (Finset.range 42).sum summand
  exact le_of_eq pref_42.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

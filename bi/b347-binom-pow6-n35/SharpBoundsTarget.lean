import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.NatFactorial

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b347-binom-pow6-n35/ (exclude .lake/) -/


namespace SharpBounds

/-- Binomial 6th-Power Sum Σ C(35, k)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (35 + 1), (((Nat.choose 35 k) : ℝ) ^ 6))

private noncomputable def summand (j : ℕ) : ℝ := ((Nat.choose 35 j : ℝ)^6)

private theorem pref_0 : (Finset.range 0).sum summand = 0 := by rw [Finset.range_zero, Finset.sum_empty]

private theorem pref_4 : (Finset.range 4).sum summand = 78606444067241196421876 := by
  rw [Finset.sum_range_succ summand 3, Finset.sum_range_succ summand 2, Finset.sum_range_succ summand 1, Finset.sum_range_succ summand 0, pref_0]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_8 : (Finset.range 8).sum summand = 92481237593262997122856720101086040326900 := by
  rw [Finset.sum_range_succ summand 7, Finset.sum_range_succ summand 6, Finset.sum_range_succ summand 5, Finset.sum_range_succ summand 4, pref_4]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_12 : (Finset.range 12).sum summand = 5313463492614117412142998749803717180760126870897396 := by
  rw [Finset.sum_range_succ summand 11, Finset.sum_range_succ summand 10, Finset.sum_range_succ summand 9, Finset.sum_range_succ summand 8, pref_8]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_16 : (Finset.range 16).sum summand = 1340562551962426151837077636715248490832197818004886897396 := by
  rw [Finset.sum_range_succ summand 15, Finset.sum_range_succ summand 14, Finset.sum_range_succ summand 13, Finset.sum_range_succ summand 12, pref_12]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_20 : (Finset.range 20).sum summand = 27754071544691514152396470013558746303730868788317386897396 := by
  rw [Finset.sum_range_succ summand 19, Finset.sum_range_succ summand 18, Finset.sum_range_succ summand 17, Finset.sum_range_succ summand 16, pref_16]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_24 : (Finset.range 24).sum summand = 29094628783190447690116135507275244990845885846195402897396 := by
  rw [Finset.sum_range_succ summand 23, Finset.sum_range_succ summand 22, Finset.sum_range_succ summand 21, Finset.sum_range_succ summand 20, pref_20]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_28 : (Finset.range 28).sum summand = 29094634096653940211752310057010997671706346505236233467892 := by
  rw [Finset.sum_range_succ summand 27, Finset.sum_range_succ summand 26, Finset.sum_range_succ summand 25, Finset.sum_range_succ summand 24, pref_24]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_32 : (Finset.range 32).sum summand = 29094634096653940304233547650273994715956622539081077372916 := by
  rw [Finset.sum_range_succ summand 31, Finset.sum_range_succ summand 30, Finset.sum_range_succ summand 29, Finset.sum_range_succ summand 28, pref_28]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_36 : (Finset.range 36).sum summand = 29094634096653940304233547650273994794563066606322273794792 := by
  rw [Finset.sum_range_succ summand 35, Finset.sum_range_succ summand 34, Finset.sum_range_succ summand 33, Finset.sum_range_succ summand 32, pref_32]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

theorem target_bound : target_pred (29094634096653940304233547650273994794563066606322273794792) := by
  change (29094634096653940304233547650273994794563066606322273794792 : ℝ) ≤ (Finset.range 36).sum summand
  exact le_of_eq pref_36.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

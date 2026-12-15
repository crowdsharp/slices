import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.NatFactorial

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b347-binom-pow6-n47/ (exclude .lake/) -/


namespace SharpBounds

/-- Binomial 6th-Power Sum Σ C(47, k)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (47 + 1), (((Nat.choose 47 k) : ℝ) ^ 6))

private noncomputable def summand (j : ℕ) : ℝ := ((Nat.choose 47 j : ℝ)^6)

private theorem pref_0 : (Finset.range 0).sum summand = 0 := by rw [Finset.range_zero, Finset.sum_empty]

private theorem pref_4 : (Finset.range 4).sum summand = 18176144060714438927798436 := by
  rw [Finset.sum_range_succ summand 3, Finset.sum_range_succ summand 2, Finset.sum_range_succ summand 1, Finset.sum_range_succ summand 0, pref_0]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_8 : (Finset.range 8).sum summand = 61881728094614595245853080417168688813970436712 := by
  rw [Finset.sum_range_succ summand 7, Finset.sum_range_succ summand 6, Finset.sum_range_succ summand 5, Finset.sum_range_succ summand 4, pref_4]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_12 : (Finset.range 12).sum summand = 27935726200668249015153880808669852404747740979005261830214732 := by
  rw [Finset.sum_range_succ summand 11, Finset.sum_range_succ summand 10, Finset.sum_range_succ summand 9, Finset.sum_range_succ summand 8, pref_8]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_16 : (Finset.range 16).sum summand = 181890221958626912928523563237872367495803953542052827232405624648448784 := by
  rw [Finset.sum_range_succ summand 15, Finset.sum_range_succ summand 14, Finset.sum_range_succ summand 13, Finset.sum_range_succ summand 12, pref_12]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_20 : (Finset.range 20).sum summand = 124501529000242489411721707230681929603971987872351097312216850116733768608784 := by
  rw [Finset.sum_range_succ summand 19, Finset.sum_range_succ summand 18, Finset.sum_range_succ summand 17, Finset.sum_range_succ summand 16, pref_16]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_24 : (Finset.range 24).sum summand = 33126445753274981979309798873355923298223491126829081614004806019427987686376720 := by
  rw [Finset.sum_range_succ summand 23, Finset.sum_range_succ summand 22, Finset.sum_range_succ summand 21, Finset.sum_range_succ summand 20, pref_20]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_28 : (Finset.range 28).sum summand = 66128389977549721469207876039481164666843010265785812130697395188739241604144656 := by
  rw [Finset.sum_range_succ summand 27, Finset.sum_range_succ summand 26, Finset.sum_range_succ summand 25, Finset.sum_range_succ summand 24, pref_24]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_32 : (Finset.range 32).sum summand = 66252891324659741999992684818188283358574614757854209685956784806450350724304656 := by
  rw [Finset.sum_range_succ summand 31, Finset.sum_range_succ summand 30, Finset.sum_range_succ summand 29, Finset.sum_range_succ summand 28, pref_28]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_36 : (Finset.range 36).sum summand = 66252891506549963930683871546043597581293101444988310823261871059850713542538708 := by
  rw [Finset.sum_range_succ summand 35, Finset.sum_range_succ summand 34, Finset.sum_range_succ summand 33, Finset.sum_range_succ summand 32, pref_32]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_40 : (Finset.range 40).sum summand = 66252891506549963958619597746711784714718887639062917374929194870167161402316728 := by
  rw [Finset.sum_range_succ summand 39, Finset.sum_range_succ summand 38, Finset.sum_range_succ summand 37, Finset.sum_range_succ summand 36, pref_36]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_44 : (Finset.range 44).sum summand = 66252891506549963958619597746711846596446982253658163209833467978141536444955004 := by
  rw [Finset.sum_range_succ summand 43, Finset.sum_range_succ summand 42, Finset.sum_range_succ summand 41, Finset.sum_range_succ summand 40, pref_40]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_48 : (Finset.range 48).sum summand = 66252891506549963958619597746711846596446982253658163228009612038855975372753440 := by
  rw [Finset.sum_range_succ summand 47, Finset.sum_range_succ summand 46, Finset.sum_range_succ summand 45, Finset.sum_range_succ summand 44, pref_44]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

theorem target_bound : target_pred (66252891506549963958619597746711846596446982253658163228009612038855975372753440) := by
  change (66252891506549963958619597746711846596446982253658163228009612038855975372753440 : ℝ) ≤ (Finset.range 48).sum summand
  exact le_of_eq pref_48.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

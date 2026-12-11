import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sm/b39-smallest-odd-semiperfect-945-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Smallest Odd Semiperfect (Pseudoperfect) Integer n ≤ C (Eliminating 945 From Odd Weird Numbers) (`min{n odd >= 3 : exists S subseteq properDivisors(n), sum_{d in S} d = n} <= C  (1575 -> sharp 945)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ n % 2 = 1 ∧ (∃ S : Finset ℕ, S ⊆ (Finset.Icc 1 (n - 1)).filter (fun d => d ∣ n) ∧ S.sum id = n) ∧ (n : ℝ) ≤ C

set_option maxRecDepth 5000

open Finset

theorem target_bound : target_pred (945) := by
  refine ⟨945,by decide,by decide,⟨{1,9,21,27,35,45,63,105,135,189,315}, ?_,?_⟩,by norm_num⟩
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_filter.mpr ⟨by norm_num [mem_Icc], by decide⟩
  · decide +kernel

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

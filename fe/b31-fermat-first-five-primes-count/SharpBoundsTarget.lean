/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b31-fermat-first-five-primes-count/ (exclude .lake/) -/

import Mathlib.NumberTheory.Fermat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Certified count `≥ C` of Fermat primes `F_n = 2^{2^n} + 1` with `n ≤ 4` (`C = 5` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.range 5).filter (fun n => Nat.Prime (2 ^ (2 ^ n) + 1))).card : ℝ)

theorem target_bound : target_pred 5 := by
  unfold target_pred
  change ((5 : ℕ) : ℝ) ≤ (_ : ℝ)
  apply Nat.cast_le.mpr
  have hall (n : ℕ) (hn : n ∈ Finset.range 5) : Nat.Prime (2 ^ (2 ^ n) + 1) := by
    have h := Finset.mem_range.mp hn
    interval_cases n <;> norm_num
  rw [Finset.filter_true_of_mem hall, Finset.card_range]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

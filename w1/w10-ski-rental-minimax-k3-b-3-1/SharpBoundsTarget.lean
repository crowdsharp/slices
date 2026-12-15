import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-ski-rental-minimax-k3-b-3-1/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-ski-rental-minimax-k3-b-3-1` — Online Algorithms · Randomized Ski-Rental):
    Randomized Ski-Rental Exact Minimax Competitive Ratio at Buy-to-Rent Threshold B = 3.
    Karlin–Manasse–McGeoch–Owicki (1994) exact randomized competitive ratio C* = 27/19 (≈ 1.42105) for fractional buy-to-rent cost B = 3 ∈ (2, 3], strictly beating deterministic competitive bound 2. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ p : Fin 3 → ℝ,
    (∀ i : Fin 3, 0 ≤ p i) ∧ (∑ i : Fin 3, p i) = 1 ∧
    (∀ d ∈ Finset.Icc 1 2,
      (∑ i : Fin 3, p i * (if (i : ℕ) < d then ((i : ℝ) + (3 : ℝ)) else (d : ℝ))) ≤ C * (d : ℝ)) ∧
    (∑ i : Fin 3, p i * ((i : ℝ) + (3 : ℝ))) ≤ C * (3 : ℝ)

theorem target_bound : target_pred (27/19) := by
  let p : Fin 3 → ℝ := ![4/19, 6/19, 9/19]
  refine ⟨by norm_num, p, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [p]
  · norm_num [Fin.sum_univ_succ, p]
  · intro d hd
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hd
    interval_cases d <;> norm_num [Fin.sum_univ_succ, p]
  · norm_num [Fin.sum_univ_succ, p]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

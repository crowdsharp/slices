import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Simproc.Factors

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under na/b33-nagell-ricci-cubic-squarefree-density-pos/ (exclude .lake/) -/


namespace SharpBounds

/-- Squarefree Values of n³ + 2 Up to N = 100 (Nagell–Erdős Cubic Benchmark) (`#{1 <= n <= 100 : Squarefree (n^3 + 2)} = C = 94`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 100).filter (fun n => Squarefree (n ^ 3 + 2))).card : ℝ) = C

private def badIndices : List ℕ := [22, 47, 48, 72, 94, 97]

private theorem squarefreeChunk1 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) :
    Squarefree (n ^ 3 + 2) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk21 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) :
    Squarefree (n ^ 3 + 2) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk41 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) :
    Squarefree (n ^ 3 + 2) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk61 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) :
    Squarefree (n ^ 3 + 2) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk81 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) :
    Squarefree (n ^ 3 + 2) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeInInterval (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 100) :
    Squarefree (n ^ 3 + 2) ↔ n ∉ badIndices := by
  by_cases h20 : n ≤ 20
  · exact squarefreeChunk1 n (by omega) h20
  by_cases h40 : n ≤ 40
  · exact squarefreeChunk21 n (by omega) h40
  by_cases h60 : n ≤ 60
  · exact squarefreeChunk41 n (by omega) h60
  by_cases h80 : n ≤ 80
  · exact squarefreeChunk61 n (by omega) h80
  exact squarefreeChunk81 n (by omega) hhi

theorem target_bound : target_pred (94) := by
  have hfilter : (Finset.Icc 1 100).filter (fun n => Squarefree (n ^ 3 + 2)) =
      (Finset.Icc 1 100).filter (fun n => n ∉ badIndices) := by
    apply Finset.filter_congr
    intro n hn
    exact squarefreeInInterval n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  have hcard : ((Finset.Icc 1 100).filter (fun n => n ∉ badIndices)).card = 94 := by
    decide +kernel
  unfold target_pred
  rw [hfilter, hcard]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

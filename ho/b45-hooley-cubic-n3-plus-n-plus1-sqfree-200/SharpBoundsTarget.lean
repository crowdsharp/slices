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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ho/b45-hooley-cubic-n3-plus-n-plus1-sqfree-200/ (exclude .lake/) -/


namespace SharpBounds

/-- Hooley Cubic Squarefree Count #{1 ≤ n ≤ 200 : Squarefree(n³ + n + 1)} ≥ C (Exact 174 of 200) (`|{1 <= n <= 200 : Squarefree(n^3 + n + 1)}| >= C  (165 -> sharp 174)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => Squarefree (n ^ 3 + n + 1))).card : ℕ) : ℝ)

private def badIndices : List ℕ := [7, 16, 25, 34, 43, 52, 57, 61, 70, 72, 79, 88, 89, 97, 106, 115, 124, 133, 142, 151, 160, 167, 169, 178, 187, 196]

private theorem squarefreeChunk1 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk21 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk41 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk61 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk81 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk101 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk121 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk141 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk161 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeChunk181 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  interval_cases n <;>
    norm_num [badIndices, Nat.squarefree_iff_nodup_primeFactorsList, Nat.primeFactorsList_ofNat]

private theorem squarefreeInInterval (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 200) :
    Squarefree (n ^ 3 + n + 1) ↔ n ∉ badIndices := by
  by_cases h20 : n ≤ 20
  · exact squarefreeChunk1 n (by omega) h20
  by_cases h40 : n ≤ 40
  · exact squarefreeChunk21 n (by omega) h40
  by_cases h60 : n ≤ 60
  · exact squarefreeChunk41 n (by omega) h60
  by_cases h80 : n ≤ 80
  · exact squarefreeChunk61 n (by omega) h80
  by_cases h100 : n ≤ 100
  · exact squarefreeChunk81 n (by omega) h100
  by_cases h120 : n ≤ 120
  · exact squarefreeChunk101 n (by omega) h120
  by_cases h140 : n ≤ 140
  · exact squarefreeChunk121 n (by omega) h140
  by_cases h160 : n ≤ 160
  · exact squarefreeChunk141 n (by omega) h160
  by_cases h180 : n ≤ 180
  · exact squarefreeChunk161 n (by omega) h180
  exact squarefreeChunk181 n (by omega) hhi

theorem target_bound : target_pred (174) := by
  have hfilter : (Finset.Icc 1 200).filter (fun n => Squarefree (n ^ 3 + n + 1)) =
      (Finset.Icc 1 200).filter (fun n => n ∉ badIndices) := by
    apply Finset.filter_congr
    intro n hn
    exact squarefreeInInterval n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  have hcard : ((Finset.Icc 1 200).filter (fun n => n ∉ badIndices)).card = 174 := by
    decide +kernel
  unfold target_pred
  rw [hfilter, hcard]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

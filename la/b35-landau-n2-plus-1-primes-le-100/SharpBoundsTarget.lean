module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b35-landau-n2-plus-1-primes-le-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Count of Integers 1 ≤ n ≤ 100 for Which n² + 1 Is Prime (Hardy–Littlewood Conjecture E Benchmark) (`#{1 <= n <= 100 : Prime (n^2 + 1)} = C = 19`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 100).filter (fun n => Nat.Prime (n ^ 2 + 1))).card : ℝ) = C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (19) := by
  unfold target_pred
  let S : Finset ℕ := {1, 2, 4, 6, 10, 14, 16, 20, 24, 26, 36, 40, 54, 56, 66, 74, 84, 90, 94}
  have incl : S ⊆ (Finset.Icc 1 100).filter (fun n : ℕ => Nat.Prime (n^2+1)) := by
    intro n hn
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc,Finset.mem_range], by norm_num⟩
  have hc : S.card = 19 := by decide
  have out : (Finset.Icc 1 100).filter (fun n : ℕ => Nat.Prime (n^2+1)) ⊆ S := by
    intro n hn
    obtain ⟨h, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
    interval_cases n <;> first | decide | norm_num at hp
  rw [Finset.Subset.antisymm out incl, hc]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

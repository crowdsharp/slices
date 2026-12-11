module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/nt/b90-nth-prime-50-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact 50-th Prime Upper Bound p_{50} ≤ C (Exact 229) (Exact value of the 50-th prime p_50 = 229). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((Nat.nth Nat.Prime 49 : ℕ) : ℝ) ≤ C ∧
  Nat.Prime (Nat.nth Nat.Prime 49)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (229) := by
  unfold target_pred
  let s : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229}
  have hs : s ⊆ (Finset.range 230).filter Nat.Prime := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_range, Finset.mem_filter]
  have hc : s.card = 50 := by decide
  have hcnt : 49 < Nat.count Nat.Prime 230 := by
    rw [Nat.count_eq_card_filter_range]
    have h := Finset.card_le_card hs
    rw [hc] at h
    exact lt_of_lt_of_le (by norm_num : 49 < 50) h
  have hp := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hcnt
  have hle : Nat.nth Nat.Prime 49 ≤ 229 := Nat.le_of_lt_succ hp
  have hreal : (Nat.nth Nat.Prime 49 : ℝ) ≤ (229 : ℝ) := by exact_mod_cast hle
  exact ⟨le_trans hreal (by norm_num), Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

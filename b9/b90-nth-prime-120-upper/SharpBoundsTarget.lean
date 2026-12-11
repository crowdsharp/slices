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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/nt/b90-nth-prime-120-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact 120-th Prime Upper Bound p_{120} ≤ C (Exact 659) (Exact value of the 120-th prime p_120 = 659). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((Nat.nth Nat.Prime 119 : ℕ) : ℝ) ≤ C ∧
  Nat.Prime (Nat.nth Nat.Prime 119)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (659) := by
  unfold target_pred
  let s : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659}
  have hs : s ⊆ (Finset.range 660).filter Nat.Prime := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_range, Finset.mem_filter]
  have hc : s.card = 120 := by decide
  have hcnt : 119 < Nat.count Nat.Prime 660 := by
    rw [Nat.count_eq_card_filter_range]
    have h := Finset.card_le_card hs
    rw [hc] at h
    exact lt_of_lt_of_le (by norm_num : 119 < 120) h
  have hp := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hcnt
  have hle : Nat.nth Nat.Prime 119 ≤ 659 := Nat.le_of_lt_succ hp
  have hreal : (Nat.nth Nat.Prime 119 : ℝ) ≤ (659 : ℝ) := by exact_mod_cast hle
  exact ⟨le_trans hreal (by norm_num), Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b57-partition-odd-distinct/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Euler's Odd = Distinct Partition Theorem:
    for every `n : ℕ`, `|odd partitions of n| ≤ C · |distinct partitions of n|` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ,
    ((Finset.univ.filter (fun p : Nat.Partition n => ∀ x ∈ p.parts, Odd x)).card : ℝ) ≤
      C * ((Finset.univ.filter (fun p : Nat.Partition n => p.parts.Nodup)).card : ℝ)

theorem target_bound : target_pred 1 := by
  intro n
  have ho : (Finset.univ.filter (fun p : Nat.Partition n => ∀ x ∈ p.parts, Odd x)) =
      Nat.Partition.odds n := by
    ext p
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.not_even_iff_odd]
  have hd : (Finset.univ.filter (fun p : Nat.Partition n => p.parts.Nodup)) =
      Nat.Partition.distincts n := by
    ext p
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ho, hd, one_mul, Nat.Partition.card_odds_eq_card_distincts]

#print axioms target_bound

end SharpBounds

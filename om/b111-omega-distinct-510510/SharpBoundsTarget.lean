module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/om/b111-omega-distinct-510510/ (exclude .lake/) -/


namespace SharpBounds

/-- Distinct Prime Factor Count ω(510510) ≥ C (Exact 7) (Exact distinct prime divisor count at n = 510510). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((510510 : ℕ).primeFactors.card : ℕ) : ℝ)

theorem target_bound : target_pred (7) := by
  unfold target_pred
  let witness : Finset ℕ := {2, 3, 5, 7, 11, 13, 17}
  have hw : witness.card = 7 := by decide
  have hs : witness ⊆ (510510 : ℕ).primeFactors := by
    intro p hp
    simp only [witness, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Nat.mem_primeFactors]
  have hn : 7 ≤ (510510 : ℕ).primeFactors.card := by
    simpa only [hw] using Finset.card_le_card hs
  have hr : (7 : ℝ) ≤ ((510510 : ℕ).primeFactors.card : ℝ) := by exact_mod_cast hn
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

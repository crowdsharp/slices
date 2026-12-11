import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ki/b76-kissing-number-2d/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal norm-1 vectors in the hexagonal `A₂` lattice `a^2 + a*b + b^2 = 1`: `6 ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (ℤ × ℤ),
    (∀ p, p ∈ S ↔ -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1) →
    C ≤ (S.card : ℝ)

theorem target_bound : target_pred (6) := by
  intro S hS
  let L : Finset (ℤ × ℤ) := {(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)}
  have hcard : L.card=6 := by decide
  have hs : L ⊆ S := by
    intro p hp
    apply (hS p).2
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h6 := Finset.card_le_card hs
  rw [hcard] at h6
  exact_mod_cast h6

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

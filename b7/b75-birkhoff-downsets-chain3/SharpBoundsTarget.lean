module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b75-birkhoff-downsets-chain3/ (exclude .lake/) -/


namespace SharpBounds

/-- Number of down-sets (order ideals) of `Fin 3` is `4 ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Finset (Fin 3)),
    (∀ I, I ∈ S ↔ ∀ a b : Fin 3, a ≤ b → b ∈ I → a ∈ I) → C ≤ (S.card : ℝ)

theorem target_bound : target_pred (4) := by
  unfold target_pred
  intro S hS
  let s : Finset (Finset (Fin 3)) := {∅, {0}, {0, 1}, Finset.univ}
  have hs : s ⊆ S := by
    intro I hI
    apply (hS I).mpr
    clear hS
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> intro a b hab hb <;>
      fin_cases a <;> fin_cases b <;> simp_all [Fin.le_def]
  have hcard : s.card = 4 := by decide
  have hl : 4 ≤ S.card := by simpa only [hcard] using Finset.card_le_card hs
  exact_mod_cast hl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

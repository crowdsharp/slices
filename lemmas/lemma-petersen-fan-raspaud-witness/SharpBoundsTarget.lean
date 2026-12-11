import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Petersen Snark Fan–Raspaud Witness: Although Petersen Is Not 3-Edge-Colorable, It Admits 3 Perfect Matchings With Empty Triple Intersection! (`lemma-petersen-fan-raspaud-witness`): Even though the Petersen graph is a snark (chromatic index 4, so no 3 pairwise-disjoint 1-factors exist!), it has 6 distinct 1-factors (1 all-spokes + 5 single-spoke 1-factors), and choosing 3 single-spoke 1-factors leaves M₁ ∩ M₂ ∩ M₃ = ∅! -/
def lemma_petersen_fan_raspaud_witness_spec : Prop :=
  let adj : Fin 10 → Fin 10 → Bool := fun u v =>
    let a := u.val; let b := v.val
    (a < 5 ∧ b < 5 ∧ ((a + 1) % 5 == b ∨ (b + 1) % 5 == a)) ||
    (5 ≤ a ∧ 5 ≤ b ∧ (((a - 5 + 2) % 5 == b - 5) ∨ ((b - 5 + 2) % 5 == a - 5))) ||
    (a < 5 ∧ b == a + 5) || (b < 5 ∧ a == b + 5)
  ∃ σ₁ σ₂ σ₃ : Equiv.Perm (Fin 10),
    (∀ u : Fin 10, σ₁ (σ₁ u) = u ∧ adj u (σ₁ u) = true) ∧
    (∀ u : Fin 10, σ₂ (σ₂ u) = u ∧ adj u (σ₂ u) = true) ∧
    (∀ u : Fin 10, σ₃ (σ₃ u) = u ∧ adj u (σ₃ u) = true) ∧
    (∀ u : Fin 10, ¬ (σ₁ u = σ₂ u ∧ σ₂ u = σ₃ u))

theorem target_lemma : lemma_petersen_fan_raspaud_witness_spec := by
  let f0 : Fin 10 → Fin 10 := ![1, 0, 3, 2, 9, 7, 8, 5, 6, 4]
  have h0 : Function.Involutive f0 := by intro i; fin_cases i <;> rfl
  let f1 : Fin 10 → Fin 10 := ![1, 0, 7, 4, 3, 8, 9, 2, 5, 6]
  have h1 : Function.Involutive f1 := by intro i; fin_cases i <;> rfl
  let f2 : Fin 10 → Fin 10 := ![4, 2, 1, 8, 0, 7, 9, 5, 3, 6]
  have h2 : Function.Involutive f2 := by intro i; fin_cases i <;> rfl
  refine ⟨h0.toPerm f0, h1.toPerm f1, h2.toPerm f2, ?_, ?_, ?_, ?_⟩ <;> dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk,f0,f1,f2] <;> intro i <;> fin_cases i <;> decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

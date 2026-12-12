import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Rota Poset Möbius Inversion Formula: Generalizes inclusion-exclusion and arithmetic Möbius inversion to all locally finite posets. -/
noncomputable def lemma_b75_rota_mobius_inversion_spec : Prop :=
  ∀ (n : ℕ) (f : Finset (Fin n) → ℤ), let g := fun S : Finset (Fin n) => ∑ T ∈ S.powerset, f T; ∀ S : Finset (Fin n), f S = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * g T


end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

private theorem booleanInversion {α : Type*} [DecidableEq α]
    (s : Finset α) (f : Finset α → ℤ) :
    (∑ T ∈ s.powerset,(-1:ℤ)^(s.card-T.card)*(∑ U ∈ T.powerset,f U)) = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    calc
      _ = ∑ T ∈ s.powerset,(-1:ℤ)^(s.card-T.card)*
          (∑ U ∈ T.powerset,f (insert a U)) := by
        apply Finset.sum_congr rfl
        intro T hT
        have hts := Finset.mem_powerset.mp hT
        have hTa : a ∉ T := fun h => ha (hts h)
        have hcard := Finset.card_le_card hts
        rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hTa,
          show s.card+1-T.card = (s.card-T.card)+1 by omega,
          show s.card+1-(T.card+1)=s.card-T.card by omega,
          pow_succ,Finset.sum_powerset_insert hTa]
        ring
      _ = _ := ih (fun U => f (insert a U))

theorem target_lemma : lemma_b75_rota_mobius_inversion_spec := by
  intro n f
  dsimp
  intro S
  exact (booleanInversion S f).symm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

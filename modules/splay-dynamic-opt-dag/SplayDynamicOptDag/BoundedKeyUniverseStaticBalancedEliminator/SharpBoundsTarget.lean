import SplayDynamicOptDag.Specs

namespace SplayDynamicOptDag.BoundedKeyUniverseStaticBalancedEliminator

open Specs

theorem bounded_keys_arboral_ok : BoundedKeyUniverseStaticBalancedEliminatorSpec := by
  intro hoff K n m _ _ hkeys _
  refine ⟨fun _ _ => Finset.univ, fun _ _ _ _ => rfl, ?_⟩
  intro X
  have hgrid : (Finset.univ.filter
      (fun p : Fin n × Fin m => X p.2 = p.1 ∨ p.1 ∈ Finset.univ)) = Finset.univ := by simp
  change IsArborallySatisfied (Finset.univ.filter _) ∧
    ∀ Y : Finset (Fin n × Fin m), (∀ t, (X t, t) ∈ Y) → IsArborallySatisfied Y →
      (Finset.univ.filter _).card ≤ K * Y.card + K * n
  rw [hgrid]
  constructor
  · intro p _ q _ h₁ h₂
    refine ⟨(p.1, q.2), Finset.mem_univ _, ?_, ?_, min_le_left _ _, le_max_left _ _,
      min_le_right _ _, le_max_right _ _⟩
    · intro e
      exact h₂ (congrArg Prod.snd e).symm
    · intro e
      have he := congrArg Prod.fst e
      exact h₁ he
  · intro Y hcontains _
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul hkeys (hoff n m X Y hcontains)).trans (Nat.le_add_right _ _)

#print axioms bounded_keys_arboral_ok

end SplayDynamicOptDag.BoundedKeyUniverseStaticBalancedEliminator

import TwosatKromSccDag.Specs

namespace TwosatKromSccDag.SkewSymmetricContrapositiveWalkAdapter

theorem skew_symm_walk_ok : Specs.SkewSymmetricContrapositiveWalkAdapterSpec := by
  intro n m c₁ c₂ u v
  let neg : Fin n × Bool → Fin n × Bool := fun lit => (lit.1, !lit.2)
  let step : Fin n × Bool → Fin n × Bool → Prop :=
    fun a b => ∃ r : Fin m, (a = neg (c₁ r) ∧ b = c₂ r) ∨ (a = neg (c₂ r) ∧ b = c₁ r)
  change Relation.ReflTransGen step u v → Relation.ReflTransGen step (neg v) (neg u)
  have dual {a b} (h : step a b) : step (neg b) (neg a) := by
    rcases h with ⟨r, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨r, Or.inr ⟨rfl, by simp [neg]⟩⟩
    · exact ⟨r, Or.inl ⟨rfl, by simp [neg]⟩⟩
  intro h
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact (Relation.ReflTransGen.single (dual e)).trans ih

#print axioms skew_symm_walk_ok
end TwosatKromSccDag.SkewSymmetricContrapositiveWalkAdapter

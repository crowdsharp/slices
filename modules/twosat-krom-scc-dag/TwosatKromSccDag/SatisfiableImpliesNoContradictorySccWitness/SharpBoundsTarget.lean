import TwosatKromSccDag.Specs

namespace TwosatKromSccDag.SatisfiableImpliesNoContradictorySccWitness

theorem sat_no_contra_scc_ok : Specs.SatisfiableImpliesNoContradictorySccWitnessSpec := by
  unfold Specs.SatisfiableImpliesNoContradictorySccWitnessSpec
  intro n m c₁ c₂ neg evalLit step hsat
  obtain ⟨σ, hσ⟩ := hsat
  have hneg (a : Fin n × Bool) : evalLit σ (neg a) = true → evalLit σ a ≠ true := by
    obtain ⟨i, b⟩ := a
    cases h : σ i <;> cases b <;> simp [evalLit, neg, h]
  have edge {u v} (h : step u v) (hu : evalLit σ u = true) : evalLit σ v = true := by
    obtain ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact (hσ r).resolve_left (hneg _ hu)
    · exact (hσ r).resolve_right (hneg _ hu)
  have walk {u v} (h : Relation.ReflTransGen step u v)
      (hu : evalLit σ u = true) : evalLit σ v = true := by
    induction h with
    | refl => exact hu
    | tail _ h ih => exact edge h ih
  intro i ⟨h₁, h₂⟩
  cases h : σ i with
  | false =>
    have hw := walk h₂ (show evalLit σ (i, false) = true by simp [evalLit, h])
    simp [evalLit, h] at hw
  | true =>
    have hw := walk h₁ (show evalLit σ (i, true) = true by simp [evalLit, h])
    simp [evalLit, h] at hw

#print axioms sat_no_contra_scc_ok
end TwosatKromSccDag.SatisfiableImpliesNoContradictorySccWitness

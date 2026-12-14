import MarkovUniquenessDag.Specs

open scoped Classical

namespace MarkovUniquenessDag.StrictCoprimeBeyond100MarkovGate


theorem strict_beyond_100_markov_gate_ok : MarkovUniquenessDag.Specs.StrictCoprimeBeyond100MarkovGateSpec := by

  intro coprime singular prefixBound frontier x₁ y₁ x₂ y₂ z
    hx₁ hxy₁ hyz₁ hx₂ hxy₂ hyz₂ he₁ he₂
  have h₁ : Specs.IsOrderedMarkovTriple x₁ y₁ z := ⟨hx₁,hxy₁,hyz₁,he₁⟩
  have h₂ : Specs.IsOrderedMarkovTriple x₂ y₂ z := ⟨hx₂,hxy₂,hyz₂,he₂⟩
  by_cases hz : z ≤ 100
  · exact prefixBound x₁ y₁ x₂ y₂ z hz h₁ h₂
  · have hs₁ := (singular x₁ y₁ z h₁).1
    have hs₂ := (singular x₂ y₂ z h₂).1
    have hn₁ : ¬(x₁ = y₁ ∨ y₁ = z) := fun h => by rcases hs₁.mp h with h | h <;> omega
    have hn₂ : ¬(x₂ = y₂ ∨ y₂ = z) := fun h => by rcases hs₂.mp h with h | h <;> omega
    obtain ⟨_, hc₁, hc₁', _, _, hmod⟩ := coprime x₁ y₁ z h₁
    obtain ⟨_, hc₂, hc₂', _, _, _⟩ := coprime x₂ y₂ z h₂
    exact frontier x₁ y₁ x₂ y₂ z (by omega)
      (lt_of_le_of_ne hxy₁ (fun h => hn₁ (Or.inl h))) (lt_of_le_of_ne hyz₁ (fun h => hn₁ (Or.inr h)))
      (lt_of_le_of_ne hxy₂ (fun h => hn₂ (Or.inl h))) (lt_of_le_of_ne hyz₂ (fun h => hn₂ (Or.inr h)))
      hc₁ hc₁' hc₂ hc₂' hmod h₁ h₂


end MarkovUniquenessDag.StrictCoprimeBeyond100MarkovGate

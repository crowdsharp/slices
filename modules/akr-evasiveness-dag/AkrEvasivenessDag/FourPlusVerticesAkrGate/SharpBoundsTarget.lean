import AkrEvasivenessDag.Specs

open scoped Classical

namespace AkrEvasivenessDag.FourPlusVerticesAkrGate


theorem four_plus_akr_gate_ok : AkrEvasivenessDag.Specs.FourPlusVerticesAkrGateSpec := by
  intro _ _ small tail n P hn hnt hmono hsym d hd query verdict
  have hn' : ∃ G₀ G₁, Specs.IsSimpleBoolGraph n G₀ ∧ Specs.IsSimpleBoolGraph n G₁ ∧
      P G₀ = false ∧ P G₁ = true := by
    obtain ⟨G₀, G₁, hp, he₀, he₁⟩ := hnt
    exact ⟨G₀, G₁, fun u v => ⟨(hp u v).1, (hp u v).2.1⟩,
      fun u v => ⟨(hp u v).2.2.1, (hp u v).2.2.2⟩, he₀, he₁⟩
  by_cases hsmall : n ≤ 3
  · exact small n P hn hsmall hn' hmono hsym d hd query verdict
  · exact tail n P (by omega) hn' hmono hsym d hd query verdict

end AkrEvasivenessDag.FourPlusVerticesAkrGate

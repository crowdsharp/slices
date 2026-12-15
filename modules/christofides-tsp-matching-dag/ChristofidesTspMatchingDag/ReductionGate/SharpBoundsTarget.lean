import ChristofidesTspMatchingDag.Specs

namespace ChristofidesTspMatchingDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro matchings partition half k d _ _ cyc
  dsimp only
  have hpos : 0 < 2 * (k + 1) := by omega
  let idx (i : ℕ) : Fin (2 * (k + 1)) := ⟨i % (2 * (k + 1)), Nat.mod_lt _ hpos⟩
  let w (i : Fin (2 * (k + 1))) := d (cyc i) (cyc (idx (i.val + 1)))
  have hnext (i : ℕ) :
      idx ((idx i).val + 1) = idx (i + 1) := by
    apply Fin.ext
    exact (Nat.mod_add_mod i (2 * (k + 1)) 1)
  have hcost := partition k w
  change (∑ r : Fin (k + 1), w (idx (2*r.val))) +
    (∑ r : Fin (k + 1), w (idx (2*r.val + 1))) = ∑ i, w i at hcost
  dsimp only [w] at hcost
  simp only [hnext] at hcost
  obtain ⟨⟨h₀, hd₀⟩, ⟨h₁, hd₁⟩⟩ := matchings k cyc
  rcases half _ _ _ hcost with hc | hc
  · exact ⟨fun r => cyc (idx (2*r.val)), fun r => cyc (idx (2*r.val + 1)), h₀, hd₀, hc⟩
  · exact ⟨fun r => cyc (idx (2*r.val + 1)), fun r => cyc (idx (2*r.val + 2)), h₁, hd₁, hc⟩

#print axioms reduction_gate_ok
end ChristofidesTspMatchingDag.ReductionGate

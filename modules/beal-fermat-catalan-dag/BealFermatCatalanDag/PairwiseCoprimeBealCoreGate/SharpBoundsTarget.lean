import BealFermatCatalanDag.Specs

open scoped Classical

namespace BealFermatCatalanDag.PairwiseCoprimeBealCoreGate


theorem pairwise_coprime_beal_gate_ok : BealFermatCatalanDag.Specs.PairwiseCoprimeBealCoreGateSpec := by
  intro hcop hquartic _ hcore A B C x y z hA hB hC hx hy hz he
  by_contra! hg
  have hg₁ : Nat.gcd (Nat.gcd A B) C = 1 := by
    have hpos := Nat.gcd_pos_of_pos_left C (Nat.gcd_pos_of_pos_left B (by omega : 0 < A))
    omega
  obtain ⟨hAB, hAC, hBC⟩ := hcop A B C x y z hA hB hC (by omega) (by omega) (by omega) he hg₁
  by_cases h : 4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z
  · exact hquartic A B C x y z hA hB hC hx hy hz h.1 h.2.1 h.2.2 he
  exact hcore A B C x y z hA hB hC hx hy hz hAB hAC hBC h he

end BealFermatCatalanDag.PairwiseCoprimeBealCoreGate

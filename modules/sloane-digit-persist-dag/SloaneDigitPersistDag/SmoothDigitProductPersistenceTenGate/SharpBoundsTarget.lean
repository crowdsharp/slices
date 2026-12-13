import SloaneDigitPersistDag.Specs

open scoped Classical

namespace SloaneDigitPersistDag.SmoothDigitProductPersistenceTenGate


theorem smooth_prod_persist10_gate_ok : SloaneDigitPersistDag.Specs.SmoothDigitProductPersistenceTenGateSpec := by
  intro absorb descend finiteCase tail n
  by_cases hn : n ≤ 1000
  · exact absorb n 5 (by decide) (finiteCase.1 n hn)
  have hn10 : 10 ≤ n := by omega
  change (Specs.digitProd10^[10+1]) n < 10
  rw [Function.iterate_succ_apply]
  by_cases hz : 0 ∈ Nat.digits 10 n
  · have h0 := descend.2 n hn10 hz
    have hfixed : Specs.digitProd10 0 = 0 := by simp [Specs.digitProd10]
    rw [h0, Function.iterate_fixed hfixed]
    decide
  · by_cases hm : Specs.digitProd10 n ≤ 1000
    · have h5 := finiteCase.1 (Specs.digitProd10 n) hm
      have hfixed : Specs.digitProd10 ((Specs.digitProd10^[5]) (Specs.digitProd10 n)) =
          (Specs.digitProd10^[5]) (Specs.digitProd10 n) := if_pos h5
      change (Specs.digitProd10^[5+5]) (Specs.digitProd10 n) < 10
      rw [Function.iterate_add_apply, Function.iterate_fixed hfixed]
      exact h5
    · exact tail _ (by omega) ⟨n, by omega, hz, rfl⟩

end SloaneDigitPersistDag.SmoothDigitProductPersistenceTenGate

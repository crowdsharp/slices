import SelbergKloostermanDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SelbergKloostermanDag.WeilSquareRootKloostermanGate


theorem weil_sqrt_kloosterman_gate_ok : SelbergKloostermanDag.Specs.WeilSquareRootKloostermanGateSpec := by
  intro trivial large zero small ε hε
  by_cases hlarge : (1 / 2 : ℝ) ≤ ε
  · exact ⟨1, by linarith, large trivial ε hlarge⟩
  · obtain ⟨C, hC, bound⟩ := small ε hε (lt_of_not_ge hlarge)
    refine ⟨C, by linarith, ?_⟩
    intro q a b hq hgcd
    by_cases hzero : a = 0 ∨ b = 0
    · have hqnonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      exact (zero ε hε q a b hq hgcd hzero).trans
        (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hqnonneg _))
    · exact bound q a b hq (by omega) (by omega) hgcd

end SelbergKloostermanDag.WeilSquareRootKloostermanGate

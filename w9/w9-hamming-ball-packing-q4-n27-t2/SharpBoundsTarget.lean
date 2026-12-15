import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-hamming-ball-packing-q4-n27-t2` — Coding Theory · 4-ary Sphere Packing):
    4-ary Disjoint Radius-2 Hamming-Sphere Packing Bound in 𝔽_4^27 (Ball Volume 3241).
    Exact integer disjoint-ball packing capacity ⌊4^27 / V_4(27, 2)⌋ = 5558284020204 in (Fin 27 → Fin 4) where V_4(27, 2) = 3241, tightening the Singleton bound 70368744177664. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (k : ℕ) (balls : Fin k → Finset (Fin 27 → Fin 4)),
    (∀ i : Fin k, 3241 ≤ (balls i).card) →
    (∀ i j : Fin k, i ≠ j → Disjoint (balls i) (balls j)) →
    (k : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5558284020204 : ℝ) := by
  intro k balls hvol hdisj
  classical
  have h : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint balls :=
    fun i _ j _ hij => hdisj i j hij
  have hlo : k * 3241 ≤ ∑ i : Fin k, (balls i).card := by
    simpa [Nat.mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin k => 3241)
        (g := fun i => (balls i).card) fun i _ => hvol i)
  have hhi : (∑ i : Fin k, (balls i).card) ≤ (4 : ℕ) ^ 27 := by
    rw [← Finset.card_biUnion h]
    calc
      _ ≤ (Finset.univ : Finset (Fin 27 → Fin 4)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = _ := by rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]
  have hk : k ≤ (4 : ℕ) ^ 27 / 3241 := (Nat.le_div_iff_mul_le (by decide)).2 (hlo.trans hhi)
  have heval : (4 : ℕ) ^ 27 / 3241 = 5558284020204 := by norm_num
  rw [heval] at hk
  exact_mod_cast hk
end SharpBounds

#print axioms SharpBounds.target_bound

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-hamming-ball-packing-q5-n15-t1` — Coding Theory · 5-ary Sphere Packing):
    5-ary Disjoint Radius-1 Hamming-Sphere Packing Bound in 𝔽_5^15 (Ball Volume 61).
    Exact integer disjoint-ball packing capacity ⌊5^15 / V_5(15, 1)⌋ = 500288165 in (Fin 15 → Fin 5) where V_5(15, 1) = 61, tightening the Singleton bound 1220703125. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (k : ℕ) (balls : Fin k → Finset (Fin 15 → Fin 5)),
    (∀ i : Fin k, 61 ≤ (balls i).card) →
    (∀ i j : Fin k, i ≠ j → Disjoint (balls i) (balls j)) →
    (k : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (500288165 : ℝ) := by
  intro k balls hvol hdisj
  classical
  have h : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint balls :=
    fun i _ j _ hij => hdisj i j hij
  have hlo : k * 61 ≤ ∑ i : Fin k, (balls i).card := by
    simpa [Nat.mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin k => 61)
        (g := fun i => (balls i).card) fun i _ => hvol i)
  have hhi : (∑ i : Fin k, (balls i).card) ≤ (5 : ℕ) ^ 15 := by
    rw [← Finset.card_biUnion h]
    calc
      _ ≤ (Finset.univ : Finset (Fin 15 → Fin 5)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = _ := by rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]
  have hk : k ≤ (5 : ℕ) ^ 15 / 61 := (Nat.le_div_iff_mul_le (by decide)).2 (hlo.trans hhi)
  have heval : (5 : ℕ) ^ 15 / 61 = 500288165 := by norm_num
  rw [heval] at hk
  exact_mod_cast hk
end SharpBounds

#print axioms SharpBounds.target_bound

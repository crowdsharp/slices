import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-hamming-ball-packing-q5-n10-t1` — Coding Theory · 5-ary Sphere Packing):
    5-ary Disjoint Radius-1 Hamming-Sphere Packing Bound in 𝔽_5^10 (Ball Volume 41).
    Exact integer disjoint-ball packing capacity ⌊5^10 / V_5(10, 1)⌋ = 238185 in (Fin 10 → Fin 5) where V_5(10, 1) = 41, tightening the Singleton bound 390625. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (k : ℕ) (balls : Fin k → Finset (Fin 10 → Fin 5)),
    (∀ i : Fin k, 41 ≤ (balls i).card) →
    (∀ i j : Fin k, i ≠ j → Disjoint (balls i) (balls j)) →
    (k : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (238185 : ℝ) := by
  intro k balls hvol hdisj
  classical
  have h : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint balls :=
    fun i _ j _ hij => hdisj i j hij
  have hlo : k * 41 ≤ ∑ i : Fin k, (balls i).card := by
    simpa [Nat.mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin k => 41)
        (g := fun i => (balls i).card) fun i _ => hvol i)
  have hhi : (∑ i : Fin k, (balls i).card) ≤ (5 : ℕ) ^ 10 := by
    rw [← Finset.card_biUnion h]
    calc
      _ ≤ (Finset.univ : Finset (Fin 10 → Fin 5)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = _ := by rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]
  have hk : k ≤ (5 : ℕ) ^ 10 / 41 := (Nat.le_div_iff_mul_le (by decide)).2 (hlo.trans hhi)
  have heval : (5 : ℕ) ^ 10 / 41 = 238185 := by norm_num
  rw [heval] at hk
  exact_mod_cast hk
end SharpBounds

#print axioms SharpBounds.target_bound

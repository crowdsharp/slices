import SelbergKloostermanDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace SelbergKloostermanDag.BezoutInverseAndTrivialKloostermanBoundWitness


theorem bezout_kloosterman_triv_ok : SelbergKloostermanDag.Specs.BezoutInverseAndTrivialKloostermanBoundWitnessSpec := by
  constructor
  · intro q x _ hg
    have hb := Nat.gcd_eq_gcd_ab x q
    rw [hg] at hb
    have hm := congrArg (fun z : ℤ => z % (q : ℤ)) hb
    symm
    simpa only [Nat.cast_one, Int.add_mul_emod_self_left] using hm
  · intro q a b _
    let s := (Finset.Icc 1 q).filter (fun x => Nat.gcd x q = 1)
    let term (x : ℕ) := Real.cos (2 * Real.pi *
      ((((a : ℤ) * (x : ℤ) + (b : ℤ) * Nat.gcdA x q) % (q : ℤ)) : ℝ) / (q : ℝ))
    change |∑ x ∈ s, term x| ≤ (q : ℝ)
    calc
      _ ≤ ∑ x ∈ s, |term x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum fun x _ => Real.abs_cos_le_one _
      _ = (s.card : ℝ) := by simp
      _ ≤ _ := by
        exact_mod_cast (show s.card ≤ q from
          (Finset.card_filter_le _ _).trans_eq (by simp))

end SelbergKloostermanDag.BezoutInverseAndTrivialKloostermanBoundWitness

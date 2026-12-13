import NoThreeInLineDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace NoThreeInLineDag.UniversalTwoNRowCeilingWitness


theorem universal_2n_row_ceiling_ok : NoThreeInLineDag.Specs.UniversalTwoNRowCeilingWitnessSpec := by
  intro N S h
  have hrow (x : Fin N) : (S.filter (fun p => p.1 = x)).card ≤ 2 := by
    by_contra! hlarge
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlarge
    obtain ⟨haS, hax⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hbx⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcS, hcx⟩ := Finset.mem_filter.mp hc
    exact (h a haS b hbS c hcS hab hbc hac) (by simp [hax, hbx, hcx])
  have hcol (y : Fin N) : (S.filter (fun p => p.2 = y)).card ≤ 2 := by
    by_contra! hlarge
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlarge
    obtain ⟨haS, hay⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hby⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcS, hcy⟩ := Finset.mem_filter.mp hc
    exact (h a haS b hbS c hcS hab hbc hac) (by simp [hay, hby, hcy])
  refine ⟨hrow, hcol, ?_⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑ x : Fin N, (2 : ℕ) := Finset.sum_le_sum (fun x _ => hrow x)
    _ = 2 * N := by simp [Nat.mul_comm]

end NoThreeInLineDag.UniversalTwoNRowCeilingWitness

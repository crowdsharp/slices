import PlotkinSingletonConversesDag.Specs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

namespace PlotkinSingletonConversesDag.QarySingletonPrefixConverseWitness

/-- Prefix-puncturing argument adapted from CrowdSharp lemma record 1836. -/
theorem qary_singleton_prefix_ok : Specs.QarySingletonPrefixConverseWitnessSpec := by
  classical
  intro q n d C _ hd hdn hdist
  let L := n + 1 - d
  have hL : L ≤ n := by dsimp [L]; omega
  let f (x : C) (i : Fin L) := x.val ⟨i.val, i.isLt.trans_le hL⟩
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    have hlo := hdist x x.property y y.property hne
    have hhi := Finset.card_le_card_of_injOn
      (s := Finset.univ.filter (fun i : Fin n => x.val i ≠ y.val i))
      (t := Finset.Ico L n) Fin.val
      (fun i hi => by
        refine Finset.mem_Ico.mpr ⟨?_, i.isLt⟩
        by_contra! hlt
        exact (Finset.mem_filter.mp hi).2 (congrFun he (⟨i.val, hlt⟩ : Fin L)))
      (fun _ _ _ _ h => Fin.ext h)
    rw [Nat.card_Ico] at hhi
    have hb : d ≤ n - L := hlo.trans hhi
    dsimp [L] at hb
    omega
  simpa [L, Fintype.card_fun] using Fintype.card_le_of_injective f hinj

#print axioms qary_singleton_prefix_ok
end PlotkinSingletonConversesDag.QarySingletonPrefixConverseWitness

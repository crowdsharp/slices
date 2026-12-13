import SingletonPlotkinBinaryDag.Specs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

open scoped Classical

namespace SingletonPlotkinBinaryDag.IndexedSingletonPrefixWitness


theorem idx_singleton_prefix_ok : SingletonPlotkinBinaryDag.Specs.IndexedSingletonPrefixWitnessSpec := by
  classical
  intro n M d code hd hdN hdist
  let k := n - (d - 1)
  let restrictPrefix (i : Fin M) (j : Fin k) := code i (Fin.castLE (Nat.sub_le n (d - 1)) j)
  have hinj : Function.Injective restrictPrefix := by
    intro i j he
    by_contra hn
    let D := Finset.univ.filter (fun t : Fin n => code i t ≠ code j t)
    have htail (t : Fin n) (ht : t ∈ D) : k ≤ t.val := by
      by_contra! hlt
      have hh := congrFun he (⟨t.val, hlt⟩ : Fin k)
      have ht' := (Finset.mem_filter.mp ht).2
      exact ht' hh
    have hcard : D.card ≤ d - 1 := by
      rw [← Finset.card_range (d - 1)]
      refine Finset.card_le_card_of_injOn (fun t : Fin n => t.val - k) ?_ ?_
      · intro t ht
        have ht' := htail t ht
        have htn := t.isLt
        apply Finset.mem_range.mpr
        dsimp [k] at *
        omega
      · intro u hu v hv huv
        have hu' := htail u hu
        have hv' := htail v hv
        apply Fin.ext
        change u.val - k = v.val - k at huv
        omega
    have hlow : d ≤ D.card := hdist i j hn
    omega
  have hcard := Fintype.card_le_of_injective restrictPrefix hinj
  simpa only [Fintype.card_fin, Fintype.card_pi_const, Fintype.card_bool, k] using hcard

end SingletonPlotkinBinaryDag.IndexedSingletonPrefixWitness

import CostasArray32Dag.Specs
import Mathlib.Data.Finset.Powerset

open scoped Classical
open CostasArray32Dag.Specs

namespace CostasArray32Dag.PairCountUpperBound32Adapter


theorem costas32_card_le_496_ok : CostasArray32Dag.Specs.PairCountUpperBound32AdapterSpec := by
  intro π
  classical
  let pairs := (Finset.univ : Finset (Fin 32 × Fin 32)).filter (fun ij => ij.1 < ij.2)
  let toPair (ij : Fin 32 × Fin 32) : Finset (Fin 32) := {ij.1, ij.2}
  calc
    (costasVectors π).card ≤ pairs.card := Finset.card_image_le
    _ ≤ ((Finset.univ : Finset (Fin 32)).powersetCard 2).card := by
      apply Finset.card_le_card_of_injOn toPair
      · intro p hp
        have h : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        have hn : p.1 ∉ ({p.2} : Finset (Fin 32)) := by
          rw [Finset.mem_singleton]
          exact ne_of_lt h
        change (insert p.1 ({p.2} : Finset (Fin 32))).card = 2
        rw [Finset.card_insert_of_notMem hn, Finset.card_singleton]
      · intro p hp q hq he
        have hpt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hqt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        have h1 : p.1 ∈ toPair p := Finset.mem_insert_self _ _
        have h2 : p.2 ∈ toPair p := by simp only [toPair, Finset.mem_insert, Finset.mem_singleton, or_true]
        rw [he] at h1 h2
        simp only [toPair, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact False.elim ((ne_of_lt hpt) (h1.trans h2.symm))
        · exact Prod.ext h1 h2
        · exact False.elim ((not_lt_of_ge (le_of_lt hqt)) (by simpa only [h1, h2] using hpt))
        · exact False.elim ((ne_of_lt hpt) (h1.trans h2.symm))
    _ = 496 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide

end CostasArray32Dag.PairCountUpperBound32Adapter

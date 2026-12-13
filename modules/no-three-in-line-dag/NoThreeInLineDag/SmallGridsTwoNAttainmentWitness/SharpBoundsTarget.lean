import NoThreeInLineDag.Specs
import Mathlib.Data.Finset.Dedup

namespace NoThreeInLineDag.SmallGridsTwoNAttainmentWitness

private def test {n : ℕ} (a b c : Fin n × Fin n) : Bool :=
  decide (a = b ∨ b = c ∨ a = c ∨
    ((b.1.val : ℤ) - a.1.val) * ((c.2.val : ℤ) - a.2.val) ≠
    ((c.1.val : ℤ) - a.1.val) * ((b.2.val : ℤ) - a.2.val))

private theorem sound {n : ℕ} (L : List (Fin n × Fin n))
    (h : (L.all fun a => L.all fun b => L.all fun c => test a b c) = true) :
    Specs.IsNoThreeInLine n L.toFinset := by
  intro a ha b hb c hc hab hbc hac
  have ha' := List.all_eq_true.mp h a (List.mem_toFinset.mp ha)
  have hb' := List.all_eq_true.mp ha' b (List.mem_toFinset.mp hb)
  have hc' := List.all_eq_true.mp hb' c (List.mem_toFinset.mp hc)
  have ht := of_decide_eq_true hc'
  exact ((ht.resolve_left hab).resolve_left hbc).resolve_left hac

theorem small_grids_2n_attainment_ok : Specs.SmallGridsTwoNAttainmentWitnessSpec := by
  refine ⟨⟨[(0, 0), (0, 1), (1, 0), (1, 1)].toFinset, sound _ rfl, by decide⟩,
    ⟨[(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)].toFinset, sound _ rfl, by decide⟩,
    ⟨[(0, 2), (0, 3), (1, 0), (1, 1), (2, 2), (2, 3), (3, 0), (3, 1)].toFinset, sound _ rfl, by decide⟩⟩

end NoThreeInLineDag.SmallGridsTwoNAttainmentWitness

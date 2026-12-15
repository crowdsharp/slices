import ChebyshevMonicMinimaxDag.Specs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace ChebyshevMonicMinimaxDag.AlternatingNodesStrictSignRootContradictionWitness


theorem alt_nodes_root_contra_ok : ChebyshevMonicMinimaxDag.Specs.AlternatingNodesStrictSignRootContradictionWitnessSpec := by
  classical
  intro n D t _ ht hsmall hsign
  have hD : D ≠ 0 := by
    intro hd
    simpa [hd] using hsign (0 : Fin (n + 1))
  have hdeg := hsmall.resolve_left hD
  have ht' : StrictMono t := fun _ _ hij => ht _ _ hij
  have root (i : Fin n) : ∃ z ∈ Set.Ioo (t i.castSucc) (t i.succ), D.eval z = 0 := by
    have ha := hsign i.castSucc
    have hb := hsign i.succ
    change 0 < ((-1 : ℝ) ^ i.val) * D.eval (t i.castSucc) at ha
    change 0 < ((-1 : ℝ) ^ (i.val + 1)) * D.eval (t i.succ) at hb
    rw [pow_succ, mul_neg_one] at hb
    have hnodes : t i.castSucc ≤ t i.succ := ht'.monotone (by
      change i.val ≤ i.val + 1
      omega)
    change 0 ∈ D.eval '' Set.Ioo (t i.castSucc) (t i.succ)
    rcases mul_pos_iff.mp ha with ⟨hs, hleft⟩ | ⟨hs, hleft⟩
    · have hright := ((mul_pos_iff.mp hb).resolve_left
        (fun h => (not_lt_of_ge (neg_nonpos.mpr hs.le)) h.1)).2
      exact intermediate_value_Ioo' hnodes D.continuous.continuousOn ⟨hright, hleft⟩
    · have hright := ((mul_pos_iff.mp hb).resolve_right
        (fun h => (not_lt_of_ge (neg_nonneg.mpr hs.le)) h.1)).2
      exact intermediate_value_Ioo hnodes D.continuous.continuousOn ⟨hleft, hright⟩
  choose r hr using root
  have hmono : StrictMono r := by
    intro i j hij
    have hmiddle : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
    exact (hr i).1.2.trans_le ((ht'.monotone hmiddle).trans (hr j).1.1.le)
  let Z := Finset.univ.image r
  have hc : Z.card = n := by
    rw [Finset.card_image_of_injective _ hmono.injective]
    simp
  have hz : Z.card ≤ D.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro z hmem
    have hZ : z ∈ Z := hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hZ
    exact (Polynomial.mem_roots hD).mpr (hr i).2
  omega

end ChebyshevMonicMinimaxDag.AlternatingNodesStrictSignRootContradictionWitness

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Rooted Tree Path-Indicator L₁ Isometric Identity (|P_u Δ P_v| = |P_u| + |P_v| − 2 |P_u ∩ P_v|) (`lemma-tree-root-path-symmetric-diff-l1`): Proves that representing each vertex u of a rooted tree by the indicator vector 1_{P_u} ∈ {0, 1}^E of its root-to-u path gives exact L₁ distance ‖1_{P_u} − 1_{P_v}‖₁ = |P_u| + |P_v| − 2|P_u ∩ P_v| = d_T(u, v). -/
def lemma_tree_root_path_symmetric_diff_l1_spec : Prop :=
  ∀ {E : Type} [DecidableEq E] (Pu Pv : Finset E),
    ((Pu \ Pv) ∪ (Pv \ Pu)).card + 2 * (Pu ∩ Pv).card = Pu.card + Pv.card

theorem target_lemma : lemma_tree_root_path_symmetric_diff_l1_spec := by
  intro E _ Pu Pv
  have hd : Disjoint (Pu \ Pv) (Pv \ Pu) := Finset.disjoint_left.mpr
    (fun i hu hv => (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).1)
  rw [Finset.card_union_of_disjoint hd]
  have e1 := Finset.card_sdiff_add_card_inter Pu Pv
  have e2 := Finset.card_sdiff_add_card_inter Pv Pu
  rw [Finset.inter_comm Pv Pu] at e2
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

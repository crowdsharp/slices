import BregmanMincDag.Specs

namespace BregmanMincDag.PermanentSupportAdapter
open BregmanMincDag.Specs
open scoped Classical

theorem permanent_support_ok : PermanentSupportAdapterSpec := by
  intro n A hA
  constructor
  · calc
      (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)) =
          ∑ σ : Equiv.Perm (Fin n), if (∀ i, A i (σ i) = 1) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro σ _
        split
        next h =>
          simp [h]
        next h =>
          push_neg at h
          obtain ⟨i, hi⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i) ((hA i (σ i)).resolve_right hi)
      _ = (validPerms n A).card := by
        unfold validPerms
        rw [← Finset.sum_filter]
        simp
  · intro σ hσ π i
    have hvalid := (Finset.mem_filter.mp hσ).2 i
    apply Nat.succ_le_of_lt
    apply Finset.card_pos.mpr
    exact ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid, by simp⟩⟩

#print axioms permanent_support_ok
end BregmanMincDag.PermanentSupportAdapter

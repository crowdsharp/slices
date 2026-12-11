import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open scoped Classical
namespace CrowdSharp.Lemmas
def lemma_symmetric_bibd_dual_block_intersection_spec : Prop :=
  ∀ (v k lam : ℕ) (M : Fin v → Fin v → ℕ),
    2 ≤ v →
    (∀ i j : Fin v, M i j = 0 ∨ M i j = 1) →
    (∀ i : Fin v, ∑ j : Fin v, M i j = k) →
    (∀ j : Fin v, ∑ i : Fin v, M i j = k) →
    (∀ i₁ i₂ : Fin v, i₁ ≠ i₂ → ∑ j : Fin v, (M i₁ j) * (M i₂ j) = lam) →
    lam * (v - 1) = k * (k - 1)
theorem target_lemma : lemma_symmetric_bibd_dual_block_intersection_spec := by
  intro v k lam M hv hbin hrow hcol hpair
  let i : Fin v := ⟨0, by omega⟩
  have hdiag : ∑ j, M i j * M i j = k := by
    calc
      _ = ∑ j, M i j := Finset.sum_congr rfl (fun j _ => by
        rcases hbin i j with h | h <;> simp [h])
      _ = k := hrow i
  have htot : ∑ l : Fin v, ∑ j : Fin v, M i j * M l j = k*k := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul, hrow]
  have hrest : ∑ l ∈ Finset.univ.erase i, ∑ j : Fin v, M i j * M l j = (v-1)*lam := by
    calc
      _ = ∑ _l ∈ Finset.univ.erase i, lam := Finset.sum_congr rfl (fun l hl =>
        hpair i l (Ne.symm (Finset.mem_erase.1 hl).1))
      _ = _ := by simp
  have he := Finset.sum_erase_add (f := fun l : Fin v => ∑ j : Fin v, M i j * M l j)
    (s := Finset.univ) (Finset.mem_univ i)
  rw [htot, hrest, hdiag] at he
  rw [Nat.mul_comm lam (v-1), Nat.mul_sub_left_distrib, Nat.mul_one]
  omega
#print axioms target_lemma
end CrowdSharp.Lemmas

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Rankin Simplex Bound: ∑_{i≠j} ⟨v_i, v_j⟩ ≥ -M -/
noncomputable def lemma_rankin_simplex_bound_spec : Prop :=
  ∀ (d M : ℕ) (v : Fin M → Fin d → ℝ) (c : ℝ),
    2 ≤ M →
    (∀ i : Fin M, (∑ k : Fin d, (v i k) ^ 2) = 1) →
    (∀ i j : Fin M, i ≠ j → (∑ k : Fin d, v i k * v j k) ≤ c) →
    (-1 : ℝ) / ((M : ℝ) - 1) ≤ c

theorem target_lemma : lemma_rankin_simplex_bound_spec := by
  classical
  intro d M v c hm hd hc
  let g (i j : Fin M) := ∑ k, v i k * v j k
  have row (i : Fin M) : ∑ j, g i j ≤ 1 + ((M:ℝ)-1)*c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have diag : g i i = 1 := by simpa [g, sq] using hd i
    rw [diag]
    apply add_le_add_right
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, c := Finset.sum_le_sum (fun j hj => hc i j (Finset.ne_of_mem_erase hj).symm)
      _ = _ := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub (by omega : 1 ≤ M)]
  have pos : 0 ≤ ∑ i, ∑ j, g i j := by
    have hi (i : Fin M) : ∑ j, g i j = ∑ k, v i k * ∑ j, v j k := by
      simp only [g, Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [hi]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro k _
    rw [← Finset.sum_mul]
    exact mul_self_nonneg _
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at bound
  have hm' : (1:ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  apply (div_le_iff₀ (by linarith : 0 < (M:ℝ)-1)).2
  have h := nonneg_of_mul_nonneg_right (pos.trans bound) (by linarith : (0:ℝ)<M)
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

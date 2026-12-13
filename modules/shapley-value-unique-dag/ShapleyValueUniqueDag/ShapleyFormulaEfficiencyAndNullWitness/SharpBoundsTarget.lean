import ShapleyValueUniqueDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Adapted from the verified CrowdSharp Shapley summit record #213 by ChubbyChaCha.
open scoped Classical
namespace ShapleyValueUniqueDag.ShapleyFormulaEfficiencyAndNullWitness

private def orderPrefix {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (p i).val < k)

private def marginal {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n)
    (p : Equiv.Perm (Fin n)) : ℝ :=
  v (insert i (orderPrefix p (p i).val)) - v (orderPrefix p (p i).val)

private noncomputable def shapleyAverage {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  (1 / (n.factorial : ℝ)) * ∑ p, marginal v i p

private theorem prefix_insert {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    insert i (orderPrefix p (p i).val) = orderPrefix p ((p i).val+1) := by
  ext j
  simp only [orderPrefix, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | hl) <;> omega
  · intro h
    by_cases hj : (p j).val = (p i).val
    · exact Or.inl (p.injective (Fin.ext hj))
    · exact Or.inr (by omega)

private theorem prefix_telescope {n : ℕ} (p : Equiv.Perm (Fin n)) (v : Finset (Fin n) → ℝ) :
    (∑ i, marginal v i p) = v Finset.univ - v ∅ := by
  simp only [marginal, prefix_insert]
  rw [Equiv.sum_comp p (fun j : Fin n => v (orderPrefix p (j.val+1)) - v (orderPrefix p j.val))]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => v (orderPrefix p (k+1)) - v (orderPrefix p k))]
  have htel (f : ℕ → ℝ) (m : ℕ) :
      (∑ k ∈ Finset.range m, (f (k+1)-f k)) = f m-f 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel (fun k => v (orderPrefix p k)) n]
  have h0 : orderPrefix p 0 = ∅ := by ext; simp [orderPrefix]
  have hn : orderPrefix p n = Finset.univ := by ext; simp [orderPrefix, (p _).isLt]
  rw [h0, hn]

private theorem shapley_efficient {n : ℕ} (v : Finset (Fin n) → ℝ) (hv : v ∅ = 0) :
    (∑ i, shapleyAverage v i) = v Finset.univ := by
  simp only [shapleyAverage, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [prefix_telescope, hv, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [h]

private theorem shapley_null {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n)
    (h : ∀ S, v (insert i S) = v S) : shapleyAverage v i = 0 := by
  simp [shapleyAverage, marginal, h]

theorem shapley_eff_null_ok : ShapleyValueUniqueDag.Specs.ShapleyFormulaEfficiencyAndNullWitnessSpec := by
  intro n _
  exact ⟨shapley_efficient, shapley_null⟩

end ShapleyValueUniqueDag.ShapleyFormulaEfficiencyAndNullWitness

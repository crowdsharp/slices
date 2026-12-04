import TwinBrunSieve.PrimeFactorCRT
import TwinBrunSieve.FiveRoughSummatory

/-! Generic reusable proofs extracted without changing declarations or proof bodies. -/
namespace TwinBrunSieve
open scoped BigOperators

noncomputable def fiveRoughModuli (Q : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q 6)

theorem mem_fiveRoughModuli {Q : ℝ} {q : ℕ} :
    q ∈ fiveRoughModuli Q ↔ 1 ≤ q ∧ q ≤ ⌊Q⌋₊ ∧ Squarefree q ∧ Nat.Coprime q 6 := by
  classical
  simp only [fiveRoughModuli,Finset.mem_filter,Finset.mem_Icc]
  tauto

theorem one_mem_fiveRoughModuli {Q : ℝ} (hQ : 1 ≤ Q) : 1 ∈ fiveRoughModuli Q := by
  rw [mem_fiveRoughModuli]
  exact ⟨le_rfl,Nat.le_floor (by simpa using hQ),squarefree_one,by simp⟩

theorem fiveRoughModuli_le_cutoff {Q : ℝ} (hQ : 0 ≤ Q) {q : ℕ}
    (hq : q ∈ fiveRoughModuli Q) : (q : ℝ) ≤ Q :=
  (Nat.cast_le.mpr (mem_fiveRoughModuli.mp hq).2.1).trans (Nat.floor_le hQ)

theorem fiveRoughSieve_zero_off_moduli {Q : ℝ} {q : ℕ}
    (hq : q ∈ Finset.Icc 1 ⌊Q⌋₊) (hn : q ∉ fiveRoughModuli Q) : fiveRoughSieve q = 0 := by
  rw [fiveRoughSieve_apply,if_neg]
  intro h
  exact hn (mem_fiveRoughModuli.mpr ⟨(Finset.mem_Icc.mp hq).1,(Finset.mem_Icc.mp hq).2,h⟩)

theorem fiveRoughSieve_positive_on_moduli {Q : ℝ} {q : ℕ}
    (hq : q ∈ fiveRoughModuli Q) : 0 < (fiveRoughSieve q : ℝ) := by
  have hm := mem_fiveRoughModuli.mp hq
  rw [fiveRoughSieve_real_primeFactor_product hm.2.2.1 hm.2.2.2]
  apply Finset.prod_pos
  intro p _
  have hp : (5 : ℝ) ≤ p.val := by exact_mod_cast fiveRough_primeFactor_ge_five hm.2.2.2 p
  apply div_pos (by norm_num)
  linarith

noncomputable def fiveRoughCostSum (Q : ℝ) (cost : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (fiveRoughSieve q : ℝ)/cost q

theorem fiveRoughCostSum_eq_filtered (Q : ℝ) (cost : ℕ → ℝ) :
    fiveRoughCostSum Q cost = ∑ q ∈ fiveRoughModuli Q, (fiveRoughSieve q : ℝ)/cost q := by
  classical
  symm
  apply Finset.sum_subset (by intro q hq; exact (Finset.mem_filter.mp hq).1)
  intro q hq hn
  rw [fiveRoughSieve_zero_off_moduli hq hn]
  simp

theorem fiveRoughCostSum_eq_subtype (Q : ℝ) (cost : ℕ → ℝ) :
    fiveRoughCostSum Q cost = ∑ q : fiveRoughModuli Q, (fiveRoughSieve q.val : ℝ)/cost q.val := by
  rw [fiveRoughCostSum_eq_filtered,Finset.sum_coe_sort (fiveRoughModuli Q)
    (fun q : ℕ => (fiveRoughSieve q : ℝ)/cost q)]

theorem fiveRoughCostSum_positive {Q : ℝ} (hQ : 1 ≤ Q) (cost : ℕ → ℝ)
    (hc : ∀ q ∈ fiveRoughModuli Q, 0 < cost q) : 0 < fiveRoughCostSum Q cost := by
  rw [fiveRoughCostSum_eq_filtered]
  have h1 := one_mem_fiveRoughModuli hQ
  have hpos : 0 < (fiveRoughSieve 1 : ℝ)/cost 1 :=
    div_pos (fiveRoughSieve_positive_on_moduli h1) (hc 1 h1)
  apply hpos.trans_le
  exact Finset.single_le_sum (fun q hq =>
    (div_pos (fiveRoughSieve_positive_on_moduli hq) (hc q hq)).le) h1

end TwinBrunSieve

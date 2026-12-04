import Goldbach.LogSupport

/-! Correct squarefree removal: the inner sum must exclude the removed prime.
The unrestricted inner sum in revision 3 of the paper is a different quantity. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

theorem supportSum_insert {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (hp0 : 0 < p)
    (h : ℕ → ℝ) (W : ℝ) :
    supportSum (insert p P) h W = supportSum P h W + h p * supportSum P h (W/(p : ℝ)) := by
  unfold supportSum
  rw [Finset.sum_powerset_insert hp, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hpd : p ∉ d := fun hm => hp (Finset.mem_powerset.mp hd hm)
  rw [Finset.prod_insert hpd, Finset.prod_insert hpd]
  have he : (p : ℝ) * (∏ q ∈ d, (q : ℝ)) ≤ W ↔ (∏ q ∈ d, (q : ℝ)) ≤ W/(p : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hp0)]
    rw [mul_comm]
  simp only [he]
  split_ifs <;> simp

theorem supportSum_remove {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (hp0 : 0 < p)
    (h : ℕ → ℝ) (W : ℝ) :
    supportSum P h W = supportSum (insert p P) h W - h p * supportSum P h (W/(p : ℝ)) := by
  rw [supportSum_insert hp hp0]
  ring

/-- Removing the only available prime leaves the empty support, of weight one. -/
theorem singleton_at_square (h : ℕ → ℝ) :
    supportSum {5} h 25 = 1+h 5 ∧ supportSum {5} h 5 = 1+h 5 ∧
    supportSum ∅ h 25 = 1 := by
  have hP : ({5} : Finset ℕ).powerset = {∅,{5}} := by decide
  have hp : (∅ : Finset ℕ) ∉ ({{5}} : Finset (Finset ℕ)) := by decide
  simp only [supportSum, hP, Finset.sum_insert hp, Finset.sum_singleton,
    Finset.powerset_empty, Finset.prod_empty, Finset.prod_singleton]
  norm_num

/-- The tempting unrestricted-cofactor removal is false even for one prime. -/
theorem unrestricted_inner_sum_fails :
    supportSum (∅ : Finset ℕ) (fun p => 2/((p : ℝ)-2)) 25 ≠
      supportSum {5} (fun p => 2/((p : ℝ)-2)) 25 -
      (2/3 : ℝ) * supportSum {5} (fun p => 2/((p : ℝ)-2)) 5 := by
  have h := singleton_at_square (fun p => 2/((p : ℝ)-2))
  rw [h.1, h.2.1, h.2.2]
  norm_num

end LogDP
end Goldbach

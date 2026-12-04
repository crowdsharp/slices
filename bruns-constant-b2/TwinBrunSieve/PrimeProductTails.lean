import TwinBrunSieve.EulerConvergence

namespace TwinBrunSieve
open scoped BigOperators

/-- Retain any finite head exactly and exponentiate only a majorant of the tail. -/
theorem finite_product_le_head_exp {ι : Type*} {f B : ι → ℝ}
    (hf : ∀ i, 1 ≤ f i) (hB : ∀ i, 0 ≤ B i) (hs : Summable B)
    (H S : Finset ι) (hl : ∀ i, i ∉ H → f i ≤ 1+B i) :
    (∏ i ∈ S, f i) ≤ (∏ i ∈ H, f i)*Real.exp (∑' i, B i) := by
  classical
  let T := S ∪ H
  have hST : S ⊆ T := Finset.subset_union_left
  have hHT : H ⊆ T := Finset.subset_union_right
  have hf0 (i : ι) : 0 ≤ f i := le_trans zero_le_one (hf i)
  have hmono : (∏ i ∈ S, f i) ≤ ∏ i ∈ T, f i := by
    rw [← Finset.prod_sdiff hST]
    have h1 : (1 : ℝ) ≤ ∏ i ∈ T \ S, f i := by
      calc
        1 = ∏ i ∈ T \ S, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun i hi => zero_le_one) (fun i hi => hf i)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1
      (Finset.prod_nonneg (fun i hi => hf0 i))
  have ht : (∏ i ∈ T \ H, f i) ≤ Real.exp (∑' i, B i) := by
    calc
      _ ≤ ∏ i ∈ T \ H, Real.exp (B i) := by
        apply Finset.prod_le_prod
        · intro i hi; exact hf0 i
        · intro i hi
          exact (hl i (Finset.mem_sdiff.mp hi).2).trans
            (by simpa [add_comm] using Real.add_one_le_exp (B i))
      _ = Real.exp (∑ i ∈ T \ H, B i) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' i, B i) := Real.exp_le_exp.mpr
        (hs.sum_le_tsum _ (fun i hi => hB i))
  calc
    _ ≤ ∏ i ∈ T, f i := hmono
    _ = (∏ i ∈ T \ H, f i)*(∏ i ∈ H, f i) := (Finset.prod_sdiff hHT).symm
    _ ≤ Real.exp (∑' i, B i)*(∏ i ∈ H, f i) :=
      mul_le_mul_of_nonneg_right ht (Finset.prod_nonneg (fun i hi => hf0 i))
    _ = _ := mul_comm _ _

theorem hasProd_le_head_exp {ι : Type*} {f B : ι → ℝ} {z : ℝ}
    (hp : HasProd f z) (hf : ∀ i, 1 ≤ f i)
    (hB : ∀ i, 0 ≤ B i) (hs : Summable B) (H : Finset ι)
    (hl : ∀ i, i ∉ H → f i ≤ 1+B i) :
    z ≤ (∏ i ∈ H, f i)*Real.exp (∑' i, B i) := by
  apply hasProd_le_of_prod_le hp
  intro S
  exact finite_product_le_head_exp hf hB hs H S hl

end TwinBrunSieve

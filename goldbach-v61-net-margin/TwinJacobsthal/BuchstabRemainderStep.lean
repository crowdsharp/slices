import TwinJacobsthal.WeightedSieveBounds

namespace TwinJacobsthal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

/-- Remove the empty divisor, whose intersection count is exact on a finite universe. -/
def nontrivialSieveRemainder (Q : Finset ι) (lam : Finset ι → ℚ) (w : ι → ℚ) : ℚ :=
  ∑ D ∈ Q.powerset.erase ∅, |lam D| * ∏ p ∈ D,w p

omit [DecidableEq ι] in
theorem sieveRemainder_empty (lam : Finset ι → ℚ) (w : ι → ℚ) :
    sieveRemainder ∅ lam w=|lam ∅| := by simp [sieveRemainder]

theorem nontrivialSieveRemainder_empty (lam : Finset ι → ℚ) (w : ι → ℚ) :
    nontrivialSieveRemainder ∅ lam w=0 := by simp [nontrivialSieveRemainder]

theorem sieveRemainder_eq_nontrivial (Q : Finset ι) (lam : Finset ι → ℚ) (w : ι → ℚ) :
    sieveRemainder Q lam w=nontrivialSieveRemainder Q lam w+|lam ∅| := by
  unfold sieveRemainder nontrivialSieveRemainder
  rw [← Finset.sum_erase_add Q.powerset _ (Finset.empty_mem_powerset Q)]
  simp

omit [DecidableEq ι] in
theorem sieveRemainder_nonneg (Q : Finset ι) (lam : Finset ι → ℚ) (w : ι → ℚ)
    (hw : ∀ p∈Q,0≤w p) : 0≤sieveRemainder Q lam w := by
  apply Finset.sum_nonneg
  intro D hD
  exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun p hp => hw p (Finset.mem_powerset.mp hD hp)))

theorem nontrivialSieveRemainder_nonneg (Q : Finset ι) (lam : Finset ι → ℚ) (w : ι → ℚ)
    (hw : ∀ p∈Q,0≤w p) : 0≤nontrivialSieveRemainder Q lam w := by
  apply Finset.sum_nonneg
  intro D hD
  exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg
    (fun p hp => hw p (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD) hp)))

/-- Exact norm recurrence: the two branches have disjoint divisor supports. -/
theorem sieveRemainder_buchstabStep (Q : Finset ι) (p : ι) (hp : p∉Q)
    (a b : Finset ι → ℚ) (w : ι → ℚ) :
    sieveRemainder (insert p Q) (buchstabStep p a b) w=
      sieveRemainder Q a w+w p*sieveRemainder Q b w := by
  unfold sieveRemainder
  rw [Finset.sum_powerset_insert hp,Finset.mul_sum]
  have hD : ∀ D∈Q.powerset,p∉D := fun D hd h => hp (Finset.mem_powerset.mp hd h)
  congr 1
  · apply Finset.sum_congr rfl
    intro D hd
    simp [buchstabStep,hD D hd]
  · apply Finset.sum_congr rfl
    intro D hd
    simp [buchstabStep,hD D hd,Finset.prod_insert]
    ring

theorem nontrivialSieveRemainder_buchstabStep (Q : Finset ι) (p : ι) (hp : p∉Q)
    (a b : Finset ι → ℚ) (w : ι → ℚ) :
    nontrivialSieveRemainder (insert p Q) (buchstabStep p a b) w=
      nontrivialSieveRemainder Q a w+w p*sieveRemainder Q b w := by
  have h := sieveRemainder_buchstabStep Q p hp a b w
  rw [sieveRemainder_eq_nontrivial (insert p Q),sieveRemainder_eq_nontrivial Q a] at h
  simp only [buchstabStep,Finset.not_mem_empty,if_false] at h
  linarith

theorem sieveMain_buchstabStep (Q : Finset ι) (p : ι) (hp : p∉Q)
    (a b : Finset ι → ℚ) (g : ι → ℚ) :
    sieveMain (insert p Q) (buchstabStep p a b) g=
      sieveMain Q a g-g p*sieveMain Q b g := by
  unfold sieveMain
  rw [Finset.sum_powerset_insert hp,Finset.mul_sum]
  have hD : ∀ D∈Q.powerset,p∉D := fun D hd h => hp (Finset.mem_powerset.mp hd h)
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro D hd
    simp [buchstabStep,hD D hd]
  · apply Finset.sum_congr rfl
    intro D hd
    simp [buchstabStep,hD D hd,Finset.prod_insert]
    ring

end TwinJacobsthal

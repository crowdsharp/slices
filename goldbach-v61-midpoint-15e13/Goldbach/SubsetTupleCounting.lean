import Goldbach.J0CartesianDiagonal

/-! Exact counting of ordered samples without replacement by their underlying
subsets. This finite identity supplies the factorial normalization of the
Cartesian layers; it does not use prime distribution or analytic estimates. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace Cartesian
variable {α : Type*} [DecidableEq α]

/-- Each (k+1)-element subset has exactly k+1 choices of a distinguished element. -/
theorem distinguished_subset_sum (B : Finset α) (k : ℕ) (F : Finset α → ℝ) :
    (∑ p ∈ B, ∑ D ∈ (B.erase p).powersetCard k, F (insert p D)) =
      (k+1 : ℝ) * ∑ D ∈ B.powersetCard (k+1), F D := by
  have hcount : (∑ p ∈ B, ∑ D ∈ (B.erase p).powersetCard k, F (insert p D)) =
      ∑ D ∈ B.powersetCard (k+1), ∑ _p ∈ D, F D := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨insert x.1 x.2, x.1⟩)
      (fun y _ => ⟨y.2, y.1.erase y.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hp, hD⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hD
      have hn : x.1 ∉ x.2 := fun h => Finset.not_mem_erase x.1 B (hsub h)
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · exact Finset.insert_subset hp (hsub.trans (Finset.erase_subset _ _))
      · rw [Finset.card_insert_of_not_mem hn, hcard]
    · intro y hy
      obtain ⟨hD, hp⟩ := Finset.mem_sigma.mp hy
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hD
      apply Finset.mem_sigma.mpr
      refine ⟨hsub hp, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ hsub, ?_⟩⟩
      rw [Finset.card_erase_of_mem hp, hcard]
      omega
    · intro x hx
      have hsub := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).2).1
      have hn : x.1 ∉ x.2 := fun h => Finset.not_mem_erase x.1 B (hsub h)
      simp [Finset.erase_insert hn]
    · intro y hy
      have hp := (Finset.mem_sigma.mp hy).2
      simp [Finset.insert_erase hp]
    · intro x _
      rfl
  rw [hcount, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  have hcard := (Finset.mem_powersetCard.mp hD).2
  simp [hcard, Nat.cast_add, Nat.cast_one]

/-- An ordered sample without replacement, evaluated only through its support. -/
def orderedSubsetSum (B : Finset α) : ℕ → (Finset α → ℝ) → ℝ
  | 0, F => F ∅
  | k+1, F => ∑ p ∈ B, orderedSubsetSum (B.erase p) k (fun D => F (insert p D))

/-- Every k-element support has exactly k! orderings. -/
theorem orderedSubsetSum_factorial (B : Finset α) (k : ℕ) (F : Finset α → ℝ) :
    orderedSubsetSum B k F = (k.factorial : ℝ) * ∑ D ∈ B.powersetCard k, F D := by
  induction k generalizing B F with
  | zero => simp [orderedSubsetSum]
  | succ k ih =>
    simp only [orderedSubsetSum, ih]
    rw [← Finset.mul_sum, distinguished_subset_sum]
    rw [Nat.factorial_succ]
    push_cast
    ring

/-- The normalized ordered expression is the unordered subset layer. -/
theorem orderedSubsetSum_div_factorial (B : Finset α) (k : ℕ) (F : Finset α → ℝ) :
    orderedSubsetSum B k F / (k.factorial : ℝ) = ∑ D ∈ B.powersetCard k, F D := by
  rw [orderedSubsetSum_factorial]
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

/-- Erasing an entry becomes a zero-valued equality case in a Cartesian sum. -/
theorem sum_erase_as_if (B : Finset α) (p : α) (f : α → ℝ) :
    (∑ q ∈ B.erase p, f q) = ∑ q ∈ B, if p = q then 0 else f q := by
  rw [← Finset.filter_ne, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : p = q <;> simp [h]

theorem orderedSubsetSum_two (B : Finset α) (F : Finset α → ℝ) :
    orderedSubsetSum B 2 F = ∑ p ∈ B, ∑ q ∈ B, if p ≠ q then F {p,q} else 0 := by
  simp only [orderedSubsetSum, sum_erase_as_if]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : p = q <;> simp [h]

theorem orderedSubsetSum_three (B : Finset α) (F : Finset α → ℝ) :
    orderedSubsetSum B 3 F = ∑ p ∈ B, ∑ q ∈ B, ∑ r ∈ B,
      if p ≠ q ∧ p ≠ r ∧ q ≠ r then F {p,q,r} else 0 := by
  simp only [orderedSubsetSum, sum_erase_as_if]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hpq : p = q
  · simp [hpq]
  · rw [if_neg hpq]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hpr : p = r <;> by_cases hqr : q = r <;> simp [hpq, hpr, hqr]

theorem orderedSubsetSum_four (B : Finset α) (F : Finset α → ℝ) :
    orderedSubsetSum B 4 F = sum4 B
      (fun p q r s => if distinct4 p q r s then F {p,q,r,s} else 0) := by
  simp only [orderedSubsetSum, sum_erase_as_if]
  unfold sum4
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hpq : p = q
  · simp [hpq, distinct4]
  · rw [if_neg hpq]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hpr : p = r
    · simp [hpr, distinct4]
    · rw [if_neg hpr]
      by_cases hqr : q = r
      · simp [hqr, distinct4]
      · rw [if_neg hqr]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hps : p = s <;> by_cases hqs : q = s <;> by_cases hrs : r = s <;>
          simp [distinct4, hpq, hpr, hqr, hps, hqs, hrs]

end Cartesian
end Goldbach

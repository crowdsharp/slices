import Goldbach.SubsetTupleCounting

/-! Symmetric product kernels: normalized ordered distinct sums equal the
corresponding unordered subset layers, so diagonal error bounds transfer. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace Cartesian
variable {α : Type*} [DecidableEq α]

def weightedSubsetLayer (B : Finset α) (a t : α → ℝ) (G : ℝ → ℝ) (k : ℕ) :=
  ∑ D ∈ B.powersetCard k, (∏ p ∈ D, a p) * G (∏ p ∈ D, t p)

omit [DecidableEq α] in
theorem weightedSubsetLayer_zero (B : Finset α) (a t : α → ℝ) (G : ℝ → ℝ) :
    weightedSubsetLayer B a t G 0 = G 1 := by
  simp [weightedSubsetLayer]

theorem weightedSubsetLayer_one (B : Finset α) (a t : α → ℝ) (G : ℝ → ℝ) :
    weightedSubsetLayer B a t G 1 = ∑ p ∈ B, a p * G (t p) := by
  have h := orderedSubsetSum_div_factorial B 1
    (fun D => (∏ p ∈ D, a p) * G (∏ p ∈ D, t p))
  simpa [orderedSubsetSum, weightedSubsetLayer] using h.symm

omit [DecidableEq α] in
theorem weightedSubsetLayer_nonneg {B : Finset α} {a t : α → ℝ} {G : ℝ → ℝ} {k : ℕ}
    (ha : ∀ p ∈ B, 0 ≤ a p)
    (hG : ∀ D ∈ B.powersetCard k, 0 ≤ G (∏ p ∈ D, t p)) :
    0 ≤ weightedSubsetLayer B a t G k := by
  apply Finset.sum_nonneg
  intro D hD
  exact mul_nonneg (Finset.prod_nonneg fun p hp => ha p ((Finset.mem_powersetCard.mp hD).1 hp)) (hG D hD)

theorem product_four_distinct {p q r s : α} (hd : distinct4 p q r s) (a : α → ℝ) :
    (∏ x ∈ ({p,q,r,s} : Finset α), a x) = a p*a q*a r*a s := by
  obtain ⟨hpq,hpr,hps,hqr,hqs,hrs⟩ := hd
  simp [hpq,hpr,hps,hqr,hqs,hrs,mul_assoc]

/-- The normalized ordered pair sum is exactly the two-element subset layer. -/
theorem pairDistinct_eq_layer (B : Finset α) (a t : α → ℝ) (G : ℝ → ℝ) :
    pairDistinct B a (fun p q => G (t p*t q)) = weightedSubsetLayer B a t G 2 := by
  have h := orderedSubsetSum_div_factorial B 2
    (fun D => (∏ p ∈ D, a p) * G (∏ p ∈ D, t p))
  rw [orderedSubsetSum_two] at h
  norm_num only [Nat.factorial, Nat.cast_ofNat] at h
  unfold weightedSubsetLayer
  rw [← h]
  unfold pairDistinct
  apply congrArg (fun x : ℝ => x / 2)
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hpq : p = q <;> simp [hpq]

/-- The normalized ordered quadruple sum is exactly the four-element subset layer. -/
theorem quadDistinct_eq_layer (B : Finset α) (a t : α → ℝ) (G : ℝ → ℝ) :
    quadDistinct B a (fun p q r s => G (t p*t q*t r*t s)) = weightedSubsetLayer B a t G 4 := by
  have h := orderedSubsetSum_div_factorial B 4
    (fun D => (∏ p ∈ D, a p) * G (∏ p ∈ D, t p))
  rw [orderedSubsetSum_four] at h
  norm_num only [Nat.factorial, Nat.cast_ofNat] at h
  unfold weightedSubsetLayer
  rw [← h]
  unfold quadDistinct
  apply congrArg (fun x : ℝ => x / 24)
  congr 1
  funext p q r s
  by_cases hd : distinct4 p q r s
  · rw [if_pos hd, if_pos hd, product_four_distinct hd, product_four_distinct hd]
  · rw [if_neg hd, if_neg hd]

def tripleCartesian (B : Finset α) (a : α → ℝ) (F : α → α → α → ℝ) :=
  (∑ p ∈ B, ∑ q ∈ B, ∑ r ∈ B, a p*a q*a r*F p q r) / 6

def tripleDistinct (B : Finset α) (a : α → ℝ) (F : α → α → α → ℝ) :=
  (∑ p ∈ B, ∑ q ∈ B, ∑ r ∈ B,
    if p ≠ q ∧ p ≠ r ∧ q ≠ r then a p*a q*a r*F p q r else 0) / 6

theorem product_three_distinct {p q r : α} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (a : α → ℝ) : (∏ x ∈ ({p,q,r} : Finset α), a x) = a p*a q*a r := by
  simp [hpq, hpr, hqr, mul_assoc]

theorem tripleDistinct_eq_layer (B : Finset α) (a t : α → ℝ) (G : ℝ → ℝ) :
    tripleDistinct B a (fun p q r => G (t p*t q*t r)) = weightedSubsetLayer B a t G 3 := by
  have h := orderedSubsetSum_div_factorial B 3
    (fun D => (∏ p ∈ D, a p) * G (∏ p ∈ D, t p))
  rw [orderedSubsetSum_three] at h
  norm_num only [Nat.factorial, Nat.cast_ofNat] at h
  unfold weightedSubsetLayer
  rw [← h]
  unfold tripleDistinct
  apply congrArg (fun x : ℝ => x / 6)
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  by_cases hd : p ≠ q ∧ p ≠ r ∧ q ≠ r
  · rw [if_pos hd, if_pos hd, product_three_distinct hd.1 hd.2.1 hd.2.2,
      product_three_distinct hd.1 hd.2.1 hd.2.2]
  · rw [if_neg hd, if_neg hd]

theorem tripleDistinct_le_cartesian {B : Finset α} {a : α → ℝ} {F : α → α → α → ℝ}
    (ha : ∀ p ∈ B, 0 ≤ a p)
    (hF : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, 0 ≤ F p q r) :
    tripleDistinct B a F ≤ tripleCartesian B a F := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro q hq
  apply Finset.sum_le_sum
  intro r hr
  split_ifs
  · rfl
  · exact mul_nonneg (mul_nonneg (mul_nonneg (ha p hp) (ha q hq)) (ha r hr)) (hF p hp q hq r hr)

theorem triple_layer_le_cartesian {B : Finset α} {a t : α → ℝ} {G : ℝ → ℝ}
    (ha : ∀ p ∈ B, 0 ≤ a p)
    (hG : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, 0 ≤ G (t p*t q*t r)) :
    weightedSubsetLayer B a t G 3 ≤ tripleCartesian B a (fun p q r => G (t p*t q*t r)) := by
  rw [← tripleDistinct_eq_layer]
  exact tripleDistinct_le_cartesian ha hG

/-- The pair Cartesian correction now bounds the actual subset layer. -/
theorem pair_layer_cartesian_bounds {B : Finset α} {a t : α → ℝ} {G : ℝ → ℝ} {M : ℝ}
    (hG : ∀ p ∈ B, 0 ≤ G (t p*t p) ∧ G (t p*t p) ≤ M) :
    0 ≤ pairCartesian B a (fun p q => G (t p*t q)) - weightedSubsetLayer B a t G 2 ∧
    pairCartesian B a (fun p q => G (t p*t q)) - weightedSubsetLayer B a t G 2 ≤ secondMass B a*M/2 := by
  rw [← pairDistinct_eq_layer]
  exact pair_diagonal_bounds hG

/-- For quadruples only the explicit moment and kernel envelopes are needed. -/
theorem quad_layer_cartesian_bounds {B : Finset α} {a t : α → ℝ} {G : ℝ → ℝ} {M K w : ℝ}
    (ha : ∀ p ∈ B, 0 ≤ a p) (hM : 0 ≤ M)
    (hG : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, ∀ s ∈ B,
      0 ≤ G (t p*t q*t r*t s) ∧ G (t p*t q*t r*t s) ≤ M)
    (hK : secondMass B a ≤ K) (hw : firstMass B a ≤ w) :
    0 ≤ quadCartesian B a (fun p q r s => G (t p*t q*t r*t s)) - weightedSubsetLayer B a t G 4 ∧
    quadCartesian B a (fun p q r s => G (t p*t q*t r*t s)) - weightedSubsetLayer B a t G 4 ≤ K*w^2*M/4 := by
  rw [← quadDistinct_eq_layer]
  exact quad_diagonal_of_moments ha hM hG hK hw

end Cartesian
end Goldbach

import Goldbach.HigherOrderJ0Envelope

/-! Weighted Cartesian diagonal bounds for the two even layers used by the
manuscript. These finite lemmas make no prime-distribution assumption. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace Cartesian

variable {α : Type*} [DecidableEq α]

def sum4 (B : Finset α) (F : α → α → α → α → ℝ) : ℝ :=
  ∑ p ∈ B, ∑ q ∈ B, ∑ r ∈ B, ∑ s ∈ B, F p q r s

def distinct4 (p q r s : α) : Prop :=
  p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s

instance (p q r s : α) : Decidable (distinct4 p q r s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def firstMass (B : Finset α) (a : α → ℝ) := ∑ p ∈ B, a p

def secondMass (B : Finset α) (a : α → ℝ) := ∑ p ∈ B, (a p)^2

omit [DecidableEq α] in
theorem firstMass_nonneg {B : Finset α} {a : α → ℝ}
    (ha : ∀ p ∈ B, 0 ≤ a p) : 0 ≤ firstMass B a :=
  Finset.sum_nonneg ha

omit [DecidableEq α] in
theorem secondMass_nonneg (B : Finset α) (a : α → ℝ) :
    0 ≤ secondMass B a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [DecidableEq α] in
theorem sum4_le_sum4 {B : Finset α} {F G : α → α → α → α → ℝ}
    (h : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, ∀ s ∈ B, F p q r s ≤ G p q r s) :
    sum4 B F ≤ sum4 B G := by
  exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
    Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => h p hp q hq r hr s hs

omit [DecidableEq α] in
theorem sum4_nonneg {B : Finset α} {F : α → α → α → α → ℝ}
    (h : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, ∀ s ∈ B, 0 ≤ F p q r s) :
    0 ≤ sum4 B F := by
  exact Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq =>
    Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs => h p hp q hq r hr s hs

theorem sum4_collision_12 (B : Finset α) (a : α → ℝ) :
    sum4 B (fun p q r s => if p = q then a p*a q*a r*a s else 0) =
      secondMass B a * (firstMass B a)^2 := by
  classical
  unfold sum4 secondMass firstMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', if_pos hp]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

omit [DecidableEq α] in
theorem sum4_swap12 (B : Finset α) (F : α → α → α → α → ℝ) :
    sum4 B (fun p q r s => F q p r s) = sum4 B F := by
  unfold sum4
  rw [Finset.sum_comm]

omit [DecidableEq α] in
theorem sum4_swap23 (B : Finset α) (F : α → α → α → α → ℝ) :
    sum4 B (fun p q r s => F p r q s) = sum4 B F := by
  unfold sum4
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]

omit [DecidableEq α] in
theorem sum4_swap34 (B : Finset α) (F : α → α → α → α → ℝ) :
    sum4 B (fun p q r s => F p q s r) = sum4 B F := by
  unfold sum4
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

theorem sum4_collision_13 (B : Finset α) (a : α → ℝ) :
    sum4 B (fun p q r s => if p = r then a p*a q*a r*a s else 0) =
      secondMass B a * (firstMass B a)^2 := by
  have h := sum4_swap23 B (fun p q r s => if p = q then a p*a q*a r*a s else 0)
  simp only at h
  calc
    _ = sum4 B (fun p q r s => if p = r then a p*a r*a q*a s else 0) := by
      congr 1; funext p q r s; split_ifs <;> ring
    _ = _ := h.trans (sum4_collision_12 B a)

theorem sum4_collision_14 (B : Finset α) (a : α → ℝ) :
    sum4 B (fun p q r s => if p = s then a p*a q*a r*a s else 0) =
      secondMass B a * (firstMass B a)^2 := by
  have h := sum4_swap34 B (fun p q r s => if p = r then a p*a q*a r*a s else 0)
  simp only at h
  calc
    _ = sum4 B (fun p q r s => if p = s then a p*a q*a s*a r else 0) := by
      congr 1; funext p q r s; split_ifs <;> ring
    _ = _ := h.trans (sum4_collision_13 B a)

theorem sum4_collision_23 (B : Finset α) (a : α → ℝ) :
    sum4 B (fun p q r s => if q = r then a p*a q*a r*a s else 0) =
      secondMass B a * (firstMass B a)^2 := by
  have h := sum4_swap12 B (fun p q r s => if p = r then a p*a q*a r*a s else 0)
  simp only at h
  calc
    _ = sum4 B (fun p q r s => if q = r then a q*a p*a r*a s else 0) := by
      congr 1; funext p q r s; split_ifs <;> ring
    _ = _ := h.trans (sum4_collision_13 B a)

theorem sum4_collision_24 (B : Finset α) (a : α → ℝ) :
    sum4 B (fun p q r s => if q = s then a p*a q*a r*a s else 0) =
      secondMass B a * (firstMass B a)^2 := by
  have h := sum4_swap34 B (fun p q r s => if q = r then a p*a q*a r*a s else 0)
  simp only at h
  calc
    _ = sum4 B (fun p q r s => if q = s then a p*a q*a s*a r else 0) := by
      congr 1; funext p q r s; split_ifs <;> ring
    _ = _ := h.trans (sum4_collision_23 B a)

theorem sum4_collision_34 (B : Finset α) (a : α → ℝ) :
    sum4 B (fun p q r s => if r = s then a p*a q*a r*a s else 0) =
      secondMass B a * (firstMass B a)^2 := by
  have h := sum4_swap23 B (fun p q r s => if q = s then a p*a q*a r*a s else 0)
  simp only at h
  calc
    _ = sum4 B (fun p q r s => if r = s then a p*a r*a q*a s else 0) := by
      congr 1; funext p q r s; split_ifs <;> ring
    _ = _ := h.trans (sum4_collision_24 B a)

/-- A repeated quadruple lies on at least one of the six pair diagonals. -/
theorem repeated4_indicator_le (p q r s : α) {x : ℝ} (hx : 0 ≤ x) :
    (if distinct4 p q r s then 0 else x) ≤
      (if p = q then x else 0) + (if p = r then x else 0) +
      (if p = s then x else 0) + (if q = r then x else 0) +
      (if q = s then x else 0) + (if r = s then x else 0) := by
  by_cases hd : distinct4 p q r s
  · rw [if_pos hd]
    positivity
  · rw [if_neg hd]
    simp only [distinct4, not_and_or, not_not] at hd
    rcases hd with h | h | h | h | h | h <;>
      simp only [h, ite_true] <;> split_ifs <;> linarith

/-- The weighted mass of repeated ordered quadruples is at most 6 K S². -/
theorem repeated4_mass_le {B : Finset α} {a : α → ℝ}
    (ha : ∀ p ∈ B, 0 ≤ a p) :
    sum4 B (fun p q r s => if distinct4 p q r s then 0 else a p*a q*a r*a s) ≤
      6 * secondMass B a * (firstMass B a)^2 := by
  calc
    _ ≤ sum4 B (fun p q r s =>
      (if p = q then a p*a q*a r*a s else 0) +
      (if p = r then a p*a q*a r*a s else 0) +
      (if p = s then a p*a q*a r*a s else 0) +
      (if q = r then a p*a q*a r*a s else 0) +
      (if q = s then a p*a q*a r*a s else 0) +
      (if r = s then a p*a q*a r*a s else 0)) := by
        apply sum4_le_sum4
        intro p hp q hq r hr s hs
        exact repeated4_indicator_le p q r s
          (mul_nonneg (mul_nonneg (mul_nonneg (ha p hp) (ha q hq)) (ha r hr)) (ha s hs))
    _ = _ := by
      simp only [sum4, Finset.sum_add_distrib]
      change sum4 B _ + sum4 B _ + sum4 B _ + sum4 B _ + sum4 B _ + sum4 B _ = _
      rw [sum4_collision_12, sum4_collision_13, sum4_collision_14,
        sum4_collision_23, sum4_collision_24, sum4_collision_34]
      ring

/-- Factorially normalized Cartesian and distinct pair sums. -/
def pairCartesian (B : Finset α) (a : α → ℝ) (F : α → α → ℝ) :=
  (∑ p ∈ B, ∑ q ∈ B, a p*a q*F p q) / 2

def pairDistinct (B : Finset α) (a : α → ℝ) (F : α → α → ℝ) :=
  (∑ p ∈ B, ∑ q ∈ B, if p ≠ q then a p*a q*F p q else 0) / 2

def quadCartesian (B : Finset α) (a : α → ℝ) (F : α → α → α → α → ℝ) :=
  sum4 B (fun p q r s => a p*a q*a r*a s*F p q r s) / 24

def quadDistinct (B : Finset α) (a : α → ℝ) (F : α → α → α → α → ℝ) :=
  sum4 B (fun p q r s => if distinct4 p q r s then a p*a q*a r*a s*F p q r s else 0) / 24

theorem pair_diagonal_identity (B : Finset α) (a : α → ℝ) (F : α → α → ℝ) :
    pairCartesian B a F - pairDistinct B a F =
      (∑ p ∈ B, (a p)^2 * F p p) / 2 := by
  unfold pairCartesian pairDistinct
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ q ∈ B, if p = q then (a p)^2 * F p p else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : p = q
      · subst q; simp [sq]
      · simp [h]
    _ = _ := by simp [hp]

theorem pair_diagonal_bounds {B : Finset α} {a : α → ℝ} {F : α → α → ℝ}
    {M : ℝ} (hF : ∀ p ∈ B, 0 ≤ F p p ∧ F p p ≤ M) :
    0 ≤ pairCartesian B a F - pairDistinct B a F ∧
    pairCartesian B a F - pairDistinct B a F ≤ secondMass B a * M / 2 := by
  rw [pair_diagonal_identity]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun p hp => mul_nonneg (sq_nonneg _) (hF p hp).1) (by norm_num)
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [secondMass, Finset.sum_mul]
    exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hF p hp).2 (sq_nonneg _)

theorem quad_diagonal_identity (B : Finset α) (a : α → ℝ) (F : α → α → α → α → ℝ) :
    quadCartesian B a F - quadDistinct B a F =
      sum4 B (fun p q r s => if distinct4 p q r s then 0 else a p*a q*a r*a s*F p q r s) / 24 := by
  unfold quadCartesian quadDistinct sum4
  rw [← sub_div]
  apply congrArg (fun x : ℝ => x / 24)
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp

/-- The factor 6/4! is exactly 1/4 = 1/(2(4-2)!). -/
theorem quad_diagonal_bounds {B : Finset α} {a : α → ℝ} {F : α → α → α → α → ℝ}
    {M : ℝ} (ha : ∀ p ∈ B, 0 ≤ a p) (hM : 0 ≤ M)
    (hF : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, ∀ s ∈ B,
      0 ≤ F p q r s ∧ F p q r s ≤ M) :
    0 ≤ quadCartesian B a F - quadDistinct B a F ∧
    quadCartesian B a F - quadDistinct B a F ≤ secondMass B a * (firstMass B a)^2 * M / 4 := by
  rw [quad_diagonal_identity]
  have hmass : sum4 B (fun p q r s => if distinct4 p q r s then 0 else a p*a q*a r*a s*F p q r s) ≤
      (6 * secondMass B a * (firstMass B a)^2) * M := by
    calc
      _ ≤ sum4 B (fun p q r s => (if distinct4 p q r s then 0 else a p*a q*a r*a s)*M) := by
        apply sum4_le_sum4
        intro p hp q hq r hr s hs
        split_ifs
        · simp
        · apply mul_le_mul_of_nonneg_left (hF p hp q hq r hr s hs).2
          exact mul_nonneg (mul_nonneg (mul_nonneg (ha p hp) (ha q hq)) (ha r hr)) (ha s hs)
      _ = sum4 B (fun p q r s => if distinct4 p q r s then 0 else a p*a q*a r*a s) * M := by
        simp only [sum4, ← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (repeated4_mass_le ha) hM
  constructor
  · apply div_nonneg _ (by norm_num)
    apply sum4_nonneg
    intro p hp q hq r hr s hs
    split_ifs
    · rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ha p hp) (ha q hq)) (ha r hr)) (ha s hs))
        (hF p hp q hq r hr s hs).1
  · linarith

/-- Replace the first and second moments by independently certified envelopes. -/
theorem quad_diagonal_of_moments {B : Finset α} {a : α → ℝ}
    {F : α → α → α → α → ℝ} {M K w : ℝ}
    (ha : ∀ p ∈ B, 0 ≤ a p) (hM : 0 ≤ M)
    (hF : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, ∀ s ∈ B,
      0 ≤ F p q r s ∧ F p q r s ≤ M)
    (hK : secondMass B a ≤ K) (hw : firstMass B a ≤ w) :
    0 ≤ quadCartesian B a F - quadDistinct B a F ∧
    quadCartesian B a F - quadDistinct B a F ≤ K * w^2 * M / 4 := by
  have h := quad_diagonal_bounds ha hM hF
  have hS := firstMass_nonneg ha
  have hK0 := (secondMass_nonneg B a).trans hK
  have hsq : (firstMass B a)^2 ≤ w^2 := by nlinarith
  refine ⟨h.1, h.2.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ hM
  exact mul_le_mul hK hsq (sq_nonneg _) hK0

end Cartesian
end Goldbach

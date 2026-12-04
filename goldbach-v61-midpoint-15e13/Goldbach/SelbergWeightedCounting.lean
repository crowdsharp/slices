import Goldbach.SelbergMainTerm

/-! Finite square-sieve majorization and full quadratic CRT error aggregation.
The condition C may select any subfamily of the interval. -/
set_option maxHeartbeats 800000
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SelbergCounting
open Classical

def intersectionCount (T : Finset ℕ) (C : ℕ → Prop) (B : ℕ → ℕ → Prop)
    (d : Finset ℕ) : ℕ := by
  classical
  exact (T.filter (fun t => C t ∧ ∀ p ∈ d, B p t)).card

def survivorCount (T P : Finset ℕ) (C : ℕ → Prop) (B : ℕ → ℕ → Prop) : ℕ := by
  classical
  exact (T.filter (fun t => C t ∧ ∀ p ∈ P, ¬B p t)).card

def squareSum (T : Finset ℕ) (C : ℕ → Prop) (B : ℕ → ℕ → Prop)
    (D : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : ℝ := by
  classical
  exact ∑ t ∈ T.filter C, (∑ d ∈ D, if ∀ p ∈ d, B p t then w d else 0)^2

theorem intersection_union (B : ℕ → ℕ → Prop) (t : ℕ) (d e : Finset ℕ) :
    (∀ p ∈ d ∪ e, B p t) ↔ (∀ p ∈ d, B p t) ∧ (∀ p ∈ e, B p t) := by
  simp only [Finset.mem_union, or_imp, forall_and]

theorem squareSum_expansion (T : Finset ℕ) (C : ℕ → Prop) (B : ℕ → ℕ → Prop)
    (D : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) :
    squareSum T C B D w = ∑ d ∈ D, ∑ e ∈ D,
      w d*w e*(intersectionCount T C B (d ∪ e) : ℝ) := by
  classical
  unfold squareSum
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have hc : (∑ t ∈ T.filter C, if ∀ p ∈ d ∪ e, B p t then (1 : ℝ) else 0) =
      (intersectionCount T C B (d ∪ e) : ℝ) := by
    simp [intersectionCount, ← Finset.sum_filter, Finset.filter_filter]
  rw [← hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [intersection_union]
  split_ifs <;> simp_all [mul_comm]

theorem square_sum_eq_one_on_survivor (P : Finset ℕ) (B : ℕ → ℕ → Prop)
    (D : Finset (Finset ℕ)) (w : Finset ℕ → ℝ)
    (hDP : ∀ d ∈ D, d ⊆ P) (he : ∅ ∈ D) (hw : w ∅ = 1)
    {t : ℕ} (ht : ∀ p ∈ P, ¬B p t) :
    (∑ d ∈ D, if ∀ p ∈ d, B p t then w d else 0)^2 = 1 := by
  classical
  have hs : (∑ d ∈ D, if ∀ p ∈ d, B p t then w d else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem ∅ he]
    · simp [hw]
    · intro d hd hne
      have hn : ¬∀ p ∈ d, B p t := by
        obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact fun h => ht p (hDP d hd hp) (h p hp)
      simp [hn]
  rw [hs]
  norm_num

theorem survivorCount_le_squareSum (T P : Finset ℕ) (C : ℕ → Prop)
    (B : ℕ → ℕ → Prop) (D : Finset (Finset ℕ)) (w : Finset ℕ → ℝ)
    (hDP : ∀ d ∈ D, d ⊆ P) (he : ∅ ∈ D) (hw : w ∅ = 1) :
    (survivorCount T P C B : ℝ) ≤ squareSum T C B D w := by
  classical
  have hfilter : T.filter (fun t => C t ∧ ∀ p ∈ P, ¬B p t) ⊆ T.filter C := by
    intro t ht
    obtain ⟨hT,hC,hB⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hT,hC⟩
  calc
    _ = ∑ t ∈ T.filter (fun t => C t ∧ ∀ p ∈ P, ¬B p t),
        (∑ d ∈ D, if ∀ p ∈ d, B p t then w d else 0)^2 := by
      rw [show (∑ t ∈ T.filter (fun t => C t ∧ ∀ p ∈ P, ¬B p t),
          (∑ d ∈ D, if ∀ p ∈ d, B p t then w d else 0)^2) =
          ∑ _t ∈ T.filter (fun t => C t ∧ ∀ p ∈ P, ¬B p t), (1 : ℝ) by
        apply Finset.sum_congr rfl
        intro t ht
        exact square_sum_eq_one_on_survivor P B D w hDP he hw (Finset.mem_filter.mp ht).2.2]
      simp [survivorCount]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hfilter (fun _ _ _ => sq_nonneg _)

theorem root_product_union_le (N : ℕ) (d e : Finset ℕ) :
    (∏ p ∈ d ∪ e, (nu N p : ℝ)) ≤
      (∏ p ∈ d, (nu N p : ℝ))*(∏ p ∈ e, (nu N p : ℝ)) := by
  have hi : (1 : ℝ) ≤ ∏ p ∈ d ∩ e, (nu N p : ℝ) :=
    calc
      1 = ∏ _p ∈ d ∩ e, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun p _ => by exact_mod_cast (nu_bounds N p).1)
  calc
    _ ≤ (∏ p ∈ d ∪ e, (nu N p : ℝ))*(∏ p ∈ d ∩ e, (nu N p : ℝ)) :=
      le_mul_of_one_le_right (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg _)) hi
    _ = _ := Finset.prod_union_inter

theorem quadratic_error_le_square (N : ℕ) (D : Finset (Finset ℕ))
    (w : Finset ℕ → ℝ) (r : Finset ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hr : ∀ d ∈ D, ∀ e ∈ D, |r (d ∪ e)| ≤ E*(∏ p ∈ d ∪ e, (nu N p : ℝ))) :
    |∑ d ∈ D, ∑ e ∈ D, w d*w e*r (d ∪ e)| ≤
      E*(∑ d ∈ D, |w d| *(∏ p ∈ d, (nu N p : ℝ)))^2 := by
  calc
    _ ≤ ∑ d ∈ D, |∑ e ∈ D, w d*w e*r (d ∪ e)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, |w d*w e*r (d ∪ e)| :=
      Finset.sum_le_sum (fun d _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d ∈ D, ∑ e ∈ D,
        |w d| *|w e| *(E*((∏ p ∈ d, (nu N p : ℝ))*(∏ p ∈ e, (nu N p : ℝ)))) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((hr d hd e he).trans (mul_le_mul_of_nonneg_left (root_product_union_le N d e) hE))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      ring

theorem squareSum_discrepancy (N : ℕ) (T : Finset ℕ) (C : ℕ → Prop)
    (B : ℕ → ℕ → Prop) (D : Finset (Finset ℕ)) (w : Finset ℕ → ℝ)
    (X : ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hr : ∀ d ∈ D, ∀ e ∈ D,
      |(intersectionCount T C B (d ∪ e) : ℝ)-X*(∏ p ∈ d ∪ e, (nu N p : ℝ)/p)| ≤
        E*(∏ p ∈ d ∪ e, (nu N p : ℝ))) :
    |squareSum T C B D w-X*(∑ d ∈ D, ∑ e ∈ D,
        w d*w e*(∏ p ∈ d ∪ e, (nu N p : ℝ)/p))| ≤
      E*(∑ d ∈ D, |w d| *(∏ p ∈ d, (nu N p : ℝ)))^2 := by
  rw [squareSum_expansion]
  have he : (∑ d ∈ D, ∑ e ∈ D, w d*w e*(intersectionCount T C B (d ∪ e) : ℝ))-
      X*(∑ d ∈ D, ∑ e ∈ D, w d*w e*(∏ p ∈ d ∪ e, (nu N p : ℝ)/p)) =
      ∑ d ∈ D, ∑ e ∈ D, w d*w e*((intersectionCount T C B (d ∪ e) : ℝ)-
        X*(∏ p ∈ d ∪ e, (nu N p : ℝ)/p)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    ring
  rw [he]
  exact quadratic_error_le_square N D w
    (fun s => (intersectionCount T C B s : ℝ)-X*(∏ p ∈ s, (nu N p : ℝ)/p)) hE hr

end SelbergCounting
end Goldbach

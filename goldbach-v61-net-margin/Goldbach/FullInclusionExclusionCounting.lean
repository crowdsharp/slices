import Goldbach.ArithmeticSelbergCounting
import Goldbach.FullLevelSelberg

/-! Exact finite inclusion-exclusion and its linear CRT remainder.
The counting identities apply to arbitrary conditions and bad predicates. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports

theorem pointwise_inclusion_exclusion (P : Finset ℕ) (B : ℕ → ℕ → Prop) (t : ℕ) :
    (∑ s ∈ P.powerset, if ∀ p ∈ s, B p t then (-1 : ℝ)^s.card else 0) =
      if ∀ p ∈ P, ¬B p t then 1 else 0 := by
  have hf : P.powerset.filter (fun s => ∀ p ∈ s, B p t) =
      (P.filter (fun p => B p t)).powerset := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hs,hB⟩ p hp
      exact Finset.mem_filter.mpr ⟨hs hp,hB p hp⟩
    · intro h
      exact ⟨fun p hp => (Finset.mem_filter.mp (h hp)).1,
        fun p hp => (Finset.mem_filter.mp (h hp)).2⟩
  rw [← Finset.sum_filter, hf, SelbergKernel.selbergSubset_sign_sum]
  have he : P.filter (fun p => B p t) = ∅ ↔ ∀ p ∈ P, ¬B p t := by
    simp only [Finset.filter_eq_empty_iff]
  simp only [he]

theorem intersectionCount_eq_sum (T : Finset ℕ) (C : ℕ → Prop)
    (B : ℕ → ℕ → Prop) (s : Finset ℕ) :
    (intersectionCount T C B s : ℝ) =
      ∑ t ∈ T.filter C, if ∀ p ∈ s, B p t then (1 : ℝ) else 0 := by
  simp [intersectionCount, ← Finset.sum_filter, Finset.filter_filter]

theorem survivorCount_inclusion_exclusion (T P : Finset ℕ) (C : ℕ → Prop)
    (B : ℕ → ℕ → Prop) :
    (survivorCount T P C B : ℝ) =
      ∑ s ∈ P.powerset, (-1 : ℝ)^s.card*(intersectionCount T C B s : ℝ) := by
  have hc : (survivorCount T P C B : ℝ) =
      ∑ t ∈ T.filter C, if ∀ p ∈ P, ¬B p t then (1 : ℝ) else 0 := by
    simp [survivorCount, ← Finset.sum_filter, Finset.filter_filter]
  rw [hc]
  simp_rw [← pointwise_inclusion_exclusion P B]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [intersectionCount_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  split_ifs <;> ring

theorem alternating_density (P : Finset ℕ) (g : ℕ → ℝ) :
    (∑ s ∈ P.powerset, (-1 : ℝ)^s.card*(∏ p ∈ s, g p)) =
      ∏ p ∈ P, (1-g p) := by
  rw [Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one]

theorem survivorCount_linear_discrepancy (N : ℕ) (T P : Finset ℕ)
    (C : ℕ → Prop) (B : ℕ → ℕ → Prop) (X E : ℝ)
    (hr : ∀ s ⊆ P,
      |(intersectionCount T C B s : ℝ)-X*(∏ p ∈ s, (nu N p : ℝ)/p)| ≤
        E*(∏ p ∈ s, (nu N p : ℝ))) :
    |(survivorCount T P C B : ℝ)-X*goldbachDensity N P| ≤
      E*(∏ p ∈ P, (1+(nu N p : ℝ))) := by
  rw [survivorCount_inclusion_exclusion, goldbachDensity, ← alternating_density,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ s ∈ P.powerset,
        |(-1 : ℝ)^s.card*(intersectionCount T C B s : ℝ)-
          X*((-1 : ℝ)^s.card*(∏ p ∈ s, (nu N p : ℝ)/p))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ P.powerset, E*(∏ p ∈ s, (nu N p : ℝ)) := by
      apply Finset.sum_le_sum
      intro s hs
      have he : (-1 : ℝ)^s.card*(intersectionCount T C B s : ℝ)-
          X*((-1 : ℝ)^s.card*(∏ p ∈ s, (nu N p : ℝ)/p)) =
          (-1 : ℝ)^s.card*((intersectionCount T C B s : ℝ)-
            X*(∏ p ∈ s, (nu N p : ℝ)/p)) := by ring
      rw [he, abs_mul, abs_pow]
      norm_num only [abs_neg, abs_one, one_pow, one_mul]
      exact hr s (Finset.mem_powerset.mp hs)
    _ = _ := by rw [← Finset.mul_sum, LogDP.powerset_weight_sum, LogDP.eulerMass]

theorem powerset_squareSum_eq_survivor (T P : Finset ℕ) (C : ℕ → Prop)
    (B : ℕ → ℕ → Prop) :
    squareSum T C B P.powerset (fun s => (-1 : ℝ)^s.card) =
      (survivorCount T P C B : ℝ) := by
  have hc : (survivorCount T P C B : ℝ) =
      ∑ t ∈ T.filter C, if ∀ p ∈ P, ¬B p t then (1 : ℝ) else 0 := by
    simp [survivorCount, ← Finset.sum_filter, Finset.filter_filter]
  rw [squareSum, hc]
  apply Finset.sum_congr rfl
  intro t ht
  rw [pointwise_inclusion_exclusion]
  split_ifs <;> norm_num

end SelbergCounting
end Goldbach

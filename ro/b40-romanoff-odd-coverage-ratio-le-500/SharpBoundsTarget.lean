/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b40-romanoff-odd-coverage-ratio-le-500/ (exclude .lake/) -/

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Proportion of Odd Integers in [5, 499] Representable as p + 2^k (k ≥ 1) ≥ C (`|{5 <= n <= 499 odd : exists p prime, k >= 1, p + 2^k = n}| / 248 >= C  (9/10 -> sharp 121/124)`). -/
def target_pred (C : ℝ) : Prop :=
  C * 248 ≤ ((((Finset.Icc 5 499).filter (fun n => n % 2 = 1 ∧ ∃ k ∈ Finset.Icc 1 9, 2 ^ k < n ∧ Nat.Prime (n - 2 ^ k))).card : ℕ) : ℝ)

private def primeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 31).all (fun d => decide (n ≤ d ∨ ¬ d ∣ n))

private theorem primeFast_correct {n : ℕ} (hn : n ≤ 1024) :
    primeFast n = true ↔ Nat.Prime n := by
  simp only [primeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1]
  constructor
  · rintro ⟨h₂, hcheck⟩
    by_contra hcomp
    have hmf₂ := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hmflt := (Nat.not_prime_iff_minFac_lt h₂).mp hcomp
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
    have hmf₃₃ : n.minFac < 33 := by
      by_contra hlarge
      have hmono : (33 : ℕ)^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    exact (hcheck n.minFac ⟨hmf₂, hmf₃₃⟩).elim (by omega) (fun h => h (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d hd
    by_cases h : n ≤ d
    · exact Or.inl h
    · exact Or.inr ((Nat.prime_def_lt'.mp hp).2 d hd.1 (by omega))


private def selected (n : ℕ) : Prop :=
  n % 2 = 1 ∧ (List.range' 1 9).any
    (fun k => decide (2 ^ k < n) && primeFast (n - 2 ^ k)) = true

private instance : DecidablePred selected := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ = true))

private theorem exact_filter :
    (Finset.Icc 5 499).filter (fun n => n % 2 = 1 ∧
      ∃ k ∈ Finset.Icc 1 9, 2 ^ k < n ∧ Nat.Prime (n - 2 ^ k)) =
    (Finset.Icc 5 499).filter selected := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right (fun hn => ?_)
  unfold selected
  simp only [List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, decide_eq_true_eq]
  have hdiff (k : ℕ) : n - 2 ^ k ≤ 1024 :=
    le_trans (Nat.sub_le _ _) (le_trans hn.2 (by decide))
  constructor
  · rintro ⟨ho, k, hk, hc, hp⟩
    exact ⟨ho, k, ⟨hk.1, by omega⟩, hc, (primeFast_correct (hdiff k)).2 hp⟩
  · rintro ⟨ho, k, hk, hc, hp⟩
    exact ⟨ho, k, ⟨hk.1, by omega⟩, hc, (primeFast_correct (hdiff k)).1 hp⟩


private def count (a b : ℕ) : ℕ := ((Finset.Icc a b).filter selected).card

private theorem split_count (a b c : ℕ) (hab : a ≤ b) (hbc : b < c) :
    count a c = count a b + count (b + 1) c := by
  have hu : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    apply Finset.disjoint_left.mpr
    intro n h₁ h₂
    have h₁' := Finset.mem_Icc.mp h₁
    have h₂' := Finset.mem_Icc.mp h₂
    omega
  unfold count
  rw [← hu]
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

private theorem checked_5 : count 5 29 = 13 := rfl

private theorem checked_30 : count 30 54 = 12 := rfl

private theorem checked_55 : count 55 79 = 13 := rfl

private theorem checked_80 : count 80 104 = 12 := rfl

private theorem checked_105 : count 105 129 = 12 := rfl

private theorem checked_130 : count 130 154 = 11 := rfl

private theorem checked_155 : count 155 179 = 13 := rfl

private theorem checked_180 : count 180 204 = 12 := rfl

private theorem checked_205 : count 205 229 = 13 := rfl

private theorem checked_230 : count 230 254 = 11 := rfl

private theorem checked_255 : count 255 279 = 13 := rfl

private theorem checked_280 : count 280 304 = 12 := rfl

private theorem checked_305 : count 305 329 = 13 := rfl

private theorem checked_330 : count 330 354 = 10 := rfl

private theorem checked_355 : count 355 379 = 12 := rfl

private theorem checked_380 : count 380 404 = 12 := rfl

private theorem checked_405 : count 405 429 = 13 := rfl

private theorem checked_430 : count 430 454 = 12 := rfl

private theorem checked_455 : count 455 479 = 13 := rfl

private theorem checked_480 : count 480 499 = 10 := rfl

private theorem total_count : count 5 499 = 242 := by
  rw [split_count 5 29 499 (by omega) (by omega), checked_5]
  rw [split_count 30 54 499 (by omega) (by omega), checked_30]
  rw [split_count 55 79 499 (by omega) (by omega), checked_55]
  rw [split_count 80 104 499 (by omega) (by omega), checked_80]
  rw [split_count 105 129 499 (by omega) (by omega), checked_105]
  rw [split_count 130 154 499 (by omega) (by omega), checked_130]
  rw [split_count 155 179 499 (by omega) (by omega), checked_155]
  rw [split_count 180 204 499 (by omega) (by omega), checked_180]
  rw [split_count 205 229 499 (by omega) (by omega), checked_205]
  rw [split_count 230 254 499 (by omega) (by omega), checked_230]
  rw [split_count 255 279 499 (by omega) (by omega), checked_255]
  rw [split_count 280 304 499 (by omega) (by omega), checked_280]
  rw [split_count 305 329 499 (by omega) (by omega), checked_305]
  rw [split_count 330 354 499 (by omega) (by omega), checked_330]
  rw [split_count 355 379 499 (by omega) (by omega), checked_355]
  rw [split_count 380 404 499 (by omega) (by omega), checked_380]
  rw [split_count 405 429 499 (by omega) (by omega), checked_405]
  rw [split_count 430 454 499 (by omega) (by omega), checked_430]
  rw [split_count 455 479 499 (by omega) (by omega), checked_455]
  rw [checked_480]

theorem target_bound : target_pred (121 / 124) := by
  unfold target_pred
  rw [exact_filter]
  change (121 / 124 : ℝ) * 248 ≤ (↑(count 5 499) : ℝ)
  rw [total_count] <;> norm_num

#print axioms target_bound

end SharpBounds

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cr/b46-crocker-polignac-uncovered-odd-count-le-999/ (exclude .lake/) -/

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- De Polignac–Romanoff Uncovered Odd Integer Count #{3 ≤ n ≤ 999 Odd : ∀ k ≥ 1, n − 2^k Not Prime} ≤ C (Exact 18) (`|{1 <= m <= 499 : forall 1 <= k <= 10, 2*m + 1 - 2^k not prime}| <= C  (30 -> sharp 18 of 499)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 499).filter (fun m => ∀ k ∈ Finset.Icc 1 10, 2 ^ k + 2 ≤ 2 * m + 1 → ¬ Nat.Prime (2 * m + 1 - 2 ^ k))).card : ℕ) : ℝ) ≤ C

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
  (List.range' 1 10).all (fun k =>
    decide (2 ^ k + 2 ≤ 2 * n + 1) == false || !primeFast (2 * n + 1 - 2 ^ k)) = true

private instance : DecidablePred selected := fun n =>
  inferInstanceAs (Decidable (_ = true))

private theorem exact_filter :
    (Finset.Icc 1 499).filter (fun n => ∀ k ∈ Finset.Icc 1 10,
      2 ^ k + 2 ≤ 2 * n + 1 → ¬ Nat.Prime (2 * n + 1 - 2 ^ k)) =
    (Finset.Icc 1 499).filter selected := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right (fun hn => ?_)
  unfold selected
  simp only [List.all_eq_true, List.mem_range'_1, Finset.mem_Icc]
  have hdiff (k : ℕ) : 2 * n + 1 - 2 ^ k ≤ 1024 := le_trans (Nat.sub_le _ _) (by omega)
  constructor
  · intro h k hk
    by_cases h₂ : 2 ^ k + 2 ≤ 2 * n + 1
    · have hnprime := h k ⟨hk.1, by omega⟩ h₂
      have hf : primeFast (2 * n + 1 - 2 ^ k) = false :=
        Bool.eq_false_iff.mpr (fun ht => hnprime ((primeFast_correct (hdiff k)).1 ht))
      simp [h₂, hf]
    · simp [h₂]
  · intro h k hk h₂ hp
    have hf := (primeFast_correct (hdiff k)).2 hp
    have hf' := h k ⟨hk.1, by omega⟩
    simp [h₂, hf] at hf'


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

private theorem checked_1 : count 1 25 = 1 := rfl

private theorem checked_26 : count 26 50 = 0 := rfl

private theorem checked_51 : count 51 75 = 2 := rfl

private theorem checked_76 : count 76 100 = 0 := rfl

private theorem checked_101 : count 101 125 = 1 := rfl

private theorem checked_126 : count 126 150 = 0 := rfl

private theorem checked_151 : count 151 175 = 2 := rfl

private theorem checked_176 : count 176 200 = 1 := rfl

private theorem checked_201 : count 201 225 = 0 := rfl

private theorem checked_226 : count 226 250 = 0 := rfl

private theorem checked_251 : count 251 275 = 1 := rfl

private theorem checked_276 : count 276 300 = 1 := rfl

private theorem checked_301 : count 301 325 = 0 := rfl

private theorem checked_326 : count 326 350 = 1 := rfl

private theorem checked_351 : count 351 375 = 0 := rfl

private theorem checked_376 : count 376 400 = 1 := rfl

private theorem checked_401 : count 401 425 = 1 := rfl

private theorem checked_426 : count 426 450 = 1 := rfl

private theorem checked_451 : count 451 475 = 2 := rfl

private theorem checked_476 : count 476 499 = 3 := rfl

private theorem total_count : count 1 499 = 18 := by
  rw [split_count 1 25 499 (by omega) (by omega), checked_1]
  rw [split_count 26 50 499 (by omega) (by omega), checked_26]
  rw [split_count 51 75 499 (by omega) (by omega), checked_51]
  rw [split_count 76 100 499 (by omega) (by omega), checked_76]
  rw [split_count 101 125 499 (by omega) (by omega), checked_101]
  rw [split_count 126 150 499 (by omega) (by omega), checked_126]
  rw [split_count 151 175 499 (by omega) (by omega), checked_151]
  rw [split_count 176 200 499 (by omega) (by omega), checked_176]
  rw [split_count 201 225 499 (by omega) (by omega), checked_201]
  rw [split_count 226 250 499 (by omega) (by omega), checked_226]
  rw [split_count 251 275 499 (by omega) (by omega), checked_251]
  rw [split_count 276 300 499 (by omega) (by omega), checked_276]
  rw [split_count 301 325 499 (by omega) (by omega), checked_301]
  rw [split_count 326 350 499 (by omega) (by omega), checked_326]
  rw [split_count 351 375 499 (by omega) (by omega), checked_351]
  rw [split_count 376 400 499 (by omega) (by omega), checked_376]
  rw [split_count 401 425 499 (by omega) (by omega), checked_401]
  rw [split_count 426 450 499 (by omega) (by omega), checked_426]
  rw [split_count 451 475 499 (by omega) (by omega), checked_451]
  rw [checked_476]

theorem target_bound : target_pred 18 := by
  unfold target_pred
  rw [exact_filter]
  change (↑(count 1 499) : ℝ) ≤ 18
  rw [total_count] <;> norm_num

#print axioms target_bound

end SharpBounds

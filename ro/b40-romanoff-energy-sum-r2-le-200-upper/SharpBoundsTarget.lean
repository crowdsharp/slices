/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b40-romanoff-energy-sum-r2-le-200-upper/ (exclude .lake/) -/

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Finite Romanoff Second-Moment Energy (1/200) ∑_{n=1}^{200} r_R(n)² ≤ C (`(1/200) * sum_{n=1..200} |{k >= 1 : n > 2^k and Prime(n - 2^k)}|^2 <= C  (5 -> sharp 853/200 = 4.265)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 200).sum (fun n => (((Finset.Icc 1 8).filter (fun k => 2 ^ k < n ∧ Nat.Prime (n - 2 ^ k))).card) ^ 2) : ℕ) : ℝ) ≤ C * 200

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


private def weight (n : ℕ) : ℕ :=
  ((Finset.Icc 1 8).filter (fun k => 2 ^ k < n ∧ primeFast (n - 2 ^ k) = true)).card ^ 2

private theorem exact_weight {n : ℕ} (hn : n ≤ 200) :
    ((Finset.Icc 1 8).filter (fun k => 2 ^ k < n ∧ Nat.Prime (n - 2 ^ k))).card ^ 2 =
      weight n := by
  unfold weight
  congr 2
  ext k
  have hdiff : n - 2 ^ k ≤ 1024 := le_trans (Nat.sub_le _ _) (le_trans hn (by decide))
  simp only [Finset.mem_filter, primeFast_correct hdiff]


private def count (a b : ℕ) : ℕ := (Finset.Icc a b).sum weight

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
  exact Finset.sum_union hd

private theorem checked_1 : count 1 20 = 40 := rfl

private theorem checked_21 : count 21 40 = 77 := rfl

private theorem checked_41 : count 41 60 = 67 := rfl

private theorem checked_61 : count 61 80 = 113 := rfl

private theorem checked_81 : count 81 100 = 71 := rfl

private theorem checked_101 : count 101 120 = 107 := rfl

private theorem checked_121 : count 121 140 = 82 := rfl

private theorem checked_141 : count 141 160 = 94 := rfl

private theorem checked_161 : count 161 180 = 91 := rfl

private theorem checked_181 : count 181 200 = 111 := rfl

private theorem total_count : count 1 200 = 853 := by
  rw [split_count 1 20 200 (by omega) (by omega), checked_1]
  rw [split_count 21 40 200 (by omega) (by omega), checked_21]
  rw [split_count 41 60 200 (by omega) (by omega), checked_41]
  rw [split_count 61 80 200 (by omega) (by omega), checked_61]
  rw [split_count 81 100 200 (by omega) (by omega), checked_81]
  rw [split_count 101 120 200 (by omega) (by omega), checked_101]
  rw [split_count 121 140 200 (by omega) (by omega), checked_121]
  rw [split_count 141 160 200 (by omega) (by omega), checked_141]
  rw [split_count 161 180 200 (by omega) (by omega), checked_161]
  rw [checked_181]

theorem target_bound : target_pred (853 / 200) := by
  unfold target_pred
  have h := Finset.sum_congr (s₁ := Finset.Icc (1 : ℕ) 200) rfl (fun n hn => exact_weight (Finset.mem_Icc.mp hn).2)
  change (↑((Finset.Icc 1 200).sum (fun n =>
    ((Finset.Icc 1 8).filter (fun k => 2 ^ k < n ∧ Nat.Prime (n - 2 ^ k))).card ^ 2)) : ℝ)
    ≤ (853 / 200) * 200
  rw [h]
  change (↑(count 1 200) : ℝ) ≤ (853 / 200) * 200
  rw [total_count] <;> norm_num

#print axioms target_bound

end SharpBounds

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/br/b36-brun-titchmarsh-modulus-q6-prefix-200-ratio/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Finite-Horizon Brun–Titchmarsh Ratio max_{20≤N≤200} π(N; 6, 1) log(N/6) / N ≤ C (`max_{20 <= N <= 200} pi(N; 6, 1) * log(N / 6) / N <= C  (0.3695098... at N = 199)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, 20 ≤ N ∧ N ≤ 200 → ((((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 6 = 1)).card : ℝ) * Real.log ((N : ℝ) / 6)) ≤ C * (N : ℝ)

private def primeTable : Finset ℕ := {7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199}

set_option maxRecDepth 2048 in
private theorem count_table (N : ℕ) (hN : N ≤ 200) :
    (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 6 = 1) =
      primeTable.filter (· ≤ N) := by
  have h199 : (Finset.Icc 1 199).filter (fun p => Nat.Prime p ∧ p % 6 = 1) = primeTable := by decide
  have h200 : (Finset.Icc 1 200).filter (fun p => Nat.Prime p ∧ p % 6 = 1) = primeTable := by
    have hsplit : Finset.Icc 1 200 = insert 200 (Finset.Icc 1 199) := by
      ext p
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.filter_insert]
    rw [ite_eq_right (by decide : ¬ (Nat.Prime 200 ∧ 200 % 6 = 1))]
    exact h199
  rw [← h200]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    exact ⟨⟨⟨hl, hu.trans hN⟩, hp⟩, hu⟩
  · rintro ⟨⟨⟨hl, _⟩, hp⟩, hu⟩
    exact ⟨⟨hl, hu⟩, hp⟩

private theorem row_bound (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (h : (m : ℝ) / 6 ≤ ∑ j ∈ Finset.range 24,
      (0.369509812 * (m : ℝ) / (k : ℝ)) ^ j / (j.factorial : ℝ)) :
    (k : ℝ) * Real.log ((m : ℝ) / 6) ≤ 0.369509812 * m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he := h.trans (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 0.369509812 * (m : ℝ) / (k : ℝ)) 24)
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < m / 6) he
  rw [Real.log_exp] at hl
  simpa only [mul_comm (k : ℝ), div_mul_cancel₀ _ hk'.ne'] using mul_le_mul_of_nonneg_left hl hk'.le

private theorem certified_arrivals (m : ℕ) (hm : m = 20 ∨ 20 ≤ m ∧ m ∈ primeTable) :
    ((primeTable.filter (· ≤ m)).card : ℝ) * Real.log ((m : ℝ) / 6) ≤ 0.369509812 * m := by
  have hvals : m = 20 ∨ m = 31 ∨ m = 37 ∨ m = 43 ∨ m = 61 ∨ m = 67 ∨ m = 73 ∨ m = 79 ∨ m = 97 ∨ m = 103 ∨ m = 109 ∨ m = 127 ∨ m = 139 ∨ m = 151 ∨ m = 157 ∨ m = 163 ∨ m = 181 ∨ m = 193 ∨ m = 199 := by
    simp only [primeTable, Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  rcases hvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : (primeTable.filter (· ≤ 20)).card = 3 := by decide
    rw [hc]
    apply row_bound 20 3 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 31)).card = 4 := by decide
    rw [hc]
    apply row_bound 31 4 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 37)).card = 5 := by decide
    rw [hc]
    apply row_bound 37 5 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 43)).card = 6 := by decide
    rw [hc]
    apply row_bound 43 6 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 61)).card = 7 := by decide
    rw [hc]
    apply row_bound 61 7 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 67)).card = 8 := by decide
    rw [hc]
    apply row_bound 67 8 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 73)).card = 9 := by decide
    rw [hc]
    apply row_bound 73 9 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 79)).card = 10 := by decide
    rw [hc]
    apply row_bound 79 10 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 97)).card = 11 := by decide
    rw [hc]
    apply row_bound 97 11 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 103)).card = 12 := by decide
    rw [hc]
    apply row_bound 103 12 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 109)).card = 13 := by decide
    rw [hc]
    apply row_bound 109 13 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 127)).card = 14 := by decide
    rw [hc]
    apply row_bound 127 14 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 139)).card = 15 := by decide
    rw [hc]
    apply row_bound 139 15 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 151)).card = 16 := by decide
    rw [hc]
    apply row_bound 151 16 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 157)).card = 17 := by decide
    rw [hc]
    apply row_bound 157 17 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 163)).card = 18 := by decide
    rw [hc]
    apply row_bound 163 18 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 181)).card = 19 := by decide
    rw [hc]
    apply row_bound 181 19 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 193)).card = 20 := by decide
    rw [hc]
    apply row_bound 193 20 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have hc : (primeTable.filter (· ≤ 199)).card = 21 := by decide
    rw [hc]
    apply row_bound 199 21 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial]

theorem target_bound : target_pred 0.369509812 := by
  intro N hN
  rw [count_table N hN.2]
  let choices := insert 20 (primeTable.filter (fun p => 20 ≤ p ∧ p ≤ N))
  have h20n : 20 ∈ choices := Finset.mem_insert_self _ _
  let m := choices.max' ⟨20, h20n⟩
  have hmChoice : m ∈ choices := choices.max'_mem _
  have h20m : 20 ≤ m := choices.le_max' _ h20n
  have hmN : m ≤ N := by
    rcases Finset.mem_insert.mp hmChoice with he | he
    · omega
    · exact (Finset.mem_filter.mp he).2.2
  have hcert : m = 20 ∨ 20 ≤ m ∧ m ∈ primeTable := by
    rcases Finset.mem_insert.mp hmChoice with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h20m, (Finset.mem_filter.mp h).1⟩
  have hEq : primeTable.filter (· ≤ N) = primeTable.filter (· ≤ m) := by
    ext p
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hp, hpN⟩ => ⟨hp, ?_⟩, fun ⟨hp, hpm⟩ => ⟨hp, hpm.trans hmN⟩⟩
    by_cases hh : 20 ≤ p
    · exact choices.le_max' p (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, hh, hpN⟩))
    · omega
  rw [hEq]
  have hm' : (20 : ℝ) ≤ m := by exact_mod_cast h20m
  have hN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hmp : (0 : ℝ) < m := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  have hr : Real.log ((N : ℝ)/6) / N ≤ Real.log ((m : ℝ)/6) / m := by
    have h := Real.log_div_self_antitoneOn
      (show (m : ℝ) / 6 ∈ Set.Ici (Real.exp 1) from by
        simp only [Set.mem_Ici]
        linarith [Real.exp_one_lt_three])
      (show (N : ℝ) / 6 ∈ Set.Ici (Real.exp 1) from by
        simp only [Set.mem_Ici]
        linarith [Real.exp_one_lt_three])
      (div_le_div_of_nonneg_right hN' (by norm_num))
    have hh := mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 1/6)
    convert hh using 1 <;> field_simp [hmp.ne', hNp.ne']
  have hrow : ((primeTable.filter (· ≤ m)).card : ℝ) * Real.log ((m : ℝ)/6) / m ≤ 0.369509812 :=
    (div_le_iff₀ hmp).2 (certified_arrivals m hcert)
  rw [mul_div_assoc] at hrow
  have hn := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg ((primeTable.filter (· ≤ m)).card))
  apply (div_le_iff₀ hNp).1
  simpa only [mul_div_assoc] using hn.trans hrow

#print axioms target_bound

end SharpBounds

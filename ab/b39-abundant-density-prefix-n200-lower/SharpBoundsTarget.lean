import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ab/b39-abundant-density-prefix-n200-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Empirical Abundant-Number Proportion #{1 ≤ n ≤ 200 : σ(n) > 2n} / 200 ≥ C (`|{1 <= n <= 200 : sigma(n) > 2*n}| / 200 >= C  (46 / 200 = 0.23 vs asymptotic A(2) = 0.2476...)`). -/
def target_pred (C : ℝ) : Prop :=
  C * 200 ≤ ((((Finset.Icc 1 200).filter (fun n => 2 * n < (((Finset.Icc 1 n).filter (fun d => d ∣ n)).sum id))).card : ℕ) : ℝ)

set_option maxRecDepth 5000

open Finset ArithmeticFunction

private def divisorTotal (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => divisorTotal n k + if n % (k+1)=0 then k+1 else 0

private theorem divisorTotal_sum (n k : ℕ) :
    divisorTotal n k = ∑ d ∈ Icc 1 k, if d ∣ n then d else 0 := by
  induction k with
  | zero => norm_num [divisorTotal]
  | succ k ih =>
    rw [divisorTotal, sum_Icc_succ_top (by omega), ih]
    simp only [Nat.dvd_iff_mod_eq_zero]

private theorem divisorTotal_filter (n : ℕ) :
    divisorTotal n n = ((Icc 1 n).filter (fun d => d ∣ n)).sum id := by
  rw [divisorTotal_sum, sum_filter]
  rfl

theorem target_bound : target_pred (23/100) := by
  unfold target_pred
  have hcount : ({12,18,20,24,30,36,40,42,48,54,56,60,66,70,72,78,80,84,88,90,96,100,102,104,108,112,114,120,126,132,138,140,144,150,156,160,162,168,174,176,180,186,192,196,198,200}:Finset ℕ).card = 46 := by decide +kernel
  have hsub : ({12,18,20,24,30,36,40,42,48,54,56,60,66,70,72,78,80,84,88,90,96,100,102,104,108,112,114,120,126,132,138,140,144,150,156,160,162,168,174,176,180,186,192,196,198,200}:Finset ℕ) ⊆ ((Icc 1 200).filter (fun n => 2*n < ((Icc 1 n).filter (fun d => d ∣ n)).sum id)) := by
    intro n hn
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact mem_filter.mpr ⟨by norm_num [mem_Icc], by rw [← divisorTotal_filter]; decide +kernel⟩
  have h := card_le_card hsub
  rw [hcount] at h
  rw [show (23/100:ℝ)*200 = (↑(46:ℕ):ℝ) by norm_num]
  exact Nat.cast_le.mpr h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

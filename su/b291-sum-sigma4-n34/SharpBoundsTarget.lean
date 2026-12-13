import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b291-sum-sigma4-n34/ (exclude .lake/) -/


namespace SharpBounds

/-- Summatory Divisor Power Σ σ_4(k) through n = 34 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.Icc 1 34, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 4))

open Finset

private def divisorTotal (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => divisorTotal n k + if n % (k+1)=0 then (k+1)^ 4 else 0

private theorem divisorTotal_sum (n k : ℕ) :
    divisorTotal n k = ∑ d ∈ Icc 1 k, if d ∣ n then d^ 4 else 0 := by
  induction k with
  | zero => norm_num [divisorTotal]
  | succ k ih =>
    rw [divisorTotal, sum_Icc_succ_top (by omega), ih]
    simp only [Nat.dvd_iff_mod_eq_zero]

private theorem divisorTotal_filter (n : ℕ) :
    divisorTotal n n = ((Icc 1 n).filter (fun d => d ∣ n)).sum (fun d => d^ 4) := by
  rw [divisorTotal_sum, sum_filter]

private theorem divisors_as_filter {n : ℕ} (hn : 0 < n) :
    n.divisors = (Icc 1 n).filter (fun d => d ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,(Nat.le_of_dvd hn h.1)⟩,h.1⟩,
    fun h => ⟨h.2,hn.ne'⟩⟩

private theorem divisorTotal_divisors {n : ℕ} (hn : 0 < n) :
    divisorTotal n n = n.divisors.sum (fun d => d^ 4) := by rw [divisors_as_filter hn, divisorTotal_filter]

private def sigmaPartial : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigmaPartial k + divisorTotal (k + 1) (k + 1)

private theorem sigmaPartial_spec (n : ℕ) :
    (sigmaPartial n : ℝ) = ∑ k ∈ Icc 1 n, ∑ d ∈ Nat.divisors k, (d : ℝ) ^ 4 := by
  induction n with
  | zero => simp [sigmaPartial]
  | succ k ih =>
    rw [sigmaPartial, Nat.cast_add, ih, sum_Icc_succ_top (Nat.succ_pos k),
      divisorTotal_divisors (Nat.succ_pos k), Nat.cast_sum]
    simp only [Nat.cast_pow]

theorem target_bound : target_pred (10148843) := by
  unfold target_pred
  rw [← sigmaPartial_spec]
  have h : sigmaPartial 34 = 10148843 := rfl
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

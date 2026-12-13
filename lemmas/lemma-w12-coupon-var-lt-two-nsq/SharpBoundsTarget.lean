import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Coupon Collector Variance Upper Scale n² H_n^(2) < 2 n². -/
noncomputable def lemma_w12_coupon_var_lt_two_nsq_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((n : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) < 2 * (n : ℝ) ^ 2


private theorem sumStep (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), f k) = f (n+1) + ∑ k ∈ Finset.Icc 1 n, f k := by
  have he : insert (n+1) (Finset.Icc 1 n) = Finset.Icc 1 (n+1) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← he, Finset.sum_insert]
  simp

theorem target_lemma : lemma_w12_coupon_var_lt_two_nsq_spec := by
  intro n hn
  have hb (m : ℕ) : (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2) ≤
      2 - 1 / (m : ℝ) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sumStep]
      cases m with
      | zero => norm_num
      | succ m =>
        let u : ℝ := (m : ℝ) + 1
        have hu : 0 < u := by dsimp [u]; positivity
        have hv : 0 < u + 1 := by positivity
        push_cast
        change 1 / (u + 1) ^ 2 + (∑ k ∈ Finset.Icc 1 m.succ, (1 : ℝ) / (k : ℝ) ^ 2) ≤
          2 - 1 / (u + 1)
        have hstep : 1 / (u + 1) ^ 2 + (2 - 1 / u) ≤ 2 - 1 / (u + 1) := by
          field_simp [hu.ne', hv.ne']
          nlinarith
        have hbase : (∑ k ∈ Finset.Icc 1 m.succ, (1 : ℝ) / (k : ℝ) ^ 2) ≤
            2 - 1 / u := by simpa only [u, Nat.cast_succ] using ih
        exact (add_le_add (le_refl (1 / (u + 1) ^ 2)) hbase).trans hstep
  have hdiv : 0 < (1 : ℝ) / (n : ℝ) := by positivity
  have hlt : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2) < 2 :=
    (hb n).trans_lt (sub_lt_self _ hdiv)
  simpa [mul_comm] using mul_lt_mul_of_pos_left hlt (by positivity : 0 < (n : ℝ) ^ 2)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_coupon_var_ge_nsq_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_coupon_var_ge_nsq_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-coupon-var-ge-nsq`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-coupon-var-ge-nsq/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Coupon Collector Variance Lower Scale n² H_n^(2) ≥ n². -/
noncomputable def lemma_w12_coupon_var_ge_nsq_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2)

theorem target_lemma : lemma_w12_coupon_var_ge_nsq_spec := by
  intro n hn
  have h := Finset.single_le_sum
    (s := Finset.Icc 1 n) (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)^2)
    (fun k _ => by positivity) (show 1 ∈ Finset.Icc 1 n from Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)
  norm_num at h
  exact le_mul_of_one_le_right (sq_nonneg (n:ℝ)) (by simpa only [one_div] using h)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Algebra.Order.Ring.Abs

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_l1_l2_l4_holder_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_l1_l2_l4_holder_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-l1-l2-l4-holder`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-l1-l2-l4-holder/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Littlewood L^1–L^2–L^4 Interpolation: E[|X|] ≥ E[X²]^{3/2} / E[X⁴]^{1/2} -/
noncomputable def lemma_l1_l2_l4_holder_spec : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ),
    (∀ i, 0 ≤ p i) →
    (∑ i : Fin n, p i * (x i) ^ 2) ^ 3 ≤
      (∑ i : Fin n, p i * |x i|) ^ 2 * (∑ i : Fin n, p i * (x i) ^ 4)

theorem target_lemma : lemma_l1_l2_l4_holder_spec := by
  intro n x p hp
  let M (k : ℕ) := ∑ i : Fin n, p i * |x i|^k
  have hnon (k : ℕ) : 0 ≤ M k :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (pow_nonneg (abs_nonneg _) _))
  have hstep (a b c : ℕ) (hab : a+c=2*b) : M b ^ 2 ≤ M a * M c := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun i : Fin n => p i*|x i|^b)
      (f := fun i => p i*|x i|^a) (g := fun i => p i*|x i|^c) Finset.univ ?_ ?_ ?_
    · exact fun i _ => mul_nonneg (hp i) (pow_nonneg (abs_nonneg _) _)
    · exact fun i _ => mul_nonneg (hp i) (pow_nonneg (abs_nonneg _) _)
    · intro i _
      apply le_of_eq
      calc
        _ = (p i)^2 * |x i|^(2*b) := by rw [mul_pow, ← pow_mul _ b 2, Nat.mul_comm b 2]
        _ = _ := by rw [← hab,pow_add]; ring
  have h23 := hstep 1 2 3 (by decide)
  have h34 := hstep 2 3 4 (by decide)
  have hm : M 2 ^ 3 ≤ (M 1)^2 * M 4 := by
    obtain hzero | hpos := (hnon 2).eq_or_lt'
    · rw [hzero,zero_pow (by decide)]
      exact mul_nonneg (sq_nonneg _) (hnon _)
    · apply le_of_mul_le_mul_right _ hpos
      calc
        M 2 ^ 3 * M 2 = (M 2 ^ 2)^2 := by ring
        _ ≤ (M 1 * M 3)^2 := pow_le_pow_left₀ (sq_nonneg _) h23 _
        _ = (M 1)^2 * (M 3)^2 := mul_pow _ _ _
        _ ≤ (M 1)^2 * (M 2 * M 4) := mul_le_mul_of_nonneg_left h34 (sq_nonneg _)
        _ = _ := by ring
  have he (y : ℝ) : |y|^4 = y^4 := by
    rw [show 4 = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]
  simpa only [M,pow_one,sq_abs,he] using hm

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

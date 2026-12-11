/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_hurwitz_4_1_cu_ge_t1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Hurwitz Zeta ζ(3, 1/4) Partial Sum Lower Bound by First Term -/
noncomputable def lemma_w13_hurwitz_4_1_cu_ge_t1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / (((4 - 3) : ℝ) ^ 3) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((4 * k - 3) : ℝ) ^ 3)

private theorem cube_term_nonneg {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℝ) ≤ (1 : ℝ) / (((4 * k - 3) : ℝ) ^ 3) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbase : (0 : ℝ) ≤ 4 * (k : ℝ) - 3 := by linarith
  exact div_nonneg (by norm_num) (pow_nonneg hbase _)

theorem target_lemma : lemma_w13_hurwitz_4_1_cu_ge_t1_spec := by
  intro n hn
  have h := Finset.single_le_sum (s := Finset.Icc 1 n)
    (f := fun k : ℕ => (1 : ℝ) / (((4 * k - 3) : ℝ) ^ 3)) (a := 1)
    (fun k hk => cube_term_nonneg (Finset.mem_Icc.mp hk).1) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  simpa only [Nat.cast_one, mul_one] using h

#print axioms target_lemma

end CrowdSharp.Lemmas

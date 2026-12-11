/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_jordan_j4_pos/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- J_4(n) > 0 -/
noncomputable def lemma_w13_jordan_j4_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ 4 * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ 4))

private theorem factor_pos {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < 1 - (1 : ℝ) / (p : ℝ) ^ 4 := by
  have hp' : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hpow : (1 : ℝ) < (p : ℝ) ^ 4 := one_lt_pow₀ hp' (by decide)
  apply sub_pos.mpr
  exact (div_lt_iff₀ (lt_trans zero_lt_one hpow)).2 (by simpa only [one_mul] using hpow)

theorem target_lemma : lemma_w13_jordan_j4_pos_spec := by
  intro n hn
  have hn' : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_succ_le hn)
  exact mul_pos (pow_pos hn' _) (Finset.prod_pos (fun _ hp => factor_pos hp))

#print axioms target_lemma

end CrowdSharp.Lemmas

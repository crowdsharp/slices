/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_totient_prime_power_telescoping_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_totient_prime_power_telescoping_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-totient-prime-power-telescoping`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-totient-prime-power-telescoping/ (exclude .lake/) -/

import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Prime-Power Totient Sum Telescoping (1 + ∑_{j=1}^e (p^j − p^{j−1}) = p^e) (`lemma-totient-prime-power-telescoping`): Proves Gauss's divisor-sum identity on prime powers n = p^e directly by telescoping p^j − p^{j−1}. -/
def lemma_totient_prime_power_telescoping_spec : Prop :=
  ∀ (p e : ℕ), 1 ≤ p →
    1 + (∑ j ∈ Finset.Icc 1 e, (p ^ j - p ^ (j - 1))) = p ^ e



theorem target_lemma : lemma_totient_prime_power_telescoping_spec := by
  intro p e hp
  induction e with
  | zero => simp
  | succ e ih =>
      have hs : Finset.Icc 1 (e+1) = insert (e+1) (Finset.Icc 1 e) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hs, Finset.sum_insert (by simp), Nat.succ_sub_one]
      have he : p^e ≤ p^(e+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

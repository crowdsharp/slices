/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_abc_implies_brocard_envelope/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorial.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Overholt's Conditional Reduction: Explicit abc Bounds Brocard–Ramanujan n! + 1 = m² (`lemma-abc-implies-brocard-envelope`): Overholt (1993) conditional finiteness mechanism for Brocard's problem n! + 1 = m^2: because rad(n! (m^2)) <= (∏_{p<=n} p) * m <= 4^n * m, any explicit abc bound c <= K * rad(abc)^{4/3} forces (m)^2 <= K^3 * 4^{4n}, which n! + 1 violates for all sufficiently large n. -/
def lemma_abc_implies_brocard_envelope_spec : Prop :=
  ∀ (n m : ℕ) (K R : ℝ),
    1 ≤ m → 0 < K → 0 ≤ R →
    Nat.factorial n + 1 = m ^ 2 →
    R ≤ (4 : ℝ) ^ n →
    ((m : ℝ) ^ 2) ^ 3 ≤ (K ^ 3) * ((R * (m : ℝ)) ^ 4) →
    (Nat.factorial n : ℝ) < (K ^ 3) * ((4 : ℝ) ^ (4 * n))

theorem target_lemma : lemma_abc_implies_brocard_envelope_spec := by
  intro n m K R hm hK hR he hRn hpower
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he' : (Nat.factorial n : ℝ) + 1 = (m : ℝ) ^ 2 := by exact_mod_cast he
  have hm4 : 0 < (m : ℝ) ^ 4 := pow_pos hm₀ _
  have hbound : (m : ℝ) ^ 2 ≤ K ^ 3 * R ^ 4 := by
    apply le_of_mul_le_mul_right _ hm4
    calc
      (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ K ^ 3 * ((R * (m : ℝ)) ^ 4) := hpower
      _ = K ^ 3 * R ^ 4 * (m : ℝ) ^ 4 := by ring
  have hR4 : K ^ 3 * R ^ 4 ≤ K ^ 3 * ((4 : ℝ) ^ (4 * n)) := by
    rw [Nat.mul_comm 4 n, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRn 4) (pow_nonneg hK.le _)
  linarith [hbound.trans hR4]

#print axioms target_lemma

end CrowdSharp.Lemmas

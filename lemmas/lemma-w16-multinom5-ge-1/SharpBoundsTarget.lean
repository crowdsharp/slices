/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_multinom5_ge_1/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- 5-Multinomial ≥ 1 -/
noncomputable def lemma_w16_multinom5_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ ((Nat.factorial (5 * n)) : ℝ) / (((Nat.factorial n) : ℝ) ^ 5)

private theorem multinomial_quotient (k n : ℕ) :
    (Nat.factorial (k * n) : ℝ) / (Nat.factorial n : ℝ) ^ k =
      (Nat.multinomial (Finset.univ : Finset (Fin k)) (fun _ => n) : ℝ) := by
  have h := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) (fun _ => n)
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  apply (div_eq_iff (by positivity)).2
  calc
    (Nat.factorial (k * n) : ℝ) = (Nat.factorial n : ℝ) ^ k * _ := by
      exact_mod_cast h.symm
    _ = _ := mul_comm _ _

theorem target_lemma : lemma_w16_multinom5_ge_1_spec := by
  intro n
  rw [multinomial_quotient]
  have h : 1 ≤ Nat.multinomial (Finset.univ : Finset (Fin 5)) (fun _ => n) :=
    Nat.succ_le_of_lt (Nat.multinomial_pos _ _)
  exact_mod_cast h

#print axioms target_lemma

end CrowdSharp.Lemmas

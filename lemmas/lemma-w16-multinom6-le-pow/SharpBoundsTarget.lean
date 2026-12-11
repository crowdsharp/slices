/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_multinom6_le_pow/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- 6-Multinomial ≤ 46656^n -/
noncomputable def lemma_w16_multinom6_le_pow_spec : Prop :=
  ∀ n : ℕ, ((Nat.factorial (6 * n)) : ℝ) / (((Nat.factorial n) : ℝ) ^ 6) ≤ (46656 : ℝ) ^ n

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

private theorem multinomial_ceiling (k n : ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin k)) (fun _ => n) ≤ k ^ (k * n) := by
  let s : Finset (Fin k) := Finset.univ
  have hm : (fun _ => n) ∈ Finset.piAntidiag s (k * n) := by
    simp [s, Finset.mem_piAntidiag]
  have h := Finset.single_le_sum
    (f := fun f : Fin k → ℕ => Nat.multinomial s f)
    (fun _ _ => Nat.zero_le _) hm
  have he := Finset.sum_pow_eq_sum_piAntidiag s (fun _ => (1 : ℕ)) (k * n)
  simp [s] at he
  exact h.trans_eq he.symm

theorem target_lemma : lemma_w16_multinom6_le_pow_spec := by
  intro n
  rw [multinomial_quotient]
  have h : (Nat.multinomial (Finset.univ : Finset (Fin 6)) (fun _ => n) : ℝ) ≤
      (6 : ℝ) ^ (6 * n) := by
    exact_mod_cast multinomial_ceiling 6 n
  rw [pow_mul] at h
  norm_num at h
  exact h

#print axioms target_lemma

end CrowdSharp.Lemmas

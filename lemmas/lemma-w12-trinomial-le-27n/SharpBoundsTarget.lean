/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w12_trinomial_le_27n/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Balanced Trinomial Exponential Ceiling ≤ 27^n. -/
noncomputable def lemma_w12_trinomial_le_27n_spec : Prop :=
  ∀ n : ℕ, Nat.choose (3 * n) n * Nat.choose (2 * n) n ≤ 27 ^ n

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

private theorem balanced_multinomial (n : ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin 3)) (fun _ => n) =
      Nat.choose (3 * n) n * Nat.choose (2 * n) n := by
  have h := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) (fun _ => n)
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have ha := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
  rw [show 3 * n - n = 2 * n by omega] at ha
  have hb := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at hb
  have hchoose : Nat.factorial n ^ 3 * (Nat.choose (3 * n) n * Nat.choose (2 * n) n) =
      Nat.factorial (3 * n) := by
    calc
      _ = Nat.choose (3 * n) n * Nat.factorial n *
          (Nat.choose (2 * n) n * Nat.factorial n * Nat.factorial n) := by ring
      _ = _ := by rw [hb, ha]
  exact mul_left_cancel₀ (pow_ne_zero 3 (Nat.factorial_ne_zero _)) (h.trans hchoose.symm)

theorem target_lemma : lemma_w12_trinomial_le_27n_spec := by
  intro n
  rw [← balanced_multinomial]
  have h := multinomial_ceiling 3 n
  rwa [pow_mul] at h

#print axioms target_lemma

end CrowdSharp.Lemmas

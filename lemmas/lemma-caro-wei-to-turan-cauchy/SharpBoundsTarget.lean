/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_caro_wei_to_turan_cauchy/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Caro–Wei Complement Harmonic-to-Turán Algebraic Deduction (`lemma-caro-wei-to-turan-cauchy`): Standalone Cauchy–Schwarz deduction turning Caro–Wei on G̅ into Turán's exact density bound 2 r |E| ≤ (r − 1) n². -/
def lemma_caro_wei_to_turan_cauchy_spec : Prop :=
  ∀ (r n : ℕ) (d : Fin n → ℕ),
    1 ≤ r →
    (∀ u : Fin n, d u < n) →
    (∑ u : Fin n, (1 : ℝ) / ((n : ℝ) - (d u : ℝ))) ≤ (r : ℝ) →
    r * (∑ u : Fin n, d u) ≤ (r - 1) * (n ^ 2)

theorem target_lemma : lemma_caro_wei_to_turan_cauchy_spec := by
  intro r n d hr hd hsum
  by_cases hn : n=0
  · subst n
    simp
  let g (i : Fin n) := (n : ℝ) - (d i : ℝ)
  have hpos (i : Fin n) : 0 < g i := sub_pos.mpr (by exact_mod_cast hd i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  have hG : 0 < ∑ i, g i := Finset.sum_pos (fun i _ => hpos i) hne
  have h :=
    Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i _ => hpos i)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one, one_pow] at h
  have hb := (div_le_iff₀ hG).mp (h.trans hsum)
  have he : (∑ i, g i) = (n : ℝ)^2 - ∑ i, (d i : ℝ) := by
    simp [g, Finset.sum_sub_distrib, nsmul_eq_mul, pow_two]
  rw [he] at hb
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast [Nat.cast_sub hr]
  nlinarith only [hb]

#print axioms target_lemma

end CrowdSharp.Lemmas

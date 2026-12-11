/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_fw_harmonic_induction/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Frank–Wolfe γ_t = 2/(t + 2) Harmonic Suboptimality Induction (`lemma-fw-harmonic-induction`): Standalone telescoping recurrence lemma proving 2 C_f / (k + 2) convergence for all k ≥ 1 under step sizes γ_t = 2 / (t + 2). -/
def lemma_fw_harmonic_induction_spec : Prop :=
  ∀ (C_f : ℝ) (h : ℕ → ℝ),
    0 ≤ C_f →
    (∀ t : ℕ, h (t + 1) ≤ (1 - (2 : ℝ) / ((t : ℝ) + 2)) * h t + (2 * C_f) / (((t : ℝ) + 2) ^ 2)) →
    ∀ k : ℕ, 1 ≤ k → h k ≤ (2 * C_f) / ((k : ℝ) + 2)

private theorem harmonic_bound (C_f : ℝ) (h : ℕ → ℝ) (hf : 0 ≤ C_f)
    (hrec : ∀ t : ℕ, h (t + 1) ≤ (1 - (2 : ℝ) / ((t : ℝ) + 2)) * h t +
      (2 * C_f) / (((t : ℝ) + 2) ^ 2)) :
    ∀ k : ℕ, 1 ≤ k → h k ≤ (2 * C_f) / ((k : ℝ) + 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 := hrec 0
    norm_num at h0 ⊢
    linarith
  | succ k hk ih =>
    let d : ℝ := (k : ℝ) + 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hd' : 0 < d + 1 := by linarith
    have h2 : (2 : ℝ) ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg k (α := ℝ)]
    have hcoef : 0 ≤ 1 - 2 / d := sub_nonneg.mpr ((div_le_iff₀ hd).2 (by simpa using h2))
    have he : 2 * C_f / (d + 1) - ((1 - 2 / d) * ((2 * C_f) / d) +
        (2 * C_f) / d ^ 2) = (2 * C_f) / (d^2 * (d + 1)) := by
      field_simp
      <;> ring
    have hle := sub_nonneg.mp (he.symm ▸ div_nonneg (by positivity : 0 ≤ 2 * C_f)
      (mul_nonneg (sq_nonneg d) hd'.le))
    calc
      h (k+1) ≤ (1 - 2 / d) * h k + (2 * C_f) / d^2 := hrec k
      _ ≤ (1 - 2 / d) * ((2 * C_f) / d) + (2 * C_f) / d^2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih hcoef) _
      _ ≤ (2 * C_f) / (d + 1) := hle
      _ = (2 * C_f) / (((k + 1 : ℕ) : ℝ) + 2) := by push_cast; congr 1; dsimp [d]; ring

theorem target_lemma : lemma_fw_harmonic_induction_spec := by
  intro C_f h hf hrec
  exact harmonic_bound C_f h hf hrec

#print axioms target_lemma

end CrowdSharp.Lemmas

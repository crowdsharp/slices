/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-granville-abc-squarefree-poly/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs

namespace CrowdSharp.Lemmas

/-- Local density factor positivity: if ρ(p²) < p², then 1 - ρ(p²)/p² > 0 for every prime p. -/
def bridge_squarefree_poly_local_spec : Prop :=
  ∀ (p ρ : ℕ), Nat.Prime p → ρ < p ^ 2 →
    0 < (1 : ℝ) - (ρ : ℝ) / ((p ^ 2 : ℕ) : ℝ)

theorem target_lemma : bridge_squarefree_poly_local_spec := by
  intro p ρ _ h
  have hlt : (ρ : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  have hpos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) :=
    lt_of_le_of_lt (Nat.cast_nonneg ρ) hlt
  exact sub_pos.mpr ((div_lt_iff₀ hpos).2 (by simpa only [one_mul] using hlt))

#print axioms target_lemma

end CrowdSharp.Lemmas

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_hadwiger_nelson_spindle_coloring/ -/

import Mathlib.Data.Fintype.Card

namespace CrowdSharp.Lemmas

/-- Moser Spindle 3-Coloring Impossibility Lemma -/
noncomputable def lemma_hadwiger_nelson_spindle_coloring_spec : Prop :=
  ∀ col : Fin 7 → Fin 3,
    col 0 ≠ col 1 → col 0 ≠ col 2 → col 1 ≠ col 2 →
    col 1 ≠ col 3 → col 2 ≠ col 3 →
    col 0 ≠ col 4 → col 0 ≠ col 5 → col 4 ≠ col 5 →
    col 4 ≠ col 6 → col 5 ≠ col 6 →
    col 3 ≠ col 6 → False

private theorem rhombus_colors (a b c d : Fin 3) :
    a ≠ b → a ≠ c → b ≠ c → b ≠ d → c ≠ d → a = d := by
  decide +revert

private theorem spindle_colors (col : Fin 7 → Fin 3) :
    col 0 ≠ col 1 → col 0 ≠ col 2 → col 1 ≠ col 2 →
    col 1 ≠ col 3 → col 2 ≠ col 3 →
    col 0 ≠ col 4 → col 0 ≠ col 5 → col 4 ≠ col 5 →
    col 4 ≠ col 6 → col 5 ≠ col 6 → col 3 ≠ col 6 → False := by
  intro h01 h02 h12 h13 h23 h04 h05 h45 h46 h56 h36
  exact h36 ((rhombus_colors _ _ _ _ h01 h02 h12 h13 h23).symm.trans
    (rhombus_colors _ _ _ _ h04 h05 h45 h46 h56))

theorem target_lemma : lemma_hadwiger_nelson_spindle_coloring_spec := spindle_colors

#print axioms target_lemma

end CrowdSharp.Lemmas

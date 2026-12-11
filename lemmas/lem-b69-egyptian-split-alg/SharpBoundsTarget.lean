/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b69_egyptian_split_alg/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Egyptian Fraction Algebraic Identity: 1/n = 1/(n+1) + 1/(n(n+1)) -/
noncomputable def lem_b69_egyptian_split_alg_spec : Prop :=
  ∀ n : ℝ, n ≠ 0 → n + 1 ≠ 0 → 1 / n = 1 / (n + 1) + 1 / (n * (n + 1))

theorem target_lemma : lem_b69_egyptian_split_alg_spec := by
  intro n hn hn'
  field_simp <;> ring

#print axioms target_lemma

end CrowdSharp.Lemmas

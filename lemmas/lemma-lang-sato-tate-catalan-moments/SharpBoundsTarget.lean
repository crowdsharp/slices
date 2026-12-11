/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lang_sato_tate_catalan_moments : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lang_sato_tate_catalan_moments := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-lang-sato-tate-catalan-moments`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-lang-sato-tate-catalan-moments/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic

/-!
# Sato–Tate Even Semicircle Moments Match Catalan Numbers: C₁ = 1, C₂ = 2, C₃ = 5, C₄ = 14, C₅ = 42
CrowdSharp Structural Lemma `lemma-lang-sato-tate-catalan-moments` (Langlands Program — `summit-sato-tate-generalized`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-lang-sato-tate-catalan-moments`. -/
def lang_sato_tate_catalan_moments : Prop :=
  Nat.choose 2 1 / 2 = 1 ∧
  Nat.choose 4 2 / 3 = 2 ∧
  Nat.choose 6 3 / 4 = 5 ∧
  Nat.choose 8 4 / 5 = 14 ∧
  Nat.choose 10 5 / 6 = 42

theorem target_lemma : lang_sato_tate_catalan_moments := by
  unfold lang_sato_tate_catalan_moments
  decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

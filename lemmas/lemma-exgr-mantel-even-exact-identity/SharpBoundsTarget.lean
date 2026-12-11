/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.exgr_mantel_even_exact_identity : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : exgr_mantel_even_exact_identity := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-exgr-mantel-even-exact-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-mantel-even-exact-identity/ (exclude .lake/) -/

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-!
# Mantel Exact Bipartite Equality on 2m Vertices: m² = (2m)² / 4
CrowdSharp Structural Lemma `lemma-exgr-mantel-even-exact-identity` (Extremal & Ramsey Graph Theory — `summit-szemeredi-regularity-lemma`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-mantel-even-exact-identity`. -/
def exgr_mantel_even_exact_identity : Prop :=
  ∀ m : ℕ, 4 * m ^ 2 = (2 * m) ^ 2


theorem target_lemma : exgr_mantel_even_exact_identity := by
  intro m
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas

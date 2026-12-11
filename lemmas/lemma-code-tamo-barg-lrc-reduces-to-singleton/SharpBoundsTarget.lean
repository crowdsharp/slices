import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-code-tamo-barg-lrc-reduces-to-singleton`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-code-tamo-barg-lrc-reduces-to-singleton/ (exclude .lake/) -/



/-!
# Tamo–Barg LRC Singleton Bound Specializes to Classical Singleton d ≤ n − k + 1 at Locality r = k
CrowdSharp Stage 0 structural lemma `lemma-code-tamo-barg-lrc-reduces-to-singleton` feeding `summit-coding-bounds-singleton-plotkin-shannon`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-tamo-barg-lrc-reduces-to-singleton`. -/
def lemma_statement : Prop :=
  ∀ n k : ℝ, 0 < k → n - k - (k / k) + 2 = n - k + 1

theorem target_lemma : lemma_statement := by
  intro n k hk
  rw [div_self hk.ne']
  ring

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

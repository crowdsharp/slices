import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_schoning_base_monotone_in_k : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_schoning_base_monotone_in_k := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-schoning-base-monotone-in-k`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-schoning-base-monotone-in-k/ (exclude .lake/) -/



/-!
# Schöning Base 2(k-1)/k Strictly Increases Toward SETH Limit 2
CrowdSharp Structural Lemma `lemma-pnp-schoning-base-monotone-in-k` (P vs. NP Buildup — `summit-exact-sat-exponential-algos`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-schoning-base-monotone-in-k`. -/
def pnp_schoning_base_monotone_in_k : Prop :=
  ∀ k : ℕ, k ≥ 2 →
    (2 * ((k : ℝ) - 1)) / (k : ℝ) < (2 * (k : ℝ)) / ((k : ℝ) + 1) ∧
    (2 * (k : ℝ)) / ((k : ℝ) + 1) < 2

theorem target_lemma : pnp_schoning_base_monotone_in_k := by
  intro k hk
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq : 0 < (k : ℝ) + 1 := by linarith
  constructor
  · apply (div_lt_div_iff₀ hp hq).mpr
    ring_nf
    linarith
  · exact (div_lt_iff₀ hq).mpr (by linarith)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

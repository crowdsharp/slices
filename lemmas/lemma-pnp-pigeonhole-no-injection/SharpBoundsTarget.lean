import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_pigeonhole_no_injection : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_pigeonhole_no_injection := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-pigeonhole-no-injection`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-pigeonhole-no-injection/ (exclude .lake/) -/




/-!
# Semantic Unsatisfiability of PHP_{n+1}^n (No Injection Fin(n+1) → Fin n)
CrowdSharp Structural Lemma `lemma-pnp-pigeonhole-no-injection` (P vs. NP Buildup — `summit-cook-reckhow-resolution-cdcl`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-pigeonhole-no-injection`. -/
def pnp_pigeonhole_no_injection : Prop :=
  ∀ (n : ℕ) (f : Fin (n + 1) → Fin n), ¬ Function.Injective f

theorem target_lemma : pnp_pigeonhole_no_injection := by
  intro n f hf
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at h
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

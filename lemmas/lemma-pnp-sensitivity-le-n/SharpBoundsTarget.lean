import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_sensitivity_le_n : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_sensitivity_le_n := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-sensitivity-le-n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-sensitivity-le-n/ (exclude .lake/) -/




/-!
# Boolean Sensitivity Bounded by Input Dimension n
CrowdSharp Structural Lemma `lemma-pnp-sensitivity-le-n` (P vs. NP Buildup — `summit-communication-sensitivity-lp-xc`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-sensitivity-le-n`. -/
def pnp_sensitivity_le_n : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool),
    (Finset.univ.filter (fun i : Fin n => f (Function.update x i (!x i)) ≠ f x)).card ≤ n

theorem target_lemma : pnp_sensitivity_le_n := by
  intro n f x
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

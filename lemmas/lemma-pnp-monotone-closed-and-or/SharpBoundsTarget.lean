import Mathlib.Data.Bool.Basic
import Mathlib.Order.Hom.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-monotone-closed-and-or/ -/




/-!
# Monotone Boolean Functions Are Closed Under Pointwise ∧ and ∨
CrowdSharp Structural Lemma `lemma-pnp-monotone-closed-and-or` (P vs. NP Buildup — `summit-pnp-circuit-formula-lbs`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-monotone-closed-and-or`. -/
def pnp_monotone_closed_and_or : Prop :=
  ∀ (n : ℕ) (f g : (Fin n → Bool) → Bool),
    Monotone f → Monotone g →
    Monotone (fun x => f x && g x) ∧ Monotone (fun x => f x || g x)

theorem target_lemma : pnp_monotone_closed_and_or := by
  intro n f g hf hg
  constructor <;> intro x y hxy
  · exact Bool.le_and ((Bool.and_le_left _ _).trans (hf hxy))
      ((Bool.and_le_right _ _).trans (hg hxy))
  · exact Bool.or_le ((hf hxy).trans (Bool.left_le_or _ _))
      ((hg hxy).trans (Bool.right_le_or _ _))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

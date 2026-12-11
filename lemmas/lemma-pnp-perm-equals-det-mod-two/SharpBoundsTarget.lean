import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_perm_equals_det_mod_two : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_perm_equals_det_mod_two := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-perm-equals-det-mod-two`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-perm-equals-det-mod-two/ (exclude .lake/) -/




/-!
# Characteristic-2 Collapse: Permanent Equals Determinant over ZMod 2
CrowdSharp Structural Lemma `lemma-pnp-perm-equals-det-mod-two` (P vs. NP Buildup — `summit-valiant-vp-vnp-permanent`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-perm-equals-det-mod-two`. -/
def pnp_perm_equals_det_mod_two : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)),
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A (σ i) i) = Matrix.det A

theorem target_lemma : pnp_perm_equals_det_mod_two := by
  intro n A
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]
  · rw [hs]
    change (∏ i : Fin n, A (σ i) i) = (-1 : ℤ) • (∏ i : Fin n, A (σ i) i)
    rw [neg_one_smul, ZMod.neg_eq_self_mod_two]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

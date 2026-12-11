import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.Defs

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_schwartz_zippel_univariate_roots : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_schwartz_zippel_univariate_roots := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-schwartz-zippel-univariate-roots`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-schwartz-zippel-univariate-roots/ (exclude .lake/) -/



/-!
# Schwartz–Zippel Base Case: Nonzero Polynomial of Degree d Has ≤ d Roots
CrowdSharp Structural Lemma `lemma-pnp-schwartz-zippel-univariate-roots` (P vs. NP Buildup — `summit-valiant-vp-vnp-permanent`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-schwartz-zippel-univariate-roots`. -/
def pnp_schwartz_zippel_univariate_roots : Prop :=
  ∀ (p : Polynomial ℚ), p ≠ 0 → p.roots.card ≤ p.natDegree

theorem target_lemma : pnp_schwartz_zippel_univariate_roots := by
  intro p _
  exact Polynomial.card_roots' p

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

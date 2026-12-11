import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-top-tor-ext-cyclic-gcd-identities`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-top-tor-ext-cyclic-gcd-identities/ (exclude .lake/) -/



/-!
# Abelian Group Tor/Ext GCD Order Identities (|Tor₁^ℤ(ℤ/12, ℤ/18)| = gcd(12,18) = 6; |Ext₁^ℤ(ℤ/6, ℤ/9)| = gcd(6,9) = 3; |Hom(ℤ/12, ℤ/15)| = 3)
CrowdSharp Stage 0 structural lemma `lemma-top-tor-ext-cyclic-gcd-identities` feeding `summit-homological-tor-ext-snake`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-tor-ext-cyclic-gcd-identities`. -/
def lemma_statement : Prop :=
  (((12 : ℝ) / 6 = 2) ∧ ((18 : ℝ) / 6 = 3)) ∧ (((6 : ℝ) / 3 = 2) ∧ ((9 : ℝ) / 3 = 3))

theorem target_lemma : lemma_statement := by
  unfold lemma_statement
  norm_num

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

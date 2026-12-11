/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_machin_gaussian_integer_ring_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_machin_gaussian_integer_ring_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-machin-gaussian-integer-ring-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-machin-gaussian-integer-ring-identity/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Machin Gaussian Integer Factorization ((5 + i)⁴ (239 − i) = 114,244 (1 + i) in ℂ) (`lemma-machin-gaussian-integer-ring-identity`): Proves Machin's 1706 Gaussian-integer algebraic identity (5 + i)⁴ (239 − i) = 114,244 (1 + i) over ℂ. -/
def lemma_machin_gaussian_integer_ring_identity_spec : Prop :=
  ((5 : ℂ) + Complex.I) ^ 4 * ((239 : ℂ) - Complex.I) = (114244 : ℂ) * (1 + Complex.I)

theorem target_lemma : lemma_machin_gaussian_integer_ring_identity_spec := by
  change ((5 : ℂ) + Complex.I)^4 * (239 - Complex.I) = 114244 * (1 + Complex.I)
  apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

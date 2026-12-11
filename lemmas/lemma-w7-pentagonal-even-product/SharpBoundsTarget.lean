/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_pentagonal_even_product_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_pentagonal_even_product_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-pentagonal-even-product`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-pentagonal-even-product/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — k(3k − 1) Is Always Even for Every Integer k ∈ ℤ (`lemma-w7-pentagonal-even-product`):
    Certifies integrality of Euler's generalized pentagonal exponents ω(k) = k(3k − 1)/2. -/
def lemma_w7_pentagonal_even_product_spec : Prop :=
  ∀ (k : ℤ), Even (k * (3 * k - 1))

theorem target_lemma : lemma_w7_pentagonal_even_product_spec  := by
  intro k
  rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine ⟨j * (3*k-1), ?_⟩
    linear_combination (3*k-1) * hj
  · refine ⟨k*(3*j+1), ?_⟩
    linear_combination 3*k * hj

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

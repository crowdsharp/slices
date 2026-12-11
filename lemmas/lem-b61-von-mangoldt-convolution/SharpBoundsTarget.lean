/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b61_von_mangoldt_convolution/ -/

import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace CrowdSharp.Lemmas

/-- Von Mangoldt Log Convolution Lemma: ∑_{d | n} Λ(d) = log n -/
noncomputable def lem_b61_von_mangoldt_convolution_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∑ d ∈ Nat.divisors n, ArithmeticFunction.vonMangoldt d) = Real.log (n : ℝ)

theorem target_lemma : lem_b61_von_mangoldt_convolution_spec := by
  intro n _
  exact ArithmeticFunction.vonMangoldt_sum

#print axioms target_lemma

end CrowdSharp.Lemmas

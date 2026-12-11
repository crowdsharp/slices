import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sinkhorn's Exact 2×2 Dittert Sum-of-Squares Proof ((a+b)(c+d) + (a+c)(b+d) − (ad+bc) ≤ 3/2 for a+b+c+d = 2) (`lemma-dittert-2x2-sinkhorn-sos-proof`): Proves Sinkhorn's n = 2 Dittert inequality via a remarkable algebraic collapse: (a+b)(c+d) + (a+c)(b+d) − (ad + bc) equals the elementary symmetric quadratic e₂ = ab + ac + ad + bc + bd + cd, so 3/2 − Φ₂(A) = (1/8)((a−b)² + (a−c)² + (a−d)² + (b−c)² + (b−d)² + (c−d)²) ≥ 0 identically whenever a + b + c + d = 2! -/
def lemma_dittert_2x2_sinkhorn_sos_proof_spec : Prop :=
  ∀ a b c d : ℝ, a + b + c + d = 2 →
    (a + b) * (c + d) + (a + c) * (b + d) - (a * d + b * c) =
      (3 / 2 : ℝ) - (1 / 8 : ℝ) * ((a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
                                    (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2)

theorem target_lemma : lemma_dittert_2x2_sinkhorn_sos_proof_spec := by
  intro a b c d sum
  obtain rfl : d=2-a-b-c := by linarith
  nlinarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

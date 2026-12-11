import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Univariate Line-Vanishing Top-Coefficient Lemma (q Roots on Line a + t v Forces Leading Coefficient 0) (`lemma-dvir-line-restriction-top-homogeneous`): Proves that any polynomial f ∈ (ZMod q)[X] (q prime) with f.natDegree < q that evaluates to 0 at every element t : ZMod q is identically the zero polynomial. -/
def lemma_dvir_line_restriction_top_homogeneous_spec : Prop :=
  ∀ (q : ℕ) [Fact (Nat.Prime q)] (f : Polynomial (ZMod q)),
    f.natDegree < q →
    (∀ t : ZMod q, f.eval t = 0) →
    f = 0

theorem target_lemma : lemma_dvir_line_restriction_top_homogeneous_spec := by
  intro q _ f deg zeros
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f Function.injective_id zeros (by simpa using deg)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

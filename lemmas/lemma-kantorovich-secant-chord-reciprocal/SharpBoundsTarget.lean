import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped Classical
namespace CrowdSharp.Lemmas
def lemma_kantorovich_secant_chord_reciprocal_spec : Prop :=
  ∀ (m M lam : ℝ),
    0 < m → m ≤ lam → lam ≤ M →
    (1 / lam) ≤ (M + m - lam) / (m * M)
private theorem reciprocal_secant (m M l : ℝ) (hm : 0 < m)
    (hl : m ≤ l) (hM : l ≤ M) : (1 / l) ≤ (M + m - l) / (m * M) := by
  have hpos : 0 < l := hm.trans_le hl
  have hmM : 0 < m * M := mul_pos hm (hpos.trans_le hM)
  apply (div_le_div_iff₀ hpos hmM).2
  nlinarith [mul_nonneg (sub_nonneg.2 hM) (sub_nonneg.2 hl)]
theorem target_lemma : lemma_kantorovich_secant_chord_reciprocal_spec := reciprocal_secant
#print axioms target_lemma
end CrowdSharp.Lemmas

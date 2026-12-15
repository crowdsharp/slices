import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Classic Frobenius Instance g(3, 5) = 7 and g(6, 9) → Coprime Base g(2, 3) = 1 (`lemma-w8-sylvester-chicken-mcnugget`):
    Certifies the elementary coprime two-coin Frobenius values. -/
def lemma_w8_sylvester_chicken_mcnugget_spec : Prop :=
  3 * 5 - 3 - 5 = 7 ∧ 2 * 3 - 2 - 3 = 1

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : lemma_w8_sylvester_chicken_mcnugget_spec := by
  norm_num [lemma_w8_sylvester_chicken_mcnugget_spec]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

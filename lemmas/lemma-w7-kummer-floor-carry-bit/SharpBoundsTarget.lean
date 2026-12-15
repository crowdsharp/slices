import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Floor Subadditivity Carry Bit (⌊(m + n)/d⌋ − ⌊m/d⌋ − ⌊n/d⌋ ∈ {0, 1}) (`lemma-w7-kummer-floor-carry-bit`):
    Certifies that every base-p digit position contributes either 0 or 1 carry to Legendre's formula. -/
def lemma_w7_kummer_floor_carry_bit_spec : Prop :=
  ∀ (m n d : ℕ), 0 < d → m / d + n / d ≤ (m + n) / d ∧ (m + n) / d ≤ m / d + n / d + 1

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : lemma_w7_kummer_floor_carry_bit_spec := by
  intro m n d hd
  rw [Nat.add_div hd]
  split <;> omega
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Ax–Katz Strictly Implies Chevalley–Warning (∑ d_j < n ⟹ Exponent ≥ 1) (`lemma-ax-katz-implies-chevalley-warning`):
    Proves that whenever ∑ d_j < n, the Ax–Katz exponent is at least 1, yielding divisibility by q (hence p). -/
def lemma_ax_katz_implies_chevalley_warning_spec : Prop :=
  ∀ (n dSum dMax : ℕ), dSum < n → 1 ≤ dMax →
    1 ≤ (n - dSum + dMax - 1) / dMax

theorem target_lemma : lemma_ax_katz_implies_chevalley_warning_spec := by
  intro n dSum dMax hn hd
  rw [Nat.le_div_iff_mul_le (by omega : 0<dMax)]
  simp only [Nat.one_mul]
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

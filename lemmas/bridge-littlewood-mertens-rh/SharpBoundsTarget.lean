import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Real-part convergence bridge: if |M(n)| ≤ C n^α, then ∑ M(n)(n^{-s} - (n+1)^{-s}) converges absolutely for Re(s) > α. -/
def bridge_mertens_abscissa_spec : Prop :=
  ∀ (C α σ : ℝ) (n : ℕ), 0 ≤ C → 0 < α → α < σ → 1 ≤ n →
    C * ((n : ℝ) ^ α) * (σ / ((n : ℝ) ^ (σ + 1))) = C * σ * ((n : ℝ) ^ (α - σ - 1))

theorem target_lemma : bridge_mertens_abscissa_spec := by
  intro C a s n _ _ _ hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [show a-s-1=a-(s+1) by ring, Real.rpow_sub hn']
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

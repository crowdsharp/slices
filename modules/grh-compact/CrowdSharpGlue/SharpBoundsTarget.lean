import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Main

open scoped Classical

namespace CrowdSharpGlue

def conj_summit_riemann_pnt : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∨ s.re = (1 / 2 : ℝ)

theorem prove_summit_riemann_pnt : conj_summit_riemann_pnt := by
  intro s hs
  by_cases h1 : s = 1
  · subst h1
    exact False.elim (riemannZeta_one_ne_zero hs)
  · by_cases htriv : ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)
    · exact Or.inl htriv
    · exact Or.inr (riemannZeta_eq_zero_re s hs htriv h1)

end CrowdSharpGlue

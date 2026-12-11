import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Landmark Lemma — Rayleigh Ratio Condition θ · M_k / 2 > 1 Implies Positive Maynard–Tao Main Term (`lemma-bpg-maynard-tao-ratio-above-two-suffices`):
    Algebraic threshold connecting the Bombieri–Vinogradov level θ and Maynard–Tao sieve ratio M_k = J/I to strict positivity of the sieve main term (θ/2)·J - I > 0. -/
def maynard_tao_ratio_above_two_suffices : Prop :=
  ∀ (θ M I J : ℝ), 0 < θ → 0 < I → (2 / θ) < M → M * I ≤ J → 0 < (θ / 2) * J - I

theorem target_lemma : maynard_tao_ratio_above_two_suffices := by
  intro θ M I J hθ hI hratio hJ
  apply sub_pos.mpr
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ zero_lt_two).mpr
  calc
    I * 2 = 2 * I := mul_comm _ _
    _ < (M * θ) * I := mul_lt_mul_of_pos_right ((div_lt_iff₀ hθ).mp hratio) hI
    _ = θ * (M * I) := by ac_rfl
    _ ≤ θ * J := mul_le_mul_of_nonneg_left hJ hθ.le

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

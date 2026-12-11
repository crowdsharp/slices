import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — UCB1 Suboptimal-Arm Pull Count Coefficient (n_i ≤ C · L / Δ_i²) (`ucb-suboptimal-pull-coeff`):
    Exact sharp constant C = 4 in the UCB1 suboptimal-arm pull-count inequality n_i ≤ 4 L / Δ_i². -/
def UcbSuboptimalPullCoeffBound (C : ℝ) : Prop :=
  ∀ (mu_i mu_star hat_i hat_star L n_i n_star : ℝ),
    0 < L → 0 < n_i → 0 < n_star → mu_i < mu_star →
    |hat_i - mu_i| ≤ Real.sqrt (L / n_i) →
    |hat_star - mu_star| ≤ Real.sqrt (L / n_star) →
    hat_star + Real.sqrt (L / n_star) ≤ hat_i + Real.sqrt (L / n_i) →
    n_i ≤ C * L / ((mu_star - mu_i) ^ 2)

end SharpBounds

namespace SharpBounds
private theorem optimistic (a b v w r s : ℝ)
    (ha : |v-a|≤r) (hb : |w-b|≤s) (hw : w+s≤v+r) : b-a≤2*r := by
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1,hw]
private theorem pulls (a b u v L n m : ℝ) (hL : 0<L) (hn : 0<n)
    (hab : a<b) (hu : |u-a|≤Real.sqrt (L/n)) (hv : |v-b|≤Real.sqrt (L/m))
    (hw : v+Real.sqrt (L/m)≤u+Real.sqrt (L/n)) : n≤4*L/(b-a)^2 := by
  have h := optimistic _ _ _ _ _ _ hu hv hw
  have hs := mul_self_le_mul_self (sub_nonneg.mpr hab.le) h
  have hr := Real.sq_sqrt (div_nonneg hL.le hn.le)
  have he : (b-a)^2≤4*(L/n) := by nlinarith only [hs,hr]
  rw [←mul_div_assoc] at he
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hab))).2
  simpa only [mul_comm] using (le_div_iff₀ hn).1 he

theorem target_bound : UcbSuboptimalPullCoeffBound (4) := by
  intro a b u v L n m hL hn _ hab hu hv hw
  exact pulls a b u v L n m hL hn hab hu hv hw
end SharpBounds

#print axioms SharpBounds.target_bound

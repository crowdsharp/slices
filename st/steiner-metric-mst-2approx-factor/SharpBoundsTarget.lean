import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Metric Steiner Tree MST 2-Approximation Doubling-Walk Factor (w(MST_S) ≤ C · (1 − 1/|S|) · OPT_walk) (`steiner-metric-mst-2approx-factor`):
    Exact sharp factor C = 1 in min_e (∑_{f != e} w_f) <= C * (1 - 1/k) * ∑ w_f. -/
def SteinerMetricMst2approxFactorBound (C : ℝ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℝ),
    1 ≤ k → (∀ i : Fin k, 0 ≤ w i) →
    ∃ e : Fin k,
      (∑ f ∈ Finset.univ.erase e, w f) ≤ C * (1 - (1 : ℝ) / (k : ℝ)) * (∑ f : Fin k, w f)

end SharpBounds

namespace SharpBounds
theorem target_bound : SteinerMetricMst2approxFactorBound (1) := by
  intro k w hk hw
  have hp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have he : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨e,hem,hmax⟩ := Finset.exists_max_image _ w he
  have ht := Finset.sum_le_sum (s:=Finset.univ) (f:=w) (g:=fun _ => w e) (fun f hf => hmax f hf)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hfrac : (∑ f, w f) / k ≤ w e := (div_le_iff₀ hp).2 (by simpa [mul_comm] using ht)
  have hsum := Finset.sum_erase_add (s:=Finset.univ) w hem
  refine ⟨e,?_⟩
  rw [one_mul,sub_mul,one_mul,one_div,←div_eq_inv_mul]
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound

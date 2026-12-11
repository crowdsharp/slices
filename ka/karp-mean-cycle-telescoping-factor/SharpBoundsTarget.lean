import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Karp Minimum Mean-Weight Cycle Potential Certificate Factor (w(C)/|C| ≥ C · μ) (`karp-mean-cycle-telescoping-factor`):
    Exact sharp constant C = 1 in Karp's (1978) minimum cycle-mean potential duality. -/
def KarpMeanCycleTelescopingFactorBound (C : ℝ) : Prop :=
  ∀ (n k : ℕ) (E : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℝ)
    (pi : Fin n → ℝ) (mu : ℝ) (p : Fin (k + 1) → Fin n),
    1 ≤ k → 0 ≤ mu → p (Fin.last k) = p 0 →
    (∀ u v : Fin n, E u v → mu ≤ w u v + pi u - pi v) →
    (∀ t : Fin k, E (p t.castSucc) (p t.succ)) →
    C * (k : ℝ) * mu ≤ ∑ t : Fin k, w (p t.castSucc) (p t.succ)

end SharpBounds

namespace SharpBounds
private theorem endpointSum {k : ℕ} (g : Fin (k+1) → ℝ) :
    ∑ t : Fin k, (g t.succ-g t.castSucc) = g (Fin.last k)-g 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]

theorem target_bound : KarpMeanCycleTelescopingFactorBound (1) := by
  intro n k E w pi mu p _ _ hc hw he
  rw [one_mul]
  have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin k => mu)
    (g:=fun t => w (p t.castSucc) (p t.succ) - (pi (p t.succ)-pi (p t.castSucc)))
    (fun t _ => by linarith only [hw _ _ (he t)])
  rw [Finset.sum_sub_distrib,endpointSum (fun t => pi (p t)),hc,sub_self,sub_zero] at h
  simpa [nsmul_eq_mul] using h
end SharpBounds

#print axioms SharpBounds.target_bound

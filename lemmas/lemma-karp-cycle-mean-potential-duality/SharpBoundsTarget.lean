import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Karp Minimum Mean-Weight Cycle Potential Invariance Lemma (`lemma-karp-cycle-mean-potential-duality`): Cancels vertex potentials around any closed k-step cycle to certify μ as a universal lower bound on all directed cycle means. -/
def lemma_karp_cycle_mean_potential_duality_spec : Prop :=
  ∀ (n k : ℕ) (E : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℝ)
    (pi : Fin n → ℝ) (mu : ℝ) (p : Fin (k + 1) → Fin n),
    1 ≤ k → p (Fin.last k) = p 0 →
    (∀ u v : Fin n, E u v → mu ≤ w u v + pi u - pi v) →
    (∀ t : Fin k, E (p t.castSucc) (p t.succ)) →
    mu ≤ (∑ t : Fin k, w (p t.castSucc) (p t.succ)) / (k : ℝ)

private theorem endpointSum {k : ℕ} (g : Fin (k+1) → ℝ) :
    ∑ t : Fin k, (g t.succ-g t.castSucc) = g (Fin.last k)-g 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]

theorem target_lemma : lemma_karp_cycle_mean_potential_duality_spec := by
  intro n k E w pi mu p hk hc hw he
  apply (le_div_iff₀ (show 0<(k:ℝ) by exact_mod_cast (show 0<k by omega))).2
  rw [mul_comm]
  have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin k => mu)
    (g:=fun t => w (p t.castSucc) (p t.succ) - (pi (p t.succ)-pi (p t.castSucc)))
    (fun t _ => by linarith only [hw _ _ (he t)])
  rw [Finset.sum_sub_distrib,endpointSum (fun t => pi (p t)),hc,sub_self,sub_zero] at h
  simpa [nsmul_eq_mul] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

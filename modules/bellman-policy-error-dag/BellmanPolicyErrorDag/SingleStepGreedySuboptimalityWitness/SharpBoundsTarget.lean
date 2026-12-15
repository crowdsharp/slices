import BellmanPolicyErrorDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace BellmanPolicyErrorDag.SingleStepGreedySuboptimalityWitness


theorem single_step_greedy_subopt_ok : BellmanPolicyErrorDag.Specs.SingleStepGreedySuboptimalityWitnessSpec := by
  classical
  intro S A γ ε R P V_star V_hat pi hγ _ hP hopterr hdist hgreedy s
  obtain ⟨a, ha⟩ := hopterr s
  have hup (b : Fin A) :
      (∑ t : Fin S, P s b t * V_hat t) ≤ (∑ t : Fin S, P s b t * V_star t) + ε := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
      mul_le_mul_of_nonneg_left (show V_hat t ≤ V_star t + ε by
        linarith only [(abs_le.mp (hdist t)).2]) ((hP s b).1 t))
    simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hP s b).2, one_mul] using h
  have hlo (b : Fin A) :
      (∑ t : Fin S, P s b t * V_star t) ≤ (∑ t : Fin S, P s b t * V_hat t) + ε := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
      mul_le_mul_of_nonneg_left (show V_star t ≤ V_hat t + ε by
        linarith only [(abs_le.mp (hdist t)).1]) ((hP s b).1 t))
    simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hP s b).2, one_mul] using h
  have h1 := mul_le_mul_of_nonneg_left (hlo a) hγ
  have h2 := mul_le_mul_of_nonneg_left (hup (pi s)) hγ
  linarith only [ha, hgreedy s a, h1, h2]

end BellmanPolicyErrorDag.SingleStepGreedySuboptimalityWitness

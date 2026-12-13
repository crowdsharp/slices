import ChebyshevMonicMinimaxDag.Specs
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Linarith

namespace ChebyshevMonicMinimaxDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro nodes alternate degree n hn P hm hdeg
  obtain ⟨C, t, hC, hCd, ht, hbox, hvalue⟩ := nodes n hn
  by_contra fail
  apply alternate n (C - P) t hn ht (degree n C P hn hC hm hCd hdeg)
  intro k
  have hlt : |P.eval (t k)| < (2 : ℝ) ^ (1 - (n : ℤ)) := by
    apply lt_of_not_ge
    intro h
    exact fail ⟨t k, (hbox k).1, (hbox k).2, h⟩
  rw [Polynomial.eval_sub, hvalue]
  rcases neg_one_pow_eq_or ℝ k.val with s | s
  · rw [s]
    linarith only [(abs_lt.mp hlt).2]
  · rw [s]
    linarith only [(abs_lt.mp hlt).1]

#print axioms reduction_gate_ok
end ChebyshevMonicMinimaxDag.ReductionGate

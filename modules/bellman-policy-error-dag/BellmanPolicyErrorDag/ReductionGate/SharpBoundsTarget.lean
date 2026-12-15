import BellmanPolicyErrorDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace BellmanPolicyErrorDag.ReductionGate


theorem reduction_gate_ok : BellmanPolicyErrorDag.Specs.ReductionGateSpec := by
  intro greedy contraction S A γ ε R P V_star V_hat V_pi pi hS _ hγ hγ1 hε hP _ hopt herror hgreedy hpi
  let K (s t : Fin S) := P s (pi s) t
  let Δ (s : Fin S) := V_star s - V_pi s
  apply contraction S γ (2 * γ * ε) K Δ hS hγ hγ1 (fun s => hP s (pi s))
  intro s
  have hlocal := greedy S A γ ε R P V_star V_hat pi hγ hε hP hopt herror hgreedy s
  simp only [Δ, K, mul_sub, Finset.sum_sub_distrib]
  linarith only [hlocal, hpi s]

end BellmanPolicyErrorDag.ReductionGate

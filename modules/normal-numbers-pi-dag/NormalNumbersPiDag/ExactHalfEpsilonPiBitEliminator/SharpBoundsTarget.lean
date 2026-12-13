import NormalNumbersPiDag.Specs
import Mathlib.Tactic.Linarith

namespace NormalNumbersPiDag.ExactHalfEpsilonPiBitEliminator

theorem exact_half_eps_pi_bit_ok : Specs.ExactHalfEpsilonPiBitEliminatorSpec := by
  intro interior N hN
  obtain ⟨h₀, h₁⟩ := interior N hN
  exact abs_lt.mpr ⟨by linarith only [h₀], by linarith only [h₁]⟩

#print axioms exact_half_eps_pi_bit_ok
end NormalNumbersPiDag.ExactHalfEpsilonPiBitEliminator

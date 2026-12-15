import ShamirSecretDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace ShamirSecretDag.ReductionGate


theorem reduction_gate_ok : ShamirSecretDag.Specs.ReductionGateSpec := by
  intro uniqueness vandermonde fiber p t _ ht
  constructor
  · intro c₁ c₂ x hx heval
    have hzero := uniqueness p t (fun j => c₁ j - c₂ j) x hx (fun i => by
      simp only [sub_mul, Finset.sum_sub_distrib, heval i, sub_self])
    exact sub_eq_zero.mp (hzero ⟨0, ht⟩)
  · intro x y s₀ s₁ hnz hx
    let L (a : Fin (t - 1) → ZMod p) (i : Fin (t - 1)) :=
      ∑ k : Fin (t - 1), a k * (x i) ^ (k.val + 1)
    have hL : Function.Bijective L := vandermonde p (t - 1) x hnz hx
    exact (fiber p (t - 1) L hL y s₀).trans (fiber p (t - 1) L hL y s₁).symm

end ShamirSecretDag.ReductionGate

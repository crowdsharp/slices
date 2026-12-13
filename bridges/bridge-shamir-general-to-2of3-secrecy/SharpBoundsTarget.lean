/- CrowdSharp V8.88.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-shamir-general-to-2of3-secrecy (shamir-general-secrecy-leakage -> shamir-2of3-secrecy-leakage)
   Formula:  C_2of3 = u / 2  (0 -> 0)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `shamir-general-secrecy-leakage` to `shamir-2of3-secrecy-leakage`. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (0 ≤ u ∧ ∀ (p t : ℕ) [Fact (Nat.Prime p)] (x y : Fin (t - 1) → ZMod p) (s₀ s₁ : ZMod p),
      1 ≤ t → (∀ i : Fin (t - 1), x i ≠ 0) → Function.Injective x →
      |(((Finset.univ.filter (fun a : (Fin (t - 1) → ZMod p) =>
          ∀ i : Fin (t - 1), s₀ + (∑ k : Fin (t - 1), a k * (x i) ^ (k.val + 1)) = y i)).card : ℝ) -
        ((Finset.univ.filter (fun a : (Fin (t - 1) → ZMod p) =>
          ∀ i : Fin (t - 1), s₁ + (∑ k : Fin (t - 1), a k * (x i) ^ (k.val + 1)) = y i)).card : ℝ))| ≤ u) →
    (0 ≤ u / 2 ∧ ∀ (p : ℕ) [Fact (Nat.Prime p)] (s₀ s₁ x y : ZMod p),
      x ≠ 0 →
      |(((Finset.univ.filter (fun a : ZMod p => s₀ + a * x = y)).card : ℝ) -
        ((Finset.univ.filter (fun a : ZMod p => s₁ + a * x = y)).card : ℝ)) / (p : ℝ)| ≤ u / 2)

theorem target_bridge : target_bound := by
  intro u hu
  have hnonneg : 0 ≤ u / 2 := div_nonneg hu.1 (by norm_num)
  refine ⟨hnonneg, ?_⟩
  intro p _ s₀ s₁ x y hx
  have hcard (s : ZMod p) : (Finset.univ.filter (fun a : ZMod p => s + a * x = y)).card = 1 := by
    have he : Finset.univ.filter (fun a : ZMod p => s + a * x = y) = {(y - s) / x} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [eq_div_iff hx, eq_sub_iff_add_eq, add_comm (a * x) s]
    simp [he]
  rw [hcard s₀, hcard s₁, sub_self, zero_div, abs_zero]
  exact hnonneg

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge

/- CrowdSharp V8.89.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-cayley-reflector-to-proximal-rate (cayley-reflector-lipschitz-const -> km-proximal-residual-rate-const)
   Formula:  C_KM = (u + 1) / 2  (1 -> 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/- @donor: finite-fejer-residual-sum | Sum the loss of a finite energy sequence and bound the least residual by the initial energy divided by its length. -/
section CrowdSharpDonor

theorem finite_fejer_residual_sum {T : ℕ} (E : Fin (T+1) → ℝ) (r : Fin T → ℝ)
    (h : ∀ i, E i.succ + r i ≤ E i.castSucc) :
    (∑ i, r i) ≤ E 0 - E (Fin.last T) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib] at hs
  have h₁ := Fin.sum_univ_succ E
  have h₂ := Fin.sum_univ_castSucc E
  linarith only [hs,h₁,h₂]

theorem finite_min_residual {T : ℕ} (hT : 0 < T) (r : Fin T → ℝ) (E : ℝ)
    (h : (∑ i, r i) ≤ E) :
    ∃ i, r i ≤ E/(T : ℝ) := by
  have hpos : 0 < (T : ℝ) := by exact_mod_cast hT
  have hw : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0,hT⟩,Finset.mem_univ _⟩
  have hsum : (∑ i : Fin T, r i) ≤ ∑ _i : Fin T, E / (T : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rwa [mul_comm, div_mul_cancel₀ _ hpos.ne']
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le hw hsum
  exact ⟨i,hi⟩

example (E : Fin 2 → ℝ) (r : Fin 1 → ℝ) (h : E 1+r 0 ≤ E 0) :
    (∑ i, r i) ≤ E 0-E 1 := finite_fejer_residual_sum E r (fun i => by
  have hi : i = 0 := Subsingleton.elim _ _
  simpa [hi] using h)

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `cayley-reflector-lipschitz-const` to `km-proximal-residual-rate-const`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 1 ≤ u →
    ∀ (T d : ℕ) (x : Fin (T + 1) → Fin d → ℝ) (x_star : Fin d → ℝ),
      1 ≤ T →
      (∀ t : Fin T,
        (∑ j : Fin d, (x t.succ j - x_star j) ^ 2) +
        (∑ j : Fin d, (x t.castSucc j - x t.succ j) ^ 2) ≤
        (∑ j : Fin d, (x t.castSucc j - x_star j) ^ 2)) →
      ∃ t : Fin T,
        (∑ j : Fin d, (x t.castSucc j - x t.succ j) ^ 2) ≤
          (((u + 1) / 2) * ∑ j : Fin d, (x 0 j - x_star j) ^ 2) / (T : ℝ)

theorem target_bridge : target_bound := by
  intro u hu T d x xstar hT hdec
  let E (t : Fin (T+1)) := ∑ j, (x t j-xstar j)^2
  let r (t : Fin T) := ∑ j, (x t.castSucc j-x t.succ j)^2
  have hsum := finite_fejer_residual_sum E r hdec
  have hbound : (∑ i, r i) ≤ ((u+1)/2)*E 0 := by
    have hlast : 0 ≤ E (Fin.last T) := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h0 : 0 ≤ E 0 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcoef := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (u+1)/2 by linarith only [hu]) h0
    linarith only [hsum,hlast,hcoef]
  exact finite_min_residual (by omega) r _ hbound

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge

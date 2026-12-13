/- CrowdSharp V8.88.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-yao-minimax-to-unstructured-search (yao-minimax-distributional-ratio -> yao-unstructured-search-query-fraction)
   Formula:  C_search = u / 2  (1 -> 1/2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharpYao

theorem sum_one_based_positions (n : ℕ) :
    (∑ i : Fin n, ((i.val : ℝ)+1)) = (n : ℝ) * ((n : ℝ)+1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, ih, Nat.cast_succ]
    ring

theorem uniform_permutation_cost {n : ℕ} (hn : 0 < n) (p : Fin n ≃ Fin n) :
    (∑ i : Fin n, (n : ℝ)⁻¹ * (((p i).val : ℝ) + 1)) = ((n : ℝ)+1) / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Finset.mul_sum, p.sum_comp (fun i : Fin n => (i.val : ℝ)+1),
    sum_one_based_positions]
  field_simp

end CrowdSharpYao

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `yao-minimax-distributional-ratio` to `yao-unstructured-search-query-fraction`. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ (A X : ℕ) (cost : Fin A → Fin X → ℝ) (p : Fin A → ℝ) (μ : Fin X → ℝ),
      1 ≤ A → 1 ≤ X →
      (∀ (a : Fin A) (x : Fin X), 0 ≤ cost a x) →
      (∀ a : Fin A, 0 ≤ p a) → (∑ a : Fin A, p a = 1) →
      (∀ x : Fin X, 0 ≤ μ x) → (∑ x : Fin X, μ x = 1) →
      ∃ (a_best : Fin A) (x_worst : Fin X),
        u * (∑ x : Fin X, μ x * cost a_best x) ≤ (∑ a : Fin A, p a * cost a x_worst)) →
    (∀ (A n : ℕ) (pos : Fin A → Fin n → Fin n) (p : Fin A → ℝ),
      1 ≤ A → 1 ≤ n →
      (∀ a : Fin A, Function.Bijective (pos a)) →
      (∀ a : Fin A, 0 ≤ p a) → (∑ a : Fin A, p a = 1) →
      ∃ x : Fin n, (u / 2) * ((n : ℝ) + 1) ≤ ∑ a : Fin A, p a * (((pos a x).val : ℝ) + 1))

theorem target_bridge : target_bound := by
  intro u transfer A n pos p hA hn hb hp hs
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let cost (a : Fin A) (x : Fin n) : ℝ := ((pos a x).val : ℝ) + 1
  let mu (_ : Fin n) : ℝ := (n : ℝ)⁻¹
  obtain ⟨a, x, hx⟩ := transfer A n cost p mu hA hn (fun _ _ => by dsimp [cost]; positivity)
    hp hs (fun _ => by dsimp [mu]; positivity)
    (by simp [mu, nsmul_eq_mul, hn'])
  have havg := CrowdSharpYao.uniform_permutation_cost (by omega : 0 < n)
    (Equiv.ofBijective (pos a) (hb a))
  change (∑ i, mu i * cost a i) = ((n : ℝ)+1)/2 at havg
  rw [havg] at hx
  refine ⟨x, ?_⟩
  convert hx using 1 <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge

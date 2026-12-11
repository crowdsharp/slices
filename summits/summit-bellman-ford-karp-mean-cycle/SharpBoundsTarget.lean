/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-bellman-ford-karp-mean-cycle`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-bellman-ford-karp-mean-cycle/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Bellman–Ford Shortest-Path Potential Duality & Karp Minimum Mean-Weight Cycle Theorem (`summit-bellman-ford-karp-mean-cycle`):
    Decomposed into Bellman–Ford reduced-cost walk telescoping (π(v_k) − π(v_0) ≤ w(P)) + Karp's potential-invariant closed-cycle mean lower bound (μ ≤ w(C)/|C|).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-bellman-ford-karp-mean-cycle/`. -/
def target_conjecture : Prop :=
  (∀ (n k : ℕ) (E : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℝ)
     (pi : Fin n → ℝ) (p : Fin (k + 1) → Fin n),
    (∀ u v : Fin n, E u v → pi v - pi u ≤ w u v) →
    (∀ t : Fin k, E (p t.castSucc) (p t.succ)) →
    pi (p (Fin.last k)) - pi (p 0) ≤ ∑ t : Fin k, w (p t.castSucc) (p t.succ)) ∧
  (∀ (n k : ℕ) (E : Fin n → Fin n → Prop) (w : Fin n → Fin n → ℝ)
     (pi : Fin n → ℝ) (mu : ℝ) (p : Fin (k + 1) → Fin n),
    1 ≤ k → p (Fin.last k) = p 0 →
    (∀ u v : Fin n, E u v → mu ≤ w u v + pi u - pi v) →
    (∀ t : Fin k, E (p t.castSucc) (p t.succ)) →
    mu ≤ (∑ t : Fin k, w (p t.castSucc) (p t.succ)) / (k : ℝ))

private theorem potential_telescopes {k : ℕ} (f : Fin (k+1) → ℝ) :
    (∑ t : Fin k, (f t.succ - f t.castSucc)) = f (Fin.last k) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ f
  have h2 := Fin.sum_univ_castSucc f
  linarith

theorem target_theorem : target_conjecture := by
  constructor
  · intro n k E w pi p hpi hE
    have h := potential_telescopes (fun t => pi (p t))
    rw [← h]
    exact Finset.sum_le_sum fun t _ => hpi _ _ (hE t)
  · intro n k E w pi mu p hk hloop hpi hE
    apply (le_div_iff₀ (show 0 < (k:ℝ) by exact_mod_cast (show 0 < k by omega))).2
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun t _ => hpi _ _ (hE t))
    have hzero := potential_telescopes (pi ∘ p)
    change (∑ t : Fin k, (pi (p t.succ) - pi (p t.castSucc))) =
      pi (p (Fin.last k)) - pi (p 0) at hzero
    rw [hloop, sub_self, Finset.sum_sub_distrib] at hzero
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    linarith

#print axioms target_theorem

end SharpBounds

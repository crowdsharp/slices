/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-bellman-ford-karp-mean-cycle`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-bellman-ford-karp-mean-cycle/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

private theorem potential_telescopes (k : ℕ) (z : Fin (k+1) → ℝ) :
    (∑ i : Fin k, (z i.succ - z i.castSucc)) = z (Fin.last k) - z 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ z).symm.trans (Fin.sum_univ_castSucc z)
  linarith only [h]

theorem target_theorem : target_conjecture := by
  constructor
  · intro n k E w π p h he
    have ht := potential_telescopes k (π ∘ p)
    simp only [Function.comp_apply] at ht
    rw [← ht]
    exact Finset.sum_le_sum (fun i _ => h _ _ (he i))
  · intro n k E w π μ p hk hlast h he
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h _ _ (he i))
    have ht := potential_telescopes k (π ∘ p)
    change (∑ i : Fin k, (π (p i.succ) - π (p i.castSucc))) = _ at ht
    simp only [Function.comp_apply, hlast, sub_self] at ht
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum ht
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    apply (le_div_iff₀ hk').2
    rw [mul_comm]
    linarith only [hsum, ht]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

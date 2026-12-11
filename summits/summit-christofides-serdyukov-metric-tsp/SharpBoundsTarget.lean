/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-christofides-serdyukov-metric-tsp`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-christofides-serdyukov-metric-tsp/ (exclude .lake/) -/

import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Christofides–Serdyukov 3/2-Approximation Metric TSP Spanning-Tree + Odd-Degree Matching Theorem (`summit-christofides-serdyukov-metric-tsp`):
    On any complete metric space (Fin n, d) (symmetric, triangle inequality), combining a Minimum Spanning Tree T (cost ≤ TSP*) with a minimum-weight perfect matching M on the even-sized odd-degree set Odd(T) (cost ≤ (1/2) TSP*) and shortcutting yields a Hamiltonian tour of length ≤ (3/2) TSP*!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-christofides-serdyukov-metric-tsp/`. -/
def target_conjecture : Prop :=
  -- Formalizes the core Christofides-Serdyukov Half-Tour Matching + MST 3/2-Approximation Decomposition:
  -- For any symmetric metric d on Fin n, any even subset S of 2k vertices (k >= 1), any spanning tree cost W_T <= W_OPT,
  -- and any cyclic Hamiltonian tour tau : Equiv.Perm (Fin n) of length W_OPT, there exists a perfect matching on S
  -- of weight <= (1/2) W_OPT, yielding combined Eulerian multigraph weight W_T + W_M <= (3/2) W_OPT!
  ∀ (k : ℕ) (d : Fin (2 * (k + 1)) → Fin (2 * (k + 1)) → ℝ),
    (∀ u v : Fin (2 * (k + 1)), 0 ≤ d u v ∧ d u v = d v u) →
    (∀ u v w : Fin (2 * (k + 1)), d u w ≤ d u v + d v w) →
    ∀ cyc : Equiv.Perm (Fin (2 * (k + 1))),
      let tourCost := ∑ i : Fin (2 * (k + 1)),
        d (cyc i) (cyc ⟨(i.val + 1) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩)
      ∃ (eL eR : Fin (k + 1) → Fin (2 * (k + 1))),
        (∀ r : Fin (k + 1), eL r ≠ eR r) ∧
        (∀ r s : Fin (k + 1), r ≠ s → eL r ≠ eL s ∧ eL r ≠ eR s ∧ eR r ≠ eR s) ∧
        (∑ r : Fin (k + 1), d (eL r) (eR r)) ≤ (1 / 2 : ℝ) * tourCost

theorem target_theorem : target_conjecture := by
  intro k d _ _ cyc
  let n := k + 1
  let e : Fin n × Fin 2 ≃ Fin (2*n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  let a (r : Fin n) := e (r, 0)
  let b (r : Fin n) := e (r, 1)
  let next := finRotate (2*n)
  letI : NeZero (2*n) := ⟨by dsimp [n]; omega⟩
  have hn : 1 < 2*n := by dsimp [n]; omega
  have ha (r : Fin n) : (a r).val = 2*r.val := Nat.zero_add _
  have hb (r : Fin n) : (b r).val = 1 + 2*r.val := rfl
  have hnext (i : Fin (2*n)) : (next i).val = (i.val + 1) % (2*n) := by
    dsimp only [next]
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn]
  have hab (r : Fin n) : next (a r) = b r := by
    apply Fin.ext
    rw [hnext, ha, hb, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
    omega
  have hbe (r : Fin n) : (next (b r)).val % 2 = 0 := by
    rw [hnext, hb]
    have hr := r.isLt
    by_cases h : 1 + 2*r.val + 1 < 2*n
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [show 1 + 2*r.val + 1 = 2*n by omega, Nat.mod_self]
  have hai : Function.Injective a := fun r s h => congrArg Prod.fst (e.injective h)
  have hbi : Function.Injective b := fun r s h => congrArg Prod.fst (e.injective h)
  have hae (r s : Fin n) : a r ≠ next (a s) := by
    rw [hab]
    intro h
    have hv := congrArg Fin.val h
    rw [ha, hb] at hv
    omega
  have hbo (r s : Fin n) : b r ≠ next (b s) := by
    intro h
    have hv := congrArg (fun i : Fin (2*n) => i.val % 2) h
    change (b r).val % 2 = (next (b s)).val % 2 at hv
    rw [hb, hbe] at hv
    omega
  let w (i : Fin (2*n)) := d (cyc i) (cyc (next i))
  change ∃ (eL eR : Fin n → Fin (2*n)),
    (∀ r, eL r ≠ eR r) ∧
    (∀ r s, r ≠ s → eL r ≠ eL s ∧ eL r ≠ eR s ∧ eR r ≠ eR s) ∧
    (∑ r, d (eL r) (eR r)) ≤ (1 / 2 : ℝ) *
      ∑ i : Fin (2*n), d (cyc i) (cyc ⟨(i.val+1) % (2*n), Nat.mod_lt _ (by omega)⟩)
  have ht : (∑ i : Fin (2*n), d (cyc i) (cyc ⟨(i.val+1) % (2*n), Nat.mod_lt _ (by omega)⟩)) =
      ∑ i, w i := by
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun j => d (cyc i) (cyc j)) (Fin.ext (hnext i).symm))
  rw [ht]
  have hsplit : (∑ i, w i) = (∑ r, w (a r)) + ∑ r, w (b r) := by
    rw [← e.sum_comp w, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Finset.sum_add_distrib, a, b, Function.comp_apply]
  have pick (f : Fin n → Fin (2*n)) (hf : Function.Injective f)
      (hm : ∀ r s, f r ≠ next (f s))
      (hle : (∑ r, w (f r)) ≤ (1 / 2 : ℝ) * ∑ i, w i) :
      ∃ (eL eR : Fin n → Fin (2*n)),
        (∀ r, eL r ≠ eR r) ∧
        (∀ r s, r ≠ s → eL r ≠ eL s ∧ eL r ≠ eR s ∧ eR r ≠ eR s) ∧
        (∑ r, d (eL r) (eR r)) ≤ (1 / 2 : ℝ) * ∑ i, w i := by
    refine ⟨fun r => cyc (f r), fun r => cyc (next (f r)), ?_, ?_, hle⟩
    · intro r hr
      exact hm r r (cyc.injective hr)
    · intro r s hrs
      exact ⟨fun h => hrs (hf (cyc.injective h)), fun h => hm r s (cyc.injective h),
        fun h => hrs (hf (next.injective (cyc.injective h)))⟩
  by_cases h : (∑ r, w (a r)) ≤ ∑ r, w (b r)
  · exact pick a hai hae (by linarith only [h, hsplit])
  · exact pick b hbi hbo (by linarith only [le_of_not_ge h, hsplit])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-maxflow-mincut-residual-duality`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-maxflow-mincut-residual-duality/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Grand Problem Specification — Ford–Fulkerson Max-Flow Min-Cut Net-Flux & Residual-Cut Optimality Theorem (`summit-maxflow-mincut-residual-duality`):
    Decomposed into cut net-flux conservation (val(f) = f(S, S̅) − f(S̅, S) ≤ cap(S, S̅)) + residual closure optimality (cap(S*, S̅*) = val(f)).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-maxflow-mincut-residual-duality/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (s t : Fin n) (cap flow : Fin n → Fin n → ℝ) (S : Finset (Fin n)),
    s ∈ S → t ∉ S →
    (∀ u v : Fin n, 0 ≤ flow u v ∧ flow u v ≤ cap u v) →
    (∀ u : Fin n, u ≠ s → u ≠ t → (∑ v : Fin n, flow u v) = (∑ v : Fin n, flow v u)) →
    let val_f := (∑ v : Fin n, flow s v) - (∑ v : Fin n, flow v s)
    let cut_c := ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v
    (val_f = (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) - (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v)) ∧
    (val_f ≤ cut_c) ∧
    ((∀ u ∈ S, ∀ v : Fin n, (flow u v < cap u v ∨ 0 < flow v u) → v ∈ S) → val_f = cut_c)

theorem target_theorem : target_conjecture := by
  classical
  intro n s t cap flow S hs ht hcap hcon
  let T := Finset.univ \ S
  let val := (∑ v : Fin n, flow s v) - ∑ v : Fin n, flow v s
  let cut := ∑ u ∈ S, ∑ v ∈ T, cap u v
  let outgoing := ∑ u ∈ S, ∑ v ∈ T, flow u v
  let incoming := ∑ u ∈ T, ∑ v ∈ S, flow u v
  change (val = outgoing - incoming) ∧ (val ≤ cut) ∧
    ((∀ u ∈ S, ∀ v : Fin n, (flow u v < cap u v ∨ 0 < flow v u) → v ∈ S) → val = cut)
  have splitSum (F : Fin n → ℝ) :
      (∑ u, F u) = (∑ u ∈ S, F u) + (∑ u ∈ T, F u) := by
    have h := Finset.sum_sdiff (f := F) (Finset.subset_univ S)
    change (∑ u ∈ T, F u) + (∑ u ∈ S, F u) = _ at h
    linarith only [h]
  have hval : (∑ u ∈ S, ((∑ v, flow u v) - ∑ v, flow v u)) = val := by
    apply Finset.sum_eq_single s
    · intro u hu hne
      exact sub_eq_zero.mpr (hcon u hne (fun h => ht (h ▸ hu)))
    · exact fun h => (h hs).elim
  have hflux : val = outgoing - incoming := by
    have hOut : (∑ u ∈ S, ∑ v, flow u v) = (∑ u ∈ S, ∑ v ∈ S, flow u v) + outgoing := by
      unfold outgoing
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun u _ => splitSum (flow u))
    have hIn : (∑ u ∈ S, ∑ v, flow v u) = (∑ u ∈ S, ∑ v ∈ S, flow v u) + incoming := by
      have hh : (∑ u ∈ S, ∑ v ∈ T, flow v u) = incoming := Finset.sum_comm
      rw [← hh, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun u _ => splitSum (fun v => flow v u))
    have hi : (∑ u ∈ S, ∑ v ∈ S, flow u v) = ∑ u ∈ S, ∑ v ∈ S, flow v u :=
      Finset.sum_comm
    rw [← hval, Finset.sum_sub_distrib,hOut,hIn]
    linarith only [hi]
  refine ⟨hflux, ?_, ?_⟩
  · have hle : outgoing ≤ cut :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => (hcap u v).2))
    have hnn : 0 ≤ incoming :=
      Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => (hcap u v).1))
    linarith only [hflux,hle,hnn]
  · intro hclosed
    have hed (u : Fin n) (hu : u ∈ S) (v : Fin n) (hv : v ∈ T) : flow u v = cap u v ∧ flow v u = 0 := by
      have hnot : v ∉ S := (Finset.mem_sdiff.mp hv).2
      refine ⟨(hcap u v).2.antisymm (le_of_not_gt (fun he => hnot (hclosed u hu v (Or.inl he)))), ?_⟩
      exact (le_of_not_gt (fun hp => hnot (hclosed u hu v (Or.inr hp)))).antisymm (hcap v u).1
    have hf : outgoing = cut :=
      Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv => (hed u hu v hv).1))
    have hb : incoming = 0 := by
      dsimp only [incoming]
      exact Finset.sum_eq_zero (fun u hu => Finset.sum_eq_zero (fun v hv => (hed v hv u hu).2))
    linarith only [hflux,hf,hb]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

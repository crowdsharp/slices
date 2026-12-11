/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_flow_cut_net_flux_conservation/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Network Flow Cut Net-Flux Identity val(f) = f(S, S̅) − f(S̅, S) (`lemma-flow-cut-net-flux-conservation`): Standalone flow-conservation telescoping lemma canceling internal S × S arcs across any (s, t)-cut. -/
def lemma_flow_cut_net_flux_conservation_spec : Prop :=
  ∀ (n : ℕ) (s t : Fin n) (flow : Fin n → Fin n → ℝ) (S : Finset (Fin n)),
    s ∈ S → t ∉ S →
    (∀ u : Fin n, u ≠ s → u ≠ t → (∑ v : Fin n, flow u v) = (∑ v : Fin n, flow v u)) →
    (∑ v : Fin n, flow s v) - (∑ v : Fin n, flow v s) =
      (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) - (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v)

private theorem cutFlux {n : ℕ} (s t : Fin n) (flow : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (hs : s ∈ S) (ht : t ∉ S)
    (hc : ∀ u : Fin n, u ≠ s → u ≠ t → (∑ v : Fin n, flow u v) = (∑ v : Fin n, flow v u)) :
    (∑ v : Fin n, flow s v) - (∑ v : Fin n, flow v s) =
      (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, flow u v) -
      (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, flow u v) := by
  classical
  have split (f : Fin n → ℝ) : (∑ v ∈ Finset.univ \ S, f v) + (∑ v ∈ S, f v) = ∑ v, f v :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have onlySource : (∑ u ∈ S, ((∑ v, flow u v) - (∑ v, flow v u))) =
      (∑ v, flow s v) - (∑ v, flow v s) := by
    apply Finset.sum_eq_single s
    · intro u hu hus
      exact sub_eq_zero.mpr (hc u hus (fun hut => ht (hut ▸ hu)))
    · exact fun h => (h hs).elim
  rw [← onlySource, Finset.sum_sub_distrib]
  simp_rw [← split, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S) (t := Finset.univ \ S) (f := fun u v => flow v u),
    Finset.sum_comm (s := S) (t := S) (f := fun u v => flow v u)]
  ring

theorem target_lemma : lemma_flow_cut_net_flux_conservation_spec := by
  intro n s t flow S hs ht hc
  exact cutFlux s t flow S hs ht hc

#print axioms target_lemma

end CrowdSharp.Lemmas

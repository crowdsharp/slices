import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bridge_forbids_nowhere_zero_flow/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Tutte Cut-Divergence Identity: Any Graph with a Bridge Admits Zero Nowhere-Zero Flows (`lemma-bridge-forbids-nowhere-zero-flow`): Summing vertex Kirchhoff conservation over S ⊆ V cancels internal edges (u,v ∈ S) and forces net flow across δ(S) to be 0; hence a 1-edge cut (bridge) must carry flow 0. -/
def lemma_bridge_forbids_nowhere_zero_flow_spec : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n) (f : Fin m → ℤ) (S : Finset (Fin n)) (e₀ : Fin m),
    (∀ x : Fin n,
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), f e) =
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), f e)) →
    u e₀ ∈ S → v e₀ ∉ S →
    (∀ e : Fin m, e ≠ e₀ → ¬ ((u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S))) →
    f e₀ = 0

theorem target_lemma : lemma_bridge_forbids_nowhere_zero_flow_spec := by
  classical
  intro n m u v f S e₀ h hu hv hcut
  have sumCut (w : Fin m → Fin n) :
      (∑ x ∈ S, ∑ e ∈ Finset.univ.filter (fun e : Fin m => w e = x), f e) =
      ∑ e : Fin m, if w e ∈ S then f e else 0 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    exact Finset.sum_ite_eq S (w e) (fun _ => f e)
  have hs := Finset.sum_congr (s₂ := S) rfl (fun x _ => h x)
  rw [sumCut u, sumCut v] at hs
  have hz : (∑ e : Fin m, ((if u e ∈ S then f e else 0) -
      (if v e ∈ S then f e else 0))) = 0 := by
    rw [Finset.sum_sub_distrib, hs, sub_self]
  rw [Finset.sum_eq_single e₀] at hz
  · simpa only [ite_eq_left hu, ite_eq_right hv, sub_zero] using hz
  · intro e _ he
    by_cases hau : u e ∈ S <;> by_cases hav : v e ∈ S
    · simp only [ite_eq_left hau, ite_eq_left hav, sub_self]
    · exact (hcut e he (Or.inl ⟨hau, hav⟩)).elim
    · exact (hcut e he (Or.inr ⟨hau, hav⟩)).elim
    · simp only [ite_eq_right hau, ite_eq_right hav, sub_self]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

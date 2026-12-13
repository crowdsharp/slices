import LeviHadwigerIlluminationDag.Specs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace LeviHadwigerIlluminationDag.OriginCenteredHighDimLeviHadwigerGate


theorem origin_centered_levi_gate_ok : LeviHadwigerIlluminationDag.Specs.OriginCenteredHighDimLeviHadwigerGateSpec := by
  intro H d K hd hc hconv hne
  obtain ⟨a, ha⟩ := hne
  let e : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) := Homeomorph.addLeft (-a)
  have h0 : (0 : Fin d → ℝ) ∈ interior (e '' K) := by
    rw [← e.image_interior]
    exact ⟨a, ha, neg_add_cancel a⟩
  obtain ⟨M, t, hm, ht⟩ := H d (e '' K) hd (hc.image e.continuous) (hconv.translate (-a)) h0
  refine ⟨M,t,hm, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := ht (e x) ⟨x, hx, rfl⟩
  rw [← e.image_interior] at hi
  obtain ⟨y, hy, heq⟩ := hi
  refine ⟨i, ?_⟩
  have h : y = fun j => x j - t i j := by
    funext j
    have hj := congrFun heq j
    change -a j + y j = (-a j + x j) - t i j at hj
    linarith
  exact h ▸ hy

end LeviHadwigerIlluminationDag.OriginCenteredHighDimLeviHadwigerGate

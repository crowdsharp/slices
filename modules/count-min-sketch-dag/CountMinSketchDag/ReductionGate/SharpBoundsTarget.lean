import CountMinSketchDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CountMinSketchDag.ReductionGate


theorem reduction_gate_ok : CountMinSketchDag.Specs.ReductionGateSpec := by
  classical
  intro over double markov U S B H f i hS hB hf hc
  let bucket (s : Fin S) := ∑ j ∈ Finset.univ.filter (fun j : Fin U => H s j = H s i), f j
  let F := ∑ j : Fin U, f j
  let e (s : Fin S) := bucket s - f i
  have h₀ : ∀ s, f i ≤ bucket s := over U S B H f i hf
  have hm := markov S B e F hB (Finset.sum_nonneg (fun j _ => hf j))
    (fun s => sub_nonneg.mpr (h₀ s)) (double U S B H f i hS hB hf hc)
  have he : (Finset.univ.filter (fun s : Fin S => 2 * F / (B : ℝ) < e s)) =
      (Finset.univ.filter (fun s : Fin S => f i + 2 * F / (B : ℝ) < bucket s)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
    constructor <;> intro h <;> linarith only [h]
  rw [he] at hm
  exact ⟨h₀, hm⟩

end CountMinSketchDag.ReductionGate

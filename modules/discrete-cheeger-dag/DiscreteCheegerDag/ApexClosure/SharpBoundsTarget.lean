import DiscreteCheegerDag.Specs
import DiscreteCheegerDag.EasyCheegerRayleighLowerWitness
import DiscreteCheegerDag.PositivePartEigenvectorTruncationWitness
import DiscreteCheegerDag.HardCheegerSweepCutCoareaWitness
import DiscreteCheegerDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (f : Fin n → ℝ) (μ₂ : ℝ),
    2 ≤ n → 1 ≤ d → 0 ≤ μ₂ →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (∀ x : Fin n → ℝ, (∑ u : Fin n, x u = 0) →
      μ₂ * (∑ u : Fin n, (x u) ^ 2) ≤ (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then (x u - x v) ^ 2 else 0)) →
    (∑ u : Fin n, f u = 0) → (∃ u : Fin n, f u ≠ 0) →
    (∀ u : Fin n, (d : ℝ) * f u - (∑ v : Fin n, if adj u v = true then f v else 0) = μ₂ * f u) →
    (∀ S : Finset (Fin n), 1 ≤ S.card → 2 * S.card ≤ n →
      (μ₂ / 2) * (S.card : ℝ) ≤ (((S ×ˢ (Finset.univ \ S)).filter (fun p => adj p.1 p.2 = true)).card : ℝ)) ∧
    (∃ S : Finset (Fin n), 1 ≤ S.card ∧ 2 * S.card ≤ n ∧
      ((((S ×ˢ (Finset.univ \ S)).filter (fun p => adj p.1 p.2 = true)).card : ℝ) ^ 2) ≤
        2 * (d : ℝ) * μ₂ * ((S.card : ℝ) ^ 2))

example : target_conjecture = DiscreteCheegerDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  DiscreteCheegerDag.ReductionGate.reduction_gate_ok
    DiscreteCheegerDag.EasyCheegerRayleighLowerWitness.easy_cheeger_lower_ok
    DiscreteCheegerDag.PositivePartEigenvectorTruncationWitness.pos_part_eigvec_ok
    DiscreteCheegerDag.HardCheegerSweepCutCoareaWitness.hard_cheeger_sweep_ok

end SharpBounds

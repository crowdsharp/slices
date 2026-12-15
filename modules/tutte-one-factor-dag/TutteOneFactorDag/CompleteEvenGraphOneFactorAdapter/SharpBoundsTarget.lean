import TutteOneFactorDag.Specs
import Mathlib.Logic.Equiv.Fin.Basic

open scoped Classical

namespace TutteOneFactorDag.CompleteEvenGraphOneFactorAdapter


theorem complete_even_1factor_ok : TutteOneFactorDag.Specs.CompleteEvenGraphOneFactorAdapterSpec := by
  intro m adj hadj
  let e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ : ∀ i : Fin 2, τ (τ i) = i ∧ i ≠ τ i := by decide
  let pairSwap : Equiv.Perm (Fin 2 × Fin m) := τ.prodCongr (Equiv.refl _)
  let σ : Equiv.Perm (Fin (2 * m)) := (e.symm.trans pairSwap).trans e
  refine ⟨σ, fun u => ⟨?_, hadj _ _ ?_⟩⟩
  · simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
    change e (τ (τ (e.symm u).1), (e.symm u).2) = u
    rw [(hτ (e.symm u).1).1]
    exact e.apply_symm_apply u
  · intro he
    have hinj := congrArg (fun a => (e.symm a).1) he
    exact (hτ (e.symm u).1).2 (by simpa [σ, pairSwap] using hinj)

end TutteOneFactorDag.CompleteEvenGraphOneFactorAdapter

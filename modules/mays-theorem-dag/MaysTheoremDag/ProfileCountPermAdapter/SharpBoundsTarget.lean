import MaysTheoremDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
namespace MaysTheoremDag.ProfileCountPermAdapter
open MaysTheoremDag.Specs

private theorem ternary {n : ℕ} {v : Fin n → ℤ} (hv : IsTernaryProfile v) (i : Fin n) :
    v i = -1 ∨ v i = 0 ∨ v i = 1 := by
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hv i

private theorem voteSum {n : ℕ} {v : Fin n → ℤ} (hv : IsTernaryProfile v) :
    (∑ i : Fin n, v i) = (posCount v : ℤ) - (negCount v : ℤ) := by
  calc
    _ = ∑ i : Fin n, ((if v i = 1 then (1 : ℤ) else 0) -
        (if v i = -1 then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases ternary hv i with hi | hi | hi <;> simp [hi]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [posCount, negCount]

theorem profile_count_perm_ok : ProfileCountPermAdapterSpec := by
  constructor
  · intro n v hv
    exact voteSum hv
  · intro n v w hv hw hp hn
    let fiber := fun (u : Fin n → ℤ) (a : ℤ) => Finset.univ.filter (fun i => u i = a)
    have total (u : Fin n → ℤ) (hu : IsTernaryProfile u) :
        posCount u + negCount u + (fiber u 0).card = n := by
      calc
        _ = ∑ i : Fin n, ((if u i = 1 then (1 : ℕ) else 0) +
            (if u i = -1 then 1 else 0) + (if u i = 0 then 1 else 0)) := by
          simp only [Finset.sum_add_distrib]
          simp [posCount, negCount, fiber]
        _ = ∑ _ : Fin n, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          rcases ternary hu i with hi | hi | hi <;> simp [hi]
        _ = _ := by simp
    have hf (u : Fin n → ℤ) (hu : IsTernaryProfile u) (a : ℤ)
        (h₁ : a ≠ 1) (h₂ : a ≠ -1) (h₃ : a ≠ 0) : fiber u a = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i _
      rcases ternary hu i with hi | hi | hi <;> omega
    have counts (a : ℤ) : (fiber w a).card = (fiber v a).card := by
      by_cases h₁ : a = 1
      · subst a
        exact hp.symm
      · by_cases h₂ : a = -1
        · subst a
          exact hn.symm
        · by_cases h₃ : a = 0
          · subst a
            have h := total v hv
            have h' := total w hw
            omega
          · rw [hf v hv a h₁ h₂ h₃, hf w hw a h₁ h₂ h₃]
    have convertFiber (u : Fin n → ℤ) (a : ℤ) :
        {i // u i = a} ≃ (fiber u a : Type) :=
      Equiv.subtypeEquivProp (funext (fun i => propext (by simp [fiber])))
    let e (a : ℤ) : {i // w i = a} ≃ {i // v i = a} :=
      (convertFiber w a).trans ((Finset.equivOfCardEq (counts a)).trans (convertFiber v a).symm)
    exact ⟨Equiv.ofFiberEquiv e, funext (fun i => (Equiv.ofFiberEquiv_map e i).symm)⟩
#print axioms profile_count_perm_ok
end MaysTheoremDag.ProfileCountPermAdapter

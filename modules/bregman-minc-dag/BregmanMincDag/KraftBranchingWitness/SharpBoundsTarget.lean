import BregmanMincDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace BregmanMincDag.KraftBranchingWitness
open BregmanMincDag.Specs

private def available {n : ℕ} (A : Fin n → Fin n → ℕ)
    (σ π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => A (π i) j = 1 ∧ i ≤ π.symm (σ.symm j)

private theorem available_iff {n : ℕ} {A : Fin n → Fin n → ℕ}
    {σ π : Equiv.Perm (Fin n)} {i j : Fin n} :
    j ∈ available A σ π i ↔ A (π i) j = 1 ∧ ∀ k < i, σ (π k) ≠ j := by
  simp only [available, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hi k hk he
    have h := congrArg (fun p => π.symm (σ.symm p)) he
    simp only [Equiv.symm_apply_apply] at h
    exact (not_lt_of_ge hi) (h ▸ hk)
  · intro h
    by_contra! hi
    exact h (π.symm (σ.symm j)) hi (by simp)

private theorem assigned_available {n : ℕ} {A : Fin n → Fin n → ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ validPerms n A)
    (π : Equiv.Perm (Fin n)) (i : Fin n) : σ (π i) ∈ available A σ π i := by
  have h := (Finset.mem_filter.mp hσ).2 (π i)
  simp [available, h]

private noncomputable def weight {n : ℕ} (A : Fin n → Fin n → ℕ) (π σ : Equiv.Perm (Fin n))
    (t : Finset (Fin n)) : ℝ :=
  ∏ i ∈ t, (1 : ℝ) / ((available A σ π i).card : ℝ)

set_option maxHeartbeats 1600000 in
private theorem branch_mass {n : ℕ} (A : Fin n → Fin n → ℕ) (π : Equiv.Perm (Fin n))
    (t : Finset (Fin n)) (S : Finset (Equiv.Perm (Fin n))) (hS : S ⊆ validPerms n A)
    (agree : ∀ σ ∈ S, ∀ τ ∈ S, ∀ k ∉ t, σ (π k) = τ (π k)) :
    (∑ σ ∈ S, weight A π σ t) ≤ 1 := by
  classical
  induction t using Finset.strongInductionOn generalizing S with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · by_cases hSn : S.Nonempty
      · obtain ⟨σ₀, hσ₀⟩ := hSn
        let i := t.min' ht
        have hi : i ∈ t := Finset.min'_mem t ht
        have hmin (k : Fin n) (hk : k < i) : k ∉ t :=
          fun hkt => (not_lt_of_ge (Finset.min'_le t k hkt)) hk
        let V := available A σ₀ π i
        have hV (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ S) : available A σ π i = V := by
          ext j
          change j ∈ available A σ π i ↔ j ∈ available A σ₀ π i
          rw [available_iff, available_iff]
          exact and_congr_right fun _ => forall_congr' fun k =>
            forall_congr' fun hk => by rw [agree σ hσ σ₀ hσ₀ k (hmin k hk)]
        let f (σ : Equiv.Perm (Fin n)) := σ (π i)
        let fiber (j : Fin n) := S.filter (fun σ => f σ = j)
        let w (σ : Equiv.Perm (Fin n)) := weight A π σ (t.erase i)
        let p : ℝ := 1 / (V.card : ℝ)
        have hp : 0 ≤ p := div_nonneg zero_le_one (Nat.cast_nonneg _)
        have hmap : ∀ σ ∈ S, f σ ∈ V := by
          intro σ hσ
          rw [← hV σ hσ]
          exact assigned_available (hS hσ) π i
        have hfiber (j : Fin n) : (∑ σ ∈ fiber j, w σ) ≤ 1 := by
          apply ih (t.erase i) (Finset.erase_ssubset hi) (fiber j)
          · exact fun σ hσ => hS (Finset.mem_filter.mp hσ).1
          · intro σ hσ τ hτ k hk
            obtain ⟨hσS, hσj⟩ := Finset.mem_filter.mp hσ
            obtain ⟨hτS, hτj⟩ := Finset.mem_filter.mp hτ
            by_cases he : k = i
            · subst k
              exact hσj.trans hτj.symm
            · exact agree σ hσS τ hτS k fun hkt => hk (Finset.mem_erase.mpr ⟨he, hkt⟩)
        calc
          _ = ∑ σ ∈ S, p * w σ := by
            apply Finset.sum_congr rfl
            intro σ hσ
            change (∏ k ∈ t, (1 : ℝ) / ((available A σ π k).card : ℝ)) = p * w σ
            rw [← Finset.mul_prod_erase _ _ hi, hV σ hσ]
            rfl
          _ = ∑ j ∈ V, ∑ σ ∈ fiber j, p * w σ :=
            (Finset.sum_fiberwise_of_maps_to hmap (fun σ => p * w σ)).symm
          _ ≤ ∑ _j ∈ V, p := by
            apply Finset.sum_le_sum
            intro j _
            rw [← Finset.mul_sum]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hfiber j) hp
          _ ≤ 1 := by
            have hVpos : V.Nonempty := ⟨f σ₀, hmap σ₀ hσ₀⟩
            have hne : (V.card : ℝ) ≠ 0 := by exact_mod_cast hVpos.card_ne_zero
            simp [p, Finset.sum_const, nsmul_eq_mul, hne]
      · have h := Finset.not_nonempty_iff_eq_empty.mp hSn
        simp [h]
    · have ht0 := Finset.not_nonempty_iff_eq_empty.mp ht
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun σ hσ τ hτ => by
        apply Equiv.ext
        intro j
        simpa using agree σ hσ τ hτ (π.symm j) (by simp [ht0])
      simpa [ht0, weight, Finset.sum_const, nsmul_eq_mul] using (show (S.card : ℝ) ≤ 1 by exact_mod_cast hcard)

theorem kraft_branching_ok : KraftBranchingWitnessSpec := by
  intro n A π _
  have h := branch_mass A π Finset.univ (validPerms n A) Finset.Subset.rfl
    (fun _ _ _ _ i hi => False.elim (hi (Finset.mem_univ i)))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)) h
  exact (Fintype.prod_equiv π _ _ (fun i => by simp [available, availDeg])).symm

#print axioms kraft_branching_ok
end BregmanMincDag.KraftBranchingWitness

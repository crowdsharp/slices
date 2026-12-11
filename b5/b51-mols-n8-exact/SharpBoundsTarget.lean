import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/b51-mols-n8-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Mutually Orthogonal Latin Squares `N(8) ≥ C`:
    existence of `k` (`C ≤ k`) Latin squares of order `8` that are pairwise orthogonal. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (k : ℕ) (L : Fin k → Fin 8 → Fin 8 → Fin 8),
    C ≤ (k : ℝ) ∧
    (∀ t r, Function.Bijective (fun c : Fin 8 => L t r c)) ∧
    (∀ t c, Function.Bijective (fun r : Fin 8 => L t r c)) ∧
    (∀ t1 t2 : Fin k, t1 ≠ t2 →
      Function.Injective (fun p : Fin 8 × Fin 8 => (L t1 p.1 p.2, L t2 p.1 p.2)))

private theorem field_mols (F : Type) [Field F] [Fintype F] (n : ℕ) (hn : Fintype.card F = n) :
    ∃ L : Fin (n-1) → Fin n → Fin n → Fin n,
    (∀ t r, Function.Bijective (fun c : Fin n => L t r c)) ∧
    (∀ t c, Function.Bijective (fun r : Fin n => L t r c)) ∧
    (∀ t s : Fin (n-1), t ≠ s →
      Function.Injective (fun p : Fin n × Fin n => (L t p.1 p.2,L s p.1 p.2))) := by
  classical
  let e : F ≃ Fin n := Fintype.equivFinOfCardEq hn
  let a : Fin (n-1) ≃ Fˣ :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_units,hn])).symm
  let L (t : Fin (n-1)) (r c : Fin n) := e ((a t : F)*e.symm r+e.symm c)
  refine ⟨L,?_,?_,?_⟩
  · intro t r
    apply Finite.injective_iff_bijective.mp
    intro c d he
    apply e.symm.injective
    exact add_left_cancel (e.injective he)
  · intro t c
    apply Finite.injective_iff_bijective.mp
    intro r s he
    apply e.symm.injective
    exact mul_left_cancel₀ (Units.ne_zero (a t)) (add_right_cancel (e.injective he))
  · intro t s hts p q he
    have h₁ : (a t : F)*e.symm p.1+e.symm p.2 = (a t : F)*e.symm q.1+e.symm q.2 :=
      e.injective (congrArg Prod.fst he)
    have h₂ : (a s : F)*e.symm p.1+e.symm p.2 = (a s : F)*e.symm q.1+e.symm q.2 :=
      e.injective (congrArg Prod.snd he)
    have hprod : ((a t : F)-(a s : F))*(e.symm p.1-e.symm q.1) = 0 := by linear_combination h₁-h₂
    have hne : (a t : F) ≠ (a s : F) := fun h => hts (a.injective (Units.ext h))
    have hr := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))
    rw [hr] at h₁
    exact Prod.ext (e.symm.injective hr) (e.symm.injective (add_left_cancel h₁))

theorem target_bound : target_pred (7) := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let F := GaloisField 2 3
  letI : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 8 := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 3 (by decide)
  obtain ⟨L,hR,hC,hO⟩ := field_mols F 8 hc
  exact ⟨7,L,le_rfl,hR,hC,hO⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

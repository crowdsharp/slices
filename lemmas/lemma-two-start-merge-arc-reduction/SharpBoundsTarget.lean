import Mathlib.Data.Fin.Tuple.Basic
open scoped Classical
namespace CrowdSharp.Lemmas
def lemma_two_start_merge_arc_reduction_spec : Prop :=
  ∀ (n m : ℕ) (arc : Fin n → Fin n → Bool) (s₁ : Fin n) (p₂ : Fin (m + 1) → Fin n),
    (∀ j : Fin (m + 1), p₂ j ≠ s₁) →
    Function.Injective p₂ →
    (∀ j : Fin m, arc (p₂ j.castSucc) (p₂ j.succ) = true) →
    arc s₁ (p₂ 0) = true →
    ∃ q : Fin (m + 2) → Fin n,
      Function.Injective q ∧ q 0 = s₁ ∧
      (∀ j : Fin (m + 1), arc (q j.castSucc) (q j.succ) = true) ∧
      (∀ j : Fin (m + 1), q j.succ = p₂ j)
theorem target_lemma : lemma_two_start_merge_arc_reduction_spec := by
  intro n m arc s p hs hi hp ha
  let q : Fin (m+2) → Fin n := Fin.cons (α := fun _ => Fin n) s p
  have hq : Function.Injective q := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · exact Fin.cases (fun _ => rfl) (fun b h => (hs b h.symm).elim) j
    · exact Fin.cases (fun h => (hs a h).elim) (fun b h => congrArg Fin.succ (hi h)) j
  exact ⟨q,hq,rfl,fun j => Fin.cases ha (fun i => hp i) j,fun _ => rfl⟩
#print axioms target_lemma
end CrowdSharp.Lemmas

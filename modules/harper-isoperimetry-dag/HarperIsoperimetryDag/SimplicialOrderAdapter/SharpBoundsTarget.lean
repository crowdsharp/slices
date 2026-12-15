import HarperIsoperimetryDag.Specs
import Mathlib.Algebra.BigOperators.Fin

namespace HarperIsoperimetryDag.SimplicialOrderAdapter
open HarperIsoperimetryDag.Specs

private theorem codeSucc {d : ℕ} (x : Fin (d + 1) → Bool) :
    revLexCode x = (if x 0 = false then 2 ^ d else 0) + revLexCode (Fin.tail x) := by
  unfold revLexCode
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.tail]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_succ, show d - (i.val + 1) = d - 1 - i.val by omega] <;> rfl

private theorem codeBound : ∀ {d : ℕ} (x : Fin d → Bool), revLexCode x < 2 ^ d
  | 0, x => by simp [revLexCode]
  | d + 1, x => by
    have h := codeBound (Fin.tail x)
    rw [codeSucc, pow_succ]
    split <;> omega

private theorem codeInjective : ∀ d : ℕ, Function.Injective (@revLexCode d)
  | 0 => fun x y _ => funext (fun i => Fin.elim0 i)
  | d + 1 => by
    intro x y h
    rw [codeSucc, codeSucc] at h
    have hx := codeBound (Fin.tail x)
    have hy := codeBound (Fin.tail y)
    have he : x 0 = y 0 := by
      cases h₁ : x 0 <;> cases h₂ : y 0 <;> simp [h₁, h₂] at h ⊢ <;> omega
    rw [he] at h
    have ht := codeInjective d (Nat.add_left_cancel h)
    funext i
    exact Fin.cases he (fun j => congrFun ht j) i

private theorem rankInjective (d : ℕ) : Function.Injective (@simpRank d) := by
  intro x y h
  have hm := congrArg (fun z : ℕ => z % (2 ^ d)) h
  apply codeInjective d
  simpa [simpRank, Nat.mul_add_mod, Nat.mod_eq_of_lt (codeBound x),
    Nat.mod_eq_of_lt (codeBound y)] using hm

theorem simplicial_order_nesting_ok : SimplicialOrderAdapterSpec := by
  intro d S T hS hT hcard
  have hsub : S ⊆ T := by
    intro x hx
    by_contra hxt
    have hback : T ⊆ S := by
      intro y hy
      apply hS x hx y
      rcases lt_trichotomy (simpRank y) (simpRank x) with hlt | heq | hgt
      · exact hlt
      · exact (hxt ((rankInjective d heq) ▸ hy)).elim
      · exact (hxt (hT y hy x hgt)).elim
    exact hxt ((Finset.eq_of_subset_of_card_le hback hcard).symm ▸ hx)
  refine ⟨hsub, Finset.card_le_card ?_⟩
  intro y hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
  rcases (Finset.mem_filter.mp hy).2 with h | ⟨x, hx, hdist⟩
  · exact Or.inl (hsub h)
  · exact Or.inr ⟨x, hsub hx, hdist⟩

#print axioms simplicial_order_nesting_ok
end HarperIsoperimetryDag.SimplicialOrderAdapter

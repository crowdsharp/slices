import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Binary Singleton Bound Cardinality Prefactor (M ≤ C · 2^{n − d + 1}) (`singleton-binary-dimension-prefactor`):
    Exact sharp constant C = 1 in Singleton's 1964 binary code size bound. -/
def SingletonBinaryDimensionPrefactorBound (C : ℝ) : Prop :=
  ∀ (n M d : ℕ) (code : Fin M → Fin n → Bool),
    1 ≤ d → d ≤ n →
    (∀ i j : Fin M, i ≠ j →
      d ≤ ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) →
    (M : ℝ) ≤ C * ((2 : ℝ) ^ (n - (d - 1)))

end SharpBounds

namespace SharpBounds


/-- Singleton Bound Prefix-Puncturing Injectivity (M ≤ 2^{n−d+1}) (`lemma-singleton-puncturing-injectivity`): Proves the binary Singleton bound by showing two codewords agreeing on the first n − (d − 1) coordinates can differ in at most d − 1 positions. -/
def lemma_singleton_puncturing_injectivity_spec : Prop :=
  ∀ (n M d : ℕ) (code : Fin M → Fin n → Bool),
    1 ≤ d → d ≤ n →
    (∀ i j : Fin M, i ≠ j →
      d ≤ ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) →
    M ≤ 2 ^ (n - (d - 1))

private theorem structural : lemma_singleton_puncturing_injectivity_spec := by
  intro n M d code hd hdn hdist
  classical
  let L := n-(d-1)
  have hL : L ≤ n := Nat.sub_le _ _
  let f (i : Fin M) (j : Fin L) := code i ⟨j.val,j.isLt.trans_le hL⟩
  have inj : Function.Injective f := by
    intro i j h
    by_contra hij
    have hs := hdist i j hij
    have hb := Finset.card_le_card_of_injOn (s:=Finset.univ.filter (fun k : Fin n => code i k ≠ code j k))
      (t:=Finset.Ico L n) Fin.val (fun k hk => by
        refine Finset.mem_Ico.mpr ⟨?_,k.isLt⟩
        by_contra! hl
        exact (Finset.mem_filter.mp hk).2 (congrFun h (⟨k.val,hl⟩ : Fin L))) (fun _ _ _ _ e => Fin.ext e)
    rw [Nat.card_Ico] at hb
    have hdif := hs.trans hb
    dsimp [L] at hdif
    omega
  simpa [L,Fintype.card_fun] using Fintype.card_le_of_injective f inj


theorem target_bound : SingletonBinaryDimensionPrefactorBound (1) := by
  intro n M d code hd hdn h
  rw [one_mul]
  exact_mod_cast structural n M d code hd hdn h
end SharpBounds

#print axioms SharpBounds.target_bound

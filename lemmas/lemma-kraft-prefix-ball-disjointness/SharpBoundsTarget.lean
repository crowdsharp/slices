/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kraft_prefix_ball_disjointness/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kraft's Inequality for Binary Prefix-Free Codes (∑_i 2^{−ℓ_i} ≤ 1) (`lemma-kraft-prefix-ball-disjointness`): In {0,1}^L, the cylinder extensions of pairwise prefix-free binary codewords of lengths ℓ_i ≤ L are pairwise disjoint sets of size 2^{L − ℓ_i}, proving ∑_i 2^{−ℓ_i} ≤ 1. -/
def lemma_kraft_prefix_ball_disjointness_spec : Prop :=
  ∀ (M L : ℕ) (ℓ : Fin M → ℕ) (code : ∀ i : Fin M, Fin (ℓ i) → Bool),
    (∀ i : Fin M, ℓ i ≤ L) →
    (∀ i j : Fin M, i ≠ j → ∀ h : ℓ i ≤ ℓ j,
      ∃ k : Fin (ℓ i), code i k ≠ code j ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩) →
    (∑ i : Fin M, 2 ^ (L - ℓ i)) ≤ 2 ^ L

private theorem kraftNat (M L : ℕ) (ℓ : Fin M → ℕ) (code : ∀ i : Fin M, Fin (ℓ i) → Bool)
    (hL : ∀ i, ℓ i ≤ L)
    (hP : ∀ i j : Fin M, i ≠ j → ∀ h : ℓ i ≤ ℓ j,
      ∃ k : Fin (ℓ i), code i k ≠ code j ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩) :
    (∑ i : Fin M, 2 ^ (L - ℓ i)) ≤ 2 ^ L := by
  let encode (w : Σ i : Fin M, (Fin (L-ℓ i) → Bool)) (k : Fin L) : Bool :=
    if h : k.val < ℓ w.1 then code w.1 ⟨k.val,h⟩ else w.2 ⟨k.val-ℓ w.1, by
      have hk := k.isLt
      have hl := hL w.1
      omega⟩
  have compare {i j : Fin M} {x : Fin (L-ℓ i) → Bool} {y : Fin (L-ℓ j) → Bool}
      (hle : ℓ i ≤ ℓ j) (he : encode ⟨i,x⟩ = encode ⟨j,y⟩) : i=j := by
    by_contra! hn
    obtain ⟨k,hk⟩ := hP i j hn hle
    have hki : k.val < ℓ i := k.isLt
    have hkj : k.val < ℓ j := hki.trans_le hle
    have hkl : k.val < L := hki.trans_le (hL i)
    have heq := congrFun he (⟨k.val,hkl⟩ : Fin L)
    exact hk (by simpa [encode, hki, hkj] using heq)
  have hInj : Function.Injective encode := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hij : i=j := (le_total (ℓ i) (ℓ j)).elim (fun h => compare h he) (fun h => (compare h he.symm).symm)
    subst j
    congr
    funext k
    have hk : k.val < L-ℓ i := k.isLt
    have hki : ¬ ℓ i + k.val < ℓ i := by omega
    have hkl : ℓ i+k.val < L := by have h := hL i; omega
    have heq := congrFun he (⟨ℓ i+k.val,hkl⟩ : Fin L)
    simpa [encode, hki] using heq
  simpa only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
    Fintype.card_le_of_injective encode hInj

theorem target_lemma : lemma_kraft_prefix_ball_disjointness_spec := by
  intro M L ℓ code hL hP
  exact kraftNat M L ℓ code hL hP

#print axioms target_lemma

end CrowdSharp.Lemmas

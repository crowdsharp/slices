import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Synchronizing DFA Universal Cubic Reset Coefficient (rt(𝒜) ≤ C · n³ for All n ≥ 2) (`cerny-reset-cubic-leading-coeff`):
    Universal all-n>=2 cubic prefactor C in rt(A) <= C * n^3 for synchronizing DFAs. -/
def CernyResetCubicLeadingCoeffBound (C : ℝ) : Prop :=
  ∀ (n k : ℕ) (δ : Fin k → Fin n → Fin n),
    2 ≤ n →
    (∃ (L : ℕ) (w : Fin L → Fin k) (q_star : Fin n),
      ∀ q : Fin n, (List.ofFn w).foldl (fun s a => δ a s) q = q_star) →
    ∃ (L : ℕ) (w : Fin L → Fin k) (q_star : Fin n),
      (L : ℝ) ≤ C * ((n : ℝ) ^ 3) ∧
      ∀ q : Fin n, (List.ofFn w).foldl (fun s a => δ a s) q = q_star

end SharpBounds

namespace SharpBounds

private def runWord {n k : ℕ} (δ : Fin k → Fin n → Fin n) (w : List (Fin k)) (q : Fin n) := w.foldl (fun z a => δ a z) q
private def moved {n k : ℕ} (δ : Fin k → Fin n → Fin n) (w : List (Fin k)) (S : Finset (Fin n)) := S.image (runWord δ w)

private theorem resetWith {n k : ℕ} (δ : Fin k → Fin n → Fin n) (B : ℕ → ℕ)
    (shrink : ∀ S : Finset (Fin n),1 < S.card → ∃ u : List (Fin k),
      u.length ≤ B (S.card-2) ∧ (moved δ u S).card < S.card)
    (S : Finset (Fin n)) (hs : S.Nonempty) :
    ∃ (u : List (Fin k)) (z : Fin n),u.length ≤ ∑ j ∈ Finset.range (S.card-1),B j ∧ ∀ q∈S,runWord δ u q=z := by
  classical
  by_cases h : 1 < S.card
  · obtain ⟨u,hu,hd⟩ := shrink S h
    let T := moved δ u S
    have ht : T.Nonempty := hs.image _
    obtain ⟨v,z,hv,hz⟩ := resetWith δ B shrink T ht
    refine ⟨u++v,z,?_,?_⟩
    · have hsub : Finset.range (T.card-1) ⊆ Finset.range (S.card-2) := Finset.range_mono (by change (moved δ u S).card-1 ≤ S.card-2; omega)
      have hm := Finset.sum_le_sum_of_subset_of_nonneg (f:=B) hsub (fun _ _ _ => Nat.zero_le _)
      rw [show S.card-1 = (S.card-2)+1 by omega,Finset.sum_range_succ,List.length_append]
      omega
    · intro q hq
      exact (List.foldl_append ..).trans (hz _ (Finset.mem_image_of_mem _ hq))
  · obtain ⟨z,hz⟩ := hs
    exact ⟨[],z,Nat.zero_le _,fun q hq => Finset.card_le_one.mp (by omega : S.card≤1) q hq z hz⟩
termination_by S.card

private theorem decrease {n k : ℕ} (δ : Fin k → Fin n → Fin n) (u : List (Fin k)) {S : Finset (Fin n)}
    {p q : Fin n} (hp : p∈S) (hq : q∈S) (hne : p≠q) (he : runWord δ u p = runWord δ u q) :
    (moved δ u S).card < S.card := by
  apply lt_of_le_of_ne Finset.card_image_le
  exact fun h => hne ((Finset.card_image_iff.mp h) hp hq he)

private theorem cardinalSearch {n k : ℕ} (δ : Fin k → Fin n → Fin n)
    (all : ∃ u : List (Fin k),∃ z,∀ q,runWord δ u q=z)
    (S : Finset (Fin n)) (hs : 1<S.card) :
    ∃ u : List (Fin k), u.length ≤ n.choose 2+1-S.card.choose 2 ∧ (moved δ u S).card<S.card := by
  classical
  have existsLength (P : Finset (Fin n)) : ∃ L : ℕ,∃ u : List (Fin k),u.length=L ∧ (moved δ u P).card≤1 := by
    obtain ⟨u,z,hz⟩ := all
    refine ⟨u.length,u,rfl,Finset.card_le_one.mpr ?_⟩
    intro a ha b hb
    obtain ⟨a',_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b',_,rfl⟩ := Finset.mem_image.mp hb
    exact (hz a').trans (hz b').symm
  let rank (P : Finset (Fin n)) := Nat.find (existsLength P)
  have attain (P) : ∃ u : List (Fin k),u.length=rank P ∧ (moved δ u P).card≤1 := Nat.find_spec (existsLength P)
  have lower (P) (w : List (Fin k)) (hw : (moved δ w P).card≤1) : rank P≤w.length :=
    Nat.find_min' (existsLength P) ⟨w,rfl,hw⟩
  have nontriv (P) (hr : 0<rank P) : 1<P.card := by
    by_contra! hc
    have hid : runWord δ [] = id := rfl
    have h := lower P [] (by simpa [moved,hid] using hc)
    simp only [List.length_nil] at h
    omega
  have step (P) (hr : 0<rank P) : ∃ Q : Finset (Fin n), Q.card≤P.card ∧ rank Q+1=rank P := by
    obtain ⟨w,hw,hfinish⟩ := attain P
    cases w with
    | nil => simp at hw; omega
    | cons a w =>
      let Q := P.image (δ a)
      have ident (v : List (Fin k)) : moved δ v Q = moved δ (a::v) P := by simp only [moved,Q,Finset.image_image]; rfl
      have h1 := lower Q w ((ident w).symm ▸ hfinish)
      obtain ⟨v,hv,hfin⟩ := attain Q
      have h2 := lower P (a::v) (ident v ▸ hfin)
      simp only [List.length_cons] at hw h2
      exact ⟨Q,Finset.card_image_le,by omega⟩
  have levels (P : Finset (Fin n)) (hc : P.card≤2) (i : ℕ) (hi : 0<i) (hir : i≤rank P) :
      ∃ Q : Finset (Fin n),Q.card=2 ∧ rank Q=i := by
    induction h : rank P using Nat.strong_induction_on generalizing P with
    | ind r ih =>
      by_cases eqr : i=rank P
      · exact ⟨P,by have := nontriv P (by omega);omega,eqr.symm⟩
      obtain ⟨Q,hQP,hr⟩ := step P (by omega)
      exact ih (rank Q) (by omega) Q (hQP.trans hc) (by omega) rfl
  have hpairs : (S.powersetCard 2).Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
  obtain ⟨P,hPS,hmin⟩ := Finset.exists_min_image _ rank hpairs
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hPS
  obtain ⟨w,hw,hfin⟩ := attain P
  have imageDrop : (moved δ w S).card<S.card := by
    obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp (show 1<P.card by omega)
    exact decrease δ w (hsub hp) (hsub hq) hne (Finset.card_le_one.mp hfin _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq))
  let J := Fin (rank P-1)
  have existsQ (j : J) := levels P hcard.le (j.val+1) (by omega) (by have := j.isLt; omega)
  choose Q hQ hr using existsQ
  have hcount := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=((Finset.univ : Finset (Fin n)).powersetCard 2) \ (S.powersetCard 2)) Q (fun j _ => by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hQ j⟩,?_⟩
    intro hmem
    have hm := hmin (Q j) hmem
    rw [hr j] at hm
    have hj := j.isLt
    omega) (fun i _ j _ he => by
      have ht := congrArg rank he
      rw [hr i,hr j] at ht
      exact Fin.ext (by omega))
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_sdiff_of_subset (Finset.powersetCard_mono (Finset.subset_univ S)),Finset.card_powersetCard,J] at hcount
  have hnum : S.card.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by simpa using Finset.card_le_univ S)
  exact ⟨w,by omega,imageDrop⟩

private theorem sumCost (n : ℕ) (hn : 2≤n) :
    ((∑ j ∈ Finset.range (n-1), (n.choose 2+1-(j+2).choose 2) : ℕ):ℝ) ≤ (1/3:ℝ)*(n:ℝ)^3 := by
  have c2 (t : ℕ) (ht : 1≤t) : (t.choose 2:ℝ)=t*(t-1)/2 := by
    have hp := Nat.choose_succ_right_eq t 1
    simp only [Nat.choose_one_right] at hp
    have hcast := congrArg (fun z : ℕ => (z:ℝ)) hp
    push_cast [Nat.cast_sub ht] at hcast
    linarith
  have hsum (m : ℕ) (hm : m≤n-1) :
      ((∑ j ∈ Finset.range m,(n.choose 2+1-(j+2).choose 2):ℕ):ℝ) =
      m*((n.choose 2:ℝ)+1) - (m:ℝ)*(m+1)*(m+2)/6 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hle : (m+2).choose 2 ≤ n.choose 2+1 := (Nat.choose_le_choose 2 (by omega : m+2≤n)).trans (by omega)
      rw [Finset.sum_range_succ,Nat.cast_add,ih (by omega),Nat.cast_sub hle,Nat.cast_add,c2 (m+2) (by omega)]
      push_cast
      ring
  rw [hsum _ le_rfl,c2 _ (by omega),Nat.cast_sub (by omega : 1≤n)]
  push_cast
  have h2 : (2:ℝ)≤n := by exact_mod_cast hn
  nlinarith [sq_nonneg ((n:ℝ)-2)]
theorem target_bound : CernyResetCubicLeadingCoeffBound (1/3) := by
  intro n k δ hn hreset
  obtain ⟨L,w,z,hw⟩ := hreset
  have all : ∃ u : List (Fin k),∃ z,∀ q,runWord δ u q=z := ⟨List.ofFn w,z,hw⟩
  let B (j : ℕ) := n.choose 2+1-(j+2).choose 2
  have hs (S : Finset (Fin n)) (h : 1<S.card) :
      ∃ u : List (Fin k),u.length≤B (S.card-2) ∧ (moved δ u S).card<S.card := by
    simpa only [B,Nat.sub_add_cancel (show 2≤S.card by omega)] using cardinalSearch δ all S h
  obtain ⟨u,z,hu,hz⟩ := resetWith δ B hs Finset.univ ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  simp only [Finset.card_univ,Fintype.card_fin] at hu
  refine ⟨u.length,u.get,z,(Nat.cast_le.mpr hu).trans (sumCost n hn),?_⟩
  intro q
  simpa [runWord] using hz q (Finset.mem_univ _)
end SharpBounds

#print axioms SharpBounds.target_bound

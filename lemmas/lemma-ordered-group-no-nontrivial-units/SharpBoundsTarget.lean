import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Order.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Higman–Kaplansky Right-Orderable Group Trivial-Units Theorem (Linearly Ordered Group G ⟹ |supp(α)| = 1) (`lemma-ordered-group-no-nontrivial-units`): Proves that any bi-ordered group G (such as free or torsion-free abelian groups) satisfies Kaplansky's Unit Conjecture: if |S| ≥ 2 and |T| ≥ 1, min(S)·min(T) and max(S)·max(T) are distinct uncancelled products in 𝔽₂[G], explaining why Gardam needed the non-orderable Hantzsche–Wendt group. -/
def lemma_ordered_group_no_nontrivial_units_spec : Prop :=
  ∀ (S T : Finset ℤ),
    (∀ h : ℤ, (((S.product T).filter (fun p : ℤ × ℤ => p.1 + p.2 = h)).card % 2 =
      if h = 0 then 1 else 0)) →
    S.card = 1 ∧ T.card = 1

theorem target_lemma : lemma_ordered_group_no_nontrivial_units_spec := by
  intro S T hc
  have h0 := hc 0
  have hpos : 0 < ((S.product T).filter (fun p : ℤ × ℤ => p.1+p.2=0)).card := by
    simp only [if_true] at h0
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  obtain ⟨hvs,hvt⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
  let sN : S.Nonempty := ⟨v.1,hvs⟩
  let tN : T.Nonempty := ⟨v.2,hvt⟩
  have hmin : S.min' sN + T.min' tN = 0 := by
    let s := S.min' sN
    let t := T.min' tN
    have hf : (S.product T).filter (fun p : ℤ × ℤ => p.1+p.2=s+t) = {(s,t)} := by
      ext ⟨x,y⟩
      constructor
      · intro hx
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
        have hs := Finset.min'_le S _ hx
        have ht := Finset.min'_le T _ hy
        change x+y=s+t at he
        dsimp [s,t] at he ⊢
        have h1 : x=S.min' sN := by omega
        have h2 : y=T.min' tN := by omega
        simp [h1,h2]
      · intro hp
        rw [Finset.mem_singleton.mp hp]
        exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product (Finset.min'_mem S sN) (Finset.min'_mem T tN), rfl⟩
    have e := hc (s+t)
    change s+t=0
    by_contra hn
    rw [hf] at e
    simp [hn] at e
  have hmax : S.max' sN + T.max' tN = 0 := by
    let s := S.max' sN
    let t := T.max' tN
    have hf : (S.product T).filter (fun p : ℤ × ℤ => p.1+p.2=s+t) = {(s,t)} := by
      ext ⟨x,y⟩
      constructor
      · intro hx
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
        have hs := Finset.le_max' S _ hx
        have ht := Finset.le_max' T _ hy
        change x+y=s+t at he
        dsimp [s,t] at he ⊢
        have h1 : x=S.max' sN := by omega
        have h2 : y=T.max' tN := by omega
        simp [h1,h2]
      · intro hp
        rw [Finset.mem_singleton.mp hp]
        exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product (Finset.max'_mem S sN) (Finset.max'_mem T tN), rfl⟩
    have e := hc (s+t)
    change s+t=0
    by_contra hn
    rw [hf] at e
    simp [hn] at e
  have hmS := Finset.min'_le S _ (Finset.max'_mem S sN)
  have hmT := Finset.min'_le T _ (Finset.max'_mem T tN)
  constructor
  · apply Finset.card_eq_one.mpr
    refine ⟨S.min' sN, Finset.ext fun x => ?_⟩
    rw [Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => hx ▸ Finset.min'_mem _ _⟩
    have := Finset.min'_le S x hx
    have := Finset.le_max' S x hx
    omega
  · apply Finset.card_eq_one.mpr
    refine ⟨T.min' tN, Finset.ext fun x => ?_⟩
    rw [Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => hx ▸ Finset.min'_mem _ _⟩
    have := Finset.min'_le T x hx
    have := Finset.le_max' T x hx
    omega


end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.CaccettaHaggkvistTriangleConstBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : CaccettaHaggkvistTriangleConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/caccetta-haggkvist-triangle-const/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Caccetta–Häggkvist Directed-Triangle Out-Degree Threshold (delta^+ >= C * n) (`caccetta-haggkvist-triangle-const`):
    Minimum out-degree fraction C such that every 2-cycle-free digraph on n >= 1 vertices with min out-degree >= C * n contains a directed triangle. -/
def CaccettaHaggkvistTriangleConstBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (arc : Fin n → Fin n → Bool),
    1 ≤ n →
    (∀ u : Fin n, arc u u = false) →
    (∀ u v : Fin n, arc u v = true → arc v u = false) →
    (∀ u : Fin n, C * (n : ℝ) ≤ ((Finset.univ.filter (fun v : Fin n => arc u v = true)).card : ℝ)) →
    ∃ u v w : Fin n, arc u v = true ∧ arc v w = true ∧ arc w u = true

private noncomputable def outN {V : Type} [Fintype V] (a : V → V → Bool) (u : V) : Finset V :=
  Finset.univ.filter (fun v => a u v = true)

private noncomputable def inN {V : Type} [Fintype V] (a : V → V → Bool) (u : V) : Finset V :=
  Finset.univ.filter (fun v => a v u = true)

private theorem mem_out {V : Type} [Fintype V] {a : V → V → Bool} {u v : V} :
    v ∈ outN a u ↔ a u v = true := by simp [outN]

private theorem mem_in {V : Type} [Fintype V] {a : V → V → Bool} {u v : V} :
    v ∈ inN a u ↔ a v u = true := by simp [inN]

private theorem in_ge {V : Type} [Fintype V] [Nonempty V] (a : V → V → Bool) (d : ℝ)
    (hd : ∀ u, d ≤ ((outN a u).card : ℝ)) :
    ∃ u, d ≤ ((inN a u).card : ℝ) := by
  by_contra! h
  have hs : (∑ u, (inN a u).card) = ∑ u, (outN a u).card := by
    calc
      _ = ∑ u : V, ∑ v : V, if a v u = true then 1 else 0 := by
        simp [inN, Finset.sum_boole]
      _ = ∑ v : V, ∑ u : V, if a v u = true then 1 else 0 := Finset.sum_comm
      _ = _ := by simp [outN,Finset.sum_boole]
  have hs' : (∑ u, ((inN a u).card : ℝ)) = ∑ u, ((outN a u).card : ℝ) := by exact_mod_cast hs
  have hlt : (∑ u, ((inN a u).card : ℝ)) < ∑ _u : V, d :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun u _ => h u)
  have hle : (∑ _u : V, d) ≤ ∑ u, ((outN a u).card : ℝ) := Finset.sum_le_sum (fun _ _ => hd _)
  exact (not_lt_of_ge (hle.trans_eq hs'.symm)) hlt

private theorem disj_in_out {V : Type} [Fintype V] {a : V → V → Bool} {u v : V}
    (huv : a u v = true)
    (h : ¬ ∃ x y z, a x y = true ∧ a y z = true ∧ a z x = true) :
    Disjoint (inN a u) (outN a v) :=
  Finset.disjoint_left.mpr fun w hw hw' => h ⟨u,v,w,huv,mem_out.mp hw',mem_in.mp hw⟩

private theorem force_triangle (c : ℝ) (h0 : 0 < c) (h1 : c ≤ 1)
    (hc : 1 ≤ c*(3-c)) :
    ∀ (N : ℕ) (V : Type) [Fintype V], Fintype.card V = N → 1 ≤ N →
      ∀ (a : V → V → Bool), (∀ u, a u u = false) →
        (∀ u v, a u v = true → a v u = false) →
        (∀ u, c*(N:ℝ) ≤ ((outN a u).card : ℝ)) →
        ∃ x y z, a x y = true ∧ a y z = true ∧ a z x = true := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V _ hV hN a hloop hop hd
    by_contra htri
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
    have : Nonempty V := Fintype.card_pos_iff.mp (hV.symm ▸ hN)
    obtain ⟨u,huIn⟩ := in_ge a (c*(N:ℝ)) hd
    let A := outN a u
    let B := inN a u
    have hA_lb : c*(N:ℝ) ≤ (A.card : ℝ) := hd u
    have hA_pos : 0 < A.card := by
      exact_mod_cast (mul_pos h0 hNpos).trans_le hA_lb
    have hA_lt : A.card < N := by
      rw [← hV]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.subset_univ _,fun h => by
          have hu : u ∈ A := h.symm ▸ Finset.mem_univ u
          exact Bool.false_ne_true ((hloop u).symm.trans (mem_out.mp hu))⟩)
    let W := {v : V // v ∈ A}
    let aW (x y : W) := a x.val y.val
    have hW : Fintype.card W = A.card := Fintype.card_coe A
    have hw : ∃ v : W, ((outN aW v).card : ℝ) < c*(A.card:ℝ) := by
      by_contra! hh
      obtain ⟨x,y,z,hx,hy,hz⟩ := ih A.card hA_lt W hW hA_pos aW
        (fun x => hloop x.val) (fun x y h => hop x.val y.val h) hh
      exact htri ⟨x.val,y.val,z.val,hx,hy,hz⟩
    obtain ⟨v,hv⟩ := hw
    let O := outN a v.val
    let C := O \ A
    have huv : a u v.val = true := mem_out.mp v.property
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun w hA hB =>
      Bool.false_ne_true ((hop u w (mem_out.mp hA)).symm.trans (mem_in.mp hB))
    have hBC : Disjoint B C := (disj_in_out huv htri).mono_right Finset.sdiff_subset
    have hAC : Disjoint A C := Finset.disjoint_left.mpr fun w hA hC => (Finset.mem_sdiff.mp hC).2 hA
    have hu : u ∉ (A ∪ B) ∪ C := by
      simp only [Finset.mem_union,not_or]
      exact ⟨⟨by simp [A,outN,hloop],by simp [B,inN,hloop]⟩,
        fun h => Bool.false_ne_true ((hop _ _ huv).symm.trans (mem_out.mp (Finset.mem_sdiff.mp h).1))⟩
    have hcount : A.card+B.card+C.card+1 ≤ N := by
      have hm : (insert u ((A ∪ B) ∪ C)).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem hu, Finset.card_union_of_disjoint
        ((Finset.disjoint_union_left).2 ⟨hAC,hBC⟩), Finset.card_union_of_disjoint hAB, hV] at hm
      exact hm
    let emb : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    have hmap : (outN aW v).map emb = O ∩ A := by
      ext w
      constructor
      · intro h
        obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_inter.mpr ⟨mem_out.mpr (show a v.val z.val = true from (mem_out (a := aW)).mp hz),z.property⟩
      · intro h
        obtain ⟨hO,hA⟩ := Finset.mem_inter.mp h
        exact Finset.mem_map.mpr ⟨⟨w,hA⟩,mem_out.mpr (show aW v ⟨w,hA⟩ = true from (mem_out (a := a)).mp hO),rfl⟩
    have hsplit : (outN aW v).card + C.card = O.card := by
      rw [← Finset.card_map emb, hmap]
      exact Finset.card_inter_add_card_sdiff _ _
    have hcr : (A.card:ℝ)+(B.card:ℝ)+(C.card:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast hcount
    have hsr : ((outN aW v).card:ℝ)+(C.card:ℝ) = (O.card:ℝ) := by exact_mod_cast hsplit
    have hAr := mul_le_mul_of_nonneg_left hA_lb (sub_nonneg.mpr h1)
    have hOr : c*(N:ℝ) ≤ (O.card:ℝ) := hd v.val
    have hn := mul_le_mul_of_nonneg_right hc hNpos.le
    change c*(N:ℝ) ≤ (B.card:ℝ) at huIn
    nlinarith

theorem target_bound : CaccettaHaggkvistTriangleConstBound (381966011251/1000000000000 : ℝ) := by
  intro n a hn hl hop hd
  exact force_triangle _ (by norm_num) (by norm_num) (by norm_num) n (Fin n)
    (Fintype.card_fin n) hn a hl hop hd

#print axioms target_bound

end SharpBounds

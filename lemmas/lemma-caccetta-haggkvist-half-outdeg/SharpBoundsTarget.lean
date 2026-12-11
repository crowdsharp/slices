/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_caccetta_haggkvist_half_outdeg/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Caccetta–Häggkvist Base Theorem: Oriented Graphs With 2 δ⁺ ≥ n − 1 Have a Directed Triangle (`lemma-caccetta-haggkvist-half-outdeg`): Exact tournament-threshold base of Caccetta–Häggkvist: in any loop-free, 2-cycle-free digraph on n >= 3 vertices where every vertex has 2 * outdeg(u) >= n - 1, double-counting in-degrees against disjoint N^-(u) and N^+(v) forces a directed 3-cycle. -/
def lemma_caccetta_haggkvist_half_outdeg_spec : Prop :=
  ∀ (n : ℕ) (arc : Fin n → Fin n → Bool),
    3 ≤ n →
    (∀ u : Fin n, arc u u = false) →
    (∀ u v : Fin n, arc u v = true → arc v u = false) →
    (∀ u : Fin n, n - 1 ≤ 2 * (Finset.univ.filter (fun v : Fin n => arc u v = true)).card) →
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

theorem target_lemma : lemma_caccetta_haggkvist_half_outdeg_spec := by
  intro n a hn hl hop hd
  by_contra htri
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hd' (u : Fin n) : ((n : ℝ)-1)/2 ≤ ((outN a u).card : ℝ) := by
    have h : n ≤ 2*(outN a u).card+1 := by
      have hu := hd u
      change n-1 ≤ 2*(outN a u).card at hu
      omega
    have hr : (n:ℝ) ≤ 2*((outN a u).card:ℝ)+1 := by exact_mod_cast h
    linarith
  obtain ⟨u,hu⟩ := in_ge a _ hd'
  have hupos : 0 < (outN a u).card := by
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    exact_mod_cast (show 0 < ((outN a u).card : ℝ) by linarith [hd' u])
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hupos
  have hv' := mem_out.mp hv
  have huv : u ≠ v := fun h => by subst v; simp [hl] at hv'
  let S := inN a u ∪ outN a v
  have hn₁ : u ∉ S := by simp [S,inN,outN,hl,hop _ _ hv']
  have hn₂ : v ∉ S := by simp [S,inN,outN,hl,hop _ _ hv']
  have hc : (insert u (insert v S)).card ≤ n := by
    simpa using (Finset.card_le_univ (insert u (insert v S)))
  rw [Finset.card_insert_of_notMem (by simp [huv,hn₁]), Finset.card_insert_of_notMem hn₂]
    at hc
  dsimp [S] at hc
  rw [Finset.card_union_of_disjoint (disj_in_out hv' htri)] at hc
  have hcr : ((inN a u).card:ℝ)+((outN a v).card:ℝ)+1+1 ≤ n := by exact_mod_cast hc
  linarith [hd' v]

#print axioms target_lemma

end CrowdSharp.Lemmas

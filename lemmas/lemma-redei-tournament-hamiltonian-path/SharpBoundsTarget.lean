/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_redei_tournament_hamiltonian_path/ -/

import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Rédei's Theorem (α(T) = 1 Case of Gallai–Milgram): Every Finite Tournament Has a Directed Hamiltonian Path (`lemma-redei-tournament-hamiltonian-path`): Inserts each new vertex v_{n} into an existing directed Hamiltonian path (p₀ → ⋯ → p_{n−1}) of a tournament at the earliest index where v_n beats p_i (or at the end if all p_i beat v_n). -/
def lemma_redei_tournament_hamiltonian_path_spec : Prop :=
  ∀ (n : ℕ) (arc : Fin (n + 1) → Fin (n + 1) → Bool),
    (∀ u v : Fin (n + 1), u ≠ v → arc u v = true ∨ arc v u = true) →
    ∃ p : Equiv.Perm (Fin (n + 1)),
      ∀ j : Fin n, arc (p j.castSucc) (p j.succ) = true

private theorem insert_path {α : Type} (arc : α → α → Bool)
    (hT : ∀ a b, a≠b → arc a b=true ∨ arc b a=true) (a : α) (l : List α)
    (ha : a∉l) (hl : l.IsChain (fun u v => arc u v=true)) :
    ∃ q : List α, q.Perm (a::l) ∧ q.IsChain (fun u v => arc u v=true) ∧
      (q.head?=some a ∨ q.head?=l.head?) := by
  induction l with
  | nil => exact ⟨[a],List.Perm.refl _,by simp,Or.inl rfl⟩
  | cons b l ih =>
    have hne : a≠b := fun h => ha (by simp [h])
    by_cases h : arc a b=true
    · refine ⟨a::b::l,List.Perm.refl _,hl.cons ?_,Or.inl rfl⟩
      intro z hz
      have hz' : b=z := by simpa using hz
      simpa only [← hz'] using h
    · have hba := (hT a b hne).resolve_left h
      have hal : a∉l := fun hh => ha (List.mem_cons_of_mem _ hh)
      obtain ⟨q,hq,hqc,hhead⟩ := ih hal hl.tail
      refine ⟨b::q,(List.Perm.cons b hq).trans (List.Perm.swap a b l),hqc.cons ?_,Or.inr rfl⟩
      intro z hz
      rcases hhead with h'|h'
      · rw [h'] at hz
        have hz' : a=z := by simpa using hz
        simpa only [← hz'] using hba
      · rw [h'] at hz
        exact hl.rel_head? hz

private theorem reorder_path {α : Type} (arc : α → α → Bool)
    (hT : ∀ a b, a≠b → arc a b=true ∨ arc b a=true) (l : List α) (hl : l.Nodup) :
    ∃ q : List α, q.Perm l ∧ q.IsChain (fun u v => arc u v=true) := by
  induction l with
  | nil => exact ⟨[],List.Perm.refl _,by simp⟩
  | cons a l ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hl
    obtain ⟨q,hq,hc⟩ := ih hnd
    have ha' : a∉q := fun h => ha (hq.mem_iff.mp h)
    obtain ⟨r,hr,hrc,_⟩ := insert_path arc hT a q ha' hc
    exact ⟨r,hr.trans (List.Perm.cons a hq),hrc⟩

private theorem redei (n : ℕ) (arc : Fin (n+1) → Fin (n+1) → Bool)
    (hT : ∀ u v, u≠v → arc u v=true ∨ arc v u=true) :
    ∃ p : Equiv.Perm (Fin (n+1)), ∀ j : Fin n, arc (p j.castSucc) (p j.succ)=true := by
  obtain ⟨q,hq,hc⟩ := reorder_path arc hT (List.finRange (n+1)) (List.nodup_finRange _)
  have hlen : q.length=n+1 := hq.length_eq.trans List.length_finRange
  have hnd := hq.nodup_iff.mpr (List.nodup_finRange _)
  let p (i : Fin (n+1)) := q.get (Fin.cast hlen.symm i)
  have hi : Function.Injective p := by
    intro i j he
    have he' : q.get (Fin.cast hlen.symm i)=q.get (Fin.cast hlen.symm j) := he
    exact Fin.ext (congrArg (fun v : Fin q.length => v.val) (hnd.injective_get he'))
  have hs : Function.Surjective p := by
    intro y
    have hy : y∈q := hq.mem_iff.mpr (List.mem_finRange y)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hy
    refine ⟨Fin.cast hlen i,?_⟩
    simpa [p] using hi
  let e := Equiv.ofBijective p ⟨hi,hs⟩
  refine ⟨e,?_⟩
  intro j
  have hj : j.val+1 < q.length := by rw [hlen]; have := j.isLt; omega
  exact (List.isChain_iff_getElem.mp hc) j.val hj

theorem target_lemma : lemma_redei_tournament_hamiltonian_path_spec := redei

#print axioms target_lemma

end CrowdSharp.Lemmas

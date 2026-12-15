/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KotzigPkExcludedLengthPrefixBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KotzigPkExcludedLengthPrefixBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ko/kotzig-pk-excluded-length-prefix/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Kotzig Excluded P_k-Graph Path-Length Prefix (∀ 3 ≤ k ≤ C, No P_k-Graph on n ≤ 5 Exists / Verified Prefix) (`kotzig-pk-excluded-length-prefix`):
    Largest consecutive path length C >= 3 for which P_k-graphs are proven impossible. -/
def KotzigPkExcludedLengthPrefixBound (C : ℝ) : Prop :=
  2 ≤ C ∧
  ∀ (k n : ℕ) (adj : Fin n → Fin n → Bool),
    3 ≤ k → (k : ℝ) ≤ C → 2 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    ¬ (∀ u v : Fin n, u ≠ v →
        ((Finset.univ.filter (fun p : Fin (k + 1) → Fin n =>
          p 0 = u ∧ p (Fin.last k) = v ∧ Function.Injective p ∧
          ∀ t : Fin k, adj (p t.castSucc) (p t.succ) = true)).card) = 1)



private def Path3 {V : Type*} (adj : V → V → Bool) (u v : V) (p : Fin 4 → V) : Prop :=
  p 0 = u ∧ p 3 = v ∧ Function.Injective p ∧
    ∀ t : Fin 3, adj (p t.castSucc) (p t.succ) = true

private theorem vec4_injective {V : Type*} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a,b,c,d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

private theorem path_by_vertices {V : Type*} {adj : V → V → Bool} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : adj a b = true) (ebc : adj b c = true) (ecd : adj c d = true) :
    Path3 adj a d ![a,b,c,d] := by
  refine ⟨rfl, rfl, vec4_injective hab hac had hbc hbd hcd, ?_⟩
  intro t
  fin_cases t
  · exact eab
  · exact ebc
  · exact ecd

private theorem no_unique_three (n : ℕ) (adj : Fin n → Fin n → Bool)
    (hn : 2 ≤ n) (hsym : ∀ u v, adj u v = adj v u)
    (hh : ∀ u v : Fin n, u ≠ v →
        ((Finset.univ.filter (fun p : Fin (3 + 1) → Fin n =>
          p 0 = u ∧ p (Fin.last 3) = v ∧ Function.Injective p ∧
          ∀ t : Fin 3, adj (p t.castSucc) (p t.succ) = true)).card) = 1) :
    False := by
  classical
  have hone (u v : Fin n) (huv : u ≠ v) :
      ∃ p, Path3 adj u v p ∧ ∀ q, Path3 adj u v q → q = p := by
    let s := Finset.univ.filter (Path3 adj u v)
    have hcard : s.card = 1 := by
      have hsame : s = (Finset.univ.filter (fun p : Fin (3 + 1) → Fin n =>
          p 0 = u ∧ p (Fin.last 3) = v ∧ Function.Injective p ∧
          ∀ t : Fin 3, adj (p t.castSucc) (p t.succ) = true)) := by
        ext q
        simp [s, Path3, show (Fin.last 3 : Fin 4) = 3 by rfl]
      rw [hsame]
      exact hh u v huv
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hhmem (q : Fin 4 → Fin n) : q ∈ s ↔ Path3 adj u v q := by simp [s]
    exact ⟨p, (hhmem p).mp (hp ▸ Finset.mem_singleton_self p),
      fun q hq => Finset.mem_singleton.mp (hp ▸ (hhmem q).mpr hq)⟩
  have unique (u v : Fin n) (huv : u ≠ v) {p q : Fin 4 → Fin n}
      (hp : Path3 adj u v p) (hq : Path3 adj u v q) : p = q := by
    obtain ⟨r, _, h⟩ := hone u v huv
    exact (h p hp).trans (h q hq).symm
  have rev {u v} (h : adj u v = true) : adj v u = true := (hsym v u).trans h
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega
  obtain ⟨r, hr, _⟩ := hone u v huv
  let a := r 0
  let d := r 1
  have ead : adj a d = true := hr.2.2.2 0
  have had : a ≠ d := fun h => (by decide : (0 : Fin 4) ≠ 1) (hr.2.2.1 h)
  obtain ⟨p, ⟨hpa, hpd, hp, he⟩, _⟩ := hone a d had
  let b := p 1
  let c := p 2
  have hab : a ≠ b := fun h => (by decide : (0 : Fin 4) ≠ 1) (hp (hpa.trans h))
  have hac : a ≠ c := fun h => (by decide : (0 : Fin 4) ≠ 2) (hp (hpa.trans h))
  have hbc : b ≠ c := fun h => (by decide : (1 : Fin 4) ≠ 2) (hp h)
  have hbd : b ≠ d := fun h => (by decide : (1 : Fin 4) ≠ 3) (hp (h.trans hpd.symm))
  have hcd : c ≠ d := fun h => (by decide : (2 : Fin 4) ≠ 3) (hp (h.trans hpd.symm))
  have eab : adj a b = true := hpa ▸ he 0
  have ebc : adj b c = true := he 1
  have ecd : adj c d = true := hpd ▸ he 2
  obtain ⟨s, ⟨hsa, hsc, hs, hse⟩, _⟩ := hone a c hac
  let x := s 1
  let y := s 2
  have hax : a ≠ x := fun h => (by decide : (0 : Fin 4) ≠ 1) (hs (hsa.trans h))
  have hxc : x ≠ c := fun h => (by decide : (1 : Fin 4) ≠ 3) (hs (h.trans hsc.symm))
  have hay : a ≠ y := fun h => (by decide : (0 : Fin 4) ≠ 2) (hs (hsa.trans h))
  have hyc : y ≠ c := fun h => (by decide : (2 : Fin 4) ≠ 3) (hs (h.trans hsc.symm))
  have hxy : x ≠ y := fun h => (by decide : (1 : Fin 4) ≠ 2) (hs h)
  have eax : adj a x = true := hsa ▸ hse 0
  have exy : adj x y = true := hse 1
  have eyc : adj y c = true := hsc ▸ hse 2
  have hx : x = b ∨ x = d := by
    by_contra! h
    have e := unique x c hxc
      (path_by_vertices hax.symm h.1 hxc hab hac hbc (rev eax) eab ebc)
      (path_by_vertices hax.symm h.2 hxc had hac hcd.symm (rev eax) ead (rev ecd))
    exact hbd (congrFun e 2)
  have hy : y = b ∨ y = d := by
    by_contra! h
    have e := unique y a hay.symm
      (path_by_vertices hyc h.1 hay.symm hbc.symm hac.symm hab.symm eyc (rev ebc) (rev eab))
      (path_by_vertices hyc h.2 hay.symm hcd hac.symm had.symm eyc ecd (rev ead))
    exact hbd (congrFun e 2)
  have ebd : adj b d = true := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hxy (hx.trans hy.symm)).elim
    · simpa only [hx,hy] using exy
    · simpa only [hx,hy] using rev exy
    · exact (hxy (hx.trans hy.symm)).elim
  have e := unique a c hac
    (path_by_vertices hab had hac hbd hbc hcd.symm eab ebd (rev ecd))
    (path_by_vertices had hab hac hbd.symm hcd.symm hbc ead (rev ebd) ebc)
  exact hbd (congrFun e 1)

theorem target_bound : KotzigPkExcludedLengthPrefixBound (3 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro k n adj hk hkn hn _ hsym h
  have hk' : k ≤ 3 := by exact_mod_cast hkn
  obtain rfl : k = 3 := by omega
  exact no_unique_three n adj hn hsym h

end SharpBounds

#print axioms SharpBounds.target_bound

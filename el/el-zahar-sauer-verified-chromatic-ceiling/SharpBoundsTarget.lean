/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ElZaharSauerVerifiedChromaticThreshold (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ElZaharSauerVerifiedChromaticThreshold (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/el/el-zahar-sauer-verified-chromatic-ceiling/ (exclude .lake/) -/

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Maximum Universal Hedetniemi Equality Threshold (∀ χ(G), χ(H) ≥ C ⟹ χ(G × H) ≥ C, Sharp C ≤ 4) (`el-zahar-sauer-verified-chromatic-ceiling`):
    Integer threshold C ∈ [3, 4] such that for every 1 ≤ k < C, non-k-colorability of G and H forces non-k-colorability of G × H. -/
def ElZaharSauerVerifiedChromaticThreshold (C : ℝ) : Prop :=
  1 ≤ C ∧ C ≤ 4 ∧
  ∀ (n m k : ℕ), 1 ≤ k → (k : ℝ) < C →
    ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      (¬ ∃ cG : Fin n → Fin k, ∀ u v, G.Adj u v → cG u ≠ cG v) →
      (¬ ∃ cH : Fin m → Fin k, ∀ u v, H.Adj u v → cH u ≠ cH v) →
      (¬ ∃ cP : Fin n × Fin m → Fin k,
        ∀ p q : Fin n × Fin m, G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 → cP p ≠ cP q)

private def pairGraph {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem repeatedLoop {V : Type} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) (k : ℕ) : ∃ w' : G.Walk u u, w'.length = k*w.length := by
  induction k with
  | zero => exact ⟨.nil,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨z.append w,by rw [SimpleGraph.Walk.length_append,hz,Nat.succ_mul]⟩

private theorem pairedWalk {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {u v : V} (w : G.Walk u v) {x y : W} (z : H.Walk x y) (he : w.length=z.length) :
    ∃ t : (pairGraph G H).Walk (u,x) (v,y), t.length=w.length := by
  induction w generalizing x y with
  | nil =>
    cases z with
    | nil => exact ⟨.nil,rfl⟩
    | cons h z => simp at he
  | @cons u u' v h w ih =>
    cases z with
    | nil => simp at he
    | @cons x x' y h' z =>
      have hz : w.length=z.length := by simpa using he
      obtain ⟨t,ht⟩ := ih z hz
      refine ⟨.cons ⟨h,h'⟩ t,?_⟩
      change t.length+1=w.length+1
      rw [ht]

private theorem oddClosedWalk {V : Type} {G : SimpleGraph V}
    (h : ¬G.IsBipartite) : ∃ (u : V) (w : G.Walk u u), Odd w.length := by
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length] at h
  push Not at h
  obtain ⟨u,w,hw⟩ := h
  exact ⟨u,w,hw⟩

private theorem pair_not_bipartite {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (hg : ¬G.IsBipartite) (hh : ¬H.IsBipartite) : ¬(pairGraph G H).IsBipartite := by
  intro hc
  obtain ⟨u,w,hw⟩ := oddClosedWalk hg
  obtain ⟨v,z,hz⟩ := oddClosedWalk hh
  obtain ⟨w',hw'⟩ := repeatedLoop w z.length
  obtain ⟨z',hz'⟩ := repeatedLoop z w.length
  obtain ⟨t,ht⟩ := pairedWalk w' z' (by rw [hw',hz',Nat.mul_comm])
  have hEven := SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hc _ t
  rw [ht,hw'] at hEven
  exact (Nat.not_odd_iff_even.mpr hEven) (hz.mul hw)

private theorem pair_two {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : ¬ ∃ c : V → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v)
    (hH : ¬ ∃ c : W → Fin 2, ∀ u v, H.Adj u v → c u ≠ c v)
    (c : V × W → Fin 2)
    (hC : ∀ p q : V × W, G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 → c p ≠ c q) : False := by
  apply pair_not_bipartite (G:=G) (H:=H)
  · intro ⟨f⟩
    exact hG ⟨f,fun u v huv => f.valid huv⟩
  · intro ⟨f⟩
    exact hH ⟨f,fun u v huv => f.valid huv⟩
  · exact ⟨SimpleGraph.Coloring.mk c (fun h => hC _ _ h)⟩

theorem target_bound : ElZaharSauerVerifiedChromaticThreshold 3 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro n m k hk hk' G H hG hH hp
  obtain ⟨c,hc⟩ := hp
  have hkn : k < 3 := by exact_mod_cast hk'
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · have edgeG : ∃ u v, G.Adj u v := by
      by_contra! h
      exact hG ⟨fun _ => 0,fun u v huv => (h u v huv).elim⟩
    have edgeH : ∃ u v, H.Adj u v := by
      by_contra! h
      exact hH ⟨fun _ => 0,fun u v huv => (h u v huv).elim⟩
    obtain ⟨u,v,huv⟩ := edgeG
    obtain ⟨x,y,hxy⟩ := edgeH
    exact hc (u,x) (v,y) ⟨huv,hxy⟩ (Subsingleton.elim _ _)
  · exact pair_two G H hG hH c hc

#print axioms target_bound

end SharpBounds

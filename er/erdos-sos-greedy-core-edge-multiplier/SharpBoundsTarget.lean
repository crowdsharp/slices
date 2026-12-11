/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ErdosSosGreedyCoreEdgeMultiplierBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ErdosSosGreedyCoreEdgeMultiplierBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/erdos-sos-greedy-core-edge-multiplier/ (exclude .lake/) -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Universal Tree-Containment Edge-Density Multiplier (|E(G)| > C · (k − 2)n ⇒ Every Tree T_k ⊆ G) (`erdos-sos-greedy-core-edge-multiplier`):
    Universal all-(n, k) edge multiplier C in |E(G)| > C*(k-2)*n guaranteeing containment of every k-vertex tree. -/
def ErdosSosGreedyCoreEdgeMultiplierBound (C : ℝ) : Prop :=
  1 / 2 ≤ C ∧
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin k)),
    2 ≤ k →
    T.Connected → T.edgeFinset.card + 1 = k →
    C * (((k - 2) * n : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) →
    ∃ f : Fin k → Fin n,
      Function.Injective f ∧ ∀ u v : Fin k, T.Adj u v → G.Adj (f u) (f v)

open SimpleGraph

private theorem embed_from_degrees (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : Nonempty V) (m : ℕ) :
    ∀ (W : Type) [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
      Fintype.card W = m → T.IsTree → (∀ v, m-1 ≤ G.degree v) →
      ∃ f : W → V, Function.Injective f ∧ ∀ a b, T.Adj a b → G.Adj (f a) (f b) := by
  induction m with
  | zero =>
    intro W _ T _ hm ht _
    have := Fintype.card_pos_iff.2 ht.connected.nonempty
    omega
  | succ m ih =>
    intro W _ T _ hm ht hg
    by_cases h0 : m = 0
    · have hc : Fintype.card W ≤ 1 := by omega
      have hss : Subsingleton W := ⟨Fintype.card_le_one_iff.1 hc⟩
      obtain ⟨v⟩ := hV
      exact ⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _, fun a b hab =>
        (T.ne_of_adj hab (Subsingleton.elim a b)).elim⟩
    have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨l,hl⟩ := ht.exists_vert_degree_one_of_nontrivial
    obtain ⟨a,ha,hu⟩ := (degree_eq_one_iff_existsUnique_adj (G := T) (v := l)).1 hl
    let U : Set W := {l}ᶜ
    let R := T.induce U
    have hU : Fintype.card U = m := by
      change Fintype.card ↥(({l} : Set W)ᶜ) = m
      rw [Fintype.card_compl_set, @Fintype.card_unique ({l} : Set W), hm]
      omega
    have hr : R.IsTree :=
      ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hl, ht.isAcyclic.induce U⟩
    have ha' : a ∈ U := T.ne_of_adj ha.symm
    let A : U := ⟨a, ha'⟩
    obtain ⟨f,hf,he⟩ := ih U R hU hr (fun v => (Nat.sub_le m 1).trans (by simpa using hg v))
    let F : Finset V := Finset.univ.image f
    have hcard : F.card = m := by simp [F, Finset.card_image_of_injective _ hf, hU]
    have hmF : f A ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hd : (F.erase (f A)).card < (G.neighborFinset (f A)).card := by
      rw [Finset.card_erase_of_mem hmF, hcard, G.card_neighborFinset_eq_degree]
      have hh := hg (f A)
      omega
    obtain ⟨y,hy,hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card hd
    have hyAdj := (G.mem_neighborFinset (f A) y).1 hy
    have hyF : y ∉ F := by
      intro h
      exact hy' (Finset.mem_erase.2 ⟨G.ne_of_adj hyAdj.symm, h⟩)
    let g (w : W) : V := if h : w = l then y else f ⟨w,h⟩
    refine ⟨g, ?_, ?_⟩
    · intro x z h
      by_cases hx : x = l
      · by_cases hz : z = l
        · exact hx.trans hz.symm
        · have hh : y = f ⟨z,hz⟩ := by simpa [g,hx,hz] using h
          exact (hyF (hh ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨z,hz⟩ : U)))).elim
      · by_cases hz : z = l
        · have hh : y = f ⟨x,hx⟩ := by simpa [g,hx,hz] using h.symm
          exact (hyF (hh ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨x,hx⟩ : U)))).elim
        · exact congrArg Subtype.val (hf (by simpa [g,hx,hz] using h))
    · intro x z hxz
      by_cases hx : x = l
      · subst x
        obtain rfl := hu z hxz
        have hne : z ≠ l := ha'
        simpa [g,hne,A] using hyAdj.symm
      · by_cases hz : z = l
        · subst z
          obtain rfl := hu x hxz.symm
          simpa [g,hx,A] using hyAdj
        · simpa [g,hx,hz] using he ⟨x,hx⟩ ⟨z,hz⟩ hxz

private theorem dense_contains_tree (W : Type) [Fintype W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (ht : T.IsTree) (k : ℕ) (hk : Fintype.card W = k)
    (m : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = m → (k-2)*m < G.edgeFinset.card →
      ∃ f : W → V, Function.Injective f ∧ ∀ a b, T.Adj a b → G.Adj (f a) (f b) := by
  induction m with
  | zero =>
    intro V _ G _ hm hd
    have hE : IsEmpty V := Fintype.card_eq_zero_iff.1 hm
    have hG : G = ⊥ := by ext a b; exact isEmptyElim a
    simp [hG] at hd
  | succ m ih =>
    intro V _ G _ hm hd
    by_cases h : ∃ v, G.degree v ≤ k-2
    · obtain ⟨v,hv⟩ := h
      let U : Set V := {v}ᶜ
      let R := G.induce U
      have hU : Fintype.card U = m := by
        change Fintype.card ↥(({v} : Set V)ᶜ) = m
        rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V), hm]
        omega
      have he : R.edgeFinset.card = G.edgeFinset.card - G.degree v := by
        dsimp [R, U]
        rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
      have hD : (k-2)*m < R.edgeFinset.card := by
        rw [Nat.mul_succ] at hd
        omega
      obtain ⟨f,hf,hp⟩ := ih U R hU hD
      exact ⟨Subtype.val ∘ f, Subtype.val_injective.comp hf, hp⟩
    · have hV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      exact embed_from_degrees V G hV k W T hk ht (fun v => by
        have hv : ¬ G.degree v ≤ k-2 := fun hv => h ⟨v,hv⟩
        omega)

theorem target_bound : ErdosSosGreedyCoreEdgeMultiplierBound 1 := by
  refine ⟨by norm_num, ?_⟩
  intro n k G T _ hc he hd
  have ht : T.IsTree := isTree_iff_connected_and_card.2
    ⟨hc, by simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using he⟩
  rw [one_mul] at hd
  have hd' : (k-2)*n < G.edgeFinset.card := by exact_mod_cast hd
  exact dense_contains_tree (Fin k) T ht k (by simp) n (Fin n) G (by simp) hd'

theorem coefficient_floor {C : ℝ} (h : ErdosSosGreedyCoreEdgeMultiplierBound C) :
    (1/2 : ℝ) ≤ C := by
  by_contra! hc
  let G : SimpleGraph (Fin 2) := ⊤
  let T := SimpleGraph.starGraph (0 : Fin 3)
  have hg : G.edgeFinset.card = 1 := by decide +kernel
  have ht : T.edgeFinset.card + 1 = 3 := by decide +kernel
  have hd : C * (((3-2)*2 : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) := by
    rw [hg]
    norm_num
    linarith
  obtain ⟨f,hi,_⟩ := h.2 2 3 G T (by decide) (SimpleGraph.connected_starGraph _)
    (by simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using ht)
    (by simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using hd)
  exact Fintype.not_injective_of_card_lt f (by simp) hi

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_hedetniemi_bipartite_tensor_product/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Hedetniemi k = 2 Non-Bipartite Tensor Product Theorem (χ(G) ≥ 3 & χ(H) ≥ 3 ⟹ χ(G × H) ≥ 3) (`lemma-hedetniemi-bipartite-tensor-product`): Proves the k = 2 case of Hedetniemi / El-Zahar–Sauer in pure combinatorics: non-2-colorable graphs G and H contain odd closed walks of lengths L₁ and L₂; repeating them L₂ and L₁ times respectively produces an odd closed walk of length L₁ · L₂ in G × H, preventing any 2-coloring of G × H. -/
def lemma_hedetniemi_bipartite_tensor_product_spec : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    (¬ ∃ cG : Fin n → Fin 2, ∀ u v, G.Adj u v → cG u ≠ cG v) →
    (¬ ∃ cH : Fin m → Fin 2, ∀ u v, H.Adj u v → cH u ≠ cH v) →
    (¬ ∃ cP : Fin n × Fin m → Fin 2,
      ∀ p q : Fin n × Fin m, G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 → cP p ≠ cP q)

private theorem odd_closed_walk_of_not_two_colorable {V : Type*} (G : SimpleGraph V)
    (h : ¬ ∃ c : V → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v) :
    ∃ u : V, ∃ p : G.Walk u u, p.length % 2 = 1 := by
  classical
  by_contra hodd
  apply h
  let root (v : V) : V := (G.connectedComponentMk v).out
  let path (v : V) : G.Walk (root v) v :=
    (SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).out_eq).some
  refine ⟨fun v => ⟨(path v).length % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  intro u v huv heq
  have hroot : root u = root v := congrArg (fun C : G.ConnectedComponent => C.out)
    (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv)
  let loop : G.Walk (root u) (root u) :=
    ((path u).concat huv).append ((path v).reverse.copy rfl hroot.symm)
  have hlen : loop.length = (path u).length + 1 + (path v).length := by
    simp only [loop, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse]
  have hparity := congrArg Fin.val heq
  change (path u).length % 2 = (path v).length % 2 at hparity
  apply hodd
  exact ⟨root u, loop, by omega⟩

private def repeat_closed {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u) :
    ℕ → G.Walk u u
  | 0 => .nil
  | k + 1 => (repeat_closed p k).append p

private theorem length_repeat_closed {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (k : ℕ) : (repeat_closed p k).length = k * p.length := by
  induction k with
  | zero => simp only [repeat_closed, SimpleGraph.Walk.length_nil, Nat.zero_mul]
  | succ k ih => rw [repeat_closed, SimpleGraph.Walk.length_append, ih, Nat.succ_mul]

private theorem two_color_walk_parity {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (c : V × W → Fin 2)
    (hc : ∀ x y, G.Adj x.1 y.1 ∧ H.Adj x.2 y.2 → c x ≠ c y)
    {a b : V} (p : G.Walk a b) {s t : W} (q : H.Walk s t)
    (h : p.length = q.length) :
    ((c (a, s)).val + p.length) % 2 = (c (b, t)).val := by
  induction p generalizing s t with
  | nil =>
    cases q with
    | nil => exact Nat.mod_eq_of_lt (c _).isLt
    | cons hq q => simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons] at h; omega
  | @cons a d b had p ih =>
    cases q with
    | nil => simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons] at h; omega
    | @cons s e t hse q =>
      have hne : (c (a, s)).val ≠ (c (d, e)).val := fun hv => hc _ _ ⟨had, hse⟩ (Fin.ext hv)
      have hca := (c (a, s)).isLt
      have hcd := (c (d, e)).isLt
      simp only [SimpleGraph.Walk.length_cons] at h ⊢
      have htail := ih q (by omega)
      omega

private theorem tensor_not_two_colorable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : ¬ ∃ c : V → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v)
    (hH : ¬ ∃ c : W → Fin 2, ∀ u v, H.Adj u v → c u ≠ c v) :
    ¬ ∃ c : V × W → Fin 2, ∀ x y, G.Adj x.1 y.1 ∧ H.Adj x.2 y.2 → c x ≠ c y := by
  obtain ⟨a, p, hp⟩ := odd_closed_walk_of_not_two_colorable G hG
  obtain ⟨s, q, hq⟩ := odd_closed_walk_of_not_two_colorable H hH
  rintro ⟨c, hc⟩
  have hlen : (repeat_closed p q.length).length = (repeat_closed q p.length).length := by
    rw [length_repeat_closed, length_repeat_closed, Nat.mul_comm]
  have hparity := two_color_walk_parity c hc (repeat_closed p q.length)
    (repeat_closed q p.length) hlen
  rw [length_repeat_closed] at hparity
  have hodd : (q.length * p.length) % 2 = 1 := by
    rw [Nat.mul_mod, hp, hq]
  have hcval := (c (a, s)).isLt
  omega

theorem target_lemma : lemma_hedetniemi_bipartite_tensor_product_spec := by
  intro n m G H hG hH
  exact tensor_not_two_colorable G H hG hH

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

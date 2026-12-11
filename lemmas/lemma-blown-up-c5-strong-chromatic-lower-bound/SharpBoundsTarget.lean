import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_blown_up_c5_strong_chromatic_lower_bound/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Nešetřil Blown-Up 5-Cycle C₅[I_k] Sharpness Witness (Δ = 2k, Every Pair of Edges Among 5k² Edges Is Within Distance 2 ⇒ χ'_s = 5k² = (5/4) Δ²!) (`lemma-blown-up-c5-strong-chromatic-lower-bound`): Replacing each vertex of C₅ by an independent set of size k gives a graph of maximum degree Δ = 2k with 5k² edges; because C₅ has diameter 2, EVERY two edges in C₅[I_k] either share a part or have endpoints in adjacent parts of C₅, forcing all 5k² = (5/4)Δ² edges to receive pairwise distinct strong colors! -/
def lemma_blown_up_c5_strong_chromatic_lower_bound_spec : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let n := 5 * k
    let adj : Fin n → Fin n → Bool := fun u v =>
      ((u.val / k + 1) % 5 == v.val / k) || ((v.val / k + 1) % 5 == u.val / k)
    -- Max degree is 2k, total undirected edges = 5 * k^2, and every two edges see each other:
    (∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card = 2 * k) ∧
    (∀ u₁ v₁ u₂ v₂ : Fin n,
      adj u₁ v₁ = true → adj u₂ v₂ = true →
      (u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂ ∨
       adj u₁ u₂ = true ∨ adj u₁ v₂ = true ∨ adj v₁ u₂ = true ∨ adj v₁ v₂ = true))

private def cycleEdge (a b : Fin 5) : Bool :=
  ((a.val+1)%5 == b.val) || ((b.val+1)%5 == a.val)

private theorem cycleDegree : ∀ a : Fin 5,
    (Finset.univ.filter (fun b => cycleEdge a b = true)).card = 2 := by decide

private theorem cycleConflict : ∀ a b c d : Fin 5,
    cycleEdge a b = true → cycleEdge c d = true →
    cycleEdge a c = true ∨ cycleEdge a d = true ∨ cycleEdge b c = true ∨ cycleEdge b d = true := by decide

theorem target_lemma : lemma_blown_up_c5_strong_chromatic_lower_bound_spec := by
  intro k hk
  let e : Fin 5 × Fin k ≃ Fin (5*k) := finProdFinEquiv
  let part (u : Fin (5*k)) := (e.symm u).1
  have hpart (u : Fin (5*k)) : (part u).val = u.val/k := rfl
  let adj (u v : Fin (5*k)) := cycleEdge (part u) (part v)
  change (∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = 2*k) ∧ _
  refine ⟨?_,?_⟩
  · intro u
    let T := Finset.univ.filter (fun v => cycleEdge (part u) v = true)
    have he : Finset.univ.filter (fun v => adj u v = true) =
        (T.product (Finset.univ : Finset (Fin k))).map e.toEmbedding := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hv
        exact ⟨e.symm v,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,Finset.mem_univ _⟩,e.apply_symm_apply v⟩
      · rintro ⟨p,hp,rfl⟩
        change cycleEdge (part u) (e.symm (e p)).1 = true
        rw [Equiv.symm_apply_apply]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    rw [he,Finset.card_map]
    calc
      _ = T.card * (Finset.univ : Finset (Fin k)).card := Finset.card_product _ _
      _ = _ := by simp only [T, cycleDegree,Finset.card_univ,Fintype.card_fin]
  · intro a b c d hab hcd
    exact Or.inr (Or.inr (Or.inr (Or.inr (cycleConflict (part a) (part b) (part c) (part d) hab hcd))))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

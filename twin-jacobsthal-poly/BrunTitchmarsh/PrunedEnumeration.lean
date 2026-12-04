import BrunTitchmarsh.SquarefreeEnumeration
import Mathlib.Data.List.Sort

/-! Pruning a sorted prime traversal once its first prime exceeds the budget.
The reference traversal is a proof model; use this pruned version to evaluate. -/
namespace BrunTitchmarsh

def prunedProducts (W : ℕ) : List ℕ → List ℕ
  | [] => if 1 ≤ W then [1] else []
  | p :: ps => if W < p then (if 1 ≤ W then [1] else []) else
      prunedProducts W ps ++ (prunedProducts (W / p) ps).map (p * ·)

theorem squarefreeProducts_zero {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    (hnd : ps.Nodup) : squarefreeProducts 0 ps = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro n hn
  obtain ⟨hW, hsq, _⟩ := (mem_squarefreeProducts hps hnd 0 n).mp hn
  exact hsq.ne_zero (by omega)

theorem squarefreeProducts_above_budget {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    (hnd : ps.Nodup) {W : ℕ} (hlarge : ∀ p ∈ ps, W < p) :
    squarefreeProducts W ps = if 1 ≤ W then [1] else [] := by
  by_cases hW : 1 ≤ W
  · rw [if_pos hW]
    have hmem : ∀ n, n ∈ squarefreeProducts W ps ↔ n = 1 := by
      intro n
      rw [mem_squarefreeProducts hps hnd W n]
      constructor
      · rintro ⟨hnW, hsq, hf⟩
        apply squarefree_eq_one_of_no_primeFactors hsq
        intro p hp
        have hl := hlarge p (hf p hp)
        have hu := (Nat.le_of_mem_primeFactors hp).trans hnW
        omega
      · rintro rfl
        exact ⟨hW, squarefree_one, by simp⟩
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup (squarefreeProducts_nodup hps hnd W) (by simp)).mpr
    simpa using hmem
  · have hw0 : W = 0 := by omega
    simp [hw0, squarefreeProducts_zero hps hnd]

theorem prunedProducts_eq_squarefreeProducts {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime) (hsort : ps.Pairwise (· < ·)) (W : ℕ) :
    prunedProducts W ps = squarefreeProducts W ps := by
  induction ps generalizing W with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    by_cases hW : W < p
    · rw [prunedProducts, if_pos hW, squarefreeProducts_above_budget hps hsort.nodup]
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hW
      · exact hW.trans (hhead q hq)
    · simp only [prunedProducts, if_neg hW, squarefreeProducts,
        ih ht htail W, ih ht htail (W / p)]

theorem mem_prunedProducts {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    (hsort : ps.Pairwise (· < ·)) (W n : ℕ) :
    n ∈ prunedProducts W ps ↔ n ≤ W ∧ Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∈ ps := by
  rw [prunedProducts_eq_squarefreeProducts hps hsort]
  exact mem_squarefreeProducts hps hsort.nodup W n

theorem prunedProducts_nodup {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    (hsort : ps.Pairwise (· < ·)) (W : ℕ) : (prunedProducts W ps).Nodup := by
  rw [prunedProducts_eq_squarefreeProducts hps hsort]
  exact squarefreeProducts_nodup hps hsort.nodup W

end BrunTitchmarsh

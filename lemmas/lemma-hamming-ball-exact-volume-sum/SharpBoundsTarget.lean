import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Exact Boolean Hypercube Hamming-Ball Volume Identity (|{x ∈ {0,1}^d : wt(x) ≤ r}| = ∑_{j=0}^r C(d, j)) (`lemma-hamming-ball-exact-volume-sum`): Partitions the radius-r Hamming ball centered at 0^d by exact Hamming weight j ∈ {0..r} and identifies each weight-j layer with powersetCard j of Fin d. -/
def lemma_hamming_ball_exact_volume_sum_spec : Prop :=
  ∀ (d r : ℕ), r ≤ d →
    (Finset.univ.filter (fun x : Fin d → Bool =>
      (Finset.univ.filter (fun i : Fin d => x i = true)).card ≤ r)).card =
      ∑ j ∈ Finset.range (r + 1), Nat.choose d j

theorem target_lemma : lemma_hamming_ball_exact_volume_sum_spec := by
  classical
  intro d r _
  let supp (x : Fin d → Bool) := Finset.univ.filter fun i => x i = true
  let inv (A : Finset (Fin d)) (i : Fin d) := decide (i ∈ A)
  have right (A : Finset (Fin d)) : supp (inv A) = A := by ext i; simp [supp,inv]
  let e : (Fin d → Bool) ≃ Finset (Fin d) :=
    ⟨supp,inv,fun x => by funext i; simp [supp,inv],right⟩
  have layer (j : ℕ) : (Finset.univ.filter fun x => (supp x).card = j).card =
      d.choose j := by
    calc
      _ = ((Finset.univ : Finset (Fin d)).powersetCard j).card := by
        apply Finset.card_equiv e
        intro i
        simp [e]
      _ = _ := by simp
  have partition := Finset.sum_card_fiberwise_eq_card_filter Finset.univ
    (Finset.range (r+1)) (fun x => (supp x).card)
  simp only [Finset.mem_range,Nat.lt_succ_iff,layer] at partition
  exact partition.symm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

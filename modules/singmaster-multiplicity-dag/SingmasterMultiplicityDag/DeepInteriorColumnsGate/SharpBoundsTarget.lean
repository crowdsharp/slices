import SingmasterMultiplicityDag.Specs

open scoped Classical

namespace SingmasterMultiplicityDag.DeepInteriorColumnsGate


theorem deep_interior_singmaster_gate_ok : SingmasterMultiplicityDag.Specs.DeepInteriorColumnsGateSpec := by

  intro _row _col outer ⟨C,deep⟩
  refine ⟨C+6,?_⟩
  intro t ht
  let all (n : ℕ) := (Finset.Icc 1 (n-1)).filter (fun k => Nat.choose n k = t)
  let edge (n : ℕ) := (Finset.Icc 1 (n-1)).filter (fun k =>
    (k ≤ 3 ∨ n ≤ k+3) ∧ Nat.choose n k = t)
  let inside (n : ℕ) := (Finset.Icc 1 (n-1)).filter (fun k =>
    4 ≤ k ∧ k+4 ≤ n ∧ Nat.choose n k = t)
  have hEdge : (∑ n ∈ Finset.Icc 2 t, (edge n).card) ≤ 6 := outer t ht
  have hInside : (∑ n ∈ Finset.Icc 2 t, (inside n).card) ≤ C := deep t ht
  have splitRow (n : ℕ) : (all n).card = (edge n).card + (inside n).card := by
    have he : (all n).filter (fun k => k ≤ 3 ∨ n ≤ k+3) = edge n := by
      ext k
      simp only [all,edge,Finset.mem_filter]
      tauto
    have hi : (all n).filter (fun k => ¬ (k ≤ 3 ∨ n ≤ k+3)) = inside n := by
      ext k
      have hc : (¬ (k ≤ 3 ∨ n ≤ k+3)) ↔ 4 ≤ k ∧ k+4 ≤ n := by omega
      simp only [all,inside,Finset.mem_filter,hc]
      tauto
    rw [← he, ← hi]
    exact (Finset.card_filter_add_card_filter_not (s := all n) (fun k => k ≤ 3 ∨ n ≤ k+3)).symm
  change (∑ n ∈ Finset.Icc 2 t, (all n).card) ≤ _
  simp_rw [splitRow]
  rw [Finset.sum_add_distrib]
  omega


end SingmasterMultiplicityDag.DeepInteriorColumnsGate

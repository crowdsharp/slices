import TwinBrunSieve.RationalPrimeSums

namespace TwinBrunSieve
open scoped BigOperators

def primeBlock (N M : ℕ) : Finset ℕ := (Finset.Ioc N M).filter Nat.Prime

theorem mem_primeBlock {N M n : ℕ} :
    n ∈ primeBlock N M ↔ N < n ∧ n ≤ M ∧ n.Prime := by
  simp only [primeBlock,Finset.mem_filter,Finset.mem_Ioc]
  tauto

theorem primeFiltered_sum_split {α : Type*} [AddCommMonoid α] {N M : ℕ}
    (hNM : N ≤ M) (f : ℕ → α) :
    (∑ n ∈ (Finset.range (M+1)).filter Nat.Prime, f n) =
      (∑ n ∈ (Finset.range (N+1)).filter Nat.Prime, f n)+(∑ n ∈ primeBlock N M, f n) := by
  have he : (Finset.range (M+1)).filter Nat.Prime =
      ((Finset.range (N+1)).filter Nat.Prime) ∪ primeBlock N M := by
    ext n
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_range,mem_primeBlock]
    constructor
    · rintro ⟨hn,hp⟩
      by_cases h : n ≤ N
      · exact Or.inl ⟨by omega,hp⟩
      · exact Or.inr ⟨by omega,by omega,hp⟩
    · rintro (⟨hn,hp⟩ | ⟨hn,hm,hp⟩) <;> exact ⟨by omega,hp⟩
  have hd : Disjoint ((Finset.range (N+1)).filter Nat.Prime) (primeBlock N M) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have h' := (mem_primeBlock.mp hm).1
    omega
  rw [he,Finset.sum_union hd]

theorem manuscriptS2Partial_add_block {N M : ℕ} (hNM : N ≤ M) :
    manuscriptS2Partial M=manuscriptS2Partial N+
      ∑ n ∈ primeBlock N M, largePrimeCurvatureTerm n := by
  simp only [manuscriptS2Partial,primeCutoff_sum_eq_filter]
  rw [primeFiltered_sum_split hNM]
  ring

end TwinBrunSieve

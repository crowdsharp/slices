import TwinBrunSieve.H6ProductBounds
import TwinBrunSieve.H6PrimeBlocks

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 1000000

noncomputable def h6PrimeTail (N : ℕ) : ℝ :=
  ∑' p : {p : Nat.Primes // p ∉ primeCutoff N}, h6LocalExcess p.val

theorem h6PrimeTail_add_block {N M : ℕ} (hNM : N ≤ M) :
    h6PrimeTail N = (∑ p ∈ primeBlock N M, h6LocalExcess p)+h6PrimeTail M := by
  have hn := h6PrimeExcess_summable.sum_add_tsum_subtype_compl (primeCutoff N)
  have hm := h6PrimeExcess_summable.sum_add_tsum_subtype_compl (primeCutoff M)
  have he : (∑ p ∈ primeCutoff M, h6LocalExcess p) =
      (∑ p ∈ primeCutoff N, h6LocalExcess p)+(∑ p ∈ primeBlock N M, h6LocalExcess p) := by
    rw [primeCutoff_sum_eq_filter,primeCutoff_sum_eq_filter,primeFiltered_sum_split hNM]
  rw [he] at hm
  unfold h6PrimeTail
  linarith

theorem kernelAbsoluteMass_two_fifths_le_head_exp_primeTail (N : ℕ) :
    kernelAbsoluteMass (2/5) ≤ h6PartialProduct N*Real.exp (h6PrimeTail N) := by
  classical
  let S : Set Nat.Primes := {p | p ∉ primeCutoff N}
  let B : Nat.Primes → ℝ := S.indicator (fun p => h6LocalExcess p)
  have hf (p : Nat.Primes) : 1 ≤ 1+h6LocalExcess p := by
    linarith [h6LocalExcess_nonneg p]
  have hB (p : Nat.Primes) : 0 ≤ B p := by
    dsimp [B,Set.indicator]
    split_ifs
    · exact h6LocalExcess_nonneg p
    · exact le_rfl
  have hs : Summable B := h6PrimeExcess_summable.indicator S
  have hl (p : Nat.Primes) (hp : p ∉ primeCutoff N) : 1+h6LocalExcess p ≤ 1+B p := by
    simp only [B,S,Set.indicator,Set.mem_setOf_eq,if_pos hp,le_refl]
  have ht : (∑' p, B p) = h6PrimeTail N := by
    exact (tsum_subtype S (fun p : Nat.Primes => h6LocalExcess p)).symm
  have h := hasProd_le_head_exp h6LocalFactor_hasProd hf hB hs (primeCutoff N) hl
  rw [ht] at h
  exact h

end TwinBrunSieve

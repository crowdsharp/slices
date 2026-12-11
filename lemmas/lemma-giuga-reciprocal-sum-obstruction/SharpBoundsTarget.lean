import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_giuga_reciprocal_sum_obstruction/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Giuga's Prime-Reciprocal Obstruction (p | (N/p − 1) ∀ p | N ⇒ ∑_{p|N} 1/p > 1) (`lemma-giuga-reciprocal-sum-obstruction`): Giuga's (1950) primary structural obstruction: if N is a product of r >= 2 distinct primes satisfying p_i | (N/p_i - 1) for each i, then every p_i divides S = ∑_i (N/p_i) - 1 > 0, so N | S and therefore ∑_i (1/p_i) >= 1 + 1/N > 1 (immediately forcing >= 9 odd prime factors). -/
def lemma_giuga_reciprocal_sum_obstruction_spec : Prop :=
  ∀ (S : Finset ℕ),
    2 ≤ S.card →
    (∀ p ∈ S, Nat.Prime p) →
    (∀ p ∈ S, p ∣ ((∏ q ∈ S.erase p, q) - 1)) →
    (∏ q ∈ S, q) + 1 ≤ ∑ p ∈ S, (∏ q ∈ S.erase p, q)

theorem target_lemma : lemma_giuga_reciprocal_sum_obstruction_spec := by
  intro S hcard hp hdiv
  let f (p : ℕ) := ∏ q ∈ S.erase p, q
  have hf (p : ℕ) : 1 ≤ f p := by
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq =>
      (hp q (Finset.mem_of_mem_erase hq)).ne_zero)
  have hsum : S.card ≤ ∑ p ∈ S, f p := by
    calc
      _ = ∑ _p ∈ S, (1:ℕ) := by simp only [Finset.sum_const,nsmul_eq_mul,mul_one]; rfl
      _ ≤ _ := Finset.sum_le_sum fun p _ => hf p
  let A := (∑ p ∈ S, f p)-1
  have hD' (p : ℕ) (hpS : p ∈ S) : p ∣ A := by
    dsimp only [A]
    rw [← Finset.sum_erase_add _ _ hpS, Nat.add_sub_assoc (hf p)]
    exact dvd_add (Finset.dvd_sum fun q hq =>
      Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hq).symm,hpS⟩))
      (hdiv p hpS)
  have hProd (T : Finset ℕ) (hsub : T ⊆ S) : (∏ p ∈ T,p) ∣ A := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact one_dvd A
    | @insert p T hpt ih =>
      have hpS := hsub (Finset.mem_insert_self p T)
      have hTS := fun q (hq : q ∈ T) => hsub (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ T,q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes (hp p hpS) (hp q (hTS q hq))).2 (fun he => hpt (he.symm ▸ hq))
      rw [Finset.prod_insert hpt]
      exact hcop.mul_dvd_of_dvd_of_dvd (hD' p hpS) (ih hTS)
  have hD : (∏ p ∈ S, p) ∣ (∑ p ∈ S, f p)-1 := hProd S (Finset.Subset.refl S)
  have hq := Nat.le_of_dvd (show 0 < (∑ p ∈ S, f p)-1 by omega) hD
  change (∏ p ∈ S, p)+1 ≤ ∑ p ∈ S, f p
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

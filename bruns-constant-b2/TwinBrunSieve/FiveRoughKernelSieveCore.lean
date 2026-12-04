import TwinBrunSieve.FiveRoughModuliCore
import TwinBrunSieve.ConstructedKernelSieve

/-! Generic reusable proofs extracted without changing declarations or proof bodies. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
set_option maxHeartbeats 2000000

def modSixSifted (Q : ℝ) (n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ Q →
    6*(n : ZMod p)-1 ≠ 0 ∧ 6*(n : ZMod p)+1 ≠ 0

theorem primeFactorModSixSet_of_sifted {Q : ℝ} (hQ : 0 ≤ Q) {q : ℕ} [NeZero q]
    (hq : q ∈ fiveRoughModuli Q) {n : ℤ} (hn : modSixSifted Q n) :
    (n : ZMod q) ∈ primeFactorModSixSet q (mem_fiveRoughModuli.mp hq).2.2.1 := by
  rw [mem_primeFactorModSixSet _ (mem_fiveRoughModuli.mp hq).2.2.2]
  intro p
  exact hn p.val (Fact.out) (fiveRough_primeFactor_ge_five
    (mem_fiveRoughModuli.mp hq).2.2.2 p)
    ((Nat.cast_le.mpr (Nat.le_of_mem_primeFactors p.property)).trans
      (fiveRoughModuli_le_cutoff hQ hq))

/-- All admissible squarefree moduli are used, with the exact arithmetic
coefficient and no unproved orthogonality or pairing hypothesis. -/
theorem fiveRough_sifted_card_from_kernels {Q : ℝ} (hQ : 1 ≤ Q) (s : Finset ℤ)
    (f : ℕ → C(AddCircle (1 : ℝ), ℂ)) (cost : ℕ → ℝ)
    (hc : ∀ q ∈ fiveRoughModuli Q, 0 < cost q)
    (hsupp : ∀ q ∈ fiveRoughModuli Q, ∀ x,
      x ∉ Metric.ball 0 (fareyRadiusStar Q q) → f q x = 0)
    (henergy : ∀ q ∈ fiveRoughModuli Q,
      (∫ x, ‖f q x‖^2 ∂AddCircle.haarAddCircle) ≤ cost q)
    (hmajor : ∀ q ∈ fiveRoughModuli Q, ∀ n ∈ s, 1 ≤ (torusKernelSample (f q) n).re)
    (hsieve : ∀ n ∈ s, modSixSifted Q n) :
    (s.card : ℝ) ≤ 1/fiveRoughCostSum Q cost := by
  classical
  let M := fiveRoughModuli Q
  have hsf (j : M) : Squarefree j.val := (mem_fiveRoughModuli.mp j.property).2.2.1
  have hcop (j : M) : Nat.Coprime j.val 6 := (mem_fiveRoughModuli.mp j.property).2.2.2
  letI : ∀ j : M, NeZero j.val := fun j => ⟨(hsf j).ne_zero⟩
  have hd : (∑ j : M, (∏ p : j.val.primeFactors,
      ((p.val : ℝ)/((modSixFourierAllowed p.val).card : ℝ)-1))/cost j.val) =
      fiveRoughCostSum Q cost := by
    rw [fiveRoughCostSum_eq_subtype]
    apply Finset.sum_congr rfl
    intro j _
    rw [fiveRoughSieve_density_product (hsf j) (hcop j)]
  rw [← hd]
  apply squarefree_sifted_card_from_kernels (Finset.univ : Finset M) s Q
    (fun j => j.val) (ι := fun j => j.val.primeFactors) (p := fun _ p => p.val)
    (fun j => primeFactorCRT j.val (hsf j))
    (fun _ p => modSixFourierAllowed p.val)
    (fun j p => modSixFourierAllowed_nonempty (fiveRough_primeFactor_ge_five (hcop j) p))
    (fun j => f j.val) (fun j => cost j.val)
  · intro j _
    exact fiveRoughModuli_le_cutoff (by linarith) j.property
  · intro j _ k _ hne he
    exact hne (Subtype.ext he)
  · intro j _
    exact hc j.val j.property
  · rw [hd]
    exact fiveRoughCostSum_positive hQ cost hc
  · intro j _
    exact hsupp j.val j.property
  · intro j _
    exact henergy j.val j.property
  · intro j _
    exact hmajor j.val j.property
  · intro j _ n hn
    exact primeFactorModSixSet_of_sifted (by linarith) j.property (hsieve n hn)

end TwinBrunSieve

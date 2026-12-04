import Subcubic.PrimeRadical
import Mathlib.NumberTheory.EulerProduct.Basic

/-! Positive integers with a fixed squarefree radical are obtained uniquely
by multiplying that radical by a number supported on its prime factors. -/
namespace Subcubic
open scoped BigOperators

def RadicalFiber (d : ℕ) := {n : ℕ // 0 < n ∧ primeRadical n = d}

theorem primeRadical_mul_of_factored {d m : ℕ} (hd : Squarefree d)
    (hm : m ∈ Nat.factoredNumbers d.primeFactors) : primeRadical (d*m) = d := by
  calc
    primeRadical (d*m) = primeRadical d := by
      apply primeRadical_eq_iff.mpr
      rw [Nat.primeFactors_mul hd.ne_zero hm.1]
      exact Finset.union_eq_left.mpr (Nat.primeFactors_subset_of_mem_factoredNumbers hm)
    _ = d := primeRadical_of_squarefree hd

def radicalFiberMap {d : ℕ} (hd : Squarefree d)
    (m : Nat.factoredNumbers d.primeFactors) : RadicalFiber d :=
  ⟨d*m, Nat.mul_pos (Nat.pos_of_ne_zero hd.ne_zero) (Nat.pos_of_ne_zero m.property.1),
    primeRadical_mul_of_factored hd m.property⟩

theorem radicalFiberMap_injective {d : ℕ} (hd : Squarefree d) :
    Function.Injective (radicalFiberMap hd) := by
  intro m n h
  apply Subtype.ext
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.ne_zero)
    (congrArg Subtype.val h)

theorem radicalFiberMap_surjective {d : ℕ} (hd : Squarefree d) :
    Function.Surjective (radicalFiberMap hd) := by
  intro n
  have hdvd : d ∣ n.val := n.property.2.symm.dvd.trans (primeRadical_dvd n.val)
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hm; exact n.property.1.ne' hm
  have hsub : m.primeFactors ⊆ d.primeFactors := by
    have h := Nat.primeFactors_mono (show m ∣ n.val by rw [hm]; exact dvd_mul_left m d)
      n.property.1.ne'
    rwa [← primeRadical_primeFactors n.val, n.property.2] at h
  refine ⟨⟨m, Nat.mem_factoredNumbers_of_primeFactors_subset hm0 hsub⟩, ?_⟩
  apply Subtype.ext
  exact hm.symm

noncomputable def radicalFiberEquiv {d : ℕ} (hd : Squarefree d) :
    Nat.factoredNumbers d.primeFactors ≃ RadicalFiber d :=
  Equiv.ofBijective (radicalFiberMap hd)
    ⟨radicalFiberMap_injective hd, radicalFiberMap_surjective hd⟩

theorem radicalFiberEquiv_apply {d : ℕ} (hd : Squarefree d)
    (m : Nat.factoredNumbers d.primeFactors) : (radicalFiberEquiv hd m).val = d*m := rfl

end Subcubic

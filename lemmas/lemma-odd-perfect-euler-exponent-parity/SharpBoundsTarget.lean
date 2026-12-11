import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Euler's Odd Perfect Number Parity Lemma (σ(p^a) Odd ⇔ a Even for Odd Prime p) (`lemma-odd-perfect-euler-exponent-parity`): Core component of Euler's theorem n = q^{4k+1} m^2 on odd perfect numbers: for any odd integer p >= 3, ∑_{j=0}^a p^j ≡ a + 1 (mod 2), and if 2 || ∑_{j=0}^a p^j (divisible by 2 but not 4), then p ≡ 1 (mod 4) and a ≡ 1 (mod 4). -/
def lemma_odd_perfect_euler_exponent_parity_spec : Prop :=
  ∀ p a : ℕ, p % 2 = 1 →
    ((∑ j ∈ Finset.range (a + 1), p ^ j) % 2 = (a + 1) % 2) ∧
    ((∑ j ∈ Finset.range (a + 1), p ^ j) % 4 = 2 → p % 4 = 1 ∧ a % 4 = 1)





private theorem geomStep (p a : ℕ) :
    (∑ j ∈ Finset.range ((a+1)+1), p^j) =
      1+p*(∑ j ∈ Finset.range (a+1), p^j) := by
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_succ',pow_zero,add_comm]

private theorem geomModStep (p a m : ℕ) :
    (∑ j ∈ Finset.range ((a+1)+1), p^j)%m =
      (1%m+(p%m)*((∑ j ∈ Finset.range (a+1), p^j)%m))%m := by
  rw [geomStep]
  let S := ∑ j ∈ Finset.range (a+1), p^j
  calc
    (1+p*S)%m = (1%m+(p*S)%m)%m := Nat.add_mod _ _ _
    _ = (1%m+((p%m)*(S%m))%m)%m := by rw [Nat.mul_mod]
    _ = _ := by
      have h := Nat.add_mod (1%m) ((p%m)*(S%m)) m
      simpa only [Nat.mod_mod] using h.symm

private theorem geomResidueOne (p m : ℕ) (hm : 1 < m) (hp : p%m=1) (a : ℕ) :
    (∑ j ∈ Finset.range (a+1), p^j)%m = (a+1)%m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [geomModStep,hp,ih,one_mul,Nat.mod_eq_of_lt hm]
    have h := Nat.add_mod 1 (a+1) m
    rw [Nat.mod_eq_of_lt hm] at h
    exact h.symm.trans (congrArg (fun n : ℕ => n%m) (by omega))

private theorem geomResidueNegFour (p : ℕ) (hp : p%4=3) (a : ℕ) :
    (∑ j ∈ Finset.range (a+1),p^j)%4 = (a+1)%2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [geomModStep,hp,ih]
    rcases (show (a+1)%2=0 ∨ (a+1)%2=1 by omega) with h | h <;>
      rw [h] <;> norm_num <;> omega

theorem target_lemma : lemma_odd_perfect_euler_exponent_parity_spec := by
  intro p a hp
  refine ⟨geomResidueOne p 2 (by decide) hp a,?_⟩
  intro h
  rcases (show p%4=1 ∨ p%4=3 by omega) with hp'|hp'
  · rw [geomResidueOne p 4 (by decide) hp' a] at h
    exact ⟨hp',by omega⟩
  · rw [geomResidueNegFour p hp' a] at h
    omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

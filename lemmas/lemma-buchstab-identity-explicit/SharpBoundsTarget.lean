import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic

open scoped BigOperators Classical

noncomputable section

namespace CrowdSharp.Lemmas

/-- Exact finite Buchstab identity for sifting a Finset A by primes < z vs primes < w. -/
def siftedCount (A : Finset ℕ) (z : ℕ) : ℕ :=
  (A.filter (fun n => ∀ p, Nat.Prime p → p < z → ¬ (p ∣ n))).card

def buchstab_identity_spec : Prop :=
  ∀ (A : Finset ℕ) (w z : ℕ),
    w ≤ z →
    (siftedCount A z : ℤ) =
      (siftedCount A w : ℤ) -
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
        (siftedCount (A.filter (fun n => p ∣ n)) p : ℤ)

private theorem sift_step (A : Finset ℕ) (z : ℕ) :
    (siftedCount A (z + 1) : ℤ) = (siftedCount A z : ℤ) -
      (if z.Prime then siftedCount (A.filter (fun n => z ∣ n)) z else 0 : ℤ) := by
  let P := fun n : ℕ => ∀ p, Nat.Prime p → p < z → ¬ (p ∣ n)
  by_cases hz : z.Prime
  · have hP n : (∀ p, Nat.Prime p → p < z + 1 → ¬ (p ∣ n)) ↔ P n ∧ ¬ z ∣ n := by
      constructor
      · intro h
        exact ⟨fun p hp hlt => h p hp (by omega), h z hz (by omega)⟩
      · intro ⟨h, hn⟩ p hp hlt
        rcases eq_or_ne p z with rfl | hne
        · exact hn
        · exact h p hp (by omega)
    have pass : A.filter (fun n => ∀ p, Nat.Prime p → p < z + 1 → ¬ (p ∣ n)) =
        (A.filter P).filter (fun n => ¬ z ∣ n) := by
      ext n
      simp only [Finset.mem_filter, hP, and_assoc]
    have drop : (A.filter (fun n => z ∣ n)).filter P =
        (A.filter P).filter (fun n => z ∣ n) := by
      ext n
      simp only [Finset.mem_filter]
      tauto
    have hcard := Finset.card_filter_add_card_filter_not (s := A.filter P) (fun n => z ∣ n)
    simp only [siftedCount, ite_eq_left hz, pass]
    change ((_ : ℕ) : ℤ) = _ - (((A.filter (fun n => z ∣ n)).filter P).card : ℤ)
    rw [drop]
    change ((_ : ℕ) : ℤ) = ((A.filter P).card : ℤ) - _
    omega
  · have hP n : (∀ p, Nat.Prime p → p < z + 1 → ¬ (p ∣ n)) ↔ P n := by
      constructor
      · intro h p hp hlt
        exact h p hp (by omega)
      · intro h p hp hlt
        have hne : p ≠ z := fun eq => hz (eq ▸ hp)
        exact h p hp (by omega)
    have pass : A.filter (fun n => ∀ p, Nat.Prime p → p < z + 1 → ¬ (p ∣ n)) = A.filter P := by
      ext n
      simp only [Finset.mem_filter, hP]
    simp only [siftedCount, ite_eq_right hz, sub_zero, pass, P]

theorem target_lemma : buchstab_identity_spec := by
  intro A w z hwz
  induction z, hwz using Nat.le_induction with
  | base => simp
  | succ z hle ih =>
    rw [sift_step, ih]
    simp only [Finset.sum_filter, Finset.sum_Ico_succ_top hle]
    omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

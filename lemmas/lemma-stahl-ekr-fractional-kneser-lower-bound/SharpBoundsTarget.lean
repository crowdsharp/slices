/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_stahl_ekr_fractional_kneser_lower_bound/ -/

import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Ko–Rado Proof of Fractional Kneser Lower Bound (Every Color c Hits an Intersecting Family of Size ≤ C(n−1, k−1), So m · C(n−1, k−1) ≥ s · C(n, k) ⇔ k · m ≥ s · n!) (`lemma-stahl-ekr-fractional-kneser-lower-bound`): Double-counting incident (k-set, color) pairs proves that whenever s = (q + 1)k (i.e. r = k), Erdős–Ko–Rado's fiber cap C(n − 1, k − 1) IMMEDIATELY proves Stahl's exact formula m ≥ (q + 1)n! -/
def lemma_stahl_ekr_fractional_kneser_lower_bound_spec : Prop :=
  ∀ (n k s m : ℕ) (φ : Finset (Fin n) → Finset (Fin m)),
    1 ≤ k → 2 * k ≤ n →
    (∀ A : Finset (Fin n), A.card = k → (φ A).card = s) →
    (∀ c : Fin m, (((Finset.univ.powersetCard k).filter (fun A => c ∈ φ A)).card) ≤ Nat.choose (n - 1) (k - 1)) →
    s * n ≤ k * m

private theorem color_bound (n k s m : ℕ) (φ : Finset (Fin n) → Finset (Fin m))
    (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (hφ : ∀ A : Finset (Fin n), A.card = k → (φ A).card = s)
    (hcap : ∀ c : Fin m, (((Finset.univ.powersetCard k).filter (fun A => c ∈ φ A)).card)
      ≤ Nat.choose (n-1) (k-1)) :
    s * n ≤ k * m := by
  let K : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let D := (n-1).choose (k-1)
  have hcount : n.choose k * s ≤ m * D := by
    calc
      n.choose k * s = ∑ A ∈ K, (φ A).card := by
        calc
          _ = K.card * s := by simp [K, Finset.card_powersetCard]
          _ = _ := (Finset.sum_const_nat (fun A hA => hφ A (Finset.mem_powersetCard.1 hA).2)).symm
      _ = ∑ A ∈ K, ∑ c : Fin m, if c ∈ φ A then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.sum_boole]
        congr 1
        ext c
        simp
      _ = ∑ c : Fin m, (K.filter (fun A => c ∈ φ A)).card := by
        rw [Finset.sum_comm]
        simp
      _ ≤ ∑ _c : Fin m, D := Finset.sum_le_sum (fun c _ => hcap c)
      _ = m * D := by simp
  have hid : n * D = n.choose k * k := by
    have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rwa [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.sub_add_cancel hk] at h
  have hpos : 0 < D := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    (s*n)*D = (n.choose k*s)*k := by rw [Nat.mul_assoc s, hid]; ac_rfl
    _ ≤ (m*D)*k := Nat.mul_le_mul_right _ hcount
    _ = (k*m)*D := by ac_rfl

theorem target_lemma : lemma_stahl_ekr_fractional_kneser_lower_bound_spec := color_bound

#print axioms target_lemma

end CrowdSharp.Lemmas

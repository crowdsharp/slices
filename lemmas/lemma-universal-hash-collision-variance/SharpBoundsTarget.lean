/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_universal_hash_collision_variance/ -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 2-Universal Hash Average L₂ Distance-to-Uniform Bound (`lemma-universal-hash-collision-variance`): Standalone L₂ collision-probability identity proving 2-universal hashing cancels off-diagonal collisions against −1/M. -/
def lemma_universal_hash_collision_variance_spec : Prop :=
  ∀ (S U M : ℕ) (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ),
    1 ≤ S → 1 ≤ M →
    (∀ x : Fin U, 0 ≤ P x) → (∑ x : Fin U, P x = 1) →
    (∀ x₁ x₂ : Fin U, x₁ ≠ x₂ → M * ((Finset.univ.filter (fun s : Fin S => H s x₁ = H s x₂)).card) ≤ S) →
    (((1 : ℝ) / (S : ℝ)) * ∑ s : Fin S, ∑ y : Fin M,
      ((∑ x ∈ Finset.univ.filter (fun x : Fin U => H s x = y), P x) - (1 : ℝ) / (M : ℝ)) ^ 2) ≤
      ∑ x : Fin U, (P x) ^ 2

private def mass {S U M : ℕ} (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ)
    (s : Fin S) (y : Fin M) : ℝ := ∑ x ∈ Finset.univ.filter (fun x => H s x = y), P x

private theorem mass_eq {S U M : ℕ} (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ)
    (s : Fin S) (y : Fin M) : mass H P s y = ∑ x : Fin U, if y = H s x then P x else 0 := by
  unfold mass
  rw [Finset.sum_filter]
  simp only [eq_comm]

private theorem mass_sum {S U M : ℕ} (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ)
    (s : Fin S) : (∑ y : Fin M, mass H P s y) = ∑ x : Fin U, P x := by
  simp_rw [mass_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Fintype.sum_eq_single (H s x)]
  · simp
  · intro y hy
    simp [hy]

private theorem mass_sq_sum {S U M : ℕ} (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ)
    (s : Fin S) :
    (∑ y : Fin M, mass H P s y ^ 2) =
      ∑ x : Fin U, ∑ z : Fin U, if H s x = H s z then P x * P z else 0 := by
  simp only [mass_eq, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Fintype.sum_eq_single (H s x)]
  · by_cases h : H s x = H s z <;> simp [h, mul_comm]
  · intro y hy
    simp [hy]

private theorem centered_mass_sum {S U M : ℕ} (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ)
    (hm : (M : ℝ) ≠ 0) (hP : (∑ x : Fin U, P x) = 1) (s : Fin S) :
    (∑ y : Fin M, (mass H P s y - (1 : ℝ)/M)^2) =
      (∑ y : Fin M, mass H P s y ^ 2) - (1 : ℝ)/M := by
  have h := (mass_sum H P s).trans hP
  calc
    _ = ∑ y : Fin M, (mass H P s y ^ 2 - (2 / (M : ℝ)) * mass H P s y + ((1 : ℝ)/M)^2) := by
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      <;> ring

private theorem raw_moment {S U M : ℕ} (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ)
    (hmp : 0 < (M : ℝ)) (hn : ∀ x : Fin U, 0 ≤ P x) (hP : (∑ x : Fin U, P x) = 1)
    (hcoll : ∀ x z : Fin U, x ≠ z →
      M * ((Finset.univ.filter (fun s : Fin S => H s x = H s z)).card) ≤ S) :
    (∑ s : Fin S, ∑ y : Fin M, mass H P s y ^ 2) ≤
      ((S : ℝ) - (S : ℝ)/M) * (∑ x : Fin U, (P x)^2) + (S : ℝ)/M := by
  let c := (S : ℝ) / M
  have hc (x z : Fin U) :
      (∑ s : Fin S, if H s x = H s z then P x * P z else 0) =
        ((Finset.univ.filter (fun s : Fin S => H s x = H s z)).card : ℝ) * (P x * P z) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hp (x z : Fin U) :
      (∑ s : Fin S, if H s x = H s z then P x * P z else 0) ≤
        c * (P x * P z) + if x = z then ((S : ℝ) - c) * (P x)^2 else 0 := by
    rw [hc]
    by_cases h : x = z
    · subst z
      simp
      ring_nf
      exact le_rfl
    · have hn' : (M : ℝ) *
          ((Finset.univ.filter (fun s : Fin S => H s x = H s z)).card : ℝ) ≤ S := by
        exact_mod_cast hcoll x z h
      have hb : ((Finset.univ.filter (fun s : Fin S => H s x = H s z)).card : ℝ) ≤ c :=
        (le_div_iff₀ hmp).2 (by simpa [mul_comm] using hn')
      simpa [h] using mul_le_mul_of_nonneg_right hb (mul_nonneg (hn x) (hn z))
  have hx (x : Fin U) :
      (∑ z : Fin U, (c * (P x * P z) + if x = z then ((S : ℝ) - c) * (P x)^2 else 0)) =
        c * P x + ((S : ℝ) - c) * (P x)^2 := by
    rw [Finset.sum_add_distrib]
    simp only [← mul_assoc, ← Finset.mul_sum, hP, mul_one]
    congr 1
    rw [Fintype.sum_eq_single x]
    · simp
    · intro z hz
      simp [Ne.symm hz]
  calc
    _ = ∑ x : Fin U, ∑ z : Fin U, ∑ s : Fin S, if H s x = H s z then P x * P z else 0 := by
      simp only [mass_sq_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x h
      exact Finset.sum_comm
    _ ≤ ∑ x : Fin U, ∑ z : Fin U, (c * (P x * P z) + if x = z then ((S : ℝ) - c) * (P x)^2 else 0) :=
      Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun z _ => hp x z))
    _ = _ := by
      simp only [hx, Finset.sum_add_distrib, ← Finset.mul_sum, hP, mul_one]
      exact add_comm _ _

private theorem variance {S U M : ℕ} (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ)
    (hs : 1 ≤ S) (hm : 1 ≤ M) (hn : ∀ x : Fin U, 0 ≤ P x) (hP : (∑ x : Fin U, P x) = 1)
    (hcoll : ∀ x z : Fin U, x ≠ z →
      M * ((Finset.univ.filter (fun s : Fin S => H s x = H s z)).card) ≤ S) :
    ((1 : ℝ)/(S : ℝ)) * (∑ s : Fin S, ∑ y : Fin M, (mass H P s y - (1 : ℝ)/M)^2) ≤
      (1 - (1 : ℝ)/M) * (∑ x : Fin U, (P x)^2) := by
  have hsp : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hmp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hr := raw_moment H P hmp hn hP hcoll
  simp only [centered_mass_sum H P hmp.ne' hP, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  calc
    _ ≤ (1 / (S : ℝ)) * (((S : ℝ) - (S : ℝ)/M) * (∑ x : Fin U, (P x)^2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity)
    _ = _ := by
      field_simp
      <;> ring

theorem target_lemma : lemma_universal_hash_collision_variance_spec := by
  intro S U M H P hs hm hn hP hcoll
  have hsquares : 0 ≤ ∑ x : Fin U, (P x)^2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hmp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hb : 1 - (1 : ℝ) / M ≤ 1 := by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hmp.le]
  exact (variance H P hs hm hn hP hcoll).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb hsquares)

#print axioms target_lemma

end CrowdSharp.Lemmas

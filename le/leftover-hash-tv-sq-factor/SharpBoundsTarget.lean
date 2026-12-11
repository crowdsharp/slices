/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.LeftoverHashTvSqFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : LeftoverHashTvSqFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/leftover-hash-tv-sq-factor/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Leftover Hash Lemma Expected Squared-TV Collision Prefactor (`leftover-hash-tv-sq-factor`):
    Exact sharp prefactor C = 1/4 in E_s[‖H_s(P) − U_M‖_TV²] ≤ C (M − 1) ∑ P(x)². -/
def LeftoverHashTvSqFactorBound (C : ℝ) : Prop :=
  ∀ (S U M : ℕ) (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ),
    1 ≤ S → 2 ≤ M →
    (∀ x : Fin U, 0 ≤ P x) → (∑ x : Fin U, P x = 1) →
    (∀ x₁ x₂ : Fin U, x₁ ≠ x₂ → M * ((Finset.univ.filter (fun s : Fin S => H s x₁ = H s x₂)).card) ≤ S) →
    (((1 : ℝ) / (S : ℝ)) * ∑ s : Fin S,
      (((1 / 2 : ℝ) * ∑ y : Fin M,
        |(∑ x ∈ Finset.univ.filter (fun x : Fin U => H s x = y), P x) - (1 : ℝ) / (M : ℝ)|) ^ 2)) ≤
      C * ((M : ℝ) - 1) * (∑ x : Fin U, (P x) ^ 2)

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

private theorem tv_le (M : ℕ) (f : Fin M → ℝ) :
    (((1 / 2 : ℝ) * ∑ i : Fin M, |f i|) ^ 2) ≤
      ((1 / 4 : ℝ) * (M : ℝ)) * (∑ i : Fin M, (f i)^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M))) (f := fun i => |f i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
  nlinarith only [h]

theorem target_bound : LeftoverHashTvSqFactorBound (1/4) := by
  intro S U M H P hs hm hn hP hcoll
  have hsp : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hmp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hv := variance H P hs (by omega) hn hP hcoll
  change ((1 : ℝ) / S) * (∑ s : Fin S, ((1 / 2 : ℝ) *
      ∑ y : Fin M, |mass H P s y - (1 : ℝ) / M|)^2) ≤ _
  calc
    _ ≤ ((1 : ℝ) / S) * (∑ s : Fin S, ((1 / 4 : ℝ) * (M : ℝ)) *
          (∑ y : Fin M, (mass H P s y - (1 : ℝ)/M)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro s _
      exact tv_le M (fun y => mass H P s y - (1 : ℝ)/M)
    _ = ((1 / 4 : ℝ) * (M : ℝ)) * (((1 : ℝ) / S) *
          (∑ s : Fin S, ∑ y : Fin M, (mass H P s y - (1 : ℝ)/M)^2)) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ ((1 / 4 : ℝ) * (M : ℝ)) * ((1 - (1 : ℝ)/M) * (∑ x : Fin U, (P x)^2)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by field_simp <;> ring

theorem coefficient_floor (C : ℝ) (h : LeftoverHashTvSqFactorBound C) : (1/4 : ℝ) ≤ C := by
  let H : Fin 1 → Fin 1 → Fin 2 := fun _ _ => 0
  let P : Fin 1 → ℝ := fun _ => 1
  have h' := h 1 1 2 H P (by norm_num) (by norm_num) (by intro x; norm_num [P])
    (by simp [P]) (fun x z hn => (hn (Subsingleton.elim x z)).elim)
  norm_num [Fin.sum_univ_two, Finset.sum_filter, H, P] at h'
  linarith

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds

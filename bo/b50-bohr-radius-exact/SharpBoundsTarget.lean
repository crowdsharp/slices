import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

namespace Bohr342


/-- Exact finite Fourier orthogonality for a primitive complex root. -/
theorem root_character_sum {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (k : ℤ) :
    (∑ j ∈ Finset.range N, (ζ^k)^j) = if (N:ℤ) ∣ k then (N:ℂ) else 0 := by
  classical
  by_cases hk : (N:ℤ) ∣ k
  · rw [ite_eq_left hk, (hζ.zpow_eq_one_iff_dvd k).mpr hk]
    simp
  · rw [ite_eq_right hk]
    have hne : ζ^k ≠ 1 := fun h => hk ((hζ.zpow_eq_one_iff_dvd k).mp h)
    have hp : (ζ^k)^N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have hzero := geom_sum_mul (ζ^k) N
    rw [hp, sub_self] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne)

open Complex
open scoped ComplexConjugate

noncomputable def character (ζ : ℂ) (r : ℤ) (j : ℕ) : ℂ := (ζ^r)^j

theorem character_mul {ζ : ℂ} (hζ : ζ ≠ 0) (k l : ℤ) (j : ℕ) :
    character ζ k j * character ζ l j = character ζ (k+l) j := by
  simp only [character, zpow_add₀ hζ, mul_pow]

theorem character_conj {ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℤ) (j : ℕ) :
    conj (character ζ k j) = character ζ (-k) j := by
  have hz : ζ ≠ 0 := by
    intro hz
    simp only [hz,norm_zero,zero_ne_one] at hζ
  have hc : conj ζ = ζ⁻¹ := by
    calc
      conj ζ = (conj ζ * ζ)*ζ⁻¹ := (mul_inv_cancel_right₀ hz _).symm
      _ = ζ⁻¹ := by rw [conj_mul', hζ, ofReal_one, one_pow, one_mul]
  simp only [character, map_pow, map_zpow₀, hc, inv_zpow, zpow_neg]

noncomputable def signal {d : ℕ} (b : Fin (d+1) → ℂ) (ζ : ℂ) (j : ℕ) : ℂ :=
  ∑ i, b i * character ζ (i.val : ℤ) j

theorem signal_project {N d : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hz : ζ ≠ 0)
    (b : Fin (d+1) → ℂ) (t : ℤ) :
    (∑ j ∈ Finset.range N, signal b ζ j * character ζ t j) =
      ∑ i, b i * (if (N:ℤ) ∣ (i.val : ℤ)+t then (N:ℂ) else 0) := by
  simp only [signal, Finset.sum_mul, mul_assoc, character_mul hz]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, character, root_character_sum hζ]

theorem dvd_of_small_only_zero (N : ℕ) (x : ℤ) (h₁ : -(N:ℤ) < x) (h₂ : x < N) :
    (N:ℤ) ∣ x ↔ x = 0 := by
  constructor
  · rintro ⟨k,rfl⟩
    have hN : (0:ℤ) < N := by omega
    by_cases hk : k = 0
    · simp [hk]
    by_cases hp : 0 < k
    · have hm : (N:ℤ) * 1 ≤ (N:ℤ)*k := mul_le_mul_of_nonneg_left (by omega) hN.le
      simp only [mul_one] at hm
      omega
    · have hm : (N:ℤ)*k ≤ (N:ℤ)*(-1) := mul_le_mul_of_nonneg_left (by omega) hN.le
      simp only [mul_neg, mul_one] at hm
      omega
  · rintro rfl
    exact dvd_zero _

theorem signal_extract {N d : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hz : ζ ≠ 0)
    (hd : d < N) (b : Fin (d+1) → ℂ) (k : Fin (d+1)) :
    (∑ j ∈ Finset.range N, signal b ζ j * character ζ (-(k.val : ℤ)) j) = b k*(N:ℂ) := by
  rw [signal_project hζ hz]
  rw [Finset.sum_eq_single k]
  · simp only [add_neg_cancel,dvd_zero,ite_true]
  · intro i _ hik
    have hdvd : ¬ (N:ℤ) ∣ (i.val : ℤ) + -(k.val : ℤ) := by
      have hi := i.isLt
      have hk := k.isLt
      rw [dvd_of_small_only_zero N _ (by omega) (by omega)]
      intro he
      apply hik
      apply Fin.ext
      omega
    simp only [ite_eq_right hdvd,mul_zero]
  · simp

theorem signal_positive_frequency_zero {N d : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hz : ζ ≠ 0)
    (hd : 2*d < N) (b : Fin (d+1) → ℂ) (k : Fin (d+1)) (hk : k.val ≠ 0) :
    (∑ j ∈ Finset.range N, signal b ζ j * character ζ (k.val : ℤ) j) = 0 := by
  rw [signal_project hζ hz]
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  have hk' := k.isLt
  have hdvd : ¬ (N:ℤ) ∣ (i.val : ℤ)+(k.val : ℤ) := by
    rw [dvd_of_small_only_zero N _ (by omega) (by omega)]
    omega
  simp only [ite_eq_right hdvd,mul_zero]

theorem signal_conj_negative_frequency_zero {N d : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (hζnorm : ‖ζ‖ = 1) (hz : ζ ≠ 0) (hd : 2*d < N)
    (b : Fin (d+1) → ℂ) (k : Fin (d+1)) (hk : k.val ≠ 0) :
    (∑ j ∈ Finset.range N, conj (signal b ζ j) * character ζ (-(k.val : ℤ)) j) = 0 := by
  simp only [← character_conj hζnorm (k.val : ℤ), ← map_mul, ← map_sum,
    signal_positive_frequency_zero hζ hz hd b k hk, map_zero]

theorem coefficient_bound_of_sample_re_le_one {N d : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (hN : 2*d < N) (b : Fin (d+1) → ℂ)
    (hb : ∀ j, (signal b ζ j).re ≤ 1) (k : Fin (d+1)) (hk : k.val ≠ 0) :
    ‖b k‖ ≤ 2*(1-(b 0).re) := by
  have hn : 0 < N := by omega
  have hζnorm := hζ.norm'_eq_one hn.ne'
  have hζne : ζ ≠ 0 := by
    intro he
    simp only [he,norm_zero,zero_ne_one] at hζnorm
  have hNreal : (0:ℝ) < N := by exact_mod_cast hn
  let w (j : ℕ) := 1-(signal b ζ j).re
  let t : ℤ := -(k.val : ℤ)
  have ht : ¬ (N:ℤ) ∣ t := by
    dsimp only [t]
    have hk' := k.isLt
    rw [dvd_of_small_only_zero N _ (by omega) (by omega)]
    omega
  have hm : (∑ j ∈ Finset.range N, character ζ t j) = 0 := by
    simpa only [character, ite_eq_right ht] using root_character_sum hζ t
  have hwn (j : ℕ) : 0 ≤ w j := sub_nonneg.2 (hb j)
  have hw (j : ℕ) : (w j : ℂ) = 1 - (signal b ζ j + conj (signal b ζ j))/2 := by
    rw [Complex.add_conj]
    push_cast [w]
    ring
  have hstar := signal_conj_negative_frequency_zero hζ hζnorm hζne hN b k hk
  have hproj := signal_extract hζ hζne (show d < N by omega) b k
  have hit :
      (∑ j ∈ Finset.range N, (w j : ℂ)*character ζ t j) = -(b k*(N:ℂ))/2 := by
    change (∑ j ∈ Finset.range N, conj (signal b ζ j) * character ζ t j) = 0 at hstar
    change (∑ j ∈ Finset.range N, signal b ζ j * character ζ t j) = b k*(N:ℂ) at hproj
    have hterm (j : ℕ) : (w j : ℂ)*character ζ t j =
        character ζ t j - (signal b ζ j*character ζ t j +
          conj (signal b ζ j)*character ζ t j)*(2:ℂ)⁻¹ := by
      rw [hw]
      ring
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
      hm, hstar, hproj]
    ring
  have htotal : (∑ j ∈ Finset.range N, signal b ζ j) = b 0*(N:ℂ) := by
    simpa only [Fin.val_zero, Int.natCast_zero, neg_zero, character, zpow_zero, one_pow, mul_one]
      using signal_extract hζ hζne (show d < N by omega) b 0
  have hmass : (∑ j ∈ Finset.range N, w j) = (N:ℝ)*(1-(b 0).re) := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Complex.re_sum, htotal, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero]
    ring
  have htriangle := norm_sum_le (Finset.range N) (fun j => (w j : ℂ)*character ζ t j)
  have htN (j : ℕ) : ‖character ζ t j‖ = 1 := by
    simp only [character, norm_pow, norm_zpow, hζnorm, one_zpow, one_pow]
  rw [hit] at htriangle
  simp only [norm_div, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
    Complex.norm_of_nonneg (hwn _), htN, mul_one, hmass] at htriangle
  apply le_of_mul_le_mul_left _ hNreal
  linarith only [htriangle]

theorem rotation_to_real (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp only [hz,mul_zero,zero_re,norm_zero]⟩
  let u := conj z / (‖z‖ : ℂ)
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  refine ⟨u, ?_, ?_⟩
  · simp only [u,norm_div,norm_conj,Complex.norm_of_nonneg (norm_nonneg z),div_self hr]
  · have h : u*z = (‖z‖ : ℂ) := by
      calc
        _ = (conj z*z) / (‖z‖:ℂ) := by dsimp only [u]; ring
        _ = _ := by rw [conj_mul', pow_two, mul_div_cancel_right₀ _ hc]
    rw [h, ofReal_re]

theorem coefficient_bound_of_disk {d : ℕ} (a : Fin (d+1) → ℂ)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ i, a i * z^i.val‖ ≤ 1)
    (k : Fin (d+1)) (hk : k.val ≠ 0) :
    ‖a k‖ ≤ 2*(1-‖a 0‖) := by
  obtain ⟨u,hu,hu'⟩ := rotation_to_real (a 0)
  let N := 2*d+1
  have hN : N ≠ 0 := by dsimp only [N]; omega
  let ζ := Complex.exp (2*Real.pi*Complex.I/N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN
  have hn := hζ.norm'_eq_one hN
  let b : Fin (d+1) → ℂ := fun i => u*a i
  have hb (j : ℕ) : (signal b ζ j).re ≤ 1 := by
    have hp (i : Fin (d+1)) : character ζ (i.val:ℤ) j = (ζ^j)^i.val := by
      rw [character,zpow_natCast,← pow_mul,mul_comm, pow_mul]
    have hsig : signal b ζ j = u*(∑ i, a i * (ζ^j)^i.val) := by
      simp only [signal,b,hp,mul_assoc, Finset.mul_sum]
    have hpow : ‖ζ^j‖ ≤ 1 := by simp only [norm_pow,hn,one_pow,le_refl]
    calc
      _ ≤ ‖signal b ζ j‖ := Complex.re_le_norm _
      _ ≤ 1 := by rw [hsig,norm_mul,hu,one_mul]; exact ha (ζ^j) hpow
  have h := coefficient_bound_of_sample_re_le_one hζ (show 2*d<N by dsimp only [N]; omega) b hb k hk
  simpa only [b,norm_mul,hu,one_mul,hu'] using h



/-- A Carathéodory coefficient bound suffices for the locked radius. -/
theorem from_coefficient_bounds {d : ℕ} (a : Fin (d+1) → ℂ)
    (h₀ : ‖a 0‖ ≤ 1) (hcoeff : ∀ k : Fin d, ‖a k.succ‖ ≤ 2*(1-‖a 0‖)) :
    (∑ k : Fin (d+1), ‖a k‖ * (1/3 : ℝ)^k.val) ≤ 1 := by
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
  have hgeom := geom_sum_mul_neg (1/3 : ℝ) d
  have htail : (∑ k : Fin d, (1/3 : ℝ)^k.val.succ) ≤ 1/2 := by
    simp only [pow_succ, ← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range]
    have hn : 0 ≤ (1/3 : ℝ)^d := pow_nonneg (by norm_num) _
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    mul_le_mul_of_nonneg_right (hcoeff k) (pow_nonneg (by norm_num : (0:ℝ)≤1/3) k.val.succ))
  simp only [← Finset.mul_sum] at hsum
  have hhalf := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2*(1-‖a 0‖) by linarith)
  simp only [Fin.val_succ]
  linarith [hsum.trans hhalf]


end Bohr342

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bo/b50-bohr-radius-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Bohr's Power-Series Radius `R` on finite polynomials:
    if `|∑_{k≤d} a_k z^k| ≤ 1` for all `|z| ≤ 1` (`z : ℂ`), then `∑_{k≤d} |a_k| C^k ≤ 1` (sharp `C = 1/3`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (d : ℕ) (a : Fin (d + 1) → ℂ),
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k : Fin (d + 1), a k * z ^ k.1‖ ≤ 1) →
    (∑ k : Fin (d + 1), ‖a k‖ * C ^ k.1) ≤ 1

theorem target_bound : target_pred (1/3) := by
  refine ⟨by norm_num, ?_⟩
  intro d a ha
  have h₀ : ‖a 0‖ ≤ 1 := by
    have h := ha 0 (by norm_num)
    simpa only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero] using h
  refine Bohr342.from_coefficient_bounds a h₀ (fun k => ?_)
  exact Bohr342.coefficient_bound_of_disk a ha k.succ (Nat.succ_ne_zero _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

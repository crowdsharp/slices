import BrunTitchmarsh.LogFixedPoint
import BrunTitchmarsh.SelbergEta

/-! Soundness of finite, integer-only lower certificates for the prime-log sum. -/
namespace BrunTitchmarsh
open Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-- Trial division up to 45 suffices for a number at most 2100. -/
def primeTrial2100 (n : ℕ) : Prop :=
  2 ≤ n ∧ n ≤ 2100 ∧ ∀ d ∈ range 46, 2 ≤ d → d * d ≤ n → ¬d ∣ n

instance (n : ℕ) : Decidable (primeTrial2100 n) := by
  unfold primeTrial2100
  infer_instance

theorem primeTrial2100_sound {n : ℕ} (h : primeTrial2100 n) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1, ?_⟩
  intro d hd hds
  have hs : n.sqrt ≤ 45 := by nlinarith [Nat.sqrt_le n, h.2.1]
  exact h.2.2 d (mem_range.mpr (by omega)) hd
    ((Nat.mul_le_mul hds hds).trans (Nat.sqrt_le n))

def primeLogFloor (p : ℕ) : ℕ := logNatLower p (certificateLogExponent p) / (p * (p - 1))

theorem primeLogFloor_sound {p : ℕ} (hp : p.Prime) :
    (primeLogFloor p : ℝ) / 1000000000000 ≤
      Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hd : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hnat := Nat.div_mul_le_self (logNatLower p (certificateLogExponent p)) (p * (p - 1))
  have hr : (primeLogFloor p : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) ≤
      logNatLower p (certificateLogExponent p) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast [Nat.cast_sub hp.one_le] at h
    exact h
  calc
    _ ≤ ((logNatLower p (certificateLogExponent p) : ℝ) / 1000000000000) /
        ((p : ℝ) * ((p : ℝ) - 1)) := by
      apply (le_div_iff₀ hd).mpr
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hr (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right (logNatLower_certificate_sound hp.pos) hd.le

theorem finite_prime_log_le_tsum (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  classical
  let f : {p // p ∈ s} → Nat.Primes := fun p => ⟨p.1, hp p.1 p.2⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun p : Nat.Primes => (p : ℕ)) hab
  have h := prime_log_summable.sum_le_tsum (s.attach.image f) (by
    intro p _
    have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
    exact div_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (by linarith) (by linarith)))
  rw [sum_image (fun a _ b _ hab => hfinj hab)] at h
  rw [← sum_attach s (fun p : ℕ => Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))]
  exact h

theorem primeLogFloor_sum_sound (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    ((∑ p ∈ s, primeLogFloor p : ℕ) : ℝ) / 1000000000000 ≤
      ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  push_cast
  rw [sum_div]
  exact (sum_le_sum (fun p hp' => primeLogFloor_sound (hp p hp'))).trans
    (finite_prime_log_le_tsum s hp)

end BrunTitchmarsh

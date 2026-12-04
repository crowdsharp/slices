import BrunTitchmarsh.SieveWeights

/-! Multiplication identifies the quotient support with supported multiples. -/
namespace BrunTitchmarsh
open Finset

theorem mul_mem_sieveSupport_iff {M N d r : ℕ} (hd : d ∈ sieveSupport M N) :
    d*r ∈ sieveSupport M N ↔ r ∈ sieveSupport (d*M) (N/d) := by
  obtain ⟨hdN, hdsq, hdM⟩ := mem_sieveSupport.mp hd
  have hd0 := Nat.pos_of_ne_zero hdsq.ne_zero
  simp only [mem_sieveSupport]
  constructor
  · rintro ⟨hN, hsq, hc⟩
    exact ⟨(Nat.le_div_iff_mul_le hd0).mpr (by simpa [Nat.mul_comm] using hN),
      hsq.of_mul_right, Nat.coprime_mul_iff_right.mpr
        ⟨(Nat.coprime_of_squarefree_mul hsq).symm, (Nat.coprime_mul_iff_left.mp hc).2⟩⟩
  · rintro ⟨hrN, hrsq, hrM⟩
    obtain ⟨hrd, hrM⟩ := Nat.coprime_mul_iff_right.mp hrM
    exact ⟨by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hrN,
      (Nat.squarefree_mul hrd.symm).mpr ⟨hdsq, hrsq⟩,
      Nat.coprime_mul_iff_left.mpr ⟨hdM, hrM⟩⟩

theorem sieveSupport_multiples_image {M N d : ℕ} (hd : d ∈ sieveSupport M N) :
    (sieveSupport M N).filter (fun n => d ∣ n) =
      (sieveSupport (d*M) (N/d)).image (fun r => d*r) := by
  ext n
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hn, ⟨r, rfl⟩⟩
    exact ⟨r, (mul_mem_sieveSupport_iff hd).mp hn, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(mul_mem_sieveSupport_iff hd).mpr hr, dvd_mul_right d r⟩

theorem sieveSupport_multiples_sum {M N d : ℕ} (hd : d ∈ sieveSupport M N)
    (f : ℕ → ℝ) :
    (∑ n ∈ sieveSupport M N, if d ∣ n then f n else 0) =
      ∑ r ∈ sieveSupport (d*M) (N/d), f (d*r) := by
  classical
  rw [← sum_filter, sieveSupport_multiples_image hd,
    sum_image (fun _ _ _ _ h => Nat.mul_left_cancel
      (Nat.pos_of_ne_zero (sieveSupport_nonzero hd)) h)]

theorem sieveSupport_multiples_card {M N d : ℕ} (hd : d ∈ sieveSupport M N) :
    ((sieveSupport M N).filter (fun n => d ∣ n)).card =
      (sieveSupport (d*M) (N/d)).card := by
  rw [sieveSupport_multiples_image hd, card_image_of_injective _
    (fun _ _ h => Nat.mul_left_cancel (Nat.pos_of_ne_zero (sieveSupport_nonzero hd)) h)]

theorem supported_reciprocal_totient_reindex {M N d : ℕ} (hd : d ∈ sieveSupport M N) :
    (∑ n ∈ sieveSupport M N, if d ∣ n then (1 : ℝ)/n.totient else 0) =
      selbergJ (sieveSupport (d*M) (N/d))/(d.totient : ℝ) := by
  rw [sieveSupport_multiples_sum hd, selbergJ_eq_reciprocal_totient
    (fun n hn => (mem_sieveSupport.mp hn).2.1), sum_div]
  apply sum_congr rfl
  intro r hr
  have hc := (Nat.coprime_mul_iff_right.mp (mem_sieveSupport.mp hr).2.2).1.symm
  rw [Nat.totient_mul hc, Nat.cast_mul]
  ring

theorem selbergWeight_factorized_nat {M N d : ℕ} (hd : d ∈ sieveSupport M N) :
    selbergWeight (sieveSupport M N) d =
      (ArithmeticFunction.moebius d : ℝ)*d /
        ((d.totient : ℝ)*selbergJ (sieveSupport M N)) *
          selbergJ (sieveSupport (d*M) (N/d)) := by
  rw [selbergWeight, supported_reciprocal_totient_reindex hd]
  ring

end BrunTitchmarsh

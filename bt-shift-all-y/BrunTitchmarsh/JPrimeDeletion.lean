import BrunTitchmarsh.JArithmetic
import BrunTitchmarsh.MobiusDeletion

/-! Exact deletion of one prime from the Selberg J support. -/
namespace BrunTitchmarsh
open Finset

theorem sieveSupport_delete_prime (M W : ℕ) {p : ℕ} (hp : p.Prime) :
    sieveSupport (M * p) W = (sieveSupport M W).filter (fun n => ¬p ∣ n) := by
  ext n
  have hc : n.Coprime p ↔ ¬p ∣ n := by rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  simp only [mem_sieveSupport, mem_filter, Nat.coprime_mul_iff_right, hc]
  tauto

theorem sieveSupport_prime_multiples (M W : ℕ) {p : ℕ} (hp : p.Prime) (hc : ¬p ∣ M) :
    (sieveSupport M W).filter (fun n => p ∣ n) =
      (sieveSupport (M * p) (W / p)).image (fun n => p * n) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hn, m, rfl⟩ := mem_filter.mp hn
    obtain ⟨hW, hs, hM⟩ := mem_sieveSupport.mp hn
    apply mem_image.mpr
    refine ⟨m, mem_sieveSupport.mpr ?_, rfl⟩
    refine ⟨(Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using hW),
      hs.of_mul_right, ?_⟩
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_mul_iff_left.mp hM).2, (Nat.coprime_of_squarefree_mul hs).symm⟩
  · intro hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hW, hs, hM⟩ := mem_sieveSupport.mp hm
    obtain ⟨hmM, hmp⟩ := Nat.coprime_mul_iff_right.mp hM
    apply mem_filter.mpr
    refine ⟨mem_sieveSupport.mpr ⟨?_, ?_, ?_⟩, dvd_mul_right p m⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hW
    · exact (Nat.squarefree_mul hmp.symm).mpr ⟨hp.squarefree, hs⟩
    · exact Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr hc, hmM⟩

theorem selbergJ_prime_multiples (M W : ℕ) {p : ℕ} (hp : p.Prime) (hc : ¬p ∣ M) :
    selbergJ ((sieveSupport M W).filter (fun n => p ∣ n)) =
      (1 / ((p : ℝ) - 1)) * selbergJ (sieveSupport (M * p) (W / p)) := by
  rw [sieveSupport_prime_multiples M W hp hc]
  have hs : ∀ n ∈ sieveSupport (M * p) (W / p), Squarefree n :=
    fun _ hn => (mem_sieveSupport.mp hn).2.1
  have hs' : ∀ n ∈ (sieveSupport (M * p) (W / p)).image (fun n => p * n), Squarefree n := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have hm' := mem_sieveSupport.mp hm
    exact (Nat.squarefree_mul (Nat.coprime_mul_iff_right.mp hm'.2.2).2.symm).mpr
      ⟨hp.squarefree, hm'.2.1⟩
  rw [selbergJ_eq_reciprocal_totient hs', selbergJ_eq_reciprocal_totient hs,
    sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), mul_sum]
  apply sum_congr rfl
  intro n hn
  have hnp := (Nat.coprime_mul_iff_right.mp (mem_sieveSupport.mp hn).2.2).2
  rw [Nat.totient_mul hnp.symm, Nat.totient_prime hp, Nat.cast_mul,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  simp only [one_div, mul_inv_rev]
  ring

theorem selbergJ_prime_decomposition (M W : ℕ) {p : ℕ} (hp : p.Prime) (hc : ¬p ∣ M) :
    selbergJ (sieveSupport M W) = selbergJ (sieveSupport (M * p) W) +
      (1 / ((p : ℝ) - 1)) * selbergJ (sieveSupport (M * p) (W / p)) := by
  rw [← selbergJ_prime_multiples M W hp hc, sieveSupport_delete_prime M W hp]
  unfold selbergJ
  exact (sum_filter_add_sum_filter_not (s := sieveSupport M W)
    (p := fun n => p ∣ n) (f := fun n => (ArithmeticFunction.moebius n : ℝ) ^ 2 / n.totient)).symm.trans
    (add_comm _ _)

theorem jSum_prime_decomposition (M : ℕ) {p : ℕ} (hp : p.Prime) (hc : ¬p ∣ M) (X : ℝ) :
    jSum M X = jSum (M * p) X + (1 / ((p : ℝ) - 1)) * jSum (M * p) (X / p) := by
  simp only [jSum, Nat.floor_div_natCast]
  exact selbergJ_prime_decomposition M _ hp hc

end BrunTitchmarsh

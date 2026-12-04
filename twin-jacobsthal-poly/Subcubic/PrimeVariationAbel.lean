import Subcubic.FiniteVariationAbel
import Oppermann.Richert

/-! Total-variation Abel bounds for actual half-open prime bins. The reciprocal
prime-prefix estimate is an explicit hypothesis, not inferred from a one-sided
interval estimate or from the existing partial Mertens product input. -/
namespace Subcubic
namespace VariationAbel
open Oppermann
open scoped BigOperators

noncomputable def primeReciprocalPrefix (t : ℝ) : ℝ :=
  ∑ p ∈ primeWindow 0 t, 1/(p : ℝ)

theorem primeWindow_zero_union {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    primeWindow 0 a ∪ primeWindow a b = primeWindow 0 b := by
  classical
  ext p
  simp only [Finset.mem_union, mem_primeWindow]
  constructor
  · rintro (⟨hp,h0,hpa⟩ | ⟨hp,hap,hpb⟩)
    · exact ⟨hp,h0,hpa.trans_le hab⟩
    · exact ⟨hp,ha.trans hap,hpb⟩
  · rintro ⟨hp,h0,hpb⟩
    by_cases hpa : (p : ℝ) < a
    · exact Or.inl ⟨hp,h0,hpa⟩
    · exact Or.inr ⟨hp,le_of_not_gt hpa,hpb⟩

theorem primeReciprocalPrefix_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    primeReciprocalPrefix b - primeReciprocalPrefix a =
      ∑ p ∈ primeWindow a b, 1/(p : ℝ) := by
  classical
  have hd : Disjoint (primeWindow 0 a) (primeWindow a b) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (not_lt.mpr (mem_primeWindow.mp hq).2.1) (mem_primeWindow.mp hp).2.2
  have h := Finset.sum_union (f := fun p : ℕ => 1/(p : ℝ)) hd
  rw [primeWindow_zero_union ha hab] at h
  unfold primeReciprocalPrefix
  linarith

theorem loglog_rpow_increment_le {X a b : ℝ} (hX : 1 < X)
    (ha : 0 < a) (hb : 0 < b) :
    Real.log (Real.log (X^b)) - Real.log (Real.log (X^a)) ≤ (b-a)/a := by
  have hXp : 0 < X := by linarith
  rw [Real.log_rpow hXp, Real.log_rpow hXp,
      Real.log_mul hb.ne' (Real.log_pos hX).ne',
      Real.log_mul ha.ne' (Real.log_pos hX).ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have he : b/a-1 = (b-a)/a := by field_simp
  rw [he] at h
  linarith

theorem prime_bins_upper_of_endpoint_error (w b : ℕ → ℝ) (n : ℕ)
    {X C E : ℝ} (hX : 1 < X)
    (hb : ∀ i ≤ n+1, 0 < b i)
    (hstep : ∀ i ≤ n, b i ≤ b (i+1))
    (hw : ∀ i ≤ n, 0 ≤ w i)
    (herr : ∀ i ≤ n+1,
      |primeReciprocalPrefix (X^(b i)) - Real.log (Real.log (X^(b i))) - C| ≤ E) :
    (∑ i ∈ Finset.range (n+1),
      w i * ∑ p ∈ primeWindow (X^(b i)) (X^(b (i+1))), 1/(p : ℝ)) ≤
      (∑ i ∈ Finset.range (n+1), w i * ((b (i+1)-b i)/b i)) +
        E * (w 0 + w n + ∑ i ∈ Finset.range n, |w i-w (i+1)|) := by
  have hXp : 0 < X := by linarith
  have h := weighted_bins_upper w
    (fun i => primeReciprocalPrefix (X^(b i)))
    (fun i => Real.log (Real.log (X^(b i))))
    (fun i => (b (i+1)-b i)/b i) n herr hw (fun i hi =>
      loglog_rpow_increment_le hX (hb i (by omega)) (hb (i+1) (by omega)))
  have he : (∑ i ∈ Finset.range (n+1),
      w i * (primeReciprocalPrefix (X^(b (i+1)))-primeReciprocalPrefix (X^(b i)))) =
      ∑ i ∈ Finset.range (n+1),
        w i * ∑ p ∈ primeWindow (X^(b i)) (X^(b (i+1))), 1/(p : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [primeReciprocalPrefix_sub (Real.rpow_pos_of_pos hXp _).le
      (Real.rpow_le_rpow_of_exponent_le hX.le (hstep i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))]
  rw [he, boundaryVariation_of_nonneg w n (hw 0 (Nat.zero_le _)) (hw n le_rfl)] at h
  exact h

theorem prime_prefix_uniform_error {z V C t : ℝ} (hz : 1 < z) (hV : 0 ≤ V)
    (ht : z ≤ t)
    (herr : |primeReciprocalPrefix t - Real.log (Real.log t)-C| ≤ V/(2*(Real.log t)^3)) :
    |primeReciprocalPrefix t - Real.log (Real.log t)-C| ≤ V/(2*(Real.log z)^3) := by
  have hzpos : 0 < z := by linarith
  have hlog : Real.log z ≤ Real.log t := Real.log_le_log hzpos ht
  have hpow := pow_le_pow_left₀ (Real.log_pos hz).le hlog 3
  have hden : 0 < 2*(Real.log z)^3 := mul_pos (by norm_num) (pow_pos (Real.log_pos hz) 3)
  exact herr.trans (div_le_div_of_nonneg_left hV hden
    (mul_le_mul_of_nonneg_left hpow (by norm_num)))

theorem prime_bins_upper_of_prefix_error (w b : ℕ → ℝ) (n : ℕ)
    {X z V C : ℝ} (hX : 1 < X) (hz : 1 < z) (hV : 0 ≤ V)
    (hb : ∀ i ≤ n+1, 0 < b i)
    (hstep : ∀ i ≤ n, b i ≤ b (i+1))
    (hw : ∀ i ≤ n, 0 ≤ w i)
    (hzbase : z ≤ X^(b 0))
    (hprefix : ∀ t : ℝ, z ≤ t →
      |primeReciprocalPrefix t - Real.log (Real.log t)-C| ≤ V/(2*(Real.log t)^3)) :
    (∑ i ∈ Finset.range (n+1),
      w i * ∑ p ∈ primeWindow (X^(b i)) (X^(b (i+1))), 1/(p : ℝ)) ≤
      (∑ i ∈ Finset.range (n+1), w i * ((b (i+1)-b i)/b i)) +
        (V/(2*(Real.log z)^3)) *
          (w 0 + w n + ∑ i ∈ Finset.range n, |w i-w (i+1)|) := by
  apply prime_bins_upper_of_endpoint_error w b n hX hb hstep hw
  intro i hi
  have hbi : b 0 ≤ b i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (hstep i (by omega))
  have ht := hzbase.trans (Real.rpow_le_rpow_of_exponent_le hX.le hbi)
  exact prime_prefix_uniform_error hz hV ht (hprefix _ ht)

end VariationAbel
end Subcubic

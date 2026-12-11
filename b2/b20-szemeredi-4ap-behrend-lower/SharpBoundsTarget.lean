import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Rankin-O'Bryant 4-AP-free set lower bound constant `C₄`.
    For all sufficiently large `N`, there exists a 4-AP-free subset `A ⊆ {1, ..., N}` with
    `|A| ≥ N * exp(-C₄ * (log N)^(1/2))`. -/
def B20Szemeredi4apBehrendLowerBound (C4 : ℝ) : Prop :=
  ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ a d : ℕ, 0 < d → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A ∧ a + 3 * d ∈ A)) ∧
      (N : ℝ) * Real.exp (-C4 * Real.sqrt (Real.log (N : ℝ))) ≤ (A.card : ℝ)

end SharpBounds

namespace SharpBounds
open Real Finset

private theorem largeSphereBound (N : ℕ) (hN : 0 < (N:ℝ)) (t : ℝ)
    (ht : 10^24 ≤ t) (ht2 : t^2 = Real.log N) :
    (N:ℝ) * exp (-2.3548201 * t) ≤ rothNumberNat N := by
  let n := ⌈1.698644*t⌉₊
  have htpos : 0 < t := by linarith only [ht]
  have hnLo : 1.698644*t ≤ (n:ℝ) := Nat.le_ceil _
  have hnHi : (n:ℝ) ≤ 1.698644001*t := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 1.698644*t by positivity)
    change (n:ℝ) < _ at h
    linarith only [ht,h]
  have hn : 0 < (n:ℝ) := by linarith only [htpos,hnLo]
  let u := Real.log N / n
  have hun : (n:ℝ)*u = t^2 := by dsimp [u]; field_simp [hn.ne']; linarith only [ht2]
  have huLo : t/2 ≤ u := by
    apply (le_div_iff₀ hn).2
    change t/2*n ≤ Real.log N
    nlinarith only [ht2, mul_le_mul_of_nonneg_right hnHi htpos.le, sq_nonneg t]
  have huHi : u ≤ 0.588704873*t := by
    apply (div_le_iff₀ hn).2
    nlinarith only [ht2,mul_le_mul_of_nonneg_right hnLo htpos.le,sq_nonneg t]
  let d := ⌊exp u / 2⌋₊
  have hdFloor : (d:ℝ) ≤ exp u / 2 := Nat.floor_le (by positivity)
  have hdCeil : exp u / 2 < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have heLarge := Real.add_one_le_exp u
  have hd : 0 < (d:ℝ) := by linarith only [hdCeil,heLarge,huLo,ht]
  have he : exp u ≤ 2.000000002*d := by linarith only [hdCeil,heLarge,huLo,ht]
  have hlog2 : log 2.000000002 ≤ 0.693147183 := by
    rw [show (2.000000002:ℝ)=2*1.000000001 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.000000001)]
  have hdLo := Real.log_le_log (exp_pos _) he
  rw [Real.log_exp, Real.log_mul (by norm_num) hd.ne'] at hdLo
  have hdHi : log d ≤ u := by
    rw [← Real.log_exp u]
    exact Real.log_le_log hd (by linarith only [hdFloor, exp_pos u])
  have hroot : Real.sqrt n ≤ t/200000000 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith only [hnHi, mul_nonneg htpos.le (sub_nonneg.mpr ht)]
  have hlogn : log n ≤ 0.00000001*t := by
    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn)
    rw [Real.log_sqrt hn.le] at hlog
    linarith only [hlog,hroot]
  have hp : (2*d-1)^n ≤ N := by
    apply (Nat.pow_le_pow_left (Nat.sub_le _ _) n).trans
    have hreal : ((2:ℝ)*d)^n ≤ (N:ℝ) := by
      calc
        _ ≤ (exp u)^n := pow_le_pow_left₀ (by positivity) (by linarith only [hdFloor]) _
        _ = exp ((n:ℝ)*u) := (Real.exp_nat_mul _ _).symm
        _ = N := by rw [hun,ht2,Real.exp_log hN]
    exact_mod_cast hreal
  have hmain : (N:ℝ) * exp (-2.3548201*t) ≤ (d:ℝ)^n / ((n:ℝ)*d^2) := by
    apply (Real.log_le_log_iff (mul_pos hN (exp_pos _)) (div_pos (pow_pos hd _) (mul_pos hn (pow_pos hd _)))).mp
    rw [Real.log_mul hN.ne' (exp_pos _).ne',Real.log_exp, Real.log_div (pow_pos hd _).ne' (mul_pos hn (pow_pos hd _)).ne',Real.log_mul hn.ne' (pow_pos hd _).ne',Real.log_pow,Real.log_pow]
    have hlow := mul_le_mul_of_nonneg_left (show u - 0.693147183 ≤ log d by linarith only [hlog2,hdLo]) hn.le
    have hnlog : log N - 0.693147183*n ≤ n*log d := by nlinarith only [hlow,hun,ht2]
    norm_num only [Nat.cast_ofNat]
    linarith only [hnlog,hnHi,huHi,hdHi,hlogn,htpos]
  calc
    _ ≤ _ := hmain
    _ ≤ rothNumberNat ((2*d-1)^n) := by simpa only [Nat.cast_pow, Nat.cast_mul] using Behrend.bound_aux' n d
    _ ≤ _ := by exact_mod_cast rothNumberNat.monotone hp

private theorem denseSet : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ ThreeAPFree (A : Set ℕ) ∧
    (N:ℝ)*Real.exp (-2.3548201*Real.sqrt (Real.log N)) ≤ A.card := by
  refine ⟨⌈Real.exp ((10^24:ℝ)^2)⌉₊, ?_⟩
  intro N hN
  have he : exp ((10^24:ℝ)^2) ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hp := (exp_pos _).trans_le he
  have hl := Real.log_le_log (exp_pos _) he
  rw [Real.log_exp] at hl
  have ht := Real.le_sqrt_of_sq_le hl
  have h := largeSphereBound N hp _ ht (Real.sq_sqrt (by linarith only [hl]))
  obtain ⟨A,hA,hcard,hfree⟩ := addRothNumber_spec (Finset.Ico 1 (N+1))
  rw [addRothNumber_Ico, Nat.add_sub_cancel] at hcard
  refine ⟨A, ?_, hfree, hcard ▸ h⟩
  intro a ha
  have ha' := Finset.mem_Ico.mp (hA ha)
  exact Finset.mem_Icc.mpr ⟨ha'.1, by omega⟩

theorem target_bound : B20Szemeredi4apBehrendLowerBound (23548201/10000000) := by
  obtain ⟨N0, hs⟩ := denseSet
  refine ⟨N0, ?_⟩
  intro N hN
  obtain ⟨A,hA,hfree,hcard⟩ := hs N hN
  refine ⟨A,hA,?_,?_⟩
  rotate_left
  · convert hcard using 1 <;> norm_num
  intro a d hd hap
  have eqn := hfree hap.1 hap.2.1 hap.2.2.1 (by omega)
  omega
end SharpBounds

#print axioms SharpBounds.target_bound

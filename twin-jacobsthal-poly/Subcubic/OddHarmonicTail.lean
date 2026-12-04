import Subcubic.DyadicLogCertificate

/-! The telescoping odd harmonic lower bound used in the infinite branch
of Lemma 4.5. This is proved for every base index, then specialized at 1860. -/
namespace Subcubic
open scoped BigOperators

def oddHarmonic (M : ℕ) : ℚ := ∑ j ∈ Finset.range M, 1/(2*j+1:ℕ)

theorem oddHarmonic_succ (M : ℕ) :
    oddHarmonic (M+1)=oddHarmonic M+1/(2*M+1:ℕ) := by
  exact Finset.sum_range_succ _ _

theorem odd_reciprocal_log_step (j : ℕ) :
    (1/2:ℝ)*(Real.log (2*(j+1:ℕ)+1)-Real.log (2*j+1:ℕ)) < 1/(2*j+1:ℕ) := by
  have ha : (0:ℝ)<(2*j+1:ℕ) := by positivity
  have hratio : (0:ℝ)<((2*(j+1:ℕ)+1:ℕ):ℝ)/(2*j+1:ℕ) := by positivity
  have hne : ((2*(j+1:ℕ)+1:ℕ):ℝ)/(2*j+1:ℕ) ≠ 1 := by
    apply ne_of_gt
    apply (one_lt_div ha).mpr
    push_cast
    linarith
  have hh := Real.log_lt_sub_one_of_pos hratio hne
  rw [Real.log_div (by positivity) ha.ne'] at hh
  have he : ((2*(j+1:ℕ)+1:ℕ):ℝ)/(2*j+1:ℕ)-1=2/(2*j+1:ℕ) := by
    push_cast
    field_simp
    <;> ring
  rw [he] at hh
  push_cast at hh ⊢
  simp only [div_eq_mul_inv] at hh ⊢
  linarith

theorem oddHarmonic_log_increment {m M : ℕ} (hM : m ≤ M) :
    (oddHarmonic m:ℝ)+(1/2)*(Real.log (2*M+1:ℕ)-Real.log (2*m+1:ℕ)) ≤
      (oddHarmonic M:ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have hs := odd_reciprocal_log_step M
    rw [oddHarmonic_succ]
    push_cast
    push_cast at ih hs
    linarith

theorem oddHarmonic_real_tail {W : ℝ} {m : ℕ} (hW : 0 < W)
    (hm : (m:ℝ) ≤ (W+1)/2) :
    (oddHarmonic m:ℝ)+(1/2)*(Real.log W-Real.log (2*m+1:ℕ)) <
      (oddHarmonic ⌊(W+1)/2⌋₊:ℝ) := by
  have hmM : m ≤ ⌊(W+1)/2⌋₊ := Nat.le_floor hm
  have hi := oddHarmonic_log_increment hmM
  have ht := Nat.lt_floor_add_one ((W+1)/2)
  have htop : W < ((2*⌊(W+1)/2⌋₊+1:ℕ):ℝ) := by push_cast; linarith
  have hl := Real.log_lt_log hW htop
  linarith

theorem oddHarmonic_tail_3721 {W : ℝ} (hW : 3721 ≤ W) :
    (oddHarmonic 1860:ℝ)+(1/2)*Real.log (W/3721) <
      (oddHarmonic ⌊(W+1)/2⌋₊:ℝ) := by
  have h := oddHarmonic_real_tail (m := 1860) (by linarith : 0<W) (by norm_num; linarith)
  norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at h
  rwa [Real.log_div (by linarith : W≠0) (by norm_num)]

end Subcubic

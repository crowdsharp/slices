import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Carleman's Inequality:
    for every `n : ℕ` and positive `a : Fin n → ℝ`,
    `∑ k, (∏ j ≤ k, a j)^(1/(k+1)) ≤ C · ∑ k, a k` (sharp `C = e`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (∀ i : Fin n, 0 < a i) →
    (∑ k : Fin n, (∏ j : Fin n, if j.1 ≤ k.1 then a j else 1) ^ ((1 : ℝ) / ((k.1 : ℝ) + 1))) ≤
      C * ∑ k : Fin n, a k

end SharpBounds

namespace SharpBounds

private noncomputable def carlemanWeight (j : ℕ) : ℝ :=
  ((j:ℝ)+2)^(j+1)/((j:ℝ)+1)^j

private theorem weightPos (j : ℕ) : 0 < carlemanWeight j := by
  unfold carlemanWeight
  positivity

private theorem weightProd (n : ℕ) :
    (∏ j ∈ Finset.range n,carlemanWeight j) = ((n:ℝ)+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih]
    unfold carlemanWeight
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by positivity),Nat.cast_succ]
    ring_nf

private theorem scaledWeight (j : ℕ) : carlemanWeight j/((j:ℝ)+1) ≤ Real.exp 1 := by
  let x : ℝ := (j:ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < (x+1)/x := by positivity
  have he : carlemanWeight j/((j:ℝ)+1) = ((x+1)/x)^(j+1) := by
    unfold carlemanWeight
    rw [div_div,div_pow,pow_succ x]
    congr 2 <;> dsimp [x] <;> ring
  rw [he,← Real.log_le_log_iff (pow_pos hy _) (Real.exp_pos _),Real.log_pow, Real.log_exp]
  have hl := Real.log_le_sub_one_of_pos hy
  have hz : x*((x+1)/x-1)=1 := by field_simp [hx.ne']; ring
  push_cast
  change x*Real.log ((x+1)/x) ≤ 1
  exact (mul_le_mul_of_nonneg_left hl hx.le).trans_eq hz

private noncomputable def geometric (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n,a j)^((n:ℝ)⁻¹)

private theorem geometricStep (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (n : ℕ) :
    geometric a (n+1) ≤
      (∑ j ∈ Finset.range (n+1),carlemanWeight j*a j)/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  let s := Finset.range (n+1)
  have hcount : (∑ _ ∈ s, (1:ℝ)) = (n:ℝ)+1 := by simp [s]
  have hsum : 0 < ∑ _ ∈ s, (1:ℝ) := by rw [hcount]; positivity
  have hg := Real.geom_mean_le_arith_mean s (fun _ => (1:ℝ)) (fun j => carlemanWeight j*a j)
    (fun _ _ => zero_le_one) hsum (fun j _ => mul_nonneg (weightPos j).le (ha j).le)
  simp only [Real.rpow_one,one_mul,hcount] at hg
  have hpw : 0 < (n:ℝ)+2 := by positivity
  have hpn : 0 < (n:ℝ)+1 := by positivity
  have hp : 0 ≤ ∏ j ∈ s,a j := Finset.prod_nonneg fun j _ => (ha j).le
  have hpow : (((n:ℝ)+2)^(n+1))^(((n:ℝ)+1)⁻¹) = (n:ℝ)+2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hpw.le,Nat.cast_succ,mul_inv_cancel₀ hpn.ne',Real.rpow_one]
  have hw : (∏ j ∈ s,carlemanWeight j) = ((n:ℝ)+2)^(n+1) := by
    simpa [s,Nat.cast_succ,show ∀ x : ℝ,x+1+1=x+2 by intro x; ring] using weightProd (n+1)
  rw [Finset.prod_mul_distrib,hw,Real.mul_rpow (by positivity) hp,hpow] at hg
  have hg' : ((n:ℝ)+2)*geometric a (n+1) ≤
      (∑ j ∈ s,carlemanWeight j*a j)/((n:ℝ)+1) := by
    simpa only [geometric,Nat.cast_succ,s] using hg
  rw [← div_div]
  exact (le_div_iff₀ hpw).2 (by simpa only [mul_comm] using hg')

private theorem geometricSum (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (n : ℕ) :
    (∑ j ∈ Finset.range n,geometric a (j+1))+
       (∑ j ∈ Finset.range n,carlemanWeight j*a j)/((n:ℝ)+1) ≤
      ∑ j ∈ Finset.range n,carlemanWeight j*a j/((j:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := geometricStep a ha n
    rw [Finset.sum_range_succ] at hs
    let S := ∑ j ∈ Finset.range n,carlemanWeight j*a j
    let T := carlemanWeight n*a n
    have h1 : 0 < (n:ℝ)+1 := by positivity
    have h2 : 0 < (n:ℝ)+2 := by positivity
    have he : (S+T)/(((n:ℝ)+1)*((n:ℝ)+2))+(S+T)/((n:ℝ)+2) =
        S/((n:ℝ)+1)+T/((n:ℝ)+1) := by field_simp [h1.ne',h2.ne'] <;> ring
    simp only [Finset.sum_range_succ,Nat.cast_succ]
    change (∑ j ∈ Finset.range n,geometric a (j+1))+geometric a (n+1)+
        (S+T)/((n:ℝ)+1+1) ≤
      (∑ j ∈ Finset.range n,carlemanWeight j*a j/((j:ℝ)+1))+T/((n:ℝ)+1)
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    change geometric a (n+1) ≤ (S+T)/(((n:ℝ)+1)*((n:ℝ)+2)) at hs
    change (∑ j ∈ Finset.range n,geometric a (j+1))+S/((n:ℝ)+1) ≤ _ at ih
    linarith only [he,hs,ih]

theorem target_bound : target_pred (27182818286/10000000000) := by
  intro n a ha
  let b (j : ℕ) := if h : j<n then a ⟨j,h⟩ else 1
  have hb (j : ℕ) : 0 < b j := by unfold b; split; exact ha _; exact zero_lt_one
  have hba (j : Fin n) : b j.val = a j := by simp [b,j.isLt]
  have hn : 0 ≤ (∑ j ∈ Finset.range n,carlemanWeight j*b j)/((n:ℝ)+1) := by
    exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (weightPos j).le (hb j).le)
      (by positivity)
  have hsum := (le_add_of_nonneg_right hn).trans (geometricSum b hb n)
  have hweight (j : ℕ) : carlemanWeight j*b j/((j:ℝ)+1) ≤
      (27182818286/10000000000:ℝ)*b j := by
    have hE : Real.exp 1 ≤ (27182818286/10000000000:ℝ) :=
      Real.exp_one_lt_d9.le.trans (by norm_num)
    have hj := mul_le_mul_of_nonneg_right ((scaledWeight j).trans hE) (hb j).le
    simpa only [div_mul_eq_mul_div] using hj
  have hh := hsum.trans (Finset.sum_le_sum fun j _ => hweight j)
  rw [← Finset.mul_sum,← Fin.sum_univ_eq_sum_range (fun j => b j),
      ← Fin.sum_univ_eq_sum_range (fun j => geometric b (j+1))] at hh
  simp only [hba] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro k _
  unfold geometric
  rw [Nat.cast_succ,one_div]
  congr 1
  simp only [← hba]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => if j ≤ k.val then b j else 1),← Finset.prod_filter]
  have he : (Finset.range n).filter (fun j => j ≤ k.val) = Finset.range (k.val+1) := by
    ext j
    simp only [Finset.mem_range,Finset.mem_filter]
    have hk := k.isLt
    omega
  rw [he]

end SharpBounds

#print axioms SharpBounds.target_bound

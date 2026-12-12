import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Carlson's Inequality:
    `(∑ k, a k)^4 ≤ C · (∑ k, (a k)^2) · (∑ k, ((k+1) * a k)^2)` (sharp `C = π²`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ a i) →
    (∑ k : Fin n, a k) ^ 4 ≤
      C * (∑ k : Fin n, (a k) ^ 2) * (∑ k : Fin n, (((k.1 : ℝ) + 1) * a k) ^ 2)

end SharpBounds

namespace SharpBounds

private theorem sumFromOne {f F : ℝ → ℝ} (hF : Continuous F)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt F (f x) x)
    (ha : AntitoneOn f (Set.Ioi 0)) (n : ℕ) :
    (∑ j : Fin n, f ((j.val:ℝ)+1)) ≤ F n-F 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f ((j:ℝ)+1))]
  induction n with
  | zero => simp
  | succ n ih =>
    let k : ℝ := n
    have hk : 0 ≤ k := Nat.cast_nonneg _
    let G (x : ℝ) := F x - f (k+1)*x
    have hmono : MonotoneOn G (Set.Icc k (k+1)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x => f x - f (k+1))
        (convex_Icc _ _) ?_ ?_ ?_
      · exact (hF.sub (continuous_const.mul continuous_id)).continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 := hk.trans_lt hx.1
        convert ((hd x hx0).sub ((hasDerivAt_id x).const_mul (f (k+1)))).hasDerivWithinAt using 1 <;>
          (try funext y) <;> simp [G,Pi.sub_apply,id]
      · intro x hx
        rw [interior_Icc] at hx
        exact sub_nonneg.mpr (ha (hk.trans_lt hx.1) (show 0 < k+1 by linarith only [hk]) hx.2.le)
    have h := hmono (show k ∈ Set.Icc k (k+1) by constructor <;> linarith)
      (show k+1 ∈ Set.Icc k (k+1) by constructor <;> linarith) (by linarith)
    change F k-f (k+1)*k ≤ F (k+1)-f (k+1)*(k+1) at h
    rw [Finset.sum_range_succ,Nat.cast_succ]
    change (∑ j ∈ Finset.range n, f ((j:ℝ)+1))+f (k+1) ≤ F (k+1)-F 0
    linarith only [h,ih]

private theorem kernelSum (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑ j : Fin n, 1/(r^2+((j.val:ℝ)+1)^2)) ≤ Real.pi/(2*r) := by
  let f (x : ℝ) := 1/(r^2+x^2)
  let F (x : ℝ) := Real.arctan (x/r)/r
  have hF : Continuous F := (Real.continuous_arctan.comp (continuous_id.div_const _)).div_const _
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    convert (((Real.hasDerivAt_arctan (x/r)).comp x ((hasDerivAt_id x).div_const r)).div_const r) using 1
    · funext y
      rfl
    · unfold f
      have h1 : 0 < r^2+x^2 := by positivity
      have h2 : 0 < 1+(x/r)^2 := by positivity
      field_simp [hr.ne',h1.ne',h2.ne'] <;> ring
  have ha : AntitoneOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact add_le_add (le_refl _) (pow_le_pow_left₀ (le_of_lt hx) hxy 2)
  have h := sumFromOne hF (fun x _ => hd x) ha n
  calc
    _ ≤ F n-F 0 := h
    _ ≤ _ := by
      have hp := div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two ((n:ℝ)/r)).le hr.le
      simpa [F,div_div] using hp

theorem target_bound : target_pred (986960440108936/100000000000000) := by
  intro n a ha
  let A := ∑ j : Fin n, ((((j.val:ℝ)+1)*a j)^2)
  let B := ∑ j : Fin n, a j^2
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hB : B=0
  · have hz (j : Fin n) : a j=0 := by
      have hj := Finset.single_le_sum (f:=fun i : Fin n => a i^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      change a j^2 ≤ B at hj
      rw [hB] at hj
      nlinarith only [hj,sq_nonneg (a j)]
    simp [hz]
  have hBp : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  have hAB : B ≤ A := by
    apply Finset.sum_le_sum
    intro j _
    apply pow_le_pow_left₀ (ha j)
    exact le_mul_of_one_le_left (ha j) (by linarith only [Nat.cast_nonneg (α:=ℝ) j.val])
  have hAp : 0 < A := hBp.trans_le hAB
  let r := Real.sqrt (A/B)
  have hr : 0 < r := Real.sqrt_pos_of_pos (div_pos hAp hBp)
  have hr2 : r^2=A/B := Real.sq_sqrt (div_nonneg hAp.le hBp.le)
  let w (j : Fin n) := r^2+((j.val:ℝ)+1)^2
  have hw (j : Fin n) : 0 < w j := by unfold w; positivity
  let u (j : Fin n) := Real.sqrt (w j)*a j
  let v (j : Fin n) := 1/Real.sqrt (w j)
  have huv (j : Fin n) : u j*v j=a j := by
    have hsp := Real.sqrt_pos_of_pos (hw j)
    unfold u v
    field_simp [hsp.ne']
  have hu2 (j : Fin n) : u j^2 = r^2*a j^2+(((j.val:ℝ)+1)*a j)^2 := by
    unfold u
    rw [mul_pow,Real.sq_sqrt (hw j).le]
    unfold w
    ring
  have hv2 (j : Fin n) : v j^2 = 1/w j := by
    unfold v
    rw [div_pow,one_pow,Real.sq_sqrt (hw j).le]
  have hU : (∑ j : Fin n,u j^2) = 2*A := by
    simp only [hu2,Finset.sum_add_distrib,← Finset.mul_sum]
    change r^2*B+A=2*A
    rw [hr2]
    field_simp [hBp.ne'] <;> ring
  have hV : (∑ j : Fin n,v j^2) ≤ Real.pi/(2*r) := by
    simpa only [hv2,w] using kernelSum n hr
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simp only [huv,hU] at hC
  have hS : (∑ j : Fin n,a j)^2 ≤ Real.pi*A/r := by
    calc
      _ ≤ _ := hC
      _ ≤ (2*A)*(Real.pi/(2*r)) := mul_le_mul_of_nonneg_left hV (by positivity)
      _ = _ := by field_simp [hr.ne'] <;> ring
  have hs := pow_le_pow_left₀ (sq_nonneg (∑ j : Fin n,a j)) hS 2
  rw [← pow_mul] at hs
  have hsimpl : (Real.pi*A/r)^2=Real.pi^2*A*B := by
    rw [div_pow,mul_pow,hr2]
    field_simp [hAp.ne',hBp.ne'] <;> ring
  rw [hsimpl] at hs
  have hpi : Real.pi^2 ≤ (986960440108936/100000000000000:ℝ) :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2).trans (by norm_num)
  change _ ≤ (986960440108936/100000000000000:ℝ)*B*A
  calc
    _ ≤ Real.pi^2*(A*B) := by simpa only [mul_assoc] using hs
    _ ≤ _ * (A*B) := mul_le_mul_of_nonneg_right hpi (mul_nonneg hAp.le hBp.le)
    _ = _ := by ring

end SharpBounds

#print axioms SharpBounds.target_bound

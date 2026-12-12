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
import Mathlib.Data.Fintype.Prod

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hilbert's Double Series Inequality:
    `∑ j, ∑ k, a j * b k / (j + k + 2) ≤ C · √(∑ a_j²) · √(∑ b_k²)` (sharp `C = π`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ a i) → (∀ i : Fin n, 0 ≤ b i) →
    (∑ j : Fin n, ∑ k : Fin n, a j * b k / ((j.1 : ℝ) + (k.1 : ℝ) + 2)) ≤
      C * Real.sqrt (∑ j : Fin n, (a j) ^ 2) * Real.sqrt (∑ k : Fin n, (b k) ^ 2)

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

private theorem hilbertKernel (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑ j : Fin n, 1/((r+((j.val:ℝ)+1))*Real.sqrt ((j.val:ℝ)+1))) ≤
      Real.pi/Real.sqrt r := by
  let f (x : ℝ) := 1/((r+x)*Real.sqrt x)
  let F (x : ℝ) := (2/Real.sqrt r)*Real.arctan (Real.sqrt x/Real.sqrt r)
  have hw : 0 < Real.sqrt r := Real.sqrt_pos_of_pos hr
  have hF : Continuous F := continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.div_const _))
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F (f x) x := by
    have hsp := Real.sqrt_pos_of_pos hx
    have h1 : 0 < r+x := by positivity
    have h2 : 0 < 1+x/r := by positivity
    convert (((Real.hasDerivAt_arctan (Real.sqrt x/Real.sqrt r)).comp x
      ((Real.hasDerivAt_sqrt hx.ne').div_const (Real.sqrt r))).const_mul (2/Real.sqrt r)) using 1
    · funext t
      rfl
    · unfold f
      rw [div_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hr.le]
      field_simp [hw.ne',hsp.ne',h1.ne',hr.ne',h2.ne']
      rw [Real.sq_sqrt hr.le]
      <;> ring
  have ha : AntitoneOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    apply div_le_div_of_nonneg_left (by norm_num) (by
      have hx' : 0 < x := hx
      positivity)
    exact mul_le_mul (add_le_add (le_refl r) hxy) (Real.sqrt_le_sqrt hxy)
      (Real.sqrt_nonneg _) (by have hy' : 0 < y := hy; positivity)
  have h := sumFromOne hF hd ha n
  calc
    _ ≤ F n-F 0 := h
    _ ≤ (2/Real.sqrt r)*(Real.pi/2) := by
      simpa only [F,Nat.cast_zero,Real.sqrt_zero,zero_div,Real.arctan_zero,mul_zero,sub_zero]
        using mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (by positivity : 0 ≤ 2/Real.sqrt r)
    _ = _ := by ring

theorem target_bound : target_pred (314159265358979324/100000000000000000) := by
  intro n a b ha hb
  let p (i : Fin n) := (i.val:ℝ)+1
  let w (i : Fin n) := Real.sqrt (p i)
  let d (i j : Fin n) := p i+p j
  have hp (i : Fin n) : 0 < p i := by unfold p; positivity
  have hw (i : Fin n) : 0 < w i := Real.sqrt_pos_of_pos (hp i)
  have hd (i j : Fin n) : 0 < d i j := add_pos (hp i) (hp j)
  have hrow (i : Fin n) : (∑ j : Fin n,1/(d i j*w j)) ≤ Real.pi/w i := hilbertKernel n (hp i)
  let U (ij : Fin n × Fin n) := Real.sqrt (w ij.1/(d ij.1 ij.2*w ij.2))*a ij.1
  let V (ij : Fin n × Fin n) := Real.sqrt (w ij.2/(d ij.1 ij.2*w ij.1))*b ij.2
  have hpw (i j : Fin n) : 0 ≤ w i/(d i j*w j) := div_nonneg (hw i).le (mul_pos (hd i j) (hw j)).le
  have hpu (i j : Fin n) : 0 ≤ w j/(d i j*w i) := div_nonneg (hw j).le (mul_pos (hd i j) (hw i)).le
  have huv (i j : Fin n) : U (i,j)*V (i,j) = a i*b j/d i j := by
    have hh : Real.sqrt (w i/(d i j*w j))*Real.sqrt (w j/(d i j*w i)) = 1/d i j := by
      rw [← Real.sqrt_mul (hpw i j),
        show (w i/(d i j*w j))*(w j/(d i j*w i))=(1/d i j)^2 by
          field_simp [(hw i).ne',(hw j).ne',(hd i j).ne'] <;> ring,
        Real.sqrt_sq (by positivity)]
    calc
      _ = (a i*b j)*(Real.sqrt (w i/(d i j*w j))*Real.sqrt (w j/(d i j*w i))) := by
        unfold U V
        ring
      _ = _ := by rw [hh]; ring
  have hsum {a : Fin n → ℝ} (i : Fin n) :
      (∑ j : Fin n, (Real.sqrt (w i/(d i j*w j))*a i)^2) ≤ Real.pi*a i^2 := by
    have he (j : Fin n) : (Real.sqrt (w i/(d i j*w j))*a i)^2 =
        (a i^2*w i)*(1/(d i j*w j)) := by
      rw [mul_pow,Real.sq_sqrt (hpw i j)]
      ring
    simp only [he,← Finset.mul_sum]
    calc
      _ ≤ (a i^2*w i)*(Real.pi/w i) :=
        mul_le_mul_of_nonneg_left (hrow i) (by positivity)
      _ = _ := by field_simp [(hw i).ne'] <;> ring
  have hU : (∑ ij : Fin n × Fin n,U ij^2) ≤ Real.pi*∑ i : Fin n,a i^2 := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hsum i
  have hV : (∑ ij : Fin n × Fin n,V ij^2) ≤ Real.pi*∑ j : Fin n,b j^2 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have he (i j : Fin n) : d i j = d j i := add_comm _ _
    simpa only [V,he] using (hsum (a:=b) j)
  let S := ∑ i : Fin n,∑ j : Fin n,a i*b j/d i j
  let A := ∑ i : Fin n,a i^2
  let B := ∑ j : Fin n,b j^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hS : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro i _
    exact Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (ha i) (hb j)) (hd i j).le
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ U V
  rw [Fintype.sum_prod_type] at hc
  simp only [huv] at hc
  have hV0 : 0 ≤ ∑ ij : Fin n × Fin n,V ij^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : S^2 ≤ (Real.pi*A)*(Real.pi*B) := hc.trans
    (mul_le_mul hU hV hV0 (mul_nonneg Real.pi_pos.le hA))
  have hsBound : S ≤ Real.pi*Real.sqrt A*Real.sqrt B := by
    apply (sq_le_sq₀ hS (by positivity)).1
    rw [mul_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
    convert hE using 1 <;> ring
  have hpi : Real.pi ≤ (314159265358979324/100000000000000000:ℝ) :=
    Real.pi_lt_d20.le.trans (by norm_num)
  have hc' := hsBound.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg A)) (Real.sqrt_nonneg B))
  have hd' (i j : Fin n) : d i j = (i.val:ℝ)+(j.val:ℝ)+2 := by unfold d p; ring
  simpa only [S,hd',A,B] using hc'

end SharpBounds

#print axioms SharpBounds.target_bound

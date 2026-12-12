import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Ky Fan's Inequality on `(0, 1/2]`:
    `∏ (a_i / (1 - a_i)) ≤ C · (ā / (1 - ā))^n` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    1 ≤ n → (∀ i : Fin n, 0 < a i ∧ a i ≤ (1 : ℝ) / 2) →
    let avg := (∑ i : Fin n, a i) / (n : ℝ)
    (∏ i : Fin n, a i / (1 - a i)) ≤ C * (avg / (1 - avg)) ^ n

end SharpBounds

namespace SharpBounds

private noncomputable def logOdds (x : ℝ) := Real.log x-Real.log (1-x)

private theorem logOddsDeriv {x : ℝ} (hx : x ∈ Set.Ioc 0 (1/2:ℝ)) :
    HasDerivAt logOdds (1/(x*(1-x))) x := by
  have h1 : 0 < 1-x := by linarith only [hx.2]
  have hd := (Real.hasDerivAt_log hx.1.ne').sub
    ((Real.hasDerivAt_log h1.ne').comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)))
  convert hd using 1
  · funext y
    rfl
  · simp only [id_eq,zero_sub,mul_neg,neg_sub]
    field_simp [hx.1.ne',h1.ne'] <;> ring

private theorem logOddsConcave : ConcaveOn ℝ (Set.Ioc 0 (1/2:ℝ)) logOdds := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioc _ _)
  · exact fun t ht => (logOddsDeriv ht).continuousAt.continuousWithinAt
  · exact fun t ht => (logOddsDeriv (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : x ∈ Set.Ioc 0 (1/2:ℝ) := interior_subset hx
    have hy' : y ∈ Set.Ioc 0 (1/2:ℝ) := interior_subset hy
    rw [(logOddsDeriv hx').deriv,(logOddsDeriv hy').deriv]
    have hh : x*(1-x) ≤ y*(1-y) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy)
        (show 0 ≤ 1-x-y by linarith only [hx'.2,hy'.2])]
    apply div_le_div_of_nonneg_left (by norm_num) _ hh
    exact mul_pos hx'.1 (by linarith only [hx'.2])

theorem target_bound : target_pred (1) := by
  intro n a hn ha
  let avg := (∑ i : Fin n,a i)/(n:ℝ)
  have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : 0 < ∑ i : Fin n, a i := by
    apply Finset.sum_pos
    · exact fun i _ => (ha i).1
    · exact ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have hAvg : avg ∈ Set.Ioc 0 (1/2:ℝ) := by
    refine ⟨div_pos hs hnp,(div_le_iff₀ hnp).2 ?_⟩
    calc
      _ ≤ ∑ _ : Fin n, (1/2:ℝ) := Finset.sum_le_sum fun i _ => (ha i).2
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hweight : (∑ _ : Fin n, (n:ℝ)⁻¹) = 1 := by
    simp [nsmul_eq_mul,hnp.ne']
  have hj := logOddsConcave.le_map_sum (t:=Finset.univ) (w:=fun _ : Fin n => (n:ℝ)⁻¹)
    (p:=a) (fun _ _ => inv_nonneg.mpr hnp.le) hweight (fun i _ => ha i)
  simp only [smul_eq_mul,← Finset.mul_sum] at hj
  have hav : (n:ℝ)⁻¹*(∑ i : Fin n,a i) = avg := by unfold avg; ring
  rw [hav] at hj
  have hj' : (∑ i : Fin n,logOdds (a i)) ≤ (n:ℝ)*logOdds avg := by
    rw [mul_comm (n:ℝ)⁻¹, ← div_eq_mul_inv] at hj
    exact (div_le_iff₀ hnp).1 hj |>.trans_eq (mul_comm _ _)
  have hrat (x : ℝ) (hx : x ∈ Set.Ioc 0 (1/2:ℝ)) : 0 < x/(1-x) :=
    div_pos hx.1 (by linarith only [hx.2])
  have hlog (x : ℝ) (hx : x ∈ Set.Ioc 0 (1/2:ℝ)) : logOdds x = Real.log (x/(1-x)) := by
    rw [logOdds,Real.log_div hx.1.ne' (by linarith only [hx.2])]
  change (∏ i : Fin n,a i/(1-a i)) ≤ 1*(avg/(1-avg))^n
  rw [one_mul, ← Real.log_le_log_iff
    (Finset.prod_pos fun i _ => hrat _ (ha i)) (pow_pos (hrat _ hAvg) _),
    Real.log_prod (fun i _ => (hrat _ (ha i)).ne'),Real.log_pow]
  simpa only [hlog avg hAvg, hlog _ (ha _)] using hj'

end SharpBounds

#print axioms SharpBounds.target_bound

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/b32-euler-gamma-lower-0577/ (exclude .lake/) -/

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace SharpBounds

/-- Certified lower bound `c` on the Euler–Mascheroni constant `γ = lim (H_n - log n)`. -/
def target_pred (c : ℝ) : Prop :=
  0 < c ∧ ∃ γ : ℝ,
    Filter.Tendsto (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹) - Real.log (m : ℝ)) Filter.atTop (nhds γ) ∧
    c ≤ γ

private noncomputable def ulog (x : ℝ) := (x - 1/x)/2

private noncomputable def llog (x : ℝ) := ulog x - ((x-1)^2 - ((x-1)/x)^2)/12

private theorem logBracket (t : ℝ) (ht : 1 ≤ t) :
    llog t ≤ Real.log t ∧ Real.log t ≤ ulog t := by
  let F (x : ℝ) := ulog x - Real.log x
  let G (x : ℝ) := Real.log x - llog x
  have hF (x : ℝ) (hx : 0 < x) : HasDerivAt F ((x-1)^2/(2*x^2)) x := by
    have hInv := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx.ne'
    have hu := ((hasDerivAt_id x).sub hInv).div_const 2
    convert hu.sub (Real.hasDerivAt_log hx.ne') using 1 <;>
      first | rfl | (simp only [id_eq, Pi.div_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]; field_simp [hx.ne'] <;> ring)
  have hG (x : ℝ) (hx : 0 < x) : HasDerivAt G ((x-1)^4/(6*x^3)) x := by
    have hInv := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx.ne'
    have hu := ((hasDerivAt_id x).sub hInv).div_const 2
    have hx1 := (hasDerivAt_id x).sub_const 1
    have hRat : HasDerivAt (fun y : ℝ => (y-1)/y) (1/x^2) x := by
      convert hx1.div (hasDerivAt_id x) hx.ne' using 1 <;>
        first | rfl | (simp only [id_eq]; ring)
    have hcorr := ((hx1.pow 2).sub (hRat.pow 2)).div_const 12
    convert (Real.hasDerivAt_log hx.ne').sub (hu.sub hcorr) using 1 <;>
      first | rfl | (simp only [id_eq, Pi.div_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]; field_simp [hx.ne'] <;> ring)
  have xPos (x : ℝ) (hx : x ∈ Set.Ici (1 : ℝ)) : 0 < x :=
    zero_lt_one.trans_le hx
  have monoF : MonotoneOn F (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ))
    · exact fun x hx => (hF x (xPos x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (hF x (xPos x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hp := xPos x (interior_subset hx)
      rw [(hF x hp).deriv]
      positivity
  have monoG : MonotoneOn G (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ))
    · exact fun x hx => (hG x (xPos x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (hG x (xPos x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hp := xPos x (interior_subset hx)
      rw [(hG x hp).deriv]
      positivity
  have hf := monoF (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr ht) ht
  have hg := monoG (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr ht) ht
  have hf₁ : F 1 = 0 := by norm_num [F,ulog]
  have hg₁ : G 1 = 0 := by norm_num [G,llog,ulog]
  rw [hf₁] at hf
  rw [hg₁] at hg
  exact ⟨sub_nonneg.mp hg, sub_nonneg.mp hf⟩

private noncomputable def upperErr (x : ℝ) := 1/(2*x)

private noncomputable def lowerErr (x : ℝ) := upperErr x - 1/(12*x^2)

private theorem stepBracket (x : ℝ) (hx : 0 < x) :
    lowerErr x - lowerErr (x+1) ≤ Real.log (x+1) - Real.log x - 1/(x+1) ∧
    Real.log (x+1) - Real.log x - 1/(x+1) ≤ upperErr x - upperErr (x+1) := by
  have hx1 : 0 < x+1 := by linarith
  have ht : (1:ℝ) ≤ (x+1)/x := (le_div_iff₀ hx).2 (by linarith)
  obtain ⟨hl,hu⟩ := logBracket _ ht
  rw [Real.log_div hx1.ne' hx.ne'] at hl hu
  have hU : ulog ((x+1)/x) = upperErr x - upperErr (x+1) + 1/(x+1) := by
    unfold ulog upperErr
    field_simp [hx.ne',hx1.ne']
    ring
  have hL : llog ((x+1)/x) = lowerErr x - lowerErr (x+1) + 1/(x+1) := by
    unfold llog ulog lowerErr upperErr
    field_simp [hx.ne',hx1.ne']
    ring
  rw [hU] at hu
  rw [hL] at hl
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

private noncomputable def defect (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - Real.log ((n:ℝ)+1)

private theorem stepDefect (n : ℕ) :
    lowerErr ((n:ℝ)+1) - lowerErr ((n:ℝ)+1+1) ≤ defect n - defect (n+1) ∧
    defect n - defect (n+1) ≤ upperErr ((n:ℝ)+1) - upperErr ((n:ℝ)+1+1) := by
  have h := stepBracket ((n:ℝ)+1) (by positivity)
  have he : defect n - defect (n+1) =
       Real.log ((n:ℝ)+1+1) - Real.log ((n:ℝ)+1) - 1/((n:ℝ)+1+1) := by
    unfold defect
    rw [harmonic_succ (n+1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast
    simp only [one_div]
    ring
  rwa [he]

private theorem tendstoDf :
    Filter.Tendsto defect Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have h := Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 1)
  unfold defect
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h

private theorem fullBracket (n : ℕ) :
    lowerErr ((n:ℝ)+1) ≤ defect n - Real.eulerMascheroniConstant ∧
    defect n - Real.eulerMascheroniConstant ≤ upperErr ((n:ℝ)+1) := by
  have hinv : Filter.Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have hu : Filter.Tendsto (fun n : ℕ => upperErr ((n:ℝ)+1)) Filter.atTop (nhds 0) := by
    have he (x:ℝ) : upperErr x = x⁻¹ / 2 := by
      simp [upperErr, one_div, mul_inv, div_eq_mul_inv,mul_comm]
    simpa only [he, zero_div] using hinv.div_const 2
  have hl : Filter.Tendsto (fun n : ℕ => lowerErr ((n:ℝ)+1)) Filter.atTop (nhds 0) := by
    have he (x:ℝ) : lowerErr x = upperErr x - (x⁻¹)^2 / 12 := by
      simp [lowerErr, one_div, mul_inv, div_eq_mul_inv, mul_comm, inv_pow]
    simpa only [he, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] using hu.sub ((hinv.pow 2).div_const 12)
  have monoU : Monotone (fun n : ℕ => defect n - upperErr ((n:ℝ)+1)) :=
    monotone_nat_of_le_succ fun k => by
      push_cast
      linarith only [(stepDefect k).2]
  have antiL : Antitone (fun n : ℕ => defect n - lowerErr ((n:ℝ)+1)) :=
    antitone_nat_of_succ_le fun k => by
      push_cast
      linarith only [(stepDefect k).1]
  have hU : defect n - upperErr ((n:ℝ)+1) ≤ Real.eulerMascheroniConstant :=
    monoU.ge_of_tendsto
    (by simpa only [sub_zero] using tendstoDf.sub hu) n
  have hL : Real.eulerMascheroniConstant ≤ defect n - lowerErr ((n:ℝ)+1) :=
    antiL.le_of_tendsto
    (by simpa only [sub_zero] using tendstoDf.sub hl) n
  exact ⟨by linarith only [hL], by linarith only [hU]⟩

private theorem errorBracket (n : ℕ) (hn : 1 ≤ n) :
    lowerErr (n:ℝ) ≤ ((harmonic n:ℝ) - Real.log (n:ℝ)) - Real.eulerMascheroniConstant ∧
    ((harmonic n:ℝ) - Real.log (n:ℝ)) - Real.eulerMascheroniConstant ≤ upperErr (n:ℝ) := by
  cases n with
  | zero => omega
  | succ m => simpa only [defect, Nat.cast_succ] using fullBracket m


private noncomputable def quarticErr (x : ℝ) := lowerErr x + 1/(120*x^4)

private noncomputable def qlog (x : ℝ) := llog x + ((x-1)^4-((x-1)/x)^4)/120

private theorem log_le_qlog (t : ℝ) (ht : 1 ≤ t) : Real.log t ≤ qlog t := by
  let F (x : ℝ) := qlog x - Real.log x
  have hF (x : ℝ) (hx : 0 < x) : HasDerivAt F ((x-1)^6 * (x^2+3*x+1)/(30*x^5)) x := by
    have hInv := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx.ne'
    have hu := ((hasDerivAt_id x).sub hInv).div_const 2
    have hx1 := (hasDerivAt_id x).sub_const 1
    have hRat : HasDerivAt (fun y : ℝ => (y-1)/y) (1/x^2) x := by
      convert hx1.div (hasDerivAt_id x) hx.ne' using 1 <;>
        first | rfl | (simp only [id_eq]; ring)
    have hc := ((hx1.pow 2).sub (hRat.pow 2)).div_const 12
    have hq := ((hx1.pow 4).sub (hRat.pow 4)).div_const 120
    convert ((hu.sub hc).add hq).sub (Real.hasDerivAt_log hx.ne') using 1 <;>
      first | rfl | (simp only [id_eq, Pi.div_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]; field_simp [hx.ne'] <;> ring)
  have hpos (x : ℝ) (hx : x ∈ Set.Ici (1 : ℝ)) : 0 < x := zero_lt_one.trans_le hx
  have hM : MonotoneOn F (Set.Ici (1:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hF x (hpos x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (hF x (hpos x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hp := hpos x (interior_subset hx)
      rw [(hF x hp).deriv]
      positivity
  have h := hM (Set.mem_Ici.mpr (le_refl (1:ℝ))) (Set.mem_Ici.mpr ht) ht
  have hz : F 1 = 0 := by norm_num [F,qlog,llog,ulog]
  rw [hz] at h
  exact sub_nonneg.mp h

private theorem quarticStep (x : ℝ) (hx : 0 < x) :
    Real.log (x+1) - Real.log x - 1/(x+1) ≤ quarticErr x - quarticErr (x+1) := by
  have hx1 : 0 < x+1 := by linarith
  have ht : (1:ℝ) ≤ (x+1)/x := (le_div_iff₀ hx).2 (by linarith)
  have h := log_le_qlog _ ht
  rw [Real.log_div hx1.ne' hx.ne'] at h
  have he : qlog ((x+1)/x) = quarticErr x - quarticErr (x+1) + 1/(x+1) := by
    unfold qlog llog ulog quarticErr lowerErr upperErr
    field_simp [hx.ne',hx1.ne']
    ring
  rw [he] at h
  linarith only [h]

private theorem quarticBound (n : ℕ) :
    defect n - quarticErr ((n:ℝ)+1) ≤ Real.eulerMascheroniConstant := by
  have hinv : Filter.Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have he (x:ℝ) : quarticErr x = x⁻¹ / 2 - (x⁻¹)^2 / 12 + (x⁻¹)^4 / 120 := by
    simp [quarticErr, lowerErr, upperErr, one_div, mul_inv, div_eq_mul_inv, mul_comm, inv_pow]
  have hq : Filter.Tendsto (fun n : ℕ => quarticErr ((n:ℝ)+1)) Filter.atTop (nhds 0) := by
    simpa only [he, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_div, sub_zero, add_zero]
      using ((hinv.div_const 2).sub ((hinv.pow 2).div_const 12)).add ((hinv.pow 4).div_const 120)
  have hm : Monotone (fun n : ℕ => defect n - quarticErr ((n:ℝ)+1)) :=
    monotone_nat_of_le_succ fun k => by
      have hr := quarticStep ((k:ℝ)+1) (by positivity)
      have hDiff : defect k - defect (k+1) =
          Real.log ((k:ℝ)+1+1) - Real.log ((k:ℝ)+1) - 1/((k:ℝ)+1+1) := by
        unfold defect
        rw [harmonic_succ (k+1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
        push_cast
        simp only [one_div]
        ring
      push_cast
      linarith only [hr,hDiff]
  exact hm.ge_of_tendsto (by simpa only [sub_zero] using tendstoDf.sub hq) n

private theorem h128 : (harmonic 128 : ℝ) = 72552921080947538317446905633815133414572988188576608701/13353756090997411579403749204440236542538872688049072000 := by
  norm_num [harmonic, Finset.sum_range_succ]

private theorem log128 : Real.log (128:ℝ) = 7 * Real.log 2 := by
  rw [show (128:ℝ)=(2:ℝ)^7 by norm_num, Real.log_pow]
  norm_num

theorem target_bound : target_pred (5772156649015/10000000000000) := by
  refine ⟨by norm_num, Real.eulerMascheroniConstant, ?_, ?_⟩
  · simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using Real.tendsto_harmonic_sub_log
  · have h := quarticBound 127
    have hlog := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 16
    change (harmonic 128 : ℝ) - Real.log (127+1) - quarticErr (127+1) ≤
      Real.eulerMascheroniConstant at h
    rw [show (127+1:ℝ) = 128 by norm_num, h128, log128] at h
    norm_num [quarticErr, lowerErr, upperErr, Finset.sum_range_succ] at h hlog
    linarith only [h,hlog]

#print axioms target_bound

end SharpBounds

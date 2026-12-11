/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b29-harmonic-log-euler-gamma-error/ (exclude .lake/) -/

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Explicit all-`n` harmonic-logarithm remainder `|H_n - log n - γ| ≤ C / n` (`C = 1/2` sharp for all `n ≥ 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ γ : ℝ,
    Filter.Tendsto (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹) - Real.log (m : ℝ)) Filter.atTop (nhds γ) ∧
    ∀ n : ℕ, 1 ≤ n →
      |(∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹) - Real.log (n : ℝ) - γ| ≤ C / (n : ℝ)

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


theorem target_bound : target_pred (1/2) := by
  refine ⟨by norm_num, Real.eulerMascheroniConstant, ?_, ?_⟩
  · simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      using Real.tendsto_harmonic_sub_log
  · intro n hn
    obtain ⟨hL,hU⟩ := errorBracket n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlow : 0 ≤ lowerErr (n:ℝ) := by
      have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      unfold lowerErr upperErr
      rw [sub_nonneg]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [hnR, mul_nonneg hp.le (sub_nonneg.mpr hnR)]
    have hN := hlow.trans hL
    rw [abs_of_nonneg]
    · rw [div_div]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div, upperErr, lowerErr] at hL hU ⊢
      exact hU
    · simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div, upperErr, lowerErr] at hN ⊢
      exact hN

#print axioms target_bound

end SharpBounds

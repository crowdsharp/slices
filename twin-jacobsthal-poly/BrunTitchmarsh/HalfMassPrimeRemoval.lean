import BrunTitchmarsh.CoarseWheelErrorBounds

/-! Remove a single local Euler factor from the absolutely convergent
half-weighted convolution mass. -/
namespace BrunTitchmarsh
open Finset

set_option maxHeartbeats 0

theorem convolutionHalfMass_remove_prime {M p : ℕ} (hp : p.Prime) (hc : p.Coprime M) :
    convolutionHalfMass M = convolutionHalfMass (M*p) *
      (1 + 2 / (((p : ℝ)-1)*(Real.sqrt p-1))) := by
  classical
  let f : Nat.Primes → ℝ := fun q => if (q : ℕ).Coprime M then
    1 + 2 / (((q : ℝ)-1)*(Real.sqrt (q : ℕ)-1)) else 1
  have h1 : HasProd f (convolutionHalfMass M) :=
    convolutionWeight_abs_eulerProduct_unconditional M
  have h2 : HasProd (fun q => if q = (⟨p,hp⟩ : Nat.Primes) then 1 else f q)
      (convolutionHalfMass (M*p)) := by
    have hfun : (fun q : Nat.Primes => if q = (⟨p,hp⟩ : Nat.Primes) then 1 else f q) =
        (fun q : Nat.Primes => if (q : ℕ).Coprime (M*p) then
          1+2/(((q : ℝ)-1)*(Real.sqrt (q : ℕ)-1)) else 1) := by
      funext q
      by_cases he : q = (⟨p,hp⟩ : Nat.Primes)
      · subst q
        have hself : ¬p.Coprime p := by simpa [Nat.Coprime] using hp.ne_one
        simp [Nat.coprime_mul_iff_right, hself]
      · have hne : (q : ℕ) ≠ p := fun h => he (Subtype.ext h)
        have hqp : (q : ℕ).Coprime p := (Nat.coprime_primes q.property hp).mpr hne
        rw [if_neg he]
        dsimp only [f]
        by_cases hqm : (q : ℕ).Coprime M
        · rw [if_pos hqm, if_pos (Nat.coprime_mul_iff_right.mpr ⟨hqm,hqp⟩)]
        · rw [if_neg hqm, if_neg (fun h => hqm (Nat.coprime_mul_iff_right.mp h).1)]
    have hbase := convolutionWeight_abs_eulerProduct_unconditional (M*p)
    apply hbase.congr_fun
    intro q
    exact congrFun hfun q
  have h := eq_mul_of_hasProd_ite h1 (⟨p,hp⟩ : Nat.Primes) (convolutionHalfMass (M*p)) h2
  have hf : f (⟨p,hp⟩ : Nat.Primes) = 1+2/(((p : ℝ)-1)*(Real.sqrt p-1)) := by
    dsimp only [f]
    rw [if_pos hc]
  rw [hf] at h
  exact h

theorem convolutionHalfMass_nonneg (M : ℕ) : 0 ≤ convolutionHalfMass M :=
  tsum_nonneg (fun _ => by positivity)

theorem convolutionHalfMass_2310_sharp_le : convolutionHalfMass 2310 ≤ (14131/10000 : ℝ) := by
  have he := convolutionHalfMass_remove_prime (by decide : Nat.Prime 11)
    (by decide : (11 : ℕ).Coprime 210)
  norm_num at he
  have hs : Real.sqrt 11 ≤ (331663/100000 : ℝ) := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
    have h0 := Real.sqrt_nonneg (11 : ℝ)
    nlinarith
  have hl : (1086329/1000000 : ℝ) ≤ 1+2/(10*(Real.sqrt 11-1)) := by
    have hs1 : 1 < Real.sqrt (11 : ℝ) := by
      have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
      have h0 := Real.sqrt_nonneg (11 : ℝ)
      nlinarith
    have hdiv := (le_div_iff₀ (by nlinarith : 0 < 10*(Real.sqrt 11-1))).mpr
      (show (86329/1000000 : ℝ)*(10*(Real.sqrt 11-1)) ≤ 2 by nlinarith)
    linarith
  have h := mul_le_mul_of_nonneg_left hl (convolutionHalfMass_nonneg 2310)
  have hv := convolutionHalfMass_210_le
  nlinarith

theorem convolutionHalfMass_30030_sharp_le : convolutionHalfMass 30030 ≤ (132815/100000 : ℝ) := by
  have he := convolutionHalfMass_remove_prime (by decide : Nat.Prime 13)
    (by decide : (13 : ℕ).Coprime 2310)
  norm_num at he
  have hs : Real.sqrt 13 ≤ (360556/100000 : ℝ) := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
    have h0 := Real.sqrt_nonneg (13 : ℝ)
    nlinarith
  have hl : (1063965/1000000 : ℝ) ≤ 1+2/(12*(Real.sqrt 13-1)) := by
    have hs1 : 1 < Real.sqrt (13 : ℝ) := by
      have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
      have h0 := Real.sqrt_nonneg (13 : ℝ)
      nlinarith
    have hdiv := (le_div_iff₀ (by nlinarith : 0 < 12*(Real.sqrt 13-1))).mpr
      (show (63965/1000000 : ℝ)*(12*(Real.sqrt 13-1)) ≤ 2 by nlinarith)
    linarith
  have h := mul_le_mul_of_nonneg_left hl (convolutionHalfMass_nonneg 30030)
  have hv := convolutionHalfMass_2310_sharp_le
  nlinarith

end BrunTitchmarsh

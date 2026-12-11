/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-robin-colossally-abundant/ -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Multiplicative factorization of σ(n)/n^{1+ε} over prime powers p^a, underlying colossally abundant maximizers. -/
def robin_ca_factorization_spec : Prop :=
  ∀ (p a : ℕ) (ε : ℝ),
    Nat.Prime p → 0 < ε →
    (((p ^ (a + 1) - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) / ((p : ℝ) ^ ((a : ℝ) * (1 + ε))) ≤
      (1 / (1 - (p : ℝ) ^ (-1 : ℝ))) * ((p : ℝ) ^ (-(a : ℝ) * ε))

theorem target_lemma : robin_ca_factorization_spec := by
  intro p a ε hp _
  let t := (p:ℝ)
  have hp₁ : 1 < t := by
    change (1:ℝ) < (p:ℝ)
    exact_mod_cast hp.one_lt
  have ht : 0 < t := zero_lt_one.trans hp₁
  have hSub : (0:ℝ) < t-1 := sub_pos.mpr hp₁
  have hpow : 1 ≤ p^(a+1) := Nat.one_le_pow _ _ hp.pos
  have hcast : ((p^(a+1)-1:ℕ):ℝ) = t^(a+1)-1 := by
    rw [Nat.cast_sub hpow,Nat.cast_pow,Nat.cast_one]
  have hcast' : ((p-1:ℕ):ℝ) = t-1 := by rw [Nat.cast_sub hp.one_le,Nat.cast_one]
  have he : t^((a:ℝ)*(1+ε)) = t^a*t^((a:ℝ)*ε) := by
    rw [show (a:ℝ)*(1+ε)=(a:ℝ)+(a:ℝ)*ε by ring,Real.rpow_add ht,Real.rpow_natCast]
  have hinv : t^(-(a:ℝ)*ε) = (t^((a:ℝ)*ε))⁻¹ := by
    rw [show -(a:ℝ)*ε = -((a:ℝ)*ε) by ring, Real.rpow_neg ht.le]
  change (((p^(a+1)-1:ℕ):ℝ)/((p-1:ℕ):ℝ))/t^((a:ℝ)*(1+ε)) ≤ _
  rw [hcast,hcast',he]
  change ((t^(a+1)-1)/(t-1))/(t^a*t^((a:ℝ)*ε)) ≤
    (1/(1-t^(-1:ℝ)))*t^(-(a:ℝ)*ε)
  rw [hinv, Real.rpow_neg_one]
  have hrpow : 0 < t^((a:ℝ)*ε) := Real.rpow_pos_of_pos ht _
  have hDen : 1-t⁻¹ ≠ 0 := by
    have hl : t⁻¹ < 1 := by rwa [inv_lt_one₀ ht]
    exact (sub_pos.mpr hl).ne'
  calc
    _ ≤ (t^(a+1)/(t-1))/(t^a*t^((a:ℝ)*ε)) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hSub.le)
        (mul_nonneg (pow_nonneg ht.le _) hrpow.le)
    _ = _ := by
      rw [pow_succ]
      field_simp [ht.ne',hSub.ne',hrpow.ne',pow_ne_zero _ ht.ne',hDen]

#print axioms target_lemma

end CrowdSharp.Lemmas

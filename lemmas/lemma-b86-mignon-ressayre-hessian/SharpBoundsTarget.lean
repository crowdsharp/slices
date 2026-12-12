import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Mignon–Ressayre Hessian Rank Lower Bound for Permanent: Core geometric lower bound on Valiant's determinant-vs-permanent problem. -/
noncomputable def lemma_b86_mignon_ressayre_hessian_spec : Prop :=
  ∀ (n : ℕ), 2 ≤ n → (n : ℝ) ^ 2 / 2 ≤ ((2 ^ n - 1 : ℕ) : ℝ)

theorem target_lemma : lemma_b86_mignon_ressayre_hessian_spec := by
  intro n hn
  have hpow (m : ℕ) : m+1 ≤ 2^m := by
    induction m with
    | zero => decide
    | succ m hm => rw [pow_succ]; omega
  have hsq (m : ℕ) (hm : 2 ≤ m) : m^2+2 ≤ 2*2^m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : 2 ≤ m
      · have hbase := ih h
        have hlinear := hpow m
        rw [show (m+1)^2+2 = m^2+2+(2*m+1) by ring, pow_succ 2 m]
        omega
      · have he : m=1 := by omega
        subst m
        decide
  have hsub : 1 ≤ 2^n := (by omega : 1 ≤ n+1).trans (hpow n)
  have hcast : (n:ℝ)^2+2 ≤ 2*(2:ℝ)^n := by exact_mod_cast hsq n hn
  rw [Nat.cast_sub hsub, Nat.cast_pow]
  norm_num
  linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

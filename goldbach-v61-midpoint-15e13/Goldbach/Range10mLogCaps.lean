import Goldbach.Range10mScore

/-! An explicit choice of Richert parameters closes the target log caps
through 10000000, independently of the frozen source endpoint pipeline. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace TenMillion
open SelbergCounting

theorem log10000000_upper : Real.log 10000000 ≤ (35/16 : ℝ)*Real.log 1600 := by
  have h := Real.strictMonoOn_log.monotoneOn
    (show (0 : ℝ) < 10000000^16 by positivity) (show (0 : ℝ) < 1600^35 by positivity)
    (show (10000000 : ℝ)^16 ≤ 1600^35 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith

theorem log_ratio_le {N : ℕ} (hN : 0 < N) (hmax : N ≤ 10000000) :
    Real.log (N : ℝ)/Real.log 1600 ≤ (35/16 : ℝ) := by
  apply (div_le_iff₀ log1600_pos).mpr
  exact (Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hmax)).trans log10000000_upper

theorem uniform_joint_log_caps {N : ℕ} (hN : 0 < N) (hmax : N ≤ 10000000) :
    (13/8 : ℝ) ≤ (5+1)-2*Real.log (N : ℝ)/Real.log 1600 ∧
    (13/8 : ℝ) ≤ (3+1)-Real.log (N : ℝ)/Real.log 1600 := by
  have h := log_ratio_le hN hmax
  rw [mul_div_assoc]
  constructor <;> linarith

theorem component_joint_log_caps {N a b : ℕ} (hmax : N ≤ 10000000)
    (ha : 0 < a) (hb : 0 < b) (haN : a ≤ N) (hbN : b ≤ N) :
    (13/8 : ℝ) ≤ ((5 : ℕ)+1)-(Real.log (a : ℝ)+Real.log (b : ℝ))/Real.log 1600 ∧
    (13/8 : ℝ) ≤ ((3 : ℕ)+1)-Real.log (a : ℝ)/Real.log 1600 ∧
    (13/8 : ℝ) ≤ ((3 : ℕ)+1)-Real.log (b : ℝ)/Real.log 1600 := by
  have h := uniform_joint_log_caps (ha.trans_le haN) hmax
  exact log_caps_of_upper (R:=5) (ra:=3) (rb:=3) log1600_pos ha hb haN hbN h.1 h.2 h.2

theorem explicit_deleted_score_le_count (N c r L : ℕ) (hc : 1 ≤ c) (hmax : N ≤ 10000000)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    deletedRichertScore N c r L (Real.log 1600) (13/8) ≤
      (cleanJointCount N c 6 r L primes.toFinset 5 3 3 : ℝ) := by
  have hcaps (t : ℕ) (ht : t < L) := component_joint_log_caps hmax (ha t ht) (hb t ht)
    ((Nat.le_mul_of_pos_left _ hc).trans (hw t ht)) (Nat.sub_le _ _)
  exact deleted_score_le_clean_count N c r L 5 3 3 hc (by norm_num) hw ha hb hcop
    (fun t ht => (hcaps t ht).1) (fun t ht => (hcaps t ht).2.1) (fun t ht => (hcaps t ht).2.2)

end TenMillion
end Rung0
end LogGridDP
end Goldbach

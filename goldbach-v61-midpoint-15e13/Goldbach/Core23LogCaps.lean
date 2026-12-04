import Goldbach.Core23JointScore

/-! The sum constraint controls the logarithm of the product, avoiding
separate worst-case bounds for both components at the total cap. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
open SelbergCounting

theorem log400000000_upper : Real.log 400000000 ≤ (145/54 : ℝ)*Real.log 1600 := by
  have h := Real.strictMonoOn_log.monotoneOn
    (show (0 : ℝ) < 400000000^54 by positivity) (show (0 : ℝ) < 1600^145 by positivity)
    (show (400000000 : ℝ)^54 ≤ 1600^145 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith

theorem log800000000_upper : Real.log 800000000 ≤ (3 : ℝ)*Real.log 1600 := by
  have h := Real.strictMonoOn_log.monotoneOn
    (show (0 : ℝ) < 800000000^4 by positivity) (show (0 : ℝ) < 1600^12 by positivity)
    (show (800000000 : ℝ)^4 ≤ 1600^12 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith

theorem product_log_upper {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ 800000000) :
    Real.log (a : ℝ)+Real.log (b : ℝ) ≤ (145/27 : ℝ)*Real.log 1600 := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hsr : (a : ℝ)+(b : ℝ) ≤ 800000000 := by exact_mod_cast hs
  have hp : (a : ℝ)*(b : ℝ) ≤ (400000000 : ℝ)^2 := by
    nlinarith [sq_nonneg ((a : ℝ)-(b : ℝ))]
  have h := Real.log_le_log (mul_pos har hbr) hp
  rw [Real.log_mul har.ne' hbr.ne',Real.log_pow] at h
  norm_num at h
  have hl := log400000000_upper
  linarith

theorem component_joint_log_caps {N a b : ℕ} (hmax : N ≤ 800000000)
    (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ N) :
    (17/27 : ℝ) ≤ ((5 : ℕ)+1)-(Real.log (a : ℝ)+Real.log (b : ℝ))/Real.log 1600 ∧
    (17/27 : ℝ) ≤ ((3 : ℕ)+1)-Real.log (a : ℝ)/Real.log 1600 ∧
    (17/27 : ℝ) ≤ ((3 : ℕ)+1)-Real.log (b : ℝ)/Real.log 1600 := by
  have ht := (div_le_iff₀ log1600_pos).mpr (product_log_upper ha hb (hs.trans hmax))
  have hla : Real.log (a : ℝ) ≤ (3 : ℝ)*Real.log 1600 :=
    (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (show a ≤ 800000000 by omega))).trans log800000000_upper
  have hlb : Real.log (b : ℝ) ≤ (3 : ℝ)*Real.log 1600 :=
    (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (show b ≤ 800000000 by omega))).trans log800000000_upper
  have hl := (div_le_iff₀ log1600_pos).mpr hla
  have hr := (div_le_iff₀ log1600_pos).mpr hlb
  norm_num
  exact ⟨by linarith,by linarith,by linarith⟩

theorem explicit_deleted_score_le_count (N c r L : ℕ) (hc : 1 ≤ c) (hmax : N ≤ 800000000)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    deletedRichertScore N c r L (Real.log 1600) (17/27) ≤
      (cleanJointCount N c 6 r L primes.toFinset 5 3 3 : ℝ) := by
  have hsum (t : ℕ) (ht : t < L) : (6*t+r)+(N-c*(6*t+r)) ≤ N := by
    have hl := Nat.le_mul_of_pos_left (6*t+r) hc
    have hu := hw t ht
    omega
  have hcaps (t : ℕ) (ht : t < L) := component_joint_log_caps hmax (ha t ht) (hb t ht) (hsum t ht)
  exact deleted_score_le_clean_count N c r L 5 3 3 hc (by norm_num) hw ha hb hcop
    (fun t ht => (hcaps t ht).1) (fun t ht => (hcaps t ht).2.1) (fun t ht => (hcaps t ht).2.2)

end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach

import BrunTitchmarsh.LargeWheelUpsilonErrors

/-! Upper bounds for smaller wheels by restoring finitely many Euler factors. -/
namespace BrunTitchmarsh
set_option Elab.async false

theorem convolutionHalfMass_le_of_extension {M p : ℕ} (hp : p.Prime)
    (hc : p.Coprime M) {s B : ℝ} (hs : 1 < s) (hroot : s ≤ Real.sqrt p)
    (hB0 : 0 ≤ B) (hB : convolutionHalfMass (M*p) ≤ B) :
    convolutionHalfMass M ≤ B*(1+2/(((p : ℝ)-1)*(s-1))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hd0 : 0 < ((p : ℝ)-1)*(s-1) := mul_pos (by linarith) (by linarith)
  have hd : ((p : ℝ)-1)*(s-1) ≤ ((p : ℝ)-1)*(Real.sqrt p-1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hf : 1+2/(((p : ℝ)-1)*(Real.sqrt p-1)) ≤
      1+2/(((p : ℝ)-1)*(s-1)) := by
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hd0 hd]
  rw [convolutionHalfMass_remove_prime hp hc]
  apply mul_le_mul hB hf _ hB0
  have : 0 < ((p : ℝ)-1)*(Real.sqrt p-1) := lt_of_lt_of_le hd0 hd
  positivity

theorem convolutionHalfMass_30_sharp_le :
    convolutionHalfMass 30 ≤ (230751/125000 : ℝ) := by
  have hs : (264575/100000 : ℝ) ≤ Real.sqrt 7 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h := convolutionHalfMass_le_of_extension (M := 30)
    (by decide : Nat.Prime 7) (by decide : (7 : ℕ).Coprime 30)
    (by norm_num : (1 : ℝ) < 264575/100000) hs
    (by norm_num : (0 : ℝ) ≤ 175/114) (by simpa using convolutionHalfMass_210_le)
  norm_num at h ⊢
  linarith

theorem convolutionHalfMass_6_sharp_le :
    convolutionHalfMass 6 ≤ (2592739/1000000 : ℝ) := by
  have hs : (223606/100000 : ℝ) ≤ Real.sqrt 5 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h := convolutionHalfMass_le_of_extension (M := 6)
    (by decide : Nat.Prime 5) (by decide : (5 : ℕ).Coprime 6)
    (by norm_num : (1 : ℝ) < 223606/100000) hs
    (by norm_num : (0 : ℝ) ≤ 230751/125000) (by simpa using convolutionHalfMass_30_sharp_le)
  norm_num at h ⊢
  linarith

theorem convolutionHalfMass_2_sharp_le :
    convolutionHalfMass 2 ≤ (6134491/1000000 : ℝ) := by
  have hs : (173205/100000 : ℝ) ≤ Real.sqrt 3 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h := convolutionHalfMass_le_of_extension (M := 2)
    (by decide : Nat.Prime 3) (by decide : (3 : ℕ).Coprime 2)
    (by norm_num : (1 : ℝ) < 173205/100000) hs
    (by norm_num : (0 : ℝ) ≤ 2592739/1000000) (by simpa using convolutionHalfMass_6_sharp_le)
  norm_num at h ⊢
  linarith

end BrunTitchmarsh

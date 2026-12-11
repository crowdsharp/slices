import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Explicit Chebyshev `θ(n) ≤ C * n` for all `1 ≤ n ≤ 100` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 100 →
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ C * (n : ℝ)

end SharpBounds

namespace SharpBounds

private def cut (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter Nat.Prime

private noncomputable def cutLog (n : ℕ) : ℝ := ∑ p ∈ cut n, Real.log (p:ℝ)

private theorem cutLog_eq (n : ℕ) : cutLog n = Real.log ((∏ p ∈ cut n, p):ℕ) := by
  unfold cutLog
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  have hn := (Finset.mem_filter.mp hp).2.ne_zero
  exact_mod_cast hn

private theorem cutLog_mono {a b : ℕ} (hab : a ≤ b) : cutLog a ≤ cutLog b := by
  have hs : cut a ⊆ cut b := by
    intro p hp
    obtain ⟨hpa,hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hpa
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2.trans hab⟩,hprime⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
    Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1))

private theorem logTwoUpper : Real.log 2 ≤ (6931471805599453095:ℝ)/10^19 := by
  have h := Real.log_div_le_sum_range_add (x := (1:ℝ)/3) (by norm_num) (by norm_num) 24
  rw [show (1+(1:ℝ)/3)/(1-(1:ℝ)/3) = 2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private theorem cutBound1 : cutLog 1 ≤ (56401331/62500000:ℝ) * (1:ℝ) := by
  norm_num [cutLog, show cut 1 = ∅ by decide]


set_option maxRecDepth 4500 in
private theorem cutBound2 : cutLog 2 ≤ (56401331/62500000:ℝ)*2 := by
  rw [cutLog_eq,show (∏ p ∈ cut 2, p) = 2 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (0:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(0:ℝ))/(1-(0:ℝ)) = (1:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<1 by norm_num)
    (show (1:ℝ) ≤ 1 by norm_num)
  rw [show (↑(2:ℕ):ℝ) = (2:ℝ)^1*(1:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound3 : cutLog 4 ≤ (56401331/62500000:ℝ)*3 := by
  rw [cutLog_eq,show (∏ p ∈ cut 4, p) = 6 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (1/5:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<3/2 by norm_num)
    (show (3/2:ℝ) ≤ 3/2 by norm_num)
  rw [show (↑(6:ℕ):ℝ) = (2:ℝ)^2*(3/2:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound5 : cutLog 6 ≤ (56401331/62500000:ℝ)*5 := by
  rw [cutLog_eq,show (∏ p ∈ cut 6, p) = 30 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (7/23:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(7/23:ℝ))/(1-(7/23:ℝ)) = (15/8:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<15/8 by norm_num)
    (show (15/8:ℝ) ≤ 15/8 by norm_num)
  rw [show (↑(30:ℕ):ℝ) = (2:ℝ)^4*(15/8:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound7 : cutLog 10 ≤ (56401331/62500000:ℝ)*7 := by
  rw [cutLog_eq,show (∏ p ∈ cut 10, p) = 210 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (41/169:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(41/169:ℝ))/(1-(41/169:ℝ)) = (105/64:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<105/64 by norm_num)
    (show (105/64:ℝ) ≤ 105/64 by norm_num)
  rw [show (↑(210:ℕ):ℝ) = (2:ℝ)^7*(105/64:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound11 : cutLog 12 ≤ (56401331/62500000:ℝ)*11 := by
  rw [cutLog_eq,show (∏ p ∈ cut 12, p) = 2310 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (131/2179:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(131/2179:ℝ))/(1-(131/2179:ℝ)) = (1155/1024:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<1155/1024 by norm_num)
    (show (1155/1024:ℝ) ≤ 1155/1024 by norm_num)
  rw [show (↑(2310:ℕ):ℝ) = (2:ℝ)^11*(1155/1024:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound13 : cutLog 16 ≤ (56401331/62500000:ℝ)*13 := by
  rw [cutLog_eq,show (∏ p ∈ cut 16, p) = 30030 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (6823/23207:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(6823/23207:ℝ))/(1-(6823/23207:ℝ)) = (15015/8192:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<15015/8192 by norm_num)
    (show (15015/8192:ℝ) ≤ 15015/8192 by norm_num)
  rw [show (↑(30030:ℕ):ℝ) = (2:ℝ)^14*(15015/8192:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound17 : cutLog 18 ≤ (56401331/62500000:ℝ)*17 := by
  rw [cutLog_eq,show (∏ p ∈ cut 18, p) = 510510 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (124183/386327:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(124183/386327:ℝ))/(1-(124183/386327:ℝ)) = (255255/131072:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<255255/131072 by norm_num)
    (show (255255/131072:ℝ) ≤ 255255/131072 by norm_num)
  rw [show (↑(510510:ℕ):ℝ) = (2:ℝ)^18*(255255/131072:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound19 : cutLog 22 ≤ (56401331/62500000:ℝ)*19 := by
  rw [cutLog_eq,show (∏ p ∈ cut 22, p) = 9699690 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (655541/9044149:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(655541/9044149:ℝ))/(1-(655541/9044149:ℝ)) = (4849845/4194304:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<4849845/4194304 by norm_num)
    (show (4849845/4194304:ℝ) ≤ 4849845/4194304 by norm_num)
  rw [show (↑(9699690:ℕ):ℝ) = (2:ℝ)^23*(4849845/4194304:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound23 : cutLog 28 ≤ (56401331/62500000:ℝ)*23 := by
  rw [cutLog_eq,show (∏ p ∈ cut 28, p) = 223092870 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (44437571/178655299:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(44437571/178655299:ℝ))/(1-(44437571/178655299:ℝ)) = (111546435/67108864:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<111546435/67108864 by norm_num)
    (show (111546435/67108864:ℝ) ≤ 111546435/67108864 by norm_num)
  rw [show (↑(223092870:ℕ):ℝ) = (2:ℝ)^27*(111546435/67108864:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound29 : cutLog 30 ≤ (56401331/62500000:ℝ)*29 := by
  rw [cutLog_eq,show (∏ p ∈ cut 30, p) = 6469693230 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (1087362967/5382330263:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(1087362967/5382330263:ℝ))/(1-(1087362967/5382330263:ℝ)) = (3234846615/2147483648:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<3234846615/2147483648 by norm_num)
    (show (3234846615/2147483648:ℝ) ≤ 3234846615/2147483648 by norm_num)
  rw [show (↑(6469693230:ℕ):ℝ) = (2:ℝ)^32*(3234846615/2147483648:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound31 : cutLog 36 ≤ (56401331/62500000:ℝ)*31 := by
  rw [cutLog_eq,show (∏ p ∈ cut 36, p) = 200560490130 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (31560768329/168999721801:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(31560768329/168999721801:ℝ))/(1-(31560768329/168999721801:ℝ)) = (100280245065/68719476736:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<100280245065/68719476736 by norm_num)
    (show (100280245065/68719476736:ℝ) ≤ 100280245065/68719476736 by norm_num)
  rw [show (↑(200560490130:ℕ):ℝ) = (2:ℝ)^37*(100280245065/68719476736:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound37 : cutLog 40 ≤ (56401331/62500000:ℝ)*37 := by
  rw [cutLog_eq,show (∏ p ∈ cut 40, p) = 7420738134810 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (94459113241/369337020185:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(94459113241/369337020185:ℝ))/(1-(94459113241/369337020185:ℝ)) = (231898066713/137438953472:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<3710369067405/2199023255552 by norm_num)
    (show (3710369067405/2199023255552:ℝ) ≤ 231898066713/137438953472 by norm_num)
  rw [show (↑(7420738134810:ℕ):ℝ) = (2:ℝ)^42*(3710369067405/2199023255552:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound41 : cutLog 42 ≤ (56401331/62500000:ℝ)*41 := by
  rw [cutLog_eq,show (∏ p ∈ cut 42, p) = 304250263527210 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (2780186379/71499663115:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(2780186379/71499663115:ℝ))/(1-(2780186379/71499663115:ℝ)) = (37139924747/34359738368:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<152125131763605/140737488355328 by norm_num)
    (show (152125131763605/140737488355328:ℝ) ≤ 37139924747/34359738368 by norm_num)
  rw [show (↑(304250263527210:ℕ):ℝ) = (2:ℝ)^48*(152125131763605/140737488355328:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound43 : cutLog 46 ≤ (56401331/62500000:ℝ)*43 := by
  rw [cutLog_eq,show (∏ p ∈ cut 46, p) = 13082761331670030 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (62188142043/337066048987:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(62188142043/337066048987:ℝ))/(1-(62188142043/337066048987:ℝ)) = (199627095515/137438953472:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<6541380665835015/4503599627370496 by norm_num)
    (show (6541380665835015/4503599627370496:ℝ) ≤ 199627095515/137438953472 by norm_num)
  rw [show (↑(13082761331670030:ℕ):ℝ) = (2:ℝ)^53*(6541380665835015/4503599627370496:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound47 : cutLog 52 ≤ (56401331/62500000:ℝ)*47 := by
  rw [cutLog_eq,show (∏ p ∈ cut 52, p) = 614889782588491410 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (9162194797/284040101741:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(9162194797/284040101741:ℝ))/(1-(9162194797/284040101741:ℝ)) = (146601148269/137438953472:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<307444891294245705/288230376151711744 by norm_num)
    (show (307444891294245705/288230376151711744:ℝ) ≤ 146601148269/137438953472 by norm_num)
  rw [show (↑(614889782588491410:ℕ):ℝ) = (2:ℝ)^59*(307444891294245705/288230376151711744:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound53 : cutLog 58 ≤ (56401331/62500000:ℝ)*53 := by
  rw [cutLog_eq,show (∏ p ∈ cut 58, p) = 32589158477190044730 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (210738396697/760494210585:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(210738396697/760494210585:ℝ))/(1-(210738396697/760494210585:ℝ)) = (485616303641/274877906944:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<16294579238595022365/9223372036854775808 by norm_num)
    (show (16294579238595022365/9223372036854775808:ℝ) ≤ 485616303641/274877906944 by norm_num)
  rw [show (↑(32589158477190044730:ℕ):ℝ) = (2:ℝ)^64*(16294579238595022365/9223372036854775808:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound59 : cutLog 60 ≤ (56401331/62500000:ℝ)*59 := by
  rw [cutLog_eq,show (∏ p ∈ cut 60, p) = 1922760350154212639070 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (172799622975/722555436863:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(172799622975/722555436863:ℝ))/(1-(172799622975/722555436863:ℝ)) = (447677529919/274877906944:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<961380175077106319535/590295810358705651712 by norm_num)
    (show (961380175077106319535/590295810358705651712:ℝ) ≤ 447677529919/274877906944 by norm_num)
  rw [show (↑(1922760350154212639070:ℕ):ℝ) = (2:ℝ)^70*(961380175077106319535/590295810358705651712:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound61 : cutLog 66 ≤ (56401331/62500000:ℝ)*61 := by
  rw [cutLog_eq,show (∏ p ∈ cut 66, p) = 117288381359406970983270 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (18976842345/87696319081:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(18976842345/87696319081:ℝ))/(1-(18976842345/87696319081:ℝ)) = (53336580713/34359738368:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<58644190679703485491635/37778931862957161709568 by norm_num)
    (show (58644190679703485491635/37778931862957161709568:ℝ) ≤ 53336580713/34359738368 by norm_num)
  rw [show (↑(117288381359406970983270:ℕ):ℝ) = (2:ℝ)^76*(58644190679703485491635/37778931862957161709568:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound67 : cutLog 70 ≤ (56401331/62500000:ℝ)*67 := by
  rw [cutLog_eq,show (∏ p ∈ cut 70, p) = 7858321551080267055879090 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (171815956527/721571770415:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(171815956527/721571770415:ℝ))/(1-(171815956527/721571770415:ℝ)) = (446693863471/274877906944:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<3929160775540133527939545/2417851639229258349412352 by norm_num)
    (show (3929160775540133527939545/2417851639229258349412352:ℝ) ≤ 446693863471/274877906944 by norm_num)
  rw [show (↑(7858321551080267055879090:ℕ):ℝ) = (2:ℝ)^82*(3929160775540133527939545/2417851639229258349412352:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound71 : cutLog 72 ≤ (56401331/62500000:ℝ)*71 := by
  rw [cutLog_eq,show (∏ p ∈ cut 72, p) = 557940830126698960967415390 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (220673097845/770428911733:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(220673097845/770428911733:ℝ))/(1-(220673097845/770428911733:ℝ)) = (495551004789/274877906944:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<278970415063349480483707695/154742504910672534362390528 by norm_num)
    (show (278970415063349480483707695/154742504910672534362390528:ℝ) ≤ 495551004789/274877906944 by norm_num)
  rw [show (↑(557940830126698960967415390:ℕ):ℝ) = (2:ℝ)^88*(278970415063349480483707695/154742504910672534362390528:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound73 : cutLog 78 ≤ (56401331/62500000:ℝ)*73 := by
  rw [cutLog_eq,show (∏ p ∈ cut 78, p) = 40729680599249024150621323470 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (7741025475/557496839363:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(7741025475/557496839363:ℝ))/(1-(7741025475/557496839363:ℝ)) = (282618932419/274877906944:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<20364840299624512075310661735/19807040628566084398385987584 by norm_num)
    (show (20364840299624512075310661735/19807040628566084398385987584:ℝ) ≤ 282618932419/274877906944 by norm_num)
  rw [show (↑(40729680599249024150621323470:ℕ):ℝ) = (2:ℝ)^95*(20364840299624512075310661735/19807040628566084398385987584:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound79 : cutLog 82 ≤ (56401331/62500000:ℝ)*79 := by
  rw [cutLog_eq,show (∏ p ∈ cut 82, p) = 3217644767340672907899084554130 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (1155934965/9745869557:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(1155934965/9745869557:ℝ))/(1-(1155934965/9745869557:ℝ)) = (5450902261/4294967296:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<1608822383670336453949542277065/1267650600228229401496703205376 by norm_num)
    (show (1608822383670336453949542277065/1267650600228229401496703205376:ℝ) ≤ 5450902261/4294967296 by norm_num)
  rw [show (↑(3217644767340672907899084554130:ℕ):ℝ) = (2:ℝ)^101*(1608822383670336453949542277065/1267650600228229401496703205376:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound83 : cutLog 88 ≤ (56401331/62500000:ℝ)*83 := by
  rw [cutLog_eq,show (∏ p ∈ cut 88, p) = 267064515689275851355624017992790 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (177546980719/727302794607:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(177546980719/727302794607:ℝ))/(1-(177546980719/727302794607:ℝ)) = (452424887663/274877906944:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<133532257844637925677812008996395/81129638414606681695789005144064 by norm_num)
    (show (133532257844637925677812008996395/81129638414606681695789005144064:ℝ) ≤ 452424887663/274877906944 by norm_num)
  rw [show (↑(267064515689275851355624017992790:ℕ):ℝ) = (2:ℝ)^107*(133532257844637925677812008996395/81129638414606681695789005144064:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound89 : cutLog 96 ≤ (56401331/62500000:ℝ)*89 := by
  rw [cutLog_eq,show (∏ p ∈ cut 96, p) = 23768741896345550770650537601358310 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (39698772759/589454586647:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(39698772759/589454586647:ℝ))/(1-(39698772759/589454586647:ℝ)) = (314576679703/274877906944:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<11884370948172775385325268800679155/10384593717069655257060992658440192 by norm_num)
    (show (11884370948172775385325268800679155/10384593717069655257060992658440192:ℝ) ≤ 314576679703/274877906944 by norm_num)
  rw [show (↑(23768741896345550770650537601358310:ℕ):ℝ) = (2:ℝ)^114*(11884370948172775385325268800679155/10384593717069655257060992658440192:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


set_option maxRecDepth 4500 in
private theorem cutBound97 : cutLog 100 ≤ (56401331/62500000:ℝ)*97 := by
  rw [cutLog_eq,show (∏ p ∈ cut 100, p) = 2305567963945518424753102147331756070 by decide]
  have hratio := Real.log_div_le_sum_range_add (x := (201902373231/751658187119:ℝ))
    (by norm_num) (by norm_num) 17
  rw [show (1+(201902373231/751658187119:ℝ))/(1-(201902373231/751658187119:ℝ)) = (476780280175/274877906944:ℝ) by norm_num] at hratio
  norm_num [Finset.sum_range_succ] at hratio
  have hb := Real.log_le_log (show (0:ℝ)<1152783981972759212376551073665878035/664613997892457936451903530140172288 by norm_num)
    (show (1152783981972759212376551073665878035/664613997892457936451903530140172288:ℝ) ≤ 476780280175/274877906944 by norm_num)
  rw [show (↑(2305567963945518424753102147331756070:ℕ):ℝ) = (2:ℝ)^120*(1152783981972759212376551073665878035/664613997892457936451903530140172288:ℝ) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  have h2 := logTwoUpper
  norm_num at h2 ⊢
  linarith only [h2, hratio, hb]


theorem target_bound : target_pred (56401331/62500000) := by
  refine ⟨by norm_num,?_⟩
  intro n hn h100
  change cutLog n ≤ (56401331/62500000:ℝ)*n
  have finish {lo hi : ℕ} (hl : lo ≤ n) (hh : n ≤ hi)
      (hv : cutLog hi ≤ (56401331/62500000:ℝ)*lo) : cutLog n ≤ (56401331/62500000:ℝ)*n :=
    ((cutLog_mono hh).trans hv).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by norm_num))
  rcases (show (1 ≤ n ∧ n ≤ 1) ∨ (2 ≤ n ∧ n ≤ 2) ∨ (3 ≤ n ∧ n ≤ 4) ∨ (5 ≤ n ∧ n ≤ 6) ∨ (7 ≤ n ∧ n ≤ 10) ∨ (11 ≤ n ∧ n ≤ 12) ∨ (13 ≤ n ∧ n ≤ 16) ∨ (17 ≤ n ∧ n ≤ 18) ∨ (19 ≤ n ∧ n ≤ 22) ∨ (23 ≤ n ∧ n ≤ 28) ∨ (29 ≤ n ∧ n ≤ 30) ∨ (31 ≤ n ∧ n ≤ 36) ∨ (37 ≤ n ∧ n ≤ 40) ∨ (41 ≤ n ∧ n ≤ 42) ∨ (43 ≤ n ∧ n ≤ 46) ∨ (47 ≤ n ∧ n ≤ 52) ∨ (53 ≤ n ∧ n ≤ 58) ∨ (59 ≤ n ∧ n ≤ 60) ∨ (61 ≤ n ∧ n ≤ 66) ∨ (67 ≤ n ∧ n ≤ 70) ∨ (71 ≤ n ∧ n ≤ 72) ∨ (73 ≤ n ∧ n ≤ 78) ∨ (79 ≤ n ∧ n ≤ 82) ∨ (83 ≤ n ∧ n ≤ 88) ∨ (89 ≤ n ∧ n ≤ 96) ∨ (97 ≤ n ∧ n ≤ 100) by omega) with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · exact finish hc.1 hc.2 cutBound1
  · exact finish hc.1 hc.2 cutBound2
  · exact finish hc.1 hc.2 cutBound3
  · exact finish hc.1 hc.2 cutBound5
  · exact finish hc.1 hc.2 cutBound7
  · exact finish hc.1 hc.2 cutBound11
  · exact finish hc.1 hc.2 cutBound13
  · exact finish hc.1 hc.2 cutBound17
  · exact finish hc.1 hc.2 cutBound19
  · exact finish hc.1 hc.2 cutBound23
  · exact finish hc.1 hc.2 cutBound29
  · exact finish hc.1 hc.2 cutBound31
  · exact finish hc.1 hc.2 cutBound37
  · exact finish hc.1 hc.2 cutBound41
  · exact finish hc.1 hc.2 cutBound43
  · exact finish hc.1 hc.2 cutBound47
  · exact finish hc.1 hc.2 cutBound53
  · exact finish hc.1 hc.2 cutBound59
  · exact finish hc.1 hc.2 cutBound61
  · exact finish hc.1 hc.2 cutBound67
  · exact finish hc.1 hc.2 cutBound71
  · exact finish hc.1 hc.2 cutBound73
  · exact finish hc.1 hc.2 cutBound79
  · exact finish hc.1 hc.2 cutBound83
  · exact finish hc.1 hc.2 cutBound89
  · exact finish hc.1 hc.2 cutBound97

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

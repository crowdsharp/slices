import Subcubic.UpsilonUpperCertificates
import Subcubic.Wheel210SelbergSupport

/-! Exact upward rounding for the full wheel-210 Upsilon sum. -/
namespace Subcubic.Wheel210
open scoped BigOperators

noncomputable def wheelUpsilonTerm (n : ℕ) : ℝ :=
  if n.Coprime 210 then selbergUpsilonTerm n else 0

def wheelUpsilonUpperTerm (scale n : ℕ) : ℕ :=
  if n.Coprime 210 then upsilonUpperTerm scale n else 0

def wheelUpsilonUpperPrefix (scale : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => wheelUpsilonUpperPrefix scale n + wheelUpsilonUpperTerm scale (n+1)

def wheelUpsilonUpperBlock (scale start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => wheelUpsilonUpperBlock scale start n + wheelUpsilonUpperTerm scale (start+n+1)

theorem wheelUpsilonUpperTerm_of_not_coprime (scale n : ℕ) (hn : ¬n.Coprime 210) :
    wheelUpsilonUpperTerm scale n = 0 := by
  simp only [wheelUpsilonUpperTerm, if_neg hn]

theorem wheelUpsilonUpperTerm_of_coprime (scale n : ℕ) (hn : n.Coprime 210) :
    wheelUpsilonUpperTerm scale n = upsilonUpperTerm scale n := by
  simp only [wheelUpsilonUpperTerm, if_pos hn]

theorem wheelUpsilonUpperBlock_step {scale start len v w : ℕ}
    (hb : wheelUpsilonUpperBlock scale start len = v)
    (ht : wheelUpsilonUpperTerm scale (start+len+1) = w) :
    wheelUpsilonUpperBlock scale start (len+1) = v+w := by
  rw [wheelUpsilonUpperBlock, hb, ht]

theorem wheelUpsilonUpperPrefix_add (scale start len : ℕ) :
    wheelUpsilonUpperPrefix scale (start+len) =
      wheelUpsilonUpperPrefix scale start + wheelUpsilonUpperBlock scale start len := by
  induction len with
  | zero => simp [wheelUpsilonUpperBlock]
  | succ len ih =>
    rw [Nat.add_succ, wheelUpsilonUpperPrefix, ih, wheelUpsilonUpperBlock]
    omega

theorem wheelUpsilonUpperPrefix_step {scale start len v w : ℕ}
    (hp : wheelUpsilonUpperPrefix scale start = v)
    (hb : wheelUpsilonUpperBlock scale start len = w) :
    wheelUpsilonUpperPrefix scale (start+len) = v+w := by
  rw [wheelUpsilonUpperPrefix_add, hp, hb]

theorem wheelUpsilonTerm_nonneg (n : ℕ) : 0 ≤ wheelUpsilonTerm n := by
  unfold wheelUpsilonTerm
  split_ifs
  · exact selbergUpsilonTerm_nonneg n
  · rfl

theorem wheelUpsilonTerm_le_upper (scale n : ℕ) (hs : 0 < scale) :
    wheelUpsilonTerm n ≤ (wheelUpsilonUpperTerm scale n:ℝ)/(scale:ℝ) := by
  unfold wheelUpsilonTerm wheelUpsilonUpperTerm
  split_ifs
  · exact selbergUpsilonTerm_le_upper scale n hs
  · simp

theorem wheelUpsilon_eq_sum_terms (W : ℝ) :
    selbergUpsilon W = ∑ n ∈ Finset.Icc 1 ⌊W⌋₊, wheelUpsilonTerm n := by
  simp only [selbergUpsilon, radicals, oddRadicals, Finset.sum_filter,
    wheelUpsilonTerm, selbergUpsilonTerm]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> rfl

theorem wheelUpsilon_nat_succ (n : ℕ) :
    selbergUpsilon ((n+1:ℕ):ℝ) = selbergUpsilon (n:ℝ) + wheelUpsilonTerm (n+1) := by
  simp only [wheelUpsilon_eq_sum_terms, Nat.floor_natCast]
  exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1) _

theorem wheelUpsilon_mono : Monotone selbergUpsilon := by
  intro a b hab
  simp only [wheelUpsilon_eq_sum_terms]
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab))
  exact fun n _ _ => wheelUpsilonTerm_nonneg n

theorem wheelUpsilon_le_prefix (scale n : ℕ) (hs : 0 < scale) :
    selbergUpsilon (n:ℝ) ≤ (wheelUpsilonUpperPrefix scale n:ℝ)/(scale:ℝ) := by
  induction n with
  | zero => simp [wheelUpsilon_eq_sum_terms, wheelUpsilonUpperPrefix]
  | succ n ih =>
    rw [wheelUpsilon_nat_succ, wheelUpsilonUpperPrefix, Nat.cast_add, add_div]
    exact add_le_add ih (wheelUpsilonTerm_le_upper scale (n+1) hs)

theorem wheelUpsilon_finite_cell {a b n v scale : ℕ} (hs : 0 < scale)
    (hp : wheelUpsilonUpperPrefix scale b = v) (hc : 10*v < 3*a*scale)
    (ha : a ≤ n) (hb : n ≤ b) :
    selbergUpsilon (n:ℝ) < (3/10:ℝ)*n := by
  have h1 := (wheelUpsilon_mono (by exact_mod_cast hb : (n:ℝ) ≤ b)).trans
    (wheelUpsilon_le_prefix scale b hs)
  rw [hp] at h1
  have hsR : (0:ℝ) < scale := by exact_mod_cast hs
  have h2 : (v:ℝ)/(scale:ℝ) < (3/10:ℝ)*a := by
    apply (div_lt_iff₀ hsR).mpr
    have hcR : (10:ℝ)*v < 3*a*scale := by exact_mod_cast hc
    nlinarith
  have haR : (a:ℝ) ≤ n := by exact_mod_cast ha
  linarith

theorem wheelUpsilon_floor (W : ℝ) :
    selbergUpsilon W = selbergUpsilon (⌊W⌋₊:ℝ) := by
  simp only [wheelUpsilon_eq_sum_terms, Nat.floor_natCast]

attribute [irreducible] wheelUpsilonUpperTerm wheelUpsilonUpperPrefix wheelUpsilonUpperBlock

end Subcubic.Wheel210

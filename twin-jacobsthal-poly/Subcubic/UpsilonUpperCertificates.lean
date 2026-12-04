import Subcubic.SelbergPointwiseMajorant
import Mathlib.Tactic.NormNum.Prime

/-! Integer upward rounding for the finite branch of Lemma 4.6. -/
namespace Subcubic
open scoped BigOperators

def squarefreeDivisorSum (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p+1)

def upsilonUpperTerm (scale n : ℕ) : ℕ :=
  if Odd n ∧ Squarefree n then
    scale*squarefreeDivisorSum n / squarefreeTotient n + 1 else 0

def upsilonUpperPrefix (scale : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => upsilonUpperPrefix scale n + upsilonUpperTerm scale (n+1)

def upsilonUpperBlock (scale start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => upsilonUpperBlock scale start n + upsilonUpperTerm scale (start+n+1)

theorem upsilonUpperTerm_of_factors (scale n : ℕ) (l : List ℕ)
    (hn : n ≠ 0) (hprod : l.prod=n) (hprime : ∀ p ∈ l, p.Prime) :
    upsilonUpperTerm scale n =
      if Odd n ∧ l.Nodup then
        scale*(∏ p ∈ l.toFinset, (p+1))/(∏ p ∈ l.toFinset, (p-1))+1 else 0 := by
  have hperm := Nat.primeFactorsList_unique hprod hprime
  have hset : l.toFinset=n.primeFactors := by
    ext p
    simpa only [Nat.primeFactors, List.mem_toFinset] using (hperm.mem_iff (a := p))
  have hsf : Squarefree n ↔ l.Nodup :=
    (Nat.squarefree_iff_nodup_primeFactorsList hn).trans hperm.nodup_iff.symm
  simp only [upsilonUpperTerm, hsf, squarefreeTotient, squarefreeDivisorSum, ← hset]

theorem upsilonUpperTerm_of_not_odd (scale n : ℕ) (hn : ¬ Odd n) :
    upsilonUpperTerm scale n = 0 := by
  simp only [upsilonUpperTerm, hn, false_and, if_false]

theorem upsilonUpperBlock_step {scale start len v w : ℕ}
    (hb : upsilonUpperBlock scale start len = v)
    (ht : upsilonUpperTerm scale (start+len+1) = w) :
    upsilonUpperBlock scale start (len+1) = v+w := by
  rw [upsilonUpperBlock, hb, ht]

theorem upsilonUpperPrefix_add (scale start len : ℕ) :
    upsilonUpperPrefix scale (start+len) =
      upsilonUpperPrefix scale start + upsilonUpperBlock scale start len := by
  induction len with
  | zero => simp [upsilonUpperBlock]
  | succ len ih =>
    rw [Nat.add_succ, upsilonUpperPrefix, ih, upsilonUpperBlock]
    omega

theorem upsilonUpperPrefix_step {scale start len v w : ℕ}
    (hp : upsilonUpperPrefix scale start = v)
    (hb : upsilonUpperBlock scale start len = w) :
    upsilonUpperPrefix scale (start+len) = v+w := by
  rw [upsilonUpperPrefix_add, hp, hb]

theorem selbergUpsilonTerm_nonneg (n : ℕ) : 0 ≤ selbergUpsilonTerm n := by
  unfold selbergUpsilonTerm
  split_ifs
  · exact Finset.prod_nonneg (fun p _ => by positivity)
  · rfl

theorem selbergUpsilonTerm_le_upper (scale n : ℕ) (hs : 0 < scale) :
    selbergUpsilonTerm n ≤ (upsilonUpperTerm scale n:ℝ)/(scale:ℝ) := by
  by_cases hn : Odd n ∧ Squarefree n
  · rw [selbergUpsilonTerm, if_pos hn, upsilonUpperTerm, if_pos hn]
    have hsR : (0:ℝ) < scale := by exact_mod_cast hs
    have hd : 0 < squarefreeTotient n := by
      rw [squarefreeTotient_eq hn.2]
      exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn.2.ne_zero)
    have hdR : (0:ℝ) < squarefreeTotient n := by exact_mod_cast hd
    have hnum : (∏ p ∈ n.primeFactors, ((p:ℝ)+1)/(p-1:ℕ)) =
        (squarefreeDivisorSum n:ℝ)/(squarefreeTotient n:ℝ) := by
      rw [Finset.prod_div_distrib]
      simp only [squarefreeDivisorSum, squarefreeTotient, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
    rw [hnum]
    have ht : (scale*squarefreeDivisorSum n:ℕ) <
        (scale*squarefreeDivisorSum n / squarefreeTotient n + 1)*squarefreeTotient n :=
      by simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ (scale*squarefreeDivisorSum n) hd
    have htR : (scale:ℝ)*squarefreeDivisorSum n <
        ((scale*squarefreeDivisorSum n / squarefreeTotient n:ℕ)+1:ℝ)*squarefreeTotient n := by
      exact_mod_cast ht
    apply (div_le_div_iff₀ hdR hsR).mpr
    push_cast
    nlinarith
  · simp [selbergUpsilonTerm, upsilonUpperTerm, hn]

theorem oddSelbergUpsilon_nat_succ (n : ℕ) :
    oddSelbergUpsilon ((n+1:ℕ):ℝ) = oddSelbergUpsilon (n:ℝ) + selbergUpsilonTerm (n+1) := by
  simp only [oddSelbergUpsilon_eq_sum_terms, Nat.floor_natCast]
  exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1) _

theorem oddSelbergUpsilon_mono : Monotone oddSelbergUpsilon := by
  intro a b hab
  simp only [oddSelbergUpsilon_eq_sum_terms]
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab))
  exact fun n _ _ => selbergUpsilonTerm_nonneg n

theorem oddSelbergUpsilon_le_prefix (scale n : ℕ) (hs : 0 < scale) :
    oddSelbergUpsilon (n:ℝ) ≤ (upsilonUpperPrefix scale n:ℝ)/(scale:ℝ) := by
  induction n with
  | zero => simp [oddSelbergUpsilon_eq_sum_terms, upsilonUpperPrefix]
  | succ n ih =>
    rw [oddSelbergUpsilon_nat_succ, upsilonUpperPrefix, Nat.cast_add, add_div]
    exact add_le_add ih (selbergUpsilonTerm_le_upper scale (n+1) hs)

theorem upsilon_finite_cell {a b n v scale : ℕ} (hs : 0 < scale)
    (hp : upsilonUpperPrefix scale b = v) (hc : 100*v < 79*a*scale)
    (ha : a ≤ n) (hb : n ≤ b) :
    oddSelbergUpsilon (n:ℝ) < (79/100:ℝ)*n := by
  have h1 := (oddSelbergUpsilon_mono (by exact_mod_cast hb : (n:ℝ) ≤ b)).trans
    (oddSelbergUpsilon_le_prefix scale b hs)
  rw [hp] at h1
  have hsR : (0:ℝ) < scale := by exact_mod_cast hs
  have h2 : (v:ℝ)/(scale:ℝ) < (79/100:ℝ)*a := by
    apply (div_lt_iff₀ hsR).mpr
    have hcR : (100:ℝ)*v < 79*a*scale := by exact_mod_cast hc
    nlinarith
  have haR : (a:ℝ) ≤ n := by exact_mod_cast ha
  linarith

theorem oddSelbergUpsilon_floor (W : ℝ) :
    oddSelbergUpsilon W = oddSelbergUpsilon (⌊W⌋₊:ℝ) := by
  simp only [oddSelbergUpsilon_eq_sum_terms, Nat.floor_natCast]

attribute [irreducible] squarefreeDivisorSum upsilonUpperTerm upsilonUpperPrefix upsilonUpperBlock

end Subcubic

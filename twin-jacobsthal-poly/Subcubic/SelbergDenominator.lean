import Subcubic.StatementChecks
import Mathlib.Data.Nat.Squarefree

/-! The actual real-cutoff odd Selberg denominator and a computable, downward
rounded certificate. The latter is proved to bound the former, rather than
being substituted for it without proof. -/
namespace Subcubic
open scoped BigOperators

noncomputable def oddSelbergDenominator (W : ℝ) : ℝ :=
  (oddSelbergDenominatorNat ⌊W⌋₊ : ℝ)

def squarefreeTotient (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p-1)
def selbergScaledTerm (scale n : ℕ) : ℕ :=
  if Odd n ∧ Squarefree n then scale / squarefreeTotient n else 0
def selbergScaledPrefix (scale : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => selbergScaledPrefix scale n + selbergScaledTerm scale (n+1)
def selbergScaledBlock (scale start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => selbergScaledBlock scale start n + selbergScaledTerm scale (start+n+1)

theorem selbergScaledPrefix_add (scale start len : ℕ) :
    selbergScaledPrefix scale (start+len) =
      selbergScaledPrefix scale start + selbergScaledBlock scale start len := by
  induction len with
  | zero => simp [selbergScaledBlock]
  | succ len ih =>
    rw [Nat.add_succ, selbergScaledPrefix, ih, selbergScaledBlock]
    omega

theorem squarefreeTotient_eq {n : ℕ} (hn : Squarefree n) :
    squarefreeTotient n = n.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hn,
    Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul]
  rfl

theorem oddSelbergDenominatorNat_nonneg (n : ℕ) : 0 ≤ oddSelbergDenominatorNat n := by
  apply Finset.sum_nonneg
  intro d _
  split_ifs <;> positivity

theorem oddSelbergDenominatorNat_mono : Monotone oddSelbergDenominatorNat := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hab)
  intro d _ _
  split_ifs <;> positivity

theorem oddSelbergDenominator_mono : Monotone oddSelbergDenominator := by
  intro a b hab
  dsimp [oddSelbergDenominator]
  exact_mod_cast oddSelbergDenominatorNat_mono (Nat.floor_le_floor hab)

theorem oddSelbergDenominator_of_nat (n : ℕ) :
    oddSelbergDenominator (n:ℝ) = (oddSelbergDenominatorNat n : ℝ) := by
  simp [oddSelbergDenominator]

theorem oddSelbergDenominator_step {W : ℝ} {n : ℕ}
    (hlo : (n:ℝ) ≤ W) (hhi : W < n+1) :
    oddSelbergDenominator W = (oddSelbergDenominatorNat n : ℝ) := by
  have he : ⌊W⌋₊ = n := Nat.floor_eq_on_Ico n W ⟨hlo, hhi⟩
  rw [oddSelbergDenominator, he]

theorem oddSelbergDenominatorNat_succ (n : ℕ) :
    oddSelbergDenominatorNat (n+1) = oddSelbergDenominatorNat n +
      (if Odd (n+1) ∧ Squarefree (n+1) then 1/(Nat.totient (n+1):ℚ) else 0) := by
  unfold oddSelbergDenominatorNat
  exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1) _

theorem selbergScaledTerm_lower (scale n : ℕ) (hscale : 0 < scale) :
    (selbergScaledTerm scale n : ℝ)/(scale:ℝ) ≤
      if Odd n ∧ Squarefree n then 1/(Nat.totient n:ℝ) else 0 := by
  by_cases hn : Odd n ∧ Squarefree n
  · rw [selbergScaledTerm, if_pos hn, if_pos hn, squarefreeTotient_eq hn.2]
    have hs : (0:ℝ)<scale := by exact_mod_cast hscale
    have hp : (0:ℝ)<n.totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn.2.ne_zero)
    have hh : ((scale/n.totient:ℕ):ℝ)*n.totient ≤ scale := by
      exact_mod_cast Nat.div_mul_le_self scale n.totient
    apply (div_le_iff₀ hs).mpr
    apply (le_div_iff₀ hp).mpr at hh
    simpa [div_eq_mul_inv, mul_comm] using hh
  · simp [selbergScaledTerm, hn]

theorem selbergScaledPrefix_lower (scale n : ℕ) (hscale : 0 < scale) :
    (selbergScaledPrefix scale n : ℝ)/(scale:ℝ) ≤ (oddSelbergDenominatorNat n : ℝ) := by
  induction n with
  | zero => simp [selbergScaledPrefix, oddSelbergDenominatorNat]
  | succ n ih =>
    rw [selbergScaledPrefix, Nat.cast_add, add_div, oddSelbergDenominatorNat_succ]
    push_cast
    apply add_le_add ih
    have h := selbergScaledTerm_lower scale (n+1) hscale
    split_ifs with hn <;> simp_all

theorem selbergScaledPrefix_lower_real {scale n : ℕ} {W : ℝ}
    (hscale : 0 < scale) (hn : (n:ℝ) ≤ W) :
    (selbergScaledPrefix scale n : ℝ)/(scale:ℝ) ≤ oddSelbergDenominator W := by
  apply (selbergScaledPrefix_lower scale n hscale).trans
  rw [← oddSelbergDenominator_of_nat]
  exact oddSelbergDenominator_mono hn

-- Certificate proofs rewrite these definitions explicitly. Prevent the
-- elaborator from repeatedly reducing entire prefixes while matching terms.
attribute [irreducible] squarefreeTotient selbergScaledTerm selbergScaledPrefix selbergScaledBlock

end Subcubic

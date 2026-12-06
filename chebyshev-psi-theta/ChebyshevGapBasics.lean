import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Natural prime-power separation and its real-endpoint form, extracted from
EulerCellRH. The real functions use Mathlib's von Mangoldt function and prime predicate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

namespace PrimePowerSeparation

/-- Standalone prime sum, connected definitionally to `primeThetaNat` by the bridge module. -/
def theta (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)

/-- Standalone prime-power sum, with the same endpoints as `primePsiNat`. -/
def psi (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n+1), ArithmeticFunction.vonMangoldt d

/-- The finite set of prime bases and positive exponents below an integer endpoint. -/
def powers (n : ℕ) : Finset (Σ _p : ℕ, ℕ) :=
  ((Finset.range (n+1)).filter Nat.Prime).sigma fun p => Finset.range (Nat.log p n)

/-- Exact reindexing by the unique prime base and exponent; no prime powers are discarded. -/
theorem psi_eq_prime_logs (n : ℕ) :
    psi n = ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime,
      (Nat.log p n : ℝ)*Real.log (p:ℝ) := by
  classical
  have he : (∑ a ∈ powers n, ArithmeticFunction.vonMangoldt (a.1^(a.2+1))) =
      ∑ d ∈ (Finset.range (n+1)).filter IsPrimePow, ArithmeticFunction.vonMangoldt d := by
    apply Finset.sum_bij (fun a _ => a.1^(a.2+1))
    · intro a ha
      obtain ⟨hp,hk⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hpn,hp⟩ := Finset.mem_filter.mp hp
      have hk' : a.2+1 ≤ Nat.log a.1 n := by have := Finset.mem_range.mp hk; omega
      have hle := Nat.pow_le_of_le_log (by have := Finset.mem_range.mp hpn; have := hp.two_le; omega : n≠0) hk'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.isPrimePow.pow (by omega)⟩
    · intro a ha b hb hab
      have hpa := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).2
      have hpb := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2
      obtain ⟨hp,hk⟩ := hpa.pow_inj hpb hab
      cases a
      cases b
      simp_all
    · intro d hd
      obtain ⟨hdn,hd⟩ := Finset.mem_filter.mp hd
      obtain ⟨p,k,hp,hk,hpow⟩ := (isPrimePow_nat_iff d).mp hd
      have hdn' : d≤n := by have := Finset.mem_range.mp hdn; omega
      have hkle : k≤Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (hpow ▸ hdn')
      have hpn : p≤n := by
        calc
          p=p^1 := by simp
          _≤p^k := Nat.pow_le_pow_right hp.one_lt.le hk
          _≤n := hpow ▸ hdn'
      refine ⟨⟨p,k-1⟩,?_,?_⟩
      · apply Finset.mem_sigma.mpr
        dsimp only
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩,
          Finset.mem_range.mpr (by omega)⟩
      · simpa [Nat.sub_add_cancel hk] using hpow
    · intro a ha
      rfl
  have hfilter : (∑ d ∈ (Finset.range (n+1)).filter IsPrimePow, ArithmeticFunction.vonMangoldt d)=psi n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    intro h
    exact hnot (Finset.mem_filter.mpr ⟨hd,h⟩)
  rw [hfilter] at he
  rw [← he]
  unfold powers
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  simp [ArithmeticFunction.vonMangoldt_apply_pow, ArithmeticFunction.vonMangoldt_apply_prime hp']

/-- Higher powers have bases at most the integer square root. -/
theorem psi_sub_theta (n : ℕ) :
    psi n-theta n = ∑ p ∈ (Finset.range (Nat.sqrt n+1)).filter Nat.Prime,
      ((Nat.log p n-1 : ℕ):ℝ)*Real.log (p:ℝ) := by
  classical
  rw [psi_eq_prime_logs,theta,← Finset.sum_sub_distrib]
  have hpoint : ∀ p ∈ (Finset.range (n+1)).filter Nat.Prime,
      (Nat.log p n:ℝ)*Real.log (p:ℝ)-Real.log (p:ℝ)=
        ((Nat.log p n-1:ℕ):ℝ)*Real.log (p:ℝ) := by
    intro p hp
    have hpn : p≤n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
    have hp' := (Finset.mem_filter.mp hp).2
    have hk : 1≤Nat.log p n := Nat.le_log_of_pow_le hp'.one_lt (by simpa using hpn)
    rw [Nat.cast_sub hk,Nat.cast_one]
    ring
  simp_rw [Finset.sum_congr rfl hpoint]
  symm
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨hp,hprime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; have := Nat.sqrt_le_self n; omega),hprime⟩
  · intro p hp hsmall
    have hp' := (Finset.mem_filter.mp hp).2
    have hnot : ¬p≤Nat.sqrt n := by
      intro h
      exact hsmall (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp'⟩)
    have hnp : n<p^2 := by simpa only [Nat.le_sqrt',not_le] using hnot
    have hlog : Nat.log p n<2 := Nat.log_lt_of_lt_pow
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; have := hp'.two_le; omega) hnp
    have hz : Nat.log p n-1=0 := by omega
    simp [hz]

/-- Every prime base contributes at most one full logarithmic endpoint. -/
theorem prime_log_multiplicity_le {n p : ℕ} (hn : 1≤n) (hp : p.Prime) :
    (Nat.log p n:ℝ)*Real.log (p:ℝ) ≤ Real.log (n:ℝ) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hpow := Nat.pow_log_le_self p (by omega : n≠0)
  have h := Real.log_le_log (by positivity : (0:ℝ)<(p:ℝ)^(Nat.log p n))
    (show (p:ℝ)^(Nat.log p n)≤(n:ℝ) by exact_mod_cast hpow)
  simpa only [Real.log_pow] using h

end PrimePowerSeparation

def mangoldtSummatory (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n

def primeThetaSummatory (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊+1)).filter Nat.Prime, Real.log (p:ℝ)

theorem mangoldtSummatory_eq_primePowerPsi (x : ℝ) :
    mangoldtSummatory x = PrimePowerSeparation.psi ⌊x⌋₊ := rfl

theorem primeThetaSummatory_eq_primePowerTheta (x : ℝ) :
    primeThetaSummatory x = PrimePowerSeparation.theta ⌊x⌋₊ := rfl

theorem mangoldt_primeTheta_gap_nonneg (x : ℝ) :
    0 ≤ mangoldtSummatory x-primeThetaSummatory x := by
  rw [mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta,
    PrimePowerSeparation.psi_sub_theta]
  apply Finset.sum_nonneg
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))

/-- No higher prime power occurs strictly below 4. -/
theorem mangoldt_primeTheta_gap_zero_below_four {x : ℝ} (hx : x < 4) :
    mangoldtSummatory x-primeThetaSummatory x = 0 := by
  rw [mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta,
    PrimePowerSeparation.psi_sub_theta]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hpr,hp⟩ := Finset.mem_filter.mp hp
  have hp2 := hp.two_le
  have hps : p ≤ Nat.sqrt ⌊x⌋₊ := by have h := Finset.mem_range.mp hpr; omega
  have hsq := Nat.sqrt_le' ⌊x⌋₊
  have hfloor : ⌊x⌋₊ < 4 := (Nat.floor_lt' (by norm_num)).mpr hx
  nlinarith

/-- Chebyshev's theta function at a natural endpoint. -/
def primeThetaNat (n : ℕ) : ℝ :=
  ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)

theorem primeThetaNat_eq_log_primorial (n : ℕ) :
    primeThetaNat n=Real.log (_root_.primorial n:ℝ) := by
  unfold primeThetaNat _root_.primorial
  rw [Nat.cast_prod,Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

/-- An unconditional linear Chebyshev estimate, derived from the proved
_root_.primorial inequality and valid at every natural endpoint. -/
theorem primeThetaNat_le (n : ℕ) : primeThetaNat n ≤ (n:ℝ)*Real.log 4 := by
  rw [primeThetaNat_eq_log_primorial]
  have hp : (0:ℝ) < _root_.primorial n := by exact_mod_cast _root_.primorial_pos n
  have hb : (_root_.primorial n:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast _root_.primorial_le_four_pow n
  exact (Real.log_le_log hp hb).trans_eq (Real.log_pow 4 n)

end
end JacobsthalFormal

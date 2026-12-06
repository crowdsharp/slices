import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
namespace JacobsthalFormal.PrimePowerSeparation
open scoped BigOperators
noncomputable section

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

/-- The correction retains the actual count of prime bases up to sqrt(n). -/
theorem psi_sub_theta_le_prime_count {n : ℕ} (hn : 1≤n) :
    psi n-theta n ≤
      (((Finset.range (Nat.sqrt n+1)).filter Nat.Prime).card:ℝ)*Real.log (n:ℝ) := by
  rw [psi_sub_theta]
  calc
    _≤∑ _p ∈ (Finset.range (Nat.sqrt n+1)).filter Nat.Prime, Real.log (n:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have h := prime_log_multiplicity_le hn hp'
      have hc : ((Nat.log p n-1:ℕ):ℝ)≤(Nat.log p n:ℝ) := by exact_mod_cast Nat.sub_le (Nat.log p n) 1
      exact (mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))).trans h
    _=_ := by simp

/-- The six-wheel count is valid at every endpoint; the three small primes are retained. -/
theorem prime_count_six_wheel (m : ℕ) :
    (((Finset.range (m+1)).filter Nat.Prime).card:ℝ) ≤ (m:ℝ)/3+3 := by
  have he : ((Finset.range (m+1)).filter Nat.Prime).card=Nat.primeCounting' (m+1) := by
    rw [Nat.primeCounting',Nat.count_eq_card_filter_range]
  rw [he]
  by_cases hm : m<6
  · have h := Nat.monotone_primeCounting' (show m+1≤6 by omega)
    have h6 : Nat.primeCounting' 6=3 := by decide +kernel
    rw [h6] at h
    have hr : (Nat.primeCounting' (m+1):ℝ)≤3 := by exact_mod_cast h
    have hmR : (0:ℝ)≤m := by positivity
    linarith
  · have h := Nat.primeCounting'_add_le (a := 6) (k := 7) (by decide) (by decide) (m-6)
    have he' : 7+(m-6)=m+1 := by omega
    rw [he'] at h
    have h7 : Nat.primeCounting' 7=3 := by decide +kernel
    have h6 : Nat.totient 6=2 := by decide +kernel
    rw [h7,h6] at h
    have hd : 6*((m-6)/6)≤m-6 := Nat.mul_div_le (m-6) 6
    have hn : 3*Nat.primeCounting' (m+1)≤m+9 := by omega
    have hr : 3*(Nat.primeCounting' (m+1):ℝ)≤(m:ℝ)+9 := by exact_mod_cast hn
    linarith

/-- Explicit correction using the prime count on the six-wheel, rather than all integers. -/
theorem psi_sub_theta_le_sqrt {n : ℕ} (hn : 1≤n) :
    psi n-theta n ≤ (Real.sqrt (n:ℝ)/3+3)*Real.log (n:ℝ) := by
  have h := psi_sub_theta_le_prime_count hn
  have hc := prime_count_six_wheel (Nat.sqrt n)
  have hs : (Nat.sqrt n:ℝ)≤Real.sqrt (n:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' n
  have hL : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact h.trans (mul_le_mul_of_nonneg_right (hc.trans (by linarith)) hL)

end
end JacobsthalFormal.PrimePowerSeparation

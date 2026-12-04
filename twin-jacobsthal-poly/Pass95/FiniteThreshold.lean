import Subcubic.Upgraded225Finite

/-! The exact lower endpoint for witnesses coprime to the 13-primorial.
The finite Legendre hypothesis is needed only for the longer prime bridge. -/
namespace Subcubic.Pass95

def RoughWitness (β x : ℝ) : Prop :=
  ∃ a : ℕ, InPowerInterval β x a ∧ OddSquarefreeAlmostPrime 2 a ∧ Nat.Coprime a 30030

noncomputable def cutoff : ℝ := (18 : ℝ) ^ (4 / 9 : ℝ) - 1

theorem cutoff_lt_iff {x : ℝ} (hx : 1 ≤ x) :
    cutoff < x ↔ 18 < (x + 1) ^ (9 / 4 : ℝ) := by
  have he : ((18 : ℝ) ^ (4/9 : ℝ)) ^ (9/4 : ℝ) = 18 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 18)]
    norm_num
  unfold cutoff
  rw [sub_lt_iff_lt_add]
  conv_rhs => lhs; rw [← he]
  exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 18) (4/9 : ℝ))
    (by linarith) (by norm_num : (0 : ℝ) < 9/4)).symm

theorem coprime_wheel_of_prime {p : ℕ} (hp : p.Prime) (h : 13 < p) :
    Nat.Coprime p 30030 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  rw [show (30030 : ℕ) = 2*(3*(5*(7*(11*13)))) by decide] at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with hd | hd | hd | hd | hd | hd <;>
    have := Nat.le_of_dvd (by decide) hd <;> omega

theorem cutoff_necessary {x : ℝ} {a : ℕ} (hx : 1 ≤ x)
    (hm : InPowerInterval (9/4) x a) (hc : Nat.Coprime a 30030) : cutoff < x := by
  have hpow := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 9/4)
  have ha : (1 : ℝ) < a := hpow.trans_lt hm.1
  have ha' : 1 < a := by exact_mod_cast ha
  have hmin : 17 ≤ a := by
    by_contra! hsmall
    have hnone : ∀ n : Fin 17, 2 ≤ n.val → ¬ Nat.Coprime n.val 30030 := by decide
    exact hnone ⟨a, hsmall⟩ ha' hc
  have hr : (17 : ℝ) ≤ a := by exact_mod_cast hmin
  apply (cutoff_lt_iff hx).mpr
  linarith only [hr, hm.2]

private theorem prime_witness {x : ℝ} (hx : 7/2 ≤ x)
    (hh : ∃ p : ℕ, p.Prime ∧ Odd p ∧ InPowerInterval (9/4) x p) :
    RoughWitness (9/4) x := by
  obtain ⟨p,hp,ho,hm⟩ := hh
  have h13 : (13 : ℝ) < (7/2 : ℝ) ^ (9/4 : ℝ) := by
    apply lt_fractional_power_of_power_lt (m := 9) (n := 4) <;> norm_num
  have hle := Real.rpow_le_rpow (by norm_num) hx (by norm_num : (0 : ℝ) ≤ 9/4)
  have hh' : (13 : ℝ) < p := h13.trans (hle.trans_lt hm.1)
  exact ⟨p, hm, odd_prime_is_odd_squarefree_almost_prime hp ho,
    coprime_wheel_of_prime hp (by exact_mod_cast hh')⟩

private theorem witness_seventeen {x : ℝ} (hx : 1 ≤ x) (ht : cutoff < x) (hs : x ≤ 7/2) :
    RoughWitness (9/4) x := by
  have h17 : (7/2 : ℝ) ^ (9/4 : ℝ) < 17 := by
    apply fractional_power_lt_of_power_lt (m := 9) (n := 4) <;> norm_num
  have hle := Real.rpow_le_rpow (by linarith : 0 ≤ x) hs (by norm_num : (0 : ℝ) ≤ 9/4)
  have h18 := (cutoff_lt_iff hx).mp ht
  refine ⟨17, ⟨?_, ?_⟩, odd_prime_is_odd_squarefree_almost_prime (by decide) (by decide), by decide⟩
  · exact_mod_cast hle.trans_lt h17
  · push_cast
    linarith

theorem micro_rough_iff {x : ℝ} (hx : 1 ≤ x) (hhi : x ≤ 106) :
    RoughWitness (9/4) x ↔ cutoff < x := by
  constructor
  · rintro ⟨a, hm, _, hc⟩
    exact cutoff_necessary hx hm hc
  · intro ht
    by_cases h : x ≤ 7/2
    · exact witness_seventeen hx ht h
    · exact prime_witness (le_of_not_ge h) (Upgraded225.micro_prime hx hhi)

theorem finite_prime_rough (hleg : FiniteLegendreInput 70000000000000)
    {x : ℝ} (hx : 1 ≤ x) (ht : cutoff < x) (hhi : x ≤ 2026533621420) :
    RoughWitness (9/4) x := by
  by_cases h : x ≤ 7/2
  · exact witness_seventeen hx ht h
  · exact prime_witness (le_of_not_ge h) (Upgraded225.finite_prime hleg hx hhi)

end Subcubic.Pass95

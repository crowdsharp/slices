import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Certified count `≥ K` of base-3 Wieferich (Mirimanoff) primes `p` satisfying `p² ∣ (3^{p-1} - 1)`. -/
def target_pred (K : ℝ) : Prop :=
  ∃ S : Finset ℕ, K ≤ (S.card : ℝ) ∧
    ∀ p ∈ S, Nat.Prime p ∧ 3 < p ∧ p ^ 2 ∣ (3 ^ (p - 1) - 1)

end SharpBounds

namespace SharpBounds
private theorem dvdOfThreeResidue {e m : ℕ} (hm : 1 < m)
    (h : 3^e % m = 1) : m ∣ 3^e-1 := by
  apply (Nat.modEq_iff_dvd' (Nat.pow_pos (by decide : 0 < 3))).mp
  show 1 % m = 3^e % m
  rw [Nat.mod_eq_of_lt hm, h]

private theorem doubleResidue {a e m r : ℕ} (h : a^e%m = r) :
    a^(e+e)%m = (r*r)%m := by
  calc
    _ = (a^e*a^e)%m := by rw [pow_add]
    _ = ((a^e%m)*(a^e%m))%m := Nat.mul_mod _ _ _
    _ = _ := by rw [h]

private theorem successorResidue {a e m r : ℕ} (h : a^e%m = r) :
    a^(e+1)%m = (r*a)%m := by
  calc
    _ = (a^e*a)%m := by rw [pow_succ]
    _ = ((a^e%m)*(a%m))%m := Nat.mul_mod _ _ _
    _ = _ := by
      have hr : r%m = r := by rw [← h, Nat.mod_mod]
      rw [h, Nat.mul_mod r a m,hr]

private theorem largeWitness : (3:ℕ)^1006002 % 1012042036009 = 1 := by
  have h0 : (3:ℕ)^0 % 1012042036009 = 1 := by decide +kernel
  have h1 : (3:ℕ)^1 % 1012042036009 = 3 := by
    have hh := successorResidue (doubleResidue h0)
    rw [show (0+0)+1 = (1:ℕ) by decide, show ((1*1)%1012042036009*3)%1012042036009 = (3:ℕ) by decide] at hh
    exact hh
  have h2 : (3:ℕ)^3 % 1012042036009 = 27 := by
    have hh := successorResidue (doubleResidue h1)
    rw [show (1+1)+1 = (3:ℕ) by decide, show ((3*3)%1012042036009*3)%1012042036009 = (27:ℕ) by decide] at hh
    exact hh
  have h3 : (3:ℕ)^7 % 1012042036009 = 2187 := by
    have hh := successorResidue (doubleResidue h2)
    rw [show (3+3)+1 = (7:ℕ) by decide, show ((27*27)%1012042036009*3)%1012042036009 = (2187:ℕ) by decide] at hh
    exact hh
  have h4 : (3:ℕ)^15 % 1012042036009 = 14348907 := by
    have hh := successorResidue (doubleResidue h3)
    rw [show (7+7)+1 = (15:ℕ) by decide, show ((2187*2187)%1012042036009*3)%1012042036009 = (14348907:ℕ) by decide] at hh
    exact hh
  have h5 : (3:ℕ)^30 % 1012042036009 = 446598784822 := by
    have hh := doubleResidue h4
    rw [show 15+15 = (30:ℕ) by decide, show (14348907*14348907)%1012042036009 = (446598784822:ℕ) by decide] at hh
    exact hh
  have h6 : (3:ℕ)^61 % 1012042036009 = 852399235208 := by
    have hh := successorResidue (doubleResidue h5)
    rw [show (30+30)+1 = (61:ℕ) by decide, show ((446598784822*446598784822)%1012042036009*3)%1012042036009 = (852399235208:ℕ) by decide] at hh
    exact hh
  have h7 : (3:ℕ)^122 % 1012042036009 = 104485392181 := by
    have hh := doubleResidue h6
    rw [show 61+61 = (122:ℕ) by decide, show (852399235208*852399235208)%1012042036009 = (104485392181:ℕ) by decide] at hh
    exact hh
  have h8 : (3:ℕ)^245 % 1012042036009 = 895464453693 := by
    have hh := successorResidue (doubleResidue h7)
    rw [show (122+122)+1 = (245:ℕ) by decide, show ((104485392181*104485392181)%1012042036009*3)%1012042036009 = (895464453693:ℕ) by decide] at hh
    exact hh
  have h9 : (3:ℕ)^491 % 1012042036009 = 787009576236 := by
    have hh := successorResidue (doubleResidue h8)
    rw [show (245+245)+1 = (491:ℕ) by decide, show ((895464453693*895464453693)%1012042036009*3)%1012042036009 = (787009576236:ℕ) by decide] at hh
    exact hh
  have h10 : (3:ℕ)^982 % 1012042036009 = 699666208663 := by
    have hh := doubleResidue h9
    rw [show 491+491 = (982:ℕ) by decide, show (787009576236*787009576236)%1012042036009 = (699666208663:ℕ) by decide] at hh
    exact hh
  have h11 : (3:ℕ)^1964 % 1012042036009 = 739005455314 := by
    have hh := doubleResidue h10
    rw [show 982+982 = (1964:ℕ) by decide, show (699666208663*699666208663)%1012042036009 = (739005455314:ℕ) by decide] at hh
    exact hh
  have h12 : (3:ℕ)^3929 % 1012042036009 = 426315295446 := by
    have hh := successorResidue (doubleResidue h11)
    rw [show (1964+1964)+1 = (3929:ℕ) by decide, show ((739005455314*739005455314)%1012042036009*3)%1012042036009 = (426315295446:ℕ) by decide] at hh
    exact hh
  have h13 : (3:ℕ)^7859 % 1012042036009 = 194320632474 := by
    have hh := successorResidue (doubleResidue h12)
    rw [show (3929+3929)+1 = (7859:ℕ) by decide, show ((426315295446*426315295446)%1012042036009*3)%1012042036009 = (194320632474:ℕ) by decide] at hh
    exact hh
  have h14 : (3:ℕ)^15718 % 1012042036009 = 8456740733 := by
    have hh := doubleResidue h13
    rw [show 7859+7859 = (15718:ℕ) by decide, show (194320632474*194320632474)%1012042036009 = (8456740733:ℕ) by decide] at hh
    exact hh
  have h15 : (3:ℕ)^31437 % 1012042036009 = 735879407178 := by
    have hh := successorResidue (doubleResidue h14)
    rw [show (15718+15718)+1 = (31437:ℕ) by decide, show ((8456740733*8456740733)%1012042036009*3)%1012042036009 = (735879407178:ℕ) by decide] at hh
    exact hh
  have h16 : (3:ℕ)^62875 % 1012042036009 = 975753545976 := by
    have hh := successorResidue (doubleResidue h15)
    rw [show (31437+31437)+1 = (62875:ℕ) by decide, show ((735879407178*735879407178)%1012042036009*3)%1012042036009 = (975753545976:ℕ) by decide] at hh
    exact hh
  have h17 : (3:ℕ)^125750 % 1012042036009 = 206178610824 := by
    have hh := doubleResidue h16
    rw [show 62875+62875 = (125750:ℕ) by decide, show (975753545976*975753545976)%1012042036009 = (206178610824:ℕ) by decide] at hh
    exact hh
  have h18 : (3:ℕ)^251500 % 1012042036009 = 575340845266 := by
    have hh := doubleResidue h17
    rw [show 125750+125750 = (251500:ℕ) by decide, show (206178610824*206178610824)%1012042036009 = (575340845266:ℕ) by decide] at hh
    exact hh
  have h19 : (3:ℕ)^503001 % 1012042036009 = 1012042036008 := by
    have hh := successorResidue (doubleResidue h18)
    rw [show (251500+251500)+1 = (503001:ℕ) by decide, show ((575340845266*575340845266)%1012042036009*3)%1012042036009 = (1012042036008:ℕ) by decide] at hh
    exact hh
  have h20 : (3:ℕ)^1006002 % 1012042036009 = 1 := by
    have hh := doubleResidue h19
    rw [show 503001+503001 = (1006002:ℕ) by decide, show (1012042036008*1012042036008)%1012042036009 = (1:ℕ) by decide] at hh
    exact hh
  exact h20

set_option maxHeartbeats 1200000 in
theorem target_bound : target_pred (2 : ℝ) := by
  refine ⟨{11,1006003}, by norm_num, ?_⟩
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨by norm_num,by norm_num,by decide +kernel⟩
  · refine ⟨by norm_num,by norm_num,?_⟩
    rw [show 1006003^2 = (1012042036009:ℕ) by decide, show 1006003-1 = (1006002:ℕ) by decide]
    exact @dvdOfThreeResidue 1006002 1012042036009 (by decide) largeWitness

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

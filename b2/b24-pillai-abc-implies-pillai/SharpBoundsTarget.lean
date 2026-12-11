import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

namespace SharpBounds

/-- Airtight Mathlib-bound spec: assuming the `abc` conjecture with `ε < 1/6`, for every `c ≥ 1`,
    Pillai's equation `a^x - b^y = c` (`a, b ≥ 2`, `x, y ≥ 2`, `gcd(a,b)=1`, `1/x + 1/y < 5/6`)
    has only finitely many solutions (`C = 1/6` exact threshold). -/
def B24PillaiAbcImpliesPillaiBound (C : ℝ) : Prop :=
  C = 1 / 6 ∧
  ∀ ε : ℝ, 0 < ε → ε < C →
    (∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) →
    ∀ c : ℕ, 1 ≤ c →
      Set.Finite {t : ℕ × ℕ × ℕ × ℕ |
        2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧
        Nat.Coprime t.1 t.2.1 ∧ t.1 ^ t.2.2.1 = t.2.1 ^ t.2.2.2 + c ∧
        (1 : ℚ) / t.2.2.1 + 1 / t.2.2.2 < 5 / 6}

end SharpBounds

namespace SharpBounds
private theorem smallBases {a b x y z : ℕ} (ha : 2≤a) (hb : 2≤b) (hx : 2≤x) (hy : 2≤y)
    (h : (1:ℚ)/x+1/y<5/6) (hax : a^x≤z) (hby : b^y≤z) : (a*b)^6≤z^5 := by
  have step {u v : ℕ} (hu : u^2≤z) (hv : v^3≤z) : (u*v)^6≤z^5 := calc
    _ = (u^2)^3*(v^3)^2 := by ring
    _ ≤ z^3*z^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hu 3) (Nat.pow_le_pow_left hv 2)
    _ = _ := by ring
  have h2a := (Nat.pow_le_pow_right (by omega : 0<a) hx).trans hax
  have h2b := (Nat.pow_le_pow_right (by omega : 0<b) hy).trans hby
  by_cases hy3 : 3≤y
  · exact step h2a ((Nat.pow_le_pow_right (by omega) hy3).trans hby)
  · have hx3 : 3≤x := by
      by_contra! bad
      have x2 : x=2 := by omega
      have y2 : y=2 := by omega
      norm_num [x2,y2] at h
    rw [Nat.mul_comm]
    exact step h2b ((Nat.pow_le_pow_right (by omega) hx3).trans hax)
private theorem removePowers {a b x y c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hx : 0<x) (hy : 0<y) :
    (∏ p ∈ (b^y*c*a^x).primeFactors,p) ≤ a*b*c := by
  have hp : (b^y*c*a^x).primeFactors = (a*b*c).primeFactors := by
    simp only [Nat.primeFactors_mul (Nat.mul_pos (pow_pos hb _) hc).ne' (pow_pos ha _).ne',
      Nat.primeFactors_mul (pow_pos hb _).ne' hc.ne',Nat.primeFactors_mul (Nat.mul_pos ha hb).ne' hc.ne',
      Nat.primeFactors_mul ha.ne' hb.ne',Nat.primeFactors_pow a hx.ne',Nat.primeFactors_pow b hy.ne']
    ac_rfl
  rw [hp]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha hb) hc) (Nat.prod_primeFactors_dvd _)
private theorem boundHeight {Z A K c ε : ℝ} (hz : 0<Z) (ha : 1≤A) (hk : 0<K) (hc : 0≤c)
    (he : 1+ε≤7/6) (habc : Z≤K*A^(1+ε)) (hA : A^6≤Z^5*c^6) : Z ≤ K^36*c^42 := by
  have han : 0≤A := zero_le_one.trans ha
  have h₁ := habc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha he) hk.le)
  have hh := pow_le_pow_left₀ hz.le h₁ 36
  have rr : (A^(7/6:ℝ))^(36:ℕ)=(A^(6:ℕ))^(7:ℕ) := by
    rw [←Real.rpow_natCast _ 36,←Real.rpow_mul han]
    norm_num
    ring
  rw [mul_pow,rr] at hh
  have q := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg han 6) hA 7) (pow_nonneg hk.le 36))
  apply le_of_mul_le_mul_right _ (pow_pos hz 35)
  calc
    Z*Z^35 = Z^36 := by ring
    _ ≤ _ := q
    _ = _ := by ring

theorem target_bound : B24PillaiAbcImpliesPillaiBound (1/6) := by
  refine ⟨rfl,?_⟩
  intro ε he hε hyp c hc
  obtain ⟨K,hK,abc⟩ := hyp
  let B := ⌈K^36*(c:ℝ)^42⌉₊
  let I := Set.Iic B
  have hI : I.Finite := Set.finite_Iic B
  apply (hI.prod (hI.prod (hI.prod hI))).subset
  rintro ⟨a,b,x,y⟩ ⟨ha,hb,hx,hy,hab,eq,frac⟩
  dsimp only at ha hb hx hy hab eq frac
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have xp : 0<x := by omega
  have yp : 0<y := by omega
  have az := pow_pos ap x
  have bz := pow_pos bp y
  have cop : (b^y).Coprime c := by
    apply Nat.coprime_self_add_right.mp
    rw [←eq]
    exact (hab.symm.pow_left y).pow_right x
  let Z := a^x
  let A := ∏ p ∈ (b^y*c*a^x).primeFactors,p
  have hrad : A≤a*b*c := removePowers ap bp hc xp yp
  have hrad1 : 1≤A := Finset.prod_pos (fun i hi => (Nat.prime_of_mem_primeFactors hi).pos)
  have hs := smallBases ha hb hx hy frac (le_rfl : a^x≤Z) (show b^y≤Z by dsimp [Z];omega)
  have ha6 : A^6 ≤ Z^5*c^6 := calc
    A^6 ≤ (a*b*c)^6 := Nat.pow_le_pow_left hrad 6
    _ = (a*b)^6*c^6 := mul_pow .. 
    _ ≤ _ := Nat.mul_le_mul_right _ hs
  have habc := abc (b^y) c Z bz hc az cop eq.symm
  have he' : (Z:ℝ)≤K^36*(c:ℝ)^42 := boundHeight (by exact_mod_cast az)
    (by exact_mod_cast hrad1 : (1:ℝ)≤(A:ℝ)) hK (Nat.cast_nonneg c) (by linarith) habc (by exact_mod_cast ha6)
  have zB : Z≤B := Nat.cast_le.mp (he'.trans (Nat.le_ceil _))
  have nz : b^y≤Z := by dsimp [Z];omega
  change a≤B ∧ b≤B ∧ x≤B ∧ y≤B
  exact ⟨(le_self_pow₀ (by omega) xp.ne').trans zB,
    (le_self_pow₀ (by omega) yp.ne').trans (nz.trans zB),
    (Nat.lt_pow_self (by omega : 1<a) : x<a^x).le.trans zB,
    (Nat.lt_pow_self (by omega : 1<b) : y<b^y).le.trans (nz.trans zB)⟩
end SharpBounds

#print axioms SharpBounds.target_bound

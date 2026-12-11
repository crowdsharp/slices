import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `x ≥ x₀`, there are at least 2 primes in `(x, 2x]`
    (exact optimal `x₀ = 6`, since `R₂ = 11`). -/
def B21BertrandTwoPrimes2xBound (x₀ : ℝ) : Prop :=
  ∀ x : ℝ, x₀ ≤ x →
    2 ≤ Nat.primeCounting (Nat.floor (2 * x)) - Nat.primeCounting (Nat.floor x)

end SharpBounds

namespace SharpBounds

private theorem halfCount (x : ℕ) : Nat.primeCounting x - Nat.primeCounting (x/2) = ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,
    ← Finset.card_sdiff_of_subset (show (x/2).primesLE ⊆ x.primesLE from fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.div_le_self ..),(Nat.mem_primesLE.mp hp).2⟩)]
  congr 1
  ext p
  simp only [Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Icc]
  by_cases hp : Nat.Prime p <;> simp [hp] <;> omega

-- The small-factor estimate follows Mathlib.NumberTheory.Bertrand (Apache-2.0).
open Nat Finset
private theorem smallProd (n : ℕ) (hn : 2 < n) :
    (∏ p ∈ Finset.range (2*n/3+1),p^n.centralBinom.factorization p) ≤ (2*n)^Nat.sqrt (2*n)*4^(2*n/3) := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2*n := by omega
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← this, ←
    Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : #(Finset.Icc 1 (sqrt (2 * n))) = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le


private theorem factorBound (n : ℕ) (hn : 2<n) (U : Finset ℕ) (hu : U=(Finset.Icc (n+1) (2*n)).filter Nat.Prime) :
    n.centralBinom ≤ ((2*n)^Nat.sqrt (2*n)*4^(2*n/3)) * (2*n)^U.card := by
  let S := Finset.range (2*n/3+1)
  let f (p : ℕ) := p^n.centralBinom.factorization p
  have hd : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro p hs hu'
    have hh := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hu ▸ hu')).1).1
    have hk := Finset.mem_range.mp hs
    omega
  have he : (∏ p ∈ S ∪ U, f p) = n.centralBinom := by
    rw [← n.prod_pow_factorization_centralBinom]
    apply Finset.prod_subset
    · intro p hp
      rcases Finset.mem_union.mp hp with hs|hs
      · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega)
      · exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hu ▸ hs)).1).2; omega)
    · intro p hlarge hnot
      have hS : p ∉ S := fun h => hnot (Finset.mem_union_left _ h)
      have hU : p ∉ U := fun h => hnot (Finset.mem_union_right _ h)
      have hsmall : 2*n/3 < p := by simpa [S] using hS
      by_cases hp : p.Prime
      · have hp' : p ≤ n := by
          by_contra! bad
          apply hU
          rw [hu]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨bad,(by have := Finset.mem_range.mp hlarge; omega)⟩,hp⟩
        simp [f,Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp' (by omega : 2*n<3*p)]
      · simp [f,Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [← he,Finset.prod_union hd]
  apply Nat.mul_le_mul (smallProd n hn)
  calc
    _ ≤ ∏ _p ∈ U,2*n := Finset.prod_le_prod (fun _ _ => Nat.pow_factorization_choose_le (by omega : 0<2*n))
    _ = _ := Finset.prod_const _
private theorem analyticBound (n : ℕ) (hn : 8192 ≤ n) :
    (2*n)^(Nat.sqrt (2*n)+5) * 4^(2*n/3) ≤ 4^n := by
  have hN : (8192:ℝ) ≤ n := by exact_mod_cast hn
  let u := Real.sqrt (2*(n:ℝ))
  have usq : u^2 = 2*n := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ u := Real.sqrt_nonneg _
  have hu : 128 ≤ u := by nlinarith
  have hlog := Real.log_le_sub_one_of_pos (show 0<u/128 by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at hlog
  have h128 : Real.log 128 < 5 := by
    rw [show (128:ℝ)=2^7 by norm_num,Real.log_pow]
    norm_num at * <;> linarith [Real.log_two_lt_d9]
  have h4 : (9:ℝ)/8 ≤ Real.log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; linarith [Real.log_two_gt_d9]
  have hlogN : Real.log (2*(n:ℝ)) ≤ u/8 := by rw [← usq,Real.log_pow]; linarith
  have hbig : (Nat.sqrt (2*n) : ℝ) ≤ u := by simpa [u] using (Real.nat_sqrt_le_real_sqrt (a:=2*n))
  have hdiv : ((2*n/3:ℕ):ℝ) ≤ 2*(n:ℝ)/3 := by
    have hh : ((2*n/3:ℕ):ℝ)*3 ≤ 2*(n:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*n) 3
    linarith
  have ht : (2*(n:ℝ))^(Nat.sqrt (2*n)+5) * 4^(2*n/3) ≤ (4:ℝ)^n := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_ofNat]
    have hm := mul_le_mul (show (Nat.sqrt (2*n):ℝ)+5 ≤ u+5 by linarith) hlogN (Real.log_nonneg (by linarith)) (by linarith)
    have hc := mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (show 0≤(n:ℝ) by positivity),sq_nonneg (u-64)]
  exact_mod_cast ht
private theorem manyLarge (n : ℕ) (hn : 8192 ≤ n) : 5 ≤ ((Finset.Icc (n+1) (2*n)).filter Nat.Prime).card := by
  let U := (Finset.Icc (n+1) (2*n)).filter Nat.Prime
  change 5 ≤ U.card
  by_contra! h
  have b := factorBound n (by omega) U rfl
  have hpow : (2*n)^U.card ≤ (2*n)^4 := pow_right_mono₀ (by omega) (by omega)
  have h0 := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have b' : n*n.centralBinom ≤ (2*n)^(Nat.sqrt (2*n)+5) * 4^(2*n/3) := calc
    _ ≤ (2*n) * (((2*n)^Nat.sqrt (2*n)*4^(2*n/3)) * (2*n)^4) :=
      Nat.mul_le_mul (by omega) (b.trans (Nat.mul_le_mul_left _ hpow))
    _ = _ := by rw [pow_add]; ring
  exact (not_lt_of_ge (b'.trans (analyticBound n hn))) h0
private theorem interval5 (x : ℕ) (lo : 41 ≤ x) (hi : x ≤ 16383) : 5 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=5) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 5 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h41 : x ≤ 45
  · apply hit ({23,29,31,37,41} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h46 : x ≤ 57
  · apply hit ({29,31,37,41,43} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h58 : x ≤ 73
  · apply hit ({37,41,43,47,53} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h74 : x ≤ 117
  · apply hit ({59,61,67,71,73} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h118 : x ≤ 201
  · apply hit ({101,103,107,109,113} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h202 : x ≤ 361
  · apply hit ({181,191,193,197,199} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h362 : x ≤ 673
  · apply hit ({337,347,349,353,359} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h674 : x ≤ 1293
  · apply hit ({647,653,659,661,673} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h1294 : x ≤ 2553
  · apply hit ({1277,1279,1283,1289,1291} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h2554 : x ≤ 5061
  · apply hit ({2531,2539,2543,2549,2551} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h5062 : x ≤ 10041
  · apply hit ({5021,5023,5039,5051,5059} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h10042 : x ≤ 16383
  · apply hit ({9973,10007,10009,10037,10039} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega

private theorem five (m : ℕ) (hm : 41 ≤ m) : 5 ≤ Nat.primeCounting m - Nat.primeCounting (m/2) := by
  by_cases h : m ≤ 16383
  · exact interval5 _ hm h
  rw [halfCount]
  exact (manyLarge (m/2) (by omega)).trans (Finset.card_le_card (fun p hp => by
    obtain ⟨hp,hprime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1,(Finset.mem_Icc.mp hp).2.trans (by omega)⟩,hprime⟩))
private theorem interval2 (x : ℕ) (lo : 11 ≤ x) (hi : x ≤ 40) : 2 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=2) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 2 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h11 : x ≤ 13
  · apply hit ({7,11} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h14 : x ≤ 21
  · apply hit ({11,13} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h22 : x ≤ 33
  · apply hit ({17,19} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h34 : x ≤ 40
  · apply hit ({29,31} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega

theorem target_bound : B21BertrandTwoPrimes2xBound (11/2) := by
  intro x hx
  let n := Nat.floor x
  let m := Nat.floor (2*x)
  have hx0 : 0 ≤ x := by linarith
  have hm : 11 ≤ m := (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
  have hn : n=m/2 := by
    have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one x
    have h3 := Nat.floor_le (show 0 ≤ 2*x by positivity)
    have h4 := Nat.lt_floor_add_one (2*x)
    have hr1 : 2*n ≤ m := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      change ((2*n : ℕ):ℝ) ≤ 2*x
      push_cast; dsimp [n]; linarith
    have hr2 : m < 2*(n+1) := by
      exact_mod_cast (show (m:ℝ) < 2*((n:ℝ)+1) by dsimp [m,n]; linarith)
    omega
  change 2 ≤ Nat.primeCounting m - Nat.primeCounting n
  rw [hn]
  by_cases h : m ≤ 40
  · exact interval2 m hm h
  · exact le_trans (by decide : 2 ≤ 5) (five m (by omega))
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

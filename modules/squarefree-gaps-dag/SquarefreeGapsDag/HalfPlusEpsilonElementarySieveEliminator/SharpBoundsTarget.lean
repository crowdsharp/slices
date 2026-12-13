import SquarefreeGapsDag.Specs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace SquarefreeGapsDag.HalfPlusEpsilonElementarySieveEliminator

private def multiples (N M d : ℕ) : Finset ℕ :=
  (Finset.Icc N (N+M)).filter (fun x => d ∣ x)

private theorem cardMultiples (N M d : ℕ) :
    (multiples N M d).card ≤ M/d + 2 := by
  classical
  let s := multiples N M d
  have s_inj : Set.InjOn (fun x : ℕ => x/d) s := by
    intro x hx y hy he
    have hxd := (Finset.mem_filter.mp hx).2
    have hyd := (Finset.mem_filter.mp hy).2
    calc
      x = x/d*d := (Nat.div_mul_cancel hxd).symm
      _ = y/d*d := congrArg (· * d) he
      _ = y := Nat.div_mul_cancel hyd
  have s_sub : s.image (fun x => x/d) ⊆ Finset.Icc (N/d) ((N+M)/d) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hlo, Nat.div_le_div_right hhi⟩
  have hc := Finset.card_le_card s_sub
  rw [Finset.card_image_of_injOn s_inj, Nat.card_Icc] at hc
  have h := Nat.add_div_le_div_add_div_add_one N M d
  have hf : N/d ≤ (N+M)/d := Nat.div_le_div_right (by omega)
  change s.card ≤ M/d + 2
  omega

private theorem squareTerm (x : ℝ) (hx : 0 < x) :
    1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
  have hpos : 0 < x*(x+1) := by positivity
  have hd : x*(x+1) ≤ (x+1)^2 := by nlinarith
  refine (one_div_le_one_div_of_le hpos hd).trans_eq ?_
  field_simp
  ring

private theorem tailBound (k : ℕ) :
    (∑ i ∈ Finset.range k, (1 : ℝ)/((i : ℝ)+3)^2) ≤ 1/2 - 1/((k : ℝ)+2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : (1 : ℝ) / ((k : ℝ) + 3)^2 ≤ 1/((k : ℝ) + 2) - 1/((k : ℝ) + 3) := by
      convert squareTerm ((k : ℝ) + 2) (by positivity) using 1 <;> ring
    have he : (k : ℝ) + 1 + 2 = (k : ℝ) + 3 := by ring
    rw [he]
    linarith only [ih, h]

private theorem reciprocalBound (k : ℕ) :
    (∑ i ∈ Finset.range k, (1 : ℝ)/((i : ℝ)+2)^2) ≤ 3/4 := by
  cases k with
  | zero => norm_num
  | succ k =>
    rw [Finset.sum_range_succ']
    have ht := tailBound k
    have hrec : (0 : ℝ) ≤ 1/((k : ℝ)+2) := by positivity
    simp only [Nat.cast_succ, Nat.cast_zero] 
    have he (i : ℕ) : (i : ℝ) + 1 + 2 = (i : ℝ) + 3 := by ring
    simp only [he]
    have htwo : (1 : ℝ) / (0+2)^2 = 1/4 := by norm_num
    rw [htwo]
    linarith only [ht, hrec]

private theorem countBound (N M K : ℕ) :
    (∑ i ∈ Finset.range K, ((multiples N M ((i+2)^2)).card : ℝ)) ≤
      (M : ℝ) * (3/4) + 2*K := by
  calc
    _ ≤ ∑ i ∈ Finset.range K, ((M : ℝ) * (1 / ((i : ℝ)+2)^2) + 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hn := cardMultiples N M ((i+2)^2)
      have hd : (0 : ℝ) < ((i : ℝ)+2)^2 := by positivity
      have hm := Nat.div_mul_le_self M ((i+2)^2)
      have hm' : ((M / ((i+2)^2) : ℕ) : ℝ) * ((i : ℝ)+2)^2 ≤ M := by exact_mod_cast hm
      have hdiv := (le_div_iff₀ hd).mpr hm'
      have hc : ((multiples N M ((i+2)^2)).card : ℝ) ≤ ((M/((i+2)^2) : ℕ) : ℝ)+2 := by
        exact_mod_cast hn
      rw [mul_one_div]
      exact hc.trans (add_le_add_left hdiv 2)
    _ = (M : ℝ)*(∑ i ∈ Finset.range K, (1 : ℝ)/((i : ℝ)+2)^2) + 2*K := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp [mul_comm]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (reciprocalBound K) (Nat.cast_nonneg M)) _

private theorem sieve (N : ℕ) (hN : 2 ≤ N) :
    ∃ x ∈ Finset.Icc N (N + 64*(N.sqrt+1)), Squarefree x := by
  classical
  let r := N.sqrt + 1
  let M := 64*r
  let K := 8*r
  let I := Finset.Icc N (N+M)
  let U := (Finset.range K).biUnion (fun i => multiples N M ((i+2)^2))
  have hr : 2 ≤ r := by
    have h := (Nat.le_sqrt.mpr (show 1*1 ≤ N by omega) : 1 ≤ N.sqrt)
    omega
  have hNlt : N < r^2 := Nat.lt_succ_sqrt' N
  have hmul : 2*r ≤ r*r := Nat.mul_le_mul_right r hr
  have hNK : N + M < K^2 := by
    dsimp [M, K]
    nlinarith only [hNlt, hmul]
  have hI : I.card = M+1 := by
    simp only [I, Nat.card_Icc]
    omega
  have hU : U.card ≤ M := by
    have hsum := countBound N M K
    have hsub := (Finset.card_biUnion_le :
      U.card ≤ ∑ i ∈ Finset.range K, (multiples N M ((i+2)^2)).card)
    have hsub' : (U.card : ℝ) ≤ ∑ i ∈ Finset.range K, ((multiples N M ((i+2)^2)).card : ℝ) := by
      exact_mod_cast hsub
    have hc : (U.card : ℝ) ≤ M := by
      have hh := hsub'.trans hsum
      dsimp [M,K] at hh ⊢
      push_cast at hh ⊢
      linarith only [hh]
    exact_mod_cast hc
  by_contra! hnone
  have isub : I ⊆ U := by
    intro x hx
    have hnot : ¬Squarefree x := hnone x hx
    rw [Nat.squarefree_iff_prime_squarefree] at hnot
    push Not at hnot
    obtain ⟨p, hp, hpd⟩ := hnot
    have hxI := Finset.mem_Icc.mp hx
    have hpSq : p^2 ≤ x := by rw [pow_two]; exact Nat.le_of_dvd (by omega) hpd
    have hpK : p < K := by
      by_contra! h
      have hm := Nat.mul_le_mul h h
      rw [← pow_two, ← pow_two] at hm
      omega
    have hpeq : p - 2 + 2 = p := by have := hp.two_le; omega
    refine Finset.mem_biUnion.mpr ⟨p - 2, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_filter.mpr ⟨hx, by rwa [hpeq, pow_two]⟩
  have hbad := Finset.card_le_card isub
  omega
theorem half_plus_eps_sqfree_ok : SquarefreeGapsDag.Specs.HalfPlusEpsilonElementarySieveEliminatorSpec := by
  refine ⟨128, by norm_num, ?_⟩
  intro ε hε N hN
  obtain ⟨x, hx, hsf⟩ := sieve N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx
  have hroot : (N.sqrt : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' N
  have hbase : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow := Real.rpow_le_rpow_of_exponent_le hbase hε
  have hr : 1 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  have hmul : ((64 * (N.sqrt + 1) : ℕ) : ℝ) ≤ 128 * (N : ℝ)^ε := by
    have hr' : (1 : ℝ) ≤ N.sqrt := by exact_mod_cast hr
    push_cast
    linarith only [hroot, hpow, hr']
  have hceil : 64 * (N.sqrt + 1) ≤ Nat.ceil (128 * (N : ℝ)^ε) := by
    exact_mod_cast hmul.trans (Nat.le_ceil _)
  exact ⟨x, Finset.mem_Icc.mpr ⟨hlo, by omega⟩, hsf⟩

end SquarefreeGapsDag.HalfPlusEpsilonElementarySieveEliminator

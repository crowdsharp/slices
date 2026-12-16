import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000



namespace SharpBounds

/-- Explicit Littlewood simultaneous approximation upper constant C: ∀ α β, ∀ N₀, ∃ n ≥ N₀, n ‖nα‖ ‖nβ‖ ≤ C. -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (α β : ℝ) (N₀ : ℕ), ∃ n : ℕ, 1 ≤ n ∧ N₀ ≤ n ∧
    (n : ℝ) * min (Int.fract ((n : ℝ) * α)) (1 - Int.fract ((n : ℝ) * α)) *
      min (Int.fract ((n : ℝ) * β)) (1 - Int.fract ((n : ℝ) * β)) ≤ C

private noncomputable def distZ (x : ℝ) := min (Int.fract x) (1-Int.fract x)

private theorem distZ_nonneg (x : ℝ) : 0 ≤ distZ x := by
  rw [distZ, ← abs_sub_round_eq_min]
  exact abs_nonneg _

private theorem distZ_le_int (x : ℝ) (p : ℤ) : distZ x ≤ |x-(p:ℝ)| := by
  rw [distZ, ← abs_sub_round_eq_min]
  exact round_le x p

private theorem distZ_double (x : ℝ) :
    distZ (2*x) ≤ 2*distZ x ∧ distZ (2*x) ≤ 1-2*distZ x := by
  have hdist : distZ x = |x-(round x : ℝ)| := (abs_sub_round_eq_min x).symm
  have hhalf := abs_sub_round x
  constructor
  · have hb := distZ_le_int (2*x) (2*round x)
    rw [show 2*x-((2*round x : ℤ):ℝ) = 2*(x-(round x:ℝ)) by push_cast; ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← hdist] at hb
    exact hb
  · by_cases hsg : 0 ≤ x-(round x : ℝ)
    · have hb := distZ_le_int (2*x) (2*round x+1)
      rw [show 2*x-((2*round x+1 : ℤ):ℝ) = 2*(x-(round x:ℝ))-1 by push_cast; ring,
        abs_of_nonpos (by rw [abs_of_nonneg hsg] at hhalf; linarith only [hhalf])] at hb
      rw [hdist, abs_of_nonneg hsg]
      linarith only [hb]
    · have hsg := le_of_not_ge hsg
      have hb := distZ_le_int (2*x) (2*round x-1)
      rw [show 2*x-((2*round x-1 : ℤ):ℝ) = 2*(x-(round x:ℝ))+1 by push_cast; ring,
        abs_of_nonneg (by rw [abs_of_nonpos hsg] at hhalf; linarith only [hhalf])] at hb
      rw [hdist, abs_of_nonpos hsg]
      linarith only [hb]

private theorem good_large_denominator (a : ℝ) (ha : Irrational a) (N : ℕ) :
    ∃ z : ℚ, N ≤ z.den ∧ |a-(z:ℝ)| < 1/(Real.sqrt 5*(z.den:ℝ)^2) := by
  classical
  let S : Set ℚ := {z | |a-(z:ℝ)| < 1/(Real.sqrt 5*(z.den:ℝ)^2)}
  have hS : S.Infinite := Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational ha
  by_contra h
  have hN (z : ℚ) (hz : z ∈ S) : z.den < N := lt_of_not_ge (fun he => h ⟨z,he,hz⟩)
  obtain ⟨B,hB⟩ := exists_int_gt ((|a|+1)*(N:ℝ))
  apply hS
  apply Set.Finite.of_injOn
    (t := (Set.Icc (-B) B : Set ℤ).prod (Set.Icc 0 N : Set ℕ))
    (f := fun z : ℚ => (z.num,z.den))
  · intro z hz
    have hZd : (1 : ℝ) ≤ z.den := by exact_mod_cast z.pos
    have hs : (1 : ℝ) ≤ Real.sqrt 5 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]
    have hden : (1 : ℝ) ≤ Real.sqrt 5*(z.den:ℝ)^2 := by
      have hp : (1 : ℝ) ≤ (z.den:ℝ)^2 := by nlinarith only [hZd]
      nlinarith only [mul_le_mul hs hp (by norm_num : (0:ℝ) ≤ 1) (by positivity)]
    have hz' : |a-(z:ℝ)| < 1/(Real.sqrt 5*(z.den:ℝ)^2) := hz
    have hsmall := hz'.trans_le ((div_le_one (by linarith only [hden])).2 hden)
    have habs : |(z:ℝ)| ≤ |a|+1 := by
      have he := abs_sub_le (z:ℝ) a 0
      rw [sub_zero,sub_zero,abs_sub_comm (z:ℝ) a] at he
      linarith only [he,hsmall]
    have hzr : (z.num : ℝ) = (z:ℝ)*(z.den:ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ (by positivity)]
    have hn : |(z.num : ℝ)| ≤ (|a|+1)*(N:ℝ) := by
      rw [hzr, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (z.den:ℝ))]
      exact mul_le_mul habs (by exact_mod_cast (hN z hz).le) (by positivity) (by positivity)
    have hnb : |z.num| ≤ B := by exact_mod_cast (hn.trans hB.le)
    exact ⟨abs_le.mp hnb, ⟨Nat.zero_le _, (hN z hz).le⟩⟩
  · intro x _ y _ he
    have hnum : x.num = y.num := congrArg Prod.fst he
    have hden : x.den = y.den := congrArg Prod.snd he
    calc
      x = (x.num : ℚ)/x.den := x.num_div_den.symm
      _ = (y.num : ℚ)/y.den := by rw [hnum,hden]
      _ = y := y.num_div_den
  · exact (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)

private theorem denominator_distZ (a : ℝ) (N : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ N ≤ n ∧ (n:ℝ)*distZ ((n:ℝ)*a) ≤ 0.4472136 := by
  by_cases ha : Irrational a
  · obtain ⟨z,hz,he⟩ := good_large_denominator a ha N
    have hd : (0 : ℝ) < z.den := by exact_mod_cast z.pos
    have hs : (2.23606797749978 : ℝ) ≤ Real.sqrt 5 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]
    have hp : (0:ℝ) < Real.sqrt 5 := by linarith only [hs]
    refine ⟨z.den,z.pos,hz,?_⟩
    have hdif : (z.den:ℝ)*a-(z.num:ℝ) = (z.den:ℝ)*(a-(z:ℝ)) := by
      rw [Rat.cast_def]
      field_simp [hd.ne'] <;> ring
    have hmin := distZ_le_int ((z.den:ℝ)*a) z.num
    rw [hdif,abs_mul,abs_of_pos hd] at hmin
    have hmin' := mul_le_mul_of_nonneg_left hmin hd.le
    have ht := (lt_div_iff₀ (mul_pos hp (sq_pos_of_pos hd))).1 he
    have hres : (z.den:ℝ)*distZ ((z.den:ℝ)*a) ≤ 1/Real.sqrt 5 := by
      apply (le_div_iff₀ hp).2
      have hh := mul_le_mul_of_nonneg_right hmin' hp.le
      nlinarith only [ht,hh]
    apply hres.trans
    apply (div_le_iff₀ hp).2
    nlinarith only [hs]
  · have ha' : a ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp ha
    obtain ⟨z, rfl⟩ := ha' 
    let n : ℕ := (N+1)*z.den
    have hn : N+1 ≤ n := by
      have hh := Nat.mul_le_mul_left (N+1) (show 1 ≤ z.den from z.pos)
      simpa only [mul_one] using hh
    have hq : (z.den:ℝ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    have he : (n:ℝ)*(z:ℝ)-((((N:ℤ)+1)*z.num : ℤ):ℝ) = 0 := by
      unfold n
      rw [Rat.cast_def]
      push_cast
      field_simp [hq]
      ring
    have hd := distZ_le_int ((n:ℝ)*(z:ℝ)) (((N:ℤ)+1)*z.num)
    rw [he,abs_zero] at hd
    have h := le_antisymm hd (distZ_nonneg _)
    refine ⟨n,by omega,by omega,?_⟩
    rw [h,mul_zero]
    norm_num



private theorem distZ_scale (k : ℕ) (u : ℝ) :
    distZ (k*u) ≤ (k : ℝ)*distZ u := by
  have h := distZ_le_int (k*u) ((k : ℤ)*round u)
  rw [show (k:ℝ)*u - (((k:ℤ)*round u : ℤ):ℝ) =
      (k:ℝ)*(u-(round u:ℝ)) by push_cast; ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_round_eq_min] at h
  exact h

private theorem distZ_nine (v : ℝ) : distZ (9*v) ≤ |9*distZ v-4| := by
  have hdist : distZ v = |v-(round v:ℝ)| := (abs_sub_round_eq_min v).symm
  by_cases h : 0 ≤ v-(round v:ℝ)
  · have up := distZ_le_int (9*v) (9*round v+4)
    convert up using 1
    rw [hdist, abs_of_nonneg h]
    congr 1
    push_cast
    ring
  · have up := distZ_le_int (9*v) (9*round v-4)
    convert up using 1
    rw [hdist, abs_of_nonpos (le_of_not_ge h), ← abs_neg]
    congr 1
    push_cast
    ring

theorem target_bound : target_pred (49622331/250000000) := by
  refine ⟨by norm_num, ?_⟩
  intro α β N
  obtain ⟨n,hn,hN,hα⟩ := denominator_distZ α N
  let u := (n:ℝ)*α
  let v := (n:ℝ)*β
  change (n:ℝ)*distZ u ≤ (0.4472136:ℝ) at hα
  have scale (k : ℕ) (hk : 1 ≤ k) (hb : (k:ℝ)^2*distZ ((k:ℝ)*v) ≤ (162/365:ℝ)) :
      ∃ m : ℕ, 1 ≤ m ∧ N ≤ m ∧
        (m:ℝ)*distZ ((m:ℝ)*α)*distZ ((m:ℝ)*β) ≤ 49622331/250000000 := by
    have hkn : n ≤ k*n := by simpa using Nat.mul_le_mul_right n hk
    refine ⟨k*n,hn.trans hkn,hN.trans hkn,?_⟩
    push_cast
    rw [mul_assoc (k:ℝ) (n:ℝ) α, mul_assoc (k:ℝ) (n:ℝ) β]
    change ((k:ℝ)*(n:ℝ))*distZ ((k:ℝ)*u)*distZ ((k:ℝ)*v) ≤ _
    calc
      _ ≤ ((k:ℝ)*(n:ℝ))*((k:ℝ)*distZ u)*distZ ((k:ℝ)*v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (distZ_scale k u) (by positivity))
          (distZ_nonneg _)
      _ = ((n:ℝ)*distZ u) * ((k:ℝ)^2*distZ ((k:ℝ)*v)) := by ring
      _ ≤ (0.4472136:ℝ)*(162/365) := mul_le_mul hα hb (mul_nonneg (sq_nonneg _) (distZ_nonneg _)) (by norm_num)
      _ ≤ _ := by norm_num
  by_cases hlow : distZ v ≤ (162/365:ℝ)
  · exact scale 1 (by decide) (by simpa using hlow)
  by_cases hhigh : (649/1460:ℝ) ≤ distZ v
  · apply scale 2 (by decide)
    have h₂ := (distZ_double v).2
    norm_num
    linarith only [h₂,hhigh]
  · apply scale 9 (by decide)
    have h9 := distZ_nine v
    have hmid : |9*distZ v-4| ≤ (2/365:ℝ) := by
      apply abs_le.mpr
      constructor <;> linarith only [lt_of_not_ge hlow, lt_of_not_ge hhigh]
    have h := h9.trans hmid
    norm_num
    linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

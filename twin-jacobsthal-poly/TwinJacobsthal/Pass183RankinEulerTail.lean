import TwinJacobsthal.Pass183RankinEulerHead

namespace TwinJacobsthal.Pass183
open scoped BigOperators
open Pass182

noncomputable def rankinTailResidues : Finset ℕ := {1,7,11,13,17,19,23,29}

private theorem prime_tail_residue {p : ℕ} (hp : p.Prime) (hp₀ : 10000 ≤ p) :
    p % 30 ∈ rankinTailResidues := by
  have hn (q : ℕ) (hq₀ : 2 ≤ q) (hq₁ : q ≤ 5) : ¬ q ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hmod (q : ℕ) (hq : q ∣ 30) (h : ¬ q ∣ p) : (p%30)%q ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ hq]
    exact fun hz => h (Nat.dvd_of_mod_eq_zero hz)
  have htable : ∀ j : Fin 30, j.val%2 ≠ 0 → j.val%3 ≠ 0 → j.val%5 ≠ 0 →
      j.val ∈ rankinTailResidues := by decide +kernel
  exact htable ⟨p%30,Nat.mod_lt _ (by decide)⟩ (hmod 2 (by decide) (hn 2 (by decide) (by decide)))
    (hmod 3 (by decide) (hn 3 (by decide) (by decide))) (hmod 5 (by decide) (hn 5 (by decide) (by decide)))

private noncomputable def tailBlockBound (j : ℕ) : ℝ :=
  (1/(30*(j:ℝ)+9959)-1/(30*(j:ℝ)+9989))/30

private theorem tail_block_nonneg (j : ℕ) : 0 ≤ tailBlockBound j := by
  have h : (1:ℝ)/(30*(j:ℝ)+9989) ≤ 1/(30*(j:ℝ)+9959) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact div_nonneg (sub_nonneg.mpr h) (by norm_num)

private theorem tail_block_sum (m : ℕ) :
    (∑ j ∈ Finset.range m, tailBlockBound j) =
      (1/(9959:ℝ)-1/(30*(m:ℝ)+9959))/30 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,tailBlockBound,Nat.cast_succ]
    rw [show 30*((m:ℝ)+1)+9959 = 30*(m:ℝ)+9989 by ring]
    ring

set_option maxRecDepth 10000 in
private theorem tail_block_point {p : ℕ} (hp : 10000 ≤ p) (hr : p%30 ∈ rankinTailResidues) :
    (1:ℝ)/((p:ℝ)-2)^2 ≤ tailBlockBound (p/30-333) := by
  let j := p/30-333
  let a : ℝ := 30*(j:ℝ)+9959
  let b : ℝ := 30*(j:ℝ)+9989
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hr₀ : 1 ≤ p%30 := by
    simp only [rankinTailResidues,Finset.mem_insert,Finset.mem_singleton] at hr
    omega
  have hP : 30*j+9991 ≤ p := by
    dsimp [j]
    omega
  have hBp : b ≤ (p:ℝ)-2 := by
    have h : (30:ℝ)*(j:ℝ)+9991 ≤ p := by exact_mod_cast hP
    dsimp [b]
    linarith only [h]
  have he : tailBlockBound j = (1:ℝ)/(a*b) := by
    change (1/a-1/b)/30 = _
    field_simp [ha.ne',hb.ne']
    dsimp [a,b]
    ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos ha hb)
  calc
    a*b ≤ b*b := mul_le_mul_of_nonneg_right hab hb.le
    _ ≤ _ := by rw [← pow_two]; exact pow_le_pow_left₀ hb.le hBp 2

theorem rankin_prime_tail_sum {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 10000 ≤ p)
    {W : ℕ} (hW : ∀ p ∈ S, p ≤ W) :
    (∑ p ∈ S, (1:ℝ)/((p:ℝ)-2)^2) ≤ 8/(30*9959) := by
  let f (p : ℕ) := (p/30-333,p%30)
  let T := Finset.range (W+1) ×ˢ rankinTailResidues
  have hsub : S.image f ⊆ T := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; have := hW p hp; omega),
      prime_tail_residue (hS p hp).1 (hS p hp).2⟩
  have hinj (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) (he : f p = f q) : p = q := by
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [f] at h₁ h₂
    have hp' := (hS p hp).2
    have hq' := (hS q hq).2
    omega
  calc
    _ ≤ ∑ p ∈ S, tailBlockBound (f p).1 := Finset.sum_le_sum fun p hp =>
      tail_block_point (hS p hp).2 (prime_tail_residue (hS p hp).1 (hS p hp).2)
    _ = ∑ t ∈ S.image f, tailBlockBound t.1 := by rw [Finset.sum_image hinj]
    _ ≤ ∑ t ∈ T, tailBlockBound t.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => tail_block_nonneg t.1)
    _ = 8*(∑ j ∈ Finset.range (W+1), tailBlockBound j) := by
      unfold T
      rw [Finset.sum_product,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hcard : rankinTailResidues.card = 8 := by decide +kernel
      change (∑ _y ∈ rankinTailResidues, tailBlockBound j) = 8 * tailBlockBound j
      rw [Finset.sum_const,hcard,nsmul_eq_mul]
      norm_num
    _ ≤ _ := by
      rw [tail_block_sum]
      have h : 0 ≤ (1:ℝ)/(30*((W+1:ℕ):ℝ)+9959) := by positivity
      linarith only [h]

private theorem rankin_euler_tail_weight {k p : ℕ} (hk : k = 1 ∨ k = 2) (hp : 5 ≤ p) :
    rankinEulerWeight k p/(p:ℝ) ≤ (2*(k:ℝ))*((1:ℝ)/((p:ℝ)-2)^2) := by
  have hP : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hP₂ : 0 < (p:ℝ)-2 := by linarith
  rcases hk with rfl | rfl
  · have he : rankinEulerWeight 1 p/(p:ℝ) = 2/((p:ℝ)*((p:ℝ)-2)) := by
      unfold rankinEulerWeight
      field_simp [hp₀.ne',hP₂.ne']
      ring
    rw [he,show (2:ℝ)*(↑(1:ℕ))*(1/((p:ℝ)-2)^2) = 2/((p:ℝ)-2)^2 by norm_num [div_eq_mul_inv]]
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hP₂) (by nlinarith)
  · have he : rankinEulerWeight 2 p/(p:ℝ) =
          (4*((p:ℝ)-1)/(p:ℝ))/((p:ℝ)-2)^2 := by
      unfold rankinEulerWeight
      field_simp [hp₀.ne',hP₂.ne']
      ring
    rw [he,show (2:ℝ)*(↑(2:ℕ))*(1/((p:ℝ)-2)^2) = 4/((p:ℝ)-2)^2 by norm_num [div_eq_mul_inv]]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hp₀).mpr (by linarith)) (sq_nonneg _)

/-- Explicit wheel majorant on the tails of both deletion products. -/
theorem rankin_euler_tail_product {k : ℕ} (hk : k = 1 ∨ k = 2) (W : ℕ) :
    (∏ p ∈ (rankinEulerPrimes W).filter (10000 ≤ ·),
        (1+rankinEulerWeight k p/(p:ℝ))) ≤ Real.exp (16*(k:ℝ)/(30*9959)) := by
  let S := (rankinEulerPrimes W).filter (10000 ≤ ·)
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 10000 ≤ p :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,(Finset.mem_filter.mp hp).2⟩
  have hp5 (p : ℕ) (hp : p ∈ S) : 5 ≤ p := (by decide : 5 ≤ 10000).trans (hS p hp).2
  have hW (p : ℕ) (hp : p ∈ S) : p ≤ W := (Finset.mem_Icc.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
  have hs := rankin_prime_tail_sum hS hW
  calc
    _ ≤ ∏ p ∈ S, Real.exp (rankinEulerWeight k p/(p:ℝ)) :=
      Finset.prod_le_prod (fun p hp => add_nonneg zero_le_one (div_nonneg
        (rankin_euler_weight_nonneg (hp5 p hp)) (by positivity)))
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (rankinEulerWeight k p/(p:ℝ)))
    _ = Real.exp (∑ p ∈ S, rankinEulerWeight k p/(p:ℝ)) := (Real.exp_sum ..).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := Finset.sum_le_sum (s:=S) fun p hp => rankin_euler_tail_weight hk (hp5 p hp)
      rw [← Finset.mul_sum] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(k:ℝ))).trans_eq (by ring))

end TwinJacobsthal.Pass183

import Pass95.FiniteBridge
import Pass95.CountAssembly

namespace Subcubic.Pass105
open Pass95

private theorem endpoint {x β : ℝ} (hx : 1 ≤ x) (hβ : 0 < β) :
    (18 : ℝ)^(1/β)-1 < x ↔ 18 < (x+1)^β := by
  rw [sub_lt_iff_lt_add]
  have h : ((18:ℝ)^(1/β))^β = 18 := by
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hβ.ne', Real.rpow_one]
  conv_rhs => lhs; rw [← h]
  exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by linarith) hβ).symm

/-- Transfer the sharp endpoint even when the rescaled base lies below its cutoff. -/
theorem sharp_transfer {x β : ℝ} (hx : 1 ≤ x) (hβ : 9/4 ≤ β)
    (base : cutoff < x^(β/(9/4)) → RoughWitness (9/4) (x^(β/(9/4)))) :
    RoughWitness β x ↔ (18:ℝ)^(1/β)-1 < x := by
  rw [endpoint hx (by linarith)]
  let y := x^(β/(9/4))
  have hy : 1 ≤ y := Real.one_le_rpow hx (by positivity)
  have he : y^(9/4:ℝ) = x^β := rescaled_power_eq (by linarith) (by norm_num)
  constructor
  · rintro ⟨a,ha,_,hc⟩
    have h1 : (1:ℝ) < a := (Real.one_le_rpow hx (by linarith : 0≤β)).trans_lt ha.1
    have hn : 2 ≤ a := by exact_mod_cast h1
    have h17 : 17 ≤ a := by
      by_contra! h
      exact (by decide : ∀ k : Fin 17, 2 ≤ k.val → ¬ Nat.Coprime k.val 30030) ⟨a,h⟩ hn hc
    linarith only [ha.2, (show (17:ℝ) ≤ a by exact_mod_cast h17)]
  · intro h
    by_cases ht : cutoff < y
    · obtain ⟨a,ha,hp,hc⟩ := base ht
      exact ⟨a,reverse_minkowski_inclusion hx (by norm_num) hβ ha,hp,hc⟩
    have hsmall : y ≤ 7/2 := by
      by_contra! hlarge
      apply ht
      apply (cutoff_lt_iff hy).mpr
      have hh : (18:ℝ) < (7/2+1:ℝ)^(9/4:ℝ) := by
        apply lt_fractional_power_of_power_lt (m:=9) (n:=4) <;> norm_num
      exact hh.trans_le (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
    have h17 : (7/2:ℝ)^(9/4:ℝ) < 17 := by
      apply fractional_power_lt_of_power_lt (m:=9) (n:=4) <;> norm_num
    refine ⟨17, ⟨?_,?_⟩,odd_prime_is_odd_squarefree_almost_prime (by decide) (by decide),by decide⟩
    · rw [← he]
      exact_mod_cast (Real.rpow_le_rpow (by linarith : 0≤y) hsmall (by norm_num : (0:ℝ)≤9/4)).trans_lt h17
    · push_cast
      linarith

theorem sharp_micro {x β : ℝ} (hx : 1≤x) (hβ : 9/4≤β) (hi : x^(β/(9/4)) ≤ 106) :
    RoughWitness β x ↔ (18:ℝ)^(1/β)-1 < x :=
  sharp_transfer hx hβ ((micro_rough_iff (Real.one_le_rpow hx (by positivity)) hi).mpr)

def roughSet (β x : ℝ) : Set ℕ :=
  {a | InPowerInterval β x a ∧ OddSquarefreeAlmostPrime 2 a ∧ Nat.Coprime a 30030}

theorem count_transfer {x β : ℝ} (hx : 1 ≤ x) (hβ : 9/4 ≤ β) :
    (witnessSet (x^(β/(9/4)))).ncard ≤ (roughSet β x).ncard := by
  apply Set.ncard_le_ncard
  · intro a ha
    exact ⟨reverse_minkowski_inclusion hx (by norm_num) hβ ha.1,ha.2⟩
  · apply (Finset.range (⌈(x+1)^β⌉₊+1)).finite_toSet.subset
    intro a ha
    have hu := ha.1.2
    have hh : (a:ℝ) ≤ ↑⌈(x+1)^β⌉₊ := by linarith only [hu,Nat.le_ceil ((x+1)^β)]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hh))

end Subcubic.Pass105

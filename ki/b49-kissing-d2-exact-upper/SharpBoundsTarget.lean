import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ki/b49-kissing-d2-exact-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the kissing number upper bound `τ_2 ≤ C`:
    every finite set of unit vectors in `ℝ^2` with pairwise inner products `≤ 1/2` has size `≤ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (M : ℕ) (v : Fin M → Fin 2 → ℝ),
    (∀ i : Fin M, (∑ k : Fin 2, (v i k) ^ 2) = 1) →
    (∀ i j : Fin M, i ≠ j → (∑ k : Fin 2, v i k * v j k) ≤ (1 : ℝ) / 2) →
    (M : ℝ) ≤ C

theorem target_bound : target_pred (6) := by
  intro M v hv hsep
  let z (i : Fin M) : ℂ := ⟨v i 0,v i 1⟩
  have hnorm i : ‖z i‖ = 1 := by
    have he := hv i
    rw [Fin.sum_univ_two] at he
    have hs := (z i).sq_norm
    change ‖z i‖^2 = v i 0 * v i 0 + v i 1 * v i 1 at hs
    nlinarith only [he,hs,norm_nonneg (z i)]
  have hnz i : z i ≠ 0 := by
    intro h
    have hh := hnorm i
    rw [h,norm_zero] at hh
    norm_num at hh
  let θ (i : Fin M) := if (z i).arg = Real.pi then -Real.pi else (z i).arg
  have hθ i : -Real.pi ≤ θ i ∧ θ i < Real.pi := by
    unfold θ
    split
    · exact ⟨le_rfl,by linarith only [Real.pi_pos]⟩
    · apply And.intro (Complex.neg_pi_lt_arg (z i)).le
      exact lt_of_le_of_ne (Complex.arg_le_pi _) (by assumption)
  have hcos i : Real.cos (θ i) = v i 0 := by
    have h := Complex.cos_arg (hnz i)
    rw [hnorm i,div_one] at h
    change Real.cos ((z i).arg) = v i 0 at h
    unfold θ
    split
    · rename_i he
      rw [he] at h
      simpa only [Real.cos_neg] using h
    · exact h
  have hsin i : Real.sin (θ i) = v i 1 := by
    have h := Complex.sin_arg (z i)
    rw [hnorm i,div_one] at h
    change Real.sin ((z i).arg) = v i 1 at h
    unfold θ
    split
    · rename_i he
      rw [he,Real.sin_pi] at h
      rwa [Real.sin_neg,Real.sin_pi,neg_zero]
    · exact h
  let y (i : Fin M) := (θ i+Real.pi)*3/Real.pi
  have hy0 i : 0 ≤ y i := div_nonneg (mul_nonneg (by linarith only [(hθ i).1]) (by norm_num)) Real.pi_pos.le
  have hy6 i : y i < (6 : ℝ) := (div_lt_iff₀ Real.pi_pos).2 (by linarith only [(hθ i).2])
  let rank (i : Fin M) : Fin 6 := ⟨Nat.floor (y i), (Nat.floor_lt (hy0 i)).2 (hy6 i)⟩
  have hinj : Function.Injective rank := by
    intro i j h
    by_contra hne
    have hf : Nat.floor (y i) = Nat.floor (y j) := congrArg Fin.val h
    have hlo₁ := Nat.floor_le (hy0 i)
    have hlo₂ := Nat.floor_le (hy0 j)
    have hhi₁ := Nat.lt_floor_add_one (y i)
    have hhi₂ := Nat.lt_floor_add_one (y j)
    rw [hf] at hlo₁ hhi₁
    have hb₁ : y i-y j < 1 := by linarith only [hhi₁,hlo₂]
    have hb₂ : y j-y i < 1 := by linarith only [hhi₂,hlo₁]
    have convY (a b : Fin M) : y a-y b = (θ a-θ b)*3/Real.pi := by unfold y; ring
    rw [convY] at hb₁ hb₂
    have hc₁ := (div_lt_iff₀ Real.pi_pos).1 hb₁
    have hc₂ := (div_lt_iff₀ Real.pi_pos).1 hb₂
    have hθ' : |θ i-θ j| < Real.pi/3 := abs_lt.mpr
      ⟨by linarith only [hc₂],by linarith only [hc₁]⟩
    have hstrict := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (θ i-θ j))
      (by linarith only [Real.pi_pos]) hθ'
    rw [Real.cos_pi_div_three,Real.cos_abs,Real.cos_sub,hcos,hcos,hsin,hsin] at hstrict
    have hle := hsep i j hne
    rw [Fin.sum_univ_two] at hle
    exact (not_lt_of_ge hle) hstrict
  have hcard := Fintype.card_le_of_injective rank hinj
  simpa only [Fintype.card_fin] using (show (M : ℝ) ≤ 6 by exact_mod_cast (show M ≤ 6 by simpa only [Fintype.card_fin] using hcard))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

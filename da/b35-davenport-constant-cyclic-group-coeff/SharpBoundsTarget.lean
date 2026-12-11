module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/da/b35-davenport-constant-cyclic-group-coeff/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Davenport Zero-Sum Constant Multiplier D(ℤ/nℤ) / n = C Over All Cyclic Groups n ≥ 2 (`For all n >= 2, min {m : every m-sequence in ZMod n has a nonempty 0-sum} = C * n  (exact C = 1)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (∀ (n : ℕ) (f : Fin n → ZMod n), 2 ≤ n → (n : ℝ) ≤ C * (n : ℝ) → ∃ S : Finset (Fin n), S.Nonempty ∧ S.sum f = 0) ∧ ∀ n : ℕ, 2 ≤ n → ∃ g : Fin (n - 1) → ZMod n, (∀ S : Finset (Fin (n - 1)), S.Nonempty → S.sum g ≠ 0) ∧ C ≤ 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_, ?_⟩
  · intro n f hn _
    let a : Fin n ⊕ Fin (n-1) → ZMod n := Sum.elim f (fun _ => 0)
    have hc : 2 * n - 1 ≤ (Finset.univ : Finset (Fin n ⊕ Fin (n-1))).card := by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
      omega
    obtain ⟨S,_,hS,hs⟩ := ZMod.erdos_ginzburg_ziv a hc
    have h := S.card_toLeft_add_card_toRight
    have hR := Finset.card_le_univ S.toRight
    rw [Fintype.card_fin] at hR
    refine ⟨S.toLeft,Finset.card_pos.mp (by omega),?_⟩
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight] at hs
    simpa only [a,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero, add_zero] using hs
  · intro n hn
    refine ⟨fun _ => 1, ?_,by norm_num⟩
    intro S hS hz
    have hc := Finset.card_le_univ S
    rw [Fintype.card_fin] at hc
    have hp := Finset.card_pos.mpr hS
    have hf : n ∣ S.card := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one,
        CharP.cast_eq_zero_iff (ZMod n) n] using hz
    have hL := Nat.le_of_dvd hp hf
    omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

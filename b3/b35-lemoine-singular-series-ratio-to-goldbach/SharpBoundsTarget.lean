/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b35-lemoine-singular-series-ratio-to-goldbach/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Exact Prime-Factor Ratio of Lemoine's Singular Series to Binary Goldbach's Singular Series for Odd Prime Divisors p | N. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 3 ≤ p →
    (((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun ab => ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ ab.1 + 2 * ab.2 = 0)).card : ℝ) = C * ((p : ℝ) - 1)

theorem target_bound : target_pred 1 := by
  intro p _ hp hp₃
  let _ : Fact p.Prime := ⟨hp⟩
  let f : ZMod p ↪ ZMod p × ZMod p :=
    ⟨fun b => (-(2*b), b), fun _ _ he => congrArg Prod.snd he⟩
  have hTwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have h := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hset :
      (Finset.univ.filter (fun ab : ZMod p × ZMod p => ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ ab.1 + 2*ab.2 = 0)) =
        (Finset.univ.erase (0 : ZMod p)).map f := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨_, _, hb, hab⟩ := Finset.mem_filter.mp h
      refine Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, ?_⟩
      have he : a = -(2*b) := eq_neg_of_add_eq_zero_left hab
      rw [he]
      rfl
    · intro h
      obtain ⟨b', hb, he⟩ := Finset.mem_map.mp h
      have hne := (Finset.mem_erase.mp hb).1
      change (-(2*b'), b') = (a,b) at he
      cases he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr (mul_ne_zero hTwo hne), hne, neg_add_cancel _⟩
  rw [hset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, one_mul]
  exact Nat.cast_sub (by omega)

#print axioms target_bound

end SharpBounds

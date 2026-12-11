/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b75-dedekind-m4/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Fourth Dedekind number `M(4) = 168 = 166 + 2 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let mono4 := (Finset.univ : Finset ((Fin 4 → Bool) → Bool)).filter
    (fun f => ∀ x y : Fin 4 → Bool, (∀ i : Fin 4, x i ≤ y i) → f x ≤ f y)
  C ≤ (mono4.card : ℝ)

private def masks : List ℕ := [0, 32768, 32896, 34816, 34944, 34952, 40960, 41088, 41120, 43008, 43136, 43144, 43168, 43176, 43520, 43648, 43656, 43680, 43688, 43690, 49152, 49280, 49344, 51200, 51328, 51336, 51392, 51400, 52224, 52352, 52360, 52416, 52424, 52428, 57344, 57472, 57504, 57536, 57568, 59392, 59520, 59528, 59552, 59560, 59584, 59592, 59616, 59624, 59904, 60032, 60040, 60064, 60072, 60074, 60096, 60104, 60128, 60136, 60138, 60416, 60544, 60552, 60576, 60584, 60608, 60616, 60620, 60640, 60648, 60652, 60928, 61056, 61064, 61088, 61096, 61098, 61120, 61128, 61132, 61152, 61160, 61162, 61164, 61166, 61440, 61568, 61600, 61632, 61664, 61680, 63488, 63616, 63624, 63648, 63656, 63680, 63688, 63712, 63720, 63728, 63736, 64000, 64128, 64136, 64160, 64168, 64170, 64192, 64200, 64224, 64232, 64234, 64240, 64248, 64250, 64512, 64640, 64648, 64672, 64680, 64704, 64712, 64716, 64736, 64744, 64748, 64752, 64760, 64764, 65024, 65152, 65160, 65184, 65192, 65194, 65216, 65224, 65228, 65248, 65256, 65258, 65260, 65262, 65264, 65272, 65274, 65276, 65278, 65280, 65408, 65416, 65440, 65448, 65450, 65472, 65480, 65484, 65504, 65512, 65514, 65516, 65518, 65520, 65528, 65530, 65532, 65534, 65535]

private def decode (i : Fin 16) (j : Fin 4) : Bool := i.val.testBit j.val

private def encode (x : Fin 4 → Bool) : Fin 16 :=
  ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
    (if x 2 then 4 else 0) + (if x 3 then 8 else 0), by
    split <;> split <;> split <;> split <;> decide⟩

private theorem decode_encode : ∀ x, decode (encode x) = x := by decide +kernel

private theorem encode_decode : ∀ i, encode (decode i) = i := by decide +kernel

private def boolFn (mask : ℕ) (x : Fin 4 → Bool) : Bool :=
  mask.testBit (encode x).val

private theorem mask_bounds :
    masks.all (fun mask => decide (mask < 2 ^ 16)) = true := by decide +kernel

private def monotoneCheck (mask : ℕ) : Bool :=
  (List.finRange 16).all fun i =>
    (List.finRange 16).all fun j =>
      decide ((∀ k : Fin 4, decode i k ≤ decode j k) → mask.testBit i.val ≤ mask.testBit j.val)

set_option maxHeartbeats 1600000 in
private theorem mask_monotonicity : masks.all monotoneCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 168 := by
  let ids := masks.toFinset
  let good := (Finset.univ : Finset ((Fin 4 → Bool) → Bool)).filter
    (fun f => ∀ x y : Fin 4 → Bool, (∀ i : Fin 4, x i ≤ y i) → f x ≤ f y)
  have hcard : ids.card = 168 := by
    change masks.toFinset.card = 168
    decide +kernel
  have hinj : Set.InjOn boolFn (↑ids : Set ℕ) := by
    intro a ha b hb h
    have aBound : a < 2 ^ 16 := of_decide_eq_true
      (List.all_eq_true.mp mask_bounds a (List.mem_toFinset.mp ha))
    have bBound : b < 2 ^ 16 := of_decide_eq_true
      (List.all_eq_true.mp mask_bounds b (List.mem_toFinset.mp hb))
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 16
    · let j : Fin 16 := ⟨i, hi⟩
      have he := congrFun h (decode j)
      unfold boolFn at he
      rw [encode_decode] at he
      exact he
    · have hp : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (aBound.trans_le hp), Nat.testBit_lt_two_pow (bBound.trans_le hp)]
  have hs : ids.image boolFn ⊆ good := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro x y hxy
    have checked := List.all_eq_true.mp mask_monotonicity a (List.mem_toFinset.mp ha)
    have h1 := List.all_eq_true.mp checked (encode x) (by simp)
    have h2 := List.all_eq_true.mp h1 (encode y) (by simp)
    have hmono : (∀ k : Fin 4, decode (encode x) k ≤ decode (encode y) k) →
        a.testBit (encode x).val ≤ a.testBit (encode y).val := of_decide_eq_true h2
    exact hmono (by simpa only [decode_encode] using hxy)
  have hle := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hinj, hcard] at hle
  change (168 : ℝ) ≤ (good.card : ℝ)
  exact_mod_cast hle

#print axioms target_bound

end SharpBounds

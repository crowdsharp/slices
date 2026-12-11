/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-abc-to-diophantine-finiteness/ -/

import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Classic 5-line abc → Fermat exponent bound: if z^n ≤ rad(x^n y^n z^n)^2 ≤ (x y z)^2 < z^6, then n < 6. -/
def bridge_abc_fermat_spec : Prop :=
  ∀ (x y z n : ℕ), 1 ≤ x → x < z → 1 ≤ y → y < z → 2 ≤ z →
    z ^ n ≤ (x * y * z) ^ 2 → n < 6

theorem target_lemma : bridge_abc_fermat_spec := by
  intro x y z n hx hxz hy hyz hz h
  by_contra! hn
  have hxy : x * y < z * z := calc
    x * y < z * y := Nat.mul_lt_mul_of_pos_right hxz (by omega)
    _ ≤ z * z := Nat.mul_le_mul_left z hyz.le
  have hxyz : x * y * z < z ^ 3 := by
    rw [show z ^ 3 = z * z * z by ring]
    exact Nat.mul_lt_mul_of_pos_right hxy (by omega)
  have hlt : (x * y * z) ^ 2 < z ^ 6 := calc
    _ < (z ^ 3) ^ 2 := Nat.pow_lt_pow_left hxyz (by decide)
    _ = _ := by rw [← pow_mul]
  exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_right (by omega : 0 < z) hn) h)) hlt

#print axioms target_lemma

end CrowdSharp.Lemmas

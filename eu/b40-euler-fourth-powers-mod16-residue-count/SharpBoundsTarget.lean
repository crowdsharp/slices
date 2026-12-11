/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under eu/b40-euler-fourth-powers-mod16-residue-count/ (exclude .lake/) -/

import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

private theorem quartic_mod16 (n : ℕ) : n ^ 4 % 16 ≤ 1 := by
  rw [Nat.pow_mod]
  have hn := Nat.mod_lt n (by decide : 0 < 16)
  generalize (n % 16) = r at hn ⊢
  interval_cases r <;> decide

private theorem sum_quartic_mod16_le {s : ℕ} (f : Fin s → ℕ) :
    ((∑ i, f i ^ 4) % 16) ≤ s := by
  have he : (∑ i, f i ^ 4) ≡ (∑ i, f i ^ 4 % 16) [MOD 16] :=
    Nat.ModEq.sum fun i _ => (Nat.mod_modEq (f i ^ 4) 16).symm
  unfold Nat.ModEq at he
  rw [he]
  exact (Nat.mod_le _ _).trans (by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun i : Fin s => f i ^ 4 % 16) (g := fun _ => 1) (fun i _ => quartic_mod16 (f i))))

private def quarticImage : Finset ℕ :=
  (Finset.Icc 0 15 ×ˢ (Finset.Icc 0 15 ×ˢ Finset.Icc 0 15)).image
    (fun t => (t.1 ^ 4 + t.2.1 ^ 4 + t.2.2 ^ 4) % 16)

private theorem quarticImageCount : quarticImage.card = 4 := by
  have heq : quarticImage = {0, 1, 2, 3} := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨⟨a,b,c⟩, _, rfl⟩ := Finset.mem_image.mp h
      have hm := ((Nat.mod_modEq (a^4) 16).symm.add
        (Nat.mod_modEq (b^4) 16).symm).add (Nat.mod_modEq (c^4) 16).symm
      unfold Nat.ModEq at hm
      change (a^4 + b^4 + c^4) % 16 = (a^4 % 16 + b^4 % 16 + c^4 % 16) % 16 at hm
      rw [hm]
      have hsum : a^4 % 16 + b^4 % 16 + c^4 % 16 ≤ 3 := by
        have ha := quartic_mod16 a
        have hb := quartic_mod16 b
        have hc := quartic_mod16 c
        omega
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact Finset.mem_image.mpr ⟨(0,0,0), by decide, by decide⟩
      · exact Finset.mem_image.mpr ⟨(1,0,0), by decide, by decide⟩
      · exact Finset.mem_image.mpr ⟨(1,1,0), by decide, by decide⟩
      · exact Finset.mem_image.mpr ⟨(1,1,1), by decide, by decide⟩
  rw [heq]
  decide


namespace SharpBounds

/-- Count of Achievable Modulo-16 Residues #{(a⁴ + b⁴ + c⁴) mod 16} ≤ C (`|{(a^4 + b^4 + c^4) mod 16 : 0 <= a, b, c < 16}| <= C  (8 -> sharp 4 = {0, 1, 2, 3})`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 0 15 ×ˢ (Finset.Icc 0 15 ×ˢ Finset.Icc 0 15)).image (fun t => (t.1 ^ 4 + t.2.1 ^ 4 + t.2.2 ^ 4) % 16)).card : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (4) := by
  change (quarticImage.card : ℝ) ≤ 4
  rw [quarticImageCount]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

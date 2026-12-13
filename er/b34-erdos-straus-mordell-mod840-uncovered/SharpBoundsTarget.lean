import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b34-erdos-straus-mordell-mod840-uncovered/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Number of Open Prime Residue Classes Modulo 840 Left Uncovered by Mordell's Parametric Identities (`#{1 <= r < 840 : gcd(r, 840) = 1 and r % 4 = 1 and r % 3 = 1 and r % 5 in {1,4} and r % 7 in {1,2,4} and IsSquare r_mod} = 6`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.range 840).filter (fun r => Nat.Coprime r 840 ∧ ∃ s ∈ Finset.range 840, (s ^ 2) % 840 = r)).card : ℝ) = C

private def survivorResidues : Finset ℕ := {1, 121, 169, 289, 361, 529}

private def checkResidueChunk (q : ℕ) : Prop :=
  ∀ r : Fin 30,
    Nat.Coprime (((q * 30 + r.val) ^ 2) % 840) 840 →
      ((q * 30 + r.val) ^ 2) % 840 ∈ survivorResidues

private theorem check_all_chunks (q : ℕ) (hq : q < 28) : checkResidueChunk q := by
  interval_cases q <;> unfold checkResidueChunk survivorResidues <;> decide

private theorem residue_from_root (s : ℕ) (hs : s < 840)
    (hcop : Nat.Coprime ((s ^ 2) % 840) 840) : (s ^ 2) % 840 ∈ survivorResidues := by
  have hq : s / 30 < 28 := by omega
  let r : Fin 30 := ⟨s % 30, Nat.mod_lt s (by decide)⟩
  have heq : s / 30 * 30 + r.val = s := by dsimp only [r]; omega
  have hchunk := check_all_chunks (s / 30) hq r
  rw [heq] at hchunk
  exact hchunk hcop

private theorem exact_residues :
    (Finset.range 840).filter (fun r =>
      Nat.Coprime r 840 ∧ ∃ s ∈ Finset.range 840, (s ^ 2) % 840 = r) = survivorResidues := by
  ext r
  constructor
  · intro hr
    obtain ⟨_, hc, s, hs, hsq⟩ := Finset.mem_filter.mp hr
    subst r
    exact residue_from_root s (Finset.mem_range.mp hs) hc
  · intro hr
    simp only [survivorResidues, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by decide, 1, Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by decide, 11, Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by decide, 13, Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by decide, 17, Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by decide, 19, Finset.mem_range.mpr (by norm_num), by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by decide, 23, Finset.mem_range.mpr (by norm_num), by norm_num⟩

theorem target_bound : target_pred (6) := by
  unfold target_pred
  rw [exact_residues]
  have h : survivorResidues.card = 6 := by decide
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

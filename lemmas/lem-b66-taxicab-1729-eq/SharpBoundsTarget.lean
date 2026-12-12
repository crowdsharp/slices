import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b66_taxicab_1729_eq_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b66_taxicab_1729_eq_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b66-taxicab-1729-eq`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b66-taxicab-1729-eq/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Ramanujan Taxicab Identity: 1³ + 12³ = 9³ + 10³ = 1729 -/
noncomputable def lem_b66_taxicab_1729_eq_spec : Prop :=
  (∃ a b c d : ℕ, a < c ∧ c ≤ d ∧ d < b ∧ a ^ 3 + b ^ 3 = 1729 ∧ c ^ 3 + d ^ 3 = 1729) ∧ (∀ m : ℕ, m < 1729 → ¬ ∃ a b c d : ℕ, 1 ≤ a ∧ a < c ∧ c ≤ d ∧ d < b ∧ a ^ 3 + b ^ 3 = m ∧ c ^ 3 + d ^ 3 = m)

private def cubeSum (p : ℕ × ℕ) : ℕ := p.1 ^ 3 + p.2 ^ 3

private def cubePairs : List (ℕ × ℕ) :=
  (List.range 11).flatMap fun b => (List.range (b + 1)).map fun a => (a + 1, b + 1)

private theorem cubePairs_distinct : (cubePairs.map cubeSum).Nodup := by decide

private theorem mem_cubePairs {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 11) :
    (a, b) ∈ cubePairs := by
  unfold cubePairs
  apply List.mem_flatMap.mpr
  refine ⟨b - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  exact ⟨a - 1, List.mem_range.mpr (by omega),
    Prod.ext (Nat.sub_add_cancel ha) (Nat.sub_add_cancel (Nat.le_trans ha hab))⟩

theorem target_lemma : lem_b66_taxicab_1729_eq_spec := by
  constructor
  · exact ⟨1, 12, 9, 10, by decide, by decide, by decide, rfl, rfl⟩
  · rintro m hm ⟨a, b, c, d, ha, hac, hcd, hdb, hab, hcdsum⟩
    have hb : b ≤ 11 := by
      by_contra! hh
      have hp := Nat.pow_le_pow_left (show 12 ≤ b by omega) 3
      have ha3 := Nat.pow_le_pow_left ha 3
      change 1728 ≤ b ^ 3 at hp
      change 1 ≤ a ^ 3 at ha3
      omega
    have hbelow : (a, b) = (c, d) := List.inj_on_of_nodup_map cubePairs_distinct
      (mem_cubePairs ha (by omega) hb)
      (mem_cubePairs (by omega) hcd (by omega))
      (hab.trans hcdsum.symm)
    have := congrArg Prod.fst hbelow
    omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

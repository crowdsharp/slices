module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ad/b33-admissible-4tuple-minimal-diameter/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal diameter `max(S) = C` (`C = 8` exact: `{0, 2, 6, 8}` or `{0, 2, 4, 8}`? `{0, 2, 6, 8}`!) of an admissible prime 4-tuple containing `0`. -/
def target_pred (C : ℝ) : Prop :=
  (∀ S : Finset ℕ, S.card = 4 → 0 ∈ S →
    (∀ p : ℕ, p.Prime → (S.image (fun h => h % p)).card < p) →
    C ≤ ((S.sup id : ℕ) : ℝ)) ∧
  ∃ S : Finset ℕ, S.card = 4 ∧ 0 ∈ S ∧
    (∀ p : ℕ, p.Prime → (S.image (fun h => h % p)).card < p) ∧
    ∀ h ∈ S, (h : ℝ) ≤ C

theorem target_bound : target_pred (8) := by
  unfold target_pred
  constructor
  · intro S hcard h0 hp
    by_contra hn
    have hsmall : S.sup id < 8 := by exact_mod_cast (lt_of_not_ge hn)
    let U : Finset ℕ := {0,2,4,6}
    have all_even (z : ℕ) (hz : z ∈ S) : z % 2 = 0 := by
      by_contra hodd
      have hz1 : z % 2 = 1 := by omega
      have a : 0 ∈ S.image (fun h => h % 2) := Finset.mem_image.mpr ⟨0,h0,rfl⟩
      have b : 1 ∈ S.image (fun h => h % 2) := Finset.mem_image.mpr ⟨z,hz,hz1⟩
      have hs : ({0,1} : Finset ℕ) ⊆ S.image (fun h => h % 2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hh := Finset.card_le_card hs
      have hSize : ({0,1} : Finset ℕ).card = 2 := by decide
      rw [hSize] at hh
      exact (not_lt_of_ge hh) (hp 2 (by norm_num))
    have hsub : S ⊆ U := by
      intro z hz
      have hZ : z ≤ S.sup id := Finset.le_sup (f := id) (b := z) hz
      have hE := all_even z hz
      have hu : z < 8 := lt_of_le_of_lt hZ hsmall
      interval_cases z <;> first | decide | omega
    have eq : S = U := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
    have hf := hp 3 (by norm_num)
    rw [eq] at hf
    exact (by decide : ¬ (U.image (fun z => z % 3)).card < 3) hf
  ·
    let H : Finset ℕ := {0, 2, 6, 8}
    have hc : H.card = 4 := by decide
    refine ⟨H,hc,by decide,?_,?_⟩
    ·
      intro p hp
      by_cases hbig : 4 < p
      · exact lt_of_le_of_lt Finset.card_image_le (by change H.card < p; simpa only [hc] using hbig)
      · have hmin := hp.two_le
        interval_cases p <;> first | decide | norm_num at hp
    ·
      intro h hh
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

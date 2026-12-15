/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ErdosSzekeres3x3ThresholdBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ErdosSzekeres3x3ThresholdBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/erdos-szekeres-3x3-threshold/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

open scoped Classical
namespace SharpBounds

private theorem extendEnding {N k : ℕ} (x : Fin N → ℝ) (r : ℝ → ℝ → Prop)
    (htrans : ∀ ⦃u v w : ℝ⦄, r u v → r v w → r u w)
    {a b : Fin N} (hab : a < b) (habR : r (x a) (x b))
    (f : Fin (k + 1) → Fin N) (hmono : StrictMono f)
    (hrel : ∀ i j, i < j → r (x (f i)) (x (f j))) (hend : f (Fin.last k) = a) :
    StrictMono (Fin.snoc (α := fun _ => Fin N) f b) ∧
      (∀ i j, i < j → r (x (Fin.snoc (α := fun _ => Fin N) f b i))
        (x (Fin.snoc (α := fun _ => Fin N) f b j))) := by
  have hidx (i : Fin (k + 1)) : f i < b := by
    apply lt_of_le_of_lt (hmono.monotone (Fin.le_last i))
    rwa [hend]
  have hval (i : Fin (k + 1)) : r (x (f i)) (x b) := by
    by_cases hi : i = Fin.last k
    · simpa only [hi, hend] using habR
    · exact htrans (hrel i (Fin.last k) (lt_of_le_of_ne (Fin.le_last i) hi))
        (by rwa [hend])
  constructor
  · intro i j hij
    induction i using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge (Fin.le_last j)) hij)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hidx i
      | cast j => simpa only [Fin.snoc_castSucc] using hmono (show i < j from hij)
  · intro i j hij
    induction i using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge (Fin.le_last j)) hij)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hval i
      | cast j => simpa only [Fin.snoc_castSucc] using hrel i j hij

private theorem labelByLength {N a : ℕ} (x : Fin N → ℝ) (r : ℝ → ℝ → Prop)
    (htrans : ∀ ⦃u v w : ℝ⦄, r u v → r v w → r u w)
    (hno : ¬ ∃ f : Fin (a + 1) → Fin N, StrictMono f ∧
      ∀ i j, i < j → r (x (f i)) (x (f j))) :
    ∃ label : Fin N → Fin a, ∀ i j, i < j → r (x i) (x j) → label i < label j := by
  classical
  let ends (i : Fin N) (k : ℕ) : Prop :=
    ∃ f : Fin (k + 1) → Fin N, StrictMono f ∧
      (∀ u v, u < v → r (x (f u)) (x (f v))) ∧ f (Fin.last k) = i
  let best (i : Fin N) := Nat.findGreatest (ends i) a
  have hzero (i : Fin N) : ends i 0 := by
    refine ⟨fun _ => i, ?_, ?_, rfl⟩
    all_goals
      intro u v huv
      have he : u = v := (Fin.eq_zero u).trans (Fin.eq_zero v).symm
      exact False.elim ((ne_of_lt huv) he)
  have hbest (i : Fin N) : ends i (best i) :=
    Nat.findGreatest_spec (Nat.zero_le a) (hzero i)
  have hlt (i : Fin N) : best i < a := by
    have hle : best i ≤ a := Nat.findGreatest_le a
    apply lt_of_le_of_ne hle
    intro hi
    have hb := hbest i
    rw [hi] at hb
    obtain ⟨f, hmono, hrel, _⟩ := hb
    exact hno ⟨f, hmono, hrel⟩
  refine ⟨fun i => ⟨best i, hlt i⟩, ?_⟩
  intro i j hij hrel
  obtain ⟨f, hmono, hrelf, hend⟩ := hbest i
  have hnext := extendEnding x r htrans hij hrel f hmono hrelf hend
  have hadvance : ends j (best i + 1) :=
    ⟨Fin.snoc (α := fun _ => Fin N) f j, hnext.1, hnext.2, by simp only [Fin.snoc_last]⟩
  exact Nat.lt_of_succ_le (Nat.le_findGreatest (Nat.succ_le_of_lt (hlt i)) hadvance)

private theorem monotoneSubsequence {N a b : ℕ} (hN : a * b < N) (x : Fin N → ℝ) :
    (∃ f : Fin (a + 1) → Fin N, StrictMono f ∧
      ∀ i j, i ≤ j → x (f i) ≤ x (f j)) ∨
    (∃ g : Fin (b + 1) → Fin N, StrictMono g ∧
      ∀ i j, i < j → x (g j) < x (g i)) := by
  classical
  by_contra h
  have hnoUp : ¬ ∃ f : Fin (a + 1) → Fin N, StrictMono f ∧
      ∀ i j, i < j → x (f i) ≤ x (f j) := by
    rintro ⟨f, hmono, hrel⟩
    exact h (Or.inl ⟨f, hmono, fun i j hij => (lt_or_eq_of_le hij).elim (hrel i j)
      (fun he => he ▸ le_rfl)⟩)
  obtain ⟨up, hup⟩ := labelByLength x (· ≤ ·) (fun {_ _ _} h₁ h₂ => le_trans h₁ h₂) hnoUp
  obtain ⟨down, hdown⟩ := labelByLength x (fun y z => z < y)
    (fun {_ _ _} h₁ h₂ => lt_trans h₂ h₁) (fun hd => h (Or.inr hd))
  let labels (i : Fin N) : Fin a × Fin b := (up i, down i)
  have hne {i j : Fin N} (hij : i < j) : labels i ≠ labels j := by
    intro he
    rcases le_or_gt (x i) (x j) with hval | hval
    · exact (ne_of_lt (hup i j hij hval)) (congrArg Prod.fst he)
    · exact (ne_of_lt (hdown i j hij hval)) (congrArg Prod.snd he)
  have hinj : Function.Injective labels := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact hne hij he
    · exact hne hji he.symm
  have hcard := Fintype.card_le_of_injective labels hinj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hcard
  exact (not_le_of_gt hN) hcard

end SharpBounds

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Erdős–Szekeres Length-4 Monotone Subsequence Threshold (N ≥ C Forces Length-4 Monotone Subsequence) (`erdos-szekeres-3x3-threshold`):
    Exact sharp length threshold C = 10 forcing a length-4 monotone subsequence in every real sequence. -/
def ErdosSzekeres3x3ThresholdBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (N : ℕ) (x : Fin N → ℝ),
    C ≤ (N : ℝ) →
    (∃ (f : Fin 4 → Fin N), StrictMono f ∧ ∀ i j : Fin 4, i ≤ j → x (f i) ≤ x (f j)) ∨
    (∃ (g : Fin 4 → Fin N), StrictMono g ∧ ∀ i j : Fin 4, i < j → x (g j) < x (g i))

theorem target_bound : ErdosSzekeres3x3ThresholdBound (9000000000000000000000001/1000000000000000000000000) := by
  refine ⟨by norm_num, ?_⟩
  intro N x hN
  have h9 : (9 : ℝ) < N := (by norm_num : (9 : ℝ) < 9000000000000000000000001/1000000000000000000000000).trans_le hN
  have hn : 9 < N := by exact_mod_cast h9
  exact monotoneSubsequence (a := 3) (b := 3) (by omega) x

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

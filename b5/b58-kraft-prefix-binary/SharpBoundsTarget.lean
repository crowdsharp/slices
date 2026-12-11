import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open scoped List

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kr/b58-kraft-prefix-binary/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Kraft's Inequality on Prefix-Free Binary Codes:
    for any prefix-free finite set `S` of bitstrings (`List Bool`), `∑_{w ∈ S} 2^(-|w|) ≤ C` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (List Bool),
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ u <+: v) →
    (∑ w ∈ S, (1 : ℝ) / (2 : ℝ) ^ w.length) ≤ C

private noncomputable def weight (w : List Bool) : ℝ := 1 / (2 : ℝ)^w.length

private def tailsOf (S : Finset (List Bool)) (b : Bool) : Finset (List Bool) :=
  (S.filter (fun w => w.head? = some b)).image List.tail

private theorem mem_tailsOf {S : Finset (List Bool)} {b : Bool} {w : List Bool} :
    w ∈ tailsOf S b ↔ b :: w ∈ S := by
  unfold tailsOf
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hv, hh⟩ := Finset.mem_filter.mp hv
    cases v with
    | nil => simp at hh
    | cons a v =>
      have he : a = b := Option.some.inj hh
      subst a
      exact hv
  · intro hw
    exact Finset.mem_image.mpr ⟨b::w,Finset.mem_filter.mpr ⟨hw,rfl⟩,rfl⟩

private def consEmbed (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

private theorem prefix_free_tails {S : Finset (List Bool)} (b : Bool)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ u <+: v) :
    ∀ u ∈ tailsOf S b, ∀ v ∈ tailsOf S b, u ≠ v → ¬ u <+: v := by
  intro u hu v hv hne hp
  exact h _ (mem_tailsOf.mp hu) _ (mem_tailsOf.mp hv)
    (fun he => hne (List.cons.inj he).2) (List.cons_prefix_cons.mpr ⟨rfl,hp⟩)

private theorem weight_sum_cons (T : Finset (List Bool)) (b : Bool) :
    (∑ w ∈ T.map (consEmbed b), weight w) = (∑ w ∈ T, weight w) / 2 := by
  rw [Finset.sum_map,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  change 1/(2:ℝ)^(w.length+1) = (1/(2:ℝ)^w.length)*2⁻¹
  rw [pow_succ,← div_div,div_eq_mul_inv (1/(2:ℝ)^w.length) 2]

private theorem kraft_by_depth (n : ℕ) (S : Finset (List Bool))
    (hn : ∀ w ∈ S, w.length ≤ n)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ u <+: v) :
    (∑ w ∈ S, weight w) ≤ 1 := by
  induction n generalizing S with
  | zero =>
    have hS : S ⊆ {[]} := by
      intro w hw
      apply Finset.mem_singleton.mpr
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hn w hw))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun w _ _ => by unfold weight; positivity)).trans
      (by simp only [Finset.sum_singleton,weight,List.length_nil,pow_zero,div_one,le_refl])
  | succ n ih =>
    by_cases he : [] ∈ S
    · have hh : S = {[]} := by
        ext w
        constructor
        · intro hw
          apply Finset.mem_singleton.mpr
          by_contra hne
          exact h [] he w hw (fun heq => hne heq.symm) List.nil_prefix
        · intro hw
          rw [Finset.mem_singleton.mp hw]
          exact he
      simp only [hh,Finset.sum_singleton,weight,List.length_nil,pow_zero,div_one,le_refl]
    · have hsplit : S = (tailsOf S false).map (consEmbed false) ∪ (tailsOf S true).map (consEmbed true) := by
        ext w
        constructor
        · intro hw
          cases w with
          | nil => exact (he hw).elim
          | cons b w =>
            apply Finset.mem_union.mpr
            cases b
            · exact Or.inl (Finset.mem_map.mpr ⟨w,mem_tailsOf.mpr hw,rfl⟩)
            · exact Or.inr (Finset.mem_map.mpr ⟨w,mem_tailsOf.mpr hw,rfl⟩)
        · intro hw
          rcases Finset.mem_union.mp hw with hw|hw <;>
            obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw <;> exact mem_tailsOf.mp hv
      have hdis : Disjoint ((tailsOf S false).map (consEmbed false)) ((tailsOf S true).map (consEmbed true)) := by
        rw [Finset.disjoint_left]
        intro w h0 h1
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h0
        obtain ⟨w',hw',heq⟩ := Finset.mem_map.mp h1
        change true::w' = false::v at heq
        cases heq
      have hchild (b : Bool) : (∑ w ∈ tailsOf S b, weight w) ≤ 1 := by
        apply ih
        · intro w hw
          have hl := hn (b::w) (mem_tailsOf.mp hw)
          rw [List.length_cons] at hl
          omega
        · exact prefix_free_tails b h
      rw [hsplit,Finset.sum_union hdis,weight_sum_cons,weight_sum_cons]
      linarith only [hchild false,hchild true]

theorem target_bound : target_pred (1) := by
  intro S h
  apply kraft_by_depth (∑ w ∈ S, w.length) S _ h
  intro w hw
  exact Finset.single_le_sum (fun u _ => Nat.zero_le u.length) hw

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

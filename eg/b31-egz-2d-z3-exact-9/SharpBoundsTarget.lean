module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eg/b31-egz-2d-z3-exact-9/ (exclude .lake/) -/


namespace SharpBounds

/-- Upper bound `C` on `s(ℤ₃²)`: any sequence of `L ≤ C` elements in `ZMod 3 × ZMod 3` contains a 3-element zero-sum (`C = 9` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ L : ℕ, 3 ≤ L ∧ (L : ℝ) ≤ C ∧
    ∀ v : Fin L → ZMod 3 × ZMod 3,
      ∃ S : Finset (Fin L), S.card = 3 ∧ (∑ i ∈ S, v i) = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (9) := by
  unfold target_pred
  refine ⟨9,by decide,by norm_num,?_⟩
  intro v
  let A := ZMod 3 × ZMod 3
  have triple : ∀ T : Finset A, 5 ≤ T.card →
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b+c=0 := by decide
  have char3 : ∀ a : A, (3:ℕ) • a = 0 := by decide
  let W (a : A) := (Finset.univ : Finset (Fin 9)).filter (fun i => v i = a)
  by_cases h : ∃ a, 3 ≤ (W a).card
  · obtain ⟨a,ha⟩ := h
    obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq ha
    refine ⟨S,hc,?_⟩
    have hEq (i) (hi : i ∈ S) : v i = a := (Finset.mem_filter.mp (hS hi)).2
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, hc]
    exact char3 a
  · let T := (Finset.univ : Finset (Fin 9)).image v
    have hcount : 9 = ∑ a ∈ T, (W a).card := by
      simpa only [Finset.card_univ,Fintype.card_fin,T,W] using
        Finset.card_eq_sum_card_image v (Finset.univ : Finset (Fin 9))
    have hW (a : A) : (W a).card ≤ 2 := by
      have hh : ¬ 3 ≤ (W a).card := fun he => h ⟨a,he⟩
      omega
    have hs := Finset.sum_le_sum (s := T) (fun a _ => hW a)
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hV : 9 ≤ T.card * 2 := hcount.trans_le hs
    have hsize : 5 ≤ T.card := by omega
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hzero⟩ := triple T hsize
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hc
    have hn1 : i ≠ j := fun hn => hab (hi.symm.trans (hn ▸ hj))
    have hn2 : i ≠ k := fun hn => hac (hi.symm.trans (hn ▸ hk))
    have hn3 : j ≠ k := fun hn => hbc (hj.symm.trans (hn ▸ hk))
    refine ⟨{i,j,k},by simp [hn1,hn2,hn3],?_⟩
    simpa [hn1,hn2,hn3,hi,hj,hk,add_assoc] using hzero

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

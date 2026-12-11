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
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b46-gao-short-zero-sum-eta-f3-dim2-exact-7/ (exclude .lake/) -/


namespace SharpBounds

/-- Gao Short Zero-Sum Constant η(𝔽₃²) ≤ C (Minimal Length Forcing a Nonempty Zero-Sum Subsequence of Length ≤ 3) (`eta(Z_3^2) = min{L : any L vectors in F_3^2 have a nonempty zero-sum of length <= 3} <= C  (9 -> sharp 7)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ L ∈ Finset.Icc 1 9, (∀ f : ℕ → (ℕ × ℕ), ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 L ∧ 1 ≤ S.card ∧ S.card ≤ 3 ∧ (S.sum (fun i => (f i).1)) % 3 = 0 ∧ (S.sum (fun i => (f i).2)) % 3 = 0) ∧ ((L : ℕ) : ℝ) ≤ C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (7) := by
  unfold target_pred
  refine ⟨7,by decide,?_,by norm_num⟩
  intro f
  let A := ZMod 3 × ZMod 3
  let v (i : Fin 7) : A := ((f (i.val+1)).1,(f (i.val+1)).2)
  let W (a : A) := (Finset.univ : Finset (Fin 7)).filter (fun i => v i = a)
  have char3 : ∀ a : A, (3:ℕ) • a = 0 := by decide
  have cap : ∀ T : Finset A, 4 ≤ T.card →
      ∃ U : Finset A, U ⊆ T ∧ 1 ≤ U.card ∧ U.card ≤ 3 ∧ (∑ u ∈ U, u) = 0 := by
    decide
  classical
  have main : ∃ S : Finset (Fin 7), 1 ≤ S.card ∧ S.card ≤ 3 ∧ (∑ i ∈ S, v i) = 0 := by
    by_cases h : ∃ a, 3 ≤ (W a).card
    · obtain ⟨a,ha⟩ := h
      obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq ha
      refine ⟨S,by omega,by omega,?_⟩
      have hEq (i) (hi : i ∈ S) : v i = a := (Finset.mem_filter.mp (hS hi)).2
      rw [Finset.sum_congr rfl hEq, Finset.sum_const, hc]
      exact char3 a
    · let T := (Finset.univ : Finset (Fin 7)).image v
      have hcount : 7 = ∑ a ∈ T, (W a).card := by
        simpa only [Finset.card_univ,Fintype.card_fin,T,W] using
          Finset.card_eq_sum_card_image v (Finset.univ : Finset (Fin 7))
      have hW (a : A) : (W a).card ≤ 2 := by
        have hh : ¬ 3 ≤ (W a).card := fun he => h ⟨a,he⟩
        omega
      have hs := Finset.sum_le_sum (s := T) (fun a _ => hW a)
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      have hV : 7 ≤ T.card * 2 := hcount.trans_le hs
      have hsize : 4 ≤ T.card := by omega
      obtain ⟨U,hU,hl,hu,hzero⟩ := cap T hsize
      have exists_g (u : U) : ∃ i : Fin 7, v i = u.val := by
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hU u.property)
        exact ⟨i,hi⟩
      choose g hg using exists_g
      let e : U ↪ Fin 7 := ⟨g,fun x y h => Subtype.ext ((hg x).symm.trans (congrArg v h) |>.trans (hg y))⟩
      refine ⟨U.attach.map e,by simpa only [Finset.card_map,Finset.card_attach] using hl,
        by simpa only [Finset.card_map,Finset.card_attach] using hu,?_⟩
      rw [Finset.sum_map]
      have hE (u : U) : v (e u) = u.val := hg u
      have hSum := Finset.sum_attach U (fun u : A => u)
      simpa only [hE,hSum] using hzero
  obtain ⟨S,hL,hU,h0⟩ := main
  let e : Fin 7 ↪ ℕ := ⟨fun i => i.val+1, fun x y h => by
    change x.val+1=y.val+1 at h
    exact Fin.ext (by omega)⟩
  refine ⟨S.map e,?_,by simpa only [Finset.card_map] using hL,
    by simpa only [Finset.card_map] using hU,?_,?_⟩
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hn
    exact Finset.mem_Icc.mpr ⟨by change 1 ≤ i.val+1; omega,by change i.val+1 ≤ 7; omega⟩
  · have hz := congrArg (AddMonoidHom.fst (ZMod 3) (ZMod 3)) h0
    rw [map_sum] at hz
    have hc : ((∑ i ∈ S, (f (i.val+1)).1 : ℕ):ZMod 3) = 0 := by
      rw [Nat.cast_sum]
      exact hz
    rw [Finset.sum_map]
    exact Nat.dvd_iff_mod_eq_zero.mp ((CharP.cast_eq_zero_iff (ZMod 3) 3 _).mp hc)
  · have hz := congrArg (AddMonoidHom.snd (ZMod 3) (ZMod 3)) h0
    rw [map_sum] at hz
    have hc : ((∑ i ∈ S, (f (i.val+1)).2 : ℕ):ZMod 3) = 0 := by
      rw [Nat.cast_sum]
      exact hz
    rw [Finset.sum_map]
    exact Nat.dvd_iff_mod_eq_zero.mp ((CharP.cast_eq_zero_iff (ZMod 3) 3 _).mp hc)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

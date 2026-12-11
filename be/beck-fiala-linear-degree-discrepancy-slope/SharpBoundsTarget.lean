import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BeckFialaLinearDegreeDiscrepancySlopeBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BeckFialaLinearDegreeDiscrepancySlopeBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/beck-fiala-linear-degree-discrepancy-slope/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Beck–Fiala Dimension-Free Linear Discrepancy Slope (disc(ℋ) ≤ C · d for All n, m, d ≥ 1) (`beck-fiala-linear-degree-discrepancy-slope`):
    Universal dimension-free linear slope C in disc(H) <= C * d across all d-sparse hypergraphs. -/
def BeckFialaLinearDegreeDiscrepancySlopeBound (C : ℝ) : Prop :=
  ∀ (n m d : ℕ) (H : Fin m → Finset (Fin n)),
    1 ≤ d →
    (∀ v : Fin n, (Finset.univ.filter (fun j : Fin m => v ∈ H j)).card ≤ d) →
    ∃ χ : Fin n → ℤ,
      (∀ v : Fin n, χ v = 1 ∨ χ v = -1) ∧
      ∀ j : Fin m, (|∑ v ∈ H j, χ v| : ℝ) ≤ C * (d : ℝ)

private theorem abs_sum_bound {α : Type*} (S : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ S, |x i| ≤ 1) : |∑ i ∈ S, x i| ≤ S.card := by
  calc
    _ ≤ ∑ i ∈ S, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum hx
    _ = _ := by simp

private theorem boundaryStep {α : Type*} [DecidableEq α] (F : Finset α) (x δ : α → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hir : ∀ i ∈ F, |x i| < 1)
    (hz : ∀ i ∉ F, δ i = 0) (hnz : ∃ i ∈ F, δ i ≠ 0) :
    ∃ t : ℝ, (∀ i, |x i + t * δ i| ≤ 1) ∧ ∃ i ∈ F, |x i + t * δ i| = 1 := by
  let D := F.filter (fun i => δ i ≠ 0)
  let cap (i : α) := ((if 0 < δ i then 1 else -1) - x i) / δ i
  have hD : D.Nonempty := by
    obtain ⟨i,hi,hn⟩ := hnz
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image D cap hD
  have hc (i : α) (hi : i ∈ D) :
      cap i * δ i = (if 0 < δ i then 1 else -1) - x i :=
    div_mul_cancel₀ _ (Finset.mem_filter.mp hi).2
  have ht : 0 < cap r := by
    obtain ⟨hrF,hrδ⟩ := Finset.mem_filter.mp hr
    have hx' := abs_lt.mp (hir r hrF)
    dsimp only [cap]
    split
    · exact div_pos (by linarith) ‹0 < δ r›
    · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < δ r›) hrδ)
  refine ⟨cap r, fun i => ?_, r, (Finset.mem_filter.mp hr).1, ?_⟩
  · by_cases hi : i ∈ D
    · have hc' := hc i hi
      have hmin' := hmin i hi
      have hx' := abs_le.mp (hx i)
      by_cases hd : 0 < δ i
      · rw [ite_eq_left hd] at hc'
        have hmul := mul_le_mul_of_nonneg_right hmin' hd.le
        have hp := mul_nonneg ht.le hd.le
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · have hh : δ i ≤ 0 := le_of_not_gt hd
        rw [ite_eq_right hd] at hc'
        have hmul := mul_le_mul_of_nonpos_right hmin' hh
        have hp := mul_nonpos_of_nonneg_of_nonpos ht.le hh
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have hd : δ i = 0 := by
        by_cases hiF : i ∈ F
        · by_contra h
          exact hi (Finset.mem_filter.mpr ⟨hiF,h⟩)
        · exact hz i hiF
      simpa only [hd, mul_zero, add_zero] using hx i
  · rw [hc r hr]
    by_cases hd : 0 < δ r
    · rw [ite_eq_left hd]
      have he : x r + (1 - x r) = 1 := by ring
      rw [he, abs_one]
    · rw [ite_eq_right hd]
      have he : x r + (-1 - x r) = -1 := by ring
      rw [he, abs_neg, abs_one]

private theorem largeEdgeCount {n m d : ℕ} (H : Fin m → Finset (Fin n)) (F : Finset (Fin n))
    (hd : ∀ v : Fin n, (Finset.univ.filter (fun j : Fin m => v ∈ H j)).card ≤ d)
    (hF : F.Nonempty) :
    (Finset.univ.filter (fun j : Fin m => d < (H j ∩ F).card)).card < F.card := by
  classical
  let L := Finset.univ.filter (fun j : Fin m => d < (H j ∩ F).card)
  have hsum : L.card * (d+1) ≤ F.card*d := by
    calc
      _ = ∑ j ∈ L, (d+1) := by simp
      _ ≤ ∑ j ∈ L, (H j ∩ F).card := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
      _ = ∑ j ∈ L, ∑ v ∈ F, (if v ∈ H j then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm (H j)]
        rfl
      _ = ∑ v ∈ F, ∑ j ∈ L, (if v ∈ H j then 1 else 0 : ℕ) := Finset.sum_comm
      _ ≤ ∑ v ∈ F, d := by
        apply Finset.sum_le_sum
        intro v hv
        rw [Finset.sum_boole]
        exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ L))).trans (hd v)
      _ = _ := by simp
  change L.card < F.card
  by_contra! hn
  have hp := Finset.card_pos.mpr hF
  have hl := Nat.mul_le_mul_right (d+1) hn
  rw [Nat.mul_add, Nat.mul_one] at hl
  omega

private theorem zeroDirection {n m d : ℕ} (H : Fin m → Finset (Fin n)) (F : Finset (Fin n))
    (hd : ∀ v : Fin n, (Finset.univ.filter (fun j : Fin m => v ∈ H j)).card ≤ d)
    (hF : F.Nonempty) :
    ∃ δ : Fin n → ℝ, (∀ i ∉ F, δ i = 0) ∧ (∃ i ∈ F, δ i ≠ 0) ∧
      ∀ j, d < (H j ∩ F).card → ∑ i ∈ H j, δ i = 0 := by
  classical
  let L := Finset.univ.filter (fun j : Fin m => d < (H j ∩ F).card)
  let T : (F → ℝ) →ₗ[ℝ] (L → ℝ) :=
    { toFun := fun w j => ∑ i : F, if i.val ∈ H j.val then w i else 0
      map_add' := by
        intro a b
        ext j
        change (∑ i : F, if i.val ∈ H j.val then (a i + b i) else 0) =
          (∑ i : F, if i.val ∈ H j.val then a i else 0) + (∑ i : F, if i.val ∈ H j.val then b i else 0)
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp
      map_smul' := by
        intro c a
        ext j
        change (∑ i : F, if i.val ∈ H j.val then c * a i else 0) =
          c * (∑ i : F, if i.val ∈ H j.val then a i else 0)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp }
  have hdim : ¬ Function.Injective T := by
    intro hinj
    have hh := T.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_coe] at hh
    exact not_le_of_gt (largeEdgeCount H F hd hF) hh
  obtain ⟨a,b,he,hne⟩ : ∃ a b : F → ℝ, T a = T b ∧ a ≠ b := by
    by_contra! hh
    exact hdim (fun a b h => hh a b h)
  let δ (i : Fin n) := if hi : i ∈ F then a ⟨i,hi⟩ - b ⟨i,hi⟩ else 0
  have hz (i) (hi : i ∉ F) : δ i = 0 := by simp only [δ, hi, dite_false]
  have hn : ∃ i ∈ F, δ i ≠ 0 := by
    by_contra! hh
    apply hne
    funext i
    have he := hh i.val i.property
    exact sub_eq_zero.mp (by simpa only [δ, i.property, dite_true, Subtype.coe_eta] using he)
  refine ⟨δ,hz,hn,?_⟩
  intro j hj
  have hL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  have ht := congrFun he (⟨j,hL⟩ : L)
  change (∑ i : F, if i.val ∈ H j then a i else 0) =
    (∑ i : F, if i.val ∈ H j then b i else 0) at ht
  calc
    _ = ∑ i ∈ (H j ∩ F), δ i := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro i hi hn
      exact hz i (fun hf => hn (Finset.mem_inter.mpr ⟨hi,hf⟩))
    _ = ∑ i ∈ F, (if i ∈ H j then δ i else 0) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm F]
    _ = ∑ i : F, ((if i.val ∈ H j then a i else 0) - (if i.val ∈ H j then b i else 0)) := by
      rw [← Finset.sum_attach F]
      change (∑ i : F, (if i.val ∈ H j then δ i.val else 0)) = _
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp only [δ, i.property, dite_true, ite_true, sub_self, *]
    _ = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]


private theorem partitionSum {α : Type*} [DecidableEq α] (H F : Finset α) (x : α → ℝ) :
    (∑ i ∈ H \ F, x i) + (∑ i ∈ H ∩ F, x i) = ∑ i ∈ H, x i := by
  rw [← Finset.filter_mem_eq_inter]
  have hs : H \ F = H.filter (fun i => i ∉ F) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter]
  rw [hs, add_comm]
  exact Finset.sum_filter_add_sum_filter_not H (fun i => i ∈ F) x

private theorem finishRounding {n m d : ℕ} (H : Fin m → Finset (Fin n))
    (hd : ∀ v : Fin n, (Finset.univ.filter (fun j : Fin m => v ∈ H j)).card ≤ d)
    (k : ℕ) (F : Finset (Fin n)) (x : Fin n → ℝ) (hF : F.card = k)
    (hx : ∀ i, |x i| ≤ 1) (hf : ∀ i ∈ F, |x i| < 1) (hi : ∀ i ∉ F, |x i| = 1)
    (hlarge : ∀ j, d < (H j ∩ F).card → ∑ i ∈ H j, x i = 0)
    (hsmall : ∀ j, (H j ∩ F).card ≤ d →
      |∑ i ∈ H j \ F, x i| + ((H j ∩ F).card : ℝ) ≤ 2 * (d : ℝ)) :
    ∃ y : Fin n → ℝ, (∀ i, |y i| = 1) ∧ ∀ j, |∑ i ∈ H j, y i| ≤ 2 * (d : ℝ) := by
  classical
  induction k using Nat.strong_induction_on generalizing F x with
  | ind k ih =>
    by_cases he : F = ∅
    · subst F
      refine ⟨x, fun i => hi i (Finset.notMem_empty i), fun j => ?_⟩
      simpa only [Finset.sdiff_empty, Finset.inter_empty, Finset.card_empty, Nat.cast_zero, add_zero]
        using hsmall j (by simp only [Finset.inter_empty, Finset.card_empty, Nat.zero_le])
    · have hFn : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨δ,hδz,hδnz,hδsum⟩ := zeroDirection H F hd hFn
      obtain ⟨t,hy,r,hr,hrb⟩ := boundaryStep F x δ hx hf hδz hδnz
      let y (i : Fin n) := x i + t * δ i
      let G := F.filter (fun i => |y i| < 1)
      have hGF : G ⊆ F := Finset.filter_subset _ _
      have hGr : r ∉ G := by
        intro h
        have hh := (Finset.mem_filter.mp h).2
        change |y r| = 1 at hrb
        exact (lt_irrefl (1:ℝ)) (hrb ▸ hh)
      have hlt : G.card < k := by
        rw [← hF]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hGF,fun e => hGr (e ▸ hr)⟩)
      have hsame (i) (h : i ∉ F) : y i = x i := by simp only [y,hδz i h,mul_zero,add_zero]
      have hequal (j) (hj : d < (H j ∩ F).card) : ∑ i ∈ H j, y i = 0 := by
        simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum, hlarge j hj, hδsum j hj, mul_zero, add_zero]
      apply ih G.card hlt G y rfl hy
      · intro i h
        exact (Finset.mem_filter.mp h).2
      · intro i h
        by_cases hf' : i ∈ F
        · exact le_antisymm (hy i) (le_of_not_gt (fun hh => h (Finset.mem_filter.mpr ⟨hf',hh⟩)))
        · rw [hsame i hf', hi i hf']
      · intro j hj
        exact hequal j (hj.trans_le (Finset.card_le_card (Finset.inter_subset_inter_left hGF)))
      · intro j hj
        by_cases hj' : d < (H j ∩ F).card
        · have hs := partitionSum (H j) G y
          rw [hequal j hj'] at hs
          have hs' : (∑ i ∈ H j \ G, y i) = -(∑ i ∈ H j ∩ G, y i) := eq_neg_of_add_eq_zero_left hs
          have hmass := abs_sum_bound (H j ∩ G) y (fun i _ => hy i)
          have hjr : ((H j ∩ G).card : ℝ) ≤ d := by exact_mod_cast hj
          rw [hs', abs_neg]
          linarith
        · let U := H j \ F
          let W := H j \ G
          have hUW : U ⊆ W := by
            intro i hi
            obtain ⟨hH,hF⟩ := Finset.mem_sdiff.mp hi
            exact Finset.mem_sdiff.mpr ⟨hH,fun hG => hF (hGF hG)⟩
          have hlost : W \ U = (H j ∩ F) \ (H j ∩ G) := by
            ext i
            simp only [U,W,Finset.mem_sdiff,Finset.mem_inter]
            constructor
            · rintro ⟨⟨hH,hG⟩,hn⟩
              exact ⟨⟨hH,by_contra fun hf' => hn ⟨hH,hf'⟩⟩,fun hm => hG hm.2⟩
            · rintro ⟨⟨hH,hF⟩,hn⟩
              exact ⟨⟨hH,fun hG => hn ⟨hH,hG⟩⟩,fun hm => hm.2 hF⟩
          have hc : (W \ U).card + (H j ∩ G).card = (H j ∩ F).card := by
            rw [hlost, Finset.card_sdiff_of_subset (Finset.inter_subset_inter_left hGF)]
            have hh := Finset.card_le_card (Finset.inter_subset_inter_left (s := H j) hGF)
            omega
          have hc' : ((W \ U).card : ℝ) + ((H j ∩ G).card : ℝ) = (H j ∩ F).card := by
            exact_mod_cast hc
          have hm : (∑ i ∈ U, y i) = ∑ i ∈ U, x i :=
            Finset.sum_congr rfl fun i hmem => hsame i (Finset.mem_sdiff.mp hmem).2
          have hs : (∑ i ∈ W \ U, y i) + (∑ i ∈ U, x i) = ∑ i ∈ W, y i := by
            rw [← hm, Finset.sum_sdiff hUW]
          have hΔ := abs_sum_bound (W \ U) y (fun i _ => hy i)
          have hsum := abs_add_le (∑ i ∈ W \ U, y i) (∑ i ∈ U, x i)
          rw [hs] at hsum
          have hold := hsmall j (le_of_not_gt hj')
          change |∑ i ∈ W, y i| + ((H j ∩ G).card : ℝ) ≤ _
          change |∑ i ∈ U, x i| + ((H j ∩ F).card : ℝ) ≤ _ at hold
          linarith

theorem target_bound : BeckFialaLinearDegreeDiscrepancySlopeBound (2) := by
  intro n m d H hd h
  classical
  obtain ⟨y,hy,hys⟩ := finishRounding H h n Finset.univ (fun _ => 0) (Finset.card_fin _)
    (by simp) (by simp) (by simp) (by simp) (by
      intro j hj
      simp only [Finset.sum_const_zero, abs_zero, zero_add]
      have he : ((H j ∩ Finset.univ).card : ℝ) ≤ d := by exact_mod_cast hj
      have hn : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
      linarith)
  let χ (i : Fin n) : ℤ := if y i = 1 then 1 else -1
  have hc (i : Fin n) : (χ i : ℝ) = y i := by
    have ht := abs_eq (show (0 : ℝ) ≤ 1 by exact zero_le_one) |>.mp (hy i)
    rcases ht with h₁ | h₁ <;> norm_num [χ,h₁]
  refine ⟨χ,fun i => by simp only [χ]; split <;> simp,?_⟩
  intro j
  have hs : (↑(∑ i ∈ H j, χ i) : ℝ) = ∑ i ∈ H j, y i := by simp only [Int.cast_sum,hc]
  have hv := hys j
  rw [← hs] at hv
  exact_mod_cast hv

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

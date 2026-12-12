import Mathlib.Combinatorics.Configuration
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

namespace Lines343

def det (I J K : ℝ × ℝ) : ℝ :=
  (J.1-I.1)*(K.2-I.2)-(K.1-I.1)*(J.2-I.2)

private theorem same_line_of_horizontal {I J A B : ℝ × ℝ} (hIJ : J.1-I.1 ≠ 0)
    (hA : det I J A = 0) (hB : det I J B = 0) (hAB : A ≠ B) (K : ℝ × ℝ) :
    det A B K = 0 ↔ det I J K = 0 := by
  have hxd : B.1-A.1 ≠ 0 := by
    intro hd
    have hmul : (J.1-I.1)*(B.2-A.2) = 0 := by
      unfold det at hA hB
      linear_combination hB-hA+(J.2-I.2)*hd
    have hy := (mul_eq_zero.mp hmul).resolve_left hIJ
    exact hAB (Prod.ext (sub_eq_zero.mp hd).symm (sub_eq_zero.mp hy).symm)
  have hrel : (J.1-I.1)*det A B K = (B.1-A.1)*det I J K := by
    unfold det at *
    linear_combination (K.1-B.1)*hA-(K.1-A.1)*hB
  constructor
  · intro h
    rw [h,mul_zero] at hrel
    exact (mul_eq_zero.mp hrel.symm).resolve_left hxd
  · intro h
    rw [h,mul_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left hIJ

theorem same_line {I J A B : ℝ × ℝ} (hIJ : I ≠ J)
    (hA : det I J A = 0) (hB : det I J B = 0) (hAB : A ≠ B) (K : ℝ × ℝ) :
    det A B K = 0 ↔ det I J K = 0 := by
  by_cases h : J.1-I.1 = 0
  · have h' : J.2-I.2 ≠ 0 := by
      intro hp
      exact hIJ (Prod.ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp hp).symm)
    have hs (a b c : ℝ×ℝ) : det a.swap b.swap c.swap = -det a b c := by simp only [det,Prod.fst_swap,Prod.snd_swap]; ring
    have hAB' : A.swap ≠ B.swap := by
      intro h
      exact hAB (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    simpa only [hs,neg_eq_zero] using same_line_of_horizontal (I := I.swap) (J := J.swap)
      (A := A.swap) (B := B.swap) h' (by rw [hs,hA,neg_zero]) (by rw [hs,hB,neg_zero]) hAB' K.swap
  · exact same_line_of_horizontal h hA hB hAB K

end Lines343

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under de/b54-de-bruijn-erdos-lines/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for De Bruijn–Erdős Line Lower Bound:
    every `n ≥ 3` distinct non-collinear points in `ℝ²` determine at least `C · n` distinct lines (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P : Fin n → ℝ × ℝ),
    3 ≤ n → Function.Injective P →
    (∃ i j k : Fin n,
      ((P j).1 - (P i).1) * ((P k).2 - (P i).2) ≠ ((P k).1 - (P i).1) * ((P j).2 - (P i).2)) →
    let lineOf := fun i j : Fin n =>
      Finset.univ.filter (fun k : Fin n =>
        ((P j).1 - (P i).1) * ((P k).2 - (P i).2) = ((P k).1 - (P i).1) * ((P j).2 - (P i).2))
    C * (n : ℝ) ≤ (((Finset.univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2)).image (fun e => lineOf e.1 e.2)).card : ℝ)

theorem target_bound : target_pred (1) := by
  classical
  intro n P hn hinj hnc
  let line (i j : Fin n) := Finset.univ.filter (fun k : Fin n =>
    ((P j).1-(P i).1)*((P k).2-(P i).2) = ((P k).1-(P i).1)*((P j).2-(P i).2))
  let lines := (Finset.univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2)).image
    (fun e => line e.1 e.2)
  change (1 : ℝ)*(n:ℝ) ≤ (lines.card:ℝ)
  let L := ↥lines
  letI : Membership (Fin n) L := ⟨fun l p => p ∈ l.val⟩
  have hmem {p i j : Fin n} : p ∈ line i j ↔ Lines343.det (P i) (P j) (P p) = 0 := by
    simp only [line,Finset.mem_filter,Finset.mem_univ,true_and,Lines343.det,sub_eq_zero]
  have hm (i j : Fin n) (h : i≠j) : line i j ∈ lines :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have same {i j a b : Fin n} (hij : i ≠ j) (ha : a ∈ line i j) (hb : b ∈ line i j)
      (hab : a ≠ b) : line a b = line i j := by
    ext k
    simp only [hmem]
    exact Lines343.same_line (fun h => hij (hinj h)) (hmem.mp ha) (hmem.mp hb)
      (fun h => hab (hinj h)) _
  obtain ⟨a,b,c,hnc⟩ := hnc
  have H : Lines343.det (P a) (P b) (P c) ≠ 0 := fun h => hnc (sub_eq_zero.mp h)
  have hab : a ≠ b := by
    intro h
    subst b
    exact H (by simp only [Lines343.det,sub_self,zero_mul,mul_zero])
  have hac : a ≠ c := by
    intro h
    subst c
    exact H (by simp only [Lines343.det,sub_self,zero_mul,mul_zero])
  have hbc : b ≠ c := by
    intro h
    subst c
    exact H (by simp only [Lines343.det,sub_self])
  have hT (a b : Fin n) : a ∈ line a b ∧ b ∈ line a b := by
    constructor
    · exact hmem.mpr (by simp only [Lines343.det,sub_self,zero_mul,mul_zero])
    · exact hmem.mpr (by simp only [Lines343.det,sub_self])
  let mkL (i j : Fin n) (h : i≠j) : L := ⟨line i j,hm i j h⟩
  have notAll (l : L) : ∃ p : Fin n, p ∉ l := by
    by_contra! h
    obtain ⟨⟨i,j⟩,he,heq⟩ := Finset.mem_image.mp l.property
    have hij := (Finset.mem_filter.mp he).2
    have hmem' (p : Fin n) : p ∈ line i j := by
      rw [heq]
      exact h p
    have eq := same hij (hmem' a) (hmem' b) hab
    have hc : c ∈ line a b := by rw [eq]; exact hmem' c
    exact H (hmem.mp hc)
  have missing (p : Fin n) : ∃ l : L, p ∉ l := by
    by_cases hp : p=a
    · subst p
      refine ⟨mkL b c hbc,fun hh => H ?_⟩
      have h := hmem.mp (show a ∈ line b c from hh)
      unfold Lines343.det at *
      linear_combination h
    · by_contra! h
      have hpab : p ∈ line a b := h (mkL a b hab)
      have hpac : p ∈ line a c := h (mkL a c hac)
      have h1 := same hab (hT a b).1 hpab (Ne.symm hp)
      have h2 := same hac (hT a c).1 hpac (Ne.symm hp)
      have hc : c ∈ line a b := by rw [← h1,h2]; exact (hT a c).2
      exact H (hmem.mp hc)
  letI : Configuration.HasLines (Fin n) L :=
    { exists_point := notAll
      exists_line := missing
      eq_or_eq := by
        intro p q l₁ l₂ hp1 hq1 hp2 hq2
        by_cases hpq : p=q
        · exact Or.inl hpq
        · right
          apply Subtype.ext
          obtain ⟨⟨i,j⟩,hi,h1⟩ := Finset.mem_image.mp l₁.property
          obtain ⟨⟨k,l⟩,hk,h2⟩ := Finset.mem_image.mp l₂.property
          change p ∈ l₁.val at hp1
          change q ∈ l₁.val at hq1
          change p ∈ l₂.val at hp2
          change q ∈ l₂.val at hq2
          rw [← h1] at hp1 hq1
          rw [← h2] at hp2 hq2
          calc
            l₁.val = line p q := h1.symm.trans (same (Finset.mem_filter.mp hi).2 hp1 hq1 hpq).symm
            _ = l₂.val := (same (Finset.mem_filter.mp hk).2 hp2 hq2 hpq).trans h2
      mkLine := fun {i j} h => mkL i j h
      mkLine_ax := fun {i j} _ => hT i j }
  have hcard := Configuration.HasLines.card_le (Fin n) L
  rw [Fintype.card_fin,Fintype.card_coe] at hcard
  rw [one_mul]
  exact_mod_cast hcard

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

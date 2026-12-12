import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

open scoped BigOperators

/- @donor: finite-alphabet-hamming-ball-volume-cap | Bound a Hamming ball over any finite alphabet by summing choices of the differing coordinates and symbols -/
section CrowdSharpDonor

theorem hamming_ball_volume_cap {α : Type*} [DecidableEq α] [Fintype α]
    {n : ℕ} (x : Fin n → α) (d : ℕ) :
    (Finset.univ.filter fun y => hammingDist x y < d).card ≤
      ∑ r ∈ Finset.range d, n.choose r * (Fintype.card α - 1)^r := by
  classical
  let allowed (s : Finset (Fin n)) (i : Fin n) : Finset α :=
    if i ∈ s then Finset.univ.erase (x i) else {x i}
  let box (s : Finset (Fin n)) := Fintype.piFinset (allowed s)
  have hbox (s : Finset (Fin n)) : (box s).card = (Fintype.card α - 1)^s.card := by
    rw [Fintype.card_piFinset]
    have hpoint (i : Fin n) : (allowed s i).card = if i ∈ s then Fintype.card α-1 else 1 := by
      by_cases hi : i ∈ s
      · simp [allowed,hi,Finset.card_erase_of_mem]
      · simp [allowed,hi]
    simp only [hpoint]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  let shell (r : ℕ) := (Finset.univ.powersetCard r).biUnion box
  have hshell (r : ℕ) : (shell r).card ≤ n.choose r * (Fintype.card α-1)^r := by
    calc
      _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (box s).card := Finset.card_biUnion_le
      _ = ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, (Fintype.card α-1)^r := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [hbox, (Finset.mem_powersetCard.mp hs).2]
      _ = n.choose r * (Fintype.card α-1)^r := by simp
  have hcover : (Finset.univ.filter fun y => hammingDist x y < d) ⊆ (Finset.range d).biUnion shell := by
    intro y hy
    let s := Finset.univ.filter fun i => x i ≠ y i
    have hs : s.card < d := (Finset.mem_filter.mp hy).2
    refine Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_range.mpr hs, Finset.mem_biUnion.mpr ⟨s, ?_, ?_⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩
    · rw [Fintype.mem_piFinset]
      intro i
      by_cases he : x i = y i
      · simp [allowed,s,he]
      · simp [allowed,s,he,Ne.symm he]
  exact (Finset.card_le_card hcover).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => hshell r))

example (x : Fin 2 → Bool) : (Finset.univ.filter fun y => hammingDist x y < 1).card ≤ 1 := by
  simpa using hamming_ball_volume_cap x 1

end CrowdSharpDonor
/- @end_donor -/

theorem finite_alphabet_gilbert_bound {α : Type*} [DecidableEq α] [Fintype α]
    (n d : ℕ) (hd : 1 ≤ d) :
    ∃ C : Finset (Fin n → α), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
      Fintype.card α ^ n ≤ C.card * (∑ r ∈ Finset.range d, n.choose r * (Fintype.card α-1)^r) := by
  classical
  let Sep (C : Finset (Fin n → α)) := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y
  let candidates := Finset.univ.filter Sep
  have hnonempty : candidates.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Sep]⟩⟩
  obtain ⟨C,hC,hmax⟩ := Finset.exists_max_image candidates Finset.card hnonempty
  have hsep := (Finset.mem_filter.mp hC).2
  let ball (x : Fin n → α) := Finset.univ.filter fun y => hammingDist x y < d
  have hcover : (Finset.univ : Finset (Fin n → α)) ⊆ C.biUnion ball := by
    intro y _
    by_contra hnot
    have hfar (x : Fin n → α) (hx : x ∈ C) : d ≤ hammingDist x y := by
      by_contra! hlt
      exact hnot (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩⟩)
    have hy : y ∉ C := by
      intro hy
      have := hfar y hy
      rw [hammingDist_self] at this
      omega
    have hinsert : Sep (insert y C) := by
      intro a ha b hb hne
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (hne rfl).elim
        · rw [hammingDist_comm]
          exact hfar _ hb
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hfar _ ((Finset.mem_insert.mp ha).resolve_left hne)
        · exact hsep _ ha _ hb hne
    have hc := hmax (insert y C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hinsert⟩)
    rw [Finset.card_insert_of_notMem hy] at hc
    omega
  refine ⟨C,hsep,?_⟩
  calc
    _ = (Finset.univ : Finset (Fin n → α)).card := by simp
    _ ≤ (C.biUnion ball).card := Finset.card_le_card hcover
    _ ≤ ∑ x ∈ C, (ball x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ C, ∑ r ∈ Finset.range d, n.choose r * (Fintype.card α-1)^r :=
      Finset.sum_le_sum fun x _ => hamming_ball_volume_cap x d
    _ = _ := by simp

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (q n d : ℕ),
    2 ≤ q → 1 ≤ n → 1 ≤ d → d ≤ n →
    ∃ C : Finset (Fin n → Fin q),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) ∧
      q ^ n ≤ C.card * ∑ r ∈ Finset.range d, (Nat.choose n r) * ((q - 1) ^ r)

theorem target_theorem : target_conjecture := by
  intro q n d _ _ hd _
  simpa only [Fintype.card_fin, hammingDist] using finite_alphabet_gilbert_bound (α := Fin q) n d hd

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

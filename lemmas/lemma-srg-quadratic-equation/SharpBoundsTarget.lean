/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_srg_quadratic_equation_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_srg_quadratic_equation_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-srg-quadratic-equation`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-srg-quadratic-equation/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Strongly Regular Graph Feasibility Identity: d(d - λ - 1) = μ(n - d - 1) -/
noncomputable def lemma_srg_quadratic_equation_spec : Prop :=
  ∀ (n d lam mu : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ n →
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ adj v w = true)).card = lam) →
    (∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ adj v w = true)).card = mu) →
    d * (d - lam - 1) = mu * (n - d - 1)

theorem target_lemma : lemma_srg_quadratic_equation_spec := by
  intro n d l m adj hn hloop hsym hregular hnear hfar
  let i : Fin n := ⟨0, by omega⟩
  let N := Finset.univ.filter (fun j : Fin n => adj i j = true)
  let notSelf := (Finset.univ : Finset (Fin n)).erase i
  let nonN := notSelf \ N
  let codeg (j : Fin n) := (Finset.univ.filter
    (fun w : Fin n => adj i w = true ∧ adj j w = true)).card
  have hN : N.card = d := hregular i
  have hnotSelf : notSelf.card = n-1 := by simp [notSelf]
  have hsub : N ⊆ notSelf := by
    intro v hv
    have hadj := (Finset.mem_filter.mp hv).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    simp [hloop] at hadj
  have hnN : nonN.card = n-1-d := by
    change (notSelf \ N).card = _
    rw [Finset.card_sdiff_of_subset hsub,hnotSelf,hN]
  have hcodeg (j : Fin n) : codeg j =
      ∑ w : Fin n, if adj i w = true ∧ adj j w = true then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [codeg]
  have hfirst : (∑ j, codeg j) = d*d := by
    simp only [hcodeg]
    rw [Finset.sum_comm]
    calc
      _ = ∑ w : Fin n, if adj i w = true then d else 0 := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        by_cases hw : adj i w = true
        · simp only [hw, true_and, ite_true]
          calc
            _ = ∑ j : Fin n, if adj w j = true then 1 else 0 := by
              exact Finset.sum_congr rfl fun j _ => by rw [hsym j w]
            _ = d := by rw [← Finset.sum_filter]; simpa using hregular w
        · simp [hw]
      _ = N.card*d := by rw [← Finset.sum_filter]; simp [N]
      _ = d*d := by rw [hN]
  have hself : codeg i = d := by simpa [codeg] using hregular i
  have hsplit : N ∪ nonN = notSelf := Finset.union_sdiff_of_subset hsub
  have hdis : Disjoint N nonN :=
    Finset.disjoint_left.mpr fun v hv hv' => (Finset.mem_sdiff.mp hv').2 hv
  have hnear' (v) (hv : v ∈ N) : codeg v = l := hnear i v
    ((Finset.mem_erase.mp (hsub hv)).1.symm) ((Finset.mem_filter.mp hv).2)
  have hfar' (v) (hv : v ∈ nonN) : codeg v = m := by
    obtain ⟨hv₁,hv₂⟩ := Finset.mem_sdiff.mp hv
    have hadj : adj i v = false := by
      cases h : adj i v
      · rfl
      · exact (hv₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).elim
    exact hfar i v (Finset.mem_erase.mp hv₁).1.symm hadj
  have hsecond : d*d = d*l + (n-1-d)*m + d := by
    rw [← hfirst, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    change (∑ j ∈ notSelf, codeg j) + codeg i = _
    rw [← hsplit, Finset.sum_union hdis, Finset.sum_const_nat hnear',
      Finset.sum_const_nat hfar',hN,hnN,hself]
  have hd : d ≤ n-1 := by simpa only [hnotSelf, hN] using Finset.card_le_card hsub
  by_cases hd0 : d = 0
  · simpa [hd0,Nat.mul_comm] using hsecond
  have hpos : 0 < N.card := hN ▸ Nat.pos_of_ne_zero hd0
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  have hl₁ : l ≤ d-1 := by
    have hsubset : (Finset.univ.filter (fun w => adj i w = true ∧ adj v w = true)) ⊆
        N.erase v := by
      intro w hw
      obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hw).2
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
      rintro rfl
      simp [hloop] at h2
    have hc := Finset.card_le_card hsubset
    change codeg v ≤ (N.erase v).card at hc
    rwa [hnear' v hv,Finset.card_erase_of_mem hv,hN] at hc
  have hdl : l+1 ≤ d := by omega
  have hleft : d*(d-(l+1)) + d*l + d = d*d := by
    calc
      _ = d*(d-(l+1)+(l+1)) := by rw [Nat.mul_add, Nat.mul_add,Nat.mul_one]; omega
      _ = _ := by rw [Nat.sub_add_cancel hdl]
  rw [show d-l-1 = d-(l+1) by omega, show n-d-1 = n-1-d by omega, Nat.mul_comm m]
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

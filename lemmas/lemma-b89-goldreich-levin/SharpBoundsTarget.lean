import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b89_goldreich_levin_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b89_goldreich_levin_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b89-goldreich-levin`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b89-goldreich-levin/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Goldreich–Levin Universal Hardcore Bit Lemma: Extracts 1 pseudorandom bit from every one-way function via Hadamard list decoding. -/
noncomputable def lemma_b89_goldreich_levin_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ZMod 2), x ≠ 0 → 2 * ((Finset.univ : Finset (Fin n → ZMod 2)).filter (fun r => (∑ i, x i * r i) = 1)).card = 2 ^ n

theorem target_lemma : lemma_b89_goldreich_levin_spec := by
  classical
  intro n x hx
  have hi : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hi
  have bits : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have hxi : x i = 1 := (bits (x i)).resolve_left hi
  let v : Fin n → ZMod 2 := fun j => if j = i then 1 else 0
  let dot (r : Fin n → ZMod 2) := ∑ j, x j * r j
  have hv : dot v = 1 := by
    dsimp only [dot]
    rw [Finset.sum_eq_single i]
    · simp [v,hxi]
    · intro j _ hji
      simp [v,hji]
    · simp
  have hadd (r : Fin n → ZMod 2) : dot (r+v) = dot r + 1 := by
    change (∑ j, x j * (r j + v j)) = dot r + 1
    simp only [mul_add,Finset.sum_add_distrib]
    rw [show (∑ j, x j * v j) = 1 from hv]
  have hone : (1 : ZMod 2)+1=0 := by decide
  have hvv : v+v=0 := by
    funext j
    change v j + v j = 0
    by_cases hj : j=i <;> simp [v,hj,hone]
  have hinv (z : Fin n → ZMod 2) : z+v+v=z := by rw [add_assoc,hvv,add_zero]
  let s := (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun z => dot z = 0)
  let t := (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun z => dot z = 1)
  have hcards : s.card = t.card := by
    refine Finset.card_bij' (fun z _ => z+v) (fun z _ => z+v) ?_ ?_ ?_ ?_
    · intro z hz
      have hz0 := (Finset.mem_filter.mp hz).2
      change dot z = 0 at hz0
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hadd,hz0,zero_add]⟩
    · intro z hz
      have hz1 := (Finset.mem_filter.mp hz).2
      change dot z = 1 at hz1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hadd,hz1,hone]⟩
    · exact fun z _ => hinv z
    · exact fun z _ => hinv z
  have hnot : ((Finset.univ : Finset (Fin n → ZMod 2)).filter fun z => ¬ dot z = 1) = s := by
    apply Finset.filter_congr
    intro z _
    rcases bits (dot z) with h | h <;> simp [h]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → ZMod 2))) (fun z => dot z = 1)
  rw [hnot,Finset.card_univ,Fintype.card_pi_const,ZMod.card] at hsum
  change t.card + s.card = 2^n at hsum
  change 2*t.card = 2^n
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

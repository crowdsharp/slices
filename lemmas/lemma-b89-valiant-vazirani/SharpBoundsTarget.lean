import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b89_valiant_vazirani_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b89_valiant_vazirani_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b89-valiant-vazirani`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b89-valiant-vazirani/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Valiant–Vazirani Pairwise-Independent Isolation Lemma: Reduces SAT to Unique-SAT and powers Toda's theorem. -/
noncomputable def lemma_b89_valiant_vazirani_spec : Prop :=
  ∀ (q : ℕ) [Fact (Nat.Prime q)] (x₁ x₂ y₁ y₂ : ZMod q), x₁ ≠ x₂ → ∃! ab : ZMod q × ZMod q, ab.1 * x₁ + ab.2 = y₁ ∧ ab.1 * x₂ + ab.2 = y₂

theorem target_lemma : lemma_b89_valiant_vazirani_spec := by
  intro q _ x y u v hxy
  let a := (u-v)/(x-y)
  let b := u-a*x
  have hne : x-y ≠ 0 := sub_ne_zero.mpr hxy
  have ha : a*(x-y) = u-v := div_mul_cancel₀ _ hne
  have hxa : a*x+b = u := by dsimp [b]; ring
  have hya : a*y+b = v := by
    calc a*y+b = a*y+u-a*x := by dsimp [b]; ring
         _ = v := by linear_combination -ha
  refine ⟨(a,b),⟨hxa,hya⟩,?_ ⟩
  rintro ⟨a',b'⟩ ⟨hxp,hyp⟩
  change a'*x+b'=u at hxp
  change a'*y+b'=v at hyp
  have h : (a'-a)*(x-y)=0 := by linear_combination hxp-hyp-ha
  have hae : a'=a := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)
  apply Prod.ext
  · exact hae
  · change b'=b
    rw [hae] at hxp
    linear_combination hxp-hxa

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

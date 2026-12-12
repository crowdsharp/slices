import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

/- @donor: singleton-by-coordinate-restriction | A code with minimum Hamming distance d injects into any prefix of length n+1-d -/
section CrowdSharpDonor

theorem hamming_singleton_bound {α : Type*} [DecidableEq α] [Fintype α]
    {n d : ℕ} (C : Finset (Fin n → α)) (hd : 1 ≤ d) (hdn : d ≤ n+1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    C.card ≤ Fintype.card α ^ (n+1-d) := by
  classical
  let k := n+1-d
  have hkn : k ≤ n := by dsimp [k]; omega
  let emb : Fin k ↪ Fin n := Fin.castLEEmb hkn
  let restrict (x : Fin n → α) : Fin k → α := fun i => x (emb i)
  let kept : Finset (Fin n) := Finset.univ.map emb
  have hkept : kept.card = k := by simp [kept]
  have hinj : Set.InjOn restrict ↑C := by
    intro x hx y hy heq
    by_contra hxy
    have hdist := hsep x hx y hy hxy
    have hsub : Finset.univ.filter (fun i => x i ≠ y i) ⊆ keptᶜ := by
      intro i hi
      rw [Finset.mem_compl]
      rintro hmem
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hmem
      exact (Finset.mem_filter.mp hi).2 (congrFun heq j)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin, hkept] at hle
    change d ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card at hdist
    have hlt : n-k < d := by dsimp [k]; omega
    exact (not_le_of_gt (hle.trans_lt hlt)) hdist
  calc
    C.card = (C.image restrict).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin k → α) := Finset.card_le_univ _
    _ = _ := Fintype.card_pi_const α k

example : (∅ : Finset (Fin 2 → Bool)).card ≤ Fintype.card Bool ^ (2+1-2) :=
  hamming_singleton_bound ∅ (by decide) (by decide) (by simp)
end CrowdSharpDonor
/- @end_donor -/

private theorem mismatch_coordinate_sum {n : ℕ} (C : Finset (Fin n → Bool)) (i : Fin n) :
    2 * (∑ x ∈ C, ∑ y ∈ C, if x i ≠ y i then (1 : ℕ) else 0) ≤ C.card^2 := by
  classical
  let z := C.filter (fun x => x i = false)
  let o := C.filter (fun x => x i = true)
  have hcard : z.card + o.card = C.card := by
    simpa [z,o] using C.card_filter_add_card_filter_not (fun x => x i = false)
  have hrow (x : Fin n → Bool) : (∑ y ∈ C, if x i ≠ y i then (1 : ℕ) else 0) =
      if x i = false then o.card else z.card := by
    rw [← Finset.card_filter]
    cases x i <;> simp [z,o]
  have ho (x : Fin n → Bool) : (¬ x i = false) ↔ x i = true := by cases x i <;> decide
  simp_rw [hrow, Finset.sum_ite, ho]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  change 2 * (z.card * o.card + o.card * z.card) ≤ C.card^2
  rw [← hcard]
  have hsq := sq_nonneg ((z.card : ℤ) - (o.card : ℤ))
  exact_mod_cast (show 2 * ((z.card : ℤ)*o.card + (o.card : ℤ)*z.card) ≤
    ((z.card : ℤ) + o.card)^2 by nlinarith only [hsq])

theorem binary_plotkin_bound {n d : ℕ} (C : Finset (Fin n → Bool)) (hdn : n < 2*d)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    C.card * (2*d-n) ≤ 2*d := by
  classical
  let m := C.card
  by_cases hm : m = 0
  · exact (show m * (2*d-n) ≤ 2*d by simp [hm])
  have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have lower : m * (m-1) * d ≤ ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := by
    calc
      _ = ∑ _x ∈ C, (m-1)*d := by simp [m,mul_assoc]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        rw [← Finset.sum_erase_add _ _ hx, hammingDist_self, add_zero]
        calc
          _ = ∑ _y ∈ C.erase x, d := by simp [Finset.card_erase_of_mem hx,m]
          _ ≤ _ := Finset.sum_le_sum fun y hy =>
            hsep x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
  have hsum : (∑ x ∈ C, ∑ y ∈ C, hammingDist x y) =
      ∑ i : Fin n, ∑ x ∈ C, ∑ y ∈ C, if x i ≠ y i then (1 : ℕ) else 0 := by
    simp only [hammingDist, Finset.card_filter]
    calc
      _ = ∑ x ∈ C, ∑ i : Fin n, ∑ y ∈ C, if x i ≠ y i then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have upper : 2 * (∑ x ∈ C, ∑ y ∈ C, hammingDist x y) ≤ n*m^2 := by
    rw [hsum, Finset.mul_sum]
    calc
      _ ≤ ∑ _i : Fin n, m^2 := Finset.sum_le_sum fun i _ => mismatch_coordinate_sum C i
      _ = _ := by simp
  have hint : (2:ℤ) * (↑m * (↑m - 1) * ↑d) ≤ (↑n : ℤ) * ↑m^2 := by
    exact_mod_cast (Nat.mul_le_mul_left 2 lower).trans upper
  have hfinal : (m:ℤ) * (2*(d:ℤ) - n) ≤ 2*(d:ℤ) := by
    apply (mul_le_mul_iff_right₀ (by exact_mod_cast hm' : (0 : ℤ) < m)).mp
    nlinarith only [hint]
  change m * (2*d-n) ≤ 2*d
  have hsub : ((2*d-n : ℕ) : ℤ) = 2*(d:ℤ)-n := by
    rw [Nat.cast_sub hdn.le, Nat.cast_mul, Nat.cast_ofNat]
  exact_mod_cast (show (m:ℤ)*((2*d-n : ℕ):ℤ) ≤ ((2*d : ℕ):ℤ) by
    simpa only [hsub,Nat.cast_mul,Nat.cast_ofNat] using hfinal)

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n d : ℕ) (C : Finset (Fin n → Bool)),
    n < 2 * d →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) →
    C.card * (2 * d - n) ≤ 2 * d) ∧
  (∀ (q n d : ℕ) (C : Finset (Fin n → Fin q)),
    1 ≤ q → 1 ≤ d → d ≤ n + 1 →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) →
    C.card ≤ q ^ (n + 1 - d))

theorem target_theorem : target_conjecture := by
  refine ⟨fun n d C hdn hsep => binary_plotkin_bound C hdn hsep, ?_⟩
  intro q n d C _ hd hdn hsep
  simpa only [Fintype.card_fin] using hamming_singleton_bound C hd hdn hsep

end SharpBounds

#print axioms SharpBounds.target_theorem

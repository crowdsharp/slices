import HappyEndingDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace HappyEndingDag.EstherKleinFivePointsFourgonWitness

private def base (bits : List Bool) (i j k : Fin 5) : Bool :=
  if i = 0 ∧ j = 1 ∧ k = 2 then bits[0]?.getD false else
  if i = 0 ∧ j = 1 ∧ k = 3 then bits[1]?.getD false else
  if i = 0 ∧ j = 1 ∧ k = 4 then bits[2]?.getD false else
  if i = 0 ∧ j = 2 ∧ k = 3 then bits[3]?.getD false else
  if i = 0 ∧ j = 2 ∧ k = 4 then bits[4]?.getD false else
  if i = 0 ∧ j = 3 ∧ k = 4 then bits[5]?.getD false else
  if i = 1 ∧ j = 2 ∧ k = 3 then bits[6]?.getD false else
  if i = 1 ∧ j = 2 ∧ k = 4 then bits[7]?.getD false else
  if i = 1 ∧ j = 3 ∧ k = 4 then bits[8]?.getD false else
  if i = 2 ∧ j = 3 ∧ k = 4 then bits[9]?.getD false else
  false

private def orient (bits : List Bool) (i j k : Fin 5) : Bool :=
  if i < j then
    if j < k then base bits i j k
    else if i < k then !base bits i k j
    else base bits k i j
  else
    if i < k then !base bits j i k
    else if j < k then base bits j k i
    else !base bits k j i

private def gp (bits : List Bool) (i a b c d : Fin 5) : Bool :=
  let A := orient bits i a b == orient bits i c d
  let B := !(orient bits i a c == orient bits i b d)
  let C := orient bits i a d == orient bits i b c
  !((A == B) && (B == C))

private def valid (bits : List Bool) : Bool :=
  gp bits 0 1 2 3 4 &&
  gp bits 1 0 2 3 4 &&
  gp bits 2 0 1 3 4 &&
  gp bits 3 0 1 2 4 &&
  gp bits 4 0 1 2 3

private abbrev Quad := Fin 5 × Fin 5 × Fin 5 × Fin 5

private def options : List Quad :=
  [(0,1,2,3),
   (0,1,3,2),
   (0,2,1,3),
   (0,2,3,1),
   (0,3,1,2),
   (0,3,2,1),
   (0,1,2,4),
   (0,1,4,2),
   (0,2,1,4),
   (0,2,4,1),
   (0,4,1,2),
   (0,4,2,1),
   (0,1,3,4),
   (0,1,4,3),
   (0,3,1,4),
   (0,3,4,1),
   (0,4,1,3),
   (0,4,3,1),
   (0,2,3,4),
   (0,2,4,3),
   (0,3,2,4),
   (0,3,4,2),
   (0,4,2,3),
   (0,4,3,2),
   (1,2,3,4),
   (1,2,4,3),
   (1,3,2,4),
   (1,3,4,2),
   (1,4,2,3),
   (1,4,3,2)]

private def good (bits : List Bool) (x : Quad) : Bool :=
  let (i,j,k,l) := x
  (i != j) && (i != k) && (i != l) && (j != k) && (j != l) && (k != l) &&
    orient bits i j k && orient bits i j l && orient bits i k l && orient bits j k l

private def allBits : ℕ → (List Bool → Bool) → Bool
  | 0, f => f []
  | n+1, f => allBits n (fun s => f (false::s)) && allBits n (fun s => f (true::s))

private theorem allBits_sound (n : ℕ) (s : List Bool) (f : List Bool → Bool)
    (hlen : s.length = n) (h : allBits n f = true) : f s = true := by
  induction n generalizing s f with
  | zero =>
    have he := List.length_eq_zero_iff.mp hlen
    subst s
    exact h
  | succ n ih =>
    cases s with
    | nil => simp at hlen
    | cons b s =>
      have hlen' : s.length = n := by simpa using hlen
      simp only [allBits, Bool.and_eq_true] at h
      obtain ⟨h0,h1⟩ := h
      cases b
      · exact ih s _ hlen' h0
      · exact ih s _ hlen' h1

private theorem finite_check : allBits 10 (fun s => !valid s || options.any (good s)) = true := rfl

private theorem checked_quad (bits : List Bool) (hlen : bits.length = 10) (hv : valid bits = true) :
    ∃ q ∈ options, good bits q = true := by
  have h := allBits_sound _ bits _ hlen finite_check
  simpa only [hv, Bool.not_true, Bool.false_or, List.any_eq_true] using h

private noncomputable def sgn (x : ℝ) : Bool := decide (0 < x)

private theorem sgn_neg (x : ℝ) (hx : x ≠ 0) :
    sgn (-x) = !sgn x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · simp [sgn, neg_pos.mpr hn, not_lt_of_ge hn.le]
  · simp [sgn, hp, not_lt_of_ge (neg_nonpos.mpr hp.le)]

private theorem sgn_mul (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    sgn (x*y) = (sgn x == sgn y) := by
  rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2
  · simp [sgn, not_lt_of_ge h1.le, not_lt_of_ge h2.le, mul_pos_of_neg_of_neg h1 h2]
  · simp [sgn, not_lt_of_ge h1.le, h2, not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h1.le h2.le)]
  · simp [sgn, h1, not_lt_of_ge h2.le, not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h1.le h2.le)]
  · simp [sgn, h1, h2, mul_pos h1 h2]

private theorem signs_mixed (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x+y+z=0) :
    !((sgn x == sgn y) && (sgn y == sgn z)) = true := by
  by_cases hx' : 0 < x <;> by_cases hy' : 0 < y <;> by_cases hz' : 0 < z <;>
    simp [sgn, hx', hy', hz']
  · linarith
  · have h1 := lt_of_le_of_ne (le_of_not_gt hx') hx
    have h2 := lt_of_le_of_ne (le_of_not_gt hy') hy
    have h3 := lt_of_le_of_ne (le_of_not_gt hz') hz
    linarith

private noncomputable def area (pts : Fin 5 → ℝ × ℝ) (i j k : Fin 5) : ℝ :=
  Specs.cross2D (pts i) (pts j) (pts k)

private noncomputable def encode (pts : Fin 5 → ℝ × ℝ) : List Bool :=
  [sgn (area pts 0 1 2), sgn (area pts 0 1 3), sgn (area pts 0 1 4), sgn (area pts 0 2 3), sgn (area pts 0 2 4), sgn (area pts 0 3 4), sgn (area pts 1 2 3), sgn (area pts 1 2 4), sgn (area pts 1 3 4), sgn (area pts 2 3 4)]

private theorem base_eq (pts : Fin 5 → ℝ × ℝ) (i j k : Fin 5)
    (hij : i < j) (hjk : j < k) :
    base (encode pts) i j k = sgn (area pts i j k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [base, encode]

private theorem orient_eq (pts : Fin 5 → ℝ × ℝ) (i j k : Fin 5)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hn : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → area pts a b c ≠ 0) :
    orient (encode pts) i j k = sgn (area pts i j k) := by
  unfold orient
  split_ifs with h1 h2 h3 h4 h5
  · exact base_eq _ _ _ _ h1 h2
  · rw [base_eq _ _ _ _ h3 (by omega), ← sgn_neg _ (hn i k j hik hjk.symm hij)]
    congr 1
    simp only [area, Specs.cross2D]
    ring
  · rw [base_eq _ _ _ _ (by omega) h1]
    congr 1
    simp only [area, Specs.cross2D]
    ring
  · rw [base_eq _ _ _ _ (by omega) h4, ← sgn_neg _ (hn j i k hij.symm hik hjk)]
    congr 1
    simp only [area, Specs.cross2D]
    ring
  · rw [base_eq _ _ _ _ h5 (by omega)]
    congr 1
    simp only [area, Specs.cross2D]
    ring
  · rw [base_eq _ _ _ _ (by omega) (by omega), ← sgn_neg _ (hn k j i hjk.symm hij.symm hik.symm)]
    congr 1
    simp only [area, Specs.cross2D]
    ring

private theorem gp_geometry (pts : Fin 5 → ℝ × ℝ) (i a b c d : Fin 5) (bits : List Bool)
    (h₁ : orient bits i a b = sgn (area pts i a b))
    (h₂ : orient bits i c d = sgn (area pts i c d))
    (h₃ : orient bits i a c = sgn (area pts i a c))
    (h₄ : orient bits i b d = sgn (area pts i b d))
    (h₅ : orient bits i a d = sgn (area pts i a d))
    (h₆ : orient bits i b c = sgn (area pts i b c))
    (n₁ : area pts i a b ≠ 0) (n₂ : area pts i c d ≠ 0)
    (n₃ : area pts i a c ≠ 0) (n₄ : area pts i b d ≠ 0)
    (n₅ : area pts i a d ≠ 0) (n₆ : area pts i b c ≠ 0) :
    gp bits i a b c d = true := by
  unfold gp
  dsimp only
  rw [h₁,h₂,h₃,h₄,h₅,h₆, ← sgn_mul _ _ n₁ n₂, ← sgn_mul _ _ n₃ n₄, ← sgn_mul _ _ n₅ n₆,
    ← sgn_neg _ (mul_ne_zero n₃ n₄)]
  apply signs_mixed _ _ _ (mul_ne_zero n₁ n₂) (neg_ne_zero.mpr (mul_ne_zero n₃ n₄)) (mul_ne_zero n₅ n₆)
  simp only [area, Specs.cross2D]
  ring

private theorem valid_geometry (pts : Fin 5 → ℝ × ℝ)
    (hn : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → area pts a b c ≠ 0) :
    valid (encode pts) = true := by
  unfold valid
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · exact gp_geometry pts 0 1 2 3 4 _
      (orient_eq pts 0 1 2 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 0 3 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 0 1 3 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 0 2 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 0 1 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 0 2 3 (by decide) (by decide) (by decide) hn)
      (hn 0 1 2 (by decide) (by decide) (by decide))
      (hn 0 3 4 (by decide) (by decide) (by decide))
      (hn 0 1 3 (by decide) (by decide) (by decide))
      (hn 0 2 4 (by decide) (by decide) (by decide))
      (hn 0 1 4 (by decide) (by decide) (by decide))
      (hn 0 2 3 (by decide) (by decide) (by decide))
  · exact gp_geometry pts 1 0 2 3 4 _
      (orient_eq pts 1 0 2 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 1 3 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 1 0 3 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 1 2 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 1 0 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 1 2 3 (by decide) (by decide) (by decide) hn)
      (hn 1 0 2 (by decide) (by decide) (by decide))
      (hn 1 3 4 (by decide) (by decide) (by decide))
      (hn 1 0 3 (by decide) (by decide) (by decide))
      (hn 1 2 4 (by decide) (by decide) (by decide))
      (hn 1 0 4 (by decide) (by decide) (by decide))
      (hn 1 2 3 (by decide) (by decide) (by decide))
  · exact gp_geometry pts 2 0 1 3 4 _
      (orient_eq pts 2 0 1 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 2 3 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 2 0 3 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 2 1 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 2 0 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 2 1 3 (by decide) (by decide) (by decide) hn)
      (hn 2 0 1 (by decide) (by decide) (by decide))
      (hn 2 3 4 (by decide) (by decide) (by decide))
      (hn 2 0 3 (by decide) (by decide) (by decide))
      (hn 2 1 4 (by decide) (by decide) (by decide))
      (hn 2 0 4 (by decide) (by decide) (by decide))
      (hn 2 1 3 (by decide) (by decide) (by decide))
  · exact gp_geometry pts 3 0 1 2 4 _
      (orient_eq pts 3 0 1 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 3 2 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 3 0 2 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 3 1 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 3 0 4 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 3 1 2 (by decide) (by decide) (by decide) hn)
      (hn 3 0 1 (by decide) (by decide) (by decide))
      (hn 3 2 4 (by decide) (by decide) (by decide))
      (hn 3 0 2 (by decide) (by decide) (by decide))
      (hn 3 1 4 (by decide) (by decide) (by decide))
      (hn 3 0 4 (by decide) (by decide) (by decide))
      (hn 3 1 2 (by decide) (by decide) (by decide))
  · exact gp_geometry pts 4 0 1 2 3 _
      (orient_eq pts 4 0 1 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 4 2 3 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 4 0 2 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 4 1 3 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 4 0 3 (by decide) (by decide) (by decide) hn)
      (orient_eq pts 4 1 2 (by decide) (by decide) (by decide) hn)
      (hn 4 0 1 (by decide) (by decide) (by decide))
      (hn 4 2 3 (by decide) (by decide) (by decide))
      (hn 4 0 2 (by decide) (by decide) (by decide))
      (hn 4 1 3 (by decide) (by decide) (by decide))
      (hn 4 0 3 (by decide) (by decide) (by decide))
      (hn 4 1 2 (by decide) (by decide) (by decide))

theorem esther_klein_m4_happy_ending_ok : HappyEndingDag.Specs.EstherKleinFivePointsFourgonWitnessSpec := by
  intro pts hn
  have hgeo : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → area pts a b c ≠ 0 := hn
  obtain ⟨⟨i,j,k,l⟩,_,hg⟩ := checked_quad (encode pts) rfl (valid_geometry pts hgeo)
  simp only [good, Bool.and_eq_true, bne_iff_ne] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hij,hik⟩,hil⟩,hjk⟩,hjl⟩,hkl⟩,h0⟩,h1⟩,h2⟩,h3⟩ := hg
  have t0 : 0 < area pts i j k := by
    rw [orient_eq pts i j k hij hjk hik hgeo] at h0
    exact of_decide_eq_true h0
  have t1 : 0 < area pts i j l := by
    rw [orient_eq pts i j l hij hjl hil hgeo] at h1
    exact of_decide_eq_true h1
  have t2 : 0 < area pts i k l := by
    rw [orient_eq pts i k l hik hkl hil hgeo] at h2
    exact of_decide_eq_true h2
  have t3 : 0 < area pts j k l := by
    rw [orient_eq pts j k l hjk hkl hjl hgeo] at h3
    exact of_decide_eq_true h3
  let f : Fin 4 → Fin 5 := ![i,j,k,l]
  refine ⟨f, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;>
      simp_all [f, Ne.symm hij, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl]
  · intro a b c hab hbc
    have h : (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ b=1 ∧ c=3) ∨
        (a=0 ∧ b=2 ∧ c=3) ∨ (a=1 ∧ b=2 ∧ c=3) := by omega
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact t0
    · exact t1
    · exact t2
    · exact t3

end HappyEndingDag.EstherKleinFivePointsFourgonWitness

import SquarefreeGapsDag.Specs

open scoped Classical

namespace SquarefreeGapsDag.SmallNSquarefreeGapFourShard500

private def squareTest (n : ℕ) : Bool :=
  ((Nat.ble 1 n && Nat.ble n 504) &&
    (List.range 21).all (fun k => !(n % ((k + 2) * (k + 2)) == 0)))

private theorem squareTestSound {n : ℕ} (h : squareTest n = true) : Squarefree n := by
  have bounds := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  have hpos := Nat.le_of_ble_eq_true bounds.1
  have hsize := Nat.le_of_ble_eq_true bounds.2
  intro d hd
  have hdsq : d * d ≤ n := Nat.le_of_dvd hpos hd
  have hsmall : d < 23 := by
    by_contra! hbad
    have hl := Nat.mul_le_mul hbad hbad
    omega
  by_cases hdsmall : d < 2
  · apply Nat.isUnit_iff.mpr
    by_contra! hbad
    have hd0 : d = 0 := by omega
    subst d
    simp at hd
    omega
  · have hm : d - 2 ∈ List.range 21 := List.mem_range.mpr (by omega)
    have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (d - 2) hm
    rw [show d - 2 + 2 = d by omega, Nat.mod_eq_zero_of_dvd hd] at hc
    contradiction

private def check (lo hi : ℕ) : List ℕ → Bool
  | [] => Nat.blt hi lo
  | n :: ns => ((Nat.ble lo n && Nat.ble n (lo + 4)) && squareTest n) && check (n + 1) hi ns

private theorem checkSound {lo hi : ℕ} {ns : List ℕ} (h : check lo hi ns = true)
    (N : ℕ) (hlo : lo ≤ N) (hhi : N ≤ hi) :
    ∃ n ∈ Finset.Icc N (N + 4), Squarefree n := by
  induction ns generalizing lo with
  | nil =>
    have hc : hi < lo := Nat.le_of_ble_eq_true h
    omega
  | cons n ns ih =>
    change (((Nat.ble lo n && Nat.ble n (lo + 4)) && squareTest n) && check (n + 1) hi ns) = true at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hnSquare⟩ := Bool.and_eq_true_iff.mp ha
    have hspan := Nat.le_of_ble_eq_true ((Bool.and_eq_true_iff.mp hc).2)
    by_cases hn : N ≤ n
    · exact ⟨n, Finset.mem_Icc.mpr ⟨hn, by omega⟩, squareTestSound hnSquare⟩
    · exact ih hb (by omega)

private theorem checked1 : check 2 51 [6, 11, 15, 19, 23, 26, 31, 35, 39, 43, 47, 51] = true := rfl
private theorem checked2 : check 52 101 [55, 59, 62, 67, 71, 74, 79, 83, 87, 91, 95, 97, 102] = true := rfl
private theorem checked3 : check 102 151 [106, 111, 115, 119, 123, 127, 131, 134, 139, 143, 146, 151] = true := rfl
private theorem checked4 : check 152 201 [155, 159, 163, 167, 170, 174, 179, 183, 187, 191, 195, 199, 203] = true := rfl
private theorem checked5 : check 202 251 [206, 211, 215, 219, 223, 227, 231, 235, 239, 241, 246, 251] = true := rfl
private theorem checked6 : check 252 301 [255, 259, 263, 267, 271, 274, 278, 283, 287, 291, 295, 299, 303] = true := rfl
private theorem checked7 : check 302 351 [305, 310, 314, 319, 323, 327, 331, 335, 339, 341, 346, 349, 354] = true := rfl
private theorem checked8 : check 352 401 [355, 359, 362, 367, 371, 374, 379, 383, 386, 391, 395, 399, 403] = true := rfl
private theorem checked9 : check 402 451 [406, 411, 415, 419, 422, 427, 431, 435, 439, 443, 447, 451] = true := rfl
private theorem checked10 : check 452 500 [455, 458, 463, 467, 471, 474, 479, 483, 487, 491, 494, 499, 503] = true := rfl
theorem small_n_sqfree_500_ok : SquarefreeGapsDag.Specs.SmallNSquarefreeGapFourShard500Spec := by
  intro N hlo hhi
  by_cases h1 : N ≤ 51
  · exact checkSound checked1 N (by omega) h1
  by_cases h2 : N ≤ 101
  · exact checkSound checked2 N (by omega) h2
  by_cases h3 : N ≤ 151
  · exact checkSound checked3 N (by omega) h3
  by_cases h4 : N ≤ 201
  · exact checkSound checked4 N (by omega) h4
  by_cases h5 : N ≤ 251
  · exact checkSound checked5 N (by omega) h5
  by_cases h6 : N ≤ 301
  · exact checkSound checked6 N (by omega) h6
  by_cases h7 : N ≤ 351
  · exact checkSound checked7 N (by omega) h7
  by_cases h8 : N ≤ 401
  · exact checkSound checked8 N (by omega) h8
  by_cases h9 : N ≤ 451
  · exact checkSound checked9 N (by omega) h9
  exact checkSound checked10 N (by omega) hhi

end SquarefreeGapsDag.SmallNSquarefreeGapFourShard500

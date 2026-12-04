import Pass80Core
import Pass78Count

namespace TwinBrunSieve.Certificate80
set_option maxRecDepth 12000
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]

private def rowOk (i : ℕ) : Bool :=
  (primeMask.testBit i == Certificate78.testPrime i) &&
  (primeMask.testBit i == decide (i∈smallPrimes))

private def goodBelow (b : ℕ) := ∀ p, p<b → rowOk p = true
private def chunk (a n : ℕ) := (List.range n).all (fun j => rowOk (a+j))
private theorem extend {a n : ℕ} (h : goodBelow a) (he : chunk a n = true) : goodBelow (a+n) := by
  intro p hb
  by_cases hl : p<a
  · exact h p hl
  · have hc := List.all_eq_true.mp he (p-a) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le (by omega : a≤p)] using hc
private theorem table : goodBelow 550 := by
  have h0 : goodBelow 0 := by intro p h; omega
  have h1 : goodBelow 25 := extend (a:=0) (n:=25) h0 (by decide +kernel)
  have h2 : goodBelow 50 := extend (a:=25) (n:=25) h1 (by decide +kernel)
  have h3 : goodBelow 75 := extend (a:=50) (n:=25) h2 (by decide +kernel)
  have h4 : goodBelow 100 := extend (a:=75) (n:=25) h3 (by decide +kernel)
  have h5 : goodBelow 125 := extend (a:=100) (n:=25) h4 (by decide +kernel)
  have h6 : goodBelow 150 := extend (a:=125) (n:=25) h5 (by decide +kernel)
  have h7 : goodBelow 175 := extend (a:=150) (n:=25) h6 (by decide +kernel)
  have h8 : goodBelow 200 := extend (a:=175) (n:=25) h7 (by decide +kernel)
  have h9 : goodBelow 225 := extend (a:=200) (n:=25) h8 (by decide +kernel)
  have h10 : goodBelow 250 := extend (a:=225) (n:=25) h9 (by decide +kernel)
  have h11 : goodBelow 275 := extend (a:=250) (n:=25) h10 (by decide +kernel)
  have h12 : goodBelow 300 := extend (a:=275) (n:=25) h11 (by decide +kernel)
  have h13 : goodBelow 325 := extend (a:=300) (n:=25) h12 (by decide +kernel)
  have h14 : goodBelow 350 := extend (a:=325) (n:=25) h13 (by decide +kernel)
  have h15 : goodBelow 375 := extend (a:=350) (n:=25) h14 (by decide +kernel)
  have h16 : goodBelow 400 := extend (a:=375) (n:=25) h15 (by decide +kernel)
  have h17 : goodBelow 425 := extend (a:=400) (n:=25) h16 (by decide +kernel)
  have h18 : goodBelow 450 := extend (a:=425) (n:=25) h17 (by decide +kernel)
  have h19 : goodBelow 475 := extend (a:=450) (n:=25) h18 (by decide +kernel)
  have h20 : goodBelow 500 := extend (a:=475) (n:=25) h19 (by decide +kernel)
  have h21 : goodBelow 525 := extend (a:=500) (n:=25) h20 (by decide +kernel)
  have h22 : goodBelow 550 := extend (a:=525) (n:=25) h21 (by decide +kernel)
  exact h22

theorem small_class {p : ℕ} (hb : p<550) :
    (primeMask.testBit p = true ↔ p.Prime) ∧ (p.Prime ↔ p ∈ smallPrimes) := by
  have h := table p hb
  simp only [rowOk,Bool.and_eq_true,beq_iff_eq] at h
  rw [← Certificate78.testPrime_iff (by omega : p≤180002),← h.1,h.2,decide_eq_true_eq]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem smallProd_eq : smallPrimes.prod = smallProduct := by decide +kernel

theorem divisor_limits {p : ℕ} (hp : p∈smallPrimes) : 0<p ∧ p≤549 := by
  have ha : smallPrimes.all (fun n => decide (0<n ∧ n≤549)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ha p hp)
end TwinBrunSieve.Certificate80

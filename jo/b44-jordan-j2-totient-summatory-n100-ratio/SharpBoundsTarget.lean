import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Normalized Jordan J₂ Summatory Density (3 / 100³) ∑_{n=1}^{100} J₂(n) ≥ C (Approaching 1 / ζ(3)) (`(3 / 100^3) * sum_{1 <= n <= 100} #{(a,b) in [1,n]^2 : gcd(gcd(a,b), n) = 1} >= C  (4/5 -> 26307/31250)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (3 / (100 ^ 3 : ℝ)) * (((Finset.Icc 1 100).sum (fun n => ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ab => Nat.gcd (Nat.gcd ab.1 ab.2) n = 1)).card) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private def countCoprime (g:ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => countCoprime g b + if g.gcd (b+1) = 1 then 1 else 0

private def countRows (n:ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => countRows n a + countCoprime ((a+1).gcd n) n

private theorem countCoprime_eq (g b:ℕ) :
    countCoprime g b = ∑ j ∈ Finset.Icc 1 b, (if g.gcd j = 1 then 1 else 0 : ℕ) := by
  induction b with
  | zero => simp [countCoprime]
  | succ b ih => rw [countCoprime, ih, Finset.sum_Icc_succ_top (by omega : 1≤b+1)]

private theorem countRows_eq (n a:ℕ) :
    countRows n a = ∑ i ∈ Finset.Icc 1 a, countCoprime (i.gcd n) n := by
  induction a with
  | zero => simp [countRows]
  | succ a ih => rw [countRows,ih,Finset.sum_Icc_succ_top (by omega : 1≤a+1)]

private theorem grid (n:ℕ) :
    (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ab => Nat.gcd (Nat.gcd ab.1 ab.2) n = 1)).card) =
      countRows n n := by
  simp only [countRows_eq,countCoprime_eq,Finset.card_filter,Finset.sum_product,Nat.gcd_right_comm]

private def jordanPrefix (n:ℕ) := ∑ k ∈ Finset.Icc 1 n, countRows k k
private theorem step (n:ℕ) : jordanPrefix (n+1) = jordanPrefix n + countRows (n+1) (n+1) :=
  Finset.sum_Icc_succ_top (by omega) _
private theorem p0 : jordanPrefix 0 = 0 := by simp [jordanPrefix]


private theorem c1 : countRows 1 1 = 1 := by rfl
private theorem p1 : jordanPrefix 1 = 1 := by
  rw [step 0,p0,c1]

private theorem c2 : countRows 2 2 = 3 := by rfl
private theorem p2 : jordanPrefix 2 = 4 := by
  rw [step 1,p1,c2]

private theorem c3 : countRows 3 3 = 8 := by rfl
private theorem p3 : jordanPrefix 3 = 12 := by
  rw [step 2,p2,c3]

private theorem c4 : countRows 4 4 = 12 := by rfl
private theorem p4 : jordanPrefix 4 = 24 := by
  rw [step 3,p3,c4]

private theorem c5 : countRows 5 5 = 24 := by rfl
private theorem p5 : jordanPrefix 5 = 48 := by
  rw [step 4,p4,c5]

private theorem c6 : countRows 6 6 = 24 := by rfl
private theorem p6 : jordanPrefix 6 = 72 := by
  rw [step 5,p5,c6]

private theorem c7 : countRows 7 7 = 48 := by rfl
private theorem p7 : jordanPrefix 7 = 120 := by
  rw [step 6,p6,c7]

private theorem c8 : countRows 8 8 = 48 := by rfl
private theorem p8 : jordanPrefix 8 = 168 := by
  rw [step 7,p7,c8]

private theorem c9 : countRows 9 9 = 72 := by rfl
private theorem p9 : jordanPrefix 9 = 240 := by
  rw [step 8,p8,c9]

private theorem c10 : countRows 10 10 = 72 := by rfl
private theorem p10 : jordanPrefix 10 = 312 := by
  rw [step 9,p9,c10]

private theorem c11 : countRows 11 11 = 120 := by rfl
private theorem p11 : jordanPrefix 11 = 432 := by
  rw [step 10,p10,c11]

private theorem c12 : countRows 12 12 = 96 := by rfl
private theorem p12 : jordanPrefix 12 = 528 := by
  rw [step 11,p11,c12]

private theorem c13 : countRows 13 13 = 168 := by rfl
private theorem p13 : jordanPrefix 13 = 696 := by
  rw [step 12,p12,c13]

private theorem c14 : countRows 14 14 = 144 := by rfl
private theorem p14 : jordanPrefix 14 = 840 := by
  rw [step 13,p13,c14]

private theorem c15 : countRows 15 15 = 192 := by rfl
private theorem p15 : jordanPrefix 15 = 1032 := by
  rw [step 14,p14,c15]

private theorem c16 : countRows 16 16 = 192 := by rfl
private theorem p16 : jordanPrefix 16 = 1224 := by
  rw [step 15,p15,c16]

private theorem c17 : countRows 17 17 = 288 := by rfl
private theorem p17 : jordanPrefix 17 = 1512 := by
  rw [step 16,p16,c17]

private theorem c18 : countRows 18 18 = 216 := by rfl
private theorem p18 : jordanPrefix 18 = 1728 := by
  rw [step 17,p17,c18]

private theorem c19 : countRows 19 19 = 360 := by rfl
private theorem p19 : jordanPrefix 19 = 2088 := by
  rw [step 18,p18,c19]

private theorem c20 : countRows 20 20 = 288 := by rfl
private theorem p20 : jordanPrefix 20 = 2376 := by
  rw [step 19,p19,c20]

private theorem c21 : countRows 21 21 = 384 := by rfl
private theorem p21 : jordanPrefix 21 = 2760 := by
  rw [step 20,p20,c21]

private theorem c22 : countRows 22 22 = 360 := by rfl
private theorem p22 : jordanPrefix 22 = 3120 := by
  rw [step 21,p21,c22]

private theorem c23 : countRows 23 23 = 528 := by rfl
private theorem p23 : jordanPrefix 23 = 3648 := by
  rw [step 22,p22,c23]

private theorem c24 : countRows 24 24 = 384 := by rfl
private theorem p24 : jordanPrefix 24 = 4032 := by
  rw [step 23,p23,c24]

private theorem c25 : countRows 25 25 = 600 := by rfl
private theorem p25 : jordanPrefix 25 = 4632 := by
  rw [step 24,p24,c25]

private theorem c26 : countRows 26 26 = 504 := by rfl
private theorem p26 : jordanPrefix 26 = 5136 := by
  rw [step 25,p25,c26]

private theorem c27 : countRows 27 27 = 648 := by rfl
private theorem p27 : jordanPrefix 27 = 5784 := by
  rw [step 26,p26,c27]

private theorem c28 : countRows 28 28 = 576 := by rfl
private theorem p28 : jordanPrefix 28 = 6360 := by
  rw [step 27,p27,c28]

private theorem c29 : countRows 29 29 = 840 := by rfl
private theorem p29 : jordanPrefix 29 = 7200 := by
  rw [step 28,p28,c29]

private theorem c30 : countRows 30 30 = 576 := by rfl
private theorem p30 : jordanPrefix 30 = 7776 := by
  rw [step 29,p29,c30]

private theorem c31 : countRows 31 31 = 960 := by rfl
private theorem p31 : jordanPrefix 31 = 8736 := by
  rw [step 30,p30,c31]

private theorem c32 : countRows 32 32 = 768 := by rfl
private theorem p32 : jordanPrefix 32 = 9504 := by
  rw [step 31,p31,c32]

private theorem c33 : countRows 33 33 = 960 := by rfl
private theorem p33 : jordanPrefix 33 = 10464 := by
  rw [step 32,p32,c33]

private theorem c34 : countRows 34 34 = 864 := by rfl
private theorem p34 : jordanPrefix 34 = 11328 := by
  rw [step 33,p33,c34]

private theorem c35 : countRows 35 35 = 1152 := by rfl
private theorem p35 : jordanPrefix 35 = 12480 := by
  rw [step 34,p34,c35]

private theorem c36 : countRows 36 36 = 864 := by rfl
private theorem p36 : jordanPrefix 36 = 13344 := by
  rw [step 35,p35,c36]

private theorem c37 : countRows 37 37 = 1368 := by rfl
private theorem p37 : jordanPrefix 37 = 14712 := by
  rw [step 36,p36,c37]

private theorem c38 : countRows 38 38 = 1080 := by rfl
private theorem p38 : jordanPrefix 38 = 15792 := by
  rw [step 37,p37,c38]

private theorem c39 : countRows 39 39 = 1344 := by rfl
private theorem p39 : jordanPrefix 39 = 17136 := by
  rw [step 38,p38,c39]

private theorem c40 : countRows 40 40 = 1152 := by rfl
private theorem p40 : jordanPrefix 40 = 18288 := by
  rw [step 39,p39,c40]

private theorem c41 : countRows 41 41 = 1680 := by rfl
private theorem p41 : jordanPrefix 41 = 19968 := by
  rw [step 40,p40,c41]

private theorem c42 : countRows 42 42 = 1152 := by rfl
private theorem p42 : jordanPrefix 42 = 21120 := by
  rw [step 41,p41,c42]

private theorem c43 : countRows 43 43 = 1848 := by rfl
private theorem p43 : jordanPrefix 43 = 22968 := by
  rw [step 42,p42,c43]

private theorem c44 : countRows 44 44 = 1440 := by rfl
private theorem p44 : jordanPrefix 44 = 24408 := by
  rw [step 43,p43,c44]

private theorem c45 : countRows 45 45 = 1728 := by rfl
private theorem p45 : jordanPrefix 45 = 26136 := by
  rw [step 44,p44,c45]

private theorem c46 : countRows 46 46 = 1584 := by rfl
private theorem p46 : jordanPrefix 46 = 27720 := by
  rw [step 45,p45,c46]

private theorem c47 : countRows 47 47 = 2208 := by rfl
private theorem p47 : jordanPrefix 47 = 29928 := by
  rw [step 46,p46,c47]

private theorem c48 : countRows 48 48 = 1536 := by rfl
private theorem p48 : jordanPrefix 48 = 31464 := by
  rw [step 47,p47,c48]

private theorem c49 : countRows 49 49 = 2352 := by rfl
private theorem p49 : jordanPrefix 49 = 33816 := by
  rw [step 48,p48,c49]

private theorem c50 : countRows 50 50 = 1800 := by rfl
private theorem p50 : jordanPrefix 50 = 35616 := by
  rw [step 49,p49,c50]

private theorem c51 : countRows 51 51 = 2304 := by rfl
private theorem p51 : jordanPrefix 51 = 37920 := by
  rw [step 50,p50,c51]

private theorem c52 : countRows 52 52 = 2016 := by rfl
private theorem p52 : jordanPrefix 52 = 39936 := by
  rw [step 51,p51,c52]

private theorem c53 : countRows 53 53 = 2808 := by rfl
private theorem p53 : jordanPrefix 53 = 42744 := by
  rw [step 52,p52,c53]

private theorem c54 : countRows 54 54 = 1944 := by rfl
private theorem p54 : jordanPrefix 54 = 44688 := by
  rw [step 53,p53,c54]

private theorem c55 : countRows 55 55 = 2880 := by rfl
private theorem p55 : jordanPrefix 55 = 47568 := by
  rw [step 54,p54,c55]

private theorem c56 : countRows 56 56 = 2304 := by rfl
private theorem p56 : jordanPrefix 56 = 49872 := by
  rw [step 55,p55,c56]

private theorem c57 : countRows 57 57 = 2880 := by rfl
private theorem p57 : jordanPrefix 57 = 52752 := by
  rw [step 56,p56,c57]

private theorem c58 : countRows 58 58 = 2520 := by rfl
private theorem p58 : jordanPrefix 58 = 55272 := by
  rw [step 57,p57,c58]

private theorem c59 : countRows 59 59 = 3480 := by rfl
private theorem p59 : jordanPrefix 59 = 58752 := by
  rw [step 58,p58,c59]

set_option maxRecDepth 8192 in
private theorem c60 : countRows 60 60 = 2304 := by rfl
private theorem p60 : jordanPrefix 60 = 61056 := by
  rw [step 59,p59,c60]

set_option maxRecDepth 8192 in
private theorem c61 : countRows 61 61 = 3720 := by rfl
private theorem p61 : jordanPrefix 61 = 64776 := by
  rw [step 60,p60,c61]

set_option maxRecDepth 8192 in
private theorem c62 : countRows 62 62 = 2880 := by rfl
private theorem p62 : jordanPrefix 62 = 67656 := by
  rw [step 61,p61,c62]

set_option maxRecDepth 8192 in
private theorem c63 : countRows 63 63 = 3456 := by rfl
private theorem p63 : jordanPrefix 63 = 71112 := by
  rw [step 62,p62,c63]

set_option maxRecDepth 8192 in
private theorem c64 : countRows 64 64 = 3072 := by rfl
private theorem p64 : jordanPrefix 64 = 74184 := by
  rw [step 63,p63,c64]

set_option maxRecDepth 8192 in
private theorem c65 : countRows 65 65 = 4032 := by rfl
private theorem p65 : jordanPrefix 65 = 78216 := by
  rw [step 64,p64,c65]

set_option maxRecDepth 8192 in
private theorem c66 : countRows 66 66 = 2880 := by rfl
private theorem p66 : jordanPrefix 66 = 81096 := by
  rw [step 65,p65,c66]

set_option maxRecDepth 8192 in
private theorem c67 : countRows 67 67 = 4488 := by rfl
private theorem p67 : jordanPrefix 67 = 85584 := by
  rw [step 66,p66,c67]

set_option maxRecDepth 8192 in
private theorem c68 : countRows 68 68 = 3456 := by rfl
private theorem p68 : jordanPrefix 68 = 89040 := by
  rw [step 67,p67,c68]

set_option maxRecDepth 8192 in
private theorem c69 : countRows 69 69 = 4224 := by rfl
private theorem p69 : jordanPrefix 69 = 93264 := by
  rw [step 68,p68,c69]

set_option maxRecDepth 8192 in
private theorem c70 : countRows 70 70 = 3456 := by rfl
private theorem p70 : jordanPrefix 70 = 96720 := by
  rw [step 69,p69,c70]

set_option maxRecDepth 8192 in
private theorem c71 : countRows 71 71 = 5040 := by rfl
private theorem p71 : jordanPrefix 71 = 101760 := by
  rw [step 70,p70,c71]

set_option maxRecDepth 8192 in
private theorem c72 : countRows 72 72 = 3456 := by rfl
private theorem p72 : jordanPrefix 72 = 105216 := by
  rw [step 71,p71,c72]

set_option maxRecDepth 8192 in
private theorem c73 : countRows 73 73 = 5328 := by rfl
private theorem p73 : jordanPrefix 73 = 110544 := by
  rw [step 72,p72,c73]

set_option maxRecDepth 8192 in
private theorem c74 : countRows 74 74 = 4104 := by rfl
private theorem p74 : jordanPrefix 74 = 114648 := by
  rw [step 73,p73,c74]

set_option maxRecDepth 8192 in
private theorem c75 : countRows 75 75 = 4800 := by rfl
private theorem p75 : jordanPrefix 75 = 119448 := by
  rw [step 74,p74,c75]

set_option maxRecDepth 8192 in
private theorem c76 : countRows 76 76 = 4320 := by rfl
private theorem p76 : jordanPrefix 76 = 123768 := by
  rw [step 75,p75,c76]

set_option maxRecDepth 8192 in
private theorem c77 : countRows 77 77 = 5760 := by rfl
private theorem p77 : jordanPrefix 77 = 129528 := by
  rw [step 76,p76,c77]

set_option maxRecDepth 8192 in
private theorem c78 : countRows 78 78 = 4032 := by rfl
private theorem p78 : jordanPrefix 78 = 133560 := by
  rw [step 77,p77,c78]

set_option maxRecDepth 8192 in
private theorem c79 : countRows 79 79 = 6240 := by rfl
private theorem p79 : jordanPrefix 79 = 139800 := by
  rw [step 78,p78,c79]

set_option maxRecDepth 8192 in
private theorem c80 : countRows 80 80 = 4608 := by rfl
private theorem p80 : jordanPrefix 80 = 144408 := by
  rw [step 79,p79,c80]

set_option maxRecDepth 8192 in
private theorem c81 : countRows 81 81 = 5832 := by rfl
private theorem p81 : jordanPrefix 81 = 150240 := by
  rw [step 80,p80,c81]

set_option maxRecDepth 8192 in
private theorem c82 : countRows 82 82 = 5040 := by rfl
private theorem p82 : jordanPrefix 82 = 155280 := by
  rw [step 81,p81,c82]

set_option maxRecDepth 8192 in
private theorem c83 : countRows 83 83 = 6888 := by rfl
private theorem p83 : jordanPrefix 83 = 162168 := by
  rw [step 82,p82,c83]

set_option maxRecDepth 8192 in
private theorem c84 : countRows 84 84 = 4608 := by rfl
private theorem p84 : jordanPrefix 84 = 166776 := by
  rw [step 83,p83,c84]

set_option maxRecDepth 8192 in
private theorem c85 : countRows 85 85 = 6912 := by rfl
private theorem p85 : jordanPrefix 85 = 173688 := by
  rw [step 84,p84,c85]

set_option maxRecDepth 8192 in
private theorem c86 : countRows 86 86 = 5544 := by rfl
private theorem p86 : jordanPrefix 86 = 179232 := by
  rw [step 85,p85,c86]

set_option maxRecDepth 8192 in
private theorem c87 : countRows 87 87 = 6720 := by rfl
private theorem p87 : jordanPrefix 87 = 185952 := by
  rw [step 86,p86,c87]

set_option maxRecDepth 8192 in
private theorem c88 : countRows 88 88 = 5760 := by rfl
private theorem p88 : jordanPrefix 88 = 191712 := by
  rw [step 87,p87,c88]

set_option maxRecDepth 8192 in
private theorem c89 : countRows 89 89 = 7920 := by rfl
private theorem p89 : jordanPrefix 89 = 199632 := by
  rw [step 88,p88,c89]

set_option maxRecDepth 8192 in
private theorem c90 : countRows 90 90 = 5184 := by rfl
private theorem p90 : jordanPrefix 90 = 204816 := by
  rw [step 89,p89,c90]

set_option maxRecDepth 8192 in
private theorem c91 : countRows 91 91 = 8064 := by rfl
private theorem p91 : jordanPrefix 91 = 212880 := by
  rw [step 90,p90,c91]

set_option maxRecDepth 8192 in
private theorem c92 : countRows 92 92 = 6336 := by rfl
private theorem p92 : jordanPrefix 92 = 219216 := by
  rw [step 91,p91,c92]

set_option maxRecDepth 8192 in
private theorem c93 : countRows 93 93 = 7680 := by rfl
private theorem p93 : jordanPrefix 93 = 226896 := by
  rw [step 92,p92,c93]

set_option maxRecDepth 8192 in
private theorem c94 : countRows 94 94 = 6624 := by rfl
private theorem p94 : jordanPrefix 94 = 233520 := by
  rw [step 93,p93,c94]

set_option maxRecDepth 8192 in
private theorem c95 : countRows 95 95 = 8640 := by rfl
private theorem p95 : jordanPrefix 95 = 242160 := by
  rw [step 94,p94,c95]

set_option maxRecDepth 8192 in
private theorem c96 : countRows 96 96 = 6144 := by rfl
private theorem p96 : jordanPrefix 96 = 248304 := by
  rw [step 95,p95,c96]

set_option maxRecDepth 8192 in
private theorem c97 : countRows 97 97 = 9408 := by rfl
private theorem p97 : jordanPrefix 97 = 257712 := by
  rw [step 96,p96,c97]

set_option maxRecDepth 8192 in
private theorem c98 : countRows 98 98 = 7056 := by rfl
private theorem p98 : jordanPrefix 98 = 264768 := by
  rw [step 97,p97,c98]

set_option maxRecDepth 8192 in
private theorem c99 : countRows 99 99 = 8640 := by rfl
private theorem p99 : jordanPrefix 99 = 273408 := by
  rw [step 98,p98,c99]

set_option maxRecDepth 8192 in
private theorem c100 : countRows 100 100 = 7200 := by rfl
private theorem p100 : jordanPrefix 100 = 280608 := by
  rw [step 99,p99,c100]

theorem target_bound : target_pred (26307/31250) := by
  unfold target_pred
  simp only [grid]
  change _ ≤ (3/(100^3:ℝ))*(jordanPrefix 100:ℝ)
  rw [p100]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound

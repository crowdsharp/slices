import KurepaLeftFactorialDag.Specs

open scoped Classical

namespace KurepaLeftFactorialDag.KurepaPrimeShard2


private def residues (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1 % p, 0)
  | i + 1 =>
    match residues p i with
    | (f, s) => (((i + 1) * f) % p, (s + f) % p)

private theorem residues_correct (p i : ℕ) :
    residues p i = (i.factorial % p, Specs.leftFact i % p) := by
  induction i with
  | zero => simp [residues, Specs.leftFact]
  | succ i ih =>
    rw [residues, ih]
    have h := Finset.sum_range_succ Nat.factorial i
    change (∑ k ∈ Finset.range (i + 1), Nat.factorial k) = _ at h
    change (_, _) = ((i + 1).factorial % p,
      (∑ k ∈ Finset.range (i + 1), Nat.factorial k) % p)
    rw [Nat.factorial_succ, h]
    unfold Specs.leftFact
    simp [Nat.mul_mod, Nat.add_mod]

private def intervalCertificate (lo count : ℕ) : Bool :=
  (List.range' lo count).all (fun p => decide ((residues p p).2 ≠ 0))

private theorem certificate_sound {lo count : ℕ} (h : intervalCertificate lo count = true)
    {p : ℕ} (hlo : lo ≤ p) (hhi : p < lo + count) : ¬ p ∣ Specs.leftFact p := by
  have hmem : p ∈ List.range' lo count := by
    rw [List.mem_range'_1]
    omega
  have hr : (residues p p).2 ≠ 0 := of_decide_eq_true (List.all_eq_true.mp h _ hmem)
  rw [residues_correct] at hr
  exact fun hd => hr (Nat.mod_eq_zero_of_dvd hd)

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1001 : intervalCertificate 1001 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1017 : intervalCertificate 1017 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1033 : intervalCertificate 1033 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1049 : intervalCertificate 1049 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1065 : intervalCertificate 1065 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1081 : intervalCertificate 1081 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1097 : intervalCertificate 1097 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1113 : intervalCertificate 1113 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1129 : intervalCertificate 1129 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1145 : intervalCertificate 1145 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1161 : intervalCertificate 1161 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1177 : intervalCertificate 1177 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1193 : intervalCertificate 1193 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1209 : intervalCertificate 1209 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1225 : intervalCertificate 1225 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1241 : intervalCertificate 1241 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1257 : intervalCertificate 1257 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1273 : intervalCertificate 1273 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1289 : intervalCertificate 1289 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1305 : intervalCertificate 1305 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1321 : intervalCertificate 1321 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1337 : intervalCertificate 1337 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1353 : intervalCertificate 1353 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1369 : intervalCertificate 1369 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1385 : intervalCertificate 1385 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1401 : intervalCertificate 1401 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1417 : intervalCertificate 1417 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1433 : intervalCertificate 1433 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1449 : intervalCertificate 1449 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1465 : intervalCertificate 1465 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1481 : intervalCertificate 1481 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1497 : intervalCertificate 1497 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1513 : intervalCertificate 1513 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1529 : intervalCertificate 1529 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1545 : intervalCertificate 1545 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1561 : intervalCertificate 1561 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1577 : intervalCertificate 1577 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1593 : intervalCertificate 1593 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1609 : intervalCertificate 1609 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1625 : intervalCertificate 1625 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1641 : intervalCertificate 1641 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1657 : intervalCertificate 1657 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1673 : intervalCertificate 1673 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1689 : intervalCertificate 1689 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1705 : intervalCertificate 1705 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1721 : intervalCertificate 1721 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1737 : intervalCertificate 1737 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1753 : intervalCertificate 1753 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1769 : intervalCertificate 1769 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1785 : intervalCertificate 1785 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1801 : intervalCertificate 1801 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1817 : intervalCertificate 1817 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1833 : intervalCertificate 1833 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1849 : intervalCertificate 1849 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1865 : intervalCertificate 1865 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1881 : intervalCertificate 1881 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1897 : intervalCertificate 1897 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1913 : intervalCertificate 1913 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1929 : intervalCertificate 1929 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1945 : intervalCertificate 1945 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1961 : intervalCertificate 1961 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1977 : intervalCertificate 1977 16 = true := rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 400000 in
private theorem certificate_1993 : intervalCertificate 1993 8 = true := rfl

theorem kurepa_prime_shard2_ok : KurepaLeftFactorialDag.Specs.KurepaPrimeShard2Spec := by
  intro p _ hlo hhi
  by_cases h1001 : p < 1017
  · exact certificate_sound certificate_1001 (by omega) h1001
  by_cases h1017 : p < 1033
  · exact certificate_sound certificate_1017 (by omega) h1017
  by_cases h1033 : p < 1049
  · exact certificate_sound certificate_1033 (by omega) h1033
  by_cases h1049 : p < 1065
  · exact certificate_sound certificate_1049 (by omega) h1049
  by_cases h1065 : p < 1081
  · exact certificate_sound certificate_1065 (by omega) h1065
  by_cases h1081 : p < 1097
  · exact certificate_sound certificate_1081 (by omega) h1081
  by_cases h1097 : p < 1113
  · exact certificate_sound certificate_1097 (by omega) h1097
  by_cases h1113 : p < 1129
  · exact certificate_sound certificate_1113 (by omega) h1113
  by_cases h1129 : p < 1145
  · exact certificate_sound certificate_1129 (by omega) h1129
  by_cases h1145 : p < 1161
  · exact certificate_sound certificate_1145 (by omega) h1145
  by_cases h1161 : p < 1177
  · exact certificate_sound certificate_1161 (by omega) h1161
  by_cases h1177 : p < 1193
  · exact certificate_sound certificate_1177 (by omega) h1177
  by_cases h1193 : p < 1209
  · exact certificate_sound certificate_1193 (by omega) h1193
  by_cases h1209 : p < 1225
  · exact certificate_sound certificate_1209 (by omega) h1209
  by_cases h1225 : p < 1241
  · exact certificate_sound certificate_1225 (by omega) h1225
  by_cases h1241 : p < 1257
  · exact certificate_sound certificate_1241 (by omega) h1241
  by_cases h1257 : p < 1273
  · exact certificate_sound certificate_1257 (by omega) h1257
  by_cases h1273 : p < 1289
  · exact certificate_sound certificate_1273 (by omega) h1273
  by_cases h1289 : p < 1305
  · exact certificate_sound certificate_1289 (by omega) h1289
  by_cases h1305 : p < 1321
  · exact certificate_sound certificate_1305 (by omega) h1305
  by_cases h1321 : p < 1337
  · exact certificate_sound certificate_1321 (by omega) h1321
  by_cases h1337 : p < 1353
  · exact certificate_sound certificate_1337 (by omega) h1337
  by_cases h1353 : p < 1369
  · exact certificate_sound certificate_1353 (by omega) h1353
  by_cases h1369 : p < 1385
  · exact certificate_sound certificate_1369 (by omega) h1369
  by_cases h1385 : p < 1401
  · exact certificate_sound certificate_1385 (by omega) h1385
  by_cases h1401 : p < 1417
  · exact certificate_sound certificate_1401 (by omega) h1401
  by_cases h1417 : p < 1433
  · exact certificate_sound certificate_1417 (by omega) h1417
  by_cases h1433 : p < 1449
  · exact certificate_sound certificate_1433 (by omega) h1433
  by_cases h1449 : p < 1465
  · exact certificate_sound certificate_1449 (by omega) h1449
  by_cases h1465 : p < 1481
  · exact certificate_sound certificate_1465 (by omega) h1465
  by_cases h1481 : p < 1497
  · exact certificate_sound certificate_1481 (by omega) h1481
  by_cases h1497 : p < 1513
  · exact certificate_sound certificate_1497 (by omega) h1497
  by_cases h1513 : p < 1529
  · exact certificate_sound certificate_1513 (by omega) h1513
  by_cases h1529 : p < 1545
  · exact certificate_sound certificate_1529 (by omega) h1529
  by_cases h1545 : p < 1561
  · exact certificate_sound certificate_1545 (by omega) h1545
  by_cases h1561 : p < 1577
  · exact certificate_sound certificate_1561 (by omega) h1561
  by_cases h1577 : p < 1593
  · exact certificate_sound certificate_1577 (by omega) h1577
  by_cases h1593 : p < 1609
  · exact certificate_sound certificate_1593 (by omega) h1593
  by_cases h1609 : p < 1625
  · exact certificate_sound certificate_1609 (by omega) h1609
  by_cases h1625 : p < 1641
  · exact certificate_sound certificate_1625 (by omega) h1625
  by_cases h1641 : p < 1657
  · exact certificate_sound certificate_1641 (by omega) h1641
  by_cases h1657 : p < 1673
  · exact certificate_sound certificate_1657 (by omega) h1657
  by_cases h1673 : p < 1689
  · exact certificate_sound certificate_1673 (by omega) h1673
  by_cases h1689 : p < 1705
  · exact certificate_sound certificate_1689 (by omega) h1689
  by_cases h1705 : p < 1721
  · exact certificate_sound certificate_1705 (by omega) h1705
  by_cases h1721 : p < 1737
  · exact certificate_sound certificate_1721 (by omega) h1721
  by_cases h1737 : p < 1753
  · exact certificate_sound certificate_1737 (by omega) h1737
  by_cases h1753 : p < 1769
  · exact certificate_sound certificate_1753 (by omega) h1753
  by_cases h1769 : p < 1785
  · exact certificate_sound certificate_1769 (by omega) h1769
  by_cases h1785 : p < 1801
  · exact certificate_sound certificate_1785 (by omega) h1785
  by_cases h1801 : p < 1817
  · exact certificate_sound certificate_1801 (by omega) h1801
  by_cases h1817 : p < 1833
  · exact certificate_sound certificate_1817 (by omega) h1817
  by_cases h1833 : p < 1849
  · exact certificate_sound certificate_1833 (by omega) h1833
  by_cases h1849 : p < 1865
  · exact certificate_sound certificate_1849 (by omega) h1849
  by_cases h1865 : p < 1881
  · exact certificate_sound certificate_1865 (by omega) h1865
  by_cases h1881 : p < 1897
  · exact certificate_sound certificate_1881 (by omega) h1881
  by_cases h1897 : p < 1913
  · exact certificate_sound certificate_1897 (by omega) h1897
  by_cases h1913 : p < 1929
  · exact certificate_sound certificate_1913 (by omega) h1913
  by_cases h1929 : p < 1945
  · exact certificate_sound certificate_1929 (by omega) h1929
  by_cases h1945 : p < 1961
  · exact certificate_sound certificate_1945 (by omega) h1945
  by_cases h1961 : p < 1977
  · exact certificate_sound certificate_1961 (by omega) h1961
  by_cases h1977 : p < 1993
  · exact certificate_sound certificate_1977 (by omega) h1977
  exact certificate_sound certificate_1993 (by omega) (by omega)


end KurepaLeftFactorialDag.KurepaPrimeShard2

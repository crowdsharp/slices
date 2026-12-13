import CarmichaelTotientDag.Specs

namespace CarmichaelTotientDag.PowersOfTwoAndPrefix1000Eliminator
open CarmichaelTotientDag.Specs

private def firstFactorAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, k =>
    if n < k * k then n
    else if k ∣ n then k
    else firstFactorAux n fuel (k + 2)

private theorem firstFactorAux_eq (n fuel k : ℕ)
    (h : n < (k + 2 * fuel) * (k + 2 * fuel)) :
    firstFactorAux n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero =>
    rw [firstFactorAux, Nat.minFacAux]
    have hlt : n < k * k := by simpa using h
    rw [if_pos hlt]
  | succ fuel ih =>
    rw [firstFactorAux, Nat.minFacAux]
    by_cases hlt : n < k * k
    · simp [hlt]
    by_cases hdvd : k ∣ n
    · simp [hlt, hdvd]
    · simp [hlt, hdvd]
      apply ih
      have heq : k + 2 + 2 * fuel = k + 2 * (fuel + 1) := by omega
      simpa only [heq] using h

private def firstFactor (n : ℕ) : ℕ :=
  if 2 ∣ n then 2 else firstFactorAux n n 3

private theorem firstFactor_eq (n : ℕ) : firstFactor n = n.minFac := by
  rw [firstFactor, Nat.minFac_eq]
  split
  · rfl
  · apply firstFactorAux_eq
    have hlo : n < 3 + 2 * n := by omega
    have hhi : (3 + 2 * n) * 1 ≤ (3 + 2 * n) * (3 + 2 * n) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.mul_one] at hhi
    exact hlo.trans_le hhi
private def phiAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    if n ≤ 1 then n else
      let p := firstFactor n
      let m := n / p
      if m % p = 0 then p * phiAux fuel m else (p - 1) * phiAux fuel m

private theorem phiAux_eq (fuel n : ℕ) (hle : n ≤ fuel) :
    phiAux fuel n = n.totient := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [phiAux]
  | succ fuel ih =>
    rw [phiAux]
    split
    next h =>
      have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl <;> simp
    next h =>
      simp only [firstFactor_eq]
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let m := n / p
      have hmul : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm : m ≤ fuel := by
        have hlt : m < n := Nat.div_lt_self (by omega) hp.one_lt
        omega
      have ihm := ih m hm
      change (if m % p = 0 then p * phiAux fuel m else (p - 1) * phiAux fuel m) = _
      rw [ihm]
      split
      · rename_i hd
        have hpd : p ∣ m := Nat.dvd_of_mod_eq_zero hd
        rw [← hmul, Nat.totient_mul_of_dvd hpd]
      · rename_i hd
        have hpd : ¬ p ∣ m := fun hp' => hd (Nat.mod_eq_zero_of_dvd hp')
        rw [← hmul, Nat.totient_mul_of_prime_of_not_dvd hp hpd]

private def verifyPartners (n : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => (n != m) && (0 < m) && (phiAux n n == phiAux m m) &&
      verifyPartners (n + 1) ms

private theorem verifyPartners_sound (ms : List ℕ) (start n : ℕ)
    (h : verifyPartners start ms = true) (hlo : start ≤ n) (hhi : n < start + ms.length) :
    HasTotientPartner n := by
  induction ms generalizing start with
  | nil => simp at hhi; omega
  | cons m ms ih =>
    simp only [verifyPartners, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at h
    by_cases hs : n = start
    · subst n
      obtain ⟨⟨⟨hne, hm⟩, hphi⟩, _⟩ := h
      rw [phiAux_eq _ _ le_rfl, phiAux_eq _ _ le_rfl] at hphi
      exact ⟨m, hne.symm, hm, hphi.symm⟩
    · exact ih (start + 1) h.2 (by omega) (by simp at hhi; omega)

private theorem powers (k : ℕ) : HasTotientPartner (2 ^ k) := by
  cases k with
  | zero => exact ⟨2, by decide, by decide, by decide⟩
  | succ k =>
    cases k with
    | zero => exact ⟨1, by decide, by decide, by decide⟩
    | succ k =>
      have hcp : Nat.Coprime 3 (2 ^ (k + 1)) :=
        (show Nat.Coprime 3 2 by decide).pow_right _
      have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
      refine ⟨3 * 2 ^ (k + 1), ?_, by omega, ?_⟩
      · rw [pow_succ]
        omega
      · rw [Nat.totient_mul hcp, Nat.totient_prime_pow_succ Nat.prime_two,
          Nat.totient_prime_pow_succ Nat.prime_two]
        have h3 : Nat.totient 3 = 2 := by decide
        rw [h3, pow_succ]
        simp [Nat.mul_comm]

private def witnesses0 : List ℕ :=
  [2, 1, 4, 3, 8, 3, 9, 5, 7, 5, 22, 5, 21, 7, 16, 15,
   32, 7, 27, 15, 13, 11, 46, 15, 33, 13, 19, 13, 58, 15, 62, 17,
   25, 17, 39, 13, 57, 19, 35, 17, 55, 13, 49, 25, 35, 23, 94, 17,
   43, 25, 64, 35, 106, 19, 41, 35, 37, 29, 118, 17, 77, 31, 37, 51,
   104, 25, 134, 51, 92, 35, 142, 35, 91, 37, 41, 37, 61, 35, 158, 51,
   162, 41, 166, 35, 128, 43, 116, 41, 115, 35, 73, 69, 61, 47, 73, 51,
   119, 43, 61, 41]

set_option maxRecDepth 4096 in
private theorem checked0 : verifyPartners 1 witnesses0 = true := rfl

private def witnesses1 : List ℕ :=
  [125, 51, 206, 65, 65, 53, 214, 37, 133, 41, 73, 65, 145, 37, 89, 87,
   73, 59, 97, 51, 242, 61, 164, 61, 101, 37, 254, 85, 147, 65, 262, 41,
   109, 67, 73, 85, 274, 69, 278, 65, 188, 71, 155, 65, 113, 73, 129, 73,
   298, 41, 302, 73, 97, 61, 143, 65, 169, 79, 212, 85, 201, 81, 243, 123,
   123, 83, 334, 65, 157, 85, 109, 129, 346, 87, 143, 123, 236, 89, 358, 65,
   209, 73, 143, 89, 219, 61, 205, 141, 109, 73, 382, 85, 221, 97, 97, 129,
   394, 61, 398, 123]

set_option maxRecDepth 4096 in
private theorem checked1 : verifyPartners 101 witnesses1 = true := rfl

private def witnesses2 : List ℕ :=
  [161, 101, 215, 85, 187, 103, 161, 97, 181, 65, 422, 159, 284, 107, 203, 73,
   181, 109, 185, 123, 193, 73, 446, 97, 143, 113, 454, 73, 458, 89, 143, 113,
   295, 73, 376, 177, 157, 97, 478, 85, 287, 121, 163, 143, 203, 123, 259, 143,
   332, 101, 502, 73, 363, 127, 256, 255, 512, 129, 247, 97, 203, 131, 526, 123,
   424, 109, 345, 161, 538, 73, 542, 255, 185, 137, 303, 89, 329, 139, 181, 97,
   319, 141, 566, 213, 185, 143, 241, 97, 411, 113, 193, 185, 586, 129, 233, 185,
   181, 149, 335, 123]

set_option maxRecDepth 4096 in
private theorem checked2 : verifyPartners 201 witnesses2 = true := rfl

private def witnesses3 : List ℕ :=
  [381, 151, 275, 185, 241, 97, 614, 143, 412, 143, 622, 97, 371, 157, 185, 157,
   634, 159, 281, 255, 428, 161, 365, 109, 241, 163, 247, 187, 277, 123, 662, 249,
   247, 167, 299, 97, 377, 157, 435, 255, 453, 109, 686, 203, 267, 173, 694, 113,
   413, 143, 247, 187, 391, 177, 281, 267, 193, 179, 718, 97, 722, 181, 253, 185,
   323, 143, 734, 267, 241, 185, 313, 143, 746, 187, 275, 235, 337, 109, 758, 185,
   301, 191, 766, 255, 241, 193, 301, 193, 778, 97, 353, 203, 524, 197, 313, 143,
   437, 199, 247, 187]

set_option maxRecDepth 4096 in
private theorem checked3 : verifyPartners 301 witnesses3 = true := rfl

private def witnesses4 : List ℕ :=
  [451, 161, 407, 275, 247, 203, 403, 255, 515, 187, 289, 309, 349, 161, 664, 193,
   277, 181, 838, 97, 473, 211, 277, 265, 561, 213, 403, 321, 241, 203, 862, 185,
   481, 181, 339, 247, 397, 185, 878, 187, 301, 193, 886, 185, 353, 223, 596, 193,
   493, 143, 401, 339, 341, 227, 323, 185, 687, 229, 323, 267, 517, 143, 926, 339,
   241, 233, 934, 185, 397, 235, 313, 233, 421, 157, 403, 193, 313, 239, 958, 255,
   433, 241, 299, 253, 579, 163, 729, 241, 513, 203, 982, 187, 449, 247, 241, 241,
   421, 249, 998, 275]

set_option maxRecDepth 4096 in
private theorem checked4 : verifyPartners 401 witnesses4 = true := rfl

private def witnesses5 : List ℕ :=
  [668, 251, 1006, 185, 401, 253, 313, 301, 1018, 255, 433, 257, 489, 257, 409, 203,
   461, 247, 692, 193, 583, 203, 1046, 393, 241, 263, 533, 187, 1058, 265, 349, 247,
   527, 267, 856, 299, 716, 269, 421, 185, 589, 271, 403, 257, 433, 185, 1094, 289,
   403, 275, 559, 267, 711, 277, 323, 277, 1114, 181, 551, 193, 425, 281, 1126, 235,
   449, 283, 489, 281, 1138, 185, 1142, 241, 764, 241, 605, 193, 629, 289, 485, 339,
   747, 193, 521, 323, 323, 293, 1174, 203, 541, 233, 788, 323, 745, 181, 485, 447,
   397, 299, 1198, 187]

set_option maxRecDepth 4096 in
private theorem checked5 : verifyPartners 501 witnesses5 = true := rfl

private def witnesses6 : List ℕ :=
  [671, 301, 397, 341, 575, 275, 1214, 323, 337, 241, 695, 193, 721, 307, 425, 241,
   667, 309, 1238, 241, 397, 311, 801, 193, 753, 313, 403, 313, 577, 185, 1262, 313,
   421, 317, 551, 265, 551, 281, 421, 257, 697, 321, 1286, 299, 337, 323, 1294, 247,
   1298, 241, 403, 489, 1306, 247, 521, 425, 433, 277, 1318, 187, 713, 331, 485, 415,
   433, 247, 617, 501, 892, 299, 601, 193, 731, 337, 403, 313, 1354, 339, 577, 257,
   908, 341, 1366, 247, 867, 343, 457, 337, 785, 267, 1382, 519, 403, 347, 611, 339,
   641, 349, 885, 241]

set_option maxRecDepth 4096 in
private theorem checked6 : verifyPartners 601 witnesses6 = true := rfl

private def witnesses7 : List ℕ :=
  [781, 247, 763, 425, 752, 353, 601, 233, 1418, 281, 553, 353, 661, 193, 527, 537,
   956, 359, 1438, 193, 613, 361, 527, 403, 843, 253, 1454, 323, 487, 323, 673, 241,
   1101, 367, 337, 353, 661, 241, 1478, 323, 433, 313, 1486, 241, 593, 373, 581, 425,
   963, 275, 1502, 705, 625, 337, 601, 247, 817, 379, 575, 323, 955, 301, 703, 573,
   485, 383, 1047, 257, 965, 241, 1024, 485, 1546, 301, 601, 485, 433, 389, 793, 193,
   701, 353, 551, 337, 689, 393, 1574, 591, 1052, 313, 673, 241, 779, 397, 848, 397,
   1594, 247, 1504, 425]

set_option maxRecDepth 4096 in
private theorem checked7 : verifyPartners 701 witnesses7 = true := rfl

private def witnesses8 : List ℕ :=
  [623, 401, 779, 299, 623, 403, 1076, 401, 1618, 247, 1622, 337, 541, 403, 703, 257,
   757, 409, 433, 425, 913, 289, 1646, 409, 401, 349, 1654, 299, 893, 415, 611, 485,
   673, 277, 1336, 403, 541, 419, 1678, 193, 1682, 421, 725, 421, 689, 277, 661, 795,
   1132, 425, 871, 281, 1706, 403, 433, 535, 1714, 241, 1718, 337, 527, 431, 1726, 323,
   1384, 433, 685, 403, 917, 339, 851, 433, 577, 397, 601, 323, 1317, 439, 1172, 425,
   943, 301, 1766, 485, 699, 443, 1774, 323, 757, 353, 541, 669, 829, 447, 1432, 485,
   623, 449, 923, 241]

set_option maxRecDepth 4096 in
private theorem checked8 : verifyPartners 801 witnesses8 = true := rfl

private def witnesses9 : List ℕ :=
  [1696, 401, 551, 449, 779, 341, 1814, 681, 601, 323, 1822, 323, 821, 457, 527, 457,
   869, 323, 1838, 353, 613, 461, 899, 241, 779, 463, 613, 449, 1003, 241, 757, 699,
   1244, 467, 641, 323, 1007, 397, 689, 705, 1882, 313, 881, 699, 433, 421, 1894, 313,
   1235, 403, 1268, 485, 1195, 313, 761, 717, 725, 479, 1227, 257, 1922, 433, 749, 527,
   769, 299, 1934, 575, 577, 485, 1942, 489, 829, 487, 527, 527, 1954, 489, 881, 337,
   703, 491, 1966, 425, 1576, 449, 611, 433, 1127, 241, 1982, 527, 661, 421, 851, 415,
   1169, 499, 703, 401]

set_option maxRecDepth 4096 in
private theorem checked9 : verifyPartners 901 witnesses9 = true := rfl

theorem powers_two_prefix_1000_totient_ok : PowersOfTwoAndPrefix1000EliminatorSpec := by
  refine ⟨powers, ?_⟩
  intro n hlo hhi
  by_cases hb0 : n ≤ 100
  · exact verifyPartners_sound witnesses0 1 n checked0 (by omega) (by change n < 101; omega)
  by_cases hb1 : n ≤ 200
  · exact verifyPartners_sound witnesses1 101 n checked1 (by omega) (by change n < 201; omega)
  by_cases hb2 : n ≤ 300
  · exact verifyPartners_sound witnesses2 201 n checked2 (by omega) (by change n < 301; omega)
  by_cases hb3 : n ≤ 400
  · exact verifyPartners_sound witnesses3 301 n checked3 (by omega) (by change n < 401; omega)
  by_cases hb4 : n ≤ 500
  · exact verifyPartners_sound witnesses4 401 n checked4 (by omega) (by change n < 501; omega)
  by_cases hb5 : n ≤ 600
  · exact verifyPartners_sound witnesses5 501 n checked5 (by omega) (by change n < 601; omega)
  by_cases hb6 : n ≤ 700
  · exact verifyPartners_sound witnesses6 601 n checked6 (by omega) (by change n < 701; omega)
  by_cases hb7 : n ≤ 800
  · exact verifyPartners_sound witnesses7 701 n checked7 (by omega) (by change n < 801; omega)
  by_cases hb8 : n ≤ 900
  · exact verifyPartners_sound witnesses8 801 n checked8 (by omega) (by change n < 901; omega)
  exact verifyPartners_sound witnesses9 901 n checked9 (by omega) (by change n < 1001; omega)

end CarmichaelTotientDag.PowersOfTwoAndPrefix1000Eliminator

#print axioms CarmichaelTotientDag.PowersOfTwoAndPrefix1000Eliminator.powers_two_prefix_1000_totient_ok

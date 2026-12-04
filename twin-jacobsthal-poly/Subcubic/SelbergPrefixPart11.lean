import Subcubic.SelbergPrefixPart09

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_11 :
    selbergScaledBlock 100000000 1600 32 = 876280 ∧
    selbergScaledBlock 100000000 1632 32 = 1155883 ∧
    selbergScaledBlock 100000000 1664 18 = 442269 ∧
    selbergScaledBlock 100000000 1682 14 = 466654 ∧
    selbergScaledBlock 100000000 1696 32 = 803973 ∧
    selbergScaledBlock 100000000 1728 32 = 980602 ∧
    selbergScaledBlock 100000000 1760 32 = 944023 ∧
    selbergScaledBlock 100000000 1792 32 = 789427 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1601 : selbergScaledTerm 100000000 1601 = 62500 := by
      rw [selbergScaledTerm_of_factors _ _ [1601] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1602 : selbergScaledTerm 100000000 1602 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1603 : selbergScaledTerm 100000000 1603 = 73099 := by
      rw [selbergScaledTerm_of_factors _ _ [7,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1604 : selbergScaledTerm 100000000 1604 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1605 : selbergScaledTerm 100000000 1605 = 117924 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1606 : selbergScaledTerm 100000000 1606 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1607 : selbergScaledTerm 100000000 1607 = 62266 := by
      rw [selbergScaledTerm_of_factors _ _ [1607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1608 : selbergScaledTerm 100000000 1608 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1609 : selbergScaledTerm 100000000 1609 = 62189 := by
      rw [selbergScaledTerm_of_factors _ _ [1609] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1610 : selbergScaledTerm 100000000 1610 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1611 : selbergScaledTerm 100000000 1611 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1612 : selbergScaledTerm 100000000 1612 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1613 : selbergScaledTerm 100000000 1613 = 62034 := by
      rw [selbergScaledTerm_of_factors _ _ [1613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1614 : selbergScaledTerm 100000000 1614 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1615 : selbergScaledTerm 100000000 1615 = 86805 := by
      rw [selbergScaledTerm_of_factors _ _ [5,17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1616 : selbergScaledTerm 100000000 1616 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1617 : selbergScaledTerm 100000000 1617 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1618 : selbergScaledTerm 100000000 1618 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1619 : selbergScaledTerm 100000000 1619 = 61804 := by
      rw [selbergScaledTerm_of_factors _ _ [1619] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1620 : selbergScaledTerm 100000000 1620 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1621 : selbergScaledTerm 100000000 1621 = 61728 := by
      rw [selbergScaledTerm_of_factors _ _ [1621] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1622 : selbergScaledTerm 100000000 1622 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1623 : selbergScaledTerm 100000000 1623 = 92592 := by
      rw [selbergScaledTerm_of_factors _ _ [3,541] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1624 : selbergScaledTerm 100000000 1624 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1625 : selbergScaledTerm 100000000 1625 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1626 : selbergScaledTerm 100000000 1626 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1627 : selbergScaledTerm 100000000 1627 = 61500 := by
      rw [selbergScaledTerm_of_factors _ _ [1627] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1628 : selbergScaledTerm 100000000 1628 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1629 : selbergScaledTerm 100000000 1629 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1630 : selbergScaledTerm 100000000 1630 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1631 : selbergScaledTerm 100000000 1631 = 71839 := by
      rw [selbergScaledTerm_of_factors _ _ [7,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1632 : selbergScaledTerm 100000000 1632 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1600 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1600 1 = 62500 := selbergScaledBlock_step b0 h1601
    have b2 : selbergScaledBlock 100000000 1600 2 = 62500 := selbergScaledBlock_step b1 h1602
    have b3 : selbergScaledBlock 100000000 1600 3 = 135599 := selbergScaledBlock_step b2 h1603
    have b4 : selbergScaledBlock 100000000 1600 4 = 135599 := selbergScaledBlock_step b3 h1604
    have b5 : selbergScaledBlock 100000000 1600 5 = 253523 := selbergScaledBlock_step b4 h1605
    have b6 : selbergScaledBlock 100000000 1600 6 = 253523 := selbergScaledBlock_step b5 h1606
    have b7 : selbergScaledBlock 100000000 1600 7 = 315789 := selbergScaledBlock_step b6 h1607
    have b8 : selbergScaledBlock 100000000 1600 8 = 315789 := selbergScaledBlock_step b7 h1608
    have b9 : selbergScaledBlock 100000000 1600 9 = 377978 := selbergScaledBlock_step b8 h1609
    have b10 : selbergScaledBlock 100000000 1600 10 = 377978 := selbergScaledBlock_step b9 h1610
    have b11 : selbergScaledBlock 100000000 1600 11 = 377978 := selbergScaledBlock_step b10 h1611
    have b12 : selbergScaledBlock 100000000 1600 12 = 377978 := selbergScaledBlock_step b11 h1612
    have b13 : selbergScaledBlock 100000000 1600 13 = 440012 := selbergScaledBlock_step b12 h1613
    have b14 : selbergScaledBlock 100000000 1600 14 = 440012 := selbergScaledBlock_step b13 h1614
    have b15 : selbergScaledBlock 100000000 1600 15 = 526817 := selbergScaledBlock_step b14 h1615
    have b16 : selbergScaledBlock 100000000 1600 16 = 526817 := selbergScaledBlock_step b15 h1616
    have b17 : selbergScaledBlock 100000000 1600 17 = 526817 := selbergScaledBlock_step b16 h1617
    have b18 : selbergScaledBlock 100000000 1600 18 = 526817 := selbergScaledBlock_step b17 h1618
    have b19 : selbergScaledBlock 100000000 1600 19 = 588621 := selbergScaledBlock_step b18 h1619
    have b20 : selbergScaledBlock 100000000 1600 20 = 588621 := selbergScaledBlock_step b19 h1620
    have b21 : selbergScaledBlock 100000000 1600 21 = 650349 := selbergScaledBlock_step b20 h1621
    have b22 : selbergScaledBlock 100000000 1600 22 = 650349 := selbergScaledBlock_step b21 h1622
    have b23 : selbergScaledBlock 100000000 1600 23 = 742941 := selbergScaledBlock_step b22 h1623
    have b24 : selbergScaledBlock 100000000 1600 24 = 742941 := selbergScaledBlock_step b23 h1624
    have b25 : selbergScaledBlock 100000000 1600 25 = 742941 := selbergScaledBlock_step b24 h1625
    have b26 : selbergScaledBlock 100000000 1600 26 = 742941 := selbergScaledBlock_step b25 h1626
    have b27 : selbergScaledBlock 100000000 1600 27 = 804441 := selbergScaledBlock_step b26 h1627
    have b28 : selbergScaledBlock 100000000 1600 28 = 804441 := selbergScaledBlock_step b27 h1628
    have b29 : selbergScaledBlock 100000000 1600 29 = 804441 := selbergScaledBlock_step b28 h1629
    have b30 : selbergScaledBlock 100000000 1600 30 = 804441 := selbergScaledBlock_step b29 h1630
    have b31 : selbergScaledBlock 100000000 1600 31 = 876280 := selbergScaledBlock_step b30 h1631
    have b32 : selbergScaledBlock 100000000 1600 32 = 876280 := selbergScaledBlock_step b31 h1632
    exact b32
  ·
    have h1633 : selbergScaledTerm 100000000 1633 = 64935 := by
      rw [selbergScaledTerm_of_factors _ _ [23,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1634 : selbergScaledTerm 100000000 1634 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1635 : selbergScaledTerm 100000000 1635 = 115740 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1636 : selbergScaledTerm 100000000 1636 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1637 : selbergScaledTerm 100000000 1637 = 61124 := by
      rw [selbergScaledTerm_of_factors _ _ [1637] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1638 : selbergScaledTerm 100000000 1638 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1639 : selbergScaledTerm 100000000 1639 = 67567 := by
      rw [selbergScaledTerm_of_factors _ _ [11,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1640 : selbergScaledTerm 100000000 1640 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1641 : selbergScaledTerm 100000000 1641 = 91575 := by
      rw [selbergScaledTerm_of_factors _ _ [3,547] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1642 : selbergScaledTerm 100000000 1642 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1643 : selbergScaledTerm 100000000 1643 = 64102 := by
      rw [selbergScaledTerm_of_factors _ _ [31,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1644 : selbergScaledTerm 100000000 1644 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1645 : selbergScaledTerm 100000000 1645 = 90579 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1646 : selbergScaledTerm 100000000 1646 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1647 : selbergScaledTerm 100000000 1647 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1648 : selbergScaledTerm 100000000 1648 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1649 : selbergScaledTerm 100000000 1649 = 65104 := by
      rw [selbergScaledTerm_of_factors _ _ [17,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1650 : selbergScaledTerm 100000000 1650 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1651 : selbergScaledTerm 100000000 1651 = 66137 := by
      rw [selbergScaledTerm_of_factors _ _ [13,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1652 : selbergScaledTerm 100000000 1652 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1653 : selbergScaledTerm 100000000 1653 = 99206 := by
      rw [selbergScaledTerm_of_factors _ _ [3,19,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1654 : selbergScaledTerm 100000000 1654 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1655 : selbergScaledTerm 100000000 1655 = 75757 := by
      rw [selbergScaledTerm_of_factors _ _ [5,331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1656 : selbergScaledTerm 100000000 1656 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1657 : selbergScaledTerm 100000000 1657 = 60386 := by
      rw [selbergScaledTerm_of_factors _ _ [1657] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1658 : selbergScaledTerm 100000000 1658 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1659 : selbergScaledTerm 100000000 1659 = 106837 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1660 : selbergScaledTerm 100000000 1660 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1661 : selbergScaledTerm 100000000 1661 = 66666 := by
      rw [selbergScaledTerm_of_factors _ _ [11,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1662 : selbergScaledTerm 100000000 1662 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1663 : selbergScaledTerm 100000000 1663 = 60168 := by
      rw [selbergScaledTerm_of_factors _ _ [1663] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1664 : selbergScaledTerm 100000000 1664 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1632 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1632 1 = 64935 := selbergScaledBlock_step b0 h1633
    have b2 : selbergScaledBlock 100000000 1632 2 = 64935 := selbergScaledBlock_step b1 h1634
    have b3 : selbergScaledBlock 100000000 1632 3 = 180675 := selbergScaledBlock_step b2 h1635
    have b4 : selbergScaledBlock 100000000 1632 4 = 180675 := selbergScaledBlock_step b3 h1636
    have b5 : selbergScaledBlock 100000000 1632 5 = 241799 := selbergScaledBlock_step b4 h1637
    have b6 : selbergScaledBlock 100000000 1632 6 = 241799 := selbergScaledBlock_step b5 h1638
    have b7 : selbergScaledBlock 100000000 1632 7 = 309366 := selbergScaledBlock_step b6 h1639
    have b8 : selbergScaledBlock 100000000 1632 8 = 309366 := selbergScaledBlock_step b7 h1640
    have b9 : selbergScaledBlock 100000000 1632 9 = 400941 := selbergScaledBlock_step b8 h1641
    have b10 : selbergScaledBlock 100000000 1632 10 = 400941 := selbergScaledBlock_step b9 h1642
    have b11 : selbergScaledBlock 100000000 1632 11 = 465043 := selbergScaledBlock_step b10 h1643
    have b12 : selbergScaledBlock 100000000 1632 12 = 465043 := selbergScaledBlock_step b11 h1644
    have b13 : selbergScaledBlock 100000000 1632 13 = 555622 := selbergScaledBlock_step b12 h1645
    have b14 : selbergScaledBlock 100000000 1632 14 = 555622 := selbergScaledBlock_step b13 h1646
    have b15 : selbergScaledBlock 100000000 1632 15 = 555622 := selbergScaledBlock_step b14 h1647
    have b16 : selbergScaledBlock 100000000 1632 16 = 555622 := selbergScaledBlock_step b15 h1648
    have b17 : selbergScaledBlock 100000000 1632 17 = 620726 := selbergScaledBlock_step b16 h1649
    have b18 : selbergScaledBlock 100000000 1632 18 = 620726 := selbergScaledBlock_step b17 h1650
    have b19 : selbergScaledBlock 100000000 1632 19 = 686863 := selbergScaledBlock_step b18 h1651
    have b20 : selbergScaledBlock 100000000 1632 20 = 686863 := selbergScaledBlock_step b19 h1652
    have b21 : selbergScaledBlock 100000000 1632 21 = 786069 := selbergScaledBlock_step b20 h1653
    have b22 : selbergScaledBlock 100000000 1632 22 = 786069 := selbergScaledBlock_step b21 h1654
    have b23 : selbergScaledBlock 100000000 1632 23 = 861826 := selbergScaledBlock_step b22 h1655
    have b24 : selbergScaledBlock 100000000 1632 24 = 861826 := selbergScaledBlock_step b23 h1656
    have b25 : selbergScaledBlock 100000000 1632 25 = 922212 := selbergScaledBlock_step b24 h1657
    have b26 : selbergScaledBlock 100000000 1632 26 = 922212 := selbergScaledBlock_step b25 h1658
    have b27 : selbergScaledBlock 100000000 1632 27 = 1029049 := selbergScaledBlock_step b26 h1659
    have b28 : selbergScaledBlock 100000000 1632 28 = 1029049 := selbergScaledBlock_step b27 h1660
    have b29 : selbergScaledBlock 100000000 1632 29 = 1095715 := selbergScaledBlock_step b28 h1661
    have b30 : selbergScaledBlock 100000000 1632 30 = 1095715 := selbergScaledBlock_step b29 h1662
    have b31 : selbergScaledBlock 100000000 1632 31 = 1155883 := selbergScaledBlock_step b30 h1663
    have b32 : selbergScaledBlock 100000000 1632 32 = 1155883 := selbergScaledBlock_step b31 h1664
    exact b32
  ·
    have h1665 : selbergScaledTerm 100000000 1665 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1666 : selbergScaledTerm 100000000 1666 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1667 : selbergScaledTerm 100000000 1667 = 60024 := by
      rw [selbergScaledTerm_of_factors _ _ [1667] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1668 : selbergScaledTerm 100000000 1668 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1669 : selbergScaledTerm 100000000 1669 = 59952 := by
      rw [selbergScaledTerm_of_factors _ _ [1669] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1670 : selbergScaledTerm 100000000 1670 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1671 : selbergScaledTerm 100000000 1671 = 89928 := by
      rw [selbergScaledTerm_of_factors _ _ [3,557] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1672 : selbergScaledTerm 100000000 1672 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1673 : selbergScaledTerm 100000000 1673 = 70028 := by
      rw [selbergScaledTerm_of_factors _ _ [7,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1674 : selbergScaledTerm 100000000 1674 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1675 : selbergScaledTerm 100000000 1675 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1676 : selbergScaledTerm 100000000 1676 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1677 : selbergScaledTerm 100000000 1677 = 99206 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1678 : selbergScaledTerm 100000000 1678 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1679 : selbergScaledTerm 100000000 1679 = 63131 := by
      rw [selbergScaledTerm_of_factors _ _ [23,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1680 : selbergScaledTerm 100000000 1680 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1681 : selbergScaledTerm 100000000 1681 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [41,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1682 : selbergScaledTerm 100000000 1682 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1664 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1664 1 = 0 := selbergScaledBlock_step b0 h1665
    have b2 : selbergScaledBlock 100000000 1664 2 = 0 := selbergScaledBlock_step b1 h1666
    have b3 : selbergScaledBlock 100000000 1664 3 = 60024 := selbergScaledBlock_step b2 h1667
    have b4 : selbergScaledBlock 100000000 1664 4 = 60024 := selbergScaledBlock_step b3 h1668
    have b5 : selbergScaledBlock 100000000 1664 5 = 119976 := selbergScaledBlock_step b4 h1669
    have b6 : selbergScaledBlock 100000000 1664 6 = 119976 := selbergScaledBlock_step b5 h1670
    have b7 : selbergScaledBlock 100000000 1664 7 = 209904 := selbergScaledBlock_step b6 h1671
    have b8 : selbergScaledBlock 100000000 1664 8 = 209904 := selbergScaledBlock_step b7 h1672
    have b9 : selbergScaledBlock 100000000 1664 9 = 279932 := selbergScaledBlock_step b8 h1673
    have b10 : selbergScaledBlock 100000000 1664 10 = 279932 := selbergScaledBlock_step b9 h1674
    have b11 : selbergScaledBlock 100000000 1664 11 = 279932 := selbergScaledBlock_step b10 h1675
    have b12 : selbergScaledBlock 100000000 1664 12 = 279932 := selbergScaledBlock_step b11 h1676
    have b13 : selbergScaledBlock 100000000 1664 13 = 379138 := selbergScaledBlock_step b12 h1677
    have b14 : selbergScaledBlock 100000000 1664 14 = 379138 := selbergScaledBlock_step b13 h1678
    have b15 : selbergScaledBlock 100000000 1664 15 = 442269 := selbergScaledBlock_step b14 h1679
    have b16 : selbergScaledBlock 100000000 1664 16 = 442269 := selbergScaledBlock_step b15 h1680
    have b17 : selbergScaledBlock 100000000 1664 17 = 442269 := selbergScaledBlock_step b16 h1681
    have b18 : selbergScaledBlock 100000000 1664 18 = 442269 := selbergScaledBlock_step b17 h1682
    exact b18
  ·
    have h1683 : selbergScaledTerm 100000000 1683 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1684 : selbergScaledTerm 100000000 1684 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1685 : selbergScaledTerm 100000000 1685 = 74404 := by
      rw [selbergScaledTerm_of_factors _ _ [5,337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1686 : selbergScaledTerm 100000000 1686 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1687 : selbergScaledTerm 100000000 1687 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [7,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1688 : selbergScaledTerm 100000000 1688 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1689 : selbergScaledTerm 100000000 1689 = 88967 := by
      rw [selbergScaledTerm_of_factors _ _ [3,563] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1690 : selbergScaledTerm 100000000 1690 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1691 : selbergScaledTerm 100000000 1691 = 63131 := by
      rw [selbergScaledTerm_of_factors _ _ [19,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1692 : selbergScaledTerm 100000000 1692 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1693 : selbergScaledTerm 100000000 1693 = 59101 := by
      rw [selbergScaledTerm_of_factors _ _ [1693] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1694 : selbergScaledTerm 100000000 1694 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1695 : selbergScaledTerm 100000000 1695 = 111607 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1696 : selbergScaledTerm 100000000 1696 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1682 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1682 1 = 0 := selbergScaledBlock_step b0 h1683
    have b2 : selbergScaledBlock 100000000 1682 2 = 0 := selbergScaledBlock_step b1 h1684
    have b3 : selbergScaledBlock 100000000 1682 3 = 74404 := selbergScaledBlock_step b2 h1685
    have b4 : selbergScaledBlock 100000000 1682 4 = 74404 := selbergScaledBlock_step b3 h1686
    have b5 : selbergScaledBlock 100000000 1682 5 = 143848 := selbergScaledBlock_step b4 h1687
    have b6 : selbergScaledBlock 100000000 1682 6 = 143848 := selbergScaledBlock_step b5 h1688
    have b7 : selbergScaledBlock 100000000 1682 7 = 232815 := selbergScaledBlock_step b6 h1689
    have b8 : selbergScaledBlock 100000000 1682 8 = 232815 := selbergScaledBlock_step b7 h1690
    have b9 : selbergScaledBlock 100000000 1682 9 = 295946 := selbergScaledBlock_step b8 h1691
    have b10 : selbergScaledBlock 100000000 1682 10 = 295946 := selbergScaledBlock_step b9 h1692
    have b11 : selbergScaledBlock 100000000 1682 11 = 355047 := selbergScaledBlock_step b10 h1693
    have b12 : selbergScaledBlock 100000000 1682 12 = 355047 := selbergScaledBlock_step b11 h1694
    have b13 : selbergScaledBlock 100000000 1682 13 = 466654 := selbergScaledBlock_step b12 h1695
    have b14 : selbergScaledBlock 100000000 1682 14 = 466654 := selbergScaledBlock_step b13 h1696
    exact b14
  ·
    have h1697 : selbergScaledTerm 100000000 1697 = 58962 := by
      rw [selbergScaledTerm_of_factors _ _ [1697] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1698 : selbergScaledTerm 100000000 1698 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1699 : selbergScaledTerm 100000000 1699 = 58892 := by
      rw [selbergScaledTerm_of_factors _ _ [1699] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1700 : selbergScaledTerm 100000000 1700 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1701 : selbergScaledTerm 100000000 1701 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,3,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1702 : selbergScaledTerm 100000000 1702 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1703 : selbergScaledTerm 100000000 1703 = 64102 := by
      rw [selbergScaledTerm_of_factors _ _ [13,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1704 : selbergScaledTerm 100000000 1704 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1705 : selbergScaledTerm 100000000 1705 = 83333 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1706 : selbergScaledTerm 100000000 1706 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1707 : selbergScaledTerm 100000000 1707 = 88028 := by
      rw [selbergScaledTerm_of_factors _ _ [3,569] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1708 : selbergScaledTerm 100000000 1708 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1709 : selbergScaledTerm 100000000 1709 = 58548 := by
      rw [selbergScaledTerm_of_factors _ _ [1709] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1710 : selbergScaledTerm 100000000 1710 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1711 : selbergScaledTerm 100000000 1711 = 61576 := by
      rw [selbergScaledTerm_of_factors _ _ [29,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1712 : selbergScaledTerm 100000000 1712 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1713 : selbergScaledTerm 100000000 1713 = 87719 := by
      rw [selbergScaledTerm_of_factors _ _ [3,571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1714 : selbergScaledTerm 100000000 1714 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1715 : selbergScaledTerm 100000000 1715 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1716 : selbergScaledTerm 100000000 1716 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1717 : selbergScaledTerm 100000000 1717 = 62500 := by
      rw [selbergScaledTerm_of_factors _ _ [17,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1718 : selbergScaledTerm 100000000 1718 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1719 : selbergScaledTerm 100000000 1719 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1720 : selbergScaledTerm 100000000 1720 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1721 : selbergScaledTerm 100000000 1721 = 58139 := by
      rw [selbergScaledTerm_of_factors _ _ [1721] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1722 : selbergScaledTerm 100000000 1722 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1723 : selbergScaledTerm 100000000 1723 = 58072 := by
      rw [selbergScaledTerm_of_factors _ _ [1723] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1724 : selbergScaledTerm 100000000 1724 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1725 : selbergScaledTerm 100000000 1725 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1726 : selbergScaledTerm 100000000 1726 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1727 : selbergScaledTerm 100000000 1727 = 64102 := by
      rw [selbergScaledTerm_of_factors _ _ [11,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1728 : selbergScaledTerm 100000000 1728 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1696 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1696 1 = 58962 := selbergScaledBlock_step b0 h1697
    have b2 : selbergScaledBlock 100000000 1696 2 = 58962 := selbergScaledBlock_step b1 h1698
    have b3 : selbergScaledBlock 100000000 1696 3 = 117854 := selbergScaledBlock_step b2 h1699
    have b4 : selbergScaledBlock 100000000 1696 4 = 117854 := selbergScaledBlock_step b3 h1700
    have b5 : selbergScaledBlock 100000000 1696 5 = 117854 := selbergScaledBlock_step b4 h1701
    have b6 : selbergScaledBlock 100000000 1696 6 = 117854 := selbergScaledBlock_step b5 h1702
    have b7 : selbergScaledBlock 100000000 1696 7 = 181956 := selbergScaledBlock_step b6 h1703
    have b8 : selbergScaledBlock 100000000 1696 8 = 181956 := selbergScaledBlock_step b7 h1704
    have b9 : selbergScaledBlock 100000000 1696 9 = 265289 := selbergScaledBlock_step b8 h1705
    have b10 : selbergScaledBlock 100000000 1696 10 = 265289 := selbergScaledBlock_step b9 h1706
    have b11 : selbergScaledBlock 100000000 1696 11 = 353317 := selbergScaledBlock_step b10 h1707
    have b12 : selbergScaledBlock 100000000 1696 12 = 353317 := selbergScaledBlock_step b11 h1708
    have b13 : selbergScaledBlock 100000000 1696 13 = 411865 := selbergScaledBlock_step b12 h1709
    have b14 : selbergScaledBlock 100000000 1696 14 = 411865 := selbergScaledBlock_step b13 h1710
    have b15 : selbergScaledBlock 100000000 1696 15 = 473441 := selbergScaledBlock_step b14 h1711
    have b16 : selbergScaledBlock 100000000 1696 16 = 473441 := selbergScaledBlock_step b15 h1712
    have b17 : selbergScaledBlock 100000000 1696 17 = 561160 := selbergScaledBlock_step b16 h1713
    have b18 : selbergScaledBlock 100000000 1696 18 = 561160 := selbergScaledBlock_step b17 h1714
    have b19 : selbergScaledBlock 100000000 1696 19 = 561160 := selbergScaledBlock_step b18 h1715
    have b20 : selbergScaledBlock 100000000 1696 20 = 561160 := selbergScaledBlock_step b19 h1716
    have b21 : selbergScaledBlock 100000000 1696 21 = 623660 := selbergScaledBlock_step b20 h1717
    have b22 : selbergScaledBlock 100000000 1696 22 = 623660 := selbergScaledBlock_step b21 h1718
    have b23 : selbergScaledBlock 100000000 1696 23 = 623660 := selbergScaledBlock_step b22 h1719
    have b24 : selbergScaledBlock 100000000 1696 24 = 623660 := selbergScaledBlock_step b23 h1720
    have b25 : selbergScaledBlock 100000000 1696 25 = 681799 := selbergScaledBlock_step b24 h1721
    have b26 : selbergScaledBlock 100000000 1696 26 = 681799 := selbergScaledBlock_step b25 h1722
    have b27 : selbergScaledBlock 100000000 1696 27 = 739871 := selbergScaledBlock_step b26 h1723
    have b28 : selbergScaledBlock 100000000 1696 28 = 739871 := selbergScaledBlock_step b27 h1724
    have b29 : selbergScaledBlock 100000000 1696 29 = 739871 := selbergScaledBlock_step b28 h1725
    have b30 : selbergScaledBlock 100000000 1696 30 = 739871 := selbergScaledBlock_step b29 h1726
    have b31 : selbergScaledBlock 100000000 1696 31 = 803973 := selbergScaledBlock_step b30 h1727
    have b32 : selbergScaledBlock 100000000 1696 32 = 803973 := selbergScaledBlock_step b31 h1728
    exact b32
  ·
    have h1729 : selbergScaledTerm 100000000 1729 = 77160 := by
      rw [selbergScaledTerm_of_factors _ _ [7,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1730 : selbergScaledTerm 100000000 1730 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1731 : selbergScaledTerm 100000000 1731 = 86805 := by
      rw [selbergScaledTerm_of_factors _ _ [3,577] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1732 : selbergScaledTerm 100000000 1732 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1733 : selbergScaledTerm 100000000 1733 = 57736 := by
      rw [selbergScaledTerm_of_factors _ _ [1733] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1734 : selbergScaledTerm 100000000 1734 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1735 : selbergScaledTerm 100000000 1735 = 72254 := by
      rw [selbergScaledTerm_of_factors _ _ [5,347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1736 : selbergScaledTerm 100000000 1736 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1737 : selbergScaledTerm 100000000 1737 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1738 : selbergScaledTerm 100000000 1738 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1739 : selbergScaledTerm 100000000 1739 = 60386 := by
      rw [selbergScaledTerm_of_factors _ _ [37,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1740 : selbergScaledTerm 100000000 1740 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1741 : selbergScaledTerm 100000000 1741 = 57471 := by
      rw [selbergScaledTerm_of_factors _ _ [1741] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1742 : selbergScaledTerm 100000000 1742 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1743 : selbergScaledTerm 100000000 1743 = 101626 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1744 : selbergScaledTerm 100000000 1744 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1745 : selbergScaledTerm 100000000 1745 = 71839 := by
      rw [selbergScaledTerm_of_factors _ _ [5,349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1746 : selbergScaledTerm 100000000 1746 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1747 : selbergScaledTerm 100000000 1747 = 57273 := by
      rw [selbergScaledTerm_of_factors _ _ [1747] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1748 : selbergScaledTerm 100000000 1748 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1749 : selbergScaledTerm 100000000 1749 = 96153 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1750 : selbergScaledTerm 100000000 1750 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1751 : selbergScaledTerm 100000000 1751 = 61274 := by
      rw [selbergScaledTerm_of_factors _ _ [17,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1752 : selbergScaledTerm 100000000 1752 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1753 : selbergScaledTerm 100000000 1753 = 57077 := by
      rw [selbergScaledTerm_of_factors _ _ [1753] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1754 : selbergScaledTerm 100000000 1754 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1755 : selbergScaledTerm 100000000 1755 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1756 : selbergScaledTerm 100000000 1756 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1757 : selbergScaledTerm 100000000 1757 = 66666 := by
      rw [selbergScaledTerm_of_factors _ _ [7,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1758 : selbergScaledTerm 100000000 1758 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1759 : selbergScaledTerm 100000000 1759 = 56882 := by
      rw [selbergScaledTerm_of_factors _ _ [1759] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1760 : selbergScaledTerm 100000000 1760 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1728 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1728 1 = 77160 := selbergScaledBlock_step b0 h1729
    have b2 : selbergScaledBlock 100000000 1728 2 = 77160 := selbergScaledBlock_step b1 h1730
    have b3 : selbergScaledBlock 100000000 1728 3 = 163965 := selbergScaledBlock_step b2 h1731
    have b4 : selbergScaledBlock 100000000 1728 4 = 163965 := selbergScaledBlock_step b3 h1732
    have b5 : selbergScaledBlock 100000000 1728 5 = 221701 := selbergScaledBlock_step b4 h1733
    have b6 : selbergScaledBlock 100000000 1728 6 = 221701 := selbergScaledBlock_step b5 h1734
    have b7 : selbergScaledBlock 100000000 1728 7 = 293955 := selbergScaledBlock_step b6 h1735
    have b8 : selbergScaledBlock 100000000 1728 8 = 293955 := selbergScaledBlock_step b7 h1736
    have b9 : selbergScaledBlock 100000000 1728 9 = 293955 := selbergScaledBlock_step b8 h1737
    have b10 : selbergScaledBlock 100000000 1728 10 = 293955 := selbergScaledBlock_step b9 h1738
    have b11 : selbergScaledBlock 100000000 1728 11 = 354341 := selbergScaledBlock_step b10 h1739
    have b12 : selbergScaledBlock 100000000 1728 12 = 354341 := selbergScaledBlock_step b11 h1740
    have b13 : selbergScaledBlock 100000000 1728 13 = 411812 := selbergScaledBlock_step b12 h1741
    have b14 : selbergScaledBlock 100000000 1728 14 = 411812 := selbergScaledBlock_step b13 h1742
    have b15 : selbergScaledBlock 100000000 1728 15 = 513438 := selbergScaledBlock_step b14 h1743
    have b16 : selbergScaledBlock 100000000 1728 16 = 513438 := selbergScaledBlock_step b15 h1744
    have b17 : selbergScaledBlock 100000000 1728 17 = 585277 := selbergScaledBlock_step b16 h1745
    have b18 : selbergScaledBlock 100000000 1728 18 = 585277 := selbergScaledBlock_step b17 h1746
    have b19 : selbergScaledBlock 100000000 1728 19 = 642550 := selbergScaledBlock_step b18 h1747
    have b20 : selbergScaledBlock 100000000 1728 20 = 642550 := selbergScaledBlock_step b19 h1748
    have b21 : selbergScaledBlock 100000000 1728 21 = 738703 := selbergScaledBlock_step b20 h1749
    have b22 : selbergScaledBlock 100000000 1728 22 = 738703 := selbergScaledBlock_step b21 h1750
    have b23 : selbergScaledBlock 100000000 1728 23 = 799977 := selbergScaledBlock_step b22 h1751
    have b24 : selbergScaledBlock 100000000 1728 24 = 799977 := selbergScaledBlock_step b23 h1752
    have b25 : selbergScaledBlock 100000000 1728 25 = 857054 := selbergScaledBlock_step b24 h1753
    have b26 : selbergScaledBlock 100000000 1728 26 = 857054 := selbergScaledBlock_step b25 h1754
    have b27 : selbergScaledBlock 100000000 1728 27 = 857054 := selbergScaledBlock_step b26 h1755
    have b28 : selbergScaledBlock 100000000 1728 28 = 857054 := selbergScaledBlock_step b27 h1756
    have b29 : selbergScaledBlock 100000000 1728 29 = 923720 := selbergScaledBlock_step b28 h1757
    have b30 : selbergScaledBlock 100000000 1728 30 = 923720 := selbergScaledBlock_step b29 h1758
    have b31 : selbergScaledBlock 100000000 1728 31 = 980602 := selbergScaledBlock_step b30 h1759
    have b32 : selbergScaledBlock 100000000 1728 32 = 980602 := selbergScaledBlock_step b31 h1760
    exact b32
  ·
    have h1761 : selbergScaledTerm 100000000 1761 = 85324 := by
      rw [selbergScaledTerm_of_factors _ _ [3,587] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1762 : selbergScaledTerm 100000000 1762 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1763 : selbergScaledTerm 100000000 1763 = 59523 := by
      rw [selbergScaledTerm_of_factors _ _ [41,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1764 : selbergScaledTerm 100000000 1764 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1765 : selbergScaledTerm 100000000 1765 = 71022 := by
      rw [selbergScaledTerm_of_factors _ _ [5,353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1766 : selbergScaledTerm 100000000 1766 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1767 : selbergScaledTerm 100000000 1767 = 92592 := by
      rw [selbergScaledTerm_of_factors _ _ [3,19,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1768 : selbergScaledTerm 100000000 1768 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1769 : selbergScaledTerm 100000000 1769 = 59523 := by
      rw [selbergScaledTerm_of_factors _ _ [29,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1770 : selbergScaledTerm 100000000 1770 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1771 : selbergScaledTerm 100000000 1771 = 75757 := by
      rw [selbergScaledTerm_of_factors _ _ [7,11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1772 : selbergScaledTerm 100000000 1772 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1773 : selbergScaledTerm 100000000 1773 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1774 : selbergScaledTerm 100000000 1774 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1775 : selbergScaledTerm 100000000 1775 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1776 : selbergScaledTerm 100000000 1776 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1777 : selbergScaledTerm 100000000 1777 = 56306 := by
      rw [selbergScaledTerm_of_factors _ _ [1777] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1778 : selbergScaledTerm 100000000 1778 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1779 : selbergScaledTerm 100000000 1779 = 84459 := by
      rw [selbergScaledTerm_of_factors _ _ [3,593] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1780 : selbergScaledTerm 100000000 1780 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1781 : selbergScaledTerm 100000000 1781 = 61274 := by
      rw [selbergScaledTerm_of_factors _ _ [13,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1782 : selbergScaledTerm 100000000 1782 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1783 : selbergScaledTerm 100000000 1783 = 56116 := by
      rw [selbergScaledTerm_of_factors _ _ [1783] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1784 : selbergScaledTerm 100000000 1784 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1785 : selbergScaledTerm 100000000 1785 = 130208 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1786 : selbergScaledTerm 100000000 1786 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1787 : selbergScaledTerm 100000000 1787 = 55991 := by
      rw [selbergScaledTerm_of_factors _ _ [1787] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1788 : selbergScaledTerm 100000000 1788 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1789 : selbergScaledTerm 100000000 1789 = 55928 := by
      rw [selbergScaledTerm_of_factors _ _ [1789] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1790 : selbergScaledTerm 100000000 1790 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1791 : selbergScaledTerm 100000000 1791 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1792 : selbergScaledTerm 100000000 1792 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1760 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1760 1 = 85324 := selbergScaledBlock_step b0 h1761
    have b2 : selbergScaledBlock 100000000 1760 2 = 85324 := selbergScaledBlock_step b1 h1762
    have b3 : selbergScaledBlock 100000000 1760 3 = 144847 := selbergScaledBlock_step b2 h1763
    have b4 : selbergScaledBlock 100000000 1760 4 = 144847 := selbergScaledBlock_step b3 h1764
    have b5 : selbergScaledBlock 100000000 1760 5 = 215869 := selbergScaledBlock_step b4 h1765
    have b6 : selbergScaledBlock 100000000 1760 6 = 215869 := selbergScaledBlock_step b5 h1766
    have b7 : selbergScaledBlock 100000000 1760 7 = 308461 := selbergScaledBlock_step b6 h1767
    have b8 : selbergScaledBlock 100000000 1760 8 = 308461 := selbergScaledBlock_step b7 h1768
    have b9 : selbergScaledBlock 100000000 1760 9 = 367984 := selbergScaledBlock_step b8 h1769
    have b10 : selbergScaledBlock 100000000 1760 10 = 367984 := selbergScaledBlock_step b9 h1770
    have b11 : selbergScaledBlock 100000000 1760 11 = 443741 := selbergScaledBlock_step b10 h1771
    have b12 : selbergScaledBlock 100000000 1760 12 = 443741 := selbergScaledBlock_step b11 h1772
    have b13 : selbergScaledBlock 100000000 1760 13 = 443741 := selbergScaledBlock_step b12 h1773
    have b14 : selbergScaledBlock 100000000 1760 14 = 443741 := selbergScaledBlock_step b13 h1774
    have b15 : selbergScaledBlock 100000000 1760 15 = 443741 := selbergScaledBlock_step b14 h1775
    have b16 : selbergScaledBlock 100000000 1760 16 = 443741 := selbergScaledBlock_step b15 h1776
    have b17 : selbergScaledBlock 100000000 1760 17 = 500047 := selbergScaledBlock_step b16 h1777
    have b18 : selbergScaledBlock 100000000 1760 18 = 500047 := selbergScaledBlock_step b17 h1778
    have b19 : selbergScaledBlock 100000000 1760 19 = 584506 := selbergScaledBlock_step b18 h1779
    have b20 : selbergScaledBlock 100000000 1760 20 = 584506 := selbergScaledBlock_step b19 h1780
    have b21 : selbergScaledBlock 100000000 1760 21 = 645780 := selbergScaledBlock_step b20 h1781
    have b22 : selbergScaledBlock 100000000 1760 22 = 645780 := selbergScaledBlock_step b21 h1782
    have b23 : selbergScaledBlock 100000000 1760 23 = 701896 := selbergScaledBlock_step b22 h1783
    have b24 : selbergScaledBlock 100000000 1760 24 = 701896 := selbergScaledBlock_step b23 h1784
    have b25 : selbergScaledBlock 100000000 1760 25 = 832104 := selbergScaledBlock_step b24 h1785
    have b26 : selbergScaledBlock 100000000 1760 26 = 832104 := selbergScaledBlock_step b25 h1786
    have b27 : selbergScaledBlock 100000000 1760 27 = 888095 := selbergScaledBlock_step b26 h1787
    have b28 : selbergScaledBlock 100000000 1760 28 = 888095 := selbergScaledBlock_step b27 h1788
    have b29 : selbergScaledBlock 100000000 1760 29 = 944023 := selbergScaledBlock_step b28 h1789
    have b30 : selbergScaledBlock 100000000 1760 30 = 944023 := selbergScaledBlock_step b29 h1790
    have b31 : selbergScaledBlock 100000000 1760 31 = 944023 := selbergScaledBlock_step b30 h1791
    have b32 : selbergScaledBlock 100000000 1760 32 = 944023 := selbergScaledBlock_step b31 h1792
    exact b32
  ·
    have h1793 : selbergScaledTerm 100000000 1793 = 61728 := by
      rw [selbergScaledTerm_of_factors _ _ [11,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1794 : selbergScaledTerm 100000000 1794 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1795 : selbergScaledTerm 100000000 1795 = 69832 := by
      rw [selbergScaledTerm_of_factors _ _ [5,359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1796 : selbergScaledTerm 100000000 1796 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1797 : selbergScaledTerm 100000000 1797 = 83612 := by
      rw [selbergScaledTerm_of_factors _ _ [3,599] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1798 : selbergScaledTerm 100000000 1798 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1799 : selbergScaledTerm 100000000 1799 = 65104 := by
      rw [selbergScaledTerm_of_factors _ _ [7,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1800 : selbergScaledTerm 100000000 1800 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1801 : selbergScaledTerm 100000000 1801 = 55555 := by
      rw [selbergScaledTerm_of_factors _ _ [1801] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1802 : selbergScaledTerm 100000000 1802 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1803 : selbergScaledTerm 100000000 1803 = 83333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,601] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1804 : selbergScaledTerm 100000000 1804 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1805 : selbergScaledTerm 100000000 1805 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,19,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1806 : selbergScaledTerm 100000000 1806 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1807 : selbergScaledTerm 100000000 1807 = 60386 := by
      rw [selbergScaledTerm_of_factors _ _ [13,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1808 : selbergScaledTerm 100000000 1808 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1809 : selbergScaledTerm 100000000 1809 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1810 : selbergScaledTerm 100000000 1810 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1811 : selbergScaledTerm 100000000 1811 = 55248 := by
      rw [selbergScaledTerm_of_factors _ _ [1811] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1812 : selbergScaledTerm 100000000 1812 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1813 : selbergScaledTerm 100000000 1813 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1814 : selbergScaledTerm 100000000 1814 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1815 : selbergScaledTerm 100000000 1815 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1816 : selbergScaledTerm 100000000 1816 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1817 : selbergScaledTerm 100000000 1817 = 58275 := by
      rw [selbergScaledTerm_of_factors _ _ [23,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1818 : selbergScaledTerm 100000000 1818 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1819 : selbergScaledTerm 100000000 1819 = 58962 := by
      rw [selbergScaledTerm_of_factors _ _ [17,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1820 : selbergScaledTerm 100000000 1820 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1821 : selbergScaledTerm 100000000 1821 = 82508 := by
      rw [selbergScaledTerm_of_factors _ _ [3,607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1822 : selbergScaledTerm 100000000 1822 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1823 : selbergScaledTerm 100000000 1823 = 54884 := by
      rw [selbergScaledTerm_of_factors _ _ [1823] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1824 : selbergScaledTerm 100000000 1824 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1792 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1792 1 = 61728 := selbergScaledBlock_step b0 h1793
    have b2 : selbergScaledBlock 100000000 1792 2 = 61728 := selbergScaledBlock_step b1 h1794
    have b3 : selbergScaledBlock 100000000 1792 3 = 131560 := selbergScaledBlock_step b2 h1795
    have b4 : selbergScaledBlock 100000000 1792 4 = 131560 := selbergScaledBlock_step b3 h1796
    have b5 : selbergScaledBlock 100000000 1792 5 = 215172 := selbergScaledBlock_step b4 h1797
    have b6 : selbergScaledBlock 100000000 1792 6 = 215172 := selbergScaledBlock_step b5 h1798
    have b7 : selbergScaledBlock 100000000 1792 7 = 280276 := selbergScaledBlock_step b6 h1799
    have b8 : selbergScaledBlock 100000000 1792 8 = 280276 := selbergScaledBlock_step b7 h1800
    have b9 : selbergScaledBlock 100000000 1792 9 = 335831 := selbergScaledBlock_step b8 h1801
    have b10 : selbergScaledBlock 100000000 1792 10 = 335831 := selbergScaledBlock_step b9 h1802
    have b11 : selbergScaledBlock 100000000 1792 11 = 419164 := selbergScaledBlock_step b10 h1803
    have b12 : selbergScaledBlock 100000000 1792 12 = 419164 := selbergScaledBlock_step b11 h1804
    have b13 : selbergScaledBlock 100000000 1792 13 = 419164 := selbergScaledBlock_step b12 h1805
    have b14 : selbergScaledBlock 100000000 1792 14 = 419164 := selbergScaledBlock_step b13 h1806
    have b15 : selbergScaledBlock 100000000 1792 15 = 479550 := selbergScaledBlock_step b14 h1807
    have b16 : selbergScaledBlock 100000000 1792 16 = 479550 := selbergScaledBlock_step b15 h1808
    have b17 : selbergScaledBlock 100000000 1792 17 = 479550 := selbergScaledBlock_step b16 h1809
    have b18 : selbergScaledBlock 100000000 1792 18 = 479550 := selbergScaledBlock_step b17 h1810
    have b19 : selbergScaledBlock 100000000 1792 19 = 534798 := selbergScaledBlock_step b18 h1811
    have b20 : selbergScaledBlock 100000000 1792 20 = 534798 := selbergScaledBlock_step b19 h1812
    have b21 : selbergScaledBlock 100000000 1792 21 = 534798 := selbergScaledBlock_step b20 h1813
    have b22 : selbergScaledBlock 100000000 1792 22 = 534798 := selbergScaledBlock_step b21 h1814
    have b23 : selbergScaledBlock 100000000 1792 23 = 534798 := selbergScaledBlock_step b22 h1815
    have b24 : selbergScaledBlock 100000000 1792 24 = 534798 := selbergScaledBlock_step b23 h1816
    have b25 : selbergScaledBlock 100000000 1792 25 = 593073 := selbergScaledBlock_step b24 h1817
    have b26 : selbergScaledBlock 100000000 1792 26 = 593073 := selbergScaledBlock_step b25 h1818
    have b27 : selbergScaledBlock 100000000 1792 27 = 652035 := selbergScaledBlock_step b26 h1819
    have b28 : selbergScaledBlock 100000000 1792 28 = 652035 := selbergScaledBlock_step b27 h1820
    have b29 : selbergScaledBlock 100000000 1792 29 = 734543 := selbergScaledBlock_step b28 h1821
    have b30 : selbergScaledBlock 100000000 1792 30 = 734543 := selbergScaledBlock_step b29 h1822
    have b31 : selbergScaledBlock 100000000 1792 31 = 789427 := selbergScaledBlock_step b30 h1823
    have b32 : selbergScaledBlock 100000000 1792 32 = 789427 := selbergScaledBlock_step b31 h1824
    exact b32

end Subcubic.SelbergFinite

import Subcubic.Wheel210UpsilonPrefixPart08

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_10 :
    wheelUpsilonUpperBlock 100000000 1600 32 = 700868053 ∧
    wheelUpsilonUpperBlock 100000000 1632 32 = 999924277 ∧
    wheelUpsilonUpperBlock 100000000 1664 4 = 100120049 ∧
    wheelUpsilonUpperBlock 100000000 1668 28 = 425995686 ∧
    wheelUpsilonUpperBlock 100000000 1696 32 = 966172674 ∧
    wheelUpsilonUpperBlock 100000000 1728 32 = 725423698 ∧
    wheelUpsilonUpperBlock 100000000 1760 32 = 739545327 ∧
    wheelUpsilonUpperBlock 100000000 1792 32 = 766681104 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1601 : wheelUpsilonUpperTerm 100000000 1601 = 100125001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1601] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1602 : wheelUpsilonUpperTerm 100000000 1602 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1603 : wheelUpsilonUpperTerm 100000000 1603 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1604 : wheelUpsilonUpperTerm 100000000 1604 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1605 : wheelUpsilonUpperTerm 100000000 1605 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1606 : wheelUpsilonUpperTerm 100000000 1606 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1607 : wheelUpsilonUpperTerm 100000000 1607 = 100124534 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1608 : wheelUpsilonUpperTerm 100000000 1608 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1609 : wheelUpsilonUpperTerm 100000000 1609 = 100124379 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1609] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1610 : wheelUpsilonUpperTerm 100000000 1610 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1611 : wheelUpsilonUpperTerm 100000000 1611 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1612 : wheelUpsilonUpperTerm 100000000 1612 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1613 : wheelUpsilonUpperTerm 100000000 1613 = 100124070 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1614 : wheelUpsilonUpperTerm 100000000 1614 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1615 : wheelUpsilonUpperTerm 100000000 1615 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1616 : wheelUpsilonUpperTerm 100000000 1616 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1617 : wheelUpsilonUpperTerm 100000000 1617 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1618 : wheelUpsilonUpperTerm 100000000 1618 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1619 : wheelUpsilonUpperTerm 100000000 1619 = 100123610 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1619] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1620 : wheelUpsilonUpperTerm 100000000 1620 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1621 : wheelUpsilonUpperTerm 100000000 1621 = 100123457 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1621] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1622 : wheelUpsilonUpperTerm 100000000 1622 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1623 : wheelUpsilonUpperTerm 100000000 1623 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1624 : wheelUpsilonUpperTerm 100000000 1624 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1625 : wheelUpsilonUpperTerm 100000000 1625 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1626 : wheelUpsilonUpperTerm 100000000 1626 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1627 : wheelUpsilonUpperTerm 100000000 1627 = 100123002 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1627] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1628 : wheelUpsilonUpperTerm 100000000 1628 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1629 : wheelUpsilonUpperTerm 100000000 1629 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1630 : wheelUpsilonUpperTerm 100000000 1630 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1631 : wheelUpsilonUpperTerm 100000000 1631 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1632 : wheelUpsilonUpperTerm 100000000 1632 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1600 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1600 1 = 100125001 := wheelUpsilonUpperBlock_step b0 h1601
    have b2 : wheelUpsilonUpperBlock 100000000 1600 2 = 100125001 := wheelUpsilonUpperBlock_step b1 h1602
    have b3 : wheelUpsilonUpperBlock 100000000 1600 3 = 100125001 := wheelUpsilonUpperBlock_step b2 h1603
    have b4 : wheelUpsilonUpperBlock 100000000 1600 4 = 100125001 := wheelUpsilonUpperBlock_step b3 h1604
    have b5 : wheelUpsilonUpperBlock 100000000 1600 5 = 100125001 := wheelUpsilonUpperBlock_step b4 h1605
    have b6 : wheelUpsilonUpperBlock 100000000 1600 6 = 100125001 := wheelUpsilonUpperBlock_step b5 h1606
    have b7 : wheelUpsilonUpperBlock 100000000 1600 7 = 200249535 := wheelUpsilonUpperBlock_step b6 h1607
    have b8 : wheelUpsilonUpperBlock 100000000 1600 8 = 200249535 := wheelUpsilonUpperBlock_step b7 h1608
    have b9 : wheelUpsilonUpperBlock 100000000 1600 9 = 300373914 := wheelUpsilonUpperBlock_step b8 h1609
    have b10 : wheelUpsilonUpperBlock 100000000 1600 10 = 300373914 := wheelUpsilonUpperBlock_step b9 h1610
    have b11 : wheelUpsilonUpperBlock 100000000 1600 11 = 300373914 := wheelUpsilonUpperBlock_step b10 h1611
    have b12 : wheelUpsilonUpperBlock 100000000 1600 12 = 300373914 := wheelUpsilonUpperBlock_step b11 h1612
    have b13 : wheelUpsilonUpperBlock 100000000 1600 13 = 400497984 := wheelUpsilonUpperBlock_step b12 h1613
    have b14 : wheelUpsilonUpperBlock 100000000 1600 14 = 400497984 := wheelUpsilonUpperBlock_step b13 h1614
    have b15 : wheelUpsilonUpperBlock 100000000 1600 15 = 400497984 := wheelUpsilonUpperBlock_step b14 h1615
    have b16 : wheelUpsilonUpperBlock 100000000 1600 16 = 400497984 := wheelUpsilonUpperBlock_step b15 h1616
    have b17 : wheelUpsilonUpperBlock 100000000 1600 17 = 400497984 := wheelUpsilonUpperBlock_step b16 h1617
    have b18 : wheelUpsilonUpperBlock 100000000 1600 18 = 400497984 := wheelUpsilonUpperBlock_step b17 h1618
    have b19 : wheelUpsilonUpperBlock 100000000 1600 19 = 500621594 := wheelUpsilonUpperBlock_step b18 h1619
    have b20 : wheelUpsilonUpperBlock 100000000 1600 20 = 500621594 := wheelUpsilonUpperBlock_step b19 h1620
    have b21 : wheelUpsilonUpperBlock 100000000 1600 21 = 600745051 := wheelUpsilonUpperBlock_step b20 h1621
    have b22 : wheelUpsilonUpperBlock 100000000 1600 22 = 600745051 := wheelUpsilonUpperBlock_step b21 h1622
    have b23 : wheelUpsilonUpperBlock 100000000 1600 23 = 600745051 := wheelUpsilonUpperBlock_step b22 h1623
    have b24 : wheelUpsilonUpperBlock 100000000 1600 24 = 600745051 := wheelUpsilonUpperBlock_step b23 h1624
    have b25 : wheelUpsilonUpperBlock 100000000 1600 25 = 600745051 := wheelUpsilonUpperBlock_step b24 h1625
    have b26 : wheelUpsilonUpperBlock 100000000 1600 26 = 600745051 := wheelUpsilonUpperBlock_step b25 h1626
    have b27 : wheelUpsilonUpperBlock 100000000 1600 27 = 700868053 := wheelUpsilonUpperBlock_step b26 h1627
    have b28 : wheelUpsilonUpperBlock 100000000 1600 28 = 700868053 := wheelUpsilonUpperBlock_step b27 h1628
    have b29 : wheelUpsilonUpperBlock 100000000 1600 29 = 700868053 := wheelUpsilonUpperBlock_step b28 h1629
    have b30 : wheelUpsilonUpperBlock 100000000 1600 30 = 700868053 := wheelUpsilonUpperBlock_step b29 h1630
    have b31 : wheelUpsilonUpperBlock 100000000 1600 31 = 700868053 := wheelUpsilonUpperBlock_step b30 h1631
    have b32 : wheelUpsilonUpperBlock 100000000 1600 32 = 700868053 := wheelUpsilonUpperBlock_step b31 h1632
    exact b32
  ·
    have h1633 : wheelUpsilonUpperTerm 100000000 1633 = 112207793 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1634 : wheelUpsilonUpperTerm 100000000 1634 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1635 : wheelUpsilonUpperTerm 100000000 1635 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1636 : wheelUpsilonUpperTerm 100000000 1636 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1637 : wheelUpsilonUpperTerm 100000000 1637 = 100122250 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1637] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1638 : wheelUpsilonUpperTerm 100000000 1638 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1639 : wheelUpsilonUpperTerm 100000000 1639 = 121621622 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1640 : wheelUpsilonUpperTerm 100000000 1640 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1641 : wheelUpsilonUpperTerm 100000000 1641 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1642 : wheelUpsilonUpperTerm 100000000 1642 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1643 : wheelUpsilonUpperTerm 100000000 1643 = 110769231 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1644 : wheelUpsilonUpperTerm 100000000 1644 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1645 : wheelUpsilonUpperTerm 100000000 1645 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1646 : wheelUpsilonUpperTerm 100000000 1646 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1647 : wheelUpsilonUpperTerm 100000000 1647 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1648 : wheelUpsilonUpperTerm 100000000 1648 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1649 : wheelUpsilonUpperTerm 100000000 1649 = 114843751 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1650 : wheelUpsilonUpperTerm 100000000 1650 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1651 : wheelUpsilonUpperTerm 100000000 1651 = 118518519 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1652 : wheelUpsilonUpperTerm 100000000 1652 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1653 : wheelUpsilonUpperTerm 100000000 1653 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1654 : wheelUpsilonUpperTerm 100000000 1654 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1655 : wheelUpsilonUpperTerm 100000000 1655 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1656 : wheelUpsilonUpperTerm 100000000 1656 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1657 : wheelUpsilonUpperTerm 100000000 1657 = 100120773 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1657] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1658 : wheelUpsilonUpperTerm 100000000 1658 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1659 : wheelUpsilonUpperTerm 100000000 1659 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1660 : wheelUpsilonUpperTerm 100000000 1660 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1661 : wheelUpsilonUpperTerm 100000000 1661 = 121600001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1662 : wheelUpsilonUpperTerm 100000000 1662 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1663 : wheelUpsilonUpperTerm 100000000 1663 = 100120337 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1663] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1664 : wheelUpsilonUpperTerm 100000000 1664 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1632 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1632 1 = 112207793 := wheelUpsilonUpperBlock_step b0 h1633
    have b2 : wheelUpsilonUpperBlock 100000000 1632 2 = 112207793 := wheelUpsilonUpperBlock_step b1 h1634
    have b3 : wheelUpsilonUpperBlock 100000000 1632 3 = 112207793 := wheelUpsilonUpperBlock_step b2 h1635
    have b4 : wheelUpsilonUpperBlock 100000000 1632 4 = 112207793 := wheelUpsilonUpperBlock_step b3 h1636
    have b5 : wheelUpsilonUpperBlock 100000000 1632 5 = 212330043 := wheelUpsilonUpperBlock_step b4 h1637
    have b6 : wheelUpsilonUpperBlock 100000000 1632 6 = 212330043 := wheelUpsilonUpperBlock_step b5 h1638
    have b7 : wheelUpsilonUpperBlock 100000000 1632 7 = 333951665 := wheelUpsilonUpperBlock_step b6 h1639
    have b8 : wheelUpsilonUpperBlock 100000000 1632 8 = 333951665 := wheelUpsilonUpperBlock_step b7 h1640
    have b9 : wheelUpsilonUpperBlock 100000000 1632 9 = 333951665 := wheelUpsilonUpperBlock_step b8 h1641
    have b10 : wheelUpsilonUpperBlock 100000000 1632 10 = 333951665 := wheelUpsilonUpperBlock_step b9 h1642
    have b11 : wheelUpsilonUpperBlock 100000000 1632 11 = 444720896 := wheelUpsilonUpperBlock_step b10 h1643
    have b12 : wheelUpsilonUpperBlock 100000000 1632 12 = 444720896 := wheelUpsilonUpperBlock_step b11 h1644
    have b13 : wheelUpsilonUpperBlock 100000000 1632 13 = 444720896 := wheelUpsilonUpperBlock_step b12 h1645
    have b14 : wheelUpsilonUpperBlock 100000000 1632 14 = 444720896 := wheelUpsilonUpperBlock_step b13 h1646
    have b15 : wheelUpsilonUpperBlock 100000000 1632 15 = 444720896 := wheelUpsilonUpperBlock_step b14 h1647
    have b16 : wheelUpsilonUpperBlock 100000000 1632 16 = 444720896 := wheelUpsilonUpperBlock_step b15 h1648
    have b17 : wheelUpsilonUpperBlock 100000000 1632 17 = 559564647 := wheelUpsilonUpperBlock_step b16 h1649
    have b18 : wheelUpsilonUpperBlock 100000000 1632 18 = 559564647 := wheelUpsilonUpperBlock_step b17 h1650
    have b19 : wheelUpsilonUpperBlock 100000000 1632 19 = 678083166 := wheelUpsilonUpperBlock_step b18 h1651
    have b20 : wheelUpsilonUpperBlock 100000000 1632 20 = 678083166 := wheelUpsilonUpperBlock_step b19 h1652
    have b21 : wheelUpsilonUpperBlock 100000000 1632 21 = 678083166 := wheelUpsilonUpperBlock_step b20 h1653
    have b22 : wheelUpsilonUpperBlock 100000000 1632 22 = 678083166 := wheelUpsilonUpperBlock_step b21 h1654
    have b23 : wheelUpsilonUpperBlock 100000000 1632 23 = 678083166 := wheelUpsilonUpperBlock_step b22 h1655
    have b24 : wheelUpsilonUpperBlock 100000000 1632 24 = 678083166 := wheelUpsilonUpperBlock_step b23 h1656
    have b25 : wheelUpsilonUpperBlock 100000000 1632 25 = 778203939 := wheelUpsilonUpperBlock_step b24 h1657
    have b26 : wheelUpsilonUpperBlock 100000000 1632 26 = 778203939 := wheelUpsilonUpperBlock_step b25 h1658
    have b27 : wheelUpsilonUpperBlock 100000000 1632 27 = 778203939 := wheelUpsilonUpperBlock_step b26 h1659
    have b28 : wheelUpsilonUpperBlock 100000000 1632 28 = 778203939 := wheelUpsilonUpperBlock_step b27 h1660
    have b29 : wheelUpsilonUpperBlock 100000000 1632 29 = 899803940 := wheelUpsilonUpperBlock_step b28 h1661
    have b30 : wheelUpsilonUpperBlock 100000000 1632 30 = 899803940 := wheelUpsilonUpperBlock_step b29 h1662
    have b31 : wheelUpsilonUpperBlock 100000000 1632 31 = 999924277 := wheelUpsilonUpperBlock_step b30 h1663
    have b32 : wheelUpsilonUpperBlock 100000000 1632 32 = 999924277 := wheelUpsilonUpperBlock_step b31 h1664
    exact b32
  ·
    have h1665 : wheelUpsilonUpperTerm 100000000 1665 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1666 : wheelUpsilonUpperTerm 100000000 1666 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1667 : wheelUpsilonUpperTerm 100000000 1667 = 100120049 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1667] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1668 : wheelUpsilonUpperTerm 100000000 1668 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1664 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1664 1 = 0 := wheelUpsilonUpperBlock_step b0 h1665
    have b2 : wheelUpsilonUpperBlock 100000000 1664 2 = 0 := wheelUpsilonUpperBlock_step b1 h1666
    have b3 : wheelUpsilonUpperBlock 100000000 1664 3 = 100120049 := wheelUpsilonUpperBlock_step b2 h1667
    have b4 : wheelUpsilonUpperBlock 100000000 1664 4 = 100120049 := wheelUpsilonUpperBlock_step b3 h1668
    exact b4
  ·
    have h1669 : wheelUpsilonUpperTerm 100000000 1669 = 100119905 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1669] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1670 : wheelUpsilonUpperTerm 100000000 1670 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1671 : wheelUpsilonUpperTerm 100000000 1671 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1672 : wheelUpsilonUpperTerm 100000000 1672 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1673 : wheelUpsilonUpperTerm 100000000 1673 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1674 : wheelUpsilonUpperTerm 100000000 1674 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1675 : wheelUpsilonUpperTerm 100000000 1675 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1676 : wheelUpsilonUpperTerm 100000000 1676 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1677 : wheelUpsilonUpperTerm 100000000 1677 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1678 : wheelUpsilonUpperTerm 100000000 1678 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1679 : wheelUpsilonUpperTerm 100000000 1679 = 112121213 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1680 : wheelUpsilonUpperTerm 100000000 1680 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1681 : wheelUpsilonUpperTerm 100000000 1681 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [41,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1682 : wheelUpsilonUpperTerm 100000000 1682 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1683 : wheelUpsilonUpperTerm 100000000 1683 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1684 : wheelUpsilonUpperTerm 100000000 1684 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1685 : wheelUpsilonUpperTerm 100000000 1685 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1686 : wheelUpsilonUpperTerm 100000000 1686 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1687 : wheelUpsilonUpperTerm 100000000 1687 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1688 : wheelUpsilonUpperTerm 100000000 1688 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1689 : wheelUpsilonUpperTerm 100000000 1689 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1690 : wheelUpsilonUpperTerm 100000000 1690 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1691 : wheelUpsilonUpperTerm 100000000 1691 = 113636364 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1692 : wheelUpsilonUpperTerm 100000000 1692 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1693 : wheelUpsilonUpperTerm 100000000 1693 = 100118204 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1693] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1694 : wheelUpsilonUpperTerm 100000000 1694 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1695 : wheelUpsilonUpperTerm 100000000 1695 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1696 : wheelUpsilonUpperTerm 100000000 1696 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1668 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1668 1 = 100119905 := wheelUpsilonUpperBlock_step b0 h1669
    have b2 : wheelUpsilonUpperBlock 100000000 1668 2 = 100119905 := wheelUpsilonUpperBlock_step b1 h1670
    have b3 : wheelUpsilonUpperBlock 100000000 1668 3 = 100119905 := wheelUpsilonUpperBlock_step b2 h1671
    have b4 : wheelUpsilonUpperBlock 100000000 1668 4 = 100119905 := wheelUpsilonUpperBlock_step b3 h1672
    have b5 : wheelUpsilonUpperBlock 100000000 1668 5 = 100119905 := wheelUpsilonUpperBlock_step b4 h1673
    have b6 : wheelUpsilonUpperBlock 100000000 1668 6 = 100119905 := wheelUpsilonUpperBlock_step b5 h1674
    have b7 : wheelUpsilonUpperBlock 100000000 1668 7 = 100119905 := wheelUpsilonUpperBlock_step b6 h1675
    have b8 : wheelUpsilonUpperBlock 100000000 1668 8 = 100119905 := wheelUpsilonUpperBlock_step b7 h1676
    have b9 : wheelUpsilonUpperBlock 100000000 1668 9 = 100119905 := wheelUpsilonUpperBlock_step b8 h1677
    have b10 : wheelUpsilonUpperBlock 100000000 1668 10 = 100119905 := wheelUpsilonUpperBlock_step b9 h1678
    have b11 : wheelUpsilonUpperBlock 100000000 1668 11 = 212241118 := wheelUpsilonUpperBlock_step b10 h1679
    have b12 : wheelUpsilonUpperBlock 100000000 1668 12 = 212241118 := wheelUpsilonUpperBlock_step b11 h1680
    have b13 : wheelUpsilonUpperBlock 100000000 1668 13 = 212241118 := wheelUpsilonUpperBlock_step b12 h1681
    have b14 : wheelUpsilonUpperBlock 100000000 1668 14 = 212241118 := wheelUpsilonUpperBlock_step b13 h1682
    have b15 : wheelUpsilonUpperBlock 100000000 1668 15 = 212241118 := wheelUpsilonUpperBlock_step b14 h1683
    have b16 : wheelUpsilonUpperBlock 100000000 1668 16 = 212241118 := wheelUpsilonUpperBlock_step b15 h1684
    have b17 : wheelUpsilonUpperBlock 100000000 1668 17 = 212241118 := wheelUpsilonUpperBlock_step b16 h1685
    have b18 : wheelUpsilonUpperBlock 100000000 1668 18 = 212241118 := wheelUpsilonUpperBlock_step b17 h1686
    have b19 : wheelUpsilonUpperBlock 100000000 1668 19 = 212241118 := wheelUpsilonUpperBlock_step b18 h1687
    have b20 : wheelUpsilonUpperBlock 100000000 1668 20 = 212241118 := wheelUpsilonUpperBlock_step b19 h1688
    have b21 : wheelUpsilonUpperBlock 100000000 1668 21 = 212241118 := wheelUpsilonUpperBlock_step b20 h1689
    have b22 : wheelUpsilonUpperBlock 100000000 1668 22 = 212241118 := wheelUpsilonUpperBlock_step b21 h1690
    have b23 : wheelUpsilonUpperBlock 100000000 1668 23 = 325877482 := wheelUpsilonUpperBlock_step b22 h1691
    have b24 : wheelUpsilonUpperBlock 100000000 1668 24 = 325877482 := wheelUpsilonUpperBlock_step b23 h1692
    have b25 : wheelUpsilonUpperBlock 100000000 1668 25 = 425995686 := wheelUpsilonUpperBlock_step b24 h1693
    have b26 : wheelUpsilonUpperBlock 100000000 1668 26 = 425995686 := wheelUpsilonUpperBlock_step b25 h1694
    have b27 : wheelUpsilonUpperBlock 100000000 1668 27 = 425995686 := wheelUpsilonUpperBlock_step b26 h1695
    have b28 : wheelUpsilonUpperBlock 100000000 1668 28 = 425995686 := wheelUpsilonUpperBlock_step b27 h1696
    exact b28
  ·
    have h1697 : wheelUpsilonUpperTerm 100000000 1697 = 100117925 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1697] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1698 : wheelUpsilonUpperTerm 100000000 1698 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1699 : wheelUpsilonUpperTerm 100000000 1699 = 100117786 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1699] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1700 : wheelUpsilonUpperTerm 100000000 1700 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1701 : wheelUpsilonUpperTerm 100000000 1701 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1702 : wheelUpsilonUpperTerm 100000000 1702 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1703 : wheelUpsilonUpperTerm 100000000 1703 = 118461539 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1704 : wheelUpsilonUpperTerm 100000000 1704 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1705 : wheelUpsilonUpperTerm 100000000 1705 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1706 : wheelUpsilonUpperTerm 100000000 1706 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1707 : wheelUpsilonUpperTerm 100000000 1707 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1708 : wheelUpsilonUpperTerm 100000000 1708 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1709 : wheelUpsilonUpperTerm 100000000 1709 = 100117097 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1709] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1710 : wheelUpsilonUpperTerm 100000000 1710 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1711 : wheelUpsilonUpperTerm 100000000 1711 = 110837439 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1712 : wheelUpsilonUpperTerm 100000000 1712 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1713 : wheelUpsilonUpperTerm 100000000 1713 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1714 : wheelUpsilonUpperTerm 100000000 1714 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1715 : wheelUpsilonUpperTerm 100000000 1715 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1716 : wheelUpsilonUpperTerm 100000000 1716 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1717 : wheelUpsilonUpperTerm 100000000 1717 = 114750001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1718 : wheelUpsilonUpperTerm 100000000 1718 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1719 : wheelUpsilonUpperTerm 100000000 1719 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1720 : wheelUpsilonUpperTerm 100000000 1720 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1721 : wheelUpsilonUpperTerm 100000000 1721 = 100116280 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1721] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1722 : wheelUpsilonUpperTerm 100000000 1722 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1723 : wheelUpsilonUpperTerm 100000000 1723 = 100116145 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1723] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1724 : wheelUpsilonUpperTerm 100000000 1724 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1725 : wheelUpsilonUpperTerm 100000000 1725 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1726 : wheelUpsilonUpperTerm 100000000 1726 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1727 : wheelUpsilonUpperTerm 100000000 1727 = 121538462 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1728 : wheelUpsilonUpperTerm 100000000 1728 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1696 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1696 1 = 100117925 := wheelUpsilonUpperBlock_step b0 h1697
    have b2 : wheelUpsilonUpperBlock 100000000 1696 2 = 100117925 := wheelUpsilonUpperBlock_step b1 h1698
    have b3 : wheelUpsilonUpperBlock 100000000 1696 3 = 200235711 := wheelUpsilonUpperBlock_step b2 h1699
    have b4 : wheelUpsilonUpperBlock 100000000 1696 4 = 200235711 := wheelUpsilonUpperBlock_step b3 h1700
    have b5 : wheelUpsilonUpperBlock 100000000 1696 5 = 200235711 := wheelUpsilonUpperBlock_step b4 h1701
    have b6 : wheelUpsilonUpperBlock 100000000 1696 6 = 200235711 := wheelUpsilonUpperBlock_step b5 h1702
    have b7 : wheelUpsilonUpperBlock 100000000 1696 7 = 318697250 := wheelUpsilonUpperBlock_step b6 h1703
    have b8 : wheelUpsilonUpperBlock 100000000 1696 8 = 318697250 := wheelUpsilonUpperBlock_step b7 h1704
    have b9 : wheelUpsilonUpperBlock 100000000 1696 9 = 318697250 := wheelUpsilonUpperBlock_step b8 h1705
    have b10 : wheelUpsilonUpperBlock 100000000 1696 10 = 318697250 := wheelUpsilonUpperBlock_step b9 h1706
    have b11 : wheelUpsilonUpperBlock 100000000 1696 11 = 318697250 := wheelUpsilonUpperBlock_step b10 h1707
    have b12 : wheelUpsilonUpperBlock 100000000 1696 12 = 318697250 := wheelUpsilonUpperBlock_step b11 h1708
    have b13 : wheelUpsilonUpperBlock 100000000 1696 13 = 418814347 := wheelUpsilonUpperBlock_step b12 h1709
    have b14 : wheelUpsilonUpperBlock 100000000 1696 14 = 418814347 := wheelUpsilonUpperBlock_step b13 h1710
    have b15 : wheelUpsilonUpperBlock 100000000 1696 15 = 529651786 := wheelUpsilonUpperBlock_step b14 h1711
    have b16 : wheelUpsilonUpperBlock 100000000 1696 16 = 529651786 := wheelUpsilonUpperBlock_step b15 h1712
    have b17 : wheelUpsilonUpperBlock 100000000 1696 17 = 529651786 := wheelUpsilonUpperBlock_step b16 h1713
    have b18 : wheelUpsilonUpperBlock 100000000 1696 18 = 529651786 := wheelUpsilonUpperBlock_step b17 h1714
    have b19 : wheelUpsilonUpperBlock 100000000 1696 19 = 529651786 := wheelUpsilonUpperBlock_step b18 h1715
    have b20 : wheelUpsilonUpperBlock 100000000 1696 20 = 529651786 := wheelUpsilonUpperBlock_step b19 h1716
    have b21 : wheelUpsilonUpperBlock 100000000 1696 21 = 644401787 := wheelUpsilonUpperBlock_step b20 h1717
    have b22 : wheelUpsilonUpperBlock 100000000 1696 22 = 644401787 := wheelUpsilonUpperBlock_step b21 h1718
    have b23 : wheelUpsilonUpperBlock 100000000 1696 23 = 644401787 := wheelUpsilonUpperBlock_step b22 h1719
    have b24 : wheelUpsilonUpperBlock 100000000 1696 24 = 644401787 := wheelUpsilonUpperBlock_step b23 h1720
    have b25 : wheelUpsilonUpperBlock 100000000 1696 25 = 744518067 := wheelUpsilonUpperBlock_step b24 h1721
    have b26 : wheelUpsilonUpperBlock 100000000 1696 26 = 744518067 := wheelUpsilonUpperBlock_step b25 h1722
    have b27 : wheelUpsilonUpperBlock 100000000 1696 27 = 844634212 := wheelUpsilonUpperBlock_step b26 h1723
    have b28 : wheelUpsilonUpperBlock 100000000 1696 28 = 844634212 := wheelUpsilonUpperBlock_step b27 h1724
    have b29 : wheelUpsilonUpperBlock 100000000 1696 29 = 844634212 := wheelUpsilonUpperBlock_step b28 h1725
    have b30 : wheelUpsilonUpperBlock 100000000 1696 30 = 844634212 := wheelUpsilonUpperBlock_step b29 h1726
    have b31 : wheelUpsilonUpperBlock 100000000 1696 31 = 966172674 := wheelUpsilonUpperBlock_step b30 h1727
    have b32 : wheelUpsilonUpperBlock 100000000 1696 32 = 966172674 := wheelUpsilonUpperBlock_step b31 h1728
    exact b32
  ·
    have h1729 : wheelUpsilonUpperTerm 100000000 1729 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1730 : wheelUpsilonUpperTerm 100000000 1730 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1731 : wheelUpsilonUpperTerm 100000000 1731 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1732 : wheelUpsilonUpperTerm 100000000 1732 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1733 : wheelUpsilonUpperTerm 100000000 1733 = 100115474 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1733] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1734 : wheelUpsilonUpperTerm 100000000 1734 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1735 : wheelUpsilonUpperTerm 100000000 1735 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1736 : wheelUpsilonUpperTerm 100000000 1736 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1737 : wheelUpsilonUpperTerm 100000000 1737 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1738 : wheelUpsilonUpperTerm 100000000 1738 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1739 : wheelUpsilonUpperTerm 100000000 1739 = 110144928 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [37,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1740 : wheelUpsilonUpperTerm 100000000 1740 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1741 : wheelUpsilonUpperTerm 100000000 1741 = 100114943 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1741] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1742 : wheelUpsilonUpperTerm 100000000 1742 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1743 : wheelUpsilonUpperTerm 100000000 1743 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1744 : wheelUpsilonUpperTerm 100000000 1744 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1745 : wheelUpsilonUpperTerm 100000000 1745 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1746 : wheelUpsilonUpperTerm 100000000 1746 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1747 : wheelUpsilonUpperTerm 100000000 1747 = 100114548 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1747] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1748 : wheelUpsilonUpperTerm 100000000 1748 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1749 : wheelUpsilonUpperTerm 100000000 1749 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1750 : wheelUpsilonUpperTerm 100000000 1750 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1751 : wheelUpsilonUpperTerm 100000000 1751 = 114705883 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1752 : wheelUpsilonUpperTerm 100000000 1752 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1753 : wheelUpsilonUpperTerm 100000000 1753 = 100114156 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1753] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1754 : wheelUpsilonUpperTerm 100000000 1754 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1755 : wheelUpsilonUpperTerm 100000000 1755 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1756 : wheelUpsilonUpperTerm 100000000 1756 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1757 : wheelUpsilonUpperTerm 100000000 1757 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1758 : wheelUpsilonUpperTerm 100000000 1758 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1759 : wheelUpsilonUpperTerm 100000000 1759 = 100113766 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1759] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1760 : wheelUpsilonUpperTerm 100000000 1760 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1728 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1728 1 = 0 := wheelUpsilonUpperBlock_step b0 h1729
    have b2 : wheelUpsilonUpperBlock 100000000 1728 2 = 0 := wheelUpsilonUpperBlock_step b1 h1730
    have b3 : wheelUpsilonUpperBlock 100000000 1728 3 = 0 := wheelUpsilonUpperBlock_step b2 h1731
    have b4 : wheelUpsilonUpperBlock 100000000 1728 4 = 0 := wheelUpsilonUpperBlock_step b3 h1732
    have b5 : wheelUpsilonUpperBlock 100000000 1728 5 = 100115474 := wheelUpsilonUpperBlock_step b4 h1733
    have b6 : wheelUpsilonUpperBlock 100000000 1728 6 = 100115474 := wheelUpsilonUpperBlock_step b5 h1734
    have b7 : wheelUpsilonUpperBlock 100000000 1728 7 = 100115474 := wheelUpsilonUpperBlock_step b6 h1735
    have b8 : wheelUpsilonUpperBlock 100000000 1728 8 = 100115474 := wheelUpsilonUpperBlock_step b7 h1736
    have b9 : wheelUpsilonUpperBlock 100000000 1728 9 = 100115474 := wheelUpsilonUpperBlock_step b8 h1737
    have b10 : wheelUpsilonUpperBlock 100000000 1728 10 = 100115474 := wheelUpsilonUpperBlock_step b9 h1738
    have b11 : wheelUpsilonUpperBlock 100000000 1728 11 = 210260402 := wheelUpsilonUpperBlock_step b10 h1739
    have b12 : wheelUpsilonUpperBlock 100000000 1728 12 = 210260402 := wheelUpsilonUpperBlock_step b11 h1740
    have b13 : wheelUpsilonUpperBlock 100000000 1728 13 = 310375345 := wheelUpsilonUpperBlock_step b12 h1741
    have b14 : wheelUpsilonUpperBlock 100000000 1728 14 = 310375345 := wheelUpsilonUpperBlock_step b13 h1742
    have b15 : wheelUpsilonUpperBlock 100000000 1728 15 = 310375345 := wheelUpsilonUpperBlock_step b14 h1743
    have b16 : wheelUpsilonUpperBlock 100000000 1728 16 = 310375345 := wheelUpsilonUpperBlock_step b15 h1744
    have b17 : wheelUpsilonUpperBlock 100000000 1728 17 = 310375345 := wheelUpsilonUpperBlock_step b16 h1745
    have b18 : wheelUpsilonUpperBlock 100000000 1728 18 = 310375345 := wheelUpsilonUpperBlock_step b17 h1746
    have b19 : wheelUpsilonUpperBlock 100000000 1728 19 = 410489893 := wheelUpsilonUpperBlock_step b18 h1747
    have b20 : wheelUpsilonUpperBlock 100000000 1728 20 = 410489893 := wheelUpsilonUpperBlock_step b19 h1748
    have b21 : wheelUpsilonUpperBlock 100000000 1728 21 = 410489893 := wheelUpsilonUpperBlock_step b20 h1749
    have b22 : wheelUpsilonUpperBlock 100000000 1728 22 = 410489893 := wheelUpsilonUpperBlock_step b21 h1750
    have b23 : wheelUpsilonUpperBlock 100000000 1728 23 = 525195776 := wheelUpsilonUpperBlock_step b22 h1751
    have b24 : wheelUpsilonUpperBlock 100000000 1728 24 = 525195776 := wheelUpsilonUpperBlock_step b23 h1752
    have b25 : wheelUpsilonUpperBlock 100000000 1728 25 = 625309932 := wheelUpsilonUpperBlock_step b24 h1753
    have b26 : wheelUpsilonUpperBlock 100000000 1728 26 = 625309932 := wheelUpsilonUpperBlock_step b25 h1754
    have b27 : wheelUpsilonUpperBlock 100000000 1728 27 = 625309932 := wheelUpsilonUpperBlock_step b26 h1755
    have b28 : wheelUpsilonUpperBlock 100000000 1728 28 = 625309932 := wheelUpsilonUpperBlock_step b27 h1756
    have b29 : wheelUpsilonUpperBlock 100000000 1728 29 = 625309932 := wheelUpsilonUpperBlock_step b28 h1757
    have b30 : wheelUpsilonUpperBlock 100000000 1728 30 = 625309932 := wheelUpsilonUpperBlock_step b29 h1758
    have b31 : wheelUpsilonUpperBlock 100000000 1728 31 = 725423698 := wheelUpsilonUpperBlock_step b30 h1759
    have b32 : wheelUpsilonUpperBlock 100000000 1728 32 = 725423698 := wheelUpsilonUpperBlock_step b31 h1760
    exact b32
  ·
    have h1761 : wheelUpsilonUpperTerm 100000000 1761 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1762 : wheelUpsilonUpperTerm 100000000 1762 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1763 : wheelUpsilonUpperTerm 100000000 1763 = 110000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [41,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1764 : wheelUpsilonUpperTerm 100000000 1764 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1765 : wheelUpsilonUpperTerm 100000000 1765 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1766 : wheelUpsilonUpperTerm 100000000 1766 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1767 : wheelUpsilonUpperTerm 100000000 1767 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1768 : wheelUpsilonUpperTerm 100000000 1768 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1769 : wheelUpsilonUpperTerm 100000000 1769 = 110714286 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1770 : wheelUpsilonUpperTerm 100000000 1770 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1771 : wheelUpsilonUpperTerm 100000000 1771 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1772 : wheelUpsilonUpperTerm 100000000 1772 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1773 : wheelUpsilonUpperTerm 100000000 1773 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1774 : wheelUpsilonUpperTerm 100000000 1774 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1775 : wheelUpsilonUpperTerm 100000000 1775 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1776 : wheelUpsilonUpperTerm 100000000 1776 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1777 : wheelUpsilonUpperTerm 100000000 1777 = 100112613 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1777] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1778 : wheelUpsilonUpperTerm 100000000 1778 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1779 : wheelUpsilonUpperTerm 100000000 1779 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1780 : wheelUpsilonUpperTerm 100000000 1780 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1781 : wheelUpsilonUpperTerm 100000000 1781 = 118382353 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1782 : wheelUpsilonUpperTerm 100000000 1782 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1783 : wheelUpsilonUpperTerm 100000000 1783 = 100112234 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1783] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1784 : wheelUpsilonUpperTerm 100000000 1784 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1785 : wheelUpsilonUpperTerm 100000000 1785 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1786 : wheelUpsilonUpperTerm 100000000 1786 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1787 : wheelUpsilonUpperTerm 100000000 1787 = 100111983 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1787] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1788 : wheelUpsilonUpperTerm 100000000 1788 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1789 : wheelUpsilonUpperTerm 100000000 1789 = 100111857 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1789] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1790 : wheelUpsilonUpperTerm 100000000 1790 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1791 : wheelUpsilonUpperTerm 100000000 1791 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1792 : wheelUpsilonUpperTerm 100000000 1792 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1760 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1760 1 = 0 := wheelUpsilonUpperBlock_step b0 h1761
    have b2 : wheelUpsilonUpperBlock 100000000 1760 2 = 0 := wheelUpsilonUpperBlock_step b1 h1762
    have b3 : wheelUpsilonUpperBlock 100000000 1760 3 = 110000001 := wheelUpsilonUpperBlock_step b2 h1763
    have b4 : wheelUpsilonUpperBlock 100000000 1760 4 = 110000001 := wheelUpsilonUpperBlock_step b3 h1764
    have b5 : wheelUpsilonUpperBlock 100000000 1760 5 = 110000001 := wheelUpsilonUpperBlock_step b4 h1765
    have b6 : wheelUpsilonUpperBlock 100000000 1760 6 = 110000001 := wheelUpsilonUpperBlock_step b5 h1766
    have b7 : wheelUpsilonUpperBlock 100000000 1760 7 = 110000001 := wheelUpsilonUpperBlock_step b6 h1767
    have b8 : wheelUpsilonUpperBlock 100000000 1760 8 = 110000001 := wheelUpsilonUpperBlock_step b7 h1768
    have b9 : wheelUpsilonUpperBlock 100000000 1760 9 = 220714287 := wheelUpsilonUpperBlock_step b8 h1769
    have b10 : wheelUpsilonUpperBlock 100000000 1760 10 = 220714287 := wheelUpsilonUpperBlock_step b9 h1770
    have b11 : wheelUpsilonUpperBlock 100000000 1760 11 = 220714287 := wheelUpsilonUpperBlock_step b10 h1771
    have b12 : wheelUpsilonUpperBlock 100000000 1760 12 = 220714287 := wheelUpsilonUpperBlock_step b11 h1772
    have b13 : wheelUpsilonUpperBlock 100000000 1760 13 = 220714287 := wheelUpsilonUpperBlock_step b12 h1773
    have b14 : wheelUpsilonUpperBlock 100000000 1760 14 = 220714287 := wheelUpsilonUpperBlock_step b13 h1774
    have b15 : wheelUpsilonUpperBlock 100000000 1760 15 = 220714287 := wheelUpsilonUpperBlock_step b14 h1775
    have b16 : wheelUpsilonUpperBlock 100000000 1760 16 = 220714287 := wheelUpsilonUpperBlock_step b15 h1776
    have b17 : wheelUpsilonUpperBlock 100000000 1760 17 = 320826900 := wheelUpsilonUpperBlock_step b16 h1777
    have b18 : wheelUpsilonUpperBlock 100000000 1760 18 = 320826900 := wheelUpsilonUpperBlock_step b17 h1778
    have b19 : wheelUpsilonUpperBlock 100000000 1760 19 = 320826900 := wheelUpsilonUpperBlock_step b18 h1779
    have b20 : wheelUpsilonUpperBlock 100000000 1760 20 = 320826900 := wheelUpsilonUpperBlock_step b19 h1780
    have b21 : wheelUpsilonUpperBlock 100000000 1760 21 = 439209253 := wheelUpsilonUpperBlock_step b20 h1781
    have b22 : wheelUpsilonUpperBlock 100000000 1760 22 = 439209253 := wheelUpsilonUpperBlock_step b21 h1782
    have b23 : wheelUpsilonUpperBlock 100000000 1760 23 = 539321487 := wheelUpsilonUpperBlock_step b22 h1783
    have b24 : wheelUpsilonUpperBlock 100000000 1760 24 = 539321487 := wheelUpsilonUpperBlock_step b23 h1784
    have b25 : wheelUpsilonUpperBlock 100000000 1760 25 = 539321487 := wheelUpsilonUpperBlock_step b24 h1785
    have b26 : wheelUpsilonUpperBlock 100000000 1760 26 = 539321487 := wheelUpsilonUpperBlock_step b25 h1786
    have b27 : wheelUpsilonUpperBlock 100000000 1760 27 = 639433470 := wheelUpsilonUpperBlock_step b26 h1787
    have b28 : wheelUpsilonUpperBlock 100000000 1760 28 = 639433470 := wheelUpsilonUpperBlock_step b27 h1788
    have b29 : wheelUpsilonUpperBlock 100000000 1760 29 = 739545327 := wheelUpsilonUpperBlock_step b28 h1789
    have b30 : wheelUpsilonUpperBlock 100000000 1760 30 = 739545327 := wheelUpsilonUpperBlock_step b29 h1790
    have b31 : wheelUpsilonUpperBlock 100000000 1760 31 = 739545327 := wheelUpsilonUpperBlock_step b30 h1791
    have b32 : wheelUpsilonUpperBlock 100000000 1760 32 = 739545327 := wheelUpsilonUpperBlock_step b31 h1792
    exact b32
  ·
    have h1793 : wheelUpsilonUpperTerm 100000000 1793 = 121481482 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1794 : wheelUpsilonUpperTerm 100000000 1794 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1795 : wheelUpsilonUpperTerm 100000000 1795 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1796 : wheelUpsilonUpperTerm 100000000 1796 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1797 : wheelUpsilonUpperTerm 100000000 1797 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1798 : wheelUpsilonUpperTerm 100000000 1798 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1799 : wheelUpsilonUpperTerm 100000000 1799 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1800 : wheelUpsilonUpperTerm 100000000 1800 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1801 : wheelUpsilonUpperTerm 100000000 1801 = 100111112 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1801] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1802 : wheelUpsilonUpperTerm 100000000 1802 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1803 : wheelUpsilonUpperTerm 100000000 1803 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1804 : wheelUpsilonUpperTerm 100000000 1804 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1805 : wheelUpsilonUpperTerm 100000000 1805 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1806 : wheelUpsilonUpperTerm 100000000 1806 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1807 : wheelUpsilonUpperTerm 100000000 1807 = 118357488 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1808 : wheelUpsilonUpperTerm 100000000 1808 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1809 : wheelUpsilonUpperTerm 100000000 1809 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1810 : wheelUpsilonUpperTerm 100000000 1810 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1811 : wheelUpsilonUpperTerm 100000000 1811 = 100110498 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1811] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1812 : wheelUpsilonUpperTerm 100000000 1812 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1813 : wheelUpsilonUpperTerm 100000000 1813 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1814 : wheelUpsilonUpperTerm 100000000 1814 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1815 : wheelUpsilonUpperTerm 100000000 1815 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1816 : wheelUpsilonUpperTerm 100000000 1816 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1817 : wheelUpsilonUpperTerm 100000000 1817 = 111888112 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1818 : wheelUpsilonUpperTerm 100000000 1818 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1819 : wheelUpsilonUpperTerm 100000000 1819 = 114622642 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1820 : wheelUpsilonUpperTerm 100000000 1820 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1821 : wheelUpsilonUpperTerm 100000000 1821 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1822 : wheelUpsilonUpperTerm 100000000 1822 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1823 : wheelUpsilonUpperTerm 100000000 1823 = 100109770 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1823] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1824 : wheelUpsilonUpperTerm 100000000 1824 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1792 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1792 1 = 121481482 := wheelUpsilonUpperBlock_step b0 h1793
    have b2 : wheelUpsilonUpperBlock 100000000 1792 2 = 121481482 := wheelUpsilonUpperBlock_step b1 h1794
    have b3 : wheelUpsilonUpperBlock 100000000 1792 3 = 121481482 := wheelUpsilonUpperBlock_step b2 h1795
    have b4 : wheelUpsilonUpperBlock 100000000 1792 4 = 121481482 := wheelUpsilonUpperBlock_step b3 h1796
    have b5 : wheelUpsilonUpperBlock 100000000 1792 5 = 121481482 := wheelUpsilonUpperBlock_step b4 h1797
    have b6 : wheelUpsilonUpperBlock 100000000 1792 6 = 121481482 := wheelUpsilonUpperBlock_step b5 h1798
    have b7 : wheelUpsilonUpperBlock 100000000 1792 7 = 121481482 := wheelUpsilonUpperBlock_step b6 h1799
    have b8 : wheelUpsilonUpperBlock 100000000 1792 8 = 121481482 := wheelUpsilonUpperBlock_step b7 h1800
    have b9 : wheelUpsilonUpperBlock 100000000 1792 9 = 221592594 := wheelUpsilonUpperBlock_step b8 h1801
    have b10 : wheelUpsilonUpperBlock 100000000 1792 10 = 221592594 := wheelUpsilonUpperBlock_step b9 h1802
    have b11 : wheelUpsilonUpperBlock 100000000 1792 11 = 221592594 := wheelUpsilonUpperBlock_step b10 h1803
    have b12 : wheelUpsilonUpperBlock 100000000 1792 12 = 221592594 := wheelUpsilonUpperBlock_step b11 h1804
    have b13 : wheelUpsilonUpperBlock 100000000 1792 13 = 221592594 := wheelUpsilonUpperBlock_step b12 h1805
    have b14 : wheelUpsilonUpperBlock 100000000 1792 14 = 221592594 := wheelUpsilonUpperBlock_step b13 h1806
    have b15 : wheelUpsilonUpperBlock 100000000 1792 15 = 339950082 := wheelUpsilonUpperBlock_step b14 h1807
    have b16 : wheelUpsilonUpperBlock 100000000 1792 16 = 339950082 := wheelUpsilonUpperBlock_step b15 h1808
    have b17 : wheelUpsilonUpperBlock 100000000 1792 17 = 339950082 := wheelUpsilonUpperBlock_step b16 h1809
    have b18 : wheelUpsilonUpperBlock 100000000 1792 18 = 339950082 := wheelUpsilonUpperBlock_step b17 h1810
    have b19 : wheelUpsilonUpperBlock 100000000 1792 19 = 440060580 := wheelUpsilonUpperBlock_step b18 h1811
    have b20 : wheelUpsilonUpperBlock 100000000 1792 20 = 440060580 := wheelUpsilonUpperBlock_step b19 h1812
    have b21 : wheelUpsilonUpperBlock 100000000 1792 21 = 440060580 := wheelUpsilonUpperBlock_step b20 h1813
    have b22 : wheelUpsilonUpperBlock 100000000 1792 22 = 440060580 := wheelUpsilonUpperBlock_step b21 h1814
    have b23 : wheelUpsilonUpperBlock 100000000 1792 23 = 440060580 := wheelUpsilonUpperBlock_step b22 h1815
    have b24 : wheelUpsilonUpperBlock 100000000 1792 24 = 440060580 := wheelUpsilonUpperBlock_step b23 h1816
    have b25 : wheelUpsilonUpperBlock 100000000 1792 25 = 551948692 := wheelUpsilonUpperBlock_step b24 h1817
    have b26 : wheelUpsilonUpperBlock 100000000 1792 26 = 551948692 := wheelUpsilonUpperBlock_step b25 h1818
    have b27 : wheelUpsilonUpperBlock 100000000 1792 27 = 666571334 := wheelUpsilonUpperBlock_step b26 h1819
    have b28 : wheelUpsilonUpperBlock 100000000 1792 28 = 666571334 := wheelUpsilonUpperBlock_step b27 h1820
    have b29 : wheelUpsilonUpperBlock 100000000 1792 29 = 666571334 := wheelUpsilonUpperBlock_step b28 h1821
    have b30 : wheelUpsilonUpperBlock 100000000 1792 30 = 666571334 := wheelUpsilonUpperBlock_step b29 h1822
    have b31 : wheelUpsilonUpperBlock 100000000 1792 31 = 766681104 := wheelUpsilonUpperBlock_step b30 h1823
    have b32 : wheelUpsilonUpperBlock 100000000 1792 32 = 766681104 := wheelUpsilonUpperBlock_step b31 h1824
    exact b32

end Subcubic.Wheel210.UpsilonFinite

import Subcubic.Wheel210FinitePart13

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_14 :
    wheelScaledBlock 100000000 1600 64 = 1010210 ∧
    wheelScaledBlock 100000000 1664 64 = 850232 ∧
    wheelScaledBlock 100000000 1728 40 = 467622 ∧
    wheelScaledBlock 100000000 1768 24 = 345138 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h1601 : wheelScaledTerm 100000000 1601 = 62500 := by
      rw [wheelScaledTerm_of_factors _ _ [1601] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1602 : wheelScaledTerm 100000000 1602 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1603 : wheelScaledTerm 100000000 1603 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1604 : wheelScaledTerm 100000000 1604 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1605 : wheelScaledTerm 100000000 1605 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1606 : wheelScaledTerm 100000000 1606 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1607 : wheelScaledTerm 100000000 1607 = 62266 := by
      rw [wheelScaledTerm_of_factors _ _ [1607] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1608 : wheelScaledTerm 100000000 1608 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1609 : wheelScaledTerm 100000000 1609 = 62189 := by
      rw [wheelScaledTerm_of_factors _ _ [1609] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1610 : wheelScaledTerm 100000000 1610 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1611 : wheelScaledTerm 100000000 1611 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1612 : wheelScaledTerm 100000000 1612 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1613 : wheelScaledTerm 100000000 1613 = 62034 := by
      rw [wheelScaledTerm_of_factors _ _ [1613] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1614 : wheelScaledTerm 100000000 1614 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1615 : wheelScaledTerm 100000000 1615 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1616 : wheelScaledTerm 100000000 1616 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1617 : wheelScaledTerm 100000000 1617 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1618 : wheelScaledTerm 100000000 1618 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1619 : wheelScaledTerm 100000000 1619 = 61804 := by
      rw [wheelScaledTerm_of_factors _ _ [1619] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1620 : wheelScaledTerm 100000000 1620 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1621 : wheelScaledTerm 100000000 1621 = 61728 := by
      rw [wheelScaledTerm_of_factors _ _ [1621] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1622 : wheelScaledTerm 100000000 1622 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1623 : wheelScaledTerm 100000000 1623 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1624 : wheelScaledTerm 100000000 1624 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1625 : wheelScaledTerm 100000000 1625 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1626 : wheelScaledTerm 100000000 1626 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1627 : wheelScaledTerm 100000000 1627 = 61500 := by
      rw [wheelScaledTerm_of_factors _ _ [1627] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1628 : wheelScaledTerm 100000000 1628 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1629 : wheelScaledTerm 100000000 1629 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1630 : wheelScaledTerm 100000000 1630 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1631 : wheelScaledTerm 100000000 1631 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1632 : wheelScaledTerm 100000000 1632 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1633 : wheelScaledTerm 100000000 1633 = 64935 := by
      rw [wheelScaledTerm_of_factors _ _ [23,71] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1634 : wheelScaledTerm 100000000 1634 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1635 : wheelScaledTerm 100000000 1635 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1636 : wheelScaledTerm 100000000 1636 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1637 : wheelScaledTerm 100000000 1637 = 61124 := by
      rw [wheelScaledTerm_of_factors _ _ [1637] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1638 : wheelScaledTerm 100000000 1638 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1639 : wheelScaledTerm 100000000 1639 = 67567 := by
      rw [wheelScaledTerm_of_factors _ _ [11,149] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1640 : wheelScaledTerm 100000000 1640 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1641 : wheelScaledTerm 100000000 1641 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1642 : wheelScaledTerm 100000000 1642 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1643 : wheelScaledTerm 100000000 1643 = 64102 := by
      rw [wheelScaledTerm_of_factors _ _ [31,53] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1644 : wheelScaledTerm 100000000 1644 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1645 : wheelScaledTerm 100000000 1645 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1646 : wheelScaledTerm 100000000 1646 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1647 : wheelScaledTerm 100000000 1647 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1648 : wheelScaledTerm 100000000 1648 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1649 : wheelScaledTerm 100000000 1649 = 65104 := by
      rw [wheelScaledTerm_of_factors _ _ [17,97] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1650 : wheelScaledTerm 100000000 1650 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1651 : wheelScaledTerm 100000000 1651 = 66137 := by
      rw [wheelScaledTerm_of_factors _ _ [13,127] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1652 : wheelScaledTerm 100000000 1652 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1653 : wheelScaledTerm 100000000 1653 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1654 : wheelScaledTerm 100000000 1654 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1655 : wheelScaledTerm 100000000 1655 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1656 : wheelScaledTerm 100000000 1656 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1657 : wheelScaledTerm 100000000 1657 = 60386 := by
      rw [wheelScaledTerm_of_factors _ _ [1657] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1658 : wheelScaledTerm 100000000 1658 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1659 : wheelScaledTerm 100000000 1659 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1660 : wheelScaledTerm 100000000 1660 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1661 : wheelScaledTerm 100000000 1661 = 66666 := by
      rw [wheelScaledTerm_of_factors _ _ [11,151] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1662 : wheelScaledTerm 100000000 1662 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1663 : wheelScaledTerm 100000000 1663 = 60168 := by
      rw [wheelScaledTerm_of_factors _ _ [1663] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1664 : wheelScaledTerm 100000000 1664 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1600 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1600 1 = 62500 := wheelScaledBlock_step b0 h1601
    have b2 : wheelScaledBlock 100000000 1600 2 = 62500 := wheelScaledBlock_step b1 h1602
    have b3 : wheelScaledBlock 100000000 1600 3 = 62500 := wheelScaledBlock_step b2 h1603
    have b4 : wheelScaledBlock 100000000 1600 4 = 62500 := wheelScaledBlock_step b3 h1604
    have b5 : wheelScaledBlock 100000000 1600 5 = 62500 := wheelScaledBlock_step b4 h1605
    have b6 : wheelScaledBlock 100000000 1600 6 = 62500 := wheelScaledBlock_step b5 h1606
    have b7 : wheelScaledBlock 100000000 1600 7 = 124766 := wheelScaledBlock_step b6 h1607
    have b8 : wheelScaledBlock 100000000 1600 8 = 124766 := wheelScaledBlock_step b7 h1608
    have b9 : wheelScaledBlock 100000000 1600 9 = 186955 := wheelScaledBlock_step b8 h1609
    have b10 : wheelScaledBlock 100000000 1600 10 = 186955 := wheelScaledBlock_step b9 h1610
    have b11 : wheelScaledBlock 100000000 1600 11 = 186955 := wheelScaledBlock_step b10 h1611
    have b12 : wheelScaledBlock 100000000 1600 12 = 186955 := wheelScaledBlock_step b11 h1612
    have b13 : wheelScaledBlock 100000000 1600 13 = 248989 := wheelScaledBlock_step b12 h1613
    have b14 : wheelScaledBlock 100000000 1600 14 = 248989 := wheelScaledBlock_step b13 h1614
    have b15 : wheelScaledBlock 100000000 1600 15 = 248989 := wheelScaledBlock_step b14 h1615
    have b16 : wheelScaledBlock 100000000 1600 16 = 248989 := wheelScaledBlock_step b15 h1616
    have b17 : wheelScaledBlock 100000000 1600 17 = 248989 := wheelScaledBlock_step b16 h1617
    have b18 : wheelScaledBlock 100000000 1600 18 = 248989 := wheelScaledBlock_step b17 h1618
    have b19 : wheelScaledBlock 100000000 1600 19 = 310793 := wheelScaledBlock_step b18 h1619
    have b20 : wheelScaledBlock 100000000 1600 20 = 310793 := wheelScaledBlock_step b19 h1620
    have b21 : wheelScaledBlock 100000000 1600 21 = 372521 := wheelScaledBlock_step b20 h1621
    have b22 : wheelScaledBlock 100000000 1600 22 = 372521 := wheelScaledBlock_step b21 h1622
    have b23 : wheelScaledBlock 100000000 1600 23 = 372521 := wheelScaledBlock_step b22 h1623
    have b24 : wheelScaledBlock 100000000 1600 24 = 372521 := wheelScaledBlock_step b23 h1624
    have b25 : wheelScaledBlock 100000000 1600 25 = 372521 := wheelScaledBlock_step b24 h1625
    have b26 : wheelScaledBlock 100000000 1600 26 = 372521 := wheelScaledBlock_step b25 h1626
    have b27 : wheelScaledBlock 100000000 1600 27 = 434021 := wheelScaledBlock_step b26 h1627
    have b28 : wheelScaledBlock 100000000 1600 28 = 434021 := wheelScaledBlock_step b27 h1628
    have b29 : wheelScaledBlock 100000000 1600 29 = 434021 := wheelScaledBlock_step b28 h1629
    have b30 : wheelScaledBlock 100000000 1600 30 = 434021 := wheelScaledBlock_step b29 h1630
    have b31 : wheelScaledBlock 100000000 1600 31 = 434021 := wheelScaledBlock_step b30 h1631
    have b32 : wheelScaledBlock 100000000 1600 32 = 434021 := wheelScaledBlock_step b31 h1632
    have b33 : wheelScaledBlock 100000000 1600 33 = 498956 := wheelScaledBlock_step b32 h1633
    have b34 : wheelScaledBlock 100000000 1600 34 = 498956 := wheelScaledBlock_step b33 h1634
    have b35 : wheelScaledBlock 100000000 1600 35 = 498956 := wheelScaledBlock_step b34 h1635
    have b36 : wheelScaledBlock 100000000 1600 36 = 498956 := wheelScaledBlock_step b35 h1636
    have b37 : wheelScaledBlock 100000000 1600 37 = 560080 := wheelScaledBlock_step b36 h1637
    have b38 : wheelScaledBlock 100000000 1600 38 = 560080 := wheelScaledBlock_step b37 h1638
    have b39 : wheelScaledBlock 100000000 1600 39 = 627647 := wheelScaledBlock_step b38 h1639
    have b40 : wheelScaledBlock 100000000 1600 40 = 627647 := wheelScaledBlock_step b39 h1640
    have b41 : wheelScaledBlock 100000000 1600 41 = 627647 := wheelScaledBlock_step b40 h1641
    have b42 : wheelScaledBlock 100000000 1600 42 = 627647 := wheelScaledBlock_step b41 h1642
    have b43 : wheelScaledBlock 100000000 1600 43 = 691749 := wheelScaledBlock_step b42 h1643
    have b44 : wheelScaledBlock 100000000 1600 44 = 691749 := wheelScaledBlock_step b43 h1644
    have b45 : wheelScaledBlock 100000000 1600 45 = 691749 := wheelScaledBlock_step b44 h1645
    have b46 : wheelScaledBlock 100000000 1600 46 = 691749 := wheelScaledBlock_step b45 h1646
    have b47 : wheelScaledBlock 100000000 1600 47 = 691749 := wheelScaledBlock_step b46 h1647
    have b48 : wheelScaledBlock 100000000 1600 48 = 691749 := wheelScaledBlock_step b47 h1648
    have b49 : wheelScaledBlock 100000000 1600 49 = 756853 := wheelScaledBlock_step b48 h1649
    have b50 : wheelScaledBlock 100000000 1600 50 = 756853 := wheelScaledBlock_step b49 h1650
    have b51 : wheelScaledBlock 100000000 1600 51 = 822990 := wheelScaledBlock_step b50 h1651
    have b52 : wheelScaledBlock 100000000 1600 52 = 822990 := wheelScaledBlock_step b51 h1652
    have b53 : wheelScaledBlock 100000000 1600 53 = 822990 := wheelScaledBlock_step b52 h1653
    have b54 : wheelScaledBlock 100000000 1600 54 = 822990 := wheelScaledBlock_step b53 h1654
    have b55 : wheelScaledBlock 100000000 1600 55 = 822990 := wheelScaledBlock_step b54 h1655
    have b56 : wheelScaledBlock 100000000 1600 56 = 822990 := wheelScaledBlock_step b55 h1656
    have b57 : wheelScaledBlock 100000000 1600 57 = 883376 := wheelScaledBlock_step b56 h1657
    have b58 : wheelScaledBlock 100000000 1600 58 = 883376 := wheelScaledBlock_step b57 h1658
    have b59 : wheelScaledBlock 100000000 1600 59 = 883376 := wheelScaledBlock_step b58 h1659
    have b60 : wheelScaledBlock 100000000 1600 60 = 883376 := wheelScaledBlock_step b59 h1660
    have b61 : wheelScaledBlock 100000000 1600 61 = 950042 := wheelScaledBlock_step b60 h1661
    have b62 : wheelScaledBlock 100000000 1600 62 = 950042 := wheelScaledBlock_step b61 h1662
    have b63 : wheelScaledBlock 100000000 1600 63 = 1010210 := wheelScaledBlock_step b62 h1663
    have b64 : wheelScaledBlock 100000000 1600 64 = 1010210 := wheelScaledBlock_step b63 h1664
    exact b64
  ·
    have h1665 : wheelScaledTerm 100000000 1665 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1666 : wheelScaledTerm 100000000 1666 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1667 : wheelScaledTerm 100000000 1667 = 60024 := by
      rw [wheelScaledTerm_of_factors _ _ [1667] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1668 : wheelScaledTerm 100000000 1668 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1669 : wheelScaledTerm 100000000 1669 = 59952 := by
      rw [wheelScaledTerm_of_factors _ _ [1669] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1670 : wheelScaledTerm 100000000 1670 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1671 : wheelScaledTerm 100000000 1671 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1672 : wheelScaledTerm 100000000 1672 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1673 : wheelScaledTerm 100000000 1673 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1674 : wheelScaledTerm 100000000 1674 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1675 : wheelScaledTerm 100000000 1675 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1676 : wheelScaledTerm 100000000 1676 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1677 : wheelScaledTerm 100000000 1677 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1678 : wheelScaledTerm 100000000 1678 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1679 : wheelScaledTerm 100000000 1679 = 63131 := by
      rw [wheelScaledTerm_of_factors _ _ [23,73] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1680 : wheelScaledTerm 100000000 1680 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1681 : wheelScaledTerm 100000000 1681 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [41,41] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1682 : wheelScaledTerm 100000000 1682 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1683 : wheelScaledTerm 100000000 1683 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1684 : wheelScaledTerm 100000000 1684 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1685 : wheelScaledTerm 100000000 1685 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1686 : wheelScaledTerm 100000000 1686 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1687 : wheelScaledTerm 100000000 1687 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1688 : wheelScaledTerm 100000000 1688 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1689 : wheelScaledTerm 100000000 1689 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1690 : wheelScaledTerm 100000000 1690 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1691 : wheelScaledTerm 100000000 1691 = 63131 := by
      rw [wheelScaledTerm_of_factors _ _ [19,89] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1692 : wheelScaledTerm 100000000 1692 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1693 : wheelScaledTerm 100000000 1693 = 59101 := by
      rw [wheelScaledTerm_of_factors _ _ [1693] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1694 : wheelScaledTerm 100000000 1694 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1695 : wheelScaledTerm 100000000 1695 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1696 : wheelScaledTerm 100000000 1696 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1697 : wheelScaledTerm 100000000 1697 = 58962 := by
      rw [wheelScaledTerm_of_factors _ _ [1697] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1698 : wheelScaledTerm 100000000 1698 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1699 : wheelScaledTerm 100000000 1699 = 58892 := by
      rw [wheelScaledTerm_of_factors _ _ [1699] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1700 : wheelScaledTerm 100000000 1700 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1701 : wheelScaledTerm 100000000 1701 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1702 : wheelScaledTerm 100000000 1702 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1703 : wheelScaledTerm 100000000 1703 = 64102 := by
      rw [wheelScaledTerm_of_factors _ _ [13,131] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1704 : wheelScaledTerm 100000000 1704 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1705 : wheelScaledTerm 100000000 1705 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1706 : wheelScaledTerm 100000000 1706 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1707 : wheelScaledTerm 100000000 1707 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1708 : wheelScaledTerm 100000000 1708 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1709 : wheelScaledTerm 100000000 1709 = 58548 := by
      rw [wheelScaledTerm_of_factors _ _ [1709] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1710 : wheelScaledTerm 100000000 1710 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1711 : wheelScaledTerm 100000000 1711 = 61576 := by
      rw [wheelScaledTerm_of_factors _ _ [29,59] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1712 : wheelScaledTerm 100000000 1712 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1713 : wheelScaledTerm 100000000 1713 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1714 : wheelScaledTerm 100000000 1714 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1715 : wheelScaledTerm 100000000 1715 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1716 : wheelScaledTerm 100000000 1716 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1717 : wheelScaledTerm 100000000 1717 = 62500 := by
      rw [wheelScaledTerm_of_factors _ _ [17,101] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1718 : wheelScaledTerm 100000000 1718 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1719 : wheelScaledTerm 100000000 1719 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1720 : wheelScaledTerm 100000000 1720 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1721 : wheelScaledTerm 100000000 1721 = 58139 := by
      rw [wheelScaledTerm_of_factors _ _ [1721] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1722 : wheelScaledTerm 100000000 1722 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1723 : wheelScaledTerm 100000000 1723 = 58072 := by
      rw [wheelScaledTerm_of_factors _ _ [1723] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1724 : wheelScaledTerm 100000000 1724 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1725 : wheelScaledTerm 100000000 1725 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1726 : wheelScaledTerm 100000000 1726 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1727 : wheelScaledTerm 100000000 1727 = 64102 := by
      rw [wheelScaledTerm_of_factors _ _ [11,157] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1728 : wheelScaledTerm 100000000 1728 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1664 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1664 1 = 0 := wheelScaledBlock_step b0 h1665
    have b2 : wheelScaledBlock 100000000 1664 2 = 0 := wheelScaledBlock_step b1 h1666
    have b3 : wheelScaledBlock 100000000 1664 3 = 60024 := wheelScaledBlock_step b2 h1667
    have b4 : wheelScaledBlock 100000000 1664 4 = 60024 := wheelScaledBlock_step b3 h1668
    have b5 : wheelScaledBlock 100000000 1664 5 = 119976 := wheelScaledBlock_step b4 h1669
    have b6 : wheelScaledBlock 100000000 1664 6 = 119976 := wheelScaledBlock_step b5 h1670
    have b7 : wheelScaledBlock 100000000 1664 7 = 119976 := wheelScaledBlock_step b6 h1671
    have b8 : wheelScaledBlock 100000000 1664 8 = 119976 := wheelScaledBlock_step b7 h1672
    have b9 : wheelScaledBlock 100000000 1664 9 = 119976 := wheelScaledBlock_step b8 h1673
    have b10 : wheelScaledBlock 100000000 1664 10 = 119976 := wheelScaledBlock_step b9 h1674
    have b11 : wheelScaledBlock 100000000 1664 11 = 119976 := wheelScaledBlock_step b10 h1675
    have b12 : wheelScaledBlock 100000000 1664 12 = 119976 := wheelScaledBlock_step b11 h1676
    have b13 : wheelScaledBlock 100000000 1664 13 = 119976 := wheelScaledBlock_step b12 h1677
    have b14 : wheelScaledBlock 100000000 1664 14 = 119976 := wheelScaledBlock_step b13 h1678
    have b15 : wheelScaledBlock 100000000 1664 15 = 183107 := wheelScaledBlock_step b14 h1679
    have b16 : wheelScaledBlock 100000000 1664 16 = 183107 := wheelScaledBlock_step b15 h1680
    have b17 : wheelScaledBlock 100000000 1664 17 = 183107 := wheelScaledBlock_step b16 h1681
    have b18 : wheelScaledBlock 100000000 1664 18 = 183107 := wheelScaledBlock_step b17 h1682
    have b19 : wheelScaledBlock 100000000 1664 19 = 183107 := wheelScaledBlock_step b18 h1683
    have b20 : wheelScaledBlock 100000000 1664 20 = 183107 := wheelScaledBlock_step b19 h1684
    have b21 : wheelScaledBlock 100000000 1664 21 = 183107 := wheelScaledBlock_step b20 h1685
    have b22 : wheelScaledBlock 100000000 1664 22 = 183107 := wheelScaledBlock_step b21 h1686
    have b23 : wheelScaledBlock 100000000 1664 23 = 183107 := wheelScaledBlock_step b22 h1687
    have b24 : wheelScaledBlock 100000000 1664 24 = 183107 := wheelScaledBlock_step b23 h1688
    have b25 : wheelScaledBlock 100000000 1664 25 = 183107 := wheelScaledBlock_step b24 h1689
    have b26 : wheelScaledBlock 100000000 1664 26 = 183107 := wheelScaledBlock_step b25 h1690
    have b27 : wheelScaledBlock 100000000 1664 27 = 246238 := wheelScaledBlock_step b26 h1691
    have b28 : wheelScaledBlock 100000000 1664 28 = 246238 := wheelScaledBlock_step b27 h1692
    have b29 : wheelScaledBlock 100000000 1664 29 = 305339 := wheelScaledBlock_step b28 h1693
    have b30 : wheelScaledBlock 100000000 1664 30 = 305339 := wheelScaledBlock_step b29 h1694
    have b31 : wheelScaledBlock 100000000 1664 31 = 305339 := wheelScaledBlock_step b30 h1695
    have b32 : wheelScaledBlock 100000000 1664 32 = 305339 := wheelScaledBlock_step b31 h1696
    have b33 : wheelScaledBlock 100000000 1664 33 = 364301 := wheelScaledBlock_step b32 h1697
    have b34 : wheelScaledBlock 100000000 1664 34 = 364301 := wheelScaledBlock_step b33 h1698
    have b35 : wheelScaledBlock 100000000 1664 35 = 423193 := wheelScaledBlock_step b34 h1699
    have b36 : wheelScaledBlock 100000000 1664 36 = 423193 := wheelScaledBlock_step b35 h1700
    have b37 : wheelScaledBlock 100000000 1664 37 = 423193 := wheelScaledBlock_step b36 h1701
    have b38 : wheelScaledBlock 100000000 1664 38 = 423193 := wheelScaledBlock_step b37 h1702
    have b39 : wheelScaledBlock 100000000 1664 39 = 487295 := wheelScaledBlock_step b38 h1703
    have b40 : wheelScaledBlock 100000000 1664 40 = 487295 := wheelScaledBlock_step b39 h1704
    have b41 : wheelScaledBlock 100000000 1664 41 = 487295 := wheelScaledBlock_step b40 h1705
    have b42 : wheelScaledBlock 100000000 1664 42 = 487295 := wheelScaledBlock_step b41 h1706
    have b43 : wheelScaledBlock 100000000 1664 43 = 487295 := wheelScaledBlock_step b42 h1707
    have b44 : wheelScaledBlock 100000000 1664 44 = 487295 := wheelScaledBlock_step b43 h1708
    have b45 : wheelScaledBlock 100000000 1664 45 = 545843 := wheelScaledBlock_step b44 h1709
    have b46 : wheelScaledBlock 100000000 1664 46 = 545843 := wheelScaledBlock_step b45 h1710
    have b47 : wheelScaledBlock 100000000 1664 47 = 607419 := wheelScaledBlock_step b46 h1711
    have b48 : wheelScaledBlock 100000000 1664 48 = 607419 := wheelScaledBlock_step b47 h1712
    have b49 : wheelScaledBlock 100000000 1664 49 = 607419 := wheelScaledBlock_step b48 h1713
    have b50 : wheelScaledBlock 100000000 1664 50 = 607419 := wheelScaledBlock_step b49 h1714
    have b51 : wheelScaledBlock 100000000 1664 51 = 607419 := wheelScaledBlock_step b50 h1715
    have b52 : wheelScaledBlock 100000000 1664 52 = 607419 := wheelScaledBlock_step b51 h1716
    have b53 : wheelScaledBlock 100000000 1664 53 = 669919 := wheelScaledBlock_step b52 h1717
    have b54 : wheelScaledBlock 100000000 1664 54 = 669919 := wheelScaledBlock_step b53 h1718
    have b55 : wheelScaledBlock 100000000 1664 55 = 669919 := wheelScaledBlock_step b54 h1719
    have b56 : wheelScaledBlock 100000000 1664 56 = 669919 := wheelScaledBlock_step b55 h1720
    have b57 : wheelScaledBlock 100000000 1664 57 = 728058 := wheelScaledBlock_step b56 h1721
    have b58 : wheelScaledBlock 100000000 1664 58 = 728058 := wheelScaledBlock_step b57 h1722
    have b59 : wheelScaledBlock 100000000 1664 59 = 786130 := wheelScaledBlock_step b58 h1723
    have b60 : wheelScaledBlock 100000000 1664 60 = 786130 := wheelScaledBlock_step b59 h1724
    have b61 : wheelScaledBlock 100000000 1664 61 = 786130 := wheelScaledBlock_step b60 h1725
    have b62 : wheelScaledBlock 100000000 1664 62 = 786130 := wheelScaledBlock_step b61 h1726
    have b63 : wheelScaledBlock 100000000 1664 63 = 850232 := wheelScaledBlock_step b62 h1727
    have b64 : wheelScaledBlock 100000000 1664 64 = 850232 := wheelScaledBlock_step b63 h1728
    exact b64
  ·
    have h1729 : wheelScaledTerm 100000000 1729 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1730 : wheelScaledTerm 100000000 1730 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1731 : wheelScaledTerm 100000000 1731 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1732 : wheelScaledTerm 100000000 1732 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1733 : wheelScaledTerm 100000000 1733 = 57736 := by
      rw [wheelScaledTerm_of_factors _ _ [1733] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1734 : wheelScaledTerm 100000000 1734 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1735 : wheelScaledTerm 100000000 1735 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1736 : wheelScaledTerm 100000000 1736 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1737 : wheelScaledTerm 100000000 1737 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1738 : wheelScaledTerm 100000000 1738 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1739 : wheelScaledTerm 100000000 1739 = 60386 := by
      rw [wheelScaledTerm_of_factors _ _ [37,47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1740 : wheelScaledTerm 100000000 1740 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1741 : wheelScaledTerm 100000000 1741 = 57471 := by
      rw [wheelScaledTerm_of_factors _ _ [1741] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1742 : wheelScaledTerm 100000000 1742 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1743 : wheelScaledTerm 100000000 1743 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1744 : wheelScaledTerm 100000000 1744 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1745 : wheelScaledTerm 100000000 1745 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1746 : wheelScaledTerm 100000000 1746 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1747 : wheelScaledTerm 100000000 1747 = 57273 := by
      rw [wheelScaledTerm_of_factors _ _ [1747] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1748 : wheelScaledTerm 100000000 1748 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1749 : wheelScaledTerm 100000000 1749 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1750 : wheelScaledTerm 100000000 1750 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1751 : wheelScaledTerm 100000000 1751 = 61274 := by
      rw [wheelScaledTerm_of_factors _ _ [17,103] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1752 : wheelScaledTerm 100000000 1752 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1753 : wheelScaledTerm 100000000 1753 = 57077 := by
      rw [wheelScaledTerm_of_factors _ _ [1753] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1754 : wheelScaledTerm 100000000 1754 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1755 : wheelScaledTerm 100000000 1755 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1756 : wheelScaledTerm 100000000 1756 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1757 : wheelScaledTerm 100000000 1757 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1758 : wheelScaledTerm 100000000 1758 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1759 : wheelScaledTerm 100000000 1759 = 56882 := by
      rw [wheelScaledTerm_of_factors _ _ [1759] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1760 : wheelScaledTerm 100000000 1760 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1761 : wheelScaledTerm 100000000 1761 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1762 : wheelScaledTerm 100000000 1762 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1763 : wheelScaledTerm 100000000 1763 = 59523 := by
      rw [wheelScaledTerm_of_factors _ _ [41,43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1764 : wheelScaledTerm 100000000 1764 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1765 : wheelScaledTerm 100000000 1765 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1766 : wheelScaledTerm 100000000 1766 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1767 : wheelScaledTerm 100000000 1767 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1768 : wheelScaledTerm 100000000 1768 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1728 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1728 1 = 0 := wheelScaledBlock_step b0 h1729
    have b2 : wheelScaledBlock 100000000 1728 2 = 0 := wheelScaledBlock_step b1 h1730
    have b3 : wheelScaledBlock 100000000 1728 3 = 0 := wheelScaledBlock_step b2 h1731
    have b4 : wheelScaledBlock 100000000 1728 4 = 0 := wheelScaledBlock_step b3 h1732
    have b5 : wheelScaledBlock 100000000 1728 5 = 57736 := wheelScaledBlock_step b4 h1733
    have b6 : wheelScaledBlock 100000000 1728 6 = 57736 := wheelScaledBlock_step b5 h1734
    have b7 : wheelScaledBlock 100000000 1728 7 = 57736 := wheelScaledBlock_step b6 h1735
    have b8 : wheelScaledBlock 100000000 1728 8 = 57736 := wheelScaledBlock_step b7 h1736
    have b9 : wheelScaledBlock 100000000 1728 9 = 57736 := wheelScaledBlock_step b8 h1737
    have b10 : wheelScaledBlock 100000000 1728 10 = 57736 := wheelScaledBlock_step b9 h1738
    have b11 : wheelScaledBlock 100000000 1728 11 = 118122 := wheelScaledBlock_step b10 h1739
    have b12 : wheelScaledBlock 100000000 1728 12 = 118122 := wheelScaledBlock_step b11 h1740
    have b13 : wheelScaledBlock 100000000 1728 13 = 175593 := wheelScaledBlock_step b12 h1741
    have b14 : wheelScaledBlock 100000000 1728 14 = 175593 := wheelScaledBlock_step b13 h1742
    have b15 : wheelScaledBlock 100000000 1728 15 = 175593 := wheelScaledBlock_step b14 h1743
    have b16 : wheelScaledBlock 100000000 1728 16 = 175593 := wheelScaledBlock_step b15 h1744
    have b17 : wheelScaledBlock 100000000 1728 17 = 175593 := wheelScaledBlock_step b16 h1745
    have b18 : wheelScaledBlock 100000000 1728 18 = 175593 := wheelScaledBlock_step b17 h1746
    have b19 : wheelScaledBlock 100000000 1728 19 = 232866 := wheelScaledBlock_step b18 h1747
    have b20 : wheelScaledBlock 100000000 1728 20 = 232866 := wheelScaledBlock_step b19 h1748
    have b21 : wheelScaledBlock 100000000 1728 21 = 232866 := wheelScaledBlock_step b20 h1749
    have b22 : wheelScaledBlock 100000000 1728 22 = 232866 := wheelScaledBlock_step b21 h1750
    have b23 : wheelScaledBlock 100000000 1728 23 = 294140 := wheelScaledBlock_step b22 h1751
    have b24 : wheelScaledBlock 100000000 1728 24 = 294140 := wheelScaledBlock_step b23 h1752
    have b25 : wheelScaledBlock 100000000 1728 25 = 351217 := wheelScaledBlock_step b24 h1753
    have b26 : wheelScaledBlock 100000000 1728 26 = 351217 := wheelScaledBlock_step b25 h1754
    have b27 : wheelScaledBlock 100000000 1728 27 = 351217 := wheelScaledBlock_step b26 h1755
    have b28 : wheelScaledBlock 100000000 1728 28 = 351217 := wheelScaledBlock_step b27 h1756
    have b29 : wheelScaledBlock 100000000 1728 29 = 351217 := wheelScaledBlock_step b28 h1757
    have b30 : wheelScaledBlock 100000000 1728 30 = 351217 := wheelScaledBlock_step b29 h1758
    have b31 : wheelScaledBlock 100000000 1728 31 = 408099 := wheelScaledBlock_step b30 h1759
    have b32 : wheelScaledBlock 100000000 1728 32 = 408099 := wheelScaledBlock_step b31 h1760
    have b33 : wheelScaledBlock 100000000 1728 33 = 408099 := wheelScaledBlock_step b32 h1761
    have b34 : wheelScaledBlock 100000000 1728 34 = 408099 := wheelScaledBlock_step b33 h1762
    have b35 : wheelScaledBlock 100000000 1728 35 = 467622 := wheelScaledBlock_step b34 h1763
    have b36 : wheelScaledBlock 100000000 1728 36 = 467622 := wheelScaledBlock_step b35 h1764
    have b37 : wheelScaledBlock 100000000 1728 37 = 467622 := wheelScaledBlock_step b36 h1765
    have b38 : wheelScaledBlock 100000000 1728 38 = 467622 := wheelScaledBlock_step b37 h1766
    have b39 : wheelScaledBlock 100000000 1728 39 = 467622 := wheelScaledBlock_step b38 h1767
    have b40 : wheelScaledBlock 100000000 1728 40 = 467622 := wheelScaledBlock_step b39 h1768
    exact b40
  ·
    have h1769 : wheelScaledTerm 100000000 1769 = 59523 := by
      rw [wheelScaledTerm_of_factors _ _ [29,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1770 : wheelScaledTerm 100000000 1770 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1771 : wheelScaledTerm 100000000 1771 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1772 : wheelScaledTerm 100000000 1772 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1773 : wheelScaledTerm 100000000 1773 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1774 : wheelScaledTerm 100000000 1774 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1775 : wheelScaledTerm 100000000 1775 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1776 : wheelScaledTerm 100000000 1776 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1777 : wheelScaledTerm 100000000 1777 = 56306 := by
      rw [wheelScaledTerm_of_factors _ _ [1777] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1778 : wheelScaledTerm 100000000 1778 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1779 : wheelScaledTerm 100000000 1779 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1780 : wheelScaledTerm 100000000 1780 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1781 : wheelScaledTerm 100000000 1781 = 61274 := by
      rw [wheelScaledTerm_of_factors _ _ [13,137] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1782 : wheelScaledTerm 100000000 1782 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1783 : wheelScaledTerm 100000000 1783 = 56116 := by
      rw [wheelScaledTerm_of_factors _ _ [1783] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1784 : wheelScaledTerm 100000000 1784 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1785 : wheelScaledTerm 100000000 1785 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1786 : wheelScaledTerm 100000000 1786 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1787 : wheelScaledTerm 100000000 1787 = 55991 := by
      rw [wheelScaledTerm_of_factors _ _ [1787] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1788 : wheelScaledTerm 100000000 1788 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1789 : wheelScaledTerm 100000000 1789 = 55928 := by
      rw [wheelScaledTerm_of_factors _ _ [1789] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1790 : wheelScaledTerm 100000000 1790 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1791 : wheelScaledTerm 100000000 1791 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1792 : wheelScaledTerm 100000000 1792 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1768 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1768 1 = 59523 := wheelScaledBlock_step b0 h1769
    have b2 : wheelScaledBlock 100000000 1768 2 = 59523 := wheelScaledBlock_step b1 h1770
    have b3 : wheelScaledBlock 100000000 1768 3 = 59523 := wheelScaledBlock_step b2 h1771
    have b4 : wheelScaledBlock 100000000 1768 4 = 59523 := wheelScaledBlock_step b3 h1772
    have b5 : wheelScaledBlock 100000000 1768 5 = 59523 := wheelScaledBlock_step b4 h1773
    have b6 : wheelScaledBlock 100000000 1768 6 = 59523 := wheelScaledBlock_step b5 h1774
    have b7 : wheelScaledBlock 100000000 1768 7 = 59523 := wheelScaledBlock_step b6 h1775
    have b8 : wheelScaledBlock 100000000 1768 8 = 59523 := wheelScaledBlock_step b7 h1776
    have b9 : wheelScaledBlock 100000000 1768 9 = 115829 := wheelScaledBlock_step b8 h1777
    have b10 : wheelScaledBlock 100000000 1768 10 = 115829 := wheelScaledBlock_step b9 h1778
    have b11 : wheelScaledBlock 100000000 1768 11 = 115829 := wheelScaledBlock_step b10 h1779
    have b12 : wheelScaledBlock 100000000 1768 12 = 115829 := wheelScaledBlock_step b11 h1780
    have b13 : wheelScaledBlock 100000000 1768 13 = 177103 := wheelScaledBlock_step b12 h1781
    have b14 : wheelScaledBlock 100000000 1768 14 = 177103 := wheelScaledBlock_step b13 h1782
    have b15 : wheelScaledBlock 100000000 1768 15 = 233219 := wheelScaledBlock_step b14 h1783
    have b16 : wheelScaledBlock 100000000 1768 16 = 233219 := wheelScaledBlock_step b15 h1784
    have b17 : wheelScaledBlock 100000000 1768 17 = 233219 := wheelScaledBlock_step b16 h1785
    have b18 : wheelScaledBlock 100000000 1768 18 = 233219 := wheelScaledBlock_step b17 h1786
    have b19 : wheelScaledBlock 100000000 1768 19 = 289210 := wheelScaledBlock_step b18 h1787
    have b20 : wheelScaledBlock 100000000 1768 20 = 289210 := wheelScaledBlock_step b19 h1788
    have b21 : wheelScaledBlock 100000000 1768 21 = 345138 := wheelScaledBlock_step b20 h1789
    have b22 : wheelScaledBlock 100000000 1768 22 = 345138 := wheelScaledBlock_step b21 h1790
    have b23 : wheelScaledBlock 100000000 1768 23 = 345138 := wheelScaledBlock_step b22 h1791
    have b24 : wheelScaledBlock 100000000 1768 24 = 345138 := wheelScaledBlock_step b23 h1792
    exact b24

end Subcubic.Wheel210.Finite

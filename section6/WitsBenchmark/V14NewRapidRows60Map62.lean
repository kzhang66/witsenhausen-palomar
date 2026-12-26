/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Core

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {ρ j z k g : Nat}
private def fee60b107 : Early.Band := ⟨130,35,6700,2389,228716⟩
private theorem fee60b107_ok : Early.Paid fee60b107 := by decide +kernel
private def fee60b1721 : Early.Band := ⟨80,36,4000,4000,49600001⟩
private theorem fee60b1721_ok : Early.Raised fee60b1721 := by decide +kernel
private def fee60b1723 : Early.Band := ⟨88,36,4000,4000,18560001⟩
private theorem fee60b1723_ok : Early.Raised fee60b1723 := by decide +kernel
private def fee60b1728 : Early.Band := ⟨110,36,5800,2759,1011276⟩
private theorem fee60b1728_ok : Early.Raised fee60b1728 := by decide +kernel
private def fee60b1731 : Early.Band := ⟨130,36,6675,2398,1317627⟩
private theorem fee60b1731_ok : Early.Raised fee60b1731 := by decide +kernel
private def fee60b1742 : Early.Band := ⟨84,37,4000,4000,44080001⟩
private theorem fee60b1742_ok : Early.Raised fee60b1742 := by decide +kernel
private def fee60b1745 : Early.Band := ⟨96,37,4100,3903,1776755⟩
private theorem fee60b1745_ok : Early.Raised fee60b1745 := by decide +kernel
private def fee60b1750 : Early.Band := ⟨120,37,6425,2491,4112030⟩
private theorem fee60b1750_ok : Early.Raised fee60b1750 := by decide +kernel
private def fee60b1762 : Early.Band := ⟨84,38,4000,4000,54080001⟩
private theorem fee60b1762_ok : Early.Raised fee60b1762 := by decide +kernel
private def fee60b1763 : Early.Band := ⟨88,38,4000,4000,38560001⟩
private theorem fee60b1763_ok : Early.Raised fee60b1763 := by decide +kernel
private def fee60b1765 : Early.Band := ⟨96,38,4000,4000,7520001⟩
private theorem fee60b1765_ok : Early.Raised fee60b1765 := by decide +kernel
private def fee60b1766 : Early.Band := ⟨100,38,4375,3658,6113501⟩
private theorem fee60b1766_ok : Early.Raised fee60b1766 := by decide +kernel
private def fee60b1769 : Early.Band := ⟨115,38,5975,2678,8818257⟩
private theorem fee60b1769_ok : Early.Raised fee60b1769 := by decide +kernel
private def fee60b1770 : Early.Band := ⟨120,38,6400,2500,9434408⟩
private theorem fee60b1770_ok : Early.Raised fee60b1770 := by decide +kernel
private def fee60b1783 : Early.Band := ⟨88,39,4000,4000,48560001⟩
private theorem fee60b1783_ok : Early.Raised fee60b1783 := by decide +kernel
private def fee60b1784 : Early.Band := ⟨92,39,4000,4000,33040001⟩
private theorem fee60b1784_ok : Early.Raised fee60b1784 := by decide +kernel
private def fee60b1786 : Early.Band := ⟨100,39,4300,3721,13794524⟩
private theorem fee60b1786_ok : Early.Raised fee60b1786 := by decide +kernel
private def fee60b1789 : Early.Band := ⟨115,39,5900,2712,17618212⟩
private theorem fee60b1789_ok : Early.Raised fee60b1789 := by decide +kernel
private def fee60b1793 : Early.Band := ⟨150,39,7150,2238,14238990⟩
private theorem fee60b1793_ok : Early.Raised fee60b1793 := by decide +kernel
private def fee60b7076 : Early.Band := ⟨76,35,4000,4000,55120001⟩
private theorem fee60b7076_ok : Early.Paid fee60b7076 := by decide +kernel
private def fee60b7079 : Early.Band := ⟨79,35,4000,4000,43480001⟩
private theorem fee60b7079_ok : Early.Paid fee60b7079 := by decide +kernel
private def fee60b7087 : Early.Band := ⟨87,35,4000,4000,12440001⟩
private theorem fee60b7087_ok : Early.Paid fee60b7087 := by decide +kernel
private def fee60b7109 : Early.Band := ⟨109,35,5900,2712,112870⟩
private theorem fee60b7109_ok : Early.Paid fee60b7109 := by decide +kernel
private def fee60b7165 : Early.Band := ⟨165,35,7550,2120,322170⟩
private theorem fee60b7165_ok : Early.Paid fee60b7165 := by decide +kernel
private theorem rectangle60_34x0zone76 : FirstGrid.Region fee60b7076 high995 34 28075 33500 78 := by decide +kernel
private theorem rectangle60_34x0zone79 : FirstGrid.Region fee60b7079 high995 34 28075 33500 86 := by decide +kernel
private theorem rectangle60_34x0zone87 : FirstGrid.Region fee60b7087 high995 34 28075 33500 108 := by decide +kernel
private theorem rectangle60_34x0zone109 : FirstGrid.Region fee60b7109 high995 34 28075 33500 130 := by decide +kernel
private theorem rectangle60_34x0zone131 : FirstGrid.Region fee60b107 high596 34 28075 33500 165 := by decide +kernel
private theorem rectangle60_34x0zone166 : FirstGrid.Region fee60b7165 high736 34 28075 33500 167 := by decide +kernel
private def rectangle60_35x0cut995 : Quote := {high995 with k := 35}
private theorem rectangle60_35x0zone76 : Band rectangle60_35x0cut995 35 28075 33500 1900 2000 1652 := by decide +kernel
private theorem rectangle60_35x0zone81 : FirstGrid.Region fee60b1721 high995 35 28075 33500 87 := by decide +kernel
private theorem rectangle60_35x0zone88 : FirstGrid.Region fee60b1723 high995 35 28075 33500 109 := by decide +kernel
private theorem rectangle60_35x0zone110 : FirstGrid.Region fee60b1728 high995 35 28075 33500 134 := by decide +kernel
private theorem rectangle60_35x0zone135 : FirstGrid.Region fee60b1731 high646 35 28075 33500 166 := by decide +kernel
private theorem rectangle60_36x0zone76 : Band high995 36 28075 33500 1900 2100 1687 := by decide +kernel
private theorem rectangle60_36x0zone85 : FirstGrid.Region fee60b1742 high995 36 28075 33500 96 := by decide +kernel
private theorem rectangle60_36x0zone97 : FirstGrid.Region fee60b1745 high995 36 28075 33500 127 := by decide +kernel
private theorem rectangle60_36x0zone128 : FirstGrid.Region fee60b1750 high596 36 28075 33500 164 := by decide +kernel
private def rectangle60_37x0cut994 : Quote := {high994 with k := 37}
private theorem rectangle60_37x0zone76 : Band rectangle60_37x0cut994 37 28075 31635 1900 2000 1721 := by decide +kernel
private theorem rectangle60_37x0zone81 : Band rectangle60_37x0cut994 37 28075 31635 2025 2075 1663 := by decide +kernel
private theorem rectangle60_37x0zone84 : FirstGrid.Region fee60b1762 high994 37 28075 31635 87 := by decide +kernel
private theorem rectangle60_37x0zone88 : FirstGrid.Region fee60b1763 high994 37 28075 31635 96 := by decide +kernel
private theorem rectangle60_37x0zone97 : FirstGrid.Region fee60b1765 high994 37 28075 31635 116 := by decide +kernel
private theorem rectangle60_37x0zone117 : FirstGrid.Region fee60b1769 high573 37 28075 31635 163 := by decide +kernel
private def rectangle60_37x1cut994 : Quote := {high994 with k := 37}
private theorem rectangle60_37x1zone76 : Band rectangle60_37x1cut994 37 31636 33500 1900 2175 1721 := by decide +kernel
private theorem rectangle60_37x1zone88 : FirstGrid.Region fee60b1763 high994 37 31636 33500 101 := by decide +kernel
private theorem rectangle60_37x1zone102 : FirstGrid.Region fee60b1766 high994 37 31636 33500 124 := by decide +kernel
private theorem rectangle60_37x1zone125 : FirstGrid.Region fee60b1770 high573 37 31636 33500 163 := by decide +kernel
private def rectangle60_38x0cut994 : Quote := {high994 with k := 38}
private theorem rectangle60_38x0zone76 : Band rectangle60_38x0cut994 38 28075 33500 1900 2050 1756 := by decide +kernel
private theorem rectangle60_38x0zone83 : Band rectangle60_38x0cut994 38 28075 33500 2075 2150 1675 := by decide +kernel
private theorem rectangle60_38x0zone87 : Band rectangle60_38x0cut994 38 28075 33500 2175 2200 1631 := by decide +kernel
private theorem rectangle60_38x0zone89 : FirstGrid.Region fee60b1783 high994 38 28075 33500 93 := by decide +kernel
private theorem rectangle60_38x0zone94 : FirstGrid.Region fee60b1784 high994 38 28075 33500 103 := by decide +kernel
private theorem rectangle60_38x0zone104 : FirstGrid.Region fee60b1786 high994 38 28075 33500 117 := by decide +kernel
private theorem rectangle60_38x0zone118 : FirstGrid.Region fee60b1789 high573 38 28075 33500 158 := by decide +kernel
private theorem rectangle60_38x0zone159 : FirstGrid.Region fee60b1793 high733 38 28075 33500 162 := by decide +kernel

theorem rectangle60_34x0 (hk : 34 ≤ k) (hu : k < 35)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 167) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h78 : z ≤ 78
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b7076_ok) .usehigh995 rectangle60_34x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)
  by_cases h86 : z ≤ 86
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b7079_ok) .usehigh995 rectangle60_34x0zone79 hg hr hR
      (show 79 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)
  by_cases h108 : z ≤ 108
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b7087_ok) .usehigh995 rectangle60_34x0zone87 hg hr hR
      (show 87 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)
  by_cases h130 : z ≤ 130
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b7109_ok) .usehigh995 rectangle60_34x0zone109 hg hr hR
      (show 109 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)
  by_cases h165 : z ≤ 165
  · have hg : 1180 ≤ g := corner (d:=131) (t:=148) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b107_ok) .usehigh596 rectangle60_34x0zone131 hg hr hR
      (show 130 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)
  have hg : 1460 ≤ g := corner (d:=166) (t:=179) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b7165_ok) .usehigh736 rectangle60_34x0zone166 hg hr hR
    (show 165 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 35 by omega)


theorem rectangle60_35x0 (hk : 35 ≤ k) (hu : k < 36)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 166) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h80 : z ≤ 80
  · have hg : 1040 ≤ g := by omega
    exact Hit.late (.limit (k:=35) .usehigh995 (by decide)) rectangle60_35x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 35 by omega)
  by_cases h87 : z ≤ 87
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1721_ok) .usehigh995 rectangle60_35x0zone81 hg hr hR
      (show 80 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 36 by omega)
  by_cases h109 : z ≤ 109
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1723_ok) .usehigh995 rectangle60_35x0zone88 hg hr hR
      (show 88 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 36 by omega)
  by_cases h134 : z ≤ 134
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1728_ok) .usehigh995 rectangle60_35x0zone110 hg hr hR
      (show 110 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 36 by omega)
  have hg : 1280 ≤ g := corner (d:=135) (t:=153) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1731_ok) .usehigh646 rectangle60_35x0zone135 hg hr hR
    (show 130 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 36 by omega)


theorem rectangle60_36x0 (hk : 36 ≤ k) (hu : k < 37)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 164) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h84 : z ≤ 84
  · have hg : 1040 ≤ g := by omega
    exact Hit.late .usehigh995 rectangle60_36x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 36 by omega)
  by_cases h96 : z ≤ 96
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1742_ok) .usehigh995 rectangle60_36x0zone85 hg hr hR
      (show 84 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 37 by omega)
  by_cases h127 : z ≤ 127
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1745_ok) .usehigh995 rectangle60_36x0zone97 hg hr hR
      (show 96 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 37 by omega)
  have hg : 1180 ≤ g := corner (d:=128) (t:=148) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1750_ok) .usehigh596 rectangle60_36x0zone128 hg hr hR
    (show 120 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 37 by omega)


theorem rectangle60_37x0 (hk : 37 ≤ k) (hu : k < 38)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 31635) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 163) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h80 : z ≤ 80
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=37) .usehigh994 (by decide)) rectangle60_37x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 37 by omega)
  by_cases h83 : z ≤ 83
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=37) .usehigh994 (by decide)) rectangle60_37x0zone81 hg hr hR
      (by omega) (by omega) hk (show k ≤ 37 by omega)
  by_cases h87 : z ≤ 87
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1762_ok) .usehigh994 rectangle60_37x0zone84 hg hr hR
      (show 84 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 38 by omega)
  by_cases h96 : z ≤ 96
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1763_ok) .usehigh994 rectangle60_37x0zone88 hg hr hR
      (show 88 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 38 by omega)
  by_cases h116 : z ≤ 116
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1765_ok) .usehigh994 rectangle60_37x0zone97 hg hr hR
      (show 96 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 38 by omega)
  have hg : 1140 ≤ g := corner (d:=117) (t:=140) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1769_ok) .usehigh573 rectangle60_37x0zone117 hg hr hR
    (show 115 ≤ z by omega) (by omega) hk (show k ≤ 38 by omega) (show k < 38 by omega)


theorem rectangle60_37x1 (hk : 37 ≤ k) (hu : k < 38)
    (hr : 31636 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 163) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h87 : z ≤ 87
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=37) .usehigh994 (by decide)) rectangle60_37x1zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 37 by omega)
  by_cases h101 : z ≤ 101
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1763_ok) .usehigh994 rectangle60_37x1zone88 hg hr hR
      (show 88 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 38 by omega)
  by_cases h124 : z ≤ 124
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1766_ok) .usehigh994 rectangle60_37x1zone102 hg hr hR
      (show 100 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 38 by omega)
  have hg : 1140 ≤ g := corner (d:=125) (t:=147) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1770_ok) .usehigh573 rectangle60_37x1zone125 hg hr hR
    (show 120 ≤ z by omega) (by omega) hk (show k ≤ 38 by omega) (show k < 38 by omega)


theorem rectangle60_38x0 (hk : 38 ≤ k) (hu : k < 39)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1040 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 162) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h82 : z ≤ 82
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=38) .usehigh994 (by decide)) rectangle60_38x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 38 by omega)
  by_cases h86 : z ≤ 86
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=38) .usehigh994 (by decide)) rectangle60_38x0zone83 hg hr hR
      (by omega) (by omega) hk (show k ≤ 38 by omega)
  by_cases h88 : z ≤ 88
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=38) .usehigh994 (by decide)) rectangle60_38x0zone87 hg hr hR
      (by omega) (by omega) hk (show k ≤ 38 by omega)
  by_cases h93 : z ≤ 93
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1783_ok) .usehigh994 rectangle60_38x0zone89 hg hr hR
      (show 88 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 39 by omega)
  by_cases h103 : z ≤ 103
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1784_ok) .usehigh994 rectangle60_38x0zone94 hg hr hR
      (show 92 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 39 by omega)
  by_cases h117 : z ≤ 117
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1786_ok) .usehigh994 rectangle60_38x0zone104 hg hr hR
      (show 100 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 39 by omega)
  by_cases h158 : z ≤ 158
  · have hg : 1140 ≤ g := corner (d:=118) (t:=142) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inr fee60b1789_ok) .usehigh573 rectangle60_38x0zone118 hg hr hR
      (show 115 ≤ z by omega) (by omega) hk (show k ≤ 38 by omega) (show k < 39 by omega)
  have hg : 1460 ≤ g := corner (d:=159) (t:=177) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1793_ok) .usehigh733 rectangle60_38x0zone159 hg hr hR
    (show 150 ≤ z by omega) (by omega) hk (show k ≤ 38 by omega) (show k < 39 by omega)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Core

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {ρ j z k g : Nat}
private def fee60b1804 : Early.Band := ⟨92,40,4000,4000,43040001⟩
private theorem fee60b1804_ok : Early.Raised fee60b1804 := by decide +kernel
private def fee60b1806 : Early.Band := ⟨100,40,4425,3616,29828805⟩
private theorem fee60b1806_ok : Early.Raised fee60b1806 := by decide +kernel
private def fee60b1808 : Early.Band := ⟨110,40,4850,3299,26875726⟩
private theorem fee60b1808_ok : Early.Raised fee60b1808 := by decide +kernel
private def fee60b1812 : Early.Band := ⟨140,40,5975,2678,21053546⟩
private theorem fee60b1812_ok : Early.Raised fee60b1812 := by decide +kernel
private def fee60b1829 : Early.Band := ⟨115,41,4250,3765,37190629⟩
private theorem fee60b1829_ok : Early.Raised fee60b1829 := by decide +kernel
private def fee60b1830 : Early.Band := ⟨120,41,4475,3576,35437531⟩
private theorem fee60b1830_ok : Early.Raised fee60b1830 := by decide +kernel
private def fee60b1831 : Early.Band := ⟨130,41,4850,3299,32026694⟩
private theorem fee60b1831_ok : Early.Raised fee60b1831 := by decide +kernel
private def fee60b1833 : Early.Band := ⟨150,41,5575,2870,27272567⟩
private theorem fee60b1833_ok : Early.Raised fee60b1833 := by decide +kernel
private def rectangle60_39x0cut994 : Quote := {high994 with k := 39}
private theorem rectangle60_39x0zone76 : Band rectangle60_39x0cut994 39 28075 33500 1900 2125 1790 := by decide +kernel
private theorem rectangle60_39x0zone86 : Band rectangle60_39x0cut994 39 28075 33500 2150 2275 1674 := by decide +kernel
private theorem rectangle60_39x0zone92 : FirstGrid.Region fee60b1804 high994 39 28075 33500 101 := by decide +kernel
private theorem rectangle60_39x0zone102 : FirstGrid.Region fee60b1806 high994 39 28075 33500 113 := by decide +kernel
private theorem rectangle60_39x0zone114 : FirstGrid.Region fee60b1808 high560 39 28075 33500 139 := by decide +kernel
private theorem rectangle60_39x0zone140 : FirstGrid.Region fee60b1812 high650 39 28075 33500 161 := by decide +kernel
private def rectangle60_40x0cut994 : Quote := {high994 with k := 40}
private theorem rectangle60_40x0zone76 : Band rectangle60_40x0cut994 40 28075 30036 1900 2300 1823 := by decide +kernel
private theorem rectangle60_40x0zone93 : Band rectangle60_40x0cut994 40 28075 30036 2325 2525 1632 := by decide +kernel
private theorem rectangle60_40x0zone102 : Band rectangle60_40x0cut994 40 28075 30036 2550 2625 1543 := by decide +kernel
private theorem rectangle60_40x0zone106 : Band rectangle60_40x0cut994 40 28075 30036 2650 2650 1507 := by decide +kernel
private theorem rectangle60_40x0zone107 : Band rectangle60_40x0cut994 40 28075 30036 2675 2675 1498 := by decide +kernel
private def rectangle60_40x0cut541 : Quote := {high541 with k := 40}
private theorem rectangle60_40x0zone108 : Band rectangle60_40x0cut541 40 28075 30036 2700 2950 1489 := by decide +kernel
private theorem rectangle60_40x0zone119 : FirstGrid.Region fee60b1829 high560 40 28075 30036 132 := by decide +kernel
private theorem rectangle60_40x0zone133 : FirstGrid.Region fee60b1831 high640 40 28075 30036 158 := by decide +kernel
private theorem rectangle60_40x0zone159 : FirstGrid.Region fee60b1833 high650 40 28075 30036 160 := by decide +kernel
private def rectangle60_40x1cut994 : Quote := {high994 with k := 40}
private theorem rectangle60_40x1zone76 : Band rectangle60_40x1cut994 40 30037 33500 1900 2350 1823 := by decide +kernel
private theorem rectangle60_40x1zone95 : Band rectangle60_40x1cut994 40 30037 33500 2375 2575 1612 := by decide +kernel
private theorem rectangle60_40x1zone104 : Band rectangle60_40x1cut994 40 30037 33500 2600 2650 1525 := by decide +kernel
private theorem rectangle60_40x1zone107 : Band rectangle60_40x1cut994 40 30037 33500 2675 2700 1498 := by decide +kernel
private def rectangle60_40x1cut541 : Quote := {high541 with k := 40}
private theorem rectangle60_40x1zone109 : Band rectangle60_40x1cut541 40 30037 33500 2725 3000 1480 := by decide +kernel
private theorem rectangle60_40x1zone121 : FirstGrid.Region fee60b1830 high560 40 30037 33500 138 := by decide +kernel
private theorem rectangle60_40x1zone139 : FirstGrid.Region fee60b1831 high650 40 30037 33500 160 := by decide +kernel
private def rectangle60_41x0cut994 : Quote := {high994 with k := 41}
private theorem rectangle60_41x0zone76 : Band rectangle60_41x0cut994 41 28075 33500 1900 2300 1857 := by decide +kernel
private theorem rectangle60_41x0zone93 : Band rectangle60_41x0cut994 41 28075 33500 2325 2525 1664 := by decide +kernel
private theorem rectangle60_41x0zone102 : Band rectangle60_41x0cut994 41 28075 33500 2550 2625 1574 := by decide +kernel
private theorem rectangle60_41x0zone106 : Band rectangle60_41x0cut994 41 28075 33500 2650 2675 1536 := by decide +kernel
private theorem rectangle60_41x0zone108 : Band high541 41 28075 33500 2700 2975 1518 := by decide +kernel
private theorem rectangle60_41x0zone120 : Band high560 41 28075 33500 3000 3225 1416 := by decide +kernel
private theorem rectangle60_41x0zone130 : Band high560 41 28075 33500 3250 3350 1340 := by decide +kernel
private theorem rectangle60_41x0zone135 : Band high650 41 28075 33500 3375 3950 1304 := by decide +kernel
private theorem rectangle60_42x0zone76 : Band high994 42 28075 33500 1900 2400 1890 := by decide +kernel
private theorem rectangle60_42x0zone97 : Band high994 42 28075 33500 2425 2650 1654 := by decide +kernel
private def rectangle60_42x0cut548 : Quote := {high548 with k := 42}
private theorem rectangle60_42x0zone107 : Band rectangle60_42x0cut548 42 28075 33500 2675 2825 1557 := by decide +kernel
private def rectangle60_42x0cut550 : Quote := {high550 with k := 42}
private theorem rectangle60_42x0zone114 : Band rectangle60_42x0cut550 42 28075 33500 2850 2975 1495 := by decide +kernel
private theorem rectangle60_42x0zone120 : Band rectangle60_42x0cut550 42 28075 33500 3000 3050 1445 := by decide +kernel
private def rectangle60_42x0cut600 : Quote := {high600 with k := 42}
private theorem rectangle60_42x0zone123 : Band rectangle60_42x0cut600 42 28075 33500 3075 3200 1421 := by decide +kernel
private theorem rectangle60_42x0zone129 : Band rectangle60_42x0cut600 42 28075 33500 3225 3275 1374 := by decide +kernel
private def rectangle60_42x0cut640 : Quote := {high640 with k := 42}
private theorem rectangle60_42x0zone132 : Band rectangle60_42x0cut640 42 28075 33500 3300 3800 1352 := by decide +kernel
private theorem rectangle60_42x0zone153 : Band rectangle60_42x0cut640 42 28075 33500 3825 3925 1213 := by decide +kernel

theorem rectangle60_39x0 (hk : 39 ≤ k) (hu : k < 40)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1020 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 161) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h85 : z ≤ 85
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=39) .usehigh994 (by decide)) rectangle60_39x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 39 by omega)
  by_cases h91 : z ≤ 91
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=39) .usehigh994 (by decide)) rectangle60_39x0zone86 hg hr hR
      (by omega) (by omega) hk (show k ≤ 39 by omega)
  by_cases h101 : z ≤ 101
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1804_ok) .usehigh994 rectangle60_39x0zone92 hg hr hR
      (show 92 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 40 by omega)
  by_cases h113 : z ≤ 113
  · have hg : 1020 ≤ g := by omega
    exact Hit.early (Or.inr fee60b1806_ok) .usehigh994 rectangle60_39x0zone102 hg hr hR
      (show 100 ≤ z by omega) (by omega) hk (show k ≤ 42 by omega) (show k < 40 by omega)
  by_cases h139 : z ≤ 139
  · have hg : 1120 ≤ g := corner (d:=114) (t:=140) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inr fee60b1808_ok) .usehigh560 rectangle60_39x0zone114 hg hr hR
      (show 110 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 40 by omega)
  have hg : 1300 ≤ g := corner (d:=140) (t:=162) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1812_ok) .usehigh650 rectangle60_39x0zone140 hg hr hR
    (show 140 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 40 by omega)


theorem rectangle60_40x0 (hk : 40 ≤ k) (hu : k < 41)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 30036) (_hm : 1020 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 160) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h92 : z ≤ 92
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h101 : z ≤ 101
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x0zone93 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h105 : z ≤ 105
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x0zone102 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h106 : z ≤ 106
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x0zone106 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h107 : z ≤ 107
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x0zone107 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h118 : z ≤ 118
  · have hg : 1080 ≤ g := corner (d:=108) (t:=137) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=40) .usehigh541 (by decide)) rectangle60_40x0zone108 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h132 : z ≤ 132
  · have hg : 1120 ≤ g := corner (d:=119) (t:=146) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inr fee60b1829_ok) .usehigh560 rectangle60_40x0zone119 hg hr hR
      (show 115 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 41 by omega)
  by_cases h158 : z ≤ 158
  · have hg : 1280 ≤ g := corner (d:=133) (t:=157) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inr fee60b1831_ok) .usehigh640 rectangle60_40x0zone133 hg hr hR
      (show 130 ≤ z by omega) (by omega) hk (show k ≤ 48 by omega) (show k < 41 by omega)
  have hg : 1300 ≤ g := corner (d:=159) (t:=180) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1833_ok) .usehigh650 rectangle60_40x0zone159 hg hr hR
    (show 150 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 41 by omega)


theorem rectangle60_40x1 (hk : 40 ≤ k) (hu : k < 41)
    (hr : 30037 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1020 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 160) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h94 : z ≤ 94
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x1zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h103 : z ≤ 103
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x1zone95 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h106 : z ≤ 106
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x1zone104 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h108 : z ≤ 108
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=40) .usehigh994 (by decide)) rectangle60_40x1zone107 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h120 : z ≤ 120
  · have hg : 1080 ≤ g := corner (d:=109) (t:=138) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=40) .usehigh541 (by decide)) rectangle60_40x1zone109 hg hr hR
      (by omega) (by omega) hk (show k ≤ 40 by omega)
  by_cases h138 : z ≤ 138
  · have hg : 1120 ≤ g := corner (d:=121) (t:=147) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inr fee60b1830_ok) .usehigh560 rectangle60_40x1zone121 hg hr hR
      (show 120 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 41 by omega)
  have hg : 1300 ≤ g := corner (d:=139) (t:=162) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inr fee60b1831_ok) .usehigh650 rectangle60_40x1zone139 hg hr hR
    (show 130 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 41 by omega)


theorem rectangle60_41x0 (hk : 41 ≤ k) (hu : k < 42)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1020 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 158) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h92 : z ≤ 92
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=41) .usehigh994 (by decide)) rectangle60_41x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h101 : z ≤ 101
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=41) .usehigh994 (by decide)) rectangle60_41x0zone93 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h105 : z ≤ 105
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=41) .usehigh994 (by decide)) rectangle60_41x0zone102 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h107 : z ≤ 107
  · have hg : 1020 ≤ g := by omega
    exact Hit.late (.limit (k:=41) .usehigh994 (by decide)) rectangle60_41x0zone106 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h119 : z ≤ 119
  · have hg : 1080 ≤ g := corner (d:=108) (t:=138) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late .usehigh541 rectangle60_41x0zone108 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h129 : z ≤ 129
  · have hg : 1120 ≤ g := corner (d:=120) (t:=148) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late .usehigh560 rectangle60_41x0zone120 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  by_cases h134 : z ≤ 134
  · have hg : 1120 ≤ g := corner (d:=130) (t:=156) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late .usehigh560 rectangle60_41x0zone130 hg hr hR
      (by omega) (by omega) hk (show k ≤ 41 by omega)
  have hg : 1300 ≤ g := corner (d:=135) (t:=160) hk (by omega) (by decide) (by decide) _hp
  exact Hit.late .usehigh650 rectangle60_41x0zone135 hg hr hR
    (by omega) (by omega) hk (show k ≤ 41 by omega)


theorem rectangle60_42x0 (hk : 42 ≤ k) (hu : k < 43)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1020 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 157) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h96 : z ≤ 96
  · have hg : 1020 ≤ g := by omega
    exact Hit.late .usehigh994 rectangle60_42x0zone76 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h106 : z ≤ 106
  · have hg : 1020 ≤ g := by omega
    exact Hit.late .usehigh994 rectangle60_42x0zone97 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h113 : z ≤ 113
  · have hg : 1080 ≤ g := corner (d:=107) (t:=139) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh548 (by decide)) rectangle60_42x0zone107 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h119 : z ≤ 119
  · have hg : 1100 ≤ g := corner (d:=114) (t:=144) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh550 (by decide)) rectangle60_42x0zone114 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h122 : z ≤ 122
  · have hg : 1100 ≤ g := corner (d:=120) (t:=149) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh550 (by decide)) rectangle60_42x0zone120 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h128 : z ≤ 128
  · have hg : 1200 ≤ g := corner (d:=123) (t:=152) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh600 (by decide)) rectangle60_42x0zone123 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h131 : z ≤ 131
  · have hg : 1200 ≤ g := corner (d:=129) (t:=156) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh600 (by decide)) rectangle60_42x0zone129 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  by_cases h152 : z ≤ 152
  · have hg : 1280 ≤ g := corner (d:=132) (t:=159) hk (by omega) (by decide) (by decide) _hp
    exact Hit.late (.limit (k:=42) .usehigh640 (by decide)) rectangle60_42x0zone132 hg hr hR
      (by omega) (by omega) hk (show k ≤ 42 by omega)
  have hg : 1280 ≤ g := corner (d:=153) (t:=177) hk (by omega) (by decide) (by decide) _hp
  exact Hit.late (.limit (k:=42) .usehigh640 (by decide)) rectangle60_42x0zone153 hg hr hR
    (by omega) (by omega) hk (show k ≤ 42 by omega)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60

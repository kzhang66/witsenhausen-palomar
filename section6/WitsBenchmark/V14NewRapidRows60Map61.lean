/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Core

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {ρ j z k g : Nat}
private def fee60b117 : Early.Band := ⟨130,32,6725,2380,0⟩
private theorem fee60b117_ok : Early.Paid fee60b117 := by decide +kernel
private def fee60b6076 : Early.Band := ⟨76,30,4000,4000,5120001⟩
private theorem fee60b6076_ok : Early.Paid fee60b6076 := by decide +kernel
private def fee60b6125 : Early.Band := ⟨125,30,6650,2407,0⟩
private theorem fee60b6125_ok : Early.Paid fee60b6125 := by decide +kernel
private def fee60b6159 : Early.Band := ⟨159,30,7500,2134,0⟩
private theorem fee60b6159_ok : Early.Paid fee60b6159 := by decide +kernel
private def fee60b6276 : Early.Band := ⟨76,31,4000,4000,15120001⟩
private theorem fee60b6276_ok : Early.Paid fee60b6276 := by decide +kernel
private def fee60b6296 : Early.Band := ⟨96,31,5650,2832,0⟩
private theorem fee60b6296_ok : Early.Paid fee60b6296 := by decide +kernel
private def fee60b6300 : Early.Band := ⟨100,31,6000,2667,0⟩
private theorem fee60b6300_ok : Early.Paid fee60b6300 := by decide +kernel
private def fee60b6310 : Early.Band := ⟨110,31,6250,2560,0⟩
private theorem fee60b6310_ok : Early.Paid fee60b6310 := by decide +kernel
private def fee60b6322 : Early.Band := ⟨122,31,6550,2443,0⟩
private theorem fee60b6322_ok : Early.Paid fee60b6322 := by decide +kernel
private def fee60b6326 : Early.Band := ⟨126,31,6650,2407,0⟩
private theorem fee60b6326_ok : Early.Paid fee60b6326 := by decide +kernel
private def fee60b6338 : Early.Band := ⟨138,31,6950,2303,0⟩
private theorem fee60b6338_ok : Early.Paid fee60b6338 := by decide +kernel
private def fee60b6344 : Early.Band := ⟨144,31,7100,2254,0⟩
private theorem fee60b6344_ok : Early.Paid fee60b6344 := by decide +kernel
private def fee60b6356 : Early.Band := ⟨156,31,7400,2163,0⟩
private theorem fee60b6356_ok : Early.Paid fee60b6356 := by decide +kernel
private def fee60b6476 : Early.Band := ⟨76,32,4000,4000,25120001⟩
private theorem fee60b6476_ok : Early.Paid fee60b6476 := by decide +kernel
private def fee60b6484 : Early.Band := ⟨84,32,4150,3856,0⟩
private theorem fee60b6484_ok : Early.Paid fee60b6484 := by decide +kernel
private def fee60b6504 : Early.Band := ⟨104,32,6100,2623,1⟩
private theorem fee60b6504_ok : Early.Paid fee60b6504 := by decide +kernel
private def fee60b6516 : Early.Band := ⟨116,32,6400,2500,1⟩
private theorem fee60b6516_ok : Early.Paid fee60b6516 := by decide +kernel
private def fee60b6520 : Early.Band := ⟨120,32,6500,2462,1⟩
private theorem fee60b6520_ok : Early.Paid fee60b6520 := by decide +kernel
private def fee60b6541 : Early.Band := ⟨141,32,7000,2286,0⟩
private theorem fee60b6541_ok : Early.Paid fee60b6541 := by decide +kernel
private def fee60b6547 : Early.Band := ⟨147,32,7150,2238,0⟩
private theorem fee60b6547_ok : Early.Paid fee60b6547 := by decide +kernel
private def fee60b6559 : Early.Band := ⟨159,32,7450,2148,0⟩
private theorem fee60b6559_ok : Early.Paid fee60b6559 := by decide +kernel
private def fee60b6562 : Early.Band := ⟨162,32,7550,2120,1⟩
private theorem fee60b6562_ok : Early.Paid fee60b6562 := by decide +kernel
private def fee60b6565 : Early.Band := ⟨165,32,7600,2106,0⟩
private theorem fee60b6565_ok : Early.Paid fee60b6565 := by decide +kernel
private def fee60b6676 : Early.Band := ⟨76,33,4000,4000,35120001⟩
private theorem fee60b6676_ok : Early.Paid fee60b6676 := by decide +kernel
private def fee60b6682 : Early.Band := ⟨82,33,4000,4000,11840001⟩
private theorem fee60b6682_ok : Early.Paid fee60b6682 := by decide +kernel
private def fee60b6699 : Early.Band := ⟨99,33,5400,2963,0⟩
private theorem fee60b6699_ok : Early.Paid fee60b6699 := by decide +kernel
private def fee60b6718 : Early.Band := ⟨118,33,6400,2500,0⟩
private theorem fee60b6718_ok : Early.Paid fee60b6718 := by decide +kernel
private def fee60b6735 : Early.Band := ⟨135,33,6850,2336,119⟩
private theorem fee60b6735_ok : Early.Paid fee60b6735 := by decide +kernel
private def fee60b6753 : Early.Band := ⟨153,33,7300,2192,2576⟩
private theorem fee60b6753_ok : Early.Paid fee60b6753 := by decide +kernel
private def fee60b6876 : Early.Band := ⟨76,34,4000,4000,45120001⟩
private theorem fee60b6876_ok : Early.Paid fee60b6876 := by decide +kernel
private def fee60b6880 : Early.Band := ⟨80,34,4000,4000,29600001⟩
private theorem fee60b6880_ok : Early.Paid fee60b6880 := by decide +kernel
private def fee60b6892 : Early.Band := ⟨92,34,4450,3596,0⟩
private theorem fee60b6892_ok : Early.Paid fee60b6892 := by decide +kernel
private def fee60b6917 : Early.Band := ⟨117,34,6350,2520,16216⟩
private theorem fee60b6917_ok : Early.Paid fee60b6917 := by decide +kernel
private def fee60b6941 : Early.Band := ⟨141,34,6950,2303,43773⟩
private theorem fee60b6941_ok : Early.Paid fee60b6941 := by decide +kernel
private theorem rectangle60_29x0zone76 : FirstGrid.Region fee60b6076 high991 29 28075 33500 99 := by decide +kernel
private theorem rectangle60_29x0zone100 : FirstGrid.Region fee60b6300 high991 29 28075 33500 121 := by decide +kernel
private theorem rectangle60_29x0zone122 : FirstGrid.Region fee60b6322 high991 29 28075 33500 124 := by decide +kernel
private theorem rectangle60_29x0zone125 : FirstGrid.Region fee60b6125 high589 29 28075 33500 145 := by decide +kernel
private theorem rectangle60_29x0zone146 : FirstGrid.Region fee60b6344 high639 29 28075 33500 160 := by decide +kernel
private theorem rectangle60_29x0zone161 : FirstGrid.Region fee60b6159 high709 29 28075 33500 173 := by decide +kernel
private theorem rectangle60_30x0zone76 : FirstGrid.Region fee60b6276 high991 30 28075 33134 95 := by decide +kernel
private theorem rectangle60_30x0zone96 : FirstGrid.Region fee60b6296 high991 30 28075 33134 125 := by decide +kernel
private theorem rectangle60_30x0zone126 : FirstGrid.Region fee60b6326 high596 30 28075 33134 140 := by decide +kernel
private theorem rectangle60_30x0zone141 : FirstGrid.Region fee60b6541 high646 30 28075 33134 156 := by decide +kernel
private theorem rectangle60_30x0zone157 : FirstGrid.Region fee60b6356 high646 30 28075 33134 158 := by decide +kernel
private theorem rectangle60_30x0zone159 : FirstGrid.Region fee60b6559 high736 30 28075 33134 172 := by decide +kernel
private theorem rectangle60_30x1zone76 : FirstGrid.Region fee60b6276 high991 30 33135 33500 109 := by decide +kernel
private theorem rectangle60_30x1zone110 : FirstGrid.Region fee60b6310 high991 30 33135 33500 137 := by decide +kernel
private theorem rectangle60_30x1zone138 : FirstGrid.Region fee60b6338 high646 30 33135 33500 164 := by decide +kernel
private theorem rectangle60_30x1zone165 : FirstGrid.Region fee60b6565 high736 30 33135 33500 172 := by decide +kernel
private theorem rectangle60_31x0zone76 : FirstGrid.Region fee60b6476 high995 31 28075 33500 83 := by decide +kernel
private theorem rectangle60_31x0zone84 : FirstGrid.Region fee60b6484 high995 31 28075 33500 103 := by decide +kernel
private theorem rectangle60_31x0zone104 : FirstGrid.Region fee60b6504 high995 31 28075 33500 115 := by decide +kernel
private theorem rectangle60_31x0zone116 : FirstGrid.Region fee60b6516 high541 31 28075 33500 119 := by decide +kernel
private theorem rectangle60_31x0zone120 : FirstGrid.Region fee60b6520 high556 31 28075 33500 130 := by decide +kernel
private theorem rectangle60_31x0zone131 : FirstGrid.Region fee60b117 high596 31 28075 33500 146 := by decide +kernel
private theorem rectangle60_31x0zone147 : FirstGrid.Region fee60b6547 high646 31 28075 33500 163 := by decide +kernel
private theorem rectangle60_31x0zone164 : FirstGrid.Region fee60b6562 high736 31 28075 33500 170 := by decide +kernel
private theorem rectangle60_32x0zone76 : FirstGrid.Region fee60b6676 high995 32 28075 33500 81 := by decide +kernel
private theorem rectangle60_32x0zone82 : FirstGrid.Region fee60b6682 high995 32 28075 33500 98 := by decide +kernel
private theorem rectangle60_32x0zone99 : FirstGrid.Region fee60b6699 high995 32 28075 33500 117 := by decide +kernel
private theorem rectangle60_32x0zone118 : FirstGrid.Region fee60b6718 high556 32 28075 33500 135 := by decide +kernel
private theorem rectangle60_32x0zone136 : FirstGrid.Region fee60b6735 high596 32 28075 33500 153 := by decide +kernel
private theorem rectangle60_32x0zone154 : FirstGrid.Region fee60b6753 high646 32 28075 33500 169 := by decide +kernel
private theorem rectangle60_33x0zone76 : FirstGrid.Region fee60b6876 high995 33 28075 33500 79 := by decide +kernel
private theorem rectangle60_33x0zone80 : FirstGrid.Region fee60b6880 high995 33 28075 33500 91 := by decide +kernel
private theorem rectangle60_33x0zone92 : FirstGrid.Region fee60b6892 high995 33 28075 33500 116 := by decide +kernel
private theorem rectangle60_33x0zone117 : FirstGrid.Region fee60b6917 high556 33 28075 33500 140 := by decide +kernel
private theorem rectangle60_33x0zone141 : FirstGrid.Region fee60b6941 high646 33 28075 33500 168 := by decide +kernel

theorem rectangle60_29x0 (hk : 29 ≤ k) (hu : k < 30)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1060 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 173) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h99 : z ≤ 99
  · have hg : 1060 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6076_ok) .usehigh991 rectangle60_29x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 30 by omega) (show k < 30 by omega)
  by_cases h121 : z ≤ 121
  · have hg : 1060 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6300_ok) .usehigh991 rectangle60_29x0zone100 hg hr hR
      (show 100 ≤ z by omega) (by omega) hk (show k ≤ 30 by omega) (show k < 31 by omega)
  by_cases h124 : z ≤ 124
  · have hg : 1060 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6322_ok) .usehigh991 rectangle60_29x0zone122 hg hr hR
      (show 122 ≤ z by omega) (by omega) hk (show k ≤ 30 by omega) (show k < 31 by omega)
  by_cases h145 : z ≤ 145
  · have hg : 1160 ≤ g := corner (d:=125) (t:=135) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6125_ok) .usehigh589 rectangle60_29x0zone125 hg hr hR
      (show 125 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h160 : z ≤ 160
  · have hg : 1260 ≤ g := corner (d:=146) (t:=155) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6344_ok) .usehigh639 rectangle60_29x0zone146 hg hr hR
      (show 144 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 31 by omega)
  have hg : 1400 ≤ g := corner (d:=161) (t:=169) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6159_ok) .usehigh709 rectangle60_29x0zone161 hg hr hR
    (show 159 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)


theorem rectangle60_30x0 (hk : 30 ≤ k) (hu : k < 31)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33134) (_hm : 1060 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 172) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h95 : z ≤ 95
  · have hg : 1060 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6276_ok) .usehigh991 rectangle60_30x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 30 by omega) (show k < 31 by omega)
  by_cases h125 : z ≤ 125
  · have hg : 1060 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6296_ok) .usehigh991 rectangle60_30x0zone96 hg hr hR
      (show 96 ≤ z by omega) (by omega) hk (show k ≤ 30 by omega) (show k < 31 by omega)
  by_cases h140 : z ≤ 140
  · have hg : 1180 ≤ g := corner (d:=126) (t:=138) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6326_ok) .usehigh596 rectangle60_30x0zone126 hg hr hR
      (show 126 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 31 by omega)
  by_cases h156 : z ≤ 156
  · have hg : 1280 ≤ g := corner (d:=141) (t:=151) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6541_ok) .usehigh646 rectangle60_30x0zone141 hg hr hR
      (show 141 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 32 by omega)
  by_cases h158 : z ≤ 158
  · have hg : 1280 ≤ g := corner (d:=157) (t:=166) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6356_ok) .usehigh646 rectangle60_30x0zone157 hg hr hR
      (show 156 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 31 by omega)
  have hg : 1460 ≤ g := corner (d:=159) (t:=168) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6559_ok) .usehigh736 rectangle60_30x0zone159 hg hr hR
    (show 159 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 32 by omega)


theorem rectangle60_30x1 (hk : 30 ≤ k) (hu : k < 31)
    (hr : 33135 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1060 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 172) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h109 : z ≤ 109
  · have hg : 1060 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6276_ok) .usehigh991 rectangle60_30x1zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 30 by omega) (show k < 31 by omega)
  by_cases h137 : z ≤ 137
  · have hg : 1060 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6310_ok) .usehigh991 rectangle60_30x1zone110 hg hr hR
      (show 110 ≤ z by omega) (by omega) hk (show k ≤ 30 by omega) (show k < 31 by omega)
  by_cases h164 : z ≤ 164
  · have hg : 1280 ≤ g := corner (d:=138) (t:=149) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6338_ok) .usehigh646 rectangle60_30x1zone138 hg hr hR
      (show 138 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 31 by omega)
  have hg : 1460 ≤ g := corner (d:=165) (t:=174) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6565_ok) .usehigh736 rectangle60_30x1zone165 hg hr hR
    (show 165 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 32 by omega)


theorem rectangle60_31x0 (hk : 31 ≤ k) (hu : k < 32)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1060 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 170) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h83 : z ≤ 83
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6476_ok) .usehigh995 rectangle60_31x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 32 by omega)
  by_cases h103 : z ≤ 103
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6484_ok) .usehigh995 rectangle60_31x0zone84 hg hr hR
      (show 84 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 32 by omega)
  by_cases h115 : z ≤ 115
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6504_ok) .usehigh995 rectangle60_31x0zone104 hg hr hR
      (show 104 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 32 by omega)
  by_cases h119 : z ≤ 119
  · have hg : 1080 ≤ g := corner (d:=116) (t:=130) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6516_ok) .usehigh541 rectangle60_31x0zone116 hg hr hR
      (show 116 ≤ z by omega) (by omega) hk (show k ≤ 41 by omega) (show k < 32 by omega)
  by_cases h130 : z ≤ 130
  · have hg : 1100 ≤ g := corner (d:=120) (t:=134) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6520_ok) .usehigh556 rectangle60_31x0zone120 hg hr hR
      (show 120 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 32 by omega)
  by_cases h146 : z ≤ 146
  · have hg : 1180 ≤ g := corner (d:=131) (t:=144) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b117_ok) .usehigh596 rectangle60_31x0zone131 hg hr hR
      (show 130 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 32 by omega)
  by_cases h163 : z ≤ 163
  · have hg : 1280 ≤ g := corner (d:=147) (t:=158) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6547_ok) .usehigh646 rectangle60_31x0zone147 hg hr hR
      (show 147 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 32 by omega)
  have hg : 1460 ≤ g := corner (d:=164) (t:=174) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6562_ok) .usehigh736 rectangle60_31x0zone164 hg hr hR
    (show 162 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 32 by omega)


theorem rectangle60_32x0 (hk : 32 ≤ k) (hu : k < 33)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1060 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 169) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h81 : z ≤ 81
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6676_ok) .usehigh995 rectangle60_32x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 33 by omega)
  by_cases h98 : z ≤ 98
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6682_ok) .usehigh995 rectangle60_32x0zone82 hg hr hR
      (show 82 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 33 by omega)
  by_cases h117 : z ≤ 117
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6699_ok) .usehigh995 rectangle60_32x0zone99 hg hr hR
      (show 99 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 33 by omega)
  by_cases h135 : z ≤ 135
  · have hg : 1100 ≤ g := corner (d:=118) (t:=133) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6718_ok) .usehigh556 rectangle60_32x0zone118 hg hr hR
      (show 118 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 33 by omega)
  by_cases h153 : z ≤ 153
  · have hg : 1180 ≤ g := corner (d:=136) (t:=149) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6735_ok) .usehigh596 rectangle60_32x0zone136 hg hr hR
      (show 135 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 33 by omega)
  have hg : 1280 ≤ g := corner (d:=154) (t:=166) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6753_ok) .usehigh646 rectangle60_32x0zone154 hg hr hR
    (show 153 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 33 by omega)


theorem rectangle60_33x0 (hk : 33 ≤ k) (hu : k < 34)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1060 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 168) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h79 : z ≤ 79
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6876_ok) .usehigh995 rectangle60_33x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 34 by omega)
  by_cases h91 : z ≤ 91
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6880_ok) .usehigh995 rectangle60_33x0zone80 hg hr hR
      (show 80 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 34 by omega)
  by_cases h116 : z ≤ 116
  · have hg : 1040 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6892_ok) .usehigh995 rectangle60_33x0zone92 hg hr hR
      (show 92 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 34 by omega)
  by_cases h140 : z ≤ 140
  · have hg : 1100 ≤ g := corner (d:=117) (t:=134) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6917_ok) .usehigh556 rectangle60_33x0zone117 hg hr hR
      (show 117 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 34 by omega)
  have hg : 1280 ≤ g := corner (d:=141) (t:=155) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6941_ok) .usehigh646 rectangle60_33x0zone141 hg hr hR
    (show 141 ≤ z by omega) (by omega) hk (show k ≤ 36 by omega) (show k < 34 by omega)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60

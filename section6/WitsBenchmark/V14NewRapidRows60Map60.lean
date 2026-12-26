/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Core

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {ρ j z k g : Nat}
private def fee60b5676 : Early.Band := ⟨76,28,4400,3637,174401⟩
private theorem fee60b5676_ok : Early.Paid fee60b5676 := by decide +kernel
private def fee60b5706 : Early.Band := ⟨106,28,6200,2581,0⟩
private theorem fee60b5706_ok : Early.Paid fee60b5706 := by decide +kernel
private def fee60b5722 : Early.Band := ⟨122,28,6600,2425,0⟩
private theorem fee60b5722_ok : Early.Paid fee60b5722 := by decide +kernel
private def fee60b5724 : Early.Band := ⟨124,28,6650,2407,0⟩
private theorem fee60b5724_ok : Early.Paid fee60b5724 := by decide +kernel
private def fee60b5732 : Early.Band := ⟨132,28,6850,2336,0⟩
private theorem fee60b5732_ok : Early.Paid fee60b5732 := by decide +kernel
private def fee60b5750 : Early.Band := ⟨150,28,7300,2192,0⟩
private theorem fee60b5750_ok : Early.Paid fee60b5750 := by decide +kernel
private def fee60b5876 : Early.Band := ⟨76,29,4100,3903,0⟩
private theorem fee60b5876_ok : Early.Paid fee60b5876 := by decide +kernel
private def fee60b6105 : Early.Band := ⟨105,30,6150,2602,0⟩
private theorem fee60b6105_ok : Early.Paid fee60b6105 := by decide +kernel
private def fee60b6107 : Early.Band := ⟨107,30,6200,2581,0⟩
private theorem fee60b6107_ok : Early.Paid fee60b6107 := by decide +kernel
private def fee60b6115 : Early.Band := ⟨115,30,6400,2500,0⟩
private theorem fee60b6115_ok : Early.Paid fee60b6115 := by decide +kernel
private def fee60b6125 : Early.Band := ⟨125,30,6650,2407,0⟩
private theorem fee60b6125_ok : Early.Paid fee60b6125 := by decide +kernel
private def fee60b6129 : Early.Band := ⟨129,30,6750,2371,0⟩
private theorem fee60b6129_ok : Early.Paid fee60b6129 := by decide +kernel
private def fee60b6135 : Early.Band := ⟨135,30,6900,2319,0⟩
private theorem fee60b6135_ok : Early.Paid fee60b6135 := by decide +kernel
private def fee60b6141 : Early.Band := ⟨141,30,7050,2270,0⟩
private theorem fee60b6141_ok : Early.Paid fee60b6141 := by decide +kernel
private def fee60b6147 : Early.Band := ⟨147,30,7200,2223,0⟩
private theorem fee60b6147_ok : Early.Paid fee60b6147 := by decide +kernel
private def fee60b6153 : Early.Band := ⟨153,30,7350,2177,0⟩
private theorem fee60b6153_ok : Early.Paid fee60b6153 := by decide +kernel
private def fee60b6159 : Early.Band := ⟨159,30,7500,2134,0⟩
private theorem fee60b6159_ok : Early.Paid fee60b6159 := by decide +kernel
private def fee60b6165 : Early.Band := ⟨165,30,7650,2092,0⟩
private theorem fee60b6165_ok : Early.Paid fee60b6165 := by decide +kernel
private def fee60b6171 : Early.Band := ⟨171,30,7800,2052,0⟩
private theorem fee60b6171_ok : Early.Paid fee60b6171 := by decide +kernel
private def fee60b6338 : Early.Band := ⟨138,31,6950,2303,0⟩
private theorem fee60b6338_ok : Early.Paid fee60b6338 := by decide +kernel
private def fee60b6350 : Early.Band := ⟨150,31,7250,2207,0⟩
private theorem fee60b6350_ok : Early.Paid fee60b6350 := by decide +kernel
private theorem rectangle60_27x0zone76 : FirstGrid.Region fee60b5676 high990 27 28075 29208 105 := by decide +kernel
private theorem rectangle60_27x0zone106 : FirstGrid.Region fee60b5706 high990 27 28075 29208 121 := by decide +kernel
private theorem rectangle60_27x0zone122 : FirstGrid.Region fee60b5722 high990 27 28075 29208 124 := by decide +kernel
private theorem rectangle60_27x0zone125 : FirstGrid.Region fee60b6125 high579 27 28075 29208 131 := by decide +kernel
private theorem rectangle60_27x0zone132 : FirstGrid.Region fee60b5732 high589 27 28075 29208 135 := by decide +kernel
private theorem rectangle60_27x0zone136 : FirstGrid.Region fee60b6135 high589 27 28075 29208 136 := by decide +kernel
private theorem rectangle60_27x0zone137 : FirstGrid.Region fee60b6135 high639 27 28075 29208 147 := by decide +kernel
private theorem rectangle60_27x0zone148 : FirstGrid.Region fee60b6147 high639 27 28075 29208 149 := by decide +kernel
private theorem rectangle60_27x0zone150 : FirstGrid.Region fee60b5750 high992 27 28075 29208 164 := by decide +kernel
private theorem rectangle60_27x0zone165 : FirstGrid.Region fee60b6165 high993 27 28075 29208 175 := by decide +kernel
private theorem rectangle60_27x1zone76 : FirstGrid.Region fee60b5676 high990 27 29209 32686 106 := by decide +kernel
private theorem rectangle60_27x1zone107 : FirstGrid.Region fee60b6107 high990 27 29209 32686 121 := by decide +kernel
private theorem rectangle60_27x1zone122 : FirstGrid.Region fee60b5722 high990 27 29209 32686 123 := by decide +kernel
private theorem rectangle60_27x1zone124 : FirstGrid.Region fee60b5724 high579 27 29209 32686 130 := by decide +kernel
private theorem rectangle60_27x1zone131 : FirstGrid.Region fee60b6129 high589 27 29209 32686 135 := by decide +kernel
private theorem rectangle60_27x1zone136 : FirstGrid.Region fee60b6135 high589 27 29209 32686 136 := by decide +kernel
private theorem rectangle60_27x1zone137 : FirstGrid.Region fee60b6135 high639 27 29209 32686 147 := by decide +kernel
private theorem rectangle60_27x1zone148 : FirstGrid.Region fee60b6147 high639 27 29209 32686 150 := by decide +kernel
private theorem rectangle60_27x1zone151 : FirstGrid.Region fee60b5750 high992 27 29209 32686 164 := by decide +kernel
private theorem rectangle60_27x1zone165 : FirstGrid.Region fee60b6165 high993 27 29209 32686 175 := by decide +kernel
private theorem rectangle60_27x2zone76 : FirstGrid.Region fee60b5676 high990 27 32687 33500 114 := by decide +kernel
private theorem rectangle60_27x2zone115 : FirstGrid.Region fee60b6115 high990 27 32687 33500 128 := by decide +kernel
private theorem rectangle60_27x2zone129 : FirstGrid.Region fee60b6129 high589 27 32687 33500 142 := by decide +kernel
private theorem rectangle60_27x2zone143 : FirstGrid.Region fee60b6141 high639 27 32687 33500 158 := by decide +kernel
private theorem rectangle60_27x2zone159 : FirstGrid.Region fee60b6159 high709 27 32687 33500 175 := by decide +kernel
private theorem rectangle60_28x0zone76 : FirstGrid.Region fee60b5876 high990 28 28075 33500 104 := by decide +kernel
private theorem rectangle60_28x0zone105 : FirstGrid.Region fee60b6105 high990 28 28075 33500 124 := by decide +kernel
private theorem rectangle60_28x0zone125 : FirstGrid.Region fee60b6125 high589 28 28075 33500 137 := by decide +kernel
private theorem rectangle60_28x0zone138 : FirstGrid.Region fee60b6338 high639 28 28075 33500 151 := by decide +kernel
private theorem rectangle60_28x0zone152 : FirstGrid.Region fee60b6350 high639 28 28075 33500 153 := by decide +kernel
private theorem rectangle60_28x0zone154 : FirstGrid.Region fee60b6153 high709 28 28075 33500 171 := by decide +kernel
private theorem rectangle60_28x0zone172 : FirstGrid.Region fee60b6171 high780 28 28075 33500 174 := by decide +kernel

theorem rectangle60_27x0 (hk : 27 ≤ k) (hu : k < 28)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 29208) (_hm : 1080 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 175) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h105 : z ≤ 105
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5676_ok) .usehigh990 rectangle60_27x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h121 : z ≤ 121
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5706_ok) .usehigh990 rectangle60_27x0zone106 hg hr hR
      (show 106 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h124 : z ≤ 124
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5722_ok) .usehigh990 rectangle60_27x0zone122 hg hr hR
      (show 122 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h131 : z ≤ 131
  · have hg : 1140 ≤ g := corner (d:=125) (t:=132) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6125_ok) .usehigh579 rectangle60_27x0zone125 hg hr hR
      (show 125 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h135 : z ≤ 135
  · have hg : 1160 ≤ g := corner (d:=132) (t:=139) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b5732_ok) .usehigh589 rectangle60_27x0zone132 hg hr hR
      (show 132 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 28 by omega)
  by_cases h136 : z ≤ 136
  · have hg : 1160 ≤ g := corner (d:=136) (t:=143) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6135_ok) .usehigh589 rectangle60_27x0zone136 hg hr hR
      (show 135 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h147 : z ≤ 147
  · have hg : 1260 ≤ g := corner (d:=137) (t:=144) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6135_ok) .usehigh639 rectangle60_27x0zone137 hg hr hR
      (show 135 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h149 : z ≤ 149
  · have hg : 1260 ≤ g := corner (d:=148) (t:=154) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6147_ok) .usehigh639 rectangle60_27x0zone148 hg hr hR
      (show 147 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h164 : z ≤ 164
  · have hg : 1360 ≤ g := corner (d:=150) (t:=156) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b5750_ok) .usehigh992 rectangle60_27x0zone150 hg hr hR
      (show 150 ≤ z by omega) (by omega) hk (show k ≤ 27 by omega) (show k < 28 by omega)
  have hg : 1500 ≤ g := corner (d:=165) (t:=170) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6165_ok) .usehigh993 rectangle60_27x0zone165 hg hr hR
    (show 165 ≤ z by omega) (by omega) hk (show k ≤ 27 by omega) (show k < 30 by omega)


theorem rectangle60_27x1 (hk : 27 ≤ k) (hu : k < 28)
    (hr : 29209 ≤ ρ) (hR : ρ ≤ 32686) (_hm : 1080 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 175) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h106 : z ≤ 106
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5676_ok) .usehigh990 rectangle60_27x1zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h121 : z ≤ 121
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6107_ok) .usehigh990 rectangle60_27x1zone107 hg hr hR
      (show 107 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 30 by omega)
  by_cases h123 : z ≤ 123
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5722_ok) .usehigh990 rectangle60_27x1zone122 hg hr hR
      (show 122 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h130 : z ≤ 130
  · have hg : 1140 ≤ g := corner (d:=124) (t:=131) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b5724_ok) .usehigh579 rectangle60_27x1zone124 hg hr hR
      (show 124 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 28 by omega)
  by_cases h135 : z ≤ 135
  · have hg : 1160 ≤ g := corner (d:=131) (t:=138) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6129_ok) .usehigh589 rectangle60_27x1zone131 hg hr hR
      (show 129 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h136 : z ≤ 136
  · have hg : 1160 ≤ g := corner (d:=136) (t:=143) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6135_ok) .usehigh589 rectangle60_27x1zone136 hg hr hR
      (show 135 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h147 : z ≤ 147
  · have hg : 1260 ≤ g := corner (d:=137) (t:=144) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6135_ok) .usehigh639 rectangle60_27x1zone137 hg hr hR
      (show 135 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h150 : z ≤ 150
  · have hg : 1260 ≤ g := corner (d:=148) (t:=154) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6147_ok) .usehigh639 rectangle60_27x1zone148 hg hr hR
      (show 147 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h164 : z ≤ 164
  · have hg : 1360 ≤ g := corner (d:=151) (t:=157) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b5750_ok) .usehigh992 rectangle60_27x1zone151 hg hr hR
      (show 150 ≤ z by omega) (by omega) hk (show k ≤ 27 by omega) (show k < 28 by omega)
  have hg : 1500 ≤ g := corner (d:=165) (t:=170) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6165_ok) .usehigh993 rectangle60_27x1zone165 hg hr hR
    (show 165 ≤ z by omega) (by omega) hk (show k ≤ 27 by omega) (show k < 30 by omega)


theorem rectangle60_27x2 (hk : 27 ≤ k) (hu : k < 28)
    (hr : 32687 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1080 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 175) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h114 : z ≤ 114
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5676_ok) .usehigh990 rectangle60_27x2zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 28 by omega)
  by_cases h128 : z ≤ 128
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6115_ok) .usehigh990 rectangle60_27x2zone115 hg hr hR
      (show 115 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 30 by omega)
  by_cases h142 : z ≤ 142
  · have hg : 1160 ≤ g := corner (d:=129) (t:=136) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6129_ok) .usehigh589 rectangle60_27x2zone129 hg hr hR
      (show 129 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h158 : z ≤ 158
  · have hg : 1260 ≤ g := corner (d:=143) (t:=149) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6141_ok) .usehigh639 rectangle60_27x2zone143 hg hr hR
      (show 141 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  have hg : 1400 ≤ g := corner (d:=159) (t:=165) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6159_ok) .usehigh709 rectangle60_27x2zone159 hg hr hR
    (show 159 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)


theorem rectangle60_28x0 (hk : 28 ≤ k) (hu : k < 29)
    (hr : 28075 ≤ ρ) (hR : ρ ≤ 33500) (_hm : 1080 ≤ g)
    (hd : 76 ≤ z) (hd' : z ≤ 174) (_hp : Price j z k g) : Hit ρ z k g := by
  by_cases h104 : z ≤ 104
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b5876_ok) .usehigh990 rectangle60_28x0zone76 hg hr hR
      (show 76 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 29 by omega)
  by_cases h124 : z ≤ 124
  · have hg : 1080 ≤ g := by omega
    exact Hit.early (Or.inl fee60b6105_ok) .usehigh990 rectangle60_28x0zone105 hg hr hR
      (show 105 ≤ z by omega) (by omega) hk (show k ≤ 28 by omega) (show k < 30 by omega)
  by_cases h137 : z ≤ 137
  · have hg : 1160 ≤ g := corner (d:=125) (t:=134) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6125_ok) .usehigh589 rectangle60_28x0zone125 hg hr hR
      (show 125 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  by_cases h151 : z ≤ 151
  · have hg : 1260 ≤ g := corner (d:=138) (t:=146) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6338_ok) .usehigh639 rectangle60_28x0zone138 hg hr hR
      (show 138 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 31 by omega)
  by_cases h153 : z ≤ 153
  · have hg : 1260 ≤ g := corner (d:=152) (t:=159) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6350_ok) .usehigh639 rectangle60_28x0zone152 hg hr hR
      (show 150 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 31 by omega)
  by_cases h171 : z ≤ 171
  · have hg : 1400 ≤ g := corner (d:=154) (t:=161) hk (by omega) (by decide) (by decide) _hp
    exact Hit.early (Or.inl fee60b6153_ok) .usehigh709 rectangle60_28x0zone154 hg hr hR
      (show 153 ≤ z by omega) (by omega) hk (show k ≤ 29 by omega) (show k < 30 by omega)
  have hg : 1560 ≤ g := corner (d:=172) (t:=178) hk (by omega) (by decide) (by decide) _hp
  exact Hit.early (Or.inl fee60b6171_ok) .usehigh780 rectangle60_28x0zone172 hg hr hR
    (show 171 ≤ z by omega) (by omega) hk (show k ≤ 30 by omega) (show k < 30 by omega)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60

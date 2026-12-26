/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof014_T
public import WitsBenchmark.V14CP94Depot008
public import WitsBenchmark.V14CP94Depot012_T
public import WitsBenchmark.V14CP94Depot018
public import WitsBenchmark.V14SavingOuterBell_M
public import WitsBenchmark.V14NewRapidHighCharge

@[expose] public section

/- V14NewAtlasEntryGrid10 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Gain.Second.Rebate (Covered)
set_option maxHeartbeats 650000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k a b c w h lo hi : ℕ} {m L β ξ e y v : ℝ}


private def p94_328_block10_101_marks (i : ℕ) : List Mark :=
  (if i < 103 then (if i < 102 then [⟨66,27,2,107154637683096⟩] else [⟨66,27,2,108276146082328⟩]) else (if i < 104 then [⟨66,27,2,110330981057742⟩] else (if i < 105 then [⟨66,27,2,111151800334801⟩] else [⟨66,27,2,112829808356864⟩])))
private theorem p94_328_block10_101 : Rows 16 10 146 0 101 105 :=
  table_rows p94_328_block10_101_marks (by decide +kernel)

private def p94_328_block10_106_marks (i : ℕ) : List Mark :=
  (if i < 108 then (if i < 107 then [⟨66,27,2,113361987372363⟩] else [⟨66,27,2,114680105259958⟩]) else (if i < 109 then [⟨66,27,2,114935969618302⟩] else (if i < 110 then [⟨66,27,2,115907852957797⟩] else [⟨66,27,2,115896887680458⟩])))
private theorem p94_328_block10_106 : Rows 16 10 146 0 106 110 :=
  table_rows p94_328_block10_106_marks (by decide +kernel)

private def p94_328_block10_111_marks (i : ℕ) : List Mark :=
  (if i < 113 then (if i < 112 then [⟨66,27,2,116537781022045⟩] else [⟨66,27,2,116271281519349⟩]) else (if i < 114 then [⟨66,27,2,116594753006581⟩] else (if i < 115 then [⟨66,27,2,116082618710921⟩] else [⟨66,27,2,116104759822060⟩])))
private theorem p94_328_block10_111 : Rows 16 10 146 0 111 115 :=
  table_rows p94_328_block10_111_marks (by decide +kernel)

private def p94_328_block10_116_marks (i : ℕ) : List Mark :=
  (if i < 118 then (if i < 117 then [⟨66,27,2,115359696523410⟩] else [⟨66,27,2,115096042869618⟩]) else (if i < 119 then [⟨66,27,2,114130299106285⟩] else (if i < 120 then [⟨66,27,2,113599431033710⟩] else [⟨66,27,2,112428868584315⟩])))
private theorem p94_328_block10_116 : Rows 16 10 146 0 116 120 :=
  table_rows p94_328_block10_116_marks (by decide +kernel)

private def p94_328_block10_121_marks (i : ℕ) : List Mark :=
  (if i < 123 then (if i < 122 then [⟨66,27,2,111649667875092⟩] else [⟨66,27,2,110290432351631⟩]) else (if i < 124 then [⟨66,27,2,109285589638852⟩] else (if i < 125 then [⟨66,27,2,107757897438258⟩] else [⟨66,27,2,106550850665613⟩])))
private theorem p94_328_block10_121 : Rows 16 10 146 0 121 125 :=
  table_rows p94_328_block10_121_marks (by decide +kernel)

private def p94_328_block10_126_marks (i : ℕ) : List Mark :=
  (if i < 128 then (if i < 127 then [⟨66,27,2,104875916999179⟩] else [⟨66,27,2,103494191191974⟩]) else (if i < 129 then [⟨66,27,2,101697312833579⟩] else (if i < 130 then [⟨66,27,2,100169199629531⟩] else [⟨66,27,2,98276682550674⟩])))
private theorem p94_328_block10_126 : Rows 16 10 146 0 126 130 :=
  table_rows p94_328_block10_126_marks (by decide +kernel)

private def p94_328_block10_131_marks (i : ℕ) : List Mark :=
  (if i < 133 then (if i < 132 then [⟨66,27,2,96633853551743⟩] else [⟨66,27,2,94675141922525⟩]) else (if i < 134 then [⟨66,27,2,92949345185566⟩] else (if i < 135 then [⟨66,27,2,90953529713290⟩] else [⟨66,27,2,89178029791228⟩])))
private theorem p94_328_block10_131 : Rows 16 10 146 0 131 135 :=
  table_rows p94_328_block10_131_marks (by decide +kernel)

private def p94_328_block10_136_marks (i : ℕ) : List Mark :=
  (if i < 138 then (if i < 137 then [⟨66,27,2,87175472802804⟩] else [⟨66,27,2,85381501667852⟩]) else (if i < 139 then [⟨66,27,2,83399347321256⟩] else (if i < 140 then [⟨66,27,2,81611855194390⟩] else [⟨66,27,2,79663565122681⟩])))
private theorem p94_328_block10_136 : Rows 16 10 146 0 136 140 :=
  table_rows p94_328_block10_136_marks (by decide +kernel)

private def p94_328_block10_141_marks (i : ℕ) : List Mark :=
  (if i < 143 then (if i < 142 then [⟨66,27,2,77891816089001⟩] else [⟨66,27,2,75983260440303⟩]) else (if i < 144 then [⟨66,27,2,74235787408419⟩] else (if i < 145 then [⟨66,27,2,72372860529618⟩] else [⟨66,27,2,70655870344104⟩])))
private theorem p94_328_block10_141 : Rows 16 10 146 0 141 145 :=
  table_rows p94_328_block10_141_marks (by decide +kernel)

private def p94_328_block10_146_marks (i : ℕ) : List Mark :=
  (if i < 148 then (if i < 147 then [⟨66,27,2,68842425492864⟩] else [⟨66,27,2,67162223156682⟩]) else (if i < 149 then [⟨66,27,2,65402294413005⟩] else (if i < 150 then [⟨66,27,2,63762969972328⟩] else [⟨66,27,2,62058699197063⟩])))
private theorem p94_328_block10_146 : Rows 16 10 146 0 146 150 :=
  table_rows p94_328_block10_146_marks (by decide +kernel)

private def p94_328_block10_151_marks (i : ℕ) : List Mark :=
  (if i < 153 then (if i < 152 then [⟨66,27,2,60464672072056⟩] else [⟨66,27,2,58818654049354⟩]) else (if i < 154 then [⟨66,27,2,57272457767579⟩] else (if i < 155 then [⟨66,27,2,55685552282140⟩] else [⟨66,27,2,54190070944439⟩])))
private theorem p94_328_block10_151 : Rows 16 10 146 0 151 155 :=
  table_rows p94_328_block10_151_marks (by decide +kernel)

private def p94_328_block10_156_marks (i : ℕ) : List Mark :=
  (if i < 158 then (if i < 157 then [⟨66,27,2,52663683846064⟩] else [⟨66,27,2,51220155487121⟩]) else (if i < 159 then [⟨66,27,2,49754204040764⟩] else (if i < 160 then [⟨66,27,2,48364358607437⟩] else [⟨66,27,2,46959348352195⟩])))
private theorem p94_328_block10_156 : Rows 16 10 146 0 156 160 :=
  table_rows p94_328_block10_156_marks (by decide +kernel)

private def p94_328_block10_161_marks (i : ℕ) : List Mark :=
  (if i < 163 then (if i < 162 then [⟨66,27,2,45623458449341⟩] else [⟨66,27,2,44278653393396⟩]) else (if i < 164 then [⟨66,27,2,42997468250616⟩] else (if i < 165 then [⟨66,27,2,41712596313969⟩] else [⟨66,27,2,40485706261774⟩])))
private theorem p94_328_block10_161 : Rows 16 10 146 0 161 165 :=
  table_rows p94_328_block10_161_marks (by decide +kernel)

private def p94_328_block10_166_marks (i : ℕ) : List Mark :=
  (if i < 168 then (if i < 167 then [⟨66,27,2,39259586911689⟩] else [⟨66,27,2,38086991473347⟩]) else (if i < 169 then [⟨66,27,2,36918847252957⟩] else (if i < 170 then [⟨66,27,2,35799604185140⟩] else [⟨66,27,2,34687838627011⟩])))
private theorem p94_328_block10_166 : Rows 16 10 146 0 166 170 :=
  table_rows p94_328_block10_166_marks (by decide +kernel)

private def p94_328_block10_171_marks (i : ℕ) : List Mark :=
  (if i < 173 then (if i < 172 then [⟨66,27,2,33621453566840⟩] else [⟨66,27,2,32564978478996⟩]) else (if i < 174 then [⟨66,27,2,31550050038159⟩] else (if i < 175 then [⟨66,27,2,30547053225897⟩] else [⟨66,27,2,29582728211571⟩])))
private theorem p94_328_block10_171 : Rows 16 10 146 0 171 175 :=
  table_rows p94_328_block10_171_marks (by decide +kernel)

private def p94_328_block10_176_marks (i : ℕ) : List Mark :=
  (if i < 178 then (if i < 177 then [⟨66,27,2,28631828129419⟩] else [⟨66,27,2,27716487211811⟩]) else (if i < 179 then [⟨66,27,2,26815733223061⟩] else (if i < 180 then [⟨66,27,2,25948211476259⟩] else [⟨66,27,2,25096107846259⟩])))
private theorem p94_328_block10_176 : Rows 16 10 146 0 176 180 :=
  table_rows p94_328_block10_176_marks (by decide +kernel)

private def p94_328_block10_181_marks (i : ℕ) : List Mark :=
  (if i < 183 then (if i < 182 then [⟨66,27,2,24274621233489⟩] else [⟨67,27,2,23469139936445⟩]) else (if i < 184 then [⟨68,27,2,22692354482699⟩] else (if i < 185 then [⟨68,27,2,21931913394628⟩] else [⟨69,28,2,22327965779603⟩])))
private theorem p94_328_block10_181 : Rows 16 10 146 0 181 185 :=
  table_rows p94_328_block10_181_marks (by decide +kernel)

private def p94_328_block10_186_marks (i : ℕ) : List Mark :=
  (if i < 188 then (if i < 187 then [⟨69,28,2,21572946842403⟩] else [⟨70,28,2,20843973057612⟩]) else (if i < 189 then [⟨71,28,2,20132454310748⟩] else (if i < 190 then [⟨71,28,2,19445079147047⟩] else [⟨72,28,2,18774978065338⟩])))
private theorem p94_328_block10_186 : Rows 16 10 146 0 186 190 :=
  table_rows p94_328_block10_186_marks (by decide +kernel)

private def p94_328_block10_191_marks (i : ℕ) : List Mark :=
  (if i < 193 then (if i < 192 then [⟨73,28,2,18127643996189⟩] else [⟨73,28,2,17497269266962⟩]) else (if i < 194 then [⟨74,28,2,16888039287865⟩] else (if i < 195 then [⟨74,28,2,16295390932411⟩] else [⟨75,28,3,16548827836531⟩])))
private theorem p94_328_block10_191 : Rows 16 10 146 0 191 195 :=
  table_rows p94_328_block10_191_marks (by decide +kernel)

private def p94_328_block10_196_marks (i : ℕ) : List Mark :=
  (if i < 198 then (if i < 197 then [⟨76,29,2,15963527059032⟩] else [⟨76,29,2,15397655249220⟩]) else (if i < 199 then [⟨77,29,2,14848244805473⟩,⟨137,39,3,24909810254105⟩] else (if i < 200 then [⟨78,29,2,14317207861632⟩,⟨126,37,3,21982085013983⟩] else [⟨78,29,2,13802020705931⟩,⟨125,37,3,21199452239706⟩])))
private theorem p94_328_block10_196 : Rows 16 10 146 0 196 200 :=
  table_rows p94_328_block10_196_marks (by decide +kernel)

private def p94_328_block10_201_marks (i : ℕ) : List Mark :=
  (if i < 203 then (if i < 202 then [⟨79,29,2,13303964075106⟩,⟨126,37,3,20441975688918⟩] else [⟨79,29,2,12821132193099⟩,⟨127,37,3,19707767895986⟩]) else (if i < 204 then [⟨80,29,3,12995183081478⟩,⟨128,37,3,18997338456160⟩] else (if i < 205 then [⟨81,29,3,12520100370532⟩,⟨129,37,3,18309147625102⟩] else [⟨81,29,3,12060841657556⟩,⟨130,38,3,18457334497959⟩])))
private theorem p94_328_block10_201 : Rows 16 10 146 0 201 205 :=
  table_rows p94_328_block10_201_marks (by decide +kernel)

private def p94_328_block10_206_marks (i : ℕ) : List Mark :=
  (if i < 208 then (if i < 207 then [⟨82,30,2,11616243946356⟩,⟨131,38,3,17783947747052⟩] else [⟨82,30,2,11186610196577⟩,⟨132,38,3,17132558134757⟩]) else (if i < 209 then [⟨83,30,2,10770935760142⟩,⟨133,38,3,16502254875160⟩] else (if i < 210 then [⟨84,30,2,10369238624127⟩,⟨134,38,3,15892658646009⟩] else [⟨84,30,2,9980807478786⟩,⟨135,38,3,15303095377003⟩])))
private theorem p94_328_block10_206 : Rows 16 10 146 0 206 210 :=
  table_rows p94_328_block10_206_marks (by decide +kernel)

private def p94_328_block10_211_marks (i : ℕ) : List Mark :=
  (if i < 213 then (if i < 212 then [⟨85,30,2,9605593066587⟩,⟨136,39,3,15410808610653⟩] else [⟨85,30,2,9242968824888⟩,⟨137,39,3,14835228934277⟩]) else (if i < 214 then [⟨86,30,3,9349272723469⟩,⟨138,39,3,14278777694205⟩] else (if i < 215 then [⟨87,30,3,8993817697470⟩,⟨139,39,3,13741126333211⟩] else [⟨87,30,3,8650568102832⟩,⟨140,39,3,13221522082768⟩])))
private theorem p94_328_block10_211 : Rows 16 10 146 0 211 215 :=
  table_rows p94_328_block10_211_marks (by decide +kernel)

private def p94_328_block10_216_marks (i : ℕ) : List Mark :=
  (if i < 218 then (if i < 217 then [⟨88,31,2,8319169164011⟩,⟨141,40,3,13302755136364⟩] else [⟨88,31,2,7999157904997⟩,⟨142,40,3,12796303191982⟩]) else (if i < 219 then [⟨89,31,2,7690339811651⟩,⟨143,40,3,12307370100955⟩] else (if i < 220 then [⟨90,31,2,7392268912293⟩] else [⟨90,31,2,7104748603111⟩])))
private theorem p94_328_block10_216 : Rows 16 10 146 0 216 220 :=
  table_rows p94_328_block10_216_marks (by decide +kernel)

private def p94_328_block10_221_marks (i : ℕ) : List Mark :=
  (if i < 223 then (if i < 222 then [⟨91,31,2,6827254041869⟩] else [⟨91,31,2,6559694907004⟩]) else (if i < 224 then [⟨92,31,3,6622452444277⟩] else [⟨92,31,3,6361214519430⟩]))
private theorem p94_328_block10_221 : Rows 16 10 146 0 221 224 :=
  table_rows p94_328_block10_221_marks (by decide +kernel)
theorem cover10 : Rows 16 10 146 0 101 224 :=
  (add_rows p94_328_block10_101 (add_rows p94_328_block10_106 (add_rows p94_328_block10_111 (add_rows p94_328_block10_116 (add_rows p94_328_block10_121 (add_rows p94_328_block10_126 (add_rows p94_328_block10_131 (add_rows p94_328_block10_136 (add_rows p94_328_block10_141 (add_rows p94_328_block10_146 (add_rows p94_328_block10_151 (add_rows p94_328_block10_156 (add_rows p94_328_block10_161 (add_rows p94_328_block10_166 (add_rows p94_328_block10_171 (add_rows p94_328_block10_176 (add_rows p94_328_block10_181 (add_rows p94_328_block10_186 (add_rows p94_328_block10_191 (add_rows p94_328_block10_196 (add_rows p94_328_block10_201 (add_rows p94_328_block10_206 (add_rows p94_328_block10_211 (add_rows p94_328_block10_216 p94_328_block10_221))))))))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Entry30
end
end

/- V14NewAtlasArrival -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ}
variable {r a q u m L β ξ c y v : ℝ}



def Arrival (r a : ℝ) := 16.25 < a ∨ 14.75 < a ∧ 2.7 < a-r ∨ 14 < a ∧ 3.65 < a-r

def Sector (s : ℕ) (m : ℝ) := 25 ≤ s ∨ 19 ≤ s ∧ 2.7 ≤ m ∨ 16 ≤ s ∧ 3.65 ≤ m

theorem sector_tier (h : Sector s m) : Guard14.Tier s m := by
  rcases h with h | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega,h'⟩)
  exact Or.inr (Or.inr ⟨by omega,h'⟩)

theorem arrival_sector (hz : Arrival r a) (he : a ≤ centerHi s)
    (hb : Bands a (a-r) (centerHi s) m L β ξ c) : Sector s m := by
  unfold centerHi centerLo at he
  by_cases h₁ : 16.25 < a
  · left
    by_contra! h'
    have h₂ : (s:ℝ) ≤ 24 := by exact_mod_cast (show s ≤ 24 by omega)
    linarith only [he,h₁,h₂]
  have h₂ := hb.range.2
  have h₃ : 16 ≤ s := by
    by_contra! h'
    have h₄ : (s:ℝ) ≤ 15 := by exact_mod_cast (show s ≤ 15 by omega)
    rcases hz with h|h|h
    · exact h₁ h
    · linarith only [h.1,he,h₄]
    · linarith only [h.1,he,h₄]
  rcases hb.code with ⟨_,hM,_⟩|⟨hm,hM,_⟩|⟨h₅,_⟩
  · rcases hz with h|h|h
    · exact (h₁ h).elim
    · linarith only [h.2,h₂,hM]
    · linarith only [h.2,h₂,hM]
  · right;left
    refine ⟨?_,hm.ge⟩
    by_contra! h'
    have h₄ : (s:ℝ) ≤ 18 := by exact_mod_cast (show s ≤ 18 by omega)
    rcases hz with h|h|h
    · exact h₁ h
    · linarith only [h.1,he,h₄]
    · linarith only [h.2,h₂,hM]
  rcases h₅ with ⟨hm,_⟩|⟨_,ha⟩
  · exact Or.inr (Or.inr ⟨h₃,hm.ge⟩)
  linarith only [ha,h₁]


theorem sector_position {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : Sector s m) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    j+76 ≤ i ∧ i < j+225 ∧ 93 ≤ j ∧ 900 ≤ spanGap i j := by
  by_cases h : 40 ≤ s
  · obtain ⟨hl,hu,hj',hg,_⟩ := outer_position hp hr h hj hk hn
    exact ⟨by omega,hu,hj',by omega⟩
  obtain ⟨hj',hl⟩ : 93 ≤ j ∧ j+76 ≤ i := by
    unfold Sector at hs
    cases hr with
    | short _ =>
      have he : 25 ≤ s := by
        rcases hs with h|h|h <;> first | omega | norm_num at h
      exact Entry30.accept hp he (by norm_num) (by norm_num) (by norm_num) hj hk Entry30.cover5 hn
    | medium _ =>
      have he : 19 ≤ s := by
        rcases hs with h|h|h <;> first | omega | norm_num at h
      exact Entry30.accept hp he (by norm_num) (by norm_num) (by norm_num) hj hk Entry30.cover7 hn
    | long _ =>
      have he : 16 ≤ s := by rcases hs with h|h|h <;> omega
      exact Entry30.accept hp he (by norm_num) (by norm_num) (by norm_num) hj hk Entry30.cover10 hn
    | middle _ _ => omega
    | late _ => omega
  have hL := Calc.Ray.length_limit hp hr hn
  have hu : lengthMilli s i ≤ 6100 := by unfold lengthMilli;split_ifs <;> decide
  refine ⟨hl,by omega,hj',?_⟩
  by_cases he : 26 ≤ s
  · exact le_trans (by decide : 900 ≤ 920) (Guard.angle26 hp hr he (by omega) hl hj' hk hn).1
  exact (Guard14.angle14 hp hr (sector_tier hs) (by omega) hl hj' hk hn).2.1

theorem arrival_cell (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : Arrival r a)
    (hv : R (p.fit T) u < 0.27) :

    ∃ s i j k : ℕ, k < 27 ∧ 93 ≤ j ∧ j+76 ≤ i ∧ 900 ≤ spanGap i j ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      ∃ m L β ξ c y v : ℝ, Sector s m ∧ RowCode s m L β ξ c ∧
        Necessary p true s i j k m L β ξ c y v := by
  have ha' : 10 ≤ a := by
    rcases hz with h|h|h
    · linarith only [h]
    · linarith only [h.1]
    · linarith only [h.1]
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands ha' ha
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ ((Wits.Gaussian.V14.E5.located ht hk hp).1.vertex a hi.center)
    hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  have hk' : k < 27 := by
    have hx := hh.vCell.1
    unfold floorV at hx
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hx,hv])
  have hs' := arrival_sector hz he.2 hb
  obtain ⟨hl,hl',hj₁,hg₀⟩ := sector_position hp hr hs' hj' hk' hn
  have hk₂ : p.k^2=0.04 := by rw [hk];norm_num
  have hp' := zoned_data ht hp hk₂ hi ha ho hq hc hh hj₁ hg₀ hl hl' hv
  exact ⟨s,i,j,k,hk',hj₁,hl,hg₀,hh,_,_,_,_,_,_,_,hs',hr,upgrade ht hp hk₂ he hq hc hh hp' hn⟩


theorem geometry_of_arrival (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : Arrival r a)
    (hv : R (p.fit T) u < 0.27) :
    2.325 ≤ q ∧ u-(a+q) ∈ Ico (1.9:ℝ) 5.625 ∧
      4.505 ≤ u-leftSignal T (a+q) := by
  obtain ⟨s,i,j,k,_,hj,hl,hg,hh,_,_,_,_,_,_,_,_,hr,hn⟩ :=
    arrival_cell ht hp hk hi ha ho hq hu hc hz hv
  have h₁ := (ho.slab q ⟨by linarith only [hq],le_rfl⟩).2.2.2.1
  rw [sideValue,if_pos rfl] at h₁
  have hy := hh.qCell.1
  have hx := hh.dCell
  unfold floorD node at hx
  unfold node at hy
  have hr' : (j:ℝ)+76 ≤ i := by exact_mod_cast hl
  have hj' : (93:ℝ) ≤ j := by exact_mod_cast hj
  have he : (901:ℝ)+j ≤ 5*i := by
    exact_mod_cast (show 901+j ≤ 5*i by unfold spanGap at hg;omega)
  have hv' : i < j+225 := by
    have hL := Calc.Ray.length_limit hp hr hn
    have hU : lengthMilli s i ≤ 6100 := by unfold lengthMilli;split_ifs <;> decide
    omega
  have hi' : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
  exact ⟨by linarith only [hj',hy],⟨by linarith only [hr',hx.1],
    by linarith only [hi',hx.2]⟩,by linarith only [he,h₁,hx.1,hy]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasPrecise -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Precise
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Calc
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s j w z A B i l : ℕ} {m : ℝ}

def Certified (i l z : ℕ) : Prop :=
  below (frac (1105^z) (1000^z) * hiM l * hiH i * fall i l) (Calc.k 25)

instance (i l z : ℕ) : Decidable (Certified i l z) := by
  unfold Certified below
  infer_instance

theorem reverse (hp : p.σ=5) (hi : 0 < i) (hl : i ≤ l) (h : Certified i l z) :
    (1.105:ℝ)^z < tail p (pt i) / tail p (pt l) := by
  have hh := below_val h
  rw [val_k,val_times,val_times,val_times,val_frac _ (by positivity),Nat.cast_pow,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,Nat.cast_ofNat,←div_pow,
    show (1105:ℝ)/1000=1.105 by norm_num] at hh
  have hd : difference l i = -difference i l := by unfold difference;ring
  have h₁ : (1.105:ℝ)^z * (tail p (pt l) / tail p (pt i)) < 1 := by
    rw [ratio_eq hp,hd,←mul_assoc,←mul_assoc,←mul_assoc]
    have H := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left (high_mass hp (hi.trans_le hl))
        (by positivity : 0 ≤ (1.105:ℝ)^z)) (high_rate hp hi)
        (positive_rate p _).le (mul_nonneg (by positivity) (nonneg _)))
      (fall_upper hl) (exp_pos _).le
      (mul_nonneg (mul_nonneg (by positivity) (nonneg _)) (nonneg _))
    linarith only [H,hh]
  rw [←mul_div_assoc,div_lt_iff₀ (tpos p _),one_mul] at h₁
  exact (lt_div_iff₀ (tpos p _)).2 h₁

theorem mass (hp : p.σ=5) (hw : w < origin s) (hm : (w:ℝ)/40 ≤ m)
    (hh : Certified (25*(origin s-w)) (25*(origin s+j)) z) :
    Sharp.trialM z ≤ floorProb p s j m := by
  have H := reverse hp (by omega) (by omega) hh
  have h₁ : pt (25*(origin s-w)) = centerLo s - (w:ℝ)/40 := by
    unfold pt centerLo
    rw [Nat.cast_mul,Nat.cast_sub hw.le,origin]
    push_cast
    ring
  have h₂ : pt (25*(origin s+j)) = centerLo s + node j := by
    unfold pt centerLo node origin
    push_cast
    ring
  rw [h₁,h₂] at H
  unfold Sharp.trialM floorProb
  exact sub_le_sub (H.le.trans (div_le_div_of_nonneg_right
    (tail_antitone p (sub_le_sub_left hm _)) (tpos p _).le)) le_rfl

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Precise
end
end

/- V14NewAtlasClearance -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b w lo hi : ℕ} {m L β ξ e y v : ℝ}

def Bound (i j k : ℕ) : Prop :=
  93 ≤ j ∧ j+61 ≤ i ∧ 812 ≤ spanGap i j ∧ (k < 22 → j+70 ≤ i ∧ 857 ≤ spanGap i j)

def demand (i j : ℕ) :=
  min (Entry30.ask i j) (if j<93 ∨ i<j+61 ∨ spanGap i j<812 then 27
    else if i<j+70 ∨ spanGap i j<857 then 22 else 0)

theorem small {next : Bool} (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ e y v) (hx : ¬Bound i j k) :
    i ≤ 224 ∧ j ≤ 143 ∧ k < demand i j := by
  have ht := Entry30.upper_index hk hn
  refine ⟨?_,?_⟩
  · by_cases hh : j < 93
    · exact (Entry30.rectangle hj hk hn (by omega)).1
    have hu := signed_gate (d:=70) (g:=856) (h:=143) hn.gate hn.indices.2.1
      hn.indices.2.2.2.2.1 hk (by decide) (by decide) (by decide)
      (fun h => hx (by unfold Bound spanGap;unfold Position at h;omega))
    unfold Bound spanGap at hx
    omega
  constructor
  · by_cases hh : j < 93
    · omega
    exact signed_gate (d:=70) (g:=856) hn.gate hn.indices.2.1 hn.indices.2.2.2.2.1 hk
      (by decide) (by decide) (by decide)
      (fun h => hx (by unfold Bound spanGap;unfold Position at h;omega))
  unfold demand
  unfold Bound at hx
  split_ifs <;> omega

theorem paid (hg : priceGate i j k) (hk : k < demand i j) :
    4*j^2 < 2000*demand i j+5*(i-j+(j-i)+1)^2 := by
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  have ha : (k:ℤ)+1 ≤ demand i j := by omega
  have hu : 4*(j:ℤ)^2 < 2000*(demand i j:ℤ)+5*((↑(i-j+(j-i)+1):ℤ))^2 := by
    split_ifs at hh with h
    · rw [show (↑(i-j+(j-i)+1):ℤ) = (i:ℤ)-j+1 by omega]
      linarith only [hh,ha]
    have hw := pow_le_pow_left₀ (by omega : 0 ≤ (j:ℤ)-i)
      (by omega : (j:ℤ)-i ≤ (↑(i-j+(j-i)+1):ℤ)) 2
    linarith only [hh,ha,hw]
  exact_mod_cast hu

structure Mark where
  l : ℕ
  z : ℕ
  f : ℕ

def Valid (b w i : ℕ) (t : Mark) : Prop :=
  w < origin 0 ∧ 0 < t.z ∧
    Precise.Certified (25*(origin 0-w)) (25*(origin 0+t.l)) t.z ∧
    t.f ≤ Aligned.score t.z (i+b)

def Meets (i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ demand i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (b w i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid b w i t) ∧
  ∀ u : Fin 78, let j := 66 + u.val
                0 < demand i j → 4*j^2 < 2000*demand i j+5*(i-j+(j-i)+1)^2 →
                ∃ t ∈ xs, Meets i j t

instance (b w i : ℕ) (t : Mark) : Decidable (Valid b w i t) := by unfold Valid;infer_instance
instance (i j : ℕ) (t : Mark) : Decidable (Meets i j t) := by unfold Meets;infer_instance
instance (b w i : ℕ) (xs : List Mark) : Decidable (Tested b w i xs) := by
  unfold Tested
  infer_instance

def Rows (b w lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested b w i xs

theorem add_rows {x : ℕ} (hl : Rows b w lo x) (hr : Rows b w (x+1) hi) :
    Rows b w lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested b w (lo+u.val) (f (lo+u.val))) :
    Rows b w lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩

theorem accept {next : Bool} (hp : p.σ=5)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hj : 66 ≤ j) (hk : k < 27) (hlv : levy i ≤ k) (ht : Rows b w 134 224)
    (hn : Necessary p next s i j k m L β ξ e y v) : Bound i j k := by
  by_contra hx
  obtain ⟨hu,hj',hh⟩ := small hj hk hn hx
  have hi : 134 ≤ i := by
    by_contra! h
    have edge : ∀ x : Fin 134, 27 ≤ levy x.val := by decide +kernel
    have hh' : 27 ≤ levy i := edge ⟨i,h⟩
    omega
  obtain ⟨xs,hr,ht'⟩ := ht i hi hu
  have ht'' := ht' ⟨j-66,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hl,hq⟩ := ht'' (by omega) (paid hn.gate hh)
  obtain ⟨hw,hz,hmass,he⟩ := hr t htm
  have hM := (Precise.mass hp hw hm hmass).trans (north hp (Nat.zero_le s) hl hm')
  exact fine hb hM hz le_rfl (hq.trans
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ he))) hh (fromCell hn)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
end
end

/- V14NewAtlasClearanceGrid5 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
set_option maxHeartbeats 920000000
set_option maxRecDepth 48000
set_option Elab.async false

private def p94_332_block5_134_marks (i : ℕ) : List Mark :=
  (if i < 136 then (if i < 135 then [⟨66,16,41732264968301⟩] else [⟨66,16,40912189408704⟩]) else (if i < 137 then [⟨66,16,40293395984518⟩] else (if i < 138 then [⟨66,16,39467750199904⟩] else [⟨66,16,38822216476822⟩])))
private theorem p94_332_block5_134 : Rows 5 76 134 138 :=
  table_rows p94_332_block5_134_marks (by decide +kernel)

private def p94_332_block5_139_marks (i : ℕ) : List Mark :=
  (if i < 141 then (if i < 140 then [⟨66,16,37994395334520⟩] else [⟨66,16,37330771604417⟩]) else (if i < 142 then [⟨66,16,36507091873311⟩] else (if i < 143 then [⟨66,16,35829719072426⟩] else [⟨66,16,35012447960971⟩])))
private theorem p94_332_block5_139 : Rows 5 76 139 143 :=
  table_rows p94_332_block5_139_marks (by decide +kernel)

private def p94_332_block5_144_marks (i : ℕ) : List Mark :=
  (if i < 146 then (if i < 145 then [⟨66,16,34328415210402⟩] else [⟨66,16,33522624214234⟩]) else (if i < 147 then [⟨66,16,32835099003503⟩] else (if i < 148 then [⟨66,16,32042169457192⟩] else [⟨66,16,31356939383447⟩])))
private theorem p94_332_block5_144 : Rows 5 76 144 148 :=
  table_rows p94_332_block5_144_marks (by decide +kernel)

private def p94_332_block5_149_marks (i : ℕ) : List Mark :=
  (if i < 151 then (if i < 150 then [⟨66,16,30580897691056⟩] else [⟨66,16,29900101284686⟩]) else (if i < 152 then [⟨66,16,29141580056946⟩] else (if i < 153 then [⟨66,16,28469878189333⟩] else [⟨66,16,27732058305112⟩])))
private theorem p94_332_block5_149 : Rows 5 76 149 153 :=
  table_rows p94_332_block5_149_marks (by decide +kernel)

private def p94_332_block5_154_marks (i : ℕ) : List Mark :=
  (if i < 156 then (if i < 155 then [⟨66,16,27070795447829⟩] else [⟨66,16,26353729139030⟩]) else (if i < 157 then [⟨66,16,25706564694140⟩] else (if i < 158 then [⟨66,16,25012676743343⟩] else [⟨66,16,24380269592618⟩])))
private theorem p94_332_block5_154 : Rows 5 76 154 158 :=
  table_rows p94_332_block5_154_marks (by decide +kernel)

private def p94_332_block5_159_marks (i : ℕ) : List Mark :=
  (if i < 161 then (if i < 160 then [⟨66,16,23709176800110⟩,⟨120,24,42156165808468⟩] else [⟨66,16,23094405645820⟩,⟨116,23,38598214682471⟩]) else (if i < 162 then [⟨66,16,22447926530688⟩,⟨111,22,35202601022423⟩] else (if i < 163 then [⟨66,16,21850873162357⟩,⟨106,22,34246701264296⟩] else [⟨66,16,21228266407074⟩,⟨101,21,31140826001153⟩])))
private theorem p94_332_block5_159 : Rows 5 76 159 163 :=
  table_rows p94_332_block5_159_marks (by decide +kernel)

private def p94_332_block5_164_marks (i : ℕ) : List Mark :=
  (if i < 166 then (if i < 165 then [⟨66,16,20651146437463⟩,⟨96,20,28266331687575⟩] else [⟨66,16,20053756913503⟩,⟨91,20,27444247789409⟩]) else (if i < 167 then [⟨66,16,19496215943400⟩,⟨88,19,24818037651672⟩] else (if i < 168 then [⟨66,16,18923030220439⟩,⟨88,19,24085731982198⟩] else [⟨66,16,18386714813342⟩,⟨88,19,23397185960875⟩])))
private theorem p94_332_block5_164 : Rows 5 76 164 168 :=
  table_rows p94_332_block5_164_marks (by decide +kernel)

private def p94_332_block5_169_marks (i : ℕ) : List Mark :=
  (if i < 171 then (if i < 170 then [⟨66,16,17838670635583⟩,⟨88,19,22697327684896⟩] else [⟨66,16,17322894257979⟩,⟨89,19,22036235409389⟩]) else (if i < 172 then [⟨66,16,16798795361223⟩,⟨88,19,21367635910502⟩] else (if i < 173 then [⟨66,16,16304751554220⟩,⟨88,19,20734938850127⟩] else [⟨66,16,15805226756595⟩,⟨88,19,20097895557582⟩])))
private theorem p94_332_block5_169 : Rows 5 76 169 173 :=
  table_rows p94_332_block5_169_marks (by decide +kernel)

private def p94_332_block5_174_marks (i : ℕ) : List Mark :=
  (if i < 176 then (if i < 175 then [⟨66,16,15331997456745⟩,⟨88,19,19492689843066⟩,⟨125,25,28749364336475⟩] else [⟨66,16,14855727551448⟩,⟨88,19,18885838864754⟩,⟨118,23,24711330497013⟩]) else (if i < 177 then [⟨66,16,14404115107088⟩,⟨88,19,18308633430407⟩,⟨111,22,22489048446479⟩] else (if i < 178 then [⟨66,16,13951459917581⟩,⟨89,19,17731993780890⟩,⟨104,21,20398037674542⟩] else [⟨66,16,13520390427618⟩,⟨88,19,17181709803382⟩,⟨97,20,18457445633057⟩,⟨125,25,25332251253072⟩])))
private theorem p94_332_block5_174 : Rows 5 76 174 178 :=
  table_rows p94_332_block5_174_marks (by decide +kernel)

private def p94_332_block5_179_marks (i : ℕ) : List Mark :=
  (if i < 181 then (if i < 180 then [⟨66,16,13089986438433⟩,⟨88,19,16633830286663⟩,⟨94,20,17868726552266⟩,⟨117,23,21758221407380⟩] else [⟨66,16,12679972014895⟩,⟨88,19,16110632291066⟩,⟨94,20,17306092378052⟩,⟨110,22,19784720635502⟩]) else (if i < 182 then [⟨66,16,12271966651105⟩,⟨88,19,15591332890281⟩,⟨94,20,16748083846937⟩,⟨101,21,17932603605206⟩,⟨128,25,22984729362943⟩] else (if i < 183 then [⟨67,16,11881827151953⟩,⟨89,19,15094006968730⟩,⟨98,21,17359710610615⟩,⟨121,24,20977581733818⟩] else [⟨68,16,11494829233065⟩,⟨88,19,14601777202251⟩,⟨103,21,16793460493421⟩,⟨113,23,19096223158629⟩])))
private theorem p94_332_block5_179 : Rows 5 76 179 183 :=
  table_rows p94_332_block5_179_marks (by decide +kernel)

private def p94_332_block5_184_marks (i : ℕ) : List Mark :=
  (if i < 186 then (if i < 185 then [⟨68,16,11124842715903⟩,⟨89,19,14130272657958⟩,⟨108,22,17349968591716⟩] else [⟨69,17,11706677212815⟩,⟨90,20,14677626457109⟩,⟨113,23,17869357778228⟩]) else (if i < 187 then [⟨69,17,11324327166635⟩,⟨90,20,14197200330517⟩,⟨118,23,17283822380800⟩] else (if i < 188 then [⟨70,17,10947328439516⟩,⟨90,20,13724289747353⟩,⟨123,24,17756139588226⟩] else [⟨71,17,10585712170589⟩,⟨91,20,13270005272900⟩,⟨125,25,18209222650963⟩])))
private theorem p94_332_block5_184 : Rows 5 76 184 188 :=
  table_rows p94_332_block5_184_marks (by decide +kernel)

private def p94_332_block5_189_marks (i : ℕ) : List Mark :=
  (if i < 191 then (if i < 190 then [⟨71,17,10229971082315⟩,⟨90,20,12823732551714⟩,⟨116,23,15611529447533⟩,⟨129,25,17597415551801⟩] else [⟨72,17,9887828227485⟩,⟨91,20,12394175857571⟩,⟨107,22,14167072997026⟩,⟨130,25,17007661805015⟩]) else (if i < 192 then [⟨73,17,9551939300800⟩,⟨90,20,11973018000334⟩,⟨98,21,12818658726373⟩,⟨126,25,16430484241051⟩] else (if i < 193 then [⟨73,17,9229127400578⟩,⟨91,20,11567762950018⟩,⟨103,21,12384650893135⟩,⟨117,23,14082176559262⟩,⟨132,26,16809082631714⟩] else [⟨74,17,8912823940923⟩,⟨91,20,11171106357415⟩,⟨108,22,12769007936215⟩,⟨133,26,16233624053998⟩])))
private theorem p94_332_block5_189 : Rows 5 76 189 193 :=
  table_rows p94_332_block5_189_marks (by decide +kernel)

private def p94_332_block5_194_marks (i : ℕ) : List Mark :=
  (if i < 196 then (if i < 195 then [⟨74,17,8608086504054⟩,⟨91,20,10788762521142⟩,⟨113,23,13133916010911⟩,⟨134,26,15678207216522⟩] else [⟨75,17,8310011688491⟩,⟨91,20,10415128875856⟩,⟨118,23,12679343670519⟩]) else (if i < 197 then [⟨76,18,8685205802953⟩,⟨123,24,13009372425278⟩] else (if i < 198 then [⟨76,18,8381856488987⟩,⟨92,20,9703937991630⟩,⟨128,25,13318240025614⟩] else [⟨77,18,8089221051981⟩,⟨129,25,12853338791812⟩])))
private theorem p94_332_block5_194 : Rows 5 76 194 198 :=
  table_rows p94_332_block5_194_marks (by decide +kernel)

private def p94_332_block5_199_marks (i : ℕ) : List Mark :=
  (if i < 201 then (if i < 200 then [⟨78,18,7803923293566⟩,⟨130,25,12400735478556⟩] else [⟨78,18,7528987194020⟩]) else (if i < 202 then [⟨79,18,7261284403419⟩] else (if i < 203 then [⟨79,18,7002839830039⟩] else [⟨80,18,6751490398899⟩])))
private theorem p94_332_block5_199 : Rows 5 76 199 203 :=
  table_rows p94_332_block5_199_marks (by decide +kernel)

private def p94_332_block5_204_marks (i : ℕ) : List Mark :=
  (if i < 206 then (if i < 205 then [⟨81,18,6509130315781⟩] else [⟨81,18,6273685288597⟩]) else (if i < 207 then [⟨82,18,6046269069391⟩] else (if i < 208 then [⟨82,18,5825561423531⟩] else [⟨83,19,6049977692494⟩])))
private theorem p94_332_block5_204 : Rows 5 76 204 208 :=
  table_rows p94_332_block5_204_marks (by decide +kernel)

private def p94_332_block5_209_marks (i : ℕ) : List Mark :=
  (if i < 211 then (if i < 210 then [⟨84,19,5827480256641⟩] else [⟨84,19,5612530923555⟩]) else (if i < 212 then [⟨85,19,5404304746125⟩] else (if i < 213 then [⟨85,19,5203411404599⟩] else [⟨86,19,5008956963401⟩])))
private theorem p94_332_block5_209 : Rows 5 76 209 213 :=
  table_rows p94_332_block5_209_marks (by decide +kernel)

private def p94_332_block5_214_marks (i : ℕ) : List Mark :=
  (if i < 216 then (if i < 215 then [⟨87,19,4821091397176⟩] else [⟨87,19,4639376971160⟩]) else (if i < 217 then [⟨88,19,4464079814793⟩] else (if i < 218 then [⟨88,19,4294630383200⟩] else [⟨89,19,4130949563072⟩])))
private theorem p94_332_block5_214 : Rows 5 76 214 218 :=
  table_rows p94_332_block5_214_marks (by decide +kernel)

private def p94_332_block5_219_marks (i : ℕ) : List Mark :=
  (if i < 221 then (if i < 220 then [⟨90,20,4267060014912⟩] else [⟨90,20,4103274589611⟩]) else (if i < 222 then [⟨91,20,3945150095972⟩] else (if i < 223 then [⟨91,20,3792459625951⟩] else [⟨92,20,3645127035964⟩])))
private theorem p94_332_block5_219 : Rows 5 76 219 223 :=
  table_rows p94_332_block5_219_marks (by decide +kernel)

private def p94_332_block5_224_marks (_i : ℕ) : List Mark :=
  [⟨92,20,3503058358741⟩]
private theorem p94_332_block5_224 : Rows 5 76 224 224 :=
  table_rows p94_332_block5_224_marks (by decide +kernel)
theorem cover5 : Rows 5 76 134 224 :=
  (add_rows p94_332_block5_134 (add_rows p94_332_block5_139 (add_rows p94_332_block5_144 (add_rows p94_332_block5_149 (add_rows p94_332_block5_154 (add_rows p94_332_block5_159 (add_rows p94_332_block5_164 (add_rows p94_332_block5_169 (add_rows p94_332_block5_174 (add_rows p94_332_block5_179 (add_rows p94_332_block5_184 (add_rows p94_332_block5_189 (add_rows p94_332_block5_194 (add_rows p94_332_block5_199 (add_rows p94_332_block5_204 (add_rows p94_332_block5_209 (add_rows p94_332_block5_214 (add_rows p94_332_block5_219 p94_332_block5_224))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
end

/- V14NewAtlasClearanceGrid7 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
set_option maxHeartbeats 920000000
set_option maxRecDepth 48000
set_option Elab.async false

private def p94_333_block7_134_marks (i : ℕ) : List Mark :=
  (if i < 136 then (if i < 135 then [⟨66,19,51911766559574⟩] else [⟨66,19,50827222276083⟩]) else (if i < 137 then [⟨66,19,49949184028485⟩] else (if i < 138 then [⟨66,19,48865923792138⟩] else [⟨66,19,47970732597790⟩])))
private theorem p94_333_block7_134 : Rows 7 108 134 138 :=
  table_rows p94_333_block7_134_marks (by decide +kernel)

private def p94_333_block7_139_marks (i : ℕ) : List Mark :=
  (if i < 141 then (if i < 140 then [⟨66,19,46895745725225⟩] else [⟨66,19,45989178374009⟩]) else (if i < 142 then [⟨66,19,44925835153435⟩] else (if i < 143 then [⟨66,19,44015696877989⟩] else [⟨66,19,42969487868318⟩])))
private theorem p94_333_block7_139 : Rows 7 108 139 143 :=
  table_rows p94_333_block7_139_marks (by decide +kernel)

private def p94_333_block7_144_marks (i : ℕ) : List Mark :=
  (if i < 146 then (if i < 145 then [⟨66,19,42060030809668⟩] else [⟨66,19,41033133468222⟩]) else (if i < 147 then [⟨66,19,40130593611931⟩] else (if i < 148 then [⟨66,19,39127258402638⟩] else [⟨66,19,38234630249827⟩])))
private theorem p94_333_block7_144 : Rows 7 108 144 148 :=
  table_rows p94_333_block7_144_marks (by decide +kernel)

private def p94_333_block7_149_marks (i : ℕ) : List Mark :=
  (if i < 151 then (if i < 150 then [⟨66,19,37256062618001⟩] else [⟨66,19,36378197048499⟩]) else (if i < 152 then [⟨66,19,35427582460844⟩] else (if i < 153 then [⟨66,19,34566427632284⟩] else [⟨66,19,33644246232527⟩])))
private theorem p94_333_block7_149 : Rows 7 108 149 153 :=
  table_rows p94_333_block7_149_marks (by decide +kernel)

private def p94_333_block7_154_marks (i : ℕ) : List Mark :=
  (if i < 156 then (if i < 155 then [⟨66,19,32803577344357⟩] else [⟨66,19,31912152098409⟩]) else (if i < 157 then [⟨66,19,31093011352395⟩] else (if i < 158 then [⟨66,19,30232205575442⟩] else [⟨66,19,29437443325113⟩])))
private theorem p94_333_block7_154 : Rows 7 108 154 158 :=
  table_rows p94_333_block7_154_marks (by decide +kernel)

private def p94_333_block7_159_marks (i : ℕ) : List Mark :=
  (if i < 161 then (if i < 160 then [⟨66,19,28608907635726⟩] else [⟨66,19,27838869436023⟩]) else (if i < 162 then [⟨66,19,27041989617206⟩] else (if i < 163 then [⟨66,19,26298759287002⟩] else [⟨66,19,25534645091994⟩])))
private theorem p94_333_block7_159 : Rows 7 108 159 163 :=
  table_rows p94_333_block7_159_marks (by decide +kernel)

private def p94_333_block7_164_marks (i : ℕ) : List Mark :=
  (if i < 166 then (if i < 165 then [⟨66,19,24818037651672⟩] else [⟨66,19,24085731982198⟩]) else (if i < 167 then [⟨66,19,23397185960875⟩] else (if i < 168 then [⟨66,19,22697327684896⟩] else [⟨66,19,22036235409389⟩])))
private theorem p94_333_block7_164 : Rows 7 108 164 168 :=
  table_rows p94_333_block7_164_marks (by decide +kernel)

private def p94_333_block7_169_marks (i : ℕ) : List Mark :=
  (if i < 171 then (if i < 170 then [⟨66,19,21367635910502⟩] else [⟨66,19,20734938850127⟩]) else (if i < 172 then [⟨66,19,20097895557582⟩,⟨121,27,33180541668674⟩] else (if i < 173 then [⟨66,19,19492689843066⟩,⟨115,26,30438062008000⟩] else [⟨66,19,18885838864754⟩,⟨108,25,27854060258506⟩])))
private theorem p94_333_block7_169 : Rows 7 108 169 173 :=
  table_rows p94_333_block7_169_marks (by decide +kernel)

private def p94_333_block7_174_marks (i : ℕ) : List Mark :=
  (if i < 176 then (if i < 175 then [⟨66,19,18308633430407⟩,⟨101,24,25454931603994⟩] else [⟨66,19,17731993780890⟩,⟨94,23,23197681924277⟩]) else (if i < 177 then [⟨66,19,17181709803382⟩,⟨93,23,22475151925835⟩] else (if i < 178 then [⟨66,19,16633830286663⟩,⟨93,23,21758221407380⟩] else [⟨66,19,16110632291066⟩,⟨92,23,21071592514268⟩])))
private theorem p94_333_block7_174 : Rows 7 108 174 178 :=
  table_rows p94_333_block7_174_marks (by decide +kernel)

private def p94_333_block7_179_marks (i : ℕ) : List Mark :=
  (if i < 181 then (if i < 180 then [⟨66,19,15591332890281⟩,⟨93,23,20392087773253⟩] else [⟨66,19,15094006968730⟩,⟨92,23,19739966374338⟩]) else (if i < 182 then [⟨66,19,14601777202251⟩,⟨93,23,19096223158629⟩] else (if i < 183 then [⟨67,20,15177712672350⟩,⟨98,24,19636662585350⟩] else [⟨68,20,14677626457109⟩,⟨103,24,18989885577334⟩])))
private theorem p94_333_block7_179 : Rows 7 108 179 183 :=
  table_rows p94_333_block7_179_marks (by decide +kernel)

private def p94_333_block7_184_marks (i : ℕ) : List Mark :=
  (if i < 186 then (if i < 185 then [⟨68,20,14197200330517⟩,⟨108,25,19481529508058⟩] else [⟨69,20,13724289747353⟩,⟨113,26,19941503568090⟩]) else (if i < 187 then [⟨69,20,13270005272900⟩,⟨115,26,19280772392103⟩] else (if i < 188 then [⟨70,20,12823732551714⟩,⟨106,25,17597415551801⟩] else [⟨71,20,12394175857571⟩,⟨97,24,16034620163035⟩,⟨128,28,20102543947286⟩])))
private theorem p94_333_block7_184 : Rows 7 108 184 188 :=
  table_rows p94_333_block7_184_marks (by decide +kernel)

private def p94_333_block7_189_marks (i : ℕ) : List Mark :=
  (if i < 191 then (if i < 190 then [⟨71,20,11973018000334⟩,⟨93,23,14575822197095⟩,⟨129,28,19421604402327⟩] else [⟨72,20,11567762950018⟩,⟨94,23,14082176559262⟩,⟨130,28,18764559238591⟩]) else (if i < 192 then [⟨73,20,11171106357415⟩,⟨98,24,14452798534535⟩,⟨131,29,19111972169060⟩] else (if i < 193 then [⟨73,20,10788762521142⟩,⟨103,24,13958070895969⟩,⟨132,29,18459004247857⟩] else [⟨74,20,10415128875856⟩,⟨108,25,14293689428231⟩,⟨133,29,17822328795006⟩])))
private theorem p94_333_block7_189 : Rows 7 108 189 193 :=
  table_rows p94_333_block7_189_marks (by decide +kernel)

private def p94_333_block7_194_marks (i : ℕ) : List Mark :=
  (if i < 196 then (if i < 195 then [⟨74,20,10055180916639⟩,⟨113,26,14613352668202⟩,⟨134,29,17207438900453⟩] else [⟨75,21,10389160057143⟩,⟨118,27,14913114095424⟩]) else (if i < 197 then [⟨76,21,10026293776472⟩,⟨123,27,14392934783445⟩] else (if i < 198 then [⟨76,21,9672764446550⟩,⟨128,28,14664393316807⟩] else [⟨77,21,9331815866708⟩,⟨129,28,14148395325849⟩])))
private theorem p94_333_block7_194 : Rows 7 108 194 198 :=
  table_rows p94_333_block7_194_marks (by decide +kernel)

private def p94_333_block7_199_marks (i : ℕ) : List Mark :=
  (if i < 201 then (if i < 200 then [⟨78,21,9000024862501⟩,⟨130,28,13646787171841⟩] else [⟨78,21,8679652970425⟩]) else (if i < 202 then [⟨79,21,8368223681074⟩] else (if i < 203 then [⟨79,21,8067747084920⟩] else [⟨80,21,7775959292763⟩])))
private theorem p94_333_block7_199 : Rows 7 108 199 203 :=
  table_rows p94_333_block7_199_marks (by decide +kernel)

private def p94_333_block7_204_marks (i : ℕ) : List Mark :=
  (if i < 206 then (if i < 205 then [⟨81,21,7494109345078⟩] else [⟨81,21,7220662560842⟩]) else (if i < 207 then [⟨82,22,7427828804280⟩] else (if i < 208 then [⟨82,22,7154763314757⟩] else [⟨83,22,6890960879754⟩])))
private theorem p94_333_block7_204 : Rows 7 108 204 208 :=
  table_rows p94_333_block7_204_marks (by decide +kernel)

private def p94_333_block7_209_marks (i : ℕ) : List Mark :=
  (if i < 211 then (if i < 210 then [⟨84,22,6635462839493⟩] else [⟨84,22,6388865623332⟩]) else (if i < 212 then [⟨85,22,6150199599278⟩] else (if i < 213 then [⟨85,22,5919648182993⟩] else [⟨86,22,5696672695373⟩])))
private theorem p94_333_block7_209 : Rows 7 108 209 213 :=
  table_rows p94_333_block7_209_marks (by decide +kernel)

private def p94_333_block7_214_marks (i : ℕ) : List Mark :=
  (if i < 216 then (if i < 215 then [⟨87,22,5481488925991⟩] else [⟨87,22,5273505475712⟩]) else (if i < 217 then [⟨88,22,5072634193604⟩] else (if i < 218 then [⟨88,22,4878595910961⟩] else [⟨89,23,4997658505650⟩])))
private theorem p94_333_block7_214 : Rows 7 108 214 218 :=
  table_rows p94_333_block7_214_marks (by decide +kernel)

private def p94_333_block7_219_marks (i : ℕ) : List Mark :=
  (if i < 221 then (if i < 220 then [⟨90,23,4805175645586⟩] else [⟨90,23,4619337203546⟩]) else (if i < 222 then [⟨91,23,4440017571914⟩] else (if i < 223 then [⟨91,23,4267064410377⟩] else [⟨92,23,4100258498114⟩])))
private theorem p94_333_block7_219 : Rows 7 108 219 223 :=
  table_rows p94_333_block7_219_marks (by decide +kernel)

private def p94_333_block7_224_marks (_i : ℕ) : List Mark :=
  [⟨92,23,3939275045108⟩]
private theorem p94_333_block7_224 : Rows 7 108 224 224 :=
  table_rows p94_333_block7_224_marks (by decide +kernel)
theorem cover7 : Rows 7 108 134 224 :=
  (add_rows p94_333_block7_134 (add_rows p94_333_block7_139 (add_rows p94_333_block7_144 (add_rows p94_333_block7_149 (add_rows p94_333_block7_154 (add_rows p94_333_block7_159 (add_rows p94_333_block7_164 (add_rows p94_333_block7_169 (add_rows p94_333_block7_174 (add_rows p94_333_block7_179 (add_rows p94_333_block7_184 (add_rows p94_333_block7_189 (add_rows p94_333_block7_194 (add_rows p94_333_block7_199 (add_rows p94_333_block7_204 (add_rows p94_333_block7_209 (add_rows p94_333_block7_214 (add_rows p94_333_block7_219 p94_333_block7_224))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
end

/- V14NewAtlasClearanceGrid10 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
set_option maxHeartbeats 920000000
set_option maxRecDepth 48000
set_option Elab.async false

private def p94_334_block10_134_marks (i : ℕ) : List Mark :=
  (if i < 136 then (if i < 135 then [⟨66,23,64574246966756⟩] else [⟨66,23,63339521107759⟩]) else (if i < 137 then [⟨66,23,61905957169051⟩] else (if i < 138 then [⟨66,23,60663669086100⟩] else [⟨66,23,59248679584133⟩])))
private theorem p94_334_block10_134 : Rows 10 146 134 138 :=
  table_rows p94_334_block10_134_marks (by decide +kernel)

private def p94_334_block10_139_marks (i : ℕ) : List Mark :=
  (if i < 141 then (if i < 140 then [⟨66,23,58007746895147⟩] else [⟨66,23,56617571682131⟩]) else (if i < 142 then [⟨66,23,55383780617198⟩] else (if i < 143 then [⟨66,23,54021820662474⟩] else [⟨66,23,52802089146705⟩])))
private theorem p94_334_block10_139 : Rows 10 146 139 143 :=
  table_rows p94_334_block10_139_marks (by decide +kernel)

private def p94_334_block10_144_marks (i : ℕ) : List Mark :=
  (if i < 146 then (if i < 145 then [⟨66,23,51473000811590⟩] else [⟨66,23,50271473355170⟩]) else (if i < 147 then [⟨66,23,48977326744111⟩] else (if i < 148 then [⟨66,23,47799187743344⟩] else [⟨66,23,46543283704069⟩])))
private theorem p94_334_block10_144 : Rows 10 146 144 148 :=
  table_rows p94_334_block10_144_marks (by decide +kernel)

private def p94_334_block10_149_marks (i : ℕ) : List Mark :=
  (if i < 151 then (if i < 150 then [⟨66,23,45391304741824⟩] else [⟨66,23,44174725247682⟩]) else (if i < 152 then [⟨66,23,43052773958408⟩] else (if i < 153 then [⟨66,23,41877731696944⟩] else [⟨66,23,40787404300409⟩])))
private theorem p94_334_block10_149 : Rows 10 146 149 153 :=
  table_rows p94_334_block10_149_marks (by decide +kernel)

private def p94_334_block10_154_marks (i : ℕ) : List Mark :=
  (if i < 156 then (if i < 155 then [⟨66,23,39654153637903⟩] else [⟨66,23,38598214682471⟩]) else (if i < 157 then [⟨66,23,37508145908553⟩] else (if i < 158 then [⟨66,23,36487300189954⟩] else [⟨66,23,35440049914052⟩])))
private theorem p94_334_block10_154 : Rows 10 146 154 158 :=
  table_rows p94_334_block10_154_marks (by decide +kernel)

private def p94_334_block10_159_marks (i : ℕ) : List Mark :=
  (if i < 161 then (if i < 160 then [⟨66,23,34456160289517⟩] else [⟨66,23,33452458624999⟩]) else (if i < 162 then [⟨66,23,32505538258256⟩] else (if i < 163 then [⟨66,23,31544528796346⟩] else [⟨66,23,30635672877189⟩])))
private theorem p94_334_block10_159 : Rows 10 146 159 163 :=
  table_rows p94_334_block10_159_marks (by decide +kernel)

private def p94_334_block10_164_marks (i : ℕ) : List Mark :=
  (if i < 166 then (if i < 165 then [⟨66,23,29717573307803⟩] else [⟨66,23,28846318286812⟩]) else (if i < 167 then [⟨66,23,27969950373946⟩] else (if i < 168 then [⟨66,23,27136781375087⟩] else [⟨66,23,26301971773518⟩])))
private theorem p94_334_block10_164 : Rows 10 146 164 168 :=
  table_rows p94_334_block10_164_marks (by decide +kernel)

private def p94_334_block10_169_marks (i : ℕ) : List Mark :=
  (if i < 171 then (if i < 170 then [⟨66,23,25506025719045⟩] else [⟨66,23,24711330497013⟩]) else (if i < 172 then [⟨66,23,23952692206589⟩] else (if i < 173 then [⟨66,23,23197681924277⟩] else [⟨66,23,22475151925835⟩])))
private theorem p94_334_block10_169 : Rows 10 146 169 173 :=
  table_rows p94_334_block10_169_marks (by decide +kernel)

private def p94_334_block10_174_marks (i : ℕ) : List Mark :=
  (if i < 176 then (if i < 175 then [⟨66,23,21758221407380⟩] else [⟨66,23,21071592514268⟩]) else (if i < 177 then [⟨66,23,20392087773253⟩] else (if i < 178 then [⟨66,23,19739966374338⟩] else [⟨66,23,19096223158629⟩])))
private theorem p94_334_block10_174 : Rows 10 146 174 178 :=
  table_rows p94_334_block10_174_marks (by decide +kernel)

private def p94_334_block10_179_marks (i : ℕ) : List Mark :=
  (if i < 181 then (if i < 180 then [⟨66,23,18478134767939⟩] else [⟨66,23,17869357778228⟩,⟨122,31,27806847199216⟩]) else (if i < 182 then [⟨66,23,17283822380800⟩,⟨114,30,25565895322030⟩] else (if i < 183 then [⟨67,23,16708296944476⟩,⟨106,28,22257720426423⟩] else [⟨68,23,16154676177745⟩,⟨103,28,21520680790599⟩])))
private theorem p94_334_block10_179 : Rows 10 146 179 183 :=
  table_rows p94_334_block10_179_marks (by decide +kernel)

private def p94_334_block10_184_marks (i : ℕ) : List Mark :=
  (if i < 186 then (if i < 185 then [⟨68,23,15611529447533⟩,⟨108,29,21931913394628⟩] else [⟨69,23,15088269216502⟩,⟨113,29,21197990537857⟩]) else (if i < 187 then [⟨69,23,14575822197095⟩,⟨118,30,21572946842403⟩] else (if i < 188 then [⟨70,23,14082176559262⟩,⟨123,31,21933879164717⟩] else [⟨71,24,14452798534535⟩,⟨128,32,22273679571262⟩])))
private theorem p94_334_block10_184 : Rows 10 146 184 188 :=
  table_rows p94_334_block10_184_marks (by decide +kernel)

private def p94_334_block10_189_marks (i : ℕ) : List Mark :=
  (if i < 191 then (if i < 190 then [⟨71,24,13958070895969⟩,⟨129,32,21514422446063⟩] else [⟨72,24,13475152037752⟩,⟨130,32,20774490284464⟩]) else (if i < 192 then [⟨73,24,13009372425278⟩,⟨131,32,20059338829714⟩] else (if i < 193 then [⟨73,24,12555290929969⟩,⟨122,31,18415020729831⟩] else [⟨74,24,12116904987029⟩,⟨112,29,16029885862206⟩])))
private theorem p94_334_block10_189 : Rows 10 146 189 193 :=
  table_rows p94_334_block10_189_marks (by decide +kernel)

private def p94_334_block10_194_marks (i : ℕ) : List Mark :=
  (if i < 196 then (if i < 195 then [⟨74,24,11690044508074⟩,⟨113,29,15466886894239⟩,⟨134,32,18035370776601⟩] else [⟨75,24,11278086705016⟩,⟨118,30,15722698991495⟩]) else (if i < 197 then [⟨76,24,10877409295713⟩,⟨123,31,15963527059032⟩] else (if i < 198 then [⟨76,24,10490395087480⟩,⟨128,32,16193037573295⟩] else [⟨77,24,10114348086919⟩,⟨129,32,15615787879770⟩])))
private theorem p94_334_block10_194 : Rows 10 146 194 198 :=
  table_rows p94_334_block10_194_marks (by decide +kernel)

private def p94_334_block10_199_marks (i : ℕ) : List Mark :=
  (if i < 201 then (if i < 200 then [⟨78,24,9751326209797⟩,⟨130,32,15057749163318⟩] else [⟨78,24,9398920788825⟩]) else (if i < 202 then [⟨79,25,9610039841734⟩] else (if i < 203 then [⟨79,25,9259876488240⟩] else [⟨80,25,8921748891742⟩])))
private theorem p94_334_block10_199 : Rows 10 146 199 203 :=
  table_rows p94_334_block10_199_marks (by decide +kernel)

private def p94_334_block10_204_marks (i : ℕ) : List Mark :=
  (if i < 206 then (if i < 205 then [⟨81,25,8594081564295⟩] else [⟨81,25,8277500398482⟩]) else (if i < 207 then [⟨82,25,7970941587990⟩] else (if i < 208 then [⟨82,25,7674940317456⟩] else [⟨83,25,7388510465193⟩])))
private theorem p94_334_block10_204 : Rows 10 146 204 208 :=
  table_rows p94_334_block10_204_marks (by decide +kernel)

private def p94_334_block10_209_marks (i : ℕ) : List Mark :=
  (if i < 211 then (if i < 210 then [⟨84,25,7111806066477⟩] else [⟨84,25,6844213552714⟩]) else (if i < 212 then [⟨85,25,6585902163474⟩] else (if i < 213 then [⟨85,25,6336243127699⟩] else [⟨86,26,6456835712839⟩])))
private theorem p94_334_block10_209 : Rows 10 146 209 213 :=
  table_rows p94_334_block10_209_marks (by decide +kernel)

private def p94_334_block10_214_marks (i : ℕ) : List Mark :=
  (if i < 216 then (if i < 215 then [⟨87,26,6210223886263⟩] else [⟨87,26,5972216710299⟩]) else (if i < 217 then [⟨88,26,5742440600056⟩] else (if i < 218 then [⟨88,26,5520604192302⟩] else [⟨89,26,5306546172777⟩])))
private theorem p94_334_block10_214 : Rows 10 146 214 218 :=
  table_rows p94_334_block10_214_marks (by decide +kernel)

private def p94_334_block10_219_marks (i : ℕ) : List Mark :=
  (if i < 221 then (if i < 220 then [⟨90,26,5100041768554⟩] else [⟨90,26,4900873324658⟩]) else (if i < 222 then [⟨91,26,4708668318667⟩] else (if i < 223 then [⟨91,26,4523380078363⟩] else [⟨92,26,4344709159255⟩])))
private theorem p94_334_block10_219 : Rows 10 146 219 223 :=
  table_rows p94_334_block10_219_marks (by decide +kernel)

private def p94_334_block10_224_marks (_i : ℕ) : List Mark :=
  [⟨92,26,4172540731124⟩]
private theorem p94_334_block10_224 : Rows 10 146 224 224 :=
  table_rows p94_334_block10_224_marks (by decide +kernel)
theorem cover10 : Rows 10 146 134 224 :=
  (add_rows p94_334_block10_134 (add_rows p94_334_block10_139 (add_rows p94_334_block10_144 (add_rows p94_334_block10_149 (add_rows p94_334_block10_154 (add_rows p94_334_block10_159 (add_rows p94_334_block10_164 (add_rows p94_334_block10_169 (add_rows p94_334_block10_174 (add_rows p94_334_block10_179 (add_rows p94_334_block10_184 (add_rows p94_334_block10_189 (add_rows p94_334_block10_194 (add_rows p94_334_block10_199 (add_rows p94_334_block10_204 (add_rows p94_334_block10_209 (add_rows p94_334_block10_214 (add_rows p94_334_block10_219 p94_334_block10_224))))))))))))))))))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Clearance
end

/- V14NewAtlasClearanceResult -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Clearance
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ}
variable {r a q u m L β ξ c y v : ℝ}

theorem clearance_position {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hj : 66 ≤ j) (hk : k < 27) (hlv : levy i ≤ k)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    Bound i j k ∧ i < j+225 := by
  have hh := Calc.Ray.length_limit hp hr hn
  have hu : lengthMilli s i ≤ 6100 := by unfold lengthMilli;split_ifs <;> decide
  refine ⟨?_,by omega⟩
  by_cases h : 40 ≤ s
  · obtain ⟨hl,_,hj',hg,_⟩ := outer_position hp hr h hj hk hn
    unfold Bound
    omega
  cases hr with
  | short _ =>
    exact Clearance.accept hp (by norm_num) (by norm_num) (by norm_num) hj hk hlv cover5 hn
  | medium _ =>
    exact Clearance.accept hp (by norm_num) (by norm_num) (by norm_num) hj hk hlv cover7 hn
  | long _ =>
    exact Clearance.accept hp (by norm_num) (by norm_num) (by norm_num) hj hk hlv cover10 hn
  | middle _ _ => omega
  | late _ => omega

def Fringe (i j k : ℕ) :=
  (j+61 ≤ i ∧ i < j+76 ∧ (k < 22 → j+70 ≤ i)) ∨
  (22 ≤ k ∧ 93 ≤ j ∧ j ≤ 112 ∧ j+76 ≤ i ∧ i ≤ 188 ∧
     50*i ≤ 8400+9*(j+1))

theorem clearance_fringe {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hj : 66 ≤ j) (hk : k < 27) (hlv : levy i ≤ k)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    ¬ TestOne i j k ↔ Fringe i j k := by
  obtain ⟨⟨hj',hl,hg,hL⟩,hu⟩ := clearance_position hp hr hj hk hlv hn
  rw [←first_exact]
  unfold firstOK Fringe
  unfold spanGap at hg hL
  split_ifs <;> omega

theorem clearance_cell (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.27) :
    ∃ s i j k : ℕ, k < 27 ∧ Bound i j k ∧ i < j+225 ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      (¬ TestOne i j k ↔ Fringe i j k) ∧
      ∃ m L β ξ c y v : ℝ, RowCode s m L β ξ c ∧
        Necessary p false s i j k m L β ξ c y v := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ ((Wits.Gaussian.V14.E5.located ht hk hp).1.vertex a hi.center)
    hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  have hk' : k < 27 := by
    have hx := hh.vCell.1
    unfold floorV at hx
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hx,hv])
  have hlv := levy_required ht hi.risk hq hc hh
  obtain ⟨hb',hu'⟩ := clearance_position hp hr hj' hk' hlv hn
  exact ⟨s,i,j,k,hk',hb',hu',hh,clearance_fringe hp hr hj' hk' hlv hn,_,_,_,_,_,_,_,hr,hn⟩

theorem clearance (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.27) :
    2.325 ≤ q ∧ 12.459 < a+q ∧ u-(a+q) ∈ Ico (1.525:ℝ) 5.625 ∧
      4.065 ≤ u-leftSignal T (a+q) ∧
      (R (p.fit T) u < 0.22 → 1.75 ≤ u-(a+q) ∧ 4.29 ≤ u-leftSignal T (a+q)) := by
  obtain ⟨_,i,j,k,_,⟨hj,hl,hg,hL⟩,hv',hh,_⟩ := clearance_cell ht hp hk hi ha ho hq hu hc hv
  have h₁ := (ho.slab q ⟨by linarith only [hq],le_rfl⟩).2.2.2.1
  rw [sideValue,if_pos rfl] at h₁
  have hy := hh.qCell.1
  have hx := hh.dCell
  unfold floorD node at hx
  unfold node at hy
  have hr' : (j:ℝ)+61 ≤ i := by exact_mod_cast hl
  have hj' : (93:ℝ) ≤ j := by exact_mod_cast hj
  have he : (813:ℝ)+j ≤ 5*i := by
    exact_mod_cast (show 813+j ≤ 5*i by unfold spanGap at hg;omega)
  have hi' : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
  refine ⟨by linarith only [hj',hy],by linarith only [hj',hy,hi.first],
    ⟨by linarith only [hr',hx.1],by linarith only [hi',hx.2]⟩,by linarith only [he,h₁,hx.1,hy],?_⟩
  intro hv₂
  have hk' : k < 22 := by
    have hw := hh.vCell.1
    unfold floorV at hw
    exact_mod_cast (show (k:ℝ) < 22 by linarith only [hw,hv₂])
  obtain ⟨hd,hw⟩ := hL hk'
  have hd' : (j:ℝ)+70 ≤ i := by exact_mod_cast hd
  have hw' : (858:ℝ)+j ≤ 5*i := by
    exact_mod_cast (show 858+j ≤ 5*i by unfold spanGap at hw;omega)
  exact ⟨by linarith only [hd',hx.1],by linarith only [hw',h₁,hx.1,hy]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasCorner -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b w lo hi : ℕ} {m L β ξ e y v : ℝ}

structure Mark where
  l : ℕ
  z : ℕ
  f : ℕ

def Valid (b w i : ℕ) (t : Mark) : Prop :=
  w < origin 0 ∧ 0 < t.z ∧
    Certified (25*(origin 0-w)) (25*(origin 0+t.l)) t.z ∧
    t.f ≤ score t.z (i+b)

def Meets (i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ Entry30.ask i j ≤ narrowSpan i j ^ 2 * t.f / (40000*unit)

def Tested (b w i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Valid b w i t) ∧
  ∀ u : Fin 20, let j := 93 + u.val
                j+76 ≤ i → 50*i ≤ 8400+9*(j+1) →
                ∃ t ∈ xs, Meets i j t

instance (b w i : ℕ) (t : Mark) : Decidable (Valid b w i t) := by unfold Valid;infer_instance
instance (i j : ℕ) (t : Mark) : Decidable (Meets i j t) := by unfold Meets;infer_instance
instance (b w i : ℕ) (xs : List Mark) : Decidable (Tested b w i xs) := by
  unfold Tested
  infer_instance

def Rows (b w lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested b w i xs

theorem add_rows {x : ℕ} (hl : Rows b w lo x) (hr : Rows b w (x+1) hi) :
    Rows b w lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested b w (lo+u.val) (f (lo+u.val))) :
    Rows b w lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩


theorem corner {next : Bool} (hp : p.σ=5)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hj : 93 ≤ j) (hu : j ≤ 112) (hi : j+76 ≤ i) (hl : i ≤ 188)
    (hg : 50*i ≤ 8400+9*(j+1)) (hk : k < 27) (ht : Rows b w 169 188)
    (hn : Necessary p next s i j k m L β ξ e y v) : False := by
  obtain ⟨xs,hr,ht'⟩ := ht i (by omega) hl
  have ht'' := ht' ⟨j-93,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hj',hq⟩ := ht'' hi hg
  obtain ⟨hw,hz,hmass,he⟩ := hr t htm
  have hM := (mass hp hw hm hmass).trans (north hp (Nat.zero_le s) hj' hm')
  exact reject hb hM hz (by omega) ((Entry30.upper_index hk hn).trans_le
    (hq.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ he)))) hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
end
end

/- V14NewAtlasChart -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Chart
open GateCount
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b w lo hi : ℕ} {m L β ξ e y v : ℝ}

open Dense
variable {h z K : ℕ}
def precise (z i b h : ℕ) := (spanGap i h)^2 * Dense.score z (i+b) / (400*unit)

theorem precise_le (hj : j ≤ h) (hi : 101 ≤ i) (hr : j ≤ 229) :
    floorV (precise z i b h) ≤ (gapFloor i j)^2 * val (Dense.score z (i+b)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap i h)^2 * Dense.score z (i+b)) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have h₀ : (spanGap i h:ℝ)/200 ≤ (spanGap i j:ℝ)/200 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold spanGap;omega)) (by norm_num)
  have hn := pow_le_pow_left₀ (by positivity) (h₀.trans (span_lower hi hr)) 2
  unfold floorV precise val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn
    (Nat.cast_nonneg (α:=ℝ) (Dense.score z (i+b)))]

theorem fine (hw : β=(b:ℝ)/40) (hm : Dense.trial z ≤ floorProb p s j m) (hz : 0 < z)
    (hj : j ≤ h) (he : K ≤ precise z i b h) (hk : k < K)
    (hn : Pressure p s i j k m β) : False := by
  have hi := hn.start
  have hg := (precise_le (z:=z) (b:=b) hj hi hn.stop).trans
    (mul_le_mul_of_nonneg_left (Dense.price hi hw hz) (sq_nonneg _))
  have hx := hn.bound _ _ hm (Dense.positive hz) (Dense.usable hi hw)
  have hs : (k:ℝ)+1 ≤ precise z i b h := by exact_mod_cast (show k+1 ≤ precise z i b h by omega)
  unfold floorV at hg hx
  linarith only [hg,hx,hs]

def ask (i j : ℕ) :=
  if 130 ≤ j ∧ j+74 ≤ i ∧ 880 ≤ spanGap i j then 20 else
  if 128 ≤ j ∧ j+72 ≤ i ∧ 880 ≤ spanGap i j then 21 else
  if 125 ≤ j ∧ j+70 ≤ i ∧ 860 ≤ spanGap i j then 22 else
  if 123 ≤ j ∧ j+68 ≤ i ∧ 860 ≤ spanGap i j then 23 else
  if 120 ≤ j ∧ j+66 ≤ i ∧ 840 ≤ spanGap i j then 24 else
  if 118 ≤ j ∧ j+63 ≤ i ∧ 840 ≤ spanGap i j then 25 else
  if 116 ≤ j ∧ j+61 ≤ i ∧ 820 ≤ spanGap i j then 26 else
  27

theorem paid (hg : priceGate i j k) (hk : k < ask i j) :
    4*j^2 < 2000*ask i j+5*(i-j+(j-i)+1)^2 := by
  have hh : 4*(j:ℤ)^2 < 2000*((k:ℤ)+1)+
      5*(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j+1)^2 else ((i:ℤ)-j)^2) := hg.2.2
  have ha : (k:ℤ)+1 ≤ ask i j := by omega
  have hu : 4*(j:ℤ)^2 < 2000*(ask i j:ℤ)+5*((↑(i-j+(j-i)+1):ℤ))^2 := by
    split_ifs at hh with h
    · rw [show (↑(i-j+(j-i)+1):ℤ) = (i:ℤ)-j+1 by omega]
      linarith only [hh,ha]
    have hw := pow_le_pow_left₀ (by omega : 0 ≤ (j:ℤ)-i)
      (by omega : (j:ℤ)-i ≤ (↑(i-j+(j-i)+1):ℤ)) 2
    linarith only [hh,ha,hw]
  exact_mod_cast hu

def Meets (i j : ℕ) (t : Mark) : Prop :=
  t.l ≤ j ∧ ask i j ≤ spanGap i j ^ 2 * t.f / (400*unit)

def Tested (b w i : ℕ) (xs : List Mark) : Prop :=
  (∀ t ∈ xs, Dense.Valid b w i t) ∧
  ∀ u : Fin 51, let j := 93 + u.val
                j+61 ≤ i → i < j+76 → 812 ≤ spanGap i j →
                (ask i j ≤ 22 → j+70 ≤ i ∧ 857 ≤ spanGap i j) →
                4*j^2 < 2000*ask i j+5*(i-j+(j-i)+1)^2 →
                ∃ t ∈ xs, Meets i j t

instance (i j : ℕ) (t : Mark) : Decidable (Meets i j t) := by unfold Meets;infer_instance
instance (b w i : ℕ) (xs : List Mark) : Decidable (Tested b w i xs) := by
  unfold Tested
  infer_instance

def Rows (b w lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → ∃ xs, Tested b w i xs

theorem add_rows {x : ℕ} (hl : Rows b w lo x) (hr : Rows b w (x+1) hi) :
    Rows b w lo hi := by
  intro i hil hir
  rcases le_or_gt i x with h|h
  · exact hl i hil h
  exact hr i h hir

theorem table_rows (f : ℕ → List Mark)
    (ht : ∀ u : Fin (hi+1-lo), Tested b w (lo+u.val) (f (lo+u.val))) :
    Rows b w lo hi := by
  intro i hil hir
  have hx := ht ⟨i-lo,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hil] at hx
  exact ⟨_,hx⟩



theorem minimum {next : Bool} (hp : p.σ=5)
    (hm : (w:ℝ)/40 ≤ m) (hm' : 0 < m) (hb : β=(b:ℝ)/40)
    (hj : 93 ≤ j) (hu : j ≤ 143) (hi : j+61 ≤ i) (hl : i < j+76)
    (hg : 812 ≤ spanGap i j) (hs : k < 22 → j+70 ≤ i ∧ 857 ≤ spanGap i j)
    (ht : Rows b w 154 218)
    (hn : Necessary p next s i j k m L β ξ e y v) : ask i j ≤ k := by
  by_contra! hx
  obtain ⟨xs,hr,ht'⟩ := ht i (by omega) (by omega)
  have ht'' := ht' ⟨j-93,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hj] at ht''
  obtain ⟨t,htm,hj',hq⟩ := ht'' hi hl hg (fun h => hs (by omega)) (paid hn.gate hx)
  obtain ⟨hw,hz,hmass,he⟩ := hr t htm
  have hM := (Dense.mass hp hw hm hmass).trans (north hp (Nat.zero_le s) hj' hm')
  exact fine hb hM hz le_rfl (hq.trans
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ he))) hx (fromCell hn)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Chart
end
end

/- V14NewAtlasChartGrid -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Chart
open Dense
set_option maxHeartbeats 900000000
set_option maxRecDepth 48000
set_option Elab.async false

private def p94_338_row5_154seq (i : ℕ) : List Mark :=
  (if i < 169 then (if i < 161 then (if i < 157 then (if i < 155 then [] else (if i < 156 then [] else [])) else (if i < 159 then (if i < 158 then [] else []) else (if i < 160 then [] else []))) else (if i < 165 then (if i < 163 then (if i < 162 then [] else []) else (if i < 164 then [] else [])) else (if i < 167 then (if i < 166 then [] else []) else (if i < 168 then [] else [])))) else (if i < 177 then (if i < 173 then (if i < 171 then (if i < 170 then [] else []) else (if i < 172 then [] else [])) else (if i < 175 then (if i < 174 then [] else []) else (if i < 176 then [] else []))) else (if i < 181 then (if i < 179 then (if i < 178 then [] else []) else (if i < 180 then [] else [])) else (if i < 183 then (if i < 182 then [] else []) else (if i < 184 then [] else [])))))
private theorem p94_338_row5_154 : Rows 5 76 154 184 :=
  table_rows p94_338_row5_154seq (by decide +kernel)

private def p94_338_row5_185seq (i : ℕ) : List Mark :=
  (if i < 192 then (if i < 188 then (if i < 186 then [⟨110,8768,17677901804854⟩] else (if i < 187 then [⟨111,8910,17252796313628⟩] else [⟨112,9053,16826803087634⟩])) else (if i < 190 then (if i < 189 then [⟨113,9199,16414283134254⟩] else [⟨114,9347,16003075581743⟩,⟨125,11144,17604593801177⟩]) else (if i < 191 then [⟨115,9498,15603911530725⟩] else [⟨116,9651,15206983358962⟩,⟨128,11692,16861550281636⟩]))) else (if i < 196 then (if i < 194 then (if i < 193 then [⟨117,9806,14820728724095⟩,⟨122,10622,15477549428095⟩] else [⟨118,9964,14438323352876⟩,⟨125,11144,15336626827773⟩]) else (if i < 195 then [⟨119,10124,14065537883397⟩,⟨129,11881,15323613874912⟩] else [⟨120,10288,13697883732814⟩,⟨130,12073,14919337749129⟩])) else (if i < 198 then (if i < 197 then [⟨121,10453,13338783447097⟩,⟨131,12268,14525631143068⟩,⟨134,12873,14895691269382⟩] else [⟨122,10622,12985186097521⟩,⟨125,11144,13323681368013⟩,⟨132,12467,14137814718930⟩]) else (if i < 199 then [⟨123,10793,12640009128402⟩,⟨130,12073,13416329326925⟩,⟨133,12668,13759070106544⟩] else [⟨124,10967,12299975395650⟩,⟨130,12073,12944092771389⟩]))))
private theorem p94_338_row5_185 : Rows 5 76 185 199 :=
  table_rows p94_338_row5_185seq (by decide +kernel)

private def p94_338_row5_200seq (i : ℕ) : List Mark :=
  (if i < 209 then (if i < 204 then (if i < 202 then (if i < 201 then [⟨125,11144,11968733345037⟩,⟨131,12268,12593886293313⟩,⟨133,12668,12807385190725⟩] else [⟨126,11324,11642843720545⟩,⟨132,12467,12249850266192⟩]) else (if i < 203 then [⟨127,11507,11324987550652⟩,⟨130,12073,11616535533060⟩] else [⟨128,11692,11012143864625⟩,⟨132,12467,11391228992811⟩])) else (if i < 206 then (if i < 205 then [⟨129,11881,10707627890199⟩] else [⟨130,12073,10408716302266⟩]) else (if i < 207 then [⟨131,12268,10116998138943⟩] else (if i < 208 then [] else [])))) else (if i < 214 then (if i < 211 then (if i < 210 then [] else []) else (if i < 212 then [] else (if i < 213 then [] else []))) else (if i < 216 then (if i < 215 then [] else []) else (if i < 217 then [] else (if i < 218 then [] else [])))))
private theorem p94_338_row5_200 : Rows 5 76 200 218 :=
  table_rows p94_338_row5_200seq (by decide +kernel)

theorem line5 : Rows 5 76 154 218 :=
  add_rows p94_338_row5_154 (add_rows p94_338_row5_185 p94_338_row5_200)

private def p94_338_row7_154seq (i : ℕ) : List Mark :=
  (if i < 169 then (if i < 161 then (if i < 157 then (if i < 155 then [] else (if i < 156 then [] else [])) else (if i < 159 then (if i < 158 then [] else []) else (if i < 160 then [] else []))) else (if i < 165 then (if i < 163 then (if i < 162 then [] else []) else (if i < 164 then [] else [])) else (if i < 167 then (if i < 166 then [] else []) else (if i < 168 then [] else [])))) else (if i < 177 then (if i < 173 then (if i < 171 then (if i < 170 then [] else []) else (if i < 172 then [] else [])) else (if i < 175 then (if i < 174 then [] else []) else (if i < 176 then [] else []))) else (if i < 181 then (if i < 179 then (if i < 178 then [] else []) else (if i < 180 then [] else [])) else (if i < 183 then (if i < 182 then [] else []) else (if i < 184 then [] else [])))))
private theorem p94_338_row7_154 : Rows 7 108 154 184 :=
  table_rows p94_338_row7_154seq (by decide +kernel)

private def p94_338_row7_185seq (i : ℕ) : List Mark :=
  (if i < 192 then (if i < 188 then (if i < 186 then [⟨110,12394,19928311692032⟩] else (if i < 187 then [⟨111,12588,19424862671423⟩] else [⟨112,12784,18924247573051⟩])) else (if i < 190 then (if i < 189 then [⟨113,12984,18438297521142⟩] else [⟨114,13188,17957559958928⟩]) else (if i < 191 then [⟨115,13394,17489285067800⟩] else [⟨116,13604,17026886763126⟩]))) else (if i < 196 then (if i < 194 then (if i < 193 then [⟨117,13817,16576536025288⟩] else [⟨118,14033,16131957705243⟩]) else (if i < 195 then [⟨119,14254,15700073313180⟩] else [⟨120,14477,15273779409434⟩])) else (if i < 198 then (if i < 197 then [⟨121,14705,14859163332149⟩] else [⟨122,14936,14451002062190⟩]) else (if i < 199 then [⟨123,15171,14053515603277⟩] else [⟨124,15409,13662712843650⟩]))))
private theorem p94_338_row7_185 : Rows 7 108 185 199 :=
  table_rows p94_338_row7_185seq (by decide +kernel)

private def p94_338_row7_200seq (i : ℕ) : List Mark :=
  (if i < 209 then (if i < 204 then (if i < 202 then (if i < 201 then [⟨125,15652,13282243730097⟩] else [⟨126,15898,12908585634354⟩]) else (if i < 203 then [⟨127,16149,12544844221549⟩] else [⟨128,16404,12188342324676⟩])) else (if i < 206 then (if i < 205 then [⟨129,16662,11840311919301⟩] else [⟨130,16926,11500223733740⟩]) else (if i < 207 then [⟨131,17193,11168311225720⟩] else (if i < 208 then [] else [])))) else (if i < 214 then (if i < 211 then (if i < 210 then [] else []) else (if i < 212 then [] else (if i < 213 then [] else []))) else (if i < 216 then (if i < 215 then [] else []) else (if i < 217 then [] else (if i < 218 then [] else [])))))
private theorem p94_338_row7_200 : Rows 7 108 200 218 :=
  table_rows p94_338_row7_200seq (by decide +kernel)

theorem line7 : Rows 7 108 154 218 :=
  add_rows p94_338_row7_154 (add_rows p94_338_row7_185 p94_338_row7_200)

private def p94_338_row10_154seq (i : ℕ) : List Mark :=
  (if i < 169 then (if i < 161 then (if i < 157 then (if i < 155 then [] else (if i < 156 then [] else [])) else (if i < 159 then (if i < 158 then [] else []) else (if i < 160 then [] else []))) else (if i < 165 then (if i < 163 then (if i < 162 then [] else []) else (if i < 164 then [] else [])) else (if i < 167 then (if i < 166 then [] else []) else (if i < 168 then [] else [])))) else (if i < 177 then (if i < 173 then (if i < 171 then (if i < 170 then [] else []) else (if i < 172 then [] else [])) else (if i < 175 then (if i < 174 then [] else []) else (if i < 176 then [] else []))) else (if i < 181 then (if i < 179 then (if i < 178 then [] else []) else (if i < 180 then [] else [])) else (if i < 183 then (if i < 182 then [] else []) else (if i < 184 then [] else [])))))
private theorem p94_338_row10_154 : Rows 10 146 154 184 :=
  table_rows p94_338_row10_154seq (by decide +kernel)

private def p94_338_row10_185seq (i : ℕ) : List Mark :=
  (if i < 192 then (if i < 188 then (if i < 186 then [⟨110,17945,21714483766441⟩] else (if i < 187 then [⟨111,18219,21137103957578⟩] else [⟨112,18497,20575383054081⟩])) else (if i < 190 then (if i < 189 then [⟨113,18780,20021659513641⟩] else [⟨114,19067,19482392764791⟩]) else (if i < 191 then [⟨115,19359,18951562879110⟩] else [⟨116,19656,18434951272442⟩]))) else (if i < 196 then (if i < 194 then (if i < 193 then [⟨117,19957,17926615527665⟩] else [⟨118,20264,17431923911551⟩]) else (if i < 195 then [⟨119,20575,16945738184997⟩] else [⟨120,20891,16472166107338⟩])) else (if i < 198 then (if i < 197 then [⟨121,21213,16007992625970⟩] else [⟨122,21540,15555557203249⟩]) else (if i < 199 then [⟨123,21872,15112162987396⟩] else [⟨124,22209,14680026433111⟩]))))
private theorem p94_338_row10_185 : Rows 10 146 185 199 :=
  table_rows p94_338_row10_185seq (by decide +kernel)

private def p94_338_row10_200seq (i : ℕ) : List Mark :=
  (if i < 209 then (if i < 204 then (if i < 202 then (if i < 201 then [⟨125,22553,14257518224272⟩] else [⟨126,22901,13845235132042⟩]) else (if i < 203 then [⟨127,23256,13442430158040⟩] else [⟨128,23616,13049723563448⟩])) else (if i < 206 then (if i < 205 then [⟨129,23982,12666035772586⟩] else [⟨130,24354,12292098788022⟩]) else (if i < 207 then [⟨131,24733,11927210612718⟩] else (if i < 208 then [] else [])))) else (if i < 214 then (if i < 211 then (if i < 210 then [] else []) else (if i < 212 then [] else (if i < 213 then [] else []))) else (if i < 216 then (if i < 215 then [] else []) else (if i < 217 then [] else (if i < 218 then [] else [])))))
private theorem p94_338_row10_200 : Rows 10 146 200 218 :=
  table_rows p94_338_row10_200seq (by decide +kernel)

theorem line10 : Rows 10 146 154 218 :=
  add_rows p94_338_row10_154 (add_rows p94_338_row10_185 p94_338_row10_200)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Chart
end

/- V14NewAtlasCornerGrid -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
set_option maxHeartbeats 900000000
set_option maxRecDepth 48000
set_option Elab.async false

private def p94_339_data5 (i : ℕ) : List Mark :=
  (if i < 179 then (if i < 174 then (if i < 171 then (if i < 170 then [⟨93,6680,25109012992975⟩] else [⟨93,6680,24375669692316⟩]) else (if i < 172 then [⟨93,6680,23635503941692⟩] else (if i < 173 then [⟨93,6680,22933895666507⟩] else [⟨93,6680,22228750571368⟩]))) else (if i < 176 then (if i < 175 then [⟨93,6680,21557976223683⟩] else [⟨93,6680,20886456209922⟩]) else (if i < 177 then [⟨93,6680,20246876458020⟩] else (if i < 178 then [⟨93,6680,19608829904139⟩] else [⟨93,6680,18999340406574⟩])))) else (if i < 184 then (if i < 181 then (if i < 180 then [⟨93,6680,18393282858094⟩] else [⟨93,6680,17813898709531⟩]) else (if i < 182 then [⟨93,6680,17239469737186⟩] else (if i < 183 then [⟨93,6680,16688938578660⟩] else [⟨93,6680,16144580238743⟩,⟨107,8358,18389362823596⟩]))) else (if i < 186 then (if i < 185 then [⟨93,6680,15622692142477⟩,⟨98,7237,16379831250587⟩] else [⟨94,6788,15252942909652⟩,⟨97,7122,15692048203052⟩,⟨105,8095,16898466947056⟩]) else (if i < 187 then [⟨99,7354,15465465918358⟩,⟨104,7967,16196864966102⟩] else (if i < 188 then [⟨105,8095,15800499154956⟩] else [⟨111,8910,16125677135077⟩])))))
theorem rows5 : Rows 5 76 169 188 :=
  table_rows p94_339_data5 (by decide +kernel)

private def p94_339_data7 (i : ℕ) : List Mark :=
  (if i < 179 then (if i < 174 then (if i < 171 then (if i < 170 then [⟨93,9531,28982410046884⟩] else [⟨93,9531,28118589089934⟩]) else (if i < 172 then [⟨93,9531,27253600765678⟩] else (if i < 173 then [⟨93,9531,26428476212359⟩] else [⟨93,9531,25605106763218⟩]))) else (if i < 176 then (if i < 175 then [⟨93,9531,24818696340278⟩] else [⟨93,9531,24036459049798⟩]) else (if i < 177 then [⟨93,9531,23287575837283⟩] else (if i < 178 then [⟨93,9531,22544810729549⟩] else [⟨93,9531,21833162538956⟩])))) else (if i < 184 then (if i < 181 then (if i < 180 then [⟨93,9531,21129185774340⟩] else [⟨93,9531,20453361947222⟩]) else (if i < 182 then [⟨93,9531,19786457122305⟩] else (if i < 183 then [⟨93,9531,19145920337900⟩] else [⟨93,9531,18515228612138⟩]))) else (if i < 186 then (if i < 185 then [⟨93,9531,17908482105532⟩] else [⟨94,9679,17459316242209⟩]) else (if i < 187 then [⟨99,10455,17603718515378⟩] else (if i < 188 then [⟨105,11471,17877403117761⟩] else [⟨111,12588,18143603981632⟩])))))
theorem rows7 : Rows 7 108 169 188 :=
  table_rows p94_339_data7 (by decide +kernel)

private def p94_339_data10 (i : ℕ) : List Mark :=
  (if i < 179 then (if i < 174 then (if i < 171 then (if i < 170 then [⟨93,13895,32266304024822⟩] else [⟨93,13895,31262607163096⟩]) else (if i < 172 then [⟨93,13895,30301275732855⟩] else (if i < 173 then [⟨93,13895,29347641523870⟩] else [⟨93,13895,28432595424638⟩]))) else (if i < 176 then (if i < 175 then [⟨93,13895,27527225442138⟩] else [⟨93,13895,26657823424152⟩]) else (if i < 177 then [⟨93,13895,25799615358408⟩] else (if i < 178 then [⟨93,13895,24974282835262⟩] else [⟨93,13895,24161366244315⟩])))) else (if i < 184 then (if i < 181 then (if i < 180 then [⟨93,13895,23379181698867⟩] else [⟨93,13895,22610291147484⟩]) else (if i < 182 then [⟨93,13895,21869566628174⟩] else (if i < 183 then [⟨93,13895,21142766441259⟩] else [⟨93,13895,20442417951345⟩]))) else (if i < 186 then (if i < 185 then [⟨93,13895,19756352872023⟩] else [⟨94,14104,19241194670148⟩]) else (if i < 187 then [⟨99,15202,19311764721379⟩] else (if i < 188 then [⟨105,16639,19524618529766⟩] else [⟨111,18219,19725287647729⟩])))))
theorem rows10 : Rows 10 146 169 188 :=
  table_rows p94_339_data10 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Dense
end

/- V14NewRapidHighNext87 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_340_line87_194 : Range (Check 87 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_340_line87_200 : Range (Check 87 5450) 200 204 := fromFin (by decide +kernel)
private theorem p94_340_pass87 : Beyond 87 := beyond (b:=204) (by decide) (appendRange p94_340_line87_194 p94_340_line87_200)

private theorem p94_340_line88_194 : Range (Check 88 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_340_line88_200 : Range (Check 88 5450) 200 204 := fromFin (by decide +kernel)
private theorem p94_340_pass88 : Beyond 88 := beyond (b:=204) (by decide) (appendRange p94_340_line88_194 p94_340_line88_200)

private theorem p94_340_line89_194 : Range (Check 89 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_340_line89_200 : Range (Check 89 5450) 200 205 := fromFin (by decide +kernel)
private theorem p94_340_pass89 : Beyond 89 := beyond (b:=205) (by decide) (appendRange p94_340_line89_194 p94_340_line89_200)

private theorem p94_340_line90_194 : Range (Check 90 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_340_line90_200 : Range (Check 90 5450) 200 205 := fromFin (by decide +kernel)
private theorem p94_340_pass90 : Beyond 90 := beyond (b:=205) (by decide) (appendRange p94_340_line90_194 p94_340_line90_200)

private theorem p94_340_line91_194 : Range (Check 91 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_340_line91_200 : Range (Check 91 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_340_pass91 : Beyond 91 := beyond (b:=206) (by decide) (appendRange p94_340_line91_194 p94_340_line91_200)

private theorem p94_340_line92_194 : Range (Check 92 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_340_line92_200 : Range (Check 92 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_340_pass92 : Beyond 92 := beyond (b:=206) (by decide) (appendRange p94_340_line92_194 p94_340_line92_200)

theorem adjacent : Range Beyond 87 93 := by
  intro s hs hu
  by_cases h87 : s=87
  · subst s; exact p94_340_pass87
  by_cases h88 : s=88
  · subst s; exact p94_340_pass88
  by_cases h89 : s=89
  · subst s; exact p94_340_pass89
  by_cases h90 : s=90
  · subst s; exact p94_340_pass90
  by_cases h91 : s=91
  · subst s; exact p94_340_pass91
  have h : s=92 := by omega
  subst s; exact p94_340_pass92

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

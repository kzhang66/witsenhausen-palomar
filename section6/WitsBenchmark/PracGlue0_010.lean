/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_000_F_M
public import WitsBenchmark.PracSlice0_014_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_010 :
    Segment basis0 8320 entry0_010 12480 cut0_0195
      3741501651496911782400677
      179334301634243207757737295957283951766756006261161649524422226845959393426061552848061234351670210388544011195363656766494876173252453025801278953063119029901436183
      179334295447087081669528627368587061363338707866032040388489059650943446288826527003048329892732649177617020496899329233870803844868330515955654749838713025353938322 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0130) (Segment.single tile0_0131)) (Segment.append (Segment.single tile0_0132) (Segment.single tile0_0133))) (Segment.append (Segment.append (Segment.single tile0_0134) (Segment.single tile0_0135)) (Segment.append (Segment.single tile0_0136) (Segment.single tile0_0137)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0138) (Segment.single tile0_0139)) (Segment.append (Segment.single tile0_0140) (Segment.single tile0_0141))) (Segment.append (Segment.append (Segment.single tile0_0142) (Segment.single tile0_0143)) (Segment.append (Segment.single tile0_0144) (Segment.single tile0_0145))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0146) (Segment.single tile0_0147)) (Segment.append (Segment.single tile0_0148) (Segment.single tile0_0149))) (Segment.append (Segment.append (Segment.single tile0_0150) (Segment.single tile0_0151)) (Segment.append (Segment.single tile0_0152) (Segment.single tile0_0153)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0154) (Segment.single tile0_0155)) (Segment.append (Segment.single tile0_0156) (Segment.single tile0_0157))) (Segment.append (Segment.append (Segment.single tile0_0158) (Segment.single tile0_0159)) (Segment.append (Segment.single tile0_0160) (Segment.single tile0_0161)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0162) (Segment.single tile0_0163)) (Segment.append (Segment.single tile0_0164) (Segment.single tile0_0165))) (Segment.append (Segment.append (Segment.single tile0_0166) (Segment.single tile0_0167)) (Segment.append (Segment.single tile0_0168) (Segment.single tile0_0169)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0170) (Segment.single tile0_0171)) (Segment.append (Segment.single tile0_0172) (Segment.single tile0_0173))) (Segment.append (Segment.append (Segment.single tile0_0174) (Segment.single tile0_0175)) (Segment.append (Segment.single tile0_0176) (Segment.single tile0_0177))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0178) (Segment.single tile0_0179)) (Segment.append (Segment.single tile0_0180) (Segment.single tile0_0181))) (Segment.append (Segment.append (Segment.single tile0_0182) (Segment.single tile0_0183)) (Segment.append (Segment.single tile0_0184) (Segment.single tile0_0185)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0186) (Segment.single tile0_0187)) (Segment.append (Segment.single tile0_0188) (Segment.single tile0_0189))) (Segment.append (Segment.append (Segment.single tile0_0190) (Segment.single tile0_0191)) (Segment.append (Segment.single tile0_0192) (Segment.append (Segment.single tile0_0193) (Segment.single tile0_0194))))))))

end Wits.Gaussian.Reference.Rule.Block

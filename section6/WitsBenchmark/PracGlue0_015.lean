/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_014_F_M
public import WitsBenchmark.PracSlice0_018_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_015 :
    Segment basis0 12480 entry0_015 16640 cut0_0260
      87975675712307145899572855613837010
      4216701768388460676973010118283327963369150449547207284324031478694361854144491740651301633175042656225046835816058171965155176180997428814772808902356038389243371003916781976
      4216701635559980323990039891596069468913135898480811612850242465927809488354630080711688361710539250269282432265104751068670907793518010581432987497924281261874092586070674712 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0195) (Segment.single tile0_0196)) (Segment.append (Segment.single tile0_0197) (Segment.single tile0_0198))) (Segment.append (Segment.append (Segment.single tile0_0199) (Segment.single tile0_0200)) (Segment.append (Segment.single tile0_0201) (Segment.single tile0_0202)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0203) (Segment.single tile0_0204)) (Segment.append (Segment.single tile0_0205) (Segment.single tile0_0206))) (Segment.append (Segment.append (Segment.single tile0_0207) (Segment.single tile0_0208)) (Segment.append (Segment.single tile0_0209) (Segment.single tile0_0210))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0211) (Segment.single tile0_0212)) (Segment.append (Segment.single tile0_0213) (Segment.single tile0_0214))) (Segment.append (Segment.append (Segment.single tile0_0215) (Segment.single tile0_0216)) (Segment.append (Segment.single tile0_0217) (Segment.single tile0_0218)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0219) (Segment.single tile0_0220)) (Segment.append (Segment.single tile0_0221) (Segment.single tile0_0222))) (Segment.append (Segment.append (Segment.single tile0_0223) (Segment.single tile0_0224)) (Segment.append (Segment.single tile0_0225) (Segment.single tile0_0226)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0227) (Segment.single tile0_0228)) (Segment.append (Segment.single tile0_0229) (Segment.single tile0_0230))) (Segment.append (Segment.append (Segment.single tile0_0231) (Segment.single tile0_0232)) (Segment.append (Segment.single tile0_0233) (Segment.single tile0_0234)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0235) (Segment.single tile0_0236)) (Segment.append (Segment.single tile0_0237) (Segment.single tile0_0238))) (Segment.append (Segment.append (Segment.single tile0_0239) (Segment.single tile0_0240)) (Segment.append (Segment.single tile0_0241) (Segment.single tile0_0242))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0243) (Segment.single tile0_0244)) (Segment.append (Segment.single tile0_0245) (Segment.single tile0_0246))) (Segment.append (Segment.append (Segment.single tile0_0247) (Segment.single tile0_0248)) (Segment.append (Segment.single tile0_0249) (Segment.single tile0_0250)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0251) (Segment.single tile0_0252)) (Segment.append (Segment.single tile0_0253) (Segment.single tile0_0254))) (Segment.append (Segment.append (Segment.single tile0_0255) (Segment.single tile0_0256)) (Segment.append (Segment.single tile0_0257) (Segment.append (Segment.single tile0_0258) (Segment.single tile0_0259))))))))

end Wits.Gaussian.Reference.Rule.Block

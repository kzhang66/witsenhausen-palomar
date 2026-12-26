/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_055_F
public import WitsBenchmark.PracSlice1_056_F
public import WitsBenchmark.PracSlice1_057_F
public import WitsBenchmark.PracSlice1_058_F
public import WitsBenchmark.PracSlice1_059_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_055 :
    Segment basis1 45760 entry1_055 49920 cut1_0780
      4155943674245033835561462468219352661758101911007487621740403
      62290341006763208990063014414809844982925512940226238833331674616561504595832483531321481894808416775016224695096936351465028175884658363209757161674038218377558705560048854516696252342067943624096118
      62290317223036926771660947257842585518011101538579600930231033504122235087587236457388608353780587184505957722196473949564896519446550587192860919263866133267701177754425039873010030163304955689056530 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0715) (Segment.single tile1_0716)) (Segment.append (Segment.single tile1_0717) (Segment.single tile1_0718))) (Segment.append (Segment.append (Segment.single tile1_0719) (Segment.single tile1_0720)) (Segment.append (Segment.single tile1_0721) (Segment.single tile1_0722)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0723) (Segment.single tile1_0724)) (Segment.append (Segment.single tile1_0725) (Segment.single tile1_0726))) (Segment.append (Segment.append (Segment.single tile1_0727) (Segment.single tile1_0728)) (Segment.append (Segment.single tile1_0729) (Segment.single tile1_0730))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0731) (Segment.single tile1_0732)) (Segment.append (Segment.single tile1_0733) (Segment.single tile1_0734))) (Segment.append (Segment.append (Segment.single tile1_0735) (Segment.single tile1_0736)) (Segment.append (Segment.single tile1_0737) (Segment.single tile1_0738)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0739) (Segment.single tile1_0740)) (Segment.append (Segment.single tile1_0741) (Segment.single tile1_0742))) (Segment.append (Segment.append (Segment.single tile1_0743) (Segment.single tile1_0744)) (Segment.append (Segment.single tile1_0745) (Segment.single tile1_0746)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0747) (Segment.single tile1_0748)) (Segment.append (Segment.single tile1_0749) (Segment.single tile1_0750))) (Segment.append (Segment.append (Segment.single tile1_0751) (Segment.single tile1_0752)) (Segment.append (Segment.single tile1_0753) (Segment.single tile1_0754)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0755) (Segment.single tile1_0756)) (Segment.append (Segment.single tile1_0757) (Segment.single tile1_0758))) (Segment.append (Segment.append (Segment.single tile1_0759) (Segment.single tile1_0760)) (Segment.append (Segment.single tile1_0761) (Segment.single tile1_0762))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0763) (Segment.single tile1_0764)) (Segment.append (Segment.single tile1_0765) (Segment.single tile1_0766))) (Segment.append (Segment.append (Segment.single tile1_0767) (Segment.single tile1_0768)) (Segment.append (Segment.single tile1_0769) (Segment.single tile1_0770)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0771) (Segment.single tile1_0772)) (Segment.append (Segment.single tile1_0773) (Segment.single tile1_0774))) (Segment.append (Segment.append (Segment.single tile1_0775) (Segment.single tile1_0776)) (Segment.append (Segment.single tile1_0777) (Segment.append (Segment.single tile1_0778) (Segment.single tile1_0779))))))))

end Wits.Gaussian.Reference.Rule.Block

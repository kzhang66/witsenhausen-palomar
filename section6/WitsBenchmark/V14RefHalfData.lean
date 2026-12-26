/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracGlue0_000
public import WitsBenchmark.PracGlue0_005
public import WitsBenchmark.PracGlue0_010
public import WitsBenchmark.PracGlue0_015
public import WitsBenchmark.PracGlue0_020
public import WitsBenchmark.PracGlue0_025
public import WitsBenchmark.PracGlue0_030
public import WitsBenchmark.PracGlue0_035
public import WitsBenchmark.PracGlue0_040
public import WitsBenchmark.PracGlue0_045
public import WitsBenchmark.PracGlue0_050
public import WitsBenchmark.PracGlue0_055
public import WitsBenchmark.PracGlue0_060
public import WitsBenchmark.PracGlue0_065
public import WitsBenchmark.PracGlue0_070
public import WitsBenchmark.PracGlue0_075
public import WitsBenchmark.PracGlue0_080
public import WitsBenchmark.PracGlue0_085
public import WitsBenchmark.PracGlue0_090
public import WitsBenchmark.PracGlue0_095
public import WitsBenchmark.PracGlue0_100

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block.Half
set_option maxRecDepth 60000
set_option maxHeartbeats 350000000
set_option Elab.async false

def halfD : Nat := 56066170149060400054067664739149310120288289823311080186025028781986188
def halfE : Nat := 18341820000146222272555078598190731465179595559587187681576931544345014344950181544312030946707835431578509130422159031867278210691090574564459342781273436458247398251273779940175911678002738087669245752696442
def halfP : Nat := 18320895395846489144789928830292389575830704910154068724819417871062628081670290036713416541264507287345175934632786394614490714225219939326857892728508746486218873347883301278175839272230760666696833161526488
def midD : Nat := 21037837225861437679453283703043361753940725222068703023199036816022
def midE : Nat := 1051051471761526728272551900979018547329003260993350453733883510527686279172534969721011889517233751210778166007689514665602438899845097630761884869927121644489709402771871054480994549260633732254153439
def midP : Nat := 5259459306465359419863320925760840438485181305517175755799759204005

theorem half_segment : Segment basis0 0 (List.replicate 864 0) 87360 cut0_1365 halfD halfE halfP :=
  (Segment.append (Segment.append (Segment.append (Segment.append series0_000 series0_005) (Segment.append series0_010 (Segment.append series0_015 series0_020))) (Segment.append (Segment.append series0_025 series0_030) (Segment.append series0_035 (Segment.append series0_040 series0_045)))) (Segment.append (Segment.append (Segment.append series0_050 series0_055) (Segment.append series0_060 (Segment.append series0_065 series0_070))) (Segment.append (Segment.append series0_075 (Segment.append series0_080 series0_085)) (Segment.append series0_090 (Segment.append series0_095 series0_100)))))

theorem center_check :
    verify 1 87360 basis0 cut0_1365 cut0_1365.reverse = (midD,midE,midP,0) := by
  decide +kernel

def refl (h : Head) : Head :=
  (174721-h.1,2*offset-1-h.2.1,h.2.2.2,h.2.2.1)

theorem exact_table : (basis0.map refl).reverse = basis0 := by decide +kernel

theorem bounded : basis0.all (fun p => decide (p.1 ≤ 174721 ∧ p.2.1 < 2*offset)) = true :=
  by decide +kernel

end Wits.Gaussian.Reference.Rule.Block.Half

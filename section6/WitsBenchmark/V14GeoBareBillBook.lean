/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBareBill1176

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 14000000
set_option maxRecDepth 6500

theorem tollCert0 : certified (billTest denseAt) prices0 42 := certify_block (f:=prices0) (u:=(billTest denseAt)) graded0

theorem tollCert42 : certified (billTest denseAt) prices42 42 := certify_block (f:=prices42) (u:=(billTest denseAt)) graded42

theorem tollCert84 : certified (billTest denseAt) prices84 42 := certify_block (f:=prices84) (u:=(billTest denseAt)) graded84

def tollPart42To84 : Nat → Bill := joined 42 prices42 prices84

theorem tollPart42To84Proof : certified (billTest denseAt) tollPart42To84 84 := certify_join tollCert42 tollCert84

def tollPart0To84 : Nat → Bill := joined 42 prices0 tollPart42To84

theorem tollPart0To84Proof : certified (billTest denseAt) tollPart0To84 126 := certify_join tollCert0 tollPart42To84Proof

theorem tollCert126 : certified (billTest denseAt) prices126 42 := certify_block (f:=prices126) (u:=(billTest denseAt)) graded126

theorem tollCert168 : certified (billTest denseAt) prices168 42 := certify_block (f:=prices168) (u:=(billTest denseAt)) graded168

def tollPart126To168 : Nat → Bill := joined 42 prices126 prices168

theorem tollPart126To168Proof : certified (billTest denseAt) tollPart126To168 84 := certify_join tollCert126 tollCert168

theorem tollCert210 : certified (billTest denseAt) prices210 42 := certify_block (f:=prices210) (u:=(billTest denseAt)) graded210

theorem tollCert252 : certified (billTest denseAt) prices252 42 := certify_block (f:=prices252) (u:=(billTest denseAt)) graded252

def tollPart210To252 : Nat → Bill := joined 42 prices210 prices252

theorem tollPart210To252Proof : certified (billTest denseAt) tollPart210To252 84 := certify_join tollCert210 tollCert252

def tollPart126To252 : Nat → Bill := joined 84 tollPart126To168 tollPart210To252

theorem tollPart126To252Proof : certified (billTest denseAt) tollPart126To252 168 := certify_join tollPart126To168Proof tollPart210To252Proof

def tollPart0To252 : Nat → Bill := joined 126 tollPart0To84 tollPart126To252

theorem tollPart0To252Proof : certified (billTest denseAt) tollPart0To252 294 := certify_join tollPart0To84Proof tollPart126To252Proof

theorem tollCert294 : certified (billTest denseAt) prices294 42 := certify_block (f:=prices294) (u:=(billTest denseAt)) graded294

theorem tollCert336 : certified (billTest denseAt) prices336 42 := certify_block (f:=prices336) (u:=(billTest denseAt)) graded336

theorem tollCert378 : certified (billTest denseAt) prices378 42 := certify_block (f:=prices378) (u:=(billTest denseAt)) graded378

def tollPart336To378 : Nat → Bill := joined 42 prices336 prices378

theorem tollPart336To378Proof : certified (billTest denseAt) tollPart336To378 84 := certify_join tollCert336 tollCert378

def tollPart294To378 : Nat → Bill := joined 42 prices294 tollPart336To378

theorem tollPart294To378Proof : certified (billTest denseAt) tollPart294To378 126 := certify_join tollCert294 tollPart336To378Proof

theorem tollCert420 : certified (billTest denseAt) prices420 42 := certify_block (f:=prices420) (u:=(billTest denseAt)) graded420

theorem tollCert462 : certified (billTest denseAt) prices462 42 := certify_block (f:=prices462) (u:=(billTest denseAt)) graded462

def tollPart420To462 : Nat → Bill := joined 42 prices420 prices462

theorem tollPart420To462Proof : certified (billTest denseAt) tollPart420To462 84 := certify_join tollCert420 tollCert462

theorem tollCert504 : certified (billTest denseAt) prices504 42 := certify_block (f:=prices504) (u:=(billTest denseAt)) graded504

theorem tollCert546 : certified (billTest denseAt) prices546 42 := certify_block (f:=prices546) (u:=(billTest denseAt)) graded546

def tollPart504To546 : Nat → Bill := joined 42 prices504 prices546

theorem tollPart504To546Proof : certified (billTest denseAt) tollPart504To546 84 := certify_join tollCert504 tollCert546

def tollPart420To546 : Nat → Bill := joined 84 tollPart420To462 tollPart504To546

theorem tollPart420To546Proof : certified (billTest denseAt) tollPart420To546 168 := certify_join tollPart420To462Proof tollPart504To546Proof

def tollPart294To546 : Nat → Bill := joined 126 tollPart294To378 tollPart420To546

theorem tollPart294To546Proof : certified (billTest denseAt) tollPart294To546 294 := certify_join tollPart294To378Proof tollPart420To546Proof

def tollPart0To546 : Nat → Bill := joined 294 tollPart0To252 tollPart294To546

theorem tollPart0To546Proof : certified (billTest denseAt) tollPart0To546 588 := certify_join tollPart0To252Proof tollPart294To546Proof

theorem tollCert588 : certified (billTest denseAt) prices588 42 := certify_block (f:=prices588) (u:=(billTest denseAt)) graded588

theorem tollCert630 : certified (billTest denseAt) prices630 42 := certify_block (f:=prices630) (u:=(billTest denseAt)) graded630

theorem tollCert672 : certified (billTest denseAt) prices672 42 := certify_block (f:=prices672) (u:=(billTest denseAt)) graded672

def tollPart630To672 : Nat → Bill := joined 42 prices630 prices672

theorem tollPart630To672Proof : certified (billTest denseAt) tollPart630To672 84 := certify_join tollCert630 tollCert672

def tollPart588To672 : Nat → Bill := joined 42 prices588 tollPart630To672

theorem tollPart588To672Proof : certified (billTest denseAt) tollPart588To672 126 := certify_join tollCert588 tollPart630To672Proof

theorem tollCert714 : certified (billTest denseAt) prices714 42 := certify_block (f:=prices714) (u:=(billTest denseAt)) graded714

theorem tollCert756 : certified (billTest denseAt) prices756 42 := certify_block (f:=prices756) (u:=(billTest denseAt)) graded756

def tollPart714To756 : Nat → Bill := joined 42 prices714 prices756

theorem tollPart714To756Proof : certified (billTest denseAt) tollPart714To756 84 := certify_join tollCert714 tollCert756

theorem tollCert798 : certified (billTest denseAt) prices798 42 := certify_block (f:=prices798) (u:=(billTest denseAt)) graded798

theorem tollCert840 : certified (billTest denseAt) prices840 42 := certify_block (f:=prices840) (u:=(billTest denseAt)) graded840

def tollPart798To840 : Nat → Bill := joined 42 prices798 prices840

theorem tollPart798To840Proof : certified (billTest denseAt) tollPart798To840 84 := certify_join tollCert798 tollCert840

def tollPart714To840 : Nat → Bill := joined 84 tollPart714To756 tollPart798To840

theorem tollPart714To840Proof : certified (billTest denseAt) tollPart714To840 168 := certify_join tollPart714To756Proof tollPart798To840Proof

def tollPart588To840 : Nat → Bill := joined 126 tollPart588To672 tollPart714To840

theorem tollPart588To840Proof : certified (billTest denseAt) tollPart588To840 294 := certify_join tollPart588To672Proof tollPart714To840Proof

theorem tollCert882 : certified (billTest denseAt) prices882 42 := certify_block (f:=prices882) (u:=(billTest denseAt)) graded882

theorem tollCert924 : certified (billTest denseAt) prices924 42 := certify_block (f:=prices924) (u:=(billTest denseAt)) graded924

def tollPart882To924 : Nat → Bill := joined 42 prices882 prices924

theorem tollPart882To924Proof : certified (billTest denseAt) tollPart882To924 84 := certify_join tollCert882 tollCert924

theorem tollCert966 : certified (billTest denseAt) prices966 42 := certify_block (f:=prices966) (u:=(billTest denseAt)) graded966

theorem tollCert1008 : certified (billTest denseAt) prices1008 42 := certify_block (f:=prices1008) (u:=(billTest denseAt)) graded1008

def tollPart966To1008 : Nat → Bill := joined 42 prices966 prices1008

theorem tollPart966To1008Proof : certified (billTest denseAt) tollPart966To1008 84 := certify_join tollCert966 tollCert1008

def tollPart882To1008 : Nat → Bill := joined 84 tollPart882To924 tollPart966To1008

theorem tollPart882To1008Proof : certified (billTest denseAt) tollPart882To1008 168 := certify_join tollPart882To924Proof tollPart966To1008Proof

theorem tollCert1050 : certified (billTest denseAt) prices1050 42 := certify_block (f:=prices1050) (u:=(billTest denseAt)) graded1050

theorem tollCert1092 : certified (billTest denseAt) prices1092 42 := certify_block (f:=prices1092) (u:=(billTest denseAt)) graded1092

def tollPart1050To1092 : Nat → Bill := joined 42 prices1050 prices1092

theorem tollPart1050To1092Proof : certified (billTest denseAt) tollPart1050To1092 84 := certify_join tollCert1050 tollCert1092

theorem tollCert1134 : certified (billTest denseAt) prices1134 42 := certify_block (f:=prices1134) (u:=(billTest denseAt)) graded1134

theorem tollCert1176 : certified (billTest denseAt) prices1176 5 := certify_block (f:=prices1176) (u:=(billTest denseAt)) graded1176

def tollPart1134To1176 : Nat → Bill := joined 42 prices1134 prices1176

theorem tollPart1134To1176Proof : certified (billTest denseAt) tollPart1134To1176 47 := certify_join tollCert1134 tollCert1176

def tollPart1050To1176 : Nat → Bill := joined 84 tollPart1050To1092 tollPart1134To1176

theorem tollPart1050To1176Proof : certified (billTest denseAt) tollPart1050To1176 131 := certify_join tollPart1050To1092Proof tollPart1134To1176Proof

def tollPart882To1176 : Nat → Bill := joined 168 tollPart882To1008 tollPart1050To1176

theorem tollPart882To1176Proof : certified (billTest denseAt) tollPart882To1176 299 := certify_join tollPart882To1008Proof tollPart1050To1176Proof

def tollPart588To1176 : Nat → Bill := joined 294 tollPart588To840 tollPart882To1176

theorem tollPart588To1176Proof : certified (billTest denseAt) tollPart588To1176 593 := certify_join tollPart588To840Proof tollPart882To1176Proof

def tollPart0To1176 : Nat → Bill := joined 588 tollPart0To546 tollPart588To1176

theorem tollPart0To1176Proof : certified (billTest denseAt) tollPart0To1176 1181 := certify_join tollPart0To546Proof tollPart588To1176Proof

def tollAt (i : Nat) := tollPart0To1176 (i%1181)

theorem tollProof (i : Nat) : (billTest denseAt) (tollAt i) = true := certify_loop tollPart0To1176Proof (by decide) i

end Wits.Gaussian.V14.Geo.Bare

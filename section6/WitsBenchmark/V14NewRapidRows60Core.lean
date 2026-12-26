/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterBinary
public import WitsBenchmark.V14SavingPureAngles
public import WitsBenchmark.V14SavingPureAssess

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Saving.Hard.Price.Acc
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false

def thousand (x : Calc.F) := 1000*x.top/x.bot

structure Quote where
  m : Nat
  k : Nat
  j : Nat
  l : Nat
  p : Nat
  cut : Nat
  idx : Fin 445
  tr : Fin 109
  w : Nat

namespace Early
structure Band where
  L : Nat
  K : Nat
  P : Nat
  Q : Nat
  B : Nat

def tax (b : Band) (j : Nat) := b.P*j*j-b.B
def shortOK (b : Band) (j : Nat) : Prop :=
  tax b j*10^9 ≤ 10*(35-b.K)*cosLo j+2*b.L*sinLo j+4000000000000*j*j
def longOK (b : Band) (j : Nat) : Prop :=
  tax b j+10000000*b.K+1 ≤ 4000*j*(5*b.L+j)
def Paid (b : Band) : Prop :=
  b.K ≤ 35 ∧ 16000000 ≤ b.P*b.Q ∧ b.Q ≤ 4000 ∧
  (∀ j : Fin 194, shortOK b j) ∧ (∀ j : Fin 607, longOK b (194+j.val))

instance (b : Band) : Decidable (Paid b) := by
  unfold Paid shortOK longOK
  infer_instance

def raisedShort (b : Band) (j : Nat) : Prop :=
  tax b j = 0 ∨
    (tax b j+2000*(b.K-35)*(j+1)^2)*10^9 ≤ 2*b.L*sinLo j+4000000000000*j*j

def Raised (b : Band) : Prop :=
  b.K ≤ 50 ∧ 16000000 ≤ b.P*b.Q ∧ b.Q ≤ 4000 ∧
  (∀ j : Fin 194, raisedShort b j) ∧ (∀ j : Fin 607, longOK b (194+j.val))

instance (b : Band) : Decidable (Raised b) := by
  unfold Raised raisedShort longOK
  infer_instance

end Early
def shift (d a : Nat) := 250*((d+a-50)/250)
def leftRate (r : Nat) := thousand (Calc.hiH r)+1-r
def rightRate (r : Nat) := thousand (Calc.loH (r+275))
def rightCost (r d a : Nat) := thousand (Calc.charge r (r+shift d a))+1

def Strict (q : Quote) (k r d a u h C : Nat) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+8*(a+10)*u+20000*C) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Band (q : Quote) (K r R d D a : Nat) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧ 50 ≤ d+a ∧ D+a ≤ 8000 ∧ 250000*(q.k+1)+25+d^2 ≤ (d+a)^2 ∧
  Strict q K R D a (leftRate r) (rightRate R) (rightCost r d a)

instance (q : Quote) (K r R d D a : Nat) : Decidable (Band q K r R d D a) := by
  unfold Band Strict
  infer_instance

namespace FirstGrid
def firstCost (r : Nat) := thousand (Calc.charge r r)+1
def lastCost (r : Nat) := thousand (Calc.charge r (r+8000))+1

def Strict (b : Early.Band) (q : Quote) (k r d u h C E : Nat) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+80*u+
      b.Q*E+(b.B+9)/10+2500+10000*C) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Region (b : Early.Band) (q : Quote) (K r R D : Nat) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧ 2000 ≤ b.Q ∧
  Strict b q K R (25*D) (leftRate r) (rightRate R) (lastCost r) (firstCost r)

instance (b : Early.Band) (q : Quote) (K r R D : Nat) : Decidable (Region b q K r R D) := by
  unfold Region Strict
  infer_instance

end FirstGrid

def high541 : Quote := ⟨54,41,25,1452681095804627200,211958402993498171,663,362,65,114145802919501070336⟩
def high548 : Quote := ⟨54,48,31,1106804644422573056,248608714460331619,678,359,68,105898025150340399104⟩
def high550 : Quote := ⟨55,48,24,1567973246265312000,226523627041508836,667,367,66,129344140002308390912⟩
def high556 : Quote := ⟨55,36,24,1452681095804627200,183950061384839332,647,363,62,117035417677800275968⟩
def high560 : Quote := ⟨56,41,22,1683265396725996544,180692894338705444,661,352,65,88896840698030030848⟩
def high573 : Quote := ⟨57,38,21,1683265396725996544,168310337015646006,636,372,60,146566112156880683008⟩
def high579 : Quote := ⟨57,29,17,2029141848108050688,115408360955028963,621,365,57,123035951856966811648⟩
def high589 : Quote := ⟨58,29,14,2259726149029420032,122682352964072269,605,382,54,188194613234529796096⟩
def high596 : Quote := ⟨59,36,20,1683265396725996544,156771043462802525,624,371,58,142947381954091745280⟩
def high600 : Quote := ⟨60,59,23,1567973246265312000,233112328271423016,659,371,65,142947381954091745280⟩
def high639 : Quote := ⟨63,29,11,2605602600411473920,82525107464203962,587,382,51,188194613234529796096⟩
def high640 : Quote := ⟨64,48,18,1913849697647365888,150049904477297362,625,381,58,183548071677983031296⟩
def high646 : Quote := ⟨64,36,18,1798557547186681344,124280909867841330,602,378,54,170285527927451418624⟩
def high650 : Quote := ⟨65,41,16,2029141848108050688,128632527900330064,606,381,55,183548071677983031296⟩
def high709 : Quote := ⟨70,29,11,2490310449950789632,73115453125913011,559,394,46,254036156212971995136⟩
def high733 : Quote := ⟨73,38,15,2029141848108050688,87799511328202607,578,379,50,174596326590449942528⟩
def high736 : Quote := {high733 with k := 36}
def high780 : Quote := ⟨78,30,9,2720894750872158720,55822537581315835,541,393,43,247763981168100769792⟩
def high990 : Quote := ⟨54,28,18,1913849697647365888,147030600208105084,628,369,58,135975755870056759296⟩
def high991 : Quote := ⟨53,30,21,1683265396725996544,168899913694810278,638,368,60,132618502495620923392⟩
def high992 : Quote := ⟨68,27,14,2144433998568735488,70644964348206223,570,376,48,161980604731240054784⟩
def high993 : Quote := ⟨75,27,13,2144433998568735488,64812297215183871,547,382,44,188194613234529796096⟩
def high994 : Quote := ⟨51,42,32,1106804644422573056,242574544623726396,690,349,70,82473464912770514944⟩
def high995 : Quote := ⟨52,36,28,1222096794883257856,222112140145610619,664,359,65,105898025150340399104⟩

/-- Exact whitelist of reusable quotes, closed only under reducing the risk index. -/
inductive Listed : Quote → Prop where
  | usehigh541 : Listed high541
  | usehigh548 : Listed high548
  | usehigh550 : Listed high550
  | usehigh556 : Listed high556
  | usehigh560 : Listed high560
  | usehigh573 : Listed high573
  | usehigh579 : Listed high579
  | usehigh589 : Listed high589
  | usehigh596 : Listed high596
  | usehigh600 : Listed high600
  | usehigh639 : Listed high639
  | usehigh640 : Listed high640
  | usehigh646 : Listed high646
  | usehigh650 : Listed high650
  | usehigh709 : Listed high709
  | usehigh733 : Listed high733
  | usehigh736 : Listed high736
  | usehigh780 : Listed high780
  | usehigh990 : Listed high990
  | usehigh991 : Listed high991
  | usehigh992 : Listed high992
  | usehigh993 : Listed high993
  | usehigh994 : Listed high994
  | usehigh995 : Listed high995
  | limit {q : Quote} {k : Nat} (h : Listed q) (hk : k ≤ q.k) : Listed {q with k := k}

/-- Each case supplies the proofs needed by a specific gain inequality. -/
inductive Hit (ρ z k g : Nat) : Prop where
  | early {b : Early.Band} {q : Quote} {K r R D : Nat}
      (hb : Early.Paid b ∨ Early.Raised b) (hq : Listed q)
      (h : FirstGrid.Region b q K r R D) (hg : 20*q.m ≤ g)
      (hr : r ≤ ρ) (hR : ρ ≤ R) (hd : b.L ≤ z) (hD : z ≤ D)
      (hK : K ≤ k) (hk : k ≤ q.k) (hp : k < b.K)
  | late {q : Quote} {K r R d D a : Nat}
      (hq : Listed q) (h : Band q K r R d D a) (hg : 20*q.m ≤ g)
      (hr : r ≤ ρ) (hR : ρ ≤ R) (hd : d ≤ 25*z) (hD : 25*z ≤ D)
      (hK : K ≤ k) (hk : k ≤ q.k)

def Price (j z k g : Nat) := 400*k + z*z < 8800+(j+1)*(j+1) ∧ 4*j+5*z ≤ g+1

theorem corner {K d t g j k z G : Nat} (hk : K ≤ k) (hd : d ≤ z)
    (hc : 8800+t*t ≤ 400*K+d*d) (he : g+1 ≤ 4*t+5*d)
    (hn : Price j z k G) : g ≤ G := by
  obtain ⟨hp,hg⟩ := hn
  have ht : t ≤ j := by
    apply Nat.le_of_not_gt
    intro hj
    have hl := Nat.mul_le_mul (show j+1 ≤ t by omega) (show j+1 ≤ t by omega)
    have hh := Nat.mul_le_mul hd hd
    omega
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60

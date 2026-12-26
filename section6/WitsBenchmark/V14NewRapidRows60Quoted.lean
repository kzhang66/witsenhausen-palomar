/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.V14NewRapidRows60Core
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M
public import WitsBenchmark.BP_V14NewRapidRows60Pack5_M

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Pack
set_option maxHeartbeats 90000000
set_option maxRecDepth 48000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
theorem limit_quote {q : Quote} (h : Good q) {k : ℕ} (hk : k ≤ q.k) :
    Good {q with k := k} := by
  obtain ⟨a,b,c,d,e,f,g,i,j,l,m,n,t,w⟩ := h
  refine ⟨a,b,c,d,e,f,g,i,j,l,m,n,?_,w⟩
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_right Saving.Hard.Price.Acc.Q (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hk 1))) t

private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high541 : Quote := ⟨54,41,25,1452681095804627200,211958402993498171,663,362,65,114145802919501070336⟩
theorem high541_ok : Good high541 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high541) (h:=625) (by decide +kernel) Acc.Rows60Pack.High541.trialOK_here Acc.Rows60Pack.High541.pricing⟩

def high548 : Quote := ⟨54,48,31,1106804644422573056,248608714460331619,678,359,68,105898025150340399104⟩
theorem high548_ok : Good high548 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high548) (h:=640) (by decide +kernel) Acc.Rows60Pack.High548.trialOK_here Acc.Rows60Pack.High548.pricing⟩

def high550 : Quote := ⟨55,48,24,1567973246265312000,226523627041508836,667,367,66,129344140002308390912⟩
theorem high550_ok : Good high550 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high550) (h:=630) (by decide +kernel) Acc.Rows60Pack.High550.trialOK_here Acc.Rows60Pack.High550.pricing⟩

def high556 : Quote := ⟨55,36,24,1452681095804627200,183950061384839332,647,363,62,117035417677800275968⟩
theorem high556_ok : Good high556 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high556) (h:=610) (by decide +kernel) Acc.Rows60Pack.High556.trialOK_here Acc.Rows60Pack.High556.pricing⟩

def high560 : Quote := ⟨56,41,22,1683265396725996544,180692894338705444,661,352,65,88896840698030030848⟩
theorem high560_ok : Good high560 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high560) (h:=625) (by decide +kernel) Acc.Rows60Pack.High560.trialOK_here Acc.Rows60Pack.High560.pricing⟩

def high573 : Quote := ⟨57,38,21,1683265396725996544,168310337015646006,636,372,60,146566112156880683008⟩
theorem high573_ok : Good high573 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high573) (h:=600) (by decide +kernel) Acc.Rows60Pack.High573.trialOK_here Acc.Rows60Pack.High573.pricing⟩

def high579 : Quote := ⟨57,29,17,2029141848108050688,115408360955028963,621,365,57,123035951856966811648⟩
theorem high579_ok : Good high579 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high579) (h:=585) (by decide +kernel) Acc.Rows60Pack.High579.trialOK_here Acc.Rows60Pack.High579.pricing⟩

def high589 : Quote := ⟨58,29,14,2259726149029420032,122682352964072269,605,382,54,188194613234529796096⟩
theorem high589_ok : Good high589 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high589) (h:=570) (by decide +kernel) Acc.Rows60Pack.High589.trialOK_here Acc.Rows60Pack.High589.pricing⟩

def high596 : Quote := ⟨59,36,20,1683265396725996544,156771043462802525,624,371,58,142947381954091745280⟩
theorem high596_ok : Good high596 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high596) (h:=590) (by decide +kernel) Acc.Rows60Pack.High596.trialOK_here Acc.Rows60Pack.High596.pricing⟩

def high600 : Quote := ⟨60,59,23,1567973246265312000,233112328271423016,659,371,65,142947381954091745280⟩
theorem high600_ok : Good high600 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high600) (h:=625) (by decide +kernel) Acc.Rows60Pack.High600.trialOK_here Acc.Rows60Pack.High600.pricing⟩

def high639 : Quote := ⟨63,29,11,2605602600411473920,82525107464203962,587,382,51,188194613234529796096⟩
theorem high639_ok : Good high639 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high639) (h:=555) (by decide +kernel) Acc.Rows60Pack.High639.trialOK_here Acc.Rows60Pack.High639.pricing⟩

def high640 : Quote := ⟨64,48,18,1913849697647365888,150049904477297362,625,381,58,183548071677983031296⟩
theorem high640_ok : Good high640 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high640) (h:=590) (by decide +kernel) Acc.Rows60Pack.High640.trialOK_here Acc.Rows60Pack.High640.pricing⟩

def high646 : Quote := ⟨64,36,18,1798557547186681344,124280909867841330,602,378,54,170285527927451418624⟩
theorem high646_ok : Good high646 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high646) (h:=570) (by decide +kernel) Acc.Rows60Pack.High646.trialOK_here Acc.Rows60Pack.High646.pricing⟩

def high650 : Quote := ⟨65,41,16,2029141848108050688,128632527900330064,606,381,55,183548071677983031296⟩
theorem high650_ok : Good high650 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high650) (h:=575) (by decide +kernel) Acc.Rows60Pack.High650.trialOK_here Acc.Rows60Pack.High650.pricing⟩

def high709 : Quote := ⟨70,29,11,2490310449950789632,73115453125913011,559,394,46,254036156212971995136⟩
theorem high709_ok : Good high709 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high709) (h:=530) (by decide +kernel) Acc.Rows60Pack.High709.trialOK_here Acc.Rows60Pack.High709.pricing⟩

def high733 : Quote := ⟨73,38,15,2029141848108050688,87799511328202607,578,379,50,174596326590449942528⟩
theorem high733_ok : Good high733 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high733) (h:=550) (by decide +kernel) Acc.Rows60Pack.High733.trialOK_here Acc.Rows60Pack.High733.pricing⟩

def high780 : Quote := ⟨78,30,9,2720894750872158720,55822537581315835,541,393,43,247763981168100769792⟩
theorem high780_ok : Good high780 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high780) (h:=515) (by decide +kernel) Acc.Rows60Pack.High780.trialOK_here Acc.Rows60Pack.High780.pricing⟩

def high990 : Quote := ⟨54,28,18,1913849697647365888,147030600208105084,628,369,58,135975755870056759296⟩
theorem high990_ok : Good high990 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high990) (h:=590) (by decide +kernel) Acc.Rows60Pack.High990.trialOK_here Acc.Rows60Pack.High990.pricing⟩

def high991 : Quote := ⟨53,30,21,1683265396725996544,168899913694810278,638,368,60,132618502495620923392⟩
theorem high991_ok : Good high991 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high991) (h:=600) (by decide +kernel) Acc.Rows60Pack.High991.trialOK_here Acc.Rows60Pack.High991.pricing⟩

def high992 : Quote := ⟨68,27,14,2144433998568735488,70644964348206223,570,376,48,161980604731240054784⟩
theorem high992_ok : Good high992 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high992) (h:=540) (by decide +kernel) Acc.Rows60Pack.High992.trialOK_here Acc.Rows60Pack.High992.pricing⟩

def high993 : Quote := ⟨75,27,13,2144433998568735488,64812297215183871,547,382,44,188194613234529796096⟩
theorem high993_ok : Good high993 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high993) (h:=520) (by decide +kernel) Acc.Rows60Pack.High993.trialOK_here Acc.Rows60Pack.High993.pricing⟩

def high994 : Quote := ⟨51,42,32,1106804644422573056,242574544623726396,690,349,70,82473464912770514944⟩
theorem high994_ok : Good high994 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high994) (h:=650) (by decide +kernel) Acc.Rows60Pack.High994.trialOK_here Acc.Rows60Pack.High994.pricing⟩

def high995 : Quote := ⟨52,36,28,1222096794883257856,222112140145610619,664,359,65,105898025150340399104⟩
theorem high995_ok : Good high995 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high995) (h:=625) (by decide +kernel) Acc.Rows60Pack.High995.trialOK_here Acc.Rows60Pack.High995.pricing⟩

def high736 : Quote := {high733 with k := 36}
theorem high736_ok : Good high736 := limit_quote high733_ok (k:=36) (by decide)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Pack
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 90000000
set_option maxRecDepth 48000
set_option Elab.async false
def asQuote (q : Quote) : Gain.Quote := ⟨q.m,q.k,q.j,q.l,q.p,q.cut,q.idx,q.tr,q.w⟩

theorem listed_price {q : Quote} (h : Listed q) : Gain.Good (asQuote q) := by
  induction h with
  | usehigh541 => exact Gain.Rows60Pack.high541_ok
  | usehigh548 => exact Gain.Rows60Pack.high548_ok
  | usehigh550 => exact Gain.Rows60Pack.high550_ok
  | usehigh556 => exact Gain.Rows60Pack.high556_ok
  | usehigh560 => exact Gain.Rows60Pack.high560_ok
  | usehigh573 => exact Gain.Rows60Pack.high573_ok
  | usehigh579 => exact Gain.Rows60Pack.high579_ok
  | usehigh589 => exact Gain.Rows60Pack.high589_ok
  | usehigh596 => exact Gain.Rows60Pack.high596_ok
  | usehigh600 => exact Gain.Rows60Pack.high600_ok
  | usehigh639 => exact Gain.Rows60Pack.high639_ok
  | usehigh640 => exact Gain.Rows60Pack.high640_ok
  | usehigh646 => exact Gain.Rows60Pack.high646_ok
  | usehigh650 => exact Gain.Rows60Pack.high650_ok
  | usehigh709 => exact Gain.Rows60Pack.high709_ok
  | usehigh733 => exact Gain.Rows60Pack.high733_ok
  | usehigh780 => exact Gain.Rows60Pack.high780_ok
  | usehigh990 => exact Gain.Rows60Pack.high990_ok
  | usehigh991 => exact Gain.Rows60Pack.high991_ok
  | usehigh992 => exact Gain.Rows60Pack.high992_ok
  | usehigh993 => exact Gain.Rows60Pack.high993_ok
  | usehigh994 => exact Gain.Rows60Pack.high994_ok
  | usehigh995 => exact Gain.Rows60Pack.high995_ok
  | usehigh736 => exact Gain.Rows60Pack.high736_ok
  | @limit q k _ hK ih => exact Gain.Rows60Pack.limit_quote ih (k:=k) hK

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60

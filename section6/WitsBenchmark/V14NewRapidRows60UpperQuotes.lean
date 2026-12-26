/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Quoted
public import WitsBenchmark.BP_V14NewRapidRows60Pack5_M

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Pack
set_option maxHeartbeats 90000000
set_option maxRecDepth 48000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high451 : Quote := ⟨45,79,40,1106804644422573056,553129554015075656,776,355,86,95820495652119838720⟩
theorem high451_ok : Good high451 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high451) (h:=730) (by decide +kernel) Acc.Rows60Pack.High451.trialOK_here Acc.Rows60Pack.High451.pricing⟩

def high452 : Quote := ⟨45,104,40,1222096794883257856,707864850087248839,798,362,90,114145802919501070336⟩
theorem high452_ok : Good high452 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high452) (h:=750) (by decide +kernel) Acc.Rows60Pack.High452.trialOK_here Acc.Rows60Pack.High452.pricing⟩

def high50 : Quote := ⟨55,79,40,830103483316929792,326912381397051001,727,344,78,72782577330947227648⟩
theorem high50_ok : Good high50 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high50) (h:=690) (by decide +kernel) Acc.Rows60Pack.High50.trialOK_here Acc.Rows60Pack.High50.pricing⟩

def high51 : Quote := ⟨50,79,40,1014570924054025344,389379605314763553,756,348,82,80437187808765722624⟩
theorem high51_ok : Good high51 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high51) (h:=710) (by decide +kernel) Acc.Rows60Pack.High51.trialOK_here Acc.Rows60Pack.High51.pricing⟩

def high500 : Quote := ⟨50,59,30,1337388945343942400,352365790091702995,715,358,75,103283393593330679808⟩
theorem high500_ok : Good high500 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high500) (h:=675) (by decide +kernel) Acc.Rows60Pack.High500.trialOK_here Acc.Rows60Pack.High500.pricing⟩

def high980 : Quote := ⟨48,57,40,876220343501203712,364613080450569018,734,349,78,82473464912770514944⟩
theorem high980_ok : Good high980 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high980) (h:=690) (by decide +kernel) Acc.Rows60Pack.High980.trialOK_here Acc.Rows60Pack.High980.pricing⟩

def high981 : Quote := ⟨49,54,40,876220343501203712,309842887970644909,731,339,78,64230399056680034304⟩
theorem high981_ok : Good high981 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high981) (h:=690) (by decide +kernel) Acc.Rows60Pack.High981.trialOK_here Acc.Rows60Pack.High981.pricing⟩

def high982 : Quote := ⟨50,49,35,991512493961888384,303917390204300530,704,357,72,100733317519483305984⟩
theorem high982_ok : Good high982 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high982) (h:=660) (by decide +kernel) Acc.Rows60Pack.High982.trialOK_here Acc.Rows60Pack.High982.pricing⟩

def high983 : Quote := ⟨50,46,35,991512493961888384,277606560585203839,701,351,72,86701969880810192896⟩
theorem high983_ok : Good high983 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=high983) (h:=660) (by decide +kernel) Acc.Rows60Pack.High983.trialOK_here Acc.Rows60Pack.High983.pricing⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Pack

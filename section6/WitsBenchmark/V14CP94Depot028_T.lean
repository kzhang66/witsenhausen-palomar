/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot027_T
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewAtlasFareQ22Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ22
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_562_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ22
end

/- V14NewAtlasFareQ23Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ23
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_568_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ23
end

/- V14NewAtlasFareQ24Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ24
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_574_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ24
end

/- V14NewAtlasFareQ25Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ25
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_580_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ25
end

/- V14NewAtlasFareQ26Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ26
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_586_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.FareQ26
end

/- V14NewAtlasFareQuotes -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_587_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def fare20 : Quote := ⟨44,20,33,1106804644422573056,181311458992981764,686,335,68,58118068441884729344⟩
theorem fare20_ok : Good fare20 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_587_use_entries (q:=fare20) (h:=640) (by decide +kernel) Acc.FareQ20.trialOK_here Acc.FareQ20.pricing⟩


def fare21 : Quote := ⟨44,21,32,1106804644422573056,200753758867827402,681,343,67,70985569093854257152⟩
theorem fare21_ok : Good fare21 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_587_use_entries (q:=fare21) (h:=635) (by decide +kernel) Acc.FareQ21.trialOK_here Acc.FareQ21.pricing⟩


def fare22 : Quote := ⟨43,22,33,1106804644422573056,219065917600666963,692,342,69,69232929148192743424⟩
theorem fare22_ok : Good fare22 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_587_use_entries (q:=fare22) (h:=645) (by decide +kernel) Acc.FareQ22.trialOK_here Acc.FareQ22.pricing⟩


def fare23 : Quote := ⟨43,23,36,991512493961888384,221226437872653608,702,336,71,59589334349127401472⟩
theorem fare23_ok : Good fare23 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_587_use_entries (q:=fare23) (h:=655) (by decide +kernel) Acc.FareQ23.trialOK_here Acc.FareQ23.pricing⟩


def fare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
theorem fare24_ok : Good fare24 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_587_use_entries (q:=fare24) (h:=665) (by decide +kernel) Acc.FareQ24.trialOK_here Acc.FareQ24.pricing⟩


def fare25 : Quote := ⟨42,25,37,991512493961888384,252676853508411971,713,338,73,62644544853529616384⟩
theorem fare25_ok : Good fare25 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_587_use_entries (q:=fare25) (h:=665) (by decide +kernel) Acc.FareQ25.trialOK_here Acc.FareQ25.pricing⟩


def fare26 : Quote := ⟨41,26,40,876220343501203712,282439444736297049,724,337,75,61097845530141564928⟩
theorem fare26_ok : Good fare26 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_587_use_entries (q:=fare26) (h:=675) (by decide +kernel) Acc.FareQ26.trialOK_here Acc.FareQ26.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh548Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High548
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_593_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High548
end

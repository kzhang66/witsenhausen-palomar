/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot012_T
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

/- V14NewAtlasMint4522Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4522
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_712_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4522
end

/- V14NewAtlasMint4523Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4523
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_718_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4523
end

/- V14NewAtlasMint4526Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4526
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_724_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4526
end

/- V14NewAtlasMintG -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_725_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4522 : Quote := ⟨45,22,19,2029141848108050688,175934165006314186,655,368,62,132618502495620923392⟩
theorem mint4522_ok : Good mint4522 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_725_use_entries (q:=mint4522) (h:=610) (by decide +kernel) Acc.Mint4522.trialOK_here Acc.Mint4522.pricing⟩


def mint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
theorem mint4523_ok : Good mint4523 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_725_use_entries (q:=mint4523) (h:=610) (by decide +kernel) Acc.Mint4523.trialOK_here Acc.Mint4523.pricing⟩


def mint4526 : Quote := ⟨45,26,21,1913849697647365888,204904792633838815,675,360,66,108578846420293140480⟩
theorem mint4526_ok : Good mint4526 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_725_use_entries (q:=mint4526) (h:=630) (by decide +kernel) Acc.Mint4526.trialOK_here Acc.Mint4526.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint5026Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5026
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_731_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5026
end

/- V14NewAtlasMintL -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_732_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint5026 : Quote := ⟨50,26,18,2029141848108050688,153199464564468180,640,369,60,135975755870056759296⟩
theorem mint5026_ok : Good mint5026 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_732_use_entries (q:=mint5026) (h:=600) (by decide +kernel) Acc.Mint5026.trialOK_here Acc.Mint5026.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

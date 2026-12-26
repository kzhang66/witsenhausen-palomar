/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot013_T
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewAtlasMint5126Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5126
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_187_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5126
end

/- V14NewAtlasMint5623Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5623
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_193_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5623
end

/- V14NewAtlasMint5626Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5626
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_199_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5626
end

/- V14NewAtlasMintA -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_200_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint5123 : Quote := ⟨51,23,14,2375018299490104832,123574894933511729,620,378,56,170285527927451418624⟩
theorem mint5123_ok : Good mint5123 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_200_use_entries (q:=mint5123) (h:=580) (by decide +kernel) Acc.Mint5123.trialOK_here Acc.Mint5123.pricing⟩


def mint5126 : Quote := ⟨51,26,16,2144433998568735488,157020086026341645,630,377,58,166081163262603788288⟩
theorem mint5126_ok : Good mint5126 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_200_use_entries (q:=mint5126) (h:=590) (by decide +kernel) Acc.Mint5126.trialOK_here Acc.Mint5126.pricing⟩


def mint5623 : Quote := ⟨56,23,13,2375018299490104832,101635579550206421,596,382,52,188194613234529796096⟩
theorem mint5623_ok : Good mint5623 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_200_use_entries (q:=mint5623) (h:=560) (by decide +kernel) Acc.Mint5623.trialOK_here Acc.Mint5623.pricing⟩


def mint5626 : Quote := ⟨56,26,15,2144433998568735488,126348306019882293,606,380,54,179016253641247195136⟩
theorem mint5626_ok : Good mint5626 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_200_use_entries (q:=mint5626) (h:=570) (by decide +kernel) Acc.Mint5626.trialOK_here Acc.Mint5626.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorAsh -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_201_partAsh0 : Clear 27000 33875 93 117 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_201_partAsh1 : Clear 33875 46125 93 117 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_201_partAsh2 : Clear 46125 46500 93 117 22 23 1020 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_201_partAsh3 : Clear 27000 41750 93 117 24 26 1020 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_201_partAsh4 : Clear 41750 46500 93 117 24 26 1020 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionAsh : Clear 27000 46500 93 117 22 26 1020 :=
  (risk_split 23 (radius_split 33875 p94_201_partAsh0 (radius_split 46125 p94_201_partAsh1 p94_201_partAsh2)) (radius_split 41750 p94_201_partAsh3 p94_201_partAsh4))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint5326Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5326
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_207_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5326
end

/- V14NewAtlasMint6023Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6023
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_213_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6023
end

/- V14NewAtlasMint6026Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6026
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_219_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6026
end

/- V14NewAtlasMint6923Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6923
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_225_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint6923
end

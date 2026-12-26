/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot012_T
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewAtlasMint8623Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint8623
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_147_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint8623
end

/- V14NewAtlasMintC -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_148_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint5423 : Quote := ⟨54,23,12,2605602600411473920,92026514594780924,608,377,54,166081163262603788288⟩
theorem mint5423_ok : Good mint5423 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_148_use_entries (q:=mint5423) (h:=570) (by decide +kernel) Acc.Mint5423.trialOK_here Acc.Mint5423.pricing⟩


def mint7823 : Quote := ⟨78,23,8,2836186901332843520,44812514721933019,517,411,38,388571270791590117376⟩
theorem mint7823_ok : Good mint7823 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_148_use_entries (q:=mint7823) (h:=490) (by decide +kernel) Acc.Mint7823.trialOK_here Acc.Mint7823.pricing⟩


def mint8026 : Quote := ⟨80,26,11,2375018299490104832,49602786216580681,526,396,40,267060868461203783680⟩
theorem mint8026_ok : Good mint8026 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_148_use_entries (q:=mint8026) (h:=500) (by decide +kernel) Acc.Mint8026.trialOK_here Acc.Mint8026.pricing⟩


def mint8623 : Quote := ⟨86,23,6,3182063352714897408,25125352752775283,504,398,36,280753371986377179136⟩
theorem mint8623_ok : Good mint8623 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_148_use_entries (q:=mint8623) (h:=480) (by decide +kernel) Acc.Mint8623.trialOK_here Acc.Mint8623.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint9026Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9026
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_154_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9026
end

/- V14NewAtlasMint9423Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9423
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_160_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9423
end

/- V14NewAtlasMint9722Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9722
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_166_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9722
end

/- V14NewAtlasMint9926Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9926
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_172_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9926
end

/- V14NewAtlasMintD -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_173_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint9026 : Quote := ⟨90,26,9,2605602600411473920,37563415516381976,503,401,36,302619609971453984768⟩
theorem mint9026_ok : Good mint9026 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_173_use_entries (q:=mint9026) (h:=480) (by decide +kernel) Acc.Mint9026.trialOK_here Acc.Mint9026.pricing⟩


def mint9423 : Quote := ⟨94,23,7,2951479051793528320,21690086586804631,492,389,34,224186121002398384128⟩
theorem mint9423_ok : Good mint9423 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_173_use_entries (q:=mint9423) (h:=470) (by decide +kernel) Acc.Mint9423.trialOK_here Acc.Mint9423.pricing⟩


def mint9722 : Quote := ⟨97,22,5,3297355503175582208,27930572168559830,471,429,30,609401058913642872832⟩
theorem mint9722_ok : Good mint9722 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_173_use_entries (q:=mint9722) (h:=450) (by decide +kernel) Acc.Mint9722.trialOK_here Acc.Mint9722.pricing⟩


def mint9926 : Quote := ⟨99,26,7,2951479051793528320,20827480259448711,491,389,34,224186121002398384128⟩
theorem mint9926_ok : Good mint9926 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_173_use_entries (q:=mint9926) (h:=470) (by decide +kernel) Acc.Mint9926.trialOK_here Acc.Mint9926.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorElm -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_174_partElm0 : Clear 27000 29375 192 208 22 23 1020 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm1 : Clear 29375 34000 192 208 22 23 1020 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm2 : Clear 34000 43375 192 208 22 23 1020 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm3 : Clear 43375 46500 192 208 22 23 1020 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm4 : Clear 27000 36125 209 210 22 23 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm5 : Clear 36125 46500 209 210 22 23 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm6 : Clear 27000 31125 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm7 : Clear 31125 35500 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm8 : Clear 35500 39625 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm9 : Clear 39625 42750 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm10 : Clear 42750 44750 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm11 : Clear 44750 46000 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm12 : Clear 46000 46500 192 200 24 26 1020 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm13 : Clear 27000 46375 201 210 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_174_partElm14 : Clear 46375 46500 201 210 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionElm : Clear 27000 46500 192 210 22 26 1020 :=
  (risk_split 23 (offset_split 208 (radius_split 29375 p94_174_partElm0 (radius_split 34000 p94_174_partElm1 (radius_split 43375 p94_174_partElm2 p94_174_partElm3))) (radius_split 36125 p94_174_partElm4 p94_174_partElm5)) (offset_split 200 (radius_split 31125 p94_174_partElm6 (radius_split 35500 p94_174_partElm7 (radius_split 39625 p94_174_partElm8 (radius_split 42750 p94_174_partElm9 (radius_split 44750 p94_174_partElm10 (radius_split 46000 p94_174_partElm11 p94_174_partElm12)))))) (radius_split 46375 p94_174_partElm13 p94_174_partElm14)))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorFir -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_175_partFir0 : Clear 30000 33625 211 216 22 22 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir1 : Clear 33625 39000 211 216 22 22 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir2 : Clear 39000 46500 211 216 22 22 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir3 : Clear 30000 31625 217 224 22 22 1020 :=
  cover mint9722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir4 : Clear 31625 34750 217 224 22 22 1020 :=
  cover mint9722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir5 : Clear 34750 41125 217 224 22 22 1020 :=
  cover mint9722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir6 : Clear 41125 46500 217 224 22 22 1020 :=
  cover mint9722_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir7 : Clear 30000 36750 211 224 23 23 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir8 : Clear 36750 46500 211 224 23 23 1020 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir9 : Clear 30000 34375 211 220 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir10 : Clear 34375 39500 211 220 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir11 : Clear 39500 44750 211 220 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir12 : Clear 44750 46500 211 220 24 26 1020 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_175_partFir13 : Clear 30000 46500 221 224 24 26 1020 :=
  cover mint9926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionFir : Clear 30000 46500 211 224 22 26 1020 :=
  (risk_split 22 (offset_split 216 (radius_split 33625 p94_175_partFir0 (radius_split 39000 p94_175_partFir1 p94_175_partFir2)) (radius_split 31625 p94_175_partFir3 (radius_split 34750 p94_175_partFir4 (radius_split 41125 p94_175_partFir5 p94_175_partFir6)))) (risk_split 23 (radius_split 36750 p94_175_partFir7 p94_175_partFir8) (offset_split 220 (radius_split 34375 p94_175_partFir9 (radius_split 39500 p94_175_partFir10 (radius_split 44750 p94_175_partFir11 p94_175_partFir12))) p94_175_partFir13)))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint5123Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5123
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_181_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5123
end

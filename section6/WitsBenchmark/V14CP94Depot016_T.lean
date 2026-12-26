/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot015_T
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewAtlasMint4626Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4626
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_269_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4626
end

/- V14NewAtlasMint4826Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4826
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_275_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4826
end

/- V14NewAtlasMintF -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_276_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4626 : Quote := ⟨46,26,19,2029141848108050688,195363546575583991,664,366,64,126150621807055863808⟩
theorem mint4626_ok : Good mint4626 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_276_use_entries (q:=mint4626) (h:=620) (by decide +kernel) Acc.Mint4626.trialOK_here Acc.Mint4626.pricing⟩


def mint4826 : Quote := ⟨48,26,21,1798557547186681344,180971997999440324,652,367,62,129344140002308390912⟩
theorem mint4826_ok : Good mint4826 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_276_use_entries (q:=mint4826) (h:=610) (by decide +kernel) Acc.Mint4826.trialOK_here Acc.Mint4826.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorGrove -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_277_partGrove0 : Clear 22325 25200 79 96 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove1 : Clear 25200 30500 79 96 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove2 : Clear 22325 23325 97 104 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove3 : Clear 23325 25075 97 104 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove4 : Clear 25075 27950 97 104 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove5 : Clear 27950 30500 97 104 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove6 : Clear 22325 23325 105 106 22 22 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove7 : Clear 23325 24575 105 106 22 22 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove8 : Clear 24575 26450 105 106 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove9 : Clear 26450 28950 105 106 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove10 : Clear 28950 30500 105 106 22 22 920 :=
  cover mint4622_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove11 : Clear 22325 23325 107 113 22 22 920 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove12 : Clear 23325 24825 107 113 22 22 920 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove13 : Clear 24825 26950 107 113 22 22 920 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove14 : Clear 26950 29825 107 113 22 22 920 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove15 : Clear 29825 30500 107 113 22 22 920 :=
  cover mint4822_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove16 : Clear 22325 30500 79 94 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove17 : Clear 22325 25075 95 105 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove18 : Clear 25075 30500 95 105 23 23 920 :=
  cover mint4623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove19 : Clear 22325 25825 106 109 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove20 : Clear 25825 30500 106 109 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove21 : Clear 22325 23200 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove22 : Clear 23200 24325 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove23 : Clear 24325 25575 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove24 : Clear 25575 26950 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove25 : Clear 26950 28325 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove26 : Clear 28325 29575 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove27 : Clear 29575 30500 110 113 23 23 920 :=
  cover mint4723_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove28 : Clear 22325 25700 79 99 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove29 : Clear 25700 30500 79 99 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove30 : Clear 22325 23950 100 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove31 : Clear 23950 26200 100 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove32 : Clear 26200 28825 100 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove33 : Clear 28825 30500 100 106 24 26 920 :=
  cover mint4626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove34 : Clear 22325 23950 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove35 : Clear 23950 25700 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove36 : Clear 25700 27450 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove37 : Clear 27450 28950 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove38 : Clear 28950 30075 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_277_partGrove39 : Clear 30075 30500 107 113 24 26 920 :=
  cover mint4826_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionGrove : Clear 22325 30500 79 113 22 26 920 :=
  (risk_split 22 (offset_split 96 (radius_split 25200 p94_277_partGrove0 p94_277_partGrove1) (offset_split 104 (radius_split 23325 p94_277_partGrove2 (radius_split 25075 p94_277_partGrove3 (radius_split 27950 p94_277_partGrove4 p94_277_partGrove5))) (offset_split 106 (radius_split 23325 p94_277_partGrove6 (radius_split 24575 p94_277_partGrove7 (radius_split 26450 p94_277_partGrove8 (radius_split 28950 p94_277_partGrove9 p94_277_partGrove10)))) (radius_split 23325 p94_277_partGrove11 (radius_split 24825 p94_277_partGrove12 (radius_split 26950 p94_277_partGrove13 (radius_split 29825 p94_277_partGrove14 p94_277_partGrove15))))))) (risk_split 23 (offset_split 94 p94_277_partGrove16 (offset_split 105 (radius_split 25075 p94_277_partGrove17 p94_277_partGrove18) (offset_split 109 (radius_split 25825 p94_277_partGrove19 p94_277_partGrove20) (radius_split 23200 p94_277_partGrove21 (radius_split 24325 p94_277_partGrove22 (radius_split 25575 p94_277_partGrove23 (radius_split 26950 p94_277_partGrove24 (radius_split 28325 p94_277_partGrove25 (radius_split 29575 p94_277_partGrove26 p94_277_partGrove27))))))))) (offset_split 99 (radius_split 25700 p94_277_partGrove28 p94_277_partGrove29) (offset_split 106 (radius_split 23950 p94_277_partGrove30 (radius_split 26200 p94_277_partGrove31 (radius_split 28825 p94_277_partGrove32 p94_277_partGrove33))) (radius_split 23950 p94_277_partGrove34 (radius_split 25700 p94_277_partGrove35 (radius_split 27450 p94_277_partGrove36 (radius_split 28950 p94_277_partGrove37 (radius_split 30075 p94_277_partGrove38 p94_277_partGrove39)))))))))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorHill -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_278_partHill0 : Clear 22325 25450 114 120 22 23 920 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill1 : Clear 25450 30500 114 120 22 23 920 :=
  cover mint5123_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill2 : Clear 22325 30500 121 125 22 23 920 :=
  cover mint5423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill3 : Clear 22325 25950 126 136 22 23 920 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill4 : Clear 25950 30500 126 136 22 23 920 :=
  cover mint5623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill5 : Clear 22325 24450 137 151 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill6 : Clear 24450 28450 137 151 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill7 : Clear 28450 30500 137 151 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill8 : Clear 22325 25950 114 125 24 26 920 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill9 : Clear 25950 30500 114 125 24 26 920 :=
  cover mint5126_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill10 : Clear 22325 30500 126 137 24 26 920 :=
  cover mint5626_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_278_partHill11 : Clear 22325 30500 138 151 24 26 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionHill : Clear 22325 30500 114 151 22 26 920 :=
  (risk_split 23 (offset_split 120 (radius_split 25450 p94_278_partHill0 p94_278_partHill1) (offset_split 125 p94_278_partHill2 (offset_split 136 (radius_split 25950 p94_278_partHill3 p94_278_partHill4) (radius_split 24450 p94_278_partHill5 (radius_split 28450 p94_278_partHill6 p94_278_partHill7))))) (offset_split 125 (radius_split 25950 p94_278_partHill8 p94_278_partHill9) (offset_split 137 p94_278_partHill10 p94_278_partHill11)))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorIsle -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_279_partIsle0 : Clear 22325 24075 152 153 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle1 : Clear 24075 26825 152 153 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle2 : Clear 26825 30500 152 153 22 23 920 :=
  cover mint6023_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle3 : Clear 22325 23700 154 173 22 23 920 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle4 : Clear 23700 25950 154 173 22 23 920 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle5 : Clear 25950 29325 154 173 22 23 920 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle6 : Clear 29325 30500 154 173 22 23 920 :=
  cover mint6923_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle7 : Clear 22325 22825 174 191 22 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle8 : Clear 22825 23700 174 191 22 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle9 : Clear 23700 25200 174 191 22 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle10 : Clear 25200 27700 174 191 22 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle11 : Clear 27700 30500 174 191 22 23 920 :=
  cover mint7823_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle12 : Clear 22325 30500 152 154 24 26 920 :=
  cover mint6026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle13 : Clear 22325 25575 155 181 24 26 920 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle14 : Clear 25575 30500 155 181 24 26 920 :=
  cover mint6926_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_279_partIsle15 : Clear 22325 30500 182 191 24 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionIsle : Clear 22325 30500 152 191 22 26 920 :=
  (risk_split 23 (offset_split 153 (radius_split 24075 p94_279_partIsle0 (radius_split 26825 p94_279_partIsle1 p94_279_partIsle2)) (offset_split 173 (radius_split 23700 p94_279_partIsle3 (radius_split 25950 p94_279_partIsle4 (radius_split 29325 p94_279_partIsle5 p94_279_partIsle6))) (radius_split 22825 p94_279_partIsle7 (radius_split 23700 p94_279_partIsle8 (radius_split 25200 p94_279_partIsle9 (radius_split 27700 p94_279_partIsle10 p94_279_partIsle11)))))) (offset_split 154 p94_279_partIsle12 (offset_split 181 (radius_split 25575 p94_279_partIsle13 p94_279_partIsle14) p94_279_partIsle15)))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorJet -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_280_partJet0 : Clear 24750 25125 192 208 22 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet1 : Clear 25125 25750 192 208 22 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet2 : Clear 25750 27000 192 208 22 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet3 : Clear 27000 29375 192 208 22 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet4 : Clear 29375 30500 192 208 22 23 920 :=
  cover mint8623_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet5 : Clear 24750 27500 192 201 24 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet6 : Clear 27500 30500 192 201 24 26 920 :=
  cover mint8026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_280_partJet7 : Clear 24750 30500 202 208 24 26 920 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionJet : Clear 24750 30500 192 208 22 26 920 :=
  (risk_split 23 (radius_split 25125 p94_280_partJet0 (radius_split 25750 p94_280_partJet1 (radius_split 27000 p94_280_partJet2 (radius_split 29375 p94_280_partJet3 p94_280_partJet4)))) (offset_split 201 (radius_split 27500 p94_280_partJet5 p94_280_partJet6) p94_280_partJet7))
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasSectorKnoll -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
set_option maxHeartbeats 54000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem p94_281_partKnoll0 : Clear 28000 29375 209 217 22 23 920 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_281_partKnoll1 : Clear 29375 30500 209 217 22 23 920 :=
  cover mint9423_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p94_281_partKnoll2 : Clear 28000 30500 209 217 24 26 920 :=
  cover mint9026_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sectionKnoll : Clear 28000 30500 209 217 22 26 920 :=
  (risk_split 23 (radius_split 29375 p94_281_partKnoll0 p94_281_partKnoll1) p94_281_partKnoll2)
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasBelow20 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Second.Risk27
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k b : ℕ} {r a q u m L β ξ c y v : ℝ}

namespace Tight.Short

theorem clear_up_to_191 : Clear 22325 30500 79 191 22 26 920 :=
  offset_split 113 sectionGrove (offset_split 151 sectionHill sectionIsle)

theorem outer_low (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p true s i j k m L β ξ c y v) : k < 22 := by
  by_cases ht : 60 ≤ s
  · exact late_low hp hr ht hj hk hn
  by_contra! hv
  obtain ⟨hl,hu,he,hg,ha,hb,ha',ha''⟩ := medium_position hp hr hs (by omega) hj hk hv hn
  have hij : j ≤ i := by omega
  by_cases hd : i-j ≤ 191
  · exact clear_up_to_191 hp hij hu hv (by omega) hg ha hb (by omega) hd hv (by omega) hn
  by_cases hm : i-j ≤ 208
  · exact sectionJet hp hij hu hv (by omega) hg (ha' (by omega)) hb (by omega) hm hv (by omega) hn
  exact sectionKnoll hp hij hu hv (by omega) hg (ha'' (by omega)) hb (by omega) he hv (by omega) hn

theorem outer_iff (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : 20 ≤ a) :
    R (p.fit T) u < 0.27 ↔ R (p.fit T) u < 0.22 := by
  refine ⟨fun hv => ?_,fun h => h.trans (by norm_num)⟩
  obtain ⟨s,i,j,k,hs,hl,hj,hh,_,_,_,_,_,_,_,hr,hn⟩ :=
    actual_outer ht hp hk hi ha ho hq hu hc hz hv
  have hv' : (k:ℝ) ≤ 21 := by
    exact_mod_cast Nat.le_of_lt_succ (outer_low hp hr hs (by omega) hl hn)
  have hx := hh.vCell.2
  unfold floorV at hx
  linarith only [hv',hx]

end Tight.Short

namespace Screen
def Below20 (p : Parameters) : Prop :=
  ∀ (s : Fin 40) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 5),
    Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem high_under20 (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k) :
    s < 40 := by
  by_contra! hs
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  have hz := Finset.mem_Ico.mp hg.2.2.1
  have hj := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans
    (le_trans (le_max_left _ _) hz.1)
  exact not_lt.mpr (above hp hg hn) (Tight.Short.outer_low hp (pack hg.2.1) hs hj (below hg) hh)

theorem remaining_iff_below20 (hp : p.σ=5) : Remaining p true ↔ Below20 p := by
  rw [remaining_iff_high hp]
  constructor
  · exact fun h s => h ⟨s.val,by omega⟩
  intro h s b i j k hg hn
  exact h ⟨s.val,high_under20 hp hg hn⟩ b i j k hg hn

end Screen
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

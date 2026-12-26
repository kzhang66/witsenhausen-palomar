/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Geometry
public import WitsBenchmark.V14NewRapidRows60Ray
public import WitsBenchmark.V14NewRapidRows60RayData

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Rows60Ray
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

theorem upper_j (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s) (hS : s < 80)
    (hn : Necessary p false s i j k m L β ξ c y w) : j ≤ 200 := by
  have he : ∀ t : Fin 80, Calc.Ray.stop t ≤ 201 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 201 := he ⟨s,hS⟩
  by_contra! hj
  exact stop_cell hp (late_stop s hs hS) hr (by omega) hn.cuts

theorem cap (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s) (hS : s < 80)
    (hd : j ≤ i) (hn : Necessary p false s i j k m L β ξ c y w) :
    250000*k + 625*((i-j)*(i-j)) < 5100^2 := by
  rcases le_or_gt j 180 with hj|hj
  · exact gate_cap hn.gate hj hd
  have hJ := upper_j hp hr hs hS hn
  have ht := late_zone s hs hS j (by omega) (by omega)
  by_contra! hx
  have he := Nat.cast_le (α:=ℝ) |>.mpr hx
  push_cast at he
  have hd' : ((i-j:ℕ):ℝ)/40 ≤ max (max (floorD i j) (-floorD i j-0.025)) 0 := by
    apply le_max_of_le_left
    apply le_max_of_le_left
    rw [Nat.cast_sub hd]
    unfold floorD node
    linarith
  have hu : 0.04*(Calc.pt 5100)^2 ≤ minPrice i j k := by
    unfold minPrice
    apply le_max_of_le_right
    have hg := pow_le_pow_left₀ (by positivity) hd' 2
    unfold floorV minEffort Calc.pt
    linarith only [he,hg]
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hh := (full_bill hp (by omega) hr ht hu).trans_le hy
  linarith only [hh,hn.trial,hn.nonneg]

theorem bounded_hit (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hS : s < 75) (hk : 27 ≤ k) (hK : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    123 ≤ j ∧ j ≤ 200 ∧ j+73 ≤ i ∧ i ≤ 416 ∧
      Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)) := by
  have hJ := upper_j hp hr hs (by omega) hn
  have hD := displacement hp hr hs hK hJ hn
  have hcap := cap hp hr hs (by omega) (by omega) hn
  obtain ⟨hj,hd,hi,he⟩ := real_width_hit hp hr hs hS hk hK hJ hcap hn
  exact ⟨hj,hJ,hd,hi,he⟩

theorem candidate_hit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ico (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u ∈ Ico (0.27:ℝ) 0.43) :
    ∃ s i j k y w, 60 ≤ s ∧ s < 75 ∧ 123 ≤ j ∧ j ≤ 200 ∧
      j+73 ≤ i ∧ i ≤ 416 ∧ 27 ≤ k ∧ k < 43 ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      Necessary p false s i j k 2.5 (maxLength (centerHi s)) 0.20 0 0.46 y w ∧
      Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)) := by
  obtain ⟨s,i,j,k,y,w,hs,_,_,hS,hh,_,hn⟩ :=
    late_grid ht hp hk hi ⟨ha.1,by linarith only [ha.2]⟩ ho hq hu hc
  have hK := risk_cell hh hv.1
  have hk' : k < 43 := by
    have hb := hh.vCell.1
    unfold floorV at hb
    exact_mod_cast (show (k:ℝ)<43 by linarith only [hv.2,hb])
  obtain ⟨hj,hJ,hz,he,hit⟩ := bounded_hit hp (.late hs) hs (hS ha.2) hK hk' hn
  exact ⟨s,i,j,k,y,w,hs,hS ha.2,hj,hJ,hz,he,hK,hk',hh,hn,hit⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60

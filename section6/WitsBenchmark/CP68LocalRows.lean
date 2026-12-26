/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP70Walk_T
public import WitsBenchmark.V14CP63Sweep

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near PacketEstimate
set_option maxHeartbeats 16000000
set_option maxRecDepth 52000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a : ℝ}

/-- The row statements supplied by the first pass, the tail and the second pass.
Their historical providers are first_risk_only, Below.risk75 and second_clear. -/
structure LocalRows (p : Parameters) : Prop where
  first : ∀ {s i j k : ℕ} {m L β ξ c y v : ℝ}, RowCode s m L β ξ c →
    (j,i,k) ∈ cells s true → Necessary p false s i j k m L β ξ c y v →
    k < 27 → TestOne i j k
  late : ∀ {s i j k : ℕ} {m L β ξ c y v : ℝ}, RowCode s m L β ξ c →
    75 ≤ s → Necessary p false s i j k m L β ξ c y v → k < 27
  second : Remaining p true

/-- Without the expensive alternative all first departures pass.
The late rows enter only when the center exceeds 28.75. -/
theorem exterior_of_local_rows (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hl : Location.Located (R (p.fit T))) (hx : LocalRows p)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (hnx : ¬ Expensive T (R (p.fit T)) r a) :
    ExteriorTests T (R (p.fit T)) r a := by
  have hk' : p.k^2=0.04 := by rw [hk]; norm_num
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have row := row_code hb h₄ h₆
  have hm := hl.vertex a hi.center
  refine ⟨Calc.limit_verified ht hk hp hi ha,?_,?_⟩
  · intro L q hq hq' hu hr hd u hc
    have ho := candidate_reach ht hk' hi hu hr hd
    have hq'' := hq'.trans_le hu
    obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hq''
    have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hq'' hc hh
      (next:=false) (by simp)
    refine passes hh hg (hx.first row (active_cell ht hi.risk hq hc hh hn) hn ?_)
    rcases le_or_gt a 28.75 with h|h
    · have hv : R (p.fit T) u < 0.27 := lt_of_not_ge fun hv =>
        hnx ⟨h,hi,L,q,hq,hq',hu,hr,hd,ho,u,hc,hv⟩
      have hw := hh.vCell.1
      unfold floorV at hw
      exact_mod_cast (show (k:ℝ) < 27 by linarith only [hw,hv])
    have hs' : 75 ≤ s := by
      have hw := he.2
      unfold centerHi centerLo at hw
      have hy : (74:ℝ) < s := by linarith only [h,hw]
      exact_mod_cast (show 74 < s by exact_mod_cast hy)
    exact hx.late row hs' hn
  intro L q hq hq' hu hr hd hf _
  have ho := candidate_reach ht hk' hi hu hr hd
  have hq'' := hq'.trans_le hu
  have hc := actual_candidate ht hk' hi hr hd
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hq''
  have hn (next : Bool) := necessary (next:=next) ht hp hk hi ho hs he hb h₆ hm hq hq'' hc hh
  have hn₀ := hn false (by simp)
  have hcell := active_cell ht hi.risk hq hc hh hn₀
  have hk₀ : k < 27 := by
    have hw := hh.vCell.1
    unfold floorV at hw
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hw,(hf _ hc).2.2.2])
  exact second_pass he hh (eliminate hx.second (hn true (fun _ => hf)) row hcell
    (fun _ => hx.first row hcell hn₀ hk₀))

theorem start_of_local_rows (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hl : Location.Located (R (p.fit T))) (hx : LocalRows p)
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r) :
    LocalStart T (R (p.fit T)) := by
  intro r a hi ha
  by_cases hh : Expensive T (R (p.fit T)) r a
  · exact Or.inr hh
  exact Or.inl (propagate ht hp (by rw [hk];norm_num) hj ha hi
    (exterior_of_local_rows ht hp hk hl hx hi ha hh))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end

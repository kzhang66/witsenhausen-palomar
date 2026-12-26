/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot027_T
public import WitsBenchmark.V14CP94Depot028_T
public import WitsBenchmark.V14CP94Depot030
public import WitsBenchmark.V14CP94Depot031

@[expose] public section

/- V14NewAtlasRiskOnly -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open Tight Tight.Short GateCount
set_option maxHeartbeats 42000000
set_option maxRecDepth 44000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y v : ℝ}

open Gain.Rapid Gain.Rapid.FareGrid
theorem short_block (hp : p.σ=5) : TableShortBlock94 p := by
  intro s hs i j k _ hk hj hu hi hl hg hv m L β ξ c hr _ y v hn
  obtain ⟨h₀,h20,h21,h22,h23,h24,h25,h26⟩ := short_profile hp hr hs hj hu hi hl hg hv hn
  interval_cases k
  · obtain ⟨he,hd,hw⟩ := h20 rfl
    exact strike2174 hp fare20_ok rfl hs he hu hd (by omega) hw hn
  · obtain ⟨he,hd,hw⟩ := h21 rfl
    exact strike2272 hp fare21_ok rfl hs he hu hd (by omega) hw hn
  · obtain ⟨he,hd,hw⟩ := h22 rfl
    exact strike2370 hp fare22_ok rfl hs he hu hd (by omega) hw hn
  · obtain ⟨he,hd,hw⟩ := h23 rfl
    exact strike2468 hp fare23_ok rfl hs he hu hd (by omega) hw hn
  · obtain ⟨he,hd,hw⟩ := h24 rfl
    exact strike2566 hp fare24_ok rfl hs he hu hd (by omega) hw hn
  · obtain ⟨he,hd,hw⟩ := h25 rfl
    exact strike2663 hp fare25_ok rfl hs he hu hd (by omega) hw hn
  · obtain ⟨he,hd,hw⟩ := h26 rfl
    by_cases h : i ≤ j+67
    · exact strike2761 hp fare26_ok rfl hs he hu hd h hw hn
    exact strike2768 hp fare26_ok rfl hs he hu (by omega) (by omega) hw hn

theorem first_risk_only (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hm : (j,i,k) ∈ cells s true) (hn : Necessary p false s i j k m L β ξ c y v) :
    TestOne i j k ↔ k < 27 := by
  rw [first_reduced hp hr hm hn]
  refine ⟨And.left,fun hk => ⟨hk,?_⟩⟩
  by_contra! hd
  have hj := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans (first_possible hm)
  have hlv : levy i ≤ k := (Finset.mem_filter.mp hm).2.2.2 rfl
  have he : ¬ Tight.Short.Sector s m := fun h => (not_le_of_gt hd) (sector_position hp hr h hj hk hn).1
  have hs' : s < 25 := lt_of_not_ge fun h => he (Or.inl h)
  obtain ⟨⟨hj',hl,hg,hL⟩,_⟩ := clearance_position hp hr hj hk hlv hn
  have hu : j ≤ 143 := (Entry30.rectangle hj hk hn (by omega)).2
  exact short_block hp s hs' i j k hm hk hj' hu hl hd hg hL m L β ξ c hr he y v hn

def Risk87 (p : Parameters) : Prop :=
  ∀ s < 87, ∀ i j k : ℕ, (j,i,k) ∈ cells s true → 27 ≤ k →
    ∀ m L β ξ c, RowCode s m L β ξ c →
    ∀ y v, ¬ Necessary p false s i j k m L β ξ c y v

theorem remaining_iff_risk87 (hp : p.σ=5) :
    Remaining p false ↔ Risk87 p := by
  rw [Below.remaining_iff_before87 hp]
  constructor
  · intro h s hs i j k hm hk
    exact h s hs i j k hm (fun hf => (not_lt_of_ge hk) hf.2.2.2.2)
  intro h s hs i j k hm hx m L β ξ c hr y v hn
  rcases lt_or_ge k 27 with hk|hk
  · exact hx ((first_exact i j k).mpr ((first_risk_only hp hr hm hn).mpr hk))
  exact h s hs i j k hm hk m L β ξ c hr y v hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingEntryODE
public import WitsBenchmark.V14SavingEntry
public import WitsBenchmark.V14GeoPosition

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

variable {q i j : ℝ}
open PacketEstimate

theorem space_lower {i : ℤ} (hm : Geo.Locations f) (he : Geo.Exterior f T a b r)
    (c : EntryGrid a q D V i j α k) : space i ≤ b-a := by
  obtain ⟨h₁,h₂,h₃⟩ := hm.bounds a b he.incoming.next
  obtain ⟨ha,hb⟩ := c.a_mem
  unfold space
  have hh (t : ℤ) (h : (i:ℝ) < t) : (i:ℝ)+1 ≤ t := by
    have ht : i < t := by exact_mod_cast h
    exact_mod_cast (show i+1 ≤ t by omega)
  split
  · rename_i hi
    have := hh 12 (by norm_num;assumption)
    norm_num at this
    by_cases h : a ≤ 5.20
    · exact (h₁ ⟨he.start.1,h⟩).le
    · linarith
  split
  · rename_i hi
    have := hh 25 (by norm_num;assumption)
    norm_num at this
    by_cases h : a ≤ 5.20
    · linarith only [h₁ ⟨he.start.1,h⟩]
    · linarith only [h₂ ⟨by linarith,by linarith⟩]
  split
  · rename_i hi
    have := hh 40 (by norm_num;assumption)
    norm_num at this
    rcases le_or_gt a 6.52 with h|h
    · linarith only [h₂ ⟨by linarith,h⟩]
    linarith only [h₃ ⟨h,by linarith⟩]
  linarith only [he.spacing.1]

structure Screen (i j α k : ℝ) : Prop where
  prices : retained j α k
  width : minWidth i j α < 0.972
  slope : (0.35-k/100-0.01)*freq*sin (freq*minWidth i j α) ≤
    0.08*((α+1)/40)*cos (freq*minWidth i j α)
  near : limit i j α ≤ 11.40 → lowRisk k α < 0.16
  mid : limit i j α ≤ 11.80 → lowRisk k α < 0.17
  far : limit i j α ≤ 12.92 → lowRisk k α < 0.22

theorem select_cell (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Geo.Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hm : Geo.Locations (R (p.fit T))) (hn : Location.Located (R (p.fit T))) :
    ∃ i j α k : ℤ,
      EntryGrid a (r-a) (T r-r) (R (p.fit T) (T r)) i j α k ∧ Screen i j α k := by
  obtain ⟨_,hl,hu,_,hw,hx,hy⟩ := first_input ht hk hj he hr hs
  have hp : EntryPoint a (r-a) (T r-r) (R (p.fit T) (T r)) :=
    ⟨he.start,he.distance,he.positive,by rw [show r-a+(T r-r)=T r-a by ring]; exact he.displacement,
      ⟨R_nn _ _,he.risk⟩,hl,hu⟩
  obtain ⟨i,j,α,k,c⟩ := entry_grid hp
  have hd := space_lower (i:=i) hm he c
  have hw₀ := he.incoming.length.1.le
  obtain ⟨h₁,h₂,h₃⟩ := entry_width c hw₀ hw.le (by linarith only [hd])
  have hb : |b| < limit i j α := by
    rw [abs_of_pos (by linarith only [he.start.1,he.spacing.1] : 0 < b)]
    linarith only [h₃]
  have h₄ := minimum_risk hp c hx
  obtain ⟨ht₁,ht₂,ht₃⟩ := hn.vertex b he.incoming.next.2.1
  exact ⟨i,j,α,k,c,entry_retain hp c,h₂,minimum_test hp c hw₀ hw.le h₁ hy,
    fun h => h₄.trans_lt (ht₁ (hb.le.trans h)),fun h => h₄.trans_lt (ht₂ (hb.le.trans h)),
    fun h => h₄.trans_lt (ht₃ (hb.le.trans h))⟩

end Wits.Gaussian.V14.Saving

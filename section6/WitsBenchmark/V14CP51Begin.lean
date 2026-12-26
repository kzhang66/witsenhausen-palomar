/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP50Grid

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CP50Entry
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near GateCount
set_option maxHeartbeats 22000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {next : Bool} {m L β ξ c y v : ℝ}

theorem locate (hb : b ∈ bands s) : ∃ a ≤ s, intercept a = intercept s ∧ Covered a b := by
  unfold bands at hb
  split at hb
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    by_cases hs : s < 5
    · refine ⟨0,by omega,by unfold intercept;split_ifs <;> omega,?_⟩
      rcases hb with rfl|rfl|rfl
      · exact front0_5
      · exact front0_7
      · exact front0_10
    by_cases h : s < 7
    · refine ⟨5,by omega,by unfold intercept;split_ifs <;> omega,?_⟩
      rcases hb with rfl|rfl|rfl
      · exact front5_5
      · exact front5_7
      · exact front5_10
    refine ⟨7,by omega,by unfold intercept;split_ifs <;> omega,?_⟩
    rcases hb with rfl|rfl|rfl
    · exact front7_5
    · exact front7_7
    · exact front7_10
  split at hb
  · simp only [List.mem_singleton] at hb
    subst b
    exact ⟨40,by omega,by unfold intercept;split_ifs <;> omega,front40_6⟩
  simp only [List.mem_singleton] at hb
  subst b
  exact ⟨60,by omega,by unfold intercept;split_ifs <;> omega,front60_8⟩

theorem bound (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hk : 27 ≤ k)
    (hn : Necessary p next s i j k m L β ξ c y v) : 101 ≤ j := by
  by_contra! hx
  have hj : j ≤ 100 := by omega
  have hu := (cutoff hj hk hn).1
  have hi : 111 ≤ i := by
    by_contra! h
    have hh := Rows60.first_ten (by omega) hn
    omega
  obtain ⟨b,hb,rfl,rfl,rfl,rfl,rfl⟩ := unpack hr
  obtain ⟨a,ha,he,hv⟩ := locate hb
  exact long hp ha he hi hj hk hv hn

variable {T : ℝ → ℝ} {r a q u : ℝ}
theorem advance (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : 0.27 ≤ R (p.fit T) u) : 2.525 ≤ q := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm
    hq hu hc hh (next:=false) (by simp)
  have hx := hh.vCell.2
  unfold floorV at hx
  have hk' : 27 ≤ k := Nat.succ_le_of_lt (show 26 < k by
    exact_mod_cast (show (26:ℝ) < k by linarith only [hx,hv]))
  have hj : (101:ℝ) ≤ j := by exact_mod_cast bound hp (row_code hb h₄ h₆) hk' hn
  have hl := hh.qCell.1
  unfold node at hl
  linarith only [hl,hj]


theorem short_clear (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (h : q < 2.525) :
    ∀ u, Candidate T (R (p.fit T)) a q u → R (p.fit T) u < 0.27 :=
  fun _ hc => lt_of_not_ge (fun hv => (not_le_of_gt h) (advance ht hp hk hi ha hm ho hq hu hc hv))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CP50Entry

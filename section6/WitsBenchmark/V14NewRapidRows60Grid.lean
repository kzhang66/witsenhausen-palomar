/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP45Trace_M
public import WitsBenchmark.V14NewRapidRows60FromGate

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 10000000
set_option maxRecDepth 36000
set_option Elab.async false

variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w D V q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

/-- The final center band fixes all five real parameters, including its weight.
Use the right cell at 25, the last cell at 41. -/
theorem late_grid (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    ∃ s i j k y w, 60 ≤ s ∧ s < 124 ∧ a ∈ Icc (centerLo s) (centerHi s) ∧
      (a < 28.75 → s < 75) ∧ TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      gapFloor i j ≤ u-leftSignal T (a+q) ∧
      Necessary p false s i j k 2.5 (maxLength (centerHi s)) 0.20 0 0.46 y w := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [ha.1] : 10 ≤ a) ha.2
  have hs' : 60 ≤ s := le_of_not_gt (fun h => not_lt_of_ge ha.1 (h₆.mp h))
  have hs75 (ha' : a < 28.75) : s < 75 := by
    have hh := he.1
    unfold centerLo at hh
    exact_mod_cast (show (s:ℝ)<75 by linarith only [hh,ha'])
  obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hm : Marked.ThreeBounds (R (p.fit T)) a := by
    exact ⟨fun h => by linarith only [h,ha.1,le_abs_self a],
      fun h => by linarith only [h,ha.1,le_abs_self a],fun _ => hi.risk⟩
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  refine ⟨s,i,j,k,(∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q))),
    Packet.L p.source (Iic (a+q)) T (p.fit T),hs',hs,he,hs75,hh,hg,?_⟩
  cases row_code hb h₄ h₆ <;> first | omega | exact hn

theorem risk_cell (hh : TieBox i j k q D V) (hv : 0.27 ≤ V) : 27 ≤ k := by
  have hu := hh.vCell.2
  unfold floorV at hu
  have : 26 < k := by exact_mod_cast (show (26:ℝ)<k by linarith only [hu,hv])
  omega

theorem small_cell (hh : TieBox i j k q D V) (hq : q < 4.5)
    (hd : 0.25 ≤ D) (hv : V < 0.42) : j ≤ 179 ∧ j+10 ≤ i ∧ k < 42 := by
  have h₁ := hh.qCell.1
  have h₂ := hh.dCell.2
  have h₃ := hh.vCell.1
  unfold floorD node at h₂
  unfold node at h₁
  unfold floorV at h₃
  have hj : j < 180 := by exact_mod_cast (show (j:ℝ) < 180 by linarith only [h₁,hq])
  have hi : j+9 < i := by exact_mod_cast (show (j:ℝ)+9 < i by linarith only [h₂,hd])
  have hk : k < 42 := by exact_mod_cast (show (k:ℝ) < 42 by linarith only [h₃,hv])
  omega

/-- The price gate alone supplies the quadratic cap through j=180. -/
theorem gate_cap (hg : priceGate i j k) (hj : j ≤ 180) (hd : j ≤ i) :
    250000*k + 625*((i-j)*(i-j)) < 5100^2 := by
  have h₁ := (exact_price hg hd).1
  have h₂ := Nat.mul_le_mul (show j+1 ≤ 181 by omega) (show j+1 ≤ 181 by omega)
  omega

/-- For larger offsets the real expense gives a second way to pay the same cap. -/
theorem real_cap (hh : TieBox i j k q D V) (hd : j ≤ i)
    (hc : V + 0.04*D^2 < 1.0404) :
    250000*k + 625*((i-j)*(i-j)) < 5100^2 := by
  have h₁ := hh.vCell.1
  have h₂ := hh.dCell.1
  unfold floorV at h₁
  unfold floorD node at h₂
  have h₃ : ((i-j:ℕ):ℝ)/40 ≤ D := by
    rw [Nat.cast_sub hd]
    linarith only [h₂]
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  exact_mod_cast (show 250000*(k:ℝ) + 625*(((i-j:ℕ):ℝ)*((i-j:ℕ):ℝ)) < 5100^2 by
    linarith only [hc,h₁,h₄])

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInSlope219
public import WitsBenchmark.PracInSlope225
public import WitsBenchmark.PracInSlope235
public import WitsBenchmark.PracInSlope246

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Parameters Trace
variable {p : Parameters} {T : ℝ → ℝ} {r : ℝ}

theorem stop_row3 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (1.9:ℝ) 5.9)
    (hv : R (p.fit T) (T r) ≤ 0.27) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.42089 0.444 := by
  obtain ⟨hl,hu⟩ := hd
  by_cases h0 : T r-r ≤ 2.5
  · exact slope219 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  by_cases h1 : T r-r ≤ 3.5
  · exact slope225 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  by_cases h2 : T r-r ≤ 4.6
  · exact slope235 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  exact slope246 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj

theorem continuation_row3 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) :
    r ∈ Icc (12.4:ℝ) 72 → T r-r ∈ Icc (1.9:ℝ) 5.9 →
      R (p.fit T) (T r) ≤ 0.27 → 4.2 ≤ T r-leftSignal T r →
      Joins T (R (p.fit T)) r 0.087 0.096 0.444 := by
  intro hr hd hv hj
  exact rising_join ht hk (by linarith only [hd.1]) (by linarith only [hv])
    trace_rows.2.2 (stop_row3 ht hp hk hr hd hv hj)

end Wits.Gaussian.Local.Low.Incoming

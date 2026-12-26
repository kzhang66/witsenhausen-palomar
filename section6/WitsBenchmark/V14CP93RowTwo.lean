/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCover115
public import WitsBenchmark.BWCover125
public import WitsBenchmark.BWCover135
public import WitsBenchmark.BWCover146

@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Parameters Trace Fast20.Outer
variable {p : Parameters} {T : ℝ → ℝ} {r : ℝ}

theorem stop_row2 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (1.5:ℝ) 6.1)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.50850 0.396 := by
  obtain ⟨hl,hu⟩ := hd
  by_cases h0 : T r-r ≤ 2.5
  · exact slope115 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  by_cases h1 : T r-r ≤ 3.5
  · exact slope125 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  by_cases h2 : T r-r ≤ 4.6
  · exact slope135 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj
  exact slope146 ht hp hk hr ⟨by linarith,by linarith⟩ hv hj

theorem continuation_row2 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) :
    r ∈ Icc (12.4:ℝ) 72 → T r-r ∈ Icc (1.5:ℝ) 6.1 →
      R (p.fit T) (T r) ≤ 0.24 → 4.2 ≤ T r-leftSignal T r →
      Joins T (R (p.fit T)) r 0.074 0.080 0.396 := by
  intro hr hd hv hj
  exact rising_join ht hk (by linarith only [hd.1]) (by linarith only [hv])
    trace_rows.2.1 (stop_row2 ht hp hk hr hd hv hj)

end Wits.Gaussian.Local.Low.Incoming
end

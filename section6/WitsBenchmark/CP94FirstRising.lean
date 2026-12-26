/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP91First
public import WitsBenchmark.BWEntry20
public import WitsBenchmark.BWEntry30

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Parameters Local Local.Low Trace Packet PacketEstimate
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}

theorem verified_first_rising (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2) :
    FirstRising T (R (p.fit T)) := by
  have h2 : p.k^2=0.04 := by rw [hk];norm_num
  intro r hr hd hv hj
  have hR : r ∈ Icc (6.4:ℝ) 72 :=
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have hJ : 5 ≤ T r-leftSignal T r := by linarith only [hj]
  rcases le_or_gt (T r-r) 2.5 with h|h
  · exact Incoming.Fast20.slope20 ht hp h2 hR ⟨by linarith only [hd.1],h⟩ hv.le hJ
  rcases le_or_gt (T r-r) 3.0 with h'|h'
  · exact Incoming.slope25 ht hp h2 hR ⟨h.le,h'⟩ hv.le hJ
  rcases le_or_gt (T r-r) 3.9 with h''|h''
  · exact Incoming.Sharp.slope30 ht hp h2 hR ⟨h'.le,h''⟩ hv.le hJ
  exact Incoming.Sharp.slope39 ht hp h2 hR ⟨h''.le,by linarith only [hd.2]⟩ hv.le hJ

theorem first_from_table (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hn : Location.Located (R (p.fit T))) (hcore : MainAndOuter (R (p.fit T)) T)
    (h₀ : Opening.Entire p) : FirstExterior T (R (p.fit T)) :=
  first_from_charges ht hp hk hn hcore h₀ (verified_first_rising ht hp hk)

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
end

open Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingStart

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

open PacketEstimate

def JoinOne (T f : ℝ → ℝ) (r : ℝ) : Prop :=
  r ∈ Icc (6.4:ℝ) 72 → T r-r ∈ Icc (1.5:ℝ) 6.1 →
    f (T r) ≤ 0.24 → 5 ≤ T r-leftSignal T r →
    Incoming.Joins T f r 0.093 0.103 0.483

theorem same_center (hf : Forced f) (hb : Center f b) (hu : u ∈ basin f b)
    (hc : Center f x) (hx : u ∈ basin f x) : x = b := by
  have hz : x ∈ basin f b := by
    unfold basin at *
    rw [connectedComponentIn_eq hu,← connectedComponentIn_eq hx]
    exact mem_connectedComponentIn hc.1
  exact (hf.grad b).injOn hz (mem_connectedComponentIn hb.1) (hc.2.trans hb.2.symm)

def Entered (f T : ℝ → ℝ) (a b r : ℝ) :=
  r-a ∈ Ioo (2.45:ℝ) 4.15 ∧ T r-r ∈ Ioo (1.9:ℝ) 4.33 ∧
    5.075 < T r-leftSignal T r ∧ f (T r) < 0.24 ∧
    b-T r < 0.103*(T r-r) ∧ f b < 0.22 ∧ b-r ∈ Ioo (1.9:ℝ) 4.78 ∧
    TraceProfile f r (T r) b 0.093 0.103

theorem arrival (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Geo.Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hm : b < 12.92 → R (p.fit T) b < 0.22)
    (hit : EntryTests a (r-a) (T r-r) (R (p.fit T) (T r)))
    (hc : JoinOne T (R (p.fit T)) r) : Entered (R (p.fit T)) T a b r := by
  obtain ⟨_,hl,hu,hw,_⟩ := first_input ht hk hj he hr hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := entry_shape he.start.1 he.positive he.displacement.2 hl hu (R_nn _ _) hw hit
  obtain ⟨_,hq,hv,he'⟩ := hit
  obtain ⟨c,_,hp,_⟩ := hc ⟨by linarith,by linarith only [he.start.2,he.distance.2]⟩
    ⟨by linarith,by linarith⟩ hv.le (by linarith)
  have hcb := same_center (actual ht) he.incoming.next.2.1 he.incoming.member hp.1 hp.2.1
  subst c
  have hw' := (div_lt_iff₀ he.positive).mp hp.2.2.2.2.2.2.2.2
  have hh : R (p.fit T) b < 0.22 := by
    rcases lt_or_ge b 12.92 with h|h
    · exact hm h
    exact he.incoming.lower.trans (he' (by linarith))
  exact ⟨⟨hq,he.distance.2⟩,⟨h₃,h₄⟩,h₂,hv,hw',hh,⟨by linarith only [hp.2.2.1,h₃],
    by linarith only [hw',h₄]⟩,hp⟩

end Wits.Gaussian.V14.Saving

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingReject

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

open PacketEstimate Hard.Price

def Direct (f T : ℝ → ℝ) (a r : ℝ) := ∀ i j α k : ℤ,
    EntryGrid a (r-a) (T r-r) (f (T r)) i j α k →
    Screen i j α k → scrutinize i j α k →
    ∃ n < 11963, Matches n a (r-a) (T r-r) (f (T r))

theorem screened (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Geo.Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hm : Geo.Locations (R (p.fit T))) (hn : Location.Located (R (p.fit T)))
    (hc : JoinOne T (R (p.fit T)) r)
    (hd : Direct (R (p.fit T)) T a r)
    (h₁ : ∀ n < 11963, TraceCap n) (h₂ : ∀ n < 11963, KnotCap p n) :
    Entered (R (p.fit T)) T a b r ∧ b < 19.70 := by
  have hv : b < 12.92 → R (p.fit T) b < 0.22 := by
    intro h
    apply (hn.vertex b he.incoming.next.2.1).2.2
    rw [abs_of_pos (by linarith only [he.start.1,he.spacing.1] : 0 < b)]
    exact h.le
  obtain ⟨i,j,α,k,c,cs⟩ := select_cell ht hk hj he hr hs hm hn
  have ht' : ¬scrutinize i j α k := by
    intro h
    obtain ⟨n,hN,hc'⟩ := hd i j α k c cs h
    exact reject hN ht hp hk he hr hj.cut.2 hc' (h₁ _ hN) (h₂ _ hN)
  have hv' := arrival ht hk hj he hr hs hv (entry_test c ht') hc
  exact ⟨hv',by linarith only [he.start.2,he.spacing.2]⟩

end Wits.Gaussian.V14.Saving

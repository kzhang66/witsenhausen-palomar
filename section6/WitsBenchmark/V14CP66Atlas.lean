/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP57Reduction
public import WitsBenchmark.V14NewRapidRows34Upper32
public import WitsBenchmark.V14CP64Sweep

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Bound66
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 10000000
set_option maxRecDepth 55000
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {r a q u : ℝ}

/-- Explicit remaining search domain. The original prices and first-departure
conditions are retained. No branch restriction is postulated in the forward proof. -/
def Residual (T f : ℝ → ℝ) (r a : ℝ) : Prop :=
  a ∈ Ioo (10.134:ℝ) 20 ∧ IncomingData T f r a ∧
  ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
    NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
    q ∈ Ico (2.725:ℝ) 4.55 ∧
    ∃ u, Candidate T f a q u ∧ f u ∈ Ico (0.27:ℝ) 0.70 ∧
      u-(a+q) ∈ Ico (0.1:ℝ) 4.15 ∧ 4.025 ≤ u-a ∧
      3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008 ∧
      (18.5 ≤ a → f u < 0.32) ∧
      Candidate T f a q (T (a+q)) ∧
      (u=T (a+q) ∨ (u < T (a+q) ∧ 0.35 ≤ f u ∧ f (T (a+q)) < f u ∧
        (f (T (a+q)) ≤ 0.27 → 0.234 < T (a+q)-u ∧ 1.417 < T (a+q)-(a+q)) ∧
        (f (T (a+q)) ≤ 0.22 → 0.374 < T (a+q)-u ∧ 1.805 < T (a+q)-(a+q))))

theorem residual_back (h : Residual T f r a) : Rows60.AtlasExpensive T f r a := by
  obtain ⟨ha,hi,L,q,hq,hl,hg,hN,hF,ho,_,u,hc,hv,_⟩ := h
  exact ⟨by linarith only [ha.2],hi,L,q,hq,hl,hg,hN,hF,ho,u,hc,hv.1⟩

theorem residual_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hm : IncomingData T (R (p.fit T)) r a → Marked.ThreeBounds (R (p.fit T)) a) :
    Rows60.AtlasExpensive T (R (p.fit T)) r a ↔ Residual T (R (p.fit T)) r a := by
  refine ⟨?_,residual_back⟩
  rintro ⟨ha,hi,L,q,hq,hl,hg,hN,hF,ho,u,hc,hv⟩
  have hu := hl.trans_le hg
  rcases expensive_regions ht hp hk hi ha ho hq hu (hm hi) hc hv with h|h
  · exact False.elim (not_lt_of_ge hv (Rows40.actual27 ht hp hk hi ⟨h.1.1,ha⟩ ho hq hu hc))
  obtain ⟨he,_,_,hD,hd,hg',hder,hR,hc',hrest⟩ := h
  have hQ := (advance2725 ht hp hk hi ha ho hq hu (hm hi) hc hv).2.1
  have hlower : 18.5 ≤ a → R (p.fit T) u < 0.32 :=
    fun hx => Rows34.actual32 ht hp hk hi ⟨hx,ha⟩ ho hq hu hc
  exact ⟨⟨hi.first,he⟩,hi,L,q,hq,hl,hg,hN,hF,ho,hQ,u,hc,hR,hD,hd,hg',hder,hlower,hc',hrest⟩

theorem residual_above (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (ha : 11.80 < a) :
    Rows60.AtlasExpensive T (R (p.fit T)) r a ↔ Residual T (R (p.fit T)) r a := by
  apply residual_of_marks ht hp hk
  intro hi
  exact ⟨fun h => by linarith only [h,ha,le_abs_self a],
    fun h => by linarith only [h,ha,le_abs_self a],fun _ => hi.risk⟩

open Location Marked
theorem residual_by_e5
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (he : Location.Located (R (p.fit T))) :
    Rows60.AtlasExpensive T (R (p.fit T)) r a ↔ Residual T (R (p.fit T)) r a :=
  residual_of_marks ht hp hk fun hi => he.vertex a hi.center
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Bound66

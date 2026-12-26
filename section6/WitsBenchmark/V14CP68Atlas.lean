/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP66Atlas
public import WitsBenchmark.BWCP67Outer
public import WitsBenchmark.V14CP65Move

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Bound68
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
      u-(a+q) ∈ Ico (0.1:ℝ) 4.15 ∧ 4.11 < u-a ∧
      3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008 ∧
      (18.5 ≤ a → f u < 0.32 ∧ u=T (a+q)) ∧
      (14.75 ≤ a → 2.825 < q ∧ (16 ≤ a → 2.875 < q) ∧
        (17.5 ≤ a → 2.925 < q) ∧ (18.5 ≤ a → 2.95 < q)) ∧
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
  intro h
  obtain ⟨ha,hi,L,q,hq,hl,hg,hN,hF,ho,hQ,u,hc,hR,hD,hd,hg',hder,hlower,hc',hrest⟩ :=
    (Bound66.residual_of_marks ht hp hk hm).mp h
  have h₁ := CutBills.Fine.Credit.Flat.displacement ht hp hk hi ho hc ha.2 (hm hi)
    hR.2 hd hg' ⟨by linarith only [hQ.1],hQ.2⟩
  have h₂ : 18.5 ≤ a → R (p.fit T) u < 0.32 ∧ u=T (a+q) := by
    intro hx
    refine ⟨hlower hx,?_⟩
    rcases hrest with h|h
    · exact h
    linarith only [h.2.1,hlower hx]
  exact ⟨ha,hi,L,q,hq,hl,hg,hN,hF,ho,hQ,u,hc,hR,hD,h₁,hg',hder,h₂,
    fun hx => CutBills.Fine.Credit.Weighted.late_limits ht hp hk hi ho ha.2 hx hQ.1 hc hd hR.1,
    hc',hrest⟩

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
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Bound68

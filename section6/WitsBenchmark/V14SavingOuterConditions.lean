/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterStops
public import WitsBenchmark.V14SavingOuterTieEffort
public import WitsBenchmark.V14SavingOuterTieBetter
public import WitsBenchmark.V14SavingOuterTieTables

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 3000000
variable {p : Parameters} {T : ℝ → ℝ} {r a q u m L β ξ c : ℝ} {s i j k : ℕ}

/-- The cost and the debit are eliminated by comparing *both* with the
    same bill. Saving and gain witnesses may be chosen independently. -/
def GainLimit (p : Parameters) (lo hi d g v V : ℝ) (B : ℕ → ℝ) : Prop :=
  3.5 ≤ g → g ≤ 10.4 →
  ∀ (t l : ℝ), 0.025 ≤ t → t ≤ 1 → 1/16 < l → Real.exp (-2.74*t) < l → l ≤ 1 →
  ∀ P W : ℕ → ℝ,
    (∀ n < 2000, ∀ z ∈ Ioc (Saving.node n) (Saving.node (n+1)), φ 0 z ≤ P n) →
    (∀ n < 2000, Saving.WCell g V l t n (W n)) →
    (1-l)*v-(Saving.upperMass P W+1/10^6*t)-0.08*t*(d-(25*dens p hi/tail p hi-hi))-
      0.04*t^2-Saving.Aupper p lo V B ≤ 0

def SavingLimit (p : Parameters) (next : Bool) (lo hi d D g v V y : ℝ) : Prop :=
  0 ≤ d → D ≤ 32 → (next → V ≤ 0.35) →
  ∀ B : ℕ → ℤ,
    (∀ n < 800, ∃ t > 0, (B n:ℝ)/10^9 ≤ entryFloor next V d D t n) →
    let U := savedCeil next V d B
    v + trunk p lo hi d D - Saving.Aupper p lo V U ≤ y ∧
      GainLimit p lo hi D g v V U

/-- The Bool guard is the only route to the improved price and slope. -/
theorem saving_limit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Opt 0.04 (R (p.fit T)) r u)
    {lo hi d D g v V : ℝ} {next : Bool}
    (hr : r ∈ Icc lo hi) (hd : u-r ∈ Icc d D)
    (hv : R (p.fit T) u ∈ Icc v V) (hg : g ≤ u-leftSignal T r)
    (hm : next → SecondData T (R (p.fit T)) r u) :
    SavingLimit p next lo hi d D g v V
      (∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi r)) := by
  intro hn hu hV B hB
  have hkn := fun n (hn' : n ≤ 320) =>
    knot_cap ht hk ho hv.2 hn hd (next:=next) (fun h => ⟨hm h,hV h⟩) B hB hn'
  refine ⟨from_savings ht hp hk ho hr hd hn hu hr.1 hv.1 hv.2 _ hkn,?_⟩
  intro hg₁ hg₂ t l ht₁ ht₂ hl₀ hl₁ hl₂ P W hP hW
  have hopt : Opt (p.k^2) (R (p.fit T)) r u := by rwa [hk]
  exact Saving.finite_gain ht hp hk hopt hg hg₁ hg₂ hr.1 hr.2 (hn.trans hd.1)
    hd.2 hu hv.1 hv.2 ht₁ ht₂ hl₀ hl₁ hl₂ _ P W hP hW hkn

/-- Numerical restrictions on a surviving cell. No policy, receiver,
    left or right trace occurs in this predicate. y is the conditional
    row cost and w the debit, shared by the separate lower bounds. -/
structure Necessary (p : Parameters) (next : Bool) (s i j k : ℕ)
    (m L β ξ c y w : ℝ) : Prop where
  indices : s < 124 ∧ 101 ≤ i ∧ i ≤ 489 ∧ 48 ≤ j ∧ j ≤ 229 ∧ k < 160
  gate : priceGate i j k
  cuts : PrefixOK p s j L ξ c
  early : s < 60 → node j < 5.45
  upper : floorV k+minEffort i j < capRisk s j+0.04*(node j+0.025)^2
  binary : ∀ τ > 0, binaryFloor (capRisk s j) τ i < floorV k+0.01
  nonneg : 0 ≤ w
  trial : y+w ≤ bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c
  cone : 0.04 * leftEffort p (centerLo s+node j) (5*Real.sqrt (minPrice i j k)) ≤ y
  pressure : ∀ M N : ℝ, ∀ n : ℕ, M ≤ floorProb p s j m → 0 < M →
    1.275-baseP i β ≤ edge (80+n) → 0 < N →
    gapFloor i j^2*debitRows M β i n < floorV k+0.01 ∧
      gapFloor i j^2*feeRows M β N i n-N*(floorV k+0.01) ≤ w
  saving : SavingLimit p next (centerLo s+node j) (centerHi s+(node j+0.025))
    (floorD i j) (floorD i j+0.025) (gapFloor i j) (floorV k) (floorV k+0.01) y

theorem necessary (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hs : s < 124) (ha : a ∈ Icc (centerLo s) (centerHi s))
    (hb : Bands a (a-r) (centerHi s) m L β ξ c)
    (hs' : s < 60 ↔ a < 25) (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hq : 1.2 < q) (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    {next : Bool} (hf : next → PassOne T (R (p.fit T)) a q) :
    Necessary p next s i j k m L β ξ c
      (∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q)))
      (Packet.L p.source (Iic (a+q)) T (p.fit T)) := by
  have hk' : p.k^2=0.04 := by rw [hk]; norm_num
  obtain ⟨hg,hd,_⟩ := gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap
  obtain ⟨hr,he⟩ := cap_valid hi ha hs' hm hu hh
  have hl := add_le_add ha.1 hh.qCell.1
  have hh' := add_le_add ha.2 hh.qCell.2.le
  have hu' := (price_test hc hh le_rfl).2.2.2
  refine ⟨⟨hs,hh.signal.1,hh.signal.2,hh.offset.1,hh.offset.2,hh.loss⟩,
    price_gate hc hi.risk hq hu hh,
    prefix_ok ht hp hk hi ho hs ha hb hh.offset.2 hh.qCell.1,he,?_,?_,?_,
    trial_bill ht hk hp hi ho (grid_box hs ha hb hh),?_,?_,?_⟩
  · exact hu'.trans_lt (by grind)
  · exact fun τ hτ => (binary_bound ht hr.le hd hτ).trans_lt hh.vCell.2
  · exact integral_nonneg fun y => mul_nonneg ((density_data ht (a+q)).2 y).le (sq_nonneg _)
  · apply le_trans _ (price_cone ht hc hh)
    apply floor_cost hp hl (by positivity)
    rw [mul_pow,Real.sq_sqrt (minPrice_nn i j k)]
    linarith
  · intro M N n hM hm' hz hn
    obtain ⟨h₁,h₂⟩ := tie_tables ht hp hk' hi ho ha hb hq hc hh hM hm' hz hn
    exact ⟨h₁.trans_lt hh.vCell.2,h₂⟩
  exact saving_limit ht hp hk' hc.chosen ⟨hl,hh'⟩ (Ico_subset_Icc_self hh.dCell)
    (Ico_subset_Icc_self hh.vCell) hg
    (fun h => from_first ht hp hk' hi (ha.2.trans (end_values hs).2) ho hc (hf h))

end Wits.Gaussian.V14.Geo.OuterTrial

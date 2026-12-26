/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainLong
public import Wits.GainUpper

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

open Parameters
variable {T : ℝ → ℝ}

def down (x : ℝ) := ⌊10^11*x⌋

def costs : Prices where
  start := fun v => down (tailCost (untilFirst v) v)
  price := fun v => (vertexPay v:ℤ)
  finish := fun v => down (tailCost (beyondLast v) v)
  between := fun u v =>
    if coord v-coord u < 200 then (shortFee u v:ℤ) else down (longFee u v)
  empty := down (regular Numbers.window)

theorem down_le (x : ℝ) : money (down x) ≤ x := by
  rw [money,div_le_iff₀ (by norm_num : (0:ℝ)<10^11),mul_comm]
  exact Int.floor_le _

theorem no_centers (h : ℝ → ℝ) (t : ℝ) :
    money costs.program.empty ≤ total Numbers.window scaled (quotes ∅ h) t := by
  apply le_trans (down_le (regular Numbers.window))
  unfold regular budget total
  apply Finset.sum_le_sum
  intro i hi
  rw [window_agrees i hi]
  have hp : predC ∅ (site i)=none := starts_here.mpr (by simp)
  have hq : succC ∅ (site i)=none := ends_here.mpr (by simp)
  simp [quotes,offer,hp,hq]

theorem assembled (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hS : CompleteCenters S (R h)) (ht : t ∈ Ico (0:ℝ) 1) (hv : labeled S h t V) :
    Payments costs.program S h t V (fun x => allowance S h x t) := by
  constructor
  · intro a ha
    rw [Prices.program,costs]
    simp only [money_nat]
    exact vertex_bill hc hm hb hh hS ha ht (hv _ ha)
  · intro a ha hp
    exact (down_le _).trans (left_paid ha hp ht (hv _ ha))
  · intro a z hp
    have he := actual_link hc hm hb hh hS ht hv hp
    change money (if coord (V z)-coord (V a) < 200 then (shortFee (V a) (V z):ℤ)
      else down (longFee (V a) (V z))) ≤ _
    split
    next hs =>
      rw [money_nat]
      exact short_paid hc hm hb hh hS hp ht (hv _ hp.1) (hv _ hp.2.1) he hs
    next hs =>
      exact (down_le _).trans (long_paid hc hb hh hp ht (hv _ hp.1) (hv _ hp.2.1) (le_of_not_gt hs))
  · intro z hz hp
    exact (down_le _).trans (right_paid hz hp ht (hv _ hz))
  intro hs
  subst S
  exact no_centers h t

theorem all_path_charges (ht : T ∈ p.canonical) (hS : CompleteCenters S (R (p.fit T)))
    (hs : t ∈ Ico (0:ℝ) 1) :
    ∃ c, costs.program.Complete c ∧ Traced S (R (p.fit T)) costs.program t c ∧
      money c ≤ fullCost S (p.fit T) t := by
  obtain ⟨V,hV,hc,htr⟩ := from_optimal ht hS hs costs
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hh := (Remote.canonical_policy ht).recv
  have hl : linked costs.program S V := fun _ _ =>
    actual_link (post_cont _) (post_mono _) (by have := p.hs;positivity) hh hS hs hV
  exact ⟨_,hc,htr,total_paid hl (assembled (post_cont _) (post_mono _) (by have := p.hs;positivity)
    hh hS hs hV)⟩

theorem S1_lower (hs : p.σ=5) (hk : p.k^2=0.04) {D : Vertex → ℤ}
    (hd : costs.program.Lower D 16579826864) : 0.16577160197 < p.optimum := by
  obtain ⟨T,ht⟩ := Gain.canonical_exists p
  obtain ⟨S,hS⟩ := center_set_exists ht
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact full_bound ht hs hk hS hd (fun _ hx _ hv => assembled (post_cont _) (post_mono _)
    (by have := p.hs;positivity) (Remote.canonical_policy ht).recv hS hx hv)

end Wits.Gaussian.Local.Chain

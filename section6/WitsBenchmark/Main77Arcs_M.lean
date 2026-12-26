/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.WarmReplayAffine_T
public import WitsBenchmark.CP118Traces

@[expose] public section

/-! ### Main77Arcs -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f h : ℝ → ℝ} {a b l r x y : ℝ}

/-- Quantitative bounds for the inverse branch at the two interior traces.
The value at the right end is the left limit, not the next branch's value. -/
structure CentralArc (S T f : ℝ → ℝ) (l a r : ℝ) (p : Parameters) : Prop where
  order : l < a ∧ a < r
  regular : Regular f a l r
  endpoints : T l = inverseBranch f a l ∧ leftSignal T r = inverseBranch f a r
  interior : ∀ x ∈ Ioo l r, T x = inverseBranch f a x ∧ ¬ Irremovable p S x ∧
    AnalyticAt ℝ T x ∧ deriv T x ∈ Ioo (0:ℝ) 0.042
  diameter : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r,
    |inverseBranch f a x - inverseBranch f a y| < 0.35
  growth : ∀ x y, l ≤ x → x < y → y ≤ r →
    0 < inverseBranch f a y - inverseBranch f a x ∧
    inverseBranch f a y - inverseBranch f a x < 0.042*(y-x)

theorem arc_from_interior (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (hl : l < a) (hr : a < r) (hreg : Regular f a l r)
    (hm : ∀ x ∈ Ioo l r, T x = inverseBranch f a x) :
    CentralArc S T f l a r p := by
  have hlr := hl.trans hr
  have hlim : Tendsto T (𝓝[<] r) (𝓝 (leftSignal T r)) :=
    (mono_choice p.Kpos (Remote.canonical_policy ht).opt).tendsto_nhdsLT r
  have hright : T =ᶠ[𝓝[>] l] inverseBranch f a := by
    filter_upwards [Ioo_mem_nhdsGT hlr] with z hz using hm z hz
  have hleft : T =ᶠ[𝓝[<] r] inverseBranch f a := by
    filter_upwards [Ioo_mem_nhdsLT hlr] with z hz using hm z hz
  have el := tendsto_nhds_unique ((ht.2.2 l).congr' hright)
    ((hreg l ⟨le_rfl,hlr.le⟩).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have er := tendsto_nhds_unique (hlim.congr' hleft)
    ((hreg r ⟨hlr.le,le_rfl⟩).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨⟨hl,hr⟩,hreg,⟨el,er⟩,?_,?_,?_⟩
  · intro z hz
    have heq : T =ᶠ[𝓝 z] inverseBranch f a := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with v hv using hm v hv
    have hz' := hreg z ⟨hz.1.le,hz.2.le⟩
    have ha : AnalyticAt ℝ T z := hz'.1.congr heq.symm
    have hd := hz'.1.differentiableAt.hasDerivAt.congr_of_eventuallyEq heq
    exact ⟨hm z hz,fun hj => hj T he.symm ha.continuousAt,ha,hd.deriv.symm ▸ hz'.2.2.2⟩
  · intro u hu v hv
    have hu' := abs_lt.mp (hreg u hu).2.1
    have hv' := abs_lt.mp (hreg v hv).2.1
    rw [abs_lt]
    constructor <;> linarith only [hu'.1,hu'.2,hv'.1,hv'.2]
  intro u v hlu huv hvr
  have sub : Icc u v ⊆ Icc l r := Icc_subset_Icc hlu hvr
  obtain ⟨z,hz,heq⟩ := exists_hasDerivAt_eq_slope (inverseBranch f a)
    (deriv (inverseBranch f a)) huv
    (fun z h => (hreg z (sub h)).1.continuousAt.continuousWithinAt)
    (fun z h => (hreg z (sub ⟨h.1.le,h.2.le⟩)).1.differentiableAt.hasDerivAt)
  have hdz : deriv (inverseBranch f a) z ∈ Ioo (0:ℝ) 0.042 :=
    (hreg z (sub ⟨hz.1.le,hz.2.le⟩)).2.2.2
  rw [heq] at hdz
  exact ⟨(div_pos_iff_of_pos_right (sub_pos.mpr huv)).mp hdz.1,
    (div_lt_iff₀ (sub_pos.mpr huv)).mp hdz.2⟩

theorem true_height (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hj : Junction (R (p.fit T)) a b r)
    (hs : Separated (R (p.fit T)) a b r) :
    2.7 < r-a ∧ 2.7 < b-r ∧ 5.843 < T r-leftSignal T r ∧
    Irremovable p S r ∧ ∀ V, V =ᵐ[p.source] S → EssentialJump V r 5.843 := by
  obtain ⟨hlo,hhi⟩ := extreme_choices ht r
  rw [show p.k^2=0.04 by rw [hk]; norm_num] at hlo hhi
  have a₁ := hlo.2 (hj.lower r ⟨hj.cut.1,le_rfl⟩).1
  have b₁ := hhi.2 (hj.higher r ⟨le_rfl,hj.cut.2⟩).1
  have hh := hs.1.trans_le (sub_le_sub b₁ a₁)
  refine ⟨hs.2.1,hs.2.2,hh,(irremovable_iff ht he).mpr ?_,?_⟩
  · linarith only [hh]
  exact fun V hv => transfer_jump ht (hv.trans he) (by norm_num) hh

theorem arc_of_junction (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hj : Junction (R (p.fit T)) b a l)
    (hreg : Regular (R (p.fit T)) a l r) (har : a < r)
    (hrow : ∀ x ∈ Icc a r, BranchData (R (p.fit T)) a x)
    (hu : ∀ x ∈ Icc a r, Tie (R (p.fit T)) x → x=r) :
    CentralArc S T (R (p.fit T)) l a r p := by
  apply arc_from_interior ht he (by linarith only [hj.right.1]) har hreg
  intro z hz
  have chose (hv : Opt 0.04 (R (p.fit T)) z (inverseBranch (R (p.fit T)) a z))
      (hnot : ¬ Tie (R (p.fit T)) z) : T z = inverseBranch (R (p.fit T)) a z := by
    have h := (extreme_choices ht z).2
    rw [show p.k^2=0.04 by rw [hk]; norm_num] at h
    exact le_antisymm (le_of_not_gt fun hh => hnot ⟨_,_,hh,hv,h.1⟩) (h.2 hv)
  rcases le_total z a with h|h
  · exact chose (hj.higher z ⟨hz.1.le,h⟩).1 fun v =>
      hz.1.ne' ((hj.unique z ⟨hj.cut.1.trans hz.1.le,h⟩).mp v)
  exact chose (hrow z ⟨h,hz.2.le⟩).1 fun v => hz.2.ne (hu z ⟨h,hz.2.le⟩ v)
end Wits.Gaussian.V14.Staircase.Central77
end
end

/-! ### Main77Packets -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f h : ℝ → ℝ} {a b l r x y g : ℝ}

theorem reflected_ae (he : S =ᵐ[p.source] T) :
    Remote.flipLaw S =ᵐ[p.source] Remote.flipLaw T := by
  have hm : S =ᵐ[p.source.map (fun x => -x)] T := by
    have hz : p.source.map (fun x => -x) = p.source := Remote.reflect_map _
    rw [hz]
    exact he
  filter_upwards [ae_of_ae_map measurable_neg.aemeasurable hm] with z hz
  exact congrArg Neg.neg hz

theorem reflected_jump (hj : EssentialJump (Remote.flipLaw S) r g) :
    EssentialJump S (-r) g := by
  constructor
  · intro hc
    apply hj.1
    have hn : ContinuousAt (fun t : ℝ => -t) r := continuousAt_id.neg
    exact (hc.comp hn).neg
  intro l u hl hu
  obtain ⟨x,hx,y,hy,hd⟩ := hj.2 (-u) (-l) (by linarith only [hu]) (by linarith only [hl])
  refine ⟨-y,⟨by linarith only [hy.2],by linarith only [hy.1]⟩,
    -x,⟨by linarith only [hx.2],by linarith only [hx.1]⟩,?_⟩
  unfold Remote.flipLaw at hd
  linarith only [hd]

/-- All the inputs from the central estimates needed by the entry argument. -/
structure PacketData (p : Parameters) (T : ℝ → ℝ) : Prop where
  loc : Location.Located (R (p.fit T))
  number : Geo.Count (R (p.fit T))
  windows : Geo.Locations (R (p.fit T))
  core : MainAndOuter (R (p.fit T)) T

/-- The two active choices and the quantitative jumps transfer to every version
    of the raw signal. The incoming and outgoing cuts are strictly positive. -/
def EntryWitness (p : Parameters) (S T : ℝ → ℝ) : Prop :=
  ∃ c a b l r, |c| ≤ 4 ∧ Junction (R (p.fit T)) c a l ∧
    Geo.Exterior (R (p.fit T)) T a b r ∧
    0 < l ∧ 2.7 < l-c ∧ 2.7 < a-l ∧ 2.15 < r-a ∧ 4.85 < r-l ∧
    5.843 < T l-leftSignal T l ∧ 4.2 < T r-leftSignal T r ∧
    ∀ V, V =ᵐ[p.source] S → EssentialJump V l 5.843 ∧ EssentialJump V r 4.2

theorem witnessed (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hc : MainAndOuter (R (p.fit T)) T) :
    EntryWitness p S T := by
  obtain ⟨c,a,b,_,l,r,hc',hj,hb,_,_,hs⟩ := hc.2.2
  obtain ⟨hl,hu⟩ := extreme_choices ht l
  rw [show p.k^2=0.04 by rw [hk]; norm_num] at hl hu
  have h₁ : leftSignal T l ≤ inverseBranch (R (p.fit T)) c l :=
    hl.2 (hj.lower l ⟨hj.cut.1,le_rfl⟩).1
  have h₂ : inverseBranch (R (p.fit T)) a l ≤ T l :=
    hu.2 (hj.higher l ⟨le_rfl,hj.cut.2⟩).1
  have hh := hs.1.trans_le (sub_le_sub h₂ h₁)
  have hpos : 0 < l := by linarith only [hb.start.1,hj.right.2]
  have hw : 4.85 < r-l := by linarith only [hs.2.2,hb.distance.1]
  have hjump : 4.2 < T r - leftSignal T r := by linarith only [hb.jump]
  refine ⟨c,a,b,l,r,hc',hj,hb,hpos,hs.2.1,hs.2.2,hb.distance.1,hw,hh,hjump,?_⟩
  intro V hv
  exact ⟨transfer_jump ht (hv.trans he) (by norm_num) hh,
    transfer_jump ht (hv.trans he) (by norm_num) hjump⟩

def BothPackets (p : Parameters) (S h : ℝ → ℝ) : Prop :=
  ∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧ h =ᵐ[volume] p.fit T ∧ p.fit S = p.fit T ∧
    PacketData p T ∧ EntryWitness p S T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
      Remote.flipLaw S =ᵐ[p.source] U ∧ PacketData p U ∧ EntryWitness p (Remote.flipLaw S) U

theorem packets_of_checks (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    (hk : p.k=0.2) (hp : p.σ=5) {D : Route.Vertex → ℤ} {F : ℤ → ℤ → ℕ → ℝ}
    (hi : Chain.IntegerChecks D) (hr : Geo.RealTables p F) : BothPackets p S h := by
  obtain ⟨t,ht,hst⟩ := p.exact_optimal_rep ha ho
  have hc := (p.in_canonical ht).1
  have hfit : p.fit S = p.fit (p.T t) := congrArg post (Measure.map_congr hst.1)
  have hh : h =ᵐ[volume] p.fit (p.T t) := by
    rw [← hfit]
    apply (refit_eq p.source_moment.1 ha (p.k^2)).mp
    exact le_antisymm (ho.le.trans (cost_lower p.Kpos (fitted_admissible p.source_moment.1 ha)))
      (refit p.source_moment.1 ha _)
  obtain ⟨hcore,U,hu,hflip,hcore'⟩ := Geo.regular_by_integer hc hk hp hi hr
  have he' : Remote.flipLaw S =ᵐ[p.source] U := (reflected_ae hst.1).trans hflip.symm
  obtain ⟨hl,hn,hw⟩ := Geo.located_by_integer hc hk hp hi
  obtain ⟨hl',hn',hw'⟩ := Geo.located_by_integer hu hk hp hi
  exact ⟨p.T t,hc,hst.1,hh,hfit,⟨hl,hn,hw,hcore⟩,witnessed hc hk hst.1 hcore,
    U,hu,hflip,he',⟨hl',hn',hw',hcore'⟩,witnessed hu hk he' hcore'⟩

/-- Two distinct jumps on each side, with no symmetry assumption on the signal. -/
def FourJumps (p : Parameters) (S : ℝ → ℝ) : Prop :=
  ∃ u v l r : ℝ, u < v ∧ v < 0 ∧ 0 < l ∧ l < r ∧ 4.85 < v-u ∧ 4.85 < r-l ∧
    ∀ V, V =ᵐ[p.source] S → EssentialJump V u 4.2 ∧ EssentialJump V v 5.843 ∧
      EssentialJump V l 5.843 ∧ EssentialJump V r 4.2

theorem four_of_packets (hp : BothPackets p S h) : FourJumps p S := by
  obtain ⟨_,_,_,_,_,_,hR,_,_,_,_,_,hL⟩ := hp
  obtain ⟨_,_,_,l,r,_,_,_,hl,_,_,_,hw,_,_,h1⟩ := hR
  obtain ⟨_,_,_,v,u,_,_,_,hv,_,_,_,hd,_,_,h2⟩ := hL
  refine ⟨-u,-v,l,r,by linarith only [hd],by linarith only [hv],hl,
    by linarith only [hw],by linarith only [hd],hw,?_⟩
  intro V he
  obtain ⟨hv',hu'⟩ := h2 _ (reflected_ae he)
  exact ⟨reflected_jump hu',reflected_jump hv',h1 V he⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

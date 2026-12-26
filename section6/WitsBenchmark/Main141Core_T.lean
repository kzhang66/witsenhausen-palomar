/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP94FirstRising
public import WitsBenchmark.P94LinkEntire
public import WitsBenchmark.Main106Sweep_T
public import WitsBenchmark.Main133Dense_T
public import WitsBenchmark.Main137Arc

@[expose] public section

-- Main101Entry 792b1d85e5877c5b52868281662475ab3675d9fff50d7bde2603f332d2195f57
section
-- CP67Pairs 89df35aca219cd3a6634799ecaf14ed184a35ced66dc2fd81e683dee256d9cb0
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low Trace Packet PacketEstimate Saving.Near
open Adjacent.Continuation Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Geo
set_option maxHeartbeats 9000000
set_option maxRecDepth 54000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {a b r : ℝ}

/-- Only the branch selected by first-exterior data enters the price test. -/
def Initial (T f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ a r, a ∈ Ioo (4:ℝ) 11.222 ∧ Exterior f T a b r ∧
    Saving.Entered f T a b r ∧ b ∈ Ioo (10.134:ℝ) 19.70 ∧ IncomingData T f r b


end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end

-- CP102Initial ce5bd9f36ddcb5405ccc58efc0d06bccf9c4739d4dadbca4bfa3e5a006a8d802
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low Trace Packet PacketEstimate Saving.Near
open Adjacent.Continuation Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Geo Location Marked
set_option maxHeartbeats 10000000
set_option maxRecDepth 44000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S h T f : ℝ → ℝ}
variable {x a b l r : ℝ}

/-- The representative is chosen before any side is inspected.  Only an
almost everywhere identity is asserted for the original measurable controls. -/
theorem optimal_representative (ha : Admissible p.source S h)
    (ho : p.cost S h = p.optimum) :
    ∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧ h =ᵐ[volume] p.fit T ∧
      p.fit S = p.fit T ∧ executed S h =ᵐ[p.source.prod noise] executed T (p.fit T) := by
  obtain ⟨t,ht,hst⟩ := p.exact_optimal_rep ha ho
  obtain ⟨hc,hfit⟩ := p.in_canonical ht
  have hs : p.fit S = p.fit (p.T t) := congrArg post (Measure.map_congr hst.1)
  have he : p.cost S h = p.cost S (p.fit S) :=
    le_antisymm (ho.le.trans (cost_lower p.Kpos (fitted_admissible p.source_moment.1 ha)))
      (refit p.source_moment.1 ha _)
  refine ⟨p.T t,hc,hst.1,?_,hs,?_⟩
  · rw [← hs]
    exact (refit_eq p.source_moment.1 ha _).mp he
  rw [hfit]
  exact hst.2

/-- E.8 at the actual left trace, including its strict curvature. -/
theorem entry_shape_at_cut (ht : T ∈ p.canonical)
    (hn : Located (R (p.fit T)))
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r) :
    0 ≤ leftSignal T r-a ∧ leftSignal T r-a ≤ gamma (r-a) ∧
      leftSignal T r-a < 0.52 ∧
      0.203 < deriv (deriv (R (p.fit T))) (leftSignal T r)/2 := by
  have hb : R (p.fit T) a < 0.16 := (hn.vertex a hj.pair.2.1).1
    (abs_le.mpr ⟨by linarith only [he.start.1],by linarith only [he.start.2]⟩)
  have hd := he.outgoing r ⟨by linarith only [he.distance.1],le_rfl⟩
  have hz : r-a ∈ Icc (0:ℝ) 4.15 := ⟨by linarith only [he.distance.1],he.distance.2.le⟩
  have e₀ : a+1*(r-a)=r := by ring
  have e₁ : a+1*(leftSignal T r-a)=leftSignal T r := by ring
  have hw := lemma_S3_5 ht hj.pair.2.1 hb (e:=1) (by norm_num) hz
    (d:=leftSignal T r-a)
    (by rw [e₀,e₁,← he.left];exact hd.1)
    (by rw [e₁,← he.left];exact hd.2.1)
  rw [e₁] at hw
  exact hw

/-- The actual preceding regular branch supplies the left cap for E.9. -/
theorem entry_loss_at_cut (ht : T ∈ p.canonical)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) :
    let h := p.fit T
    let A := Iic r
    let ν := ProbabilityTheory.cond p.source (Ioi r)
    (∀ v : ℝ, (∫ x, row (p.k^2) (R h) x (T x) ∂ν) + Packet.L p.source A T h ≤
      p.k^2*(∫ x, (v-x)^2 ∂ν)+∫ y, Packet.harm (Packet.P p.source A T y) (Packet.φ v y)*(v-Packet.H p.source A T y)^2) ∧
    (∀ u t w : ℝ, a+0.175 ≤ u → 0 ≤ w →
      (u-(a+0.175))^2*(∫ y in Ici t, Packet.harm (Packet.P p.source A T y) (w*Packet.φ u y)) - w*R h u ≤
        Packet.L p.source A T h) :=
  lemma_S3_6 p ht.1 ht.2.1 (Opening.cap ht he hr hj.cut.2)

theorem initial_from_first (hc : MainAndOuter f T) (hf : FirstExterior T f) :
    ∃ b, Initial T f b := by
  obtain ⟨x,a,b,_,l,r,hx,hj,he,_⟩ := hc.2.2
  obtain ⟨hen,hb,hi⟩ := first_identified hx hj he hf
  exact ⟨b,a,r,he.start,he,hen,hb,hi⟩



end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end

-- P94Cuts f133228d982067829b805e85d1f51f3833f42052229be6892227d102df2dc68b
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Parameters Local Local.Low Trace Packet PacketEstimate Saving.Near
open Adjacent Adjacent.Continuation Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Geo Location Marked Staircase
open Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 12000000
set_option maxRecDepth 44000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f : ℝ → ℝ} {x a b l r : ℝ}

/-- Both optimal values, including the genuine left trace, at the same cut. -/
theorem align_cut (hx : |x| ≤ 4) (hj : Junction f x a l)
    (he : Exterior f T a b r) (hf : FirstExterior T f) :
    Switch T f a (r-a) b ∧ First T f a (r-a) b ∧
    IncomingData T f r b ∧ IncomingTable T f r b ∧
    T r-r ∈ Ioo (2.0116:ℝ) 4.3204 ∧ b-r ∈ Ioo (2.0116:ℝ) 4.765402 := by
  obtain ⟨c,hc,hy,hm,⟨q,d⟩,⟨hw,hh,hi,ht,hu,hd⟩,_⟩ := hf
  change Switch T f c q d at hw
  change First T f c q d at hh
  have hac : a=c := le_antisymm
    (hj.pair.2.2.2 c hy ((abs_le.mp hx).2.trans_lt hc.1)) (hm a hj.pair.2.1 he.start.1)
  subst c
  have hbd := Geo.next_unique he.incoming.next hw.next
  subst d
  have hqr : a+q=r :=
    (he.unique _ (Ioo_subset_Icc_self hw.inside)).mp
      ((hw.cut _ (Ioo_subset_Icc_self hw.inside)).mpr rfl)
  subst r
  rw [add_sub_cancel_left]
  exact ⟨hw,hh,hi,ht,hu,hd⟩

/-- E.9 with the least possible constant cap on the open left half-line. -/
theorem entry_loss_trace (ht : T ∈ p.canonical) (r : ℝ) :
    let h := p.fit T
    let A := Iic r
    let ν := ProbabilityTheory.cond p.source (Ioi r)
    (∀ v : ℝ, (∫ x, row (p.k^2) (R h) x (T x) ∂ν) + Packet.L p.source A T h ≤
      p.k^2*(∫ x, (v-x)^2 ∂ν)+∫ y, Packet.harm (Packet.P p.source A T y) (Packet.φ v y)*(v-Packet.H p.source A T y)^2) ∧
    (∀ u t w : ℝ, leftSignal T r ≤ u → 0 ≤ w →
      (u-leftSignal T r)^2*(∫ y in Ici t, Packet.harm (Packet.P p.source A T y) (w*Packet.φ u y)) - w*R h u ≤
        Packet.L p.source A T h) := by
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hb : BddAbove (T '' Iio r) := ⟨T r,by rintro _ ⟨z,hz,rfl⟩; exact hm (le_of_lt hz)⟩
  exact lemma_S3_6 p ht.1 ht.2.1 (r:=r) (g:=leftSignal T r)
    (fun y hy => le_csSup hb (mem_image_of_mem T (show y ∈ Iio r from hy)))

theorem least_cap (ht : T ∈ p.canonical) (r : ℝ) :
    IsLeast {g | ∀ y < r, T y ≤ g} (leftSignal T r) := by
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hb : BddAbove (T '' Iio r) := ⟨T r,by rintro _ ⟨z,hz,rfl⟩; exact hm (le_of_lt hz)⟩
  refine ⟨fun y hy => le_csSup hb (mem_image_of_mem T (show y ∈ Iio r from hy)),?_⟩
  intro g hg
  exact csSup_le (nonempty_Iio.image T) (by rintro _ ⟨y,hy,rfl⟩; exact hg y hy)

theorem sharp_left (hj : Junction f x a l) (he : Exterior f T a b r)
    (hr : Regular f a l r) :
    0 < leftSignal T r-a ∧ leftSignal T r-a ≤ 0.042*(r-a) ∧
    leftSignal T r-a < 0.1743 ∧ 0.9294 < deriv (deriv f) (leftSignal T r)/2 := by
  have h : a < r := by linarith only [he.distance.1]
  have ha := he.strict (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  have hc : ContinuousOn (inverseBranch f a) (Icc l r) :=
    fun _ hv => (hr _ hv).1.continuousAt.continuousWithinAt
  have hu := secant_le (t:=0.042) hc (fun v hv =>
    ⟨(hr _ (Ioo_subset_Icc_self hv)).1.differentiableAt.hasDerivAt,
      (hr _ (Ioo_subset_Icc_self hv)).2.2.2.2⟩) hj.cut.2 le_rfl h.le
  have hs : 0.9294 < deriv (deriv f) (inverseBranch f a r)/2 :=
    (hr r ⟨hj.cut.2.trans h.le,le_rfl⟩).2.2.1
  rw [he.left,he.fixed] at ha hu
  rw [he.left] at hs
  exact ⟨sub_pos.mpr ha,hu,by linarith only [hu,he.distance.2],hs⟩

structure Cut (T f : ℝ → ℝ) (a b l r : ℝ) : Prop where
  actual : Exterior f T a b r
  prior : Regular f a l r
  entered : Saving.Entered f T a b r
  switch : Switch T f a (r-a) b
  first : First T f a (r-a) b
  incoming : IncomingData T f r b
  table : IncomingTable T f r b
  distance : r-a ∈ Ioo (2.45:ℝ) 4.15
  offset : T r-r ∈ Ioo (2.0116:ℝ) 4.3204
  extent : b-r ∈ Ioo (2.0116:ℝ) 4.765402
  nextCenter : b ∈ Ioo (10.134:ℝ) 19.70
  position : r ∈ Ioo (6.45:ℝ) 15.372
  left : 0 < leftSignal T r-a ∧ leftSignal T r-a ≤ 0.042*(r-a) ∧
    leftSignal T r-a < 0.1743 ∧ 0.9294 < deriv (deriv f) (leftSignal T r)/2
  jump : 5.075 < T r-leftSignal T r
  pair : ∀ v, Opt 0.04 f r v ↔ v = leftSignal T r ∨ v = T r

theorem actual_cut (hc : MainAndOuter f T) (hf : FirstExterior T f) :
    ∃ x a b l r, |x| ≤ 4 ∧ Junction f x a l ∧ Cut T f a b l r := by
  obtain ⟨x,a,b,_,l,r,hx,hj,he,_,hr,_⟩ := hc.2.2
  obtain ⟨hen,hb,_⟩ := first_identified hx hj he hf
  obtain ⟨hw,hh,hi,ht,hu,hd⟩ := align_cut hx hj he hf
  have hjump := hh.2.2.1
  have hpair := hw.pair
  rw [show a+(r-a)=r by ring] at hjump hpair
  have hq := hh.1
  have hp : r ∈ Ioo (6.45:ℝ) 15.372 :=
    ⟨by linarith only [he.start.1,hq.1],by linarith only [he.start.2,hq.2]⟩
  exact ⟨x,a,b,l,r,hx,hj,he,hr,hen,hw,hh,hi,ht,hq,hu,hd,hb,hp,sharp_left hj he hr,hjump,hpair⟩

theorem trace_at_cut (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (hc : Cut T (R (p.fit T)) a b l r) :
    Irremovable p S r ∧ EssentialJump S r 5.075 ∧
    SideLimits p S r (leftSignal T r) (T r) ∧
    (∀ u v, SideLimits p S r u v → u = leftSignal T r ∧ v = T r) := by
  exact ⟨(irremovable_iff ht he).mpr (by linarith only [hc.jump]),
    transfer_jump ht he (by norm_num) hc.jump,
    (side_limits_iff ht he).mpr ⟨rfl,rfl⟩,fun _ _ h => (side_limits_iff ht he).mp h⟩
end Wits.Gaussian.V14.P1B94
end


-- P94Gap ff70a7be408e8eb83063932d435a7e075b881d529673eae2d6b589bb81c5219f
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Parameters Local Local.Low Trace Packet PacketEstimate Saving.Near
open Adjacent.Continuation Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Geo Staircase
open Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 12000000
set_option maxRecDepth 44000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T S : ℝ → ℝ} {a b r l x : ℝ}

/-- Retain the strict cell test on the very cut where both charts meet. -/
theorem capture_tests (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hn : Location.Located (R (p.fit T))) (hc : MainAndOuter (R (p.fit T)) T)
    (h₀ : Opening.Entire p)
    (hj : Junction (R (p.fit T)) x a l) (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l) :
    Saving.EntryTests a (r-a) (T r-r) (R (p.fit T) (T r)) := by
  have h2 : p.k^2=0.04 := by rw [hk]; norm_num
  have hm := locations_from_packet hn hc
  obtain ⟨i,j,t,k,c,cs⟩ := Saving.select_cell ht h2 hj he hr hs hm hn
  apply Saving.entry_test c
  intro hs'
  obtain ⟨n,hN,hm'⟩ := Opening.direct_test ht hp hk hj he hr hs h₀ i j t k c cs hs'
  exact Saving.Front.residual_test ht hp h2 he hr hj.cut.2 n hN hm'

/-- Use the same displacement in the left derivative estimate and in
    the separation test, without maximizing the two errors separately. -/
theorem sharpen_gap {d : ℝ}
    (hq : 5.25 < (r-a)+(T r-r)) (hd : d < T r-r)
    (hl : leftSignal T r-a ≤ 0.042*(r-a)) :
    0.958*5.25+0.042*d < T r-leftSignal T r := by
  linarith only [hq,hd,hl]

def Gap (T f : ℝ → ℝ) (a b l r : ℝ) : Prop :=
  Cut T f a b l r ∧ Saving.EntryTests a (r-a) (T r-r) (f (T r)) ∧
  5.1139872 < T r-leftSignal T r ∧ T r-leftSignal T r < 8.15 ∧
  (7.463 ≤ a ∨ 10.702 ≤ r →
    2.0604 < T r-r ∧ f (T r) < 0.22 ∧ 5.1160368 < T r-leftSignal T r)

theorem gap_from_cells (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hn : Location.Located (R (p.fit T))) (hc : MainAndOuter (R (p.fit T)) T)
    (h₀ : Opening.Entire p) (hf : FirstExterior T (R (p.fit T))) :
    ∃ x a b l r, |x| ≤ 4 ∧ Junction (R (p.fit T)) x a l ∧ Gap T (R (p.fit T)) a b l r := by
  obtain ⟨x,a,b,_,l,r,hx,hj,he,_,hr,hs⟩ := hc.2.2
  have hit := capture_tests ht hp hk hn hc h₀ hj he hr hs
  obtain ⟨hen,hb,_⟩ := first_identified hx hj he hf
  obtain ⟨hw,hh,hi,htab,hu,hd⟩ := align_cut hx hj he hf
  have hpair := hw.pair
  rw [show a+(r-a)=r by ring] at hpair
  have hq := hh.1
  have hpos : r ∈ Ioo (6.45:ℝ) 15.372 :=
    ⟨by linarith only [he.start.1,hq.1],by linarith only [he.start.2,hq.2]⟩
  have hleft := sharp_left hj he hr
  have hjump : 5.1139872 < T r-leftSignal T r := by
    linarith only [sharpen_gap hit.1 hu.1 hleft.2.1]
  have hcut : Cut T (R (p.fit T)) a b l r :=
    ⟨he,hr,hen,hw,hh,hi,htab,hq,hu,hd,hb,hpos,hleft,by linarith only [hjump],hpair⟩
  refine ⟨x,a,b,l,r,hx,hj,hcut,hit,hjump,by linarith only [hleft.1,he.displacement.2],?_⟩
  intro h
  obtain ⟨hD,hV⟩ := (displacement_at_first ht hk hj he hr hs hit).2 h
  exact ⟨hD,hV,by linarith only [sharpen_gap hit.1 hD hleft.2.1]⟩
end Wits.Gaussian.V14.P1B94
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate Geo.OuterTrial.FineGate.Force.Curved.Screen
open Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000
set_option autoImplicit false
set_option Elab.async false
variable {S T h : ℝ → ℝ} {a b r : ℝ}

/-- Identify the cut furnished by the price calculation with any realization
of the minimum center above four.  The entire interval has the same two cuts
for every version of the optimal signal. -/
theorem gap_at_anchor101 (ht : T ∈ classical.canonical)
    (ha : Anchor95 T (R (classical.fit T)) a b r)
    (hp : Geo.Opening.Entire classical)
    (hf : FirstExterior T (R (classical.fit T))) :
    ∃ x l, |x| ≤ 4 ∧ Junction (R (classical.fit T)) x a l ∧
      P1B94.Gap T (R (classical.fit T)) a b l r ∧
      r-l ∈ Ioo (5.15:ℝ) 8.15 ∧
      ∀ V, V =ᵐ[classical.source] T →
        CutSet classical V x b = {l,r} ∧
        EssentialJump V l 5.843 ∧ EssentialJump V r 5.1139872 := by
  have hσ : classical.σ = 5 := by norm_num [classical]
  have hk : classical.k = 0.2 := by norm_num [classical]
  have hn := (E5.located ht hk hσ).1
  have hc := canonical_main T ht
  obtain ⟨x,c,d,l,s,hx,hj,hgap⟩ := P1B94.gap_from_cells ht hσ hk hn hc hp hf
  obtain ⟨u,v,w⟩ := anchor95_unique (anchor95_of_junction hx hj hgap.1.actual) ha
  subst c
  subst d
  subst s
  have e := hgap.1.actual
  have hsep : Separated (R (classical.fit T)) x a l := by
    obtain ⟨y,c,d,_,k,t,hy,j,e',_,_,h⟩ := hc.2.2
    obtain ⟨p,q,z⟩ := anchor95_unique (anchor95_of_junction hy j e') ha
    subst c
    subst d
    subst t
    have hxy : x = y := by
      rcases lt_trichotomy x y with h1|h1|h1
      · have hl := hj.pair.2.2.2 y j.pair.1 h1
        linarith only [hl,(abs_le.mp hy).2,e.start.1]
      · exact h1
      · have hl := j.pair.2.2.2 x hj.pair.1 h1
        linarith only [hl,(abs_le.mp hx).2,e.start.1]
    subst y
    have hlk := (hj.unique k j.cut).mp ((j.unique k j.cut).mpr rfl)
    subst k
    exact h
  refine ⟨x,l,hx,hj,hgap,⟨by linarith only [hsep.2.2,hgap.1.distance.1],
    by linarith only [hj.right.2,hgap.1.distance.2]⟩,?_⟩
  intro V hv
  obtain ⟨cuts,jumps⟩ := two_cuts95 ht hv hj e hsep
  exact ⟨cuts,(jumps V Filter.EventuallyEq.rfl).1,
    transfer_jump ht hv (by norm_num) hgap.2.2.1⟩

theorem passage_of_atlas101 (ht : T ∈ classical.canonical)
    (hp : Geo.Opening.Entire classical)
    (hf : FirstExterior T (R (classical.fit T)))
    (adv : Advances T (R (classical.fit T))) : Passage classical T := by
  obtain ⟨x,a,b,_,l,r,hx,hj,e,_⟩ := (canonical_main T ht).2.2
  have u := anchor95_of_junction hx hj e
  obtain ⟨_,_,_,_,gap,_⟩ := gap_at_anchor101 ht u hp hf
  exact passage95_of_entry ht u gap.1.entered adv

end Wits.Gaussian.V14.Staircase.Central77
end
end

-- Main102Ready 866617cafcb871eea44bd6b8ac3bc798e9005ec113a9aa7545d17f592df31d68
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate Geo.OuterTrial.FineGate.Force.Curved.Screen
open Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
set_option autoImplicit false
set_option Elab.async false
variable {S T h : ℝ → ℝ} {a b r : ℝ}

theorem exterior102 (ht : T ∈ classical.canonical) :
    FirstExterior T (R (classical.fit T)) := by
  have hσ : classical.σ = 5 := by norm_num [classical]
  have hk : classical.k = 0.2 := by norm_num [classical]
  exact first_from_table ht hσ hk (E5.located ht hk hσ).1 (canonical_main T ht)
    (P1B94.linked_entire hσ)

theorem entered102 (ht : T ∈ classical.canonical)
    (u : Anchor95 T (R (classical.fit T)) a b r) :
    Saving.Entered (R (classical.fit T)) T a b r ∧
      IncomingData T (R (classical.fit T)) r b ∧
      T r - leftSignal T r ∈ Ioo (5.1139872 : ℝ) 8.15 := by
  obtain ⟨_,_,_,_,gap,_⟩ := gap_at_anchor101 ht u
    (P1B94.linked_entire (by norm_num [classical])) (exterior102 ht)
  exact ⟨gap.1.entered,gap.1.incoming,gap.2.2.1,gap.2.2.2.1⟩

def FirstPair102 (S T : ℝ → ℝ) : Prop :=
  ∃ x a b l r, |x| ≤ 4 ∧ Anchor95 T (R (classical.fit T)) a b r ∧
    P1B94.Gap T (R (classical.fit T)) a b l r ∧
    r - l ∈ Ioo (5.15:ℝ) 8.15 ∧
    ∀ V, V =ᵐ[classical.source] S →
      CutSet classical V x b = {l,r} ∧
      EssentialJump V l 5.843 ∧ EssentialJump V r 5.1139872

theorem first_pair102 (ht : T ∈ classical.canonical)
    (he : S =ᵐ[classical.source] T) : FirstPair102 S T := by
  obtain ⟨_,a,b,_,r,_,ha,_⟩ := exact_pair95 ht he
  obtain ⟨x,l,hx,_,gap,hs,hall⟩ := gap_at_anchor101 ht ha
    (P1B94.linked_entire (by norm_num [classical])) (exterior102 ht)
  exact ⟨x,a,b,l,r,hx,ha,gap,hs,fun V hv => hall V (hv.trans he)⟩

theorem optimal_both102 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      FirstPair102 S T ∧ ∃ U ∈ classical.canonical, U =ᵐ[classical.source] Remote.flipLaw T ∧
        FirstPair102 (Remote.flipLaw S) U := by
  obtain ⟨T,ht,he,hh,_,_,_,U,hu,hf,he',_,_⟩ :=
    (every_optimal_central ha ho (by norm_num [classical]) (by norm_num [classical])).1
  exact ⟨T,ht,he,hh,first_pair102 ht he,U,hu,hf,first_pair102 hu he'⟩

theorem passage102 (ht : T ∈ classical.canonical)
    (adv : Advances T (R (classical.fit T))) : Passage classical T :=
  passage_of_atlas101 ht (P1B94.linked_entire (by norm_num [classical])) (exterior102 ht) adv

end Wits.Gaussian.V14.Staircase.Central77
end
end

-- Main122Both 84f4e34dc312f1c55352f8ea4d4c5259c352cf35de5ce4c4dc025d5acdbe6467
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Gain
open Geo.OuterTrial.FineGate Saving.Near
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep
set_option maxHeartbeats 6400000
set_option maxRecDepth 48000
set_option autoImplicit false
set_option Elab.async false
variable {S T U h : ℝ → ℝ} {x y z a b r : ℝ}

/-- The first switch on the outgoing branch starts strictly beyond 6.45.
This uses the first exterior estimate alone and does not use continuation. -/
theorem exit122 (ht : T ∈ classical.canonical)
    (u : Anchor95 T (R (classical.fit T)) a b r) :
    2.45 < r-a ∧ 6.45 < r := by
  have d := (entered102 ht u).1.1.1
  exact ⟨d,by linarith only [u.1.start.1,d]⟩

theorem initial_box122 : Actual (fun u => u.c ≤ 6.45 → central.holds u) :=
  central_stats105 (fun _ ht _ _ _ e => (exit122 ht e).1)

def Witness122 (S T : ℝ → ℝ) (y : ℝ) : Prop :=
  T y-leftSignal T y ∈ Ioo (5.932:ℝ) 7.222 ∧
  ∃ x z, Neighbors85 S x y z ∧ 5.15 < y-x ∧ 5.15 < z-y ∧
    MeanBox y (arcMean classical S x y) (arcMean classical S y z)

/-- Null-set changes preserve the neighbor relation and the conditional means. -/
theorem witness_ae122 (he : S =ᵐ[classical.source] T)
    (w : Witness122 T T y) : Witness122 S T y := by
  have equiv : ∀ v, Irremovable classical S v ↔ Irremovable classical T v :=
    fun _ => ⟨fun h V hv => h V (hv.trans he.symm),fun h V hv => h V (hv.trans he)⟩
  have same (i j : ℝ) : arcMean classical S i j = arcMean classical T i j :=
    by
      have h : S =ᵐ[ProbabilityTheory.cond classical.source (Ioo i j)] T :=
        he.filter_mono cond_absolutelyContinuous.ae_le
      exact integral_congr_ae h
  obtain ⟨hj,l,u,n,d₁,d₂,m⟩ := w
  refine ⟨hj,l,u,⟨n.left,n.right,(equiv l).mpr n.prev,(equiv y).mpr n.jump,
    (equiv u).mpr n.nextCut,fun t ht hi => n.leftClear t ht ((equiv t).mp hi),
    fun t ht hi => n.rightClear t ht ((equiv t).mp hi)⟩,d₁,d₂,?_⟩
  rwa [same l y,same y u]

theorem positive122 (ht : T ∈ classical.canonical)
    (he : S =ᵐ[classical.source] T) (hy : y ∈ Icc (0:ℝ) 6.45)
    (hi : Irremovable classical S y) : Witness122 S T y := by
  have hcut : Irremovable classical T y := fun V hv => hi V (hv.trans he.symm)
  obtain ⟨l,_,_,u,w,dl,dr⟩ :=
    cover645_105 ht (fun e => (exit122 ht e).1) hy hcut
  exact witness_ae122 he ⟨trace_enclosure ht w,l,u,intrinsic_neighbors w,dl,dr,w.means⟩

theorem negative122 (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (hf : U =ᵐ[classical.source] Remote.flipLaw T)
    (w : Witness122 (Remote.flipLaw S) U y) : Witness122 S T (-y) := by
  obtain ⟨jump,x,z,n,dl,dr,m⟩ := w
  refine ⟨by rw [reflect_height ht hu hf y];exact jump,
    -z,-x,reflected_neighbors n,by rw [neg_sub_neg];exact dr,
    by rw [neg_sub_neg];exact dl,?_⟩
  have mb := flip_box m
  rw [flip_mean S (show x < y by linarith only [dl]),
      flip_mean S (show y < z by linarith only [dr]),neg_neg,neg_neg] at mb
  exact mb

theorem every_optimal_both122 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
    ∀ y ∈ CutSet classical S (-6.45) 6.45, Witness122 S T y ∧
      (∀ V, V =ᵐ[classical.source] S → EssentialJump V y 5.932) ∧
      (∀ L U, SideLimits classical S y L U → U-L ∈ Ioo (5.932:ℝ) 7.222) := by
  have hk : classical.k=0.2 := by norm_num [classical]
  have hp : classical.σ=5 := by norm_num [classical]
  obtain ⟨T,ht,he,hh,_,_,_,U,hu,hf,he',_,_⟩ := (every_optimal_central ha ho hk hp).1
  refine ⟨T,ht,he,hh,?_⟩
  intro y hy
  have h : Witness122 S T y := by
    rcases le_total 0 y with q|q
    · exact positive122 ht he ⟨q,hy.1.2⟩ hy.2
    have w := positive122 hu he' (y := -y)
      ⟨by linarith only [q],by linarith only [hy.1.1]⟩ (reverse_irremovable hy.2)
    simpa only [neg_neg] using negative122 ht hu hf w
  refine ⟨h,fun _ hv => transfer_jump ht (hv.trans he) (by norm_num) h.1.1,?_⟩
  intro L U hl
  obtain ⟨rfl,rfl⟩ := (side_limits_iff ht he).mp hl
  exact h.1

end Wits.Gaussian.V14.Staircase.Central77
end
end

-- Main125Window a940599316a17216c24c1ddcbc969bcba8e034507f094c1b4497f989f0afd5fa
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 44000
set_option Elab.async false
variable {S T U h : ℝ → ℝ} {u v l r b : ℝ}

theorem endpoint125 (ht : T ∈ classical.canonical) (f : Front125 T l r b) :
    6.45 < r ∧ 5.15 < r-l ∧ T r-leftSignal T r ∈ Ioo (5.1139872:ℝ) 8.15 := by
  obtain ⟨a,e,d⟩ := f.1
  have w := exit122 ht e
  exact ⟨w.2,by linarith only [w.1,d],(entered102 ht e).2.2⟩

/-- A single synchronized chain with the true left and right exterior cuts.
All four height bounds apply to traces of the same canonical version. -/
theorem every_optimal_window125 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      ∃ u v l r, SharpAdaptive91 classical S T u v l r ∧
        CutSet classical S (-10.134) 10.134 ⊆ CutSet classical S u r ∧
        u < -6.45 ∧ 6.45 < r ∧ 5.15 < v-u ∧ 5.15 < r-l ∧
        T u-leftSignal T u ∈ Ioo (5.1139872:ℝ) 8.15 ∧
        T v-leftSignal T v ∈ Ioo (5.932:ℝ) 7.222 ∧
        T l-leftSignal T l ∈ Ioo (5.932:ℝ) 7.222 ∧
        T r-leftSignal T r ∈ Ioo (5.1139872:ℝ) 8.15 := by
  obtain ⟨T,ht,he,hh,u,v,l,r,w,U,hu,hf,A,B,left,right,ha',hb',fL,fR⟩ := frame125 ha ho
  have e := extend_contacts ht he hf (forget91 w) left right
  have sub : CutSet classical S (-10.134) 10.134 ⊆ CutSet classical S u r := by
    intro z hz
    exact (e.cuts z ⟨(neg_lt_neg ha').trans_le hz.1.1,hz.1.2.trans_lt hb'⟩).mp hz.2
  obtain ⟨lu,lv,lh⟩ := endpoint125 hu fL
  obtain ⟨rr,rl,rh⟩ := endpoint125 ht fR
  rw [← reflect_height ht hu hf (-u),neg_neg] at lh
  exact ⟨T,ht,he,hh,u,v,l,r,w,sub,by linarith only [lu],rr,
    by linarith only [lv],rl,lh,frame_heights125 ht hu hf fL,fR.2,rh⟩


end Wits.Gaussian.V14.Staircase.Central77
end
end

-- Main127Uniform 3771ed5040fff03ed0d4811beaeabb26237a216bbd6e7ee4a88282508c3cdc1c
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 44000
set_option Elab.async false
variable {S T h : ℝ → ℝ} {u v l r x y : ℝ}

/-- The two interface widths come from entry. Any pair within the central
part is separated by at least one full central arc, even with a fifth cut. -/
theorem separate127 (w : SharpAdaptive91 classical S T u v l r)
    (hl : 5.15 < v-u) (hr : 5.15 < r-l)
    (hx : x ∈ CutSet classical S u r) (hy : y ∈ CutSet classical S u r) (xy : x < y) :
    5.15 < y-x := by
  have between := w.innerLeft.2.trans w.innerRight.1
  by_cases xu : x=u
  · have vy : v ≤ y := le_of_not_gt fun h' =>
      w.leftWing.noInteriorJump y ⟨by rwa [← xu],h'⟩ hy.2
    linarith only [xu,vy,hl]
  by_cases yr : y=r
  · have xl : x ≤ l := le_of_not_gt fun h' =>
      w.rightWing.noInteriorJump x ⟨h',by rwa [← yr]⟩ hx.2
    linarith only [yr,xl,hr]
  have vx : v ≤ x := le_of_not_gt fun h' =>
    w.leftWing.noInteriorJump x ⟨lt_of_le_of_ne hx.1.1 (Ne.symm xu),h'⟩ hx.2
  have yl : y ≤ l := le_of_not_gt fun h' =>
    w.rightWing.noInteriorJump y ⟨h',lt_of_le_of_ne hy.1.2 yr⟩ hy.2
  have xl := xy.trans_le yl
  have vy := vx.trans_lt xy
  rcases w.center with ⟨h,none⟩|⟨q,_,left,right,_,only⟩
  · have xv : x=v := le_antisymm (le_of_not_gt fun lt => none x ⟨lt,xl⟩ hx.2) vx
    have ly : l=y := le_antisymm (le_of_not_gt fun lt => none y ⟨vy,lt⟩ hy.2) yl
    linarith only [xv,ly,h.1]
  have X : x=v ∨ x=q := vx.eq_or_lt.imp Eq.symm (fun lt => (only x ⟨lt,xl⟩).mp hx.2)
  have Y : y=l ∨ y=q := yl.eq_or_lt.imp id (fun lt => (only y ⟨vy,lt⟩).mp hy.2)
  rcases X with X|X <;> rcases Y with Y|Y <;> linarith only [left.1,right.1,xy,X,Y]

/-- Uniform estimates for all jumps in the closed interval. The larger
bound on the inner cuts is conditional only on their source coordinate. -/
theorem every_optimal_uniform127 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    let J := CutSet classical S (-10.134) 10.134
    (∀ x ∈ J, ∀ y ∈ J, x < y → 5.15 < y-x) ∧
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      ∀ x ∈ J, T x-leftSignal T x ∈ Ioo (5.1139872:ℝ) 8.15 ∧
        (|x| ≤ 6.45 → T x-leftSignal T x ∈ Ioo (5.932:ℝ) 7.222) ∧
        ∀ V, V =ᵐ[classical.source] S → EssentialJump V x 5.1139872 := by
  obtain ⟨T,ht,he,hh,u,v,l,r,w,sub,_,_,a,b,h₁,h₂,h₃,h₄⟩ := every_optimal_window125 ha ho
  obtain ⟨_,_,_,_,sharp⟩ := every_optimal_both122 ha ho
  have inner (z : ℝ) (hz : Irremovable classical S z) (sz : |z| ≤ 6.45) :
      T z-leftSignal T z ∈ Ioo (5.932:ℝ) 7.222 :=
    (sharp z ⟨abs_le.mp sz,hz⟩).2.2 _ _ ((side_limits_iff ht he).mpr ⟨rfl,rfl⟩)
  have relax {d : ℝ} (hd : d ∈ Ioo (5.932:ℝ) 7.222) :
      d ∈ Ioo (5.1139872:ℝ) 8.15 := ⟨by linarith only [hd.1],by linarith only [hd.2]⟩
  refine ⟨fun _ hx _ hy xy => separate127 w a b (sub hx) (sub hy) xy,T,ht,he,hh,?_⟩
  intro x hx
  have h : T x-leftSignal T x ∈ Ioo (5.1139872:ℝ) 8.15 := by
    rcases (bracketed w.leftWing w.rightWing (w.innerLeft.2.trans w.innerRight.1)).mp
      (sub hx) with eq|eq|eq|eq|⟨mid,hi⟩
    · rwa [eq]
    · rw [eq];exact relax h₂
    · rw [eq];exact relax h₃
    · rwa [eq]
    rcases w.center with ⟨_,none⟩|⟨q,hq,_,_,_,only⟩
    · exact (none x mid hi).elim
    have eq := (only x mid).mp hi
    exact relax (inner x hi (abs_le.mpr
      ⟨by linarith only [eq,hq.1],by linarith only [eq,hq.2]⟩))
  exact ⟨h,inner x hx.2,fun _ hv => transfer_jump ht (hv.trans he) (by norm_num) h.1⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

-- Main129Gap ebd01a060c7f5dc8f4b591e33dd9f8e76def6c6c47499ce0d82f0488aa7de4dc
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T : ℝ → ℝ} {x y : ℝ}

/-- Conditional means are between the inward traces even across several
jumps. This argument does not need continuation or differentiability. -/
theorem closed_mean129 (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (hxy : x < y) : T x ≤ arcMean p S x y ∧ arcMean p S x y ≤ leftSignal T y := by
  have hp : p.source (Ioo x y) ≠ 0 := by
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h'
    exact (not_le.mpr (sub_pos.mpr hxy)) h'
  let ν := ProbabilityTheory.cond p.source (Ioo x y)
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hp
  have eh : S =ᵐ[ν] T := he.filter_mono cond_absolutelyContinuous.ae_le
  have h : ∀ᵐ z ∂ν, T x ≤ T z ∧ T z ≤ leftSignal T y := by
    filter_upwards [ae_cond_mem (μ:=p.source) (measurableSet_Ioo (a:=x) (b:=y))] with z hz
    have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
    refine ⟨hm hz.1.le,?_⟩
    have ub : BddAbove (T '' Iio y) := by
      refine ⟨T y,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact hm (le_of_lt hu)
    exact le_csSup ub ⟨z,hz.2,rfl⟩
  have hi : Integrable T ν := by
    apply (integrable_const (μ:=ν) (|T x| + |leftSignal T y|)).mono' ht.1.sig.aestronglyMeasurable
    filter_upwards [h] with z hz
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (T x),abs_nonneg (leftSignal T y),hz.1],
      by linarith [le_abs_self (leftSignal T y),abs_nonneg (T x),hz.2]⟩
  have h₁ := integral_mono_ae (integrable_const (T x)) hi (h.mono fun _ hz => hz.1)
  have h₂ := integral_mono_ae hi (integrable_const (leftSignal T y)) (h.mono fun _ hz => hz.2)
  change T x ≤ (∫ z, S z ∂ν) ∧ (∫ z, S z ∂ν) ≤ leftSignal T y
  rw [integral_congr_ae eh]
  simpa only [integral_const,probReal_univ,one_smul] using And.intro h₁ h₂

/-- Any two adjacent observations on opposite sides of a genuine switch
have the same certified lower gap, even if either observation is wider
than the adjacent branch. -/
theorem every_optimal_gap129 {h : ℝ → ℝ} (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum)
    (hy : y ∈ CutSet classical S (-10.134) 10.134)
    {z : ℝ} (hl : x < y) (hr : y < z) :
    5.1139872 < arcMean classical S y z - arcMean classical S x y ∧
      (|y| ≤ 6.45 → 5.932 < arcMean classical S y z - arcMean classical S x y) := by
  obtain ⟨_,T,ht,he,_,j⟩ := every_optimal_uniform127 ha ho
  have u := (closed_mean129 ht he hl).2
  have v := (closed_mean129 ht he hr).1
  have gap := sub_le_sub v u
  exact ⟨(j y hy).1.1.trans_le gap,fun hc => ((j y hy).2.1 hc).1.trans_le gap⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

-- Main129Cells 4f486041d872389685f05412d54a468aa7f2c46f6029f80f9a4adde61552dde6
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000
set_option Elab.async false
set_option autoImplicit false

/-- Only use cells whose *entire* closed source span is covered by
the gap theorem. The last eligible subcell ends at 10.1325. -/
def admissible129 (d : Mark) : Prop := reduced106 d ∧
  (5*d.row+d.sub < 4053 → 456 ≤ d.gap)

theorem gap_cells129 : Actual (fun y => ∀ d : Mark, d.tracks y →
    5*d.row+d.sub < 4053 → 456 ≤ d.gap) := by
  intro T ht a p q hw ha hp hq hn hm d hd small
  have hs : 5*(d.row:ℝ)+d.sub+1 ≤ 4053 := by
    exact_mod_cast (show 5*d.row+d.sub+1 ≤ 4053 by omega)
  have hu : p ≤ (5*(d.row:ℝ)+d.sub+1)/400 := hd.2.1.2
  have cut : p ∈ CutSet classical T (-10.134) 10.134 :=
    ⟨⟨by linarith only [hw.1],by linarith only [hu,hs]⟩,
      (Wits.Gaussian.V14.Staircase.irremovable_iff (S:=T) ht Filter.EventuallyEq.rfl).mpr hp⟩
  have low := (every_optimal_gap129 ht.1 ht.2.1 cut hn.1 hm.1).1
  rw [same_mean105,same_mean105] at low
  have high : μ T p q - μ T a p ≤ (2101+(d.gap:ℝ))/500 := hd.2.2.2
  have gt : (455:ℝ) < d.gap := by linarith only [low,high]
  have hn' : 455 < d.gap := by exact_mod_cast gt
  omega



theorem covered129
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => ∃ d : Mark, d.tracks y ∧ admissible129 d) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨d,hd,h⟩ := covered106 hpast he T ht a p q hw ha hp hq hn hm
  exact ⟨d,hd,h,gap_cells129 T ht a p q hw ha hp hq hn hm d hd⟩


end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

-- Main124Actual 50feb2c3ed1d8c681d233aca57cb91f9a2dc7000670ec219496bf14d4ede0d13
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 50000
set_option Elab.async false






end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

-- Main128Signed c69aeedf3d201f72b0c0059e4e9a0907d98bb700ad8eac83fe7734f36f1a0237
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase
open Wits.Gaussian.V14.Staircase.Central77
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 44000
set_option Elab.async false
variable {S h : ℝ → ℝ} {y : ℝ}




end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

-- Main134Cover 425e98471a2b025ac5d76264b5e5a6799bedcbabe2d6dfd0f013d91cf7e315ec
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
set_option Elab.async false
set_option autoImplicit false











end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

-- Main140Window 73ce627e0a4e69f27e3d3e5dada656d44cc09790ae21514ef2b628056e40f690
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Geo.OuterTrial.FineGate
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 44000
set_option Elab.async false
variable {S T U h : ℝ → ℝ} {u v l r b x y : ℝ}

theorem every_optimal_window140 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum)
    (pass : ∀ V ∈ classical.canonical, Passage classical V) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      ∃ u v l r, SharpAdaptive91 classical S T u v l r ∧
        CutSet classical S (-12.434) 12.434 ⊆ CutSet classical S u r ∧
        u < -6.45 ∧ 6.45 < r ∧ 5.15 < v-u ∧ 5.15 < r-l ∧
        T u-leftSignal T u ∈ Ioo (5.1139872:ℝ) 8.15 ∧
        T v-leftSignal T v ∈ Ioo (5.932:ℝ) 7.222 ∧
        T l-leftSignal T l ∈ Ioo (5.932:ℝ) 7.222 ∧
        T r-leftSignal T r ∈ Ioo (5.1139872:ℝ) 8.15 := by
  obtain ⟨T,ht,he,hh,u,v,l,r,w,U,hu,hf,A,B,left,right,ha',hb',fL,fR⟩ := frame125 ha ho
  have sub : CutSet classical S (-12.434) 12.434 ⊆ CutSet classical S u r := by
    intro z hz
    exact enclosed137 ht he hu hf fL fR pass
      ⟨⟨by linarith only [ha',hz.1.1],by linarith only [hb',hz.1.2]⟩,hz.2⟩
  obtain ⟨lu,lv,lh⟩ := endpoint125 hu fL
  obtain ⟨rr,rl,rh⟩ := endpoint125 ht fR
  rw [← reflect_height ht hu hf (-u),neg_neg] at lh
  exact ⟨T,ht,he,hh,u,v,l,r,w,sub,by linarith only [lu],rr,
    by linarith only [lv],rl,lh,frame_heights125 ht hu hf fL,fR.2,rh⟩

theorem every_optimal_uniform140 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum)
    (pass : ∀ V ∈ classical.canonical, Passage classical V) :
    let J := CutSet classical S (-12.434) 12.434
    (∀ x ∈ J, ∀ y ∈ J, x < y → 5.15 < y-x) ∧
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      ∀ x ∈ J, T x-leftSignal T x ∈ Ioo (5.1139872:ℝ) 8.15 ∧
        (|x| ≤ 6.45 → T x-leftSignal T x ∈ Ioo (5.932:ℝ) 7.222) ∧
        ∀ V, V =ᵐ[classical.source] S → EssentialJump V x 5.1139872 := by
  obtain ⟨T,ht,he,hh,u,v,l,r,w,sub,_,_,a,b,h₁,h₂,h₃,h₄⟩ := every_optimal_window140 ha ho pass
  obtain ⟨_,_,_,_,sharp⟩ := every_optimal_both122 ha ho
  have inner (z : ℝ) (hz : Irremovable classical S z) (sz : |z| ≤ 6.45) :
      T z-leftSignal T z ∈ Ioo (5.932:ℝ) 7.222 :=
    (sharp z ⟨abs_le.mp sz,hz⟩).2.2 _ _ ((side_limits_iff ht he).mpr ⟨rfl,rfl⟩)
  have relax {d : ℝ} (hd : d ∈ Ioo (5.932:ℝ) 7.222) :
      d ∈ Ioo (5.1139872:ℝ) 8.15 := ⟨by linarith only [hd.1],by linarith only [hd.2]⟩
  refine ⟨fun _ hx _ hy xy => separate127 w a b (sub hx) (sub hy) xy,T,ht,he,hh,?_⟩
  intro x hx
  have h : T x-leftSignal T x ∈ Ioo (5.1139872:ℝ) 8.15 := by
    rcases (bracketed w.leftWing w.rightWing (w.innerLeft.2.trans w.innerRight.1)).mp
      (sub hx) with eq|eq|eq|eq|⟨mid,hi⟩
    · rwa [eq]
    · rw [eq];exact relax h₂
    · rw [eq];exact relax h₃
    · rwa [eq]
    rcases w.center with ⟨_,none⟩|⟨q,hq,_,_,_,only⟩
    · exact (none x mid hi).elim
    have eq := (only x mid).mp hi
    exact relax (inner x hi (abs_le.mpr
      ⟨by linarith only [eq,hq.1],by linarith only [eq,hq.2]⟩))
  exact ⟨h,inner x hx.2,fun _ hv => transfer_jump ht (hv.trans he) (by norm_num) h.1⟩

theorem every_optimal_gap140 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum)
    (pass : ∀ V ∈ classical.canonical, Passage classical V)
    (hy : y ∈ CutSet classical S (-12.434) 12.434)
    {z : ℝ} (hl : x < y) (hr : y < z) :
    5.1139872 < arcMean classical S y z - arcMean classical S x y ∧
      (|y| ≤ 6.45 → 5.932 < arcMean classical S y z - arcMean classical S x y) := by
  obtain ⟨_,T,ht,he,_,j⟩ := every_optimal_uniform140 ha ho pass
  have u := (closed_mean129 ht he hl).2
  have v := (closed_mean129 ht he hr).1
  have gap := sub_le_sub v u
  exact ⟨(j y hy).1.1.trans_le gap,fun hc => ((j y hy).2.1 hc).1.trans_le gap⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

-- Main140Cells dd9747f3f54879a14e17bfa241b208dce3050860db0b17219174f254a8be4e22
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000
set_option Elab.async false
set_option autoImplicit false

theorem gap_cells140 (pass : ∀ V ∈ classical.canonical, Passage classical V) : Actual (fun y => ∀ d : Mark, d.tracks y →
    5*d.row+d.sub < 4973 → 456 ≤ d.gap) := by
  intro T ht a p q hw ha hp hq hn hm d hd small
  have hs : 5*(d.row:ℝ)+d.sub+1 ≤ 4973 := by
    exact_mod_cast (show 5*d.row+d.sub+1 ≤ 4973 by omega)
  have hu : p ≤ (5*(d.row:ℝ)+d.sub+1)/400 := hd.2.1.2
  have cut : p ∈ CutSet classical T (-12.434) 12.434 :=
    ⟨⟨by linarith only [hw.1],by linarith only [hu,hs]⟩,
      (Wits.Gaussian.V14.Staircase.irremovable_iff (S:=T) ht Filter.EventuallyEq.rfl).mpr hp⟩
  have low := (every_optimal_gap140 ht.1 ht.2.1 pass cut hn.1 hm.1).1
  rw [same_mean105,same_mean105] at low
  have high : μ T p q - μ T a p ≤ (2101+(d.gap:ℝ))/500 := hd.2.2.2
  have gt : (455:ℝ) < d.gap := by linarith only [low,high]
  have hn' : 455 < d.gap := by exact_mod_cast gt
  omega




end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end

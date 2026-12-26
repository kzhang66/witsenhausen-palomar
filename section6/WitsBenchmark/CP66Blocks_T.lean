/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP48Direct_T
public import WitsBenchmark.V14CP57Reduction
public import WitsBenchmark.V14NewRapidRows34Upper42
public import WitsBenchmark.V14CP62Sweep

@[expose] public section

section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.Continuation
open Parameters Transfer Central Local Local.Low Trace Packet PacketEstimate
open Saving.Near Geo.OuterTrial.FineGate
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {x a b q ℓ r c : ℝ}

/-- One analytic extension at each point, including both one-sided traces.
    At the right endpoint the arc takes the left trace by definition. -/
def AnalyticPiece (T : ℝ → ℝ) (ℓ a q : ℝ) :=
  ∀ y ∈ Icc ℓ (a+q), ∃ F : ℝ → ℝ, AnalyticAt ℝ F y ∧
    deriv F y ∈ Ioo (0:ℝ) 0.57 ∧ F y = arc T a q y ∧
    F =ᶠ[𝓝[Icc ℓ (a+q)] y] arc T a q

def Outgoing (T : ℝ → ℝ) (a q : ℝ) :=
  ∀ z ∈ Icc (0:ℝ) q, 0 ≤ arc T a q (a+z)-a ∧
    arc T a q (a+z)-a ≤ 0.20*z ∧ arc T a q (a+z)-a < 0.90

theorem later_charts (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b) :
    AnalyticPiece T ℓ a q ∧ Outgoing T a q := by
  have hq : 0 < q := by linarith only [hs.advance.1]
  obtain ⟨hc,he,ho⟩ := entered_arc ht hk hi hs.reached
  constructor
  · intro y hy
    rcases le_or_gt y a with hlow|hhigh
    · obtain ⟨heq,han,hder⟩ := incoming_branch ht hk hi (show y ∈ Icc ℓ a from ⟨hy.1,hlow⟩)
      have hm : arc T a q y ∈ basin (R (p.fit T)) a := by
        rw [arc_left hq hlow]
        rcases hy.1.eq_or_lt with hy'|hy'
        · subst y
          obtain ⟨_,hd⟩ := hi.profile
          exact hd.2.1
        obtain ⟨_,hd⟩ := hi.profile
        apply (hd.2.2.2.2.2.2.1 y ⟨hy',hlow⟩).2
        rw [← arc_left (T:=T) hq hlow]
        exact ho y hy
      have hb : IsOpen (basin (R (p.fit T)) a) :=
        (isOpen_lt (actual ht).diff.continuous continuous_const).connectedComponentIn
      have hh : ∀ᶠ u in 𝓝[Icc ℓ (a+q)] y, arc T a q u ∈ basin (R (p.fit T)) a :=
        (hc y hy) (hb.mem_nhds hm)
      refine ⟨inverseBranch (R (p.fit T)) a,han,
        ⟨hder.1,hder.2.trans_le ((limits a).2.2.1.trans (by norm_num))⟩,
        heq.trans (arc_left hq hlow).symm,?_⟩
      filter_upwards [hh,self_mem_nhdsWithin] with u hu hu'
      exact (physical_branch ht hu (ho u hu')).1
    have hsub (v : ℝ) (hv : a ≤ v) (hu : v ≤ a+q) : v-a ∈ Icc 0 q :=
      ⟨sub_nonneg.mpr hv,by linarith only [hu]⟩
    have hz := hs.reached.regular _ (hsub _ hhigh.le hy.2)
    rw [←arc_right,show a+(y-a)=y by ring] at hz
    obtain ⟨F,hF,h0,h1,h2,h3⟩ := hz
    rw [show a+(y-a)=y by ring] at hF h0 h1 h2 h3
    refine ⟨F,hF,⟨h1,h2⟩,h0,?_⟩
    filter_upwards [h3.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      (eventually_gt_nhds hhigh).filter_mono nhdsWithin_le_nhds] with v hv hv' hv''
    have h := hsub _ hv''.le hv'.2
    have hz' := hs.reached.slab _ h
    rw [←arc_right,show a+(v-a)=v by ring] at hz'
    exact hv h _ (ho _ hv') hz'.2.2.1
  intro z hz
  rw [arc_right]
  have h := hs.reached.slab z hz
  exact ⟨h.2.1,h.2.2.2.1,h.2.2.1⟩

theorem last_choice (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04) (y : ℝ) :
    Last 0.04 (R (p.fit T)) y (T y) := by
  obtain ⟨s,hs,rfl⟩ := p.canonical_stream ht
  rw [(p.in_canonical hs).2,← hk]
  exact p.signal_last s y

theorem first_charts (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04)
    (hj : Junction (R (p.fit T)) x a ℓ) (hr : Regular (R (p.fit T)) a ℓ r)
    (he : Geo.Exterior (R (p.fit T)) T a b r) :
    AnalyticPiece T ℓ a (r-a) ∧ Outgoing T a (r-a) := by
  let G := inverseBranch (R (p.fit T)) a
  have hadd : a+(r-a)=r := by ring
  have hg : EqOn G (arc T a (r-a)) (Icc ℓ r) := by
    intro y hy
    unfold arc
    rw [hadd]
    rcases hy.2.eq_or_lt with h|h
    · subst y
      rw [if_pos rfl]
      exact he.left
    rw [if_neg h.ne]
    have ho := (last_choice ht hk y).1
    rcases le_or_gt a y with ha|ha
    · exact (physical_branch ht ((he.preceding y ⟨ha,h⟩).2 _ ho) ho).1
    rcases hy.1.eq_or_lt with hl|hl
    · subst y
      obtain ⟨u,_,w,hw,huw,hall⟩ := hj.count
      have hw' := (hall w).mpr (Or.inr rfl)
      have hu := (last_choice ht hk ℓ).2 w hw'
      rcases (hall _).mp ho with h'|h'
      · linarith only [huw,hu,h']
      exact (physical_branch ht hw hw').1.trans h'.symm
    have hn : ¬Tie (R (p.fit T)) y := fun h' =>
      hl.ne ((hj.unique _ ⟨hj.cut.1.trans hl.le,ha.le⟩).mp h').symm
    have hc := (hj.higher _ ⟨hl.le,ha.le⟩).1
    rcases lt_trichotomy (G y) (T y) with hu|hu|hu
    · exact (hn ⟨_,_,hu,hc,ho⟩).elim
    · exact hu
    exact (hn ⟨_,_,hu,ho,hc⟩).elim
  constructor
  · intro y hy
    rw [hadd] at hy
    have hv := hr y hy
    refine ⟨G,hv.1,⟨hv.2.2.2.1,hv.2.2.2.2.trans (by norm_num)⟩,hg hy,?_⟩
    rw [hadd]
    filter_upwards [self_mem_nhdsWithin] with v hv'
    exact hg hv'
  intro z hz
  have hy : a+z ∈ Icc a r := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hy' : a+z ∈ Icc ℓ r := ⟨hj.cut.2.trans hy.1,hy.2⟩
  rw [←hg hy']
  have hl : G a ≤ G (a+z) := he.strict.monotoneOn (left_mem_Icc.mpr (hy.1.trans hy.2)) hy hy.1
  have hf : G a = a := he.fixed
  have hc : ContinuousOn G (Icc ℓ r) :=
    fun _ hv => (hr _ hv).1.continuousAt.continuousWithinAt
  have hu := secant_le (t:=0.042) hc (fun v hv =>
    ⟨(hr _ (Ioo_subset_Icc_self hv)).1.differentiableAt.hasDerivAt,
      (hr _ (Ioo_subset_Icc_self hv)).2.2.2.2⟩) hj.cut.2 hy.2 hy.1
  have hb : |G (a+z)-a| < 0.175 := (hr _ hy').2.1
  exact ⟨by linarith only [hl,hf],by linarith only [hu,hf,hz.1],
    (abs_lt.mp hb).2.trans (by norm_num)⟩


theorem trace_pair (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04)
    (hh : ExactlyTwo (R (p.fit T)) a b r) :
    ∀ v, Opt 0.04 (R (p.fit T)) r v ↔ v = leftSignal T r ∨ v = T r := by
  obtain ⟨u,_,w,_,huw,h⟩ := hh
  have hlast := last_choice ht hk r
  have hfirst := least_trace (T:=T) (show (0:ℝ) < 0.04 by norm_num)
    (actual ht).diff.continuous (fun z => (last_choice ht hk z).1) r
  have hr : T r = w := by
    rcases (h _).mp hlast.1 with hh|hh
    · exact (not_lt_of_ge (hlast.2 _ ((h _).mpr (Or.inr rfl))) (hh ▸ huw)).elim
    exact hh
  have hl : leftSignal T r = u := by
    rcases (h _).mp hfirst.1 with hh|hh
    · exact hh
    have hb := hfirst.2 _ ((h _).mpr (Or.inl rfl))
    rw [hh] at hb
    exact (not_lt_of_ge hb huw).elim
  intro v
  rw [hr,hl]
  exact h v

def IncomingTable (T f : ℝ → ℝ) (ℓ a : ℝ) : Prop :=
  IncomingData T f ℓ a ∧
  (a ≤ 20 → a-ℓ ∈ Icc (1.9:ℝ) 4.78) ∧
  (20 < a → a < 25 → a-ℓ ∈ Icc (1.9:ℝ) 5.1) ∧
  (25 ≤ a → a ≤ 26 → a-ℓ ∈ Icc (2.5:ℝ) 5.1) ∧
  (26 < a → a ≤ 34 → a-ℓ ∈ Icc (2.5:ℝ) 5.65) ∧
  (34 < a → a ≤ 41 → a-ℓ ∈ Icc (2.5:ℝ) 6.1) ∧
  a - T ℓ ∈ Ioo (0:ℝ) 0.46 ∧
  ∀ y ∈ Icc ℓ a, inverseBranch f a y = T y ∧ AnalyticAt ℝ (inverseBranch f a) y ∧
    deriv (inverseBranch f a) y ∈ Ioo (0:ℝ) 0.093 ∧
    (20 ≤ a → deriv (inverseBranch f a) y < 0.074)

theorem incoming_table (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) :
    IncomingTable T (R (p.fit T)) ℓ a := by
  have hd := hi.length
  unfold minLength maxLength at hd
  refine ⟨hi,?_,?_,?_,?_,?_,hi.offset,?_⟩
  · intro h
    simpa only [if_pos h,if_pos (show a<25 by linarith)] using hd
  · intro h g
    simpa only [if_neg (not_le.mpr h),if_pos g,if_pos (show a≤26 by linarith)] using hd
  · intro h g
    simpa only [if_neg (not_lt.mpr h),if_neg (show ¬a≤20 by linarith),if_pos g] using hd
  · intro h g
    simpa only [if_neg (show ¬a<25 by linarith),if_neg (show ¬a≤20 by linarith),
      if_neg (not_le.mpr h),if_pos g] using hd
  · intro h _
    simpa only [if_neg (show ¬a<25 by linarith),if_neg (show ¬a≤20 by linarith),
      if_neg (show ¬a≤26 by linarith),if_neg (not_le.mpr h)] using hd
  intro y hy
  obtain ⟨he,ha,h⟩ := incoming_branch ht hk hi hy
  refine ⟨he,ha,⟨h.1,h.2.trans_le (limits a).2.2.1⟩,fun h' => ?_⟩
  simpa only [boundSlope,if_neg (not_lt.mpr h')] using h.2

structure Switch (T f : ℝ → ℝ) (a q b : ℝ) : Prop where
  next : Geo.Next f a b
  inside : a+q ∈ Ioo a b
  cut : ∀ y ∈ Icc a b, Tie f y ↔ y=a+q
  pair : ∀ v, Opt 0.04 f (a+q) v ↔ v = leftSignal T (a+q) ∨ v = T (a+q)
  risk : f b < 0.22
  beyond : 25 ≤ b → 2.5 ≤ T (a+q)-(a+q)
  outgoing : Outgoing T a q

theorem switch_unique {q' : ℝ} (h : Switch T f a q b) (h' : Switch T f a q' c) :
    b=c ∧ q=q' := by
  have hb := Geo.next_unique h.next h'.next
  subst c
  have hx := Ioo_subset_Icc_self h.inside
  exact ⟨rfl,add_left_cancel ((h'.cut _ hx).mp ((h.cut _ hx).mpr rfl))⟩

def First (T f : ℝ → ℝ) (a q b : ℝ) :=
  q ∈ Ioo (2.45:ℝ) 4.15 ∧ T (a+q)-(a+q) ∈ Ioo (1.9:ℝ) 4.33 ∧
  5.075 < T (a+q)-leftSignal T (a+q) ∧ f (T (a+q)) < 0.24 ∧
  b ∈ Ioo (10.134:ℝ) 19.70 ∧
  ∃ ℓ < a, AnalyticPiece T ℓ a q

def Later (T f : ℝ → ℝ) (a q : ℝ) :=
  q ∈ Ioo (2.30:ℝ) 5.75 ∧ T (a+q)-(a+q) ∈ Ico (1.9:ℝ) 5.85 ∧
  4.2 < T (a+q)-leftSignal T (a+q) ∧ f (T (a+q)) < 0.22 ∧
  ∃ ℓ < a, IncomingTable T f ℓ a ∧ AnalyticPiece T ℓ a q

/-- Appendix E.10, with the first exterior center explicitly distinguished.
    There is no restriction b ≤ 41 on the successor in Switch.beyond. -/
def Advance41 (T f : ℝ → ℝ) :=
  ∃ a₁ ∈ Ioo (4:ℝ) 11.222, Center f a₁ ∧
    (∀ a, Center f a → 4 < a → a₁ ≤ a) ∧
    ∀ a ∈ Ioc (4:ℝ) 41, Center f a →
      ∃! z : ℝ × ℝ, Switch T f a z.1 z.2 ∧
        (if a=a₁ then First T f a z.1 z.2 else Later T f a z.1)

/-- The geometry follows directly from Passage, independently of the sharper
    lower and upper curvature comparisons of E.16. -/
theorem of_passage (ht : T ∈ p.canonical) (hk : p.k^2 = 0.04)
    (h : Passage p T) : Advance41 T (R (p.fit T)) := by
  obtain ⟨c,a,b,ℓ,r,hc,hj,he,hr,_,hen,hb,hi,⟨_,_,_,hchain,hend⟩,_⟩ := h
  have hmin : ∀ y, Center (R (p.fit T)) y → 4 < y → a ≤ y :=
    fun _ hy hw => hj.pair.2.2.2 _ hy ((abs_le.mp hc).2.trans_lt hw)
  refine ⟨a,he.start,hj.pair.2.1,hmin,?_⟩
  intro y hy hcy
  rcases (hmin _ hcy hy.1).eq_or_lt with hya|hya
  · subst y
    obtain ⟨hchart,hout⟩ := first_charts ht hk hj hr he
    have hl : a+(r-a)=r := by ring
    have hsw : Switch T (R (p.fit T)) a (r-a) b := by
      refine ⟨he.incoming.next,?_,?_,?_,hen.2.2.2.2.2.1,?_,hout⟩
      · rw [hl]
        exact ⟨by linarith only [he.distance.1],by linarith only [hen.2.2.2.2.2.2.1.1]⟩
      · rw [hl]
        exact he.unique
      · rw [hl]
        exact trace_pair ht hk he.two
      intro h'
      linarith only [hb.2,h']
    refine ⟨(r-a,b),⟨hsw,?_⟩,?_⟩
    · simp only [if_pos rfl,First,hl]
      exact ⟨hen.1,hen.2.1,hen.2.2.1,hen.2.2.2.1,hb,ℓ,by linarith only [hj.right.1],hchart⟩
    rintro ⟨q',b'⟩ ⟨hs',_⟩
    obtain ⟨hb',hq'⟩ := switch_unique hs' hsw
    exact Prod.ext hq' hb'
  have hby := he.incoming.next.2.2.2 _ hcy hya
  obtain ⟨u,q,d,_,hi',hs⟩ := state_at hchain hi (by linarith only [he.start.1,hen.1.1])
    hcy hby (hy.2.trans_lt hend)
  obtain ⟨hchart,hout⟩ := later_charts ht hk hi' hs
  have hsw : Switch T (R (p.fit T)) y q d :=
    ⟨hs.next,⟨by linarith only [hs.advance.1],
      by linarith only [hs.incoming.length.1,(limits d).1]⟩,hs.unique,hs.ties,hs.incoming.risk,
      hs.beyond,hout⟩
  refine ⟨(q,d),⟨hsw,?_⟩,?_⟩
  · rw [if_neg hya.ne']
    exact ⟨hs.advance,hs.displacement,hs.incoming.jump,hs.nextRisk,u,
      by linarith only [hi'.length.1,(limits y).1],incoming_table ht hk hi',hchart⟩
  rintro ⟨q',b'⟩ ⟨hs',_⟩
  obtain ⟨hb',hq'⟩ := switch_unique hs' hsw
  exact Prod.ext hq' hb'

theorem both_sides (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (h : ∀ S ∈ p.canonical, Passage p S) :
    Advance41 T (R (p.fit T)) ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
      Advance41 U (fun y => R (p.fit T) (-y)) := by
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  obtain ⟨U,hu,hflip,hr⟩ := Geo.reflected ht
  rw [show (fun y => R (p.fit T) (-y)) = R (p.fit U) from (funext hr).symm]
  exact ⟨of_passage ht hk' (h T ht),U,hu,hflip,of_passage hu hk' (h U hu)⟩

end Wits.Gaussian.V14.Adjacent.Continuation
end

end
section
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Parameters Local Local.Low Trace Packet PacketEstimate
open Adjacent.Continuation Saving.Near
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a b x l r : ℝ}

/-- The first line of E.10 with uniqueness, the actual two traces,
    and the incoming estimates at the second center. -/
def FirstExterior (T f : ℝ → ℝ) :=
  ∃ a ∈ Ioo (4:ℝ) 11.222, Center f a ∧ (∀ y, Center f y → 4 < y → a ≤ y) ∧
    ∃! z : ℝ × ℝ, Switch T f a z.1 z.2 ∧ First T f a z.1 z.2 ∧
      IncomingData T f (a+z.1) z.2 ∧ IncomingTable T f (a+z.1) z.2 ∧
      T (a+z.1)-(a+z.1) ∈ Ioo (2.0116:ℝ) 4.3204 ∧
      z.2-(a+z.1) ∈ Ioo (2.0116:ℝ) 4.765402

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas

end

end
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open PacketEstimate
set_option maxHeartbeats 15000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {r a q L : ℝ}

def Expensive (T f : ℝ → ℝ) (r a : ℝ) : Prop :=
  a ≤ 28.75 ∧ IncomingData T f r a ∧ ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
    NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
    ∃ u, Candidate T f a q u ∧ 0.27 ≤ f u

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

end

end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Saving.Near
open Adjacent.Continuation Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas

set_option maxHeartbeats 4700000
set_option maxRecDepth 32000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {a b c d e x y l q r s t u v w : ℝ}

/-- A separated candidate at the end of a genuine outgoing chart has
to use the *right* optimal value of any complete switch at that center.
The argument also identifies the departure, even when its a priori
upper bound is past the following center. -/
theorem candidate_of_switch (hs : Switch T f a s b)
    (ho : Reach T f a q) (hu : Candidate T f a q u) :
    q=s ∧ u=T (a+q) := by
  have hq : 0 ≤ q := by linarith only [ho.lower]
  have hl := ho.slab q ⟨hq,le_rfl⟩
  simp only [sideValue,if_true] at hl
  have hd : leftSignal T (a+q) < u := by linarith only [hl.2.2.1,hu.spread]
  have ht : Tie f (a+q) := ⟨_,_,hd,hl.1,hu.chosen⟩
  have hsq : q ≤ s := by
    apply le_of_not_gt
    intro h
    obtain ⟨j,k,hjk,hj,hk⟩ := (hs.cut _ (Ioo_subset_Icc_self hs.inside)).mpr rfl
    have he := ho.unique s ⟨by linarith only [hs.inside.1],h⟩
    exact hjk.ne ((he _ hj).trans (he _ hk).symm)
  have he := add_left_cancel ((hs.cut _ ⟨by linarith only [hq],
    by linarith only [hsq,hs.inside.2]⟩).mp ht)
  subst s
  exact ⟨rfl,((hs.pair _).mp hu.chosen).resolve_left hd.ne'⟩

theorem all_at_cut (h : Advance41 T f) (ha : a ∈ Ioc (4:ℝ) 41)
    (hc : Center f a) (ho : Reach T f a q) (hu : Candidate T f a q u) :
    u=T (a+q) ∧ f u < 0.24 := by
  obtain ⟨a₁,_,_,_,hs⟩ := h
  obtain ⟨⟨s,b⟩,⟨hw,hh⟩,_⟩ := hs a ha hc
  change Switch T f a s b at hw
  change if a=a₁ then First T f a s b else Later T f a s at hh
  obtain ⟨rfl,rfl⟩ := candidate_of_switch hw ho hu
  refine ⟨rfl,?_⟩
  split at hh
  · exact hh.2.2.2.1
  exact hh.2.2.2.1.trans (by norm_num)

/-- Excludes expensive alternatives also at the *first* exterior center,
which may itself be above the 10.134 threshold. -/
theorem no_high_of_advance (h : Advance41 T f) (r a : ℝ) :
    ¬ Expensive T f r a := by
  rintro ⟨ha,hi,L,q,_,_,_,_,_,ho,u,hu,hv⟩
  have hc := all_at_cut h (a:=a) ⟨by linarith only [hi.first],by linarith only [ha]⟩
    hi.center ho hu
  linarith only [hc.2,hv]

theorem no_high_of_passage (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (h : Passage p T) (r a : ℝ) : ¬ Expensive T (R (p.fit T)) r a :=
  no_high_of_advance (of_passage ht hk h) r a

/-- The slope bound in IncomingData implies the particular ratio
needed in Entered, without relying on an extra bound on its witness β. -/
theorem reenter (hi : IncomingData T f r b)
    (hq : r-a ∈ Ioo (2.45:ℝ) 4.15) (hd : T r-r ∈ Ioo (1.9:ℝ) 4.33)
    (hj : 5.075 < T r-leftSignal T r) (he : b-r ∈ Ioo (2.0116:ℝ) 4.765402) :
    Saving.Entered f T a b r := by
  obtain ⟨β,hc,hm,hu,hv,hr,hb,ho,hs,_⟩ := hi.profile
  have hl : 0 < T r-r := by linarith only [hd.1]
  have hd' : ∀ y ∈ Icc r b, AnalyticAt ℝ (inverseBranch f b) y ∧
      0 < deriv (inverseBranch f b) y ∧ deriv (inverseBranch f b) y < 0.093 := by
    intro y hy
    obtain ⟨h1,h2,h3⟩ := hs y hy
    exact ⟨h1,h2,h3.trans_le (limits b).2.2.1⟩
  have hy : (b-T r)/(T r-r) < 0.103 :=
    ratio_by_slope (sub_pos.mp hl) hu hr hb hd' (by norm_num) (by norm_num)
  exact ⟨hq,hd,hj,hi.traceRisk,(div_lt_iff₀ hl).mp hy,hi.risk,
    ⟨by linarith only [he.1],by linarith only [he.2]⟩,hc,hm,hu,hv,hr,hb,ho,hd',hy⟩

/-- Align the two public theorems on the same first branch.
The unique switch is aligned with the actual junction by its tie. -/
theorem first_identified (hx : |x| ≤ 4) (hj : Junction f x a l)
    (he : Exterior f T a b r) (hf : FirstExterior T f) :
    Saving.Entered f T a b r ∧ b ∈ Ioo (10.134:ℝ) 19.70 ∧ IncomingData T f r b := by
  obtain ⟨c,hc,hy,hm,⟨q,d⟩,⟨hw,hh,hi,_,_,hd⟩,_⟩ := hf
  change Switch T f c q d at hw
  change First T f c q d at hh
  change IncomingData T f (c+q) d at hi
  change d-(c+q) ∈ Ioo (2.0116:ℝ) 4.765402 at hd
  have hac : a=c := le_antisymm
    (hj.pair.2.2.2 c hy ((abs_le.mp hx).2.trans_lt hc.1)) (hm a hj.pair.2.1 he.start.1)
  subst c
  have hbd := Geo.next_unique he.incoming.next hw.next
  subst d
  have hqr : a+q=r :=
    (he.unique _ (Ioo_subset_Icc_self hw.inside)).mp
      ((hw.cut _ (Ioo_subset_Icc_self hw.inside)).mpr rfl)
  subst r
  exact ⟨reenter hi (by simpa only [add_sub_cancel_left] using hh.1)
    hh.2.1 hh.2.2.1 hd,hh.2.2.2.2.1,hi⟩

/-- The conclusion of the public theorem Screen.seven. -/
def Screened (T f : ℝ → ℝ) : Prop :=
  ∀ ⦃r a⦄, IncomingData T f r a →
    ∃ k ≤ 7, ∃ b, Chain T f k a b ∧
      (∀ x ∈ Ico a b, Center f x → ∃! z : ℝ × ℝ, Step T f x z.1 z.2) ∧
      (41 < b ∨ (k < 5 ∧ ∃ t, Expensive T f t b))

/-- A possible obstruction must be on the actual chain, reached from
the true first exterior by at most four further steps. -/
def Blocked (T f : ℝ → ℝ) : Prop :=
  ∃ x a b l r, |x| ≤ 4 ∧ Junction f x a l ∧ Exterior f T a b r ∧
    Regular f a l r ∧ PacketEstimate.Separated f x a l ∧
    Saving.Entered f T a b r ∧ b ∈ Ioo (10.134:ℝ) 19.70 ∧ IncomingData T f r b ∧
    ∃ j < 5, ∃ d t, Chain T f j b d ∧ Expensive T f t d

theorem passage_or_blocked (hc : MainAndOuter (R (p.fit T)) T)
    (hf : FirstExterior T (R (p.fit T))) (hs : Screened T (R (p.fit T))) :
    Passage p T ∨ Blocked T (R (p.fit T)) := by
  obtain ⟨x,a,b,_,l,r,hx,hj,he,_,hr,hsep⟩ := hc.2.2
  obtain ⟨hen,hb,hi⟩ := first_identified hx hj he hf
  obtain ⟨j,hj',d,hchain,hall,hend⟩ := hs hi
  rcases hend with hend|⟨hj5,t,hhigh⟩
  · left
    refine ⟨x,a,b,l,r,hx,hj,he,hr,hsep,hen,hb,hi,⟨j,by omega,d,hchain,hend⟩,?_⟩
    intro z hz hc
    rcases hz.1.eq_or_lt with hza|hza
    · subst z
      exact Or.inl ⟨rfl,he.incoming.next,he.two,he.unique⟩
    have hl := he.incoming.next.2.2.2 z hc hza
    exact Or.inr ⟨hl,hall z ⟨hl,hz.2.trans_lt hend⟩ hc⟩
  exact Or.inr ⟨x,a,b,l,r,hx,hj,he,hr,hsep,hen,hb,hi,j,hj5,d,t,hchain,hhigh⟩

theorem passage_iff_unblocked (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hc : MainAndOuter (R (p.fit T)) T) (hf : FirstExterior T (R (p.fit T)))
    (hs : Screened T (R (p.fit T))) :
    Passage p T ↔ ¬ Blocked T (R (p.fit T)) := by
  constructor
  · rintro h ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,d,t,_,hh⟩
    exact no_high_of_passage ht hk h t d hh
  exact (passage_or_blocked hc hf hs).resolve_right

open Geo





end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP66CutBase_T
public import WitsBenchmark.CP59WideExtension_T
public import WitsBenchmark.PracTracePersist

@[expose] public section

-- V14RankPhysical.lean
section
/-! E.17. Locate both complete branches of any cut with 0≤p≤34.5.
For the last complete branch its right endpoint may be beyond 41.
All estimates precede the ranking and the trial comparisons. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Geo.OuterTrial.FineGate Adjacent Adjacent.OneSided
set_option maxRecDepth 50000
set_option maxHeartbeats 7800000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c ℓ p q x y r : ℝ}

structure Window (T : ℝ → ℝ) (p q : ℝ) : Prop where
  order : p < q
  growth : 4.2 < q-p
  short : q-p ≤ 8.30 ∨ 6.45 ≤ p
  width : q-p < 11.85
  jump : 4.2 < T q-leftSignal T q
  branch : Outer.Branch (pieceAt T q) p q
  late : 8.4 ≤ q → T q-q ∈ Ico (1.9:ℝ) 5.85 ∧ (25 ≤ q → 2.5 ≤ T q-q) ∧
    ∃ v, IncomingData T (R (classical.fit T)) q v
  exit : 8.4 ≤ q → ∃ z, p ≤ z ∧ z-p ≤ 6.1 ∧ q-z ∈ Ioo (2.30:ℝ) 5.75 ∧ pieceAt T q z=z

theorem jump_of_junction (ht : T ∈ classical.canonical)
    (hj : Junction (R (classical.fit T)) a b r) :
    4.2 < T r-leftSignal T r := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  have ho (y : ℝ) : Opt 0.04 (R (classical.fit T)) y (T y) := by
    rw [←hk]
    exact (Remote.canonical_policy ht).opt y
  have h₁ := hj.lower r ⟨hj.cut.1,le_rfl⟩
  have h₂ := hj.higher r ⟨le_rfl,hj.cut.2⟩
  have hl : leftSignal T r ≤ inverseBranch (R (classical.fit T)) a r := by
    refine csSup_le (nonempty_Iio.image T) ?_
    rintro _ ⟨w,hw,rfl⟩
    exact Wits.ordered (by norm_num) hw (ho w) h₁.1
  have hr : inverseBranch (R (classical.fit T)) b r ≤ T r := by
    apply ge_of_tendsto (ht.2.2 r)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Wits.ordered (by norm_num) hy h₂.1 (ho y)
  linarith only [hl,hr,(abs_lt.mp h₁.2.2.1).2,(abs_lt.mp h₂.2.2.1).1,hj.close.2.2.1]

theorem anchored (ht : T ∈ classical.canonical)
    (hl : Junction (R (classical.fit T)) x a ℓ)
    (hd : 2.15 < r-a) (hb : r ≤ b)
    (hu : ∀ z ∈ Icc a b, Tie (R (classical.fit T)) z ↔ z=r)
    (hs : r-a < 4.15) (hg : 4.2 < T r-leftSignal T r) (hw : q ∈ Ioc ℓ b)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    4.2 < q-p ∧ q-p ≤ 8.30 ∧ 4.2 < T q-leftSignal T q := by
  have hr : a < r := by linarith only [hd]
  have ha : ℓ < a := by linarith only [hl.right.1]
  have huniq (w : ℝ) (hw' : w ∈ Ioc ℓ b) (hy : Tie (R (classical.fit T)) w) : w=r := by
    rcases le_total w a with h|h
    · have he := (hl.unique w ⟨hl.cut.1.trans hw'.1.le,h⟩).mp hy
      exact (hw'.1.ne he.symm).elim
    exact (hu w ⟨h,hw'.2⟩).mp hy
  have he := huniq q hw (positioned_tie ht hq)
  subst q
  have hj : ℓ ∈ jumps T := Stability.jump_of_tie ht ((hl.unique ℓ hl.cut).mpr rfl)
  have hp' : p=ℓ := by
    rcases lt_trichotomy p ℓ with h|h|h
    · exact (hn.2 ℓ ⟨h,ha.trans hr⟩ hj).elim
    · exact h
    exact (hn.1.ne (huniq p ⟨h,hn.1.le.trans hb⟩ (positioned_tie ht hp))).elim
  exact ⟨by linarith only [hp',hd,hl.right.1],by linarith only [hp',hs,hl.right.2],hg⟩

theorem initial (ht : T ∈ classical.canonical)
    (hc : MainAndOuter (R (classical.fit T)) T)
    (hw : |x| ≤ 4) (hj : Junction (R (classical.fit T)) x a ℓ)
    (hr : Geo.Exterior (R (classical.fit T)) T a b r)
    (h : q ∈ Icc (0:ℝ) b) (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    4.2 < q-p ∧ q-p ≤ 8.30 ∧ 4.2 < T q-leftSignal T q := by
  rcases lt_or_ge ℓ q with hl|hl
  · exact anchored ht hj (by linarith only [hr.distance.1])
      (by linarith only [hr.distance.2,hr.spacing.1]) hr.unique hr.distance.2
      (by linarith only [hr.jump]) ⟨hl,h.2⟩ hp hq hn
  obtain ⟨y,l,h₁⟩ := Stability.preceding hc hw hj
  rcases lt_or_ge l q with hy|hy
  · exact anchored ht h₁ (by linarith only [hj.left.1]) hj.cut.2 hj.unique
      (by linarith only [hj.left.2]) (jump_of_junction ht hj)
      ⟨hy,hl.trans hj.cut.2⟩ hp hq hn
  have hx : |y| ≤ 4 := abs_le.mpr ⟨by linarith only [h.1,hy,h₁.left.2],
    h₁.pair.2.2.1.le.trans (abs_le.mp hw).2⟩
  obtain ⟨t,z,h₂⟩ := Stability.preceding hc hx h₁
  have hz : z<q := by linarith only [h.1,h₂.right.1,h₁.left.1,h₁.right.1,(abs_le.mp hw).2]
  exact anchored ht h₂ (by linarith only [h₁.left.1]) h₁.cut.2 h₁.unique
    (by linarith only [h₁.left.2]) (jump_of_junction ht h₁)
    ⟨hz,hy.trans h₁.cut.2⟩ hp hq hn

theorem located (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hx : 0 ≤ q) (hw : p ≤ 34.5)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    Window T p q := by
  obtain ⟨z,a,b,l,r,hz,hj,hr,hs,_,hen,hb,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  rcases le_or_gt q b with hl|hl
  · obtain ⟨hd₀,hu,hg⟩ := initial ht hc hz hj hr ⟨hx,hl⟩ hp hq hn
    have hqr (h₈ : 8.4 ≤ q) : q=r := by
      have htie := positioned_tie ht hq
      have hqa : a ≤ q := by
        by_contra! h'
        have he := (hj.unique q ⟨by linarith only [(abs_le.mp hz).2,h₈],h'.le⟩).mp htie
        linarith only [he,hj.left.2,(abs_le.mp hz).2,h₈]
      exact (hr.unique q ⟨hqa,hl⟩).mp htie
    refine ⟨hn.1,hd₀,.inl hu,by linarith only [hu],hg,piece_branch ht hn
      (Stability.initial ht hc hz hj hr hs ⟨hx,hl⟩ hp hq hn),?_,?_⟩
    · intro h₈
      have heq := hqr h₈
      subst q
      exact ⟨⟨hen.2.1.1.le,by linarith only [hen.2.1.2]⟩,
        fun h' => False.elim (by linarith only [h',hl,hb.2]),b,hi⟩
    intro h₈
    have heq := hqr h₈
    subst q
    have hpa : p < a := by
      by_contra! hp'
      exact hn.1.ne ((hr.unique p ⟨hp',hn.1.le.trans hl⟩).mp (positioned_tie ht hp))
    have hjl : l ∈ jumps T := Stability.jump_of_tie ht ((hj.unique l hj.cut).mpr rfl)
    have hpl : l ≤ p := le_of_not_gt fun hs' => hn.2 _ ⟨hs',by
      linarith only [hj.right.1,hen.1.1]⟩ hjl
    have h₁ : T a = a := by
      have ho : Opt 0.04 (R (classical.fit T)) a (T a) := by
        rw [←show classical.k^2=0.04 by norm_num [classical]]
        exact (Remote.canonical_policy ht).opt _
      have ht' := hr.preceding a ⟨le_rfl,by linarith only [hen.1.1]⟩
      exact (physical_branch ht (ht'.2 _ ho) ho).1.symm.trans hr.fixed
    exact ⟨a,hpa.le,by linarith only [hpl,hj.right.2],
      ⟨by linarith only [hen.1.1],by linarith only [hen.1.2]⟩,
      (piece_inner (by linarith only [hen.1.1])).trans h₁⟩
  have h₀ : 6.45 ≤ r := by linarith only [hr.start.1,hen.1.1]
  obtain ⟨u,d,v,hu,hd,hu',hs',hh⟩ :
      ∃ u d v, 6.45 ≤ p ∧ u ≤ 41 ∧ IncomingData T (R (classical.fit T)) p u ∧
        Step T (R (classical.fit T)) u d v ∧ q=u+d := by
    rcases le_or_gt q 41 with hq'|hq'
    · exact positioned_step ht H hi h₀ hv hl hq' hp hq hn
    obtain ⟨e,t,_,hs₀,_⟩ := Stability.next_step H (by linarith only [hb.2,hv])
    have hj₀ : b+e ∈ jumps T := by
      change leftSignal T (b+e) < T (b+e)
      linarith only [hs₀.incoming.jump]
    have hh₀ : b+e ≤ p := le_of_not_gt fun h' =>
      hn.2 _ ⟨h',by linarith only [hb.2,hs₀.advance.2,hq']⟩ hj₀
    obtain ⟨y,s,w,hy,hi',hs''⟩ := after_position H hv ht hp
      (by linarith only [hh₀,hs₀.advance.1]) hw
    exact ⟨y,s,w,by linarith only [hb.1,hh₀,hs₀.advance.1],hy,hi',hs'',following_cut ht hi' hs'' hq hn⟩
  subst q
  have hk : classical.k^2=0.04 := by norm_num [classical]
  have hlow := (he hu hd hu' hs').1
  obtain ⟨h₁,hfix,h₂⟩ := entered_arc ht hk hu' hs'.reached
  exact ⟨hn.1,by linarith only [hu'.length.1,(limits u).1,hs'.advance.1],.inr hu,by linarith only [hu'.length.2,(limits u).2.1,hs'.advance.2],
    hs'.incoming.jump,OneSided.actual_arc ht h₁ h₂ hlow,
    fun _ => ⟨hs'.displacement,fun h' =>
      hs'.beyond (by linarith only [h',hs'.incoming.length.1,(limits v).1]),v,hs'.incoming⟩,
    fun _ => ⟨u,by linarith only [hu'.length.1,(limits u).1],
      hu'.length.2.trans (limits u).2.1,by rw [add_sub_cancel_left]; exact hs'.advance,hfix⟩⟩

theorem pair (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    Window T a p ∧ Window T p q :=
  ⟨located ht h hc he hw.1 (hn.1.le.trans hw.2) ha hp hn,
   located ht h hc he (hw.1.trans hm.1.le) hw.2 hp hq hm⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankMoments.lean
section
/-! E.17. The affinely centered signal of a full cell has support in
[-1/2,1/2], zero mean and variance at most .0102. The upper estimate
requires no numerical lower bound on the derivative. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof
open Adjacent Adjacent.OneSided.LaterVerified.Restored
open Outer.Debit
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T f : ℝ → ℝ} {a b p q x y : ℝ}

theorem gap_sq (hf : Outer.Branch f a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (f x-f y)^2 ≤ 0.042^2*(x-y)^2 := by
  rw [←mul_pow]
  rcases le_total x y with h|h
  · rw [show (f x-f y)^2=(f y-f x)^2 by ring,show 0.042*(x-y) = -(0.042*(y-x)) by ring,neg_sq]
    have hh := hf.difference hx.1 hy.2 h
    exact pow_le_pow_left₀ hh.1 hh.2 2
  have hh := hf.difference hy.1 hx.2 h
  exact pow_le_pow_left₀ hh.1 hh.2 2

theorem variance_upper (hf : Outer.Branch f a b) (hab : a < b)
    (hh : b-a ≤ 8.30 ∨ 6.45 ≤ a) :
    Late.signalVar classical f a b < 0.0102 := by
  let u := fun x => x-a-Source.mean classical a b
  let v := Late.fluctuation classical f a b
  have hu : ContinuousOn u (Icc a b) := by unfold u; fun_prop
  have hv : ContinuousOn v (Icc a b) := hf.continuous.sub continuousOn_const
  have he (x y : ℝ) : u x-u y = x-y := by unfold u; ring
  have hd (x y : ℝ) : v x-v y = f x-f y := by unfold v Late.fluctuation; ring
  have h₁ : (∫ x in Ioc a b, u x ∂classical.source) = 0 := source_center classical hab
  have h₂ : (∫ x in Ioc a b, v x ∂classical.source) = 0 := Late.fluctuation_zero classical hab hf
  have h₃ := copy_compare (A:=1) (B:=0.042^2) hab hv hu h₂ h₁ (by
    intro x hx y hy
    rw [he,hd,one_mul]
    exact gap_sq hf hx hy)
  rw [one_mul] at h₃
  have h₄ : Late.signalVar classical f a b ≤ 0.042^2*Source.variance classical a b := h₃
  linarith only [h₄,total_variance (p:=classical) rfl hab hh]

theorem Window.mean_limits (w : Window T a b) :
    T a ≤ Outer.intervalMean classical T a b ∧ Outer.intervalMean classical T a b ≤ leftSignal T b ∧
    leftSignal T b-T a ≤ 0.042*(b-a) := by
  obtain ⟨x,hx,hu⟩ := Late.realizes classical w.branch w.order
  have h₁ := w.branch.difference le_rfl hx.2 hx.1
  have h₂ := w.branch.difference hx.1 le_rfl hx.2
  have h₃ := w.branch.difference le_rfl le_rfl w.order.le
  rw [hu,piece_inner w.order,piece_mean] at h₁
  rw [hu,piece_right,piece_mean] at h₂
  rw [piece_inner w.order,piece_right] at h₃
  exact ⟨sub_nonneg.mp h₁.1,sub_nonneg.mp h₂.1,h₃.2⟩

theorem Window.left_offset (w : Window T a b) (h : 8.4 ≤ b) :
    b-Outer.intervalMean classical T a b ∈ Icc (2:ℝ) 6.4 := by
  obtain ⟨z,hz,hz',hr,hf⟩ := w.exit h
  have he : z ≤ b := by linarith only [hr.1]
  have h₁ := w.branch.difference le_rfl he hz
  have h₂ := w.branch.difference hz le_rfl he
  rw [piece_inner w.order,hf] at h₁
  rw [piece_right,hf] at h₂
  exact ⟨by linarith only [w.mean_limits.2.1,h₂.2,hr.1],
    by linarith only [w.mean_limits.1,h₁.2,hz',hr.2]⟩

theorem jump_gap (w : Window T a p) (v : Window T p q) :
    4.2 < Outer.intervalMean classical T p q-Outer.intervalMean classical T a p := by
  linarith only [w.mean_limits.2.1,v.mean_limits.1,w.jump]

def centered (T : ℝ → ℝ) (a b : ℝ) : Measure ℝ :=
  part classical T (Outer.intervalMean classical T a b) (Ioc a b)

theorem Window.probability (w : Window T a b) (ht : T ∈ classical.canonical) :
    IsProbabilityMeasure (centered T a b) := part_probability ht (part_middle classical w.order) _

theorem Window.strip (w : Window T a b) (ht : T ∈ classical.canonical) :
    Strip (centered T a b) 0.5 0.5 := by
  let m := Outer.intervalMean classical T a b
  have hs : Measurable (fun x => T x-m) := ht.1.sig.sub measurable_const
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  apply (ae_map_iff hs.aemeasurable measurableSet_Icc).mpr
  have he : ∀ᵐ x ∂classical.source, x ≠ b := by simp [ae_iff]
  filter_upwards [ae_cond_mem measurableSet_Ioc,he.filter_mono cond_absolutelyContinuous.ae_le]
    with x hx he'
  have hm := w.mean_limits
  have h₁ := w.branch.difference le_rfl hx.2 hx.1.le
  have h₂ := w.branch.difference hx.1.le le_rfl hx.2
  rw [piece_inner w.order,piece_inner (lt_of_le_of_ne hx.2 he')] at h₁
  rw [piece_inner (lt_of_le_of_ne hx.2 he'),piece_right] at h₂
  change -0.5 ≤ T x-m ∧ T x-m ≤ 2*0.5-0.5
  unfold m
  constructor <;> linarith only [w.width,hm.1,hm.2.1,hm.2.2,h₁.1,h₂.1]

theorem center_integral (ht : T ∈ classical.canonical) (a b : ℝ) (hg : Continuous f) :
    (∫ z, f z ∂centered T a b) =
    (∫ x in Ioc a b, f (Late.fluctuation classical (pieceAt T b) a b x) ∂classical.source)
      / Source.mass classical a b := by
  rw [centered,OneSided.LaterVerified.Restored.part,integral_map (ht.1.sig.fun_sub measurable_const).aemeasurable
    hg.aestronglyMeasurable,ProbabilityTheory.cond,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,Source.mass,Measure.real,div_eq_mul_inv,mul_comm]
  congr 1
  apply integral_congr_ae
  filter_upwards [Outer.Rows.cell_ae classical a b] with x hx
  rw [Late.fluctuation,piece_mean,piece_inner hx.2]

theorem Window.narrow (w : Window T a b) (ht : T ∈ classical.canonical) :
    Narrow (centered T a b) 0.0102 := by
  refine ⟨w.strip ht,?_,?_⟩
  · rw [center_integral ht a b (show Continuous (fun x : ℝ => x) by fun_prop),
      Late.fluctuation_zero classical w.order w.branch,zero_div]
  rw [center_integral ht a b (show Continuous (fun x : ℝ => x^2) by fun_prop)]
  exact (variance_upper w.branch w.order w.short).le

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankForce.lean
section
/-! The force calculation in E.17 evaluated at the canonical policy.
Both the end profile bound and the retained suffix estimate are available
before any pressure box has been selected. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet
open Saving.Near Adjacent Outer.Debit Geo.OuterTrial.FineGate PacketEstimate
set_option maxRecDepth 50000
set_option maxHeartbeats 9200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {p q x v d m : ℝ}

theorem incident_balance (ht : T ∈ classical.canonical) (h : p < q) :
    Outer.intervalMean classical T p q-p-Adjacent.excess classical p+
      nextRatio classical p q*Adjacent.extension classical T q (Outer.intervalMean classical T p q) =
    1/(0.08*Geo.tail classical p) *
      ∫ v, ∫ u, (∫ y, interaction (classical.source.map T) u v y)
        ∂leftPart classical T p ∂rightPart classical T p := by
  exact (source_formula (p:=classical) rfl (canonical_policy ht) h).symm.trans
    (Adjacent.force (canonical_policy ht) (by norm_num [classical]) p)

theorem incoming_rate (ht : T ∈ classical.canonical)
    (hi : IncomingData T (R (classical.fit T)) q v) (hx : x ∈ Icc q v) :
    T x-T q ≤ boundSlope v*(x-q) := by
  let g := inverseBranch (R (classical.fit T)) v
  obtain ⟨_,_,_,_,_,hg,_,h₁,h₂,_⟩ := hi.profile
  rcases hx.1.eq_or_lt with he|he
  · simp [he]
  have ho : Opt 0.04 (R (classical.fit T)) x (T x) := by
    rw [←show classical.k^2=0.04 by norm_num [classical]]
    exact (canonical_policy ht).opt x
  have ht' : g x = T x := (physical_branch ht ((h₁ x ⟨he,hx.2⟩).2 _ ho) ho).1
  have hc : ContinuousOn g (Icc q v) :=
    fun z hz => (h₂ z hz).1.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hh⟩ := exists_hasDerivAt_eq_slope g (deriv g) he
    (hc.mono (Icc_subset_Icc le_rfl hx.2))
    (fun t ht' => (h₂ t ⟨ht'.1.le,ht'.2.le.trans hx.2⟩).1.differentiableAt.hasDerivAt)
  have hu : deriv g z < boundSlope v := (h₂ z ⟨hz.1.le,hz.2.le.trans hx.2⟩).2.2
  have he' : g q = T q := hg
  rw [hh,ht',he',div_lt_iff₀ (sub_pos.mpr he)] at hu
  exact hu.le

theorem Window.suffix (w : Window T p q) (ht : T ∈ classical.canonical)
    (h : 8.4 ≤ q) (m : ℝ) :
    Adjacent.extension classical T q m ∈ Icc (q-m+1.9) (q-m+14.6) := by
  obtain ⟨hd,_,v,hi⟩ := w.late h
  have hp := canonical_policy ht
  have hu : R (classical.fit T) (q+(T q-q)) ≤ 0.24 := by rw [add_sub_cancel];exact hi.traceRisk.le
  have hn : 0 ≤ T q-q := by linarith only [hd.1]
  have he := action_upper (p:=classical) rfl hp (by norm_num [classical]) hn hu (by
    intro x hx hx'
    rw [add_sub_cancel] at hx' ⊢
    exact (incoming_rate ht hi ⟨hx.le,hx'.trans (by linarith only [hi.offset.1])⟩).trans
      (mul_le_mul_of_nonneg_right (limits v).2.2.1 (sub_nonneg.mpr hx.le)))
  have hh : Adjacent.excess classical q ≤ 3 := by
    refine (excess_upper (p:=classical) rfl (by linarith only [h])).trans ?_
    exact (div_le_iff₀ (by linarith only [h])).mpr (by linarith only [h])
  have hs := (excess_mono (p:=classical) rfl (le_add_of_nonneg_right hn : q ≤ q+(T q-q))).trans hh
  have hq := ratio_window classical (le_add_of_nonneg_right hn : q ≤ q+(T q-q))
  have hr : Real.sqrt 6 ≤ 2.45 := (Real.sqrt_le_iff).mpr (by norm_num)
  rw [extension_shift (integrable_policy hp) q m q]
  constructor
  · rw [extension_shift (integrable_policy hp) q q (T q)]
    have ht' : 0 ≤ Adjacent.extension classical T q (T q) := by
      rw [Adjacent.extension,Geo.conditional_formula]
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun x hx =>
        sub_nonneg.mpr (ordered_policy ht (mem_Ioi.mp hx).le)) (Geo.tpos _ _).le
    linarith only [hd.1,ht']
  linarith only [he,hd.2,hh,hr,mul_le_mul_of_nonneg_right hs hq.1.le,hq.2]

theorem Window.truncated (w : Window T p q) (ht : T ∈ classical.canonical)
    (h : 37.3 ≤ q) (hd : T q-q=d) :
    2.5 ≤ d ∧ d < 5.85 ∧ R (classical.fit T) (T q) < 0.24 ∧
    ∀ x ∈ Ioc q (q+Adjacent.reach d), T x-(q+d) ∈ Icc 0 (terminalOffset d (x-q)) := by
  obtain ⟨h₁,h₂,v,hi⟩ := w.late (by linarith only [h])
  have h₃ : 2.5 ≤ d := by rw [←hd];exact h₂ (by linarith only [h])
  have h₄ : q+d = T q := by linarith only [hd]
  refine ⟨h₃,by linarith only [hd,h₁.2],hi.traceRisk,?_⟩
  have hb : boundSlope v = 0.074 := if_neg (by linarith only [h,hi.offset.1,h₁.1])
  have hs (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1.2) : T (v+y)-v ≤ 0.20*y := by
    have h₀ := start_analytic ht hi.center hi.risk.le
      (show y ∈ Icc (0:ℝ) 1.21 from ⟨hy.1,by linarith only [hy.2]⟩)
    have ho : Opt 0.04 (R (classical.fit T)) (v+y) (T (v+y)) := by
      rw [←show classical.k^2=0.04 by norm_num [classical]]
      exact (canonical_policy ht).opt _
    exact (h₀.2.2.2.2.2 _ ho).2
  have hv : q+d ≤ v := by linarith only [hi.offset.1,h₄]
  intro x hx
  have he : q+(x-q)=x := by ring
  have hl : T (q+(x-q)) ≥ q+d := by rw [he,h₄];exact ordered_policy ht hx.1.le
  have hu := terminal_point (c:=q) (T:=T) h₃ (show x-q ∈ Icc 0 (Adjacent.reach d) from
    ⟨sub_nonneg.mpr hx.1.le,by linarith only [hx.2]⟩) hv hl (by
      intro hh
      rw [he] at hh ⊢
      have hr := incoming_rate ht hi (show x ∈ Icc q v from ⟨hx.1.le,hh⟩)
      rw [hb] at hr
      linarith only [hr,h₄]) (by
      intro _
      have hr := incoming_rate ht hi (show v ∈ Icc q v from
        ⟨by linarith only [h₃,hv],le_rfl⟩)
      have h₅ : v ≤ T v := by
        obtain ⟨_,_,_,_,_,_,hv',hside,_⟩ := hi.profile
        have ho : Opt 0.04 (R (classical.fit T)) v (T v) := by
          rw [←show classical.k^2=0.04 by norm_num [classical]]
          exact (canonical_policy ht).opt _
        have ha := (physical_branch ht ((hside v
          ⟨by linarith only [h₃,hv],le_rfl⟩).2 _ ho) ho).1
        exact (hv'.symm.trans ha).le
      rw [hb] at hr
      linarith only [hr,h₅,h₄]) hs
  rw [he] at hu
  exact ⟨hu.1,hu.2.1⟩

theorem Window.terminal (w : Window T p q) (ht : T ∈ classical.canonical)
    (h : 37.3 ≤ q) (hd : T q-q=d) :
    Late.signalVar classical T q (q+Adjacent.reach d) < 0.007 ∧
    Outer.intervalMean classical T q (q+Adjacent.reach d)-(q+d) ∈
      Icc 0 (meanSlack classical q d) ∧
    averageForce classical T q ≤ d-Adjacent.excess classical q+meanSlack classical q d+
      nextRatio classical q (q+Adjacent.reach d)*(2*(25/q)+2.4+2.45) := by
  obtain ⟨h₁,_,hu,hp⟩ := w.truncated ht h hd
  rw [show T q=q+d by linarith only [hd]] at hu
  have ht' := canonical_policy ht
  exact ⟨terminal_variance (p:=classical) rfl h h₁ ht' hp,terminal_mean (p:=classical) rfl h h₁ ht'
      (by linarith only [(terminal_span h₁).1]) hp,
    terminal_force (p:=classical) rfl h h₁ ht' (by norm_num [classical]) hu.le hp⟩


theorem Window.short_offset (w : Window T p q) (ht : T ∈ classical.canonical)
    (h : 37.3 ≤ q) (hd : T q-q=d) (hx : x ∈ Ioc q (q+Adjacent.reach d)) :
    T x-T q ∈ Icc 0 (0.499:ℝ) := by
  obtain ⟨hl,_,_,hr⟩ := w.truncated ht h hd
  obtain ⟨_,h₁,h₂⟩ := terminal_span hl
  have hs : x-q ≤ Adjacent.reach d := by linarith only [hx.2]
  have hy : max (x-q-d) 0 ≤ 1.2 := (max_le_max (sub_le_sub_right hs d) le_rfl).trans h₂
  obtain ⟨ha,hb⟩ := hr x hx
  unfold terminalOffset at hb
  constructor <;> linarith only [ha,hb,hy,hs,h₁,hd]

theorem final_suffix (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : Adjacent.OneSided.LaterOnly classical T)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q)
    (h₁ : p ∈ Icc (31.59:ℝ) 32.36) (h₂ : 5.8 < q-p) :
    let D := T q-q
    2.5 ≤ D ∧ D < 5.85 ∧
    (∀ x ∈ Ioc q (q+Adjacent.reach D), T x-T q ∈ Icc 0 (0.499:ℝ)) ∧
    Late.signalVar classical T q (q+Adjacent.reach D) < 0.007 ∧
    Outer.intervalMean classical T q (q+Adjacent.reach D)-T q ∈ Icc 0 (meanSlack classical q D) ∧
    averageForce classical T q ≤ D-Adjacent.excess classical q+meanSlack classical q D+
      nextRatio classical q (q+Adjacent.reach D)*(2*(25/q)+2.4+2.45) := by
  have h₃ := (range_end h₁ h₂).le
  have w := located ht h hc he (by linarith only [h₃]) (by linarith only [h₁.2]) hp hq hn
  obtain ⟨ha,hb,_,_⟩ := w.truncated ht h₃ rfl
  obtain ⟨hm,hr,hf⟩ := w.terminal ht h₃ rfl
  rw [add_sub_cancel] at hr
  exact ⟨ha,hb,fun _ hx => w.short_offset ht h₃ rfl hx,hm,hr,hf⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankFlow.lean
section
/-! E.17. Successive exact source expansions for every nonnegative cut.
The three windows overlap. The expansions need no prior knowledge of
the numerical ranking table. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Adjacent Adjacent.OneSided Outer.Debit Geo.OuterTrial.FineGate
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q r s : ℝ}

abbrev μ (T : ℝ → ℝ) := Outer.intervalMean classical T
abbrev ratioQ := nextRatio classical
abbrev τ := Adjacent.excess classical

theorem Window.remnant (w : Window T p q) (ht : T ∈ classical.canonical) (hq : 8.4 ≤ q) :
    Adjacent.extension classical T q (μ T p q) ∈ Icc (3.9:ℝ) 21 := by
  obtain ⟨hl,hu⟩ := w.suffix ht hq (Outer.intervalMean classical T p q)
  obtain ⟨h₁,h₂⟩ := w.left_offset hq
  unfold μ
  exact ⟨by linarith only [h₁,hl],by linarith only [h₂,hu]⟩

theorem first_expansion (ht : T ∈ classical.canonical) (w : Window T p q) (hq : 8.4 ≤ q) :
    ∃ K ∈ Icc (1.9:ℝ) 14.6,
      averageForce classical T p = μ T p q-p-τ p+ratioQ p q*(q-μ T p q+K) := by
  refine ⟨Adjacent.extension classical T q q,?_,?_⟩
  · simpa only [sub_self,zero_add] using w.suffix ht hq q
  rw [source_formula (p:=classical) rfl (canonical_policy ht) w.order,
    extension_shift (integrable_policy (canonical_policy ht)) q _ q]

theorem second_expansion (ht : T ∈ classical.canonical) (w : Window T p q)
    (v : Window T q r) (hp : 0 ≤ p) :
    ∃ K ∈ Icc (1.9:ℝ) 14.6,
      averageForce classical T p = μ T p q-p-τ p+
        ratioQ p q*(μ T q r-μ T p q+ratioQ q r*(r-μ T q r+K)) := by
  have hr : 8.4 ≤ r := by linarith only [w.growth,v.growth,hp]
  have hi := integrable_policy (canonical_policy ht)
  refine ⟨Adjacent.extension classical T r r,?_,?_⟩
  · simpa only [sub_self,zero_add] using v.suffix ht hr r
  rw [source_formula (p:=classical) rfl (canonical_policy ht) w.order,
    extension_split hi v.order,extension_shift hi r _ r]

theorem third_expansion (ht : T ∈ classical.canonical) (w : Window T p q)
    (v : Window T q r) (u : Window T r s) (hp : 0 ≤ p) :
    ∃ K ∈ Icc (3.9:ℝ) 21,
      averageForce classical T p = μ T p q-p-τ p+
        ratioQ p q*(μ T q r-μ T p q+ratioQ q r*(μ T r s-μ T q r+ratioQ r s*K)) := by
  have hi := integrable_policy (canonical_policy ht)
  refine ⟨_,u.remnant ht (by linarith only [u.order,w.growth,v.growth,hp]),?_⟩
  rw [source_formula (p:=classical) rfl (canonical_policy ht) w.order,
    extension_split hi v.order,extension_split hi u.order]

theorem all_expansions (ht : T ∈ classical.canonical) (h : Passage classical T)
    (hc : MainAndOuter (R (classical.fit T)) T) (he : LaterOnly classical T)
    (hp : p ∈ jumps T) (hw : p ∈ Icc (0:ℝ) 34.5) :
    let q := rightN ht p
    let r := rightN ht q
    let s := rightN ht r
    (21 ≤ p → ∃ K ∈ Icc (1.9:ℝ) 14.6,
      averageForce classical T p = μ T p q-p-τ p+ratioQ p q*(q-μ T p q+K)) ∧
    (p ≤ 21 → ∃ K ∈ Icc (1.9:ℝ) 14.6,
      averageForce classical T p = μ T p q-p-τ p+
        ratioQ p q*(μ T q r-μ T p q+ratioQ q r*(r-μ T q r+K))) ∧
    (p ≤ 10 → ∃ K ∈ Icc (3.9:ℝ) 21,
      averageForce classical T p = μ T p q-p-τ p+
        ratioQ p q*(μ T q r-μ T p q+ratioQ q r*(μ T r s-μ T q r+ratioQ r s*K))) := by
  let q := rightN ht p
  let r := rightN ht q
  let s := rightN ht r
  obtain ⟨hq,hn⟩ := rightN_spec ht p
  obtain ⟨hr,hm⟩ := rightN_spec ht q
  obtain ⟨hs,hk⟩ := rightN_spec ht r
  have w : Window T p q := located ht h hc he (hw.1.trans hn.1.le) hw.2 hp hq hn
  have hi (hu : p ≤ 21) : Window T q r :=
    located ht h hc he (hw.1.trans (w.order.le.trans hm.1.le))
      (by linarith only [w.width,hu]) hq hr hm
  refine ⟨fun h' => first_expansion ht w (by linarith only [w.order,h']),
    fun h' => second_expansion ht w (hi h') hw.1,?_⟩
  intro h'
  have v := hi (by linarith only [h'])
  have u : Window T r s := located ht h hc he
    (hw.1.trans (w.order.le.trans (v.order.le.trans hk.1.le)))
    (by linarith only [w.width,v.width,h']) hr hs hk
  exact third_expansion ht w v u hw.1

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankTie.lean
section
/-! E.17 tie debit on a canonical branch.  The first estimate only
uses the proven upper derivative bound.  The second, for any two cells
with the lower bound, gives the full two-sided interval of the paper. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof
open Adjacent Outer Outer.Debit Outer.Debit.Late
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T f : ℝ → ℝ} {a b p q x y θ c : ℝ}

theorem piece_opt (ht : T ∈ classical.canonical) (x : ℝ) (hx : x ∈ Icc a b) :
    Opt (classical.k^2) (R (classical.fit T)) x (pieceAt T b x) := by
  rcases hx.2.eq_or_lt with h|h
  · subst x
    rw [piece_right]
    exact V13.Expansion.left_opt ht b
  rw [piece_inner h]
  exact (canonical_policy ht).opt x

theorem triangle_bound (hf : Outer.Branch f a b)
    (ht : θ ∈ Icc a b) (hc : c ∈ Icc a b) :
    0 ≤ lossCredit f θ c ∧ lossCredit f θ c ≤ 0.04*0.042*(c-θ)^2 := by
  have h1 : IntervalIntegrable (fun x => f x-f θ) volume θ c :=
    (hf.continuous.sub continuousOn_const |>.mono (uIcc_subset_Icc ht hc)).intervalIntegrable
  have h2 (s : ℝ) : IntervalIntegrable (fun x => s*(x-θ)) volume θ c :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h3 : (∫ x in θ..c, 0*(x-θ)) ≤ (∫ x in θ..c, f x-f θ) ∧
      (∫ x in θ..c, f x-f θ) ≤ (∫ x in θ..c, 0.042*(x-θ)) := by
    rcases le_total θ c with h|h
    · exact ⟨intervalIntegral.integral_mono_on h (h2 _) h1
        (fun x hx => by rw [zero_mul]; exact (hf.difference ht.1 (hx.2.trans hc.2) hx.1).1),
      intervalIntegral.integral_mono_on h h1 (h2 _)
        (fun x hx => (hf.difference ht.1 (hx.2.trans hc.2) hx.1).2)⟩
    simp only [intervalIntegral.integral_symm (a:=c) (b:=θ),neg_le_neg_iff]
    refine ⟨intervalIntegral.integral_mono_on h h1.symm (h2 _).symm (fun x hx => ?_),
      intervalIntegral.integral_mono_on h (h2 _).symm h1.symm (fun x hx => ?_)⟩
    · linarith only [(hf.difference (hc.1.trans hx.1) ht.2 hx.2).1]
    linarith only [(hf.difference (hc.1.trans hx.1) ht.2 hx.2).2]
  rw [triangle_integral,triangle_integral] at h3
  unfold lossCredit
  constructor <;> linarith only [h3.1,h3.2]

theorem basic_credit (p : Parameters) (h : a < b) (hf : Outer.Branch f a b)
    (ht : θ ∈ Icc a b) (he : f θ=Outer.intervalMean p f a b) (hx : x ∈ Icc a b) :
    lossCredit f θ x ≤ 0.04*(0.042*(x-meanX p a b)^2+0.042*Source.variance p a b) := by
  have h1 (t : ℝ) : IntegrableOn (fun y => (t-y)^2) (Ioc a b) p.source :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun y => f y-f θ) (Ioc a b) p.source :=
    (hf.integrable p).sub (integrable_const _)
  have hh : (∫ y in Ioc a b, lossCredit f θ x - 0.08*(x-θ)*(f y-f θ) ∂p.source) ≤
      (∫ y in Ioc a b, 0.04*0.042*(x-y)^2 - 0.04*0*(θ-y)^2 ∂p.source) := by
    apply setIntegral_mono_on ((integrable_const _).sub (h2.const_mul _))
      (((h1 x).const_mul _).sub ((h1 θ).const_mul _)) measurableSet_Ioc
    intro y hy
    have hy' := Ioc_subset_Icc_self hy
    simp only [Pi.sub_apply]
    rw [credit_split hf ht hy' hx]
    exact sub_le_sub (triangle_bound hf hy' hx).2 (by
      rw [mul_zero,zero_mul];exact (triangle_bound hf hy' ht).1)
  have hz : (∫ y in Ioc a b, f y-f θ ∂p.source)=0 := by
    rw [he]
    exact fluctuation_zero p h hf
  rw [integral_sub (integrable_const _) (h2.const_mul _),integral_const_mul,hz,mul_zero,sub_zero,
    setIntegral_const,smul_eq_mul,integral_sub ((h1 x).const_mul _) ((h1 θ).const_mul _),
    integral_const_mul,integral_const_mul,centered_moment p h,centered_moment p h] at hh
  apply le_of_mul_le_mul_right _ (Source.pos p h)
  rw [mean_eq p h]
  change Source.mass p a b*lossCredit f θ x ≤ _ at hh
  linarith only [hh]


def creditBox (a b x : ℝ) :=
  Icc (0:ℝ) (0.04*(0.042*(x-meanX classical a b)^2+0.042*Source.variance classical a b))

theorem Window.credit (w : Window T a b) (ht : T ∈ classical.canonical) (hx : x ∈ Icc a b) :
    let m := Outer.intervalMean classical T a b
    ∃ A ∈ creditBox a b x,
      Outer.minimum (classical.k^2) (R (classical.fit T)) x =
        0.04*(x-m)^2+R (classical.fit T) m-A := by
  obtain ⟨y,hy,he⟩ := realizes classical w.branch w.order
  have hf := Adjacent.endpoint (canonical_policy ht) (by norm_num [classical])
    w.branch (piece_opt ht) hy hx
  refine ⟨_,⟨(triangle_bound w.branch hy hx).1,basic_credit classical w.order w.branch hy he hx⟩,?_⟩
  rw [he,piece_mean] at hf
  exact hf

theorem actual_tie (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q) :
    let l := Outer.intervalMean classical T a p
    let r := Outer.intervalMean classical T p q
    let R₀ := R (classical.fit T)
    ∃ A ∈ creditBox a p p, ∃ B ∈ creditBox p q p,
      Outer.minimum (classical.k^2) R₀ p = 0.04*(p-l)^2+R₀ l-A ∧
      Outer.minimum (classical.k^2) R₀ p = 0.04*(p-r)^2+R₀ r-B ∧
      0.08*(r-l)*(p-(l+r)/2) = R₀ r-R₀ l+A-B := by
  obtain ⟨A,hA,he⟩ := w.credit ht (right_mem_Icc.mpr w.order.le)
  obtain ⟨B,hB,hf⟩ := v.credit ht (left_mem_Icc.mpr v.order.le)
  refine ⟨A,hA,B,hB,he,hf,?_⟩
  linarith only [he,hf]

theorem actual_tie_sharp (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q)
    (hl : ∀ x ∈ Ioo a p, 0.021 ≤ deriv (pieceAt T p) x)
    (hr : ∀ x ∈ Ioo p q, 0.021 ≤ deriv (pieceAt T q) x) :
    let l := Outer.intervalMean classical T a p
    let r := Outer.intervalMean classical T p q
    let R₀ := R (classical.fit T)
    ∃ A ∈ creditRange classical a p p, ∃ B ∈ creditRange classical p q p,
      Outer.minimum (classical.k^2) R₀ p = 0.04*(p-l)^2+R₀ l-A ∧
      Outer.minimum (classical.k^2) R₀ p = 0.04*(p-r)^2+R₀ r-B ∧
      0.08*(r-l)*(p-(l+r)/2) = R₀ r-R₀ l+A-B := by
  have h := endpoint_tie (canonical_policy ht) (by norm_num [classical]) rfl
    w.order v.order w.branch v.branch hl hr (piece_opt ht) (piece_opt ht)
  simpa only [piece_mean] using h

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankControl.lean
section
/-! E.17. The actual risk on every complete cell, and the lower slope
and sharp tie bounds on the exterior cells from the later curvature
estimates. No ranked row is used in these deductions. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Adjacent Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Debit
set_option maxRecDepth 50000
set_option maxHeartbeats 7500000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q r s g d x y ℓ z : ℝ}

def cheap (T : ℝ → ℝ) (p q : ℝ) :=
  ∀ x ∈ Icc p q, R (classical.fit T) (pieceAt T q x) < 0.283

def steeper (T : ℝ → ℝ) (p q : ℝ) :=
  ∀ x ∈ Ioo p q, 0.021 ≤ deriv (pieceAt T q) x

theorem cheap_of_center (ht : T ∈ classical.canonical) (w : Window T p q)
    (hz : z ∈ Icc p q) (hl : z-p ≤ 6.1) (hr : q-z ≤ 6.1)
    (hf : pieceAt T q z = z) (hc : R (classical.fit T) z ≤ 0.22) : cheap T p q := by
  intro x hx
  have hh := Adjacent.endpoint (canonical_policy ht) (by norm_num [classical])
    w.branch (piece_opt ht) hx hz
  rw [Outer.minimum_achieved (piece_opt ht z hz),row,hf] at hh
  have hk : classical.k^2=0.04 := by norm_num [classical]
  rw [hk] at hh
  have he := (triangle_bound w.branch hx hz).2
  have hs : (z-x)^2 ≤ (6.1:ℝ)^2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (show (0:ℝ)<6.1 by norm_num)]
                     exact abs_le.mpr ⟨by linarith only [hx.2,hr],by linarith only [hx.1,hl]⟩)
  linarith only [hc,hh,he,hs,sq_nonneg (z-pieceAt T q x)]

def early_bounds (T : ℝ → ℝ) (p q : ℝ) :=
  cheap T p q ∧ q-Outer.intervalMean classical T p q ∈ Icc (2.05:ℝ) 4.5 ∧
    Outer.intervalMean classical T p q-p ∈ Icc (1.9:ℝ) 4.5

theorem anchored_risk (ht : T ∈ classical.canonical) (w : Window T p q)
    (hl : Junction (R (classical.fit T)) x a ℓ)
    (hd₀ : 2.15 < r-a) (hb : r ≤ b)
    (hu : ∀ z ∈ Icc a b, Tie (R (classical.fit T)) z ↔ z=r)
    (hs : r-a < 4.15) (hw : q ∈ Ioc ℓ b)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    early_bounds T p q := by
  have hd : a < r := by linarith only [hd₀]
  have ha : ℓ < a := by linarith only [hl.right.1]
  have he : q=r := by
    rcases le_total q a with h|h
    · have hi := (hl.unique q ⟨hl.cut.1.trans hw.1.le,h⟩).mp (positioned_tie ht hq)
      exact (hw.1.ne hi.symm).elim
    exact (hu q ⟨h,hw.2⟩).mp (positioned_tie ht hq)
  subst q
  have h₁ : p < a := by
    by_contra! h'
    exact hn.1.ne ((hu p ⟨h',hn.1.le.trans hb⟩).mp (positioned_tie ht hp))
  have hj : ℓ ∈ jumps T := Stability.jump_of_tie ht ((hl.unique ℓ hl.cut).mpr rfl)
  have h₂ : ℓ ≤ p := le_of_not_gt fun h' => hn.2 _ ⟨h',ha.trans hd⟩ hj
  have ho : Opt 0.04 (R (classical.fit T)) a a := by
    have h' := (hl.higher a ⟨ha.le,le_rfl⟩).1
    rw [Adjacent.center_value ht hl.pair.2.1] at h'
    exact h'
  have h₃ : T a = a := by
    have ho' : Opt 0.04 (R (classical.fit T)) a (T a) := by
      rw [←show classical.k^2=0.04 by norm_num [classical]]
      exact (canonical_policy ht).opt a
    have hv : ¬Tie (R (classical.fit T)) a := fun htie =>
      hd.ne ((hu a ⟨le_rfl,hd.le.trans hb⟩).mp htie)
    rcases lt_trichotomy (T a) a with h|h|h
    · exact (hv ⟨_,_,h,ho',ho⟩).elim
    · exact h
    exact (hv ⟨_,_,h,ho,ho'⟩).elim
  have h₄ : pieceAt T r a=a := (piece_inner hd).trans h₃
  have h₅ : p=ℓ := (hl.unique p ⟨hl.cut.1.trans h₂,h₁.le⟩).mp (positioned_tie ht hp)
  have h₆ := w.branch.difference le_rfl hd.le h₁.le
  have h₇ := w.branch.difference h₁.le le_rfl hd.le
  rw [piece_inner hn.1,h₄] at h₆
  rw [h₄,piece_right] at h₇
  refine ⟨cheap_of_center ht w ⟨h₁.le,hd.le⟩ (by linarith only [h₂,hl.right.2])
    (by linarith only [hs]) h₄ (by linarith only [hl.close.2.1]),⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals linarith only [w.mean_limits.1,w.mean_limits.2.1,h₆.2,h₇.2,h₅,hd₀,hs,hl.right.1,hl.right.2]

theorem early_risk (ht : T ∈ classical.canonical) (w : Window T p q)
    (hc : MainAndOuter (R (classical.fit T)) T)
    (hw : |x| ≤ 4) (hj : Junction (R (classical.fit T)) x a ℓ)
    (hr : Geo.Exterior (R (classical.fit T)) T a b r)
    (h : q ∈ Icc (0:ℝ) b) (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    early_bounds T p q ∧ q < 15.5 := by
  rcases lt_or_ge ℓ q with hl|hl
  · have hqa : a ≤ q := by
      by_contra! h'
      have he := (hj.unique q ⟨hj.cut.1.trans hl.le,h'.le⟩).mp (positioned_tie ht hq)
      exact hl.ne he.symm
    have he := (hr.unique q ⟨hqa,h.2⟩).mp (positioned_tie ht hq)
    exact ⟨anchored_risk ht w hj (by linarith only [hr.distance.1])
      (by linarith only [hr.distance.2,hr.spacing.1]) hr.unique hr.distance.2
      ⟨hl,h.2⟩ hp hq hn,by linarith only [he,hr.distance.2,hr.start.2]⟩
  refine ⟨?_,by linarith only [hl,hj.left.2,(abs_le.mp hw).2]⟩
  obtain ⟨y,l,h₁⟩ := Stability.preceding hc hw hj
  rcases lt_or_ge l q with hy|hy
  · exact anchored_risk ht w h₁ (by linarith only [hj.left.1]) hj.cut.2 hj.unique
      (by linarith only [hj.left.2]) ⟨hy,hl.trans hj.cut.2⟩ hp hq hn
  have hx : |y| ≤ 4 := abs_le.mpr ⟨by linarith only [h.1,hy,h₁.left.2],
    h₁.pair.2.2.1.le.trans (abs_le.mp hw).2⟩
  obtain ⟨t,z,h₂⟩ := Stability.preceding hc hx h₁
  have hz : z<q := by linarith only [h.1,h₂.right.1,h₁.left.1,h₁.right.1,(abs_le.mp hw).2]
  exact anchored_risk ht w h₂ (by linarith only [h₁.left.1]) h₁.cut.2 h₁.unique
    (by linarith only [h₁.left.2]) ⟨hz,hy.trans h₁.cut.2⟩ hp hq hn

theorem quantitative (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hx : 0 ≤ q) (hw : p ≤ 34.5)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    cheap T p q ∧ (15.5 ≤ q → steeper T p q ∧ 4.6 < T q-leftSignal T q) := by
  have w := located ht h hc he hx hw hp hq hn
  obtain ⟨z,a,b,l,r,hz,hj,hr,_,_,hen,hb,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  rcases le_or_gt q b with hl|hl
  · obtain ⟨hs,hq'⟩ := early_risk ht w hc hz hj hr ⟨hx,hl⟩ hp hq hn
    exact ⟨hs.1,fun e => (not_lt_of_ge e hq').elim⟩
  have h₀ : 6.45 ≤ r := by linarith only [hr.start.1,hen.1.1]
  obtain ⟨u,d,v,hu,hd,hu',hs',hh⟩ :
      ∃ u d v, 6.45 ≤ p ∧ u ≤ 41 ∧ IncomingData T (R (classical.fit T)) p u ∧
        Step T (R (classical.fit T)) u d v ∧ q=u+d := by
    rcases le_or_gt q 41 with hq'|hq'
    · exact positioned_step ht H hi h₀ hv hl hq' hp hq hn
    obtain ⟨e,t,_,hs₀,_⟩ := Stability.next_step H (by linarith only [hb.2,hv])
    have hj₀ : b+e ∈ jumps T := by
      change leftSignal T (b+e) < T (b+e)
      linarith only [hs₀.incoming.jump]
    have hh₀ : b+e ≤ p := le_of_not_gt fun h' =>
      hn.2 _ ⟨h',by linarith only [hb.2,hs₀.advance.2,hq']⟩ hj₀
    obtain ⟨y,s,w,hy,hi',hs''⟩ := after_position H hv ht hp
      (by linarith only [hh₀,hs₀.advance.1]) hw
    exact ⟨y,s,w,by linarith only [hb.1,hh₀,hs₀.advance.1],hy,hi',hs'',following_cut ht hi' hs'' hq hn⟩
  subst q
  have hk : classical.k^2=0.04 := by norm_num [classical]
  obtain ⟨hLow,hHigh⟩ := he hu hd hu' hs'
  obtain ⟨heq,ctrl⟩ := OneSided.later_complete ht hk rfl hu' hs'.reached hu hLow
  have hs : BranchResult classical (classical.fit T) (inverseBranch (R (classical.fit T)) u)
      p (u+d) := (ctrl.complete_iff ht).mpr (by
    intro t ht'
    rw [heq ht']
    exact hHigh t ht')
  refine ⟨?_,fun _ => ⟨?_,OneSided.later_jump ht hk rfl hu' hs'.reached hu hLow
    hs'.advance.1.le hs'.incoming.jump hs'.nextRisk.le⟩⟩
  · intro x hx'
    have hv' := hs.risk _ hx'
    rw [heq hx'] at hv'
    exact hv'
  intro x hx'
  have hh : inverseBranch (R (classical.fit T)) u =ᶠ[𝓝 x] pieceAt T (u+d) := by
    filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
    exact heq (Ioo_subset_Icc_self hy)
  rw [←hh.deriv_eq]
  exact (hs.globalSlope _ (Ioo_subset_Icc_self hx')).1.le


theorem lower_variance (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hx : 15.5 ≤ q) (hw : p ≤ 34.5)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    0.021^2*Source.variance classical p q ≤
      (∫ x, x^2 ∂centered T p q) ∧
      (∫ x, x^2 ∂centered T p q) ≤ 0.042^2*Source.variance classical p q := by
  have hx' : 0 ≤ q := by linarith only [hx]
  have w := located ht h hc he hx' hw hp hq hn
  have hd := ((quantitative ht h hc he hx' hw hp hq hn).2 hx).1
  rw [center_integral ht p q (show Continuous (fun x : ℝ => x^2) by fun_prop)]
  exact independent_copy classical hn.1 w.branch hd

theorem later_tie (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hx : p ∈ Icc (15.5:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let l := Outer.intervalMean classical T a p
    let r := Outer.intervalMean classical T p q
    let R₀ := R (classical.fit T)
    ∃ A ∈ creditRange classical a p p, ∃ B ∈ creditRange classical p q p,
      Outer.minimum (classical.k^2) R₀ p = 0.04*(p-l)^2+R₀ l-A ∧
      Outer.minimum (classical.k^2) R₀ p = 0.04*(p-r)^2+R₀ r-B ∧
      0.08*(r-l)*(p-(l+r)/2) = R₀ r-R₀ l+A-B := by
  have h₁ : 0 ≤ p := by linarith only [hx.1]
  obtain ⟨w,v⟩ := pair ht h hc he ⟨h₁,hx.2⟩ ha hp hq hn hm
  have hl := ((quantitative ht h hc he h₁ (hn.1.le.trans hx.2) ha hp hn).2 hx.1).1
  have hr := ((quantitative ht h hc he (h₁.trans hm.1.le) hx.2 hp hq hm).2
    (hx.1.trans hm.1.le)).1
  exact actual_tie_sharp ht w v hl hr

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankPair.lean
section
/-! E.17. Partition the force at a real cut into the incident term and
three terms indexed by separate populations, with the full denominator. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q r s : ℝ}
variable {Φ ρ σ ξ : Measure ℝ} [IsProbabilityMeasure Φ]
  [IsFiniteMeasure ρ] [IsFiniteMeasure σ] [IsFiniteMeasure ξ]

abbrev law (T : ℝ → ℝ) := classical.source.map T
abbrev west (T : ℝ → ℝ) := leftPart classical T
abbrev east (T : ℝ → ℝ) := rightPart classical T
abbrev cell (T : ℝ → ℝ) (a p : ℝ) :=
  (classical.source.restrict (Ioc a p)).map T

theorem west_split (ht : T ∈ classical.canonical) (h : a < p) :
    west T p = west T a + cell T a p := by
  have hj : Disjoint (Iic a) (Ioc a p) := disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁) h₂.1
  have hu : Iic a ∪ Ioc a p = Iic p := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · rintro (hx|hx)
      · exact hx.trans h.le
      exact hx.2
    intro hx
    exact (le_or_gt x a).imp_right fun h' => ⟨h',hx⟩
  unfold west leftPart cell
  rw [← Measure.map_add _ _ ht.1.sig,
    Measure.restrict_congr_set Iio_ae_eq_Iic,Measure.restrict_congr_set Iio_ae_eq_Iic,
    ← Measure.restrict_union hj measurableSet_Ioc,hu]

theorem east_split (ht : T ∈ classical.canonical) (h : p < q) :
    east T p = cell T p q + east T q := by
  unfold east rightPart cell
  rw [← Measure.map_add _ _ ht.1.sig,
    ← Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi,Ioc_union_Ioi_eq_Ioi h.le]

theorem controlled (ht : T ∈ classical.canonical) (p : ℝ) :
    west T p ≤ law T ∧ east T p ≤ law T := by
  have hs : law T = west T p + east T p := split_signals (canonical_policy ht) p
  rw [hs]
  exact ⟨le_add_of_nonneg_right bot_le,le_add_of_nonneg_left bot_le⟩

theorem west_limit (ht : T ∈ classical.canonical) (p : ℝ) :
    ∀ᵐ u ∂west T p, u ≤ leftSignal T p := by
  apply (ae_map_iff ht.1.sig.aemeasurable measurableSet_Iic).mpr
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  refine le_csSup ?_ (mem_image_of_mem _ hx)
  refine ⟨T p,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ordered_policy ht (le_of_lt hy)

theorem east_limit (ht : T ∈ classical.canonical) (p : ℝ) :
    ∀ᵐ u ∂east T p, T p ≤ u := by
  apply (ae_map_iff ht.1.sig.aemeasurable measurableSet_Ici).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact ordered_policy ht (le_of_lt hx)

theorem cell_lower (ht : T ∈ classical.canonical) (h : a < p) : cell T a p ≤ east T a := by
  rw [east_split ht h]
  exact le_add_of_nonneg_right bot_le

theorem cell_upper (ht : T ∈ classical.canonical) (h : a < p) : cell T a p ≤ west T p := by
  rw [west_split ht h]
  exact le_add_of_nonneg_left bot_le

def joint (Φ ρ ξ : Measure ℝ) (q : ℝ) :=
  (∫ v, ∫ u, energy Φ u v ∂ρ ∂ξ)/(0.08*q)

theorem joint_left (hρ : ρ ≤ Φ) (hσ : σ ≤ Φ) (hξ : ξ ≤ Φ) (q : ℝ) :
    joint Φ (ρ+σ) ξ q = joint Φ ρ ξ q + joint Φ σ ξ q := by
  have he : ∀ᵐ v ∂ξ, (∫ u, energy Φ u v ∂(ρ+σ)) =
      (∫ u, energy Φ u v ∂ρ) + (∫ u, energy Φ u v ∂σ) := by
    have hi := (integrable_prod_iff' (energy_meas Φ).aestronglyMeasurable).mp (energy_int Φ)
    filter_upwards [ae_mono hξ hi.1] with v hv
    exact integral_add_measure (hv.mono_measure hρ) (hv.mono_measure hσ)
  unfold joint
  rw [integral_congr_ae he,integral_add (energy_restrict hρ hξ).integral_prod_right
    (energy_restrict hσ hξ).integral_prod_right,add_div]

theorem joint_right (hρ : ρ ≤ Φ) (hσ : σ ≤ Φ) (hξ : ξ ≤ Φ) (q : ℝ) :
    joint Φ ρ (σ+ξ) q = joint Φ ρ σ q + joint Φ ρ ξ q := by
  unfold joint
  rw [integral_add_measure (energy_restrict hρ hσ).integral_prod_right
    (energy_restrict hρ hξ).integral_prod_right,add_div]

abbrev Q₀ := Geo.tail classical

theorem split_force (ht : T ∈ classical.canonical) (ha : b < a) (hp : a < p) (hq : p < q) :
    averageForce classical T p =
      joint (law T) (west T b) (east T p) (Q₀ p) +
      joint (law T) (cell T b a) (east T p) (Q₀ p) +
      (joint (law T) (cell T a p) (cell T p q) (Q₀ p) +
      joint (law T) (cell T a p) (east T q) (Q₀ p)) := by
  letI : IsProbabilityMeasure (law T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have h₁ := (cell_upper ht hp).trans (controlled ht p).1
  have h₂ := (cell_upper ht ha).trans (controlled ht a).1
  have h₃ := (cell_upper ht hq).trans (controlled ht q).1
  have he : averageForce classical T p = joint (law T) (west T p) (east T p) (Q₀ p) := by
    unfold joint Q₀ law west east Adjacent.energy
    rw [Adjacent.force (canonical_policy ht) (by norm_num [classical]),one_div,div_eq_inv_mul]
  rw [he,west_split ht hp,joint_left (controlled ht a).1 h₁ (controlled ht p).2,
    west_split ht ha,joint_left (controlled ht b).1 h₂ (controlled ht p).2]
  congr 1
  rw [east_split ht hq,joint_right h₁ h₃ (controlled ht q).2]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankFar.lean
section
/-! E.17. Certified distances and three omitted-pair charges in (far).
Both neighbouring gaps may be replaced by proven lower bounds. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q r s g d v u ℓ G D : ℝ}
variable {Φ ρ ξ : Measure ℝ} [IsProbabilityMeasure Φ]
  [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]

def omitted (ρ ξ : Measure ℝ) (p D : ℝ) :=
  8.84*Real.sqrt (ρ.real univ*ξ.real univ)/Q₀ p*Real.exp (-D^2/8)*farPolynomial (D+1)

def separation (g h : ℝ) := max 8.4 (g+max 4.2 (h-0.5)-0.5)

theorem joint_bound (ht : T ∈ classical.canonical) (hρ : ρ ≤ west T p) (hξ : ξ ≤ east T p)
    (hd : 8.4 ≤ D) (hs : D ≤ v-u)
    (hl : ∀ᵐ x ∂ρ, x ≤ u) (hr : ∀ᵐ y ∂ξ, v ≤ y) :
    |joint (law T) ρ ξ (Q₀ p)| ≤ omitted ρ ξ p D := by
  letI : IsProbabilityMeasure (law T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hμ : ρ+ξ ≤ law T := (add_le_add hρ hξ).trans_eq (split_signals (canonical_policy ht) p).symm
  have hl' : ∀ᵐ x ∂ρ, x ≤ (u+v)/2-D/2 := by
    filter_upwards [hl] with x hx
    linarith only [hx,hs]
  have hr' : ∀ᵐ y ∂ξ, (u+v)/2+D/2 ≤ y := by
    filter_upwards [hr] with y hy
    linarith only [hy,hs]
  have hp : 0 < Q₀ p := Geo.tpos _ _
  rw [joint,abs_div,abs_of_pos (show 0 < 0.08*Q₀ p by positivity),
    (energy_pair (hρ.trans (controlled ht p).1) (hξ.trans (controlled ht p).2)).2]
  exact far_bound hμ hd hp hl' hr'

theorem Window.deviation (w : Window T a p) :
    μ T a p-T a ≤ 0.5 ∧ leftSignal T p-μ T a p ≤ 0.5 := by
  obtain ⟨h₁,h₂,h₃⟩ := w.mean_limits
  unfold μ
  constructor <;> linarith only [h₁,h₂,h₃,w.width]

theorem west_distance (w : Window T a p) (z : Window T p q)
    (ha : 4.2 ≤ T a-leftSignal T a) (hl : ℓ-0.5 ≤ μ T a p-leftSignal T a) :
    separation (μ T p q-μ T a p) ℓ ≤ T p-leftSignal T a := by
  have h₁ : T a ≤ μ T a p := w.mean_limits.1
  have h₂ : μ T a p ≤ leftSignal T p := w.mean_limits.2.1
  apply cross_gap (x:=μ T a p)
  · linarith only [z.deviation.1]
  · linarith only [h₁,ha]
  · exact hl
  linarith only [h₁,h₂,ha,w.jump]

theorem east_distance (w : Window T a p) (z : Window T p q)
    (hr : r-0.5 ≤ T q-μ T p q) :
    separation (μ T p q-μ T a p) r ≤ T q-leftSignal T p := by
  have h₁ : T p ≤ μ T p q := z.mean_limits.1
  have h₂ : μ T p q ≤ leftSignal T q := z.mean_limits.2.1
  have h₃ := max_le (show 4.2 ≤ T q-μ T p q by linarith only [z.jump,h₂]) hr
  exact max_le (by linarith only [h₁,h₂,w.jump,z.jump]) (by linarith only [h₃,w.deviation.2])

theorem below_left (ht : T ∈ classical.canonical) (h : a < p) :
    west T a ≤ west T p := by
  rw [west_split ht h]
  exact le_add_of_nonneg_right bot_le

theorem above_right (ht : T ∈ classical.canonical) (h : p < q) :
    east T q ≤ east T p := by
  rw [east_split ht h]
  exact le_add_of_nonneg_left bot_le

theorem far_difference (ht : T ∈ classical.canonical) (w : Window T a p) (z : Window T p q)
    (hba : b < a) (hb : 4.2 ≤ T b-leftSignal T b) (ha : 4.2 ≤ T a-leftSignal T a)
    (hl : ℓ-0.5 ≤ μ T a p-leftSignal T a) (hr : r-0.5 ≤ T q-μ T p q) :
    let g := μ T p q-μ T a p
    let Dₗ := separation g ℓ
    let Dᵣ := separation g r
    |averageForce classical T p-joint (law T) (cell T a p) (cell T p q) (Q₀ p)| ≤
      omitted (cell T b a) (east T p) p Dₗ + omitted (west T b) (east T p) p (Dₗ+4.2) +
      omitted (cell T a p) (east T q) p Dᵣ := by
  let Dₗ := separation (μ T p q-μ T a p) ℓ
  let Dᵣ := separation (μ T p q-μ T a p) r
  have h₁ : 8.4 ≤ Dₗ := le_max_left ..
  have h₂ : 8.4 ≤ Dᵣ := le_max_left ..
  have h₃ := west_distance w z ha hl
  have h₄ := east_distance w z hr
  have h₅ : T b ≤ leftSignal T a := by
    apply le_csSup _ (mem_image_of_mem T (show b ∈ Iio a from hba))
    refine ⟨T a,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ordered_policy ht (le_of_lt hx)
  have h₆ : Dₗ+4.2 ≤ T p-leftSignal T b := cross_range h₃ (by linarith only [h₅,hb])
  have e₁ := joint_bound ht ((cell_upper ht hba).trans (below_left ht w.order))
    le_rfl h₁ h₃ (ae_mono (cell_upper ht hba) (west_limit ht a)) (east_limit ht p)
  have e₂ := joint_bound ht (below_left ht (hba.trans w.order)) le_rfl
    (by linarith only [h₁]) h₆ (west_limit ht b) (east_limit ht p)
  have e₃ := joint_bound ht (cell_upper ht w.order) (above_right ht z.order) h₂ h₄
    (ae_mono (cell_upper ht w.order) (west_limit ht p)) (east_limit ht q)
  rw [split_force ht hba w.order z.order,abs_le]
  constructor <;> linarith only [(abs_le.mp e₁).1,(abs_le.mp e₁).2,(abs_le.mp e₂).1,
    (abs_le.mp e₂).2,(abs_le.mp e₃).1,(abs_le.mp e₃).2]

theorem far_four (ht : T ∈ classical.canonical) (h₀ : 4.2 ≤ T b-leftSignal T b)
    (u : Window T b a) (w : Window T a p) (z : Window T p q) (v : Window T q s) :
    let g := μ T p q-μ T a p
    let Dₗ := separation g (μ T a p-μ T b a)
    let Dᵣ := separation g (μ T q s-μ T p q)
    |averageForce classical T p-joint (law T) (cell T a p) (cell T p q) (Q₀ p)| ≤
      omitted (cell T b a) (east T p) p Dₗ + omitted (west T b) (east T p) p (Dₗ+4.2) +
      omitted (cell T a p) (east T q) p Dᵣ :=
  far_difference ht w z u.order h₀ u.jump.le (ℓ:=μ T a p-μ T b a) (r:=μ T q s-μ T p q)
    (by linarith only [u.deviation.2]) (by linarith only [v.deviation.1])

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankN.lean
section
/-! E.17. The negative charge on the two incident populations and the
normalizations of the three remote error terms. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
set_option maxRecDepth 50000
set_option maxHeartbeats 7500000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q r s g d v u ℓ G D : ℝ}
variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]

theorem mass_east (ht : T ∈ classical.canonical) (p : ℝ) :
    (east T p).real univ = Q₀ p := by
  unfold east rightPart Q₀ Geo.tail
  simp only [Measure.real,Measure.map_apply ht.1.sig MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem mass_cell (ht : T ∈ classical.canonical) (a p : ℝ) :
    (cell T a p).real univ = Outer.Debit.Source.mass classical a p := by
  unfold cell Outer.Debit.Source.mass
  simp only [Measure.real,Measure.map_apply ht.1.sig MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem mass_diff (ht : T ∈ classical.canonical) (h : a < p) :
    (cell T a p).real univ = Q₀ a-Q₀ p := by
  rw [mass_cell ht]
  have hd : Disjoint (Ioc a p) (Ioi p) := Ioc_disjoint_Ioi_same
  have hs := measureReal_union (μ:=classical.source) hd measurableSet_Ioi
  rw [Ioc_union_Ioi_eq_Ioi h.le] at hs
  exact eq_sub_of_add_eq hs.symm

def priorRatio (a p : ℝ) := (Q₀ a-Q₀ p)/Q₀ p

theorem mass_products (ht : T ∈ classical.canonical) (ha : b < a) (hp : a < p) :
    (cell T b a).real univ*(east T p).real univ/(Q₀ p)^2 =
      priorRatio b a*(1+priorRatio a p) ∧
    (west T b).real univ*(east T p).real univ/(Q₀ p)^2 ≤ 1/Q₀ p ∧
    (cell T a p).real univ*(east T q).real univ/(Q₀ p)^2 = priorRatio a p*ratioQ p q := by
  letI : IsProbabilityMeasure (law T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have h₀ : 0 < Q₀ p := Geo.tpos _ _
  have h₁ : 0 < Q₀ a := Geo.tpos _ _
  have h₂ : (west T b).real univ ≤ 1 := by
    have he : (west T b).real univ ≤ (law T).real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) ((controlled ht b).1 univ)
    simpa using he
  rw [mass_east ht,mass_east ht,mass_diff ht ha,mass_diff ht hp]
  refine ⟨?_,?_,?_⟩
  · unfold priorRatio
    field_simp
    ring
  · rw [sq,mul_div_mul_right _ _ h₀.ne']
    exact div_le_div_of_nonneg_right h₂ h₀.le
  change (Q₀ a-Q₀ p)*Q₀ q/Q₀ p^2 = ((Q₀ a-Q₀ p)/Q₀ p)*(Q₀ q/Q₀ p)
  rw [div_mul_div_comm,sq]

omit [IsFiniteMeasure ρ] in
theorem density_increasing (h : ρ ≤ ξ) (y : ℝ) : density ρ y ≤ density ξ y :=
  integral_mono_measure h (.of_forall fun _ => gaussianPDFReal_nonneg ..) (section_int ξ y)

theorem density_nonempty (h : 0 < ρ.real univ) (y : ℝ) : 0 < density ρ y := by
  have h₀ (u : ℝ) : 0 < gaussianPDFReal u 1 y := by
    rw [Wits.Gaussian.normalize]
    exact mul_pos norm_pos (Wpos _ _)
  unfold density
  apply (integral_pos_iff_support_of_nonneg (fun x => (h₀ x).le) (section_int ρ y)).mpr
  rw [show Function.support (fun u => gaussianPDFReal u 1 y) = univ from
    eq_univ_iff_forall.mpr (fun u => (h₀ u).ne')]
  exact bot_lt_iff_ne_bot.mpr (fun he => by change ρ univ = 0 at he; rw [Measure.real,he,ENNReal.toReal_zero] at h;exact lt_irrefl _ h)

theorem negative_bound (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q) :
    let g := μ T p q-μ T a p
    let h := g-1.26
    let ρ := cell T a p
    let ξ := cell T p q
    (∫ y, Adjacent.charge (ρ+ξ) ρ ξ y)/0.08/Q₀ p ≤
      (g+1)*(priorRatio a p+(1-ratioQ p q))/0.08*(h+2/h)*bell h := by
  let g := μ T p q-μ T a p
  let ρ := cell T a p
  let ξ := cell T p q
  have h₀ : 0 < ρ.real univ := by
    rw [mass_cell ht]
    exact Outer.Debit.Source.pos _ w.order
  have hl : ρ ≤ ρ+ξ := le_add_of_nonneg_right bot_le
  have hr : ξ ≤ ρ+ξ := le_add_of_nonneg_left bot_le
  have h₁ (y : ℝ) : 0 < density (ρ+ξ) y :=
    (density_nonempty h₀ y).trans_le (density_increasing hl y)
  have h₂ : ∀ᵐ y ∂ξ, ∀ᵐ x ∂ρ, 4.2 ≤ y-x ∧ y-x ∈ Icc (g-1) (g+1) := by
    filter_upwards [ae_mono (cell_lower ht v.order) (east_limit ht p),
      ae_mono (cell_upper ht v.order) (west_limit ht q)] with y hy hy'
    filter_upwards [ae_mono (cell_lower ht w.order) (east_limit ht a),
      ae_mono (cell_upper ht w.order) (west_limit ht p)] with x hx hx'
    unfold g
    exact ⟨by linarith only [hy,hx',w.jump],
      by linarith only [hy,hx',v.deviation.1,w.deviation.2],
      by linarith only [hy',hx,v.deviation.2,w.deviation.1]⟩
  have hp : 0 < Q₀ p := Geo.tpos _ _
  have h₃ : 4.2 ≤ g := (jump_gap w v).le
  have h₄ := incident_charge (ρ+ξ) (density_increasing hl) (density_increasing hr) h₁ h₃ h₂
  refine (div_le_div_of_nonneg_right h₄ hp.le).trans (le_of_eq ?_)
  have h₅ : ρ.real univ+ξ.real univ = Q₀ p*(priorRatio a p+(1-ratioQ p q)) := by
    rw [mass_diff ht w.order,mass_diff ht v.order]
    change Q₀ a-Q₀ p+(Q₀ p-Q₀ q) = Q₀ p*((Q₀ a-Q₀ p)/Q₀ p+(1-Q₀ q/Q₀ p))
    field_simp
  rw [h₅]
  field_simp
  ring

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankMiddle.lean
section
/-! E.17. Increasing the two incident populations on the middle
observation interval. The translation is performed before any numerical
estimation and preserves the two derivatives of the observation density. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q r s g d x y l m z : ℝ}
variable {ρ ξ Φ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] [IsFiniteMeasure Φ]

def translate (l : ℝ) (ρ : Measure ℝ) := ρ.map (fun u => u-l)
instance (l : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] : IsFiniteMeasure (translate l ρ) := by
  unfold translate
  infer_instance

theorem translate_add (l : ℝ) (ρ ξ : Measure ℝ) :
    translate l (ρ+ξ) = translate l ρ + translate l ξ :=
  Measure.map_add _ _ (measurable_id'.sub measurable_const)

omit [IsFiniteMeasure ρ] in
theorem translate_lower (l : ℝ) (h : ∀ᵐ u ∂ρ, x ≤ u) :
    ∀ᵐ u ∂translate l ρ, x-l ≤ u := by
  apply (ae_map_iff (measurable_id'.sub measurable_const).aemeasurable measurableSet_Ici).mpr
  exact h.mono fun _ hu => sub_le_sub_right hu _

omit [IsFiniteMeasure ρ] in
theorem translate_upper (l : ℝ) (h : ∀ᵐ u ∂ρ, u ≤ x) :
    ∀ᵐ u ∂translate l ρ, u ≤ x-l := by
  apply (ae_map_iff (measurable_id'.sub measurable_const).aemeasurable measurableSet_Iic).mpr
  exact h.mono fun _ hu => sub_le_sub_right hu _

theorem translate_gaussian (l u y : ℝ) :
    gaussianPDFReal (u-l) 1 (y-l) = gaussianPDFReal u 1 y := by
  rw [translated_bell,translated_bell,sub_sub_sub_cancel_right]

theorem translate_density (l : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y : ℝ) :
    density (translate l ρ) (y-l) = density ρ y := by
  have hi := (section_int (translate l ρ) (y-l)).aestronglyMeasurable
  unfold density translate
  erw [integral_map (measurable_id'.sub measurable_const).aemeasurable hi]
  exact integral_congr_ae (.of_forall fun _ => translate_gaussian _ _ _)

theorem translate_first (l : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y : ℝ) :
    deriv (density (translate l ρ)) (y-l) = deriv (density ρ) y := by
  have hi := (first_int (translate l ρ) (y-l)).aestronglyMeasurable
  rw [(first_deriv _ _).deriv,(first_deriv _ _).deriv,translate,
    integral_map (measurable_id'.fun_sub measurable_const).aemeasurable hi]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change firstKernel (y-l) (u-l) = firstKernel y u
  simp only [firstKernel,translate_gaussian,sub_sub_sub_cancel_right]

theorem translate_second (l : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] (y : ℝ) :
    deriv (deriv (density (translate l ρ))) (y-l) = deriv (deriv (density ρ)) y := by
  have hi := (second_int (translate l ρ) (y-l)).aestronglyMeasurable
  rw [(second_deriv _ _).deriv,(second_deriv _ _).deriv,translate,
    integral_map (measurable_id'.fun_sub measurable_const).aemeasurable hi]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change secondKernel (y-l) (u-l) = secondKernel y u
  simp only [secondKernel,translate_gaussian,sub_sub_sub_cancel_right]

theorem translate_pair (l y : ℝ) :
    pairSum (translate l Φ) (translate l ρ) (translate l ξ) (y-l) = pairSum Φ ρ ξ y := by
  unfold pairSum activity
  rw [wronskian,wronskian,translate_density,translate_first,translate_first,translate_second,
    translate_second]

theorem actual_middle (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q)
    (hz : margin (μ T p q-μ T a p) ≤ y-μ T a p)
    (hy : margin (μ T p q-μ T a p) ≤ μ T p q-y) :
    pairSum (cell T a p + cell T p q) (cell T a p) (cell T p q) y ≤
      pairSum (law T) (west T p) (east T p) y := by
  let l := μ T a p
  let g := μ T p q-l
  let ρ := cell T a p
  let ξ := cell T p q
  let τ := west T a
  let ζ := east T q
  have h₀ : 0 < ρ.real univ := by rw [mass_cell ht];exact Outer.Debit.Source.pos _ w.order
  have h₁ : 0 < ξ.real univ := by rw [mass_cell ht];exact Outer.Debit.Source.pos _ v.order
  have hx (b c : ℝ) (h : b < c) : T b ≤ leftSignal T c := by
    apply le_csSup _ (mem_image_of_mem T (show b ∈ Iio c from h))
    refine ⟨T c,?_⟩
    rintro _ ⟨t,ht',rfl⟩
    exact ordered_policy ht (le_of_lt ht')
  have hh (b : ℝ) : leftSignal T b ≤ T b := by
    apply csSup_le (nonempty_Iio.image T)
    rintro _ ⟨t,ht',rfl⟩
    exact ordered_policy ht (le_of_lt ht')
  have ha : ∀ᵐ u ∂translate l ρ, u ≤ 0.5 :=
    (translate_upper l (ae_mono (cell_upper ht w.order) (west_limit ht p))).mono
      fun _ hu => hu.trans w.deviation.2
  have hb : ∀ᵐ u ∂translate l ξ, g-0.5 ≤ u := by
    filter_upwards [translate_lower l (ae_mono (cell_lower ht v.order)
      (east_limit ht p))] with u hu
    unfold g
    linarith only [hu,v.deviation.1]
  have hc : ∀ᵐ u ∂translate l τ, u ≤ 0.5 := by
    filter_upwards [translate_upper l (west_limit ht a)] with u hu
    exact hu.trans ((sub_le_sub_right ((hh a).trans (hx _ _ w.order)) _).trans w.deviation.2)
  have hd : ∀ᵐ t ∂translate l τ, ∀ᵐ u ∂translate l ρ, t ≤ u := by
    filter_upwards [translate_upper l (west_limit ht a)] with t ht'
    filter_upwards [translate_lower l (ae_mono (cell_lower ht w.order) (east_limit ht a))] with u hu
    exact ht'.trans ((sub_le_sub_right (hh _) _).trans hu)
  have he : ∀ᵐ t ∂translate l ζ, ∀ᵐ u ∂translate l ξ, u ≤ t := by
    filter_upwards [translate_lower l (east_limit ht q)] with t ht'
    filter_upwards [translate_upper l (ae_mono (cell_upper ht v.order) (west_limit ht q))] with u hu
    exact hu.trans ((sub_le_sub_right (hh _) _).trans ht')
  have hf : margin g ≤ g-(y-l) := by unfold g;rw [sub_sub_sub_cancel_right];exact hy
  have hl : 0 < density (translate l ρ) (y-l) := by
    rw [translate_density]
    exact density_nonempty h₀ _
  have hr : 0 < density (translate l ξ) (y-l) := by
    rw [translate_density]
    exact density_nonempty h₁ _
  have h := middle_increase (jump_gap w v).le hz hf hl hr ha hb hc hd he
  have hs : law T = west T p + east T p := split_signals (canonical_policy ht) p
  rw [hs,west_split ht w.order,east_split ht v.order,add_comm (west T a),
    ← translate_pair l y,← translate_pair l y (Φ:=cell T a p+west T a+(cell T p q+east T q))]
  simp only [translate_add]
  exact h

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankRatios.lean
section
/-! E.17. The two coefficients of the restricted force. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q x : ℝ}

theorem ratio_exp (h : x ≤ 14) : Real.exp x ≤ 1300000 := by
  have he : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
  have hm : Real.exp 14 ≤ 2.72^14 := by
    rw [show (14:ℝ)=(14:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _
  exact (Real.exp_le_exp.mpr h).trans (hm.trans (by norm_num))

theorem first_tail : 1 ≤ 7000000 * Q₀ 21 := by
  have hp : 0 < Q₀ 21 := Geo.tpos _ _
  have hh : 25*dens classical 21 ≤ 23 * Q₀ 21 := by
    have hx := excess_upper (p:=classical) rfl (show (0:ℝ)<21 by norm_num)
    rw [Adjacent.excess,Geo.hazard,←mul_div_assoc] at hx
    exact (div_le_iff₀ hp).mp (by linarith only [hx])
  have he : Real.exp (21^2/50) ≤ 25000 := by
    have hb : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
    have ha : Real.exp 10 ≤ 2.72^10 := by
      rw [show (10:ℝ)=(10:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hb _
    exact (Real.exp_le_exp.mpr (show (21:ℝ)^2/50 ≤ 10 by norm_num)).trans (ha.trans (by norm_num))
  have hv : 0.3989 ≤ unitFactor := by simpa [unitFactor] using Cert.normalizer.le
  have hd : (0.3989:ℝ)/5/25000 ≤ dens classical 21 := by
    rw [Geo.dens_exp (p:=classical) rfl,show (-(1/50):ℝ)*21^2=-(21^2/50) by ring,
      Real.exp_neg,←div_eq_mul_inv]
    exact div_le_div₀ (div_nonneg norm_pos.le (by norm_num)) (by linarith only [hv]) (Real.exp_pos _) he
  linarith only [hd,hh]

theorem coefficient_range (w : Window T a p) (hp : p ≤ 34.5) :
    priorRatio a p ∈ Ioc (0:ℝ) (7*10^6) := by
  have h₀ : 0 < Q₀ p := Geo.tpos _ _
  have h₁ : 0 < Q₀ a := Geo.tpos _ _
  have h₂ : 0 < Q₀ a-Q₀ p := by
    have hd : Disjoint (Ioc a p) (Ioi p) := Ioc_disjoint_Ioi_same
    have ht := measureReal_union (μ:=classical.source) hd measurableSet_Ioi
    rw [Ioc_union_Ioi_eq_Ioi w.order.le] at ht
    change Q₀ a = Outer.Debit.Source.mass classical a p+Q₀ p at ht
    rw [ht,add_sub_cancel_right]
    exact Outer.Debit.Source.pos _ w.order
  refine ⟨div_pos h₂ h₀,(div_le_iff₀ h₀).mpr ?_⟩
  rcases le_or_gt p 21 with hs|hs
  · have hh : Q₀ 21 ≤ Q₀ p := measureReal_mono (Ioi_subset_Ioi hs)
    have hu : Q₀ a ≤ 1 := measureReal_le_one
    linarith only [hu,h₀,hh,first_tail]
  have ha : 9 ≤ a := by linarith only [w.width,hs]
  have h₃ : 25*dens classical p ≤ 36*Q₀ p := by
    have hx := excess_upper (p:=classical) rfl (show 0<p by linarith only [hs])
    rw [Adjacent.excess,Geo.hazard,←mul_div_assoc] at hx
    have hy : 25/p ≤ 1.5 := (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
    exact (div_le_iff₀ h₀).mp (by linarith only [hx,hy,hp])
  have h₄ : 9*Q₀ a ≤ 25*dens classical a := by
    have hx := excess_pos (p:=classical) rfl a
    rw [Adjacent.excess,Geo.hazard,←mul_div_assoc] at hx
    exact (le_div_iff₀ h₁).mp (by linarith only [hx,ha])
  have h₅ : dens classical a ≤ 1300000 * dens classical p := by
    have ht : a^2 ≥ (p-11.85)^2 :=
      pow_le_pow_left₀ (by linarith only [hs]) (by linarith only [w.width]) _
    have he := ratio_exp (show (p^2-a^2)/50 ≤ 14 by linarith only [ht,hp])
    have hm : dens classical a = Real.exp ((p^2-a^2)/50)*dens classical p := by
      rw [Geo.dens_exp (p:=classical) rfl,Geo.dens_exp (p:=classical) rfl,
        mul_left_comm (Real.exp _),←Real.exp_add]
      ring_nf
    rw [hm]
    exact mul_le_mul_of_nonneg_right he (by rw [Geo.dens_exp (p:=classical) rfl];have := norm_pos;positivity)
  linarith only [h₀,h₃,h₄,h₅]

theorem posterior_range (w : Window T p q) : 1-ratioQ p q ∈ Ioc (0:ℝ) 1 := by
  have h₀ := (ratio_window classical w.order.le).1
  have h₁ : 0 < Q₀ p := Geo.tpos _ _
  have hd : Disjoint (Ioc p q) (Ioi q) := Ioc_disjoint_Ioi_same
  have ht := measureReal_union (μ:=classical.source) hd measurableSet_Ioi
  rw [Ioc_union_Ioi_eq_Ioi w.order.le] at ht
  change Q₀ p = Outer.Debit.Source.mass classical p q+Q₀ q at ht
  have hv : ratioQ p q < 1 := (div_lt_one h₁).mpr (by linarith only [ht,Outer.Debit.Source.pos classical w.order])
  exact ⟨sub_pos.mpr hv,sub_le_self _ h₀.le⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankRange.lean
section
/-! E.17. Closed starting ranges for the pressure propagation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Adjacent Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Debit
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q r s g d x y ℓ z : ℝ}

theorem Window.tight_left (w : Window T a p) (h : 8.4 ≤ p) :
    p-μ T a p ∈ Icc (2.05:ℝ) 6.01 := by
  obtain ⟨z,hz,hz',hr,hf⟩ := w.exit h
  have he : z ≤ p := by linarith only [hr.1]
  have h₁ := w.branch.difference le_rfl he hz
  have h₂ := w.branch.difference hz le_rfl he
  rw [piece_inner w.order,hf] at h₁
  rw [piece_right,hf] at h₂
  unfold μ
  exact ⟨by linarith only [w.mean_limits.2.1,h₂.2,hr.1],
    by linarith only [w.mean_limits.1,h₁.2,hz',hr.2]⟩

theorem Window.tight_mean (w : Window T p q) (h : 6.45 ≤ p) :
    μ T p q-T p < 0.11 := by
  have hi := displacement_mean classical w.order w.branch
  have he : μ T p q-T p ≤ 0.042*Source.mean classical p q := by
    unfold μ
    rw [←piece_mean T p q]
    rw [integral_sub (w.branch.integrable classical) (integrable_const _),setIntegral_const,
      smul_eq_mul,piece_inner w.order,sub_div] at hi
    have hp := (Source.pos classical w.order).ne'
    unfold Source.mass at hp hi
    rw [mul_div_cancel_left₀ _ hp] at hi
    exact hi
  exact (branch_prior (p:=classical) rfl w.order he).1 h

theorem Window.tight_right (w : Window T a p) (v : Window T p q) (h : 8.4 ≤ p) :
    μ T p q-p ∈ Icc (1.9:ℝ) 5.96 := by
  have hd := (w.late h).1
  have hl : T p ≤ μ T p q := v.mean_limits.1
  exact ⟨by linarith only [hl,hd.1],by
      linarith only [hd.2,v.tight_mean (by linarith only [h])]⟩

theorem early_right (ht : T ∈ classical.canonical) (v : Window T p q)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (hw : p ∈ Icc (0:ℝ) 8.4) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T p q) :
    μ T p q-p ∈ Icc (1.9:ℝ) 4.5 := by
  obtain ⟨z,a,b,l,r,hz,hj,hr,_,_,hen,hb,_,_⟩ := h
  rcases le_or_gt q b with hl|hl
  · exact (early_risk ht v hc hz hj hr ⟨hw.1.trans hn.1.le,hl⟩ hp hq hn).1.2.2
  have hr' : r ∈ jumps T := Stability.jump_of_tie ht ((hr.unique r ⟨by
    linarith only [hen.1.1],by linarith only [hen.2.2.2.2.2.2.1.1]⟩).mpr rfl)
  have hpr : r ≤ p := le_of_not_gt fun hh => hn.2 r
    ⟨hh,by linarith only [hl,hen.2.2.2.2.2.2.1.1]⟩ hr'
  have hh := (hr.unique p ⟨by linarith only [hen.1.1,hpr],
    by linarith only [hw.2,hb.1]⟩).mp (positioned_tie ht hp)
  subst p
  have h₀ : T r ≤ μ T r q := v.mean_limits.1
  have h₁ : 6.45 ≤ r := by linarith only [hr.start.1,hen.1.1]
  exact ⟨by linarith only [h₀,hen.2.1.1],by linarith only [v.tight_mean h₁,hen.2.1.2]⟩

theorem base_box (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    (p-a ∈ Ioo (4.2:ℝ) 11.86 ∧ q-p ∈ Ioo (4.2:ℝ) 11.86) ∧
    p-μ T a p ∈ Icc (2.05:ℝ) 6.01 ∧ μ T p q-p ∈ Icc (1.9:ℝ) 6.32 ∧
    μ T p q-μ T a p ∈ Icc (4.2:ℝ) 12.1 := by
  obtain ⟨w,v⟩ := pair ht h hc he hw ha hp hq hn hm
  have h₁ : p-μ T a p ∈ Icc (2.05:ℝ) 6.01 ∧ μ T p q-p ∈ Icc (1.9:ℝ) 5.96 := by
    rcases le_or_gt 8.4 p with h'|h'
    · exact ⟨w.tight_left h',w.tight_right v h'⟩
    have h₂ := early_right ht v h hc ⟨hw.1,h'.le⟩ hp hq hm
    obtain ⟨z,x,b,l,r,hz,hj,hr,_,_,_,hb,_⟩ := h
    have h₃ := (early_risk ht w hc hz hj hr ⟨hw.1,by linarith only [hb.1,h']⟩ ha hp hn).1.2.1
    exact ⟨⟨h₃.1,h₃.2.trans (by norm_num)⟩,⟨h₂.1,h₂.2.trans (by norm_num)⟩⟩
  exact ⟨⟨⟨w.growth,by linarith only [w.width]⟩,⟨v.growth,by linarith only [v.width]⟩⟩,
    h₁.1,⟨h₁.2.1,h₁.2.2.trans (by norm_num)⟩,
    ⟨(jump_gap w v).le,by linarith only [h₁.1.2,h₁.2.2]⟩⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP68CutJoint
public import WitsBenchmark.CP72Early

@[expose] public section

-- V14RankWalk.lean
section
/-! E.17. Exact statistics used by the interval propagation. The row
predicate at a negative cut is obtained by reflection, including the
mean of the actual policy. Beyond 34.5 only the left offset is returned. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 50000
set_option maxHeartbeats 10500000
set_option Elab.async false
set_option autoImplicit false
variable {T U : ℝ → ℝ} {a b c d p q r s : ℝ}

def stats (T : ℝ → ℝ) (a p q : ℝ) := atCut p a q (μ T a p) (μ T p q)

def mirror (x : Outer.Ranking.State) : Outer.Ranking.State :=
  ⟨-x.c,x.g,-x.e,x.dr,x.dl,x.R,x.L⟩

def startRange (x : Outer.Ranking.State) : Prop :=
  x.g ∈ Icc (4.2:ℝ) 12.1 ∧ x.e ∈ Icc (-2.2:ℝ) 2.2 ∧
  x.dl ∈ Icc (2.05:ℝ) 6.01 ∧ x.dr ∈ Icc (1.9:ℝ) 6.32 ∧
  x.L ∈ Icc (4.2:ℝ) 11.86 ∧ x.R ∈ Icc (4.2:ℝ) 11.86

def Actual (P : Outer.Ranking.State → Prop) :=
  ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
    a ∈ jumps T → p ∈ jumps T → q ∈ jumps T →
    MatrixProof.Next T a p → MatrixProof.Next T p q → P (stats T a p q)

def EitherRay (P : Outer.Ranking.State → Prop) (x : Outer.Ranking.State) :=
  (0 ≤ x.c → P x) ∧ (x.c ≤ 0 → P (mirror x))

def Forward (P : Outer.Ranking.State → Prop) (x : Outer.Ranking.State) :=
  (0 ≤ x.c ∧ x.c ≤ 34.5 ∧ P x) ∨
    (34.5 < x.c ∧ x.dl ∈ Icc (2.05:ℝ) 6.01)

theorem initial_stats (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual startRange := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨⟨hl,hr⟩,h₁,h₂,h₃⟩ := base_box ht (ho _ ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  refine ⟨h₃,?_,h₁,h₂,⟨hl.1.le,hl.2.le⟩,hr.1.le,hr.2.le⟩
  change p-(μ T p q+μ T a p)/2 ∈ Icc (-2.2:ℝ) 2.2
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem mirror_mean
    (he : flipLaw T =ᵐ[classical.source] U) (h : a < b) :
    μ U (-b) (-a) = -μ T a b := by
  rw [show -μ T a b = μ (reverseLaw T) (-b) (-a) from
    (reverse_mean (p:=classical) rfl h T).symm]
  unfold μ Outer.intervalMean
  rw [integral_congr_ae (ae_restrict_of_ae (show U =ᵐ[classical.source] reverseLaw T from he.symm))]

theorem mirror_stats
    (he : flipLaw T =ᵐ[classical.source] U) (h : a < p) (k : p < q) :
    stats U (-q) (-p) (-a) = mirror (stats T a p q) := by
  unfold stats mirror
  rw [mirror_mean he k,mirror_mean he h]
  simp only [atCut]
  congr 1 <;> ring

theorem mirror_next (ht : T ∈ classical.canonical)
    (hu : U ∈ classical.canonical) (he : flipLaw T =ᵐ[classical.source] U)
    (hn : MatrixProof.Next T p q) : MatrixProof.Next U (-q) (-p) := by
  refine ⟨neg_lt_neg hn.1,?_⟩
  intro z hz hj
  exact hn.2 (-z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
    ((jump_reflect ht hu he z).mp hj)

variable {P : Outer.Ranking.State → Prop}

theorem Actual.signed (h : Actual P) (ht : T ∈ classical.canonical)
    (hw : p ∈ Icc (-34.5:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    EitherRay P (stats T a p q) := by
  refine ⟨fun hv => h T ht a p q ⟨hv,hw.2⟩ ha hp hq hn hm,?_⟩
  change p ≤ 0 → _
  intro hv
  obtain ⟨hu,he⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu he,neg_neg]
  rw [←mirror_stats he hn.1 hm.1]
  exact h _ hu _ _ _ ⟨neg_nonneg.mpr hv,by linarith only [hw.1]⟩ (hj q hq) (hj p hp) (hj a ha)
    (mirror_next ht hu he hm) (mirror_next ht hu he hn)

theorem Actual.next (h : Actual P) (ht : T ∈ classical.canonical)
    (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hr : r ∈ jumps T)
    (hn : MatrixProof.Next T p q) (hm : MatrixProof.Next T q r) :
    Forward P (stats T p q r) := by
  have hq' := hw.1.trans hn.1.le
  rcases le_or_gt q 34.5 with hl|hl
  · exact .inl ⟨hq',hl,h _ ht _ _ _ ⟨hq',hl⟩ hp hq hr hn hm⟩
  exact .inr ⟨hl,(located ht (ho _ ht).1 (hc _ ht) (he _ ht) hq' hw.2 hp hq hn).tight_left
    (by linarith only [hl])⟩

theorem Actual.neighbors (h : Actual P) (ht : T ∈ classical.canonical)
    (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let b := leftN ht a
    let r := rightN ht q
    let s := rightN ht r
    let x := stats T a p q
    let u := stats T b a p
    let v := stats T p q r
    let w := stats T q r s
    P x ∧ EitherRay P u ∧ Forward P v ∧
      x.L = x.dl+u.dr ∧ x.R = x.dr+v.dl ∧
      (p ≤ 21 → P v ∧ Forward P w) ∧ (p ≤ 10 → P w) := by
  obtain ⟨hb,hb'⟩ := leftN_spec ht a
  obtain ⟨hr,hr'⟩ := rightN_spec ht q
  obtain ⟨hs,hs'⟩ := rightN_spec ht (rightN ht q)
  obtain ⟨w,v⟩ := pair ht (ho T ht).1 (hc T ht) (he T ht) hw ha hp hq hn hm
  have hu : a ∈ Icc (-34.5:ℝ) 34.5 := ⟨by linarith only [hw.1,w.width],hn.1.le.trans hw.2⟩
  have hv (hz : p ≤ 21) : q ∈ Icc (0:ℝ) 34.5 :=
    ⟨hw.1.trans hm.1.le,by linarith only [hz,v.width]⟩
  refine ⟨h T ht a p q hw ha hp hq hn hm,h.signed ht hu hb ha hp hb' hn,
    h.next ht ho hc he hw hp hq hr hm hr',?_,?_,?_,?_⟩
  · simp only [stats,atCut];ring
  · simp only [stats,atCut];ring
  · intro hz
    exact ⟨h T ht _ _ _ (hv hz) hp hq hr hm hr',h.next ht ho hc he (hv hz) hq hr hs hr' hs'⟩
  intro hz
  have hh := (hv (by linarith only [hz])).1.trans hr'.1.le
  have ht' := located ht (ho _ ht).1 (hc _ ht) (he _ ht) hh (hv (by linarith only [hz])).2 hq hr hr'
  exact h T ht _ _ _ ⟨hh,by linarith only [hz,v.width,ht'.width]⟩ hq hr hs hr' hs'

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankAllSteep.lean
section
/-! Both slope bounds on all complete incident intervals, without
assuming either of the first two curvature fields of FiniteRanges. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Adjacent Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Debit
set_option maxRecDepth 50000
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q r s g d x y ℓ z : ℝ}

theorem slope_on_packet (ht : T ∈ classical.canonical)
    (hl : Junction (R (classical.fit T)) x a ℓ)
    (hw : q ∈ Ioc ℓ b)
    (hb : r ≤ b) (hd : a < r)
    (hu : ∀ z ∈ Icc a b, Tie (R (classical.fit T)) z ↔ z=r)
    (ho : ∀ z ∈ Icc a r, BranchData (R (classical.fit T)) a z)
    (hf : BranchResult classical (classical.fit T)
      (inverseBranch (R (classical.fit T)) a) ℓ r)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    steeper T p q := by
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
  have h₂ : ℓ ≤ p := le_of_not_gt fun h' => hn.2 _ ⟨h',by
    linarith only [hd,hl.right.1]⟩ hj
  have h₃ : p=ℓ := (hl.unique p ⟨hl.cut.1.trans h₂,h₁.le⟩).mp (positioned_tie ht hp)
  subst p
  intro t ht'
  have heq : inverseBranch (R (classical.fit T)) a =ᶠ[𝓝 t] pieceAt T r := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with y hy
    exact (packet_eq ht hl hb hu ho hy).trans (piece_inner hy.2).symm
  rw [←heq.deriv_eq]
  exact (hf.globalSlope _ (Ioo_subset_Icc_self ht')).1.le

theorem slope_central (ht : T ∈ classical.canonical)
    (hc : MainAndOuter (R (classical.fit T)) T) (ha : |a| ≤ 4)
    (hl : Junction (R (classical.fit T)) x a ℓ)
    (hr : Junction (R (classical.fit T)) a b r)
    (hw : q ∈ Ioc ℓ b) (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    steeper T p q := by
  have hs := packet_regular hc hr.pair.1 ha hl hr
  have hf := local_result ht rfl hr.pair.1 hr.close.1 hl.right
    (show r-a ∈ Ioo (2.45:ℝ) 4.15 from
      ⟨by linarith only [hr.left.1],by linarith only [hr.left.2]⟩)
    hl.higher hr.lower hs (Initial.central ht ha hl hr hs) (by norm_num)
  exact slope_on_packet ht hl hw hr.cut.2 (by linarith only [hr.left.1]) hr.unique hr.lower hf hp hq hn

theorem all_slopes (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hx : 0 ≤ q) (hw : p ≤ 34.5)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    steeper T p q := by
  rcases le_or_gt 15.5 q with hq'|hq'
  · exact ((quantitative ht h hc he hx hw hp hq hn).2 hq').1
  obtain ⟨z,a,b,l,r,hz,hj,hr,hs,_,hen,_,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  rcases le_or_gt q b with hl|hl
  · rcases lt_or_ge l q with h'|h'
    · have hf := local_result ht rfl hj.pair.2.1 hj.close.2.1 hj.right hen.1 hj.higher
        hr.outgoing hs (Initial.first ht hj hr hs) (by norm_num)
      exact slope_on_packet ht hj ⟨h',hl⟩ (by linarith only [hr.distance.2,hr.spacing.1])
        (by linarith only [hr.distance.1]) hr.unique hr.outgoing hf hp hq hn
    obtain ⟨y,d,h₁⟩ := Stability.preceding hc hz hj
    rcases lt_or_ge d q with hy|hy
    · exact slope_central ht hc hz h₁ hj ⟨hy,h'.trans hj.cut.2⟩ hp hq hn
    have hy' : |y| ≤ 4 := abs_le.mpr ⟨by linarith only [hx,hy,h₁.left.2],
      h₁.pair.2.2.1.le.trans (abs_le.mp hz).2⟩
    obtain ⟨t,s,h₂⟩ := Stability.preceding hc hy' h₁
    have hs' : s<q := by linarith only [hx,h₂.right.1,h₁.left.1,h₁.right.1,(abs_le.mp hz).2]
    exact slope_central ht hc hy' h₂ h₁ ⟨hs',hy.trans h₁.cut.2⟩ hp hq hn
  have h₀ : 6.45 ≤ r := by linarith only [hr.start.1,hen.1.1]
  obtain ⟨u,d,v,hu,hd,hu',hs',hh⟩ :=
    positioned_step ht H hi h₀ hv hl (by linarith only [hq']) hp hq hn
  subst q
  have hk : classical.k^2=0.04 := by norm_num [classical]
  obtain ⟨hLow,hHigh⟩ := he hu hd hu' hs'
  obtain ⟨heq,ctrl⟩ := OneSided.later_complete ht hk rfl hu' hs'.reached hu hLow
  have hs : BranchResult classical (classical.fit T) (inverseBranch (R (classical.fit T)) u)
      p (u+d) := (ctrl.complete_iff ht).mpr (by
    intro t ht'
    rw [heq ht']
    exact hHigh t ht')
  intro t ht'
  have hh : inverseBranch (R (classical.fit T)) u =ᶠ[𝓝 t] pieceAt T (u+d) := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with y hy
    exact heq (Ioo_subset_Icc_self hy)
  rw [←hh.deriv_eq]
  exact (hs.globalSlope _ (Ioo_subset_Icc_self ht')).1.le

theorem both_variances (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hx : 0 ≤ q) (hw : p ≤ 34.5)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    0.021^2*Source.variance classical p q ≤
      (∫ x, x^2 ∂centered T p q) ∧
      (∫ x, x^2 ∂centered T p q) ≤ 0.042^2*Source.variance classical p q := by
  rw [center_integral ht p q (show Continuous (fun x : ℝ => x^2) by fun_prop)]
  exact independent_copy classical hn.1 (located ht h hc he hx hw hp hq hn).branch
    (all_slopes ht h hc he hx hw hp hq hn)

theorem both_ties (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hx : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let l := Outer.intervalMean classical T a p
    let r := Outer.intervalMean classical T p q
    let R₀ := R (classical.fit T)
    ∃ A ∈ creditRange classical a p p, ∃ B ∈ creditRange classical p q p,
      Outer.minimum (classical.k^2) R₀ p = 0.04*(p-l)^2+R₀ l-A ∧
      Outer.minimum (classical.k^2) R₀ p = 0.04*(p-r)^2+R₀ r-B ∧
      0.08*(r-l)*(p-(l+r)/2) = R₀ r-R₀ l+A-B := by
  obtain ⟨w,v⟩ := pair ht h hc he hx ha hp hq hn hm
  exact actual_tie_sharp ht w v
    (all_slopes ht h hc he hx.1 (hn.1.le.trans hx.2) ha hp hn)
    (all_slopes ht h hc he (hx.1.trans hm.1.le) hx.2 hp hq hm)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankTrace.lean
section
/-! A one-point posterior obstruction to a large preceding mass and
small gap. At the right trace the risk already controls a left-tail
observation. No pressure table and no ranking estimate is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
set_option maxRecDepth 50000
set_option maxHeartbeats 7500000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q r u v m y g D x z ℓ d k t : ℝ}

theorem observed_left (ht : T ∈ classical.canonical) (hR : R (classical.fit T) u < 0.283) :
    u-post (law T) (u-1.65) < 2.41 := by
  letI : IsProbabilityMeasure (law T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let h := post (law T)
  have hm : Monotone h := post_mono _
  have hi := R_integrable (post_cont (law T)) (Real.sqrt_nonneg _)
    (post_growth (signal_moment classical.source_moment.1 ht.1).2.1) u
  have hl : 0.049 < noise.real (Iio (-1.65)) := by
    have he : noise.map (fun x => -x) = noise := Remote.reflect_map _
    conv_rhs => rw [←he]
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iio,
      show (fun x : ℝ => -x) ⁻¹' Iio (-1.65) = Ioi 1.65 by ext;simp]
    exact Outer.Debit.Late.noise_lower
  by_contra! he
  have hh : (∫ _ in Iio (-1.65), (2.41:ℝ)^2 ∂noise) ≤ R h u := by
    refine le_trans ?_ (setIntegral_le_integral (s:=Iio (-1.65)) hi (.of_forall fun _ => sq_nonneg _))
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Iio
    intro x hx
    have h₀ := hm (show u+x ≤ u-1.65 by rw [mem_Iio] at hx;linarith only [hx])
    change 2.41^2 ≤ (u-h (u+x))^2
    change 2.41 ≤ u-h (u-1.65) at he
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [h₀,he]) 2
  rw [setIntegral_const,smul_eq_mul] at hh
  change R h u < 0.283 at hR
  linarith only [hl,hh,hR]

theorem rescaled_west (ht : T ∈ classical.canonical) (ha : a < p) (u : ℝ) :
    ENNReal.ofReal (priorRatio a p*Q₀ p) •
      (centered T a p).map (fun v => u-(u-μ T a p)+v) ≤ west T p := by
  have h₀ : 0 < Q₀ p := Geo.tpos _ _
  have h₁ : priorRatio a p*Q₀ p = Outer.Debit.Source.mass classical a p := by
    rw [priorRatio,div_mul_cancel₀ _ h₀.ne',←mass_diff ht ha,mass_cell ht]
  rw [←Measure.map_smul _ (show AEMeasurable (fun v => u-(u-μ T a p)+v) (centered T a p) by fun_prop),centered,h₁,Outer.Debit.Source.mass,
    part_rescale T _ (part_middle classical ha) ht.1.sig,Measure.map_map
      (by fun_prop) (ht.1.sig.fun_sub measurable_const)]
  have he : (fun v => u-(u-μ T a p)+v) ∘ (fun w => T w-Outer.intervalMean classical T a p) = T := by
    funext x
    simp only [Function.comp_apply,μ]
    ring
  rw [he]
  exact cell_upper ht ha

theorem trace_test (ht : T ∈ classical.canonical)
    (w : Window T a p) (hp : p ≤ 34.5) (hR : R (classical.fit T) (T p) < 0.283) :
    let d := T p-μ T a p
    (d-2.91)*oddsFloor d (priorRatio a p) 1.65 < 2.41 := by
  let d := T p-μ T a p
  let b := priorRatio a p
  letI : IsProbabilityMeasure (law T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  letI := w.probability ht
  have ho : μ T a p ≤ leftSignal T p := w.mean_limits.2.1
  have hd : 0.5 ≤ d := by unfold d;linarith only [ho,w.jump]
  have hb : 0 ≤ b := (coefficient_range w hp).1.le
  obtain ⟨hz,_,_,hh⟩ := trace_floor_size hd hb 1.65
  change (d-2.91)*oddsFloor d b 1.65 < 2.41
  by_contra! hu
  have h₁ : 2.41 ≤ terminalFloor d b 1.65 := by
    by_contra! h
    linarith only [hh,hu,h,mul_le_mul_of_nonneg_right h.le hz]
  have h₂ : ∀ᵐ x ∂west T p, x ≤ T p-(d-0.5) := by
    filter_upwards [west_limit ht p] with x hx
    unfold d
    linarith only [w.deviation.2,hx]
  have hw := w.narrow ht
  have hw' : Narrow (centered T a p) 0.011 :=
    ⟨hw.strip,hw.zero,hw.variance.trans (by norm_num)⟩
  have h₃ := Adjacent.trace_mass (controlled ht p).1 (Geo.tpos classical p).le hb hw'
    (rescaled_west ht w.order (T p)) 1.65
  rw [←show (east T p).real univ = Geo.tail classical p from mass_east ht p] at h₃
  have hs : law T = west T p + east T p := split_signals (canonical_policy ht) p
  have h₄ := trace_posterior hs hd hb h₂ (east_limit ht p) h₃ (by linarith only [h₁])
  exact (not_le_of_gt (observed_left ht hR)) (h₁.trans h₄)

def traceCap (d g : ℝ) := 2.41/(0.99449*(d-2.91))*Real.exp (g^2/2-1.65*g)

theorem prior_trace_bound (ht : T ∈ classical.canonical)
    (w : Window T a p) (hp : p ≤ 34.5) (hR : R (classical.fit T) (T p) < 0.283)
    (hD : 4.2 ≤ D) (hd : D ≤ T p-μ T a p) (hg : T p-μ T a p ≤ g) :
    priorRatio a p < traceCap D g := by
  let d := T p-μ T a p
  have hd' : 0 < D-2.91 := by linarith only [hD]
  have ha := trace_test ht w hp hR
  have hb := (coefficient_range w hp).1
  have h₀ : 0 < 0.99449*(D-2.91) := by positivity
  have h₁ : Real.exp (1.65*g-g^2/2) ≤ Real.exp (d*1.65-d^2/2) := by
    apply Real.exp_le_exp.mpr
    unfold d
    linarith only [mul_nonneg (sub_nonneg.mpr hg)
      (show 0 ≤ g+(T p-μ T a p)-3.3 by linarith only [hD,hd,hg])]
  have h₂ := mul_le_mul (sub_le_sub_right hd 2.91) h₁ (Real.exp_pos _).le
    (by linarith only [hD,hd] : 0 ≤ T p-μ T a p-2.91)
  rw [traceCap,show g^2/2-1.65*g= -(1.65*g-g^2/2) by ring,Real.exp_neg,←div_eq_mul_inv,
    lt_div_iff₀ (Real.exp_pos _),lt_div_iff₀ h₀]
  change (d-2.91)*oddsFloor d (priorRatio a p) 1.65 < 2.41 at ha
  unfold oddsFloor d at ha
  unfold d at h₂
  linarith only [ha,mul_le_mul_of_nonneg_left h₂ hb.le]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end

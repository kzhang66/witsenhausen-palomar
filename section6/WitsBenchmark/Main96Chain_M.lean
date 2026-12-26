/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main95Scope

@[expose] public section

/-! ### Main96Chain -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 7000000
set_option maxRecDepth 44000
set_option autoImplicit false
set_option Elab.async false
variable {S T f h : ℝ → ℝ} {a b c d q r x l : ℝ} {n : ℕ}

/-- Exact count, including both endpoints. The initial no-jump condition
    matters only in the empty chain. Each subsequent center is certified
    by the preceding step. -/
theorem chain_cuts96 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (w : Saving.Near.Chain T (R (classical.fit T)) n a d)
    (ha : ¬ Irremovable classical S a) :
    let J := CutSet classical S a d
    J.Finite ∧ J.ncard = n ∧
      ∀ z ∈ J, z ∈ Ioo a d ∧ ∀ V, V =ᵐ[classical.source] S → EssentialJump V z 4.2 := by
  induction w with
  | start a =>
    have h0 : CutSet classical S a a = ∅ := by
      ext z
      constructor
      · rintro ⟨⟨u,v⟩,hz⟩
        exact (ha ((le_antisymm v u) ▸ hz)).elim
      · exact fun h => h.elim
    simp [h0]
  | @add n a q b d u w ih =>
    have hab := u.next.2.2.1
    have hbd : b ≤ d := by
      have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
      linarith only [chain_gain w,hn]
    have har : a < a+q := by linarith only [u.advance.1]
    have hrb : a+q < b := by linarith only [u.incoming.length.1,(limits b).1]
    obtain ⟨one,jump⟩ := step_cuts95 ht he u
    have hb : ¬ Irremovable classical S b := by
      intro h
      have hz : b ∈ CutSet classical S a b := ⟨⟨hab.le,le_rfl⟩,h⟩
      rw [one,Set.mem_singleton_iff] at hz
      exact hrb.ne' hz
    obtain ⟨fin,card,all⟩ := ih hb
    have hnew : a+q ∉ CutSet classical S b d := fun hz => (not_le_of_gt hrb) hz.1.1
    have heq : CutSet classical S a d = insert (a+q) (CutSet classical S b d) := by
      rw [split_cuts95 S hab.le hbd,one]
      ext z
      simp [or_comm, or_left_comm, or_assoc]
    dsimp only
    rw [heq]
    refine ⟨fin.insert _,?_,?_⟩
    · rw [Set.ncard_insert_of_notMem hnew fin,card]
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact ⟨⟨har,hrb.trans_le hbd⟩,jump⟩
      obtain ⟨hz',hv⟩ := all z hz
      exact ⟨⟨hab.trans hz'.1,hz'.2⟩,hv⟩

/-- A chain containing zero or one step cannot get from the first
    exterior fixed point to a center strictly beyond 41. -/
theorem chain_min96 (w : Saving.Near.Chain T f n b d)
    (hb : b < 19.522) (hd : 41 < d) : 2 ≤ n := by
  have upper : ∀ {k : ℕ} {s t : ℝ}, Saving.Near.Chain T f k s t → t ≤ s + 11.85*k := by
    intro k s t H
    induction H with
    | start => simp
    | @add j x q c z hs _ ih =>
      rw [Nat.cast_succ]
      linarith only [hs.advance.2,hs.incoming.length.2,(limits c).2.1,ih]
  by_contra h
  have hn : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
  linarith only [upper w,hb,hd,hn]

def TailCount96 (S : ℝ → ℝ) : Prop :=
  ∃ x b d l r : ℝ, |x| ≤ 4 ∧ b ∈ Ioo (10.134:ℝ) 19.522 ∧ 41 < d ∧
    0 < l ∧ 5.15 < r-l ∧ r < b ∧ CutSet classical S x b = {l,r} ∧
    (CutSet classical S b d).Finite ∧ (CutSet classical S b d).ncard ∈ Icc 2 8 ∧
    (CutSet classical S x d).Finite ∧
    (CutSet classical S x d).ncard = (CutSet classical S b d).ncard + 2 ∧
    (∀ V, V =ᵐ[classical.source] S → EssentialJump V l 5.843 ∧ EssentialJump V r 5.075) ∧
    ∀ z ∈ CutSet classical S b d, z ∈ Ioo b d ∧
      ∀ V, V =ᵐ[classical.source] S → EssentialJump V z 4.2

theorem passage_count96 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (hp : Passage classical T) : TailCount96 S := by
  obtain ⟨x,a,b,l,r,hx,hj,e,_,hs,hen,hb,hi,⟨n,hn,d,w,hd⟩,_⟩ := hp
  have hhi : b < 19.522 := by linarith only [e.start.2,e.spacing.2]
  have hxb := (hj.pair.2.2.1.trans e.incoming.next.2.2.1).le
  have hbd : b ≤ d := by linarith only [hd,hhi]
  have hlr : 5.15 < r-l := by linarith only [hs.2.2,hen.1.1]
  have hrb : r < b := by linarith only [e.spacing.1,e.distance.2]
  have hl : l < r := by linarith only [hlr]
  obtain ⟨pair,jumps⟩ := two_cuts95 ht he hj e hs
  have hclear : ¬ Irremovable classical S b := by
    intro hv
    have hz : b ∈ CutSet classical S x b := ⟨⟨hxb,le_rfl⟩,hv⟩
    rw [pair,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    exact hz.elim (hl.trans hrb).ne' hrb.ne'
  obtain ⟨fin,card,g⟩ := chain_cuts96 ht he w hclear
  have hr : r ∉ CutSet classical S b d := fun hz => (not_le_of_gt hrb) hz.1.1
  have hn' : l ∉ insert r (CutSet classical S b d) := by
    intro hz
    exact (Set.mem_insert_iff.mp hz).elim hl.ne
      (fun hv => (not_le_of_gt (hl.trans hrb)) hv.1.1)
  have heq : CutSet classical S x d = insert l (insert r (CutSet classical S b d)) := by
    rw [split_cuts95 S hxb hbd,pair]
    ext z
    simp [or_comm, or_left_comm, or_assoc]
  refine ⟨x,b,d,l,r,hx,⟨hb.1,hhi⟩,hd,by linarith only [hj.right.2,e.start.1],
    hlr,hrb,pair,fin,?_,?_,?_,?_,g⟩
  · rw [card]
    exact ⟨chain_min96 w hhi hd,hn⟩
  · rw [heq]
    exact (fin.insert _).insert _
  · rw [heq,Set.ncard_insert_of_notMem hn' (fin.insert _),Set.ncard_insert_of_notMem hr fin]
  · exact fun V hv => ⟨(jumps V hv).1,transfer_jump ht (hv.trans he) (by norm_num) hen.2.2.1⟩

theorem both_counts96 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum)
    (hp : ∀ V ∈ classical.canonical, Passage classical V) :
    TailCount96 S ∧ TailCount96 (Remote.flipLaw S) := by
  obtain ⟨T,ht,he,_,_,_,_,U,hu,_,he',_,_⟩ :=
    (every_optimal_central ha ho (by norm_num [classical]) (by norm_num [classical])).1
  exact ⟨passage_count96 ht he (hp _ ht),passage_count96 hu he' (hp _ hu)⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

/-! ### Main105Central -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Gain
open Geo.OuterTrial.FineGate Saving.Near
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep
set_option maxHeartbeats 8500000
set_option maxRecDepth 48000
set_option autoImplicit false
set_option Elab.async false
variable {T : ℝ → ℝ} {a b x y z : ℝ}

/-- The open-arc conditional expectation agrees with the half-open
    normalization used by the propagation state. No endpoint convention
    on the signal is needed. -/
theorem same_mean105 (T : ℝ → ℝ) (x y : ℝ) :
    arcMean classical T x y = μ T x y := by
  letI : NullSingletonClass classical.source := ⟨fun z =>
    gaussianReal_absolutelyContinuous 0 classical.Vpos (measure_singleton z)⟩
  change arcMean classical T x y = Outer.intervalMean classical T x y
  rw [arcMean,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
    smul_eq_mul,Outer.intervalMean,integral_Ioc_eq_integral_Ioo,
    ← measureReal_congr Ioo_ae_eq_Ioc,measureReal_def,div_eq_inv_mul]

/-- The actual neighbors in the propagation problem are forced by the two
    open arcs. This also identifies both conditional means. -/
theorem identify105 (ht : T ∈ classical.canonical)
    (hx : x ∈ jumps T) (hz : z ∈ jumps T)
    (hl : MatrixProof.Next T x y) (hr : MatrixProof.Next T y z)
    {l r : ℝ} (w : AtSwitch classical T T l a y b r) :
    x = l ∧ z = r ∧ MeanBox y (μ T x y) (μ T y z) := by
  have jump (t : ℝ) : Irremovable classical T t ↔ t ∈ jumps T :=
    irremovable_iff ht Filter.EventuallyEq.rfl
  obtain ⟨hle,hre⟩ := unique_neighbors (intrinsic_neighbors w) hl.1 hr.1
    ((jump _).mpr hx) ((jump _).mpr hz)
    (fun t h i => hl.2 t h ((jump _).mp i)) (fun t h i => hr.2 t h ((jump _).mp i))
  refine ⟨hle,hre,?_⟩
  rw [hle,hre,←same_mean105,←same_mean105]
  exact w.means

/-- Four real coordinates already follow from global optimality on [0,6.15].
    The widths use the bounds available before the first exterior price test. -/
theorem inner_stats105 :
    Actual (fun u => u.c ≤ 6.15 →
      u.g ∈ Ioo (5.932:ℝ) 7.565 ∧ |u.e| < 0.520 ∧
      u.dl ∈ Ioo (2.617:ℝ) 4.150 ∧ u.dr ∈ Ioo (2.617:ℝ) 4.150 ∧
      u.L ∈ Ioo (5:ℝ) 8 ∧ u.R ∈ Ioo (4.85:ℝ) 8.15) := by
  intro T ht x y z hy hx hj hz hl hr h
  obtain ⟨l,a,b,r,w⟩ := right_cover ht (by norm_num [classical]) Filter.EventuallyEq.rfl
    (canonical_main T ht) y ⟨hy.1,h⟩ ((irremovable_iff ht Filter.EventuallyEq.rfl).mpr hj)
  obtain ⟨h₁,h₂,m⟩ := identify105 ht hx hz hl hr w
  have off : |y-(μ T y z+μ T x y)/2| < 0.520 := by rw [add_comm];exact m.offset
  refine ⟨m.gap,off,m.left,m.right,?_,?_⟩
  · change y-x ∈ Ioo (5:ℝ) 8
    rw [h₁];exact w.leftWidth
  change z-y ∈ Ioo (4.85:ℝ) 8.15
  rw [h₂];exact w.rightWidth

/-- A lower bound on the first exterior exit is enough to cover the longer
    central interval. No conditions on later exterior steps are used. -/
theorem cover645_105 (ht : T ∈ classical.canonical)
    (exit : ∀ {i j r}, Anchor95 T (R (classical.fit T)) i j r → 2.45 < r-i)
    (h : y ∈ Icc (0:ℝ) 6.45) (hcut : Irremovable classical T y) :
    ∃ l a b r, AtSwitch classical T T l a y b r ∧ 5.15 < y-l ∧ 5.15 < r-y := by
  have hk : classical.k = 0.2 := by norm_num [classical]
  have he : T =ᵐ[classical.source] T := Filter.EventuallyEq.rfl
  have hc := canonical_main T ht
  have hm := middle_of_packet ht hk he hc
  obtain ⟨a,b,c,_,p,z,ha,hj,hb,_,hreg,hs⟩ := hc.2.2
  have length := exit (anchor95_of_junction ha hj hb)
  obtain ⟨d,x,hx,hL⟩ := branch_before hm hj ha
  have hR := arc_of_junction ht hk he hj hreg
    (show b < z by linarith only [hb.distance.1]) hb.outgoing
    (fun t H => (hb.unique t ⟨H.1,H.2.trans (by linarith only [hb.spacing.1,hb.distance.2])⟩).mp)
  have hi := cut_from_junction ht hk he hx
  have hj' := cut_from_junction ht hk he hj
  have hz : Irremovable classical T z :=
    fun V hv => (transfer_jump ht (hv.trans he) (by norm_num) hb.jump).1
  rcases lt_trichotomy y p with hty|e|hyt
  · have htx : y ≤ x := le_of_not_gt fun hxt => (hL.interior y ⟨hxt,hty⟩).2.1 hcut
    have hd : |d| ≤ 4 := abs_le.mpr
      ⟨by linarith only [h.1,htx,hx.left.2],by linarith only [(abs_le.mp ha).2,hx.close.2.2.1]⟩
    have eq := switch_unique ht hk he hx
      ⟨by linarith only [h.1,hx.close.2.2.1,(abs_le.mp ha).2],htx.trans hx.cut.2⟩ hcut
    subst y
    obtain ⟨_,w,hw,hA⟩ := branch_before hm hx hd
    have sep := hc.2.1 d a x hx hd ha
    exact ⟨w,d,a,p,at_switch ht hk he hx hA hL (cut_from_junction ht hk he hw) hj'
      hw.right ⟨by linarith only [hj.left.1],by linarith only [hj.left.2]⟩ sep,
      by linarith only [hw.right.1,sep.2.1],by linarith only [sep.2.2,hj.left.1]⟩
  · subst y
    exact ⟨x,a,b,z,at_switch ht hk he hj hL hR hi hz hx.right hb.distance hs,
      by linarith only [hx.right.1,hs.2.1],by linarith only [hs.2.2,length]⟩
  exact ((hR.interior y ⟨hyt,by linarith only [h.2,hb.start.1,length]⟩).2.1 hcut).elim

theorem central_stats105
    (exit : ∀ T ∈ classical.canonical, ∀ {i j r}, Anchor95 T (R (classical.fit T)) i j r → 2.45 < r-i) :
    Actual (fun u => u.c ≤ 6.45 → central.holds u) := by
  intro T ht x y z hy hx hj hz hl hr h
  obtain ⟨l,a,b,r,w,dl,dr⟩ := cover645_105 ht (exit T ht) ⟨hy.1,h⟩
    ((irremovable_iff ht Filter.EventuallyEq.rfl).mpr hj)
  obtain ⟨h₁,h₂,m⟩ := identify105 ht hx hz hl hr w
  have off := abs_lt.mp m.offset
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change μ T y z - μ T x y ∈ Icc (5.843:ℝ) 7.572
    exact ⟨by linarith only [m.gap.1],by linarith only [m.gap.2]⟩
  · change y-(μ T y z + μ T x y)/2 ∈ Icc (-0.535:ℝ) 0.535
    exact ⟨by linarith only [off.1],by linarith only [off.2]⟩
  · change y-μ T x y ∈ Icc (2.52:ℝ) 4.325
    exact ⟨by linarith only [m.left.1],by linarith only [m.left.2]⟩
  · change μ T y z-y ∈ Icc (2.52:ℝ) 4.325
    exact ⟨by linarith only [m.right.1],by linarith only [m.right.2]⟩
  · change y-x ∈ Icc (5.15:ℝ) 8.30
    rw [h₁]
    exact ⟨dl.le,by linarith only [w.leftWidth.2]⟩
  change z-y ∈ Icc (5.15:ℝ) 8.30
  rw [h₂]
  exact ⟨dr.le,by linarith only [w.rightWidth.2]⟩

end Wits.Gaussian.V14.Staircase.Central77
end
end

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP45AllKnots
public import WitsBenchmark.V14InlineTransferZDecimal
public import WitsBenchmark.V14NewActionsFull
public import WitsBenchmark.V14NewActionsGrid
public import WitsBenchmark.V14ParamRows61_T
public import WitsBenchmark.V14PhaseHessianUnpadded

@[expose] public section

-- V14CP45AtEntry 567f6552f864f295a4866b8b70fe8ce52651bdaaf51945f4d5445751df5d0204
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference V13.FixedPath Remote Reach Reach.Joint
open MatrixProof Outer.Debit Allocation SplitTotals RayProof.Midpoint.Compact
set_option maxRecDepth 28000
set_option maxHeartbeats 7800000
set_option Elab.async false

theorem listed_at_entry {T : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
    (ht : T ∈ classical.canonical) (d : LocalData T θ c u) :
    (radius T θ (moves θ c) ≤ 4.276e-11 → TwoPass.comparisons T row1) ∧
    (radius T θ (moves θ c) ≤ 3.263e-12 → TwoPass.comparisons T row2) := by
  have he := Joint.enter d ht
  constructor
  · intro hr
    exact actual_first_row ht
      (WithPhaseRows.MomentProof.two_sides (i:=false) ht d.start.layout he
        WithPhaseRows.moments_verified hr)
  intro hr
  exact actual_second_row ht
    (WithPhaseRows.MomentProof.two_sides (i:=true) ht d.start.layout he
      WithPhaseRows.moments_verified hr)

end Wits.Gaussian.V14.Inward.Jumps

end
end

-- V14NewFeesNodes ffd3c9545ff27654e054520ce9ab7a63b5c8a367392b00a169f798340bf10d37
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.NodeBudget
open Parameters Reference Remote Joint V13.FixedPath V11 V13.Flow Phase Phase.Ellipse
set_option maxRecDepth 18000
set_option maxHeartbeats 6800000
set_option Elab.async false

variable {θ x a z : ℝ} {v w c : Fin 14 → ℝ} {u : Bool → ℝ} {T : ℝ → ℝ}

/-- The central cuts have a much smaller charge allowance. Units are 10⁻⁸. -/
def travel (j : Fin 14) : ℕ := if j = 1 ∨ j = 12 then 189000 else 815

def liftCap (i : Fin 13) : ℕ := if i = 0 ∨ i = 12 then 74751 else 851

def reachCap (i : Fin 13) : ℝ := if i.val < 2 ∨ 10 < i.val then 0.00189 else 8.15e-6

def sourceCap (i : Fin 13) := reachCap i + 5.7e-8

def signalCap (i : Fin 13) := 0.065 * reachCap i + (liftCap i:ℝ)/10^8 + 5.8e-8

/-- Signed displacements are not rounded. Only their absolute bounds use integers. -/
def Admissible (v : Fin 14 → ℝ) : Prop :=
  ∀ j, |v j| ≤ (travel j:ℝ)/10^8

theorem input_of_earlier (a : Earlier T θ c u) (ht : T ∈ classical.canonical) :
    Box θ (moves θ c) ∧ Admissible (moves θ c) := by
  obtain ⟨h₀,h₇,h₁⟩ := immobile a.layout
  have h := earlier_price a ht
  have b := box_of_budget h h₀ h₇ h₁
  refine ⟨b,?_⟩
  intro j
  by_cases hj : j = 1 ∨ j = 12
  · simpa only [travel,if_pos hj, Nat.cast_ofNat] using
      (b.shift j).trans (by norm_num : (0.00189:ℝ) ≤ 189000/10^8)
  rw [travel,if_neg hj]
  by_cases h0 : j = 0
  · rw [h0,h₀]; norm_num
  by_cases h1 : j = 13
  · rw [h1,h₁]; norm_num
  exact ((cut_bounds h h0 h1).2 hj).trans (by norm_num)

theorem Admissible.along_bound (h : Admissible v) (hx : x ∈ Icc (0:ℝ) 1) :
    Admissible (along v x) := by
  intro j
  rw [along,abs_mul,abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (h j)

theorem Admissible.ends (h : Admissible v) (i : Fin 13) :
    |v i.succ| ≤ reachCap i ∧ |v i.castSucc| ≤ reachCap i := by
  have hh : ∀ i : Fin 13, ¬ (i.val < 2 ∨ 10 < i.val) →
      travel i.succ = 815 ∧ travel i.castSucc = 815 := by decide +kernel
  unfold reachCap
  split
  · have he (j : Fin 14) : |v j| ≤ 0.00189 := by
      refine (h j).trans ?_
      unfold travel
      split <;> norm_num
    exact ⟨he _,he _⟩
  next hc =>
    obtain ⟨hl,hr⟩ := hh i hc
    exact ⟨(h _).trans (by rw [hl]; norm_num),(h _).trans (by rw [hr]; norm_num)⟩

/-- The two end columns receive the coarser cap only where a free index
is 1 or 12. The integer comparison covers all 143 coefficients. -/
theorem lift_check : ∀ i : Fin 13,
    (∑ k : Fin 11, qInt i k * travel (freeIndex k)) ≤ liftCap i * liftScale := by
  decide +kernel

theorem Admissible.lift (h : Admissible v) (i : Fin 13) :
    |lifted v i| ≤ (liftCap i:ℝ)/10^8 := by
  have hp := lift_scale_pos
  have hu : (∑ k : Fin 11, (qInt i k:ℝ) * (travel (freeIndex k):ℝ)) ≤
      (liftCap i:ℝ)*liftScale := by exact_mod_cast lift_check i
  change |∑ k, qLift i k * v (freeIndex k)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k : Fin 11, (qInt i k:ℝ) * (travel (freeIndex k):ℝ) / (liftScale * 10^8) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul,q_abs,←div_mul_div_comm]
      exact mul_le_mul_of_nonneg_left (h _) (by positivity)
    _ ≤ _ := by
      rw [←Finset.sum_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hu]

theorem numeric_caps (i : Fin 13) :
    reachCap i ≤ 0.00189 ∧ sourceCap i ≤ 0.001890057 ∧ signalCap i ≤ 0.000870418 ∧
    ((2 ≤ i.val ∧ i.val ≤ 10) → sourceCap i ≤ 0.000008207 ∧ signalCap i ≤ 0.00000909775) := by
  simp only [sourceCap,signalCap,reachCap,liftCap]
  split <;> split <;> norm_num <;> omega

end Wits.Gaussian.V14.Inward.Reach.NodeBudget

end
end

-- V14NewFeesNodesMixed 2341a1162494d091f7a819339e9728f1f07e32f36fcb2c1551d90dd1649e2a1c
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.NodeBudget
open Parameters Reference Remote Joint V13.FixedPath V11 V13.Flow Phase Phase.Ellipse
set_option maxRecDepth 18000
set_option maxHeartbeats 6800000
set_option Elab.async false

variable {θ x a z : ℝ} {v w c : Fin 14 → ℝ} {u : Bool → ℝ} {T : ℝ → ℝ}

/-- Each test location is controlled by its own two incident switches.
The receiver and the evaluation points can be at different times. -/
theorem localized (hθ : |θ-pinned| ≤ 3.45e-8)
    (hv : Admissible v) (hw : Admissible w) (i : Fin 13)
    (hz : z = -1 ∨ z = 1 ∨ ∃ j, z = ruleNode j) :
    |pointW (displaced θ v) i z-rounded64 (sourceX i z)| < sourceCap i ∧
    |raised θ w i (pointW (displaced θ v) i z)-rounded64 (sourceU i z)| < signalCap i := by
  have ht : |θ-pinned| ≤ 0.000000035 := hθ.trans (by norm_num)
  have hh : |z| ≤ 1 ∧ ∃ m, fields64 (sourceX i z) (sourceU i z) m = true := by
    rcases hz with h|h|⟨j,rfl⟩
    · exact ⟨by norm_num [h],0,endpoint_bits i (.inl h)⟩
    · exact ⟨by norm_num [h],0,endpoint_bits i (.inr h)⟩
    exact ⟨(nodes_checked j).2.le,_,interior_bits i j⟩
  obtain ⟨h,_,he⟩ := hh
  simp only [fields64,Bool.and_eq_true] at he
  have hx := decoded_position he.1.1
  have hu := decoded_position he.1.2
  obtain ⟨hr,hl⟩ := hv.ends i
  let A := pointW (phaseCut θ) i z
  let B := pointW (displaced θ v) i z
  have hd : |B-A| ≤ reachCap i := by
    unfold B A
    rw [point_combo,point_combo,displaced,displaced]
    convert combo_abs h hr hl using 2
    ring
  constructor
  · have hp (k) : |phaseCut θ k-cutRef k| ≤ 1.34*0.000000035 := by
      simpa only [switch_zero] using phase_switch_motion ht k
    have ha : |A-pointW cutRef i z| ≤ 1.34*0.000000035 := by
      unfold A
      rw [point_combo,point_combo,add_sub_add_comm,←sub_mul,←sub_mul]
      exact combo_abs h (hp i.succ) (hp i.castSucc)
    refine (abs_sub_le _ A _).trans_lt ?_
    have hk := (abs_sub_le A (pointW cutRef i z) _).trans (add_le_add ha hx)
    unfold sourceX sourceCap
    unfold B at hd
    linarith only [hd,hk]
  have hs := (phase_changes (disk_real (ht.trans (by norm_num))) h i).2.2
  rw [profile_extension,profile_extension,←Complex.ofReal_sub,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hs
  let J := Icc (phaseCut θ i.castSucc-0.002) (phaseCut θ i.succ+0.002)
  have ha : A ∈ phaseCell θ i := phase_point ht i h
  have ha' : A ∈ J := ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have hc := (numeric_caps i).1
  have hb : B ∈ J :=
    ⟨by linarith only [ha.1,(abs_le.mp hd).1,hc],by linarith only [ha.2,(abs_le.mp hd).2,hc]⟩
  let W := fun k : Fin 14 => if k = i.castSucc then (-0.002:ℝ) else 0.002
  have hW (k) : |W k| ≤ 0.002 := by
    unfold W
    split <;> exact abs_le.mpr ⟨by norm_num,by norm_num⟩
  have hm (x) (hx : x ∈ J) : ‖deriv (realSignal θ i) x‖ ≤ 0.065 := by
    rw [Real.norm_eq_abs]
    refine (extension_slope ht hW ?_).le
    have hi : i.succ ≠ i.castSucc := by simp [Fin.ext_iff]
    simpa only [J,displaced,W,if_neg hi,if_true,sub_eq_add_neg] using hx
  have hg : |realSignal θ i B-realSignal θ i A| ≤ 0.065*|B-A| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (physical_slope θ i x).differentiableAt) hm (convex_Icc _ _) ha' hb
  have hk : |raised θ w i B - cellSeries θ i z| ≤
      0.065*reachCap i+(liftCap i:ℝ)/10^8 := by
    rw [←from_cell ht i z,raised,add_sub_right_comm]
    exact (abs_add_le _ _).trans
      (add_le_add (hg.trans (mul_le_mul_of_nonneg_left hd (by norm_num))) (hw.lift i))
  refine (abs_sub_le _ (cellSeries θ i z) _).trans_lt ?_
  have h₁ := (abs_sub_le (cellSeries θ i z) (cellSeries pinned i z) _).trans (add_le_add hs hu)
  unfold sourceU signalCap
  unfold B at hk
  linarith only [hk,h₁,hθ]

/-- These are the actual decoded locations, weights, and cut densities for
the two source rules in the inner matrix argument. -/
structure Inputs (θ : ℝ) (v w : Fin 14 → ℝ) : Prop where
  point : ∀ i z, z = -1 ∨ z = 1 ∨ (∃ j, z = ruleNode j) →
    |pointW (displaced θ v) i z-rounded64 (sourceX i z)| < sourceCap i ∧
    |raised θ w i (pointW (displaced θ v) i z)-rounded64 (sourceU i z)| < signalCap i
  mass : ∀ i j, 0.9953*rounded64 (weight430 pinned i j) < moveM θ v (i,j) ∧
    moveM θ v (i,j) < 1.0047*rounded64 (weight430 pinned i j)
  cut : ∀ k, 3/10^16 < lam k^2 ∧
    |lam k^2-sourcePdf (cutRef (freeIndex k))| < sourcePdf (cutRef (freeIndex k))/10^13 ∧
    0.9958*lam k^2 ≤ sourcePdf (displaced θ v (freeIndex k)) ∧
    sourcePdf (displaced θ v (freeIndex k)) ≤ 1.0042*lam k^2

theorem path_inputs (b : Box θ v) (h : Admissible v)
    (hx : x ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    Inputs θ (along v x) (along v a) := by
  have hv := along_small b.smallV hx
  refine ⟨fun i _ hz => localized b.phase (h.along_bound hx) (h.along_bound ha) i hz,
    moved_mass_bits b.small hv,?_⟩
  intro k
  have h₀ := moved_cut_box b.small hv k
  exact ⟨h₀.1,h₀.2.2⟩

theorem earlier_inputs (e : Earlier T θ c u) (ht : T ∈ classical.canonical)
    (hx : x ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) x) :
    Inputs θ (along (moves θ c) x) (along (moves θ c) a) ∧
    Inputs θ (along (moves θ c) a) (along (moves θ c) a) := by
  obtain ⟨b,h⟩ := input_of_earlier e ht
  have h₀ : a ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans hx.2⟩
  exact ⟨path_inputs b h hx h₀,path_inputs b h h₀ h₀⟩

end Wits.Gaussian.V14.Inward.Reach.NodeBudget

end
end

-- V14NewFeesNodesInterval 2752ac3bdc13f1921c60062b793dc0aac009a3190a00873dcb278f480e25bb17
section
open Set MeasureTheory
noncomputable section
namespace Wits.Gaussian.V14.Phase.Hessian.Tight
open V13.FixedPath V11 V13.Flow Ellipse Inward.Reach.NodeBudget
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000
set_option exponentiation.threshold 3000
set_option Elab.async false

/- Real interval operations and the centered residual identity follow
V14HessianChordBox, V14HessianChordDensity and V14HessianChordColumn.
The input boxes here depend on the cell and are obtained from the actual
weighted budget. No chord or slope table is used. -/
structure Box where
  lo : ℝ
  hi : ℝ

namespace Box
def Holds (b : Box) (x : ℝ) := b.lo ≤ x ∧ x ≤ b.hi
def Inside (a b : Box) := b.lo ≤ a.lo ∧ a.hi ≤ b.hi
def point (x : ℝ) : Box := ⟨x,x⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def minus (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def times (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def inv (a : Box) : Box := ⟨a.hi⁻¹,a.lo⁻¹⟩
def div (a b : Box) : Box := a.times b.inv
def e (a : Box) : Box := ⟨Real.exp a.lo,Real.exp a.hi⟩
def gaussian (a : Box) : Box :=
  (point unitFactor).times (((point 0).minus (a.times a)).div (point 2)).e
def sum {α : Type} (s : Finset α) (f : α → Box) : Box :=
  ⟨∑ x ∈ s, (f x).lo,∑ x ∈ s, (f x).hi⟩
variable {x y : ℝ} {a b : Box}
theorem Holds.enlarge (h : a.Holds x) (h' : a.Inside b) : b.Holds x :=
  ⟨h'.1.trans h.1,h.2.trans h'.2⟩
theorem exact_point (x : ℝ) : (point x).Holds x := ⟨le_rfl,le_rfl⟩
theorem Holds.add (ha : a.Holds x) (hb : b.Holds y) : (a.plus b).Holds (x+y) :=
  ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩
theorem Holds.sub (ha : a.Holds x) (hb : b.Holds y) : (a.minus b).Holds (x-y) :=
  ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

theorem span_mul {l u p q : ℝ} (h : l ≤ x ∧ x ≤ u)
    (hl : p ≤ l*y ∧ l*y ≤ q) (hu : p ≤ u*y ∧ u*y ≤ q) : p ≤ x*y ∧ x*y ≤ q := by
  rcases le_total 0 y with s|s
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right h.1 s),
      (mul_le_mul_of_nonneg_right h.2 s).trans hu.2⟩
  exact ⟨hu.1.trans (mul_le_mul_of_nonpos_right h.2 s),
    (mul_le_mul_of_nonpos_right h.1 s).trans hl.2⟩

theorem Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (a.times b).Holds (x*y) := by
  apply span_mul ha
  · rw [mul_comm a.lo y]
    apply span_mul hb
    · rw [mul_comm b.lo a.lo]
      exact ⟨min_le_of_left_le (min_le_left _ _), le_max_of_le_left (le_max_left _ _)⟩
    rw [mul_comm b.hi a.lo]
    exact ⟨min_le_of_left_le (min_le_right _ _), le_max_of_le_left (le_max_right _ _)⟩
  rw [mul_comm a.hi y]
  apply span_mul hb
  · rw [mul_comm b.lo a.hi]
    exact ⟨min_le_of_right_le (min_le_left _ _), le_max_of_le_right (le_max_left _ _)⟩
  rw [mul_comm b.hi a.hi]
  exact ⟨min_le_of_right_le (min_le_right _ _), le_max_of_le_right (le_max_right _ _)⟩

theorem Holds.div (ha : a.Holds x) (hb : b.Holds y) (hp : 0 < b.lo) : (a.div b).Holds (x/y) := by
  rw [div_eq_mul_inv]
  exact ha.mul (b:=b.inv) ⟨(one_div b.hi).symm.le.trans ((one_div_le_one_div_of_le (hp.trans_le hb.1) hb.2).trans_eq
    (one_div _)), (one_div y).symm.le.trans ((one_div_le_one_div_of_le hp hb.1).trans_eq (one_div _))⟩

theorem Holds.exp (ha : a.Holds x) : a.e.Holds (Real.exp x) :=
  ⟨Real.exp_le_exp.mpr ha.1,Real.exp_le_exp.mpr ha.2⟩

theorem Holds.gauss (ha : a.Holds x) : a.gaussian.Holds (V13.Flow.gauss x) := by
  rw [V13.Flow.gauss,pow_two,← neg_div,← zero_sub]
  exact (exact_point _).mul ((((exact_point _).sub (ha.mul ha)).div
    (exact_point _) (by norm_num [point])).exp)

theorem sum_mem {α : Type} {s : Finset α} {f : α → Box} {g : α → ℝ}
    (h : ∀ i ∈ s, (f i).Holds (g i)) : (sum s f).Holds (∑ i ∈ s, g i) :=
  ⟨Finset.sum_le_sum fun i hi => (h i hi).1,Finset.sum_le_sum fun i hi => (h i hi).2⟩


def around (x r : ℝ) : Box := ⟨x-r,x+r⟩
theorem mem {x y r : ℝ} (h : |x-y| < r) : (around y r).Holds x := by
  change y-r ≤ x ∧ x ≤ y+r
  constructor <;> linarith only [(abs_lt.mp h).1,(abs_lt.mp h).2]
end Box
open Box

def uBox (i : Fin 13) (z : ℝ) :=
  around (rounded64 (sourceU i z)) (signalCap i)
def xBox (i : Fin 13) (z : ℝ) :=
  around (rounded64 (sourceX i z)) (sourceCap i)

def sideCell (k : Fin 11) (s : Bool) : Fin 13 :=
  if s then (adjacent k).succ else (adjacent k).castSucc
def sideZ (s : Bool) : ℝ := if s then -1 else 1

abbrev Source := Fin 13 × Fin 48

def massBox (p : Source) : Box :=
  let m := rounded64 (weight430 pinned p.1 p.2)
  ⟨0.9953*m,1.0047*m⟩
def distBox (y : ℝ) (p : Source) : Box :=
  (point y).minus (uBox p.1 (ruleNode p.2))
def weightBox (y : ℝ) (p : Source) : Box :=
  (massBox p).times (distBox y p).gaussian
def densityBox (y : ℝ) := Box.sum Finset.univ (weightBox y)
def residualBox (y c : ℝ) : Box :=
  (point c).plus ((Box.sum Finset.univ fun p =>
    (weightBox y p).times ((distBox y p).minus (point c))).div (densityBox y))

theorem product_positive {a b : Box} (h : 0 < a.lo ∧ 0 < a.hi)
    (k : 0 < b.lo ∧ 0 < b.hi) : 0 < (a.times b).lo :=
  lt_min (lt_min (mul_pos h.1 k.1) (mul_pos h.1 k.2))
    (lt_min (mul_pos h.2 k.1) (mul_pos h.2 k.2))

theorem density_positive (y : ℝ) : 0 < (densityBox y).lo := by
  change 0 < ∑ p : Source, (weightBox y p).lo
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro p _
  have h := moved_mass_bits (θ:=pinned) (v:=fun _ => 0)
    (by norm_num) (fun _ => by norm_num) p.1 p.2
  have hm : 0 < rounded64 (weight430 pinned p.1 p.2) := by
    linarith only [h.1.trans h.2]
  have hu : 0 < unitFactor := by unfold unitFactor; positivity
  apply product_positive
  · unfold massBox
    dsimp only
    exact ⟨by positivity,by positivity⟩
  constructor
  · exact product_positive ⟨hu,hu⟩ ⟨Real.exp_pos _,Real.exp_pos _⟩
  exact lt_of_lt_of_le (mul_pos hu (Real.exp_pos _)) (le_max_of_le_left (le_max_left _ _))

variable {θ : ℝ} {w : Fin 14 → ℝ}
  (fit : Inputs θ w w)

include fit
theorem dist_mem (y : ℝ) (p : Source) : (distBox y p).Holds (y-moveU θ w p) :=
  (exact_point y).sub (Box.mem (fit.point p.1 _ (.inr (.inr ⟨p.2,rfl⟩))).2)
theorem weight_mem (y : ℝ) (p : Source) :
    (weightBox y p).Holds (rWeight (moveM θ w) (moveU θ w) y p) := by
  have h := fit.mass p.1 p.2
  have hm : (massBox p).Holds (moveM θ w p) := ⟨h.1.le,h.2.le⟩
  exact hm.mul (dist_mem fit y p).gauss
theorem density_mem (y : ℝ) :
    (densityBox y).Holds (rDensity (moveM θ w) (moveU θ w) y) :=
  sum_mem (fun p _ => weight_mem fit y p)

theorem residual_mem (y c : ℝ) : (residualBox y c).Holds (y-meshFitted θ w y) := by
  let W := rWeight (moveM θ w) (moveU θ w) y
  let M := rDensity (moveM θ w) (moveU θ w) y
  have hm : 0 < M := (density_positive y).trans_le (density_mem fit y).1
  have hw' : meshMoment θ w y = ∑ p, W p * moveU θ w p := by
    simp only [meshMoment,meshFiltered,Fintype.sum_prod_type,W,rWeight,id_eq,mul_assoc]
  have he : (∑ p, W p*(y-moveU θ w p-c)) = (y-c)*M-meshMoment θ w y := by
    rw [hw']
    change _ = (y-c)*(∑ p, W p) - _
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e : y-meshFitted θ w y = c + (∑ p, W p*(y-moveU θ w p-c))/M := by
    rw [he]
    change y-meshMoment θ w y/M = _
    field_simp
    ring
  rw [e]
  exact (exact_point c).add ((sum_mem (fun p _ =>
    (weight_mem fit y p).mul ((dist_mem fit y p).sub (exact_point c)))).div
      (density_mem fit y) (density_positive y))

def factorBox (y c : ℝ) (z : Box) :=
  (point 1).plus (((residualBox y c).minus z).times z)
def bulkBox (y c : ℝ) (i : Fin 13) : Box :=
  Box.sum Finset.univ fun j => (weightBox y (i,j)).times (factorBox y c (distBox y (i,j)))
def edgeZ (y : ℝ) (k : Fin 11) (s : Bool) :=
  (point y).minus (uBox (sideCell k s) (sideZ s))
def edgeBox (y c : ℝ) (k : Fin 11) (s : Bool) : Box :=
  let z := edgeZ y k s
  ((residualBox y c).minus z).times z.gaussian
def cutBox (k : Fin 11) : Box := ⟨0.9958*lam k^2,1.0042*lam k^2⟩
def observationBox (y c : ℝ) (i : Fin 13) (k : Fin 11) : Box :=
  let seam := (cutBox k).times ((edgeBox y c k false).minus (edgeBox y c k true))
  let bulk := Box.sum Finset.univ fun l => (bulkBox y c l).times (point (qLift l k-qLift i k))
  ((seam.plus bulk).div (densityBox y)).div (point (lam k))

def edgeU (θ : ℝ) (w : Fin 14 → ℝ) (k : Fin 11) (s : Bool) :=
  raised θ w (sideCell k s) (seamPoint θ w (adjacent k))

variable {u y : ℝ} {z : Box}

theorem delta_mem (c : ℝ) (hz : z.Holds (y-u)) :
    ((residualBox y c).minus z).Holds (u - meshFitted θ w y) := by
  rw [show u - meshFitted θ w y = (y-meshFitted θ w y)-(y-u) by ring]
  exact (residual_mem fit y c).sub hz
theorem factor_mem (c : ℝ) (hz : z.Holds (y-u)) :
    (factorBox y c z).Holds (drow y (meshFitted θ w y) u) :=
  (exact_point _).add ((delta_mem fit c hz).mul hz)

theorem bulk_mem (y c : ℝ) (i : Fin 13) :
    (bulkBox y c i).Holds (meshFiltered θ w i y (drow y (meshFitted θ w y))) := by
  apply Box.sum_mem
  intro j _
  rw [← mul_assoc]
  exact (weight_mem fit y (i,j)).mul (factor_mem fit c (dist_mem fit y (i,j)))

theorem edge_mem_both (k : Fin 11) (s : Bool) :
    (xBox (sideCell k s) (sideZ s)).Holds (seamPoint θ w (adjacent k)) ∧
    (uBox (sideCell k s) (sideZ s)).Holds (edgeU θ w k s) := by
  have hz : sideZ s = -1 ∨ sideZ s = 1 ∨ ∃ j, sideZ s = ruleNode j := by
    cases s <;> simp [sideZ]
  have he : pointW (displaced θ w) (sideCell k s) (sideZ s) = seamPoint θ w (adjacent k) := by
    cases s <;> norm_num [sideZ,sideCell,point_combo,seamPoint]
  have h := fit.point (sideCell k s) (sideZ s) hz
  rw [he] at h
  exact ⟨Box.mem h.1,Box.mem h.2⟩

theorem edgeZ_mem (y : ℝ) (k : Fin 11) (s : Bool) :
    (edgeZ y k s).Holds (y-edgeU θ w k s) := by
  exact (exact_point y).sub (edge_mem_both fit k s).2

theorem edge_mem (y c : ℝ) (k : Fin 11) (s : Bool) :
    (edgeBox y c k s).Holds (V13.Flow.E (meshFitted θ w y) y (edgeU θ w k s)) :=
  (delta_mem fit c (edgeZ_mem fit y k s)).mul (edgeZ_mem fit y k s).gauss

theorem observation_mem (y c : ℝ) (i : Fin 13) (k : Fin 11) :
    (observationBox y c i k).Holds (meshH θ w y i k) := by
  let p := rDensity (moveM θ w) (moveU θ w) y
  let x := displaced θ w (freeIndex k)
  let E := fun s => V13.Flow.E (meshFitted θ w y) y (edgeU θ w k s)
  let J := fun l => meshFiltered θ w l y (drow y (meshFitted θ w y))
  have hs : (cutBox k).Holds (sourcePdf x) := (fit.cut k).2.2
  have hse := hs.mul ((edge_mem fit y c k false).sub (edge_mem fit y c k true))
  have e₁ :
      (∑ l, (qLift l k-qLift i k)/lam k*meshBulk θ w y l) =
        (∑ l, J l*(qLift l k-qLift i k))/p/lam k := by
    rw [Finset.sum_div,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    change _ / lam k * (J l / p) = _
    ring
  have hx : x = seamPoint θ w (adjacent k) := by
    unfold x
    rw [← (free_cover k).2.2]
    rfl
  have e₂ (s : Bool) : meshEdge θ w y x (sideCell k s) = sourcePdf x * E s/p := by
    rw [hx]
    rfl
  have eq : meshH θ w y i k =
      (sourcePdf x * (E false-E true) + ∑ l, J l*(qLift l k-qLift i k))/p/lam k := by
    change (∑ l, (qLift l k-qLift i k)/lam k*meshBulk θ w y l) +
      (lam k)⁻¹*(meshEdge θ w y x (sideCell k false)-meshEdge θ w y x (sideCell k true)) = _
    rw [e₁,e₂,e₂]
    ring
  rw [eq]
  exact (hse.add (Box.sum_mem fun l _ => (bulk_mem fit y c l).mul (exact_point _))
    |>.div (density_mem fit y) (density_positive y)).div (exact_point _) (lam_pos k)


def monitor (f : ℤ → Box) := (Box.sum retained125 f).div (point 125)
omit fit in
theorem monitored {f : ℤ → Box} {g : ℝ → ℝ}
    (h : ∀ n, (f n).Holds (g (grid125 n))) :
    (monitor f).Holds (observe g) :=
  (Box.sum_mem (fun n _ => h n)).div (exact_point 125) (by norm_num [point])

def gradient (c : ℤ → ℝ) (i : Fin 13) (j : Fin 48) (k : Fin 11) :=
  (point (0.04*unitLift i k)).minus (monitor fun n =>
    let y := grid125 n
    let z := distBox y (i,j)
    ((factorBox y (c n) z).times z.gaussian).times (observationBox y (c n) i k))

theorem gradient_mem {v : Fin 14 → ℝ} (eval : Inputs θ v w)
    (c : ℤ → ℝ) (i : Fin 13) (j : Fin 48) (k : Fin 11) :
    (gradient c i j k).Holds (rawNodes θ v w i j k) := by
  apply (exact_point _).sub
  apply monitored
  intro n
  have hx : (distBox (grid125 n) (i,j)).Holds
      (grid125 n-raised θ w i (moveX θ v i j)) :=
    (exact_point _).sub (Box.mem (eval.point i _ (.inr (.inr ⟨j,rfl⟩))).2)
  exact ((factor_mem fit (c n) hx).mul hx.gauss).mul (observation_mem fit _ (c n) i k)

def slopeBox (c : ℤ → ℝ) (k : Fin 11) (s : Bool) :=
  monitor fun n =>
    let y := grid125 n
    let z := edgeZ y k s
    let e := (residualBox y (c n)).minus z
    (edgeBox y (c n) k s).times ((point 1).plus ((e.times z).div (point 2)))

def seamBox (c : ℤ → ℝ) (k : Fin 11) (s : Bool) (l : Fin 11) :=
  monitor fun n =>
    let y := grid125 n
    (edgeBox y (c n) k s).times (observationBox y (c n) (sideCell k s) l)

theorem slope_mem (c : ℤ → ℝ) (k : Fin 11) (s : Bool) :
    (slopeBox c k s).Holds (observe
      (rowPart true (meshFitted θ w) (edgeU θ w k s))) := by
  apply monitored
  intro n
  have hz := edgeZ_mem fit (grid125 n) k s
  have he := delta_mem fit (c n) hz
  rw [rowPart,if_pos rfl,forceFactor,mul_right_comm]
  exact (edge_mem fit _ (c n) k s).mul ((exact_point _).add
    ((he.mul hz).div (exact_point _) (by norm_num [point])))

theorem seam_mem (c : ℤ → ℝ) (k : Fin 11) (s : Bool) (l : Fin 11) :
    (seamBox c k s l).Holds (observe
      (meshTest θ w (edgeU θ w k s) (sideCell k s) l false)) := by
  apply monitored
  intro n
  exact (edge_mem fit _ (c n) k s).mul (observation_mem fit _ (c n) _ l)


def shiftBox (k : Fin 11) (s : Bool) :=
  (point 0.04).times ((uBox (sideCell k s) (sideZ s)).minus (xBox (sideCell k s) (sideZ s)))
def bBox (c : ℤ → ℝ) (k : Fin 11) (s : Bool) (l : Fin 11) :=
  ((shiftBox k s).times (point (unitLift (sideCell k s) l))).minus (seamBox c k s l)
def dBox (c : ℤ → ℝ) (k : Fin 11) (s : Bool) :=
  ((shiftBox k s).plus (slopeBox c k s)).times ⟨-0.065,0.065⟩
def deltaBox (c : ℤ → ℝ) (k : Fin 11) :=
  let u := fun s => uBox (sideCell k s) (sideZ s)
  ((point 0.04).times ((u true).minus (u false))).plus ((dBox c k false).minus (dBox c k true))
def cutColumn (c : ℤ → ℝ) (k l : Fin 11) :=
  ((bBox c k false l).minus (bBox c k true l)).plus
    (if l=k then (deltaBox c k).div (point (lam k)) else point 0)

theorem shift_mem (k : Fin 11) (s : Bool) :
    (shiftBox k s).Holds (0.04*(edgeU θ w k s-seamPoint θ w (adjacent k))) :=
  (exact_point _).mul ((edge_mem_both fit k s).2.sub (edge_mem_both fit k s).1)

theorem b_mem (c : ℤ → ℝ) (k : Fin 11) (s : Bool) (l : Fin 11) :
    (bBox c k s l).Holds
      (rawB θ w (sideCell k s) l (seamPoint θ w (adjacent k)) (edgeU θ w k s)) :=
  ((shift_mem fit k s).mul (exact_point _)).sub (seam_mem fit c k s l)

variable (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ i, |w i| ≤ 0.002)
include ht hw

theorem d_mem (c : ℤ → ℝ) (k : Fin 11) (s : Bool) :
    (dBox c k s).Holds
      (rawSlope θ w (seamPoint θ w (adjacent k)) (edgeU θ w k s) *
        deriv (realSignal θ (sideCell k s)) (seamPoint θ w (adjacent k))) := by
  have he : edgeOf θ w (sideCell k s) (seamPoint θ w (adjacent k)) := by
    cases s
    · exact Or.inr rfl
    exact Or.inl rfl
  exact ((shift_mem fit k s).add (slope_mem fit c k s)).mul
    (abs_le.mp (extension_slope ht hw (edge_node ht hw he).1).le)

theorem delta_column_mem (c : ℤ → ℝ) (k : Fin 11) :
    (deltaBox c k).Holds (rawSeamDelta θ w (adjacent k)) :=
  ((exact_point _).mul ((edge_mem_both fit k true).2.sub (edge_mem_both fit k false).2)).add
    ((d_mem fit ht hw c k false).sub (d_mem fit ht hw c k true))

theorem cut_mem (c : ℤ → ℝ) (k l : Fin 11) :
    (cutColumn c k l).Holds (rawSeamColumn θ w k l) := by
  rw [cutColumn,rawSeamColumn]
  apply ((b_mem fit c k false l).sub (b_mem fit c k true l)).add
  split
  · exact (delta_column_mem fit ht hw c k).div (exact_point _) (lam_pos k)
  exact exact_point _

end Wits.Gaussian.V14.Phase.Hessian.Tight

end
end

-- V14NewActionsEvery 7c7df5b7de28d4605a472ab4301c04e13bc48126995d16a702997b88abdc8d6d
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {S T U h : ℝ → ℝ} {θ a b : ℝ} {z : Fin 14 → ℝ}

theorem entry_result (ht : T ∈ classical.canonical) (h : Entry T θ z a b)
    (hθ : |θ-Arc.pinned| < 9.685e-10) (hr : radius T θ z ≤ 2.344e-12) :
    Results T (Arc.offset θ z) ∧ conclusion T := by
  have g := box_of_budget h.price h.zero h.pin h.last
  obtain ⟨hd,hc,ha⟩ := Arc.actions_of_geometry ht
    (Arc.label_correct hθ.le z) (Arc.index_meas _ _ _) hθ hr
  rw [g.interior_eq] at hd hc
  refine ⟨?_,ha⟩
  intro s
  have hh (i : Fin 6) := entry_height ht h hd hc s i
  refine ⟨location_order hd s,Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
  · intro i
    linarith only [(abs_lt.mp (hh i.castSucc)).2,(abs_lt.mp (hh i.succ)).1,adjacent_gap i]
  intro i
  obtain ⟨h₁,h₂⟩ := abs_le.mp (location_close hd s i)
  obtain ⟨h₃,h₄,hw⟩ := cut_range i
  have hp : 0 < location (Arc.offset θ z) s i := by linarith only [h₁,h₃,hw]
  have hg : 0 < gain T (Arc.offset θ z) s i :=
    by linarith only [(abs_lt.mp (hh i)).1,(numerical_margin i).2]
  exact ⟨hp,by linarith only [h₂,h₄,hw],(mirror_abs _ _).trans (abs_of_pos hp),
    sub_pos.mp hg,location_table hd s i,hh i⟩

/-- The index swap and the change of sign both matter. Reflecting an optimal
    representative interchanges the left-hand and right-hand limits. -/
def reversed (d : Fin 12 → ℝ) (k : Fin 12) := -d (key (!side k) (level k))

theorem location_rev (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) :
    location (reversed d) s i = location d (!s) i := by
  cases s <;> simp [location,reversed,side_key,level_key,mirror]

theorem signed_rev (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) :
    signedCut (reversed d) s i = -signedCut d (!s) i := by
  rw [signedCut,signedCut,location_rev]
  cases s <;> simp [mirror]

theorem results_rev (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (hr : Results T d) : Results U (reversed d) := by
  intro s
  have hp : location (reversed d) s = location d (!s) := funext (location_rev d s)
  have hg : gain U (reversed d) s = gain T d (!s) := by
    funext i
    rw [gain,gain,signed_rev,reflected_value ht hu he,reflected_left ht hu he,neg_neg]
    ring
  obtain ⟨ha,hb,hc⟩ := hr (!s)
  rw [hp,hg]
  refine ⟨ha,hb,?_⟩
  intro i
  rw [signed_rev,abs_neg,jump_reflect ht hu he,neg_neg]
  exact hc i

theorem canonical_identical (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : T =ᵐ[classical.source] U) : T = U := by
  funext x
  apply tendsto_nhds_unique_of_frequently_eq (ht.2.2 x) (hu.2.2 x)
  intro hbad
  obtain ⟨z,hz,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hbad
  have hm : classical.source (Ioo x z) = 0 := measure_mono_null hs (ae_iff.mp he)
  have hv := gaussianReal_absolutelyContinuous' 0 classical.Vpos hm
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv
  exact not_le_of_gt (sub_pos.mpr (show x < z from hz)) hv

end Wits.Gaussian.V14.Inward.Jumps

end
end

-- V14NewActionsFirst d263e3891e3a22bd8899b77755c8c09950fbe89c0ec262afff4dc5a5c634dac8
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T U : ℝ → ℝ} {θ x a b : ℝ} {z : Fin 14 → ℝ}

/-- A point between the two sixth switches can jump only at one of the
    twelve specified cut coordinates. The proof does not start with a count. -/
theorem no_hidden (ht : T ∈ classical.canonical) (hh : Slopes T θ z)
    (hx : x ∈ Icc (V13.FixedPath.displaced θ z 1) (V13.FixedPath.displaced θ z 12))
    (hj : x ∈ Gain.jumps T) :
    ∃ j : Fin 14, j ≠ 0 ∧ j ≠ 13 ∧ x = V13.FixedPath.displaced θ z j := by
  by_contra! hn
  have hs (n : ℕ) (h : n < 12) : V13.FixedPath.displaced θ z ⟨n+1,by omega⟩ < x := by
    induction n with
    | zero => exact lt_of_le_of_ne hx.1 (hn 1 (by decide) (by decide)).symm
    | succ n ih =>
      let i : Fin 13 := ⟨n+1,by omega⟩
      have hi : Reach.Inner i := by
        constructor
        · intro e
          have he := congrArg Fin.val e
          change n+1=0 at he
          omega
        · intro e
          have he := congrArg Fin.val e
          change n+1=12 at he
          omega
      have hl : lo θ z i < x := ih (by omega)
      have hu : x ≠ Reach.hi θ z i := by
        apply hn i.succ
        · intro e
          have he := congrArg Fin.val e
          change n+1+1=0 at he
          omega
        · intro e
          have he := congrArg Fin.val e
          change n+1+1=13 at he
          omega
      change Reach.hi θ z i < x
      apply lt_of_not_ge
      intro hx'
      have hk := (hh i hi x ⟨hl,lt_of_le_of_ne hx' hu⟩).1.continuousAt
      exact (show leftSignal T x < T x from hj).ne
        (Remote.contact_at_continuity ht (EventuallyEq.rfl : T =ᵐ[classical.source] T) hk).symm
  exact not_lt.mpr hx.2 (hs 11 (by decide))

def FirstSix (T : ℝ → ℝ) (d : Fin 12 → ℝ) : Prop :=
  Results T d ∧ 0 ∉ Gain.jumps T ∧
  ∀ s x, (mirror s x ∈ Gain.jumps T ∧ x ∈ Ioc (0:ℝ) (location d s 5)) ↔ x ∈ range (location d s)

theorem signed_exact (θ : ℝ) (z : Fin 14 → ℝ) (s : Bool) (i : Fin 6) :
    signedCut (Arc.offset θ z) s i = V13.FixedPath.displaced θ z (Arc.rank (key s i)) := by
  rw [signedCut,exact_location]
  cases s <;> simp [mirror]

theorem in_range (ht : T ∈ classical.canonical) (h : Slopes T θ z)
    (hx : x ∈ Icc (signedCut (Arc.offset θ z) false 5) (signedCut (Arc.offset θ z) true 5))
    (hj : x ∈ Gain.jumps T) : ∃ s i, x = signedCut (Arc.offset θ z) s i := by
  rw [signed_exact,signed_exact] at hx
  obtain ⟨j,hj₁,hj₂,he⟩ := no_hidden ht h hx hj
  obtain ⟨k,hk⟩ := Arc.inner_rank j hj₁ hj₂
  exact ⟨side k,level k,by rw [signed_exact,key_round,←hk,he]⟩

theorem first_six (ht : T ∈ classical.canonical) (h : Entry T θ z a b)
    (hθ : |θ-Arc.pinned| < 9.685e-10) (hr : radius T θ z ≤ 2.344e-12) :
    FirstSix T (Arc.offset θ z) := by
  let d := Arc.offset θ z
  have hh := (entry_result ht h hθ hr).1
  have hp (s : Bool) (i : Fin 6) : 0 < location d s i := ((hh s).2.2 i).1
  have h₁ : signedCut d false 5 < 0 := neg_neg_of_pos (hp false 5)
  have h₂ : 0 < signedCut d true 5 := hp true 5
  refine ⟨hh,?_,?_⟩
  · intro hbad
    obtain ⟨s,i,he⟩ := in_range ht h.smooth ⟨h₁.le,h₂.le⟩ hbad
    exact (hp s i).ne (by rw [← ((hh s).2.2 i).2.2.1,←he,abs_zero])
  intro s x
  constructor
  · rintro ⟨hj,hl,hu⟩
    have hx : mirror s x ∈ Icc (signedCut d false 5) (signedCut d true 5) := by
      cases s
      · exact ⟨neg_le_neg hu,(neg_neg_of_pos hl).le.trans h₂.le⟩
      exact ⟨h₁.le.trans hl.le,hu⟩
    obtain ⟨t,i,he⟩ := in_range ht h.smooth hx hj
    have hte : t = s := by
      have hn := hp t i
      cases t <;> cases s <;> simp only [signedCut,mirror,if_true,Bool.false_eq_true,if_false] at he ⊢ <;>
        first | rfl | linarith only [hn,he,hl]
    subst t
    exact ⟨i,by rw [← ((hh s).2.2 i).2.2.1,←he,mirror_abs,abs_of_pos hl]⟩
  rintro ⟨i,rfl⟩
  exact ⟨((hh s).2.2 i).2.2.2.1,hp s i,(hh s).1.monotone (show i ≤ 5 by omega)⟩

theorem first_rev (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (hr : FirstSix T d) : FirstSix U (reversed d) := by
  refine ⟨results_rev ht hu he hr.1,?_,?_⟩
  · rw [jump_reflect ht hu he,neg_zero]
    exact hr.2.1
  intro s x
  have h : location (reversed d) s = location d (!s) := funext (location_rev d s)
  have hn : -mirror s x = mirror (!s) x := by cases s <;> simp [mirror]
  rw [h,jump_reflect ht hu he,hn]
  exact hr.2.2 (!s) x

end Wits.Gaussian.V14.Inward.Jumps

end
end

-- V14NewActionsOpen 832d260a939197e5f862d945245e8fda769c5f11aa11e293f9529f4c27647dc7
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T U : ℝ → ℝ} {θ x : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

theorem outer_edge (θ : ℝ) (c : Fin 14 → ℝ) (s : Bool) :
    location (Arc.offset θ (moves θ c)) s 5 = Outer.Debit.position s c := by
  rw [exact_location,reroute]
  cases s <;> rfl

theorem outer_band (ht : T ∈ classical.canonical) (a : LocalData T θ c u) (s : Bool) :
    EndCell (orient s T) (Outer.Debit.position s c) (u s) := by
  obtain ⟨_,_,hl,hr⟩ := (enter a ht).cells ht
  rw [hi,reroute] at hl
  rw [lo,reroute] at hr
  cases s
  · exact hl
  exact hr

/-- Analyticity and uniqueness of *all* minimizing actions at every
    point between the sixth switch and the outer boundary. -/
theorem outer_analytic (ht : T ∈ classical.canonical) (a : LocalData T θ c u) (s : Bool)
    (hx : x ∈ Ioo (Outer.Debit.position s c) 49.4) :
    AnalyticAt ℝ (orient s T) x ∧ 0 < deriv (orient s T) x ∧ deriv (orient s T) x < 0.25 ∧
    ∀ w, Opt (classical.k^2) (R (orient s (classical.fit T))) x w → w = orient s T x := by
  let b := a.start.region ht
  obtain ⟨h,hd,_⟩ := b.terminal s
  obtain ⟨y,hy,hz⟩ := exists_between hx.2
  have hh := (outer_band ht a s).band y ⟨hx.1.trans hy,hz⟩
  have he := h.alternatives b.cost hd.le hz.le (h.policy.opt y)
  exact h.branch b.cost (h.policy.opt y)
    (he.resolve_right (fun he' => by linarith only [hh.2,he'.1])) ⟨hx.1,hy⟩

theorem outer_clear (ht : T ∈ classical.canonical) (a : LocalData T θ c u) (s : Bool)
    (hx : x ∈ Ioo (Outer.Debit.position s c) 49.4) :
    mirror s x ∉ Gain.jumps T := by
  have he : outward T s = orient s T := by cases s <;> rfl
  have h : ContinuousAt (outward T s) x := by
    rw [he]
    exact (outer_analytic ht a s hx).1.continuousAt
  obtain ⟨v,w,hv,hw,hh⟩ := traces_actual ht s x
  have hu : v = outward T s x := tendsto_nhds_unique hv (h.mono_left nhdsWithin_le_nhds)
  have hu' : w = outward T s x := tendsto_nhds_unique hw (h.mono_left nhdsWithin_le_nhds)
  intro hj
  change leftSignal T (mirror s x) < T (mirror s x) at hj
  linarith only [hu,hu',hh,hj]

def OpenSix (T : ℝ → ℝ) (d : Fin 12 → ℝ) : Prop :=
  FirstSix T d ∧ ∀ s x, (mirror s x ∈ Gain.jumps T ∧ x ∈ Ioo (0:ℝ) 49.4) ↔ x ∈ range (location d s)

theorem open_six (ht : T ∈ classical.canonical) (a : LocalData T θ c u)
    (hθ : |θ-Arc.pinned| < 9.685e-10) (hr : radius T θ (moves θ c) ≤ 2.344e-12) :
    OpenSix T (Arc.offset θ (moves θ c)) := by
  have h := first_six ht (enter a ht) hθ hr
  refine ⟨h,?_⟩
  intro s x
  constructor
  · rintro ⟨hj,hl,hu⟩
    refine (h.2.2 s x).mp ⟨hj,hl,?_⟩
    rw [outer_edge]
    exact le_of_not_gt fun h' => outer_clear ht a s ⟨h',hu⟩ hj
  rintro ⟨i,rfl⟩
  obtain ⟨hl,hu,_,hj,_⟩ := (h.1 s).2.2 i
  exact ⟨hj,hl,hu⟩

theorem open_rev (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (hr : OpenSix T d) : OpenSix U (reversed d) := by
  refine ⟨first_rev ht hu he hr.1,?_⟩
  intro s x
  have h : location (reversed d) s = location d (!s) := funext (location_rev d s)
  have hn : -mirror s x = mirror (!s) x := by cases s <;> simp [mirror]
  rw [h,jump_reflect ht hu he,hn]
  exact hr.2 (!s) x

end Wits.Gaussian.V14.Inward.Jumps

end
end

-- V14NewActionsCandidate d0a1e94862b620ae45aba55701b2b99bf7153b67fc75df66d21c8ce834b4b87a
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
set_option maxHeartbeats 7500000
set_option maxRecDepth 20000
set_option Elab.async false
variable {T U : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

theorem choose_endpoint (ht : T ∈ classical.canonical) (s : Bool)
    (hh : mirror s 49.4 ∈ Gain.jumps T) :
    ∃ U ∈ classical.canonical, orient s T =ᵐ[classical.source] U ∧ (49.4:ℝ) ∈ Gain.jumps U := by
  cases s
  · obtain ⟨U,hu,he⟩ := reflect_rep ht
    exact ⟨U,hu,he,(jump_reflect ht hu he _).mpr hh⟩
  exact ⟨T,ht,.rfl,hh⟩

theorem candidate (ht : T ∈ classical.canonical) (a : LocalData T θ c u)
    (s : Bool) (hu : U ∈ classical.canonical) (he : orient s T =ᵐ[classical.source] U)
    (hh : (49.4:ℝ) ∈ Gain.jumps U) :
    Start U (Outer.Debit.position s c) (u s) ∧
    R (classical.fit U) (u s) < 0.22 ∧
    ClosedExit U (classical.fit U) (Outer.Debit.position s c) (u s) 49.4 (U 49.4) := by
  let b := a.start.region ht
  obtain ⟨h,hd,_⟩ := b.terminal s
  have hb := outer_band ht a s
  have hc : Outer.Debit.position s c ∈ Icc (40.34:ℝ) 40.40 := by
    have h₀ := ((enter a ht).cells ht).1.endpoints
    rw [hi,lo,reroute] at h₀
    cases s
    · exact ⟨by change 40.34 ≤ -(c 1); exact le_trans (by norm_num) h₀.1.1,
        by change -(c 1) ≤ 40.40; exact le_trans h₀.1.2 (by norm_num)⟩
    exact ⟨le_trans (by norm_num) h₀.2.1,le_trans h₀.2.2 (by norm_num)⟩
  have hf : classical.fit U = orient s (classical.fit T) := by
    have hfit : classical.fit U = classical.fit (orient s T) :=
      congrArg post (Measure.map_congr he.symm)
    rw [hfit]
    cases s
    · exact reflect_fit classical ht.1.sig
    rfl
  have hv (x : ℝ) : Opt (classical.k^2) (R (orient s (classical.fit T))) x (U x) := by
    rw [←hf]
    exact (Remote.canonical_policy hu).opt x
  have hn : ∀ x ∈ Ioo (Outer.Debit.position s c) 49.4, U x ∈ Icc (u s) (u s+0.50) := by
    intro x hx
    rw [(outer_analytic ht a s hx).2.2.2 _ (hv x)]
    exact hb.band x hx
  have hl : Opt (classical.k^2) (R (orient s (classical.fit T))) 49.4 (leftSignal U 49.4) := by
    rw [←hf]
    intro z
    exact (classical.branch_conditions hu 49.4).2.le.trans ((Remote.canonical_policy hu).opt _ z)
  have hm : 5.5 < U 49.4-u s := by
    rcases h.alternatives b.cost hd.le (le_refl 49.4) (hv 49.4) with hs|hs
    · have hlt : leftSignal U 49.4 < U 49.4 := hh
      have hlo := ordered classical.Kpos (by linarith only [hc.2] :
        Outer.Debit.position s c < 49.4) h.first hl
      obtain ⟨_,_,hx,_,_,hw⟩ := h.analytic b.cost (hv 49.4)
        ⟨sub_nonneg.mpr (hlo.trans hlt.le),hs⟩
      exact (hlt.ne ((hw.self_of_nhds _ hl
        ⟨sub_nonneg.mpr hlo,(sub_lt_sub_right hlt _).trans hs⟩).symm.trans hx)).elim
    exact hs.1
  refine ⟨⟨hc,hb.anchor,fun x hx => (hn x hx).1,fun x hx => .inl (hn x hx).2,
    fun x hx => (hn x ⟨hx.1,hx.2.trans (by norm_num)⟩).2⟩,?_,
    ⟨⟨by norm_num,le_rfl⟩,by linarith only [hm],(best_of_canonical hu).selected _,hn,?_⟩⟩
  · rw [hf]
    exact h.trace
  exact fun x hx => ordered classical.Kpos hx (hv 49.4) (hv x)

/-- A stationary row at the closed endpoint with incumbent evidence
    must sit in this strict range before any long-range test is used. -/
theorem filter_edge (hu : U ∈ classical.canonical) {q w : ℝ} (hs : Start U q w)
    (e : ClosedExit U (classical.fit U) q w 49.4 (U 49.4))
    (hi : Incumbent (classical.fit U)) : U 49.4 ∈ Ioo (52.63:ℝ) 54.25 := by
  have hl := short_4940_closed hu.1.sig hs (best_of_canonical hu) e hi le_rfl
    (ratio_hi (by norm_num))
  refine ⟨hl,?_⟩
  have hr : 0 ≤ R (classical.fit U) (U 49.4) := integral_nonneg fun _ => sq_nonneg _
  have hh : row 0.04 (R (classical.fit U)) 49.4 (U 49.4) < 0.9408 :=
    (e.best 44.864).trans_lt hi
  unfold row at hh
  apply lt_of_not_ge
  intro h
  linarith only [hr,hh,pow_le_pow_left₀ (show (0:ℝ) ≤ 54.25-49.4 by norm_num)
    (sub_le_sub_right h 49.4) 2]

end Wits.Gaussian.V14.Inward.Jumps

end
end

-- V14NewActionsRaw 6a93d17a08edbd0d4a5267f10af12f13d6a072226a810227392a52d8ddad9dde
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds Reach
set_option maxHeartbeats 5000000
set_option maxRecDepth 21000
set_option Elab.async false
variable {S h : ℝ → ℝ}

/-- The original receiver can be evaluated at the alternative observation.
    Its agreement with the fitted one persists after either channel. -/
theorem arbitrary_receiver (hs : Admissible classical.source S h)
    (hp : classical.cost S h = classical.optimum) :
    Admissible classical.source I94 h ∧ h =ᵐ[volume] classical.fit S ∧
    executed S h =ᵐ[Reference.law] executed S (classical.fit S) ∧
    executed I94 h =ᵐ[Reference.law] executed I94 (classical.fit S) := by
  have hf : Admissible classical.source S (classical.fit S) :=
    fitted_admissible classical.source_moment.1 hs
  have he : classical.cost S h = classical.cost S (classical.fit S) :=
    le_antisymm (hp.le.trans (cost_lower classical.Kpos hf))
      (refit classical.source_moment.1 hs _)
  have hh : h =ᵐ[volume] classical.fit S := (refit_eq classical.source_moment.1 hs _).mp he
  have hk := (same_of_ae (μ:=classical.source) reference_meas hs.recv reference_meas
    hf.recv (.rfl) hh).2
  refine ⟨?_,hh,(same_of_ae (μ:=classical.source) hs.sig hs.recv hs.sig hf.recv (.rfl) hh).2,hk⟩
  obtain ⟨r,hr,hu⟩ := classical.exact_optimal_rep hs hp
  have hg : classical.fit S = classical.fit (classical.T r) := by
    rw [Parameters.fit,Parameters.fit,Measure.map_congr hu.1]
  have hm := feasible_cross (classical.in_canonical hr).1
  rw [← hg] at hm
  refine ⟨hm.sig,hs.recv,hm.effort,hm.est.congr ?_⟩
  filter_upwards [hk] with w hw
  change (I94 w.1 - executed I94 (classical.fit S) w)^2 = (I94 w.1 - executed I94 h w)^2
  rw [hw]

end Wits.Gaussian.V14.Inward.Jumps

end
end

-- V14TiltedHigh 4fb62896bf9b9d7419602ad8c6012e94f9ede547ce68255ca80568ae2e99c6a3
section

/-! The right noise tail in the last short-gap test of E.23. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Remote Cutoff Parameters TableBound Transfer
set_option maxHeartbeats 8600000
set_option maxRecDepth 16000
set_option Elab.async false
variable {T h : ℝ → ℝ} {v z : ℝ}

theorem bell_seven : bell 7 < 1.6e-11 := by
  have hh : 2.718 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he : (2.5e10:ℝ) ≤ Real.exp (7^2/2) := by
    calc
      _ ≤ (2.718:ℝ)^24 := by norm_num
      _ ≤ Real.exp 1^24 := pow_le_pow_left₀ (by norm_num) hh _
      _ ≤ _ := by rw [← Real.exp_nat_mul,Real.exp_le_exp]; norm_num
  rw [bell_eq,Quad.shape,Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  linarith only [V13.Fin.factor,he]

theorem cubic_tilt {e : ℝ} (he : |e| ≤ 27*z) (hz : 7 ≤ z) :
    -92*z^3 ≤ (1-0.125*z)*e^2 - 2*0.125*e := by
  have hp : 0 ≤ z := by linarith only [hz]
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) hz 2
  linarith only [sq_nonneg e,(abs_le.mp he).2,mul_le_mul_of_nonneg_left hs hp,
    mul_le_mul_of_nonneg_left ht hp,hp]

theorem Best.high_tilt_point (b : Best T h) (hv : |v| ≤ 54.3) (hz : 7 ≤ z) :
    -92*z^3 ≤ tilted h v 0.125 z := by
  apply cubic_tilt _ hz
  have ha := abs_add_le v z
  rw [abs_of_nonneg (by linarith only [hz] : 0 ≤ z)] at ha
  linarith only [abs_sub v (h (v+z)),b.growth (v+z),hv,hz,ha]

theorem Best.high_tilt (b : Best T h) (hv : |v| ≤ 54.3) :
    -8e-8 < ∫ z in Ioi 7, tilted h v 0.125 z ∂noise := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  rw [← integral_Ici_eq_integral_Ioi]
  have hu : (∫ z in Ici 7, -92*z^3 ∂noise) ≤ ∫ z in Ici 7, tilted h v 0.125 z ∂noise :=
    setIntegral_mono_on ((noise_int 3).const_mul (-92)).integrableOn
      (b.tilted_formula v 0.125).1.integrableOn measurableSet_Ici
      (fun z hz => b.high_tilt_point hv hz)
  rw [integral_const_mul,V11.RMS.tail_three] at hu
  linarith only [hu,bell_seven]

theorem Best.high_tilt_range (b : Best T h) (hv : v ∈ Icc (53.55:ℝ) 54.15) :
    -0.000001 ≤ ∫ z in Ioi 7, tilted h v 0.125 z ∂noise := by
  have hh : |v| ≤ 54.3 := by rw [abs_le]; constructor <;> linarith only [hv.1,hv.2]
  exact le_trans (by norm_num) (b.high_tilt hh).le

end Wits.Gaussian.V14.Inward.Reach

end
end

-- V14TiltedTails 8904ecc76a7336fa99b355009452098e03cdabc3b035eb7ee409cee07b9749ec
section

/-! Both tails of the off-band stationary correction in E.23. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Remote Cutoff Parameters TableBound Transfer
set_option maxHeartbeats 8600000
set_option maxRecDepth 16000
set_option Elab.async false
variable {T h : ℝ → ℝ} {v z : ℝ}

theorem bell_58 : bell 5.8 < 5e-8 := by
  have hh : 2.718 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he : (8e6:ℝ) ≤ Real.exp (5.8^2/2) := by
    calc
      _ ≤ (2.718:ℝ)^16 := by norm_num
      _ ≤ Real.exp 1^16 := pow_le_pow_left₀ (by norm_num) hh _
      _ ≤ _ := by rw [← Real.exp_nat_mul,Real.exp_le_exp]; norm_num
  rw [bell_eq,Quad.shape,Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  linarith only [V13.Fin.factor,he]

theorem low_mass : noise.real (Iio (-5.8:ℝ)) < 1e-8 := by
  have hm : 5.8 * TableBound.Q 5.8 ≤ bell 5.8 := by
    rw [←moment_tail,TableBound.Q,mul_comm,←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn
      measurableSet_Ici (fun x hx => hx)
  rw [←compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ]
  change 1 - TableBound.Q (-5.8) < 1e-8
  rw [TableBound.Q_neg]
  linarith only [hm,bell_58]

theorem low_tilt_point (h : ℝ → ℝ) (v : ℝ) (hz : z ≤ 0) :
    -(0.125:ℝ)^2 ≤ tilted h v 0.125 z := by
  unfold tilted
  linarith only [sq_nonneg (v-h (v+z)-0.125),mul_nonpos_of_nonpos_of_nonneg hz
    (sq_nonneg (v-h (v+z)))]

theorem Best.low_tilt (b : Best T h) (v : ℝ) :
    -2e-10 < ∫ z in Iio (-5.8), tilted h v 0.125 z ∂noise := by
  have hm : (∫ _z in Iio (-5.8), -(0.125:ℝ)^2 ∂noise) ≤
      ∫ z in Iio (-5.8), tilted h v 0.125 z ∂noise :=
    setIntegral_mono_on (integrable_const _) (b.tilted_formula v 0.125).1.integrableOn
      measurableSet_Iio (fun z hz => low_tilt_point h v
        ((show z < -5.8 from hz).le.trans (by norm_num)))
  rw [setIntegral_const,smul_eq_mul] at hm
  linarith only [hm,low_mass]

theorem Best.off_split (b : Best T h) (v l : ℝ) :
    offBand h v l =
      (∫ z in Iio (-5.8), tilted h v l z ∂noise) +
      ((∫ z in Ioc (-1.5) 7, tilted h v l z ∂noise) + ∫ z in Ioi 7, tilted h v l z ∂noise) := by
  have hi := (b.tilted_formula v l).1
  have hs : testBandᶜ = Iio (-5.8) ∪ Ioi (-1.5) := by
    ext z
    simp only [testBand,mem_compl_iff,mem_Icc,mem_union,mem_Iio,mem_Ioi,not_and_or,not_le]
  have hd : Disjoint (Iio (-5.8:ℝ)) (Ioi (-1.5:ℝ)) := by
    refine disjoint_left.mpr (fun z h₁ h₂ => ?_)
    exact not_lt_of_ge ((show (-5.8:ℝ) ≤ -1.5 by norm_num).trans (show -1.5 < z from h₂).le) h₁
  rw [offBand,hs,setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn,
    ←setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi.integrableOn hi.integrableOn,
    Ioc_union_Ioi_eq_Ioi (by norm_num : (-1.5:ℝ) ≤ 7)]

theorem Best.off_tails (b : Best T h) (hv : |v| ≤ 54.3) :
    (∫ z in Ioc (-1.5:ℝ) 7, tilted h v 0.125 z ∂noise) - 8.02e-8 < offBand h v 0.125 := by
  rw [b.off_split]
  linarith only [b.low_tilt v,b.high_tilt hv]

theorem Best.off_from_middle (b : Best T h) (hv : |v| ≤ 54.3)
    (hm : -0.0002999 ≤ ∫ z in Ioc (-1.5:ℝ) 7, tilted h v 0.125 z ∂noise) :
    -0.0003 < offBand h v 0.125 := by
  linarith only [hm,b.off_tails hv]

end Wits.Gaussian.V14.Inward.Reach

end
end

-- V14IncumbentMesh ed886e60d10dcefbaa8dfcf9570ee6b41c6c290fda03d0317d0695546759f6bb
section

/-! A common Gaussian partition rule for upper and lower local row checks. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Window.EndpointGrid.NoiseMesh
open Parameters TableBound
set_option maxHeartbeats 9500000
set_option maxRecDepth 32000
set_option Elab.async false
variable {p : ℕ → ℝ} {f : ℝ → ℝ}

theorem sum_identity (hp : Monotone p) (hf : Integrable f noise) (n : ℕ) :
    (∫ z in Ioc (p 0) (p n), f z ∂noise) =
      ∑ j ∈ Finset.range n, ∫ z in Ioc (p j) (p (j+1)), f z ∂noise := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,←ih,←setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hf.integrableOn hf.integrableOn,
      Ioc_union_Ioc_eq_Ioc (hp (Nat.zero_le n)) (hp (Nat.le_succ n))]

theorem lower_sum (hp : Monotone p) (hf : Integrable f noise) (n : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j < n, ∀ z ∈ Ioc (p j) (p (j+1)), g j ≤ f z) :
    (∑ j ∈ Finset.range n, noise.real (Ioc (p j) (p (j+1))) * g j) ≤
      ∫ z in Ioc (p 0) (p n), f z ∂noise := by
  rw [sum_identity hp hf]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [←smul_eq_mul,←setIntegral_const]
  exact setIntegral_mono_on (integrable_const _) hf.integrableOn measurableSet_Ioc
    (hg j (Finset.mem_range.mp hj))

theorem upper_sum (hp : Monotone p) (hf : Integrable f noise) (n : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j < n, ∀ z ∈ Ioc (p j) (p (j+1)), f z ≤ g j) :
    (∫ z in Ioc (p 0) (p n), f z ∂noise) ≤
      ∑ j ∈ Finset.range n, noise.real (Ioc (p j) (p (j+1))) * g j := by
  rw [sum_identity hp hf]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [←smul_eq_mul,←setIntegral_const]
  exact setIntegral_mono_on hf.integrableOn (integrable_const _) measurableSet_Ioc
    (hg j (Finset.mem_range.mp hj))

theorem band_lower (hp : Monotone p) (hf : Integrable f noise) (n : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j < n, ∀ z ∈ Ioc (p j) (p (j+1)), g j ≤ f z)
    (p0 : p 0 = -5.8) (pn : p n = -1.5) :
    (∑ j ∈ Finset.range n, noise.real (Ioc (p j) (p (j+1))) * g j) ≤
      ∫ z in testBand, f z ∂noise := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have hh := lower_sum hp hf n g hg
  rw [p0,pn,Measure.restrict_congr_set Ioc_ae_eq_Icc] at hh
  exact hh

theorem mass {a b : ℝ} (h : a ≤ b) :
    noise.real (Ioc a b) = TableBound.Q a - TableBound.Q b := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have hm : noise.real (Ioc a b) + noise.real (Ioi b) = noise.real (Ioi a) := by
    rw [←measureReal_union Ioc_disjoint_Ioi_same measurableSet_Ioi,Ioc_union_Ioi_eq_Ioi h]
  have hu (t : ℝ) : noise.real (Ioi t) = TableBound.Q t :=
    congrArg ENNReal.toReal (measure_congr Ioi_ae_eq_Ici)
  rw [hu,hu] at hm
  linarith only [hm]

end Wits.Gaussian.V14.Inward.Reach.Joint.Window.EndpointGrid.NoiseMesh

end
end

-- V14NewActionsMesh 6f322d392d87cb6c8efa4ebf699dcdf8d8f45e5cfc6866a850deb2451fb58dde
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds Reach Remote Cutoff TableBound Transfer
open Reach.Joint.Window.EndpointGrid.NoiseMesh
set_option maxHeartbeats 6500000
set_option maxRecDepth 19000
set_option Elab.async false
variable {T : ℝ → ℝ} {v x y l a b z w : ℝ}

/-- Exact minimum of the tilted integrand over a finite interval of residuals.
    Both ends matter for positive noise past the test band. -/
def clipped (l b a w : ℝ) : ℝ :=
  let t := max a (min w (l/(1-l*b)))
  (1-l*b)*t^2-2*l*t

theorem clip_bound (hl : l ∈ Icc (0:ℝ) 0.125) (hb : b ≤ 7) (hz : z ≤ b)
    (hx : x ∈ Icc a w) : clipped l b a w ≤ (1-l*z)*x^2-2*l*x := by
  have hc : 0 < 1-l*b := by
    linarith only [hl.2,mul_le_mul_of_nonneg_left hb hl.1]
  have hr : 0 ≤ l*(b-z)*x^2 :=
    mul_nonneg (mul_nonneg hl.1 (sub_nonneg.mpr hz)) (sq_nonneg _)
  unfold clipped
  dsimp only
  rcases le_total (l/(1-l*b)) a with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    have ha : l ≤ a*(1-l*b) := (div_le_iff₀ hc).mp h
    linarith only [hr,mul_nonneg hc.le (sq_nonneg (x-a)),
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr ha)]
  rcases le_total w (l/(1-l*b)) with hw|hw
  · rw [min_eq_left hw,max_eq_right (hx.1.trans hx.2)]
    have ha : w*(1-l*b) ≤ l := (le_div_iff₀ hc).mp hw
    linarith only [hr,mul_nonneg hc.le (sq_nonneg (x-w)),
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ha)]
  rw [min_eq_right hw,max_eq_right h]
  set t := l/(1-l*b)
  have he : t*(1-l*b) = l := div_mul_cancel₀ l hc.ne'
  linarith only [hr,mul_nonneg hc.le (sq_nonneg (x-t)),congrArg (fun r => (x-t)*r) he]

/-- A finite noise partition. The receiver is queried at the two corners
    of each product cell in action and noise. -/
structure Mesh where
  n : ℕ
  p : ℕ → ℝ
  low : ℕ → ℝ
  high : ℕ → ℝ
  first : p 0 = -5.8
  inc : Monotone p

def Mesh.reads (m : Mesh) (T : ℝ → ℝ) (x y : ℝ) : Prop :=
  ∀ j < m.n, m.low j ≤ classical.fit T (x+m.p j) ∧
      classical.fit T (y+m.p (j+1)) ≤ m.high j

def Mesh.subtotal (m : Mesh) (x y l : ℝ) :=
  ∑ j ∈ Finset.range m.n, noise.real (Ioc (m.p j) (m.p (j+1))) *
    clipped l (m.p (j+1)) (x-m.high j) (y-m.low j)

def Mesh.charge (m : Mesh) (x y l : ℝ) :=
  0.04*(x-49.4)^2-0.08*l*(x-49.4)+m.subtotal x y l

theorem Mesh.estimate (m : Mesh) (ht : T ∈ classical.canonical)
    (hl : l ∈ Icc (0:ℝ) 0.125) (hb : m.p m.n ≤ 7)
    (hd : 49.4+l ≤ x) (hv : v ∈ Icc x y) (hm : m.reads T x y) :
    m.charge x y l ≤ 0.04*(v-49.4)^2-0.08*l*(v-49.4) +
      ∫ z in Ioc (-5.8) (m.p m.n), tilted (classical.fit T) v l z ∂noise := by
  unfold Mesh.charge
  apply add_le_add
  · linarith only [mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hd),sq_nonneg (v-x)]
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hfit : Monotone (classical.fit T) := post_mono _
  rw [←m.first]
  refine lower_sum m.inc ((best_of_canonical ht).tilted_formula v l).1 m.n
    (fun j => clipped l (m.p (j+1)) (x-m.high j) (y-m.low j)) ?_
  intro j hj z hz
  have hq : m.p (j+1) ≤ 7 := (m.inc (show j+1 ≤ m.n from hj)).trans hb
  exact clip_bound hl hq hz.2
    ⟨sub_le_sub hv.1 ((hfit (add_le_add hv.2 hz.2)).trans (hm j hj).2),
     sub_le_sub hv.2 ((hm j hj).1.trans (hfit (add_le_add hv.1 hz.1.le)))⟩

/-- The residual estimate for a classical canonical optimizer is stronger
    than the generic growth bound. This cuts the cubic majorant from 92 to 16. -/
theorem sharp_high (ht : T ∈ classical.canonical) (hv : |v| ≤ 54.3)
    (hz : 7 ≤ z) : -16*z^3 ≤ tilted (classical.fit T) v 0.125 z := by
  have hp : 0 ≤ z := by linarith only [hz]
  have he : |v-classical.fit T (v+z)| ≤ 11*z := by
    have hr := ClassicalBounds.residual ht v z
    rw [abs_of_nonneg hp] at hr
    linarith only [hr,hv,hz]
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) hz 2
  unfold tilted
  linarith only [sq_nonneg (v-classical.fit T (v+z)),(abs_le.mp he).2,
    mul_le_mul_of_nonneg_left hs hp,mul_le_mul_of_nonneg_left hh hp,hp]

theorem sharp_outside (ht : T ∈ classical.canonical) (hv : |v| ≤ 54.3) :
    (∫ z in Ioc (-1.5:ℝ) 7, tilted (classical.fit T) v 0.125 z ∂noise) - 1.33e-8 <
      offBand (classical.fit T) v 0.125 := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have hb := best_of_canonical ht
  have hu : (∫ z in Ici 7, -16*z^3 ∂noise) ≤
      ∫ z in Ici 7, tilted (classical.fit T) v 0.125 z ∂noise :=
    setIntegral_mono_on ((noise_int 3).const_mul (-16)).integrableOn
      (hb.tilted_formula v 0.125).1.integrableOn measurableSet_Ici
      (fun _ hz => sharp_high ht hv hz)
  rw [integral_const_mul,V11.RMS.tail_three,integral_Ici_eq_integral_Ioi] at hu
  rw [hb.off_split]
  linarith only [hu,bell_seven,hb.low_tilt v]

/-- Either correction can be priced using finitely many receiver values.
    There is no premise about the true integral on or off the band. -/
def PriceMesh (T : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ x y : ℝ, ∃ m : Mesh, v ∈ Icc x y ∧ m.reads T x y ∧
    ((49.4 ≤ x ∧ m.p m.n = -1.5 ∧ 0.9408 ≤ m.charge x y 0) ∨
     (49.525 ≤ x ∧ m.p m.n = 7 ∧ 0.9408000133 ≤ m.charge x y 0.125))

theorem mesh_price {r : ℝ} (ht : T ∈ classical.canonical) (hv : |v| ≤ 54.3)
    (hv₀ : 52.63 ≤ v) (hr' : r ≤ 49.4)
    (he : Opt 0.04 (R (classical.fit T)) r v) (hm : PriceMesh T v) :
    0.9408 ≤ row 0.04 (R (classical.fit T)) r v := by
  have ha (l : ℝ) (hl : l ≤ 0.125) :
      0.04*(v-49.4)^2-0.08*l*(v-49.4) ≤ 0.04*(v-r)^2-0.08*l*(v-r) := by
    have h : 0 ≤ v-49.4-l := by linarith only [hv₀,hl]
    linarith only [mul_nonneg (sub_nonneg.mpr hr') h,sq_nonneg (49.4-r)]
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have hb := best_of_canonical ht
  obtain ⟨x,y,m,hv',hr,hp⟩ := hm
  rcases hp with ⟨hx,hn,hc⟩ | ⟨hx,hn,hc⟩
  · have hh := hc.trans (m.estimate ht (by norm_num) (by rw [hn]; norm_num) (by simpa only [add_zero] using hx) hv' hr)
    rw [hn,Measure.restrict_congr_set Ioc_ae_eq_Icc] at hh
    rw [hb.band_identity he 0,onBand,testBand]
    linarith only [hh,ha 0 (by norm_num),off_nonneg (classical.fit T) v]
  have hh := hc.trans (m.estimate ht (by norm_num) hn.le
    (by linarith only [hx]) hv' hr)
  have hi := (hb.tilted_formula v 0.125).1
  have hs : Ioc (-5.8:ℝ) 7 = Ioc (-5.8:ℝ) (-1.5) ∪ Ioc (-1.5:ℝ) 7 :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  rw [hn,hs,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    hi.integrableOn hi.integrableOn] at hh
  have hl : noise.restrict (Ioc (-5.8:ℝ) (-1.5)) = noise.restrict testBand :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [hl] at hh
  rw [hb.band_identity he 0.125,onBand]
  linarith only [hh,sharp_outside ht hv,ha 0.125 le_rfl]


/- The Gaussian cubic integral calculation through cube_outside comes
   from V14IncumbentTail. Below we use a new canonical envelope. -/
namespace Trial
open V11.RMS
variable {h : ℝ → ℝ}
def trial (h : ℝ → ℝ) (z : ℝ) := (44.864-h (44.864+z))^2

theorem trial_int (b : Best T h) : Integrable (trial h) noise :=
  R_integrable b.cont (by norm_num : (0:ℝ) ≤ 8) b.growth 44.864

def rightCube : ℝ → ℝ := (Ici (7:ℝ)).indicator (fun z => z^3)

theorem cube_int :
    Integrable (duo rightCube) noise ∧
    (∫ z, duo rightCube z ∂noise) = 2*((7:ℝ)^2+2)*bell 7 := by
  have hm : Measurable rightCube :=
    Measurable.indicator (by fun_prop) measurableSet_Ici
  have hi : Integrable rightCube noise := (noise_int 3).indicator measurableSet_Ici
  refine ⟨(duo_int hm hi).1,?_⟩
  rw [(duo_int hm hi).2,rightCube,integral_indicator measurableSet_Ici,tail_three,mul_assoc]

theorem cube_nn (z : ℝ) : 0 ≤ rightCube z := by
  apply indicator_nonneg
  intro x hx
  exact pow_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 7) hx) _

theorem cube_outside (hz : 7 ≤ |z|) : |z|^3 ≤ duo rightCube z := by
  unfold duo
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at hz ⊢
    exact le_add_of_le_of_nonneg (le_of_eq (indicator_of_mem
      (show z ∈ Ici (7:ℝ) from hz) (fun y => y^3)).symm) (cube_nn _)
  rw [abs_of_nonpos h] at hz ⊢
  exact le_add_of_nonneg_of_le (cube_nn _) (le_of_eq (indicator_of_mem
    (show -z ∈ Ici (7:ℝ) from hz) (fun y => y^3)).symm)


theorem tail_point (ht : T ∈ classical.canonical) (hz : 7 ≤ |z|) :
    trial (classical.fit T) z ≤ 14 * duo rightCube z := by
  have he : |44.864-classical.fit T (44.864+z)| ≤ 9.56*|z| := by
    have hh := ClassicalBounds.residual ht 44.864 z
    rw [abs_of_pos (by norm_num : (0:ℝ)<44.864)] at hh
    linarith only [hh,hz]
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  unfold trial
  linarith only [hs,cube_outside hz,sq_nonneg |z|,mul_le_mul_of_nonneg_right hz (sq_nonneg |z|)]

theorem outside (ht : T ∈ classical.canonical) :
    R (classical.fit T) 44.864 <
      (∫ z in Ioc (-7:ℝ) 7, trial (classical.fit T) z ∂noise) + 2.285e-8 := by
  have hi := trial_int (best_of_canonical ht)
  have hm := hi.indicator (measurableSet_Ioc (a:=(-7:ℝ)) (b:=(7:ℝ)))
  have hn := cube_int.1.const_mul 14
  have hh : (∫ z, trial (classical.fit T) z ∂noise) ≤
      ∫ z, (Ioc (-7:ℝ) 7).indicator (trial (classical.fit T)) z + 14*duo rightCube z ∂noise := by
    apply integral_mono hi (hm.add hn)
    intro z
    rw [Pi.add_apply]
    by_cases hz : z ∈ Ioc (-7:ℝ) 7
    · rw [indicator_of_mem hz]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg (cube_nn _) (cube_nn _)))
    rw [indicator_of_notMem hz,zero_add]
    apply tail_point ht
    exact le_of_not_gt fun hs => hz ⟨(abs_lt.mp hs).1,(abs_lt.mp hs).2.le⟩
  rw [integral_add hm hn,integral_indicator measurableSet_Ioc,integral_const_mul,cube_int.2] at hh
  change (∫ z, trial (classical.fit T) z ∂noise) < _
  linarith only [hh,bell_seven]

def Price (T : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (p m : ℕ → ℝ), Monotone p ∧ p 0 = -7 ∧ p n = 7 ∧
    (∀ j < n, 44.864-m j ≤ classical.fit T (44.864+p j) ∧
      classical.fit T (44.864+p (j+1)) ≤ 44.864+m j) ∧
    (∑ j ∈ Finset.range n, noise.real (Ioc (p j) (p (j+1))) * (m j)^2) ≤ 0.11778813715

theorem incumbent (ht : T ∈ classical.canonical) (hp : Price T) :
    Incumbent (classical.fit T) := by
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hfit : Monotone (classical.fit T) := post_mono _
  obtain ⟨n,p,m,hm,h0,hn,hh,hb⟩ := hp
  have hs : (∫ z in Ioc (p 0) (p n), trial (classical.fit T) z ∂noise) ≤ 0.11778813715 := by
    refine le_trans (upper_sum hm (trial_int (best_of_canonical ht)) n (fun j => (m j)^2) ?_) hb
    intro j hj z hz
    have hl := (hh j hj).1.trans (hfit (add_le_add (le_refl (44.864:ℝ)) hz.1.le))
    have hu := (hfit (add_le_add (le_refl (44.864:ℝ)) hz.2)).trans (hh j hj).2
    have hd : |44.864-classical.fit T (44.864+z)| ≤ m j := by
      rw [abs_le]
      constructor <;> linarith only [hl,hu]
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at h
    exact h
  rw [h0,hn] at hs
  unfold Incumbent row
  linarith only [hs,outside ht]

end Trial


end Wits.Gaussian.V14.Inward.Jumps

end
end

-- V14OuterE22Reach b483e3cebf63f92c6d53d0fcf8ef6782b444282d67c82ae549d33518062724c6
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {T h : ℝ → ℝ} {θ I : ℝ} {c : Cut → ℝ} {u : Bool → ℝ}

theorem all_cuts (hc : Moved c (refcut θ)) (hd : ∀ i, |diffcut c θ i| < 0.00189) :
    ∀ j : Cut, |c j-refcut θ j| < 0.00189 := by
  have he : ∀ i : Cut, displacement i = 0 ∨ ∃ j, free j = i := by decide +kernel
  intro i
  rcases he i with hh|⟨j,rfl⟩
  · refine lt_of_le_of_lt (hc.2.2 i) ?_
    rw [hh]
    norm_num [coord]
  exact hd j

theorem Region.reach (b : Region p T h θ I c u)
    (hg : gramBound p T θ c 47) (hg' : gramBound p T θ c 48.5) :
    |θ-phase| < 3.45e-8 ∧ (∀ i, |c i-refcut θ i| < 0.00189) ∧ innerError p T θ c < 3.65e-10 ∧
    ∀ alt, position alt c ∈ Ioo (40.369:ℝ) 40.382 ∧ u alt ∈ Ioo (44.49:ℝ) 44.66 ∧
      (∀ x ∈ Ioc (position alt c) 48.5, orient alt T x ∈ Ioo (44.49:ℝ) 45.20) ∧
      lastError p T θ c alt 48.5 < 1.70e-10 := by
  obtain ⟨hθ,hd,_,_,hw,ha,hf⟩ := b.second_comparison hg hg'
  refine ⟨hθ,all_cuts b.moved hd,(interior_transfer b.scale (b.phaseBound.trans (by norm_num))
    b.moved ha).trans_lt hw,fun alt => ?_⟩
  obtain ⟨he,hc,hu,ht⟩ := hf alt
  exact ⟨hc,hu,ht,he⟩
end Debit

end Wits.Gaussian.V14.Outer

end
end

-- V14NewReachDensity 3abf8a2c97cfa9392f875b37e7699a4fed42616fe3ae7b675bd5cac86f71f5dd
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open V13.FixedPath Central
set_option maxHeartbeats 9200000
set_option maxRecDepth 22000
set_option Elab.async false

/-- At zero the two-step recursion gains a factor two over the coarse
    Lipschitz bound. This matters for the fifth switch. -/
theorem cheb_at_zero {s : ℝ} (hs : |s| ≤ 1) (n : ℕ) :
    |cheb n s-cheb n 0| ≤ (n:ℝ)*|s| := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n ih _ =>
    rw [recur,recur,mul_zero,zero_mul,zero_sub,sub_neg_eq_add,
      show 2*s*cheb (n+1) s-cheb n s+cheb n 0 =
        2*s*cheb (n+1) s-(cheb n s-cheb n 0) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    have he := mul_le_mul_of_nonneg_left (cheb_bounded (n+1) hs)
      (by positivity : 0 ≤ 2*|s|)
    linarith only [he,ih]

theorem drift {θ : ℝ} (ht : |θ-pinned| ≤ 3.45e-8) (i : Fin 14) :
    |phaseCut θ i-cutRef i| ≤ 4.744e-8 := by
  have hs : |phaseVar θ| ≤ 0.000008625 := by
    rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004),
      div_le_iff₀ (by norm_num : (0:ℝ)<0.004)]
    linarith only [ht]
  let r := arcColumns (initial i)
  have hn : (V13.FixedPath.movement r:ℝ)*1000 ≤ 11*(arcScale:ℝ) := by exact_mod_cast (switch_file i).2
  have hp := arith_scale
  rw [←switch_zero,phaseCut,phaseCut,show phaseVar pinned = 0 by simp [phaseVar]]
  rw [arcSeries,arcSeries,←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,←Finset.sum_sub_distrib]
  refine le_trans ?_ (show (V13.FixedPath.movement r:ℝ)*|phaseVar θ|/2 ≤ 4.744e-8*arcScale by
    linarith only [hn,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (V13.FixedPath.movement r)),hp])
  rw [V13.FixedPath.movement,Nat.cast_sum,Finset.sum_mul,Finset.sum_div]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range 21) (fun k => (atIndex r k:ℝ)*cheb k (phaseVar θ)-(atIndex r k:ℝ)*cheb k 0)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [←mul_sub,abs_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (cheb_at_zero (hs.trans (by norm_num)) k)
    (abs_nonneg (atIndex r k:ℝ))]

open Reference ClassicalBounds Search TableBound Transfer
def envelope (n : ℕ) (y : ℝ) :=
  2.718281829^n * ((∑ i ∈ Finset.range 6, y^i / (i.factorial:ℝ)) + y^6 * 7 / 4320)

theorem density_sharp {x a : ℝ} (n : ℕ) (y : ℝ)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : x^2/50 ≤ n+y) (ha : 0 ≤ a)
    (he : a*envelope n y ≤ 0.3989/5) : a ≤ dens classical x := by
  have h : Real.exp (x^2/50) ≤ envelope n y := by
    refine le_trans (Real.exp_le_exp.mpr hx) ?_
    rw [Real.exp_add,show Real.exp (n:ℝ) = Real.exp 1 ^ n by
      rw [← Real.exp_nat_mul,mul_one]]
    apply mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 2.718281829 by linarith only [Real.exp_one_lt_d9]) _) _
        (Real.exp_pos _).le (by positivity)
    have hb := Real.exp_bound' hy hy' (by decide : 0 < 6)
    norm_num [Nat.factorial] at hb ⊢
    exact hb
  have hh : dens classical x = unitFactor / 5 / Real.exp (x^2/50) := by
    rw [Wits.Gaussian.V14.density_identity,show classical.σ = 5 by rfl,neg_div,Real.exp_neg]
    unfold unitFactor
    norm_num [div_eq_mul_inv,mul_inv_rev,mul_comm]
  have hf : 0.3989 < unitFactor := by simpa [unitFactor,one_div] using Cert.normalizer
  rw [hh,le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h ha).trans (he.trans (by linarith only [hf]))

theorem fifth_density : 1.05449e-10 ≤ dens classical 31.972100 := by
  apply density_sharp 20 0.4443036 <;>
    norm_num [envelope,Finset.sum_range_succ,Nat.factorial]

theorem sixth_density : 5.55918e-16 ≤ dens classical 40.371664 := by
  apply density_sharp 32 0.5974251 <;>
    norm_num [envelope,Finset.sum_range_succ,Nat.factorial]
end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

-- V14NewReachCuts ddfd1382ad348db9b9a1fb04a88812181fb74084e09c402cf86a5253ad311596
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open V13.FixedPath Central Reference Outer.Debit Outer.Rows.Thirteen
set_option maxHeartbeats 9200000
set_option maxRecDepth 22000
set_option Elab.async false
variable {θ : ℝ} {c : Cut → ℝ}

theorem nominal_comparison {a : ℝ} {j : Cut} (ht : |θ-pinned| ≤ 3.45e-8)
    (hj : |cutRef j-a| ≤ 1e-12) :
    |refcut θ j-a| ≤ 4.7441e-8 := by
  rw [cuts_eq]
  exact (abs_sub_le _ _ _).trans ((add_le_add (drift ht j) hj).trans (by norm_num))

theorem fifth_transfer (ht : |θ-pinned| ≤ 3.45e-8)
    (hi : (part classical θ c false)^2 ≤ (8.35e-11)^2)
    (i : Fin 11) (hx : extreme i = false) {a : ℝ}
    (ha : |a| = pc5.1) (hj : |cutRef (free i)-a| ≤ 1e-12) :
    |c (free i)-a| < 8.18e-6 := by
  have h := nominal_comparison ht hj
  have hh : |refcut θ (free i)| ≤ 31.972100 := by
    have he := abs_sub_abs_le_abs_sub (refcut θ (free i)) a
    rw [ha] at he
    linarith only [h,he,show pc5.1 ≤ 31.972097 by norm_num [pc5]]
  have hw := part_weight classical θ c i
  rw [hx] at hw
  have hf := mul_le_mul_of_nonneg_right (lower_density fifth_density hh)
    (sq_nonneg (diffcut c θ i))
  have hd : |diffcut c θ i| < 8.1315e-6 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [sq_abs]
    linarith only [hw,hf,hi]
  exact (abs_sub_le _ (refcut θ (free i)) _).trans_lt ((add_lt_add_of_lt_of_le hd h).trans (by norm_num))

theorem sixth_transfer (ht : |θ-pinned| ≤ 3.45e-8)
    (ho : (part classical θ c true)^2 ≤ 1.18e-22/0.060)
    (i : Fin 11) (hx : extreme i = true) {a : ℝ}
    (ha : |a| = pc6.1) (hj : |cutRef (free i)-a| ≤ 2.542e-9) :
    |c (free i)-a| < 0.001881 := by
  have h : |refcut θ (free i)-a| ≤ 5.0e-8 := by
    rw [cuts_eq]
    exact (abs_sub_le _ _ _).trans ((add_le_add (drift ht (free i)) hj).trans (by norm_num))
  have hh : |refcut θ (free i)| ≤ 40.371664 := by
    have he := abs_sub_abs_le_abs_sub (refcut θ (free i)) a
    rw [ha] at he
    linarith only [h,he,show pc6.1 ≤ 40.3716632 by norm_num [pc6]]
  have hw := part_weight classical θ c i
  rw [hx] at hw
  have hf := mul_le_mul_of_nonneg_right (lower_density sixth_density hh)
    (sq_nonneg (diffcut c θ i))
  have hd : |diffcut c θ i| < 0.0018809 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [sq_abs]
    linarith only [hw,hf,ho]
  exact (abs_sub_le _ (refcut θ (free i)) _).trans_lt ((add_lt_add_of_lt_of_le hd h).trans (by norm_num))

/-- Main text line 6681. These are the actual fifth and sixth cuts on both
    rays compared against the decimal I94 file, not just the spline at d. -/
theorem two_rays (ht : |θ-pinned| ≤ 3.45e-8)
    (hi : (part classical θ c false)^2 ≤ (8.35e-11)^2)
    (ho : (part classical θ c true)^2 ≤ 1.18e-22/0.060) (s : Bool) :
    |previous s c-pc5.1| < 8.18e-6 ∧ |position s c-pc6.1| < 0.001881 ∧
    previous s c ∈ Icc (31.972085:ℝ) 31.972109 ∧
    position s c ∈ Icc (40.36966:ℝ) 40.37367 := by
  have h5 : |previous s c-pc5.1| < 8.18e-6 := by
    cases s
    · change |-c 2-pc5.1| < _
      rw [← abs_neg,neg_sub,sub_neg_eq_add,add_comm,←sub_neg_eq_add]
      exact fifth_transfer ht hi 1 rfl (by norm_num [pc5]) (by
        rw [show free 1 = 2 by rfl,cutRef,
          show cutZ 2 = -25577677512590724224800 by decide +kernel]
        norm_num [arcScale,pc5,abs_le])
    exact fifth_transfer ht hi 9 rfl (by norm_num [pc5]) (by
      rw [show free 9 = 11 by rfl,cutRef,show cutZ 11 = 25577677512590866040800 by decide +kernel]
      norm_num [arcScale,pc5,abs_le])
  have h6 : |position s c-pc6.1| < 0.001881 := by
    cases s
    · change |-c 1-pc6.1| < _
      rw [← abs_neg,neg_sub,sub_neg_eq_add,add_comm,←sub_neg_eq_add]
      exact sixth_transfer ht ho 0 rfl (by norm_num [pc6]) (by
        rw [show free 0 = 1 by rfl,cutRef,
          show cutZ 1 = -32297330490771480672000 by decide +kernel]
        norm_num [arcScale,pc6,abs_le])
    exact sixth_transfer ht ho 10 rfl (by norm_num [pc6]) (by
      rw [show free 10 = 12 by rfl,cutRef,show cutZ 12 = 32297330490771661380800 by decide +kernel]
      norm_num [arcScale,pc6,abs_le])
  refine ⟨h5,h6,?_,?_⟩
  · norm_num [abs_lt,pc5] at h5
    constructor <;> linarith only [h5.1,h5.2]
  norm_num [abs_lt,pc6] at h6
  constructor <;> linarith only [h6.1,h6.2]

end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

-- V14NewReachPass 4920a6c8be34e44ea2328e10d59a89ee5bd8348e965288312207b94a702baf5a
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open V13.FixedPath Central Reference Outer.Debit Outer.Rows.Thirteen
set_option maxHeartbeats 8200000
set_option maxRecDepth 24000
set_option Elab.async false
variable {θ : ℝ} {c : Cut → ℝ} {T h : ℝ → ℝ} {u : Bool → ℝ}

/-- Actual source-order cuts, with phase pinned at index 7. The first
    and last coordinates are the fixed ends of the comparison domain. -/
structure Compared (T : ℝ → ℝ) (θ : ℝ) (c : Cut → ℝ) (u : Bool → ℝ) : Prop where
  phase : |θ-pinned| ≤ 3.45e-8
  fixed : moves θ c 0 = 0 ∧ moves θ c 7 = 0 ∧ moves θ c 13 = 0
  cuts : ∀ i, |moves θ c i| ≤ 0.00189
  innerWeights : (part classical θ c false)^2 ≤ (8.35e-11)^2
  outerWeights : (part classical θ c true)^2 ≤ 1.18e-22/0.060
  smooth : Slopes T θ (moves θ c)
  error : innerError classical T θ c ≤ 3.65e-10
  ends : ∀ s, lastError classical T θ c s 48.5 ≤ 1.70e-10 ∧ u s ∈ Icc (44.49:ℝ) 44.66

theorem Compared.box (a : Compared T θ c u) : Box θ (moves θ c) :=
  ⟨a.phase,a.cuts,a.fixed.1,a.fixed.2.1,a.fixed.2.2⟩

theorem Compared.geography (a : Compared T θ c u) (s : Bool) :
    |previous s c-pc5.1| < 8.18e-6 ∧ |position s c-pc6.1| < 0.001881 ∧
    previous s c ∈ Icc (31.972085:ℝ) 31.972109 ∧
    position s c ∈ Icc (40.36966:ℝ) 40.37367 :=
  two_rays a.phase a.innerWeights a.outerWeights s

/-- Every datum in the hypothesis of E.23 is obtained *before* either
    incumbent or distant-exit comparison, with both ray orientations. -/
theorem from_region (b : Region classical T h θ benchmark c u)
    (hm : Middle T c) (g₁ : gramBound classical T θ c 47)
    (g₂ : gramBound classical T θ c 48.5) :
    Compared T θ c u ∧ |θ-pinned| < 3.45e-8 ∧
    (∀ i, |moves θ c i| < 0.00189) ∧ innerError classical T θ c < 3.65e-10 ∧
    ∀ s : Bool, position s c ∈ Ioo (40.369:ℝ) 40.382 ∧ u s ∈ Ioo (44.49:ℝ) 44.66 ∧
      (∀ x ∈ Ioc (position s c) 48.5, orient s T x ∈ Ioo (44.49:ℝ) 45.20) ∧
      lastError classical T θ c s 48.5 < 1.70e-10 := by
  obtain ⟨ht,hc,he,hs⟩ := b.reach g₁ g₂
  have hv := (b.second_comparison g₁ g₂).2.2.2.1
  have hv' := (Real.sqrt_le_iff.mp hv.le).2
  refine ⟨⟨ht.le,immobile b.moved,fun i => (hc i).le,?_,?_,slopes b hm,he.le,
    fun s => ⟨(hs s).2.2.2.le, Ioo_subset_Icc_self (hs s).2.1⟩⟩,ht,hc,he,hs⟩
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hv'
  have hf := (b.first_comparison g₁).2.2.2
  have hw (s : Bool) : orient s T 48.5 - u s < 0.5 :=
    ((hf s).2.2.2 _ ⟨by linarith only [(hf s).1.2],le_rfl⟩).2
  have hc' := (b.end_budget (by norm_num) hw (d:=11.2)
    (fun s => Or.inr ⟨rfl,by linarith only [(hf s).2.2.1],rfl⟩) g₂).1
  have hr := (drop_term b.baseline hc').trans_lt (limit485 b.scale)
  unfold total Switches.energy at hr
  linarith only [hr,sq_nonneg (part classical θ c false),sq_nonneg (θ-phase),
    sq_nonneg (rowError classical T θ c 48.5)]

theorem weighted_sums (a : Compared T θ c u) :
    (∑ j : Fin 11, if extreme j = false then
      dens classical (refcut θ (free j)) * (diffcut c θ j)^2 else 0) ≤ (8.35e-11:ℝ)^2 ∧
    (∑ j : Fin 11, if extreme j = true then
      dens classical (refcut θ (free j)) * (diffcut c θ j)^2 else 0) ≤ (1.18e-22:ℝ)/0.060 := by
  rw [←part_squared,←part_squared]
  exact ⟨a.innerWeights,a.outerWeights⟩

/-- The only primitive input here is the pair of pre-comparison estimates
    and seven middle slope controls. No later exit information is needed. -/
theorem pre_exit (ht : T ∈ classical.canonical) (a : Earlier T θ c u)
    (hm : Middle T c) : Compared T θ c u := (from_region (a.region ht) hm a.bound47 a.bound485).1

end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

-- V14NewReachCells 9f8808d083dfc2fbdd9fd1aebacad6881a02043856abdaab0a4943cdcb7bfb6c
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open V13.FixedPath Central Reference Outer.Debit Outer.Rows.Thirteen
set_option maxHeartbeats 9200000
set_option maxRecDepth 24000
set_option Elab.async false
variable {θ : ℝ} {c : Cut → ℝ} {T h : ℝ → ℝ} {u : Bool → ℝ}

theorem Compared.moved (a : Compared T θ c u) : Moved c (refcut θ) := by
  have hh := Link.endpoint_pair θ a.fixed.1 a.fixed.2.2
  change displaced θ (moves θ c) 0 = -49.4 ∧ displaced θ (moves θ c) 13 = 49.4 at hh
  rw [reroute] at hh
  refine ⟨hh.1,hh.2,?_⟩
  intro i
  change |moves θ c i| ≤ _
  have hs : ∀ j, j = (0 : Cut) ∨ j = 7 ∨ j = 13 ∨ 160 ≤ displacement j := by decide +kernel
  rcases hs i with rfl|rfl|rfl|hw
  · rw [a.fixed.1,show displacement 0 = 0 by rfl]
    norm_num [Outer.Rows.coord]
  · rw [a.fixed.2.1,show displacement 7 = 0 by rfl]
    norm_num [Outer.Rows.coord]
  · rw [a.fixed.2.2,show displacement 13 = 0 by rfl]
    norm_num [Outer.Rows.coord]
  have he : (160:ℝ) ≤ (displacement i:ℝ) := by exact_mod_cast hw
  rw [Outer.Rows.coord]
  linarith only [a.cuts i,he]

theorem Compared.valid (a : Compared T θ c u) : Cuts c :=
  (Outer.Local13.family (small_argument (a.phase.trans (by norm_num)))).cuts _ a.moved

/-- The combined unnormalized norm used at the end of E.22 is the norm
    obtained from the eleven individual integrals of the continued rows.
    No residual of the lifted polynomials is used here. -/
theorem interior_identity (ht : T ∈ classical.canonical) (hc : Cuts c) (θ : ℝ) :
    innerError classical T θ c = Real.sqrt (internalCost T θ (moves θ c)) := by
  let d : Fin 12 → ℝ := fun i => c i.succ.castSucc
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun j =>
    by linarith only [cell_length hc j]
  have hd : ∀ i : Fin 11, d i.castSucc ≤ d i.succ := fun i =>
    hm (show i.val+1 ≤ i.val+1+1 by omega)
  have hsplit : classical.source.restrict (Ioc (c 1) (c 12)) =
      ∑ i : Fin 11, Outer.Rows.cellLaw classical (d i.castSucc) (d i.succ) :=
    Outer.Rows.split_source classical d hd
  have h₁ := (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
    (signal_moment classical.source_moment.1 ht.1).1
  have h₂ : MemLp (continued θ c) 2 classical.source :=
    (anchor_lp classical θ c).sub (correction_lp _ θ c)
  have he := (h₁.sub h₂).integrable_sq
  have hh (i : Fin 11) : Integrable (fun x => (T x-continued θ c x)^2)
      (Outer.Rows.cellLaw classical (d i.castSucc) (d i.succ)) := he.integrableOn
  rw [innerError,hsplit,integral_finsetSum_measure (fun i _ => hh i),internalCost]
  conv_rhs =>
    rw [
      Fin.sum_univ_succ,if_pos (Or.inl rfl),zero_add,Fin.sum_univ_castSucc,
      if_pos (Or.inr (show (Fin.last 11).succ = 12 by rfl)),add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hn : ∀ j : Fin 11, ¬(j.castSucc.succ = (0:Fin 13) ∨ j.castSucc.succ = 12) := by decide +kernel
  rw [if_neg (hn i),
    cellError,lo,hi,reroute]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change (T x-continued θ c x)^2 = (T x-realSignal θ i.castSucc.succ x)^2
  rw [continued_eq hc (i:=i.castSucc.succ) hx,local_eq]

theorem Compared.internal (a : Compared T θ c u) (ht : T ∈ classical.canonical) :
    Internal T θ (moves θ c) := by
  refine ⟨a.smooth,?_⟩
  rw [←interior_identity ht a.valid]
  exact a.error

theorem Compared.interior (a : Compared T θ c u) (ht : T ∈ classical.canonical) :
    ∀ i : Fin 13, Inner i → ∀ x ∈ Ioo (c i.castSucc) (c i.succ),
      |T x-phaseCenter θ i| < 0.45 ∧
      ∀ y ∈ Ioo (c i.castSucc) (c i.succ), |T x-T y| < 0.42 := by
  intro i hi' x hx
  have hh : Ioo (c i.castSucc) (c i.succ) = Ioo (lo θ (moves θ c) i) (hi θ (moves θ c) i) :=
    by rw [lo,hi,reroute]
  rw [hh] at hx ⊢
  have hb := a.internal ht
  exact ⟨(branch_limit ht a.box hb hi' hx).2.trans (by norm_num),
    fun _ hy => (interior_diameter ht a.box hb hi' hx hy).trans_lt (by norm_num)⟩
end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

-- V14NewReachProfiles ac8a1c9e0e61130a150b89c54ec8ded50fabf4c5a22a1a8439adfae6713f3292
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open V13.FixedPath Central Reference Outer.Debit Outer.Rows.Thirteen InlineTransfer Rebase
set_option maxHeartbeats 10800000
set_option maxRecDepth 24000
set_option Elab.async false
variable {θ x : ℝ} {c : Cut → ℝ} {T : ℝ → ℝ} {u : Bool → ℝ}

def fifth (s : Bool) (θ x : ℝ) := if s then realSignal θ 11 x else -realSignal θ 1 (-x)

theorem signal_cont (θ : ℝ) (i : Fin 13) : Continuous (realSignal θ i) := by
  have h := real_continuous θ (0:Fin 14 → ℝ) i
  have e : raised θ (0:Fin 14 → ℝ) i = realSignal θ i := by funext z;simp [raised,lifted]
  rwa [e] at h

theorem fifth_cont (s : Bool) (θ : ℝ) : Continuous (fifth s θ) := by
  cases s
  · exact ((signal_cont θ 1).comp continuous_neg).neg
  exact signal_cont θ 11

theorem Compared.form (d : Compared T θ c u) (x : ℝ) :
    edge false θ x = -realSignal θ 0 (-x) ∧ edge true θ x = realSignal θ 12 x := by
  rw [←local_eq,←local_eq]
  exact edges (d.phase.trans (by norm_num)) x

theorem Compared.edge_cont (d : Compared T θ c u) (s : Bool) : Continuous (edge s θ) := by
  cases s
  · rw [show edge false θ = fun x => -realSignal θ 0 (-x) from funext fun x => (d.form x).1]
    exact ((signal_cont θ 0).comp continuous_neg).neg
  rw [show edge true θ = realSignal θ 12 from funext fun x => (d.form x).2]
  exact signal_cont θ 12

theorem Compared.zone (d : Compared T θ c u) (k : Fin 4)
    (hx : x ∈ Ioo (c (LiftCost.row k).castSucc) (c (LiftCost.row k).succ)) :
    |realSignal θ (LiftCost.row k) x-continuationAt k x| ≤ 1.2e-7 := by
  have hθ : |θ-Outer.Debit.phase| ≤ 3.45e-8 := d.phase
  have hh (j : Fin 14) : |c j-refcut Outer.Debit.phase j| ≤ 0.0021 := by
    have hm : |refcut θ j-refcut Outer.Debit.phase j| ≤ 1.34*|θ-Outer.Debit.phase| :=
      (Outer.Debit.Align.movement (hθ.trans (by norm_num)) j 0).1
    have hd : |c j-refcut θ j| ≤ 0.00189 := d.cuts j
    linarith only [hm,hd,hθ,abs_sub_le (c j) (refcut θ j) (refcut Outer.Debit.phase j)]
  rw [←local_eq]
  apply zone_error hθ
  · linarith only [(abs_le.mp (hh (LiftCost.row k).castSucc)).1,hx.1]
  linarith only [(abs_le.mp (hh (LiftCost.row k).succ)).2,hx.2]

theorem Compared.fifth_transfer (d : Compared T θ c u) (s : Bool)
    (hx : x ∈ Ioo (previous s c) (position s c)) :
    |fifth s θ x-continued94 pc5 x| ≤ 1.2e-7 := by
  cases s
  · change x ∈ Ioo (-c 2) (-c 1) at hx
    have hh : -x ∈ Ioo (c 1) (c 2) := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    have h := d.zone 1 hh
    change |realSignal θ 1 (-x)-(((-1:ℤ):ℝ)*continued94 pc5 (((-1:ℤ):ℝ)* -x))| ≤ _ at h
    rw [Int.cast_neg,Int.cast_one,neg_one_mul,neg_one_mul,neg_neg] at h
    change |-realSignal θ 1 (-x)-continued94 pc5 x| ≤ _
    rwa [←abs_neg,neg_sub,sub_neg_eq_add,add_comm,←sub_neg_eq_add]
  have h := d.zone 2 hx
  change |realSignal θ 11 x-((1:ℤ):ℝ)*continued94 pc5 (((1:ℤ):ℝ)*x)| ≤ _ at h
  rw [Int.cast_one,one_mul,one_mul] at h
  exact h

theorem Compared.at_edge (d : Compared T θ c u) (s : Bool)
    (hx : x ∈ Ioo (position s c) 49.4) :
    |edge s θ x-continued94 pc6 x| ≤ 1.2e-7 ∧ edge s θ x ∈ Icc 44.49 45.20 := by
  have hs (i : Fin 13) (z : ℝ) (hz : z ∈ Ioo (c i.castSucc) (c i.succ)) :
      |realSignal θ i z-phaseCenter θ i| ≤ 0.168 := by
    have he : z ∈ Icc (lo θ (moves θ c) i) (hi θ (moves θ c) i) := by
      rw [lo,hi,reroute]
      exact Ioo_subset_Icc_self hz
    exact profile_deviation d.box.small
      ((extension_size d.box.small d.box.smallV he).trans (by norm_num)) i
  obtain ⟨hl,hr⟩ := tip_centers d.box
  cases s
  · change x ∈ Ioo (-c 1) 49.4 at hx
    have hh : -x ∈ Ioo (c 0) (c 1) :=
      ⟨by rw [d.moved.1];linarith only [hx.2],by linarith only [hx.1]⟩
    rw [(d.form x).1]
    constructor
    · have h := d.zone 0 hh
      change |realSignal θ 0 (-x)-(((-1:ℤ):ℝ)*continued94 pc6 (((-1:ℤ):ℝ)* -x))| ≤ _ at h
      rw [Int.cast_neg,Int.cast_one,neg_one_mul,neg_one_mul,neg_neg] at h
      rwa [←abs_neg,neg_sub,sub_neg_eq_add,add_comm,←sub_neg_eq_add]
    have hj := abs_le.mp (hs 0 _ hh)
    constructor <;> linarith only [hj.1,hj.2,hl.1,hl.2]
  have hh : x ∈ Ioo (c 12) (c 13) := ⟨hx.1,by rw [d.moved.2.1];exact hx.2⟩
  rw [(d.form x).2]
  constructor
  · have h := d.zone 3 hh
    change |realSignal θ 12 x-((1:ℤ):ℝ)*continued94 pc6 (((1:ℤ):ℝ)*x)| ≤ _ at h
    rw [Int.cast_one,one_mul,one_mul] at h
    exact h
  have hj := abs_le.mp (hs 12 _ hh)
  constructor <;> linarith only [hj.1,hj.2,hr.1,hr.2]

end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

-- V14NewReachEnergy 3331ec77716aad6c7542eca5c788703d9429355afda2be63045aa89851435c53
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open V13.FixedPath Central Reference Outer.Debit Outer.Rows.Thirteen InlineTransfer Rebase
set_option maxHeartbeats 8200000
set_option maxRecDepth 24000
set_option Elab.async false
variable {θ x a b r : ℝ} {c : Cut → ℝ} {T P : ℝ → ℝ} {u : Bool → ℝ}

theorem square_lp (ht : T ∈ classical.canonical) (s : Bool) (hp : Continuous P) :
    MemLp (fun x => orient s T x-P x) 2 (classical.source.restrict (Ioc a b)) := by
  have h₀ : Remote.Policy classical (orient s T) (orient s (classical.fit T)) := by
    cases s
    · exact Remote.reflect_policy (Remote.canonical_policy ht)
    exact Remote.canonical_policy ht
  have hu := (memLp_two_iff_integrable_sq h₀.adm.sig.aestronglyMeasurable).mpr
    (signal_moment classical.source_moment.1 h₀.adm).1
  have hv : MemLp P 2 (classical.source.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq hp.measurable.aestronglyMeasurable).mpr
      ((hp.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  exact (hu.restrict _).sub hv

theorem Compared.fifth_energy (d : Compared T θ c u) (ht : T ∈ classical.canonical) (s : Bool) :
    (∫ x in Ioc (previous s c) (position s c),
      (orient s T x-fifth s θ x)^2 ∂classical.source) ≤ (3.65e-10:ℝ)^2 := by
  have he (i : Fin 13) (hi' : Inner i) := energy_cell (d.internal ht) hi'
  cases s
  · have hy := he 1 (by unfold Inner; decide)
    rw [cellError,lo,hi,reroute] at hy
    letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
      classical.Vpos (measure_singleton z)⟩
    refine le_trans (le_of_eq ?_) hy
    change (∫ x in Ioc (-c 2) (-c 1), (-T (-x)- -realSignal θ 1 (-x))^2 ∂classical.source) =
      ∫ x in Ioc (c 1) (c 2), (T x-realSignal θ 1 x)^2 ∂classical.source
    rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    have hm : classical.source.map (fun x => -x) = classical.source := Remote.reflect_map _
    have hs : (fun x : ℝ => -x) ⁻¹' Ioo (c 1) (c 2) = Ioo (-c 2) (-c 1) := by
      ext z
      simp only [mem_preimage,mem_Ioo]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    have hh := setIntegral_map (μ:=classical.source) (g:=fun x => -x)
      (s:=Ioo (c 1) (c 2)) (f:=fun x => (T x-realSignal θ 1 x)^2)
      measurableSet_Ioo ((ht.1.sig.sub (signal_cont θ 1).measurable).pow_const 2).aestronglyMeasurable
      measurable_neg.aemeasurable
    rw [hm,hs] at hh
    rw [hh]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    dsimp
    ring
  have hy := he 11 (by unfold Inner; decide)
  rw [cellError,lo,hi,reroute] at hy
  exact hy

/-- The hypothesis only controls the open interval after the comparison,
    with no condition on the signal selected at a possible jump. -/
theorem Compared.sixth_energy (d : Compared T θ c u) (ht : T ∈ classical.canonical)
    (s : Bool) (hr : r ∈ Icc (48.5:ℝ) 49.4)
    (hpre : ∀ x ∈ Ioo (48.5:ℝ) r, orient s T x ∈ Icc 44.49 45.20) :
    (∫ x in Ioc (position s c) r, (orient s T x-edge s θ x)^2 ∂classical.source) ≤
      (1.70e-10)^2 + 0.71^2*classical.source.real (Ici 48.5) := by
  have hl : position s c ≤ 48.5 := by linarith only [(d.geography s).2.2.2.2]
  have hi (a b : ℝ) : IntegrableOn (fun x => (orient s T x-edge s θ x)^2)
      (Ioc a b) classical.source := (square_lp ht s (d.edge_cont s)).integrable_sq
  rw [←Ioc_union_Ioc_eq_Ioc hl hr.1,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hi _ _) (hi _ _)]
  refine add_le_add (Real.sqrt_le_iff.mp (d.ends s).1).2 ?_
  have hq : IntegrableOn (fun _ => (0.71:ℝ)^2) (Ioc 48.5 r) classical.source :=
    (integrable_const _).integrableOn
  refine le_trans (integral_mono_ae (hi 48.5 r) hq ?_) ?_
  · filter_upwards [Outer.Rows.cell_ae classical 48.5 r] with y hy
    have ht' := hpre y hy
    have hg := (d.at_edge s (x:=y) ⟨hl.trans_lt hy.1,hy.2.trans_le hr.2⟩).2
    have he : |orient s T y-edge s θ y| ≤ 0.71 := by
      rw [abs_le]
      constructor <;> linarith only [ht'.1,ht'.2,hg.1,hg.2]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono (fun _ hy => mem_Ici.mpr hy.1.le)) (sq_nonneg _)

end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

-- V14NewReachMass 5b4e8fe777d06cdb9663306dd1b4c59c36c159a929083ca1a4ee3ce01b18f665
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open V13.FixedPath Central Reference Outer.Debit Outer.Rows.Thirteen InlineTransfer
set_option maxHeartbeats 7200000
set_option maxRecDepth 24000
set_option Elab.async false
variable {θ r : ℝ} {c : Cut → ℝ} {T : ℝ → ℝ} {u : Bool → ℝ}

theorem mass_cap : classical.source.real (Ici 31.9720) ≤ 8.06e-11 := by
  have hh : dens classical 31.972 ≤ 1.0548e-10 :=
    strip_upper (n:=20444175) (m:=75646600000000000)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rw [state_noise]
  apply le_trans (mills67 (by norm_num : (0:ℝ) < 31.9720/5)).2
  unfold series6 series4
  rw [state_bell]
  norm_num at hh ⊢
  linarith only [hh]

theorem cutoff_tail : classical.source.real (Ici 48.5) ≤ 1.52e-22 := by
  rw [state_noise]
  apply le_trans (mills4 (by norm_num : (0:ℝ) < 48.5/5))
  unfold series4
  rw [state_bell]
  have hh := dens485 (p:=classical) rfl
  norm_num at hh ⊢
  linarith only [hh]

/-- No information on the law beyond the putative exit is needed. -/
theorem Compared.packet_masses (d : Compared T θ c u) (s : Bool) (hr : 48.5 ≤ r) :
    classical.source.real (Ico (previous s c) (position s c)) ∈
      Icc (8.05e-11:ℝ) 8.06e-11 ∧
    3.378e-16 ≤ classical.source.real (Ico (position s c) r) := by
  obtain ⟨hx,hy⟩ := (d.geography s).2.2
  have ha : previous s c ∈ Icc (31.9720:ℝ) 31.9722 :=
    Icc_subset_Icc (by norm_num) (by norm_num) hx
  have hb : position s c ∈ Icc (40.3696:ℝ) 40.3738 :=
    Icc_subset_Icc (by norm_num) (by norm_num) hy
  have hm : Antitone (fun t => classical.source.real (Ici t)) :=
    fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  refine ⟨⟨(two_cells ha hb).1,le_trans (measureReal_mono
    (fun _ hz => mem_Ici.mpr (ha.1.trans hz.1))) mass_cap⟩,?_⟩
  rw [subtract_mass (by linarith only [hb.2,hr] : position s c ≤ r)]
  linarith only [tail_floors.2,hm hb.2,hm hr,cutoff_tail]

theorem normalization₅ {m : ℝ} (hm : m ∈ Icc (8.05e-11:ℝ) 8.06e-11) :
    3.65e-10+1.2e-7*Real.sqrt m < 6e-10 ∧
    1.2e-7+Real.sqrt ((3.65e-10)^2/m) < 0.00007 := by
  have h₁ : Real.sqrt m ≤ 9e-6 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hm.2]⟩
  have h₂ : Real.sqrt ((3.65e-10)^2/m) ≤ 0.000041 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,(div_le_iff₀ (by linarith only [hm.1] : 0 < m)).mpr ?_⟩
    linarith only [hm.1]
  constructor <;> linarith only [h₁,h₂]

theorem normalization₆ {m : ℝ} (hm : 3.378e-16 ≤ m) :
    1.2e-7+Real.sqrt (((1.70e-10)^2+0.71^2*classical.source.real (Ici 48.5))/m) < 0.009262 := by
  have hh : Real.sqrt (((1.70e-10)^2+0.71^2*classical.source.real (Ici 48.5))/m) ≤ 0.0092618 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,(div_le_iff₀ (by linarith only [hm] : 0 < m)).mpr ?_⟩
    linarith only [hm,cutoff_tail]
  linarith only [hh]

end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

-- V14NewReachRMS 493bf13f607d4e43c6853c7e7cbbf0523ee015b42af1512b45879e59297494f7
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open V13.FixedPath Central Reference Outer.Debit Outer.Rows.Thirteen InlineTransfer Rebase
set_option maxHeartbeats 9200000
set_option maxRecDepth 24000
set_option Elab.async false
variable {θ x a b r w : ℝ} {c : Cut → ℝ} {T P : ℝ → ℝ} {u : Bool → ℝ} {p : Piece}

theorem nominal_cont (p : Piece) : Continuous (continued94 p) := by
  have hh (xs : List ℝ) (j : ℕ) : Continuous (fun z => Outer.evaluate z id j xs) := by
    induction xs generalizing j with
    | nil => exact continuous_const
    | cons d ds ih => exact ((Outer.Rows.Thirteen.cheb_cont j).mul continuous_const).add (ih (j+1))
  exact (hh p.2.2 0).comp (show Continuous (fun x => (2*x-p.1-p.2.1)/(p.2.1-p.1)) by fun_prop)

def segment (a b : ℝ) := ProbabilityTheory.cond classical.source (Ioo a b)

theorem segment_integral (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x, f x ∂segment a b) = (∫ x in Ioc a b, f x ∂classical.source)/
      classical.source.real (Ico a b) := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  rw [segment,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ←Measure.real,measureReal_congr Ioo_ae_eq_Ico,integral_Ioc_eq_integral_Ioo,div_eq_inv_mul]

theorem segment_rms (ht : T ∈ classical.canonical) (s : Bool)
    (hp : Continuous P) (hm : 0 < classical.source.real (Ico a b))
    (he : (∫ x in Ioc a b, (orient s T x-P x)^2 ∂classical.source) ≤ w)
    (htransfer : ∀ x ∈ Ioo a b, |P x-continued94 p x| ≤ 1.2e-7) :
    Real.sqrt (∫ x in Ioc a b, (orient s T x-continued94 p x)^2 ∂classical.source) ≤
        Real.sqrt w+1.2e-7*Real.sqrt (classical.source.real (Ico a b)) ∧
    Real.sqrt (∫ x, (orient s T x-continued94 p x)^2 ∂segment a b) ≤
        1.2e-7+Real.sqrt (w/classical.source.real (Ico a b)) := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have hdiff : Continuous (fun x => P x-continued94 p x) := hp.sub (nominal_cont p)
  have hs : MemLp (fun x => P x-continued94 p x) 2 (classical.source.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq hdiff.measurable.aestronglyMeasurable).mpr
      ((hdiff.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have h := V13.Tail.rms_triangle (f:=orient s T) (g:=P) (h:=continued94 p)
    (square_lp ht s hp) hs
  have h₁ : Real.sqrt (∫ x in Ioc a b, (P x-continued94 p x)^2 ∂classical.source) ≤
      1.2e-7*Real.sqrt (classical.source.real (Ico a b)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hm.le]
    have hi : IntegrableOn (fun _ => (1.2e-7:ℝ)^2) (Ioc a b) classical.source :=
      (integrable_const _).integrableOn
    refine le_trans (integral_mono_ae hs.integrable_sq hi ?_) ?_
    · filter_upwards [Outer.Rows.cell_ae classical a b] with y hy
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (htransfer y hy) 2
    rw [setIntegral_const,smul_eq_mul,mul_comm,measureReal_congr Ico_ae_eq_Ioc]
  have h₂ := h.trans (add_le_add (Real.sqrt_le_sqrt he) h₁)
  refine ⟨h₂,?_⟩
  rw [segment_integral,Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _),
      Real.sqrt_div (le_trans (integral_nonneg fun _ => sq_nonneg _) he),
      div_le_iff₀ (Real.sqrt_pos.mpr hm),add_mul,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm).ne', add_comm]
  exact h₂

theorem Compared.fifth_rms (d : Compared T θ c u) (ht : T ∈ classical.canonical) (s : Bool) :
    Real.sqrt (∫ x in Ioo (previous s c) (position s c),
      (orient s T x-continued94 pc5 x)^2 ∂classical.source) < 6e-10 ∧
    Real.sqrt (∫ x, (orient s T x-continued94 pc5 x)^2
      ∂segment (previous s c) (position s c)) < 0.00007 := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have hm := (d.packet_masses s (r:=48.5) le_rfl).1
  have hh := segment_rms ht s (fifth_cont s θ) (lt_of_lt_of_le (by norm_num) hm.1)
    (d.fifth_energy ht s) (p:=pc5) (fun _ hx => d.fifth_transfer s hx)
  rw [integral_Ioc_eq_integral_Ioo,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3.65e-10)] at hh
  exact ⟨hh.1.trans_lt (normalization₅ hm).1,hh.2.trans_lt (normalization₅ hm).2⟩

theorem Compared.sixth_rms (d : Compared T θ c u) (ht : T ∈ classical.canonical)
    (s : Bool) (hr : r ∈ Icc (48.5:ℝ) 49.4)
    (hpre : ∀ x ∈ Ioo (48.5:ℝ) r, orient s T x ∈ Icc 44.49 45.20) :
    Real.sqrt (∫ x, (orient s T x-continued94 pc6 x)^2 ∂segment (position s c) r) < 0.009262 := by
  have hm := (d.packet_masses s hr.1).2
  have hh := segment_rms ht s (d.edge_cont s) (lt_of_lt_of_le (by norm_num) hm)
    (d.sixth_energy ht s hr hpre) (p:=pc6)
      (fun y hy => (d.at_edge s (x:=y) ⟨hy.1,hy.2.trans_le hr.2⟩).1)
  exact hh.2.trans_lt (normalization₆ hm)

end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

-- V14NewActionsClose b85bb9fe6cef81ae05509299e19d8fa54db0b2372da45e86f5b955e2b87ce2d8
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
set_option maxHeartbeats 9000000
set_option maxRecDepth 21000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T U S h : ℝ → ℝ} {θ r v : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

def PacketInputs (T : ℝ → ℝ) (c : Fin 14 → ℝ) (s : Bool) (r : ℝ) : Prop :=
  Real.sqrt (∫ x, (orient s T x-continued94 pc5 x)^2
    ∂segment (previous s c) (Outer.Debit.position s c)) < 0.00007 ∧
  Real.sqrt (∫ x, (orient s T x-continued94 pc6 x)^2
    ∂segment (Outer.Debit.position s c) r) < 0.009262

theorem packet_inputs (ht : T ∈ classical.canonical) (ha : Compared T θ c u) (s : Bool)
    (hr : r ∈ Icc (48.5:ℝ) 49.4)
    (hp : ∀ x ∈ Ioo (Outer.Debit.position s c) r, orient s T x ∈ Icc (u s) (u s+0.50)) :
    PacketInputs T c s r := by
  refine ⟨(ha.fifth_rms ht s).2,ha.sixth_rms ht s hr ?_⟩
  intro x hx
  have h := hp x ⟨by linarith only [(ha.geography s).2.2.2.2,hx.1],hx.2⟩
  have hu := (ha.ends s).2
  exact ⟨hu.1.trans h.1,by linarith only [h.2,hu.2]⟩

/-- The same two finite sum tests over the receiver of a canonical
    representative serve both rays and every possible exit in [48.5,49.4]. -/
def RayTests : Prop :=
  ∀ T ∈ classical.canonical, ∀ θ c u, Compared T θ c u →
    ∀ s U, U ∈ classical.canonical → orient s T =ᵐ[classical.source] U →
    ∀ r v, PacketInputs T c s r →
    (ClosedExit (orient s T) (classical.fit (orient s T)) (Outer.Debit.position s c) (u s) r v ∨
      ClosedExit U (classical.fit U) (Outer.Debit.position s c) (u s) r v) →
    Trial.Price U ∧ (v ∈ Ioo (52.63:ℝ) 54.25 → PriceMesh U v)

theorem reject_long {A : ℝ → ℝ} {q w : ℝ} (hu : U ∈ classical.canonical)
    (e : ClosedExit A (classical.fit U) q w r v)
    (hi : Incumbent (classical.fit U)) (hl : 52.63 < v)
    (hm : v ∈ Ioo (52.63:ℝ) 54.25 → PriceMesh U v) : False := by
  have hh : row 0.04 (R (classical.fit U)) r v < 0.9408 := by
    linarith only [row_ceiling_closed e hi e.where_at.2]
  have hv : v < 54.25 := by
    have hr : 0 ≤ R (classical.fit U) v := integral_nonneg fun _ => sq_nonneg _
    unfold row at hh
    apply lt_of_not_ge
    intro h
    linarith only [hr,hh,pow_le_pow_left₀ (show (0:ℝ) ≤ 54.25-49.4 by norm_num)
      (sub_le_sub h e.where_at.2) 2]
  have h' : |v| ≤ 54.3 := abs_le.mpr ⟨by linarith only [hl],by linarith only [hv]⟩
  exact not_le_of_gt hh (mesh_price hu h' hl.le e.where_at.2 e.best (hm ⟨hl,hv⟩))

theorem trial_to_local (ht : T ∈ classical.canonical) (a : Earlier T θ c u)
    (m : Middle T c) (hc : RayTests) : LocalData T θ c u := by
  have hg := pre_exit ht a m
  let b := a.region ht
  have h (s : Bool) (r v : ℝ) (e : Exit (orient s T) (classical.fit (orient s T))
      (Outer.Debit.position s c) (u s) r v) : False := by
    obtain ⟨U,hu,he⟩ : ∃ U ∈ classical.canonical, orient s T =ᵐ[classical.source] U := by
      cases s
      · exact reflect_rep ht
      exact ⟨T,ht,.rfl⟩
    have hf : classical.fit U = classical.fit (orient s T) := congrArg post (Measure.map_congr he.symm)
    have eb : ClosedExit (orient s T) (classical.fit (orient s T))
        (Outer.Debit.position s c) (u s) r v :=
      ⟨⟨e.where_at.1,e.where_at.2.le⟩,e.high,e.best,e.before,e.after⟩
    have hp := packet_inputs ht hg s eb.where_at eb.before
    obtain ⟨hi',hm⟩ := hc T ht θ c u hg s U hu he r v hp (.inl eb)
    have hi := Trial.incumbent hu hi'
    have hib : Incumbent (classical.fit (orient s T)) := by rwa [←hf]
    have hs := seeds b a.bound47 s
    obtain ⟨hl,hu',_⟩ := (b.reach a.bound47 a.bound485).2.2.2 s
    have hs' : Start (orient s T) (Outer.Debit.position s c) (u s) :=
      ⟨⟨by linarith only [hl.1],by linarith only [hl.2]⟩,Ioo_subset_Icc_self hu',
        hs.lower,hs.gap,hs.early⟩
    have hb : Best (orient s T) (classical.fit (orient s T)) := by
      cases s
      · have hf' := (best_of_canonical ht).flip
        rw [←reflect_fit classical ht.1.sig] at hf'
        exact hf'
      exact best_of_canonical ht
    have ha : Measurable (orient s T) := by
      cases s
      · exact (ht.1.sig.comp measurable_neg).neg
      exact ht.1.sig
    have hv := (long_only ha hs' hb e hib).1
    rw [←hf] at eb
    exact reject_long hu eb hi hv hm
  exact ⟨a,m,fun s r v e => (h s r v e).elim,fun s r v e => (h s r v e).elim⟩

theorem clear_boundary (ht : T ∈ classical.canonical) (a : LocalData T θ c u)
    (ha : RayTests) (s : Bool) : mirror s 49.4 ∉ Gain.jumps T := by
  intro hh
  obtain ⟨U,hu,he,hj⟩ := choose_endpoint ht s hh
  obtain ⟨hs,_,e⟩ := candidate ht a s hu he hj
  have hg := pre_exit ht a.start a.regular
  have hp := packet_inputs ht hg s e.where_at (outer_band ht a s).band
  obtain ⟨hi₀,hc⟩ := ha T ht θ c u hg s U hu he _ _ hp (.inr e)
  have hi := Trial.incumbent hu hi₀
  exact reject_long hu e hi (filter_edge hu hs e hi).1 hc


/-- Covers the inputs *before* testing any first exit. No local-data
    witness, incumbent inequality, excluded endpoint, or BandBounds field. -/
def PriorCover : Prop :=
  ∀ S ∈ classical.canonical, ∃ T ∈ classical.canonical,
    (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
    ∃ θ c u, Earlier T θ c u ∧ Middle T c ∧ allInclusions θ (moves θ c) ∧
      (radius T θ (moves θ c) ≤ 4.276e-11 → TwoPass.comparisons T SplitTotals.row1) ∧
      (radius T θ (moves θ c) ≤ 3.263e-12 → TwoPass.comparisons T SplitTotals.row2)

theorem cover_of_tests (h : PriorCover) (hc : RayTests) : Joint.Cover := by
  intro S hs
  obtain ⟨T,ht,he,θ,c,u,a,m,n,f,g⟩ := h S hs
  exact ⟨T,ht,he,θ,c,u,trial_to_local ht a m hc,n,f,g⟩

def ClosedSix (T : ℝ → ℝ) (d : Fin 12 → ℝ) : Prop :=
  FirstSix T d ∧ ∀ s x, (mirror s x ∈ Gain.jumps T ∧ x ∈ Ioc (0:ℝ) 49.4) ↔ x ∈ range (location d s)

theorem closed_of_clear (h : OpenSix T d) (hf : ∀ s, mirror s 49.4 ∉ Gain.jumps T) :
    ClosedSix T d := by
  refine ⟨h.1,?_⟩
  intro s x
  rw [←h.2 s x]
  constructor
  · rintro ⟨hj,hl,hu⟩
    refine ⟨hj,hl,lt_of_le_of_ne hu ?_⟩
    rintro rfl
    exact hf s hj
  exact fun hh => ⟨hh.1,hh.2.1,hh.2.2.le⟩

theorem closed_rev (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (hr : ClosedSix T d) : ClosedSix U (reversed d) := by
  refine ⟨first_rev ht hu he hr.1,?_⟩
  intro s x
  have h : location (reversed d) s = location d (!s) := funext (location_rev d s)
  have hn : -mirror s x = mirror (!s) x := by cases s <;> simp [mirror]
  rw [h,jump_reflect ht hu he,hn]
  exact hr.2 (!s) x

theorem exact_count (h : ClosedSix T d) (s : Bool) :
    Set.ncard {x : ℝ | mirror s x ∈ Gain.jumps T ∧ x ∈ Ioc (0:ℝ) 49.4} = 6 := by
  have he : {x : ℝ | mirror s x ∈ Gain.jumps T ∧ x ∈ Ioc (0:ℝ) 49.4} =
      range (location d s) := Set.ext (h.2 s)
  rw [he,← Set.image_univ,Set.InjOn.ncard_image (h.1.1 s).1.injective.injOn,Set.ncard_univ]
  simp


end Wits.Gaussian.V14.Inward.Jumps

end
end

-- V14NewFeesNodesClosed 673c04315edb19d264355d33c26db0ffba85e010ac4fc45073961e69d1175376
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 24000
set_option maxHeartbeats 6800000
set_option Elab.async false
open V13.FixedPath V11 V13.Flow Phase.Ellipse Inward.Reach.NodeBudget
namespace Phase.Hessian.Tight

/-- A deterministic choice of center for the residual. The numerical
checks also allow any alternate fixed centers on the 125 grid. -/
def centered (n : ℤ) :=
  let y := grid125 n
  let p := densityBox y
  let N := Box.sum Finset.univ fun j => (weightBox y j).times (distBox y j)
  (N.lo+N.hi)/(p.lo+p.hi)

def Enclosed (b : Box) (p : Parts) : Prop :=
  below p ≤ b.lo*matrixUnit ∧ b.hi*matrixUnit ≤ above p

theorem Enclosed.sound {b : Box} {p : Parts} {u : ℝ} (h : Enclosed b p) (hu : b.Holds u) :
    bounds p (u*matrixUnit) :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hu.1 unit_positive.le),
    (mul_le_mul_of_nonneg_right hu.2 unit_positive.le).trans h.2⟩

/-- Only constant endpoint comparisons. There is no parameter for a law,
phase, evaluation time, observation function, or displaced source. -/
structure EndpointTests (c : ℤ → ℝ) (p : Columns) : Prop where
  nodes : ∀ i j k, Enclosed (gradient c i j k) (p.gradient i j k)
  seams : ∀ k l, Enclosed (cutColumn c k l) (p.seam k l)

variable {θ : ℝ} {v w : Fin 14 → ℝ} {c : ℤ → ℝ} {p : Columns}

theorem EndpointTests.columns (h : EndpointTests c p) (ht : |θ-pinned| ≤ 0.000000035)
    (hw : ∀ i, |w i| ≤ 0.002) (he : Inputs θ v w) (hf : Inputs θ w w) :
    RawCover θ v w p :=
  ⟨fun i j k => (h.nodes i j k).sound (gradient_mem hf he c i j k),
   fun k l => (h.seams k l).sound (cut_mem hf ht hw c k l)⟩

/-- The certificate consists of 6,864 gradient pairs, 121 cut pairs,
66 symmetric Gram checks and the 242 ordered cross comparisons. -/
def Numeric : Prop := ∃ c p, EndpointTests c p ∧ TriangularChecks p.padded.book

theorem Numeric.cover (h : Numeric) (b : Inward.Reach.Box θ v) (av : Inward.Reach.NodeBudget.Admissible v) :
    ColumnTests θ v := by
  obtain ⟨d,p,g,m⟩ := h
  intro x hx a ha
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans hx.2⟩
  have hr := g.columns b.small (along_small b.smallV ha')
    (path_inputs b av hx ha') (path_inputs b av ha' ha')
  exact ⟨p.padded,hr.pad,m⟩

theorem Numeric.nodes (h : Numeric) (b : Inward.Reach.Box θ v) (av : Inward.Reach.NodeBudget.Admissible v) :
    allInclusions θ v :=
  inclusions_of_columns b.small b.smallV b.pin (h.cover b av)

open Inward Inward.Reach Inward.Reach.Joint Remote Reference
theorem Numeric.earlier {T : ℝ → ℝ} {d : Fin 14 → ℝ} {u : Bool → ℝ}
    (h : Numeric) (ht : T ∈ classical.canonical) (e : Earlier T θ d u) :
    allInclusions θ (moves θ d) := by
  obtain ⟨b,r⟩ := input_of_earlier e ht
  exact h.nodes b r

end Phase.Hessian.Tight

namespace Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals

/-- The remaining hypotheses of PriorCover, with the analytic matrix
inclusions removed. Both stopping conditions retain their exact radii. -/
def PriorGeometryAndRows : Prop :=
  ∀ S ∈ classical.canonical, ∃ T ∈ classical.canonical,
    (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
    ∃ θ c u, Earlier T θ c u ∧ Middle T c ∧
      (radius T θ (moves θ c) ≤ 4.276e-11 → TwoPass.comparisons T SplitTotals.row1) ∧
      (radius T θ (moves θ c) ≤ 3.263e-12 → TwoPass.comparisons T SplitTotals.row2)

theorem prior_of_geometry_and_rows (n : Phase.Hessian.Tight.Numeric) (h : PriorGeometryAndRows) :
    PriorCover := by
  intro S hs
  obtain ⟨T,ht,he,θ,c,u,a,m,f,g⟩ := h S hs
  exact ⟨T,ht,he,θ,c,u,a,m,n.earlier ht a,f,g⟩

end Inward.Jumps
end Wits.Gaussian.V14

end
end

-- V14NewFeesNodesLedger 22c07ef71d4504950d9e9c0373a41aac0267a9d90bb37a2cceec586c3515cbfa
section

noncomputable section
namespace Wits.Gaussian.V14
open Phase.Hessian Phase.Hessian.Tight Inward.Jumps
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option Elab.async false

end Wits.Gaussian.V14

end
end

-- V14CP45FromFront 48ade8a6b85174d2149227bb23222786d1fc47968014a14c01391bb28ecbb44f
section

/-!
Link the public front and the private prior. The two exterior estimates
refer to their respective integer rows, including digits beyond the
short decimals used by the scalar two-pass cost bound.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference V13.FixedPath Remote Reach Reach.Joint
open MatrixProof Outer.Debit Allocation SplitTotals RayProof.Midpoint.Compact
open Phase.Hessian.Tight
set_option maxRecDepth 28000
set_option maxHeartbeats 7800000
set_option Elab.async false

end Wits.Gaussian.V14.Inward.Jumps

end
end

-- V14CP48Geometry a2997e708ac9e79b6a716ac9d30e0230f10b783e0f7cb7d5317e1d82ccf53862
section

/-! The hypotheses at the exit are kept explicit. For the geometry-only
formulation the two posterior passes no longer have to be provided. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference V13.FixedPath Remote Reach Reach.Joint
open MatrixProof Outer.Debit Allocation SplitTotals RayProof.Midpoint.Compact
open Phase.Hessian.Tight
set_option maxRecDepth 28000
set_option maxHeartbeats 7800000
set_option Elab.async false
set_option autoImplicit false

theorem rows_of_local
    (h : ∀ S ∈ classical.canonical, ∃ T ∈ classical.canonical,
      (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
        ∃ θ c u, LocalData T θ c u) : PriorGeometryAndRows := by
  intro S hS
  obtain ⟨T,ht,he,θ,c,u,hc⟩ := h S hS
  exact ⟨T,ht,he,θ,c,u,hc.start,hc.regular,listed_at_entry ht hc⟩

theorem rows_iff_before_exit (he : RayTests) :
    PriorGeometryAndRows ↔
      ∀ S ∈ classical.canonical, ∃ T ∈ classical.canonical,
        (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
          ∃ θ c u, Earlier T θ c u ∧ Middle T c := by
  constructor
  · intro h S hS
    obtain ⟨T,ht,hf,θ,c,u,a,m,_⟩ := h S hS
    exact ⟨T,ht,hf,θ,c,u,a,m⟩
  intro h
  refine rows_of_local (fun S hS => ?_)
  obtain ⟨T,ht,hf,θ,c,u,a,m⟩ := h S hS
  exact ⟨T,ht,hf,θ,c,u,trial_to_local ht a m he⟩

end Wits.Gaussian.V14.Inward.Jumps

end
end


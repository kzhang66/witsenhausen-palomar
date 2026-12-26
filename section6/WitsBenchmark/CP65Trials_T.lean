/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP63Shift_T
public import WitsBenchmark.CP64TrialGrid_T
public import WitsBenchmark.CP64Ledger
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

section
/-! The two twelve-cell ranges have different residual constants. Use
    the appropriate pair before deriving each of the two comparison debits. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxHeartbeats 16000000
set_option maxRecDepth 46000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ δ : ℝ} {x : Fin 13 → ℝ} {n : Outer.Rows.Twelve.Panel}

def arcEta (θ : ℝ) := if θ ≤ phase then (1e-12:ℝ) else 3e-12
def arcZeta (θ : ℝ) := if θ ≤ phase then (1e-11:ℝ) else 3e-12

theorem arc_budget (θ : ℝ) :
    4920*arcEta θ^2+(11316*(5e-11)^2+1.35*arcZeta θ)^2/0.004 ≤ 6e-20 := by
  by_cases h : θ ≤ phase <;> norm_num [arcEta,arcZeta,h]

def arc_credit (θ : ℝ) (x : Fin 13 → ℝ) (n : Outer.Rows.Twelve.Panel) :=
  TrialCost.credit classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ))
    (price12 θ) (Fill.Align.portion classical θ x false)
    (Fill.Align.portion classical θ x true) 1.35 (arcZeta θ) (arcEta θ)

theorem original_credit (h : θ ≤ phase) : arc_credit θ x n ↔ credit12 θ x n := by
  simp only [arc_credit,credit12,arcZeta,arcEta,if_pos h]

theorem debit_phase (hθ : 0 ≤ θ) (hmax : θ ≤ 3.356)
    (hc : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hi : arc_credit θ x n) (he : compare12 θ x δ) :
    ∃ w, Fill.pen θ + Switches.energy (Fill.Align.portion classical θ x false)
      (Fill.Align.portion classical θ x true) w < δ := by
  obtain ⟨S,hs,hv⟩ := he
  obtain ⟨_,hd⟩ := Outer.Rows.Twelve.eligible_data hθ hmax hc hs n
  unfold arc_credit at hi
  have hz := TrialCost.costs (by norm_num : (0:ℝ) ≤ 44) hd hi hv
  have hb := hz.bound (I:=classical.optimum) (by norm_num)
    (Outer.Debit.twelve (hs.arc rfl hθ hmax hc n)) (arc_budget θ)
  refine ⟨Outer.Debit.norm classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)) S,?_⟩
  change classical.optimum-classical.optimum+Switches.energy (Fill.Align.portion classical θ x false)
    (Fill.Align.portion classical θ x true)
    (Outer.Debit.norm classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)) S) ≤
    classical.optimum-price12 θ+6e-20+δ at hb
  unfold price12 at hb
  linarith only [hb]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end


end
section
/-! Cost credit directly from the existing variable-grid Gram bound, using
    exactly the open lower time triangle of Moving.Forms. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters MovingPanels Zone Trial
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {m n : ℕ} {P : Panel} {s : Bool} {sel : Fin n → Fin m}
    {C : Fin (m+1) → V13.Flow.Cell} {c v l : Fin n → ℝ} {η ζ L j : ℝ}

/-- The actual nominal value, score, switching cost, newly crossed strip
    and the mixed and terminal forms along the same path. -/
structure PathTests (p : Parameters) (P : Panel) (sel : Fin n → Fin m)
    (c v l : Fin n → ℝ) (C : Fin (m+1) → V13.Flow.Cell) (j η ζ : ℝ) : Prop where
  value : j ≤ V13.Flow.fitted C (dens p) 0.04 0
  gradient : V13.Flow.fieldNorm C (dens p) 0 (V13.Flow.Gfield C (dens p) 0.04 0) ≤ η
  jump : (∑ i, dens p (c i)*(contrast p C sel i)^2) ≤ ζ^2
  strip : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (V13.Flow.left (C i) t)
      (V13.Flow.right (C i) t) \ Icc (V13.Flow.left (C i) 0) (V13.Flow.right (C i) 0),
      |V13.Flow.Gfield C (dens p) 0.04 0 i x| ≤ 5e-11
  gram : Forms p P l v C

theorem contribution_sum (p : Parameters) (c v : Fin n → ℝ) :
    contribution p c v false ^ 2 + contribution p c v true ^ 2 =
    ∑ i, dens p (c i)*(v i)^2 := by
  have h (u : Bool) : 0 ≤ ∑ i : Fin n, if decide (i.val = 0 ∨ i.val+1 = n) = u then
      dens p (c i)*(v i)^2 else 0 := by
    refine Finset.sum_nonneg fun _ _ => ?_
    split
    · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
    exact le_rfl
  rw [contribution,contribution,Real.sq_sqrt (h false),Real.sq_sqrt (h true),
    ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : i.val = 0 ∨ i.val+1 = n <;> simp [he]

theorem PathTests.credit (h : PathTests p P sel c v l C j η ζ)
    (hp : p.σ = 5) (hL : 0 < L) (hz : 0 ≤ ζ)
    (e : Entry n s P 0.90 0.020 0.063 0.008) (b : Box s c v)
    (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, 0.90 * dens p (c i) ≤ l i^2)
    (r : Grid C sel c v) (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L)
    (hh : Controls p c v C) :
    TrialCost.credit p L (signal C (edges C) 1) j (contribution p c v false)
      (contribution p c v true) (dc s) ζ η := by
  have R := canonical_rows hp hL r h₀ h₁
  have q := partition r h₀ h₁
  have I := initial hp hL r q (by norm_num : (0:ℝ) ≤ 5e-11) h.gradient h.jump
    (fun t ht i x hx => h.strip t ht i x (by simpa only [q.left,q.right] using hx))
  let V := total p c v
  let A := error η 5e-11 V
  let M := form (MovingPanels.upper P) (magnitude l v)
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hv : (∑ i, dens p (c i)*(v i)^2) = V^2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))).symm
  have init (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      V13.Flow.fieldNorm C (dens p) t (V13.Flow.Gfield C (dens p) 0.04 0) ≤ A := by
    rw [R.origin t ht]
    refine Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,?_⟩
    apply extended hp b ht hV hv (R.initial 0 (by norm_num)).integrable_sq
      (R.initial t ht).integrable_sq I.err
    filter_upwards [R.off t ht,I.strip t ht] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨hj,hM,hscore⟩ := integrated hp r b hV hv hz I.trace hh init h.gram.1 h.gram.2
  rw [R.cost] at hj
  rw [R.terminal] at hscore
  have hg : max (TrialCost.score p L (signal C (edges C) 1)-A) 0 ≤ Real.sqrt M :=
    max_le (sub_le_iff_le_add'.mpr hscore) (Real.sqrt_nonneg _)
  have hg' := pow_le_pow_left₀ (le_max_right _ _) hg 2
  rw [Real.sq_sqrt hM] at hg'
  have hw := e.weight hl hs v
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num] at hw
  change _ ≤ fittedJ (mu p L) 0.04 (signal C (edges C) 1) at hj
  unfold TrialCost.credit TrialCost.tolerance
  simp only [contribution_sum]
  change j+(0.020*contribution p c v false^2+0.063*contribution p c v true^2+
      (max (TrialCost.score p L (signal C (edges C) 1)-A) 0)^2/0.032)-5.6*A*V-dc s*ζ*V ≤
      fittedJ (mu p L) 0.04 (signal C (edges C) 1)
  have hg'' := div_le_div_of_nonneg_right hg' (by norm_num : (0:ℝ) ≤ 0.032)
  linarith only [h.value,hj,hg'',hw]
end Wits.Gaussian.V14.Outer.Debit.Moving
end


end
section
/-! The terminal signals are equal as functions, including at each cut. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Central Parameters
set_option maxHeartbeats 11000000
set_option maxRecDepth 36000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {m n : ℕ} {sel : Fin n → Fin m} {θ : ℝ}
    {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}

theorem edge_one (a : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ)
    (sel : Fin n → Fin m) (v : Fin n → ℝ) (q : Fin (m+1) → ℝ) (i : Fin (m+2)) :
    edges (state a P t sel v q) 1 i = a i + speed sel v i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change a 0 + 1 * speed sel v 0 = a 0 + speed sel v 0
    rw [one_mul]
  change a j.succ + 1 * speed sel v j.succ = a j.succ + speed sel v j.succ
  rw [one_mul]

theorem edge_exact (a d : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ)
    (hs : Function.Injective sel) (v : Fin n → ℝ) (q : Fin (m+1) → ℝ)
    (hf : ∀ i, v i = d (idx sel i)-a (idx sel i))
    (hz : ∀ i, (∀ j, idx sel j ≠ i) → d i = a i) :
    edges (state a P t sel v q) 1 = d := by
  funext i
  rw [edge_one]
  by_cases h : ∃ j, idx sel j = i
  · obtain ⟨j,rfl⟩ := h
    rw [at_free hs, hf]
    ring
  rw [speed,dif_neg h,add_zero,hz i (not_exists.mp h)]

theorem signal_one (a d : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ)
    (hs : Function.Injective sel) (v : Fin n → ℝ) (q : Fin (m+1) → ℝ)
    (hf : ∀ i, v i = d (idx sel i)-a (idx sel i))
    (hz : ∀ i, (∀ j, idx sel j ≠ i) → d i = a i) :
    let C := state a P t sel v q
    signal C (edges C) 1 = assemble d (fun i y => u a P t i y + q i) := by
  change assemble _ _ = _
  rw [edge_exact a d P t hs v q hf hz]
  apply congrArg (assemble d)
  funext i y
  change u a P t i y + 1 * q i = _
  rw [one_mul]

theorem short_signal (hx : Rows.Twelve.Moved x (Arc.argument θ)) (k : Fin 32) :
    let C := shortTrial k θ (delta12 θ x)
    signal C (edges C) 1 = Rows.Twelve.piecewise k x (Arc.argument θ) := by
  have hs : Function.Injective shortSel := by
    have h : ∀ i j, shortSel i = shortSel j → i = j := by decide +kernel
    exact fun i j => h i j
  refine signal_one (short θ) x Arc.cells (Arc.argument θ) hs (delta12 θ x)
    (fun i => Rows.Twelve.translate k i (delta12 θ x)) ?_ ?_
  · intro i
    rw [show idx shortSel i = Rows.Twelve.free i from
      (by decide +kernel : ∀ j, idx shortSel j = Rows.Twelve.free j) i]
    rfl
  intro i hi
  have h := (by decide +kernel : ∀ l, (∀ j, idx shortSel j ≠ l) →
    Rows.Twelve.radius l = 0) i hi
  have hu := hx.2.2 i
  rw [h,Rows.coord,Int.cast_zero,zero_div] at hu
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)

theorem wide_signal (hc : Rows.Thirteen.Moved c (wide θ)) :
    let C := wideTrial θ (Fill.WideLift.diffcut c θ)
    signal C (edges C) 1 = Fill.WideLift.signal θ c := by
  refine signal_one (wide θ) c Wide13.cells (Wide13.argument θ) long_inj
    (Fill.WideLift.diffcut c θ) (Lift.shift (Fill.WideLift.diffcut c θ)) ?_ ?_
  · intro i
    rw [← long_indices]
    rfl
  intro i hi
  have h := (by decide +kernel : ∀ l, (∀ j, idx longSel j ≠ l) →
    Rows.Thirteen.displacement l = 0) i hi
  have hu := hc.2.2 i
  rw [h,Rows.coord,Int.cast_zero,zero_div] at hu
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)

theorem short_contribution (p : Parameters) (θ : ℝ) (x : Fin 13 → ℝ) (b : Bool) :
    contribution p (shortCuts θ) (delta12 θ x) b = Fill.Align.portion p θ x b := by
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show decide (i.val = 0 ∨ i.val+1 = 8) = Fill.Align.outermost i from
    (by decide +kernel : ∀ j : Fin 8, decide (j.val = 0 ∨ j.val+1 = 8) = Fill.Align.outermost j) i]
  rfl

theorem wide_contribution (p : Parameters) (θ : ℝ) (c : Fin 14 → ℝ) (b : Bool) :
    contribution p (wideCuts θ) (Fill.WideLift.diffcut c θ) b = Fill.WideLift.part p θ c b := by
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show decide (i.val = 0 ∨ i.val+1 = 11) = extreme i from
    (by decide +kernel : ∀ j : Fin 11, decide (j.val = 0 ∨ j.val+1 = 11) = extreme j) i]
  rfl
end Wits.Gaussian.V14.Outer.Debit.Moving.Trial
end


end
section
/-! The only remaining tests for credit are evaluated on the fixed
    twelve- and thirteen-cell families, on one of the covering panels. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
set_option maxHeartbeats 16000000
set_option maxRecDepth 42000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}

def arcTests (θ : ℝ) (x : Fin 13 → ℝ) (k : Fin 32) :=
  PathTests classical (MovingPanels.twelve k) shortSel (shortCuts θ) (delta12 θ x)
    (arcLambda k) (shortTrial k θ (delta12 θ x)) (price12 θ) (arcEta θ) (arcZeta θ)

def wideTests (θ : ℝ) (c : Fin 14 → ℝ) (k : Fin 4) :=
  PathTests classical (MovingPanels.thirteen k) longSel (wideCuts θ) (Fill.WideLift.diffcut c θ)
    (wideLambda k) (wideTrial θ (Fill.WideLift.diffcut c θ))
    (classical.optimum-4.324e-23+1e-7*(θ-phase)^2) 3e-12 3e-12

theorem changed_speed (hc : Fill.Align.Changed c θ) (hθ : |θ-phase| ≤ 0.021) :
    Moving.Long (Fill.WideLift.diffcut c θ) := by
  have key : ∀ i, Outer.Rows.Thirteen.displacement (Outer.Rows.Thirteen.free i) ≤ (Moving.Layer.longSpeed i:ℤ) ∨
      ∃ j, Outer.Rows.Thirteen.free i = Fill.Align.wideCut j ∧ j ≠ 0 ∧ j ≠ 7 ∧ 5 ≤ Moving.Layer.longSpeed i :=
    by decide +kernel
  intro i
  rcases key i with he|⟨j,he,hl,hu,hj⟩
  · have hv : (Outer.Rows.Thirteen.displacement (Outer.Rows.Thirteen.free i):ℝ) ≤ (Moving.Layer.longSpeed i:ℝ) :=
      by exact_mod_cast he
    exact (hc.moved hθ).2.2 (Outer.Rows.Thirteen.free i) |>.trans
      (div_le_div_of_nonneg_right hv (by norm_num))
  have hv : 5 ≤ (Moving.Layer.longSpeed i:ℝ) := by exact_mod_cast hj
  have hx := hc.central hθ j
  rw [Fill.Align.fee,if_neg (not_or.mpr ⟨hl,hu⟩)] at hx
  rw [Fill.WideLift.diffcut,he]
  exact hx.le.trans (by linarith only [hv])

theorem arcTests_credit (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hv : Moving.Short (delta12 θ x)) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32)
    (ha : arcTests θ x k) : arc_credit θ x k := by
  have hp : classical.σ = 5 := rfl
  have hu := arc_scales hp k hl hr
  have hb : Box true (shortCuts θ) (delta12 θ x) := ⟨by decide,fun i => (hu i).1,hv.cap⟩
  obtain ⟨hₗ,hᵣ⟩ := short_range k hl hr
  have ht := short_ends θ
  unfold arcTests at ha
  have H := ha.credit (L:=44) hp (by norm_num) (by unfold arcZeta;split <;> norm_num) (Entry.twelve k) hb
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le)
    (short_grid hₗ hᵣ k hv.cap) ht.1 ht.2 (short_controls hp hv k hl hr)
  rw [short_signal hx k,short_contribution,short_contribution] at H
  exact H

theorem wideTests_credit (hc : Fill.Align.Changed c θ) (hθ : |θ-phase| ≤ 0.021)
    (k : Fin 4) (hl : phase-0.12+0.06*k.val ≤ θ) (hr : θ ≤ phase-0.12+0.06*(k.val+1))
    (ha : wideTests θ c k) : credit13 θ c := by
  have hp : classical.σ = 5 := rfl
  have hu := wide_scales hp k hl hr
  have hv := changed_speed hc hθ
  have hb : Box false (wideCuts θ) (Fill.WideLift.diffcut c θ) :=
    ⟨by decide,fun i => (hu i).1,hv.cap⟩
  have h' : |θ-phase| ≤ 0.12 := hθ.trans (by norm_num)
  have ht := wide_ends θ
  unfold wideTests at ha
  have H := ha.credit (L:=49.4) hp (by norm_num) (by norm_num) (Entry.wide k) hb
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le)
    (wide_grid h' hv.cap) ht.1 ht.2 (wide_controls hp h' hv)
  rw [wide_signal (θ:=θ) (hc.moved hθ),wide_contribution,wide_contribution] at H
  rw [show dc false = 1.5 by norm_num [dc]] at H
  exact H

theorem wide_paths (hθ : |θ-phase| < 0.021) (hc : Fill.Align.Changed c θ)
    (h13 : ∀ k : Fin 4, phase-0.12+0.06*k.val ≤ θ → θ ≤ phase-0.12+0.06*(k.val+1) →
      wideTests θ c k) : credit13 θ c := by
  obtain ⟨k,ha,hb,_⟩ := cover_wide (p:=classical) rfl (hθ.le.trans (by norm_num))
  exact wideTests_credit hc hθ.le k ha hb (h13 k ha hb)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end


end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Central Parameters V13.FixedPath MovingPanels Zone
set_option autoImplicit false
variable {m n : ℕ}
def fixedState (a : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ)
    (sel : Fin n → Fin m) := state a P t sel 0 0

def price12 (p : Parameters) (θ : ℝ) := fittedJ (mu p 44) 0.04
  (assemble (short θ) (u (short θ) Arc.cells (Arc.argument θ)))

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial
end
section
/-! The endpoint identities use integer evaluations of all 13 cuts and
all 132 series of the twelve profiles. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint
set_option maxRecDepth 32000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false

def value : ℕ → List ℤ → ℤ
  | _,[] => 0
  | k,c::C => (-1)^k*c + value (k+1) C

def velocity : ℕ → List ℤ → ℤ
  | _,[] => 0
  | k,c::C => -((-1)^k)*(k:ℤ)^2*c + velocity (k+1) C

def reverseValue (f : List ℤ → ℤ) : ℕ → Polynomial → List ℤ
  | _,[] => []
  | k,c::C => (-1)^k*f c :: reverseValue f (k+1) C

theorem all_cuts : ∀ i : Fin 13, value 0 (cuts i.rev) = -value 0 (cuts i) ∧
    velocity 0 (cuts i.rev) = velocity 0 (cuts i) := by decide +kernel

theorem all_profiles : ∀ i : Fin 12,
    reverseValue (value 0) 0 (cells i.rev) = ((cells i).map (value 0)).map Neg.neg ∧
    reverseValue (velocity 0) 0 (cells i.rev) = (cells i).map (velocity 0) := by decide +kernel

theorem at_minus (k : ℕ) (C : List ℤ) : evaluate (-1) ordinate k C = ordinate (value k C) := by
  induction C generalizing k with
  | nil => simp [evaluate,value,ordinate]
  | cons c C ih =>
    rw [evaluate,value,cheb_mirror,cheb_one,ih]
    unfold ordinate
    push_cast
    ring

theorem auxiliary (k : ℕ) : aux k (-1) = -((-1:ℝ)^k)*k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [aux]
  | one => norm_num [aux]
  | more k h₁ h₂ =>
    rw [aux,h₁,h₂,pow_succ,pow_succ]
    push_cast
    ring

theorem at_rate (k : ℕ) (C : List ℤ) : slope k C (-1) = ordinate (velocity k C) := by
  induction C generalizing k with
  | nil => simp [slope,velocity,ordinate]
  | cons c C ih =>
    rw [slope,velocity,ih,auxiliary]
    unfold ordinate
    push_cast
    ring

def factor : ℝ := (200000000000000000:ℕ)/((329462462351828166:ℕ):ℝ)

theorem at_curve (C : List ℤ) :
    HasDerivAt (fun θ => curve C (argument θ)) (ordinate (velocity 0 C)*factor) 0 := by
  have h := (evaluate_derivative 0 C (argument 0)).comp 0 (rate 0)
  rw [show argument 0 = -1 by norm_num [argument],at_rate] at h
  exact h

theorem at_trial (C : Polynomial) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun θ => evaluate z (evaluate (argument θ) ordinate 0) k C)
      (evaluate z (fun c => ordinate (velocity 0 c)) k C*factor) 0 := by
  induction C generalizing k with
  | nil => simp only [evaluate,zero_mul];exact hasDerivAt_const _ _
  | cons c C ih =>
    simp only [evaluate,add_mul,mul_assoc]
    exact ((at_curve c).const_mul (cheb k z)).add (ih (k+1))

theorem reflected (C : Polynomial) (k : ℕ) (z : ℝ) (f : List ℤ → ℤ) :
    evaluate (-z) (fun c => ordinate (f c)) k C = evaluate z ordinate k (reverseValue f k C) := by
  induction C generalizing k with
  | nil => rfl
  | cons c C ih =>
    rw [reverseValue,evaluate,evaluate,cheb_mirror,ih]
    unfold ordinate
    push_cast
    ring

theorem collected (C : Polynomial) (k : ℕ) (z : ℝ) (f : List ℤ → ℤ) :
    evaluate z (fun c => ordinate (f c)) k C = evaluate z ordinate k (C.map f) := by
  induction C generalizing k with
  | nil => rfl
  | cons c C ih => rw [List.map_cons,evaluate,evaluate,ih]

theorem negated (C : List ℤ) (k : ℕ) (z : ℝ) :
    evaluate z ordinate k (C.map Neg.neg) = -evaluate z ordinate k C := by
  induction C generalizing k with
  | nil => simp [evaluate]
  | cons c C ih =>
    rw [List.map_cons,evaluate,evaluate,ih]
    unfold ordinate
    push_cast
    ring

theorem ends (i : Fin 13) :
    location i.rev (argument 0) = -location i (argument 0) ∧
    deriv (fun θ => location i.rev (argument θ)) 0 =
      deriv (fun θ => location i (argument θ)) 0 := by
  constructor
  · rw [location,location,curve,curve,show argument 0 = -1 by norm_num [argument],
      at_minus,at_minus,(all_cuts i).1]
    simp [ordinate,neg_div]
  exact (at_curve (cuts i.rev)).deriv.trans
    (by rw [(all_cuts i).2];exact (at_curve (cuts i)).deriv.symm)

theorem rows (i : Fin 12) (z : ℝ) :
    trial (cells i.rev) (argument 0) (-z) = -trial (cells i) (argument 0) z ∧
    deriv (fun θ => trial (cells i.rev) (argument θ) (-z)) 0 =
      deriv (fun θ => trial (cells i) (argument θ) z) 0 := by
  unfold trial
  constructor
  · have hh : evaluate (-1) ordinate 0 = fun c => ordinate (value 0 c) := funext (at_minus 0)
    rw [show argument 0 = -1 by norm_num [argument],hh,reflected,(all_profiles i).1,negated,collected]
  rw [(at_trial _ _ _).deriv,(at_trial _ _ _).deriv,reflected,(all_profiles i).2,collected]

end Wits.Gaussian.V14.Outer.Arc.Endpoint

end
end
-- WarmAtOrigin.lean
section
/-! A fixed decoder on the twelve original cells. All physical integrals
are written in local coordinates before differentiating the phase. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {θ : ℝ} {h : ℝ → ℝ}

def C (θ : ℝ) := fixedState (short θ) cells (argument θ) shortSel
def U (θ : ℝ) := assemble (short θ) (u (short θ) cells (argument θ))
def span (i : Fin 12) (θ : ℝ) := (short θ i.succ - short θ i.castSucc)/2
def mid (i : Fin 12) (θ : ℝ) := (short θ i.succ + short θ i.castSucc)/2
def X (i : Fin 12) (θ z : ℝ) := span i θ*z + mid i θ
def V (i : Fin 12) (θ z : ℝ) := trial (cells i) (argument θ) z
def Allowed (θ : ℝ) := ∀ i : Fin 12, 1 < short θ i.succ-short θ i.castSucc

theorem short_cont (i : Fin 13) : ContDiff ℝ 1 (fun θ => short θ i) := by
  have hh (B : List ℤ) (k : ℕ) : ContDiff ℝ 1 (fun t => evaluate t ordinate k B) := by
    induction B generalizing k with
    | nil => exact contDiff_const
    | cons c B ih => exact ((Common.Shell.cheb_smooth k).mul contDiff_const).add (ih (k+1))
  exact (hh (cuts i) 0).comp (show ContDiff ℝ 1 argument by
    unfold argument
    simp only [div_eq_mul_inv]
    exact ((contDiff_const.mul contDiff_id).mul contDiff_const).sub contDiff_const)

theorem nearby : ∀ᶠ θ in 𝓝 (0:ℝ), Allowed θ := by
  unfold Allowed
  rw [eventually_all]
  intro i
  exact (isOpen_lt continuous_const
    ((short_cont i.succ).continuous.sub (short_cont i.castSucc).continuous)).mem_nhds
    (short_width le_rfl (by norm_num) i)

theorem allow_zero : Allowed 0 := nearby.self_of_nhds

theorem valid (hθ : Allowed θ) :
    Grid (C θ) shortSel (fun j => short θ (idx shortSel j)) 0 := by
  have hs : Function.Injective shortSel := by
    have h : ∀ i j, shortSel i = shortSel j → i = j := by decide +kernel
    exact fun i j => h i j
  exact Trial.grid (v:=0) hs (by intro i; norm_num) hθ cells (argument θ) 0

theorem blocks (θ : ℝ) : Moving.Partition 44 (C θ) (fun _ => short θ) := by
  have hz (i : Fin 13) : speed shortSel 0 i = 0 := by rw [speed];split <;> rfl
  refine ⟨fun _ => (short_ends θ).1,fun _ => (short_ends θ).2,?_,?_⟩ <;>
    intro t i <;> simp only [V13.Flow.left,V13.Flow.right,V13.Flow.cut,C,fixedState,state,hz,
      mul_zero,add_zero]

theorem initial (θ : ℝ) : signal (C θ) (fun _ => short θ) 0 = U θ := by
  unfold signal U
  apply congrArg (assemble (short θ))
  funext i y
  simp only [C,fixedState,state,V13.Flow.val,zero_mul,add_zero]

theorem price_law (hθ : Allowed θ) (g : ℝ → ℝ → ℝ)
    (hi : Integrable (fun x => g x (U θ x)) (mu classical 44)) :
    (∫ x, g x (U θ x) ∂mu classical 44) =
      ∑ i : Fin 12, ∫ z in (-1:ℝ)..1,
        span i θ * (g (X i θ z) (V i θ z) * dens classical (X i θ z)) := by
  let F (i : Fin 12) (x : ℝ) := g x (u (short θ) cells (argument θ) i x)
  have hh := Moving.split (valid hθ) (blocks θ) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (fun x => g x (U θ x)) F hi (fun _ _ hx => congrArg (g _) (one_cell (valid hθ)
      (blocks θ) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) hx _))
  rw [hh]
  refine Finset.sum_congr rfl fun i _ => ?_
  let A (x : ℝ) := F i x * dens classical x
  have hn : span i θ ≠ 0 := by unfold span; linarith only [hθ i]
  have hl : span i θ*(-1)+mid i θ = short θ i.castSucc := by unfold span mid; ring
  have hr : span i θ*1+mid i θ = short θ i.succ := by unfold span mid; ring
  have he : (∫ z in (-1:ℝ)..1, span i θ * A (span i θ*z+mid i θ)) =
      ∫ x in short θ i.castSucc..short θ i.succ, A x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add A hn,hl,hr,
      smul_eq_mul,mul_inv_cancel_left₀ hn]
  rw [←(blocks θ).left,←(blocks θ).right]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro z _
  have hh' : 2*(X i θ z-short θ i.castSucc)/(short θ i.succ-short θ i.castSucc)-1 = z := by
    have hne : short θ i.succ-short θ i.castSucc ≠ 0 := by linarith only [hθ i]
    rw [sub_eq_iff_eq_add,div_eq_iff hne]
    unfold X span mid
    ring
  change span i θ * (g (X i θ z) (u (short θ) cells (argument θ) i (X i θ z)) *
    dens classical (X i θ z)) = _
  rw [u,hh']
  rfl

def H := V13.Flow.postAt (C 0) (dens classical) 0

theorem fit : Gaussian.post ((mu classical 44).map (U 0)) = H := by
  have hsig : Measurable (U 0) := meas _ (fun i => (smooth _ _ _ i).continuous)
  have hh := posterior (by norm_num : (0:ℝ)<44) (valid allow_zero) (blocks 0)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) classical
  rw [initial] at hh
  refine Eq.trans ?_ hh
  funext y
  rw [conditional_expectation hsig]
  simp only [V13.FixedPath.post,V13.FixedPath.mass,V13.FixedPath.avg,V13.FixedPath.factor,
    V13.FixedPath.bell,V13.FixedPath.atTime,V13.FixedPath.position,zero_mul,add_zero,sub_zero]

end Wits.Gaussian.V14.Outer.Arc.Endpoint

end
end
-- WarmEven.lean
section
/-! Symmetry of the fitted decoder follows from symmetry of the weighted
nominal rows. It is used only at the zero phase. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false

theorem density_even (x : ℝ) : dens classical (-x) = dens classical x := by
  rw [dens_eq rfl,dens_eq rfl,neg_sq]

theorem symmetry (i : Fin 12) :
    span i.rev 0 = span i 0 ∧ mid i.rev 0 = -mid i 0 := by
  have h₁ : short 0 i.rev.succ = -short 0 i.castSucc := by
    rw [←Fin.rev_castSucc]
    exact (ends i.castSucc).1
  have h₂ : short 0 i.rev.castSucc = -short 0 i.succ := by
    rw [←Fin.rev_succ]
    exact (ends i.succ).1
  unfold span mid
  rw [h₁,h₂]
  constructor <;> ring

theorem mirror_X (i : Fin 12) (z : ℝ) : X i.rev 0 (-z) = -X i 0 z := by
  rw [X,X,(symmetry i).1,(symmetry i).2]
  ring

theorem mirror_V (i : Fin 12) (z : ℝ) : V i.rev 0 (-z) = -V i 0 z :=
  (rows i z).1

theorem mirror_sum (g : Fin 12 → ℝ → ℝ) :
    (∑ i, ∫ z in (-1:ℝ)..1, g i z) = ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, g i.rev (-z) := by
  rw [←Equiv.sum_comp (Fin.revPerm (n:=12)) (fun i => ∫ z in (-1:ℝ)..1, g i z)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫ z in (-1:ℝ)..1, g i.rev z) = _
  rw [intervalIntegral.integral_comp_neg,neg_neg]

theorem expect (F : ℝ → ℝ) (hf : Continuous F) :
    (∫ x, F (U 0 x) ∂mu classical 44) = ∑ i : Fin 12, ∫ z in (-1:ℝ)..1,
      span i 0 * (F (V i 0 z) * dens classical (X i 0 z)) := by
  obtain ⟨_,h⟩ := signal_data classical (by norm_num : (0:ℝ)<44) (C 0)
    (fun _ => short 0) 0
  rw [initial] at h
  exact price_law allow_zero (fun _ => F) (V13.FixedPath.average_integrable h
    (F:=fun w => F w.1) (hf.comp continuous_fst))

theorem symmetric_law (F : ℝ → ℝ) (hf : Continuous F) :
    (∫ x, F (U 0 x) ∂mu classical 44) = ∫ x, F (-U 0 x) ∂mu classical 44 := by
  rw [expect F hf,expect (fun x => F (-x)) (hf.comp continuous_neg)]
  refine (mirror_sum (fun i z => span i 0 * (F (V i 0 z) * dens classical (X i 0 z)))).trans ?_
  simp only [mirror_X,mirror_V,density_even,(fun i => (symmetry i).1)]

theorem odd_fit : Remote.flipLaw H = H := by
  rw [←fit]
  have hsig : Measurable (U 0) := meas _ (fun i => (smooth _ _ _ i).continuous)
  funext y
  rw [Remote.flipLaw,conditional_expectation hsig,conditional_expectation hsig]
  have hn := symmetric_law (fun t => t * V13.Flow.gauss (-y-t)) (by unfold V13.Flow.gauss; fun_prop)
  have hd := symmetric_law (fun t => V13.Flow.gauss (-y-t)) (by unfold V13.Flow.gauss; fun_prop)
  have he (u : ℝ) : V13.Flow.gauss (-y- -u) = V13.Flow.gauss (y-u) := by
    rw [show -y- -u = -(y-u) by ring,V13.Flow.gauss,V13.Flow.gauss,neg_sq]
  simp only [he,neg_mul,integral_neg] at hn hd
  rw [hn,hd,neg_div,neg_neg]

theorem ordered (i : Fin 12) :
    V13.Flow.left (C 0 i) 0 < V13.Flow.right (C 0 i) 0 :=
  (valid allow_zero).ordered 0 (by norm_num) i

theorem positive (x : ℝ) : 0 < dens classical x := gaussianPDFReal_pos _ _ _ classical.Vpos

theorem fit_cont : Continuous H := V13.Flow.posterior_continuous (continuous_dens rfl) positive ordered

theorem fit_bound : ∃ B, ∀ y, |H y| ≤ B := by
  obtain ⟨B,_,hd,hh⟩ := V13.Flow.nearby (C 0) (continuous_dens (p:=classical) rfl) ordered
  exact ⟨B,V13.Flow.receiver_bound (continuous_dens rfl) positive (hh _ (Metric.mem_ball_self hd))⟩

theorem risk_even (y : ℝ) : R H (-y) = R H y := by
  rw [←Remote.reflect_risk fit_cont.measurable,odd_fit]

theorem risk_smooth : ContDiff ℝ 1 (R H) := by
  have he : R H = V13.Flow.rowPrice 0 H 0 := by
    funext v
    rw [translated _ fit_cont.measurable,V13.Flow.rowPrice,zero_mul,zero_add]
    simp only [V13.Flow.gauss_eq]
  have hd := V13.Flow.row_gradient (continuous_dens rfl) positive ordered 0 0
  rw [he,contDiff_one_iff_deriv]
  refine ⟨fun v => (hd v).differentiableAt,?_⟩
  rw [show deriv (V13.Flow.rowPrice 0 H 0) = fun v => 2*V13.Flow.rowSlope 0 H 0 v from
    funext (fun v => (hd v).deriv)]
  apply continuous_const.mul
  refine continuous_iff_continuousAt.mpr (fun v => ?_)
  have h := V13.Flow.continuous_slope (continuous_dens rfl) positive ordered 0 0 v
  exact h.comp (f:=fun w : ℝ => ((0:ℝ),w)) (by fun_prop)

end Wits.Gaussian.V14.Outer.Arc.Endpoint

end
end
-- WarmStation.lean
section
/-! The reflected trajectories have opposite first derivatives in the
coordinates used by an even row cost. This calculation holds at a single
phase and does not impose symmetry on an optimizer. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 22000000
set_option Elab.async false
set_option autoImplicit false

def charge (p : ℝ × ℝ × ℝ) := p.1 * (row 0.04 (R H) p.2.1 p.2.2 * dens classical p.2.1)
def body (i : Fin 12) (θ z : ℝ) := charge (span i θ, X i θ z, V i θ z)
def rateBody (i : Fin 12) (θ z : ℝ) :=
  fderiv ℝ (Function.uncurry (body i)) (θ,z) ((1:ℝ),(0:ℝ))
def bill (θ : ℝ) := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, body i θ z

theorem charge_flip (w x v : ℝ) : charge (w,-x,-v) = charge (w,x,v) := by
  simp only [charge,row,risk_even,density_even]
  ring

theorem charge_smooth : ContDiff ℝ 1 charge := by
  have hr := risk_smooth
  have hf : ContDiff ℝ 1 (dens classical) := by
    rw [show dens classical = fun x => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(x^2)/50)
      from funext (dens_eq rfl)]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_id.pow 2).neg.mul contDiff_const))
  have hx : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => p.2.1) := contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => p.2.2) := contDiff_snd.comp contDiff_snd
  exact contDiff_fst.mul (((contDiff_const.mul ((hv.sub hx).pow 2)).add (hr.comp hv)).mul
    (hf.comp hx))

theorem V_smooth (i : Fin 12) : ContDiff ℝ 1 (Function.uncurry (V i)) := by
  have hh (B : List ℤ) (k : ℕ) : ContDiff ℝ 1 (fun t => evaluate t ordinate k B) := by
    induction B generalizing k with
    | nil => exact contDiff_const
    | cons c B ih => exact ((Common.Shell.cheb_smooth k).mul contDiff_const).add (ih (k+1))
  have ht : ContDiff ℝ 1 (fun p : ℝ × ℝ => argument p.1) := by
    unfold argument
    simp only [div_eq_mul_inv]
    exact ((contDiff_const.mul contDiff_fst).mul contDiff_const).sub contDiff_const
  suffices h : ∀ (B : Polynomial) (k : ℕ), ContDiff ℝ 1
      (fun p : ℝ × ℝ => evaluate p.2 (evaluate (argument p.1) ordinate 0) k B) from h (cells i) 0
  intro B
  induction B with
  | nil => exact fun _ => contDiff_const
  | cons c B ih => exact fun k =>
      (((Common.Shell.cheb_smooth k).comp contDiff_snd).mul ((hh c 0).comp ht)).add (ih (k+1))

theorem body_smooth (i : Fin 12) : ContDiff ℝ 1 (Function.uncurry (body i)) := by
  have hl := (short_cont i.castSucc).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hr := (short_cont i.succ).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ => span i p.1) := by
    simp only [span,div_eq_mul_inv]
    exact (hr.sub hl).mul contDiff_const
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => mid i p.1) := by
    simp only [mid,div_eq_mul_inv]
    exact (hr.add hl).mul contDiff_const
  exact charge_smooth.comp (hs.prodMk (((hs.mul contDiff_snd).add hm).prodMk (V_smooth i)))

theorem body_derivative (i : Fin 12) (θ z : ℝ) :
    HasDerivAt (fun t => body i t z) (rateBody i θ z) θ := by
  have h := ((body_smooth i).differentiable one_ne_zero (θ,z)).hasFDerivAt
  exact h.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ z))

theorem cell_derivative (i : Fin 12) :
    HasDerivAt (fun θ => ∫ z in (-1:ℝ)..1, body i θ z)
      (∫ z in (-1:ℝ)..1, rateBody i 0 z) 0 := by
  have hd : Continuous (Function.uncurry (rateBody i)) :=
    ((body_smooth i).continuous_fderiv (by simpa using le_rfl)).clm_apply continuous_const
  exact V13.Flow.fixed_interval (body_smooth i).continuous hd (body_derivative i) 0 (-1) 1

def slopeCut (i : Fin 13) := deriv (fun θ => short θ i) 0
def slopeSpan (i : Fin 12) := (slopeCut i.succ-slopeCut i.castSucc)/2
def slopeMid (i : Fin 12) := (slopeCut i.succ+slopeCut i.castSucc)/2
def slopeV (i : Fin 12) (z : ℝ) := deriv (fun θ => V i θ z) 0
def direction (i : Fin 12) (z : ℝ) :=
  (slopeSpan i, slopeSpan i*z + slopeMid i, slopeV i z)

theorem cut_rate (i : Fin 13) : HasDerivAt (fun θ => short θ i) (slopeCut i) 0 :=
  ((short_cont i).differentiable (by simpa using le_rfl) 0).hasDerivAt

theorem delta (i : Fin 12) (z : ℝ) :
    HasDerivAt (fun θ => (span i θ,X i θ z,V i θ z)) (direction i z) 0 := by
  have hs : HasDerivAt (span i) (slopeSpan i) 0 :=
    ((cut_rate i.succ).sub (cut_rate i.castSucc)).div_const 2
  have hm : HasDerivAt (mid i) (slopeMid i) 0 :=
    ((cut_rate i.succ).add (cut_rate i.castSucc)).div_const 2
  have hv : HasDerivAt (fun θ => V i θ z) (slopeV i z) 0 :=
    (at_trial (cells i) 0 z).differentiableAt.hasDerivAt
  exact hs.prodMk (((hs.mul_const z).add hm).prodMk hv)

theorem mirror_rates (i : Fin 12) :
    slopeSpan i.rev = -slopeSpan i ∧ slopeMid i.rev = slopeMid i := by
  have h₁ : slopeCut i.rev.succ = slopeCut i.castSucc := by
    rw [←Fin.rev_castSucc]
    exact (ends i.castSucc).2
  have h₂ : slopeCut i.rev.castSucc = slopeCut i.succ := by
    rw [←Fin.rev_succ]
    exact (ends i.succ).2
  unfold slopeSpan slopeMid
  rw [h₁,h₂]
  constructor <;> ring

theorem delta_flip (i : Fin 12) (z : ℝ) :
    HasDerivAt (fun θ => (span i.rev θ,-X i.rev θ (-z),-V i.rev θ (-z)))
      (-direction i z) 0 := by
  have hs : HasDerivAt (span i.rev) (slopeSpan i.rev) 0 :=
    ((cut_rate i.rev.succ).sub (cut_rate i.rev.castSucc)).div_const 2
  have hm : HasDerivAt (mid i.rev) (slopeMid i.rev) 0 :=
    ((cut_rate i.rev.succ).add (cut_rate i.rev.castSucc)).div_const 2
  have hv : HasDerivAt (fun θ => V i.rev θ (-z)) (slopeV i z) 0 := by
    unfold slopeV V
    rw [←(rows i z).2]
    exact (at_trial (cells i.rev) 0 (-z)).differentiableAt.hasDerivAt
  have hg := hs.prodMk ((((hs.mul_const (-z)).add hm).neg).prodMk hv.neg)
  rw [(mirror_rates i).1,(mirror_rates i).2,neg_mul_neg] at hg
  exact hg

theorem opposite (i : Fin 12) (z : ℝ) : rateBody i.rev 0 (-z) = -rateBody i 0 z := by
  have h := (charge_smooth.differentiable (by simpa using le_rfl) (span i 0,X i 0 z,V i 0 z)).hasFDerivAt
  have h₁ := (body_derivative i 0 z).unique (h.comp_hasDerivAt 0 (delta i z))
  have he : (span i.rev 0,-X i.rev 0 (-z),-V i.rev 0 (-z)) = (span i 0,X i 0 z,V i 0 z) := by
    rw [(symmetry i).1,mirror_X,mirror_V,neg_neg,neg_neg]
  rw [h₁,←map_neg]
  apply (body_derivative i.rev 0 (-z)).unique
  rw [←he] at h
  have hh := h.comp_hasDerivAt 0 (delta_flip i z)
  simp only [Function.comp_def,charge_flip] at hh
  rw [he] at hh
  exact hh

theorem flat : HasDerivAt bill 0 0 := by
  have he : (∑ i : Fin 12, ∫ z in (-1:ℝ)..1, rateBody i 0 z) = 0 := by
    have hm := mirror_sum (fun i => rateBody i 0)
    simp only [opposite,intervalIntegral.integral_neg,Finset.sum_neg_distrib] at hm
    linarith only [hm]
  have h := HasDerivAt.sum (u:=Finset.univ)
    (A:=fun i θ => ∫ z in (-1:ℝ)..1, body i θ z) (fun i _ => cell_derivative i)
  rw [he] at h
  exact h

end Wits.Gaussian.V14.Outer.Arc.Endpoint

end
end
-- WarmZeroCut.lean
section
/-! Holding the decoder fixed supplies a differentiable upper comparison
touching the fitted price at the zero phase. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

theorem valid_decoder (θ : ℝ) : Admissible (mu classical 44) (U θ) H := by
  obtain ⟨M,h⟩ := signal_data classical (by norm_num : (0:ℝ)<44) (C θ)
    (fun _ => short θ) 0
  rw [initial] at h
  have hx : ∀ᵐ x ∂mu classical 44, |x| ≤ 44 := by
    filter_upwards [ae_restrict_mem (μ:=classical.source)
      (measurableSet_Icc (a:=(-44:ℝ)) (b:=44))] with x ha
    exact abs_le.mpr ha
  obtain ⟨B,hB⟩ := fit_bound
  refine ⟨h.first,fit_cont.measurable,?_,finite_estimation (B:=max M B)
    h.first fit_cont.measurable (h.bounds.mono fun _ hh => hh.1.trans (le_max_left _ _))
    (fun y => (hB y).trans (le_max_right _ _))⟩
  exact V13.FixedPath.average_integrable (effort_data h (by norm_num) hx)
    (F:=fun w => w.1^2) (by fun_prop)

theorem frozen {θ : ℝ} (hθ : Allowed θ) :
    J (mu classical 44) 0.04 (U θ) H = bill θ := by
  have hs := valid_decoder θ
  rw [finite_J_row hs]
  exact price_law hθ (row 0.04 (R H))
    ((hs.effort.const_mul 0.04).add hs.est.integral_prod_left)

theorem touch : price12 classical 0 = bill 0 := by
  rw [←frozen allow_zero,←fit]
  rfl

theorem above {θ : ℝ} (hθ : Allowed θ) : price12 classical θ ≤ bill θ := by
  rw [←frozen hθ]
  exact finite_refit (restricted classical (by norm_num : (0:ℝ)<44)) (valid_decoder θ) _

theorem origin_price : deriv (price12 classical) 0 = 0 := by
  by_cases h : DifferentiableAt ℝ (price12 classical) 0
  · have hm : IsLocalMax (fun t => price12 classical t - bill t) 0 := by
      change ∀ᶠ t in 𝓝 (0:ℝ), price12 classical t - bill t ≤ price12 classical 0 - bill 0
      rw [touch,sub_self]
      exact nearby.mono fun _ ht => sub_nonpos.mpr (above ht)
    simpa only [sub_zero] using hm.hasDerivAt_eq_zero (h.hasDerivAt.sub flat)
  exact deriv_zero_of_not_differentiableAt h

end Wits.Gaussian.V14.Outer.Arc.Endpoint

end
end


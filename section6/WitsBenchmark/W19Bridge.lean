/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E19Score_M
public import WitsBenchmark.W19Good

@[expose] public section

/-! The panel data of the project's cells, and the row quantities (mean, columns, ends, speeds)
of the project's score written with them. On the cluster: `BridgeStubScore` is `V14NewGramAbstractScan`. -/
namespace W19.Bridge
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian (Parameters)
open Wits.Gaussian.V13.Flow (left right val)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff)
open Wits.Gaussian.V14.Outer.Debit.Moving.Rounded (normalUnit)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (mapped span)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate (RealCell)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score (point noise likelihood terminal density
  offset center border lifted tilt endTilt probe grad value)
variable {m n : ℕ}
/-- The project's cells (`W19.Cell` is the integer cell of the evaluator). -/
abbrev PCell := Wits.Gaussian.V13.Flow.Cell

/-- The point where the side `e` of cut `f` is evaluated: right end of cell `f`, left end of `f+1`. -/
noncomputable def endPt (C : Fin (m+1) → PCell) (a : ℝ) (f : Fin m) (e : Bool) : ℝ :=
  bif e then left (C f.succ) a else right (C f.castSucc) a
/-- The cell seen from side `e` of cut `f`. -/
def endCell (f : Fin m) (e : Bool) : Fin (m+1) := bif e then f.succ else f.castSucc

/-- Panel data of the project's cells at time `a`. The centres `U` and the reference logarithms `τ`
are free. Cells, cuts and columns are natural numbers; outside their range everything is zero.
`W` holds `(right-left)*ruleCoeff/10*exp(-x^2/50)`; neither the normal constant nor the scale
`exp(-t)` of `Score.likelihood` is included. The entries `A` are not divided by the scales `l`. -/
noncomputable def data (C : Fin (m+1) → PCell) (a r : ℝ) (A : Fin (m+1) → Fin n → ℝ) (U τ : ℕ → ℝ) : Data where
  C := m+1
  W i k := if h : i < m+1 then
    (right (C ⟨i,h⟩) a-left (C ⟨i,h⟩) a)*(ruleCoeff k/10)*Real.exp (-0.02*point (C ⟨i,h⟩) a k^2) else 0
  u i k := if h : i < m+1 then RealCell (C ⟨i,h⟩) r a (point (C ⟨i,h⟩) a k) else 0
  U := U
  τ := τ
  L f e := if h : f < m then -0.02*endPt C a ⟨f,h⟩ e^2 else 0
  v f e := if h : f < m then RealCell (C (endCell ⟨f,h⟩ e)) r a (endPt C a ⟨f,h⟩ e) else 0
  q i c := if h : i < m+1 ∧ c < n then A ⟨i,h.1⟩ ⟨c,h.2⟩ else 0

section fields
variable (C : Fin (m+1) → PCell) (a r : ℝ) (A : Fin (m+1) → Fin n → ℝ) (U τ : ℕ → ℝ)
theorem data_C : (data C a r A U τ).C = m+1 := rfl
theorem data_U : (data C a r A U τ).U = U := rfl
theorem data_tau : (data C a r A U τ).τ = τ := rfl
theorem data_W (i : Fin (m+1)) (k : Fin 48) : (data C a r A U τ).W i k =
    (right (C i) a-left (C i) a)*(ruleCoeff k/10)*Real.exp (-0.02*point (C i) a k^2) := dif_pos i.isLt
theorem data_u (i : Fin (m+1)) (k : Fin 48) :
    (data C a r A U τ).u i k = RealCell (C i) r a (point (C i) a k) := dif_pos i.isLt
theorem data_L (f : Fin m) (e : Bool) : (data C a r A U τ).L f e = -0.02*endPt C a f e^2 := dif_pos f.isLt
theorem data_v (f : Fin m) (e : Bool) :
    (data C a r A U τ).v f e = RealCell (C (endCell f e)) r a (endPt C a f e) := dif_pos f.isLt
theorem data_q (i : Fin (m+1)) (c : Fin n) : (data C a r A U τ).q i c = A i c := dif_pos ⟨i.isLt,c.isLt⟩
/-- The node weights of the moments, in the form produced by `mkCell_ok`. -/
theorem data_omega (i : Fin (m+1)) (k : Fin 48) : (data C a r A U τ).ω i k =
    (right (C i) a-left (C i) a)*(ruleCoeff k/10)*Real.exp (-0.02*point (C i) a k^2)*
      Real.exp (-((RealCell (C i) r a (point (C i) a k)-U i)^2/2)-τ i) := by
  unfold Data.ω Data.β
  rw [data_W,data_u]
  rfl
theorem data_beta (i : Fin (m+1)) (k : Fin 48) :
    (data C a r A U τ).β i k = RealCell (C i) r a (point (C i) a k)-U i := by
  unfold Data.β
  rw [data_u]
  rfl
/-- The weights are nonnegative (field `pos` of `PanelOK`). -/
theorem data_pos (hw : ∀ i, left (C i) a < right (C i) a) (i : ℕ) (hi : i < (data C a r A U τ).C) (k : Fin 48) :
    0 ≤ (data C a r A U τ).W i k := by
  have h := data_W C a r A U τ ⟨i,hi⟩ k
  dsimp only at h
  rw [h]
  have h₁ := sub_pos.mpr (hw ⟨i,hi⟩)
  have h₂ : 0 < ruleCoeff k := lt_trans (by norm_num) (Wits.Gaussian.V14.Phase.Ellipse.Motion.nodes k).1
  positivity
end fields

theorem endAt_eq (f : Fin m) (e : Bool) : endAt (f:ℕ) e = ((endCell f e:Fin (m+1)):ℕ) := by
  cases e <;> rfl

/-- All cells are kept. -/
abbrev all : Fin (m+1) → Bool := fun _ => true

theorem unit_eq : normalUnit = unitR := rfl
theorem unitR_pos : 0 < unitR := by unfold unitR; positivity

/-- The common factor of all entries of a row. -/
noncomputable def scale (t : ℝ) : ℝ := unitR*Real.exp (-t)
theorem scale_pos (t : ℝ) : 0 < scale t := mul_pos unitR_pos (Real.exp_pos _)
theorem scale_exp (t : ℝ) : scale t*Real.exp t = unitR := by
  unfold scale
  rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem all_sum (f : Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.Key m → ℝ) :
    ((Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.rows (all (m:=m))).map f).sum =
      ∑ i, ∑ k, f (i,k) := by
  rw [Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.list_map]
  rfl

local notation "scoreMass" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.mass
local notation "scoreColumn" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.column
local notation "scoreSide" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.side

section row
variable (C : Fin (m+1) → PCell) (a r : ℝ) (A : Fin (m+1) → Fin n → ℝ) (U τ : ℕ → ℝ)

/-- `Score.likelihood` is the node density of the data times `unitR*exp(-t)`. -/
theorem likelihood_eq (y t : ℝ) (i : Fin (m+1)) (k : Fin 48) :
    likelihood (C i) a r y t k = scale t*(data C a r A U τ).ν y i k := by
  unfold likelihood value Data.ν scale noise Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.weight
  rw [data_W,data_u,unit_eq]
  have h : Real.exp ((y-RealCell (C i) r a (point (C i) a k))*(y-RealCell (C i) r a (point (C i) a k))*(-0.5) +
      point (C i) a k*point (C i) a k*(-0.02)-t) = Real.exp (-t)*(Real.exp (-0.02*point (C i) a k^2)*
        Real.exp (-((y-RealCell (C i) r a (point (C i) a k))^2/2))) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [h]
  ring

theorem noise_eq (y : ℝ) (i : Fin (m+1)) (k : Fin 48) :
    noise (C i) a r y k = y-(data C a r A U τ).u i k := by
  rw [data_u]
  rfl

/-- `Score.mass` in terms of `Data.mass`. -/
theorem mass_eq (y t : ℝ) : scoreMass C a r y t all = scale t*(data C a r A U τ).mass y := by
  unfold Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.mass Data.mass
  rw [all_sum,data_C,Finset.sum_range,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => likelihood_eq C a r A U τ y t i k

/-- `Score.mass` in terms of `Data.den`, for the same reference `T`. -/
theorem den_eq (y T : ℝ) : scoreMass C a r y T all = unitR*(data C a r A U τ).den y T := by
  rw [mass_eq C a r A U τ y T,Data.mass_eq _ y T,←mul_assoc,scale_exp]

/-- `Score.center` is `Data.mean`. -/
theorem center_eq (y t : ℝ) : center C a r y t all = (data C a r A U τ).mean y := by
  unfold center Data.mean
  rw [mass_eq C a r A U τ y t,all_sum,data_C]
  have h : ∑ i, ∑ k, density C a r y t (i,k)*offset C a r y (i,k) =
      scale t*∑ i ∈ range (m+1), ∑ k, (data C a r A U τ).ν y i k*(y-(data C a r A U τ).u i k) := by
    rw [Finset.sum_range,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold density offset
    dsimp only
    rw [likelihood_eq C a r A U τ y t i k,noise_eq C a r A U τ y i k,mul_assoc]
  rw [h,mul_div_mul_left _ _ (scale_pos t).ne']

/-- `Score.column` in terms of `Data.column`. -/
theorem column_eq (y t h : ℝ) (i : Fin (m+1)) :
    scoreColumn (C i) a r y t h = scale t*(data C a r A U τ).column y h i := by
  unfold Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.column Data.column tilt
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [likelihood_eq C a r A U τ y t i k,noise_eq C a r A U τ y i k]
  ring

/-- `Score.side` at either side of a cut in terms of `Data.side`. -/
theorem side_eq (y t h : ℝ) (f : Fin m) (e : Bool) :
    scoreSide (C (endCell f e)) a r y t h (endPt C a f e) = scale t*(data C a r A U τ).side y h f e := by
  unfold Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.side terminal value Data.side scale
  rw [data_v,data_L,unit_eq]
  set u := RealCell (C (endCell f e)) r a (endPt C a f e)
  have h : Real.exp ((y-u)*(y-u)*(-0.5) + endPt C a f e*endPt C a f e*(-0.02)-t) =
      Real.exp (-t)*Real.exp (-((y-u)^2/2)+-0.02*endPt C a f e^2) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [h]
  ring

theorem border_eq (y t h : ℝ) (f : Fin m) : border C a r y t h all f =
    scale t*((data C a r A U τ).side y h f false-(data C a r A U τ).side y h f true) := by
  rw [mul_sub,←side_eq C a r A U τ y t h f false,←side_eq C a r A U τ y t h f true]
  rfl

/-- The lift times the Jacobian is `Data.speed`: no factor remains. -/
theorem lifted_eq (y t J : ℝ) (f : Fin m) (c : Fin n) (i : Fin (m+1)) :
    lifted C a r y t all f (fun j => A j c) i*J = (data C a r A U τ).speed y J f c i := by
  unfold lifted Data.speed
  dsimp only
  rw [Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.sweep_sum,center_eq C a r A U τ y t,
    border_eq C a r A U τ y t _ f,mass_eq C a r A U τ y t,data_C]
  have h : ∑ j, (A j c-A i c)*(if all j then
      scoreColumn (C j) a r y t ((data C a r A U τ).mean y) else 0) =
      scale t*∑ j ∈ range (m+1), (data C a r A U τ).column y ((data C a r A U τ).mean y) j*
        ((data C a r A U τ).q j c-(data C a r A U τ).q i c) := by
    rw [Finset.sum_range,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [if_pos rfl,column_eq C a r A U τ y t _ j,data_q,data_q]
    ring
  rw [h,←mul_add,mul_div_mul_left _ _ (scale_pos t).ne']

/-! ### The factors of an observation -/
/-- The observation offset from the centre of cell `i`. -/
noncomputable def off (i : Fin (m+1)) (x : ℝ) : ℝ := RealCell (C i) r a x-U i

/-- A site: `siteV` misses exactly the factor `exp(-β^2/2)`. -/
theorem probe_site (y t : ℝ) (i : Fin (m+1)) (x : ℝ) :
    probe true (center C a r y t all) (y-RealCell (C i) r a x) =
      Real.exp (-(off C a r U i x^2/2))*siteV (data C a r A U τ) y i (off C a r U i x) := by
  unfold probe tilt siteV siteK Wits.Gaussian.V13.Flow.gauss
  rw [if_pos rfl,center_eq C a r A U τ y t,data_U]
  change _*(unitR*_) = _
  have hu : RealCell (C i) r a x = U i+off C a r U i x := by unfold off; ring
  generalize off C a r U i x = β at hu ⊢
  rw [hu]
  have h : Real.exp (-((y-(U i+β))^2/2)) =
      Real.exp (-(β^2/2))*(Real.exp (-((y-U i)^2/2))*Real.exp ((y-U i)*β)) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [h]
  ring

/-- A cut end, price factor: `priceV`, no factor. -/
theorem probe_price (y t : ℝ) (f : Fin m) (e : Bool) :
    probe false (center C a r y t all) (y-RealCell (C (endCell f e)) r a (endPt C a f e)) =
      priceV (data C a r A U τ) y f e := by
  unfold probe priceV Wits.Gaussian.V13.Flow.gauss
  rw [if_neg Bool.false_ne_true,center_eq C a r A U τ y t,data_v]
  change unitR*_*_ = _
  ring

/-- A cut end, slope factor with the Jacobian: `gradV`, no factor. -/
theorem grad_eq (y t J : ℝ) (f : Fin m) (e : Bool) :
    grad C a r y t all (RealCell (C (endCell f e)) r a (endPt C a f e)) J =
      gradV (data C a r A U τ) y J f e := by
  unfold grad endTilt gradV priceV Wits.Gaussian.V13.Flow.gauss
  rw [center_eq C a r A U τ y t,data_v]
  change _*(unitR*_)*J = _
  ring
end row

/-- With all cells kept the mass of every row is positive. -/
theorem mass_pos {C : Fin (m+1) → PCell} {a : ℝ} (hw : ∀ i, left (C i) a < right (C i) a) (r y t : ℝ) :
    0 < scoreMass C a r y t all := by
  unfold Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.mass
  rw [all_sum]
  exact sum_pos (fun i _ => sum_pos (fun k _ =>
    Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score.density_pos hw r y t (i,k))
      ⟨0,mem_univ _⟩) ⟨0,mem_univ _⟩

end W19.Bridge

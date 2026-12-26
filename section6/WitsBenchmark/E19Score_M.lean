/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP70Table

@[expose] public section

/-! ### E19Score -/
section
/-! Results of the modules named below. -/
set_option maxRecDepth 50000
set_option Elab.async false
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Rounded
-- source: V14NewGramAbstractNormal.lean (the only definition of BridgeStubDefs that CP70Table lacks)
def normalUnit := (Real.sqrt (2*Real.pi))⁻¹
end Wits.Gaussian.V14.Outer.Debit.Moving.Rounded
end

section
-- source: V14NewGramAbstractRecenter.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath V11
open Rounded
set_option maxRecDepth 27000
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y t b : ℝ}
    {c : Cell} {i : Fin (m+1)} {K : Fin (m+1) → Bool}


def base (t : ℝ) := normalUnit * Real.exp t
def value (t x d w : ℝ) :=
  w * (normalUnit * Real.exp (d*d*(-0.5) + x*x*(-0.02) - t))
def point (c : Cell) (a : ℝ) (j : Fin 48) :=
  mapped (left c a) (right c a) (ruleNode j)
def noise (c : Cell) (a r y : ℝ) (j : Fin 48) :=
  y - RealCell c r a (point c a j)
def weight (c : Cell) (a : ℝ) (j : Fin 48) :=
  (right c a - left c a) * (ruleCoeff j/10)
def likelihood (c : Cell) (a r y t : ℝ) (j : Fin 48) :=
  value t (point c a j) (noise c a r y j) (weight c a j)
def terminal (c : Cell) (a r y t x : ℝ) :=
  value t x (y-RealCell c r a x) 0.2

theorem base_pos (t : ℝ) : 0 < base t := by unfold base normalUnit;positivity

theorem convert (hp : p.σ = 5) (t x d w : ℝ) :
    w * (gauss d * dens p x) = base t * value t x d (w/5) := by
  rw [dens_eq hp,gauss]
  change w * (normalUnit * Real.exp (-(d^2/2)) * (normalUnit/5 * Real.exp (-(x^2)/50))) = _
  have he : Real.exp (-(d^2/2)) * Real.exp (-(x^2)/50) =
      Real.exp t * Real.exp (d*d*(-0.5)+x*x*(-0.02)-t) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  unfold base value
  linear_combination w*normalUnit^2/5 * he

theorem kernel_at (p : Parameters) (c : Cell) (a r y x : ℝ) :
    kernel p c a r y x = ((gauss (y-RealCell c r a x)*dens p x : ℝ):ℂ) := by
  rw [kernel,←Complex.ofReal_sub,real_phi,Complex.ofReal_mul]

theorem endpoint (hp : p.σ = 5) (c : Cell) (a r y t x : ℝ) :
    kernel p c a r y x = ((base t * terminal c a r y t x:ℝ):ℂ) := by
  rw [kernel_at,terminal,show (0.2:ℝ) = 1/5 by norm_num,←convert hp,one_mul]

theorem bulk (hp : p.σ = 5) (c : Cell) (a r y t : ℝ) (j : Fin 48) :
    (ruleCoeff j:ℂ)*((span (left c a) (right c a):ℂ)*kernel p c a r y (point c a j)) =
      ((base t * likelihood c a r y t j:ℝ):ℂ) := by
  rw [kernel_at,←Complex.ofReal_mul,←Complex.ofReal_mul,←mul_assoc,convert hp]
  unfold likelihood noise weight
  rw [show ruleCoeff j * span (left c a) (right c a) / 5 =
    (right c a - left c a)*(ruleCoeff j/10) by unfold span;ring]

theorem cell (hp : p.σ = 5) (c : Cell) (a r y t : ℝ) :
    Kcell p c a r y true = (base t:ℂ) * ∑ j, (likelihood c a r y t j:ℂ) := by
  simp only [Kcell,cumulative,if_true,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (bulk hp c a r y t j).trans (Complex.ofReal_mul _ _)

theorem moment (hp : p.σ = 5) (c : Cell) (a r y t : ℝ) (f : ℂ → ℂ) :
    test p c a r y true f = (base t:ℂ) *
      ∑ j, (likelihood c a r y t j:ℂ) * f (RealCell c r a (point c a j)) := by
  simp only [test,Translate.moment,cumulative,if_true,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←mul_assoc (base t:ℂ),←Complex.ofReal_mul (base t),←bulk hp]
  unfold point
  ring

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score

end
end
section
-- source: V14NewGramAbstractRetained.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath V11
open Rounded
set_option maxRecDepth 27000
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y t b : ℝ}
    {c : Cell} {i : Fin (m+1)} {K : Fin (m+1) → Bool}


def active (K : Fin (m+1) → Bool) := (List.finRange (m+1)).filter K
abbrev Key (m : ℕ) := Fin (m+1) × Fin 48
def rows (K : Fin (m+1) → Bool) : List (Key m) :=
  (active K).product (List.finRange 48)

theorem active_iff (K : Fin (m+1) → Bool) (i : Fin (m+1)) :
    i ∈ active K ↔ K i = true := by simp [active]

theorem active_unique (K : Fin (m+1) → Bool) : (active K).Nodup :=
  (List.nodup_finRange _).filter _

theorem rows_iff (K : Fin (m+1) → Bool) (k : Key m) :
    k ∈ rows K ↔ K k.1 = true := by
  obtain ⟨i,j⟩ := k
  simp [rows,List.mem_product,active_iff]

theorem rows_unique (K : Fin (m+1) → Bool) : (rows K).Nodup :=
  (active_unique _).product (List.nodup_finRange _)

theorem list_map (K : Fin (m+1) → Bool) (f : Key m → ℝ) :
    ((rows K).map f).sum = ∑ i, if K i then ∑ j, f (i,j) else 0 := by
  have he : (rows K).toFinset = Finset.univ.filter (fun k : Key m => K k.1) := by
    ext k
    simp [rows_iff]
  rw [←List.sum_toFinset _ (rows_unique K),he,Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : K i <;> simp [h]

theorem combine (K : Fin (m+1) → Bool) (f : Key m → ℝ) (t : ℝ) :
    trimmed K (fun i => (base t:ℂ) * ∑ j, (f (i,j):ℂ)) =
    (base t:ℂ) * (((rows K).map f).sum:ℂ) := by
  rw [list_map,Complex.ofReal_sum,Finset.mul_sum,trimmed]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : K i <;> simp [Translate.mask,h,Complex.ofReal_sum]

def density (C : Fin (m+1) → Cell) (a r y t : ℝ) (k : Key m) :=
  likelihood (C k.1) a r y t k.2

def offset (C : Fin (m+1) → Cell) (a r y : ℝ) (k : Key m) :=
  noise (C k.1) a r y k.2

def mass (C : Fin (m+1) → Cell) (a r y t : ℝ) (K : Fin (m+1) → Bool) :=
  ((rows K).map (density C a r y t)).sum

def center (C : Fin (m+1) → Cell) (a r y t : ℝ) (K : Fin (m+1) → Bool) :=
  ((rows K).map (fun k => density C a r y t k * offset C a r y k)).sum /
    mass C a r y t K

theorem density_pos (hw : ∀ i, left (C i) a < right (C i) a) (r y t : ℝ)
    (k : Key m) : 0 < density C a r y t k := by
  have hh := sub_pos.mpr (hw k.1)
  have hj : 0 < ruleCoeff k.2 := lt_trans (by norm_num) (nodes k.2).1
  unfold density likelihood weight value normalUnit
  positivity

theorem den_eq (hp : p.σ = 5) (C : Fin (m+1) → Cell) (a r y t : ℝ) (K : Fin (m+1) → Bool) :
    partialDen p C a r y K = (base t:ℂ) * (mass C a r y t K:ℂ) := by
  simp only [partialDen,cell hp _ _ _ _ t]
  exact combine K (density C a r y t) t

theorem first_eq (hp : p.σ = 5) (C : Fin (m+1) → Cell) (a r y t : ℝ) (K : Fin (m+1) → Bool) :
    partialFirst p C a r y K = (base t:ℂ) *
      (((rows K).map (fun k => density C a r y t k * (y-offset C a r y k))).sum:ℂ) := by
  rw [←combine]
  simp only [partialFirst,moment hp _ _ _ _ t,Complex.ofReal_mul,density,offset,noise,
    sub_sub_cancel,id_eq]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score

end
end
section
-- source: V14NewGramAbstractResidualMean.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath V11
open Rounded
set_option maxRecDepth 27000
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y t b : ℝ}
    {c : Cell} {i : Fin (m+1)} {K : Fin (m+1) → Bool}


theorem translated {ι : Type*} (l : List ι) (f g : ι → ℝ) (y : ℝ) :
    (l.map (fun k => f k * (y-g k))).sum =
      y * (l.map f).sum - (l.map (fun k => f k * g k)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem mean_eq (hp : p.σ = 5) (hm : 0 < mass C a r y t K) :
    partialMean p C a r y K = ((y-center C a r y t K:ℝ):ℂ) := by
  rw [partialMean,first_eq hp C a r y t K,den_eq hp C a r y t K,
    translated,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_div]
  have hb := (base_pos t).ne'
  unfold center
  unfold mass at hm ⊢
  congr 1
  field_simp

def tilt (h d : ℝ) := (h-d)*d+1
def endTilt (h d : ℝ) := ((h-d)*d*0.5+1)*(h-d)

theorem test_eq (h y u : ℝ) :
    testFactor true ((y-h:ℝ):ℂ) y u = (tilt h (y-u):ℂ) := by
  simp only [testFactor,if_true,tilt,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_one]
  ring

theorem price_eq (h y u : ℝ) :
    testFactor false ((y-h:ℝ):ℂ) y u = ((h-(y-u):ℝ):ℂ) := by
  simp [testFactor]
  ring

theorem slope_eq (h y u : ℝ) :
    endpointFactor ((y-h:ℝ):ℂ) y u = (endTilt h (y-u):ℂ) := by
  unfold endpointFactor endTilt
  rw [show (0.5:ℝ)=1/2 by norm_num]
  push_cast
  ring

def column (c : Cell) (a r y t h : ℝ) :=
  ∑ j, tilt h (noise c a r y j)*likelihood c a r y t j

def side (c : Cell) (a r y t h x : ℝ) :=
  terminal c a r y t x * (h - (y-RealCell c r a x))

theorem kept_column (hp : p.σ = 5) (hm : 0 < mass C a r y t K) (i : Fin (m+1)) :
    keptBulk p C a r y K i =
      (base t:ℂ) * ((if K i then column (C i) a r y t (center C a r y t K) else 0:ℝ):ℂ) := by
  rw [keptBulk,Translate.mask]
  cases hi : K i
  · simp
  simp only [if_true,mean_eq hp hm,moment hp _ _ _ _ t,test_eq,column,Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul,mul_comm]
  rfl

theorem kept_side (hp : p.σ = 5) (hm : 0 < mass C a r y t K) (i : Fin (m+1)) (x : ℝ) :
    keptSide p C a r y K i x =
      (base t:ℂ) * ((if K i then side (C i) a r y t (center C a r y t K) x else 0:ℝ):ℂ) := by
  rw [keptSide,Translate.mask]
  cases hi : K i
  · simp
  simp only [if_true,mean_eq hp hm,endpoint hp _ _ _ _ t x,side,
    Complex.ofReal_mul,Complex.ofReal_sub]
  ring

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score

end
end
section
-- source: V14NewGramAbstractLifted.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath V11
open Rounded
set_option maxRecDepth 27000
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y t b : ℝ}
    {c : Cell} {i : Fin (m+1)} {K : Fin (m+1) → Bool}


def sweep (K : Fin (m+1) → Bool) (i : Fin (m+1)) :=
  (active K).filter (fun j => decide (j ≠ i))

theorem sweep_iff (K : Fin (m+1) → Bool) (i j : Fin (m+1)) :
    j ∈ sweep K i ↔ K j = true ∧ j ≠ i := by
  simp [sweep,active_iff]

theorem sweep_sum (K : Fin (m+1) → Bool) (i : Fin (m+1)) (Q f : Fin (m+1) → ℝ) :
    ((sweep K i).map (fun j => f j*(Q j - Q i))).sum =
      ∑ j, (Q j-Q i)*(if K j then f j else 0) := by
  have hl : (sweep K i).Nodup := (active_unique _).filter _
  have he : (sweep K i).toFinset =
      Finset.univ.filter (fun j => K j = true ∧ j ≠ i) := by
    ext j
    simp [sweep_iff]
  rw [←List.sum_toFinset _ hl,he,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  cases hk : K j <;> simp [hj,hk,mul_comm]

def border (C : Fin (m+1) → Cell) (a r y t h : ℝ) (K : Fin (m+1) → Bool)
    (k : Fin m) :=
  (if K k.castSucc then side (C k.castSucc) a r y t h (right (C k.castSucc) a) else 0) -
    (if K k.succ then side (C k.succ) a r y t h (left (C k.succ) a) else 0)

def lifted (C : Fin (m+1) → Cell) (a r y t : ℝ) (K : Fin (m+1) → Bool)
    (k : Fin m) (Q : Fin (m+1) → ℝ) (i : Fin (m+1)) :=
  let h := center C a r y t K
  (border C a r y t h K k +
    ((sweep K i).map (fun j => column (C j) a r y t h*(Q j-Q i))).sum) /
    mass C a r y t K

theorem border_eq (hp : p.σ = 5) (hm : 0 < mass C a r y t K) (k : Fin m) :
    keptBoth p C a r y K k =
      (base t:ℂ) * (border C a r y t (center C a r y t K) K k:ℂ) := by
  simp only [keptBoth,kept_side hp hm,border,Complex.ofReal_sub,mul_sub]

theorem lift_eq (hp : p.σ = 5) (hm : 0 < mass C a r y t K)
    (k : Fin m) (Q : Fin (m+1) → ℝ) (l : ℝ) (i : Fin (m+1)) :
    keptRelative p C a r y K k Q l i = ((lifted C a r y t K k Q i/l:ℝ):ℂ) := by
  have hb : (base t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (base_pos t).ne'
  simp only [keptRelative,kept_column hp hm,border_eq hp hm,den_eq hp C a r y t K,
    mul_div_mul_left _ _ hb,lifted,sweep_sum K i Q
      (fun j => column (C j) a r y t (center C a r y t K)),
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
    add_div,Finset.sum_div,mul_div_assoc,add_comm]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score

end
end
section
-- source: V14NewGramAbstractProbe.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath V11
open Rounded
set_option maxRecDepth 27000
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y t b : ℝ}
    {c : Cell} {i : Fin (m+1)} {K : Fin (m+1) → Bool}


def probe (q : Bool) (h d : ℝ) :=
  if q then tilt h d*gauss d else gauss d*(h-d)

def row (C : Fin (m+1) → Cell) (a r y t : ℝ) (K : Fin (m+1) → Bool)
    (k : Fin m) (Q : Fin (m+1) → ℝ) (i : Fin (m+1)) (q : Bool) (u J : ℝ) :=
  probe q (center C a r y t K) (y-u) * (lifted C a r y t K k Q i * J)

def grad (C : Fin (m+1) → Cell) (a r y t : ℝ) (K : Fin (m+1) → Bool)
    (u J : ℝ) :=
  endTilt (center C a r y t K) (y-u) * gauss (y-u) * J

theorem probe_eq (q : Bool) (h y u : ℝ) :
    testFactor q ((y-h:ℝ):ℂ) y u * complexPhi ((y:ℂ)-u) =
      (probe q h (y-u):ℂ) := by
  rw [←Complex.ofReal_sub,real_phi]
  cases q
  · rw [price_eq]
    simp [probe,mul_comm]
  rw [test_eq]
  simp [probe]

theorem row_eq (hp : p.σ = 5) (hm : 0 < mass C a r y t K)
    (k : Fin m) (Q : Fin (m+1) → ℝ) (l : ℝ) (i : Fin (m+1)) (q : Bool) (u J : ℝ) :
    J * (keptTest p C a r y K k Q l i q u).re =
      if K i then row C a r y t K k Q i q u J / l else 0 := by
  rw [keptTest,Translate.mask,lift_eq hp hm,mean_eq hp hm,probe_eq]
  cases hi : K i
  · simp
  simp only [if_true,←Complex.ofReal_mul,Complex.ofReal_re,row]
  ring

theorem grad_eq (hp : p.σ = 5) (hm : 0 < mass C a r y t K) (i : Fin (m+1)) (u J : ℝ) :
    J * (keptGradient p C a r y K i u).re =
      if K i then grad C a r y t K u J else 0 := by
  rw [keptGradient,Translate.mask,mean_eq hp hm,slope_eq,←Complex.ofReal_sub,real_phi]
  cases hi : K i
  · simp
  simp only [if_true,←Complex.ofReal_mul,Complex.ofReal_re,grad]
  ring

open Logistic
def grid (H : ℕ) (D : ℝ → Bool) :=
  ((mesh H).sort (· ≤ ·)).filter (fun k => D (place H k))

theorem grid_iff (H : ℕ) (D : ℝ → Bool) (j : ℤ) :
    j ∈ grid H D ↔ j ∈ mesh H ∧ D (place H j) = true := by
  simp [grid]

theorem grid_sum (H : ℕ) (D : ℝ → Bool) (f : ℤ → ℝ) :
    ((grid H D).map f).sum =
      ∑ j ∈ mesh H, if D (place H j) then f j else 0 := by
  have hl : (grid H D).Nodup := (Finset.sort_nodup _ _).filter _
  have he : (grid H D).toFinset =
      (mesh H).filter (fun j => D (place H j) = true) := by
    ext j
    simp [grid_iff]
  rw [←List.sum_toFinset _ hl,he,Finset.sum_filter]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score

end
end
section
-- source: V14NewGramAbstractScan.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath V11
open Rounded
set_option maxRecDepth 27000
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {m n : ℕ} {p : Parameters} {C : Fin (m+1) → Cell} {r a θ x y t b : ℝ}
    {c : Cell} {i : Fin (m+1)} {K : Fin (m+1) → Bool}


structure Scan (m d : ℕ) where
  C : Fin (m+1) → Cell
  a : ℝ
  r : ℝ
  b : Fin d → ℝ
  e : Fin (d+1) → ℝ
  H : ℕ
  K : ℝ → Fin (m+1) → Bool
  T : ℤ → ℝ

namespace Scan
open Logistic
variable {d : ℕ} {S : Scan m d}


def Y (S : Scan m d) (j : ℤ) := realY S.b S.e (place S.H j)
def J (S : Scan m d) (j : ℤ) := (Logistic.jac S.b S.e (place S.H j)).re
def keep (S : Scan m d) (j : ℤ) := S.K (place S.H j)
def ready (S : Scan m d) :=
  ∀ j ∈ mesh S.H, 0 < mass S.C S.a S.r (S.Y j) (S.T j) (S.keep j)

def indices (S : Scan m d) (i : Fin (m+1)) := grid S.H (fun s => S.K s i)
def testRow (S : Scan m d) (k : Fin m) (Q : Fin (m+1) → ℝ) (i : Fin (m+1))
    (q : Bool) (u : ℝ) (j : ℤ) :=
  row S.C S.a S.r (S.Y j) (S.T j) (S.keep j) k Q i q u (S.J j)

def slopeRow (S : Scan m d) (u : ℝ) (j : ℤ) :=
  grad S.C S.a S.r (S.Y j) (S.T j) (S.keep j) u (S.J j)

def G (S : Scan m d) (k : Fin m) (Q : Fin (m+1) → ℝ) (i : Fin (m+1)) (q : Bool) (x : ℝ) :=
  ((S.indices i).map (S.testRow k Q i q (RealCell (S.C i) S.r S.a x))).sum

def g0 (S : Scan m d) (i : Fin (m+1)) (x : ℝ) :=
  ((S.indices i).map (S.slopeRow (RealCell (S.C i) S.r S.a x))).sum

variable {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}

theorem ready.test (hp : p.σ = 5) (hs : S.ready) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (q : Bool) (k : Fin n) (i : Fin (m+1)) (x : ℝ) :
    testSum p S.C S.a S.r sel A l S.b S.e S.H S.K q k i x =
      S.G (sel k) (fun j => A j k) i q x / l k / S.H := by
  rw [testSum,observation,G,indices,Score.grid_sum]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he := row_eq hp (hs j hj) (sel k) (fun z => A z k) (l k) i q
    (RealCell (S.C i) S.r S.a x) (S.J j)
  refine he.trans ?_
  cases h : S.K (place S.H j) i <;> simp [testRow,keep,h]

theorem ready.slope (hp : p.σ = 5) (hs : S.ready) (i : Fin (m+1)) (x : ℝ) :
    sumSlope p S.C S.a S.r S.b S.e S.H S.K i x =
      (val (S.C i) S.a x-x)*0.04 + S.g0 i x*(1/S.H) := by
  rw [sumSlope,observation,g0,indices,Score.grid_sum,mul_comm (0.04:ℝ),←mul_div_assoc,mul_one]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  exact grad_eq hp (hs j hj) i (RealCell (S.C i) S.r S.a x) (S.J j)

theorem ready.bulk (hp : p.σ = 5) (hs : S.ready) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (k : Fin n) (i : Fin (m+1)) (x : ℝ) :
    sumG p S.C S.a S.r sel A l S.b S.e S.H S.K k i x =
      (1 * (0.04*A i k) - S.G (sel k) (fun j => A j k) i true x * (1/S.H))*(1/l k) := by
  rw [sumG,hs.test hp]
  ring

theorem ready.price (hp : p.σ = 5) (hs : S.ready) (sel : Fin n → Fin m)
    (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ)
    (k : Fin n) (i : Fin (m+1)) (x : ℝ) :
    sumPrice p S.C S.a S.r sel A l S.b S.e S.H S.K k i x =
      ((val (S.C i) S.a x-x)*0.04*A i k -
        S.G (sel k) (fun j => A j k) i false x * (1/S.H))*(1/l k) := by
  rw [sumPrice,hs.test hp]
  ring

end Scan
end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score

end
end
end

/-! ### E19Use -/
section
/-! The later results restated for own panels.
 `own P rows` keeps `cuts`, `lifts` and `last` of `P` and takes our `rows`; `qentry`,
`raw` and therefore `Allowance` do not read the rows, so they agree with `P` by definition. The
numerical side conditions of the original panels (`check_twelve`, `check_thirteen`,
`valid_local_0`, `local_ratio`) become decidable hypotheses on the own panel. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section

namespace Wits.Gaussian.V14.MovingPanels
set_option maxHeartbeats 10000000
set_option maxRecDepth 26000
set_option Elab.async false

/-- The own panel: our rows, the old cuts, lifts and last. -/
def own (P : Panel) (rows : List (List Int)) : Panel := { P with rows := rows }

theorem own_lifts (P : Panel) (rows : List (List Int)) : (own P rows).lifts = P.lifts := rfl
theorem own_last (P : Panel) (rows : List (List Int)) : (own P rows).last = P.last := rfl
theorem own_rows (P : Panel) (rows : List (List Int)) : (own P rows).rows = rows := rfl

/-- `local_test` (V14NewGramMargins.lean) with `valid_local_0`, `local_ratio` as hypotheses. -/
theorem local_test_own {P : Panel} (h : checked P 11 431 911 = true)
    (hr : ratioTest P 11 200 995 60 85 positiveVector = true) (x : Fin 11 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, paid 11 995 60 85 i * (x i)^2) ≤
      form (lower P) x - form (upper P) x/0.020 := by
  have hb := h
  simp only [checked,Bool.and_eq_true] at hb
  exact (lower_form hr hb.1.2 (by decide) (by decide) x).trans
    (matrix_allowances _ _ hx (Or.inr ⟨by norm_num,rfl⟩))

/-- `panel_twelve_bound` (V14NewGramReal.lean) with `check_twelve k` as hypothesis. -/
theorem own_bound8 {P : Panel} (h : checked P 8 236 728 = true) (f l v : Fin 8 → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, 0.90*f i ≤ (l i)^2) :
    debit 0.020 0.063 f v ≤ form (lower P) (magnitude l v) -
      form (upper P) (magnitude l v)/0.032 := by
  apply le_trans _ (original_test h (magnitude l v)
    (fun i => mul_nonneg (hl i) (abs_nonneg _)))
  exact apply_scales hf hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `panel_thirteen_bound` with `check_thirteen k` as hypothesis. -/
theorem own_bound11 {P : Panel} (h : checked P 11 408 796 = true) (f l v : Fin 11 → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, 0.90*f i ≤ (l i)^2) :
    debit 0.020 0.063 f v ≤ form (lower P) (magnitude l v) -
      form (upper P) (magnitude l v)/0.032 := by
  apply le_trans _ (original_test h (magnitude l v)
    (fun i => mul_nonneg (hl i) (abs_nonneg _)))
  exact apply_scales hf hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `panel_local_bound 0` with `valid_local_0` as hypothesis. -/
theorem own_boundC {P : Panel} (h : checked P 11 431 911 = true) (f l v : Fin 11 → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, 0.90*f i ≤ (l i)^2) :
    debit 0.020 0.063 f v ≤ form (lower P) (magnitude l v) -
      form (upper P) (magnitude l v)/0.032 := by
  apply le_trans _ (original_test h (magnitude l v)
    (fun i => mul_nonneg (hl i) (abs_nonneg _)))
  exact apply_scales hf hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `bounds_local` with `valid_local_0` and `local_ratio` as hypotheses. -/
theorem own_boundS {P : Panel} (h : checked P 11 431 911 = true)
    (hr : ratioTest P 11 200 995 60 85 positiveVector = true) (f l v : Fin 11 → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, 0.995*f i ≤ (l i)^2) :
    debit 0.060 0.085 f v ≤ form (lower P) (magnitude l v) -
      form (upper P) (magnitude l v)/0.020 := by
  apply le_trans _ (local_test_own h hr (magnitude l v) (fun i => mul_nonneg (hl i) (abs_nonneg _)))
  exact apply_scales hf hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end Wits.Gaussian.V14.MovingPanels

namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters MovingPanels
set_option maxHeartbeats 11500000
set_option maxRecDepth 20000
set_option Elab.async false
variable {p : Parameters} {n m : ℕ} {s : Bool} {c v l : Fin n → ℝ}
    {η ζ β V θ L : ℝ} {P : Panel} {ρ di dout dw : ℝ}

/-- `Entry.twelve` for a panel with `checked P 8 236 728`. -/
theorem Entry.own8 (h : checked P 8 236 728 = true) : Entry 8 true P 0.90 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,allowance h,?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact own_bound8 h

/-- `Entry.wide` for a panel with `checked P 11 408 796`. -/
theorem Entry.own11 (h : checked P 11 408 796 = true) : Entry 11 false P 0.90 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,allowance h,?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact own_bound11 h

/-- `Entry.central` for a panel with `checked P 11 431 911`. -/
theorem Entry.ownC (h : checked P 11 431 911 = true) : Entry 11 false P 0.90 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,allowance h,?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact own_boundC h

/-- `Entry.strong` for a panel with `checked P 11 431 911` and `ratioTest P 11 200 995 60 85`. -/
theorem Entry.ownS (h : checked P 11 431 911 = true)
    (hr : ratioTest P 11 200 995 60 85 positiveVector = true) :
    Entry 11 false P 0.995 0.060 0.085 0.020 := by
  refine ⟨rfl,by norm_num,allowance h,?_⟩
  rw [show (0.04:ℝ)-0.020 = 0.020 by norm_num]
  exact own_boundS h hr

/-- The private `compare` of V14NewGramAbstractActual under another name. -/
theorem compare_own (hp : p.σ = 5) (hL : 0 < L)
    (e : Entry n s P ρ di dout dw) (sel : Fin n → Fin m) (hn : n ≤ 11)
    (hr : ∀ i, |c i| ≤ if s then 33 else 41)
    (hl : ∀ i, 0 < l i) (hs : ∀ i, ρ*dens p (c i) ≤ l i^2)
    (hu : ∀ i, l i^2 < 1.12*dens p (c i)) :
    Comparison p L c l sel P (if s then 0.415 else 0.45) di dout dw (dc s) := by
  intro v C Q η ζ β hv hz hb r h₀ h₁ hq hf hm hg he hj hi
  have b := partition r h₀ h₁
  have R := canonical_rows hp hL r h₀ h₁
  have hs' : (∑ i, dens p (c i)*(v i)^2) = total p c v ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))).symm
  have H : Enclosure p L P v l C (values p C (edges C)) := by
    refine ⟨?_,hm,hg⟩
    intro t ht
    refine ⟨normalized (edges C) Q l t,columns p L (edges C) Q l t,
      .of_forall (column_identity r b ht Q l hl hq),?_⟩
    rw [columns_integral r b ht]
    exact hf t ht
  have I : Initial p L c v C sel (values p C (edges C)) η ζ β := by
    refine initial hp hL r b hb he hj ?_
    intro t ht i
    rw [b.left,b.right,b.left,b.right]
    exact hi t ht i
  obtain ⟨lift,cost⟩ := reduction hp hL e ⟨hn,hr,hv⟩ (fun i => (hl i).le) hs
    (fun i => (hu i).le) (Real.sqrt_nonneg _) hs' hz r R H I
  refine ⟨lift,?_⟩
  intro T hT ht hc
  have h := cost T hT ht hc
  unfold target at h
  rw [agrees hL r b (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) p] at h
  exact h

theorem all_twelve_own (hp : p.σ = 5) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (h : checked P 8 236 728 = true) :
    Comparison p 44 (shortCuts θ) (Zone.arcLambda k) shortSel P
      0.415 0.020 0.063 0.008 1.35 := by
  have h' := Zone.arc_scales hp k hl hr
  exact compare_own hp (by norm_num) (Entry.own8 h) shortSel (by decide)
    (fun i => (h' i).1) (fun i => (h' i).2.1) (fun i => (h' i).2.2.1.le) (fun i => (h' i).2.2.2)

theorem all_wide_own (hp : p.σ = 5) (k : Fin 4)
    (hl : phase-0.12 + 0.06*k.val ≤ θ) (hr : θ ≤ phase-0.12 + 0.06*(k.val+1))
    (h : checked P 11 408 796 = true) :
    Comparison p 49.4 (wideCuts θ) (Zone.wideLambda k) longSel P
      0.45 0.020 0.063 0.008 1.50 := by
  have h' := Zone.wide_scales hp k hl hr
  exact compare_own hp (by norm_num) (Entry.own11 h) longSel (by decide)
    (fun i => (h' i).1) (fun i => (h' i).2.1) (fun i => (h' i).2.2.1.le) (fun i => (h' i).2.2.2)

theorem all_local_own (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002) (h : checked P 11 431 911 = true)
    (hq : ratioTest P 11 200 995 60 85 positiveVector = true) :
    Comparison p 49.4 (localCuts θ) Common.lam longSel P
      0.45 0.020 0.063 0.008 1.50 ∧
    Comparison p 49.4 (localCuts θ) Common.lam longSel P
      0.45 0.060 0.085 0.020 1.50 := by
  have h' := Common.Full.full hp hθ
  have hr (i : Fin 11) : |localCuts θ i| ≤ 41 := by
    have hi : ∀ j : Fin 11, Lift13.span j ≤ 41000 := by decide +kernel
    have h'' : (Lift13.span i:ℝ) ≤ 41000 := by exact_mod_cast hi i
    exact (Lift13.interval (hθ.trans (by norm_num)) i).trans (by linarith only [h''])
  have hlo (i : Fin 11) : 0.90 * dens p (localCuts θ i) ≤ Common.lam i ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (0.90:ℝ) ≤ 0.995)
      (show 0 ≤ dens p (localCuts θ i) from gaussianPDFReal_nonneg ..)) (h' i).1.le
  exact ⟨compare_own hp (by norm_num) (Entry.ownC h) longSel (by decide) hr Common.lam_pos
    hlo (fun i => (h' i).2),compare_own hp (by norm_num) (Entry.ownS h hq) longSel (by decide) hr
      Common.lam_pos (fun i => (h' i).1.le) (fun i => (h' i).2)⟩
end Wits.Gaussian.V14.Outer.Debit.Moving

namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters Zone MovingPanels Trial Layer
set_option maxHeartbeats 17500000
set_option maxRecDepth 36000
set_option Elab.async false

/-- `short_price` (V14NewGramAbstractTwelve.lean) for the own panel of `twelve k`. -/
theorem short_price_own {v : Fin 8 → ℝ} {p : Parameters} {θ : ℝ} (hp : p.σ = 5) (hv : Short v)
    (k : Fin 32) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (rows : List (List Int))
    (hc : checked (own (MovingPanels.twelve k) rows) 8 236 728 = true)
    (f : Forms p (own (MovingPanels.twelve k) rows) (arcLambda k) v (shortTrial k θ v)) :
    Price p 44 (shortCuts θ) v shortSel (shortTrial k θ v) 0.020 0.063 0.008 1.35 := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have h := short_ends θ
  exact settle (all_twelve_own hp k hl hr hc) hv.cap (short_grid ha hb k hv.cap) h.1 h.2
    (fun i => twelve_shift k i v) (short_allowance hp hv k hl hr) f

/-- `local_price` (V14NewGramAbstractLong.lean) for the own panel of `panel_local_0`. -/
theorem local_price_own {v : Fin 11 → ℝ} {p : Parameters} {θ : ℝ} (hp : p.σ = 5)
    (hθ : |θ-phase| ≤ 0.002) (hv : Long v) (rows : List (List Int))
    (hc : checked (own panel_local_0 rows) 11 431 911 = true)
    (hq : ratioTest (own panel_local_0 rows) 11 200 995 60 85 positiveVector = true)
    (f : Forms p (own panel_local_0 rows) Common.lam v (localTrial θ v)) :
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.020 0.063 0.008 1.50 ∧
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.060 0.085 0.020 1.50 := by
  have h := actual_ends (Local13.argument θ)
  have r := local_grid hθ hv.cap
  have a := local_allowance hp hθ hv
  exact ⟨settle (all_local_own hp hθ hc hq).1 hv.cap r h.1 h.2 (fun i => local_shift i v) a f,
    settle (all_local_own hp hθ hc hq).2 hv.cap r h.1 h.2 (fun i => local_shift i v) a f⟩

/-- `wide_price` for the own panel of `thirteen k`. -/
theorem wide_price_own {v : Fin 11 → ℝ} {p : Parameters} {θ : ℝ} (hp : p.σ = 5)
    (hθ : |θ-phase| ≤ 0.12) (hv : Long v) (k : Fin 4) (hl : phase-0.12 + 0.06*k.val ≤ θ)
    (hr : θ ≤ phase-0.12 + 0.06*(k.val+1)) (rows : List (List Int))
    (hc : checked (own (MovingPanels.thirteen k) rows) 11 408 796 = true)
    (f : Forms p (own (MovingPanels.thirteen k) rows) (wideLambda k) v (wideTrial θ v)) :
    Price p 49.4 (wideCuts θ) v longSel (wideTrial θ v) 0.020 0.063 0.008 1.50 := by
  have h := wide_ends θ
  exact settle (all_wide_own hp k hl hr hc) hv.cap (wide_grid hθ hv.cap) h.1 h.2
    (fun i => wide_shift k i v) (wide_allowance hp hθ hv k hl hr) f
end Wits.Gaussian.V14.Outer.Debit.Moving

namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 15500000
set_option Elab.async false

/-- `Matrix.twelve` (V14NewGramAbstractBridge.lean) for the own panel; `Coverage.complete` is used
unchanged (it holds for every panel). -/
theorem twelve_own {v : Fin 8 → ℝ} {p : Parameters} {θ : ℝ} (hp : p.σ = 5) (hv : Short v)
    (k : Fin 32) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (rows : List (List Int))
    (hc : checked (own (MovingPanels.twelve k) rows) 8 236 728 = true)
    (h : Coverage p (own (MovingPanels.twelve k) rows) (arcLambda k) shortSel (shortTrial k θ v)) :
    Price p 44 (shortCuts θ) v shortSel (shortTrial k θ v) 0.020 0.063 0.008 1.35 := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have H := short_ends θ
  exact short_price_own hp hv k hl hr rows hc
    (h.complete hp (by decide) (envelope12 ha hb k hv) (short_grid ha hb k hv.cap)
      (L:=44) H.1 H.2 (by norm_num) (arc_minimum k) (coeff12 k) (fun i => twelve_shift k i v))

theorem thirteen_own {v : Fin 11 → ℝ} {p : Parameters} {θ : ℝ} (hp : p.σ = 5)
    (hθ : |θ-phase| ≤ 0.12) (hv : Long v) (k : Fin 4) (hl : phase-0.12 + 0.06*k.val ≤ θ)
    (hr : θ ≤ phase-0.12 + 0.06*(k.val+1)) (rows : List (List Int))
    (hc : checked (own (MovingPanels.thirteen k) rows) 11 408 796 = true)
    (h : Coverage p (own (MovingPanels.thirteen k) rows) (wideLambda k) longSel (wideTrial θ v)) :
    Price p 49.4 (wideCuts θ) v longSel (wideTrial θ v) 0.020 0.063 0.008 1.50 := by
  have H := wide_ends θ
  exact wide_price_own hp hθ hv k hl hr rows hc
    (h.complete hp (by decide) (envelopeWide hθ hv) (wide_grid hθ hv.cap)
      (L:=49.4) H.1 H.2 (by norm_num) (wide_minimum k) (coeffWide k) (fun i => wide_shift k i v))

theorem central_own {v : Fin 11 → ℝ} {p : Parameters} {θ : ℝ} (hp : p.σ = 5)
    (hθ : |θ-phase| ≤ 0.002) (hv : Long v) (rows : List (List Int))
    (hc : checked (own panel_local_0 rows) 11 431 911 = true)
    (hq : ratioTest (own panel_local_0 rows) 11 200 995 60 85 positiveVector = true)
    (h : Coverage p (own panel_local_0 rows) Common.lam longSel (localTrial θ v)) :
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.020 0.063 0.008 1.50 ∧
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.060 0.085 0.020 1.50 := by
  have H := actual_ends (Local13.argument θ)
  exact local_price_own hp hθ hv rows hc hq
    (h.complete hp (by decide) (envelopeLocal hθ hv) (local_grid hθ hv.cap)
      (L:=49.4) H.1 H.2 (by norm_num) local_minimum coeffLocal (fun i => local_shift i v))

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
end
end

/-! ### FinRec -/
section
/-! Final assembly of one panel, part 4: `Recorded P S R` from integer sums.
The samples are stored at scale `2^36` per site (mass, deviation, mids, radii); the lifts are
`L (b/48) i / lam i` (cell `b/48` of site `b`); `R i j = RL i j / 2^36`. -/
namespace W19.Rec
open Finset
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Samples mixedSum devSum squareSum height Recorded center)
set_option autoImplicit false

local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "Dm" => Wits.Gaussian.V14.MovingPanels.D

/-- One recorded site at scale `2^36`: mass, deviation, mids and radii by column. -/
structure Site where
  m : ℤ
  d : ℤ
  u : List ℤ
  ρ : List ℤ

def zeroSite : Site := ⟨0,0,[],[]⟩
/-- Entry `j` of a list, `0` outside. -/
def atD (l : List ℤ) (j : ℕ) : ℤ := l.getD j 0

/-- `∑_k F k (site k)` over a list of sites starting at index `k`. -/
def sumIdx (F : ℕ → Site → ℤ) : ℕ → List Site → ℤ
  | _,[] => 0
  | k,s::l => F k s+sumIdx F (k+1) l

theorem sumIdx_eq (F : ℕ → Site → ℤ) : ∀ (l : List Site) (k : ℕ),
    ∑ i ∈ range l.length, ((F (k+i) (l.getD i zeroSite):ℤ):ℝ) = ((sumIdx F k l:ℤ):ℝ)
  | [],k => by simp [sumIdx]
  | s::l,k => by
    rw [List.length_cons,sum_range_succ',sumIdx,Int.cast_add,←sumIdx_eq F l (k+1)]
    have e : ∀ i ∈ range l.length, ((F (k+(i+1)) ((s::l).getD (i+1) zeroSite):ℤ):ℝ) =
        ((F (k+1+i) (l.getD i zeroSite):ℤ):ℝ) := fun i _ => by
      rw [List.getD_cons_succ,show k+(i+1) = k+1+i by omega]
    rw [sum_congr rfl e,List.getD_cons_zero,add_comm]
    rfl

theorem fin_sum {N : ℕ} (sites : List Site) (hN : sites.length = N) (F : ℕ → Site → ℤ) :
    ∑ b : Fin N, ((F b (sites.getD b zeroSite):ℤ):ℝ) = ((sumIdx F 0 sites:ℤ):ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((F k (sites.getD k zeroSite):ℤ):ℝ)) N,←hN]
  have h := sumIdx_eq F sites 0
  simp only [Nat.zero_add] at h
  exact h

/-! ### The integer sums of one entry `(i,j)` -/
def mixI (L : ℕ → ℕ → ℤ) (sites : List Site) (i j : ℕ) : ℤ :=
  sumIdx (fun k s => s.m*atD s.u j*L (k/48) i) 0 sites
def devI (L : ℕ → ℕ → ℤ) (sites : List Site) (i j : ℕ) : ℤ :=
  sumIdx (fun k s => |L (k/48) i| *(s.m*atD s.ρ j+s.d*(|atD s.u j|+atD s.ρ j))) 0 sites
def sqI (sites : List Site) (i j : ℕ) : ℤ :=
  sumIdx (fun _ s => (s.m+s.d)*(|atD s.u i|+atD s.ρ i)*(|atD s.u j|+atD s.ρ j)) 0 sites

/-- The three inequalities of `Recorded` at `(i,j)`, multiplied by `D 2^72 lam i` resp. `D 2^108`. -/
def pairOK (P : PanelM) (L : ℕ → ℕ → ℤ) (lam : ℕ → ℤ) (RL : ℕ → ℕ → ℤ) (sites : List Site)
    (i j : ℕ) : Bool :=
  let MI := mixI L sites i j
  let DI := devI L sites i j
  let sg := Wits.Gaussian.V14.MovingPanels.signed P i j
  let rd := Wits.Gaussian.V14.MovingPanels.rad P i j
  decide ((sg-rd)*2^72*lam i ≤ (MI-DI)*Dm+(if i = j then RL i j else -RL i j)*2^36*lam i*Dm) &&
  (decide (i = j) || decide ((MI+DI)*Dm+RL i j*2^36*lam i*Dm ≤ (sg+rd)*2^72*lam i)) &&
  decide (sqI sites i j*Dm ≤ Wits.Gaussian.V14.MovingPanels.gram P i j*2^108)

def recOK (P : PanelM) (n : ℕ) (L : ℕ → ℕ → ℤ) (lam : ℕ → ℤ) (RL : ℕ → ℕ → ℤ)
    (sites : List Site) : Bool :=
  (List.range n).all fun i => decide (0 < lam i) &&
    (List.range n).all fun j => pairOK P L lam RL sites i j

theorem Dm_pos : (0:ℝ) < (Dm:ℝ) := by
  unfold Wits.Gaussian.V14.MovingPanels.D
  norm_num

section
variable {n N : ℕ} (P : PanelM) (S : Samples n N) (sites : List Site) (L : ℕ → ℕ → ℤ)
  (lam : ℕ → ℤ) (RL : ℕ → ℕ → ℤ)

/-- The samples are read from the sites (scale `2^36`) and the lifts are `L (b/48) i/lam i`. -/
structure Reads : Prop where
  len : sites.length = N
  mass : ∀ b : Fin N, S.mass b = ((sites.getD b zeroSite).m:ℝ)/2^36
  dev : ∀ b : Fin N, S.dev b = ((sites.getD b zeroSite).d:ℝ)/2^36
  mid : ∀ (b : Fin N) (j : Fin n), S.mid b j = (atD (sites.getD b zeroSite).u j:ℝ)/2^36
  radius : ∀ (b : Fin N) (j : Fin n), S.radius b j = (atD (sites.getD b zeroSite).ρ j:ℝ)/2^36
  lift : ∀ (b : Fin N) (i : Fin n), S.lift b i = (L (b/48) i:ℝ)/(lam i:ℝ)

variable {P S sites L lam RL}

theorem Reads.mixed (h : Reads S sites L lam) (i j : Fin n) (hl : 0 < (lam i:ℝ)) :
    mixedSum S.mass S.lift S.mid i j = (mixI L sites i j:ℝ)/(2^72*lam i) := by
  unfold mixedSum mixI
  rw [←fin_sum sites h.len,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [h.mass,h.mid,h.lift]
  push_cast
  ring

theorem Reads.devs (h : Reads S sites L lam) (i j : Fin n) (hl : 0 < (lam i:ℝ)) :
    devSum S i j = (devI L sites i j:ℝ)/(2^72*lam i) := by
  unfold devSum devI
  rw [←fin_sum sites h.len,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [h.mass,h.mid,h.lift,h.dev,h.radius,abs_div,abs_of_pos hl,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^36)]
  push_cast
  ring

theorem Reads.squares (h : Reads S sites L lam) (i j : Fin n) :
    squareSum S i j = (sqI sites i j:ℝ)/2^108 := by
  unfold squareSum sqI height
  rw [←fin_sum sites h.len,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [h.mass,h.mid,h.mid,h.dev,h.radius,h.radius,abs_div,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^36)]
  push_cast
  ring

/-- Soundness of the integer check of `Recorded`. -/
theorem rec_ok (h : Reads S sites L lam) (hc : recOK P n L lam RL sites = true) :
    Recorded P S (fun i j => (RL i j:ℝ)/2^36) := by
  intro i j
  unfold recOK at hc
  rw [List.all_eq_true] at hc
  have hi := hc i (List.mem_range.mpr i.isLt)
  rw [Bool.and_eq_true,List.all_eq_true] at hi
  have hl : (0:ℤ) < lam i := of_decide_eq_true hi.1
  have hl' : (0:ℝ) < lam i := by exact_mod_cast hl
  have hp := hi.2 j (List.mem_range.mpr j.isLt)
  unfold pairOK at hp
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hp
  have hD := Dm_pos
  have hK : (0:ℝ) < 2^72*lam i := by positivity
  dsimp only
  rw [h.mixed i j hl',h.devs i j hl',h.squares i j]
  unfold center
  set MI := mixI L sites i j
  set DI := devI L sites i j
  set sg := Wits.Gaussian.V14.MovingPanels.signed P i j
  set rd := Wits.Gaussian.V14.MovingPanels.rad P i j
  refine ⟨?_,?_,?_⟩
  · have e : ((MI:ℝ)/(2^72*lam i)-DI/(2^72*lam i)+(if i = j then (RL i j:ℝ)/2^36 else -((RL i j:ℝ)/2^36)))-
        ((sg:ℝ)/Dm-rd/Dm) =
        (((MI:ℝ)-DI)*Dm+(if (i:ℕ) = j then (RL i j:ℝ) else -(RL i j:ℝ))*2^36*lam i*Dm-
          (sg-rd)*2^72*lam i)/(Dm*(2^72*lam i)) := by
      by_cases hij : i = j
      · have hij' : (i:ℕ) = j := congrArg Fin.val hij
        rw [if_pos hij,if_pos hij']
        (ring_nf; field_simp; ring)
      · have hij' : (i:ℕ) ≠ j := fun e => hij (Fin.ext e)
        rw [if_neg hij,if_neg hij']
        (ring_nf; field_simp; ring)
    have h₁' : ((sg:ℝ)-rd)*2^72*lam i ≤ ((MI:ℝ)-DI)*Dm+
        (if (i:ℕ) = j then (RL i j:ℝ) else -(RL i j:ℝ))*2^36*lam i*Dm := by
      have e : ((if (i:ℕ) = j then RL i j else -RL i j : ℤ):ℝ) =
          (if (i:ℕ) = j then (RL i j:ℝ) else -(RL i j:ℝ)) := by
        split_ifs <;> push_cast <;> rfl
      rw [←e]
      exact_mod_cast h₁
    have : 0 ≤ ((MI:ℝ)/(2^72*lam i)-DI/(2^72*lam i)+
        (if i = j then (RL i j:ℝ)/2^36 else -((RL i j:ℝ)/2^36)))-((sg:ℝ)/Dm-rd/Dm) := by
      rw [e]
      exact div_nonneg (by linarith) (mul_pos hD hK).le
    linarith
  · intro hij
    have hij' : (i:ℕ) ≠ j := fun e => hij (Fin.ext e)
    have h₂' := h₂.resolve_left hij'
    have h₂'' : ((MI:ℝ)+DI)*Dm+(RL i j:ℝ)*2^36*lam i*Dm ≤ ((sg:ℝ)+rd)*2^72*lam i := by
      exact_mod_cast h₂'
    have e : ((sg:ℝ)/Dm+rd/Dm)-((MI:ℝ)/(2^72*lam i)+DI/(2^72*lam i)+(RL i j:ℝ)/2^36) =
        (((sg:ℝ)+rd)*2^72*lam i-(((MI:ℝ)+DI)*Dm+(RL i j:ℝ)*2^36*lam i*Dm))/(Dm*(2^72*lam i)) := by
      field_simp
    have : 0 ≤ ((sg:ℝ)/Dm+rd/Dm)-((MI:ℝ)/(2^72*lam i)+DI/(2^72*lam i)+(RL i j:ℝ)/2^36) := by
      rw [e]
      exact div_nonneg (by linarith) (mul_pos hD hK).le
    linarith
  · have h₃' : (sqI sites i j:ℝ)*Dm ≤ (Wits.Gaussian.V14.MovingPanels.gram P i j:ℝ)*2^108 := by
      exact_mod_cast h₃
    rw [div_le_div_iff₀ (by positivity) hD]
    exact h₃'
end

end W19.Rec
end

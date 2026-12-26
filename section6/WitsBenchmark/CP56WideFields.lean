/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP52OuterAll_T

@[expose] public section

namespace Wits.Gaussian.V14.Phase.WideHorner
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option exponentiation.threshold 3200
set_option Elab.async false

def oldStage (a : Int) : Nat → Int
  | 0 => unit430
  | k+1 => unit430 + a*oldStage a k/(((82-k:Nat):Int)*(unit430:Int))

def oldSquare (a : Int) : Nat → Int
  | 0 => a
  | k+1 => oldSquare a k * oldSquare a k/(unit430:Int)

def expand (x : Nat) : Nat → Nat
  | 0 => unit430
  | k+1 =>
    let t := Nat.mul (Nat.sub 82 k) unit430
    Nat.div (Nat.sub (Nat.mul unit430 t) (Nat.mul x (expand x k))) t

def powers (y : Nat) : Nat → Nat
  | 0 => y
  | k+1 =>
    let t := powers y k
    Nat.shiftRight (Nat.mul t t) 430

theorem cast_div (x y : Nat) : ((x / y : Nat):Int) = (x:Int) / (y:Int) := rfl

theorem stage_agrees (x : Nat) (hx : x ≤ unit430) (j : Nat) (hj : j ≤ 82) :
    (expand x j:Int) = oldStage (-(x:Int)) j ∧ expand x j ≤ unit430 := by
  induction j with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ j ih =>
    obtain ⟨he,hb⟩ := ih (by omega)
    let t := (82-j)*unit430
    have ht : unit430 ≤ t := Nat.le_mul_of_pos_left _ (by omega)
    have hh : x * expand x j ≤ unit430*t := Nat.mul_le_mul hx (Nat.le_trans hb ht)
    have hn : (t:Int) ≠ 0 := Int.ofNat_ne_zero.mpr
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < unit430) ht))
    rw [oldStage,←he]
    change (((unit430*t - x*expand x j)/t:Nat):Int) =
        (unit430:Int) + -(x:Int)*(expand x j:Int)/(((82-j:Nat):Int)*(unit430:Int)) ∧
        (unit430*t - x*expand x j)/t ≤ unit430
    constructor
    · rw [cast_div,Int.ofNat_sub hh,Int.natCast_mul unit430 t,Int.natCast_mul x (expand x j),
        Int.sub_eq_add_neg,Int.mul_add_ediv_right _ _ hn,Int.neg_mul]
      rw [show (t:Int) = ((82-j:Nat):Int)*(unit430:Int) from Int.natCast_mul _ _]
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm t unit430]
      exact Nat.sub_le _ _

theorem powers_agree (y j : Nat) : (powers y j:Int) = oldSquare (y:Int) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [oldSquare,←ih]
    change (((powers y j * powers y j) >>> 430:Nat):Int) = _
    rw [Nat.shiftRight_eq_div_pow,cast_div,Int.natCast_mul]
    rfl

def exponential (x : Int) :=
  if -(unit430:Int) ≤ x ∧ x ≤ 0 then (powers (expand (-x).toNat 82) 10:Int)
  else oldSquare (oldStage x 82) 10

theorem exponential_agrees (x : Int) :
    exponential x = oldSquare (oldStage x 82) 10 := by
  unfold exponential
  split
  · next h =>
      have hx : (-x).toNat ≤ unit430 := Int.toNat_le.mpr (by omega)
      rw [powers_agree,(stage_agrees _ hx _ (by decide)).1,
        Int.toNat_of_nonneg (by omega : 0 ≤ -x),Int.neg_neg]
  · rfl

def normalizer : Nat :=
  1106135170572500695891942218396651242823468309379380347383926950216250597869443342636461845530322797379299938479018464551288855599

def gap (u : Int) (r : Bool) :=
  let e := u*135-leftIndex ⟨0,u,0,0,0,0,0,false,0⟩*(unit430:Int)
  if r then (unit430:Int)-e else e

def start (z : Int) :=
  (normalizer:Int)*exponential (-(z^2)/(2*1024*135^2*(unit430:Int)))/(unit430:Int)
def ratio (z : Int) := exponential (-(2*z+(unit430:Int))/(2*1024*135^2))
def seed (p : RayRow) :=
  let l := gap p.u false
  let r := gap p.u true
  decide (((start l).toNat, (ratio l).toNat, (start r).toNat, (ratio r).toNat) = (p.a,p.b,p.d,p.e))

end Wits.Gaussian.V14.Phase.WideHorner

noncomputable section
namespace Wits.Gaussian.V14.Phase.WideHorner
open V13.FixedPath V13.FixedPath.WideSample
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 3200
set_option Elab.async false

theorem oldStage_eq (x : Int) (j : Nat) : oldStage x j = phaseStage x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [oldStage,phaseStage,ih]; rfl

theorem oldSquare_eq (x : Int) (j : Nat) : oldSquare x j = phaseSquare x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [oldSquare,phaseSquare,ih]; rfl

theorem exp_eq (x : Int) : exponential x = e7 x := by
  rw [exponential_agrees,oldStage_eq,oldSquare_eq,e7]

theorem seed_eq (p : RayRow) : seed p = seedCheck7 p := by
  simp only [seed,start,ratio,exp_eq]
  rfl

theorem seed_all {rs : List RayRow} (h : rs.all seed = true) : rs.all seedCheck7 = true := by
  rw [show seed = seedCheck7 from funext seed_eq] at h
  exact h

def compactSource (x d : Int) :=
  (c430:Int)*exponential (-(x^2)*d430/(50*d^2*1024))/(5*(d430:Int))

theorem compactSource_eq (x d : Int) : compactSource x d = rawSource x d := by
  rw [compactSource,exp_eq]
  rfl

def compactMass (n : Fin 8) (i : Fin 13) (j : Fin 48) :=
  compactSource (outer_nodeX7 n i j) outer_nodeD7 *
    outer_span7 n i * weightW j / outer_nodeD7

theorem compactMass_eq : compactMass = outer_mass7 := by
  funext n i j
  simp only [compactMass,outer_mass7,outer_source7,compactSource_eq]

def compactField (n : Fin 8) (v : Targets) (i : Fin 13) (j : Fin 48) : Fields7 :=
  ⟨outer_nodeA7 n i j,outer_nodeS7 n i j,compactMass n i j,true,v.force i j⟩

def compactPanel (n : Fin 8) (v : Targets) (i : Fin 13) :=
  List.ofFn (compactField n v i)

theorem compactPanel_eq (n : Fin 8) (v : Targets) (i : Fin 13) :
    compactPanel n v i = outer_boardPanel7 n v i := by
  have hh : compactField n v i = outer_core7 n v i := by
    funext j
    simp only [compactField,outer_core7,compactMass_eq]
  rw [compactPanel,hh,outer_boardPanel7]

end Wits.Gaussian.V14.Phase.WideHorner
end

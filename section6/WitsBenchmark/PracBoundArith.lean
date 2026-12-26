/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP85TallyTrialBins_M
public import WitsBenchmark.PracAvg

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

def pe (x : ℝ) : P → ℝ
  | [] => 0
  | a::p => a+x*pe x p
def be (x z : ℝ) : B → ℝ
  | [] => 0
  | p::f => pe x p+z*be x z f
def ev (x z : ℝ) (F : Q) := be x z F.num / den F

theorem pe_plus (p q : P) : pe x (plus p q) = pe x p + pe x q := by
  induction p generalizing q with
  | nil => simp [plus,pe]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,pe]
    | cons b q =>
      rw [plus,pe,pe,pe,ih]
      push_cast
      ring

theorem pe_scale (i : ℤ) (p : P) : pe x (scale i p) = i*pe x p := by
  induction p with
  | nil => simp [scale,pe]
  | cons a p ih =>
    rw [scale,pe,ih,pe]
    push_cast
    ring

theorem pe_times (p q : P) : pe x (times p q) = pe x p * pe x q := by
  induction p with
  | nil => simp [times,pe]
  | cons a p ih =>
    rw [times,pe_plus,pe_scale,pe,ih,pe]
    push_cast
    ring

theorem be_plus (f g : B) : be x z (bplus f g) = be x z f + be x z g := by
  induction f generalizing g with
  | nil => simp [bplus,be]
  | cons a f ih =>
    cases g with
    | nil => simp [bplus,be]
    | cons b g =>
      rw [bplus,be,be,be,ih,pe_plus]
      ring

theorem be_stretch (i : ℤ) (f : B) : be x z (stretch i f) = i*be x z f := by
  induction f with
  | nil => simp [stretch,be]
  | cons a f ih =>
    rw [stretch,be,ih,be,pe_scale]
    ring

theorem be_lift (p : P) (f : B) : be x z (liftP p f) = pe x p * be x z f := by
  induction f with
  | nil => simp [liftP,be]
  | cons a f ih =>
    rw [liftP,be,ih,be,pe_times]
    ring

theorem be_prod (f g : B) : be x z (prodB f g) = be x z f * be x z g := by
  induction f with
  | nil => simp [prodB,be]
  | cons a f ih =>
    rw [prodB,be_plus,be_lift,be,pe,ih,be]
    ring

theorem den_pos (F : Q) : 0 < den F := Nat.succ_pos _

theorem ev_mul (F G : Q) : ev x z (mulQ F G) = ev x z F * ev x z G := by
  have hd : den (mulQ F G) = den F * den G := Nat.sub_add_cancel (Nat.mul_pos (den_pos F) (den_pos G))
  rw [ev,hd,ev,ev]
  simp only [mulQ,be_prod,Nat.cast_mul,div_mul_div_comm]

theorem ev_neg (F : Q) : ev x z (negQ F) = -ev x z F := by
  simp [ev,negQ,den,be_stretch,neg_div]

theorem ev_plus (F G : Q) : ev x z (plusQ F G) = ev x z F + ev x z G := by
  have h1 : (den F:ℝ) ≠ 0 := by exact_mod_cast (den_pos F).ne'
  have h2 : (den G:ℝ) ≠ 0 := by exact_mod_cast (den_pos G).ne'
  by_cases he : den F = den G
  · rw [ev,ev,ev,show den (plusQ F G) = den F by rw [plusQ,if_pos he];rfl]
    rw [show (plusQ F G).num = bplus F.num G.num by simp [plusQ,he],be_plus,he,add_div]
  have hd : den (plusQ F G) = den F * den G := by
    rw [plusQ,if_neg he];exact Nat.sub_add_cancel (Nat.mul_pos (den_pos F) (den_pos G))
  rw [ev,hd,ev,ev,plusQ,if_neg he]
  simp only [be_plus,be_stretch,Nat.cast_mul,Int.cast_natCast,Int.ofNat_eq_natCast]
  field_simp

end Wits.Gaussian.Local.Low.Probe

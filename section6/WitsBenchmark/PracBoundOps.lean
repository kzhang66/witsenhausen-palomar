/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundMove_M
public import WitsBenchmark.PracBoundCalc

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem q_add (F G : Q) : ev x z (F+G) = ev x z F + ev x z G := ev_plus F G
theorem q_mul (F G : Q) : ev x z (F*G) = ev x z F * ev x z G := ev_mul F G
theorem q_neg (F : Q) : ev x z (-F) = -ev x z F := ev_neg F
theorem q_sub (F G : Q) : ev x z (F-G) = ev x z F - ev x z G := by
  rw [show F-G=plusQ F (negQ G) from rfl,ev_plus,ev_neg,sub_eq_add_neg]
theorem q_dbl (F : Q) : ev x z (dbl F) = 2*ev x z F := by rw [dbl,q_add,two_mul]
theorem q_sqr (F : Q) : ev x z (sqr F) = (ev x z F)^2 := by rw [sqr,q_mul,sq]
theorem q_val (n : ℕ) : ev x z (val n) = (n:ℝ)/1000000 := by
  rw [val,ev_div,ev_const]
  norm_num
theorem q_wide (n : ℕ) : ev x z (wide n) = (n:ℝ)/10^9 := by
  rw [wide,ev_div,ev_const]
  norm_num
theorem q_unity : ev x z unity = 1 := by rw [unity,ev_const];norm_num
def disp (v : Data) (x : ℝ) := pe x (delta v) / 2000000
def center (v : Data) := ((v.left:ℝ)+v.right)/2000000
def profile (v : Data) (z : ℝ) := pe z v.pol/10^38
theorem q_arg (v : Data) : ev x z (arg v) = disp v x := by
  rw [arg,ev_div,ev_p]; norm_num [disp,S]
theorem q_mid (v : Data) : ev x z (mid v) = center v := by
  rw [mid,ev_div,ev_const]; norm_num [center,S]
theorem q_gap (v : Data) :
    ev x z (unitGap v) = 1+(center v)^2-(disp v x)^2 := by
  rw [unitGap,q_sub,q_add,q_unity,q_sqr,q_mid,q_sqr,q_arg]
theorem q_marker (v : Data) : ev x z (marker v) = profile v z := by
  rw [marker,ev_div,ev_proxy];norm_num [profile]
theorem pe_cont (p : P) : Continuous (fun x => pe x p) := by
  induction p with
  | nil => simp only [pe]; fun_prop
  | cons a p ih => simp only [pe]; fun_prop
theorem be_cont (x : ℝ) (f : B) : Continuous (fun z => be x z f) := by
  induction f with
  | nil => simp only [be]; fun_prop
  | cons a f ih => simp only [be]; fun_prop
theorem ev_cont (x : ℝ) (F : Q) : Continuous (fun z => ev x z F) :=
  (be_cont _ _).div_const _

end Wits.Gaussian.Local.Low.Probe

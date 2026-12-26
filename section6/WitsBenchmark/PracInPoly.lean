/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInMin

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def u2 (x : ℝ) := x^2+1
def u3 (x : ℝ) := x^3+3*x
def u4 (x : ℝ) := x^4+3
def h2 (x : ℝ) := x^2-1
def h3 (x : ℝ) := x^3-3*x
def h4 (x : ℝ) := x^4-6*x^2+3

def weight (k u z : ℝ) := -z*(1+z/5)*(k-u*z)
def wd (k u z : ℝ) := -k+(2*u-0.4*k)*z+0.6*u*z^2
def wdd (k u z : ℝ) := 2*u-0.4*k+1.2*u*z
def w0 (k u n : ℝ) := (k+u*n)*n
def w1 (k u n : ℝ) := k+3*u*n
def w2 (k u : ℝ) := 0.4*k+4*u
def w3 (u : ℝ) := 1.2*u
def pay2 (k u m n : ℝ) := w2 k u+2*m*w1 k u n+u2 m*w0 k u n
def pay3 (k u m n : ℝ) := w3 u+3*m*w2 k u+3*u2 m*w1 k u n+u3 m*w0 k u n

def highS (s : ℝ) := |s| + 0.05
def highZ (z : ℝ) := |z| + 0.025

def aPoly (s k u z : ℝ) :=
  h2 s/2-weight k u z-(u4 (highS s)+pay2 k u (highS s) (highZ z))/6400

def bPoly (s t e k u z g : ℝ) :=
  e*(-(2*s+t*h2 s)+wd k u z-(s+g)*weight k u z) -
    (6*u3 (highS s)+1.2*u4 (highS s)+pay3 k u (highS s) (highZ z)+g*pay2 k u (highS s) (highZ z))/6400

def aBase (h z : ℝ) := h*z-|h| * u3 (highZ z)/6400
def bBase (e h z : ℝ) := -2*e*h-2*|h| * u2 (highZ z)/6400

theorem cast_abs (i : ℤ) : (((i.natAbs:Int):ℤ):ℝ) = |(i:ℝ)| := by
  rw [Int.natCast_natAbs,Int.cast_abs]

theorem poly_a (s k u z : ℤ) :
    scaled (polyA s k u z) = aPoly (size s) (size k) (size u) (size z) := by
  unfold scaled amp polyA p0 dTwo a2 a4 y0 y1 y2
  unfold aPoly size weight h2 u4 highS highZ pay2 w2 w1 w0 u2
  simp only [Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_pow,cast_abs,
    Int.cast_ofNat,abs_div,abs_of_pos (show (0:ℝ)<1000 by norm_num)]
  ring

theorem poly_b (s t e k u z g : ℤ) :
    scaled (polyB s t e k u z g) =
      bPoly (size s) (size t) (e:ℝ) (size k) (size u) (size z) (size g) := by
  unfold scaled amp polyB p0 p1 dThree dTwo a2 a3 a4 y0 y1 y2 y3
  unfold bPoly size weight wd h2 highS highZ pay2 pay3 w3 w2 w1 w0 u2 u3 u4
  simp only [Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_pow,cast_abs,
    Int.cast_ofNat,abs_div,abs_of_pos (show (0:ℝ)<1000 by norm_num)]
  ring

theorem base_a (h z : ℤ) :
    scaled (baseA h z) = aBase (size h) (size z) := by
  unfold scaled amp baseA a3 aBase u3 highZ size
  simp only [Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_pow,cast_abs,
    Int.cast_ofNat,abs_div,abs_of_pos (show (0:ℝ)<1000 by norm_num)]
  ring

theorem base_b (e h z : ℤ) :
    scaled (baseB e h z) = bBase (e:ℝ) (size h) (size z) := by
  unfold scaled amp baseB a2 bBase u2 highZ size
  simp only [Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_pow,cast_abs,
    Int.cast_ofNat,abs_div,abs_of_pos (show (0:ℝ)<1000 by norm_num)]
  ring

end Wits.Gaussian.Local.Low.Incoming

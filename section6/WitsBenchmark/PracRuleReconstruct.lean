/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRulePolyI

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw
variable {D : ℤ} {c : Raw.Cell} {d : Node}

def xn (c : Raw.Cell) (d : Node) := (c.1+c.2.1)*base+(c.2.1-c.1)*d.1
def xd (D : ℤ) := 2*D*base

theorem coded_location (hd : 0 < D) (c : Raw.Cell) (d : Node) :
    loc (decodeCell D c) d = (xn c d:ℝ)/(xd D:ℝ) := by
  have hb : (0:ℝ)<base := Int.cast_pos.mpr base_pos
  have hD : (0:ℝ)<D := Int.cast_pos.mpr hd
  simp only [loc,position,center,half,decodeCell,recover,abscissa,xn,xd]
  rw [← show (base:ℝ)=(scale:ℝ) by exact_mod_cast base_code]
  push_cast
  field_simp

theorem xd_pos (hd : 0 < D) : 0 < xd D :=
  mul_pos (mul_pos (by norm_num) hd) base_pos

theorem coded_signal (hd : 0 < D) (c : Raw.Cell) (hn : d ∈ nodes) :
    out (decodeCell D c) d =
      (polyI d.1 c.2.2 1 d.1:ℝ)/((D*base^c.2.2.length:ℤ):ℝ) := by
  have hx := abs_le.mp (proper hn).1.le
  have hb : (0:ℝ)<base := Int.cast_pos.mpr base_pos
  have hD : (0:ℝ)<D := Int.cast_pos.mpr hd
  have he : (d.1:ℝ)=(base:ℝ)*abscissa d := by
    rw [abscissa,← show (base:ℝ)=(scale:ℝ) by exact_mod_cast base_code]
    field_simp
  have ha : ((1:ℤ):ℝ)=(base:ℝ)^0*trig (abscissa d) 0 := by simp [trig]
  have hc : (d.1:ℝ)=(base:ℝ)^(0+1)*trig (abscissa d) (0+1) := by
    simpa [trig,Real.cos_arccos hx.1 hx.2] using he
  rw [column_poly (show abscissa d ∈ Icc (-1:ℝ) 1 from hx) he hd _ 0 ha hc,
    zero_add,Int.cast_mul,Int.cast_pow]
  rw [mul_div_cancel_left₀ _ (mul_pos hD (pow_pos hb c.2.2.length)).ne']
  rfl

theorem coded_exponent (hd : 0 < D) (c : Raw.Cell) (d : Node) :
    exponential (-(xn c d)^2) (50*(xd D)^2) = expLo (-(loc (decodeCell D c) d)^2/50) := by
  have hh := xd_pos hd
  rw [exponential_code _ (by positivity),coded_location hd]
  push_cast
  congr 1
  ring

end Wits.Gaussian.Reference.Rule

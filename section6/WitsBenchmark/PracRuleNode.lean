/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRulePhysical
public import WitsBenchmark.PracRuleConstant
public import WitsBenchmark.PracRuleSquaring

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers Central

def loc (c : Piece) (n : Node) := position c (abscissa n)
def out (c : Piece) (n : Node) := signal c (abscissa n)
def qty (c : Piece) (n : Node) := weight n * half c * dens classical (loc c n)
def raw (a x : ℝ) := a*((C:ℝ)/S)*cents (expLo (-x^2/50))
def fixedQty (c : Piece) (n : Node) := round (raw (weight n*half c/5) (loc c n))

variable {c : Piece} {d : Node}

theorem fixed_mass (c : Piece) (d : Node) :
    fixedQty c d = ⌊weight d * (c.2.1-c.1) * C *
      (expLo (-(loc c d)^2/50):ℝ)/(10*S)⌋ := by
  unfold fixedQty round raw half cents
  congr 1
  have hs := positive
  field_simp
  ring

theorem loc_le (hc : ValidCell c) (hd : d ∈ nodes) : |loc c d| ≤ 94 := by
  have hh : 0 < half c := by linarith [hc.2.1]
  unfold loc position
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hh]
  have hu := mul_le_of_le_one_right hh.le (proper hd).1.le
  linarith only [hu,hc.1,hc.2.2.1]

theorem mass_coeff (hc : ValidCell c) (hd : d ∈ nodes) :
    0 ≤ weight d*half c/5 ∧ weight d*half c/5 ≤ 1.3 := by
  obtain ⟨_,h1,h2⟩ := proper hd
  have hh : 0 ≤ half c := by linarith [hc.2.1]
  have hw : 0 ≤ weight d := by linarith
  exact ⟨by positivity,by linarith only [mul_le_of_le_one_left hh h2.le,hc.2.2.1]⟩

theorem raw_bound (ha : 0 ≤ a) (hb : a ≤ 1.3) (hx : |x| ≤ 94) :
    0 ≤ raw a x ∧ raw a x ≤ a*unitFactor*exp (-x^2/50) ∧
    a*unitFactor*exp (-x^2/50)-raw a x ≤ 10000*unitErr := by
  obtain ⟨hc,hu,hv⟩ := precise_constant
  have hn : -x^2/50 ≤ 0 := by nlinarith [sq_nonneg x]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  obtain ⟨h0,h1,h2⟩ := lower_exponential (by linarith only [hh] : -200 ≤ -x^2/50) hn
  have hf : 0 ≤ unitFactor := hc.trans hu
  have hp := unit_positive
  unfold raw
  refine ⟨mul_nonneg (mul_nonneg ha hc) h0,mul_le_mul (mul_le_mul_of_nonneg_left hu ha) h1 h0 (mul_nonneg ha hf),?_⟩
  have h3 := mul_le_mul (sub_le_iff_le_add'.mpr hv) (Real.exp_le_one_iff.mpr hn)
    (Real.exp_pos _).le (by positivity)
  have h4 := mul_le_mul (hu.trans Local.Low.GridBound.unit_upper) h2.le
    (sub_nonneg.mpr h1) (by norm_num)
  have h5 : unitFactor*exp (-x^2/50)-(C:ℝ)/S*cents (expLo (-x^2/50)) ≤ 4000*unitErr := by
    linarith only [h3,h4,hp]
  linarith only [mul_le_mul_of_nonneg_left h5 ha,mul_le_mul_of_nonneg_right hb hp.le,hp]

end Wits.Gaussian.Reference.Rule

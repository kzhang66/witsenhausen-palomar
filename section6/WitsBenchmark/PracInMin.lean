/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInDensity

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

variable {N M J₀ : ℤ}
theorem concave_part (ha : a ≤ 0) (hv : v ∈ Icc (0:ℝ) l) :
    min 0 (a*l^2+b*l) ≤ a*v^2+b*v := by
  rcases le_total 0 (a*v+b) with h|h
  · apply le_trans (min_le_left ..)
    linarith only [mul_nonneg hv.1 h]
  apply le_trans (min_le_right ..)
  have h1 := mul_le_mul_of_nonpos_right hv.2 ha
  have h2 := mul_le_mul_of_nonpos_right hv.2 h
  have h3 := mul_le_mul_of_nonneg_right h1 (hv.1.trans hv.2)
  linarith only [h2,h3]

theorem end_part (ha : 0 < a) (hb : -(b*10000) ≥ 2*a*l)
    (hv : v ∈ Icc (0:ℝ) l) : a*l^2+b*10000*l ≤ a*v^2+b*10000*v := by
  linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hv.2),
    mul_nonneg ha.le (sq_nonneg (l-v))]

theorem minimum (hv : v ∈ Icc (0:ℝ) (J₀:ℝ)) :
    (quad N M J₀:ℝ) ≤ N*v^2+(M:ℝ)*10000*v := by
  rw [quad]
  split
  next h =>
    have ha : (0:ℝ) < N := by exact_mod_cast h.1
    apply le_trans (quotient_below (by rw [Int.cast_mul,Int.cast_ofNat];positivity))
    rw [div_le_iff₀ (by rw [Int.cast_mul,Int.cast_ofNat];positivity)]
    push_cast
    linarith only [sq_nonneg (2*(N:ℝ)*v+M*10000)]
  next h =>
    rw [Int.cast_min,Int.cast_zero,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_mul,Int.cast_mul,
      Int.cast_ofNat,mul_right_comm (M:ℝ) (J₀:ℝ)]
    rcases le_or_gt N 0 with hn|hn
    · exact concave_part (by exact_mod_cast hn) hv
    rcases le_or_gt 0 M with hm|hm
    · have hp := hv.1
      exact le_trans (min_le_left ..) (by positivity)
    have h1 : 2*N*J₀ < -M*10000 := lt_of_not_ge (fun h' => h ⟨hn,hm,h'⟩)
    apply le_trans (min_le_right ..)
    apply end_part (by exact_mod_cast hn) _ hv
    rw [← neg_mul]
    exact_mod_cast h1.le

def scaled (i : ℤ) := (i:ℝ)/amp
def money (i : ℤ) := (i:ℝ)/total
def coeff (i : ℤ) := (i:ℝ)/((amp:ℝ)*10^10)

theorem paid (hv : v ∈ Icc (0:ℝ) (Rise.read J₀)) :
    money (quad N M J₀) ≤ coeff N*v^2+coeff M*v := by
  have h0 := hv.2
  rw [Rise.read,le_div_iff₀ (by norm_num)] at h0
  have h1 := minimum (N:=N) (M:=M) (v:=v*10000) ⟨mul_nonneg hv.1 (by norm_num),h0⟩
  unfold money coeff total amp
  push_cast
  linarith only [h1]

theorem estimated {k : ℤ} (hi : |coord N| ≤ 8) :
    coeff (weigh (downPdf N) (upPdf N) k) ≤ bell (coord N)*scaled k := by
  have hh := pdf_box hi
  unfold coeff weigh scaled
  rw [Int.cast_min,Int.cast_mul,Int.cast_mul]
  have hp : (0:ℝ) < amp := by norm_num [amp]
  rw [div_le_iff₀ (by positivity)]
  rw [show bell (coord N)*((k:ℝ)/amp)*((amp:ℝ)*10^10)= bell (coord N)*k*10^10 by field_simp]
  unfold pdf at hh
  rcases le_total (k:ℝ) 0 with h|h
  · apply le_trans (min_le_right ..)
    linarith only [mul_le_mul_of_nonpos_right hh.2 h]
  apply le_trans (min_le_left ..)
  linarith only [mul_le_mul_of_nonneg_right hh.1 h]

end Wits.Gaussian.Local.Low.Incoming

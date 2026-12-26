/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDrift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

variable {p q : Side} {P Q : ℝ}

def fee (w z t : ℝ) := (2*z+2*|C z| *(2*w))*t+|C z| *t^2
def facing (s : Side) (w z : ℝ) :=
  max (z-C z*(s.dist-s.back-w^2/(s.dist-2*w)-z)) 0 * L s w z
def sideLoss (p q : Side) (w z : ℝ) :=
  if z < 1 then fee w z (L p w z)+fee w z (N q w z) else facing p w z
def ell (s : Side) (w z : ℝ) := sideLoss s s w z
def debit (p q : Side) (w z : ℝ) :=
  if 0 ≤ z then sideLoss p q w |z| else sideLoss q p w |z|

theorem fee_mono (hw : 0 ≤ w) (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : x ≤ y) :
    fee w z x ≤ fee w z y :=
  add_le_add (mul_le_mul_of_nonneg_left hy (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy 2) (abs_nonneg _))

theorem fee_sum (hp : 0 ≤ P) (hq : 0 ≤ Q) (he : d=P-Q)
    (hz : 0 ≤ z) (ht : |t| ≤ 2*w) :
    0 ≤ C z*(d^2+2*t*d)-2*z*d+(fee w z P+fee w z Q) := by
  have hw : 0 ≤ w := by linarith [abs_nonneg t]
  have hd : |d| ≤ P+Q := abs_le.mpr ⟨by linarith,by linarith⟩
  have hs : d^2 ≤ P^2+Q^2 := by rw [he]; nlinarith
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul ht hd (abs_nonneg _) (by positivity)) (abs_nonneg (C z))
  have hu := neg_le_abs (C z*(t*d))
  simp only [abs_mul] at hu
  unfold fee
  linarith only [hh,hu,mul_le_mul_of_nonneg_left (hd.trans' (le_abs_self _)) hz,
    mul_le_mul_of_nonneg_right (neg_le_abs (C z)) (sq_nonneg d),
    mul_le_mul_of_nonneg_left hs (abs_nonneg (C z))]

theorem Side.cost (s : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    w^2/(s.dist-2*w) ≤ 1 := by
  rw [div_le_iff₀ (by linarith [s.far] : 0 < s.dist-2*w)]
  nlinarith [s.far]

theorem facing_sum (hw : 0 < w) (hc : w ≤ 0.52) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (he : d=P-Q) (hz : 1 ≤ z) (ht : |t| ≤ 2*w) (hb : -p.back ≤ t)
    (hl : P ≤ L p w z)
    (hv : extCoeff p w t*P+extCoeff q w (-t)*Q ≤ d^2+r) :
    0 ≤ C z*(d^2+2*t*d)-2*z*d+(z*d+C z*r-z*C z*d)+facing p w z := by
  have hC : 0 ≤ C z := by unfold C; nlinarith
  have hQ : 0 ≤ (C z*(q.dist-t-w^2/(q.dist-2*w)+z)+z)*Q := by
    have hc' : 0 ≤ q.dist-t-w^2/(q.dist-2*w)+z := by
      linarith only [q.far,hz,hc,q.cost hw hc,(le_abs_self t).trans ht]
    have h0 : 0 ≤ z := by linarith
    positivity
  have hP := mul_le_mul (le_max_left (z-C z*(p.dist-p.back-w^2/(p.dist-2*w)-z)) 0)
    hl hp (le_max_right _ _)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC) hp
  have hv' := mul_le_mul_of_nonneg_left hv hC
  unfold extCoeff at hv'
  unfold facing
  subst d
  linarith only [hh,hQ,hP,hv']

theorem oriented (hw : 0 < w) (hc : w ≤ 0.52) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (he : d=P-Q) (hz : 0 ≤ z) (ht : |t| ≤ 2*w) (hb : -p.back ≤ t)
    (hl : P ≤ L p w z ∧ Q ≤ N q w z)
    (hv : extCoeff p w t*P+extCoeff q w (-t)*Q ≤ d^2+r) :
    0 ≤ C z*(d^2+2*t*d)-2*z*d+
      (if z<1 then 0 else z*d+C z*r-z*C z*d)+sideLoss p q w z := by
  unfold sideLoss
  split
  · linarith only [fee_sum hp hq he hz ht,fee_mono hw.le hz hp hl.1,fee_mono hw.le hz hq hl.2]
  exact facing_sum hw hc hp hq he (by linarith) ht hb hl.1 hv

end Wits.Gaussian.Local.Scatter

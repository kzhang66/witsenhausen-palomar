/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayMeanTests

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {g z p l : ℝ}
def q (p l z x : ℝ) := p/(p+l*φ x z)
def h (p l z x : ℝ) := φ x z*q p l z x
def f (g p l z x : ℝ) := (x-g)^2*h p l z x
def j1 (g p l z x : ℝ) :=
  (2*(x-g) - (x-g)^2*(x-z)*q p l z x) * h p l z x
def j2 (g p l z x : ℝ) :=
  (2 - 4*(x-g)*(x-z)*q p l z x +
    (x-g)^2*q p l z x*((2*q p l z x-1)*(x-z)^2-1)) * h p l z x

theorem gaussian_d (x z : ℝ) :
    HasDerivAt (fun v => φ v z) (-(x-z)*φ x z) x := by
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one,mul_one]
  have he := (((((hasDerivAt_id' x).const_sub z).pow 2).neg.div_const 2).exp).const_mul
    (Real.sqrt (2*Real.pi))⁻¹
  convert he using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem q_d (hp : 0 < p) (hl : 0 ≤ l) (x z : ℝ) :
    HasDerivAt (q p l z) ((x-z)*q p l z x*(1-q p l z x)) x := by
  have hd : 0 < p+l*φ x z := add_pos_of_pos_of_nonneg hp (mul_nonneg hl (phi_pos ..).le)
  have he := (hasDerivAt_const x p).div (((gaussian_d x z).const_mul l).const_add p) hd.ne'
  unfold q
  convert he using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  field_simp
  ring

theorem h_d (hp : 0 < p) (hl : 0 ≤ l) (x z : ℝ) :
    HasDerivAt (h p l z) (-(x-z)*q p l z x*h p l z x) x := by
  convert (gaussian_d x z).mul (q_d hp hl x z) using 1
  try any_goals (funext _; rfl)
  unfold h
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem f_d (hp : 0 < p) (hl : 0 ≤ l) (x z g : ℝ) :
    HasDerivAt (f g p l z) (j1 g p l z x) x := by
  convert (((hasDerivAt_id' x).sub_const g).pow 2).mul (h_d hp hl x z) using 1
  try any_goals (funext _; rfl)
  unfold j1
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem j1_d (hp : 0 < p) (hl : 0 ≤ l) (x z g : ℝ) :
    HasDerivAt (j1 g p l z) (j2 g p l z x) x := by
  have hy := (hasDerivAt_id' x).sub_const g
  have hz := (hasDerivAt_id' x).sub_const z
  have hu := ((hy.const_mul 2).sub (((hy.pow 2).mul hz).mul (q_d hp hl x z))).mul (h_d hp hl x z)
  convert hu using 1
  try any_goals (funext _; rfl)
  unfold j2
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

def signal (d t q : ℝ) := t*q^2*(18*q*d^2-9*d^2-9-4*d)

theorem j2_lower (hp : 0 < p) (hl : 0 ≤ l) (hy : 9 ≤ x-g) (hd : z ≤ x) :
    (x-g)^2/9 * signal (x-z) (φ x z) (q p l z x) ≤ j2 g p l z x := by
  have hq : 0 < q p l z x := div_pos hp
    (add_pos_of_pos_of_nonneg hp (mul_nonneg hl (phi_pos ..).le))
  have ht := phi_pos x z
  have hu : 0 ≤ (x-g)*(x-z)*φ x z*(q p l z x)^2*((x-g)-9) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hy])
      (sub_nonneg.mpr hd)) ht.le) (sq_nonneg _)) (sub_nonneg.mpr hy)
  unfold signal j2 h
  linarith only [hu,mul_pos ht hq]

end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer

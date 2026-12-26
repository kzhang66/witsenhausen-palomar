/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInDifferent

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

def extra1 (s k u z : ℝ) := wd k u z-s*weight k u z
def extra2 (s k u z : ℝ) := wdd k u z-2*s*wd k u z+h2 s*weight k u z
def extra3 (s k u z : ℝ) :=
  w3 u-3*s*wdd k u z+3*h2 s*wd k u z-h3 s*weight k u z

def atNode (t k u η g v z : ℝ) :=
  basic t z v + bell (z-t)*(-weight k u z*v^2+(extra1 (z-t) k u z-g*weight k u z)*v)
    + η*bell z*(z*v^2-2*v)
def atNodeZ (t k u η g v z : ℝ) :=
  bell (z-t)*((-h3 (z-t)/2-extra1 (z-t) k u z)*v^2+
     (2*h2 (z-t)+t*h3 (z-t)+extra2 (z-t) k u z-g*extra1 (z-t) k u z)*v)
    + η*bell z*(-h2 z*v^2+2*z*v)
def atNodeZZ (t k u η g v z : ℝ) :=
  bell (z-t)*((h4 (z-t)/2-extra2 (z-t) k u z)*v^2+
     (-2*h3 (z-t)-t*h4 (z-t)+extra3 (z-t) k u z-g*extra2 (z-t) k u z)*v)
    + η*bell z*(h3 z*v^2-2*h2 z*v)

theorem extra1_d (t k u z : ℝ) :
    HasDerivAt (fun x => extra1 (x-t) k u x)
      (wdd k u z-(weight k u z+(z-t)*wd k u z)) z := by
  simpa only [one_mul,extra1] using (wd_D k u z).fun_sub
    (((hasDerivAt_id' z).sub_const t).fun_mul (weight_D k u z))

theorem extra2_d (t k u z : ℝ) :
    HasDerivAt (fun x => extra2 (x-t) k u x)
      (w3 u-(2*wd k u z+2*(z-t)*wdd k u z)+
      (2*(z-t)*weight k u z+h2 (z-t)*wd k u z)) z := by
  have hs := (hasDerivAt_id' z).sub_const t
  have hq : HasDerivAt (fun x => h2 (x-t)) (2*(z-t)*1) z := by
    exact (h2_D (z-t)).comp z hs
  simpa only [mul_one,extra2] using ((wdd_D k u z).fun_sub
    ((hs.const_mul 2).fun_mul (wd_D k u z))).fun_add (hq.fun_mul (weight_D k u z))

theorem atNode_d (t k u η g v z : ℝ) :
    HasDerivAt (atNode t k u η g v) (atNodeZ t k u η g v z) z := by
  have he := hasDerivAt_id' z
  have hs := he.sub_const t
  have hq : HasDerivAt (fun x => h2 (x-t)) (2*(z-t)*1) z := by
    exact (h2_D (z-t)).comp z hs
  have hw := weight_D k u z
  have h0 := (density_z z t).mul (((hq.div_const 2).mul_const (v^2)).sub
    (((hs.const_mul 2).add (hq.const_mul t)).mul_const v))
  have h1 := (density_z z t).mul ((hw.neg.mul_const (v^2)).add
    (((extra1_d t k u z).sub (hw.const_mul g)).mul_const v))
  have h2' := ((density_D z).const_mul η).mul ((he.mul_const (v^2)).sub_const (2*v))
  convert (h0.add h1).add h2' using 1
  try any_goals (funext _; rfl)
  unfold atNodeZ extra1 extra2 h2 h3
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem atNode_dd (t k u η g v z : ℝ) :
    HasDerivAt (atNodeZ t k u η g v) (atNodeZZ t k u η g v z) z := by
  have he := hasDerivAt_id' z
  have hs := he.sub_const t
  have hq : HasDerivAt (fun x => h2 (x-t)) (2*(z-t)*1) z := by
    exact (h2_D (z-t)).comp z hs
  have hp : HasDerivAt (fun x => h3 (x-t)) (3*h2 (z-t)*1) z := by
    exact (h3_D (z-t)).comp z hs
  have hw := extra1_d t k u z
  have h0 := (density_z z t).mul ((((hp.neg.div_const 2).sub hw).mul_const (v^2)).add
    (((((hq.const_mul 2).add (hp.const_mul t)).add (extra2_d t k u z)).sub
      (hw.const_mul g)).mul_const v))
  have h2' := ((density_D z).const_mul η).mul (((h2_D z).neg.mul_const (v^2)).add
    ((he.const_mul 2).mul_const v))
  convert h0.add h2' using 1
  try any_goals (funext _; rfl)
  unfold atNodeZZ extra1 extra2 extra3 h2 h3 h4
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

end Wits.Gaussian.Local.Low.Incoming

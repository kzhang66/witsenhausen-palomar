/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundWindow
public import WitsBenchmark.PracBoundQuot

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data} {rev : Bool}
def mu (v : Data) (rev : Bool) (x : ℝ) := if rev then -disp v x else disp v x

theorem moment0 (F : Q) (x : ℝ) :
    Avg (fun z => ev x z F) (ev x 0 (fastMoment F [] 0)) := by
  simpa only [pe,zero_div,zero_add] using fast_mean F [] 0 x 0

theorem moment1 (F : Q) (x : ℝ) :
    Avg (fun z => ev x (mu v rev x+z) F) (ev x 0 (fastMoment F (offset v rev) (S-1))) := by
  have he : pe x (offset v rev) / (((S-1:ℕ):ℝ)+1) = mu v rev x := by
    cases rev <;> norm_num [offset,S,mu,disp,pe_scale]
    ring
  rw [← he]
  exact fast_mean _ _ _ _ _

theorem moment2 (F : Q) (x : ℝ) :
    Avg (fun z => ev x (2*mu v rev x+z) F)
      (ev x 0 (fastMoment F (scale 2 (offset v rev)) (S-1))) := by
  have he : pe x (scale 2 (offset v rev)) / (((S-1:ℕ):ℝ)+1) = 2*mu v rev x := by
    cases rev <;> norm_num [offset,S,mu,disp,pe_scale] <;> ring
  rw [← he]
  exact fast_mean _ _ _ _ _

def integrand (v : Data) (rev : Bool) (x : ℝ) (F G H : Q) (z : ℝ) :=
  ev x z F + ev x z G*likelihood (mu v rev x) z - ev x z H*likelihood (mu v rev x) z^2

theorem nonnegative2 (F G H : Q) (x z : ℝ) : 0 ≤ ev x z (coeff2 F G H) := by
  rw [coeff2,q_sqr]
  exact sq_nonneg _

theorem average_pos {F G H D : Q}
    (hw : Window v x) (hp : ∀ z, 0 ≤ ev x z H)
    (hs : pos ((fastMoment F [] 0+fastMoment G (offset v rev) (S-1)+D)*unitGap v -
      fastMoment H (scale 2 (offset v rev)) (S-1)*wide v.expMid) = true) :
    ∃ a, Avg (integrand v rev x F G H) a ∧ 0 < a+ev x 0 D := by
  have hb := moment2 (v:=v) (rev:=rev) H x
  have h0 := (avg_const 0).mono hb (fun z => hp _)
  have hv := pos_eval hs hw.small 0
  rw [q_sub,q_mul,q_add,q_add,q_gap,q_mul,q_wide] at hv
  have he := exp_gap v hw.exp (mu v rev x)
  have heq : mu v rev x^2 = disp v x^2 := by
    cases rev <;> simp [mu]
  have hq : exp (mu v rev x ^ 2)*(1+center v^2-disp v x^2) ≤ (v.expMid:ℝ)/10^9 := by
    rwa [← heq]
  refine ⟨_,three_terms (ev_cont x G).measurable (ev_cont x H).measurable
    (moment0 F x) (moment1 G x) hb,?_⟩
  apply pos_of_mul_pos_left _ hw.gap.le
  linarith only [hv,mul_le_mul_of_nonneg_left hq h0]

end Wits.Gaussian.Local.Low.Probe

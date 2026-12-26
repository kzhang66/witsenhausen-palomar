/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCostPos_M
public import WitsBenchmark.PracODE

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

def Avg (f : ℝ → ℝ) (x : ℝ) := Integrable f noise ∧ (∫ z, f z ∂noise)=x

theorem Avg.plus (ha : Avg f x) (hb : Avg h y) : Avg (fun z => f z+h z) (x+y) :=
  ⟨ha.1.add hb.1,by rw [integral_add ha.1 hb.1,ha.2,hb.2]⟩

theorem Avg.minus (ha : Avg f x) (hb : Avg h y) : Avg (fun z => f z-h z) (x-y) :=
  ⟨ha.1.sub hb.1,by rw [integral_sub ha.1 hb.1,ha.2,hb.2]⟩

theorem Avg.scale (ha : Avg f x) (k : ℝ) : Avg (fun z => k*f z) (k*x) :=
  ⟨ha.1.const_mul _,by rw [integral_const_mul,ha.2]⟩

theorem Avg.mono (ha : Avg f x) (hb : Avg h y) (hh : ∀ z, f z ≤ h z) : x ≤ y :=
  ha.2 ▸ hb.2 ▸ integral_mono ha.1 hb.1 hh

theorem avg_const (x : ℝ) : Avg (fun _ => x) x :=
  ⟨integrable_const _,by rw [integral_const,probReal_univ,one_smul]⟩

theorem Avg.congr (ha : Avg f x) (he : ∀ z, f z=h z) (hx : x=y) : Avg h y := by
  rwa [← funext he,← hx]

theorem Avg.tilt (hm : Measurable f) (hx : Avg (fun z => f (d+z)) x) :
    Avg (fun z => f z*likelihood d z) x := by
  unfold Avg at *
  rw [(Resolution.unit_pdf _).1,(Resolution.unit_pdf _).2]
  rw [Transfer.shift_iff d hm,Transfer.shift d hm] at hx
  simp_rw [mul_assoc,tilt_pdf]
  exact hx

theorem Avg.twice (hm : Measurable f) (hx : Avg (fun z => f (2*d+z)) x) :
    Avg (fun z => f z*likelihood d z^2) (exp (d^2)*x) := by
  refine ((Avg.tilt hm hx).scale (exp (d^2))).congr (fun z => ?_) rfl
  rw [likelihood,likelihood,sq (exp _),← Real.exp_add,← mul_assoc,mul_comm (exp _) (f z),
    mul_assoc,← Real.exp_add]
  ring_nf

theorem avg_base : Avg (fun z => z^0) 1 := by simpa using avg_const 1

theorem avg_one : Avg (fun z => z^1) 0 := by simpa [Avg] using Remote.centered_noise

theorem Avg.rec_power {n : ℕ} (h : Avg (fun z => z^n) x) :
    Avg (fun z => z^(n+2)) ((n+1:ℝ)*x) :=
  ⟨Transfer.noise_int _,by rw [Transfer.noise_rec,h.2]⟩

theorem avg_score (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) :
    Avg (score h) (deriv (R h) 0) := score_integral hc hb hg

def bend (z w : ℝ) := 1-2*z*w+(z^2-1)/2*w^2

theorem avg_bend (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) :
    Avg (fun z => bend z (h z)) (deriv (deriv (R h)) 0/2) := by
  obtain ⟨hi,he⟩ := Central.second_formula hc hb hg 0
  have ha : Avg (fun z => Central.second h 0 (0+z)) (deriv (deriv (R h)) 0) := ⟨hi,he.deriv.symm⟩
  refine (ha.scale (1/2)).congr (fun z => ?_) (by ring)
  unfold Central.second bend
  rw [zero_add]
  ring

end Wits.Gaussian.Local.Low

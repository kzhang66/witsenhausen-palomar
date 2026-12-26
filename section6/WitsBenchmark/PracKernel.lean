/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFlow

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

theorem Forced.pairing (hf : Forced f) {K P : ℝ → ℝ}
    (hk : ∀ x, HasDerivAt K (P x) x)
    (hp : ∀ x, HasDerivAt P (-(freq^2)*K x) x)
    (hd : 0 ≤ d) (h0 : ∀ x ∈ Icc 0 d, 0 ≤ K x) :
    deriv f 0*K 0-(f 0-0.35)*P 0 ≤ deriv f d*K d-(f d-0.35)*P d := by
  let G := fun x => deriv f x*K x-(f x-0.35)*P x
  have hg (x : ℝ) : HasDerivAt G
      ((deriv (deriv f) x+freq^2*(f x-0.35))*K x) x := by
    unfold G
    convert (((hf.diff₂ x).hasDerivAt.mul (hk x)).sub
      (((hf.diff x).hasDerivAt.sub_const 0.35).mul (hp x))) using 1
    ring
  have hD : Differentiable ℝ G := fun x => (hg x).differentiableAt
  have hm : MonotoneOn G (Icc 0 d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hD.continuous.continuousOn hD.differentiableOn
    intro x hx
    rw [(hg x).deriv]
    exact mul_nonneg (hf.force x).le (h0 x (interior_subset hx))
  exact hm (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd

theorem Forced.compare (hf : Forced f) (hd : 0 ≤ d) (hu : d ≤ reach) :
    freq*(f 0-0.35)*cos (freq*d)+deriv f 0*sin (freq*d) ≤ freq*(f d-0.35) ∧
    deriv f 0*cos (freq*d)-freq*(f 0-0.35)*sin (freq*d) ≤ deriv f d := by
  let b := fun x => freq*(d-x)
  have hb (x : ℝ) : HasDerivAt b (-freq) x := by
    convert ((hasDerivAt_id' x).const_sub d).const_mul freq using 1
    ring
  have hx (x : ℝ) (hh : x ∈ Icc 0 d) : b x ∈ Icc 0 (π/2) := by
    exact ⟨mul_nonneg freq_pos.le (sub_nonneg.mpr hh.2),
      (mul_le_mul_of_nonneg_left (by linarith only [hh.1,hu] : d-x ≤ reach) freq_pos.le).trans
        reach_eq.le⟩
  have h1 := hf.pairing (d := d) (P := fun x => -freq*cos (b x)) (K := fun x => sin (b x))
    (fun x => by convert (hb x).sin using 1;ring)
    (fun x => by convert ( (hb x).cos.const_mul (-freq)) using 1;ring) hd
    (fun x h => Real.sin_nonneg_of_nonneg_of_le_pi (hx x h).1 (by linarith [(hx x h).2,Real.pi_pos]))
  have h2 := hf.pairing (d := d) (P := fun x => freq*sin (b x)) (K := fun x => cos (b x))
    (fun x => by convert (hb x).cos using 1;ring)
    (fun x => by convert ((hb x).sin.const_mul freq) using 1;ring) hd
    (fun x h => Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hx x h).1,Real.pi_pos],(hx x h).2⟩)
  simp only [b,sub_zero,sub_self,mul_zero,Real.sin_zero,Real.cos_zero] at h1 h2
  exact ⟨by linarith only [h1],by linarith only [h2]⟩

end Wits.Gaussian.Local.Low

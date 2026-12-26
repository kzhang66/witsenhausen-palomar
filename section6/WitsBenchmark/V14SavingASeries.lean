/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingAMono

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

open Geo Real
theorem trig_even (a : ℝ) (n : ℕ) :
    trig a 1 (2*n) 0 = (-1:ℝ)^n*sin a := by
  simp only [trig,one_pow,mul_zero,add_zero,one_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (2:ℝ)*n*(π/2)=n*π by ring,Real.sin_add_nat_mul_pi]

theorem trig_odd (a : ℝ) (n : ℕ) :
    trig a 1 (2*n+1) 0 = (-1:ℝ)^n*cos a := by
  simp only [trig,one_pow,mul_zero,add_zero,one_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rw [show a+((2:ℝ)*n+1)*(π/2)=a+π/2+n*π by ring,Real.sin_add_nat_mul_pi,
    Real.sin_add_pi_div_two]

theorem make_pair (x a : ℝ) (n : ℕ) :
    Geo.series (trig a 1) (2*n) 0 x =
    sin a * poly x 0 n + cos a*x*poly x 1 n := by
  induction n with
  | zero => simp [Geo.series,poly]
  | succ n ih =>
    unfold Geo.series poly at *
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,Finset.sum_range_succ]
    simp only [zero_add,trig_even,trig_odd,add_zero,pow_succ x (2*n),pow_mul x 2]
    ring

theorem sine_poly (hx : |x| ≤ 4) :
    |sin x-x*poly x 1 19| < 1/10^18 ∧ |cos x-poly x 0 19| < 1/10^18 := by
  have hh (a : ℝ) := sine_shift (N:=38) (by norm_num [Nat.factorial]) a hx
  have hs := hh 0
  have hc := hh (π/2)
  rw [zero_add,show 38=2*19 from rfl,make_pair,sin_zero,cos_zero,zero_mul,zero_add,one_mul] at hs
  rw [add_comm,Real.sin_add_pi_div_two,show 38=2*19 from rfl,make_pair,
    sin_pi_div_two,cos_pi_div_two,one_mul,zero_mul,zero_mul,add_zero] at hc
  exact ⟨hs,hc⟩

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving

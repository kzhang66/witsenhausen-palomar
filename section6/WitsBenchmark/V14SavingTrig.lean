/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSeries
public import WitsBenchmark.V14SavingRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}
open Geo Real
variable {N : ℕ}

theorem sine_forward (hN : (4:ℝ)^N/N.factorial < 1/10^18) (a e : ℝ) (he : |e| = 1) {x : ℝ} (hx : x ∈ Icc 0 4) :
    |sin (a+e*x)-Geo.series (trig a e) N 0 x| < 1/10^18 := by
  have ht (i : ℕ) (t : ℝ) (_ht : t ∈ Icc (0:ℝ) 4) :
      trig a e i t ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [trig,abs_mul,abs_pow,he,one_pow,one_mul]
    exact Real.abs_sin_le_one _
  have h := remainder_bounds (trig a e) (trig_d a e) ht N 0 hx
  have hb : |error (trig a e) N 0 x| ≤ limitTerm 1 N x := by
    exact abs_le.mpr ⟨by simpa only [limitTerm,neg_mul,neg_div] using h.1,h.2⟩
  have hh : (trig a e 0 x) = sin (a+e*x) := by simp [trig]
  rw [error,hh] at hb
  refine lt_of_le_of_lt hb (lt_of_le_of_lt ?_ hN)
  rw [limitTerm,one_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity)

theorem sine_shift (hN : (4:ℝ)^N/N.factorial < 1/10^18) (a : ℝ) (hx : |x| ≤ 4) :
    |sin (a+x)-Geo.series (trig a 1) N 0 x| < 1/10^18 := by
  rcases le_total 0 x with h|h
  · simpa only [one_mul] using sine_forward hN a 1 (by norm_num) ⟨h,(le_abs_self x).trans hx⟩
  have hh := sine_forward hN a (-1) (by norm_num)
    (show -x ∈ Icc 0 4 from ⟨by linarith,(neg_le_abs x).trans hx⟩)
  have he : Geo.series (trig a (-1)) N 0 (-x) = Geo.series (trig a 1) N 0 x := by
    unfold Geo.series
    apply Finset.sum_congr rfl
    intro i _
    simp only [trig,mul_zero,add_zero,one_pow,one_mul,zero_add]
    rw [show -x = -1*x by ring,mul_pow]
    rw [show (-1:ℝ)^i * sin (a+(i:ℝ)*(Real.pi/2)) * ((-1:ℝ)^i*x^i) =
      ((-1:ℝ)^i * (-1:ℝ)^i) * sin (a+(i:ℝ)*(Real.pi/2)) * x^i by ring,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  rwa [he,neg_mul_neg,one_mul] at hh


theorem sine_cosine (hx : |x| ≤ 4) :
    |sin x-Geo.series (trig 0 1) 38 0 x| < 1/10^18 ∧
    |cos x-Geo.series (trig (Real.pi/2) 1) 37 0 x| < 1/10^18 := by
  have hs := sine_shift (N:=38) (by norm_num [Nat.factorial]) 0 hx
  have hc := sine_shift (N:=37) (by norm_num [Nat.factorial]) (Real.pi/2) hx
  rw [zero_add] at hs
  rw [add_comm,Real.sin_add_pi_div_two] at hc
  exact ⟨hs,hc⟩

end Wits.Gaussian.V14.Saving

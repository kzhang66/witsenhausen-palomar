/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheckR_M
public import WitsBenchmark.V14SavingPdfTight
public import WitsBenchmark.V14SavingHarm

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

theorem pointThrough0 : ∀ i < 0, rTest i = true := by omega

theorem prove_next {n m : ℕ} (h : ∀ i < n, rTest i = true)
    (ht : inspectAll (fun i => rTest (n+i)) m = true) :
    ∀ i < n+m, rTest i = true := by
  intro i hi
  by_cases hl : i < n
  · exact h i hl
  have hh := inspect_spec _ ht (show i-n < m by omega)
  rwa [Nat.add_sub_of_le (by omega : n ≤ i)] at hh
theorem pointThrough250 : ∀ i < 250, rTest i = true := prove_next pointThrough0 small_0
theorem pointThrough500 : ∀ i < 500, rTest i = true := prove_next pointThrough250 small_250
theorem pointThrough750 : ∀ i < 750, rTest i = true := prove_next pointThrough500 small_500
theorem pointThrough1000 : ∀ i < 1000, rTest i = true := prove_next pointThrough750 small_750
theorem pointThrough1250 : ∀ i < 1250, rTest i = true := prove_next pointThrough1000 small_1000
theorem pointThrough1500 : ∀ i < 1500, rTest i = true := prove_next pointThrough1250 small_1250
theorem pointThrough1750 : ∀ i < 1750, rTest i = true := prove_next pointThrough1500 small_1500
theorem pointThrough2000 : ∀ i < 2000, rTest i = true := prove_next pointThrough1750 small_1750
theorem pointThrough2250 : ∀ i < 2250, rTest i = true := prove_next pointThrough2000 small_2000
theorem pointThrough2500 : ∀ i < 2500, rTest i = true := prove_next pointThrough2250 small_2250
theorem pointThrough2750 : ∀ i < 2750, rTest i = true := prove_next pointThrough2500 small_2500
theorem pointThrough3000 : ∀ i < 3000, rTest i = true := prove_next pointThrough2750 small_2750
theorem pointThrough3250 : ∀ i < 3250, rTest i = true := prove_next pointThrough3000 small_3000
theorem pointThrough3500 : ∀ i < 3500, rTest i = true := prove_next pointThrough3250 small_3250
theorem pointThrough3700 : ∀ i < 3700, rTest i = true := prove_next pointThrough3500 small_3500

theorem point_low (i : ℕ) (hl : |v-x| ≤ (i:ℝ)/500) : readQ (rSmall i) ≤ φ v x := by
  unfold rSmall
  split_ifs with h
  · have hh := pointThrough3700 i h
    simp only [rTest,decide_eq_true_eq] at hh
    rw [hh,φ,normalize,W]
    have ht : readQ (loE (4*i*i)) ≤ exp (-(v-x)^2/2) := by
      refine (exp_bounds _).1.trans (Real.exp_le_exp.mpr ?_)
      push_cast
      nlinarith only [sq_le_sq' (abs_le.mp hl).1 (abs_le.mp hl).2]
    have hc : (unitLo:ℝ) < 10^40 * unitFactor := by
      simpa only [unitLo,Trial.scriptLow,Trial.prec,Nat.cast_pow,Nat.cast_ofNat]
        using Trial.machin_normalizer.1
    have hc' : (unitLo:ℝ)/10^40 ≤ unitFactor := by
      rw [div_le_iff₀ (by norm_num)]
      linarith only [hc]
    refine (floor_down _ _ (by norm_num : (0:ℕ)<10^40)).trans ?_
    push_cast
    convert mul_le_mul hc' ht (qnn _) norm_pos.le using 1
    unfold readQ
    ring
  simpa [readQ] using (phi_pos v x).le

theorem covers {x h i : ℕ} (b : ℕ) (hx : x ≤ i) (hi : i ≤ x+h) :
    |(b:ℝ)/500-tick i| ≤ (reachTo b x h:ℝ)/500 := by
  have hl : 3000+b ≤ reachTo b x h+2*i := by unfold reachTo;omega
  have hu : 2*i ≤ reachTo b x h+(3000+b) := by unfold reachTo;omega
  have hl' : 3000+(b:ℝ) ≤ reachTo b x h+2*(i:ℝ) := by exact_mod_cast hl
  have hu' : 2*(i:ℝ) ≤ reachTo b x h+(3000+(b:ℝ)) := by exact_mod_cast hu
  rw [abs_le,tick]
  constructor <;> linarith only [hl',hu']

theorem pair_floor {x h i : ℕ} (b : ℕ) (hx : x ≤ i) (hi : i < x+h) :
    readQ (rSmall (reachTo b x h)) ≤ floorPdf ((b:ℝ)/500) (tick i) (tick (i+1)) :=
  le_min (point_low _ (covers b hx hi.le)) (point_low _ (covers b (by omega) hi))

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving

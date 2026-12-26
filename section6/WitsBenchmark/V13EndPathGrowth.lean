/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathDetTest_M
public import WitsBenchmark.V13EndPathCompact_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def Growth (g : ℝ → ℝ) : Prop := Continuous g ∧
  ∃ B : ℝ, ∃ n : ℕ, 0 ≤ B ∧ ∀ y, |g y| ≤ B*(1+|y|)^n

variable {g k : ℝ → ℝ}

theorem Growth.con (c : ℝ) : Growth (fun _ => c) :=
  ⟨continuous_const,|c|,0,abs_nonneg _,fun y => by simp⟩

theorem Growth.add (hg : Growth g) (hk : Growth k) : Growth (fun y => g y+k y) := by
  obtain ⟨hc,A,m,ha,hg⟩ := hg
  obtain ⟨hd,B,n,hb,hk⟩ := hk
  refine ⟨hc.add hd,A+B,m+n,add_nonneg ha hb,fun y => ?_⟩
  rw [add_mul]
  have hu : 1 ≤ 1+|y| := le_add_of_nonneg_right (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add
    ((hg y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (Nat.le_add_right m n)) ha))
    ((hk y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (Nat.le_add_left n m)) hb)))

theorem Growth.neg (hg : Growth g) : Growth (fun y => -g y) := by
  obtain ⟨hc,A,m,ha,hg⟩ := hg
  exact ⟨hc.neg,A,m,ha,fun y => by rw [abs_neg]; exact hg y⟩

theorem Growth.sub (hg : Growth g) (hk : Growth k) : Growth (fun y => g y-k y) := by
  simpa only [sub_eq_add_neg] using hg.add hk.neg

theorem Growth.mul (hg : Growth g) (hk : Growth k) : Growth (fun y => g y*k y) := by
  obtain ⟨hc,A,m,ha,hg⟩ := hg
  obtain ⟨hd,B,n,hb,hk⟩ := hk
  refine ⟨hc.mul hd,A*B,m+n,mul_nonneg ha hb,fun y => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hg y) (hk y) (abs_nonneg _) (by positivity)

theorem Growth.sq (hg : Growth g) : Growth (fun y => g y^2) := by
  simpa only [pow_two] using hg.mul hg

theorem Growth.id : Growth (fun y => y) :=
  ⟨continuous_id,1,1,zero_le_one,fun y => by rw [pow_one,one_mul];linarith⟩

theorem noise_growth (h : Data μ U V M) (a : ℝ) (i j : ℕ) : Growth (μm μ U V a i j) := by
  obtain ⟨R,hr,hm,hu⟩ := radius h a
  have h₀ := hu a (Metric.mem_ball_self zero_lt_one)
  have hm' := zero_lt_one.trans_le h.size
  refine ⟨continuous_iff_continuousAt.mpr fun y =>
    (normalized_diff h a i j y).continuousAt,(1+R)^i*M^j,i,by positivity,fun y => ?_⟩
  have he := mass_pos h a y
  rw [μm,mom,expect,abs_div,abs_of_pos he,div_le_iff₀ he]
  refine mass_bound h a y (F:=column a i j y)
    (by unfold column mon bell gauss atTime;fun_prop) ?_
  intro p hp
  rw [column,abs_mul,abs_of_pos (bell_pos _ _ _)]
  refine mul_le_mul_of_nonneg_right ?_ (bell_pos _ _ _).le
  have hz : |y-atTime a p| ≤ (1+R)*(1+|y|) := by
    exact (abs_sub _ _).trans (by linarith only [h₀ p hp,mul_nonneg (zero_le_one.trans hr) (abs_nonneg y)])
  simp only [mon,abs_mul,abs_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz i)
    (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hp.2) j)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow];ring

end Wits.Gaussian.V13.FixedPath

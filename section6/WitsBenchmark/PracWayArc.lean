/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPanel058_M
public import WitsBenchmark.PracCost_M
public import WitsBenchmark.PracTraceTable

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {L U K F J u r s : ℝ} {h : ℝ → ℝ}
def Arc (L U K F : ℝ) :=
  ∃ l k w D H c : ℝ, 0 < l ∧ 0 < 2*k-1 ∧ D^2 ≤ 2*k-1 ∧ 0 ≤ H ∧
    0 ≤ L ∧ F ≤ K ∧ 0.03*(1+l) ≤ 0.08*(K-F)*L ∧
    ((c=L ∧ K-1.5 ≤ L) ∨ (c=U ∧ U ≤ K-1.5) ∨ c=K-1.5) ∧
    0.24*(1+l)+0.04*c*(2*(K-1.5)-c) ≤ H ∧
    EdgeOK k l w H D (L^2) ∧ EdgeOK k l w H D (U^2)

theorem path_arc {B ρ : ℝ} (ha : Arc L U K F)
    (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hd : d ∈ Icc L U) (hh : (ρ=0.24 ∧ J=K) ∨ (ρ=0.27 ∧ J=F))
    (hr : R h u ≤ ρ) (hp : Opt 0.04 (R h) (r+s) (u+d))
    (he : 1.5+e ≤ u-r) (hn : 0 < d) : J+e < s := by
  obtain ⟨l,k,w,D,H,c,hl,hk,hD,hH,hL,hF,hK,hc',h₁,h₂,h₃⟩ := ha
  have h4 : H < l*R h u + R h (u+d) := by
    apply by_edges hc hb hg hl hk hH (Real.le_sqrt_of_sq_le hD) h₂ h₃
    · rw [add_sub_cancel_left]
      exact pow_le_pow_left₀ hL hd.1 2
    rw [add_sub_cancel_left]
    exact pow_le_pow_left₀ hn.le hd.2 2
  have h5 : d*(2*(K-1.5)-d) ≤ c*(2*(K-1.5)-c) := by
    rcases hc' with ⟨rfl,h⟩|⟨rfl,h⟩|rfl
    · linarith only [mul_nonneg (sub_nonneg.mpr hd.1)
        (by linarith only [hd.1,h] : 0 ≤ d+c-2*(K-1.5))]
    · linarith only [mul_nonneg (sub_nonneg.mpr hd.2)
        (by linarith only [hd.2,h] : 0 ≤ 2*(K-1.5)-d-c)]
    linarith only [sq_nonneg (d-(K-1.5))]
  have h6 : (1+l)*ρ+0.04*d*(2*(J-1.5)-d) ≤ H := by
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · linarith only [h₁,h5]
    linarith only [h₁,h5,hK,mul_le_mul_of_nonneg_left hd.1 (sub_nonneg.mpr hF)]
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith only [h4,h6,risk_travel hp,hr,mul_le_mul_of_nonneg_left hr hl.le,
    mul_le_mul_of_nonneg_left he hn.le]

end Wits.Gaussian.Local.Low.Probe

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRuleTotals_T

@[expose] public section

/-! ### PracRuleAccount -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}
variable {W M U X : ι → ℤ} {T : ℤ → ι → ℤ}

structure Account where
  mass : ℤ
  kept : ℤ
  effort : ℤ
  second : ℤ
  projected : ℤ

def Account.total (a : Account) :=
  (a.effort:ℝ)/(25*(S:ℝ)^3) + ((a.second-a.projected:ℤ):ℝ)/(1040*(S:ℝ)^3)
def Account.lost (a : Account) :=
  ((a.mass*1040-a.kept:ℤ):ℝ)/(1040*(S:ℝ))+1/10^40
def account (M X U : ι → ℤ) (T : ℤ → ι → ℤ) : Account :=
  ⟨∑ i, M i,keptMass T,effortI M X U,secondI T U,projectedI T U⟩

theorem lost_formula (M X U : ι → ℤ) (T : ℤ → ι → ℤ) :
    (account M X U T).lost = (∑ i, decode M i) -
      (∑ j ∈ grid86, vMass (gridWeight T) j)/1040 + 1/10^40 := by
  simp only [Account.lost,account,keptMass,vMass,gridWeight,decode,cents,Int.cast_sub,
    Int.cast_mul,Int.cast_ofNat,Int.cast_sum,← Finset.sum_div]
  have hs := positive
  field_simp

theorem accounting_error (hc : Cloud (decode M) (decode U))
    (h : Retained (decode M) (decode U) (gridWeight T) grid86)
    (hl : (account M X U T).lost < 2/10^40) :
    |(account M X U T).total - gaussianPrice (decode M) (decode X) (decode U)| < 5/10^36 := by
  rw [lost_formula] at hl
  have hh := abs_lt.mp (restored_bound hc h hl)
  have hv := all_columns h.nn U
  have he : 169/(S:ℝ)^3 < 1/10^36 := by norm_num [S]
  simp only [Account.total,account]
  unfold computedNoise at hv
  rw [effort_roundtrip,gaussianPrice,add_sub_add_left_eq_sub,abs_lt]
  constructor <;> linarith only [hh.1,hh.2,hv.1,hv.2,he]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleRecursive -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def dx : ℝ := 1/1040
def startI (m : ℤ) (a : ℝ) := m*(C:ℤ)*expLo (-a^2/2)/((S:ℤ)^2)
def ratioI (a : ℝ) := expLo (-a*dx-dx^2/2)
def driftI := expLo (-dx^2)

def stepI (p : ℤ × ℤ) := (p.1*p.2/(S:ℤ),p.2*driftI/(S:ℤ))
def cursor (m : ℤ) (a : ℝ) : ℕ → ℤ × ℤ
 | 0 => (startI m a,ratioI a)
 | n+1 => stepI (cursor m a n)

def kernel (m a : ℝ) := m * unitFactor * exp (-a^2/2)
def ratioR (a : ℝ) := exp (-a*dx-dx^2/2)
def Enclosed (w : ℤ) (v : ℝ) := 0 ≤ cents w ∧ cents w ≤ v

variable {m c d : ℤ}

theorem first_exact (m : ℤ) (a : ℝ) :
    cents (startI m a) =
      snapped (cents m*((C:ℝ)/S)*cents (expLo (-a^2/2))) := by
  have hs := positive
  have he : cents m*((C:ℝ)/S)*cents (expLo (-a^2/2))*S =
      ((m*(C:ℤ)*expLo (-a^2/2):ℤ):ℝ)/(((S:ℤ)^2:ℤ):ℝ) := by
    unfold cents;push_cast;field_simp
  rw [snapped,round,he,floor_divided (by norm_num [S] : 0 < (S:ℤ)^2)]
  rfl

theorem step_under (hc : Enclosed c x) (hd : Enclosed d y) :
    Enclosed (c*d/(S:ℤ)) (x*y) := by
  rw [Enclosed,fixed_product]
  exact ⟨round_pos (mul_nonneg hc.1 hd.1),
    (round_interval _).1.trans (mul_le_mul hc.2 hd.2 hd.1 (hc.1.trans hc.2))⟩

theorem exp_under (hl : -200 ≤ x) (hu : x ≤ 0) : Enclosed (expLo x) (exp x) :=
  ⟨(lower_exponential hl hu).1,(lower_exponential hl hu).2.1⟩

theorem kernel_start (hm : 0 ≤ cents m) (ha : 0 ≤ a) (hb : a ≤ dx) :
    Enclosed (startI m a) (kernel (cents m) a) ∧
    Enclosed (ratioI a) (ratioR a) := by
  obtain ⟨hc,hd,_⟩ := precise_constant
  unfold dx at hb
  have h1 := exp_under (x:=-a^2/2) (by nlinarith) (by nlinarith)
  rw [Enclosed,first_exact]
  refine ⟨⟨round_pos (mul_nonneg (mul_nonneg hm hc) h1.1),(round_interval _).1.trans ?_⟩,?_⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hd hm) h1.2 h1.1 (mul_nonneg hm (hc.trans hd))
  unfold ratioI ratioR dx
  apply exp_under <;> linarith

end Wits.Gaussian.Reference.Rule
end
end

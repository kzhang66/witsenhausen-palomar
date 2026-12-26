/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRuleFloor

@[expose] public section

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

def grid86 := Finset.Icc (-(87360:ℤ)) 87360
def keptMass (T : ℤ → ι → ℤ) := ∑ j ∈ grid86, ∑ i, T j i
def gridWeight (T : ℤ → ι → ℤ) (j : ℤ) := decode (T j)
def secondI (T : ℤ → ι → ℤ) (U : ι → ℤ) :=
  ∑ i, (∑ j ∈ grid86, T j i)*(U i)^2
def projectedI (T : ℤ → ι → ℤ) (U : ι → ℤ) :=
  ∑ j ∈ grid86, (imom (T j) U 1)^2 / imom (T j) U 0
def effortI (M X U : ι → ℤ) := ∑ i, M i*(U i-X i)^2
def computedNoise (T : ℤ → ι → ℤ) (U : ι → ℤ) :=
  ((secondI T U - projectedI T U:ℤ):ℝ)/(1040*(S:ℝ)^3)
def computedPrice (M X U : ι → ℤ) (T : ℤ → ι → ℤ) :=
  (effortI M X U:ℝ)/(25*(S:ℝ)^3)+computedNoise T U

theorem count_grid : grid86.card = 174721 := by rw [grid86,Int.card_Icc];rfl

theorem transpose_second (T : ℤ → ι → ℤ) (U : ι → ℤ) :
    secondI T U - projectedI T U = ∑ j ∈ grid86, roundedCol (T j) U := by
  simp only [secondI,projectedI,roundedCol,Finset.sum_sub_distrib,imom,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=grid86)]

theorem effort_roundtrip (M X U : ι → ℤ) :
    (effortI M X U:ℝ)/(25*(S:ℝ)^3) =
      ∑ i, decode M i * (0.04*(decode X i-decode U i)^2) := by
  rw [effortI,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hs := positive
  unfold decode cents
  push_cast
  field_simp
  ring

theorem all_columns (hw : ∀ j i, 0 ≤ gridWeight T j i) (U : ι → ℤ) :
    0 ≤ computedNoise T U -
      (∑ j ∈ grid86, vCost (gridWeight T) (decode U) j)/1040 ∧
    computedNoise T U - (∑ j ∈ grid86, vCost (gridWeight T) (decode U) j)/1040 ≤
       169/(S:ℝ)^3 := by
  rw [computedNoise,transpose_second,Int.cast_sum,mul_comm 1040,← div_div,← sub_div,
    Finset.sum_div,← Finset.sum_sub_distrib]
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (column_floor (hw j) U).1) (by norm_num),?_⟩
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (s:=grid86) (fun j _ =>
    (column_floor (hw j) U).2)) (by norm_num : (0:ℝ) ≤ 1040)).trans
  rw [Finset.sum_const,count_grid,nsmul_eq_mul]
  norm_num [S]

end Wits.Gaussian.Reference.Rule

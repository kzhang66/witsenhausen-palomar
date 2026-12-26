/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleSite
public import WitsBenchmark.PracRuleOutput

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem kernel_pdf (m u y : ℝ) : m*gaussianPDFReal u 1 y = kernel m (y-u) := by
  simp only [kernel,gaussianPDFReal,NNReal.coe_one,mul_one,unitFactor,mul_assoc]

theorem kernel_even (m x : ℝ) : kernel m (-x) = kernel m x := by simp [kernel]

theorem site_exact {m : ℤ} (hm : 0 ≤ cents m) (U j : ℤ) :
    Enclosed (sitePrice m U j) (cents m * gaussianPDFReal (cents U) 1 (j/1040)) := by
  rcases site_cases m U j with h|⟨n,hn,rfl⟩|⟨n,hn,rfl⟩
  · rw [h,Enclosed,show cents 0=0 by simp [cents]]
    exact ⟨le_rfl,mul_nonneg hm (gaussianPDFReal_nonneg ..)⟩
  · rw [at_left m U n hn,kernel_pdf,Int.cast_sub,Int.cast_natCast,
      show ((lowerSite U:ℝ)-n)/1040-cents U = -(lowerGap U+n*dx) by unfold lowerGap dx;ring,
      kernel_even]
    exact (cursor_safe hm (bracket U).1.1 (bracket U).1.2 n).1
  rw [at_right m U n hn,kernel_pdf,Int.cast_add,Int.cast_natCast,Int.cast_add,Int.cast_one,
    show ((lowerSite U:ℝ)+1+n)/1040-cents U=upperGap U+n*dx by unfold upperGap dx;ring]
  exact (cursor_safe hm (bracket U).2.1 (bracket U).2.2 n).1

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}
variable {W M U X : ι → ℤ} {T : ℤ → ι → ℤ}

def computedRows (M U : ι → ℤ) (j : ℤ) (i : ι) := sitePrice (M i) (U i) j
def accumulate (M X U : ι → ℤ) := account M X U (computedRows M U)

theorem rows_safe (h : Cloud (decode M) (decode U)) :
    Retained (decode M) (decode U) (gridWeight (computedRows M U)) grid86 := by
  refine ⟨fun j i => (site_exact (h.mass i) (U i) j).1,
    fun j i => (site_exact (h.mass i) (U i) j).2,?_⟩
  intro j hj i
  change cents (sitePrice (M i) (U i) j) = 0
  rw [site_support _ _ (h.signal i) _ hj]
  simp [cents]

def statement (cs : List Piece) :=
  accumulate (massI cs) (sourceI cs) (signalI cs)

theorem actual_error {cs : List Piece} (hc : Checked cs) (hi : InRange cs)
    (hl : (statement cs).lost < 2/10^40) :
    |(statement cs).total - packedPrice cs| < 5/10^36 :=
  accounting_error (packed_cloud hc hi) (rows_safe (packed_cloud hc hi)) hl

end Wits.Gaussian.Reference.Rule

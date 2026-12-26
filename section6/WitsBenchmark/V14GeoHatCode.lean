/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCharges
public import WitsBenchmark.V14GeoPackedSource_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def priceKnot (i j : ℕ) (F : ℕ → ℕ) (n : ℕ) :=
  sourceAdjust n * minDensity i j n * F n

def tableBase : ℕ := 100*prec
theorem tableBase_pos : 0 < (tableBase:ℝ) := by unfold tableBase; rw [Nat.cast_mul]; have := precision_pos; positivity

def tableTop (i j : ℕ) (F : ℕ → ℕ) :=
  let pay := priceKnot i j F
  pay 0 + serial (fun n => pay (n+1)) 79 + pay 80

def sumMoney (i j : ℕ) (F : ℕ → ℕ) :=
  natDown (29999*100*tableTop i j F) (2000*300000*10^18)

def realPrice (p : Parameters) (i j : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  f n * (fullWeight*((sourceAdjust n:ℝ)/2000)*minRatio p (rLeft i j) (rRight i j) n)

theorem real_total (p : Parameters) (i j : ℕ) (f : ℕ → ℝ) :
    let b := realPrice p i j f
    b 0 + (∑ n ∈ Finset.range 79, b (n+1)) + b 80 =
      lowerTable p (rLeft i j) (rRight i j) f+0.0001 := by
  dsimp only
  rw [lowerTable,sub_add_cancel]
  have h0 : (sourceAdjust 0:ℝ)/2000 = 0.977/2 := by norm_num [sourceAdjust]
  have h1 : (sourceAdjust 80:ℝ)/2000 = 1/2 := by norm_num [sourceAdjust]
  have he : (∑ n ∈ Finset.range 79, realPrice p i j f (n+1)) =
      ∑ n ∈ Finset.range 79, f (n+1)*(fullWeight*minRatio p (rLeft i j) (rRight i j) (n+1)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have h : (sourceAdjust (n+1):ℝ)/2000 = 1 := by
      have := Finset.mem_range.mp hn
      norm_num [sourceAdjust,show n+1 ≠ 80 by omega]
    rw [realPrice,h,mul_one]
  rw [he,realPrice,realPrice,h0,h1,← mul_div_assoc fullWeight 1 2,mul_one]

theorem price_one (hp : p.σ=5) (hQ : TailOK) (hi : i ≤ 113) (hj : j ≤ 167)
    {f : ℕ → ℝ} {F : ℕ → ℕ} (h : (F n:ℝ) ≤ 10^18*f n) :
    29999*100*(priceKnot i j F n:ℝ) ≤
      2000*300000*10^18*(tableBase:ℝ)*realPrice p i j f n := by
  have ht := min_density hp hQ hi hj n
  have hs := mul_le_mul_of_nonneg_left
    (mul_le_mul ht h (Nat.cast_nonneg (F n)) ((Nat.cast_nonneg _).trans ht))
    (Nat.cast_nonneg (α:=ℝ) (sourceAdjust n))
  unfold priceKnot realPrice tableBase fullWeight
  push_cast
  linarith only [hs]

theorem sum_money (hp : p.σ=5) (hQ : TailOK) (hi : i ≤ 113) (hj : j ≤ 167)
    {f : ℕ → ℝ} {F : ℕ → ℕ} (h : ∀ n ≤ 80, (F n:ℝ) ≤ 10^18*f n) :
    (sumMoney i j F:ℝ) ≤ (tableBase:ℝ)*(lowerTable p (rLeft i j) (rRight i j) f+0.0001) := by
  have ht := add_le_add (add_le_add
    (price_one hp hQ hi hj (h 0 (by decide))) (Finset.sum_le_sum
      (s:=Finset.range 79) (fun n hn => price_one hp hQ hi hj (h (n+1)
        (le_trans (Finset.mem_range.mp hn) (by decide)))))) (price_one hp hQ hi hj (h 80 le_rfl))
  rw [← Finset.mul_sum,← Finset.mul_sum,← mul_add,← mul_add,← mul_add,← mul_add,
    show realPrice p i j f 0 + (∑ n ∈ Finset.range 79, realPrice p i j f (n+1)) +
      realPrice p i j f 80 = _ from real_total p i j f] at ht
  rw [sumMoney]
  apply le_trans (down_ratio _ _ (by decide))
  rw [tableTop,serial_sum,div_le_iff₀ (by positivity)]
  push_cast
  linarith only [ht]

end Wits.Gaussian.V14.Geo

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayQuick

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Reference Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
def largeQuick (n : ℕ) := (Rule.C+2) * Rule.S / squareFull (Rule.S+stepSize n) + 1
def nearQuick (k : ℕ) :=
  if k ≤ 470000 then 8037588000000 * smallQuick (dist k 358980) else 0
def lowerQuick (i : Bool) (k : ℕ) :=
  coefA i * min (smallQuick (dist k (lowerLoc i))) (smallQuick (dist (k-20) (upperLoc i)))
def upperQuick (i : Bool) (k : ℕ) := coefB i * coefM i * largeQuick (dist k (lowerLoc i))
def densityQuick (i : Bool) (k : ℕ) :=
  10^13 * (1000 * nearQuick k + lowerQuick i k) / (1000 * Rule.S)
def meanQuick (i : Bool) (k : ℕ) :=
  if k < 445900 then
    let p := 10^13 * nearQuick k
    meanH i * 10000 - ((meanH i-359600)*10000*p / (p + upperQuick i k))
  else if k ≤ 470000 then meanH i * 10000 else meanG i * 10000
def lowQuick (i : Bool) (n k : ℕ) :=
  harmCode (normalQuick (dist (380010+20*k) (444900+10*n)))
    (densityQuick i (380020+20*k)) 63541143410104 *
    (10000*(444900+10*n)-meanQuick i (380020+20*k))^2
def batch (i : Bool) (n b : ℕ) := fold (fun k => lowQuick i n (b*250+k)) 250
def chunk128 (z b : ℕ) := (z >>> (128*b)) % 340282366920938463463374607431768211456

theorem largeQuick_eq (n : ℕ) : largeQuick n = large n := by
  rw [largeQuick,squareFull_eq,large,up]

theorem lowQuick_eq (i : Bool) (n k : ℕ) : lowQuick i n k = lowPart i n k := by
  simp only [lowQuick,lowPart,entry,normalQuick,normalCode,densityQuick,rawLow,
    meanQuick,meanCode,lowerQuick,lowerA,upperQuick,upperM,nearQuick,nearBase,
    largeQuick_eq,smallQuick_eq]

theorem batch_fold (i : Bool) (n b : ℕ) : fold (lowPart i n) (b*250) = fold (batch i n) b := by
  induction b with
  | zero => simp [fold]
  | succ b ih =>
    rw [fold_eq,fold_eq,Nat.succ_mul,sum_range_add,sum_range_succ (batch i n)]
    rw [fold_eq,fold_eq] at ih
    rw [ih,batch,fold_eq]
    simp only [lowQuick_eq]

theorem by_batches {i : Bool} {n z : ℕ} (h : ∀ b < 30, batch i n b = chunk128 z b) :
    lowInt i n = fold (chunk128 z) 30 := by
  change fold (lowPart i n) (30*250) = _
  rw [batch_fold,fold_eq,fold_eq]
  exact sum_congr rfl fun b hb => h b (mem_range.mp hb)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer

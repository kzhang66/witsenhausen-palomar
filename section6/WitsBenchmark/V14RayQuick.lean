/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayNatural

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Reference
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
def squareOnce (n : ℕ) := Nat.div (Nat.mul n n) 107839786668602559178668060348078522694548577690162289924414440996864
def squareTen (n : ℕ) := squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (squareOnce (n))))))))))
def squareFull (n : ℕ) := squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (squareTen (n))))))))))))
def smallQuick (n : ℕ) := Rule.C * squareFull (Rule.S-(stepSize n+1)) / Rule.S
def normalQuick (d : ℕ) := 10^13 * smallQuick d / Rule.S
def highQuick (i : Bool) (k : ℕ) :=
  10^13 * (coefA i * smallQuick (dist k (lowerLoc i))) / (1000 * Rule.S)
def partQuick (i : Bool) (m n k : ℕ) :=
  harmCode (normalQuick (dist (470050+100*k) (495000+10*n)))
    (highQuick i (470050+100*k)) (raw (10*m)) * (10000*(495000+10*n)-meanG i*10000)^2
def totalQuick (i : Bool) (m n : ℕ) := fold (partQuick i m n) 600

theorem squareFull_eq (n : ℕ) : squareFull n = power 120 n := by rfl
theorem smallQuick_eq (n : ℕ) : smallQuick n = small n := by
  rw [smallQuick,squareFull_eq,small,down]

theorem totalQuick_eq (i : Bool) (m n : ℕ) : totalQuick i m n = highInt i m n := by
  rw [totalQuick,highInt]
  apply congrArg (fun f => fold f 600)
  funext k
  simp only [partQuick,normalQuick,highQuick,smallQuick_eq,highPart,entry,rawHigh,normalCode]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer

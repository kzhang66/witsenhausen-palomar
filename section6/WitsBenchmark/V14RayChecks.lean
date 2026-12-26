/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayWeights
public import WitsBenchmark.V14RayInterpolate

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000
set_option Elab.async false

def cost (i : Bool) (j m : ℕ) := near (L i) (H i m) j + tailSum i m
def criterion (i : Bool) (j a b x y : ℕ) :=
  decide (target i * D * (raw a-raw b) ≤ C * ((raw j-raw b)*x + (raw a-raw j)*y))

def okNear (i : Bool) (j : ℕ) :=
  criterion i j (10*(j/10)) (10*(j/10)+10) (cost i j (j/10)) (cost i j (j/10+1))

def okFar (i : Bool) := decide (target i * D ≤ C *
  fold (fun n => if n < 1000 then duo (L i) (H i 9) n else duo (H i 9) (H i 9) n) 5000)

def okLast (i : Bool) := decide (target i * D ≤ C * fold (duo (L i) (L i)) 1000)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewAtlasFast

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000
set_option Elab.async false

def digitRoot (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 =>
    let y := x+2^i
    digitRoot n (if y*y ≤ n then y else x) i

def shortRoot (n : ℕ) :=
  let t := digitRoot n 0 16
  if t*t ≤ n ∧ n < (t+1)*(t+1) then t else Nat.sqrt n

theorem shortRoot_eq (n : ℕ) : shortRoot n = Nat.sqrt n := by
  unfold shortRoot
  dsimp only
  split
  · rename_i h
    exact Nat.le_antisymm (Nat.le_sqrt.mpr h.1) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h.2))
  rfl

def readRoot (x : F) := shortRoot (1000000*x.top/x.bot)
def ceiling (r : ℕ) (B : F) :=
  let offset := Roof.thousand (Roof.offset r)
  let target := Roof.target r B
  let guess := offset+readRoot target
  max guess ((offset+1)+(readRoot (target+charge r (r+guess))+1))

theorem read_eq (x : F) : readRoot x = Roof.root x := shortRoot_eq _
theorem ceiling_eq (r : ℕ) (B : F) : ceiling r B = Roof.roof r B := by
  simp only [ceiling,read_eq]
  rfl

def Fee (s j r t : ℕ) (B : F) : Prop :=
  let y := shortRoot (625*(riskUnits s j+(j+1)*(j+1)))+1
  readRoot (total B r y)+1 ≤ t ∨ ceiling r B ≤ t

instance (s j r t : ℕ) (B : F) : Decidable (Fee s j r t B) := by unfold Fee; infer_instance

theorem fee_eq (s j r t : ℕ) (B : F) : Fee s j r t B = Price s j r t B := by
  simp only [Fee,read_eq,shortRoot_eq,ceiling_eq]
  rfl

def Verify (s b j m n t : ℕ) : Prop :=
  let l := start s
  let A := l+250
  let q := endpoint j
  let v := signal s j (delta b)
  let x := len s b
  Guarded l A q x v ∧ Window A q v m n ∧ Fee s j (l+q-25) t (allowance l A q x v m n)

instance (s b j m n t : ℕ) : Decidable (Verify s b j m n t) := by unfold Verify;infer_instance

theorem verified {s b j m n t : ℕ} (h : Verify s b j m n t) : Bill s b j m n t := by
  simp only [Verify,fee_eq] at h
  exact h

theorem height_test : shortRoot (625*(6400+102*102)) + 1 = 3241 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

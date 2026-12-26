/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EQc0

@[expose] public section

/-! ### EQc -/
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000
namespace Wits.Gaussian.V14.Red.EP
/-- three short runs instead of one: the kernel tables of one theorem stay small (many literals here are
divisible by 2^64 and share one hash value) -/
theorem chunk {f : ℕ → ℕ} (a : runN f 4 = 0) (b : runN (fun l => f (Nat.add 4 l)) 4 = 0) (c : runN (fun l => f (Nat.add 8 l)) 3 = 0) (l : ℕ) (h : l < 11) : f l = 0 := by
  rcases lt_or_ge l 4 with h₁|h₁
  · exact runN_zero a l h₁
  rcases lt_or_ge l 8 with h₂|h₂
  · have := runN_zero b (l-4) (by omega); rwa [show Nat.add 4 (l-4) = l by simp only [Nat.add_eq]; omega] at this
  · have := runN_zero c (l-8) (by omega); rwa [show Nat.add 8 (l-8) = l by simp only [Nat.add_eq]; omega] at this
theorem c1_0a : runN (chk1 0) 4 = 0 := by decide +kernel
theorem c1_0b : runN (fun l => chk1 0 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_0c : runN (fun l => chk1 0 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_1a : runN (chk1 1) 4 = 0 := by decide +kernel
theorem c1_1b : runN (fun l => chk1 1 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_1c : runN (fun l => chk1 1 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_2a : runN (chk1 2) 4 = 0 := by decide +kernel
theorem c1_2b : runN (fun l => chk1 2 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_2c : runN (fun l => chk1 2 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_3a : runN (chk1 3) 4 = 0 := by decide +kernel
theorem c1_3b : runN (fun l => chk1 3 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_3c : runN (fun l => chk1 3 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_4a : runN (chk1 4) 4 = 0 := by decide +kernel
theorem c1_4b : runN (fun l => chk1 4 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_4c : runN (fun l => chk1 4 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_5a : runN (chk1 5) 4 = 0 := by decide +kernel
theorem c1_5b : runN (fun l => chk1 5 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_5c : runN (fun l => chk1 5 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_6a : runN (chk1 6) 4 = 0 := by decide +kernel
theorem c1_6b : runN (fun l => chk1 6 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_6c : runN (fun l => chk1 6 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_7a : runN (chk1 7) 4 = 0 := by decide +kernel
theorem c1_7b : runN (fun l => chk1 7 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_7c : runN (fun l => chk1 7 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_8a : runN (chk1 8) 4 = 0 := by decide +kernel
theorem c1_8b : runN (fun l => chk1 8 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_8c : runN (fun l => chk1 8 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_9a : runN (chk1 9) 4 = 0 := by decide +kernel
theorem c1_9b : runN (fun l => chk1 9 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_9c : runN (fun l => chk1 9 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_10a : runN (chk1 10) 4 = 0 := by decide +kernel
theorem c1_10b : runN (fun l => chk1 10 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_10c : runN (fun l => chk1 10 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_11a : runN (chk1 11) 4 = 0 := by decide +kernel
theorem c1_11b : runN (fun l => chk1 11 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_11c : runN (fun l => chk1 11 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_12a : runN (chk1 12) 4 = 0 := by decide +kernel
theorem c1_12b : runN (fun l => chk1 12 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem c1_12c : runN (fun l => chk1 12 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem c1_all (i l : ℕ) (hi : i < 13) (hl : l < 11) : chk1 i l = 0 := by
  interval_cases i
  · exact chunk c1_0a c1_0b c1_0c l hl
  · exact chunk c1_1a c1_1b c1_1c l hl
  · exact chunk c1_2a c1_2b c1_2c l hl
  · exact chunk c1_3a c1_3b c1_3c l hl
  · exact chunk c1_4a c1_4b c1_4c l hl
  · exact chunk c1_5a c1_5b c1_5c l hl
  · exact chunk c1_6a c1_6b c1_6c l hl
  · exact chunk c1_7a c1_7b c1_7c l hl
  · exact chunk c1_8a c1_8b c1_8c l hl
  · exact chunk c1_9a c1_9b c1_9c l hl
  · exact chunk c1_10a c1_10b c1_10c l hl
  · exact chunk c1_11a c1_11b c1_11c l hl
  · exact chunk c1_12a c1_12b c1_12c l hl
end Wits.Gaussian.V14.Red.EP
end

/-! ### EQs0 -/
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000
/-! Endpoint matrix, part 34: integer checks of the seam entries. -/
namespace Wits.Gaussian.V14.Red.EP
def ZT46 : Nat := 70368744177664
def T100 : Nat := 1267650600228229401496703205376
/-- the edge of cell i seen from side s (0: right edge, 1: left edge) -/
def edQ (i s : Nat) : P2 := Nat.rec (motive := fun _ => P2) (eRt i) (fun _ _ => eLt i) s
def edo (s : Nat) : Nat := Nat.sub 1 s
def Xp (k : Nat) : P2 := ⟨Xt k,ZT46⟩
def Aus (i s : Nat) : P2 := pad2 ⟨Nat.mul S (Pn i),Nat.mul S 7125⟩ (psc 125 (edQ i s))
def Ass (i s k : Nat) : P2 := pad2 (Aus i s) (png (psc 125 (Xp k)))
def LE (i s m : Nat) : Nat := absN (TEi i m (edo s))
def RE (i s m : Nat) : Nat := Nat.add (RTi i m (Nat.add 1 (edo s))) 1
def Vs (i s l : Nat) (k : P2 → Nat) : Nat := sumK (fun m => fp (Xh i l m) fun x => fp (TEi i m (edo s)) fun y => pmu x y) 12 k ⟨0,0⟩
def rad0 : Nat := Nat.mul (Nat.mul T36 10000) 200
def drv (i s k : Nat) : Nat := Nat.add (sgt i) (xst i)
def radS (i s l : Nat) : Nat := Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul (drv i s 0) 125) (absN (QP i l))) (Nat.mul D4 (Nat.mul (MM l) T64))) rad0)
  (Nat.add (Nat.mul (Nat.mul (Nat.mul 25 S) (Nat.add NN0 1)) (Nat.mul (rrN i l (RE i s) (LE i s)) 200)) (Nat.mul (Nat.mul (Nat.mul 25 S) (wwN i l (LE i s))) rad0))
/-- slope: signed value and size -/
def SLv (i s : Nat) : P2 := ⟨Nat.add (SLt (Nat.add (Nat.mul 2 (Nat.mul 2 i)) (edo s))) (SLt (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 i) 1)) (edo s))),Nat.mul 2 H95⟩
def SRv (i s : Nat) : Nat := Nat.add (Nat.add (SRt (Nat.add (Nat.mul 2 (Nat.mul 2 i)) (edo s))) (SRt (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 i) 1)) (edo s)))) 2
def saN (i s k : Nat) : Nat := Nat.add (Nat.add (absN (pad2 (psc (Nat.mul D4 T100) (Ass i s k)) (psc (Nat.mul (Nat.mul NN0 (Nat.mul 25 S)) T36) (SLv i s)))) (Nat.mul (Nat.mul 125 (drv i s 0)) (Nat.mul D4 T100)))
  (Nat.add (Nat.mul (Nat.mul (Nat.mul 25 S) (Nat.add NN0 1)) (Nat.add (Nat.mul (SRv i s) T36) (SFt i))) (Nat.mul (Nat.mul (Nat.mul 25 S) (absN (SLv i s))) T36))
def radD (i s k : Nat) : Nat := Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul 125 (sgt i)) D4) (Nat.mul (DD k) T64)) rad0) (Nat.mul (Nat.mul (Nat.mul 13 (saN i s k)) (DD k)) 10000)
def Dl2 (l : Nat) : Nat := Nat.mul (Nat.mul (Nat.mul (Nat.mul 3125 S) D4) (LNt l)) (Nat.mul (DD l) T64)
def SZp (k l : Nat) : P2 := ⟨SZt (Nat.add (Nat.mul 11 k) l),O143⟩
/-- one side of a seam entry -/
def Bs (i s k l : Nat) (V : P2) : P2 := pad2 (psc (Nat.mul D4 (Nat.mul (MM l) T64)) (pmu (Ass i s k) (QP i l))) (png (psc (Nat.mul NN0 (Nat.mul 25 S)) V))
def chkSm (k l : Nat) : Nat := bnd (Dl2 l) fun Dl => bnd (Ad k) fun a => bnd (Nat.add a 1) fun b => bnd (eqN k l) fun q =>
  Nat.add (Vs a 0 l fun V0 => Vs b 1 l fun V1 => fp (Bs a 0 k l V0) fun B0 => fp (Bs b 1 k l V1) fun B1 =>
    nearN (psc Dl (SZp k l)) (psc (Nat.mul PU T80) (pad2 (pad2 B0 (png B1)) (psc (Nat.mul q (Nat.mul D4 (Nat.mul (DD l) T64))) (pad2 (Aus b 1) (png (Aus a 0)))))) Dl)
   (Nat.sub (Nat.add (Nat.mul (Nat.mul PU T80) (Nat.add (Nat.add (radS a 0 l) (radS b 1 l)) (Nat.mul q (Nat.add (radD a 0 k) (radD b 1 k))))) (Nat.mul Dl rad0)) (Nat.mul (Nat.mul (SRa (Nat.add (Nat.mul 11 k) l)) Dl) rad0))
end Wits.Gaussian.V14.Red.EP
end

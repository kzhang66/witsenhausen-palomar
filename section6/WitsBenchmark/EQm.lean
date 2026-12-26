/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EQmd
public import WitsBenchmark.EQn
public import WitsBenchmark.EQc_M
public import WitsBenchmark.V14PhaseHessianUnpadded

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000
/-! Endpoint matrix, part 37: integer checks of the ledger. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian
def nb : Nat := 5192296858534827628530497
def ix (i j l : Nat) : Nat := Nat.add (Nat.mul 11 (Nat.add (Nat.mul 48 i) j)) l
def Rg (i l : Nat) : Nat := Nat.add (GR (Nat.add (Nat.mul 11 i) l)) nb
def O215 : Nat := 52656145834278593348959013841835216159447547700274555627155488768
def AP (i l : Nat) : P2 := ⟨At (Nat.add (Nat.mul 11 i) l),O215⟩
/-- sizes of the padded entries -/
def cU (i l : Nat) : Nat := bnd (Rg i l) fun r => runN (fun j => adN (Ut (ix i j l)) (Nat.add (absN (ZP i j l)) r)) 48
def cA (i l : Nat) : Nat := sumK (fun j => psc (mu (Nat.add (Nat.mul 48 i) j)) (ZP i j l)) 48 (fun a => nearN a (AP i l) 0) ⟨0,0⟩
def cB (i l : Nat) : Nat := bnd (Nat.mul 1004702 (Rg i l)) fun r => Nat.sub (runN (fun j => Nat.mul (mu (Nat.add (Nat.mul 48 i) j)) (Nat.add r (Nat.mul 4702 (absN (ZP i j l))))) 48) (Bt (Nat.add (Nat.mul 11 i) l))
def cS (l : Nat) : Nat := Nat.sub (runN (fun i => runN (fun j => Ut (ix i j l)) 48) 13) (St l)
/-- the Gram sum -/
def sqN (k l : Nat) : Nat := runN (fun i => runN (fun j => Nat.mul (UMt (Nat.add (Nat.mul 48 i) j)) (Nat.mul (Ut (ix i j k)) (Ut (ix i j l)))) 48) 13
def toP (z : Int) : P2 := ⟨z.toNat,(-z).toNat⟩
def leP (a b : P2) : Nat := Nat.sub (Nat.add a.p b.n) (Nat.add b.p a.n)
def T272 : Nat := 7588550360256754183279148073529370729071901715047420004889892225542594864082845696
def cG (k l : Nat) : Nat := bnd (sqN k l) fun s => Nat.add (Nat.sub s (Nat.mul (atIndex (outerN ⟨Nat.mod k 11,Nat.mod_lt k (by decide)⟩) l).toNat T272)) (Nat.sub s (Nat.mul (atIndex (outerN ⟨Nat.mod l 11,Nat.mod_lt l (by decide)⟩) k).toNat T272))
def sbN (k l : Nat) : Nat := Nat.add (Nat.mul 2 nb) (Nat.mul (eqN k l) (Nat.add (Nat.div (Nat.mul 13 (Nat.mul PU T80)) (Nat.mul 100000000000 (LNt k))) 1))
def Rs (k l : Nat) : Nat := Nat.add (SRa (Nat.add (Nat.mul 11 k) l)) (sbN k l)
def FF (k : Nat) : Nat := Nat.mul 11150372599265311570767859136324180752990208 (LNt k)
def T32 : Nat := 4294967296
/-- the first-order term, in units 10^-6/FF -/
def VV (k l : Nat) (K : P2 → Nat) : Nat := sumK (fun i => psc (Mn i) (pmu (QP i k) (AP i l))) 13 K ⟨0,0⟩
def WW (k l : Nat) : Nat := runN (fun i => Nat.mul (Nat.mul (Mn i) (absN (QP i k))) (Bt (Nat.add (Nat.mul 11 i) l))) 13
def cRn (k l : Nat) : Nat := bnd (Rs k l) fun r => bnd (absN (SZp k l)) fun z => Nat.add (Nat.mul (Nat.mul (LNt k) T32) (Nat.add (Nat.mul 1004200 r) (Nat.mul 4200 z))) (Nat.mul 2000000 (Nat.add z r))
def cL (k l : Nat) : Nat := bnd (FF k) fun F => VV k l fun v => bnd (Nat.add (Nat.add (WW k l) (Nat.mul (Nat.mul 2000000 (St l)) F)) (Nat.mul F (cRn k l))) fun r =>
  fp (pad2 (psc 1000000 v) (psc F (psc (Nat.mul 1000000 (Nat.mul (LNt k) T32)) (SZp k l)))) fun t => bnd (Nat.mul (Nat.mul PU 1000000) F) fun q =>
  Nat.add (leP (psc q (toP (atIndex (crossLo ⟨Nat.mod k 11,Nat.mod_lt k (by decide)⟩) l))) (pad2 t ⟨0,r⟩)) (leP (pad2 t ⟨r,0⟩) (psc q (toP (atIndex (crossHi ⟨Nat.mod k 11,Nat.mod_lt k (by decide)⟩) l))))
theorem cU_all : runN (fun i => runN (cU i) 11) 13 = 0 := by decide +kernel
theorem cA_all : runN (fun i => runN (cA i) 11) 13 = 0 := by decide +kernel
theorem cB_all : runN (fun i => runN (cB i) 11) 13 = 0 := by decide +kernel
theorem cS_all : runN cS 11 = 0 := by decide +kernel
theorem UM_chk : ∀ i : Fin 13, runN (fun j => adN (UMt (Nat.add (Nat.mul 48 i) j)) ((upperMass i).getD j 0)) 48 = 0 := by decide +kernel
theorem cG_0_0 : runN (fun l => cG 0 (Nat.add 0 l)) 4 = 0 := by decide +kernel
theorem cG_0_1 : runN (fun l => cG 0 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem cG_0_2 : runN (fun l => cG 0 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem cG_1_0 : runN (fun l => cG 1 (Nat.add 1 l)) 4 = 0 := by decide +kernel
theorem cG_1_1 : runN (fun l => cG 1 (Nat.add 5 l)) 4 = 0 := by decide +kernel
theorem cG_1_2 : runN (fun l => cG 1 (Nat.add 9 l)) 2 = 0 := by decide +kernel
theorem cG_2_0 : runN (fun l => cG 2 (Nat.add 2 l)) 4 = 0 := by decide +kernel
theorem cG_2_1 : runN (fun l => cG 2 (Nat.add 6 l)) 4 = 0 := by decide +kernel
theorem cG_2_2 : runN (fun l => cG 2 (Nat.add 10 l)) 1 = 0 := by decide +kernel
theorem cG_3_0 : runN (fun l => cG 3 (Nat.add 3 l)) 4 = 0 := by decide +kernel
theorem cG_3_1 : runN (fun l => cG 3 (Nat.add 7 l)) 4 = 0 := by decide +kernel
theorem cG_4_0 : runN (fun l => cG 4 (Nat.add 4 l)) 4 = 0 := by decide +kernel
theorem cG_4_1 : runN (fun l => cG 4 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem cG_5_0 : runN (fun l => cG 5 (Nat.add 5 l)) 4 = 0 := by decide +kernel
theorem cG_5_1 : runN (fun l => cG 5 (Nat.add 9 l)) 2 = 0 := by decide +kernel
theorem cG_6_0 : runN (fun l => cG 6 (Nat.add 6 l)) 4 = 0 := by decide +kernel
theorem cG_6_1 : runN (fun l => cG 6 (Nat.add 10 l)) 1 = 0 := by decide +kernel
theorem cG_7_0 : runN (fun l => cG 7 (Nat.add 7 l)) 4 = 0 := by decide +kernel
theorem cG_8_0 : runN (fun l => cG 8 (Nat.add 8 l)) 3 = 0 := by decide +kernel
theorem cG_9_0 : runN (fun l => cG 9 (Nat.add 9 l)) 2 = 0 := by decide +kernel
theorem cG_10_0 : runN (fun l => cG 10 (Nat.add 10 l)) 1 = 0 := by decide +kernel
theorem cG_all (k l : ℕ) (hk : k ≤ l) (hl : l < 11) : cG k l = 0 := by
  have aux {k a m : ℕ} (h : runN (fun l => cG k (Nat.add a l)) m = 0) (l : ℕ) (h₁ : a ≤ l) (h₂ : l < a+m) : cG k l = 0 := by
    have := runN_zero h (l-a) (by omega); rwa [show Nat.add a (l-a) = l by simp only [Nat.add_eq]; omega] at this
  have hk' : k < 11 := by omega
  interval_cases k
  · by_cases h₁ : l < 4
    · exact aux cG_0_0 l (by omega) (by omega)
    by_cases h₂ : l < 8
    · exact aux cG_0_1 l (by omega) (by omega)
    · exact aux cG_0_2 l (by omega) (by omega)
  · by_cases h₁ : l < 5
    · exact aux cG_1_0 l (by omega) (by omega)
    by_cases h₂ : l < 9
    · exact aux cG_1_1 l (by omega) (by omega)
    · exact aux cG_1_2 l (by omega) (by omega)
  · by_cases h₁ : l < 6
    · exact aux cG_2_0 l (by omega) (by omega)
    by_cases h₂ : l < 10
    · exact aux cG_2_1 l (by omega) (by omega)
    · exact aux cG_2_2 l (by omega) (by omega)
  · by_cases h₁ : l < 7
    · exact aux cG_3_0 l (by omega) (by omega)
    · exact aux cG_3_1 l (by omega) (by omega)
  · by_cases h₁ : l < 8
    · exact aux cG_4_0 l (by omega) (by omega)
    · exact aux cG_4_1 l (by omega) (by omega)
  · by_cases h₁ : l < 9
    · exact aux cG_5_0 l (by omega) (by omega)
    · exact aux cG_5_1 l (by omega) (by omega)
  · by_cases h₁ : l < 10
    · exact aux cG_6_0 l (by omega) (by omega)
    · exact aux cG_6_1 l (by omega) (by omega)
  · exact aux cG_7_0 l (by omega) (by omega)
  · exact aux cG_8_0 l (by omega) (by omega)
  · exact aux cG_9_0 l (by omega) (by omega)
  · exact aux cG_10_0 l (by omega) (by omega)
theorem cL_all : runN (fun k => runN (cL k) 11) 11 = 0 := by decide +kernel
end Wits.Gaussian.V14.Red.EP

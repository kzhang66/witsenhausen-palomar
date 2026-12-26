/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWInl
public import WitsBenchmark.V14GeoArrow_M

@[expose] public section

/-! Fast exact forms of the box and observation costs, the normal tables and the price strips (families V14GeoRegion, V14GeoObs,
V14GeoSheet, V14GeoBand, V14GeoExtra). The look-up tree and the two proofs `shTree_eq`, `extra_eq` are taken from `BGeo.lean` of the folder b-rapid. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 200000
namespace BW.Geo
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo Wits.Gaussian.TableBound
open BW
noncomputable section
theorem dv (a b : Nat) : Nat.div a b = a/b := rfl
theorem sl (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem sr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem ld (a b : Nat) : Nat.land a b = a &&& b := rfl
/-! the normal density -/
def E : Nat := 21474836480000000000
theorem E_eq : expScale = E := by decide +kernel
def hp (x : Nat) : Nat := Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (x) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000) 2) 21474836480000000000
theorem hv_eq (x : Nat) : halvePow x repeats = hp x := by
  have h : ∀ n, halvePow x (n+1) = Nat.div (Nat.pow (halvePow x n) 2) E := fun n => by
    show halvePow x n*halvePow x n/expScale = _
    rw [E_eq,← Nat.pow_two]; rfl
  have h0 : halvePow x 0 = x := rfl
  unfold hp repeats
  simp only [h,h0,E]
def bU (x : Nat) : Nat := raw% 8567220236579082432675840000000000/hp (21474836480000000000+Nat.pow x 2)+1
def bL (x : Nat) : Nat := raw% (398942280401432*hp (21474836480000000000-Nat.pow x 2))/21474836480000000000
theorem che : cHigh*expScale = 8567220236579082432675840000000000 := by decide +kernel
theorem cle : cLow = 398942280401432 := by decide +kernel
theorem bU_eq (x : Nat) : bellUpper x = bU x := by
  unfold bellUpper natUp bU; rw [che,hv_eq,E_eq,← Nat.pow_two]; simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq,dv,E]
theorem bL_eq (x : Nat) : bellLower x = bL x := by
  unfold bellLower natDown bL; rw [cle,hv_eq,E_eq,← Nat.pow_two]; simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq,dv,E]
theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true,fun h => by subst h; exact Nat.beq_refl a⟩
/-! the strips -/
def stp (g n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun j v => raw% v+(bU (raw% 150000+1000*j-g) <<< (128*j))) n
theorem stp_succ (g n : Nat) : stp g (n+1) = stp g n+(bU (150000+1000*n-g) <<< (128*n)) := Eq.refl _
theorem stp_eq (g n : Nat) : stripe (bandPrice g) n = stp g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stripe,ih,stp_succ]; unfold bandPrice obsScale; rw [bU_eq]
theorem strip_of {g n c : Nat} (h : Nat.beq (stp g n) c = true) : stripe (bandPrice g) n = c := (stp_eq g n).trans (beq_iff.mp h)
end
end BW.Geo

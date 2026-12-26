/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Init

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Pure
set_option maxHeartbeats 300000000
set_option maxRecDepth 30000
set_option Elab.async false
def one64 : Nat := 2^1074
def exponent64 (q : Nat) : Nat → Nat → Nat
  | 0,k => k
  | l+1,k => exponent64 q l (if 2^(k+2^l) ≤ q then k+2^l else k)
def spacing64 (n d : Nat) : Nat := 2 ^ (exponent64 (n/d) 11 0-52)
def tie64 (n d : Nat) : Nat :=
  let q := n/d
  let r := n%d
  if 2*r < d ∨ (2*r = d ∧ q%2 = 0) then q else q+1
def round64 (x : Int) (d : Nat) : Int :=
  let b := spacing64 x.natAbs d
  let a := b*tie64 x.natAbs (d*b)
  if x < 0 then -(a : Int) else (a : Int)
def mul64 (x y : Int) := round64 (x*y) one64
def add64 (x y : Int) := round64 (x+y) 1
def eeStage (a : Int) : Nat → Int × Int
  | 0 => (add64 (one64:Int) a,a)
  | k+1 =>
    let c := eeStage a k
    let t := mul64 c.2 (round64 a (k+2))
    (add64 c.1 t,t)
def repeat64 : Nat → Int → Int
  | 0,x => x
  | k+1,x => repeat64 k (mul64 x x)
def literal025 := round64 (one64:Int) 40
def feeInput (m j : Nat) : Int :=
  let q := add64 (mul64 (m*(one64:Int)) (round64 (one64:Int) 10)) (-4*one64)
  let k := add64 (round64 (19*(one64:Int)) 10) (mul64 (round64 (13*(one64:Int)) 100) q)
  round64 (mul64 (-k) literal025 * j) 1
def applyEE (x : Int) := repeat64 11 (eeStage (round64 x 2048) 15).1
def feeCode (m j : Nat) := applyEE (feeInput m j)
def codeOK (c : Int) (j : Nat) : Prop :=
  (one64:Int) < 16*c ∧ c < one64 ∧
    (one64:Int)*1024000^512 < c*(1024000+137*(j:Int))^512
instance (c : Int) (j : Nat) : Decidable (codeOK c j) := by unfold codeOK; infer_instance


def valid (m j : Nat) :=
  -(250*(one64:Int)) < feeInput m j ∧ feeInput m j < 250*(one64:Int) ∧ codeOK (feeCode m j) j

instance (m j : Nat) : Decidable (valid m j) := by unfold valid; infer_instance

def bound (m j : Nat) := ∀ i : Fin 10, valid m (j+i.val+1)
instance (m j : Nat) : Decidable (bound m j) := by unfold bound;infer_instance

theorem row {m : Nat} (ha : bound m 0) (hb : bound m 10) (hc : bound m 20) (hd : bound m 30)
    (i : Fin 40) : valid m (i.val+1) := by
  by_cases h : i.val < 10
  · simpa using ha ⟨i.val,h⟩
  by_cases h' : i.val < 20
  · have hh := hb ⟨i.val-10,by omega⟩
    change valid m (10+(i.val-10)+1) at hh
    rwa [Nat.add_sub_of_le (by omega : 10 ≤ i.val)] at hh
  by_cases h'' : i.val < 30
  · have hh := hc ⟨i.val-20,by omega⟩
    change valid m (20+(i.val-20)+1) at hh
    rwa [Nat.add_sub_of_le (by omega : 20 ≤ i.val)] at hh
  have hh := hd ⟨i.val-30,by omega⟩
  change valid m (30+(i.val-30)+1) at hh
  rwa [Nat.add_sub_of_le (by omega : 30 ≤ i.val)] at hh

end Wits.Gaussian.V14.Saving.Pure

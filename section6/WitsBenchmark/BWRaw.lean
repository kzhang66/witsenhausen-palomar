/- Part of the Lean 4.36 version of the v14 development. -/
module
public import Lean
public meta import Lean.Elab.Command
public meta import Lean

@[expose] public section

/-! `raw% t`: the same term with the primitive `Nat` functions and raw literals (constants folded). The result is
definitionally equal to `t`; for the kernel it is cheaper. -/
open Lean Meta Elab Term
namespace BW
meta def binop : List (Name × Name) := [(``HAdd.hAdd,``Nat.add),(``HSub.hSub,``Nat.sub),(``HMul.hMul,``Nat.mul),(``HDiv.hDiv,``Nat.div),
  (``HAnd.hAnd,``Nat.land),(``HShiftRight.hShiftRight,``Nat.shiftRight),(``HShiftLeft.hShiftLeft,``Nat.shiftLeft)]
meta def evalOp (f : Name) (a b : Nat) : Option Nat :=
  if f == ``Nat.add then some (a+b) else if f == ``Nat.sub then some (a-b) else if f == ``Nat.mul then some (a*b)
  else if f == ``Nat.div then some (a/b) else if f == ``Nat.shiftLeft then some (a <<< b) else none
meta partial def rawE (e : Expr) : MetaM Expr := do
  let post (e : Expr) : MetaM TransformStep := do
    if e.isAppOfArity ``OfNat.ofNat 3 && e.getArg! 0 == Lean.mkConst ``Nat then
      if let .lit (.natVal _) := e.getArg! 1 then return .done (e.getArg! 1)
    if e.isAppOfArity ``HPow.hPow 6 && e.getArg! 0 == Lean.mkConst ``Nat then
      if let some a := (e.getArg! 4).rawNatLit? then if let some b := (e.getArg! 5).rawNatLit? then return .done (mkRawNatLit (a^b))
    if let .const f _ := e.getAppFn then
      if let some g := binop.lookup f then
        if e.getAppNumArgs == 6 && e.getArg! 0 == Lean.mkConst ``Nat && e.getArg! 1 == Lean.mkConst ``Nat then
          let a := e.getArg! 4; let b := e.getArg! 5
          if let some x := a.rawNatLit? then if let some y := b.rawNatLit? then
            if let some z := evalOp g x y then return .done (mkRawNatLit z)
          return .done (mkApp2 (Lean.mkConst g) a b)
    return .done e
  Meta.transform e (post := post)
elab "raw% " t:term : term <= ty => do
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  rawE (← instantiateMVars e)
/-! kernel functions -/
noncomputable def force {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k m) (Nat.succ n)
noncomputable def pick {α : Type} (c : Bool) (a b : α) : α := Bool.rec b a c
noncomputable def both (a b : Bool) : Bool := Bool.rec false b a
/-- `f a + ... + f (a+n-1)` -/
noncomputable def sum (f : Nat → Nat) (a n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (force (Nat.add a k) f)) n
/-- all of `f a, ..., f (a+n-1)` -/
noncomputable def all (f : Nat → Bool) (a n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k ih => both (force (Nat.add a k) f) ih) n
theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := rfl
theorem pick_ble {α : Type} (a b : Nat) (x y : α) : pick (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [if_pos h,Nat.ble_eq_true_of_le h]; rfl
  · rw [if_neg h,show Nat.ble a b = false from by rw [Bool.eq_false_iff]; exact fun k => h (Nat.le_of_ble_eq_true k)]; rfl
theorem both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
theorem ble_iff {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem sum_succ (f : Nat → Nat) (a n : Nat) : sum f a (n+1) = sum f a n + f (a+n) := rfl
theorem sum_split (f : Nat → Nat) (a m n : Nat) : sum f a (m+n) = sum f a m + sum f (a+m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,sum_succ,ih,sum_succ,Nat.add_assoc,Nat.add_assoc a]
theorem all_iff (f : Nat → Bool) (a n : Nat) : all f a n = true ↔ ∀ k < n, f (a+k) = true := by
  induction n with
  | zero => exact ⟨fun _ k h => absurd h (Nat.not_lt_zero k),fun _ => rfl⟩
  | succ n ih =>
    show both (f (a+n)) (all f a n) = true ↔ _
    rw [both_iff,ih]
    exact ⟨fun h k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (h.2 k) (fun e => e ▸ h.1),fun h => ⟨h n (by omega),fun k hk => h k (by omega)⟩⟩
theorem land_mask (x n : Nat) : x &&& (2^n-1) = x % 2^n := Nat.and_two_pow_sub_one_eq_mod x n
end BW

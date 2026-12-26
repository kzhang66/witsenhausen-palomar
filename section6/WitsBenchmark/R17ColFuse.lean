/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17ColPack
public import Lean
public meta import Lean.Elab.Command
public meta import WitsBenchmark.R17ColPack
public meta import Lean

@[expose] public section

/-! E.17, force columns: the stages of one ordinate joined to one term with shared parts. -/
open Lean Meta Elab Command
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
/-- Unfold the constants `cs` at the head as long as possible; arguments stay shared. -/
meta partial def headU (env : Environment) (cs : NameSet) (e : Expr) : Expr :=
  match e.getAppFn with
  | .const c us => if cs.contains c then
      match env.find? c with
      | some i => headU env cs ((i.instantiateValueLevelParams! us).beta e.getAppArgs)
      | none => e
    else e
  | _ => e
meta partial def body (cs : NameSet) (env : Environment) : Expr → Expr
  | .lam n t b i => .lam n t (body cs env b) i
  | e => headU env cs e
/-- `join_stages f c [cs]`: definition `f`, equal to `c` with the constants `cs` unfolded at the head. -/
elab "join_stages " f:ident c:ident " [" cs:ident,* "]" : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverload c
  let cs ← cs.getElems.mapM fun x => liftCoreM <| realizeGlobalConstNoOverload x
  let some i := env.find? c | throwError "?"
  let v := body (cs.foldl (·.insert ·) {}) env (i.value!)
  let v := ShareCommon.shareCommon' v
  let n := (← getCurrNamespace) ++ f.getId
  liftCoreM <| addDecl (forceExpose := true) (.defnDecl {name := n, levelParams := [], type := i.type, value := v, hints := .abbrev, safety := .safe})
  logInfo m!"{n}: {← liftIO (v.numObjs)} objects"
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
set_option autoImplicit false
join_stages w1J w1 [w1,w2,q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19]
theorem w1J_eq : w1J = w1 := rfl
def rowOJ (R G Tp Tn a n : ℕ) : Pk → (Pk → Bool) → Bool :=
  Nat.rec (motive := fun _ => Pk → (Pk → Bool) → Bool) (fun l k => k l)
    (fun i ih l k => w1J R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add a i)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add a i))) Tp) fun p q ok K₁ K₀ =>
      Bool.rec (motive := fun _ => Bool) false (ih (Pk.one p q K₁ K₀ l) k)
        (Nat.ble ok 1393796574908163946345982392040522594123776)) n
def rowPJ (R G Tp Tn n : ℕ) : Pk → (Pk → Bool) → Bool :=
  Nat.rec (motive := fun _ => Pk → (Pk → Bool) → Bool) (fun l k => k l)
    (fun i ih l k => w1J R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 7)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 7))) Tp) fun p0 q0 ok K0 D0 =>
      Bool.rec (motive := fun _ => Bool) false (w1J R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 6)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 6))) Tp) fun p1 q1 ok K1 D1 =>
      Bool.rec (motive := fun _ => Bool) false (w1J R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 5)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 5))) Tp) fun p2 q2 ok K2 D2 =>
      Bool.rec (motive := fun _ => Bool) false (w1J R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 4)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 4))) Tp) fun p3 q3 ok K3 D3 =>
      Bool.rec (motive := fun _ => Bool) false (w1J R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 3)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 3))) Tp) fun p4 q4 ok K4 D4 =>
      Bool.rec (motive := fun _ => Bool) false (w1J R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 2)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 2))) Tp) fun p5 q5 ok K5 D5 =>
      Bool.rec (motive := fun _ => Bool) false (w1J R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 1)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 1))) Tp) fun p6 q6 ok K6 D6 =>
      Bool.rec (motive := fun _ => Bool) false (w1J R G (Nat.sub Tp (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 0)))) (Nat.sub (Nat.succ (Nat.add Tn (Nat.add (Nat.mul 8 i) 0))) Tp) fun p7 q7 ok K7 D7 =>
      Bool.rec (motive := fun _ => Bool) false (ih (Pk.many p0 q0 K0 D0 p1 q1 K1 D1 p2 q2 K2 D2 p3 q3 K3 D3 p4 q4 K4 D4 p5 q5 K5 D5 p6 q6 K6 D6 p7 q7 K7 D7 l) k)
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776))
        (Nat.ble ok 1393796574908163946345982392040522594123776)) n
def pieceJ (R G : ℕ) (lo : ℤ) (a b n₀ V k : ℕ) : Bool :=
  cond (rangeF R G lo (Nat.add (Nat.mul 8 a) b) n₀ k)
    (rowOJ R G (Int.toNat (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b)))) (Int.toNat (Int.neg (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b))))) (Nat.mul 8 a) b Pk.nil
      fun l => rowPJ R G (Int.toNat (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b)))) (Int.toNat (Int.neg (za lo (Int.ofNat (Nat.add (Nat.mul 8 a) b))))) a l
        fun l => nodesP l n₀ V k) false

theorem rowOJ_eq : rowOJ = rowO := by unfold rowOJ rowO;rw [w1J_eq]
theorem rowPJ_eq : rowPJ = rowP := by unfold rowPJ rowP;rw [w1J_eq]
theorem pieceJ_eq : pieceJ = pieceP := by unfold pieceJ pieceP;rw [rowOJ_eq,rowPJ_eq]
theorem pieceJ_ok {R G : ℕ} {lo : ℤ} {a b n₀ V k : ℕ} (h : pieceJ R G lo a b n₀ V k = true) : pieceN R G lo (8*a+b) n₀ V k = true := by
  rw [pieceJ_eq] at h;exact pieceP_ok h
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc

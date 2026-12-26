/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E19PkLay_M

@[expose] public section

/-! Sums over the rows of a group of blocks with the same observed cells and ends, compared with a compact total. -/
namespace W22
open W19 W19.Cube
set_option autoImplicit false
noncomputable section
/-- Running sums, one list entry for each observed cell, column and moment. -/
structure Sum where
  site : List (List (List W))
  rem : List (List ℕ)
  ends : List (List W × W)
  ok : Bool
def zipW {α β γ : Type} (d : γ) (f : α → β → γ → γ) (l : List α) : List β → List γ → List γ :=
  List.rec (motive := fun _ => List β → List γ → List γ) (fun _ _ => [])
    (fun a _ ih m A => List.rec (motive := fun _ => List γ) [] (fun b m' _ => f a b (A.headD d) :: ih m' A.tail) m) l
variable (h : Sh) (n : ℕ)
def accK (J : T) (K : List T) : ℕ → ℕ → List W → List W :=
  List.rec (motive := fun _ => ℕ → ℕ → List W → List W) (fun _ _ _ => [])
    (fun x _ ih m d A => accT h n d x J (A.headD (raw 0)) :: ih (Nat.succ m) (Nat.mul d (Nat.succ m)) A.tail) K
def accS (K : List T) (sp : List T) (A : List (List W)) : List (List W) := zipW [] (fun v _ A => accK h n v K 0 1 A) sp sp A
def accR (r : ℕ) (sp : List T) (A : List ℕ) : List ℕ :=
  zipW 0 (fun v _ a => Nat.add a (Nat.mul n (Nat.succ (Nat.div (Nat.mul r (co h v)) 72057594037927936)))) sp sp A
def accE (J : T) (e : EndT) (A : List W × W) : List W × W :=
  (zipW (raw 0) (fun v _ a => accT h n 1 e.q v a) e.sp e.sp A.1,accT h n 2 e.g J A.2)
def accO (o : Out) (S : Sum) : Sum :=
  ⟨zipW [] (accS h o.n) o.site o.sp S.site,zipW [] (accR h o.n) o.rem o.sp S.rem,
    zipW ([],raw 0) (fun e _ A => accE h o.n o.J e A) o.ends o.ends S.ends,and o.ok S.ok⟩
def sumB (S : Sh) (P : Panel) (N : PanT) (site : List ℕ) (obs : List (ℕ × Bool)) (l : List Blk) : Sum :=
  List.rec (motive := fun _ => Sum) ⟨[],[],[],true⟩ (fun g _ ih => accO h (blockT h S P N g site obs) ih) l
variable (f : Fm) (C : LayP)
def fitL (l : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun k _ => Nat.beq k 0)
    (fun A _ ih k n => Nat.rec (motive := fun _ => Bool) false (fun k _ => and (fitT h f C n A) (sN (restAt C n) fun n => ih k n)) k) l
def fitS (P : Panel) (S : Sum) (l : Lit) : Bool :=
  and S.ok (and (allZ (fun t s => allZ (fun q n => fitL h f C q (Nat.succ P.MT) n) t s) S.site l.site)
    (and (allZ (fun t s => allZ Nat.ble t s) S.rem l.rem)
      (allZ (fun (e : List W × W) n => and (fitL h f C e.1 P.U n) (fitT h f C (skip C P.U n) e.2)) S.ends l.ends)))
end
end W22

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightGroup

@[expose] public section

/-! E.17, light route: packed data. Nothing here needs a proof: a wrong decoding makes a test fail. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
set_option autoImplicit false

/-- Slot `i` of `w` bits. -/
def slot (w v i : ℕ) : ℕ := (v >>> (w*i)) % 2^w
/-- A slot with a bias, as an integer. -/
def slotZ (w b v i : ℕ) : ℤ := Int.subNatNat (slot w v i) b

/-- Search tree for literals: `node m a b` holds the numbers below `m` in `a`. -/
inductive Tree
  | leaf (v : ℕ)
  | node (m : ℕ) (a b : Tree)
def Tree.get : Tree → ℕ → ℕ
  | .leaf v,_ => v
  | .node m a b,i => bif Nat.blt i m then a.get i else b.get i

/-! ### Books: 12 fields of 36 bits, bias 2^35, 60 rows in a chunk -/
def field (v i : ℕ) : ℤ := slotZ 36 34359738368 v i
def rowOf (v : ℕ) : IB :=
  ⟨⟨field v 0,field v 1⟩,⟨field v 2,field v 3⟩,⟨field v 4,field v 5⟩,⟨field v 6,field v 7⟩,
    ⟨field v 8,field v 9⟩,⟨field v 10,field v 11⟩⟩
def bookOf (t : Tree) (i : ℕ) : IB := rowOf (slot 432 (t.get (i/60)) (i%60))

/-! ### Plans: words of 272 bits -/
def bits (v s w : ℕ) : ℕ := (v >>> s) % 2^w
def hintOf (v s : ℕ) : Hint :=
  let e := bits v (s+62) 20
  ⟨bits v s 8,bits v (s+8) 10,(bits v (s+18) 44 : ℕ),e,e+1⟩
def tipOf (v : ℕ) : Tip :=
  ⟨hintOf v 63,hintOf v 145,⟨bits v 227 8,bits v 235 10⟩,⟨bits v 245 8,bits v 253 10⟩⟩
/-- Word `i` of a plan: `f` bounds the depth. -/
def parse (t : Tree) : ℕ → ℕ → Plan
  | 0,_ => .done
  | f+1,i =>
    let v := slot 272 (t.get (i/360)) (i%360)
    let c := bits v 3 8
    let s := slotZ 36 34359738368 (v >>> 27) 0
    let l := parse t f (i+1)
    let r := parse t f (bits v 11 16)
    let P : Plan := match v % 8 with
      | 0 => .done
      | 1 => .act (tipOf v) .done
      | 2 => .act (tipOf v) (.gap s l r)
      | 3 => .act (tipOf v) (.off s l r)
      | 4 => .act (tipOf v) (.src s l r)
      | 5 => .gap s l r
      | 6 => .off s l r
      | _ => .src s l r
    match c with
    | 0 => P
    | j+1 => .use j P

/-! ### Glue: groups and stages may be proved in separate modules -/
variable {B : Box} {G H : ℕ → IB} {g : Grp} {gs hs : List Grp}
def Good (B : Box) (G H : ℕ → IB) (gs : List Grp) : Prop := ∀ g ∈ gs, grpTest B G H g = true
theorem Good.nil : Good B G H [] := fun _ h => absurd h List.not_mem_nil
theorem Good.cons (h : grpTest B G H g = true) (t : Good B G H gs) : Good B G H (g::gs) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|hk
  · exact h
  exact t k hk
theorem Good.append (h : Good B G H gs) (t : Good B G H hs) : Good B G H (gs++hs) := by
  intro k hk
  rcases List.mem_append.mp hk with hk|hk
  · exact h k hk
  exact t k hk
theorem Run.stage (hc : coverTest G H gs 0 = true) (hg : Good B G H gs) : Run B G H := .step gs hc hg (.refl _)
/-- A checkpoint: a book that only loosens the last one. -/
theorem Run.loosen {K : ℕ → IB} (h : Run B G H) (e : scan (fun i => (H i).done (K i)) 2760 0 = true) : Run B G K :=
  h.trans (.step [] e (fun _ h => absurd h List.not_mem_nil) (.refl _))

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWInl
public import WitsBenchmark.PracRiseRaw
public import WitsBenchmark.PracInTiles

@[expose] public section

/-! The rounded Pade bound `roundTop` over the natural numbers. Numerator and denominator occur in fourth powers, so absolute
differences replace the signed polynomials and no sign condition is needed. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Pade
open Wits.Gaussian.Local.Low Wits.Gaussian.Local.Low.Rise
open BW
noncomputable section
/-- the upper bound `ceil (M / D)` -/
def cl (M D : Nat) : Nat := raw% (M+D-1)/D
theorem cl_eq (M D : Nat) : -((-(M:Int))/(D:Int)) = (cl M D : Int) := by
  show _ = (((M+D-1)/D : Nat) : Int)
  rcases Nat.eq_zero_or_pos D with h|h
  · subst h; simp
  · have h₁ := Nat.div_add_mod (M+D-1) D
    have h₂ := Nat.mod_lt (M+D-1) h
    generalize (M+D-1)/D = c at *
    generalize (M+D-1)%D = r at *
    have h₃ : (D:Int)*c+r = M+D-1 := by
      have : D*c+r+1 = M+D := by omega
      have : ((D*c+r+1 : Nat) : Int) = ((M+D : Nat) : Int) := by rw [this]
      push_cast at this
      linarith
    have := (Int.ediv_emod_unique (a := -(M:Int)) (b := D) (r := D-1-r) (q := -c) (by omega)).mpr ⟨by linarith,by omega,by omega⟩
    rw [this.1]; ring
/-- |a-b| -/
theorem ab_eq (a b : Nat) : ((((a-b)+(b-a) : Nat) : Int))^4 = ((a:Int)-b)^4 := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h]
def e₁ (x : Nat) : Nat := 15120*20000000000^5+1260*20000000000^3*x^2+5*20000000000*x^4
def o₁ (x : Nat) : Nat := 6720*20000000000^4*x+120*20000000000^2*x^3
def e₂ (x : Nat) : Nat := 15120*20000000000^5+2100*20000000000^3*x^2+25*20000000000*x^4
def o₂ (x : Nat) : Nat := 8400*20000000000^4*x+300*20000000000^2*x^3+x^5
theorem qp (x : Nat) : Q (-(x:Int)) = ((e₁ x+o₁ x : Nat) : Int) := by unfold Q e₁ o₁ den; push_cast; ring
theorem qn (x : Nat) : Q (x:Int) = (e₁ x : Int)-o₁ x := by unfold Q e₁ o₁ den; push_cast; ring
theorem pp (x : Nat) : P (x:Int) = ((e₂ x+o₂ x : Nat) : Int) := by unfold P e₂ o₂ den; push_cast; ring
theorem pn (x : Nat) : P (-(x:Int)) = (e₂ x : Int)-o₂ x := by unfold P e₂ o₂ den; push_cast; ring
/-- `roundTop m d x` -/
def tP (m d x : Nat) : Nat := cl (m*1000000000*(e₁ x+o₁ x)^4) (d*((e₂ x-o₂ x)+(o₂ x-e₂ x))^4)
/-- `roundTop m d (-x)` -/
def tN (m d x : Nat) : Nat := cl (m*1000000000*((e₁ x-o₁ x)+(o₁ x-e₁ x))^4) (d*(e₂ x+o₂ x)^4)
theorem tP_eq (m d x : Nat) : roundTop m d x = (tP m d x : Int) := by
  unfold roundTop tP scale
  rw [if_neg (by omega),← cl_eq,qp,pn]
  congr 2
  · push_cast; ring
  · rw [Nat.cast_mul,Nat.cast_pow,ab_eq]
theorem tN_eq (m d x : Nat) : roundTop m d (-(x:Int)) = (tN m d x : Int) := by
  unfold roundTop tN scale
  rw [if_neg (by omega),← cl_eq,neg_neg,qn,pp]
  congr 2
  · rw [Nat.cast_mul,Nat.cast_pow (((e₁ x-o₁ x)+(o₁ x-e₁ x))),ab_eq]; push_cast; ring
/-! the same in raw operations, `x` a literal -/
def fP (m d x : Nat) : Nat := inl%
  let y := Nat.mul x x; let z := Nat.mul y x; let w := Nat.mul y y;
  let a := 48384000000000000000000000000000000000000000000000000000+10080000000000000000000000000000000*y+100000000000*w;
  let b := 1075200000000000000000000000000000000000000000*x+48000000000000000000000*z;
  let c := 48384000000000000000000000000000000000000000000000000000+16800000000000000000000000000000000*y+500000000000*w;
  let f := 1344000000000000000000000000000000000000000000*x+120000000000000000000000*z+Nat.mul w x;
  let q := Nat.pow (a+b) 4; let D := d*Nat.pow ((c-f)+(f-c)) 4;
  (m*1000000000*q+D-1)/D
def fN (m d x : Nat) : Nat := inl%
  let y := Nat.mul x x; let z := Nat.mul y x; let w := Nat.mul y y;
  let a := 48384000000000000000000000000000000000000000000000000000+10080000000000000000000000000000000*y+100000000000*w;
  let b := 1075200000000000000000000000000000000000000000*x+48000000000000000000000*z;
  let c := 48384000000000000000000000000000000000000000000000000000+16800000000000000000000000000000000*y+500000000000*w;
  let f := 1344000000000000000000000000000000000000000000*x+120000000000000000000000*z+Nat.mul w x;
  let D := d*Nat.pow (c+f) 4;
  (m*1000000000*Nat.pow ((a-b)+(b-a)) 4+D-1)/D
theorem dv (a b : Nat) : Nat.div a b = a/b := rfl
theorem k₁ (x : Nat) : e₁ x = 48384000000000000000000000000000000000000000000000000000+10080000000000000000000000000000000*(x*x)+100000000000*(x*x*(x*x)) := by unfold e₁; ring
theorem k₂ (x : Nat) : o₁ x = 1075200000000000000000000000000000000000000000*x+48000000000000000000000*(x*x*x) := by unfold o₁; ring
theorem k₃ (x : Nat) : e₂ x = 48384000000000000000000000000000000000000000000000000000+16800000000000000000000000000000000*(x*x)+500000000000*(x*x*(x*x)) := by unfold e₂; ring
theorem k₄ (x : Nat) : o₂ x = 1344000000000000000000000000000000000000000000*x+120000000000000000000000*(x*x*x)+x*x*(x*x)*x := by unfold o₂; ring
theorem fP_eq (m d x : Nat) : fP m d x = tP m d x := by
  unfold fP tP cl
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq,dv,k₁,k₂,k₃,k₄]
theorem fN_eq (m d x : Nat) : fN m d x = tN m d x := by
  unfold fN tN cl
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq,dv,k₁,k₂,k₃,k₄]
/-- `roundTop m d (a-b)` -/
def fS (m d a b : Nat) : Nat := pick (Nat.ble b a) (force (Nat.sub a b) (fP m d)) (force (Nat.sub b a) (fN m d))
theorem fS_eq (m d a b : Nat) : roundTop m d ((a:Int)-b) = (fS m d a b : Int) := by
  unfold fS
  rw [pick_ble,force_eq,force_eq,fP_eq,fN_eq]
  split
  · rename_i h; rw [← tP_eq]; congr 1; exact (Nat.cast_sub h).symm
  · rename_i h; rw [← tN_eq]; congr 1; rw [Nat.sub_eq,Nat.cast_sub (by omega)]; ring
/-- sums -/
def Sm (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i)) n
theorem tile_eq {f : Nat → Int} {g : Nat → Nat} (n : Nat) (h : ∀ i < n, f i = (g i : Int)) : Incoming.tile f 0 n = (Sm g n : Int) := by
  unfold Incoming.tile
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih fun i hi => h i (by omega)]
    show (Sm g n : Int)+(f (0+n)+0) = ((Sm g n+g n : Nat) : Int)
    rw [Nat.zero_add,h n (by omega)]; push_cast; ring
end
end BW.Pade

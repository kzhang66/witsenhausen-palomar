/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhasePackLedger_M

@[expose] public section

/- A bounded read of a product.  The upper and lower quotients are both
   computed by the kernel.  If an incoming carry could matter we use
   the ordinary untruncated product, without any additional hypothesis. -/
namespace Wits.Gaussian.V14.Phase.Window
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 3200
set_option Elab.async false
set_option autoImplicit false

private theorem read7_eq (x i : ℕ) : read7 x i = x / R7^i % R7 := by
  rw [read7,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

private theorem drop7_eq (x n : ℕ) : drop7 x n = x / R7^n := by
  change x >>> (slot*n) = _
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

private theorem take7_eq (x n : ℕ) : take7 x n = x % R7^n := by
  change x % slide7 1 n = _
  rw [slide7_eq,one_mul]

private theorem read7_drop (x n i : ℕ) : read7 (drop7 x n) i = read7 x (n+i) := by
  rw [read7_eq,drop7_eq,Nat.div_div_eq_div_mul,read7_eq,pow_add]

private theorem read7_take (x n i : ℕ) (hi : i < n) : read7 (take7 x n) i = read7 x i := by
  rw [read7_eq,take7_eq,read7_eq]
  have he : R7^n = R7^i*R7^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hi.le]
  rw [he,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (show n-i ≠ 0 by omega))

theorem product_prefix7 (r x j : ℕ) :
    cell7 (r * take7 x (j+1)) j = cell7 (r*x) j := by
  rw [cell7_eq,cell7_eq]
  have hp (a : ℕ) := read7_take a (j+1) j (Nat.lt_succ_self j)
  rw [← hp (r * take7 x (j+1)),← hp (r*x)]
  congr 1
  simp only [take7_eq]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem product_drop7 (r x l : ℕ) :
    r * drop7 x l ≤ drop7 (r*x) l ∧
    drop7 (r*x) l ≤ r * drop7 x l + r := by
  simp only [drop7_eq]
  have hp : 0 < R7^l := pow_pos R7_pos _
  have he := Nat.mod_add_div x (R7^l)
  have hm := Nat.mod_lt x hp
  constructor
  · rw [Nat.le_div_iff_mul_le hp]
    calc
      _ = r * (R7^l * (x / R7^l)) := by ring
      _ ≤ r * x := Nat.mul_le_mul_left r (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  · have hh : r * x ≤ (r * (x / R7^l) + r) * R7^l := by
      calc
        _ ≤ r * (R7^l * (x/R7^l) + R7^l) := Nat.mul_le_mul_left r (by omega)
        _ = _ := by ring
    calc
      _ ≤ ((r * (x / R7^l) + r) * R7^l) / R7^l := Nat.div_le_div_right hh
      _ = _ := Nat.mul_div_cancel _ hp

theorem product_digit7 (r x l h : ℕ)
    (he : drop7 (r * drop7 x l) h = drop7 (r * drop7 x l + r) h) :
    take7 (drop7 (r * drop7 x l) h) 1 = cell7 (r*x) (l+h) := by
  obtain ⟨hl,hu⟩ := product_drop7 r x l
  have hh : drop7 (r * drop7 x l) h = drop7 (drop7 (r*x) l) h := by
    apply le_antisymm
    · rw [drop7_eq,drop7_eq (drop7 _ _) h]
      exact Nat.div_le_div_right hl
    · rw [he,drop7_eq,drop7_eq (r * _ + r) h]
      exact Nat.div_le_div_right hu
  rw [hh,← cell7,cell7_eq,read7_drop,cell7_eq]

def guardedCell7 (r x j : Nat) : Nat :=
  let l := j - 6210
  let h := j - l
  let y := take7 x (j+1)
  let g := Nat.mul r (drop7 y l)
  let t := drop7 g h
  if t == drop7 (g+r) h then take7 t 1 else cell7 (Nat.mul r x) j

theorem guardedCell7_eq (r x j : ℕ) :
    guardedCell7 r x j = cell7 (Nat.mul r x) j := by
  unfold guardedCell7
  dsimp only
  split
  · rename_i he
    have hd := product_digit7 r (take7 x (j+1)) (j-6210)
      (j-(j-6210)) (eq_of_beq he)
    rw [Nat.add_sub_of_le (Nat.sub_le _ _),product_prefix7] at hd
    exact hd
  · rfl

def guardedCharge7 (p : RayRow) (r H K : Nat) : Int :=
  let j := 18204 - anchor7 p
  let y := guardedCell7 r H j
  if p.q then
    let t := guardedCell7 r K j
    let g := 2*135*(unit430:Int)^2*linear7 p.u y +
              (unit430:Int)*square7 p.u t - (8100*(unit430:Int)+p.u*135)*square7 p.u y
    (p.u-p.x)/25+g/(2*135^2*(unit430:Int)^3)
  else
    (p.u-p.x)^2/(25*(unit430:Int))+square7 p.u y/(135*(unit430:Int)^2)

theorem guardedCharge7_eq (p : RayRow) (r H K : ℕ) :
    guardedCharge7 p r H K = charge7 p r H K := by
  simp only [guardedCharge7,charge7,guardedCell7_eq]



end Wits.Gaussian.V14.Phase.Window

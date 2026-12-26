/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeStaticCosine_M
public import WitsBenchmark.V14BridgeSixStripDensity

@[expose] public section

/- main.tex 732–734, 774. Evaluate the two polynomial traces of the reference
   signal at each positive switch. These are not yet the optimal heights. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Arc.Ledger ClassicalBounds Reference
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option Elab.async false

def refHeight (i : Fin 6) : ℝ :=
  branch (sourcePiece i.succ) (cut i) - branch (sourcePiece i.castSucc) (cut i)
def target : Fin 6 → ℝ := ![6.3347,6.5099,6.8376,7.2878,7.833,8.45]
def rounding : Fin 6 → ℝ :=
  ![0.000044163,0.000002776,0.000042151,0.000026337,0.000017141,0.004205908]

def alt : List ℤ → ℤ
| [] => 0
| a::as => a-alt as

theorem cos_pi_nat (n : ℕ) : Real.cos ((n:ℝ)*Real.pi) = (-1:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.cos_add,Real.sin_pi,Real.cos_pi,ih,pow_succ]
    ring

theorem at_ends (zs : List ℤ) (n : ℕ) :
    cheb n (zs.map (fun z : ℤ => (z:ℝ)/unit)) 1 = (zs.sum:ℝ)/unit ∧
    cheb n (zs.map (fun z : ℤ => (z:ℝ)/unit)) (-1) = (-1:ℝ)^n*(alt zs:ℝ)/unit := by
  induction zs generalizing n with
  | nil => simp [cheb,alt]
  | cons a as ih =>
    simp only [List.map_cons,cheb,Real.arccos_one,mul_zero,Real.cos_zero,mul_one,
      Real.arccos_neg_one,cos_pi_nat,(ih (n+1)).1,(ih (n+1)).2,alt,
      List.sum_cons,Int.cast_add,Int.cast_sub,pow_succ]
    constructor <;> ring

theorem junction (i : Fin 6) :
    (sourcePiece i.succ).1 = cut i ∧ (sourcePiece i.castSucc).2.1 = cut i ∧
    (sourcePiece i.castSucc).1 < cut i ∧ cut i < (sourcePiece i.succ).2.1 := by
  fin_cases i
  · refine ⟨rfl,rfl,?_,?_⟩
    · change pc0.1 < pc1.1
      norm_num [pc0,pc1]
    · change pc1.1 < pc1.2.1
      norm_num [pc1]
  · refine ⟨rfl,rfl,?_,?_⟩
    · change pc1.1 < pc2.1
      norm_num [pc1,pc2]
    · change pc2.1 < pc2.2.1
      norm_num [pc2]
  · refine ⟨rfl,rfl,?_,?_⟩
    · change pc2.1 < pc3.1
      norm_num [pc2,pc3]
    · change pc3.1 < pc3.2.1
      norm_num [pc3]
  · refine ⟨rfl,rfl,?_,?_⟩
    · change pc3.1 < pc4.1
      norm_num [pc3,pc4]
    · change pc4.1 < pc4.2.1
      norm_num [pc4]
  · refine ⟨rfl,rfl,?_,?_⟩
    · change pc4.1 < pc5.1
      norm_num [pc4,pc5]
    · change pc5.1 < pc5.2.1
      norm_num [pc5]
  · refine ⟨rfl,rfl,?_,?_⟩
    · change pc5.1 < pc6.1
      norm_num [pc5,pc6]
    · change pc6.1 < pc6.2.1
      norm_num [pc6]

def raw (i : Fin 6) : ℤ :=
  alt (sourceCard i.succ).2.2 - (sourceCard i.castSucc).2.2.sum

theorem refHeight_exact (i : Fin 6) : refHeight i = (raw i:ℝ)/unit := by
  obtain ⟨hl,hr,ha,hb⟩ := junction i
  have h₁ : (2*cut i-(sourcePiece i.succ).1-(sourcePiece i.succ).2.1)/
      ((sourcePiece i.succ).2.1-(sourcePiece i.succ).1) = -1 := by
    rw [hl,div_eq_iff (sub_pos.mpr hb).ne']
    ring
  have h₂ : (2*cut i-(sourcePiece i.castSucc).1-(sourcePiece i.castSucc).2.1)/
      ((sourcePiece i.castSucc).2.1-(sourcePiece i.castSucc).1) = 1 := by
    rw [hr,div_eq_iff (sub_pos.mpr ha).ne']
    ring
  rw [refHeight,branch,branch,h₁,h₂,←input_eq,←input_eq,raw,Int.cast_sub,sub_div]
  simp only [convertCard,(at_ends _ _).1,(at_ends _ _).2,pow_zero,one_mul]

def center9 : Fin 6 → ℤ := ![6334700000,6509900000,6837600000,7287800000,7833000000,8450000000]
def err9 : Fin 6 → ℤ := ![44163,2776,42151,26337,17141,4205908]
theorem raw_bounds : ∀ i : Fin 6,
    |raw i - center9 i*10^63| ≤ err9 i*10^63 := by decide +kernel

theorem refHeight_error (i : Fin 6) : |refHeight i - target i| ≤ rounding i := by
  have he : target i = ((center9 i*10^63:ℤ):ℝ)/unit ∧
      rounding i = ((err9 i*10^63:ℤ):ℝ)/unit := by
    fin_cases i <;> norm_num [target,rounding,center9,err9,unit,Matrix.cons_val]
  rw [refHeight_exact,he.1,he.2,← sub_div,abs_div,
    abs_of_pos (show (0:ℝ) < unit by norm_num [unit])]
  apply div_le_div_of_nonneg_right _ (by norm_num [unit])
  exact_mod_cast raw_bounds i

end Wits.Gaussian.V14.Inward.Jumps

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterStart
public import Wits.I94

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit

def cutIndex (i : Fin 6) (b : Bool) : Fin 14 :=
  if b then ⟨7+i.val,by omega⟩ else ⟨6-i.val,by omega⟩
def anchorCut (i : Fin 6) : ℝ :=
  ![Reference.pc1.1,Reference.pc2.1,Reference.pc3.1,Reference.pc4.1,
    Reference.pc5.1,Reference.pc6.1] i
def signedCut (i : Fin 6) (b : Bool) := if b then anchorCut i else -anchorCut i
def pinnedCut (i : Fin 6) (b : Bool) (θ : ℝ) :=
  location (cutIndex i b) (argument θ)
def cutNat (i : Fin 6) : ℕ := ![3294624623518281664579020846937133,
  9963610305449919893593845150508020,16872317120805412765131256134471690,
  24168841239031835651724152440348900,31972096890738547893227906874440850,
  40371663110923566403157801297064190] i
def cutNum (i : Fin 6) (b : Bool) : ℤ := if b then cutNat i else -(cutNat i:ℤ)
def deltaN (i : Fin 6) : ℕ := ![29,45,80,116,143,2541011] i
def speedN (i : Fin 6) : ℕ := ![100001,102426,107237,114097,122511,132120] i
def cutDelta (i : Fin 6) := (deltaN i:ℝ)/10^15+1.02e-9*((speedN i:ℝ)/100000)

def packed₀ : List ℤ → ℤ
  | [] => 0
  | [c] => c
  | c::_::cs => c-packed₀ cs

theorem cut_eq (i : Fin 6) : anchorCut i = (cutNat i:ℝ)/10^33 := by
  fin_cases i <;> norm_num [anchorCut,cutNat,Reference.pc1,Reference.pc2,Reference.pc3,
    Reference.pc4,Reference.pc5,Reference.pc6]

theorem signed_eq (i : Fin 6) (b : Bool) : signedCut i b = (cutNum i b:ℝ)/10^33 := by
  cases b <;> simp [signedCut,cutNum,cut_eq,neg_div]

theorem signed_abs (i : Fin 6) (b : Bool) : |signedCut i b| = anchorCut i := by
  have h : 0 ≤ anchorCut i := by rw [cut_eq];positivity
  cases b <;> simp [signedCut,abs_of_nonneg h]

theorem packed_value (C : List ℤ) (k : ℕ) :
    evaluate 0 ordinate k C =
      cheb k 0 * ordinate (packed₀ C) + cheb (k+1) 0 * ordinate (packed₀ C.tail) := by
  induction C generalizing k with
  | nil => simp [evaluate,packed₀,ordinate]
  | cons c C ih =>
    rw [evaluate,ih (k+1),recur]
    have he : packed₀ (c::C) = c-packed₀ C.tail := by cases C <;> simp [packed₀]
    rw [he,List.tail_cons]
    unfold ordinate
    push_cast
    ring

theorem pinned_value (i : Fin 6) (b : Bool) :
    pinnedCut i b phase = ordinate (packed₀ (cuts (cutIndex i b))) := by
  unfold pinnedCut location curve
  rw [show argument phase = 0 by norm_num [argument,phase],packed_value]
  simp [cheb]

theorem packed_gap :
    ∀ (i : Fin 6) (b : Bool),
      (packed₀ (cuts (cutIndex i b))*10^33-cutNum i b*(Outer.scale:ℤ)).natAbs ≤
        deltaN i*10^18*Outer.scale := by decide +kernel

theorem anchor_gap (i : Fin 6) (b : Bool) :
    |pinnedCut i b phase-signedCut i b| ≤ (deltaN i:ℝ)/10^15 := by
  rw [pinned_value,signed_eq,ordinate]
  have h := (Nat.cast_le (α:=ℝ)).mpr (packed_gap i b)
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  push_cast at h
  have hs : 0 < (Outer.scale:ℝ) := by norm_num [Outer.scale]
  have e (x y : ℝ) : x/Outer.scale-y/10^33 = (x*10^33-y*Outer.scale)/(10^33*Outer.scale) := by
    field_simp
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 10^33*Outer.scale),
    div_le_iff₀ (by positivity)]
  norm_num at h ⊢
  linarith only [h]

end Wits.Gaussian.V14.InlineTransfer

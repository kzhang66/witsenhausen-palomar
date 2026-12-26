/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP48Prior_T
public import WitsBenchmark.V14PhaseWeights64
public import WitsBenchmark.V14PhaseFast3Input0_M
public import WitsBenchmark.V14PhaseFast3Input12
public import WitsBenchmark.EM

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 23: the certificate inputs read back from the reference data. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
def rawZ (a : ℤ) : ℤ := decode64 (word64 a)
theorem rounded_eq (a : ℤ) : rounded64 a = (rawZ a:ℝ)/2^430 := by unfold rounded64 val430 rawZ d430; norm_num
def zP (z : ℤ) : P2 := ⟨z.toNat,(-z).toNat⟩
theorem zP_v (z : ℤ) : (zP z).v = z := by
  have : (z.toNat:ℤ)-(-z).toNat = z := by omega
  unfold zP P2.v; exact_mod_cast this
def posN (a : ℤ) (c : ℕ) (d : P2) : ℕ :=
  nearN (psc (125*S) (zP (rawZ a))) (psc (2^430) (pad2 ⟨S*Pn c,S*7125⟩ (psc 125 d))) (125*2^430)
theorem posN_ok {a : ℤ} {c : ℕ} {d : P2} (h : posN a c d = 0) : |rounded64 a-yN (Pn c)-d.v/S| ≤ 1/S := by
  have := nearN_ok h
  rw [psc_v,psc_v,pad2_v,psc_v,zP_v] at this
  have v₁ : (⟨S*Pn c,S*7125⟩:P2).v = S*((Pn c:ℝ)-7125) := by unfold P2.v; push_cast; ring
  rw [v₁] at this
  have hS := S_pos
  rw [rounded_eq]; unfold yN
  have hp : (0:ℝ) < 125*S*2^430 := by positivity
  rw [show (rawZ a:ℝ)/2^430-((Pn c:ℝ)-7125)/125-d.v/S = (((125*S:ℕ):ℝ)*rawZ a-((2^430:ℕ):ℝ)*(S*((Pn c:ℝ)-7125)+((125:ℕ):ℝ)*d.v))/(125*S*2^430) by push_cast; field_simp; (try ring),abs_div,abs_of_pos hp,div_le_div_iff₀ hp hS]
  refine (mul_le_mul_of_nonneg_right this hS.le).trans (le_of_eq ?_)
  push_cast; ring
def atField (l : List Fields7) (j : Fin 48) := (l[j.val]?.map Fields7.u).getD 0
theorem srcU (i : Fin 13) (j : Fin 48) : sourceU i (ruleNode j) = atField (boardPanel7 3 i) j := by
  rw [show atField (boardPanel7 3 i) j = nodeS7 3 i j by fin_cases j <;> rfl]
  rw [← nodeS_eq,anchor3,nodeSignal,nodePoint,from_cell (by norm_num : |pinned-pinned| ≤ 0.000000035)]; rfl
theorem edgU (i : Fin 13) (t : ℤ) : sourceU i t = edgeU7 3 i t := by
  have hh := edgeU_eq 3 i t
  rw [anchor3,from_cell (by norm_num : |pinned-pinned| ≤ 0.000000035)] at hh
  exact hh
def chkP (l : List Fields7) (i : ℕ) : ℕ := runN (fun j => posN ((l[j]?.map Fields7.u).getD 0) i (dP2 i j)) 48
theorem chkP_all (i : Fin 13) : chkP (boardPanel7 3 i) i = 0 := by
  fin_cases i
  · change chkP (boardPanel7 3 0) 0 = 0
    rw [← checked3_000.1]
    decide +kernel
  · change chkP (boardPanel7 3 1) 1 = 0
    rw [← checked3_001.1]
    decide +kernel
  · change chkP (boardPanel7 3 2) 2 = 0
    rw [← checked3_002.1]
    decide +kernel
  · change chkP (boardPanel7 3 3) 3 = 0
    rw [← checked3_003.1]
    decide +kernel
  · change chkP (boardPanel7 3 4) 4 = 0
    rw [← checked3_004.1]
    decide +kernel
  · change chkP (boardPanel7 3 5) 5 = 0
    rw [← checked3_005.1]
    decide +kernel
  · change chkP (boardPanel7 3 6) 6 = 0
    rw [← checked3_006.1]
    decide +kernel
  · change chkP (boardPanel7 3 7) 7 = 0
    rw [← checked3_007.1]
    decide +kernel
  · change chkP (boardPanel7 3 8) 8 = 0
    rw [← checked3_008.1]
    decide +kernel
  · change chkP (boardPanel7 3 9) 9 = 0
    rw [← checked3_009.1]
    decide +kernel
  · change chkP (boardPanel7 3 10) 10 = 0
    rw [← checked3_010.1]
    decide +kernel
  · change chkP (boardPanel7 3 11) 11 = 0
    rw [← checked3_011.1]
    decide +kernel
  · change chkP (boardPanel7 3 12) 12 = 0
    rw [← checked3_012.1]
    decide +kernel
theorem u_ok (i : Fin 13) (j : Fin 48) : |rounded64 (sourceU i (ruleNode j))-Cr i-dr i j| ≤ 1/S := by
  rw [srcU]; exact posN_ok (runN_zero (chkP_all i) j j.2)
theorem eL_chk : ∀ i : Fin 13, posN (edgeU7 3 i (-1)) i (eLt i) = 0 := by decide +kernel
theorem eR_chk : ∀ i : Fin 13, posN (edgeU7 3 i 1) i (eRt i) = 0 := by decide +kernel
theorem eL_ok (i : Fin 13) : |rounded64 (sourceU i (-1))-Cr i-eLr i| ≤ 1/S := by
  have := edgU i (-1); rw [Int.cast_neg,Int.cast_one] at this; rw [this]; exact posN_ok (eL_chk i)
theorem eR_ok (i : Fin 13) : |rounded64 (sourceU i 1)-Cr i-eRr i| ≤ 1/S := by
  have := edgU i 1; rw [Int.cast_one] at this; rw [this]; exact posN_ok (eR_chk i)
def masN (a : ℤ) (c j : ℕ) : ℕ := bnd (Nat.mul (Mn c) (mu (48*c+j))) fun p => bnd (rawZ a).toNat fun r =>
  nearN ⟨Nat.mul (Nat.mul r (2^230)) 1000000,0⟩ ⟨Nat.mul (Nat.mul p (2^430)) 1000000,0⟩ (Nat.mul p (2^430))+(Nat.sub 1 (mu (48*c+j))+(Nat.sub 1 (Mn c)))+(-(rawZ a)).toNat
theorem mas_chk : ∀ i : Fin 13, runN (fun j => masN (lineMass ((phaseRows7 i).getD j [])) i j) 48 = 0 := by decide +kernel
theorem m_ok (i : Fin 13) (j : Fin 48) : 0 < μr i j ∧ 0 < Mr i ∧ |rounded64 (weight430 pinned i j)-Mr i*μr i j| ≤ Mr i*μr i j/10^6 := by
  have h := runN_zero (mas_chk i) j j.2
  have e : rounded64 (weight430 pinned i j) = (rawZ (lineMass (phaseLine i j)):ℝ)/2^430 := by
    simp only [rounded64,val430,panelM,rawZ,d430]; norm_num
  rw [e]
  change masN (lineMass (phaseLine i j)) i j = 0 at h
  unfold masN at h; rw [bnd_eq,bnd_eq] at h
  generalize rawZ (lineMass (phaseLine i j)) = z at h ⊢
  have h₁ := nearN_ok (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero h).1).1
  have h₂ : 1 ≤ mu (48*i+j) := by simp only [Nat.sub_eq] at h; omega
  have h₃ : 1 ≤ Mn i := by simp only [Nat.sub_eq] at h; omega
  have h₄ : (z.toNat:ℤ) = z := by simp only [Nat.sub_eq] at h; omega
  have h₄ : (z.toNat:ℝ) = z := by exact_mod_cast h₄
  have g₂ : (0:ℝ) < mu (48*i+j) := by exact_mod_cast h₂
  have g₃ : (0:ℝ) < Mn i := by exact_mod_cast h₃
  refine ⟨by unfold μr; positivity,by unfold Mr; positivity,?_⟩
  unfold P2.v at h₁; push_cast [Nat.mul_eq] at h₁; rw [h₄] at h₁
  unfold Mr μr
  have hp : (0:ℝ) < 2^430*2^230*1000000 := by positivity
  rw [show (z:ℝ)/2^430-(Mn i:ℝ)/2^160*((mu (48*i+j):ℝ)/2^70) = ((z*2^230*1000000-0)-(Mn i*mu (48*i+j)*2^430*1000000-0))/(2^430*2^230*1000000) by field_simp; (try ring),abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (le_of_eq ?_).trans (h₁.trans (le_of_eq ?_))
  · norm_num
  · norm_num; ring
end Wits.Gaussian.V14.Red.EP

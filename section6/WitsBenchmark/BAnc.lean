/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BHot
public import WitsBenchmark.V14CP98Pure041_F

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
namespace Wits.Gaussian.V14.FitPath.Fast98
open Wits.Gaussian.V14.FitPath
theorem nodeA_eq (s i : Nat) : nodeA s i = Anchor.node s i := by
  unfold nodeA; rw [six_eq,hA_eq]; rfl
theorem hunA_eq (s i : Nat) : hunA s i = Anchor.hundred s i := by
  unfold hunA hunX; simp only [rec_ble]; rfl
theorem facA_eq (s i : Nat) : fexA s (maxF (Nat.succ i) (Nat.sub 512 i)) = Anchor.factor s i := by
  unfold fexA Anchor.factor
  simp only [cube_eq]
  rw [rec_ble,maxF_eq,six_eq,hA_eq]
  exact (Nat.min_def).symm
theorem word_eq (a b f j m : Nat) : wordF a b (Nat.mul 1000000000000000000000000 f) j m = Anchor.word a b f j m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold Anchor.word; rw [← ih]; rfl
theorem lay_eq {s j m i : Nat} (h : i < 512) : layF s j m i (nodeA s (i+1)) (nodeA s (512-(i+1))) (nodeA s i) (nodeA s (512-i)) = Anchor.layer s j m i := by
  unfold layF Anchor.layer
  rw [facA_eq,word_eq,upF_eq,half_eq]
  simp only [nodeA_eq,hunA_eq]
  unfold Anchor.left Anchor.right
  rw [show 512-1-i+1 = 512-i by omega,show 512-(i+1) = 512-1-i by omega]
  rfl
theorem blockA_eq {s j m p : Nat} (k : Nat) (h : p+k ≤ 512) : blockA s j m p k (nodeA s (p+k)) (nodeA s (512-(p+k))) = Anchor.block s j m p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold Anchor.block
    rw [← ih (by omega),← lay_eq (i := p+k) (by omega)]
    exact Nat.add_comm _ _
theorem anchor_of {s j m p k x : Nat} (h : both (Nat.ble (Nat.add p k) 512) (Nat.beq (blockA s j m p k (nodeA s (Nat.add p k)) (nodeA s (Nat.sub 512 (Nat.add p k)))) x) = true) :
    Anchor.block s j m p k = x := by
  rw [both_iff,ble_iff,beq_iff] at h
  exact (blockA_eq k h.1).symm.trans h.2
end Wits.Gaussian.V14.FitPath.Fast98

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee2
public import WitsBenchmark.V14CP62Bound

@[expose] public section

/-! ### BWCP64Boxes -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
set_option maxHeartbeats 140000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem case108_0x5 : Grid 0 108 5 8492 3103 80 2725 491 170 4945 [(4273, 491), (4452, 491), (4579, 491), (4670, 491), (4737, 491), (4787, 491), (4825, 491), (4855, 491), (4881, 471), (4913, 398), (4945, 281)] := by fee_decide [Grid,Chain,Box,Bill]
theorem case108_0x7 : Grid 0 108 7 12015 3103 130 2725 491 170 4945 [(4366, 491), (4606, 491), (4776, 491), (4900, 491), (4945, 334)] := by fee_decide [Grid,Chain,Box,Bill]
theorem case108_0x10 : Grid 0 108 10 17409 3103 206 2725 491 170 4945 [(4431, 491), (4711, 491), (4908, 491), (4945, 303)] := by fee_decide [Grid,Chain,Box,Bill]
theorem case108_7x7 : Grid 7 108 7 17246 3872 136 2725 491 220 5211 [(4407, 491), (4662, 491), (4831, 491), (4947, 491), (5029, 491), (5089, 491), (5135, 491), (5174, 458), (5211, 319)] := by fee_decide [Grid,Chain,Box,Bill]
theorem case108_7x10 : Grid 7 108 10 26314 3872 214 2725 491 220 5211 [(4480, 491), (4778, 491), (4974, 491), (5110, 491), (5210, 491), (5211, 16)] := by fee_decide [Grid,Chain,Box,Bill]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
end

/-! ### BWFee3 -/
section
/-! A Boolean test for the grids of V14CP62Bound (modules CP62Boxes, CP63Boxes, CP67Outer). Unfolding them on concrete numbers by `simp` makes the
kernel replay the unfolding, which is as dear as the old evaluation; here the implication is proved once for all arguments. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Fee
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open BW
noncomputable section
theorem frc3 {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
def a₁ : Nat := 3132
def a₂ : Nat := 468
def a₃ : Nat := 1425000*270
def a₄ : Nat := 25000*270
def uG : Nat := Wits.Gaussian.V14.Outer.Gap.unit
def winT (z B Q K C l h t : Nat) : Bool := force (raw% l-K+a₂) fun x => force (raw% h+B) fun y => force (tlF z y x) fun v => force (raw% 57*Nat.pow (l-Q) 2) fun q => force uG fun U =>
  both (both (Nat.ble (raw% K+a₁) l) (both (Nat.ble Q l) (Nat.ble t K)))
    (both (pick (Nat.beq t K) true (Nat.ble (raw% 1425000*C+57*Nat.pow Q 2) (raw% 100*Nat.pow t 2+q+a₃)))
      (both (Nat.ble (raw% 4*t*U) (raw% 57*(l-t)*v)) (Nat.ble (raw% (1425000*C+57*Nat.pow Q 2)*U) (raw% 1425*Nat.pow (l-t) 2*v+(100*Nat.pow t 2+q)*U))))
theorem winT_ok {z B Q K C l h t : Nat} (H : winT z B Q K C l h t = true) : Window z B Q K C l h t := by
  unfold winT at H
  simp only [frc3,both_iff,ble_iff,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq] at H
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅,h₆⟩ := H
  unfold Window
  rw [tl_swap]
  unfold a₁ at h₁
  unfold a₂ uG at h₅ h₆
  refine ⟨h₁,h₂,h₃,?_,h₅,h₆⟩
  by_cases e : t = K
  · exact Or.inl e
  · right
    rw [show Nat.beq t K = false from by rw [Bool.eq_false_iff]; exact fun h => e (Nat.eq_of_beq_eq_true h)] at h₄
    have h₄ := ble_iff.mp h₄
    unfold a₃ at h₄
    exact h₄
def blkT (z B Q K C D : Nat) (hs : List (Nat × Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun l => Nat.ble D l) (fun h _ ih l => both (winT z B Q K C l h.1 h.2) (ih h.1)) hs
theorem blkT_ok {z B Q K C D : Nat} : ∀ (hs : List (Nat × Nat)) (l : Nat), blkT z B Q K C D hs l = true → Block z B Q K C D l hs
  | [], l, H => by rw [Block]; exact ble_iff.mp H
  | h::hs, l, H => by
    have H' := both_iff.mp H
    rw [Block]
    exact ⟨winT_ok H'.1,blkT_ok hs h.1 H'.2⟩
def gridT (A J b z w B Q K C D : Nat) (hs : List (Nat × Nat)) : Bool := force (Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.origin A) fun o => force (CutBills.width b) fun W =>
  both (both (both (Nat.ble (raw% W+1) o) (Nat.ble 1 z)) (both (Nat.ble w z) (Nat.ble (raw% (z-w)*25*b) (raw% z*B))))
    (both (both (cert (raw% 25*(o-W)) (raw% 25*(o+J)) z) (cert (raw% 25*o) (raw% 25*(o+J)) w))
      (both (both (Nat.ble Q D) (Nat.ble (raw% Nat.pow Q 2+25000*C) (raw% Nat.pow (D-Q) 2+a₄))) (blkT z B Q K C D hs 4025)))
def gridG (o W A J b z w B Q K C D : Nat) (hs : List (Nat × Nat)) : Prop :=
  W < o ∧ 0 < z ∧ w ≤ z ∧ (z-w)*25*b ≤ z*B ∧ CutBills.Numeric.Certified (25*(o-W)) (25*(o+J)) z ∧
  CutBills.Numeric.Certified (25*o) (25*(o+J)) w ∧ Q ≤ D ∧ Q^2+25000*C ≤ (D-Q)^2+a₄ ∧ Block z B Q K C D 4025 hs
theorem gridG_of {A J b z w B Q K C D : Nat} {hs : List (Nat × Nat)} (H : gridT A J b z w B Q K C D hs = true) : gridG (Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.origin A) (CutBills.width b) A J b z w B Q K C D hs := by
  unfold gridT at H
  rw [frc3,frc3] at H
  generalize Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.origin A = o at *
  generalize CutBills.width b = W at *
  have H₁ := both_iff.mp H
  have H₂ := both_iff.mp H₁.1
  have H₃ := both_iff.mp H₂.1
  have H₄ := both_iff.mp H₂.2
  have H₅ := both_iff.mp H₁.2
  have H₆ := both_iff.mp H₅.1
  have H₇ := both_iff.mp H₅.2
  have H₈ := both_iff.mp H₇.1
  exact ⟨ble_iff.mp H₃.1,ble_iff.mp H₃.2,ble_iff.mp H₄.1,ble_iff.mp H₄.2,cert_ok H₆.1,cert_ok H₆.2,ble_iff.mp H₈.1,ble_iff.mp H₈.2,blkT_ok hs 4025 H₇.2⟩
theorem grid_of {A J b z w B Q K C D : Nat} {hs : List (Nat × Nat)} (H : gridT A J b z w B Q K C D hs = true) : Grid A J b z w B Q K C D hs := by
  have h := gridG_of H
  unfold gridG a₄ at h
  unfold Grid
  rw [Nat.sub_zero]
  exact h
end
end BW.Fee
end

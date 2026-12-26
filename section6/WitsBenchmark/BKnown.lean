/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingPureCheck00_M

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
/-! Fast test for `known` of V14SavingPureCheckKnown: the table `registered` (a match on 74 numerals, 28 ms a call in the kernel) is read from one packed word. -/
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Fast
open Wits.Gaussian.V14.Saving.Hard Wits.Gaussian.V14.Saving.Hard.Price Wits.Gaussian.V14.Saving.Hard.Price.Acc
def regT : Nat := 0x14163e13163e12163e15183c16173c15173c14173c16163c15163c14163c13163c12163c17183a16183a15183a18173a17173a16173a15173a14173a1a163a19163a18163a17163a16163a15163a14163a13163a1918381818381718381618381b17381a17381917381817381717381617381517381c16381b16381a16381916381816381716381616381516381416381f18371c17371b17371a17371917371817371717371c16371b16371a16371916371816371716371616371516371f18361c17361b17361a17361c16361b16361a16361916361816361b16351a1635
def r1 (k : Nat) : Nat := Nat.land (Nat.shiftRight regT (Nat.mul 24 k)) 255
def r2 (k : Nat) : Nat := Nat.land (Nat.shiftRight regT (Nat.add (Nat.mul 24 k) 8)) 255
def r3 (k : Nat) : Nat := Nat.land (Nat.shiftRight regT (Nat.add (Nat.mul 24 k) 16)) 255
theorem reg_tab : ∀ k : Fin 74, registered k.val = (r1 k.val, r2 k.val, r3 k.val) := by decide +kernel
noncomputable section
def both (a b : Bool) : Bool := Bool.rec false b a
def itemF (k u ch : Nat) : Bool :=
  both (Nat.ble (Nat.succ k) 74) (both (Nat.beq (r1 k) (gap u)) (both (Nat.beq (r2 k) (V u)) (Nat.beq (r3 k) ch)))
def knownF (n : Nat) : Bool := itemF (atRow n) (row n) (choice n)
end
theorem both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [both]
theorem ble_iff {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
theorem known_of {n : Nat} (h : knownF n = true) : known n = true := by
  unfold knownF itemF at h
  simp only [both_iff, ble_iff, beq_iff] at h
  obtain ⟨a, b, c, d⟩ := h
  unfold known
  apply decide_eq_true
  refine ⟨by omega, ?_⟩
  rw [reg_tab ⟨atRow n, by omega⟩]
  (try dsimp only)
  rw [b, c, d]
theorem all_of {f g : Nat → Bool} (hfg : ∀ i, f i = true → g i = true) : ∀ n, inspectAll f n = true → inspectAll g n = true
  | 0, _ => rfl
  | n+1, h => by
    unfold inspectAll at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨hfg _ h.1, all_of hfg n h.2⟩
theorem knowns_of {m n : Nat} (h : inspectAll (fun i => knownF (m+i)) n = true) : inspectAll (fun i => known (m+i)) n = true :=
  all_of (fun _ => known_of) n h
end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Fast

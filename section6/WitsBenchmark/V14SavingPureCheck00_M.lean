/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingPureAssess

@[expose] public section

/-! ### V14SavingPureCheck00 -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through256 : ∀ i < 256, Sound i := more (k:=256) through0 (by decide +kernel)
theorem through512 : ∀ i < 512, Sound i := more (k:=256) through256 (by decide +kernel)
theorem through768 : ∀ i < 768, Sound i := more (k:=256) through512 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
end

/-! ### V14SavingPureCheckKnown -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def feeMap (n : Nat) : Nat :=
  let j := n/210
  let bits : Nat := (if j < 1 then 0x6363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363632d2c2b2a6363636363636363292827262524236363636363632221201f1e1d1c1b1a6363196363636363636363636363636363636318171615141363636363636363631211100f0e0d0c0b6363630a6363636363636363636363636363636309080763636363636363636363630605040302636363636363636363636363636363636363636363636363636363636363636363636363636301006363636363636363 else 0x636363636363636363636363636363636363636363636363636363636363636363636363636363494847636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363634663636363636363636363636345444363636363636363636363634241403f3e63636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363636363633d3c3b636363636363636363633a39383736636363636363633534333231302f2e63)
  (bits >>> (8*(n%210))) % 256

def registered (i : Nat) : Nat × Nat × Nat :=
  match i with
  | 0 => (53,22,26)
  | 1 => (53,22,27)
  | 2 => (54,22,24)
  | 3 => (54,22,25)
  | 4 => (54,22,26)
  | 5 => (54,22,27)
  | 6 => (54,22,28)
  | 7 => (54,23,26)
  | 8 => (54,23,27)
  | 9 => (54,23,28)
  | 10 => (54,24,31)
  | 11 => (55,22,21)
  | 12 => (55,22,22)
  | 13 => (55,22,23)
  | 14 => (55,22,24)
  | 15 => (55,22,25)
  | 16 => (55,22,26)
  | 17 => (55,22,27)
  | 18 => (55,22,28)
  | 19 => (55,23,23)
  | 20 => (55,23,24)
  | 21 => (55,23,25)
  | 22 => (55,23,26)
  | 23 => (55,23,27)
  | 24 => (55,23,28)
  | 25 => (55,24,31)
  | 26 => (56,22,20)
  | 27 => (56,22,21)
  | 28 => (56,22,22)
  | 29 => (56,22,23)
  | 30 => (56,22,24)
  | 31 => (56,22,25)
  | 32 => (56,22,26)
  | 33 => (56,22,27)
  | 34 => (56,22,28)
  | 35 => (56,23,21)
  | 36 => (56,23,22)
  | 37 => (56,23,23)
  | 38 => (56,23,24)
  | 39 => (56,23,25)
  | 40 => (56,23,26)
  | 41 => (56,23,27)
  | 42 => (56,24,22)
  | 43 => (56,24,23)
  | 44 => (56,24,24)
  | 45 => (56,24,25)
  | 46 => (58,22,19)
  | 47 => (58,22,20)
  | 48 => (58,22,21)
  | 49 => (58,22,22)
  | 50 => (58,22,23)
  | 51 => (58,22,24)
  | 52 => (58,22,25)
  | 53 => (58,22,26)
  | 54 => (58,23,20)
  | 55 => (58,23,21)
  | 56 => (58,23,22)
  | 57 => (58,23,23)
  | 58 => (58,23,24)
  | 59 => (58,24,21)
  | 60 => (58,24,22)
  | 61 => (58,24,23)
  | 62 => (60,22,18)
  | 63 => (60,22,19)
  | 64 => (60,22,20)
  | 65 => (60,22,21)
  | 66 => (60,22,22)
  | 67 => (60,23,20)
  | 68 => (60,23,21)
  | 69 => (60,23,22)
  | 70 => (60,24,21)
  | 71 => (62,22,18)
  | 72 => (62,22,19)
  | 73 => (62,22,20)

  | _ => (0,0,0)

def atRow (n : Nat) : Nat :=
  feeMap (((gap (row n)-53)*3+(V (row n)-22))*14+(choice n-18))

def known (n : Nat) : Bool :=
  decide (atRow n < 74 ∧ registered (atRow n) = (gap (row n), V (row n),choice n))

theorem start_known : ∀ i < 0, known i = true := by omega
theorem known_add {m n : Nat} (h : ∀ i < m, known i = true)
    (t : inspectAll (fun i => known (m+i)) n = true) :
    ∀ i < m+n, known i = true := by
  intro i hi
  by_cases h₀ : i < m
  · exact h i h₀
  have ht := inspect_spec _ t (show i-m < n by omega)
  rwa [Nat.add_sub_of_le (Nat.le_of_not_lt h₀)] at ht

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/-! ### V14SavingPureCheckPaid0 -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem pos_more {m n : Nat} (h : ∀ i < m, 0 < B i)
    (he : inspectAll (fun i => decide (0 < B (m+i))) n = true) : ∀ i < m+n, 0 < B i := by
  intro i hi
  by_cases h₀ : i < m
  · exact h i h₀
  have ht := inspect_spec _ he (show i-m < n by omega)
  simp only [Nat.add_sub_of_le (Nat.le_of_not_lt h₀),decide_eq_true_eq] at ht
  exact ht
theorem pos_b_0 : ∀ i < 0, 0 < B i := by omega
theorem pos_b_256 : ∀ i < 256, 0 < B i := pos_more (n:=256) pos_b_0 (by decide +kernel)
theorem pos_b_512 : ∀ i < 512, 0 < B i := pos_more (n:=256) pos_b_256 (by decide +kernel)
theorem pos_b_768 : ∀ i < 768, 0 < B i := pos_more (n:=256) pos_b_512 (by decide +kernel)
theorem pos_b_1024 : ∀ i < 1024, 0 < B i := pos_more (n:=256) pos_b_768 (by decide +kernel)
theorem pos_b_1280 : ∀ i < 1280, 0 < B i := pos_more (n:=256) pos_b_1024 (by decide +kernel)
theorem pos_b_1536 : ∀ i < 1536, 0 < B i := pos_more (n:=256) pos_b_1280 (by decide +kernel)
theorem pos_b_1792 : ∀ i < 1792, 0 < B i := pos_more (n:=256) pos_b_1536 (by decide +kernel)
theorem pos_b_2048 : ∀ i < 2048, 0 < B i := pos_more (n:=256) pos_b_1792 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

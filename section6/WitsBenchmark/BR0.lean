/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.KB

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Fast
/-- One test for a whole pricing. -/
noncomputable def lowT (l j cut : Nat) : Bool :=
  Nat.ble (Nat.succ (Nat.mul (ratF (Nat.mul (Nat.mul 250 j) (Nat.sub cut 1)) (Nat.add (Nat.mul 249750 j) (Nat.mul (Nat.mul 625 j) j))) 4611686018427387904)) (Nat.mul l 100000000000000000000000000000000)
noncomputable def fitT (p j t : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.mul (Nat.mul 200000 t) 4611686018427387904) (Nat.mul (Nat.mul j 4611686018427387904) 10000000000000000000000000000000000000000000000000000000000000000))
    (Nat.mul (Nat.mul 40000000 p) 10000000000000000000000000000000000000000000000000000000000000000)
theorem low_ok {l j cut : Nat} (e : lowT l j cut = true) : lowEnough l j cut := by
  unfold lowT at e
  rw [rat_eq] at e
  exact ble_iff.mp e
theorem fit_ok {p j t : Nat} (e : fitT p j t = true) : fits p j t := by
  have h := ble_iff.mp e
  unfold fits
  have e₁ : (10000000000000000000000000000000000000000000000000000000000000000:Nat) = Q*Q := rfl
  have e₂ : (4611686018427387904:Nat) = scale := rfl
  have h' : 200000*t*scale + j*scale*(Q*Q) ≤ 40000000*p*(Q*Q) := h
  rwa [← Nat.mul_assoc,← Nat.mul_assoc] at h'
theorem priced_ok {m l p j cut : Nat} {f : Nat → Nat × Nat} (h₁ : lowT l j cut = true)
    (h₂ : fitT p j (totF (spreadF m l j cut f) 0 2000) = true) : Priced m l p j cut f := by
  refine ⟨low_ok h₁,?_⟩
  have h := fit_ok h₂
  rw [tot_eq _ _ (spread_eq m l j cut f)] at h
  have e : (fun i => spread m l j cut f (0+i)) = spread m l j cut f := by funext i; rw [Nat.zero_add]
  rwa [e] at h
end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Fast

module
public import WitsBounds.YJoin3
public import WitsBounds.VecRaise

@[expose] public section

/- Kaiqing Zhang, AI-assisted. Select one phase from a shared packed table. -/
namespace ContactsV3.Row.Compact3.Vec

theorem AllY.select {Q R : Nat → Nat → Prop} {t : YT4}
    (h : AllY Q t) (f : ∀ p v, Q p v → R p v) : AllY R t :=
  fun k => f _ _ (h k)

theorem AllY.split4 {A B C D : Nat → Nat → Prop} {t : YT4}
    (h : AllY (fun p v => A p v ∧ B p v ∧ C p v ∧ D p v) t) :
    AllY A t ∧ AllY B t ∧ AllY C t ∧ AllY D t :=
  ⟨fun k => (h k).1, fun k => (h k).2.1, fun k => (h k).2.2.1, fun k => (h k).2.2.2⟩

theorem top4 {g : Four.Row.Grid} {l : Links} {j goal : Nat} {t : YT4}
    (ht : ∀ k, Ob g l 0 (pth (t.rd k)) (Packed4.ln (vl (t.rd k)) j))
    (h0 : Nat.beq (pth (t.rd 0)) 0 = true)
    (h1 : Nat.ble goal (Packed4.ln (vl (t.rd 0)) j) = true)
    (xs : List Nat) (p : Four.Row.Legal g 0 [] xs) : goal ≤ cost g l 0 [] xs :=
  Nat.le_trans (Nat.le_of_ble_eq_true h1)
    (ht 0 [] Hist.nil (Nat.eq_of_beq_eq_true h0).symm [] xs (List.prefix_refl []) p)

end ContactsV3.Row.Compact3.Vec

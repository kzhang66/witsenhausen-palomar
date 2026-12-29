module
public import WitsBounds.Vec5
public import WitsBounds.ZK5G0P0QK3
public import WitsBounds.ZK5G0P13QK3
public import WitsBounds.ZK5G0PM13QK3
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Four packed lanes. A spare lane repeats
   the zero phase. Only the distinct phases enter the weighted inequality. -/
namespace ContactsV3.Row.FewK5G0P0.Fleet.V4
open ContactsV3.Row.Compact5 ContactsV3.Row.Compact5.Vec Four.Row

def Q4 (i p v : Nat) : Prop :=
  VOb grid links 0 i p v ∧
  VOb FewK5G0P13.grid FewK5G0P13.links 1 i p v ∧
  VOb FewK5G0PM13.grid FewK5G0PM13.links 2 i p v ∧
  VOb FewK5G0P0.grid FewK5G0P0.links 3 i p v

noncomputable def rows4 (i : Nat) (rows : PT) : Bool :=
  vRowsCheck grid links 0 i rows &&
  vRowsCheck FewK5G0P13.grid FewK5G0P13.links 1 i rows &&
  vRowsCheck FewK5G0PM13.grid FewK5G0PM13.links 2 i rows &&
  vRowsCheck FewK5G0P0.grid FewK5G0P0.links 3 i rows

noncomputable def entry4 (i vs yval : Nat) : Bool :=
  upto (fun r => Nat.blt (Packed4.ln vs r) (2^47)) 4 &&
  Nat.ble (Packed4.ln vs 0) (movement grid i 43 + Packed4.ln yval 0) &&
  Nat.ble (Packed4.ln vs 1) (movement FewK5G0P13.grid i 43 + Packed4.ln yval 1) &&
  Nat.ble (Packed4.ln vs 2) (movement FewK5G0PM13.grid i 43 + Packed4.ln yval 2) &&
  Nat.ble (Packed4.ln vs 3) (movement FewK5G0P0.grid i 43 + Packed4.ln yval 3)

theorem zero4 (i : Nat) : AllY (Q4 i) (.leaf 0) := by
  intro k
  have hz : (YT4.leaf 0).rd k = 0 := by
    change (0 >>> (320*k)) % _ = 0
    simp
  rw [hz]
  exact ⟨VOb.zero _ _ _ _ _, VOb.zero _ _ _ _ _, VOb.zero _ _ _ _ _, VOb.zero _ _ _ _ _⟩

theorem page4 {i : Nat} {rows : PT} {YT : YT4} {ST : PT}
    (hi : Nat.blt i 57 = true) (hr : rows4 i rows = true)
    (hY : AllY (Q4 (i+1)) YT) (hS : AllR (SOb grid i) ST)
    (vs y T N n : Nat) (hv : entry4 i vs (vl (YT.rd y)) = true)
    (ok : vPageF YT ST rows 43 KF ON 4 vs y T N n = true) :
    AllY (Q4 i) (.leaf N) := by
  have hi' : i < 57 := le_of_blt hi
  simp only [rows4,Bool.and_eq_true] at hr
  obtain ⟨⟨⟨r0,r1⟩,r2⟩,r3⟩ := hr
  simp only [entry4,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨hfit,e0⟩,e1⟩,e2⟩,e3⟩ := hv
  have hs : ∀ r, r < 4 → Packed4.ln vs r < 2^47 :=
    fun r hr => le_of_blt (upto_spec hfit r hr)
  have ok := (vPageF_eq ..).symm.trans ok
  intro k
  refine ⟨?_,?_,?_,?_⟩
  · exact vPage_sound (by decide : 0 < 4) const hi'
      ⟨hs,Nat.le_of_ble_eq_true e0⟩ (fun t => (hY t).1) hS (vr_ok r0) ok k
  · exact vPage_sound (by decide : 1 < 4) FewK5G0P13.Fleet.const hi'
      ⟨hs,Nat.le_of_ble_eq_true e1⟩ (fun t => (hY t).2.1)
      (FewK5G0P13.Fleet.adopt hi' hS) (vr_ok r1) ok k
  · exact vPage_sound (by decide : 2 < 4) FewK5G0PM13.Fleet.const hi'
      ⟨hs,Nat.le_of_ble_eq_true e2⟩ (fun t => (hY t).2.2.1)
      (FewK5G0PM13.Fleet.adopt hi' hS) (vr_ok r2) ok k
  · exact vPage_sound (by decide : 3 < 4) FewK5G0P0.Fleet.const hi'
      ⟨hs,Nat.le_of_ble_eq_true e3⟩ (fun t => (hY t).2.2.2)
      hS (vr_ok r3) ok k

def NT57 : YT4 := .leaf 0
theorem layer57 : AllY (Q4 57) NT57 := zero4 57

end ContactsV3.Row.FewK5G0P0.Fleet.V4

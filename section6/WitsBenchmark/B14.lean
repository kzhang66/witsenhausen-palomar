/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B13
public import WitsBenchmark.C0_M

@[expose] public section

/-! Lane B, part 14: soundness of the additional test. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan
open Pan (Gd Pd Cd Sg)
variable {m : ℕ} {D : Desc m} {g : Gd} {p : Pd}
theorem c_cd (hF : Fits D g p) (n : ℕ) : Pan.cC p.cd n = D.c n ∧ Pan.cE p.cd n = D.ex n := by
  obtain ⟨hl,hd⟩ := B.cd_get hF
  unfold Pan.cC Pan.cE
  by_cases hn : n < m+1
  · obtain ⟨d,d₁,d₂,d₃⟩ := hd ⟨n,hn⟩
    rw [Desc.c,Desc.ex,dif_pos hn,dif_pos hn,←d₂,←d₃]
    simp only at d₁
    simp [List.getD,List.getElem?_map,d₁]
  · rw [Desc.c,Desc.ex,dif_neg hn,dif_neg hn]
    have : p.cd[n]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD,List.getElem?_map,this]
theorem nearE_ok {a b w : ℕ} (h : Pan.nearE a b w = true) : a ≤ b+w ∧ b ≤ a+w := by
  simp only [Pan.nearE,Bool.and_eq_true,Nat.ble_eq] at h; exact h
theorem tame_ok (hF : Fits D g p) (h : Pan.tameT m p.cd = true) : Tame D := by
  simp only [Pan.tameT,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,List.mem_range,Bool.or_eq_true,Nat.beq_eq,(c_cd hF _).1,(c_cd hF _).2] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,h₁₀⟩,h₁₁⟩ := h
  exact {
    two := ⟨h₁,h₂⟩
    low := h₃
    gap := fun j hj => (h₄ j hj).1.1
    first := h₅
    last := h₆
    span := h₇
    span' := h₈
    step := fun j hj => nearE_ok (h₄ j hj).1.2
    inner := fun j h h' => by
      rcases (h₄ j (by omega)).2 with (e | e) | e
      · omega
      · omega
      · exact nearE_ok e
    firstE := h₉
    lastE := h₁₀
    exl := fun i => by have := h₁₁ i.val i.isLt; rwa [B.ex_eq] at this }
theorem small_ok {As : List (List ℕ)} (h : Pan.smallT m As = true) : SmallD m As := by
  simp only [Pan.smallT,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,List.mem_range] at h
  intro i hi n hn k hk
  have q := h i hi n hn k hk
  generalize (As.getD i []).getD n 0/2^(256*k)%2^256 = x at q ⊢
  obtain ⟨a,b⟩ := q
  have a' : (2^124:ℤ) ≤ (x:ℤ)+2^92 := by exact_mod_cast a
  have b' : (x:ℤ) ≤ 2^124+2^92 := by exact_mod_cast b
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem reach_ok (hF : Fits D g p) {j : ℕ} {s : Sg} (h : Pan.reachT m p.cd j s = true) : Reach D j s := by
  simp only [Pan.reachT,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,List.mem_range,Bool.or_eq_true,Nat.blt_eq,(c_cd hF _).2] at h
  intro l hl h₁ h₂
  rcases h l (by omega) with (e | e) | e
  · omega
  · omega
  · exact e
/-- soundness of the additional test -/
theorem extra_ok {As : List (List ℕ)} {sg : List Sg} (hF : Fits D g p) (h : Pan.extraT m p As sg = true) :
    Tame D ∧ SmallD m As ∧ ∀ j ≤ m+1, ∀ z, Reach D j (sg.getD j z) := by
  simp only [Pan.extraT,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  refine ⟨tame_ok hF h.1.1,small_ok h.1.2,fun j hj z => ?_⟩
  have q := h.2 j (by omega)
  by_cases hl : j < sg.length
  · have e : ∀ y, sg.getD j y = sg[j] := fun y => by simp [List.getD,hl]
    rw [e] at q ⊢; exact reach_ok hF q
  · exfalso
    have e : ∀ y, sg.getD j y = y := fun y => by simp [List.getD,List.getElem?_eq_none (not_lt.mp hl)]
    rw [e] at q
    have := (reach_ok hF q (min j m) (by omega) (by omega) (by omega)).1
    have k : D.ex (min j m) ≤ 48 := by
      have := (tame_ok hF h.1.1).exl ⟨min j m,by omega⟩
      rwa [←B.ex_eq] at this
    simp only at this
    omega
end PanPlan
end

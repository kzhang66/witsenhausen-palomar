/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.GB

@[expose] public section

/-! Lane D, glue C: the lists of the segments give the sums of a cell. -/
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace PanPlan
open Real Finset
open Pan (Has p1 p2 N0)
open PanD (Rl Ll Prs DL Lists cut20)

theorem dropL_eq {α : Type} : ∀ (n : ℕ) (l : List α), Pan.dropL n l = l.drop n
  | 0, _ => rfl
  | _+1, [] => rfl
  | n+1, _::l => dropL_eq n l
theorem segR_eq (rs : List ℕ) (rn rf ln lf : ℕ) {out asc : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : out.reverse = p::asc) :
    Pan.segR rs rn rf ln lf out = [[p1 p,p2 p],DL p1 ((rs.drop rn).zip asc),DL p2 ((rs.drop rn).zip asc),DL p1 ((rs.drop rf).zip (p::asc)),
      DL p2 ((rs.drop rf).zip (p::asc)),DL p1 ((rs.drop ln).zip out),DL p2 ((rs.drop ln).zip out),DL p1 ((rs.drop lf).zip out),DL p2 ((rs.drop lf).zip out)] := by
  unfold Pan.segR
  rw [PanD.revL_eq,List.append_nil,h]
  simp only [←PanD.dots_eq,←dropL_eq]
variable {r : ℕ → ℕ} {F : ℕ → ℕ × ℕ}
theorem zip_two {a b : ℕ} (ha : a ≤ 1361) (hb : 1361 ≤ a+b) {F' : ℕ → ℕ × ℕ} (hF : ∀ n < b, F' n = F (a+n)) :
    ((List.range 1361).map r).zip ((List.range a).map F)++(((List.range 1361).map r).drop a).zip ((List.range b).map F') = (List.range 1361).map fun l => (r l,F l) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp only [List.length_append,List.length_zip,List.length_map,List.length_range,List.length_drop]; omega
  · have hi : i < 1361 := by simpa using h₂
    by_cases h : i < a
    · rw [List.getElem_append_left (by simp only [List.length_zip,List.length_map,List.length_range]; omega)]
      simp
    · have hl : (((List.range 1361).map r).zip ((List.range a).map F)).length = a := by simp only [List.length_zip,List.length_map,List.length_range]; omega
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_zip,List.getElem_drop,List.getElem_map,List.getElem_range,hl]
      rw [hF _ (by omega),show a+(i-a) = i by omega]
theorem zip_one {a : ℕ} (ha : 1361 ≤ a) : ((List.range 1361).map r).zip ((List.range a).map F) = (List.range 1361).map fun l => (r l,F l) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp only [List.length_zip,List.length_map,List.length_range]; omega
  · simp

variable {m : ℕ} {D : Desc m}
/-! ### Segments of the mesh -/
theorem K_succ (j : ℕ) (hj : j ≤ m) : D.K (j+1) = D.c j := by unfold Desc.K; rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
theorem K_last : D.K (m+2) = D.c m+1362 := by unfold Desc.K; rw [if_neg (by omega),if_neg (by omega)]
theorem K_zero : D.K 0 = D.c 0-1361 := by unfold Desc.K; rw [if_pos rfl]
theorem Pos.Kstep (h : Pos D) {j : ℕ} (hj : j ≤ m+1) : D.K j+850 ≤ D.K (j+1) := by
  rcases Nat.lt_or_ge j (m+1) with h' | h'
  · rw [K_succ j (by omega)]
    cases j with
    | zero => rw [K_zero]; have := h.left; omega
    | succ j => rw [K_succ j (by omega)]; exact (h.gaps j (by omega)).1
  · rw [show j = m+1 by omega,K_last,K_succ m le_rfl]; omega
theorem Pos.Kmono (h : Pos D) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m+2) : D.K a ≤ D.K b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b+1) with h' | h'
    · exact (ih (by omega) (by omega)).trans (by have := h.Kstep (j:=b) (by omega); omega)
    · rw [show a = b+1 by omega]
/-- segment of a mesh number -/
def J (D : Desc m) (k : ℕ) : ℕ := Nat.findGreatest (fun j => D.K j ≤ k) (m+1)
theorem J_eq (h : Pos D) {j k : ℕ} (hj : j ≤ m+1) (h₁ : D.K j ≤ k) (h₂ : k < D.K (j+1)) : J D k = j := by
  unfold J
  rw [Nat.findGreatest_eq_iff]
  exact ⟨hj,fun _ => h₁,fun n hn hn' hc => by have := h.Kmono (show j+1 ≤ n by omega) (by omega); omega⟩
theorem J_spec {k : ℕ} (h₁ : D.K 0 ≤ k) (h₂ : k < D.K (m+2)) : J D k ≤ m+1 ∧ D.K (J D k) ≤ k ∧ k < D.K (J D k+1) := by
  have a : J D k ≤ m+1 := Nat.findGreatest_le _
  refine ⟨a,Nat.findGreatest_spec (P:=fun j => D.K j ≤ k) (Nat.zero_le _) h₁,?_⟩
  by_contra hc
  push_neg at hc
  rcases Nat.lt_or_ge (J D k) (m+1) with h' | h'
  · have : J D k+1 ≤ J D k := Nat.le_findGreatest (P:=fun j => D.K j ≤ k) (by omega) hc
    omega
  · rw [show J D k+1 = m+2 by omega] at hc; omega

/-- **the points of all segments** -/
theorem segs_ok (hp : Pos D) {rows : List ℕ} {Ss : List (List (List ℕ))} (h : ∀ j ≤ m+1, SegOk D rows j (Ss.getD j [])) :
    ∃ pt B, Pts D pt B ∧ ∀ j ≤ m+1, ∃ (rn rf ln lf : ℕ) (out : List (ℕ × ℕ)), Ss.getD j [] = Pan.segR (Pan.rowsM rows) rn rf ln lf out ∧
      out = ((List.range (D.K (j+1)-D.K j)).map fun n => pt (D.K (j+1)-1-n)) ∧ out.reverse = ((List.range (D.K (j+1)-D.K j)).map fun n => pt (D.K j+n)) ∧
      (if j = 0 then 1361 ≤ rn else rn = 0) ∧ (if j ≤ 1 then 1361 ≤ rf else rf+1 = D.c (j-1)-D.c (j-2)) ∧
      (if j ≤ m then ln = 0 else 1361 ≤ ln) ∧ (if j+1 ≤ m then lf = D.c (j+1)-D.c j else 1361 ≤ lf) := by
  have h' : ∀ j, ∃ (rn rf ln lf : ℕ) (out : List (ℕ × ℕ)) (b : ℕ → ℝ → ℝ), j ≤ m+1 → (OutOk D j out b ∧ Ss.getD j [] = Pan.segR (Pan.rowsM rows) rn rf ln lf out ∧
    (if j = 0 then 1361 ≤ rn else rn = 0) ∧ (if j ≤ 1 then 1361 ≤ rf else rf+1 = D.c (j-1)-D.c (j-2)) ∧
    (if j ≤ m then ln = 0 else 1361 ≤ ln) ∧ (if j+1 ≤ m then lf = D.c (j+1)-D.c j else 1361 ≤ lf)) := fun j => by
    by_cases hj : j ≤ m+1
    · obtain ⟨rn,rf,ln,lf,out,b,hh⟩ := h j hj
      exact ⟨rn,rf,ln,lf,out,b,fun _ => hh⟩
    · exact ⟨0,0,0,0,[],fun _ _ => 0,fun hc => absurd hc hj⟩
  choose rn rf ln lf out b hh using h'
  set pt : ℕ → ℕ × ℕ := fun k => (out (J D k)).getD (D.K (J D k+1)-1-k) (0,0) with hpt
  refine ⟨pt,fun k => b (J D k) k,⟨?_,?_,?_,?_,?_⟩,fun j hj => ?_⟩
  · intro k h₁ h₂
    obtain ⟨a₁,a₂,a₃⟩ := J_spec h₁ h₂
    have o := (hh _ a₁).1
    have := o.first (D.K (J D k+1)-1-k) (by rw [o.len]; omega)
    rwa [show D.K (J D k+1)-1-(D.K (J D k+1)-1-k) = k by omega] at this
  · intro k h₁ h₂
    obtain ⟨a₁,a₂,a₃⟩ := J_spec h₁ h₂
    have o := (hh _ a₁).1
    have := o.second (D.K (J D k+1)-1-k) (by rw [o.len]; omega)
    rwa [show D.K (J D k+1)-1-(D.K (J D k+1)-1-k) = k by omega] at this
  · intro k v hv h₁ h₂
    obtain ⟨a₁,a₂,a₃⟩ := J_spec h₁ h₂
    exact (hh _ a₁).1.range k v hv a₂ a₃
  · intro k v hv h₁ h₂
    obtain ⟨a₁,a₂,a₃⟩ := J_spec h₁ h₂
    exact (hh _ a₁).1.close k v hv a₂ a₃
  · intro k v hv h₁ h₂
    obtain ⟨a₁,a₂,a₃⟩ := J_spec h₁ h₂
    exact (hh _ a₁).1.near k v hv a₂ a₃
  · obtain ⟨o,e,c₁,c₂,c₃,c₄⟩ := hh j hj
    have e₁ : out j = ((List.range (D.K (j+1)-D.K j)).map fun n => pt (D.K (j+1)-1-n)) := by
      refine List.ext_getElem (by simp [o.len]) fun i h₁ h₂ => ?_
      have hi := h₁; rw [o.len] at hi
      rw [List.getElem_map,List.getElem_range]
      simp only [hpt]
      rw [J_eq hp hj (by omega : D.K j ≤ D.K (j+1)-1-i) (by omega),show D.K (j+1)-1-(D.K (j+1)-1-i) = i by omega,List.getD_eq_getElem _ _ h₁]
    refine ⟨_,_,_,_,_,e,e₁,?_,c₁,c₂,c₃,c₄⟩
    rw [e₁]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    have hi : i < D.K (j+1)-D.K j := by simpa using h₂
    simp only [List.getElem_reverse,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
    congr 1; omega
theorem range_cons_map {α : Type} (f : ℕ → α) {n : ℕ} (hn : 0 < n) : (List.range n).map f = f 0::(List.range (n-1)).map fun k => f (k+1) := by
  obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]; rfl

theorem sub_shift {a b : ℕ} (h : a = b) (l : ℕ) : a-1-l = b-(l+1) := by omega
variable {pt : ℕ → ℕ × ℕ} {t : List ℕ}
/-- **the nine lists around a cell** -/
theorem lists_ok (hp : Pos D) (hl : 1361 ≤ t.length) {Ss : List (List (List ℕ))} (hS : Ss.length = m+2)
    (h : ∀ j ≤ m+1, ∃ (rn rf ln lf : ℕ) (out : List (ℕ × ℕ)), Ss.getD j [] = Pan.segR (Pan.rowsM (2^104::t)) rn rf ln lf out ∧
      out = ((List.range (D.K (j+1)-D.K j)).map fun n => pt (D.K (j+1)-1-n)) ∧ out.reverse = ((List.range (D.K (j+1)-D.K j)).map fun n => pt (D.K j+n)) ∧
      (if j = 0 then 1361 ≤ rn else rn = 0) ∧ (if j ≤ 1 then 1361 ≤ rf else rf+1 = D.c (j-1)-D.c (j-2)) ∧
      (if j ≤ m then ln = 0 else 1361 ≤ ln) ∧ (if j+1 ≤ m then lf = D.c (j+1)-D.c j else 1361 ≤ lf)) (i : ℕ) (hi : i ≤ m) :
    Lists (Ss.getD (i+1) []) (Ss.getD (i+2) []) (Ss.getD i []) (([]::Ss).getD i []) (Rl t pt (D.c i)) (Ll t pt (D.c i)) (p1 (pt (D.c i))) (p2 (pt (D.c i))) := by
  have hrs : Pan.rowsM (2^104::t) = (List.range 1361).map fun l => cut20 (t.getD l 0) := by
    rw [PanD.rowsM_eq,PanD.take_map hl,List.map_map]; rfl
  rw [hrs] at h
  have hc := hp.left
  have hci := hp.mono (Nat.zero_le i) hi
  -- right side
  have right : ∃ R0 : List (List ℕ), Ss.getD (i+1) [] = R0 ∧ Pan.nthD [] R0 0 = [p1 (pt (D.c i)),p2 (pt (D.c i))] ∧
      Pan.addZ (Pan.nthD [] R0 1) (Pan.nthD [] (Ss.getD (i+2) []) 3) = DL p1 (Rl t pt (D.c i)) ∧
      Pan.addZ (Pan.nthD [] R0 2) (Pan.nthD [] (Ss.getD (i+2) []) 4) = DL p2 (Rl t pt (D.c i)) := by
    obtain ⟨rn,rf,ln,lf,out,e,-,e₂,c₁,-,-,-⟩ := h (i+1) (by omega)
    have k₁ : D.K (i+1) = D.c i := K_succ i hi
    have st := hp.Kstep (j:=i+1) (by omega)
    rw [if_neg (by omega)] at c₁; subst c₁
    rw [range_cons_map _ (by omega)] at e₂
    rw [segR_eq _ _ _ _ _ e₂] at e
    refine ⟨_,e,by rw [add_zero,k₁]; rfl,?_⟩
    rcases Nat.lt_or_ge i m with him | him
    · obtain ⟨rn',rf',ln',lf',out',e',-,e₂',-,c₂,-,-⟩ := h (i+2) (by omega)
      have k₂ : D.K (i+2) = D.c (i+1) := K_succ (i+1) (by omega)
      have st' := hp.Kstep (j:=i+2) (by omega)
      have gp := hp.gaps i him
      rw [if_neg (by omega),show i+2-1 = i+1 by omega,show i+2-2 = i by omega] at c₂
      have e₃ := e₂'
      rw [range_cons_map _ (by omega)] at e₃
      rw [segR_eq _ _ _ _ _ e₃,←e₃,e₂'] at e'
      rw [e']
      have z := zip_two (r:=fun l => cut20 (t.getD l 0)) (F:=fun l => pt (D.c i+(l+1))) (a:=rf') (b:=D.K (i+2+1)-D.K (i+2)) (F':=fun n => pt (D.K (i+2)+n)) (by omega) (by omega)
        (fun n _ => congrArg pt (by omega : D.K (i+2)+n = D.c i+(rf'+n+1)))
      have z₁ : (List.range (D.K (i+1+1)-D.K (i+1)-1)).map (fun k => pt (D.K (i+1)+(k+1))) = (List.range rf').map fun l => pt (D.c i+(l+1)) := by
        rw [k₁,show D.K (i+1+1)-D.c i-1 = rf' by rw [show i+1+1 = i+2 from rfl]; omega]
      constructor
      · refine (PanD.addZ_DL _ _ _).trans ?_; refine congrArg (DL _) ?_; rw [z₁]; exact z
      · refine (PanD.addZ_DL _ _ _).trans ?_; refine congrArg (DL _) ?_; rw [z₁]; exact z
    · have him : i = m := by omega
      subst him
      have e₀ : Ss.getD (i+2) [] = [] := by rw [List.getD_eq_default]; omega
      rw [e₀]
      have z := zip_one (r:=fun l => cut20 (t.getD l 0)) (F:=fun l => pt (D.c i+(l+1))) (a:=D.K (i+1+1)-D.K (i+1)-1) (by rw [show i+1+1 = i+2 from rfl,K_last,k₁]; omega)
      constructor
      · refine (PanD.addZ_nil _).trans ?_; refine congrArg (DL _) ?_; rw [k₁] at z ⊢; exact z
      · refine (PanD.addZ_nil _).trans ?_; refine congrArg (DL _) ?_; rw [k₁] at z ⊢; exact z
  have left : Pan.addZ (Pan.nthD [] (Ss.getD i []) 5) (Pan.nthD [] (([]::Ss).getD i []) 7) = DL p1 (Ll t pt (D.c i)) ∧
      Pan.addZ (Pan.nthD [] (Ss.getD i []) 6) (Pan.nthD [] (([]::Ss).getD i []) 8) = DL p2 (Ll t pt (D.c i)) := by
    obtain ⟨rn,rf,ln,lf,out,e,e₁,e₂,-,-,c₃,-⟩ := h i (by omega)
    have k₁ : D.K (i+1) = D.c i := K_succ i hi
    have st := hp.Kstep (j:=i) (by omega)
    rw [if_pos hi] at c₃; subst c₃
    rw [range_cons_map _ (by omega)] at e₂
    rw [segR_eq _ _ _ _ _ e₂,e₁] at e
    rw [e]
    cases i with
    | zero =>
      have z := zip_one (r:=fun l => cut20 (t.getD l 0)) (F:=fun l => pt (D.c 0-(l+1))) (a:=D.K (0+1)-D.K 0) (by rw [k₁,K_zero]; omega)
      have w : (fun n => pt (D.K (0+1)-1-n)) = fun l => pt (D.c 0-(l+1)) := funext fun l => congrArg pt (sub_shift k₁ l)
      constructor
      · refine (PanD.addZ_nil _).trans ?_; refine congrArg (DL _) ?_; rw [w]; exact z
      · refine (PanD.addZ_nil _).trans ?_; refine congrArg (DL _) ?_; rw [w]; exact z
    | succ i =>
      rw [List.getD_cons_succ]
      obtain ⟨rn',rf',ln',lf',out',e',e₁',e₂',-,-,-,c₄⟩ := h i (by omega)
      have k₂ : D.K (i+1) = D.c i := K_succ i (by omega)
      have st' := hp.Kstep (j:=i) (by omega)
      have gp := hp.gaps i (by omega)
      rw [if_pos hi] at c₄
      rw [range_cons_map _ (by omega)] at e₂'
      rw [segR_eq _ _ _ _ _ e₂',e₁'] at e'
      rw [e']
      have z := zip_two (r:=fun l => cut20 (t.getD l 0)) (F:=fun l => pt (D.c (i+1)-(l+1))) (a:=lf') (b:=D.K (i+1)-D.K i) (F':=fun n => pt (D.K (i+1)-1-n)) (by omega) (by omega)
        (fun n _ => congrArg pt (by omega : D.K (i+1)-1-n = D.c (i+1)-(lf'+n+1)))
      have z₁ : (List.range (D.K (i+1+1)-D.K (i+1))).map (fun n => pt (D.K (i+1+1)-1-n)) = (List.range lf').map fun l => pt (D.c (i+1)-(l+1)) := by
        rw [k₁,k₂,show D.c (i+1)-D.c i = lf' by omega]
        refine List.map_congr_left fun n _ => ?_
        congr 1; omega
      constructor
      · refine (PanD.addZ_DL _ _ _).trans ?_; refine congrArg (DL _) ?_; rw [z₁]; exact z
      · refine (PanD.addZ_DL _ _ _).trans ?_; refine congrArg (DL _) ?_; rw [z₁]; exact z
  obtain ⟨R0,eR,h₀,h₁,h₂⟩ := right
  rw [eR]
  exact ⟨by rw [h₀]; rfl,by rw [h₀]; rfl,h₁,h₂,left.1,left.2⟩
end PanPlan
end

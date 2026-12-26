/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpSums

@[expose] public section

/-! What a successful `check` says about each cell. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
instance : Inhabited CR := ⟨⟨0,0,0,0,.nil⟩⟩
instance : Inhabited PR := ⟨⟨0,0,0,0⟩⟩
theorem hdL_eq (l : List (List ℕ)) : hdL l = l.getD 0 [] := by cases l <;> rfl
theorem tlL_get (l : List (List ℕ)) (i : ℕ) : (tlL l).getD i [] = l.getD (i+1) [] := by cases l <;> rfl
theorem allOk_get (T : List ℕ) (a0 b0 : ℕ) (l : List CR) (Sa : List ℕ) (S gs es : List (List ℕ)) (h : allOk T a0 b0 (ofL l) Sa S gs es = true) (i : ℕ) (hi : i < l.length) :
    cellOk T a0 b0 (if i = 0 then Sa else S.getD (i-1) []) (S.getD i []) (S.getD (i+1) []) (S.getD (i+2) []) (l.getD i default).kl (l.getD i default).kr (l.getD i default).p
      (gs.getD i []) (es.getD i []) = true := by
  induction l generalizing Sa S gs es i with
  | nil => simp at hi
  | cons c t ih =>
    have e : allOk T a0 b0 (ofL (c::t)) Sa S gs es = gd (cellOk T a0 b0 Sa (hdL S) (hdL (tlL S)) (hdL (tlL (tlL S))) c.kl c.kr c.p (hdL gs) (hdL es))
        (allOk T a0 b0 (ofL t) (hdL S) (tlL S) (tlL gs) (tlL es)) := rfl
    rw [e,gd_iff] at h
    cases i with
    | zero =>
      have := h.1
      simp only [hdL_eq,tlL_get] at this
      exact this
    | succ i =>
      have := ih _ _ _ _ h.2 i (by simpa using hi)
      simp only [hdL_eq,tlL_get] at this
      rw [if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel]
      cases i with
      | zero =>
        rw [if_pos rfl] at this
        exact this
      | succ i =>
        rw [if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel,show i+1+1+1 = i+3 by omega,show i+1+2+1 = i+4 by omega] at this
        rw [show i+1+1+1 = i+3 by omega,show i+1+1+2 = i+4 by omega,List.getD_cons_succ]
        exact this
noncomputable def stL (lo : ℕ) (l : List CR) (g : ℕ) : ℕ := if g = 0 then lo else (l.getD (g-1) default).kl
theorem sgs_get (T : List ℕ) (L : List CR) (l : List CR) (lo g : ℕ) : (sgs T L lo l).getD g [] =
    if g ≤ l.length then Dq T L (stL lo l g) (if g < l.length then (l.getD g default).kl-stL lo l g else 1600) else [] := by
  induction l generalizing lo g with
  | nil =>
    cases g with
    | zero => simp [sgs,stL]
    | succ g => rw [if_neg (by simp)];rfl
  | cons c t ih =>
    cases g with
    | zero => simp [sgs,stL]
    | succ g =>
      have e : (sgs T L lo (c::t)).getD (g+1) [] = (sgs T L c.kl t).getD g [] := rfl
      have e2 : stL lo (c::t) (g+1) = stL c.kl t g := by
        cases g <;> simp [stL]
      rw [e,ih,e2]
      simp only [List.length_cons,add_le_add_iff_right,add_lt_add_iff_right,List.getD_cons_succ]
/-! ### Rows of one cell -/
theorem S6_eta (F : S6 → Bool) (x : S6) : S6.rec (motive := fun _ => Bool) (fun a0 a1 a2 b0 b1 b2 => F (S6.mk a0 a1 a2 b0 b1 b2)) x = F x := by cases x; rfl
theorem cellOk_eq (T : List ℕ) (a0 b0 : ℕ) (Sa Sb Sc Sd : List ℕ) (kl kr : ℕ) (p : Pts) (gs es : List ℕ) : cellOk T a0 b0 Sa Sb Sc Sd kl kr p gs es =
    let j := kr-kl+1
    let SR := sums (revL Sc []) (revL Sd []) T 0 a0 b0
    let SL := sums Sb Sa (dropL T j) j (sumL (dropL T j)) (zC (dropL T j) j)
    gd (gRows kl kr SR SL gs p) (cRows kl kr SR SL es (dropP 48 p)) := by
  simp only [cellOk,seqN_eq]
  rfl
theorem gRows_get (kl kr : ℕ) (SR SL : S6) (gs : List ℕ) (p : Pts) (h : gRows kl kr SR SL gs p = true) (j : ℕ) (hj : j < gs.length) :
    j < p.toL.length ∧ (fun r : PR => side true SR r.u (r.u-lat kl) r.DL fun p n _ => side false SL r.u (lat kr-r.u) r.DR fun p' n' _ =>
      Nat.beq (Nat.shiftRight (gval r.u r.x p n p' n') (nat_lit 128)) (gs.getD j 0)) (p.toL.getD j default) = true := by
  induction gs generalizing p j with
  | nil => simp at hj
  | cons g gs ih =>
    cases p with
    | nil => exact absurd h (by simp [gRows])
    | cons x u a b t =>
      have e : gRows kl kr SR SL (g::gs) (.cons x u a b t) = gd (side true SR u (u-lat kl) a fun p n _ => side false SL u (lat kr-u) b fun p' n' _ =>
        Nat.beq (Nat.shiftRight (gval u x p n p' n') (nat_lit 128)) g) (gRows kl kr SR SL gs t) := rfl
      rw [e,gd_iff] at h
      cases j with
      | zero => exact ⟨Nat.succ_pos _,h.1⟩
      | succ j =>
        obtain ⟨h1,h2⟩ := ih t h.2 j (by simpa using hj)
        exact ⟨Nat.succ_lt_succ h1,h2⟩
theorem cRows_get (kl kr : ℕ) (SR SL : S6) (gs : List ℕ) (p : Pts) (h : cRows kl kr SR SL gs p = true) (j : ℕ) (hj : j < gs.length) :
    j < p.toL.length ∧ (fun r : PR => side true SR r.u (r.u-lat kl) r.DL fun _ _ c => side false SL r.u (lat kr-r.u) r.DR fun _ _ c' =>
      Nat.beq (Nat.shiftRight (cval r.u r.x c c') (nat_lit 128)) (gs.getD j 0)) (p.toL.getD j default) = true := by
  induction gs generalizing p j with
  | nil => simp at hj
  | cons g gs ih =>
    cases p with
    | nil => exact absurd h (by simp [cRows])
    | cons x u a b t =>
      have e : cRows kl kr SR SL (g::gs) (.cons x u a b t) = gd (side true SR u (u-lat kl) a fun _ _ c => side false SL u (lat kr-u) b fun _ _ c' =>
        Nat.beq (Nat.shiftRight (cval u x c c') (nat_lit 128)) g) (cRows kl kr SR SL gs t) := rfl
      rw [e,gd_iff] at h
      cases j with
      | zero => exact ⟨Nat.succ_pos _,h.1⟩
      | succ j =>
        obtain ⟨h1,h2⟩ := ih t h.2 j (by simpa using hj)
        exact ⟨Nat.succ_lt_succ h1,h2⟩
theorem dropP_eq (n : ℕ) (p : Pts) : (dropP n p).toL = p.toL.drop n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons x u a b t => exact ih t
/-! ### Structure of the whole check -/
section
variable (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ)
def klF (i : ℕ) : ℕ := ks.getD (2*i) 0
def krF (i : ℕ) : ℕ := ks.getD (2*i+1) 0
noncomputable def CF (i : ℕ) : CR := cr0 (cel Zs qs (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i))
noncomputable def CL : List CR := (List.range 13).map (CF Zs qs Cs cs ks)
theorem CL_get {i : ℕ} (hi : i < 13) : (CL Zs qs Cs cs ks).getD i default = CF Zs qs Cs cs ks i := by
  rw [CL,List.getD_eq_getElem _ _ (by simpa using hi)]
  simp
theorem CF_k (i : ℕ) : (CF Zs qs Cs cs ks i).kl = klF ks i ∧ (CF Zs qs Cs cs ks i).kr = krF ks i := by
  rw [CF,cel,moms_eq]
  split <;> exact ⟨rfl,rfl⟩
/-- order and widths of the cells -/
def KOk : Prop := 1600 ≤ klF ks 0 ∧ (∀ i < 13, klF ks i ≤ krF ks i ∧ krF ks i ≤ klF ks i+47) ∧ (∀ i < 12, klF ks i ≤ klF ks (i+1)) ∧ ∀ i < 11, klF ks i+1600 ≤ klF ks (i+2)
instance : Decidable (KOk ks) := by unfold KOk; infer_instance
/-- receiver of the evaluator from the list of cells -/
noncomputable def Lq (n : ℕ) : ℕ := quo (((CL Zs qs Cs cs ks).map fun c => cS table c n).sum)
noncomputable def lo0 : ℕ := klF ks 0-1600
noncomputable def st (g : ℕ) : ℕ := if g = 0 then lo0 ks else klF ks (g-1)
noncomputable def SG (g : ℕ) : List ℕ := if g ≤ 13 then ((List.range (if g < 13 then klF ks g-st ks g else 1600)).map fun p => sq2 (Lq Zs qs Cs cs ks (st ks g+p))).reverse else []
theorem Gd_range (hK : KOk ks) (F : ℕ → CR) (hF : ∀ i, (F i).kl = klF ks i ∧ (F i).kr = krF ks i) (n : ℕ) (hn : n ≤ 13) (l' lo : ℕ) (h1 : l' ≤ lo)
    (h2 : ∀ i, n+i = 13 → 0 < n → lo ≤ klF ks i ∧ l'+1600 ≤ klF ks i) (h3 : ∀ i, n+i = 13 → 0 < i → lo = klF ks (i-1)) (h4 : ∀ i, n+i = 13 → i = 0 → lo+1600 ≤ klF ks 0) : ∀ i, n+i = 13 → Gd l' lo ((List.range n).map fun q => F (i+q)) := by
  induction n generalizing l' lo with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    intro i hi
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,add_zero]
    have e : (fun q => F (i+q)) ∘ Nat.succ = fun q => F (i+1+q) := by
      funext q
      simp only [Function.comp_apply,Nat.succ_eq_add_one]
      congr 1
      omega
    rw [e]
    obtain ⟨k0,k1,k2,k3⟩ := hK
    obtain ⟨a1,a2⟩ := h2 i hi (Nat.succ_pos _)
    refine ⟨h1,by rw [(hF i).1];exact a1,by rw [(hF i).1,(hF i).2];exact (k1 i (by omega)).1,by rw [(hF i).1];omega,?_,?_⟩
    · intro d q t' ht
      have hn2 : 1 < n := by
        have := congrArg List.length ht
        simp at this
        omega
      have := congrArg (fun l => (l.getD 1 default).kl) ht
      try dsimp only at this
      rw [List.getD_eq_getElem _ _ (by simpa using hn2)] at this
      simp only [List.getElem_map,List.getElem_range,List.getD_cons_succ,List.getD_cons_zero] at this
      rw [←this,(hF _).1,(hF _).1]
      have := k3 i (by omega)
      rw [show i+1+1 = i+2 by ring]
      omega
    · rw [(hF i).1]
      refine ih (by omega) lo (klF ks i) a1 ?_ ?_ (fun j hj h0 => by omega) (i+1) (by omega)
      · intro j hj hn0
        obtain rfl : j = i+1 := by omega
        refine ⟨k2 i (by omega),?_⟩
        rcases Nat.eq_zero_or_pos i with rfl|hi0
        · have := k2 0 (by omega)
          have := h4 0 hi rfl
          rw [zero_add] at *
          omega
        · rw [h3 i hi hi0]
          have := k3 (i-1) (by omega)
          rw [show i-1+2 = i+1 by omega] at this
          exact this
      · intro j hj _
        obtain rfl : j = i+1 := by omega
        rfl
theorem check_cell {gs es : List (List ℕ)} (hCs : Cs.length = 13) (hK : KOk ks) (h : check table Zs qs Cs cs ks gs es = true) {i : ℕ} (hi : i < 13) :
    cellOk (tabS table 1600) (sumL (tabS table 1600)) (zC (tabS table 1600) 0) (if i = 0 then [] else SG Zs qs Cs cs ks (i-1)) (SG Zs qs Cs cs ks i) (SG Zs qs Cs cs ks (i+1))
      (SG Zs qs Cs cs ks (i+2)) (klF ks i) (krF ks i) (CF Zs qs Cs cs ks i).p (gs.getD i []) (es.getD i []) = true := by
  have e : check table Zs qs Cs cs ks gs es = allOk (tabS table 1600) (sumL (tabS table 1600)) (zC (tabS table 1600) 0) (cells Zs qs Cs cs ks) []
      (segs table (cells Zs qs Cs cs ks) .nil (hd ks-1600)) gs es := by simp only [check,seqN_eq];rfl
  have e1 : cells Zs qs Cs cs ks = ofL (CL Zs qs Cs cs ks) := by rw [cells_eq,hCs];rfl
  have e2 : hd ks-1600 = lo0 ks := by rw [hd_eq];rfl
  have hG : Gd (lo0 ks) (lo0 ks) (CL Zs qs Cs cs ks) := by
    have := Gd_range ks hK (CF Zs qs Cs cs ks) (CF_k Zs qs Cs cs ks) 13 le_rfl (lo0 ks) (lo0 ks) le_rfl (fun i hi _ => by
      obtain rfl : i = 0 := by omega
      have := hK.1
      unfold lo0
      omega) (fun i hi h0 => by omega) (fun i hi h0 => by
      have := hK.1
      unfold lo0
      omega) 0 rfl
    simpa only [zero_add] using! this
  have e3 : segs table (ofL (CL Zs qs Cs cs ks)) .nil (lo0 ks) = sgs table (CL Zs qs Cs cs ks) (lo0 ks) (CL Zs qs Cs cs ks) :=
    segs_eq table (CL Zs qs Cs cs ks) [] (CL Zs qs Cs cs ks) (lo0 ks) (lo0 ks) (List.Perm.refl _) hG fun _ h => absurd h (List.not_mem_nil)
  have hlen : (CL Zs qs Cs cs ks).length = 13 := by rw [CL,List.length_map,List.length_range]
  have hs (g : ℕ) : (sgs table (CL Zs qs Cs cs ks) (lo0 ks) (CL Zs qs Cs cs ks)).getD g [] = SG Zs qs Cs cs ks g := by
    rw [sgs_get,hlen,SG]
    split
    · next hg =>
      have a : stL (lo0 ks) (CL Zs qs Cs cs ks) g = st ks g := by
        rw [stL,st]
        split
        · rfl
        · next h0 => rw [CL_get _ _ _ _ _ (by omega),(CF_k _ _ _ _ _ _).1]
      have b : (if g < 13 then ((CL Zs qs Cs cs ks).getD g default).kl-st ks g else 1600) = if g < 13 then klF ks g-st ks g else 1600 := by
        split
        · next h0 => rw [CL_get _ _ _ _ _ h0,(CF_k _ _ _ _ _ _).1]
        · rfl
      rw [a,b]
      rfl
    · rfl
  rw [e,e1,e2,e3] at h
  have := allOk_get _ _ _ _ _ _ _ _ h i (by rw [hlen];exact hi)
  rw [hs,hs,hs,hs,CL_get _ _ _ _ _ hi,(CF_k _ _ _ _ _ _).1,(CF_k _ _ _ _ _ _).2] at this
  exact this
end
end Bp

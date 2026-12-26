/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpLoop

@[expose] public section

/-! What a successful check says, with finite sums. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
theorem gd_iff (a b : Bool) : gd a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [gd]
/-! ### Points -/
structure PR where
  x : ℕ
  u : ℕ
  DL : ℕ
  DR : ℕ
noncomputable def Pts.toL : Pts → List PR | .nil => [] | .cons x u a b t => ⟨x,u,a,b⟩::t.toL
noncomputable def ptR (C : List ℕ) (c0 c1 kl kr : ℕ) (Z : List ℕ) : PR :=
  ⟨coor c0 c1 Z,sig C Z,dvec 52 (sig C Z-lat kl) one 0,dvec 52 (lat kr-sig C Z) one 0⟩
theorem points_cons (C : List ℕ) (c0 c1 kl kr : ℕ) (Z : List ℕ) (Zs : List (List ℕ)) : points C c0 c1 kl kr (Z::Zs) =
    if lat kl ≤ sig C Z ∧ sig C Z ≤ lat kr then .cons (coor c0 c1 Z) (sig C Z) (dvec 52 (sig C Z-lat kl) one 0) (dvec 52 (lat kr-sig C Z) one 0)
      (points C c0 c1 kl kr Zs) else .nil := by
  have h : points C c0 c1 kl kr (Z::Zs) = seqN (sig C Z) fun u =>
    Bool.rec (motive := fun _ => Pts) Pts.nil (Bool.rec (motive := fun _ => Pts) Pts.nil
      (seqN (coor c0 c1 Z) fun x => seqN (dvec (nat_lit 52) (Nat.sub u (lat kl)) one (nat_lit 0)) fun DL =>
        seqN (dvec (nat_lit 52) (Nat.sub (lat kr) u) one (nat_lit 0)) fun DR => Pts.cons x u DL DR (points C c0 c1 kl kr Zs))
      (Nat.ble u (lat kr))) (Nat.ble (lat kl) u) := rfl
  rw [h]
  simp only [seqN_eq]
  have e (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,Nat.ble_eq]
  rw [e,e]
  by_cases h1 : lat kl ≤ sig C Z
  · by_cases h2 : sig C Z ≤ lat kr
    · rw [if_pos ⟨h1,h2⟩,decide_eq_true h1,decide_eq_true h2]
      rfl
    · rw [if_neg fun h => h2 h.2,decide_eq_true h1,decide_eq_false h2]
  · rw [if_neg fun h => h1 h.1,decide_eq_false h1]
theorem points_spec (C : List ℕ) (c0 c1 kl kr : ℕ) (Zs : List (List ℕ)) (h : Zs.length ≤ (points C c0 c1 kl kr Zs).toL.length) :
    (points C c0 c1 kl kr Zs).toL = Zs.map (ptR C c0 c1 kl kr) ∧ ∀ Z ∈ Zs, lat kl ≤ sig C Z ∧ sig C Z ≤ lat kr := by
  induction Zs with
  | nil => exact ⟨rfl,fun _ h => absurd h (List.not_mem_nil)⟩
  | cons Z Zs ih =>
    rw [points_cons] at h ⊢
    split at h
    · next hh =>
      rw [if_pos hh]
      obtain ⟨h1,h2⟩ := ih (by simpa [Pts.toL] using h)
      exact ⟨by rw [Pts.toL,h1];rfl,fun Y hY => by rcases List.mem_cons.mp hY with rfl|hY; exacts [hh,h2 Y hY]⟩
    · simp [Pts.toL] at h
/-! ### Moments of a cell -/
def zs (g : ℕ → PR → ℕ) : List ℕ → List PR → ℕ | q::qs,r::l => g q r+zs g qs l | _,_ => 0
noncomputable def beL (L : ℕ) (q : ℕ) (r : PR) : ℕ := mu (wei r.x L q) (bex r.DL)
noncomputable def beR (L : ℕ) (q : ℕ) (r : PR) : ℕ := mu (wei r.x L q) (bex r.DR)
noncomputable def momC (kl kr L : ℕ) (p0 : Pts) (qs : List ℕ) (l : List PR) (A B C D : ℕ) : Cel :=
  Cel.mk kl kr (pk2 (A+zs (fun q r => beL L q r*r.DL) qs l) (B+zs (fun q r => mu (beL L q r) r.u*r.DL) qs l))
    (pk2 (C+zs (fun q r => beR L q r*r.DR) qs l) (D+zs (fun q r => mu (beR L q r) r.u*r.DR) qs l)) p0
theorem moms_eq (kl kr L : ℕ) (p0 : Pts) (qs : List ℕ) (p : Pts) (A B C D : ℕ) :
    moms kl kr L p0 qs p A B C D = if qs.length ≤ p.toL.length then momC kl kr L p0 qs p.toL A B C D else Cel.mk kl kr 0 0 .nil := by
  induction qs generalizing p A B C D with
  | nil =>
    rw [List.length_nil,if_pos (Nat.zero_le _)]
    have h : moms kl kr L p0 [] p A B C D = seqN (pk2 A B) fun A => seqN (pk2 C D) fun C => Cel.mk kl kr A C p0 := rfl
    rw [h,seqN_eq,seqN_eq,momC]
    simp [zs]
  | cons q qs ih =>
    cases p with
    | nil => rfl
    | cons x u a b t =>
      have h : moms kl kr L p0 (q::qs) (.cons x u a b t) A B C D = seqN (wei x L q) fun w =>
        mom1 (mu w (bex a)) u a A B fun A B => mom1 (mu w (bex b)) u b C D fun C D => moms kl kr L p0 qs t A B C D := rfl
      rw [h]
      simp only [seqN_eq,mom1,ih]
      have e : (Pts.cons x u a b t).toL = ⟨x,u,a,b⟩::t.toL := rfl
      have e2 : ((q::qs).length ≤ (Pts.cons x u a b t).toL.length) = (qs.length ≤ t.toL.length) := by rw [e];simp
      simp only [e2]
      split
      · rw [e]
        simp only [momC,zs,addE,mulE,beL,beR,add_assoc]
      · rfl
noncomputable def cr0 : Cel → CR | .mk kl kr a c p => ⟨kl,kr,a,c,p⟩
noncomputable def cel (Zs : List (List ℕ)) (qs C : List ℕ) (c0 c1 kl kr : ℕ) : Cel :=
  moms kl kr (c1-c0) (points C c0 c1 kl kr Zs) qs (points C c0 c1 kl kr Zs) 0 0 0 0
theorem getD_tl (l : List ℕ) (n : ℕ) : (tl l).getD n 0 = l.getD (n+1) 0 := by cases l <;> rfl
theorem hd_eq (l : List ℕ) : hd l = l.getD 0 0 := by cases l <;> rfl
theorem cells_eq (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ) :
    cells Zs qs Cs cs ks = ofL ((List.range Cs.length).map fun i =>
      cr0 (cel Zs qs (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (ks.getD (2*i) 0) (ks.getD (2*i+1) 0))) := by
  induction Cs generalizing cs ks with
  | nil => rfl
  | cons C Cs ih =>
    have h : cells Zs qs (C::Cs) cs ks = Cel.rec (motive := fun _ => Cels) (fun kl kr a c p => Cels.cons kl kr a c p (cells Zs qs Cs (tl cs) (tl (tl ks))))
      (cel Zs qs C (hd cs) (hd (tl cs)) (hd ks) (hd (tl ks))) := rfl
    rw [h,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,ih]
    simp only [Function.comp_def,getD_tl,hd_eq,List.getD_cons_succ,List.getD_cons_zero,mul_zero,zero_add,Nat.succ_eq_add_one,mul_add,mul_one,add_assoc]
    norm_num
    cases cel Zs qs C (cs.getD 0 0) (cs.getD 1 0) (ks.getD 0 0) (ks.getD 1 0)
    rfl
/-! ### Segments -/
noncomputable def Dq (T : List ℕ) (L : List CR) (lo n : ℕ) : List ℕ := ((List.range n).map fun p => qL T L (lo+p)).reverse
noncomputable def sgs (T : List ℕ) (L : List CR) : ℕ → List CR → List (List ℕ)
  | lo,[] => [Dq T L lo 1600]
  | lo,c::t => Dq T L lo (c.kl-lo)::sgs T L c.kl t
/-- order and widths: `l'` the start of the segment before `lo` -/
def Gd : ℕ → ℕ → List CR → Prop
  | _,_,[] => True
  | l',lo,c::t => l' ≤ lo ∧ lo ≤ c.kl ∧ c.kl ≤ c.kr ∧ 1600 ≤ c.kl-l' ∧ (∀ d e t', t = d::e::t' → 1600 ≤ e.kl-c.kl) ∧ Gd lo c.kl t
theorem Gd.all {l' lo : ℕ} {t : List CR} (h : Gd l' lo t) : ∀ c ∈ t, lo ≤ c.kl ∧ c.kl ≤ c.kr := by
  induction t generalizing l' lo with
  | nil => exact fun _ h => absurd h (List.not_mem_nil)
  | cons c t ih =>
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact ⟨h2,h3⟩
    · exact ⟨h2.trans (ih h6 d hd).1,(ih h6 d hd).2⟩
theorem segs_eq (T : List ℕ) (L cl rest : List CR) (l' lo : ℕ) (hL : (cl++rest).Perm L) (h : Gd l' lo rest) (hl : ∀ c ∈ cl, c.kl ≤ lo) :
    segs T (ofL rest) (ofL cl) lo = sgs T L lo rest := by
  induction rest generalizing cl l' lo with
  | nil =>
    have e : segs T (ofL []) (ofL cl) lo = [seg T lo 1600 (ofL cl) (ofL [])] := rfl
    rw [e,seg_eq T lo 1600 cl [] L hL hl fun _ h => absurd h (List.not_mem_nil)]
    rfl
  | cons c t ih =>
    have e : segs T (ofL (c::t)) (ofL cl) lo = seg T lo (c.kl-lo) (ofL cl) (ofL (c::t))::segs T (ofL t) (ofL (c::cl)) c.kl := rfl
    have ha := h.all
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
    rw [e,seg_eq T lo (c.kl-lo) cl (c::t) L hL hl,ih (c::cl) lo c.kl ?_ h6 ?_]
    · rfl
    · exact (List.perm_middle.symm.trans hL)
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      exacts [le_rfl,(hl d hd).trans h2]
    · intro d hd
      refine ⟨?_,(ha d hd).2⟩
      rw [Nat.add_sub_cancel' h2]
      rcases List.mem_cons.mp hd with rfl|hd
      exacts [le_rfl,(h6.all d hd).1]
end Bp

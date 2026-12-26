/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpFin

@[expose] public section

/-! The rows certified by one successful `check`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
section
variable (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ)
noncomputable def xF (i j : ℕ) : ℕ := coor (cs.getD i 0) (cs.getD (i+1) 0) (Zs.getD j [])
noncomputable def uF (i j : ℕ) : ℕ := sig (Cs.getD i []) (Zs.getD j [])
noncomputable def LF (i : ℕ) : ℕ := cs.getD (i+1) 0-cs.getD i 0
noncomputable def qF (j : ℕ) : ℕ := qs.getD j 0
/-- data against the real quantities of a phase; rows beyond 47 are not nodes -/
structure Inp (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) : Prop where
  hc : CC c
  h48 : 48 ≤ Zs.length
  hqs : qs.length = 48
  hCs : Cs.length = 13
  hX : ∀ i < 13, ∀ j < 48, |X i j| ≤ 50
  hU : ∀ i < 13, ∀ j < Zs.length, |U i j| ≤ 45
  hl : ∀ i < 13, 0 ≤ l i ∧ l i ≤ 10
  hk : ∀ j < 48, 0 ≤ k j ∧ k j ≤ 1.01
  hw : ∀ i < 13, ∀ j < 48, 9e-26 ≤ wR c (X i j) (l i) (k j) ∧ wR c (X i j) (l i) (k j) ≤ 1
  near : ∀ i < 13, ∀ r < Zs.length, ∃ j < 48, |U i r-U i j| ≤ 0.038
  ix : ∀ i < 13, ∀ j < Zs.length, |(xF Zs cs i j:ℝ)-(X i j+64)*2^224| ≤ 2000
  iu : ∀ i < 13, ∀ j < Zs.length, |(uF Zs Cs i j:ℝ)-(U i j+64)*2^224| ≤ 20000
  iL : ∀ i < 13, |(LF cs i:ℝ)-l i*2^224| ≤ 3
  iq : ∀ j < 48, |(qF qs j:ℝ)-k j*2^224| ≤ 2
variable {Zs qs Cs cs ks}
variable {c : ℝ} {X U : ℕ → ℕ → ℝ} {l k : ℕ → ℝ}
noncomputable def ptsF (Zs : List (List ℕ)) (Cs : List (List ℕ)) (cs ks : List ℕ) (i : ℕ) : Pts :=
  points (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i) Zs
theorem CF_p (i : ℕ) : (CF Zs qs Cs cs ks i).p = if qs.length ≤ (ptsF Zs Cs cs ks i).toL.length then ptsF Zs Cs cs ks i else .nil := by
  rw [CF,cel,moms_eq]
  split
  · next h => exact (if_pos h).symm
  · next h => exact (if_neg h).symm
/-- the row conditions of a cell -/
theorem cell_facts (hI : Inp Zs qs Cs cs c X U l k) (hK : KOk ks) {gs es : List (List ℕ)} (h : check table Zs qs Cs cs ks gs es = true)
    (hgs : ∀ i < 13, (gs.getD i []).length = Zs.length) {i : ℕ} (hi : i < 13) :
    (CF Zs qs Cs cs ks i).p = ptsF Zs Cs cs ks i ∧ (ptsF Zs Cs cs ks i).toL = Zs.map (ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i)) ∧
    ∀ j < Zs.length, lat (klF ks i) ≤ uF Zs Cs i j ∧ uF Zs Cs i j ≤ lat (krF ks i) := by
  have h1 := check_cell Zs qs Cs cs ks hI.hCs hK h hi
  rw [cellOk_eq] at h1
  (try dsimp only at h1)
  rw [gd_iff] at h1
  have h48 := hI.h48
  have h2 := (gRows_get _ _ _ _ _ _ h1.1 (Zs.length-1) (by rw [hgs i hi];omega)).1
  rw [CF_p] at h2 ⊢
  split at h2
  · next hq =>
    rw [if_pos hq]
    obtain ⟨a1,a2⟩ := points_spec (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i) Zs (by unfold ptsF at h2;omega)
    refine ⟨rfl,a1,fun j hj => ?_⟩
    have := a2 (Zs.getD j []) (by rw [List.getD_eq_getElem _ _ hj];exact List.getElem_mem hj)
    exact this
  · simp [Pts.toL] at h2
theorem mkPF (hI : Inp Zs qs Cs cs c X U l k) (hK : KOk ks) (hlat : ∀ i < 13, ∀ j < Zs.length, lat (klF ks i) ≤ uF Zs Cs i j ∧ uF Zs Cs i j ≤ lat (krF ks i)) :
    PF c X U l k (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) := by
  have t {j : ℕ} (hj : j < 48) : j < Zs.length := hj.trans_le hI.h48
  exact ⟨hI.hc,hI.hX,fun i hi j hj => hI.hU i hi j (t hj),hI.hl,hI.hk,hI.hw,fun i hi j hj => hI.ix i hi j (t hj),fun i hi j hj => hI.iu i hi j (t hj),hI.iL,hI.iq,
    fun i hi j hj => hlat i hi j (t hj),hK.2.1⟩
theorem zs_sum (g : ℕ → PR → ℕ) (q : List ℕ) (p : List PR) (h : q.length ≤ p.length) : zs g q p = ∑ j ∈ range q.length, g (q.getD j 0) (p.getD j default) := by
  induction q generalizing p with
  | nil => cases p <;> rfl
  | cons a q ih =>
    cases p with
    | nil => simp at h
    | cons b p =>
      rw [List.length_cons,sum_range_succ',zs,ih p (by simpa using h),add_comm]
      rfl
theorem map_getD {α β : Type*} (f : α → β) (L : List α) (j : ℕ) (hj : j < L.length) (a : α) (b : β) : (L.map f).getD j b = f (L.getD j a) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getD_eq_getElem _ _ hj,List.getElem_map]
/-- the packed contribution of a cell -/
theorem cS_eq (hI : Inp Zs qs Cs cs c X U l k) (hP : PF c X U l k (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks)) {i : ℕ} (hi : i < 13)
    (hp : (ptsF Zs Cs cs ks i).toL = Zs.map (ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i))) (n : ℕ) :
    cS table (CF Zs qs Cs cs ks i) n = cD (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) i n*Xb^51+cN (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) i n*Xb^103 := by
  have hlen : (ptsF Zs Cs cs ks i).toL.length = Zs.length := by rw [hp,List.length_map]
  have hq : qs.length ≤ (ptsF Zs Cs cs ks i).toL.length := by rw [hlen,hI.hqs];exact hI.h48
  have e1 : CF Zs qs Cs cs ks i = cr0 (momC (klF ks i) (krF ks i) (LF cs i) (ptsF Zs Cs cs ks i) qs (ptsF Zs Cs cs ks i).toL 0 0 0 0) := by
    rw [CF,cel,moms_eq]
    exact congrArg cr0 (if_pos hq)
  have gt (j) (hj : j < 48) : (ptsF Zs Cs cs ks i).toL.getD j default = ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i) (Zs.getD j []) := by
    rw [hp]
    exact map_getD _ _ _ (hj.trans_le hI.h48) _ _
  have hz (g : ℕ → PR → ℕ) (f : ℕ → ℕ) (hf : ∀ j < 48, g (qF qs j) (ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i) (Zs.getD j [])) = f j) :
      0+zs g qs (ptsF Zs Cs cs ks i).toL = ∑ j ∈ range 48, f j := by
    rw [zero_add,zs_sum _ _ _ hq,hI.hqs]
    refine sum_congr rfl fun j hj => ?_
    rw [gt j (mem_range.mp hj)]
    exact hf j (mem_range.mp hj)
  have gp (j) (hj : j < 48) := hP.gap hi (hP.hlat i hi j hj).1 (hP.hlat i hi j hj).2
  have e2 : CF Zs qs Cs cs ks i = CR.mk (klF ks i) (krF ks i)
      (pk2 (∑ j ∈ range 48, bE (xF Zs cs) (LF cs) (qF qs) (dL (uF Zs Cs) (klF ks)) i j*dvec 52 (dL (uF Zs Cs) (klF ks) i j) one 0)
        (∑ j ∈ range 48, mu (bE (xF Zs cs) (LF cs) (qF qs) (dL (uF Zs Cs) (klF ks)) i j) (uF Zs Cs i j)*dvec 52 (dL (uF Zs Cs) (klF ks) i j) one 0))
      (pk2 (∑ j ∈ range 48, bE (xF Zs cs) (LF cs) (qF qs) (dR (uF Zs Cs) (krF ks)) i j*dvec 52 (dR (uF Zs Cs) (krF ks) i j) one 0)
        (∑ j ∈ range 48, mu (bE (xF Zs cs) (LF cs) (qF qs) (dR (uF Zs Cs) (krF ks)) i j) (uF Zs Cs i j)*dvec 52 (dR (uF Zs Cs) (krF ks) i j) one 0))
      (ptsF Zs Cs cs ks i) := by
    have z1 := hz (fun q r => beL (LF cs i) q r*r.DL) (fun j => bE (xF Zs cs) (LF cs) (qF qs) (dL (uF Zs Cs) (klF ks)) i j*dvec 52 (dL (uF Zs Cs) (klF ks) i j) one 0) fun j _ => rfl
    have z2 := hz (fun q r => mu (beL (LF cs i) q r) r.u*r.DL) (fun j => mu (bE (xF Zs cs) (LF cs) (qF qs) (dL (uF Zs Cs) (klF ks)) i j) (uF Zs Cs i j)*dvec 52 (dL (uF Zs Cs) (klF ks) i j) one 0) fun j _ => rfl
    have z3 := hz (fun q r => beR (LF cs i) q r*r.DR) (fun j => bE (xF Zs cs) (LF cs) (qF qs) (dR (uF Zs Cs) (krF ks)) i j*dvec 52 (dR (uF Zs Cs) (krF ks) i j) one 0) fun j _ => rfl
    have z4 := hz (fun q r => mu (beR (LF cs i) q r) r.u*r.DR) (fun j => mu (bE (xF Zs cs) (LF cs) (qF qs) (dR (uF Zs Cs) (krF ks)) i j) (uF Zs Cs i j)*dvec 52 (dR (uF Zs Cs) (krF ks) i j) one 0) fun j _ => rfl
    rw [e1,momC,cr0,z1,z2,z3,z4]
  rw [e2,cS,cD,cN]
  (try dsimp only)
  split
  · exact con_eq hI.hc (fun j hj => (bE_le hP hi hj (gp j hj).1).trans (by norm_num)) (fun j hj => bu_le hP hi hj (gp j hj).1) (fun j hj => small_d (gp j hj).1) _
  · exact con_eq hI.hc (fun j hj => (bE_le hP hi hj (gp j hj).2).trans (by norm_num)) (fun j hj => bu_le hP hi hj (gp j hj).2) (fun j hj => small_d (gp j hj).2) _
theorem list_sum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.sum_range_succ,sum_range_succ,ih]
theorem Lq_eq (hI : Inp Zs qs Cs cs c X U l k) (hP : PF c X U l k (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks))
    (hp : ∀ i < 13, (ptsF Zs Cs cs ks i).toL = Zs.map (ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i))) (n : ℕ) :
    Lq Zs qs Cs cs ks n = Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) n := by
  have e : ∑ i ∈ range 13, ((fun c => cS table c n) ∘ CF Zs qs Cs cs ks) i = ∑ i ∈ range 13, (cD (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) i n*Xb^51
      +cN (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) i n*Xb^103) := sum_congr rfl fun i hi => cS_eq hI hP (mem_range.mp hi) (hp i (mem_range.mp hi)) n
  rw [Lq,CL,List.map_map,list_sum,e,sum_add_distrib,←sum_mul,←sum_mul]
  refine quo_eq ?_
  have : ∑ i ∈ range 13, cD (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) i n ≤ 13*2^469 := by
    refine (sum_le_card_nsmul _ _ (2^469) fun i hi => ?_).trans (by rw [card_range,smul_eq_mul])
    have hi := mem_range.mp hi
    have gp (j) (hj : j < 48) := hP.gap hi (hP.hlat i hi j hj).1 (hP.hlat i hi j hj).2
    rw [cD]
    split
    · exact KD_le hI.hc (fun j hj => (bE_le hP hi hj (gp j hj).1).trans (by norm_num)) (fun j hj => small_d (gp j hj).1) _
    · exact KD_le hI.hc (fun j hj => (bE_le hP hi hj (gp j hj).2).trans (by norm_num)) (fun j hj => small_d (gp j hj).2) _
  refine lt_of_le_of_lt this ?_
  rw [Xb_eq]
  norm_num
/-! ### Receivers near a row point -/
theorem rec_near (hI : Inp Zs qs Cs cs c X U l k) (hP : PF c X U l k (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks)) {i r : ℕ} (hi : i < 13) (hr : r < Zs.length)
    (n : ℕ) (hn : |(n:ℝ)/135-64-U i r| ≤ 11.86) :
    Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) n ≤ 110*2^96 ∧
    G c ((n:ℝ)/135-64-U i r)*(|(Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) n:ℝ)/2^96-Hn c X U l k ((n:ℝ)/135-64)|+1e-60) ≤ 1.25e-29 := by
  obtain ⟨j,hj,hd⟩ := hI.near i hi r hr
  have hW : 9e-26*G c ((n:ℝ)/135-64-U i j) ≤ Dn c X U l k ((n:ℝ)/135-64) :=
    (mul_le_mul_of_nonneg_right (hI.hw i hi j hj).1 (G_pos hI.hc _).le).trans (Dn_ge hP _ hi hj)
  obtain ⟨h1,h2⟩ := near_mass hI.hc hW hd hn rfl
  have hs : (0:ℝ) < 2^224 := by positivity
  have h3 := Lr_err hP n (by
    have := mul_le_mul_of_nonneg_right h2 hs.le
    refine le_trans ?_ this
    norm_num)
  have hH := Hn_range hP ((n:ℝ)/135-64)
  set D := Dn c X U l k ((n:ℝ)/135-64)
  set g := G c ((n:ℝ)/135-64-U i r)
  set H := Hn c X U l k ((n:ℝ)/135-64)
  set Lk := Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) n
  have hD0 : 0 < D := (by norm_num : (0:ℝ) < 5e-57).trans_le h2
  have hg0 : 0 < g := G_pos hI.hc _
  have hg1 : g ≤ 0.4 := G_le hI.hc _
  have e1 : 19500000/(D*2^224) ≤ 7.24e-61/D := by
    rw [div_le_div_iff₀ (by positivity) hD0]
    have : (19500000:ℝ) ≤ 7.24e-61*2^224 := by norm_num
    nlinarith
  have e2 : 7.24e-61/D ≤ 1.5e-4 := by
    rw [div_le_iff₀ hD0]
    linarith
  have h4 : (1:ℝ)/2^96 ≤ 1.27e-29 := by norm_num
  constructor
  · have : (Lk:ℝ)/2^96 ≤ 110 := by
      have := (abs_le.mp h3).2
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    exact_mod_cast this
  · have h5 : g*(7.24e-61/D) ≤ 1.4e-35 := by
      rw [←mul_div_assoc,div_le_iff₀ hD0]
      nlinarith
    have h6 : g*(|(Lk:ℝ)/2^96-H|+1e-60) ≤ g*(1.27e-29+440*4e-32+1e-60)+440*(g*(7.24e-61/D)) := by
      have : |(Lk:ℝ)/2^96-H|+1e-60 ≤ (1.27e-29+440*4e-32+1e-60)+440*(7.24e-61/D) := by linarith
      refine (mul_le_mul_of_nonneg_left this hg0.le).trans (le_of_eq ?_)
      ring
    have h7 := mul_le_mul_of_nonneg_right hg1 (by norm_num : (0:ℝ) ≤ 1.27e-29+440*4e-32+1e-60)
    refine h6.trans ?_
    norm_num at h5 h7 ⊢
    linarith
end
end Bp

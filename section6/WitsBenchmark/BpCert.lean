/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpRows

@[expose] public section

/-! Final statement of one check. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
section
variable {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ}
variable {c : ℝ} {X U : ℕ → ℕ → ℝ} {l k : ℕ → ℝ}
/-- slope row and cost row with lattice step 1/135 -/
noncomputable def RG (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (i r : ℕ) : ℝ := (∑ n ∈ Ico 540 16741, Fn c X U l k true (U i r) n)/270+(U i r-X i r)/25
noncomputable def RJ (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (i r : ℕ) : ℝ := (∑ n ∈ Ico 540 16741, Fn c X U l k false (U i r) n)/135+(X i r-U i r)^2/25
theorem getD_dropG {α : Type*} (l : List α) (n k : ℕ) (a : α) : (l.drop n).getD k a = l.getD (n+k) a := by
  simp [List.getD_eq_getElem?_getD]
theorem mem_getD {α : Type*} (L : List α) (j : ℕ) (a : α) (h : j < L.length) : L.getD j a ∈ L := by
  rw [List.getD_eq_getElem _ _ h];exact List.getElem_mem h
theorem shift_g {v g : ℕ} {R e : ℝ} (hv : |(v:ℝ)/2^224-R| ≤ e) (h : Nat.shiftRight v (nat_lit 128) = g) : |(g:ℝ)/2^96-R| ≤ e+1.3e-29 := by
  have h1 := fdiv v (b:=2^128) (by positivity)
  have e1 : v/2^128 = g := by rw [←h];exact (Nat.shiftRight_eq_div_pow _ _).symm
  rw [e1,castQ] at h1
  have h2 : (v:ℝ)/2^128/2^96 = v/2^224 := by rw [div_div,←pow_add]
  have h3 : (0:ℝ) < 2^96 := by positivity
  have a1 : (v:ℝ)/2^224-1/2^96 ≤ (g:ℝ)/2^96 := by
    rw [←h2,←sub_div]
    exact div_le_div_of_nonneg_right h1.1 h3.le
  have a2 : (g:ℝ)/2^96 ≤ (v:ℝ)/2^224 := by
    rw [←h2]
    exact div_le_div_of_nonneg_right h1.2 h3.le
  have a3 : (1:ℝ)/2^96 ≤ 1.3e-29 := by norm_num
  have := abs_le.mp hv
  rw [abs_le]
  constructor <;> linarith [this.1,this.2]
/-- hypotheses of a check together with the check -/
structure Ok (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ) (gs es : List (List ℕ)) (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) : Prop where
  hI : Inp Zs qs Cs cs c X U l k
  hK : KOk ks
  hK2 : 2200 ≤ klF ks 0 ∧ klF ks 12 ≤ 15100
  h : check table Zs qs Cs cs ks gs es = true
  hgs : ∀ i < 13, (gs.getD i []).length = Zs.length
variable {gs es : List (List ℕ)}
theorem Ok.lat (O : Ok Zs qs Cs cs ks gs es c X U l k) : ∀ i < 13, ∀ j < Zs.length, lat (klF ks i) ≤ uF Zs Cs i j ∧ uF Zs Cs i j ≤ lat (krF ks i) :=
  fun _ hi => (cell_facts O.hI O.hK O.h O.hgs hi).2.2
theorem Ok.PF (O : Ok Zs qs Cs cs ks gs es c X U l k) : PF c X U l k (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) := mkPF O.hI O.hK O.lat
theorem Ok.Lq (O : Ok Zs qs Cs cs ks gs es c X U l k) (n : ℕ) : Lq Zs qs Cs cs ks n = Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks) n :=
  Lq_eq O.hI O.PF (fun _ hi => (cell_facts O.hI O.hK O.h O.hgs hi).2.1) n
/-- integer results of the two sides at one point -/
theorem Ok.sides (O : Ok Zs qs Cs cs ks gs es c X U l k) {i : ℕ} (hi : i < 13) :
    ∃ p n z p' n' z' : ℕ → ℕ, (∀ r < Zs.length, |((p r:ℝ)/2^224-n r/2^224)+((p' r:ℝ)/2^224-n' r/2^224)-∑ n ∈ Ico 540 16741, Fn c X U l k true (U i r) n| ≤ 1.96e-22 ∧
      |(z r:ℝ)/2^224+(z' r:ℝ)/2^224-∑ n ∈ Ico 540 16741, Fn c X U l k false (U i r) n| ≤ 4.8e-23) ∧
      (∀ r < Zs.length, Nat.shiftRight (gval (uF Zs Cs i r) (xF Zs cs i r) (p r) (n r) (p' r) (n' r)) (nat_lit 128) = (gs.getD i []).getD r 0) ∧
      ∀ j < (es.getD i []).length, 48+j < Zs.length ∧ Nat.shiftRight (cval (uF Zs Cs i (48+j)) (xF Zs cs i (48+j)) (z (48+j)) (z' (48+j))) (nat_lit 128) = (es.getD i []).getD j 0 := by
  have hc := O.hI.hc
  have hS : (0:ℝ) < 2^224 := by positivity
  obtain ⟨f1',f2,f3⟩ := cell_facts O.hI O.hK O.h O.hgs hi
  have h1 := check_cell Zs qs Cs cs ks O.hI.hCs O.hK O.h hi
  obtain ⟨c1,c2⟩ := O.hK.2.1 i hi
  have len0 : 48 ≤ Zs.length := O.hI.h48
  -- receivers in both windows
  have ring0 (n : ℕ) (hn : |(n:ℝ)/135-64-U i 0| ≤ 11.86) : Bp.Lq Zs qs Cs cs ks n ≤ 110*2^96 := by
    rw [O.Lq]
    exact (rec_near O.hI O.PF hi (by omega) n hn).1
  have gp (r) (hr : r < Zs.length) : ((uF Zs Cs i r-Bp.lat (klF ks i):ℕ):ℝ) ≤ 0.35*2^224 ∧ ((Bp.lat (krF ks i)-uF Zs Cs i r:ℕ):ℝ) ≤ 0.35*2^224 :=
    O.PF.gap hi (f3 r hr).1 (f3 r hr).2
  have g0 := gp 0 (by omega)
  have hLR : ∀ j < 1600, Bp.Lq Zs qs Cs cs ks (klF ks i+j) ≤ 110*2^96 := by
    intro j hj
    refine ring0 _ ?_
    have h1 := abs_le.mp (shift_R (Zs:=Zs) (Cs:=Cs) (U:=U) (i:=i) (r:=0) (O.hI.iu i hi 0 (by omega)) (j:=j) (f3 0 (by omega)).1)
    have h2 := (div_le_iff₀ hS).mpr g0.1
    have h3 : (0:ℝ) ≤ ((uF Zs Cs i 0-Bp.lat (klF ks i):ℕ):ℝ)/2^224 := div_nonneg (Nat.cast_nonneg _) hS.le
    have h4 : (j:ℝ) ≤ 1599 := by exact_mod_cast Nat.le_of_lt_succ hj
    have h5 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2]
  have hLL : ∀ j, krF ks i-klF ks i+1 ≤ j → j < 1600 → Bp.Lq Zs qs Cs cs ks (krF ks i-j) ≤ 110*2^96 := by
    intro j _ hj
    refine ring0 _ ?_
    have := O.hK2.1
    have kl0 : 1600 ≤ krF ks i := by
      have mono0 : ∀ m, m < 13 → klF ks 0 ≤ klF ks m := by
        intro m
        induction m with
        | zero => exact fun _ => le_rfl
        | succ m ih => exact fun h => (ih (by omega)).trans (O.hK.2.2.1 m (by omega))
      have := mono0 i hi
      omega
    have h1 := abs_le.mp (shift_L (Zs:=Zs) (Cs:=Cs) (U:=U) (i:=i) (r:=0) (O.hI.iu i hi 0 (by omega)) (j:=j) (f3 0 (by omega)).2 (by omega))
    have h2 := (div_le_iff₀ hS).mpr g0.2
    have h3 : (0:ℝ) ≤ ((Bp.lat (krF ks i)-uF Zs Cs i 0:ℕ):ℝ)/2^224 := div_nonneg (Nat.cast_nonneg _) hS.le
    have h4 : (j:ℝ) ≤ 1599 := by exact_mod_cast Nat.le_of_lt_succ hj
    have h5 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2]
  rw [cellOk_eq] at h1
  (try dsimp only at h1)
  rw [right_sums hc O.hK hi hLR,left_sums hc O.hK hi hLL,gd_iff,f1'] at h1
  have hU (r) (hr : r < Zs.length) : (uF Zs Cs i r:ℝ) ≤ 110*2^224 := by
    have a := (abs_le.mp (O.hI.iu i hi r hr)).2
    have b := (abs_le.mp (O.hI.hU i hi r hr)).2
    have d : (U i r+64)*2^224 ≤ 109*2^224 := mul_le_mul_of_nonneg_right (by linarith) hS.le
    have e : (20000:ℝ) ≤ 1*2^224 := by norm_num
    linarith
  have sR (r : ℕ) (hr : r < Zs.length) := side_val hc (J:=Ico 0 1600) (L:=fun j => Bp.Lq Zs qs Cs cs ks (klF ks i+j)) (fun j hj => (mem_Ico.mp hj).2) (gp r hr).1
    (fun j hj => hLR j (mem_Ico.mp hj).2) (hU r hr) true
  have sL (r : ℕ) (hr : r < Zs.length) := side_val hc (J:=Ico (krF ks i-klF ks i+1) 1600) (L:=fun j => Bp.Lq Zs qs Cs cs ks (krF ks i-j)) (fun j hj => (mem_Ico.mp hj).2) (gp r hr).2
    (fun j hj => hLL j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2) (hU r hr) false
  choose! p n z hk h2 h3 using sR
  choose! p' n' z' hk' h2' h3' using sL
  have pt (r) (hr : r < Zs.length) : (ptsF Zs Cs cs ks i).toL.getD r default = ptR (Cs.getD i []) (cs.getD i 0) (cs.getD (i+1) 0) (klF ks i) (krF ks i) (Zs.getD r []) := by
    rw [f2]
    exact map_getD _ _ _ hr _ _
  refine ⟨p,n,z,p',n',z',fun r hr => ?_,fun r hr => ?_,fun j hj => ?_⟩
  · have a1 := abs_le.mp (h2 r hr)
    have a2 := abs_le.mp (h2' r hr)
    have a3 := abs_le.mp (h3 r hr)
    have a4 := abs_le.mp (h3' r hr)
    have b1 := both_sides O.hI O.hK O.hK2 O.lat hi hr true
    have b2 := both_sides O.hI O.hK O.hK2 O.lat hi hr false
    (try dsimp only at b1 b2)
    rw [if_pos rfl] at b1
    rw [if_neg (by decide)] at b2
    simp only [←O.Lq,tv,if_true] at b1
    simp only [←O.Lq,tv,Bool.false_eq_true,if_false] at b2
    simp only [if_true] at a1
    simp only [Bool.false_eq_true,if_false] at a2
    have b1 := abs_le.mp b1
    have b2 := abs_le.mp b2
    constructor
    · rw [abs_le]
      constructor <;> linarith [a1.1,a1.2,a2.1,a2.2,b1.1,b1.2]
    · rw [abs_le]
      constructor <;> linarith [a3.1,a3.2,a4.1,a4.2,b2.1,b2.2]
  · obtain ⟨_,q⟩ := gRows_get _ _ _ _ _ _ h1.1 r (by rw [O.hgs i hi];exact hr)
    rw [pt r hr] at q
    have q2 := (hk r hr _).symm.trans q
    have q3 := (hk' r hr _).symm.trans q2
    exact Nat.eq_of_beq_eq_true q3
  · obtain ⟨q0,q⟩ := cRows_get _ _ _ _ _ _ h1.2 j hj
    rw [dropP_eq,List.length_drop,f2,List.length_map] at q0
    have hr : 48+j < Zs.length := by omega
    rw [dropP_eq,getD_dropG,pt _ hr] at q
    have q2 := (hk _ hr _).symm.trans q
    have q3 := (hk' _ hr _).symm.trans q2
    exact ⟨hr,Nat.eq_of_beq_eq_true q3⟩
/-- slope rows -/
theorem Ok.slope (O : Ok Zs qs Cs cs ks gs es c X U l k) {i r : ℕ} (hi : i < 13) (hr : r < Zs.length) (hg : 1 ≤ (gs.getD i []).getD r 0) :
    |((gs.getD i []).getD r 0:ℝ)/2^96-1-RG c X U l k i r| ≤ 8e-25 := by
  obtain ⟨p,n,z,p',n',z',h1,h2,-⟩ := O.sides hi
  have e := h2 r hr
  have hS : (0:ℝ) < 2^224 := by positivity
  set g := (gs.getD i []).getD r 0
  have a := abs_le.mp (h1 r hr).1
  have ix := abs_le.mp (O.hI.ix i hi r hr)
  have iu := abs_le.mp (O.hI.iu i hi r hr)
  have pos : gval (uF Zs Cs i r) (xF Zs cs i r) (p r) (n r) (p' r) (n' r) ≠ 0 := by
    intro h0
    rw [h0,shr,Nat.zero_div] at e
    omega
  have v : gval (uF Zs Cs i r) (xF Zs cs i r) (p r) (n r) (p' r) (n' r) = (one+((p r+p' r)/270+uF Zs Cs i r/25))-((n r+n' r)/270+xF Zs cs i r/25) := rfl
  have w : ((gval (uF Zs Cs i r) (xF Zs cs i r) (p r) (n r) (p' r) (n' r):ℕ):ℝ) = (2^224+((((p r+p' r)/270:ℕ):ℝ)+((uF Zs Cs i r/25:ℕ):ℝ)))-((((n r+n' r)/270:ℕ):ℝ)+((xF Zs cs i r/25:ℕ):ℝ)) := by
    rw [v] at pos ⊢
    rw [Nat.cast_sub (by omega),Nat.cast_add,one_real]
    simp only [Nat.cast_add]
  have d1 := fdiv (p r+p' r) (b:=270) (by norm_num)
  have d2 := fdiv (n r+n' r) (b:=270) (by norm_num)
  have d3 := fdiv (uF Zs Cs i r) (b:=25) (by norm_num)
  have d4 := fdiv (xF Zs cs i r) (b:=25) (by norm_num)
  have key : |((gval (uF Zs Cs i r) (xF Zs cs i r) (p r) (n r) (p' r) (n' r):ℕ):ℝ)/2^224-(1+RG c X U l k i r)| ≤ 7.3e-25 := by
    rw [w,RG]
    set S := ∑ n ∈ Ico 540 16741, Fn c X U l k true (U i r) n
    have a' : -(1.96e-22*2^224) ≤ ((p r:ℝ)-n r+(p' r-n' r))-S*2^224 ∧ ((p r:ℝ)-n r+(p' r-n' r))-S*2^224 ≤ 1.96e-22*2^224 := by
      have e : ((p r:ℝ)-n r+(p' r-n' r))-S*2^224 = (((p r:ℝ)/2^224-n r/2^224)+((p' r:ℝ)/2^224-n' r/2^224)-S)*2^224 := by field_simp;(try ring)
      rw [e,←neg_mul]
      exact ⟨mul_le_mul_of_nonneg_right a.1 hS.le,mul_le_mul_of_nonneg_right a.2 hS.le⟩
    push_cast at d1 d2 d3 d4
    have tiny : (3000:ℝ) ≤ 1e-40*2^224 := by norm_num
    generalize (2:ℝ)^224 = T at *
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hS,div_le_iff₀ hS]
    constructor <;> linarith [a'.1,a'.2,d1.1,d1.2,d2.1,d2.2,d3.1,d3.2,d4.1,d4.2,ix.1,ix.2,iu.1,iu.2]
  have := shift_g key e
  rw [sub_sub]
  exact this.trans (by norm_num)
/-- cost rows -/
theorem Ok.cost (O : Ok Zs qs Cs cs ks gs es c X U l k) {i j : ℕ} (hi : i < 13) (hj : j < (es.getD i []).length) (hX : |X i (48+j)| ≤ 50) :
    |((es.getD i []).getD j 0:ℝ)/2^96-RJ c X U l k i (48+j)| ≤ 4e-25 := by
  obtain ⟨p,n,z,p',n',z',h1,-,h2⟩ := O.sides hi
  obtain ⟨hr,e⟩ := h2 j hj
  set r := 48+j
  have hS : (0:ℝ) < 2^224 := by positivity
  have a := abs_le.mp (h1 r hr).2
  have hU := O.hI.hU i hi r hr
  have ad := abs_diff (O.hI.ix i hi r hr) (O.hI.iu i hi r hr)
  set D := xF Zs cs i r-uF Zs Cs i r+(uF Zs Cs i r-xF Zs cs i r)
  have eD : |(X i r+64)*2^224-(U i r+64)*2^224| = |X i r-U i r| * 2^224 := by
    rw [←sub_mul,abs_mul,abs_of_pos hS]
    congr 2
    ring
  rw [eD] at ad
  have hd : |X i r-U i r| ≤ 95 := (abs_sub _ _).trans (by linarith)
  have hD : (D:ℝ) ≤ 96*2^224 := by
    have := (abs_le.mp ad).2
    have b := mul_le_mul_of_nonneg_right hd hS.le
    have : (22000:ℝ) ≤ 1*2^224 := by norm_num
    linarith
  have m := abs_le.mp (mu_err ad ad ((abs_abs _).le.trans hd) hD)
  rw [show |X i r-U i r| * |X i r-U i r| = (X i r-U i r)^2 by rw [abs_mul_abs_self];ring] at m
  have v : cval (uF Zs Cs i r) (xF Zs cs i r) (z r) (z' r) = (z r+z' r)/135+mu D D/25 := rfl
  have d1 := fdiv (z r+z' r) (b:=135) (by norm_num)
  have d2 := fdiv (mu D D) (b:=25) (by norm_num)
  have key : |((cval (uF Zs Cs i r) (xF Zs cs i r) (z r) (z' r):ℕ):ℝ)/2^224-RJ c X U l k i r| ≤ 3.6e-25 := by
    rw [v,RJ,Nat.cast_add]
    set S := ∑ n ∈ Ico 540 16741, Fn c X U l k false (U i r) n
    have a' : -(4.8e-23*2^224) ≤ ((z r:ℝ)+z' r)-S*2^224 ∧ ((z r:ℝ)+z' r)-S*2^224 ≤ 4.8e-23*2^224 := by
      have e : ((z r:ℝ)+z' r)-S*2^224 = ((z r:ℝ)/2^224+(z' r:ℝ)/2^224-S)*2^224 := by field_simp;(try ring)
      rw [e,←neg_mul]
      exact ⟨mul_le_mul_of_nonneg_right a.1 hS.le,mul_le_mul_of_nonneg_right a.2 hS.le⟩
    push_cast at d1 d2
    have tiny : (5000000:ℝ) ≤ 1e-40*2^224 := by norm_num
    generalize (X i r-U i r)^2 = Q at *
    generalize (2:ℝ)^224 = T at *
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hS,div_le_iff₀ hS]
    constructor <;> linarith [a'.1,a'.2,d1.1,d1.2,d2.1,d2.2,m.1,m.2]
  exact (shift_g key e).trans (by norm_num)
end
end Bp

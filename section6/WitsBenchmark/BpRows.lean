/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpMain

@[expose] public section

/-! Final statement of one check: slope and cost rows against lattice sums with the true receiver. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
section
variable {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ}
variable {c : ℝ} {X U : ℕ → ℕ → ℝ} {l k : ℕ → ℝ}
theorem mapd (f : ℕ → ℕ) (n p : ℕ) (hp : p < n) : ((List.range n).map f).getD p 0 = f p := by rw [getD_map,if_pos hp]
noncomputable def wd (ks : List ℕ) (g : ℕ) : ℕ := if g < 13 then klF ks g-st ks g else 1600
theorem revL_SG {g : ℕ} (hg : g ≤ 13) : revL (SG Zs qs Cs cs ks g) [] = (List.range (wd ks g)).map fun p => sq2 (Lq Zs qs Cs cs ks (st ks g+p)) := by
  rw [revL_eq,List.append_nil,SG,if_pos hg,List.reverse_reverse];rfl
theorem SG_up {g : ℕ} (hg : g ≤ 13) : SG Zs qs Cs cs ks g = (List.range (wd ks g)).map fun p => sq2 (Lq Zs qs Cs cs ks (st ks g+(wd ks g-1-p))) := by
  rw [SG,if_pos hg,rev_range];rfl
set_option maxRecDepth 20000 in
/-- the right row sums -/
theorem right_sums (hc : CC c) (hK : KOk ks) {i : ℕ} (hi : i < 13) (hL : ∀ j < 1600, Lq Zs qs Cs cs ks (klF ks i+j) ≤ 110*2^96) :
    sums (revL (SG Zs qs Cs cs ks (i+1)) []) (revL (SG Zs qs Cs cs ks (i+2)) []) (tabS table 1600) 0 (sumL (tabS table 1600)) (zC (tabS table 1600) 0) =
      SX (Ico 0 1600) fun j => Lq Zs qs Cs cs ks (klF ks i+j) := by
  obtain ⟨k0,k1,k2,k3⟩ := hK
  have s1 : st ks (i+1) = klF ks i := rfl
  have s2 : st ks (i+2) = klF ks (i+1) := rfl
  have l1 : (revL (SG Zs qs Cs cs ks (i+1)) []).length = wd ks (i+1) := by rw [revL_SG (by omega),List.length_map,List.length_range]
  refine sums_eq hc (fun j hj => ?_) tabS_len (fun j hj => ?_) (fun j hj => ?_) ?_ fun j hj => hL j (mem_Ico.mp hj).2
  · rw [tabS_get hc,if_pos (by omega),zero_add]
  · rw [l1] at hj
    rw [revL_SG (by omega),mapd _ _ _ hj,s1,zero_add]
  · rw [l1]
    by_cases h13 : i+2 ≤ 13
    · rw [revL_SG h13] at hj ⊢
      rw [List.length_map,List.length_range] at hj
      have := k2 i (by omega)
      rw [mapd _ _ _ hj,s2,wd,if_pos (by omega),s1,zero_add,show klF ks (i+1)+j = klF ks i+(klF ks (i+1)-klF ks i+j) by omega]
    · rw [SG,if_neg h13] at hj
      exact absurd hj (by simp [revL])
  · rw [l1]
    by_cases h13 : i+2 ≤ 13
    · rw [revL_SG h13,List.length_map,List.length_range]
      unfold wd
      rw [if_pos (by omega),s1,s2]
      split
      · have a := k2 i (by omega)
        have b := k2 (i+1) (by omega)
        have := k3 i (by omega)
        rw [show i+1+1 = i+2 by ring] at b
        omega
      · omega
    · unfold wd
      rw [if_neg (by omega)]
      omega
set_option maxRecDepth 20000 in
/-- the left row sums -/
theorem left_sums (hc : CC c) (hK : KOk ks) {i : ℕ} (hi : i < 13) (hL : ∀ j, krF ks i-klF ks i+1 ≤ j → j < 1600 → Lq Zs qs Cs cs ks (krF ks i-j) ≤ 110*2^96) :
    sums (SG Zs qs Cs cs ks i) (if i = 0 then [] else SG Zs qs Cs cs ks (i-1)) (dropL (tabS table 1600) (krF ks i-klF ks i+1)) (krF ks i-klF ks i+1)
      (sumL (dropL (tabS table 1600) (krF ks i-klF ks i+1))) (zC (dropL (tabS table 1600) (krF ks i-klF ks i+1)) (krF ks i-klF ks i+1)) =
      SX (Ico (krF ks i-klF ks i+1) 1600) fun j => Lq Zs qs Cs cs ks (krF ks i-j) := by
  obtain ⟨k0,k1,k2,k3⟩ := hK
  obtain ⟨c1,c2⟩ := k1 i hi
  have wi : wd ks i = klF ks i-st ks i := by rw [wd,if_pos hi]
  have l1 : (SG Zs qs Cs cs ks i).length = wd ks i := by rw [SG_up (by omega),List.length_map,List.length_range]
  have si : st ks i ≤ klF ks i := by
    rw [st]
    split
    · next h => rw [h];exact Nat.sub_le _ _
    · next h => have := k2 (i-1) (by omega);rwa [Nat.sub_add_cancel (by omega)] at this
  refine sums_eq hc (fun j hj => ?_) (by rw [dropL_eq,List.length_drop,tabS_len]) (fun j hj => ?_) (fun j hj => ?_) ?_ fun j hj => hL j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  · rw [dropL_eq,getD_drop,tabS_get hc,if_pos (by omega)]
  · rw [l1] at hj
    rw [SG_up (by omega),mapd _ _ _ hj]
    congr 2
    omega
  · split at hj
    · exact absurd hj (by simp)
    · next h0 =>
      rw [if_neg h0,l1]
      rw [SG_up (by omega),List.length_map,List.length_range] at hj
      rw [SG_up (by omega),mapd _ _ _ hj]
      have e : wd ks (i-1) = klF ks (i-1)-st ks (i-1) := by rw [wd,if_pos (by omega)]
      have e2 : st ks i = klF ks (i-1) := by rw [st,if_neg h0]
      congr 2
      omega
  · rw [l1]
    split
    · next h0 =>
      subst h0
      have : st ks 0 = klF ks 0-1600 := rfl
      simp only [List.length_nil]
      omega
    · next h0 =>
      rw [SG_up (by omega),List.length_map,List.length_range]
      have e : wd ks (i-1) = klF ks (i-1)-st ks (i-1) := by rw [wd,if_pos (by omega)]
      have e2 : st ks i = klF ks (i-1) := by rw [st,if_neg h0]
      have e4 : st ks (i-1) ≤ klF ks (i-1) := by
        rw [st]
        split
        · next h => rw [h];exact Nat.sub_le _ _
        · next h => have := k2 (i-1-1) (by omega);rwa [Nat.sub_add_cancel (by omega)] at this
      have e3 : st ks (i-1)+1600 ≤ klF ks i := by
        rcases Nat.eq_zero_or_pos (i-1) with h | h   -- `split` with 1600 in the goal runs into the recursion limit in 4.36
        · have h1 : i = 1 := by omega
          have h2 : klF ks 0 ≤ klF ks 1 := k2 0 (by norm_num)
          have h4 : st ks (1-1) = klF ks 0-1600 := rfl
          subst h1
          rw [h4]
          omega
        · rw [st,if_neg h.ne']
          have := k3 (i-1-1) (by omega)
          rwa [show i-1-1+2 = i by omega] at this
      omega
/-- positions of the lattice points -/
theorem shift_R {i r : ℕ} (hu : |(uF Zs Cs i r:ℝ)-(U i r+64)*2^224| ≤ 20000) {kl j : ℕ} (h : lat kl ≤ uF Zs Cs i r) :
    |(j:ℝ)/135-((uF Zs Cs i r-lat kl:ℕ):ℝ)/2^224-(((kl+j:ℕ):ℝ)/135-64-U i r)| ≤ 1e-60 := by
  have hS : (0:ℝ) < 2^224 := by positivity
  have a1 := lat_err kl
  have a2 := abs_le.mp hu
  have e : (j:ℝ)/135-((uF Zs Cs i r:ℝ)-lat kl)/2^224-(((kl:ℝ)+j)/135-64-U i r) = (((U i r+64)*2^224-uF Zs Cs i r)+(lat kl-(kl:ℝ)/135*2^224))/2^224 := by
    field_simp
    (try ring)
  rw [Nat.cast_sub h,Nat.cast_add,e,abs_div,abs_of_pos hS,div_le_iff₀ hS,abs_le]
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]
theorem shift_L {i r : ℕ} (hu : |(uF Zs Cs i r:ℝ)-(U i r+64)*2^224| ≤ 20000) {kr j : ℕ} (h : uF Zs Cs i r ≤ lat kr) (hj : j ≤ kr) :
    |-((j:ℝ)/135-((lat kr-uF Zs Cs i r:ℕ):ℝ)/2^224)-(((kr-j:ℕ):ℝ)/135-64-U i r)| ≤ 1e-60 := by
  have hS : (0:ℝ) < 2^224 := by positivity
  have a1 := lat_err kr
  have a2 := abs_le.mp hu
  have e : -((j:ℝ)/135-((lat kr:ℝ)-uF Zs Cs i r)/2^224)-(((kr:ℝ)-j)/135-64-U i r) = (((U i r+64)*2^224-uF Zs Cs i r)+(lat kr-(kr:ℝ)/135*2^224))/2^224 := by
    field_simp
    (try ring)
  rw [Nat.cast_sub h,Nat.cast_sub hj,e,abs_div,abs_of_pos hS,div_le_iff₀ hS,abs_le]
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]
/-- term of the slope sum (doubled) or of the cost sum -/
noncomputable def tv (q : Bool) (w v : ℝ) : ℝ := if q then f1 w v else w^2
/-- true term at the lattice point `n` -/
noncomputable def Fn (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (q : Bool) (u : ℝ) (n : ℕ) : ℝ :=
  G c ((n:ℝ)/135-64-u)*tv q (u+64-Hn c X U l k ((n:ℝ)/135-64)) ((n:ℝ)/135-64-u)
set_option maxHeartbeats 1000000 in
/-- the sums of the evaluator over both sides against the full sum -/
theorem both_sides (hI : Inp Zs qs Cs cs c X U l k) (hK : KOk ks) (hK2 : 2200 ≤ klF ks 0 ∧ klF ks 12 ≤ 15100)
    (hlat : ∀ i < 13, ∀ j < Zs.length, lat (klF ks i) ≤ uF Zs Cs i j ∧ uF Zs Cs i j ≤ lat (krF ks i)) {i r : ℕ} (hi : i < 13) (hr : r < Zs.length) (q : Bool) :
    let Lk := Lr (xF Zs cs) (uF Zs Cs) (LF cs) (qF qs) (klF ks) (krF ks)
    let ν := (uF Zs Cs i r:ℝ)/2^224
    let dl := ((uF Zs Cs i r-lat (klF ks i):ℕ):ℝ)/2^224
    let dr := ((lat (krF ks i)-uF Zs Cs i r:ℕ):ℝ)/2^224
    |∑ j ∈ Ico 0 1600, G c ((j:ℕ)/135-dl)*tv q (ν-(Lk (klF ks i+j):ℝ)/2^96) (1*((j:ℕ)/135-dl))+
      ∑ j ∈ Ico (krF ks i-klF ks i+1) 1600, G c ((j:ℕ)/135-dr)*tv q (ν-(Lk (krF ks i-j):ℝ)/2^96) (-1*((j:ℕ)/135-dr))-
      ∑ n ∈ Ico 540 16741, Fn c X U l k q (U i r) n| ≤ if q then 1.41e-22 else 4.3e-23 := by
  intro Lk ν dl dr
  have hS : (0:ℝ) < 2^224 := by positivity
  have hP := mkPF hI hK hlat
  have hu := hI.iu i hi r hr
  obtain ⟨b1,b2⟩ := hlat i hi r hr
  obtain ⟨g1,g2⟩ := hP.gap hi b1 b2
  have dl1 : dl ≤ 0.35 := (div_le_iff₀ hS).mpr g1
  have dr1 : dr ≤ 0.35 := (div_le_iff₀ hS).mpr g2
  have dl0 : 0 ≤ dl := div_nonneg (Nat.cast_nonneg _) hS.le
  have dr0 : 0 ≤ dr := div_nonneg (Nat.cast_nonneg _) hS.le
  obtain ⟨k0,k1,k2,k3⟩ := hK
  obtain ⟨c1,c2⟩ := k1 i hi
  have mono : ∀ m, i+m < 13 → klF ks i ≤ klF ks (i+m) := by
    intro m
    induction m with
    | zero => exact fun _ => le_rfl
    | succ m ih => exact fun h => (ih (by omega)).trans (k2 (i+m) (by omega))
  have mono0 : ∀ m, m < 13 → klF ks 0 ≤ klF ks m := by
    intro m
    induction m with
    | zero => exact fun _ => le_rfl
    | succ m ih => exact fun h => (ih (by omega)).trans (k2 m (by omega))
  have hl0 : 2200 ≤ klF ks i := hK2.1.trans (mono0 i hi)
  have hl1 : klF ks i ≤ 15100 := by
    have := mono (12-i) (by omega)
    rw [show i+(12-i) = 12 by omega] at this
    exact this.trans hK2.2
  set kl := klF ks i
  set kr := krF ks i
  -- the terms of the evaluator by lattice point
  set E : ℕ → ℝ := fun n => if kl ≤ n then G c (((n-kl:ℕ):ℝ)/135-dl)*tv q (ν-(Lk n:ℝ)/2^96) (1*(((n-kl:ℕ):ℝ)/135-dl))
    else G c (((kr-n:ℕ):ℝ)/135-dr)*tv q (ν-(Lk n:ℝ)/2^96) (-1*(((kr-n:ℕ):ℝ)/135-dr)) with hE
  have s1 : ∑ j ∈ Ico 0 1600, G c ((j:ℕ)/135-dl)*tv q (ν-(Lk (kl+j):ℝ)/2^96) (1*((j:ℕ)/135-dl)) = ∑ n ∈ Ico kl (kl+1600), E n := by
    rw [sum_Ico_eq_sum_range E,Nat.add_sub_cancel_left,←range_eq_Ico]
    refine sum_congr rfl fun j _ => ?_
    rw [hE]
    (try dsimp only)
    rw [if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  have s2 : ∑ j ∈ Ico (kr-kl+1) 1600, G c ((j:ℕ)/135-dr)*tv q (ν-(Lk (kr-j):ℝ)/2^96) (-1*((j:ℕ)/135-dr)) = ∑ n ∈ Ico (kr-1599) kl, E n := by
    have h := sum_Ico_reflect E (kr-kl+1) (m:=1600) (n:=kr) (by omega)
    rw [show kr+1-1600 = kr-1599 by omega,show kr+1-(kr-kl+1) = kl by omega] at h
    rw [←h]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    rw [hE]
    (try dsimp only)
    rw [if_neg (by omega),Nat.sub_sub_self (by omega)]
  rw [s1,s2,add_comm,sum_Ico_consecutive _ (by omega) (by omega)]
  have hν : |ν-(U i r+64)| ≤ 1e-60 := by
    have e : ν-(U i r+64) = ((uF Zs Cs i r:ℝ)-(U i r+64)*2^224)/2^224 := by rw [sub_div,mul_div_cancel_right₀ _ hS.ne']
    rw [e,abs_div,abs_of_pos hS,div_le_iff₀ hS]
    exact hu.trans (by norm_num)
  have hUr := abs_le.mp (hI.hU i hi r hr)
  have hνr := abs_le.mp hν
  have wr {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 109) : |U i r+64-h| ≤ 110 := by rw [abs_le];constructor <;> linarith
  -- one term
  have term {n : ℕ} {v : ℝ} (hv : |v-((n:ℝ)/135-64-U i r)| ≤ 1e-60) (hv1 : |(n:ℝ)/135-64-U i r| ≤ 11.86) :
      |G c v*tv q (ν-(Lk n:ℝ)/2^96) v-Fn c X U l k q (U i r) n| ≤ if q then 3.32e-26 else 2.76e-27 := by
    obtain ⟨r1,r2⟩ := rec_near hI hP hi hr n hv1
    have hH := Hn_range hP ((n:ℝ)/135-64)
    have h0 : (0:ℝ) ≤ (Lk n:ℝ)/2^96 := div_nonneg (Nat.cast_nonneg _) (by positivity)
    have h1 : (Lk n:ℝ)/2^96 ≤ 110 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast r1)
    have hw : |ν-(Lk n:ℝ)/2^96| ≤ 110 := by rw [abs_le];constructor <;> linarith
    have ha : |ν-(Lk n:ℝ)/2^96-(U i r+64-Hn c X U l k ((n:ℝ)/135-64))| ≤ |(Lk n:ℝ)/2^96-Hn c X U l k ((n:ℝ)/135-64)|+1e-60 := by
      rw [show ν-(Lk n:ℝ)/2^96-(U i r+64-Hn c X U l k ((n:ℝ)/135-64)) = (ν-(U i r+64))-((Lk n:ℝ)/2^96-Hn c X U l k ((n:ℝ)/135-64)) by ring]
      refine (abs_sub _ _).trans ?_
      linarith
    obtain ⟨t1,t2⟩ := f1_change hI.hc hv le_rfl hw (wr hH.1 hH.2) (hv1.trans (by norm_num)) ha r2
    rw [Fn]
    cases q with
    | true => exact t1.trans (by norm_num)
    | false => exact t2.trans (by norm_num)
  have yR (j : ℕ) := shift_R (Zs:=Zs) (Cs:=Cs) (U:=U) (i:=i) (r:=r) hu (kl:=kl) (j:=j) b1
  have yL (j : ℕ) (hj : j ≤ kr) := shift_L (Zs:=Zs) (Cs:=Cs) (U:=U) (i:=i) (r:=r) hu (kr:=kr) (j:=j) b2 hj
  have hin : ∀ n ∈ Ico (kr-1599) (kl+1600), |E n-Fn c X U l k q (U i r) n| ≤ if q then 3.32e-26 else 2.76e-27 := by
    intro n hn
    obtain ⟨n1,n2⟩ := mem_Ico.mp hn
    rw [hE]
    (try dsimp only)
    split
    · next h =>
      have h1 := yR (n-kl)
      rw [Nat.add_sub_cancel' h] at h1
      have h2 : ((n-kl:ℕ):ℝ) ≤ 1599 := by exact_mod_cast (by omega : n-kl ≤ 1599)
      have h3 : (0:ℝ) ≤ ((n-kl:ℕ):ℝ) := Nat.cast_nonneg _
      rw [one_mul]
      refine term h1 ?_
      have := abs_le.mp h1
      change _ ≤ ((n-kl:ℕ):ℝ)/135-dl-_ ∧ ((n-kl:ℕ):ℝ)/135-dl-_ ≤ _ at this
      rw [abs_le]
      constructor <;> linarith [this.1,this.2]
    · next h =>
      have h1 := yL (kr-n) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self (by omega)] at h1
      have h2 : ((kr-n:ℕ):ℝ) ≤ 1599 := by exact_mod_cast (by omega : kr-n ≤ 1599)
      have h3 : (0:ℝ) ≤ ((kr-n:ℕ):ℝ) := Nat.cast_nonneg _
      rw [neg_one_mul,←G_even]
      refine term h1 ?_
      have := abs_le.mp h1
      change _ ≤ -(((kr-n:ℕ):ℝ)/135-dr)-_ ∧ -(((kr-n:ℕ):ℝ)/135-dr)-_ ≤ _ at this
      rw [abs_le]
      constructor <;> linarith [this.1,this.2]
  have far (n m : ℕ) (h : 11.5+(m:ℝ)/135 ≤ |(n:ℝ)/135-64-U i r|) : |Fn c X U l k q (U i r) n| ≤ 1.3e-24*0.923^m := by
    have hH := Hn_range hP ((n:ℝ)/135-64)
    obtain ⟨t1,t2⟩ := far_term hI.hc (wr hH.1 hH.2) m h
    rw [Fn]
    cases q with
    | true => exact t1
    | false => exact t2
  have hw := window (F:=Fn c X U l k q (U i r)) (E:=E) (a:=kr-1599) (b:=kl+1600) (A:=540) (B:=16741) (e:=if q then 3.32e-26 else 2.76e-27)
    (by omega) (by omega) (by omega) (by split <;> norm_num) (by omega) hin
    (fun m _ => by
      refine far _ m ?_
      have h1 := abs_le.mp (yR (1600+m))
      change _ ≤ ((1600+m:ℕ):ℝ)/135-dl-_ ∧ ((1600+m:ℕ):ℝ)/135-dl-_ ≤ _ at h1
      rw [←add_assoc,Nat.cast_add 1600 m] at h1
      refine le_trans ?_ (le_abs_self _)
      push_cast at h1 ⊢
      linarith [h1.2])
    (fun m hm => by
      refine far _ m ?_
      have h1 := abs_le.mp (yL (1600+m) (by omega))
      change _ ≤ -(((1600+m:ℕ):ℝ)/135-dr)-_ ∧ -(((1600+m:ℕ):ℝ)/135-dr)-_ ≤ _ at h1
      rw [show kr-(1600+m) = kr-1599-1-m by omega,Nat.cast_add 1600 m] at h1
      refine le_trans ?_ (neg_le_abs _)
      rw [Nat.cast_ofNat] at h1
      linarith [h1.1])
  refine hw.trans ?_
  split <;> norm_num
end
end Bp

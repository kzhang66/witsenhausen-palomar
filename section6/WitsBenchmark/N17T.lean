/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.N17E

@[expose] public section

/-! Fast E.17: credits of the two middle cells and the bounds of the offset from the tie. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Wits.Gaussian.V14.Outer (interval_mass_pos)
open Col (seqN seqN_eq BT colV claim)
open Risk (RT)
open Red (risks)
open Src (gm gp er qHi qLo mHi mLo wA wB wG inside dLoG dHiG distLo distHi Jz Wz jt gdown gupp dLo_ok dHi_ok cut_left cut_right var_right)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {x : Env} {c₁ c₂ : ℕ} {g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ}

/-! ### One grid cell -/
theorem gmN_eq (G : ℕ) : ((gmN G:ℕ):ℤ) = max 0 (gm G) := by
  unfold gmN gm
  change ((G-(G/8388608+1):ℕ):ℤ) = _
  omega
theorem gpN_eq (G : ℕ) : ((gpN G:ℕ):ℤ) = gp G := by
  unfold gpN gp
  change ((G+G/8388608+1:ℕ):ℤ) = _
  omega
theorem ce₁_eq (a : ℕ) {d : ℕ} (hd : 0 < d) : ((ce₁ a d:ℕ):ℤ) = cup a d := by
  unfold ce₁
  change (((a+(d-1))/d:ℕ):ℤ) = -(-(a:ℤ)/d)
  have h : ((a+(d-1)))/d = (a+d-1)/d := by congr 1;omega
  rw [h]
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  rw [Int.natCast_div,Nat.cast_sub (by omega)]
  push_cast
  symm
  rw [neg_eq_iff_eq_neg]
  refine Int.ediv_eq_iff_of_pos hd' |>.mpr ?_
  have h₁ := Int.ediv_mul_le ((a:ℤ)+d-1) hd'.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self ((a:ℤ)+d-1) hd'
  constructor <;> nlinarith
/-- `K*(S-B)/G` upwards as the difference used in the test. -/
theorem quo_hi (S B G : ℕ) (h : 0 < gm G) : ((ce₁ (52428800000*(S-B)) (gmN G):ℕ):ℤ)-((52428800000*(B-S)/gpN G:ℕ):ℤ) = qHi (52428800000*((S:ℤ)-B)) G := by
  have hg : ((gmN G:ℕ):ℤ) = gm G := by rw [gmN_eq];exact max_eq_right h.le
  have hg' : 0 < gmN G := by omega
  have hp : ((gpN G:ℕ):ℤ) = gp G := gpN_eq G
  rw [ce₁_eq _ hg',Int.natCast_div,hg,hp]
  unfold qHi
  rcases le_or_gt B S with hh|hh
  · rw [if_pos (by omega),Nat.sub_eq_zero_of_le hh]
    push_cast [Nat.cast_sub hh]
    simp
  rw [if_neg (by omega),Nat.sub_eq_zero_of_le hh.le]
  push_cast [Nat.cast_sub hh.le]
  unfold cup
  rw [show -(52428800000*((S:ℤ)-B)) = 52428800000*((B:ℤ)-S) by ring]
  simp
theorem quo_lo (S A G : ℕ) (h : 0 < gm G) : ((52428800000*(A-S)/gpN G:ℕ):ℤ)-((ce₁ (52428800000*(S-A)) (gmN G):ℕ):ℤ) = qLo (52428800000*((A:ℤ)-S)) G := by
  have hg : ((gmN G:ℕ):ℤ) = gm G := by rw [gmN_eq];exact max_eq_right h.le
  have hg' : 0 < gmN G := by omega
  have hp : ((gpN G:ℕ):ℤ) = gp G := gpN_eq G
  rw [ce₁_eq _ hg',Int.natCast_div,hg,hp]
  unfold qLo
  rcases le_or_gt S A with hh|hh
  · rw [if_pos (by omega),Nat.sub_eq_zero_of_le hh]
    push_cast [Nat.cast_sub hh]
    simp [cup]
  rw [if_neg (by omega),Nat.sub_eq_zero_of_le hh.le]
  push_cast [Nat.cast_sub hh.le]
  unfold cup
  rw [show -(52428800000*((S:ℤ)-A)) = 52428800000*((A:ℤ)-S) by ring]
  simp
theorem er_nat (A B : ℕ) : (((A+B)/134217728+1:ℕ):ℤ) = er ((A:ℤ)+B) := by unfold er;push_cast;rfl
theorem dl_ok (X Y A B G V : ℕ) (h : V = 0 → 0 < gm G → False) : dl₁ X Y A B G V = 0 := by
  unfold dl₁ dl₂
  have : 1-(V+(1-gmN G)) = 0 := by
    by_contra hh
    have h₁ : V = 0 := by omega
    have h₂ := gmN_eq G
    exact h h₁ (by omega)
  change _*(1-(V+(1-gmN G))) = 0
  rw [this,Nat.mul_zero]
theorem dl_eq (X Y A B G : ℕ) (h : 0 < gm G) : ((dl₁ X Y A B G 0:ℕ):ℤ) = max 0 ((X:ℤ)-Y-mHi A B G) := by
  have h₂ := gmN_eq G
  have k := quo_hi (A+((A+B)/134217728+1)) B G h
  have e : mHi A B G = qHi (52428800000*(((A+((A+B)/134217728+1):ℕ):ℤ)-B)) G := by
    unfold mHi
    rw [Nat.cast_add A,er_nat]
    congr 2;ring
  rw [e,←k]
  unfold dl₁ dl₂
  change (((X+52428800000*(B-(A+((A+B)/134217728+1)))/gpN G-(Y+ce₁ (52428800000*((A+((A+B)/134217728+1))-B)) (gmN G)))*(1-(0+(1-gmN G))):ℕ):ℤ) = _
  rw [show 1-(0+(1-gmN G)) = 1 by omega,Nat.mul_one]
  omega
theorem dh_bad (X Y A B G V : ℕ) (h : V = 0 → 0 < gm G → False) : 1125899906842624 ≤ dh₁ X Y A B G V := by
  have h₂ := gmN_eq G
  have : 1 ≤ V+(1-gmN G) := by
    by_contra hh
    have h₁ : V = 0 := by omega
    exact h h₁ (by omega)
  unfold dh₁ dh₂
  change _ ≤ _+1125899906842624*(V+(1-gmN G))
  omega
theorem dh_ge (X Y A B G V : ℕ) (h : 0 < gm G) : (X:ℤ)-Y-mLo A B G ≤ ((dh₁ X Y A B G V:ℕ):ℤ) := by
  have k := quo_lo (B+((A+B)/134217728+1)) A G h
  have e : mLo A B G = qLo (52428800000*((A:ℤ)-((B+((A+B)/134217728+1):ℕ):ℤ))) G := by
    unfold mLo
    rw [Nat.cast_add B,er_nat]
    congr 2;ring
  rw [e,←k]
  unfold dh₁ dh₂
  change _ ≤ ((X+ce₁ (52428800000*(B+((A+B)/134217728+1)-A)) (gmN G)-(Y+52428800000*(A-(B+((A+B)/134217728+1)))/gpN G)+1125899906842624*(V+(1-gmN G)):ℕ):ℤ)
  omega
theorem near_lo {i : ℤ} {j X Y A B G V : ℕ} (hA : wA i j = A) (hB : wB i = B) (hG : 0 < G → wG i j = G) (hV : V = 0 → 0 < j ∧ -18561 ≤ i-j)
    (hi : i ≤ 18561) (hX : (X:ℤ)-Y = i*5242880) : ((dl₁ X Y A B G V:ℕ):ℤ) ≤ dLoG i j := by
  have nn : 0 ≤ dLoG i j := by unfold dLoG distLo;split_ifs <;> [exact le_max_left _ _;exact le_rfl]
  by_cases h : V = 0 ∧ 0 < gm G
  · obtain ⟨h₁,h₂⟩ := h
    have h₃ : 0 < G := by
      rcases Nat.eq_zero_or_pos G with hh|hh
      · subst hh;exact absurd h₂ (by decide)
      exact hh
    obtain ⟨h₄,h₅⟩ := hV h₁
    subst h₁
    rw [dl_eq _ _ _ _ _ h₂,hX]
    unfold dLoG distLo
    rw [hG h₃,if_pos (by unfold inside;rw [decide_eq_true_eq];exact ⟨by exact_mod_cast h₄,h₅,hi,h₂⟩),hA,hB]
  rw [dl_ok _ _ _ _ _ _ (fun a b => h ⟨a,b⟩)]
  exact nn
theorem near_hi {N : ℕ} (hN : N = 1125899906842624) {i : ℤ} {j X Y A B G V : ℕ} {z : ℤ} (hA : wA i j = A) (hB : wB i = B) (hG : 0 < G → wG i j = G) (hV : V = 0 → 0 < j ∧ -18561 ≤ i-j)
    (hi : i ≤ 18561) (hX : (X:ℤ)-Y = i*5242880) : dHiG i j z ≤ ((dh₁ X Y A B G V:ℕ):ℤ) ∨ N ≤ dh₁ X Y A B G V := by
  by_cases h : V = 0 ∧ 0 < gm G
  · obtain ⟨h₁,h₂⟩ := h
    have h₃ : 0 < G := by
      rcases Nat.eq_zero_or_pos G with hh|hh
      · subst hh;exact absurd h₂ (by decide)
      exact hh
    obtain ⟨h₄,h₅⟩ := hV h₁
    left
    refine le_trans (le_of_eq ?_) (dh_ge _ _ _ _ _ _ h₂)
    unfold dHiG distHi
    rw [hG h₃,if_pos (by unfold inside;rw [decide_eq_true_eq];exact ⟨by exact_mod_cast h₄,h₅,hi,h₂⟩),hA,hB,hX]
  exact .inr (hN.trans_le (dh_bad _ _ _ _ _ _ (fun a b => h ⟨a,b⟩)))

/-! ### Symmetry of the table -/
theorem jt_zero : jt 0 = 0 := by decide +kernel
theorem Jz_nat (n : ℕ) : Jz jt (n:ℤ) = jt n := by unfold Jz;rw [if_pos (by omega)];rfl
theorem Jz_neg (n : ℕ) : Jz jt (-(n:ℤ)) = -(jt n:ℤ) := by
  unfold Jz
  rcases Nat.eq_zero_or_pos n with h|h
  · subst h
    change (if (0:ℤ) ≤ 0 then ((jt 0:ℕ):ℤ) else _) = _
    rw [if_pos le_rfl,jt_zero];rfl
  rw [if_neg (by omega),Int.natAbs_neg];rfl
theorem Wz_nat (n : ℕ) : Wz Src.wt (n:ℤ) = Src.wt n := rfl
theorem Wz_neg (n : ℕ) : Wz Src.wt (-(n:ℤ)) = Src.wt n := by unfold Wz;rw [Int.natAbs_neg];rfl

theorem FB.i₁s (f : FB C x c₁ c₂) (h : c₁ ≤ c₂) : c₁/5242880 ≤ 18561 := by have := f.c₂s;omega
theorem FB.i₂s (f : FB C x c₁ c₂) : (c₂+5242879)/5242880 ≤ 18561 := by have := f.c₂s;omega

theorem bif_ble {α : Type} (j i : ℕ) (a b : α) : (Bool.rec (motive := fun _ => α) a b (Nat.ble j i)) = if j ≤ i then b else a := by
  cases h : Nat.ble j i
  · rw [if_neg (fun hh => by rw [Red.ble_iff.mpr hh] at h;exact Bool.noConfusion h)]
  rw [if_pos (Red.ble_iff.mp h)]
theorem west_wA {i j : ℕ} : wA (i:ℤ) j = if j ≤ i then (Src.wt (i-j):ℤ) else Src.wt (j-i) := by
  unfold wA
  split_ifs with h
  · rw [←Nat.cast_sub h,Wz_nat]
  rw [show (i:ℤ)-j = -((j-i:ℕ):ℤ) by omega,Wz_neg]
theorem west_wG {i j : ℕ} : wG (i:ℤ) j = if j ≤ i then (jt i:ℤ)-jt (i-j) else (jt i:ℤ)+jt (j-i) := by
  unfold wG
  rw [Jz_nat]
  split_ifs with h
  · rw [←Nat.cast_sub h,Jz_nat]
  rw [show (i:ℤ)-j = -((j-i:ℕ):ℤ) by omega,Jz_neg];ring
theorem east_wA {i j : ℕ} : wA (-(i:ℤ)) j = Src.wt (i+j) := by
  unfold wA
  rw [show -(i:ℤ)-j = -((i+j:ℕ):ℤ) by push_cast;ring,Wz_neg]
theorem east_wG {i j : ℕ} : wG (-(i:ℤ)) j = (jt (i+j):ℤ)-jt i := by
  unfold wG
  rw [show -(i:ℤ)-j = -((i+j:ℕ):ℤ) by push_cast;ring,Jz_neg,Jz_neg];ring

theorem crA₁_le (f : FB C x c₁ c₂) (h : c₁ ≤ c₂) (j : ℕ) :
    ((crA₁ C j (j-C.i₁) (entW (C.i₁-j)) (entW (j-C.i₁)):ℕ):ℤ) ≤ dLoG ((c₁/5242880:ℕ):ℤ) j := by
  unfold crA₁
  rw [bif_ble,f.i₁,f.w₁,f.J₁,wO_eq,wO_eq,jO_eq,jO_eq]
  have hi := f.i₁s h
  generalize c₁/5242880 = i at *
  split_ifs with hj
  · refine near_lo (by rw [west_wA,if_pos hj]) rfl (fun hG => ?_) (fun hV => ?_) (by exact_mod_cast hi) (by change ((5242880*i:ℕ):ℤ)-((0:ℕ):ℤ) = _;push_cast;ring)
    · rw [west_wG,if_pos hj]
      change 0 < jt i-jt (i-j) at hG
      change _ = ((jt i-jt (i-j):ℕ):ℤ)
      omega
    change 1-j = 0 at hV
    omega
  refine near_lo (by rw [west_wA,if_neg hj]) rfl (fun _ => ?_) (fun hV => ?_) (by exact_mod_cast hi) (by change ((5242880*i:ℕ):ℤ)-((0:ℕ):ℤ) = _;push_cast;ring)
  · rw [west_wG,if_neg hj];exact (Nat.cast_add _ _).symm
  change j-i-18561 = 0 at hV
  omega
theorem crC₁_eq (f : FB C x c₁ c₂) {i : ℕ} (hi : i = (c₂+5242879)/5242880) (j : ℕ) : crC₁ C j (j-C.i₂) (entW (C.i₂-j)) (entW (j-C.i₂)) =
    if j ≤ i then dh₁ (5242880*i) 0 (Src.wt (i-j)) (Src.wt i) (jt i-jt (i-j)) (1-j) else dh₁ (5242880*i) 0 (Src.wt (j-i)) (Src.wt i) (jt i+jt (j-i)) (j-i-18561) := by
  unfold crC₁
  rw [bif_ble,f.i₂,f.w₂,f.J₂,wO_eq,wO_eq,jO_eq,jO_eq,hi]
  exact rfl
theorem crC₁_aux {N : ℕ} (hN : N = 1125899906842624) {i j : ℕ} (hi : i ≤ 18561) (z : ℤ) {v : ℕ}
    (hv : v = if j ≤ i then dh₁ (5242880*i) 0 (Src.wt (i-j)) (Src.wt i) (jt i-jt (i-j)) (1-j) else dh₁ (5242880*i) 0 (Src.wt (j-i)) (Src.wt i) (jt i+jt (j-i)) (j-i-18561)) :
    dHiG (i:ℤ) j z ≤ (v:ℤ) ∨ N ≤ v := by
  have hX : ((5242880*i:ℕ):ℤ)-((0:ℕ):ℤ) = i*5242880 := by push_cast;ring
  have hi' : (i:ℤ) ≤ 18561 := by exact_mod_cast hi
  split_ifs at hv with hj
  · rw [hv]
    refine near_hi hN (by rw [west_wA,if_pos hj]) rfl (fun hG => ?_) (fun hV => ?_) hi' hX
    · rw [west_wG,if_pos hj]
      omega
    omega
  rw [hv]
  refine near_hi hN (by rw [west_wA,if_neg hj]) rfl (fun _ => ?_) (fun hV => ?_) hi' hX
  · rw [west_wG,if_neg hj];exact (Nat.cast_add _ _).symm
  omega
theorem crC₁_ge {N : ℕ} (hN : N = 1125899906842624) (f : FB C x c₁ c₂) (j : ℕ) (z : ℤ) :
    dHiG (((c₂+5242879)/5242880:ℕ):ℤ) j z ≤ ((crC₁ C j (j-C.i₂) (entW (C.i₂-j)) (entW (j-C.i₂)):ℕ):ℤ) ∨
      N ≤ crC₁ C j (j-C.i₂) (entW (C.i₂-j)) (entW (j-C.i₂)) := crC₁_aux hN f.i₂s z (crC₁_eq f rfl j)
theorem crD₁_le (f : FB C x c₁ c₂) (j : ℕ) :
    ((crD₁ C j (C.i₂+j) (entW (C.i₂+j)):ℕ):ℤ) ≤ dLoG (-(((c₂+5242879)/5242880:ℕ):ℤ)) j := by
  unfold crD₁
  rw [f.i₂,f.w₂,f.J₂,wO_eq,jO_eq]
  generalize (c₂+5242879)/5242880 = i at *
  refine near_lo east_wA (by unfold wB;rw [Wz_neg]) (fun hG => ?_) (fun hV => ?_) (by omega) (by change ((0:ℕ):ℤ)-((5242880*i:ℕ):ℤ) = _;push_cast;ring)
  · rw [east_wG]
    change 0 < jt (i+j)-jt i at hG
    change _ = ((jt (i+j)-jt i:ℕ):ℤ)
    omega
  change i+j-18561+(1-j) = 0 at hV
  omega
theorem crB₁_ge {N : ℕ} (hN : N = 1125899906842624) (f : FB C x c₁ c₂) (j : ℕ) (z : ℤ) :
    dHiG (-((c₁/5242880:ℕ):ℤ)) j z ≤ ((crB₁ C j (C.i₁+j) (entW (C.i₁+j)):ℕ):ℤ) ∨ N ≤ crB₁ C j (C.i₁+j) (entW (C.i₁+j)) := by
  unfold crB₁
  rw [f.i₁,f.w₁,f.J₁,wO_eq,jO_eq]
  generalize c₁/5242880 = i at *
  refine near_hi hN east_wA (by unfold wB;rw [Wz_neg]) (fun hG => ?_) (fun hV => ?_) (by omega) (by change ((0:ℕ):ℤ)-((5242880*i:ℕ):ℤ) = _;push_cast;ring)
  · rw [east_wG]
    change 0 < jt (i+j)-jt i at hG
    change _ = ((jt (i+j)-jt i:ℕ):ℤ)
    omega
  change i+j-18561+(1-j) = 0 at hV
  omega

/-! ### The two credits in reals -/
theorem cdL_ok {x : ℕ} {D : ℝ} (h : rn x ≤ D) : rn (cdL x) ≤ 0.04*0.021*D^2 := by
  have h₁ := rn_mul_dn x x
  have h₂ := div_dn (84*(x*x/2097152000)) 100000
  have h₃ : rn x*rn x ≤ D^2 := by rw [sq];exact mul_le_mul h h (rn_nn _) ((rn_nn _).trans h)
  have h₄ : rn (cdL x) ≤ 0.00084*rn (x*x/2097152000) := by
    unfold cdL rn
    change ((84*(x*x/2097152000)/100000:ℕ):ℝ)/_ ≤ _
    push_cast at h₂ ⊢
    linarith only [h₂]
  linarith only [h₁,h₃,h₄]
theorem cdH_ok {x v : ℕ} {D V : ℝ} (h₀ : 0 ≤ D) (h : D ≤ rn x) (hv : 84*V ≤ rn v) : 0.04*(0.042*D^2+(0.042-0.021)*V) ≤ rn (cdH v x) := by
  have h₁ := rn_mul_up x x
  have h₂ := div_up (n:=168*((x*x+2097151999)/2097152000)+v) (d:=100000) (by norm_num)
  have h₃ : D^2 ≤ rn x*rn x := by rw [sq];exact mul_le_mul h h h₀ (rn_nn _)
  have h₄ : 0.00168*rn ((x*x+2097151999)/2097152000)+rn v/100000 ≤ rn (cdH v x) := by
    unfold cdH rn
    change _ ≤ (((168*((x*x+2097151999)/2097152000)+v+99999)/100000:ℕ):ℝ)/_
    change _ ≤ (((168*((x*x+2097151999)/2097152000)+v+99999)/100000:ℕ):ℝ) at h₂
    push_cast at h₂ ⊢
    linarith only [h₂]
  linarith only [h₁,h₃,h₄,hv]
theorem gdown_nat (n : ℕ) : gdown (n:ℤ) = ((n/5242880:ℕ):ℤ) := by unfold gdown;push_cast;rfl
theorem gupp_nat (n : ℕ) : gupp (n:ℤ) = (((n+5242879)/5242880:ℕ):ℤ) := by unfold gupp cup;omega
theorem gdown_neg (n : ℕ) : gdown (-(n:ℤ)) = -(((n+5242879)/5242880:ℕ):ℤ) := by unfold gdown;omega
theorem gupp_neg (n : ℕ) : gupp (-(n:ℤ)) = -((n/5242880:ℕ):ℤ) := by unfold gupp cup;omega
theorem far_dist {D : ℝ} (h : D ≤ 32.768) {n : ℕ} (hn : 1125899906842624 ≤ n) : D ≤ rn n :=
  h.trans (le_trans (by norm_num [rn]) (rn_mono hn))

theorem crA_ok (f : FB C x c₁ c₂) (hc : c₁ ≤ c₂) (hp : rn c₁ ≤ p) (ha : a < p) {L : ℕ} (hL : rn L ≤ p-a) :
    rn (crA C (L/5242880)) ≤ 0.04*0.021*|p-meanX classical a p|^2 := by
  unfold crA
  refine cdL_ok ?_
  have h := (dLo_ok (c:=(c₁:ℤ)) (z:=(L:ℤ)) (p:=p) (by rw [rn_rd];exact hp) (sub_pos.mpr ha) (by rw [rn_rd];exact hL)).2
  rw [←cut_left ha] at h
  refine le_trans ?_ h
  rw [←rn_rd]
  refine rd_mono ?_
  unfold Src.dLo
  rw [gdown_nat,gdown_nat]
  exact crA₁_le f hc _
theorem crD_ok (f : FB C x c₁ c₂) (hp : p ≤ rn c₂) (hq : p < q) {R : ℕ} (hR : rn R ≤ q-p) :
    rn (crD C (R/5242880)) ≤ 0.04*0.021*|p-meanX classical p q|^2 := by
  unfold crD
  refine cdL_ok ?_
  have h := (dLo_ok (c:=-(c₂:ℤ)) (z:=(R:ℤ)) (p:=-p) (by rw [rd_neg,rn_rd];exact neg_le_neg hp) (sub_pos.mpr hq) (by rw [rn_rd];exact hR)).2
  rw [←cut_right hq] at h
  refine le_trans ?_ h
  rw [←rn_rd]
  refine rd_mono ?_
  unfold Src.dLo
  rw [gdown_neg,gdown_nat]
  exact crD₁_le f _
theorem crC_ok (f : FB C x c₁ c₂) (hp : p ≤ rn c₂) (ha : a < p) {L : ℕ} (hL : p-a ≤ rn L) (hs : L ≤ C.m₂) {V : ℝ} (hV : 84*V ≤ rn C.vL) :
    0.04*(0.042*|p-meanX classical a p|^2+(0.042-0.021)*V) ≤ rn (crC C ((L+5242879)/5242880)) := by
  unfold crC
  refine cdH_ok (abs_nonneg _) ?_ hV
  have h := dHi_ok (c:=(c₂:ℤ)) (z:=(L:ℤ)) (p:=p) (by rw [rn_rd];exact hp) (sub_pos.mpr ha) (by rw [rn_rd];exact hL)
  have k : |p-meanX classical a p| ≤ 32.768 := by
    rw [cut_left ha]
    have h₁ := (mean_inside (p:=classical) rfl (sub_lt_self p (sub_pos.mpr ha))).1
    have h₂ := rn_mono (hs.trans f.n₂)
    have : rn 68719476736 = 32.768 := by norm_num [rn]
    linarith only [h₁,h₂,hL,this]
  rw [←cut_left ha] at h
  rcases crC₁_ge rfl f ((L+5242879)/5242880) L with h₁|h₁
  · refine h.trans ?_
    rw [←rn_rd]
    refine rd_mono ?_
    unfold Src.dHi
    rw [gupp_nat,gupp_nat]
    exact h₁
  exact far_dist k h₁
theorem crB_ok (f : FB C x c₁ c₂) (hp : rn c₁ ≤ p) (hq : p < q) {R : ℕ} (hR : q-p ≤ rn R) (hs : R ≤ C.m₄) {V : ℝ} (hV : 84*V ≤ rn C.vR) :
    0.04*(0.042*|p-meanX classical p q|^2+(0.042-0.021)*V) ≤ rn (crB C ((R+5242879)/5242880)) := by
  unfold crB
  refine cdH_ok (abs_nonneg _) ?_ hV
  have h := dHi_ok (c:=-(c₁:ℤ)) (z:=(R:ℤ)) (p:=-p) (by rw [rd_neg,rn_rd];exact neg_le_neg hp) (sub_pos.mpr hq) (by rw [rn_rd];exact hR)
  have k : |p-meanX classical p q| ≤ 32.768 := by
    rw [cut_right hq]
    have h₁ := (mean_inside (p:=classical) rfl (sub_lt_self (-p) (sub_pos.mpr hq))).1
    have h₂ := rn_mono (hs.trans f.n₄)
    have : rn 68719476736 = 32.768 := by norm_num [rn]
    linarith only [h₁,h₂,hR,this]
  rw [←cut_right hq] at h
  rcases crB₁_ge rfl f ((R+5242879)/5242880) R with h₁|h₁
  · refine h.trans ?_
    rw [←rn_rd]
    refine rd_mono ?_
    unfold Src.dHi
    rw [gupp_neg,gupp_nat]
    exact h₁
  exact far_dist k h₁

/-! ### The tie with the actual risks -/
theorem tie_true (s : Spot G TT a p q) (hg : 0 < (stats TT a p q).g) :
    halfPaid (Adjacent.turn (signal TT p q) 0)+halfPaid (signal TT p q)-
      min 0.30 (halfPaid (Adjacent.turn (signal TT a p) 0)+halfPaid (signal TT a p)+0.000118)+0.04*0.021*|p-meanX classical a p|^2-
      0.04*(0.042*|p-meanX classical p q|^2+(0.042-0.021)*Outer.Debit.Source.variance classical p q) ≤ 0.08*(stats TT a p q).g*(stats TT a p q).e ∧
    0.08*(stats TT a p q).g*(stats TT a p q).e ≤ min 0.30 (halfPaid (Adjacent.turn (signal TT p q) 0)+halfPaid (signal TT p q)+0.000118)-
      (halfPaid (Adjacent.turn (signal TT a p) 0)+halfPaid (signal TT a p))+
      0.04*(0.042*|p-meanX classical a p|^2+(0.042-0.021)*Outer.Debit.Source.variance classical a p)-0.04*0.021*|p-meanX classical p q|^2 := by
  have ho := orientations_of_passages all_passages103
  let W : Debit := ⟨⟨|p-meanX classical a p|,|p-meanX classical a p|⟩,Outer.Debit.Source.variance classical a p,
    ⟨halfPaid (Adjacent.turn (signal TT a p) 0),halfPaid (Adjacent.turn (signal TT a p) 0)⟩,⟨halfPaid (signal TT a p),halfPaid (signal TT a p)⟩⟩
  let U : Debit := ⟨⟨|p-meanX classical p q|,|p-meanX classical p q|⟩,Outer.Debit.Source.variance classical p q,
    ⟨halfPaid (Adjacent.turn (signal TT p q) 0),halfPaid (Adjacent.turn (signal TT p q) 0)⟩,⟨halfPaid (signal TT p q),halfPaid (signal TT p q)⟩⟩
  have tw : W.test TT a p p := ⟨abs_nonneg _,⟨le_rfl,le_rfl⟩,le_rfl,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  have tu : U.test TT p q p := ⟨abs_nonneg _,⟨le_rfl,le_rfl⟩,le_rfl,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  have h8 : 0 < 0.08*(stats TT a p q).g := by positivity
  have h := tie_bounds (A:=⟨(stats TT a p q).g,(stats TT a p q).g⟩) (B:=⟨(score W U).lo/(0.08*(stats TT a p q).g),(score W U).hi/(0.08*(stats TT a p q).g)⟩)
    s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm tw tu ⟨le_rfl,le_rfl⟩
    ⟨hg,(mul_div_cancel₀ _ h8.ne').le,(mul_div_cancel₀ _ h8.ne').le,(mul_div_cancel₀ _ h8.ne').ge,(mul_div_cancel₀ _ h8.ne').ge⟩
  obtain ⟨h₁,h₂⟩ := h
  change _/_ ≤ _ at h₁
  change _ ≤ _/_ at h₂
  rw [div_le_iff₀' h8] at h₁
  rw [le_div_iff₀' h8] at h₂
  exact ⟨h₁,h₂⟩

theorem div_lo {p q : ℕ} {g e : ℝ} (h₁ : 0 < g₁) (hg : rn g₁ ≤ g) (hg' : g ≤ rn g₂) (he : 0 ≤ e+32.768) (h : rn p-rn q ≤ 0.08*g*e) :
    rn (68719476736+(p-q)*26214400000/g₂-((q-p)*26214400000+(g₁-1))/g₁) ≤ e+32.768 := by
  have p₁ := rn_pos h₁
  have pg := p₁.trans_le hg
  have p₂ := pg.trans_le hg'
  have q₂ : (0:ℝ) < g₂ := by unfold rn at p₂;linarith only [p₂]
  refine rn_sub_le ?_ he
  have c : rn 68719476736 = 32.768 := by norm_num [rn]
  rw [rn_add,c]
  rcases le_total q p with hh|hh
  · have k₁ : rn ((p-q)*26214400000/g₂) ≤ rn (p-q)/(0.08*rn g₂) := by
      rw [le_div_iff₀ (by positivity)]
      have := div_dn ((p-q)*26214400000) g₂
      rw [le_div_iff₀ q₂] at this
      unfold rn
      push_cast at this ⊢
      linarith only [this]
    have k₂ := rn_nn (((q-p)*26214400000+(g₁-1))/g₁)
    have k₃ : rn (p-q)/(0.08*rn g₂) ≤ e := by
      have n := rn_nn (p-q)
      refine (div_le_div_of_nonneg_left n (by positivity : 0 < 0.08*g) (by linarith only [hg'])).trans ?_
      rw [div_le_iff₀ (by positivity),rn_sub hh]
      linarith only [h]
    linarith only [k₁,k₂,k₃]
  rw [Nat.sub_eq_zero_of_le hh,Nat.zero_mul,Nat.zero_div,show rn 0 = 0 by norm_num [rn]]
  have k₁ : rn (q-p)/(0.08*rn g₁) ≤ rn (((q-p)*26214400000+(g₁-1))/g₁) := by
    rw [div_le_iff₀ (by positivity)]
    have := div_up (n:=(q-p)*26214400000) h₁
    rw [div_le_iff₀ (by exact_mod_cast h₁)] at this
    unfold rn
    push_cast at this ⊢
    linarith only [this]
  have k₂ : -e ≤ rn (q-p)/(0.08*rn g₁) := by
    have n := rn_nn (q-p)
    refine le_trans ?_ (div_le_div_of_nonneg_left n (by positivity : 0 < 0.08*rn g₁) (by linarith only [hg] : 0.08*rn g₁ ≤ 0.08*g))
    rw [le_div_iff₀ (by positivity),rn_sub hh]
    linarith only [h]
  linarith only [k₁,k₂]
theorem div_hi {p q : ℕ} {g e : ℝ} (h₁ : 0 < g₁) (hg : rn g₁ ≤ g) (hg' : g ≤ rn g₂) (h : 0.08*g*e ≤ rn p-rn q) :
    e+32.768 ≤ rn (68719476736+((p-q)*26214400000+(g₁-1))/g₁-(q-p)*26214400000/g₂) := by
  have p₁ := rn_pos h₁
  have pg := p₁.trans_le hg
  have p₂ := pg.trans_le hg'
  have q₂ : (0:ℝ) < g₂ := by unfold rn at p₂;linarith only [p₂]
  refine le_trans ?_ (rn_sub_ge _ _)
  have c : rn 68719476736 = 32.768 := by norm_num [rn]
  rw [rn_add,c]
  rcases le_total q p with hh|hh
  · rw [Nat.sub_eq_zero_of_le hh,Nat.zero_mul,Nat.zero_div,show rn 0 = 0 by norm_num [rn]]
    have k₁ : rn (p-q)/(0.08*rn g₁) ≤ rn (((p-q)*26214400000+(g₁-1))/g₁) := by
      rw [div_le_iff₀ (by positivity)]
      have := div_up (n:=(p-q)*26214400000) h₁
      rw [div_le_iff₀ (by exact_mod_cast h₁)] at this
      unfold rn
      push_cast at this ⊢
      linarith only [this]
    have k₂ : e ≤ rn (p-q)/(0.08*rn g₁) := by
      have n := rn_nn (p-q)
      refine le_trans ?_ (div_le_div_of_nonneg_left n (by positivity : 0 < 0.08*rn g₁) (by linarith only [hg] : 0.08*rn g₁ ≤ 0.08*g))
      rw [le_div_iff₀ (by positivity),rn_sub hh]
      linarith only [h]
    linarith only [k₁,k₂]
  have k₀ := rn_nn (((p-q)*26214400000+(g₁-1))/g₁)
  have k₁ : rn ((q-p)*26214400000/g₂) ≤ rn (q-p)/(0.08*rn g₂) := by
    rw [le_div_iff₀ (by positivity)]
    have := div_dn ((q-p)*26214400000) g₂
    rw [le_div_iff₀ q₂] at this
    unfold rn
    push_cast at this ⊢
    linarith only [this]
  have k₃ : rn (q-p)/(0.08*rn g₂) ≤ -e := by
    have n := rn_nn (q-p)
    refine (div_le_div_of_nonneg_left n (by positivity : 0 < 0.08*g) (by linarith only [hg'])).trans ?_
    rw [div_le_iff₀ (by positivity),rn_sub hh]
    linarith only [h]
  linarith only [k₀,k₁,k₃]

/-! ### The bounds -/
def tcD (x : Env) : TC := ⟨x.west,x.east,x.cls,Src.dLo x.k.c.lo,Src.dHi x.k.c.hi,fun _ => x.VL,Src.dLo (-x.k.c.hi),Src.dHi (-x.k.c.lo),fun _ => x.VR⟩
structure Sit' (C : FN) (x : Env) (c₁ c₂ : ℕ) (κ : ℝ) (H L : ℕ → RT) (s : Spot G TT a p q) : Prop extends Sit C x c₁ c₂ κ s where
  rk : (risks H L).OK
  hH : C.H = H x.cls
  hL : C.L = L x.cls
  sd : Sided TT a p q (tcD x)
  vl : ∀ (z : ℤ) (a p : ℝ), z ≤ x.k.U₀ → x.k.c.re.has p → a < p → p-a ≤ rd z → Outer.Debit.Source.variance classical a p ≤ rd x.VL
  vr : ∀ (z : ℤ) (p q : ℝ), z ≤ x.k.S₀ → x.k.c.re.has p → p < q → q-p ≤ rd z → Outer.Debit.Source.variance classical p q ≤ rd x.VR
theorem Hs.gpos (iv : Iv C g₁ L₁ L₂ R₁ R₂) (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) : 0 < (stats TT a p q).g :=
  (rn_pos (lt_of_lt_of_le (by norm_num) iv.g)).trans_le h.g₁
theorem vars_ok {s : Spot G TT a p q} (S : Sit C x c₁ c₂ κ s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) :
    rawMoment (centered TT a p) 2 ≤ rd (Risk.vz x.cls:ℤ) ∧ rawMoment (centered TT p q) 2 ≤ rd (Risk.vz x.cls:ℤ) := by
  have ho := orientations_of_passages all_passages103
  obtain ⟨f,_,_,num,kn,_,_⟩ := S
  have hL₁ := rn_pos (lt_of_lt_of_le f.n₁ iv.l₁)
  have hR₁ := rn_pos (lt_of_lt_of_le f.n₃ iv.r₁)
  have hL : p-a ∈ Icc (rn L₁) (rn L₂) := ⟨h.L₁,h.L₂⟩
  have hR : q-p ∈ Icc (rn R₁) (rn R₂) := ⟨h.R₁,h.R₂⟩
  obtain ⟨w,y⟩ := pair s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw s.ha s.hp s.hq s.hn s.hm
  have s₁ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    s.hw.1 (s.hn.1.le.trans s.hw.2) s.ha s.hp s.hn
  have s₂ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht)
    (s.hw.1.trans s.hm.1.le) s.hw.2 s.hp s.hq s.hm
  have va := num.left (rn L₁) (rn L₂) (by rw [f.m₁,rn_rd];exact rn_mono iv.l₁) (by rw [f.m₂,rn_rd];exact rn_mono iv.l₂) hL₁ (hL.1.trans hL.2)
  have vb := num.right (rn R₁) (rn R₂) (by rw [f.m₃,rn_rd];exact rn_mono iv.r₁) (by rw [f.m₄,rn_rd];exact rn_mono iv.r₂) hR₁ (hR.1.trans hR.2)
  have a4 : rd x.k.va.hi ≤ rd (Risk.vz x.cls:ℤ) := rd_mono (by rw [f.a₂];exact_mod_cast f.a₄)
  have b4 : rd x.k.vb.hi ≤ rd (Risk.vz x.cls:ℤ) := rd_mono (by rw [f.b₂];exact_mod_cast f.b₄)
  constructor
  · exact (packet_variances s.ht w s₁ (source_variance_box kn.pos hL hL₁)).2.trans (va.2.2.trans a4)
  have h₇ := (turned_variances s.ht y s₂ kn.pos hR hR₁).2.trans (vb.2.2.trans b4)
  have he : rawMoment (Adjacent.turn (centered TT p q) 0) 2 = rawMoment (centered TT p q) 2 := by
    rw [rawMoment,Adjacent.turn,integral_map (by fun_prop)
      (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable]
    simp only [zero_sub,neg_sq,rawMoment]
  rwa [he] at h₇

theorem cap_rn : (0.30:ℝ) = rn 629145600 := by norm_num [rn]
theorem rem_rn : (0.000118:ℝ) ≤ rd 247464 := by norm_num [rd]
theorem ta₃_ok {u₁ u₂ : ℕ} {V : ℕ} {g e : ℝ} (h₁ : 0 < g₁) (hg : rn g₁ ≤ g) (hg' : g ≤ rn g₂) (ho : rn o₁ ≤ e+32.768) (h : V = 0 → rn u₁-rn u₂ ≤ 0.08*g*e) :
    rn (ta₃ g₁ g₂ o₁ V u₁ u₂) ≤ e+32.768 := by
  unfold ta₃
  change rn (o₁+(_*(1-V)-o₁)) ≤ _
  rw [nmax,rn_max]
  refine max_le ho ?_
  have he := (rn_nn o₁).trans ho
  rcases Nat.eq_zero_or_pos V with hV|hV
  · rw [hV,Nat.sub_zero,Nat.mul_one]
    exact div_lo h₁ hg hg' he (h hV)
  rw [Nat.sub_eq_zero_of_le hV,Nat.mul_zero]
  exact (by norm_num [rn] : rn 0 ≤ 0).trans he
theorem tb₃_ok {u₁ u₂ : ℕ} {V : ℕ} {g e : ℝ} (h₁ : 0 < g₁) (hg : rn g₁ ≤ g) (hg' : g ≤ rn g₂) (ho : e+32.768 ≤ rn o₂) (h : V = 0 → 0.08*g*e ≤ rn u₁-rn u₂) :
    e+32.768 ≤ rn (tb₃ g₁ g₂ o₂ V u₁ u₂) := by
  unfold tb₃
  change _ ≤ rn (o₂-(o₂-(_+V*o₂)))
  rw [nmin,rn_min]
  refine le_min ho ?_
  rcases Nat.eq_zero_or_pos V with hV|hV
  · rw [hV,Nat.zero_mul,Nat.add_zero]
    exact div_hi h₁ hg hg' (h hV)
  exact ho.trans (rn_mono ((Nat.le_mul_of_pos_left o₂ hV).trans (Nat.le_add_left _ _)))

theorem lin_ta {R₁ R₂ W₁ E₂ T CA CB rF rE rW rG rA rB : ℝ} (h : R₂+E₂-min 0.30 (W₁+R₁+0.000118)+CA-CB ≤ T)
    (h₁ : rF ≤ R₂) (h₂ : rE ≤ E₂) (h₃ : W₁+0.000118 ≤ rW) (h₄ : R₁ ≤ rG) (h₅ : rA ≤ CA) (h₆ : CB ≤ rB) :
    rF+(rE+rA)-(min 0.30 (rW+rG)+rB) ≤ T := by
  have := min_le_min (le_refl (0.30:ℝ)) (by linarith only [h₃,h₄] : W₁+R₁+0.000118 ≤ rW+rG)
  linarith only [h,h₁,h₂,h₅,h₆,this]
theorem lin_tb {R₁ R₂ W₁ E₂ T CA CB rF rE rW rG rA rB : ℝ} (h : T ≤ min 0.30 (R₂+E₂+0.000118)-(W₁+R₁)+CA-CB)
    (h₁ : R₂ ≤ rF) (h₂ : E₂+0.000118 ≤ rE) (h₃ : rW ≤ W₁) (h₄ : rG ≤ R₁) (h₅ : CA ≤ rA) (h₆ : rB ≤ CB) :
    T ≤ min 0.30 (rE+rF)+rA-(rW+rG+rB) := by
  have := min_le_min (le_refl (0.30:ℝ)) (by linarith only [h₁,h₂] : R₂+E₂+0.000118 ≤ rE+rF)
  linarith only [h,h₃,h₄,h₅,h₆,this]

theorem ta_ok {H L : ℕ → RT} {s : Spot G TT a p q} (S : Sit' C x c₁ c₂ κ H L s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (v : ℕ) :
    rn (taN C v g₁ g₂ o₁ L₁ R₂) ≤ (stats TT a p q).e+32.768 := by
  have f := S.f
  obtain ⟨v₁,v₂⟩ := vars_ok S.toSit iv h
  have hg := h.gpos iv
  have cp := f.pos S.kn
  have cc : c₁ ≤ c₂ := by
    have := cp.1.trans cp.2
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  unfold taN ta₁ ta₂
  simp only [seqN_eq]
  generalize Nat.land (Nat.shiftRight v 3) 255 = n
  generalize Nat.shiftRight v 11 = w
  refine ta₃_ok (lt_of_lt_of_le (by norm_num) iv.g) h.g₁ h.g₂ h.o₁ fun hV => ?_
  rw [show Nat.shiftRight (Nat.sub C.ca L₁) 20 = (c₁+137440002047-L₁)/1048576 by rw [f.ca];exact shr _ 20,
    show Nat.shiftRight (Nat.add C.cy R₂) 20 = (c₂+R₂+1048575)/1048576 by rw [f.cy];exact (shr _ 20).trans (by congr 1;exact Nat.add_right_comm _ _ _)] at hV
  change _-_+(n-178+(w-512)) = 0 at hV
  obtain ⟨hV,hn,hw⟩ : (Nat.succ (pp n w)*Nat.succ (pp n w))*((C.Qc-qlP ((c₂+R₂+1048575)/1048576))*C.Qa) ≤
      (qlB ((c₁+137440002047-L₁)/1048576)-C.Qa)*C.Qc*4835703278458516698824704000000 ∧ n ≤ 178 ∧ w ≤ 512 := by
    refine ⟨?_,?_,?_⟩
    · exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_add_eq_zero_right hV)
    · have := Nat.eq_zero_of_add_eq_zero_left hV;omega
    have := Nat.eq_zero_of_add_eq_zero_left hV;omega
  have hr := ratio_lo S.toSit iv h.L₁ h.L₂ h.R₂ (by omega) hw hV
  obtain ⟨r₁,r₂⟩ := face_lo S.rk S.hH S.hL s hn hw h.g₁ h.g₂ hr v₁ v₂
  have t := (tie_true s hg).1
  have b₁ := crA_ok f cc cp.1 s.hn.1 h.L₁
  have V' : 84*Outer.Debit.Source.variance classical p q ≤ rn C.vR := by
    have := S.vr (C.m₄:ℤ) p q (le_of_eq f.m₄.symm) S.kn.pos s.hm.1 (by rw [rn_rd];exact h.R₂.trans (rn_mono iv.r₂))
    rw [←rn_rd,←f.vR]
    have e : rd (84*x.VR) = 84*rd x.VR := by unfold rd;push_cast;ring
    rw [e];linarith only [this]
  have b₂ := crB_ok f cp.1 s.hm.1 h.R₂ iv.r₂ V'
  have e₁ : rn C.el ≤ halfPaid (signal TT p q) := by rw [←rn_rd,←f.el];exact S.sd.east.1
  have e₂ : halfPaid (Adjacent.turn (signal TT a p) 0)+0.000118 ≤ rn C.wh := by
    rw [←rn_rd,←f.wh,rd_add]
    exact add_le_add S.sd.west.2 rem_rn
  change rn (_+(C.el+crA C (L₁/5242880)))-rn (629145600-(629145600-(C.wh+_))+crB C ((R₂+5242879)/5242880)) ≤ _
  rw [nmin,rn_add,rn_add,rn_add,rn_min,rn_add,←cap_rn]
  exact lin_ta t r₁ e₁ e₂ r₂ b₁ b₂
theorem tb_ok {H L : ℕ → RT} {s : Spot G TT a p q} (S : Sit' C x c₁ c₂ κ H L s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (v : ℕ) :
    (stats TT a p q).e+32.768 ≤ rn (tbN C v g₁ g₂ o₂ L₂ R₁) := by
  have f := S.f
  obtain ⟨v₁,v₂⟩ := vars_ok S.toSit iv h
  have hg := h.gpos iv
  have cp := f.pos S.kn
  unfold tbN tb₁ tb₂
  simp only [seqN_eq]
  generalize Nat.land (Nat.shiftRight v 3) 255 = n
  generalize Nat.shiftRight v 11 = w
  refine tb₃_ok (lt_of_lt_of_le (by norm_num) iv.g) h.g₁ h.g₂ h.o₂ fun hV => ?_
  rw [show Nat.shiftRight (Nat.sub C.cx L₂) 20 = (c₂+137438953472-L₂)/1048576 by rw [f.cx];exact shr _ 20,
    show Nat.shiftRight (Nat.add C.cr R₁) 20 = (c₁+R₁)/1048576 by rw [f.cr];exact shr _ 20] at hV
  change _-_+(n-178+(w-512)) = 0 at hV
  obtain ⟨hV,hn,hw⟩ : (qhB ((c₂+137438953472-L₂)/1048576)-C.Qd)*C.Qb*4835703278458516698824704000000 ≤
      (Nat.pred (pp n w)*Nat.pred (pp n w))*((C.Qb-qhP ((c₁+R₁)/1048576))*C.Qd) ∧ n ≤ 178 ∧ w ≤ 512 := by
    refine ⟨?_,?_,?_⟩
    · exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_add_eq_zero_right hV)
    · have := Nat.eq_zero_of_add_eq_zero_left hV;omega
    have := Nat.eq_zero_of_add_eq_zero_left hV;omega
  have hr := ratio_hi S.toSit iv h.L₁ h.L₂ h.R₁ (by omega) hw hV
  obtain ⟨r₁,r₂⟩ := face_hi S.rk S.hH S.hL s hn hw h.g₁ h.g₂ hr v₁ v₂
  have t := (tie_true s hg).2
  have b₁ := crD_ok f cp.2 s.hm.1 h.R₁
  have V' : 84*Outer.Debit.Source.variance classical a p ≤ rn C.vL := by
    have := S.vl (C.m₂:ℤ) a p (le_of_eq f.m₂.symm) S.kn.pos s.hn.1 (by rw [rn_rd];exact h.L₂.trans (rn_mono iv.l₂))
    rw [←rn_rd,←f.vL]
    have e : rd (84*x.VL) = 84*rd x.VL := by unfold rd;push_cast;ring
    rw [e];linarith only [this]
  have b₂ := crC_ok f cp.2 s.hn.1 h.L₂ iv.l₂ V'
  have e₁ : rn C.wl ≤ halfPaid (Adjacent.turn (signal TT a p) 0) := by rw [←rn_rd,←f.wl];exact S.sd.west.1
  have e₂ : halfPaid (signal TT p q)+0.000118 ≤ rn C.eh := by
    rw [←rn_rd,←f.eh,rd_add]
    exact add_le_add S.sd.east.2 rem_rn
  change _ ≤ rn (629145600-(629145600-(C.eh+_))+crC C ((L₂+5242879)/5242880))-rn (C.wl+_+crD C (R₁/5242880))
  rw [nmin,rn_add,rn_add (C.wl+_),rn_add C.wl,rn_min,rn_add,←cap_rn]
  exact lin_tb t r₂ e₂ e₁ r₁ b₂ b₁
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast

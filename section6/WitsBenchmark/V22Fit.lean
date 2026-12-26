/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V22Sum

@[expose] public section

/-! Comparison of an accumulated sum with a stored compact pack. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false
variable {h : Sh}

/-- A sum over lanes that only sees the last lane of each block. -/
theorem last_sum {R : Type} [AddCommMonoid R] {E : ℕ} (hE : 0 < E) (F : ℕ → R) (hF : ∀ l, l%E ≠ E-1 → F l = 0) (B : ℕ) :
    ∑ l ∈ range (E*B), F l = ∑ b ∈ range B, F (E*b+(E-1)) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    refine sum_eq_single (E-1) (fun j hj hne => hF _ ?_) (fun hh => absurd (mem_range.mpr (by omega)) hh)
    rw [(dm (mem_range.mp hj)).2]; exact hne

set_option maxRecDepth 100000 in
theorem digs_eq (h : Sh) (f : Fm) (Z B t : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool) : ∀ (l : List ℕ), l.Nodup → ∀ q e w R N, ∃ β : ℕ → ℕ,
    digs h f Z B t l k q e w R N = k (e+(l.map fun m => (((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top)+2048*t-(h.half+β m*t))+((h.half+β m*t)-(((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top)+2048*t))).sum)
      (w+(l.map fun m => (β m-2048)+(2048-β m)).sum) (R+(l.map fun m => β m <<< (f.K0*m)).sum) (N+(l.map fun m => 2048 <<< (f.K0*m)).sum) := by
  intro l
  induction l with
  | nil => intro _ q e w R N; exact ⟨fun _ => 0,rfl⟩
  | cons m l ih =>
    intro hl q e w R N
    obtain ⟨hm,hl'⟩ := List.nodup_cons.mp hl
    set b := (B >>> q) &&& 4095 with hb
    set g := (Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top with hg
    obtain ⟨β,hβ⟩ := ih hl' (q+12) (e+((g+2048*t-(h.half+b*t))+((h.half+b*t)-(g+2048*t)))) (w+((b-2048)+(2048-b))) (R+(b <<< (f.K0*m))) (N+(2048 <<< (f.K0*m)))
    refine ⟨Function.update β m b,?_⟩
    have e₀ : ∀ {α : Type} (G : ℕ → ℕ → α), (l.map fun m' => G m' (Function.update β m b m')) = l.map fun m' => G m' (β m') := fun G =>
      List.map_congr_left fun m' hm' => by rw [Function.update_of_ne (by intro hh; rw [hh] at hm'; exact hm hm')]
    have e₁ := e₀ fun m' b' => (((Z >>> (h.KE*(m'+1)+h.K*(h.E-1))) &&& h.top)+2048*t-(h.half+b'*t))+((h.half+b'*t)-(((Z >>> (h.KE*(m'+1)+h.K*(h.E-1))) &&& h.top)+2048*t))
    have e₂ := e₀ fun _ b' => (b'-2048)+(2048-b')
    have e₃ := e₀ fun m' b' => b' <<< (f.K0*m')
    simp only [List.map_cons,List.sum_cons]
    rw [e₁,e₂,e₃,Function.update_self]
    refine Eq.trans ?_ (hβ.trans (congr (congr (congr (congrArg k (Nat.add_assoc _ _ _)) (Nat.add_assoc _ _ _)) (Nat.add_assoc _ _ _)) (Nat.add_assoc _ _ _)))
    rfl

theorem list_abs (l : List ℕ) (F G : ℕ → ℝ) (hl : ∀ m ∈ l, |F m| ≤ G m) : |(l.map F).sum| ≤ (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (hl a List.mem_cons_self) (ih fun m hm => hl m (List.mem_cons_of_mem _ hm)))
theorem list_sub (l : List ℕ) (F G : ℕ → ℝ) : (l.map F).sum-(l.map G).sum = (l.map fun m => F m-G m).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,←ih]; ring

section
variable {S : Shape} {M : Marks S.L}
theorem quad_ok {L₀ : ℕ} (hf : h.Fits L₀) {t : ℕ → ℤ} {m : ℕ} (hm : norm1 (h.L+h.E) t ≤ m) (hl : m < 2^(h.k-1)) :
    ∑ c ∈ range h.nc, |t (h.E*(1+h.nb+c)+(h.E-1))| ≤ ((quadN h (encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat))+h.nc:ℕ):ℤ) := by
  have hE := hf.E_pos
  have hk := hf.k
  have hK := hf.K
  have hm' : (m:ℤ) < 2^(h.k-1) := by exact_mod_cast hl
  have h2 : (2:ℤ)^(h.k-1) < 2^h.k := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hd : ∀ l < h.L+h.E, |t l| < 2^h.k := fun l hl => ((norm1_digit hl).trans hm).trans_lt (hm'.trans h2)
  have hu : ∀ l < h.L+h.E, (t l+2^h.k).toNat < 2^h.K := fun l hl => toNat_lt (hd l hl) (by omega)
  have h₁ : encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat) &&& h.full = encN h.K h.L (fun l => (t l+2^h.k).toNat) := by
    rw [hf.full]; exact encN_low fun l hl => hu l (by omega)
  have h₂ : absX h (encN h.K h.L (fun l => (t l+2^h.k).toNat)) = encN h.K h.L (fun l => nabs (t l)) := by
    have := abs_lanes (K:=h.K) (κ:=h.k) (L:=h.L) (by omega) (d:=t) (fun l hl => hd l (by omega))
    rw [←this]
    show ((_ &&& h.lowk) ^^^ (h.lowk-((_ >>> h.k) &&& h.one)*Nat.pred h.half)) = _
    rw [hf.lowk,hf.one,hf.half]; rfl
  have sn : ∑ l ∈ range h.L, (nabs (t l):ℤ) ≤ m := by
    refine le_trans (sum_le_sum fun l _ => nabs_le (t l)) (le_trans ?_ hm)
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.le_add_right _ _)) fun _ _ _ => abs_nonneg _
  have sn' : ∑ l ∈ range h.L, nabs (t l) ≤ m := by exact_mod_cast sn
  have h2K : 2^(h.k-1)+1 ≤ 2^h.K-1 := by
    have a₁ : 2^h.K = 2^(h.k-1)*4 := by rw [hK,show h.k+1 = h.k-1+2 by omega,pow_add]; norm_num
    have a₂ : 1 ≤ 2^(h.k-1) := Nat.one_le_two_pow
    omega
  have h₃ : quadN h (encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat)) = ∑ l ∈ range h.L, if h.E*(1+h.nb) ≤ l ∧ l%h.E = h.E-1 then nabs (t l) else 0 := by
    show Nat.mod (absX h (_ &&& h.full) &&& h.kq) h.top = _
    rw [h₁,h₂,hf.kq,hf.top]
    refine mask_sum (fun l hl => ?_) (by omega)
    have a₁ : nabs (t l) ≤ ∑ l ∈ range h.L, nabs (t l) := single_le_sum (f:=fun l => nabs (t l)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hl)
    omega
  have h₄ : ∑ l ∈ range h.L, (if h.E*(1+h.nb) ≤ l ∧ l%h.E = h.E-1 then nabs (t l) else 0) = ∑ c ∈ range h.nc, nabs (t (h.E*(1+h.nb+c)+(h.E-1))) := by
    rw [hf.L,last_sum hE _ (fun l hl => if_neg fun hh => hl hh.2),sum_range_add,sum_eq_zero (fun b hb => if_neg fun hh => ?_),zero_add]
    · refine sum_congr rfl fun c _ => if_pos ⟨?_,(dm (by omega)).2⟩
      exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_right _ _)
    · have b₁ : h.E*(b+1) ≤ h.E*(1+h.nb) := Nat.mul_le_mul_left _ (by have := mem_range.mp hb; omega)
      rw [Nat.mul_succ] at b₁
      have := hh.1
      omega
  rw [h₃,h₄]
  push_cast
  have h₅ : ∑ c ∈ range h.nc, |t (h.E*(1+h.nb+c)+(h.E-1))| ≤ ∑ c ∈ range h.nc, ((nabs (t (h.E*(1+h.nb+c)+(h.E-1))):ℤ)+1) := sum_le_sum fun c _ => by
    refine (le_nabs _).trans (add_le_add le_rfl ?_)
    split_ifs <;> norm_num
  refine h₅.trans (le_of_eq ?_)
  rw [sum_add_distrib]; simp

/-- The digits that count, block by block. -/
theorem phi_blocks {L₀ : ℕ} {M : Marks L₀} (hf : h.Fits L₀) {t : ℕ → ℤ} (ht : ∀ l, t l ≠ 0 → l%h.E = h.E-1 → l < h.L ∧ Rb h M l) :
    pair (h.L+h.E) (phi1 h M) t = (t (h.E-1):ℝ)+(h.marks.map fun m => (t (h.E*(1+m)+(h.E-1)):ℝ)*M.μ m).sum+
      ∑ c ∈ range h.nc, (t (h.E*(1+h.nb+c)+(h.E-1)):ℝ)*M.ν c := by
  have hE := hf.E_pos
  have e₁ : h.L+h.E = h.E*(1+h.nb+h.nc+1) := by rw [hf.L]; ring
  unfold pair
  rw [e₁,last_sum hE _ (fun l hl => by unfold phi1; rw [if_neg hl,mul_zero]),sum_range_succ,sum_range_add,sum_range_add,sum_range_one]
  have e₂ : ∀ b, phi1 h M (h.E*b+(h.E-1)) = gam h.nb M b := fun b => by
    unfold phi1; rw [(dm (by omega)).2,(dm (by omega)).1,if_pos rfl]
  simp only [e₂]
  have e₃ : t (h.E*(1+h.nb+h.nc)+(h.E-1)) = 0 := by
    by_contra hh
    have := (ht _ hh (dm (by omega)).2).1
    rw [hf.L] at this; omega
  rw [e₃,Int.cast_zero,zero_mul,add_zero,mul_zero,zero_add]
  have g0 : gam h.nb M 0 = 1 := by simp [gam]
  have gb : ∀ m < h.nb, gam h.nb M (1+m) = M.μ m := fun m hm => by
    unfold gam; rw [if_neg (by omega),if_pos (by omega)]; congr 1; omega
  have gc : ∀ c, gam h.nb M (1+h.nb+c) = M.ν c := fun c => by
    unfold gam; rw [if_neg (by omega),if_neg (by omega)]; congr 1; omega
  rw [g0,mul_one]
  simp only [gc]
  congr 2
  rw [sum_congr rfl fun m hm => by rw [gb m (mem_range.mp hm)]]
  refine pair_ite (L:=h.nb) (y:=M.μ) (f:=fun m => t (h.E*(1+m)+(h.E-1))) hf.nodup hf.marks fun m hm => ?_
  split_ifs with hh
  · rfl
  · by_contra hne
    have h₁ := (ht _ hne (dm (by omega)).2).2 (by nlinarith) (by
      have : h.E*(1+m+1) ≤ h.E*(1+h.nb) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this
      omega)
    rw [(dm (by omega)).1] at h₁
    exact hh (by simpa using h₁.2)

theorem fitT_ok {f : Fm} {C : LayP} {n : ℕ} {A : W} {y : ℝ} (hf : h.Fits S.L) (hnb : h.nb ≠ 0) (hF : FmFits h f S) (hon : ∀ m ∈ h.marks, M.on m)
    (hA : SumW h M y A) (ok : fitT h f C n A = true) : Mem S M 56 y (packAt C n) := by
  cases A with
  | bad => exact absurd ok (by simp [fitT,Wc])
  | mk p q m r =>
  have ok' : (Nat.ble (Nat.succ m) h.lim2 && fitW h f C n (Nat.sub (Nat.add h.O3 p) q) m r) = true := ok
  rw [Bool.and_eq_true] at ok'
  obtain ⟨o₁,o₂⟩ := ok'
  have hl : m < 2^(h.k-1) := by rw [←hf.lim2]; exact Nat.le_of_ble_eq_true o₁
  obtain ⟨t,t₁,t₂,t₃,t₄⟩ := hA.ex
  have hE := hf.E_pos
  have hk := hf.k
  have hm' : (m:ℤ) < 2^(h.k-1) := by exact_mod_cast hl
  have h2 : (2:ℤ)^(h.k-1) < 2^h.k := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hd : ∀ l < h.L+h.E, |t l| < 2^h.k := fun l hl => ((norm1_digit hl).trans t₃).trans_lt (hm'.trans h2)
  have hu : ∀ l < h.L+h.E, (t l+2^h.k).toNat < 2^h.K := fun l hl => toNat_lt (hd l hl) (by rw [hf.K]; omega)
  have hZ : Nat.sub (Nat.add h.O3 p) q = encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat) := by
    have h₁ := bias_eq (k:=h.k) hd
    rw [←hf.K,←hf.O3,←t₂] at h₁
    show h.O3+p-q = _
    omega
  rw [hZ] at o₂
  set Z := encN h.K (h.L+h.E) (fun l => (t l+2^h.k).toNat) with hZdef
  have dig : ∀ b < 1+h.nb+h.nc+1, (Z >>> (h.K*(h.E*b+(h.E-1)))) &&& h.top = (t (h.E*b+(h.E-1))+2^h.k).toNat := fun b hb => by
    rw [hf.top]
    refine encN_digit hu ?_
    have : h.E*(b+1) ≤ h.E*(1+h.nb+h.nc+1) := Nat.mul_le_mul_left _ hb
    rw [Nat.mul_succ,Nat.mul_succ,←hf.L] at this
    omega
  have digR : ∀ b < 1+h.nb+h.nc+1, (((Z >>> (h.K*(h.E*b+(h.E-1)))) &&& h.top:ℕ):ℤ) = t (h.E*b+(h.E-1))+2^h.k := fun b hb => by
    rw [dig b hb,Int.toNat_of_nonneg]
    have : h.E*(b+1) ≤ h.E*(1+h.nb+h.nc+1) := Nat.mul_le_mul_left _ hb
    rw [Nat.mul_succ,Nat.mul_succ,←hf.L] at this
    have := (abs_lt.mp (hd (h.E*b+(h.E-1)) (by omega))).1
    linarith
  have hp : (0:ℝ) < 2^56 := by positivity
  have hpF : (0:ℝ) < 2^(2*h.s+h.F-56) := by positivity
  have hpow : (2:ℝ)^(2*h.s+h.F) = 2^56*2^(2*h.s+h.F-56) := by rw [←pow_add]; congr 1; rw [hf.s]; omega
  rw [hpow] at t₄
  unfold fitW at o₂
  unfold packAt
  rcases pk_cases C n with ⟨s,a,b,w,ρ,hk'⟩ | ⟨s,ρ,hk'⟩
  · rw [hk'] at o₂ ⊢
    obtain ⟨β,hβ⟩ := digs_eq h f Z (Nat.land (Nat.shiftRight n 72) C.mask) (Nat.pow 2 (Nat.add s (Nat.sub (Nat.add (Nat.mul 2 h.s) h.F) 56))) (fun e w' R N =>
      and (beqZ b (subZ R N)) (and (Nat.ble w' w) (Nat.ble (Nat.add (Nat.add (Nat.add e (Nat.add (quadN h Z) h.nc)) r)
        (absN (FR.sub (subZ (Nat.land (Nat.shiftRight Z (Nat.mul h.K (Nat.pred h.E))) h.top) h.half) (mulZ a (Int.ofNat (Nat.pow 2 (Nat.add s (Nat.sub (Nat.add (Nat.mul 2 h.s) h.F) 56)))))))) (Nat.mul (Nat.pow 2 (Nat.add s (Nat.sub (Nat.add (Nat.mul 2 h.s) h.F) 56))) ρ))))
      h.marks hf.nodup 0 0 0 0 0
    have o₃ := hβ.symm.trans o₂
    beta_reduce at o₃
    rw [Bool.and_eq_true,Bool.and_eq_true] at o₃
    obtain ⟨c₁,c₂,c₃⟩ := o₃
    have c₁ := beqZ_ok c₁
    have c₂ := Nat.le_of_ble_eq_true c₂
    have c₃ := Nat.le_of_ble_eq_true c₃
    rw [subZ_eq] at c₁
    rw [FR.sub_eq,subZ_eq,mulZ_eq,absN_eq] at c₃
    simp only [sN_eq,mulZ_eq]
    set v := 2*h.s+h.F-56 with hv
    have hT : Nat.pow 2 (Nat.add s (Nat.sub (Nat.add (Nat.mul 2 h.s) h.F) 56)) = 2^(s+v) := rfl
    rw [hT] at c₃
    rw [Nat.zero_add] at c₂
    simp only [Nat.zero_add] at c₁
    have hL : ∀ m ∈ h.marks, m < S.L := fun m hm => by
      have := hf.marks m hm; have := hf.nbc
      rcases hf.room with hh | hh
      · exact absurd hh hnb
      · omega
    set δ : ℕ → ℤ := fun m => ((β m:ℤ)-2048)*2^s with hδ
    have sb : ∀ m ∈ h.marks, 1*(0+m) < S.L := fun m hm => by simpa using hL m hm
    refine ⟨slot 1 0 h.marks δ,fun _ => 0,fun l hl => ?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨m,hm,rfl,_⟩ := slot_ne hl
      simpa using hon m hm
    · show b*((Nat.pow 2 s:ℕ):ℤ) = _
      rw [slot_enc _ sb,c₁,cast_sum,cast_sum,sum_sub,←List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun m _ => ?_
      rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,hF.K0]
      simp only [hδ,one_mul,zero_add]
      push_cast [Nat.pow_eq]; ring
    · show (Int.ofNat 0) = _; rw [enc_zero]; rfl
    · refine (slot_norm S.L).trans ?_
      show _ ≤ ((2^s*w:ℕ):ℤ)
      have : (h.marks.map fun m => |δ m|).sum = (((h.marks.map fun m => (β m-2048)+(2048-β m)).sum:ℕ):ℤ)*2^s := by
        rw [cast_sum,←List.sum_map_mul_right]
        congr 1
        refine List.map_congr_left fun m _ => ?_
        simp only [hδ]
        rw [abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^s)]
        congr 1
        rw [abs_eq_max_neg]; omega
      rw [this]
      have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr c₂) (by positivity : (0:ℤ) ≤ 2^s)
      push_cast at this ⊢
      linarith
    · rw [norm1_zero]; exact Int.le_refl 0
    · show |y*2^56-(((a*((Nat.pow 2 s:ℕ):ℤ):ℤ):ℝ)+pair S.L M.μ (slot 1 0 h.marks δ)+pair S.L M.ν (fun _ => 0))| ≤ ((2^s*ρ:ℕ):ℝ)
      rw [pair_zero,add_zero,slot_pair _ sb]
      have hq := quad_ok hf t₃ hl
      rw [phi_blocks hf t₁] at t₄
      set v' : ℝ := 2^v with hv'
      -- the pieces
      have q₁ : |∑ c ∈ range h.nc, (t (h.E*(1+h.nb+c)+(h.E-1)):ℝ)*M.ν c| ≤ ((quadN h Z+h.nc:ℕ):ℝ) := by
        have : ((∑ c ∈ range h.nc, |t (h.E*(1+h.nb+c)+(h.E-1))|:ℤ):ℝ) ≤ ((quadN h Z+h.nc:ℕ):ℝ) := by
          have := (Int.cast_le (R:=ℝ)).mpr hq
          rwa [Int.cast_natCast] at this
        refine le_trans ((abs_sum_le_sum_abs _ _).trans ?_) this
        push_cast
        refine sum_le_sum fun c _ => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (M.ν_le c)
      have dl : ∀ m ∈ h.marks, ((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top:ℕ) = (((t (h.E*(1+m)+(h.E-1))+2^h.k).toNat:ℕ)) := fun m hm => by
        have := dig (1+m) (by have := hf.marks m hm; omega)
        rw [←this]; congr 2; rw [hf.KE]; ring
      have dlR : ∀ m ∈ h.marks, (((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top:ℕ):ℝ) = (t (h.E*(1+m)+(h.E-1)):ℝ)+2^h.k := fun m hm => by
        have h₁ := digR (1+m) (by have := hf.marks m hm; omega)
        have h₂ : (h.KE*(m+1)+h.K*(h.E-1)) = h.K*(h.E*(1+m)+(h.E-1)) := by rw [hf.KE]; ring
        rw [h₂]; exact_mod_cast h₁
      have q₂ : |(h.marks.map fun m => (t (h.E*(1+m)+(h.E-1)):ℝ)*M.μ m).sum-(h.marks.map fun m => (((β m:ℝ)-2048)*2^(s+v))*M.μ m).sum| ≤
          (((h.marks.map fun m => (((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top)+2048*2^(s+v)-(h.half+β m*2^(s+v)))+((h.half+β m*2^(s+v))-(((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top)+2048*2^(s+v)))).sum:ℕ):ℝ) := by
        rw [list_sub,Nat.cast_list_sum,List.map_map]
        refine list_abs _ _ _ fun m hm => ?_
        show _ ≤ (((((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top)+2048*2^(s+v)-(h.half+β m*2^(s+v)))+((h.half+β m*2^(s+v))-(((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top)+2048*2^(s+v))):ℕ):ℝ)
        rw [abs_nat,←sub_mul,abs_mul,Nat.cast_add,dlR m hm,hf.half]
        refine (mul_le_of_le_one_right (abs_nonneg _) (M.μ_le m)).trans (le_of_eq ?_)
        congr 1; push_cast; ring
      have q₃ : |(t (h.E-1):ℝ)-a*2^(s+v)| ≤ ((((((Z >>> (h.K*(h.E-1))) &&& h.top:ℕ):ℤ)-(h.half:ℤ)-a*((2^(s+v):ℕ):ℤ)).natAbs:ℕ):ℝ) := by
        have h₁ := digR 0 (by omega)
        rw [mul_zero,zero_add] at h₁
        rw [natAbs_real,h₁,hf.half]
        push_cast
        refine le_of_eq ?_
        congr 1; ring
      have c₄ : (((h.marks.map fun m => (((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top)+2048*2^(s+v)-(h.half+β m*2^(s+v)))+((h.half+β m*2^(s+v))-(((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top)+2048*2^(s+v)))).sum:ℕ):ℝ)+
          ((quadN h Z+h.nc:ℕ):ℝ)+r+((((((Z >>> (h.K*(h.E-1))) &&& h.top:ℕ):ℤ)-(h.half:ℤ)-a*((2^(s+v):ℕ):ℤ)).natAbs:ℕ):ℝ) ≤ 2^(s+v)*ρ := by
        have : ((h.marks.map fun m => (((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top)+2048*2^(s+v)-(h.half+β m*2^(s+v)))+((h.half+β m*2^(s+v))-(((Z >>> (h.KE*(m+1)+h.K*(h.E-1))) &&& h.top)+2048*2^(s+v)))).sum+
          (quadN h Z+h.nc)+r+(((((Z >>> (h.K*(h.E-1))) &&& h.top:ℕ):ℤ)-(h.half:ℤ)-a*((2^(s+v):ℕ):ℤ)).natAbs)) ≤ 2^(s+v)*ρ := by
          rw [Nat.zero_add] at c₃
          exact c₃
        exact_mod_cast this
      have e₁ : (h.marks.map fun m => (((β m:ℝ)-2048)*2^(s+v))*M.μ m).sum = (h.marks.map fun m => (δ m:ℝ)*M.μ (1*(0+m))).sum*v' := by
        rw [←List.sum_map_mul_right]
        congr 1
        refine List.map_congr_left fun m _ => ?_
        simp only [hδ,one_mul,zero_add,hv']
        push_cast; rw [pow_add]; ring
      have hv0 : 0 < v' := hpF
      refine le_of_mul_le_mul_right ?_ hv0
      rw [←abs_of_pos hv0,←abs_mul,abs_of_pos hv0]
      set X₁ := (h.marks.map fun m => (t (h.E*(1+m)+(h.E-1)):ℝ)*M.μ m).sum
      set X₂ := ∑ c ∈ range h.nc, (t (h.E*(1+h.nb+c)+(h.E-1)):ℝ)*M.ν c
      set X₃ := (h.marks.map fun m => (δ m:ℝ)*M.μ (1*(0+m))).sum
      rw [e₁] at q₂
      have e₂ : (y*2^56-(((a*((Nat.pow 2 s:ℕ):ℤ):ℤ):ℝ)+X₃))*v' = ((y*(2^56*v')-((t (h.E-1):ℝ)+X₁+X₂))+((t (h.E-1):ℝ)-a*2^(s+v))+(X₁-X₃*v'))+X₂ := by
        have : (((a*((Nat.pow 2 s:ℕ):ℤ):ℤ):ℝ)) = a*2^s := by push_cast [Nat.pow_eq]; rfl
        rw [this,pow_add]; ring
      rw [e₂]
      refine (abs_add_le _ _).trans ?_
      have a₁ := abs_add_three (y*(2^56*v')-((t (h.E-1):ℝ)+X₁+X₂)) ((t (h.E-1):ℝ)-a*2^(s+v)) (X₁-X₃*v')
      have e₃ : ((2^s*ρ:ℕ):ℝ)*v' = 2^(s+v)*ρ := by rw [pow_add]; push_cast; ring
      rw [e₃]
      linarith
  · rw [hk'] at o₂ ⊢
    have o₃ := Nat.le_of_ble_eq_true o₂
    refine Mem.bound S M 56 ?_
    have h₁ : |pair (h.L+h.E) (phi1 h M) t| ≤ m := by
      have h₂ : ((norm1 (h.L+h.E) t:ℤ):ℝ) ≤ m := by exact_mod_cast t₃
      refine le_trans (pair_le fun l => ?_) h₂
      unfold phi1; split_ifs
      · exact gam_le _ _ _
      · simp
    have h₃ : ((m+r:ℕ):ℝ) ≤ ((2^(s+(2*h.s+h.F-56))*ρ:ℕ):ℝ) := by exact_mod_cast o₃
    have h₄ : |y*(2^56*2^(2*h.s+h.F-56))| ≤ (m:ℝ)+r := by
      have := abs_add_le (y*(2^56*2^(2*h.s+h.F-56))-pair (h.L+h.E) (phi1 h M) t) (pair (h.L+h.E) (phi1 h M) t)
      rw [sub_add_cancel] at this
      linarith
    show _ ≤ ((2^s*ρ:ℕ):ℝ)
    refine le_of_mul_le_mul_right ?_ hpF
    rw [←abs_of_pos hpF,←abs_mul,abs_of_pos hpF,mul_assoc]
    refine h₄.trans (le_trans (by push_cast; rfl) (h₃.trans (le_of_eq ?_)))
    push_cast; rw [pow_add]; ring
end
end W22

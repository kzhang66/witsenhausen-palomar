/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V22Op

@[expose] public section

/-! Conversion of the stored values, coefficient lists, and coarse values. -/
namespace W22
open W19 Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem cd_true {α : Type} {c : Bool} {t e : α} (h : c = true) : cd c t e = t := by subst h; rfl
theorem cd_false {α : Type} {c : Bool} {t e : α} (h : c = false) : cd c t e = e := by subst h; rfl
theorem cd_if {α : Type} (c : Bool) (t e : α) : cd c t e = if c then t else e := by cases c <;> rfl

/-- Digits `d m` at the lanes `E*(b0+m)`. -/
def slot (E b0 : ℕ) (l : List ℕ) (d : ℕ → ℤ) (s : ℕ) : ℤ := (l.map fun m => if s = E*(b0+m) then d m else 0).sum
section slots
variable {E b0 L : ℕ} {l : List ℕ} {d : ℕ → ℤ}
theorem slot_cons (m : ℕ) (s : ℕ) : slot E b0 (m::l) d s = (if s = E*(b0+m) then d m else 0)+slot E b0 l d s := by
  simp [slot]
theorem slot_sum {R : Type} [CommRing R] (w : ℕ → R) (hL : ∀ m ∈ l, E*(b0+m) < L) :
    ∑ s ∈ range L, ((slot E b0 l d s:ℤ):R)*w s = (l.map fun m => ((d m:ℤ):R)*w (E*(b0+m))).sum := by
  induction l with
  | nil => simp [slot]
  | cons m l ih =>
    simp only [slot_cons,List.map_cons,List.sum_cons]
    rw [←ih fun m hm => hL m (List.mem_cons_of_mem _ hm)]
    have h₁ : ∀ s, (((if s = E*(b0+m) then d m else 0)+slot E b0 l d s:ℤ):R)*w s =
        (if s = E*(b0+m) then ((d m:ℤ):R)*w s else 0)+((slot E b0 l d s:ℤ):R)*w s := by
      intro s
      split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl fun s _ => h₁ s,sum_add_distrib]
    congr 1
    rw [sum_ite_eq' (range L) (E*(b0+m)),if_pos (mem_range.mpr (hL m (List.mem_cons_self ..)))]
theorem slot_enc (K : ℕ) (hL : ∀ m ∈ l, E*(b0+m) < L) :
    enc K L (slot E b0 l d) = (l.map fun m => d m*2^(K*(E*(b0+m)))).sum := by
  have := slot_sum (R:=ℤ) (d:=d) (fun s => (2^K:ℤ)^s) hL
  simp only [Int.cast_id] at this
  unfold enc
  rw [this]
  congr 1
  exact List.map_congr_left fun m _ => by rw [←pow_mul]
theorem slot_pair (y : ℕ → ℝ) (hL : ∀ m ∈ l, E*(b0+m) < L) :
    pair L y (slot E b0 l d) = (l.map fun m => (d m:ℝ)*y (E*(b0+m))).sum := slot_sum y hL
theorem slot_norm (L : ℕ) : norm1 L (slot E b0 l d) ≤ (l.map fun m => |d m|).sum := by
  induction l with
  | nil => simp [slot,norm1]
  | cons m l ih =>
    have h₁ : slot E b0 (m::l) d = fun s => (if s = E*(b0+m) then d m else 0)+slot E b0 l d s := by
      funext s; exact slot_cons m s
    rw [h₁,List.map_cons,List.sum_cons]
    refine norm1_add.trans (add_le_add ?_ ih)
    unfold norm1
    have h₂ : ∀ s, |if s = E*(b0+m) then d m else 0| = if s = E*(b0+m) then |d m| else 0 := fun s => by split_ifs <;> simp
    rw [sum_congr rfl fun s _ => h₂ s,sum_ite_eq' (range L) (E*(b0+m))]
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
theorem slot_ne {s : ℕ} (hs : slot E b0 l d s ≠ 0) : ∃ m ∈ l, s = E*(b0+m) ∧ d m ≠ 0 := by
  induction l with
  | nil => exact absurd rfl hs
  | cons m l ih =>
    rw [slot_cons] at hs
    by_cases h₁ : slot E b0 l d s = 0
    · rw [h₁,add_zero] at hs
      by_cases h₂ : s = E*(b0+m)
      · rw [if_pos h₂] at hs
        exact ⟨m,List.mem_cons_self ..,h₂,hs⟩
      · exact absurd (if_neg h₂) hs
    · obtain ⟨m',h₂,h₃⟩ := ih h₁
      exact ⟨m',List.mem_cons_of_mem _ h₂,h₃⟩
theorem slot_id (hl : l.Nodup) (s : ℕ) : slot 1 0 l d s = if s ∈ l then d s else 0 := by
  induction l with
  | nil => simp [slot]
  | cons m l ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hl
    rw [slot_cons,ih h₂,one_mul,zero_add]
    by_cases h₃ : s = m
    · subst h₃; simp [h₁]
    · simp [h₃]
end slots

theorem sums_abs (l : List ℕ) (F G : ℕ → ℝ) (hl : ∀ m ∈ l, |F m-G m| ≤ 1) : |(l.map F).sum-(l.map G).sum| ≤ (l.length:ℝ) := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have h₁ := ih fun m hm => hl m (List.mem_cons_of_mem _ hm)
    have h₂ := hl m (List.mem_cons_self ..)
    have e : F m+(l.map F).sum-(G m+(l.map G).sum) = (F m-G m)+((l.map F).sum-(l.map G).sum) := by ring
    rw [e]
    push_cast
    exact (abs_add_le _ _).trans (by linarith)
theorem length_le {l : List ℕ} {n : ℕ} (h₁ : l.Nodup) (h₂ : ∀ m ∈ l, m < n) : l.length ≤ n := by
  rw [←List.toFinset_card_of_nodup h₁]
  have : l.toFinset ⊆ range n := fun m hm => mem_range.mpr (h₂ m (List.mem_toFinset.mp hm))
  simpa using card_le_card this

theorem enc_inj {k L : ℕ} {f g : ℕ → ℤ} (hf : ∀ l < L, |f l| < 2^k) (hg : ∀ l < L, |g l| < 2^k)
    (hfg : enc (k+1) L f = enc (k+1) L g) : ∀ l < L, f l = g l := by
  have h₁ := bias_eq hf
  have h₂ := bias_eq hg
  rw [hfg,h₂] at h₁
  have h₃ := encN_inj (fun s hs => toNat_lt (hg s hs) (Nat.lt_succ_self k)) (fun s hs => toNat_lt (hf s hs) (Nat.lt_succ_self k)) (by exact_mod_cast h₁)
  intro l hl
  have h₄ := h₃ l hl
  have h₅ := (abs_lt.mp (hf l hl)).1
  have h₆ := (abs_lt.mp (hg l hl)).1
  omega

/-- Old format against the new one. -/
structure FmFits (h : Sh) (f : Fm) (S : Shape) : Prop where
  K0 : f.K0 = S.F.k+1
  top0 : f.top0 = 2^(S.F.k+1)-1
  half0 : f.half0 = 2^S.F.k
  q : f.q = 56-h.s
  hq : f.hq = 2^(S.F.k-f.q)

theorem move_eq (h : Sh) (f : Fm) (U b0 : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → T) (l : List ℕ) :
    ∀ R N X Y w, move h f U b0 l k R N X Y w =
      k (R+(l.map fun m => ((U >>> (f.K0*m)) &&& f.top0) <<< (f.K0*m)).sum) (N+(l.map fun m => f.half0 <<< (f.K0*m)).sum)
        (X+(l.map fun m => (((U >>> (f.K0*m)) &&& f.top0) >>> f.q) <<< (h.KE*(b0+m))).sum) (Y+(l.map fun m => f.hq <<< (h.KE*(b0+m))).sum)
        (w+(l.map fun m => (((U >>> (f.K0*m)) &&& f.top0) >>> f.q)-f.hq+(f.hq-(((U >>> (f.K0*m)) &&& f.top0) >>> f.q))).sum) := by
  induction l with
  | nil => intro R N X Y w; rfl
  | cons m l ih =>
    intro R N X Y w
    refine (ih _ _ _ _ _).trans ?_
    simp only [List.map_cons,List.sum_cons]
    congr 1 <;> exact Nat.add_assoc _ _ _

theorem cast_sum (l : List ℕ) (F : ℕ → ℕ) : (((l.map F).sum:ℕ):ℤ) = (l.map fun m => (F m:ℤ)).sum := by
  induction l with
  | nil => rfl
  | cons m l ih => simp [ih]
theorem sum_sub (l : List ℕ) (F G : ℕ → ℤ) : (l.map F).sum-(l.map G).sum = (l.map fun m => F m-G m).sum := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [List.map_cons,List.sum_cons]; rw [←ih]; ring

/-- What the moved digits of one old number are. -/
theorem moved {S : Shape} {f' : Fm} (hf : h.Fits S.L) (hS : S.Fits) (hF : FmFits h f' S) {N : ℤ} {f : ℕ → ℤ} {w : ℕ}
    (hN : N = enc (S.F.k+1) S.L f) (hw : norm1 S.L f ≤ w) (hl : w < S.lim) {l : List ℕ} (hd : l.Nodup) (hm : ∀ m ∈ l, m < S.L)
    (b0 : ℕ) (hb : ∀ m ∈ l, h.E*(b0+m) < h.L)
    (ck : S.F.raise N+(l.map fun m => f'.half0 <<< (f'.K0*m)).sum =
      S.F.off+(l.map fun m => ((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) <<< (f'.K0*m)).sum) :
    let d : ℕ → ℤ := fun m => f m/2^f'.q
    (((l.map fun m => (((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) >>> f'.q) <<< (h.KE*(b0+m))).sum:ℕ):ℤ)-
      (((l.map fun m => f'.hq <<< (h.KE*(b0+m))).sum:ℕ):ℤ) = enc h.K h.L (slot h.E b0 l d) ∧
    norm1 h.L (slot h.E b0 l d) ≤ (((l.map fun m => (((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) >>> f'.q)-f'.hq+
      (f'.hq-(((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) >>> f'.q))).sum:ℕ):ℤ) ∧
    (∀ s < S.L, f s = if s ∈ l then f s else 0) ∧ (∀ m, d m ≠ 0 → f m ≠ 0) := by
  intro d
  have hk := hS.wide
  have hq : f'.q ≤ S.F.k := by rw [hF.q,hf.s]; omega
  have hf' : ∀ s < S.L, |f s| < 2^S.F.k := fun s hs => by
    have h₁ : (w:ℤ) < 2^S.F.k := by rw [hS.lim] at hl; exact_mod_cast hl
    exact ((norm1_digit hs).trans hw).trans_lt h₁
  have hr := hS.fmt.raised hN hf'
  have dig : ∀ m ∈ l, (S.F.raise N >>> (f'.K0*m)) &&& f'.top0 = (f m+2^S.F.k).toNat := fun m hm' => by
    rw [hr,hF.K0,hF.top0]
    exact encN_digit (u:=fun s => (f s+2^S.F.k).toNat) (fun s hs => raised_lt (hf' s hs)) (hm m hm')
  have dig' : ∀ m ∈ l, (((((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) >>> f'.q:ℕ):ℤ)) = d m+2^(S.F.k-f'.q) := fun m hm' => by
    rw [dig m hm',Nat.shiftRight_eq_div_pow]
    have h₁ := (abs_lt.mp (hf' m (hm m hm'))).1
    push_cast
    rw [Int.toNat_of_nonneg (by linarith)]
    have h₂ : (2:ℤ)^S.F.k = 2^(S.F.k-f'.q)*2^f'.q := by rw [←pow_add]; congr 1; omega
    rw [h₂,Int.add_mul_ediv_right _ _ (by positivity)]
  refine ⟨?_,?_,?_,?_⟩
  · rw [cast_sum,cast_sum,sum_sub,slot_enc h.K hb]
    congr 1
    refine List.map_congr_left fun m hm' => ?_
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_mul,dig' m hm',hF.hq,hf.KE]
    push_cast
    rw [mul_assoc h.K h.E]
    ring
  · refine (slot_norm h.L).trans (le_of_eq ?_)
    rw [cast_sum]
    congr 1
    refine List.map_congr_left fun m hm' => ?_
    have h₁ := dig' m hm'
    have h₂ : ((f'.hq:ℕ):ℤ) = 2^(S.F.k-f'.q) := by rw [hF.hq]; push_cast; rfl
    rw [←h₂] at h₁
    rw [abs_eq_max_neg]
    omega
  · have h₁ : enc (S.F.k+1) S.L f = enc (S.F.k+1) S.L (slot 1 0 l f) := by
      rw [slot_enc _ (fun m hm' => by simpa using hm m hm')]
      have h₂ : ((S.F.raise N:ℕ):ℤ) = S.F.off+N := by
        rw [hr,←bias_eq hf',←hN]
        congr 1
        rw [hS.fmt.offset,enc_cast]
        push_cast
        rfl
      have h₃ : ((S.F.raise N:ℕ):ℤ)+(((l.map fun m => f'.half0 <<< (f'.K0*m)).sum:ℕ):ℤ) =
          S.F.off+(((l.map fun m => ((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) <<< (f'.K0*m)).sum:ℕ):ℤ) := by exact_mod_cast ck
      rw [h₂,cast_sum,cast_sum] at h₃
      have h₄ : N = (l.map fun m => (((((S.F.raise N >>> (f'.K0*m)) &&& f'.top0) <<< (f'.K0*m):ℕ):ℤ))).sum-
          (l.map fun m => ((f'.half0 <<< (f'.K0*m):ℕ):ℤ)).sum := by linarith
      rw [←hN,h₄,sum_sub]
      congr 1
      refine List.map_congr_left fun m hm' => ?_
      have h₅ := (abs_lt.mp (hf' m (hm m hm'))).1
      rw [dig m hm',Nat.shiftLeft_eq,Nat.shiftLeft_eq,hF.half0,hF.K0]
      push_cast
      rw [Int.toNat_of_nonneg (by linarith),one_mul,zero_add]
      ring
    intro s hs
    have h₂ := enc_inj hf' (fun s hs => by
      rw [slot_id hd]
      split_ifs
      · exact hf' s hs
      · rw [abs_zero]; positivity) h₁ s hs
    rwa [slot_id hd] at h₂
  · intro m hm' h0
    exact hm' (by show f m/2^f'.q = 0; rw [h0]; simp)

theorem nosub (hf : h.Fits L₀) {u w z P N : ℕ} {a b c : ℕ → ℤ} (hl : u+w+z < h.lim) (na : norm1 h.L a ≤ u) (nb : norm1 h.L b ≤ w)
    (nc : norm1 h.L c ≤ z) (hP : (P:ℤ)-N = enc h.K h.L (fun l => a l+b l+c l)) :
    ((h.O+P-N:ℕ):ℤ) = (h.O:ℤ)+enc h.K h.L (fun l => a l+b l+c l) := by
  have h₁ : ∀ l < h.L, |a l+b l+c l| < 2^h.k := by
    intro l hl'
    have h₁ := norm1_digit (f:=a) hl'
    have h₂ := norm1_digit (f:=b) hl'
    have h₃ := norm1_digit (f:=c) hl'
    have h₄ := abs_add_three (a l) (b l) (c l)
    have h₅ : ((u+w+z:ℕ):ℤ) < ((h.lim:ℕ):ℤ) := by exact_mod_cast hl
    have h₆ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    rw [hf.lim] at h₅
    push_cast at h₅
    linarith
  have h₂ := bias_eq h₁
  rw [←hf.K,←hf.O] at h₂
  have h₃ : (0:ℤ) ≤ h.O+enc h.K h.L (fun l => a l+b l+c l) := by rw [h₂]; positivity
  omega

theorem gam_b (h : Sh) (M : Marks L₀) {m : ℕ} (hE : 0 < h.E) (hm : m < h.nb) (σ : ℝ) : lane h M σ (h.E*(1+m)) = M.μ m := by
  unfold lane
  have h₁ := dm (e:=0) (b:=1+m) hE
  rw [add_zero] at h₁
  rw [h₁.1,h₁.2,pow_zero,one_mul]
  unfold gam
  rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
theorem gam_c (h : Sh) (M : Marks L₀) {m : ℕ} (hE : 0 < h.E) (σ : ℝ) : lane h M σ (h.E*(h.nb.succ+m)) = M.ν m := by
  unfold lane
  have h₁ := dm (e:=0) (b:=h.nb.succ+m) hE
  rw [add_zero] at h₁
  rw [h₁.1,h₁.2,pow_zero,one_mul]
  unfold gam
  rw [if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

theorem one_lane (hf : h.Fits L₀) (a : ℤ) : let f : ℕ → ℤ := fun l => if l = 0 then a else 0
    enc h.K h.L f = a ∧ norm1 h.L f = |a| ∧ (∀ l, f l ≠ 0 → h.pa l) ∧ ∀ (M : Marks L₀) σ, pair h.L (lane h M σ) f = a := by
  intro f
  have hL : 0 ∈ range h.L := mem_range.mpr (lt_of_lt_of_le hf.E_pos hf.E_le)
  refine ⟨?_,?_,fun l hl => ?_,fun M σ => ?_⟩
  · unfold enc
    rw [sum_eq_single 0 (fun l _ hl => by simp [f,hl]) fun hn => absurd hL hn]
    simp [f]
  · unfold norm1
    rw [sum_eq_single 0 (fun l _ hl => by simp [f,hl]) fun hn => absurd hL hn]
    simp [f]
  · have : l = 0 := by by_contra hn; exact hl (if_neg hn)
    subst this
    exact ⟨hf.E_pos,by simp⟩
  · unfold pair
    rw [sum_eq_single 0 (fun l _ hl => by simp [f,hl]) fun hn => absurd hL hn,lane_zero]
    simp [f]

theorem floor_int (a : ℤ) (q : ℕ) : |(a:ℝ)/2^q-((a/2^q:ℤ):ℝ)| ≤ 1 := floor_err a q
theorem pair_ite {L : ℕ} {y : ℕ → ℝ} {f : ℕ → ℤ} {l : List ℕ} (hd : l.Nodup) (hm : ∀ m ∈ l, m < L)
    (hs : ∀ s < L, f s = if s ∈ l then f s else 0) : pair L y f = (l.map fun m => (f m:ℝ)*y m).sum := by
  have h₁ : pair L y f = pair L y (slot 1 0 l f) := by
    unfold pair
    refine sum_congr rfl fun s hs' => ?_
    rw [slot_id hd,←hs s (mem_range.mp hs')]
  rw [h₁,slot_pair y (fun m hm' => by simpa using hm m hm')]
  simp

theorem ofQ_ok {S : Shape} {M : Marks S.L} {f : Fm} (hf : h.Fits S.L) (hnb : h.nb ≠ 0) (hS : S.Fits) (hF : FmFits h f S) {x : ℝ} {A : Q}
    (hA : Mem S M 56 x A) : In h M σ (fun _ => x) (ofQ h f S A) := by
  unfold ofQ
  cases hc : (Nat.blt A.w S.lim && Nat.blt A.z S.lim)
  · trivial
  rw [Bool.and_eq_true] at hc
  have hw : A.w < S.lim := Nat.le_of_ble_eq_true hc.1
  have hz : A.z < S.lim := Nat.le_of_ble_eq_true hc.2
  obtain ⟨φ,γ,hon,hb,hc',nf,ng,hx⟩ := hA.ex
  have hnc : h.nc = S.L := hf.room.resolve_left hnb
  have mL : ∀ m ∈ h.marks, m < S.L := fun m hm => by have := hf.marks m hm; have := hf.nbc; omega
  have pL : ∀ m ∈ h.prs, m < S.L := fun m hm => by have := hf.prs m hm; omega
  have hE := hf.E_pos
  have mb : ∀ m ∈ h.marks, h.E*(1+m) < h.L := fun m hm => by
    rw [hf.L]; exact Nat.mul_lt_mul_of_pos_left (by have := hf.marks m hm; omega) hE
  have pb : ∀ m ∈ h.prs, h.E*(h.nb.succ+m) < h.L := fun m hm => by
    rw [hf.L]; exact Nat.mul_lt_mul_of_pos_left (by have := hf.prs m hm; omega) hE
  show In h M σ (fun _ => x) (ofQ2 h f S.F.off (raiseL S.F A.b) (raiseL S.F A.c) A.r A.a)
  rw [raiseL_eq,raiseL_eq]
  unfold ofQ2
  rw [move_eq]
  cases ck₁ : Nat.beq (Nat.add (S.F.raise A.b) (0+(h.marks.map fun m => f.half0 <<< (f.K0*m)).sum))
      (Nat.add S.F.off (0+(h.marks.map fun m => ((S.F.raise A.b >>> (f.K0*m)) &&& f.top0) <<< (f.K0*m)).sum))
  · trivial
  show In h M σ (fun _ => x) (move h f (S.F.raise A.c) (Nat.succ h.nb) h.prs _ 0 0 _ _ 0)
  rw [move_eq]
  cases ck₂ : Nat.beq (Nat.add (S.F.raise A.c) (0+(h.prs.map fun m => f.half0 <<< (f.K0*m)).sum))
      (Nat.add S.F.off (0+(h.prs.map fun m => ((S.F.raise A.c >>> (f.K0*m)) &&& f.top0) <<< (f.K0*m)).sum))
  · trivial
  have ck₁' := Nat.eq_of_beq_eq_true ck₁
  have ck₂' := Nat.eq_of_beq_eq_true ck₂
  simp only [zero_add,Nat.add_eq] at ck₁' ck₂'
  obtain ⟨a₁,a₂,a₃,a₄⟩ := moved hf hS hF hb nf hw hf.nodup mL 1 mb ck₁'
  obtain ⟨b₁,b₂,b₃,b₄⟩ := moved hf hS hF hc' ng hz hf.nodup' pL h.nb.succ pb ck₂'
  set X₁ := (h.marks.map fun m => (((S.F.raise A.b >>> (f.K0*m)) &&& f.top0) >>> f.q) <<< (h.KE*(1+m))).sum
  set Y₁ := (h.marks.map fun m => f.hq <<< (h.KE*(1+m))).sum
  set X₂ := (h.prs.map fun m => (((S.F.raise A.c >>> (f.K0*m)) &&& f.top0) >>> f.q) <<< (h.KE*(h.nb.succ+m))).sum
  set Y₂ := (h.prs.map fun m => f.hq <<< (h.KE*(h.nb.succ+m))).sum
  set w := (h.marks.map fun m => (((S.F.raise A.b >>> (f.K0*m)) &&& f.top0) >>> f.q)-f.hq+
      (f.hq-(((S.F.raise A.b >>> (f.K0*m)) &&& f.top0) >>> f.q))).sum
  set z := (h.prs.map fun m => (((S.F.raise A.c >>> (f.K0*m)) &&& f.top0) >>> f.q)-f.hq+
      (f.hq-(((S.F.raise A.c >>> (f.K0*m)) &&& f.top0) >>> f.q))).sum
  have key : ∀ (P N u : ℕ), (P:ℤ)-N = (X₁:ℤ)+X₂-(Y₁+Y₂)+A.a/2^f.q → |A.a/2^f.q| = (u:ℤ) →
      In h M σ (fun _ => x) (chk h (h.O+P-N) u (0+w) (0+z) ((A.r >>> f.q)+1+h.cnt)) := by
    intro P N u hPN hu
    rw [zero_add,zero_add]
    obtain ⟨o₁,o₂,o₃,o₄⟩ := one_lane hf (A.a/2^f.q)
    refine chk_ok fun hlim => ⟨hlim,_,_,_,o₃,fun l hl => ?_,fun l hl => ?_,nosub hf hlim (o₂.le.trans hu.le) a₂ b₂ ?_,o₂.le.trans hu.le,a₂,b₂,fun i => ?_⟩
    · obtain ⟨m,hm,rfl,hm'⟩ := slot_ne hl
      have h₁ := hf.marks m hm
      have h₂ := dm (e:=0) (b:=1+m) hE
      rw [add_zero] at h₂
      refine ⟨⟨⟨Nat.le_mul_of_pos_right _ (by omega),Nat.mul_lt_mul_of_pos_left (by omega) hE⟩,by rw [h₂.2]; exact Nat.zero_le _⟩,fun _ _ => ?_⟩
      rw [h₂.1,Nat.add_sub_cancel_left]
      exact ⟨hon m (a₄ m hm'),hm⟩
    · obtain ⟨m,hm,rfl,hm'⟩ := slot_ne hl
      have h₂ := dm (e:=0) (b:=h.nb.succ+m) hE
      rw [add_zero] at h₂
      exact ⟨pb m hm,Nat.mul_le_mul_left _ (by omega),by rw [h₂.2]; exact Nat.zero_le _⟩
    · rw [←enc_add h.K h.L (fun l => _+_),←enc_add,o₁,←a₁,←b₁,hPN]
      ring
    · rw [o₄,slot_pair _ mb,slot_pair _ pb]
      have g₁ : (h.marks.map fun m => ((φ m/2^f.q:ℤ):ℝ)*lane h M (σ i) (h.E*(1+m))).sum = (h.marks.map fun m => ((φ m/2^f.q:ℤ):ℝ)*M.μ m).sum := by
        congr 1
        exact List.map_congr_left fun m hm => by rw [gam_b h M hE (hf.marks m hm)]
      have g₂ : (h.prs.map fun m => ((γ m/2^f.q:ℤ):ℝ)*lane h M (σ i) (h.E*(h.nb.succ+m))).sum = (h.prs.map fun m => ((γ m/2^f.q:ℤ):ℝ)*M.ν m).sum := by
        congr 1
        exact List.map_congr_left fun m hm => by rw [gam_c h M hE]
      rw [g₁,g₂]
      have hp : (0:ℝ) < 2^f.q := by positivity
      have d₁ := sums_abs h.marks (fun m => (φ m:ℝ)*M.μ m/2^f.q) (fun m => ((φ m/2^f.q:ℤ):ℝ)*M.μ m) fun m _ => by
        have e : (φ m:ℝ)*M.μ m/2^f.q-((φ m/2^f.q:ℤ):ℝ)*M.μ m = ((φ m:ℝ)/2^f.q-((φ m/2^f.q:ℤ):ℝ))*M.μ m := by ring
        rw [e,abs_mul]
        exact mul_le_one₀ (floor_int _ _) (abs_nonneg _) (M.μ_le m)
      have d₂ := sums_abs h.prs (fun m => (γ m:ℝ)*M.ν m/2^f.q) (fun m => ((γ m/2^f.q:ℤ):ℝ)*M.ν m) fun m _ => by
        have e : (γ m:ℝ)*M.ν m/2^f.q-((γ m/2^f.q:ℤ):ℝ)*M.ν m = ((γ m:ℝ)/2^f.q-((γ m/2^f.q:ℤ):ℝ))*M.ν m := by ring
        rw [e,abs_mul]
        exact mul_le_one₀ (floor_int _ _) (abs_nonneg _) (M.ν_le m)
      have l₁ : (h.marks.length:ℝ) ≤ h.nb := by exact_mod_cast length_le hf.nodup hf.marks
      have l₂ : (h.prs.length:ℝ) ≤ h.nc := by exact_mod_cast length_le hf.nodup' hf.prs
      have l₃ : (1:ℝ)+h.nb+h.nc ≤ h.cnt := by exact_mod_cast hf.cnt
      have d₃ := floor_int A.a f.q
      have p₁ := pair_ite (y:=M.μ) hf.nodup mL a₃
      have p₂ := pair_ite (y:=M.ν) hf.nodup' pL b₃
      rw [p₁,p₂] at hx
      have hx' : |x*2^h.s-((A.a:ℝ)/2^f.q+(h.marks.map fun m => (φ m:ℝ)*M.μ m/2^f.q).sum+(h.prs.map fun m => (γ m:ℝ)*M.ν m/2^f.q).sum)| ≤
          ((A.r >>> f.q:ℕ):ℝ)+1 := by
        have e₁ : ∀ (l : List ℕ) (F : ℕ → ℝ), (l.map fun m => F m/2^f.q).sum = (l.map F).sum/2^f.q := fun l F => by
          induction l with
          | nil => simp
          | cons m l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
        have e₂ : (2:ℝ)^56 = 2^h.s*2^f.q := by rw [←pow_add,hF.q,hf.s]
        have e₃ : x*2^h.s-((A.a:ℝ)/2^f.q+(h.marks.map fun m => (φ m:ℝ)*M.μ m/2^f.q).sum+(h.prs.map fun m => (γ m:ℝ)*M.ν m/2^f.q).sum) =
            (x*2^56-(A.a+(h.marks.map fun m => (φ m:ℝ)*M.μ m).sum+(h.prs.map fun m => (γ m:ℝ)*M.ν m).sum))/2^f.q := by
          rw [e₁ h.marks (fun m => (φ m:ℝ)*M.μ m),e₁ h.prs (fun m => (γ m:ℝ)*M.ν m),e₂]
          field_simp
          (try ring)
        rw [e₃,abs_div,abs_of_pos hp]
        exact ((div_le_div_iff_of_pos_right hp).mpr hx).trans (shift_nat _ _)
      push_cast
      rw [abs_le] at *
      constructor <;> linarith [d₁.1,d₁.2,d₂.1,d₂.2,d₃.1,d₃.2,hx'.1,hx'.2]
  cases hv : A.a with
  | ofNat a =>
    refine key (0+X₁+X₂+(a >>> f.q)) (0+Y₁+Y₂) (a >>> f.q) ?_ ?_
    · rw [hv,Nat.shiftRight_eq_div_pow]
      push_cast
      simp only [Int.ofNat_eq_coe]
      ring
    · rw [hv,Nat.shiftRight_eq_div_pow]
      push_cast
      simp only [Int.ofNat_eq_coe]
      exact abs_of_nonneg (by positivity)
  | negSucc a =>
    have e : (Int.negSucc a)/2^f.q = -(((a >>> f.q:ℕ):ℤ)+1) := by
      rw [Int.negSucc_ediv _ (by positivity),Nat.shiftRight_eq_div_pow]
      push_cast
      rfl
    refine key (0+X₁+X₂) (0+Y₁+Y₂+(a >>> f.q+1)) (a >>> f.q+1) ?_ ?_
    · rw [hv,e]
      push_cast
      ring
    · rw [hv,e,abs_neg,abs_of_nonneg (by positivity)]
      push_cast
      rfl
end W22

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWInl
public import WitsBenchmark.PracFarBatch
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The two tests of family PracFar in natural numbers. The three one-variable tables (`ceilH`, `floorH`, `density`) are evaluated
once and packed; the four products of a cell are reduced to one difference `X-Y`. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Far
open Wits.Gaussian.Local Wits.Gaussian.Local.Low.Far Wits.Gaussian.Local.Numbers
open BW
noncomputable section
theorem frc {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
/-! packed tables: entry `i` in the bits `256 i ... 256 i + 255` -/
def tab (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (Nat.shiftLeft (f i) (Nat.mul 256 i))) n
def at' (T i : Nat) : Nat := raw% (T >>> (256*i)) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639935
theorem dv (a b : Nat) : Nat.div a b = a/b := rfl
def okT (T : Nat) (f : Nat → Nat) (n : Nat) : Bool := all (fun i => Nat.beq (at' T i) (f i)) 0 n
theorem okT_of {T n : Nat} {f : Nat → Nat} (h : okT T f n = true) {i : Nat} (hi : i < n) : at' T i = f i := by
  have := (all_iff _ _ _).mp h i hi
  rw [Nat.zero_add] at this
  exact Nat.eq_of_beq_eq_true this
def S₀ : Nat := 200000000
/-- the vertex, shifted by `S₀` -/
def vr (j g : Nat) : Nat := pick (Nat.ble g 1600)
  (pick (Nat.ble 1600 g) S₀ (force (raw% 1600-g) fun a => raw% 2*S₀-(800000*j+S₀*a-127600000)/a))
  (force (raw% g-1600) fun a => raw% (800000*j+S₀*a-127600000)/a)
theorem vr_eq {j g : Nat} (hj : j < 320) : (400000*(((j:Int)-160)+((j:Int)-159)))/((g:Int)-1600) = (vr j g : Int)-S₀ := by
  unfold vr
  simp only [pick_ble,frc,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,dv]
  have key : ∀ a : Nat, 0 < a → (400000*(((j:Int)-160)+((j:Int)-159)))/(a:Int) = (((800000*j+S₀*a-127600000)/a : Nat) : Int)-S₀ ∧ (800000*j+S₀*a-127600000)/a ≤ 2*S₀ := fun a ha => by
    have h₁ : 127600000 ≤ S₀*a := by unfold S₀; omega
    constructor
    · rw [Int.natCast_ediv,Nat.cast_sub (by omega)]
      push_cast
      have : (800000*(j:Int)+(S₀:Int)*a-127600000) = 400000*(((j:Int)-160)+((j:Int)-159))+(S₀:Int)*a := by ring
      rw [this,Int.add_mul_ediv_right _ _ (by omega)]; ring
    · apply Nat.div_le_of_le_mul
      have : a*(2*S₀) = S₀*a+S₀*a := by ring
      omega
  split
  · split
    · have : g = 1600 := by omega
      subst this; simp
    · obtain ⟨a,ha⟩ : ∃ a, 1600 = g+a := ⟨1600-g,by omega⟩
      have h := key a (by omega)
      have e : (g:Int)-1600 = -(a:Int) := by omega
      have e' : 1600-g = a := by omega
      rw [e,Int.ediv_neg,h.1,e',Nat.cast_sub h.2]; push_cast; ring
  · obtain ⟨a,ha⟩ : ∃ a, g = 1600+a := ⟨g-1600,by omega⟩
    have h := key a (by omega)
    have e : (g:Int)-1600 = (a:Int) := by omega
    have e' : g-1600 = a := by omega
    rw [e,e',h.1]
def s₅ : Nat := 1600000000000
/-- `X` and `Y` of one endpoint: `y`, vertex `P` shifted -/
def xx (j g y P : Nat) : Nat := force (raw% (y-S₀)+(S₀-y)) fun u => raw% s₅+(g-1600)*(u*u)+1600000*(pick (Nat.ble S₀ y) (raw% 159-j) (raw% j-160))*u
def yy (j g y P : Nat) : Nat := force (raw% (y-S₀)+(S₀-y)) fun u => force (raw% (y-P)+(P-y)) fun d => raw% (g-1600)*(d*d)+(1600-g)*(u*u)+1600000*(pick (Nat.ble S₀ y) (raw% j-159) (raw% 160-j))*u
theorem half_eq (j g y P : Nat) : min (val ((g:Int)-1600) ((P:Int)-S₀) ((y:Int)-S₀) ((j:Int)-160)) (val ((g:Int)-1600) ((P:Int)-S₀) ((y:Int)-S₀) ((j:Int)-159)) = (xx j g y P : Int)-yy j g y P := by
  have hs : (5*Low.Far.scale : Int) = (s₅ : Int) := by unfold Low.Far.scale s₅; norm_num
  have hd : ((((y-P)+(P-y) : Nat) : Int))^2 = ((y:Int)-P)^2 := by
    rcases le_total y P with h|h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h; simp
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h; simp
  have hA : ∀ u : Int, (if 0 ≤ (g:Int)-1600 then ((g:Int)-1600)*((P:Int)-S₀)*(2*((y:Int)-S₀)-((P:Int)-S₀)) else ((g:Int)-1600)*((y:Int)-S₀)^2) = (((g-1600 : Nat) : Int))*((y:Int)-S₀)^2-(((g-1600 : Nat) : Int))*((y:Int)-P)^2-(((1600-g : Nat) : Int))*((y:Int)-S₀)^2 := fun u => by
    split
    · have h₁ : ((g-1600 : Nat) : Int) = (g:Int)-1600 := by omega
      have h₂ : ((1600-g : Nat) : Int) = 0 := by omega
      rw [h₁,h₂]; ring
    · have h₁ : ((g-1600 : Nat) : Int) = 0 := by omega
      have h₂ : ((1600-g : Nat) : Int) = 1600-(g:Int) := by omega
      rw [h₁,h₂]; ring
  unfold val xx yy
  simp only [frc,pick_ble,hs,hA 0,Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
  rw [← hd]
  generalize (y-P)+(P-y) = d
  generalize g-1600 = a
  generalize 1600-g = b
  generalize s₅ = s
  by_cases h : S₀ ≤ y
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    have e₁ : ((S₀+u : Nat) : Int)-S₀ = u := by push_cast; ring
    have e₂ : (S₀+u-S₀)+(S₀-(S₀+u)) = u := by omega
    have e₃ : ((159-j : Nat) : Int) = ((j-159 : Nat) : Int)-((j:Int)-159) := by omega
    rw [e₁,e₂,if_pos h,if_pos h,min_eq_right (by nlinarith)]
    push_cast [e₃]; ring
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    have e₁ : (y:Int)-S₀ = -u := by omega
    have e₂ : (y-S₀)+(S₀-y) = u := by omega
    have e₃ : ((160-j : Nat) : Int) = ((j-160 : Nat) : Int)-((j:Int)-160) := by omega
    rw [e₁,e₂,if_neg h,if_neg h,min_eq_left (by nlinarith)]
    push_cast [e₃]; ring
def gp (j : Nat) : Nat := raw% (j-160)+(159-j)
def wp (j : Nat) : Nat := raw% (j-159)+(160-j)
theorem gp_eq (j : Nat) : gap j = gp j := by unfold gap edge gp; show min (Int.natAbs ((j:Int)-160)) (Int.natAbs (((j+1 : Nat):Int)-160)) = (j-160)+(159-j); omega
theorem wp_eq (j : Nat) : weight j = density (wp j) := by unfold weight edge wp; congr 1; show max (Int.natAbs ((j:Int)-160)) (Int.natAbs (((j+1 : Nat):Int)-160)) = (j-159)+(160-j); omega
/-- the two differences of a cell -/
def cel {α : Type} (F C i j : Nat) (κ : Nat → Nat → Nat → Nat → α) : α := force (raw% i+j) fun k => force (gp j) fun h =>
  pick (both (Nat.ble 102 k) (Nat.ble k 298))
    (force (raw% h*h) fun g => force (raw% (at' F (58-(58-(k-102))))+250*(i+1)) fun B => force (raw% (S₀+at' C ((k+2)-160))-250*i) fun t => force (raw% S₀-B) fun b =>
      force (vr j g) fun r => force (raw% t-(t-r)) fun q => force (raw% b+(q-b)) fun P => pick (Nat.ble B S₀) (κ (xx j g b P) (yy j g b P) (xx j g t P) (yy j g t P)) (κ 0 1 0 1))
    (force (pick (Nat.ble 80 h) 745600000000 377600000000) fun c => κ c 0 c 0)
def ceY (_ _ _ _ : Nat) : Bool := true
def cK (x y x' y' : Nat) : Bool := both (Nat.ble y x) (Nat.ble y' x')
def cV (x y x' y' : Nat) : Nat := force (raw% x-y) fun a => raw% a-(a-(x'-y'))
def Sm (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i)) n
theorem tab_eq {f : Nat → Int} {g : Nat → Nat} (n : Nat) (h : ∀ i < n, f i = (g i : Int)) : tabSum f n = (Sm g n : Int) := by
  unfold tabSum
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih fun i hi => h i (by omega)]
    show (Sm g n : Int)+(f n+0) = ((Sm g n+g n : Nat) : Int)
    rw [h n (by omega)]; push_cast; ring
theorem cel_spec {α : Type} {F C i j : Nat} (hi : i ≤ 200) (hj : j < 320) (hF : ∀ n < 59, at' F n = floorH n) (hC : ∀ n < 141, at' C n = ceilH n) :
    ∃ x y x' y' : Nat, (∀ κ : Nat → Nat → Nat → Nat → α, cel F C i j κ = κ x y x' y') ∧ (cK x y x' y' = true → gain i j = min ((x:Int)-y) ((x':Int)-y')) := by
  unfold cel
  simp only [frc]
  by_cases h : 102 ≤ i+j ∧ i+j ≤ 298
  · have hb : both (Nat.ble 102 (Nat.add i j)) (Nat.ble (Nat.add i j) 298) = true := both_iff.mpr ⟨ble_iff.mpr h.1,ble_iff.mpr h.2⟩
    rw [hb]
    generalize hB : Nat.add (at' F (Nat.sub 58 (Nat.sub 58 (Nat.sub (Nat.add i j) 102)))) (Nat.mul 250 (Nat.add i 1)) = B
    generalize ht : Nat.sub (Nat.add S₀ (at' C (Nat.sub (Nat.add (Nat.add i j) 2) 160))) (Nat.mul 250 i) = t
    generalize hg : Nat.mul (gp j) (gp j) = g
    generalize hP : Nat.add (Nat.sub S₀ B) (Nat.sub (Nat.sub t (Nat.sub t (vr j g))) (Nat.sub S₀ B)) = P
    by_cases hS : B ≤ S₀
    · refine ⟨_,_,_,_,fun κ => by rw [ble_iff.mpr hS]; rfl,fun _ => ?_⟩
      have g₁ : coeff j = (g:Int)-1600 := by
        unfold coeff; rw [gp_eq,← hg]; show ((gp j^2 : Nat) : Int)-1600 = ((gp j*gp j : Nat) : Int)-1600; rw [Nat.pow_two]
      have b₁ : bottom i j = ((S₀-B : Nat) : Int)-S₀ := by
        have e : min 58 ((i+j)-102) = 58-(58-((i+j)-102)) := by omega
        have := hF (58-(58-((i+j)-102))) (by omega)
        unfold bottom
        rw [e,← this]
        simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at hB
        show -((at' F (58-(58-((i+j)-102))) : Nat) : Int)-((250*(i+1) : Nat) : Int) = _
        omega
      have t₁ : top i j = (t:Int)-S₀ := by
        have := hC ((i+j+2)-160) (by omega)
        unfold top
        rw [← this]
        simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at ht
        show ((at' C ((i+j+2)-160) : Nat) : Int)-((250*i : Nat) : Int) = _
        unfold S₀ at *
        omega
      have e₁ : edge j = (j:Int)-160 := rfl
      have e₂ : edge (j+1) = (j:Int)-159 := by show ((j+1 : Nat) : Int)-160 = _; push_cast; ring
      have p₁ : vertex i j = (P:Int)-S₀ := by
        unfold vertex
        rw [b₁,t₁,g₁,e₁,e₂,vr_eq hj,← hP]
        simp only [Nat.add_eq,Nat.sub_eq]
        omega
      have r₁ : gain i j = raw i j := by unfold gain; rw [if_neg (by omega)]
      rw [r₁]
      unfold raw
      simp only [g₁,p₁,b₁,t₁,e₁,e₂]
      rw [half_eq,half_eq]
      rfl
    · refine ⟨0,1,0,1,fun κ => by rw [show Nat.ble B S₀ = false from by rw [Bool.eq_false_iff]; exact fun h => hS (ble_iff.mp h)]; rfl,fun h => absurd h (by decide)⟩
  · have hb : both (Nat.ble 102 (Nat.add i j)) (Nat.ble (Nat.add i j) 298) = false := by
      rw [Bool.eq_false_iff]; intro h'; exact h ⟨ble_iff.mp (both_iff.mp h').1,ble_iff.mp (both_iff.mp h').2⟩
    rw [hb]
    refine ⟨_,_,_,_,fun κ => rfl,fun _ => ?_⟩
    unfold gain
    rw [if_pos (by omega),gp_eq,pick_ble]
    split <;> norm_num
def bT (F C D i : Nat) : Bool := both (Nat.ble i 200) (both (all (fun j => cel F C i j cK) 0 320)
  (Nat.ble (raw% 1+4031600000*320000000000) (Sm (fun j => raw% cel F C i j cV*at' D (wp j)) 320)))
theorem bT_ok {F C D i : Nat} (hF : ∀ n < 59, at' F n = floorH n) (hC : ∀ n < 141, at' C n = ceilH n) (hD : ∀ n < 161, at' D n = density n) (h : bT F C D i = true) : bendOk i = true := by
  have h' := both_iff.mp h
  have hi := ble_iff.mp h'.1
  have h₂ := both_iff.mp h'.2
  have hk : ∀ j < 320, 0 ≤ gain i j ∧ max 0 (gain i j) = ((cel F C i j cV : Nat) : Int) := fun j hj => by
    have a := (all_iff _ _ _).mp h₂.1 j hj
    rw [Nat.zero_add] at a
    obtain ⟨x,y,x',y',e,s⟩ := cel_spec (α := Bool) (F := F) (C := C) hi hj hF hC
    obtain ⟨u,v,u',v',e',s'⟩ := cel_spec (α := Nat) (F := F) (C := C) hi hj hF hC
    obtain ⟨p,q,p',q',e₂,_⟩ := cel_spec (α := Nat×Nat×Nat×Nat) (F := F) (C := C) hi hj hF hC
    have hc : cel F C i j (fun a b c d => cK a b c d) = cK x y x' y' := e _
    have key : ∀ {α β : Type} (f : α → β) (κ : Nat → Nat → Nat → Nat → α), f (cel F C i j κ) = cel F C i j (fun a b c d => f (κ a b c d)) := by
      intro α β f κ
      unfold cel
      simp only [frc]
      cases both (Nat.ble 102 (Nat.add i j)) (Nat.ble (Nat.add i j) 298)
      · rfl
      · show f (pick _ _ _) = pick _ _ _
        cases Nat.ble (Nat.add (at' F (Nat.sub 58 (Nat.sub 58 (Nat.sub (Nat.add i j) 102)))) (Nat.mul 250 (Nat.add i 1))) S₀ <;> rfl
    have k₁ : cK u v u' v' = true := by
      have t₁ := key (fun z : Nat×Nat×Nat×Nat => cK z.1 z.2.1 z.2.2.1 z.2.2.2) (fun a b c d => (a,b,c,d))
      have t₂ := key (fun z : Nat×Nat×Nat×Nat => z.1) (fun a b c d => (a,b,c,d))
      have t₃ := key (fun z : Nat×Nat×Nat×Nat => z.2.1) (fun a b c d => (a,b,c,d))
      have t₄ := key (fun z : Nat×Nat×Nat×Nat => z.2.2.1) (fun a b c d => (a,b,c,d))
      have t₅ := key (fun z : Nat×Nat×Nat×Nat => z.2.2.2) (fun a b c d => (a,b,c,d))
      rw [e₂] at t₁ t₂ t₃ t₄ t₅
      rw [e'] at t₂ t₃ t₄ t₅
      (try dsimp only at t₁ t₂ t₃ t₄ t₅)
      rw [t₂,t₃,t₄,t₅] at t₁
      exact t₁.trans a
    have g := s' k₁
    have w := both_iff.mp k₁
    have w₁ := ble_iff.mp w.1
    have w₂ := ble_iff.mp w.2
    rw [e',g]
    unfold cV
    rw [frc]
    simp only [Nat.sub_eq]
    omega
  have hs : tabSum (bendCell i) 320 = (Sm (fun j => Nat.mul (cel F C i j cV) (at' D (wp j))) 320 : Int) := tab_eq 320 fun j hj => by
    unfold bendCell
    have hw : wp j < 161 := by unfold wp; simp only [Nat.add_eq,Nat.sub_eq]; omega
    rw [(hk j hj).2,wp_eq,← hD _ hw]
    show _ = ((_*_ : Nat) : Int)
    push_cast; rfl
  unfold bendOk
  rw [Bool.and_eq_true]
  constructor
  · unfold bendPass
    apply decide_eq_true
    rw [hs]
    have := ble_iff.mp h₂.2
    generalize Sm _ 320 = z at *
    unfold Low.Far.scale
    simp only [Nat.mul_eq,Nat.add_eq] at this
    omega
  · rw [List.all_eq_true]
    intro j hj
    exact decide_eq_true (hk j (List.mem_range.mp hj)).1
def rC (C D i j : Nat) : Nat := force (raw% i+j) fun k => pick (Nat.ble k 298) (raw% Nat.pow (250*i-at' C ((k+2)-160)) 2*at' D (wp j)) 0
def rT (C D i : Nat) : Bool := both (Nat.ble i 200) (Nat.ble (raw% 1+(22000000000000000+2500000000000*(i+1)*(459-i))) (Sm (rC C D i) 320))
theorem rT_ok {C D i : Nat} (hC : ∀ n < 141, at' C n = ceilH n) (hD : ∀ n < 161, at' D n = density n) (h : rT C D i = true) : riskPass i = true := by
  have h' := both_iff.mp h
  have hi := ble_iff.mp h'.1
  have h₂ := ble_iff.mp h'.2
  have hs : tabSum (riskCell i) 320 = (Sm (rC C D i) 320 : Int) := tab_eq 320 fun j hj => by
    unfold riskCell rC
    rw [frc,pick_ble]
    simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq]
    by_cases hk : i+j ≤ 298
    · have hw : wp j < 161 := by unfold wp; simp only [Nat.add_eq,Nat.sub_eq]; omega
      rw [if_pos (by omega),if_pos hk,wp_eq,← hD _ hw,hC _ (by omega)]
      have : max 0 (Int.ofNat (250*i)-Int.ofNat (ceilH ((i+j+2)-160))) = ((250*i-ceilH ((i+j+2)-160) : Nat) : Int) := by
        show max 0 (((250*i : Nat) : Int)-((ceilH ((i+j+2)-160) : Nat) : Int)) = _
        omega
      rw [this,Nat.cast_mul,Nat.cast_pow]; rfl
    · rw [if_neg (by omega),if_neg hk]; rfl
  unfold riskPass
  apply decide_eq_true
  rw [hs]
  generalize Sm _ 320 = z at *
  unfold riskTarget
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at h₂
  have e : (460:Int)-Int.ofNat (i+1) = ((459-i : Nat) : Int) := by show (460:Int)-((i+1 : Nat) : Int) = _; omega
  rw [e]
  show (22000000000000000:Int)+2500000000000*((i+1 : Nat) : Int)*((459-i : Nat) : Int) < (z:Int)
  have : (1+(22000000000000000+2500000000000*(i+1)*(459-i)) : Nat) ≤ z := h₂
  exact_mod_cast (by omega : (22000000000000000+2500000000000*(i+1)*(459-i) : Nat) < z)
/-- all rows with one set of tables -/
def whole (a b : Nat) : Bool := force (tab floorH 59) fun F => force (tab ceilH 141) fun C => force (tab density 161) fun D =>
  both (both (okT F floorH 59) (both (okT C ceilH 141) (okT D density 161))) (both (all (bT F C D) 0 a) (all (rT C D) a b))
theorem whole_ok {a b : Nat} (h : whole a b = true) : (∀ i < a, bendOk i = true) ∧ ∀ i < b, riskPass (a+i) = true := by
  unfold whole at h
  rw [frc,frc,frc] at h
  have h₁ := both_iff.mp h
  have h₂ := both_iff.mp h₁.1
  have h₃ := both_iff.mp h₂.2
  have h₄ := both_iff.mp h₁.2
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · have := (all_iff _ _ _).mp h₄.1 i hi
    rw [Nat.zero_add] at this
    exact bT_ok (fun n hn => okT_of h₂.1 hn) (fun n hn => okT_of h₃.1 hn) (fun n hn => okT_of h₃.2 hn) this
  · exact rT_ok (fun n hn => okT_of h₃.1 hn) (fun n hn => okT_of h₃.2 hn) ((all_iff _ _ _).mp h₄.2 i hi)
theorem chunk_of {f : Nat → Bool} {s n : Nat} (h : ∀ i, s ≤ i → i < s+n → f i = true) : chunk f s n = true := by
  unfold chunk
  rw [List.all_eq_true]
  intro i hi
  have := List.mem_range.mp hi
  exact h _ (by omega) (by omega)
end
end BW.Far

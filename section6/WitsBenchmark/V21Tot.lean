/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V21Fit

@[expose] public section

/-! Sums over the blocks of a segment. -/
namespace W21
open W19 W19.Cube Finset
set_option autoImplicit false

theorem headD_getD {α : Type} (A : List α) (d : α) : A.headD d = A.getD 0 d := by cases A <;> rfl
theorem tail_getD {α : Type} (A : List α) (d : α) (i : ℕ) : A.tail.getD i d = A.getD (i+1) d := by cases A <;> rfl
theorem zipW_get {α β γ : Type} (d d' : γ) (f : α → β → γ → γ) : ∀ (l : List α) (m : List β) (A : List γ) (i : ℕ) (a : α) (b : β),
    l[i]? = some a → m[i]? = some b → (zipW d f l m A).getD i d' = f a b (A.getD i d) := by
  intro l
  induction l with
  | nil => intro m A i a b h; simp at h
  | cons x l ih =>
    intro m A i a b h₁ h₂
    cases m with
    | nil => simp at h₂
    | cons y m =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at h₁ h₂
        subst h₁ h₂
        show f x y (A.headD d) = _
        rw [headD_getD]
      | succ i =>
        simp only [List.getElem?_cons_succ] at h₁ h₂
        show (zipW d f l m A.tail).getD i d' = _
        rw [ih m A.tail i a b h₁ h₂,tail_getD]
theorem accK_get (h : Sh) (n : ℕ) (J : T) : ∀ (K : List T) (m : ℕ) (A : List W) (t : ℕ) (x : T), K[t]? = some x →
    (accK h n J K m m.factorial A).getD t (raw 0) = accT h n (m+t).factorial x J (A.getD t (raw 0)) := by
  intro K
  induction K with
  | nil => intro m A t x h₁; simp at h₁
  | cons y K ih =>
    intro m A t x h₁
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h₁
      subst h₁
      show accT h n m.factorial y J (A.headD (raw 0)) = _
      rw [headD_getD]; rfl
    | succ t =>
      simp only [List.getElem?_cons_succ] at h₁
      show (accK h n J K (m+1) (m.factorial*(m+1)) A.tail).getD t (raw 0) = _
      have e : m.factorial*(m+1) = (m+1).factorial := by rw [Nat.factorial_succ,mul_comm]
      rw [e,ih (m+1) A.tail t x h₁,tail_getD,show m+1+t = m+(t+1) by omega]
theorem fam_get {α : Type} {n : ℕ} {l : List α} {R : ℕ → α → Prop} (hl : Fam n l R) {i : ℕ} (hi : i < n) : ∃ a, l[i]? = some a ∧ R i a := by
  have hi' : i < l.length := by rw [hl.1]; exact hi
  exact ⟨l[i],List.getElem?_eq_getElem hi',hl.2 i hi'⟩
theorem accT_ne {h : Sh} {n d : ℕ} {P R : T} {A : W} (hb : accT h n d P R A ≠ W.bad) : A ≠ W.bad ∧ P ≠ T.bad ∧ R ≠ T.bad := by
  refine ⟨fun hh => hb ?_,fun hh => hb ?_,fun hh => hb ?_⟩ <;> subst hh
  · rfl
  · unfold accT; rw [mulT_bad1]; cases A <;> rfl
  · unfold accT; rw [mulT_bad2]; cases A <;> rfl

section
variable {h : Sh} {P : Panel} {M : Marks P.S.L} {D : Data} (Y J : ℤ → ℝ) (site : List ℕ) (obs : List (ℕ × Bool))
/-- The far bounds of one row. -/
def FarRow (P : Panel) (D : Data) (site : List ℕ) (obs : List (ℕ × Bool)) (y J : ℝ) : Prop :=
  (∀ i < D.C, i ∉ site → ∀ β : ℝ, |β| *2^56 ≤ (cellAt P i).bz → ∀ c < P.U, |Real.exp (-(β^2/2))*siteV D y i β*D.speed y J (cutAt P c) c i| * 2^56 ≤ 1) ∧
  (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ obs → ∀ c' < P.U, |priceV D y (cutAt P c) e*D.speed y J (cutAt P c') c' (endAt (cutAt P c) e)| * 2^56 ≤ 1) ∧
  (∀ c < P.U, ∀ e, (cutAt P c,e) ∉ obs → |gradV D y J (cutAt P c) e| * 2^56 ≤ 64)

/-- What a running sum over `n` rows from `j0` on says. -/
structure SumOK (h : Sh) (P : Panel) (M : Marks P.S.L) (D : Data) (Y J : ℤ → ℝ) (sl : List ℕ) (ol : List (ℕ × Bool)) (j0 : ℤ) (n : ℕ) (A : Sum) : Prop where
  site : ∀ a i, sl[a]? = some i → ∀ c < P.U, ∀ m < P.MT+1, SumW h M (∑ k ∈ range n, sC D Y (j0+(k:ℤ)) i m*sP P D Y J (j0+(k:ℤ)) c i) (((A.site.getD a []).getD c []).getD m (raw 0))
  rem : ∀ a i, sl[a]? = some i → ∀ c < P.U, ((A.site.getD a []).getD c []).getD 0 (raw 0) ≠ W.bad → ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ (cellAt P i).bz → |β| ≤ b →
    (∑ k ∈ range n, sR P D Y (j0+(k:ℤ)) i β*|sP P D Y J (j0+(k:ℤ)) c i|)*2^56 ≤ (((A.rem.getD a []).getD c 0:ℕ):ℝ)
  price : ∀ a x, ol[a]? = some x → ∀ c < P.U, SumW h M (∑ k ∈ range n, priceV D (Y (j0+(k:ℤ))) x.1 x.2*sP P D Y J (j0+(k:ℤ)) c (endAt x.1 x.2)) ((A.ends.getD a ([],raw 0)).1.getD c (raw 0))
  grad : ∀ a x, ol[a]? = some x → SumW h M (∑ k ∈ range n, gradV D (Y (j0+(k:ℤ))) (J (j0+(k:ℤ))) x.1 x.2) (A.ends.getD a ([],raw 0)).2
  far : ∀ k < n, FarRow P D sl ol (Y (j0+(k:ℤ))) (J (j0+(k:ℤ)))

variable {Y J site obs}
theorem sum_nil (j0 : ℤ) : SumOK h P M D Y J site obs j0 0 ⟨[],[],[],true⟩ := by
  refine ⟨fun a i _ c _ m _ => ?_,fun a i _ c _ _ b β _ _ _ => ?_,fun a x _ c _ => ?_,fun a x _ => ?_,fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  · simpa using sum0
  · simp
  · simpa using sum0
  · simpa using sum0

theorem fin_split (F : ℤ → ℝ) (j0 : ℤ) (n n' : ℕ) : ∑ k ∈ range (n+n'), F (j0+(k:ℤ)) = ∑ k ∈ range n', F (j0+(n:ℤ)+(k:ℤ))+∑ i : Fin n, F (j0+((i:ℕ):ℤ)) := by
  rw [sum_range_add,add_comm,Fin.sum_univ_eq_sum_range (fun i => F (j0+(i:ℤ))) n]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  push_cast; rw [add_assoc]

theorem accO_ok (hf : h.Fits P.S.L) {j0 : ℤ} {n n' : ℕ} (hn : 0 < n) {o : Out} {A : Sum}
    (ho : BlockOK h P M D (sig n) (fun i => Y (j0+((i:ℕ):ℤ))) (fun i => J (j0+((i:ℕ):ℤ))) n site obs o) (hA : SumOK h P M D Y J site obs (j0+n) n' A) :
    SumOK h P M D Y J site obs j0 (n+n') (accO h o A) := by
  have hon := ho.n
  constructor
  · intro a i hi c hc m hm
    have ha : a < site.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨K,k₁,k₂⟩ := fam_get ho.site ha
    obtain ⟨sp,s₁,s₂⟩ := fam_get ho.sp ha
    obtain ⟨v,v₁,v₂⟩ := fam_get (s₂ i hi) hc
    obtain ⟨x,x₁,x₂⟩ := fam_get (k₂ i hi) hm
    show SumW h M _ (((List.getD (zipW [] (accS h o.n) o.site o.sp A.site) a []).getD c []).getD m (raw 0))
    rw [zipW_get [] [] _ _ _ _ _ _ _ k₁ s₁]
    unfold accS
    rw [zipW_get [] [] _ _ _ _ _ _ _ v₁ v₁]
    have := accK_get h o.n v K 0 ((A.site.getD a []).getD c []) m x x₁
    rw [Nat.factorial_zero,Nat.zero_add] at this
    rw [this,hon]
    refine (accT_ok hf hn (Nat.factorial_pos m) x₂ v₂ (hA.site a i hi c hc m hm)).congr ?_
    rw [fin_split (fun j => sC D Y j i m*sP P D Y J j c i),sum_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    unfold sC sP
    field_simp
    try ring
  · intro a i hi c hc hb b β hb₀ hb₁ hβ
    have ha : a < site.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨K,k₁,k₂⟩ := fam_get ho.site ha
    obtain ⟨sp,s₁,s₂⟩ := fam_get ho.sp ha
    obtain ⟨v,v₁,v₂⟩ := fam_get (s₂ i hi) hc
    obtain ⟨x,x₁,x₂⟩ := fam_get (k₂ i hi) (Nat.succ_pos P.MT)
    obtain ⟨r,r₁,r₂⟩ := fam_get ho.rem ha
    have hb' : ((List.getD (zipW [] (accS h o.n) o.site o.sp A.site) a []).getD c []).getD 0 (raw 0) ≠ W.bad := hb
    rw [zipW_get [] [] _ _ _ _ _ _ _ k₁ s₁] at hb'
    unfold accS at hb'
    rw [zipW_get [] [] _ _ _ _ _ _ _ v₁ v₁] at hb'
    have := accK_get h o.n v K 0 ((A.site.getD a []).getD c []) 0 x x₁
    rw [Nat.factorial_zero] at this
    rw [this] at hb'
    obtain ⟨b₁,b₂,b₃⟩ := accT_ne hb'
    show _ ≤ (((List.getD (zipW [] (accR h o.n) o.rem o.sp A.rem) a []).getD c 0:ℕ):ℝ)
    rw [zipW_get [] [] _ _ _ _ _ _ _ r₁ s₁]
    unfold accR
    rw [zipW_get 0 0 _ _ _ _ _ _ _ v₁ v₁,hon,fin_split (fun j => sR P D Y j i β*|sP P D Y J j c i|),add_mul]
    have h₁ := hA.rem a i hi c hc b₁ b β hb₀ hb₁ hβ
    have h₂ : (∑ k : Fin n, sR P D Y (j0+((k:ℕ):ℤ)) i β*|sP P D Y J (j0+((k:ℕ):ℤ)) c i|)*2^56 ≤ n*((r*co h v/ONE+1:ℕ):ℝ) := by
      rw [sum_mul]
      refine (sum_le_sum fun k _ => ?_ : _ ≤ ∑ _k : Fin n, ((r*co h v/ONE+1:ℕ):ℝ)).trans (le_of_eq (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))
      exact up_mul (abs_nonneg _) (abs_nonneg _) (r₂ i hi k b β hb₀ hb₁ hβ) (co_ok hf sig_le v₂ b₃ k)
    have h₃ : ((Nat.add ((A.rem.getD a []).getD c 0) (Nat.mul n (Nat.succ (Nat.div (Nat.mul r (co h v)) 72057594037927936))):ℕ):ℝ) =
        (((A.rem.getD a []).getD c 0:ℕ):ℝ)+n*((r*co h v/ONE+1:ℕ):ℝ) := by
      show ((((A.rem.getD a []).getD c 0)+n*(r*co h v/ONE+1):ℕ):ℝ) = _
      push_cast; ring
    rw [h₃]
    linarith
  · intro a x hx c hc
    have ha : a < obs.length := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨E,e₁,e₂⟩ := fam_get ho.ends ha
    have hE := e₂ x hx
    obtain ⟨v,v₁,v₂⟩ := fam_get hE.sp hc
    show SumW h M _ ((List.getD (zipW ([],raw 0) (fun e _ A => accE h o.n o.J e A) o.ends o.ends A.ends) a ([],raw 0)).1.getD c (raw 0))
    rw [zipW_get _ _ _ _ _ _ _ _ _ e₁ e₁]
    show SumW h M _ ((zipW (raw 0) (fun v _ a => accT h o.n 1 E.q v a) E.sp E.sp _).getD c (raw 0))
    rw [zipW_get _ _ _ _ _ _ _ _ _ v₁ v₁,hon]
    refine (accT_ok hf hn Nat.one_pos hE.q v₂ (hA.price a x hx c hc)).congr ?_
    rw [fin_split (fun j => priceV D (Y j) x.1 x.2*sP P D Y J j c (endAt x.1 x.2)),Nat.cast_one,div_one]
    rfl
  · intro a x hx
    have ha : a < obs.length := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨E,e₁,e₂⟩ := fam_get ho.ends ha
    have hE := e₂ x hx
    show SumW h M _ (List.getD (zipW ([],raw 0) (fun e _ A => accE h o.n o.J e A) o.ends o.ends A.ends) a ([],raw 0)).2
    rw [zipW_get _ _ _ _ _ _ _ _ _ e₁ e₁]
    show SumW h M _ (accT h o.n 2 E.g o.J _)
    rw [hon]
    refine (accT_ok hf hn (by norm_num) hE.g ho.Jac (hA.grad a x hx)).congr ?_
    rw [fin_split (fun j => gradV D (Y j) (J j) x.1 x.2),sum_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    unfold gradV
    push_cast; ring
  · intro k hk
    by_cases h₁ : k < n
    · exact ho.far ⟨k,h₁⟩
    · have := hA.far (k-n) (by omega)
      have e : j0+(n:ℤ)+((k-n:ℕ):ℤ) = j0+(k:ℤ) := by omega
      rwa [e] at this

/-- The blocks are adjacent and cover `n` rows from `j` on. -/
noncomputable def cover : List Blk → ℤ → ℕ → Bool
  | [],_,n => Nat.beq n 0
  | b::l,j,n => beqZ b.j0 j && (Nat.ble 1 b.n && (Nat.ble b.n n && cover l (FR.add j (Int.ofNat b.n)) (n-b.n)))
/-- What a block must satisfy besides its evaluation. -/
def blkOK (h : Sh) (P : Panel) (site : List ℕ) (obs : List (ℕ × Bool)) (g : Blk) : Bool :=
  segOK P ⟨g.j0,g.n,g.win,g.near,site,g.src,obs⟩ && (Nat.ble g.n (8*P.H) && (Nat.blt g.gm h.s && Nat.ble 1 g.LM))

theorem sumB_ok {S : Sh} {f : Fm} (hf : h.Fits P.S.L) (hnb : h.nb ≠ 0) (hS : S.Fits P.S.L) (hs : Scal h S) (hF : FmFits h f P.S)
    (hP : PanelOK P M D) (hH : 0 < P.H) {e₀ : ℝ} {δ : ℕ → ℝ} (h₀ : Mem P.S M 56 e₀ P.base) (hδ : HasS P.S M δ P.steps) :
    ∀ (l : List Blk) (j : ℤ) (n : ℕ), cover l j n = true → (l.all (blkOK h P site obs)) = true → (sumB h S P (panT h f P) site obs l).ok = true →
      SumOK h P M D (shiftY P e₀ δ) (shiftJ P δ) site obs j n (sumB h S P (panT h f P) site obs l) := by
  intro l
  induction l with
  | nil =>
    intro j n hc _ _
    obtain rfl := Nat.eq_of_beq_eq_true hc
    exact sum_nil j
  | cons g l ih =>
    intro j n hc hb ok
    unfold cover at hc
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hc
    obtain ⟨c₁,c₂,c₃,c₄⟩ := hc
    have c₁ := beqZ_ok c₁
    have c₂ := Nat.le_of_ble_eq_true c₂
    have c₃ := Nat.le_of_ble_eq_true c₃
    rw [FR.add_eq] at c₄
    rw [List.all_cons,Bool.and_eq_true] at hb
    obtain ⟨b₁,b₂⟩ := hb
    unfold blkOK at b₁
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at b₁
    obtain ⟨d₁,d₂,d₃,d₄⟩ := b₁
    have ok' : ((blockT h S P (panT h f P) g site obs).ok && (sumB h S P (panT h f P) site obs l).ok) = true := ok
    rw [Bool.and_eq_true] at ok'
    have hn : 0 < g.n := c₂
    have hB := blockT_ok (site:=site) (obs:=obs) (g:=g) hf hnb hS hs hF (sig_le (n:=g.n)) hP (Nat.blt_eq.mp d₃) (Nat.le_of_ble_eq_true d₄) (segOK_ok hP d₁) hH
      (Nat.le_of_ble_eq_true d₂) (j:=fun i => j+((i:ℕ):ℤ)) (fun i => by
        have : (g.n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        unfold sig
        rw [c₁]; push_cast; field_simp; (try ring)) h₀ hδ ok'.1
    have hR := ih (j+g.n) (n-g.n) c₄ b₂ ok'.2
    have := accO_ok hf hn hB hR
    rwa [Nat.add_sub_cancel' c₃] at this
end
end W21

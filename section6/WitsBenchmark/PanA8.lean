/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanA7
public import WitsBenchmark.E18Grid

@[expose] public section

/-! Lane A, file 8: the lists of `gate` and `cellsT` taken apart, the coefficients of a good family, the values of the trial. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs N0 e0 ep SC site Nd Cd Cel combs comb nrm low offN TW15 nthL)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)

theorem gdT {b x : Bool} (h : Pan.gd b false x = true) : b = true ∧ x = true := by
  cases b
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl,h⟩
theorem gdN (b : Bool) (x y : ℕ) : Pan.gd b x y = if b = true then y else x := by cases b <;> rfl
theorem Runs.val {α : Type} {c : ∀ β : Type, β → (α → β) → β} {P : α → Prop} (h : Runs c P) {U : α} (h' : ∀ (β : Type) (z : β) (k : α → β), c β z k = k U) : P U := by
  rcases h with h | ⟨V,h1,h2⟩
  · exact absurd ((h (Option α) none some).symm.trans (h' (Option α) none some)) (by simp)
  · rw [← Option.some.inj ((h1 (Option α) none some).symm.trans (h' (Option α) none some))]; exact h2

theorem comb_runs (Ts : List ℕ) (P N : ℕ) (c : List ℤ) : Runs (fun _ z k => comb z Ts P N c k) fun _ => True := by
  obtain ⟨P,N,h⟩ : ∃ P' N', ∀ (β : Type) (k : ℕ → ℕ → β), Pan.dotI SC c Ts P N k = k P' N' := by
    have : ∀ (cs : List ℤ) (Us : List ℕ) (P N : ℕ), ∃ P' N', ∀ (β : Type) (k : ℕ → ℕ → β), Pan.dotI SC cs Us P N k = k P' N' := by
      intro cs
      induction cs with
      | nil => exact fun Us P N => ⟨P,N,fun _ _ => rfl⟩
      | cons c cs ih =>
        intro Us P N
        cases Us with
        | nil => exact ⟨P,N,fun _ _ => rfl⟩
        | cons U Us =>
          cases c with
          | ofNat c =>
            obtain ⟨P',N',h⟩ := ih Us (P+U*(c <<< 104/SC)) (N+N0*(c <<< 104/SC))
            exact ⟨P',N',fun β k => (Pan.fc3 (c <<< 104/SC) (fun c => P+U*c) (fun c => N+N0*c) fun P N => Pan.dotI SC cs Us P N k).trans (h β k)⟩
          | negSucc c =>
            obtain ⟨P',N',h⟩ := ih Us (P+N0*((c+1) <<< 104/SC)) (N+U*((c+1) <<< 104/SC))
            exact ⟨P',N',fun β k => (Pan.fc3 ((c+1) <<< 104/SC) (fun c => P+N0*c) (fun c => N+U*c) fun P N => Pan.dotI SC cs Us P N k).trans (h β k)⟩
    exact this c Ts P N
  rcases Pan.red_all Pan.T4 Pan.M4 104 (Nat.sub (Nat.add P Pan.B4) N) with h' | h'
  · exact Or.inl fun β z k => (h β _).trans (h' β z k)
  · exact Or.inr ⟨_,fun β z k => (h β _).trans (h' β z k),trivial⟩

/-! ### Sizes of one cell -/
theorem lenR : ∀ A : List ℕ, (List.rec (motive := fun _ => ℕ) 0 (fun _ _ n => Nat.succ n) A : ℕ) = A.length
  | [] => rfl
  | _::A => congrArg Nat.succ (lenR A)
structure SizeOk (f : Bool) (A V : List ℕ) : Prop where
  len : A.length = 21
  off : offN V TW15 0 ≤ if f = true then 5607680607217613838812936035557703 else 4153837486827862102824397063376076
  top : nrm (A.getD 0 0) ≤ 2475880078570760549798248448
  bot : 58028439341502200385896448 ≤ low (A.getD 0 0)
  tail : (if f = true then nrm (A.getD 20 0)*24 else nrm (A.getD 20 0)*2^12) ≤ low (A.getD 0 0)
theorem size_ok {f : Bool} {A V : List ℕ} (h : Pan.sizeC f A V = true) : SizeOk f A V := by
  unfold Pan.sizeC at h
  obtain ⟨h1,h⟩ := gdT h
  obtain ⟨h2,h⟩ := gdT h
  obtain ⟨h3,h⟩ := gdT h
  rw [Pan.fc_eq] at h
  obtain ⟨h4,h⟩ := gdT h
  rw [Pan.fc_eq] at h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.le_of_ble_eq_true h4
  have h5 := Nat.le_of_ble_eq_true h
  rw [lenR] at h1
  rw [gdN] at h2 h5; rw [nthL_eq] at h3 h4 h5; rw [nthL_eq] at h5
  refine ⟨h1,h2,h3,h4,le_trans (le_of_eq ?_) h5⟩
  split_ifs
  · rfl
  · exact (Nat.shiftLeft_eq _ _).symm

/-! ### `gate` over the cells -/
def cZ (shift c : ℕ) : ℕ := Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft c 208) 135)
/-- what the gate says about one cell -/
def GateAt (Ts : List ℕ) (shift : ℕ) (cs : List (List ℤ)) (d : Cd) (A : List ℕ) (P : Prop) : Prop :=
  ∃ c0 cs' v0, cs = c0::cs' ∧ (∀ (β : Type) (z : β) (k : ℕ → β), comb z Ts Pan.P0c (cZ shift d.c) c0 k = k v0) ∧ (combs Ts cs').length = cs'.length ∧
    ∃ f : Bool, (f = true → P) ∧ SizeOk f A (v0::combs Ts cs')
theorem GateAt.imp {Ts : List ℕ} {shift : ℕ} {cs : List (List ℤ)} {d : Cd} {A : List ℕ} {P Q : Prop} (h : GateAt Ts shift cs d A P) (hPQ : P → Q) : GateAt Ts shift cs d A Q :=
  let ⟨a,b,c,h1,h2,h3,f,h4,h5⟩ := h; ⟨a,b,c,h1,h2,h3,f,fun h => hPQ (h4 h),h5⟩
theorem gateC_cons (Ts : List ℕ) (shift : ℕ) (c0 : List ℤ) (cs : List (List ℤ)) (rest : List (List (List ℤ))) (d : Cd) (ds : List Cd) (A : List ℕ) (As : List (List ℕ)) (b : Bool) :
    Pan.gateC Ts shift ((c0::cs)::rest) (d::ds) (A::As) b = comb false Ts Pan.P0c (cZ shift d.c) c0 fun v0 => Pan.fL false (combs Ts cs) fun V =>
      Pan.gd (Pan.sameLen V cs) false (Pan.gd (Pan.sizeC (Pan.gd b (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) rest) true) A (v0::V)) false
        (Pan.gateC Ts shift rest ds As false)) := by cases d; rfl
theorem gateC_ok (Ts : List ℕ) (shift : ℕ) (d0 : Cd) : ∀ (cells : List (List (List ℤ))) (ds : List Cd) (As : List (List ℕ)) (b : Bool), Pan.gateC Ts shift cells ds As b = true →
    ds.length = cells.length ∧ As.length = cells.length ∧ ∀ i < cells.length, GateAt Ts shift (cells.getD i []) (ds.getD i d0) (As.getD i []) ((b = true ∧ i = 0) ∨ i+1 = cells.length)
  | [], [], [], _, _ => ⟨rfl,rfl,fun i hi => absurd hi (by simp)⟩
  | [], [], _::_, _, h => absurd h Bool.false_ne_true
  | [], _::_, _, _, h => absurd h Bool.false_ne_true
  | _::_, [], _, _, h => absurd h Bool.false_ne_true
  | _::_, _::_, [], _, h => absurd h Bool.false_ne_true
  | []::_, _::_, _::_, _, h => absurd h Bool.false_ne_true
  | (c0::cs)::rest, d::ds, A::As, b, h => by
    rw [gateC_cons] at h
    obtain ⟨v0,h0,-,h⟩ := (comb_runs Ts Pan.P0c (cZ shift d.c) c0).hit h Bool.false_ne_true
    rw [fL_eq] at h
    obtain ⟨h1,h⟩ := gdT h
    obtain ⟨h2,h⟩ := gdT h
    obtain ⟨i1,i2,i3⟩ := gateC_ok Ts shift d0 rest ds As false h
    refine ⟨by simp [i1],by simp [i2],fun i hi => ?_⟩
    cases i with
    | zero =>
      refine ⟨c0,cs,v0,rfl,h0,sameLen_eq h1,_,fun hf => ?_,size_ok h2⟩
      cases b with
      | true => exact Or.inl ⟨rfl,rfl⟩
      | false =>
        cases rest with
        | nil => exact Or.inr rfl
        | cons _ _ => exact absurd hf Bool.false_ne_true
    | succ i =>
      refine (i3 i (by simpa using hi)).imp fun h => ?_
      rcases h with ⟨h,_⟩ | h
      · exact absurd h Bool.false_ne_true
      · exact Or.inr (by simpa using h)

/-! ### The cells with their literals -/
theorem eqL_eq' : ∀ {l l' : List ℕ}, Pan.eqL l l' = true → l = l'
  | [], [], _ => rfl
  | [], _::_, h => absurd h Bool.false_ne_true
  | _::_, [], h => absurd h Bool.false_ne_true
  | a::l, b::l', h => by
    have h' : Pan.gd (Nat.beq a b) false (Pan.eqL l l') = true := h
    obtain ⟨h₁,h₂⟩ := gdT h'
    rw [Nat.eq_of_beq_eq_true h₁,eqL_eq' h₂]
theorem cells_ok (nds : List Nd) (QN : ℕ) (Ts : List ℕ) (shift : ℕ) (d0 : Cd) : ∀ (cs : List (List (List ℤ))) (ps : List ℕ) (ds : List Cd) (As : List (List ℕ)),
    Pan.eqCs (Pan.cells nds QN Ts shift cs ps ds) As = true → As.length = cs.length →
    ∀ i < cs.length, ∃ A V q0 q1 sx, Pan.cell nds QN Ts shift (ps.getD i 0) (ps.getD (i+1) 0) (ds.getD i d0) (cs.getD i []) = .ok A V q0 q1 sx ∧ A = As.getD i []
  | [], _, _, _, _, _ => fun i hi => absurd hi (by simp)
  | _::_, _, _, [], _, h => absurd h (by simp)
  | _::_, [], _, _::_, h, _ => absurd h Bool.false_ne_true
  | _::_, [_], _, _::_, h, _ => absurd h Bool.false_ne_true
  | _::_, _::_::_, [], _::_, h, _ => absurd h Bool.false_ne_true
  | c::cs, p0::p1::ps, d::ds, B::As, h, hl => by
    have e : Pan.cells nds QN Ts shift (c::cs) (p0::p1::ps) (d::ds) = Cel.rec (motive := fun _ => List Cel) [] (fun A V q0 q1 sx =>
      Cel.ok A V q0 q1 sx::Pan.cells nds QN Ts shift cs (p1::ps) ds) (Pan.cell nds QN Ts shift p0 p1 d c) := rfl
    rw [e] at h
    generalize hC : Pan.cell nds QN Ts shift p0 p1 d c = C at h
    cases C with
    | bad => exact absurd h Bool.false_ne_true
    | ok A V q0 q1 sx =>
      have h : Pan.gd (Pan.eqL A B) false (Pan.eqCs (Pan.cells nds QN Ts shift cs (p1::ps) ds) As) = true := h
      obtain ⟨h1,h2⟩ := gdT h
      intro i hi
      cases i with
      | zero => exact ⟨A,V,q0,q1,sx,hC,eqL_eq' h1⟩
      | succ i => exact cells_ok nds QN Ts shift d0 cs (p1::ps) ds As h2 (by simpa using hl) i (by simpa using hi)

/-! ### Coefficients -/
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family cutPos)
theorem cut_coef {l : List ℤ} (h : ∀ x : ℝ, |x| ≤ 1 → |cutPos x l| ≤ 50) : ∀ c ∈ l, |ordinate c| ≤ 100 := by
  intro c hc
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hc
  have := coeff_bound (N := l.length) (a := fun n => ordinate (l.getD n 0)) (B := 50) (fun x hx => by
    have := h x hx; rw [cutPos,evaluate_sum x ordinate 0 l 0] at this; simpa only [zero_add] using this) hn
  simp only [List.getD_eq_getElem _ _ hn] at this
  linarith
theorem cell_coef {B : List (List ℤ)} (h : ∀ x : ℝ, |x| ≤ 1 → ∀ z : ℝ, |z| ≤ 1 → |Wits.Gaussian.V14.Outer.trial B x z| ≤ 48.4) : ∀ l ∈ B, ∀ c ∈ l, |ordinate c| ≤ 194 := by
  intro l hl c hc
  obtain ⟨m,hm,rfl⟩ := List.getElem_of_mem hl
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hc
  have h1 : ∀ x : ℝ, |x| ≤ 1 → |evaluate x ordinate 0 B[m]| ≤ 2*48.4 := fun x hx => by
    have := coeff_bound (N := B.length) (a := fun n => evaluate x ordinate 0 (B.getD n [])) (B := 48.4) (fun z hz => by
      have := h x hx z hz; rw [Wits.Gaussian.V14.Outer.trial,evaluate_sum z _ [] B 0] at this; simpa only [zero_add] using this) hm
    simpa only [List.getD_eq_getElem _ _ hm] using this
  have := coeff_bound (N := B[m].length) (a := fun n => ordinate (B[m].getD n 0)) (B := 2*48.4) (fun x hx => by
    have := h1 x hx; rw [evaluate_sum x ordinate 0 B[m] 0] at this; simpa only [zero_add] using this) hn
  simp only [List.getD_eq_getElem _ _ hn] at this
  linarith

/-! ### Values of the trial -/
/-- coefficient `k` in `z` of signal minus centre -/
def cf (X σ : ℝ → ℝ) (y : ℝ) (B : List (List ℤ)) (k : ℕ) (v : ℝ) : ℝ := evaluate (X v) ordinate 0 (B.getD k [])-(if k = 0 then σ v+y else 0)
theorem Sg_eq {X σ : ℝ → ℝ} {y : ℝ} {B : List (List ℤ)} {V : List ℕ} (hV : V.length = B.length) (hB : 1 ≤ B.length) (z v : ℝ) :
    Sg V (cf X σ y B) z v = Wits.Gaussian.V14.Outer.trial B (X v) z-σ v-y := by
  rw [Sg,Wits.Gaussian.V14.Outer.trial,evaluate_sum z _ [] B 0,hV]
  obtain ⟨n,hn⟩ : ∃ n, B.length = n+1 := ⟨B.length-1,by omega⟩
  rw [hn,sum_range_succ',sum_range_succ']
  simp only [cf,if_neg (Nat.succ_ne_zero _),sub_zero,zero_add,if_true]
  simp only [cheb]; ring

theorem TW_ge {k : ℕ} (hk : k < 11) : 1024 ≤ TW15.getD k 0 := by unfold TW15; interval_cases k <;> simp
theorem TW_len : TW15.length = 11 := rfl
/-- sizes of the values -/
theorem V_ok {X : ℝ → ℝ} (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {Ts : List ℕ} (hT : TsOk X Ts) {shift c : ℕ} {σ : ℝ → ℝ} (hs : Near shift σ 30) (hc : c ≤ 2^20)
    {c0 : List ℤ} {cs : List (List ℤ)} (hl : (c0::cs).length ≤ 11) (hl' : ∀ l ∈ c0::cs, l.length ≤ 21) (hC : ∀ l ∈ c0::cs, ∀ c ∈ l, |ordinate c| ≤ 194) {v0 : ℕ}
    (h0 : ∀ (β : Type) (z : β) (k : ℕ → β), comb z Ts Pan.P0c (cZ shift c) c0 k = k v0) (h1 : (combs Ts cs).length = cs.length) {W : ℕ} (hW : W ≤ 2^114) (h2 : offN (v0::combs Ts cs) TW15 0 ≤ W) :
    VOk (v0::combs Ts cs) (cf X σ (((c:ℝ)-8100)/135) (c0::cs)) ∧ (v0::combs Ts cs).length = (c0::cs).length ∧
    ∀ z v : ℝ, |z| ≤ 1.15 → |v| ≤ 1 → |Sg (v0::combs Ts cs) (cf X σ (((c:ℝ)-8100)/135) (c0::cs)) z v| ≤ (W:ℝ)/1024/2^104+0.00001 := by
  have hL : (v0::combs Ts cs).length = (c0::cs).length := by simp [h1]
  have N : ∀ k < (v0::combs Ts cs).length, Near ((v0::combs Ts cs).getD k 0) (cf X σ (((c:ℝ)-8100)/135) (c0::cs) k) 1.1165e8 := by
    have mono : ∀ {U : ℕ} {f g : ℝ → ℝ} {e e' : ℝ}, Near U f e → e ≤ e' → (∀ v, g v = f v) → Near U g e' := fun ⟨c,h1,h2⟩ he hg =>
      ⟨c,h1,fun v hv => by rw [hg]; exact (h2 v hv).trans (div_le_div_of_nonneg_right he (by positivity))⟩
    intro k hk
    cases k with
    | zero =>
      refine mono (Runs.val (comb0_near hX hT (hl' c0 (by simp)) (C := 194) (by norm_num) (by norm_num) (hC c0 (by simp)) hs hc) h0) (by norm_num) fun v => ?_
      simp only [cf,if_true,List.getD_cons_zero]; ring
    | succ k =>
      have hk : k < cs.length := by rw [hL] at hk; simpa using hk
      have hm : cs.getD k [] ∈ c0::cs := by rw [List.getD_eq_getElem _ _ hk]; exact List.mem_cons_of_mem _ (List.getElem_mem hk)
      refine mono (Runs.val (comb_near hX hT (hl' _ hm) (C := 194) (by norm_num) (by norm_num) (hC _ hm)) ((combs_all Ts cs).2 h1 k hk)) (by norm_num) fun v => ?_
      simp only [cf,if_neg (Nat.succ_ne_zero _),sub_zero,List.getD_cons_succ]
  rw [offN_eq _ _ _ (by rw [hL,TW_len]; exact hl),zero_add] at h2
  have hterm : ∀ k ∈ range (v0::combs Ts cs).length, nrm ((v0::combs Ts cs).getD k 0)*TW15.getD k 0 ≤ W := fun k hk =>
    (single_le_sum (f := fun k => nrm ((v0::combs Ts cs).getD k 0)*TW15.getD k 0) (fun _ _ => Nat.zero_le _) hk).trans h2
  generalize v0::combs Ts cs = V at *
  generalize cf X σ (((c:ℝ)-8100)/135) (c0::cs) = f at *
  have hV11 : V.length ≤ 11 := hL ▸ hl
  have hterm' : ∀ k < V.length, (nrm (V.getD k 0):ℝ)/2^104 ≤ 1 := fun k hk => by
    have h3 := hterm k (mem_range.mpr hk)
    have h4 := (Nat.mul_le_mul_left (nrm (V.getD k 0)) (TW_ge (show k < 11 by omega))).trans h3
    have h5 : nrm (V.getD k 0) ≤ 2^104 := by
      have := h4.trans hW
      generalize nrm (V.getD k 0) = j at *
      norm_num at this ⊢; omega
    rw [div_le_one (by positivity)]; exact_mod_cast h5
  refine ⟨⟨hV11,fun k hk => ?_⟩,hL,fun z v hz hv => ?_⟩
  · obtain ⟨c,h3,h4⟩ := N k hk
    exact ⟨c,h3,fun v hv => ⟨h4 v hv,(PanPlan.A.Is.le_nrm h3 hv).trans (hterm' k hk)⟩⟩
  · have T : ∀ k < V.length, |cheb k z*f k v| ≤ ((nrm (V.getD k 0)*TW15.getD k 0:ℕ):ℝ)/1024/2^104+112*(1.1165e8/2^104) := fun k hk => by
      obtain ⟨c,h3,h4⟩ := N k hk
      have h5 := h4 v hv; have h6 := PanPlan.A.Is.le_nrm h3 hv
      have h7 : |f k v| ≤ (nrm (V.getD k 0):ℝ)/2^104+1.1165e8/2^104 := by
        have := abs_sub_abs_le_abs_sub (f k v) (c v); linarith
      have h8 := cheb15 hz (show k < 11 by omega)
      have h9 : (TW15.getD k 0:ℝ)/1024 ≤ 112 := by
        have hk : k < 11 := by omega
        unfold TW15; interval_cases k <;> norm_num
      rw [abs_mul]
      refine (mul_le_mul h8 h7 (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_add]; push_cast
      refine add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h9 (by positivity))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => T k (mem_range.mp hk)).trans ?_)
    rw [sum_add_distrib,← sum_div,← sum_div,← Nat.cast_sum,sum_const,card_range,nsmul_eq_mul]
    refine add_le_add (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num)) (by positivity)) ?_
    refine (mul_le_mul_of_nonneg_right (show (V.length:ℝ) ≤ 11 by exact_mod_cast hV11) (by positivity)).trans (by norm_num)
end PanPlan.A
end

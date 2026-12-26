/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DG

@[expose] public section

/-! Lane D, part H: the row stage of one cell. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq gd gd_eq Has T4 M4 B4 Nd norm1 p1 p2 Rs Y1)

/-! ### Exact moments -/
variable (R L : Prs) (U₀ U₁ : ℕ) (x : ℕ) (z : ℕ → ℕ)
noncomputable def BX (n : ℕ) (v : ℝ) : ℝ := tot p1 U₀ R L n v/540-x/540*(z n/2^104)
noncomputable def DX (n : ℕ) (v : ℝ) : ℝ := if n = 20 then 0 else
  2^16*tot p2 U₁ R L n v/540^2-2*(x/540)*(tot p1 U₀ R L n v/540)+(x/540)^2*(z n/2^104)
/-- the two exact row polynomials -/
noncomputable def FX (n : ℕ) (v : ℝ) : ℝ := FC (fun i => BX R L U₀ x z i v) (fun i => DX R L U₀ U₁ x z i v) (fun i => (z i:ℝ)/2^104) n
noncomputable def PX (n : ℕ) (v : ℝ) : ℝ := PC (fun i => BX R L U₀ x z i v) (fun i => DX R L U₀ U₁ x z i v) (fun i => (z i:ℝ)/2^104) n

theorem shR_diff {f g : ℕ → ℝ} {N : ℕ} {ε : ℝ} (h : ∀ i < N, |f i-g i| ≤ ε) (hε : 0 ≤ ε) {n : ℕ} (hn : n < N) (k : ℕ) : |shR f n k-shR g n k| ≤ ε := by
  unfold shR; split_ifs
  · simpa using hε
  · exact h _ (by omega)
theorem FC_diff {B B' D D' Z : ℕ → ℝ} {ε η : ℝ} (hB : ∀ i < 20, |B i-B' i| ≤ ε) (hD : ∀ i < 21, |D i-D' i| ≤ η) (h0 : 0 ≤ ε) (h0' : 0 ≤ η) {n : ℕ} (hn : n < 20) :
    |FC B D Z n-FC B' D' Z n| ≤ 2568*ε+5136*η := by
  have a₁ := shR_diff hB h0 hn 2
  have a₂ := hD (n+1) (by omega)
  have a₃ := hB n hn
  have a₄ := shR_diff hD h0' (by omega : n < 21) 1
  have nr : ((n:ℝ)+1) ≤ 20 := by exact_mod_cast hn
  have nr0 : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
  have b₁ : |((n:ℝ)+1)*(D (n+1)-D' (n+1))| ≤ 20*η := by rw [abs_mul,abs_of_nonneg nr0]; exact mul_le_mul nr a₂ (abs_nonneg _) (by norm_num)
  have b₂ : |((n:ℝ)+1)*(B n-B' n)| ≤ 20*ε := by rw [abs_mul,abs_of_nonneg nr0]; exact mul_le_mul nr a₃ (abs_nonneg _) (by norm_num)
  have e : FC B D Z n-FC B' D' Z n = 8*(shR B n 2-shR B' n 2)+256*(((n:ℝ)+1)*(D (n+1)-D' (n+1)))-128*(((n:ℝ)+1)*(B n-B' n))-16*(shR D n 1-shR D' n 1) := by
    unfold FC; ring
  rw [e]
  rw [abs_le] at a₁ a₄ b₁ b₂ ⊢
  constructor <;> linarith [a₁.1,a₁.2,a₄.1,a₄.2,b₁.1,b₁.2,b₂.1,b₂.2]
theorem PC_diff {B B' D D' Z : ℕ → ℝ} {ε η : ℝ} (hB : ∀ i < 20, |B i-B' i| ≤ ε) (hD : ∀ i < 21, |D i-D' i| ≤ η) (h0 : 0 ≤ ε) {n : ℕ} (hn : n < 20) :
    |PC B D Z n-PC B' D' Z n| ≤ 8*ε+16*η := by
  have a₁ := shR_diff hB h0 hn 1
  have a₂ := hD n (by omega)
  have e : PC B D Z n-PC B' D' Z n = 16*(D n-D' n)-8*(shR B n 1-shR B' n 1) := by unfold PC; ring
  rw [e]
  rw [abs_le] at a₁ a₂ ⊢
  constructor <;> linarith [a₁.1,a₁.2,a₂.1,a₂.2]

variable {R L U₀ U₁ x z}
theorem Bn_BX {m : ℕ} {n : ℕ} (h : Near m (fun v => tot p1 U₀ R L n v/2^16) (24/2^104)) {b : ℕ} (hb : Near b (Bn x m (z n)) (1/2^70)) :
    At b (BX R L U₀ x z n) (1/2^69) := by
  refine ⟨hb.1,fun v hv => ?_⟩
  have a₁ := h.2 v hv
  have a₂ := hb.2 v hv
  (try dsimp only at a₁)
  have e : val b v-BX R L U₀ x z n v = (val b v-Bn x m (z n) v)+2^16/540*(val m v-tot p1 U₀ R L n v/2^16) := by unfold BX Bn; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add a₂ (d:=2^16/540*(24/2^104)) ?_).trans (by norm_num))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^16/540)]; exact mul_le_mul_of_nonneg_left a₁ (by norm_num)
theorem Dn_DX (hx : x ≤ 2^16) {m d : ℕ} {n : ℕ} (hn : n < 20) (h : Near m (fun v => tot p1 U₀ R L n v/2^16) (24/2^104))
    (h' : Near d (fun v => tot p2 U₁ R L n v/2^16) (24/2^104)) {b : ℕ} (hb : Near b (Dn x m d (z n)) (1/2^58)) :
    At b (DX R L U₀ U₁ x z n) (1/2^57) := by
  refine ⟨hb.1,fun v hv => ?_⟩
  have a₁ := h.2 v hv
  have a₂ := hb.2 v hv
  have a₃ := h'.2 v hv
  have hxr : (x:ℝ) ≤ 2^16 := by exact_mod_cast hx
  have hx0 : (0:ℝ) ≤ x := Nat.cast_nonneg _
  (try dsimp only at a₁ a₃)
  have e : val b v-DX R L U₀ U₁ x z n v = (val b v-Dn x m d (z n) v)+(2^32/540^2*(val d v-tot p2 U₁ R L n v/2^16)-2*(x/540)*(2^16/540*(val m v-tot p1 U₀ R L n v/2^16))) := by
    unfold DX Dn; rw [if_neg (by omega)]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add a₂ ((abs_sub _ _).trans (add_le_add (b:=2^32/540^2*(24/2^104)) (d:=2*(2^16/540)*(2^16/540*(24/2^104))) ?_ ?_))).trans (by norm_num))
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^32/540^2)]; exact mul_le_mul_of_nonneg_left a₃ (by norm_num)
  · rw [abs_mul,abs_mul (2^16/540:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2^16/540),abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*(x/540))]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left a₁ (by norm_num)) (by positivity) (by norm_num)

/-! ### From the packed sums to the two polynomials -/
/-- data of the sums of one cell -/
structure SumsOk (R L : Prs) (U₀ U₁ ke : ℕ) (z : ℕ → ℕ) : Prop where
  R1 : PrsOk p1 R
  L1 : PrsOk p1 L
  R2 : PrsOk p2 R
  L2 : PrsOk p2 L
  u0 : PN U₀
  u1 : PN U₁
  even : ∀ i < 10, Nat.land (ke >>> (6144*i)) Y1 = N0*((if i = 0 then 2^104 else 0)+wt R (2*i)+wt L (2*i))
  odd : ∀ i < 10, wt R (2*i+1) = wt L (2*i+1)
  z : ∀ n < 20, z n ≤ 2^117
/-- constants of the family -/
structure KOk (f c : ℕ) (f₀ c₀ : ℝ) : Prop where
  kf : |(f:ℝ)/2^104-f₀| ≤ 1/2^104
  kf' : f ≤ 2^90
  kc : |(c:ℝ)/2^104-c₀| ≤ 1/2^104
  kc' : c ≤ 2^93
  f0 : 0 ≤ f₀ ∧ f₀ ≤ 1/40000
  c0 : 0 ≤ c₀ ∧ c₀ ≤ 1/5000
theorem app_eq {α : Type} (l : List α) : l++[] = l := List.append_nil l
theorem coef_ok {ke f c : ℕ} {f₀ c₀ : ℝ} (hk : KOk f c f₀ c₀) (hx : x ≤ 2^16) (h' : SumsOk R L U₀ U₁ ke z) (k : List ℕ → List ℕ → Bool) :
    (Pan.fL false (Pan.momsD (2^104*U₀) ke (DL p1 R) (DL p1 L)) fun ms => Pan.fL false (Pan.momsD (2^104*U₁) ke (DL p2 R) (DL p2 L)) fun ds =>
      Pan.cent x ms ds (desc 0 20 z) [] [] fun B D => List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
        Pan.polys ⟨f,c⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) B N0 N0 (Pan.revL (Pan.revL D' []) [N0]) d0 N0 [] [] k) D) = false ∨
    ∃ p q : ℕ → ℕ, (Pan.fL false (Pan.momsD (2^104*U₀) ke (DL p1 R) (DL p1 L)) fun ms => Pan.fL false (Pan.momsD (2^104*U₁) ke (DL p2 R) (DL p2 L)) fun ds =>
      Pan.cent x ms ds (desc 0 20 z) [] [] fun B D => List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
        Pan.polys ⟨f,c⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) B N0 N0 (Pan.revL (Pan.revL D' []) [N0]) d0 N0 [] [] k) D) = k (desc 0 20 p) (desc 0 20 q) ∧
      ∀ i < 20, At (p i) (fun v => FX R L U₀ U₁ x z i v*f₀) (1/2^59) ∧ At (q i) (fun v => PX R L U₀ U₁ x z i v*c₀) (1/2^59) := by
  rw [fL_eq,fL_eq]
  rcases momsD_ok h'.R1 h'.L1 h'.u0 h'.even h'.odd with h₁ | ⟨m,h₁,hm⟩
  · rw [h₁]; exact Or.inl rfl
  rcases momsD_ok h'.R2 h'.L2 h'.u1 h'.even h'.odd with h₂ | ⟨d,h₂,hd⟩
  · rw [h₁,h₂,desc_succ]; exact Or.inl rfl
  rw [h₁,h₂]
  rcases cent_ok hx 20 [] [] (fun B D => List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
        Pan.polys ⟨f,c⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) B N0 N0 (Pan.revL (Pan.revL D' []) [N0]) d0 N0 [] [] k) D)
      (fun n hn => ⟨h'.z n hn,(hm n hn).1,(hd n hn).1⟩) with h₃ | ⟨b,e,h₃,h₄⟩
  · exact Or.inl h₃
  rw [h₃,app_eq,app_eq]
  set e' : ℕ → ℕ := fun n => if n = 20 then N0 else e n with he'
  have a₁ : asc 0 20 e = e 0::asc 1 19 e := asc_succ 0 19 e
  have a₂ : asc 1 19 e++[N0] = asc 1 20 e' := by
    have a₀ : asc 1 19 e = asc 1 19 e' := asc_congr fun i _ hi => by simp only [he']; rw [if_neg (by omega)]
    rw [a₀]
    unfold asc
    rw [show List.range' 1 20 = List.range' 1 19++[20] from rfl,List.map_append]
    refine congrArg _ ?_
    simp only [he',List.map_cons,List.map_nil,if_true]
  have hb : ∀ n < 20, At (b n) (BX R L U₀ x z n) (1/2^69) := fun n hn => Bn_BX (hm n hn) (h₄ n hn).1
  have he : ∀ n < 21, At (e' n) (DX R L U₀ U₁ x z n) (1/2^57) := fun n hn => by
    simp only [he']; split_ifs with c
    · refine ⟨pn_N0,fun v _ => ?_⟩
      unfold DX; rw [if_pos c,val_N0]; norm_num
    · exact Dn_DX hx (by omega) (hm n (by omega)) (hd n (by omega)) (h₄ n (by omega)).2
  have key : (List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
        Pan.polys ⟨f,c⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) (asc 0 20 b) N0 N0 (Pan.revL (Pan.revL D' []) [N0]) d0 N0 [] [] k) (e 0::asc 1 19 e) : Bool) =
      Pan.polys ⟨f,c⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) (asc 0 20 b) N0 N0 (Pan.revL (Pan.revL (asc 1 19 e) []) [N0]) (e 0) N0 [] [] k := rfl
  have a₃ : Pan.revL (Pan.revL (asc 1 19 e) []) [N0] = asc 1 20 e' := by rw [revL_eq,revL_eq,List.append_nil,List.reverse_reverse,a₂]
  have a₄ : e 0 = e' 0 := rfl
  rw [a₁,key,a₃,pcs_ok,a₄]
  have h₅ := polys_ok hk.kf hk.kf' hk.kc hk.kc' (fun n hn => (hb n hn).1) (fun n hn => (he n hn).1) h'.z 20 0 [] [] k rfl
  rcases h₅ with h₅ | ⟨p,q,h₅,h₆⟩
  · exact Or.inl h₅
  refine Or.inr ⟨p,q,?_,fun i hi => ?_⟩
  · refine Eq.trans ?_ (h₅.trans (by rw [app_eq,app_eq])); rfl
  obtain ⟨⟨g₁,g₂⟩,g₃,g₄⟩ := h₆ i (Nat.zero_le _) hi
  refine ⟨⟨g₁,fun v hv => ?_⟩,⟨g₃,fun v hv => ?_⟩⟩
  · have := FC_diff (Z:=fun i => (z i:ℝ)/2^104) (fun i hi => (hb i hi).2 v hv) (fun i hi => (he i hi).2 v hv) (by positivity) (by positivity) hi
    have e₁ := g₂ v hv
    (try dsimp only at e₁ ⊢)
    unfold FX
    generalize FC (fun i => val (b i) v) (fun i => val (e' i) v) (fun i => (z i:ℝ)/2^104) i = A at *
    generalize FC (fun i => BX R L U₀ x z i v) (fun i => DX R L U₀ U₁ x z i v) (fun i => (z i:ℝ)/2^104) i = A' at *
    rw [show val (p i) v-A'*f₀ = (val (p i) v-A*f₀)+(A-A')*f₀ by ring]
    refine (abs_add_le _ _).trans ((add_le_add e₁ (d:=(2568*(1/2^69)+5136*(1/2^57))*(1/40000)) ?_).trans (by norm_num))
    rw [abs_mul,abs_of_nonneg hk.f0.1]; exact mul_le_mul this hk.f0.2 hk.f0.1 (by positivity)
  · have := PC_diff (Z:=fun i => (z i:ℝ)/2^104) (fun i hi => (hb i hi).2 v hv) (fun i hi => (he i hi).2 v hv) (by positivity) hi
    have e₁ := g₄ v hv
    (try dsimp only at e₁ ⊢)
    unfold PX
    generalize PC (fun i => val (b i) v) (fun i => val (e' i) v) (fun i => (z i:ℝ)/2^104) i = A at *
    generalize PC (fun i => BX R L U₀ x z i v) (fun i => DX R L U₀ U₁ x z i v) (fun i => (z i:ℝ)/2^104) i = A' at *
    rw [show val (q i) v-A'*c₀ = (val (q i) v-A*c₀)+(A-A')*c₀ by ring]
    refine (abs_add_le _ _).trans ((add_le_add e₁ (d:=(8*(1/2^69)+16*(1/2^57))*(1/5000)) ?_).trans (by norm_num))
    rw [abs_mul,abs_of_nonneg hk.c0.1]; exact mul_le_mul this hk.c0.2 hk.c0.1 (by positivity)

/-! ### The points -/
/-- what `Front.site` gives for one point -/
def Sp (V : List ℕ) (p0 p1 : ℕ) (n : Nd) (o χ : ℝ → ℝ) : Prop := (∀ k : ℕ → ℕ → Bool, Pan.site false V p0 p1 n k = false ∨
    ∃ s X, Pan.site false V p0 p1 n k = k s X ∧ Has s o (1/2^66) ∧ Has X χ (1/2^66)) ∧ ∀ v : ℝ, |v| ≤ 1 → |o v| ≤ 0.2701 ∧ |χ v| ≤ 2^6
/-- shift -/
def Mv (shift : ℕ) (μ : ℝ → ℝ) : Prop := Has shift μ (1/2^72) ∧ ∀ v : ℝ, |v| ≤ 1 → |μ v| ≤ 2^6
theorem pt_of {shift s X : ℕ} {μ o χ : ℝ → ℝ} (hμ : Mv shift μ) (hs : Has s o (1/2^66)) (hX : Has X χ (1/2^66)) (hb : ∀ v : ℝ, |v| ≤ 1 → |o v| ≤ 0.2701 ∧ |χ v| ≤ 2^6) :
    Pt shift s X := by
  have a₁ := has_val hμ.1
  have a₂ := has_val hs
  have a₃ := has_val hX
  have key : ∀ {a b r A : ℝ}, |a-b| ≤ r → |b| ≤ A → |a| ≤ A+r := fun {a b r A} h h' => by
    have := abs_sub_abs_le_abs_sub a b; linarith
  exact ⟨a₁.1,a₂.1,a₃.1,fun v hv => (key (a₂.2 v hv) (hb v hv).1).trans (by norm_num),fun v hv => (key (a₁.2 v hv) (hμ.2 v hv)).trans (by norm_num),
    fun v hv => (key (a₃.2 v hv) (hb v hv).2).trans (by norm_num)⟩
/-- a row polynomial at a point near the exact one -/
noncomputable def Rv (F : ℕ → ℝ) (s : ℝ) : ℝ := Real.exp (-(s^2/2))*∑ i ∈ range 20, F i*(4*s)^i
theorem poly_near {p : ℕ → ℕ} {G : ℕ → ℝ → ℝ} (hp : ∀ i < 20, At (p i) (G i) (1/2^59)) {s v : ℝ} (hv : |v| ≤ 1) (hs : |s| ≤ 0.2702) :
    |∑ i ∈ range 20, val (p i) v*(4*s)^i-∑ i ∈ range 20, G i v*(4*s)^i| ≤ 1/2^52 := by
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => 1/2^59*6) fun i hi => ?_).trans (by rw [sum_const,card_range]; norm_num))
  rw [←sub_mul,abs_mul]
  refine mul_le_mul ((hp i (mem_range.mp hi)).2 v hv) ?_ (abs_nonneg _) (by positivity)
  rw [abs_pow]
  have : |4*s| ≤ 1.0808 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
  exact (pow_le_pow_left₀ (abs_nonneg _) this i).trans ((pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le).trans (by norm_num))
theorem rowV_near {p : ℕ → ℕ} {G : ℕ → ℝ → ℝ} (hp : ∀ i < 20, At (p i) (G i) (1/2^59)) {s : ℕ} {v : ℝ} (hv : |v| ≤ 1) (hs : |val s v| ≤ 0.2702) :
    |rowV p s v-Rv (fun i => G i v) (val s v)| ≤ 1/2^52 := by
  unfold rowV Rv
  rw [←mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (val s v)])) (poly_near hp hv hs) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

variable {shift c : ℕ} {μ : ℝ → ℝ} {p : ℕ → ℕ} {G : ℕ → ℝ → ℝ} {V : List ℕ} {p0 p1' : ℕ}
/-- a force is small at a point -/
def Fo (G : ℕ → ℝ → ℝ) (μ : ℝ → ℝ) (c : ℕ) (o χ : ℝ → ℝ) (E : ℝ) : Prop := ∀ v : ℝ, |v| ≤ 1 → ∃ s, |s-o v| ≤ 1/2^66 ∧
  |Rv (fun i => G i v) s+((o v+μ v-5*χ v)/25+c/3375-12/5)| ≤ E+1/2^49
/-- `u` is a price at a point -/
def Pr (G : ℕ → ℝ → ℝ) (μ : ℝ → ℝ) (c : ℕ) (o χ : ℝ → ℝ) (u : ℕ) : Prop := PN u ∧ ∀ v : ℝ, |v| ≤ 1 → ∃ s, |s-o v| ≤ 1/2^66 ∧
  |val u v-(Rv (fun i => G i v) s+((o v+μ v)/5+c/675-12-χ v)^2)| ≤ 1/2^49
theorem hB_of (hp : ∀ i < 20, At (p i) (G i) (1/2^59)) (hG : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, G i v*(4*s)^i| ≤ 2^14) {s : ℕ}
    (hs : ∀ v : ℝ, |v| ≤ 1 → |val s v| ≤ 0.2702) : ∀ v : ℝ, |v| ≤ 1 → |∑ i ∈ range 20, val (p i) v*(4*val s v)^i| ≤ 2^15 := fun v hv => by
  have a := poly_near hp hv (hs v hv)
  have b := hG v _ hv (hs v hv)
  have := abs_sub_abs_le_abs_sub (∑ i ∈ range 20, val (p i) v*(4*val s v)^i) (∑ i ∈ range 20, G i v*(4*val s v)^i)
  norm_num at a b ⊢
  linarith
theorem site_at {a : Nd} {o χ : ℝ → ℝ} (hS : Sp V p0 p1' a o χ) {k : ℕ → ℕ → Bool} (h : Pan.site false V p0 p1' a k = true) :
    ∃ s X, k s X = true ∧ Has s o (1/2^66) ∧ Has X χ (1/2^66) := by
  rcases hS.1 k with h₁ | ⟨s,X,h₁,hs,hX⟩
  · rw [h₁] at h; exact absurd h Bool.false_ne_true
  · exact ⟨s,X,h₁ ▸ h,hs,hX⟩
theorem allS_cons (hμ : Mv shift μ) (hc : c ≤ 2^14) (hp : ∀ i < 20, At (p i) (G i) (1/2^59))
    (hG : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, G i v*(4*s)^i| ≤ 2^14) {e : ℕ} {a : Nd} {l : List Nd}
    (h : Pan.allS (desc 0 20 p) V p0 p1' shift c e (a::l) true = true) {o χ : ℝ → ℝ} (hS : Sp V p0 p1' a o χ) :
    Fo G μ c o χ (e/2^104) ∧ Pan.allS (desc 0 20 p) V p0 p1' shift c e l true = true := by
  have E : Pan.allS (desc 0 20 p) V p0 p1' shift c e (a::l) true = Pan.site false V p0 p1' a fun s X => Pan.forceT (desc 0 20 p) shift c s X fun F =>
    gd (norm1 e F) false (Pan.allS (desc 0 20 p) V p0 p1' shift c e l true) := rfl
  rw [E] at h
  obtain ⟨s,X,h₁,hs,hX⟩ := site_at hS h
  have P := pt_of hμ hs hX hS.2
  rcases forceT_ok P hc (fun i hi => (hp i hi).1) (hB_of hp hG P.sv) (fun F => gd (norm1 e F) false (Pan.allS (desc 0 20 p) V p0 p1' shift c e l true)) with h₂ | ⟨F,h₂,hF⟩
  · rw [h₂] at h₁; exact absurd h₁ Bool.false_ne_true
  rw [h₂,gd_eq] at h₁
  have h₃ : norm1 e F = true := by by_contra hc; rw [if_neg hc] at h₁; exact Bool.false_ne_true h₁
  rw [if_pos h₃] at h₁
  refine ⟨fun v hv => ⟨val s v,(has_val hs).2 v hv,?_⟩,h₁⟩
  have a₁ := norm1_pn h₃ hF.1 hv
  have a₂ := hF.2 v hv
  have a₃ := rowV_near hp hv (P.sv v hv)
  have a₄ := (has_val hs).2 v hv
  have a₅ := (has_val hμ.1).2 v hv
  have a₆ := (has_val hX).2 v hv
  (try dsimp only at a₂)
  generalize val F v = f at *
  generalize rowV p s v = r at *
  generalize Rv (fun i => G i v) (val s v) = r' at *
  generalize val s v = s' at *
  generalize val shift v = m' at *
  generalize val X v = x' at *
  generalize (e:ℝ)/2^104 = E' at *
  rw [abs_le] at a₁ a₂ a₃ a₄ a₅ a₆ ⊢
  norm_num at a₁ a₂ a₃ a₄ a₅ a₆ ⊢
  constructor <;> linarith [a₁.1,a₁.2,a₂.1,a₂.2,a₃.1,a₃.2,a₄.1,a₄.2,a₅.1,a₅.2,a₆.1,a₆.2]
theorem allS_ok (hμ : Mv shift μ) (hc : c ≤ 2^14) (hp : ∀ i < 20, At (p i) (G i) (1/2^59))
    (hG : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, G i v*(4*s)^i| ≤ 2^14) {e : ℕ} : ∀ (l : List Nd),
    Pan.allS (desc 0 20 p) V p0 p1' shift c e l true = true → (∀ n ∈ l, ∃ o χ, Sp V p0 p1' n o χ) → ∀ n ∈ l, ∀ o χ, Sp V p0 p1' n o χ → Fo G μ c o χ (e/2^104)
  | [], _, _, n, hn, _, _, _ => absurd hn List.not_mem_nil
  | a::l, h, H, n, hn, o, χ, hS => by
    obtain ⟨o',χ',hS'⟩ := H a List.mem_cons_self
    rcases List.mem_cons.mp hn with rfl | hn
    · exact (allS_cons hμ hc hp hG h hS).1
    · exact allS_ok hμ hc hp hG l (allS_cons hμ hc hp hG h hS').2 (fun n hn => H n (List.mem_cons_of_mem _ hn)) n hn o χ hS
theorem price_at (hμ : Mv shift μ) (hc : c ≤ 2^14) (hp : ∀ i < 20, At (p i) (G i) (1/2^59))
    (hG : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, G i v*(4*s)^i| ≤ 2^14) {a : Nd} {o χ : ℝ → ℝ} (hS : Sp V p0 p1' a o χ) {k : ℕ → Bool}
    (h : (Pan.site false V p0 p1' a fun s X => Pan.priceT (desc 0 20 p) shift c s X k) = true) : ∃ u, k u = true ∧ Pr G μ c o χ u := by
  obtain ⟨s,X,h₁,hs,hX⟩ := site_at hS h
  have P := pt_of hμ hs hX hS.2
  rcases priceT_ok P hc (fun i hi => (hp i hi).1) (hB_of hp hG P.sv) k with h₂ | ⟨F,h₂,hF⟩
  · rw [h₂] at h₁; exact absurd h₁ Bool.false_ne_true
  refine ⟨F,h₂ ▸ h₁,hF.1,fun v hv => ⟨val s v,(has_val hs).2 v hv,?_⟩⟩
  have a₂ := hF.2 v hv
  have a₃ := rowV_near hp hv (P.sv v hv)
  have a₄ := (has_val hs).2 v hv
  have a₅ := (has_val hμ.1).2 v hv
  have a₆ := (has_val hX).2 v hv
  have b₁ := (hS.2 v hv).1
  have b₂ := (hS.2 v hv).2
  have b₃ := hμ.2 v hv
  have hcr : (c:ℝ) ≤ 16384 := by exact_mod_cast hc.trans_eq (by norm_num)
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  (try dsimp only at a₂)
  generalize val F v = f at *
  generalize rowV p s v = r at *
  generalize Rv (fun i => G i v) (val s v) = r' at *
  generalize val s v = s' at *
  generalize val shift v = m' at *
  generalize val X v = x' at *
  generalize o v = o' at *
  generalize μ v = μ' at *
  generalize χ v = χ' at *
  set w := (s'+m')/5+c/675-12-x' with hw
  set w' := (o'+μ')/5+c/675-12-χ' with hw'
  have d₁ : |w-w'| ≤ 1/2^65 := by
    rw [hw,hw']
    rw [abs_le] at a₄ a₅ a₆ ⊢
    norm_num at a₄ a₅ a₆ ⊢
    constructor <;> linarith [a₄.1,a₄.2,a₅.1,a₅.2,a₆.1,a₆.2]
  have d₂ : |w+w'| ≤ 2^9 := by
    have : |w'| ≤ 2^7 := by
      rw [hw']
      rw [abs_le] at b₁ b₂ b₃ ⊢
      norm_num at b₁ b₂ b₃ ⊢
      constructor <;> linarith [b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2]
    have h' := (abs_add_le (w-w') (2*w'))
    rw [show w-w'+2*w' = w+w' by ring,abs_mul,abs_two] at h'
    norm_num at d₁ this ⊢; linarith
  have e : f-(r'+w'^2) = (f-(r+w^2))+(r-r')+(w-w')*(w+w') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a₂ a₃)) (d:=1/2^65*2^9) ?_).trans (by norm_num))
  rw [abs_mul]; exact mul_le_mul d₁ d₂ (abs_nonneg _) (by positivity)

/-! ### The row stage of one cell -/
/-- conclusions for a cell -/
structure CellOk (G H : ℕ → ℝ → ℝ) (μ : ℝ → ℝ) (c : ℕ) (V : List ℕ) (p0 p1 eN eS : ℕ) (st : Bool) (nds sp : List Nd) : Prop where
  nds : ∀ n ∈ nds, ∀ o χ, Sp V p0 p1 n o χ → Fo G μ c o χ (eN/2^104)
  sp : st = true → ∀ n ∈ sp, ∀ o χ, Sp V p0 p1 n o χ → Fo G μ c o χ (eS/2^104)
/-- the nine lists of the segments around the cell, for the sums `R`, `L` -/
structure Lists (S S' T T' : List (List ℕ)) (R L : Prs) (U₀ U₁ : ℕ) : Prop where
  b0 : Pan.nthL (Pan.nthD [] S 0) 0 = U₀
  d0 : Pan.nthL (Pan.nthD [] S 0) 1 = U₁
  R1 : Pan.addZ (Pan.nthD [] S 1) (Pan.nthD [] S' 3) = DL p1 R
  R2 : Pan.addZ (Pan.nthD [] S 2) (Pan.nthD [] S' 4) = DL p2 R
  L1 : Pan.addZ (Pan.nthD [] T 5) (Pan.nthD [] T' 7) = DL p1 L
  L2 : Pan.addZ (Pan.nthD [] T 6) (Pan.nthD [] T' 8) = DL p2 L
theorem rowD_ok {S S' T T' : List (List ℕ)} {ke f c' ko : ℕ} {f₀ c₀ : ℝ} {rw : List (ℕ × ℕ)} {nds sp : List Nd} {le ri : Nd} {eN eS : ℕ} {st : Bool}
    (hl : Lists S S' T T' R L U₀ U₁) (h : SumsOk R L U₀ U₁ ke z) (hk : KOk f c' f₀ c₀) (hμ : Mv shift μ) (hc : c ≤ 2^14)
    (hF : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, FX R L U₀ U₁ (4*c) z i v*f₀*(4*s)^i| ≤ 2^14)
    (hP : ∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ i ∈ range 20, PX R L U₀ U₁ (4*c) z i v*c₀*(4*s)^i| ≤ 2^14)
    (hn : ∀ n ∈ nds, ∃ o χ, Sp V p0 p1' n o χ) (hs : ∀ n ∈ sp, ∃ o χ, Sp V p0 p1' n o χ) {ol χl or χr : ℝ → ℝ}
    (h₁ : Sp V p0 p1' le ol χl) (h₂ : Sp V p0 p1' ri or χr) {k : ℕ → ℕ → Bool}
    (hh : Pan.rowD ⟨rw,2^104,ke,ko,desc 0 20 z,Pan.pcs (asc 0 20 z) 0 0 0 0,⟨f,c'⟩,sp,le,ri⟩ nds shift c eN eS st V p0 p1' S S' T T' k = true) :
    CellOk (fun i v => FX R L U₀ U₁ (4*c) z i v*f₀) (fun i v => PX R L U₀ U₁ (4*c) z i v*c₀) μ c V p0 p1' eN eS st nds sp ∧
    ∃ u v, k u v = true ∧ Pr (fun i v => PX R L U₀ U₁ (4*c) z i v*c₀) μ c ol χl u ∧ Pr (fun i v => PX R L U₀ U₁ (4*c) z i v*c₀) μ c or χr v := by
  have E : Pan.rowD ⟨rw,2^104,ke,ko,desc 0 20 z,Pan.pcs (asc 0 20 z) 0 0 0 0,⟨f,c'⟩,sp,le,ri⟩ nds shift c eN eS st V p0 p1' S S' T T' k =
    (Pan.fL false (Pan.momsD (2^104*Pan.nthL (Pan.nthD [] S 0) 0) ke (Pan.addZ (Pan.nthD [] S 1) (Pan.nthD [] S' 3)) (Pan.addZ (Pan.nthD [] T 5) (Pan.nthD [] T' 7))) fun ms =>
      Pan.fL false (Pan.momsD (2^104*Pan.nthL (Pan.nthD [] S 0) 1) ke (Pan.addZ (Pan.nthD [] S 2) (Pan.nthD [] S' 4)) (Pan.addZ (Pan.nthD [] T 6) (Pan.nthD [] T' 8))) fun ds =>
      Pan.cent (4*c) ms ds (desc 0 20 z) [] [] fun B D => List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
        Pan.polys ⟨f,c'⟩ (Pan.pcs (asc 0 20 z) 0 0 0 0) B N0 N0 (Pan.revL (Pan.revL D' []) [N0]) d0 N0 [] [] fun P Q => Pan.fL false P fun P => Pan.fL false Q fun Q =>
          gd (Pan.allS P V p0 p1' shift c eN nds true) false (gd (gd st true (Pan.allS P V p0 p1' shift c eS sp true)) false
          (Pan.site false V p0 p1' le fun s X => Pan.priceT Q shift c s X fun u => Pan.site false V p0 p1' ri fun s X => Pan.priceT Q shift c s X fun v => k u v))) D) := rfl
  rw [E,hl.b0,hl.d0,hl.R1,hl.R2,hl.L1,hl.L2] at hh
  rcases coef_ok hk (x:=4*c) (by omega) h _ with h₃ | ⟨p,q,h₃,h₄⟩
  · rw [h₃] at hh; exact absurd hh Bool.false_ne_true
  rw [h₃,fL_eq,fL_eq,gd_eq,gd_eq] at hh
  have hp := fun i hi => (h₄ i hi).1
  have hq := fun i hi => (h₄ i hi).2
  have a₁ : Pan.allS (desc 0 20 p) V p0 p1' shift c eN nds true = true := by by_contra hc; rw [if_neg hc] at hh; exact Bool.false_ne_true hh
  rw [if_pos a₁] at hh
  have a₂ : (gd st true (Pan.allS (desc 0 20 p) V p0 p1' shift c eS sp true)) = true := by by_contra hc; rw [if_neg hc] at hh; exact Bool.false_ne_true hh
  rw [if_pos a₂] at hh
  obtain ⟨u,b₁,hu⟩ := price_at hμ hc hq hP h₁ hh
  obtain ⟨w,b₂,hw⟩ := price_at hμ hc hq hP h₂ b₁
  refine ⟨⟨allS_ok hμ hc hp hF nds a₁ hn,fun hst => ?_⟩,u,w,b₂,hu,hw⟩
  rw [gd_eq,if_pos hst] at a₂
  exact allS_ok hμ hc hp hF sp a₂ hs
end PanD

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP70Table
public import WitsBenchmark.W19BridgeShift
public import WitsBenchmark.W19BaseTrial

@[expose] public section

/-! Nodes, travel bounds and the logistic shift of a table.
On the cluster: `StubShift` is part of `V14NewGramAbstractTransform`. -/
namespace W19.Table
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff rootW weightW meshScale ruleScale_pos nodes_checked)
open Wits.Gaussian.V14.Outer (Polynomial)
open Wits.Gaussian.V14.Outer.Debit.Moving.Trial (speed)
open Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic (Admissible Spaced)
variable {n m : ℕ}

/-! ### The quadrature rule -/
def nodeOK (N : Node) (u w : ℤ) : Bool :=
  decide (|u*2^56-N.u*meshScale| ≤ meshScale) && decide (|(meshScale-u)*2^56-2*meshScale*N.p| ≤ 2*meshScale) &&
  decide (|(meshScale+u)*2^56-2*meshScale*N.q| ≤ 2*meshScale) &&
  decide (|w*2^62-10*meshScale*N.w| ≤ 10*meshScale) && decide (0 ≤ w)
def nodesOK (l : List Node) : Bool :=
  Nat.beq l.length 48 && decide (∀ k : Fin 48, nodeOK (l.getD k ⟨0,0,0,0⟩) (rootW k) (weightW k) = true)
theorem nodeOK_ok {N : Node} {u w : ℤ} (h : nodeOK N u w = true) :
    NodeOK N ((u:ℝ)/meshScale) ((w:ℝ)/meshScale) := by
  simp only [nodeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  have hp := ruleScale_pos
  have key : ∀ (y : ℝ) (c : ℝ), 0 < c → |y*c| ≤ c → |y| ≤ 1 := fun y c hc hy => by
    rw [abs_mul,abs_of_pos hc] at hy
    exact le_of_mul_le_mul_right (by linarith) hc
  have g₁ : |((u*2^56-N.u*meshScale:ℤ):ℝ)| ≤ (meshScale:ℝ) := by exact_mod_cast h₁
  have g₂ : |(((meshScale-u)*2^56-2*meshScale*N.p:ℤ):ℝ)| ≤ 2*(meshScale:ℝ) := by exact_mod_cast h₂
  have g₃ : |(((meshScale+u)*2^56-2*meshScale*N.q:ℤ):ℝ)| ≤ 2*(meshScale:ℝ) := by exact_mod_cast h₃
  have g₄ : |((w*2^62-10*meshScale*N.w:ℤ):ℝ)| ≤ 10*(meshScale:ℝ) := by exact_mod_cast h₄
  push_cast at g₁ g₂ g₃ g₄
  generalize (meshScale:ℝ) = s at hp g₁ g₂ g₃ g₄
  refine ⟨key _ s hp ?_,key _ (2*s) (by linarith) ?_,key _ (2*s) (by linarith) ?_,
    key _ (10*s) (by linarith) ?_,div_nonneg (by exact_mod_cast h₅) hp.le⟩
  · convert g₁ using 2
    field_simp
    ring
  · convert g₂ using 2
    field_simp
    ring
  · convert g₃ using 2
    field_simp
    ring
  · convert g₄ using 2
    field_simp
    ring
theorem nodesOK_ok {l : List Node} (h : nodesOK l = true) :
    Fam 48 l fun k N => NodeOK N (ruleU k) (ruleW k) := by
  rw [nodesOK,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at h
  refine ⟨h.1,fun k hk => ?_⟩
  have hk' : k < 48 := h.1 ▸ hk
  have h₁ := nodeOK_ok (h.2 ⟨k,hk'⟩)
  have h₂ : l.getD k ⟨0,0,0,0⟩ = l[k] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
  have h₃ : ruleU k = ruleNode ⟨k,hk'⟩ := dif_pos hk'
  have h₄ : ruleW k = ruleCoeff ⟨k,hk'⟩ := dif_pos hk'
  dsimp only at h₁ ⊢
  rw [h₃,h₄]
  rw [h₂] at h₁
  exact h₁
theorem ruleW_nonneg (k : ℕ) : 0 ≤ ruleW k := by
  unfold ruleW
  split
  · rename_i h
    linarith [(nodes_checked ⟨k,h⟩).1]
  · exact le_rfl

/-! ### Travel of an observed node -/
theorem reach_eq (T : Table) (k : ℕ) :
    T.reach k = ∑ j ∈ range T.n, if T.sel.getD j 0+1 = k then T.radOf j else 0 := by
  unfold reach
  induction T.n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih,sum_range_succ,List.foldl_cons,List.foldl_nil]
    cases h : Nat.beq (T.sel.getD n 0+1) k
    · rw [if_neg (fun e => by rw [e] at h; simp at h)]
      rfl
    · rw [if_pos (Nat.eq_of_beq_eq_true h)]
      rfl

variable {T : Table} {cuts : Fin (m+2) → List ℤ} {cells : Fin (m+1) → Polynomial}
  {sel : Fin n → Fin m} {mat : Fin (m+1) → Fin n → ℤ} {v : Fin n → ℝ} {a x r zw zs : ℝ}

theorem speed_reach (hT : T.Holds cuts cells sel mat) (hv : T.Cap v) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (k : Fin (m+2)) : |a*speed sel v k| *2^56 ≤ T.reach k := by
  rw [←velR_eq hT (v:=v) (a:=a) (x:=0) (r:=0) (zw:=0) (zs:=0) k,reach_eq]
  unfold velR
  push_cast
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' : j < n := hT.n_eq ▸ mem_range.mp hj
  split
  · have h : (T.pt v a 0 0 0 0).s j = a*v ⟨j,hj'⟩ := dif_pos hj'
    rw [h,abs_mul,abs_of_nonneg ha.1]
    have h₁ : a*|v ⟨j,hj'⟩| ≤ |v ⟨j,hj'⟩| := mul_le_of_le_one_left (abs_nonneg _) ha.2
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hv ⟨j,hj'⟩).2)
  · simp

theorem travel_ok {i : ℕ} {N : Node} {u w d₀ d₁ : ℝ} (hN : NodeOK N u w) (hu : |u| ≤ 1)
    (h₀ : |d₀| *2^56 ≤ T.reach i) (h₁ : |d₁| *2^56 ≤ T.reach (i+1)) :
    |mixR d₀ d₁ u| *2^56+T.skew ≤ T.travel i N := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hu' := abs_le.mp hu
  have toNat_le : ∀ (y : ℝ) (p : ℤ), |y*2^56-p| ≤ 1 → y*2^56 ≤ ((p+1).toNat:ℝ) := fun y p hy => by
    have g₁ := (abs_le.mp hy).2
    have g₂ : ((p+1:ℤ):ℝ) ≤ (((p+1).toNat:ℤ):ℝ) := by exact_mod_cast Int.self_le_toNat (p+1)
    push_cast at g₂
    have g₃ : ((((p+1).toNat:ℕ):ℤ):ℝ) = ((p+1).toNat:ℝ) := Int.cast_natCast _
    linarith
  have a₀ := toNat_le _ _ hN.p
  have a₁ := toNat_le _ _ hN.q
  have b₀ : |(1-u)/2*d₀| *2^56*2^56 ≤ ((N.p+1).toNat:ℝ)*T.reach i := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ (1-u)/2)]
    calc _ = (1-u)/2*2^56*(|d₀| *2^56) := by ring
      _ ≤ _ := mul_le_mul a₀ h₀ (by positivity) (Nat.cast_nonneg _)
  have b₁ : |(1+u)/2*d₁| *2^56*2^56 ≤ ((N.q+1).toNat:ℝ)*T.reach (i+1) := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ (1+u)/2)]
    calc _ = (1+u)/2*2^56*(|d₁| *2^56) := by ring
      _ ≤ _ := mul_le_mul a₁ h₁ (by positivity) (Nat.cast_nonneg _)
  have c₀ := abs_add_le ((1-u)/2*d₀) ((1+u)/2*d₁)
  set s := (N.p+1).toNat*T.reach i+(N.q+1).toNat*T.reach (i+1) with hs
  have c₁ : (s:ℝ) ≤ ((s/2^56+1:ℕ):ℝ)*2^56 := by
    have g₁ := Nat.lt_div_mul_add (a:=s) (b:=2^56) (by positivity)
    have g₂ : s ≤ (s/2^56+1)*2^56 := by
      rw [Nat.add_mul,Nat.one_mul]
      exact g₁.le
    have g₃ : (s:ℝ) ≤ (((s/2^56+1)*2^56:ℕ):ℝ) := Nat.cast_le.mpr g₂
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at g₃
    exact g₃
  have c₂ : (s:ℝ) = ((N.p+1).toNat:ℝ)*T.reach i+((N.q+1).toNat:ℝ)*T.reach (i+1) := by
    rw [hs]
    push_cast
    ring
  have c₃ : (T.travel i N:ℝ) = ((s/2^56+1:ℕ):ℝ)+T.skew := Nat.cast_add _ _
  rw [c₃]
  refine add_le_add_left (le_of_mul_le_mul_right ?_ hp) _
  change |(1-u)/2*d₀+(1+u)/2*d₁| *2^56*2^56 ≤ ((s/2^56+1:ℕ):ℝ)*2^56
  refine le_trans ?_ c₁
  rw [c₂]
  calc _ ≤ (|(1-u)/2*d₀|+|(1+u)/2*d₁|)*2^56*2^56 := by gcongr
    _ = |(1-u)/2*d₀| *2^56*2^56+|(1+u)/2*d₁| *2^56*2^56 := by ring
    _ ≤ _ := add_le_add b₀ b₁

/-! ### The logistic shift -/
def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n+f n
theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN,sum_range_succ,ih]
/-- Sizes of the levels and of their differences; the last axis is not used. -/
def shiftOK (T : Table) (d : ℕ) : Bool :=
  (T.V.all fun l => Nat.ble l.length (T.n+1)) &&
  ((List.range (d+1)).all fun i => Nat.ble (1000*sumN (fun j => (T.level i j).natAbs) (T.n+1)) (431*2^56)) &&
  (List.range d).all fun i =>
    Nat.ble (1000*sumN (fun j => (T.level (i+1) j-T.level i j).natAbs) (T.n+1)) (341*2^56)
/-- The levels as real numbers, without the axis of the observed node. -/
noncomputable def ordR' (T : Table) (v : Fin n → ℝ) (a zw : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (T.n+1), (T.level i j:ℝ)/2^56*(T.pt v a 0 0 zw 0).z j

theorem form_le {z : ℕ → ℝ} (hz : ∀ j, |z j| ≤ 1) (f : ℕ → ℤ) (k c : ℕ)
    (h : 1000*sumN (fun j => (f j).natAbs) k ≤ c*2^56) :
    |∑ j ∈ range k, (f j:ℝ)/2^56*z j| ≤ (c:ℝ)/1000 := by
  have h₁ : |∑ j ∈ range k, (f j:ℝ)/2^56*z j| ≤ ∑ j ∈ range k, ((f j).natAbs:ℝ)/2^56 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^56),natAbs_real]
    exact mul_le_of_le_one_right (by positivity) (hz j)
  refine h₁.trans ?_
  rw [←sum_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [sumN_eq] at h
  have h₂ : ((1000*∑ j ∈ range k, (f j).natAbs:ℕ):ℝ) ≤ ((c*2^56:ℕ):ℝ) := Nat.cast_le.mpr h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h₂
  linarith

theorem level_last (h : ∀ l ∈ T.V, l.length ≤ T.n+1) (i : ℕ) : T.level i (T.n+1) = 0 := by
  unfold level
  have h₁ : (T.V.getD i []).length ≤ T.n+1 :=
    getD_all (q:=fun l : List ℤ => l.length ≤ T.n+1) h (Nat.zero_le _) i
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none h₁]
  rfl
theorem levelR_eq (hn : T.n = n) (h : ∀ l ∈ T.V, l.length ≤ T.n+1) (i : ℕ) :
    T.levelR (T.pt v a x r zw zs) i = T.ordR' v a zw i := by
  unfold levelR ordR'
  rw [sum_range_succ,level_last h,Int.cast_zero,zero_div,zero_mul,add_zero]
  refine sum_congr rfl fun j hj => ?_
  congr 1
  have hj' : j ≤ n := by
    have := mem_range.mp hj
    omega
  simp only [pt]
  rcases hj'.lt_or_eq with h₁ | h₁
  · rw [dif_pos h₁,dif_pos h₁]
  · rw [dif_neg (by omega),dif_neg (by omega),if_pos h₁,if_pos h₁]

def spacedOK : List (ℤ × Q) → Bool
  | [] => true
  | [_] => true
  | s::t::l => decide (599*2^57 ≤ 100*(t.1-s.1)) && spacedOK (t::l)
theorem spacedOK_ok : ∀ (l : List (ℤ × Q)), spacedOK l = true → ∀ i, i+1 < l.length →
    599*2^57 ≤ 100*((Bridge.stepAt l (i+1)).1-(Bridge.stepAt l i).1)
  | [],_,i,h => absurd h (by simp)
  | [_],_,i,h => absurd h (by simp)
  | s::t::l,h,i,hi => by
    rw [spacedOK,Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact spacedOK_ok (t::l) h.2 i (by simpa using hi)

/-- The cuts of the stored steps as real numbers. -/
noncomputable def stepB (P : Panel) (d : ℕ) (i : Fin d) : ℝ := ((Bridge.stepAt P.steps i).1:ℝ)/2^57
theorem spaced_ok {P : Panel} {d : ℕ} (hd : P.steps.length = d) (h : spacedOK P.steps = true) :
    Spaced (stepB P d) := by
  have key : ∀ i j : ℕ, i ≤ j → j < d →
      ((Bridge.stepAt P.steps i).1:ℝ)/2^57-5.99*(i:ℝ) ≤ ((Bridge.stepAt P.steps j).1:ℝ)/2^57-5.99*(j:ℝ) := by
    intro i j hij
    induction j,hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      have h₁ : (599*2^57:ℝ) ≤ 100*(((Bridge.stepAt P.steps (j+1)).1:ℝ)-((Bridge.stepAt P.steps j).1:ℝ)) := by
        exact_mod_cast spacedOK_ok _ h j (hd ▸ hj)
      push_cast
      rw [←sub_nonneg]
      have h₂ : ((Bridge.stepAt P.steps (j+1)).1:ℝ)/2^57-5.99*((j:ℝ)+1)-
          (((Bridge.stepAt P.steps j).1:ℝ)/2^57-5.99*(j:ℝ)) =
          (100*(((Bridge.stepAt P.steps (j+1)).1:ℝ)-((Bridge.stepAt P.steps j).1:ℝ))-599*2^57)/(100*2^57) := by
        field_simp
        ring
      rw [h₂]
      exact div_nonneg (by linarith) (by positivity)
  exact fun i j hij => key i j hij j.isLt

/-- Smallness and spacing required by the project's transformation. -/
theorem admissible_ok {P : Panel} {d : ℕ} (hd : P.steps.length = d) (h : spacedOK P.steps = true)
    (hs : T.shiftOK d = true) (hz : ∀ j, |(T.pt v a 0 0 zw 0).z j| ≤ 1) :
    Admissible (stepB P d) fun i => T.ordR' v a zw i := by
  simp only [shiftOK,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.ble_eq] at hs
  obtain ⟨⟨-,h₁⟩,h₂⟩ := hs
  refine ⟨spaced_ok hd h,fun i => ?_,fun i => ?_⟩
  · exact (form_le hz _ _ _ (h₁ i i.isLt)).trans (by norm_num)
  · refine le_trans (le_of_eq ?_) ((form_le hz (fun j => T.level (i+1) j-T.level i j) _ _ (h₂ i i.isLt)).trans
      (by norm_num : ((341:ℕ):ℝ)/1000 ≤ 0.341))
    congr 1
    change T.ordR' v a zw (i+1)-T.ordR' v a zw i = _
    unfold ordR'
    rw [←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring

theorem steps_getD {S : Shape} {M : Marks S.L} : ∀ {l : List (ℤ × Q)} {δ : ℕ → ℝ}, HasS S M δ l →
    ∀ i < l.length, Mem S M 56 (δ i) (Bridge.stepAt l i).2
  | [],_,_,i,h => absurd h (by simp)
  | _::_,_,h,0,_ => h.1
  | _::l,_,h,i+1,hi => steps_getD (l:=l) h.2 i (by simpa using hi)
end W19.Table

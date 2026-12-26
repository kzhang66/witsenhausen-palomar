/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19Node

@[expose] public section

/-! The stored data of one cell, computed from its geometry. -/
namespace W19
open Finset
set_option autoImplicit false
variable {S : Shape} {M : Marks S.L}

/-- Weight, logarithm and signal of every node. -/
def Geo.nodes (S : Shape) (G : Geo) (ns : List Node) : List (Q × Q × Q) :=
  ns.map fun N => (G.mix S N).force fun m =>
    (G.weight S N).force fun w => (S.tidy (S.logW (G.pos S N m))).force fun x =>
    (G.sig S N m).force fun s => (w,x,s)

def maxN {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) : ℕ := l.foldl (fun n x => max n (f x)) a
def maxZ {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) : ℤ := l.foldl (fun n x => max n (f x)) a
theorem maxN_ge {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    a ≤ maxN f l a ∧ ∀ x ∈ l, f x ≤ maxN f l a := by
  induction l generalizing a with
  | nil => simp [maxN]
  | cons y l ih =>
    have h := ih (max a (f y))
    refine ⟨(le_max_left _ _).trans h.1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h.1
    · exact h.2 x hx
theorem maxZ_ge {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) :
    a ≤ maxZ f l a ∧ ∀ x ∈ l, f x ≤ maxZ f l a := by
  induction l generalizing a with
  | nil => simp [maxZ]
  | cons y l ih =>
    have h := ih (max a (f y))
    refine ⟨(le_max_left _ _).trans h.1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h.1
    · exact h.2 x hx

/-- The reference logarithm: the linear part of a weighted mean, with constant `m₀`. -/
def tauSum : List ℕ → List (Q × Q × Q) → Q
  | w::ws,n::P => ((n.2.1.straight).times w).add (tauSum ws P)
  | _,_ => zeroQ
def mkCell (S : Shape) (MS : ℕ) (um m₀ : ℤ) (ws : List ℕ) (bz : ℕ) (P : List (Q × Q × Q)) : Cell :=
  let c := (P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2
  (⟨um,c.b,0,c.w,0,0⟩ : Q).force fun U =>
  (S.down 56 (tauSum ws P)).force fun t =>
  (⟨m₀,t.b,0,t.w,0,0⟩ : Q).force fun tau =>
  forceL (P.map fun n => S.tidy (n.2.2.sub U)) fun be =>
  forceL ((sumLists (List.zipWith (fun (n : Q × Q × Q) (p : Q) =>
    S.pows (p.times 4) (MS+5) (S.mul n.1 (S.gexp ((n.2.1.sub tau).add (S.sq p))))) P be)
      (List.replicate (MS+5) zeroQ)).map S.tidy) fun mu =>
  ⟨U,tau,mu,maxN Q.mag be 0,bz,(mu.getD 0 zeroQ).mag,maxZ (fun n => n.2.1.a+n.2.1.dev) P (-(2^70))⟩

/-- Some real number belongs to the pack. -/
def Good (S : Shape) (M : Marks S.L) (A : Q) : Prop := ∃ y, Mem S M 0 y A
theorem Mem.rescale {e : ℕ} (e' : ℕ) {x : ℝ} {A : Q} (h : Mem S M e x A) :
    Mem S M e' (x*2^e/2^e') A := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  rwa [div_mul_cancel₀ _ (by positivity : (2:ℝ)^e' ≠ 0)]
theorem Mem.good {e : ℕ} {x : ℝ} {A : Q} (h : Mem S M e x A) : Good S M A := ⟨_,h.rescale 0⟩
theorem Good.mem {A : Q} (h : Good S M A) (e : ℕ) : ∃ x, Mem S M e x A := by
  obtain ⟨y,hy⟩ := h
  exact ⟨_,hy.rescale e⟩

theorem tauSum_ok (ws : List ℕ) (P : List (Q × Q × Q)) (h : ∀ n ∈ P, Good S M n.2.1) :
    Good S M (tauSum ws P) := by
  induction P generalizing ws with
  | nil => cases ws <;> exact ⟨0,zeroQ_ok S M 0⟩
  | cons n P ih =>
    cases ws with
    | nil => exact ⟨0,zeroQ_ok S M 0⟩
    | cons w ws =>
      obtain ⟨x,hx⟩ := h n List.mem_cons_self
      obtain ⟨y,hy⟩ := hx.straight
      obtain ⟨z,hz⟩ := ih ws fun a ha => h a (List.mem_cons_of_mem _ ha)
      exact ⟨_,(hy.times w).add hz⟩

/-- Real data of the nodes: `W` includes the exponential of the logarithm. -/
theorem mkCell_ok (hS : S.Fits) (hs : S.s = 56) {MS bz : ℕ} {um m₀ : ℤ} {ws : List ℕ}
    {P : List (Q × Q × Q)} {w x s : ℕ → ℝ}
    (hP : Fam 48 P (fun k n => Mem S M 56 (w k) n.1 ∧ Mem S M 56 (x k) n.2.1 ∧ Mem S M 56 (s k) n.2.2))
    (hw : ∀ k, 0 ≤ w k) :
    ∃ U τ : ℝ, (∀ k < 48, |s k-U| *2^56 ≤ (mkCell S MS um m₀ ws bz P).b) ∧
      (∀ k < 48, x k*2^56 ≤ (mkCell S MS um m₀ ws bz P).lx) ∧
      CellOK S M MS (mkCell S MS um m₀ ws bz P) U τ
        (fun k => w k*Real.exp (x k)*Real.exp (-((s k-U)^2/2)-τ)) (fun k => s k-U) := by
  have hf56 : 56 ≤ S.F.k := by have := hS.wide; omega
  have mem : ∀ n ∈ P, ∃ k < 48, Mem S M 56 (w k) n.1 ∧ Mem S M 56 (x k) n.2.1 ∧
      Mem S M 56 (s k) n.2.2 := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hn
    exact ⟨k,hP.1 ▸ hk,hP.2 k hk⟩
  -- centre
  have h24 : 24 < P.length := by rw [hP.1]; norm_num
  have hc : P.getD 24 (zeroQ,zeroQ,zeroQ) = P[24] := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h24]
    rfl
  set c := (P.getD 24 (zeroQ,zeroQ,zeroQ)).2.2 with hcc
  have hcm : Mem S M 56 (s 24) c := by rw [hcc,hc]; exact (hP.2 24 h24).2.2
  obtain ⟨U,hU⟩ := hcm.linear um
  -- reference logarithm
  obtain ⟨t₀,ht₀⟩ := (tauSum_ok (S:=S) (M:=M) ws P fun n hn => by
    obtain ⟨k,_,h⟩ := mem n hn
    exact h.2.1.good).mem (56+56)
  obtain ⟨τ,hτ⟩ := (Mem.down hS hf56 ht₀).linear m₀
  set Uq : Q := ⟨um,c.b,0,c.w,0,0⟩ with hUq
  set tq : Q := ⟨m₀,(S.down 56 (tauSum ws P)).b,0,(S.down 56 (tauSum ws P)).w,0,0⟩ with htq
  set be := P.map fun n => S.tidy (n.2.2.sub Uq) with hbe
  have fbe : Fam 48 be (fun k p => Mem S M 56 (s k-U) p) :=
    hP.map _ fun k n _ h => (h.2.2.sub hU).tidy hS
  set ls := List.zipWith (fun (n : Q × Q × Q) (p : Q) =>
    S.pows (p.times 4) (MS+5) (S.mul n.1 (S.gexp ((n.2.1.sub tq).add (S.sq p))))) P be with hls
  set z : ℕ → ℝ := fun k => w k*Real.exp (x k)*Real.exp (-((s k-U)^2/2)-τ) with hz
  have fls : Fam 48 ls (fun k l => HasL S M 56 (fun m => z k*(4*(s k-U))^m) l ∧ l.length = MS+5) := by
    refine hP.zip fbe _ fun k n p _ h hp => ?_
    have h₁ := h.1.times' hS hs (((h.2.1.sub hτ).add (hp.sq hS hs)).gexp hS hs)
    have h₂ : w k*Real.exp (x k-τ+-((s k-U)^2/2)) = z k := by
      simp only [hz]
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring
    rw [h₂] at h₁
    have h₃ : Mem S M 56 (4*(s k-U)) (p.times 4) := by
      have := hp.times 4
      simpa using this
    exact pows_ok hS hs h₃ (MS+5) h₁
  have hzero : HasL S M 56 (fun _ => (0:ℝ)) (List.replicate (MS+5) zeroQ) := by
    generalize MS+5 = n
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨zeroQ_ok S M 56,ih⟩
  have hsum := sumLists_ok (n:=MS+5) ls (x:=fun k m => z k*(4*(s k-U))^m) (fun k hk => fls.2 k hk) hzero
    List.length_replicate
  set mu := (sumLists ls (List.replicate (MS+5) zeroQ)).map S.tidy with hmu
  have hmu₁ : HasL S M 56 (fun m => ∑ k : Fin 48, z k*(4*(s k-U))^m) mu := by
    have h₁ := hsum.1.tidy hS
    rw [fls.1] at h₁
    have he : (fun m => (0:ℝ)+∑ k ∈ range 48, z k*(4*(s k-U))^m) =
        fun m => ∑ k : Fin 48, z k*(4*(s k-U))^m := by
      funext m
      rw [zero_add,Finset.sum_range]
    rwa [he] at h₁
  have hmu₂ : mu.length = MS+5 := by rw [hmu,List.length_map,hsum.2]
  have hE : mkCell S MS um m₀ ws bz P =
      ⟨Uq,tq,mu,maxN Q.mag be 0,bz,(mu.getD 0 zeroQ).mag,maxZ (fun n => n.2.1.a+n.2.1.dev) P (-(2^70))⟩ := by
    unfold mkCell
    simp only [Q.force_eq,forceL_eq]
    rfl
  have hb : ∀ k < 48, |s k-U| *2^56 ≤ ((maxN Q.mag be 0:ℕ):ℝ) := by
    intro k hk
    have hk' : k < be.length := fbe.1.symm ▸ hk
    have h₁ := (fbe.2 k hk').abs
    have h₂ := (maxN_ge Q.mag be 0).2 _ (List.getElem_mem hk')
    exact h₁.trans (by exact_mod_cast h₂)
  have hz₀ : ∀ k, 0 ≤ z k := fun k => by
    have := hw k
    simp only [hz]
    positivity
  refine ⟨U,τ,?_,?_,?_⟩
  · rw [hE]
    exact hb
  · rw [hE]
    intro k hk
    have hk' : k < P.length := hP.1.symm ▸ hk
    have h₁ := (abs_le.mp (hP.2 k hk').2.1.dev).2
    have h₂ := (maxZ_ge (fun n : Q × Q × Q => n.2.1.a+n.2.1.dev) P (-(2^70))).2 _ (List.getElem_mem hk')
    have h₃ : (((P[k].2.1.a+P[k].2.1.dev:ℤ)):ℝ) ≤
        ((maxZ (fun n : Q × Q × Q => n.2.1.a+n.2.1.dev) P (-(2^70)):ℤ):ℝ) := by exact_mod_cast h₂
    push_cast at h₃
    refine le_trans ?_ h₃
    linarith
  · rw [hE]
    refine ⟨hU,hτ,hmu₁,hmu₂,fun k => hz₀ k,fun k => hb k k.isLt,?_⟩
    cases hm : mu with
    | nil => rw [hm] at hmu₂; simp at hmu₂
    | cons p l =>
      rw [hm] at hmu₁
      have h₁ := hmu₁.1.abs
      have h₂ : ∑ k : Fin 48, z k*(4*(s k-U))^0 = ∑ k : Fin 48, z k := by simp
      beta_reduce at h₁
      rw [h₂,abs_of_nonneg (sum_nonneg fun (k : Fin 48) _ => hz₀ k)] at h₁
      simpa using h₁

end W19

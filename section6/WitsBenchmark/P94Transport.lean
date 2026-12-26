/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP95AtlasBooks
public import WitsBenchmark.P94Voucher

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.P1B94
open Geo Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp
open Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
set_option Elab.async false

def route (v : Isolated.Route) : Route := ⟨v.w,v.a,v.b,v.c,v.e,v.steps,v.code⟩
def billSet (s : Isolated.BillSet) : BillSet :=
  ⟨s.w,s.j₀,s.j₁,s.d,s.D,s.K,s.l,s.z,s.n,s.B,s.fine⟩
def restore (A : Isolated.Book) : Book :=
  ⟨A.W,A.tokens,A.routes,A.plans,fun i => route (A.r i),fun i => billSet (A.b i),
    A.floorIndex,A.routeId,A.planId⟩

theorem inspect_eq (g : ℕ → Bool) (n : ℕ) : inspectAll g n = Bare.inspectAll g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inspectAll,Bare.inspectAll,ih]

theorem walk_eq (P : ℕ → ℕ) (w H A k K m j q : ℕ) :
    walk P w H A k K m j q = Bare.walk P w H A k K m j q := by
  induction m generalizing j q with
  | zero => rfl
  | succ n ih => rw [walk,Bare.walk,ih]; rfl

theorem quick_eq (f : ℕ → ℕ → ℕ) (w a b d D K z n l B : ℕ) :
    Quick.meterBands f w a b d D K z n l B = Isolated.Quick.meterBands f w a b d D K z n l B := by
  induction n generalizing l B with
  | zero => rfl
  | succ n ih => rw [Quick.meterBands,Isolated.Quick.meterBands,ih]; rfl

private theorem tiny_center : Tiny.centerNat = Isolated.Tiny.centerNat := rfl

private theorem tiny_meet : Tiny.meetCode = Isolated.Tiny.meetCode := by
  funext D T n
  unfold Tiny.meetCode Isolated.Tiny.meetCode
  rw [tiny_center]
  rfl

private theorem tiny_overlap : Tiny.overlapCode = Isolated.Tiny.overlapCode := by
  funext D T
  unfold Tiny.overlapCode Isolated.Tiny.overlapCode
  rw [tiny_meet]
  rfl

private theorem tiny_rebate : Tiny.rebate = Isolated.Tiny.rebate := by
  funext m s d D K T
  unfold Tiny.rebate Isolated.Tiny.rebate
  rw [tiny_overlap]
  rfl

theorem tiny_eq (f : ℕ → ℕ → ℕ) (w a b d D K z n l B : ℕ) :
    Tiny.meterBands f w a b d D K z n l B = Isolated.Tiny.meterBands f w a b d D K z n l B := by
  induction n generalizing l B with
  | zero => rfl
  | succ n ih => 
    rw [Tiny.meterBands,Isolated.Tiny.meterBands,ih]
    refine congrArg (· && _) (decide_eq_decide.mpr ?_)
    unfold Tiny.meter Isolated.Tiny.meter
    rw [tiny_rebate]
    exact Iff.rfl

theorem locked_eq (A : Isolated.Book) : (restore A).locked = A.locked := by
  unfold Book.locked Isolated.Book.locked
  rw [inspect_eq]
  rfl

theorem routes_eq (A : Isolated.Book) : (restore A).routesOK = A.routesOK := by
  unfold Book.routesOK Isolated.Book.routesOK
  rw [inspect_eq]
  apply congrArg (fun g => Bare.inspectAll g A.routes)
  funext h
  unfold Route.approved Isolated.Route.approved verify Isolated.verify
  rw [walk_eq]
  rfl

theorem payments_eq (A : Isolated.Book) (f : ℕ → ℕ → ℕ) :
    (restore A).paymentsOK f = A.paymentsOK f := by
  unfold Book.paymentsOK Isolated.Book.paymentsOK
  rw [inspect_eq]
  apply congrArg (fun g => Bare.inspectAll g A.plans)
  funext h
  unfold BillSet.approved Isolated.BillSet.approved
  rw [quick_eq,tiny_eq]
  rfl

theorem span_eq (A : Isolated.Book) (j t k l fuel n : ℕ) :
    (restore A).span j t k l fuel n = A.span j t k l fuel n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [Book.span,Isolated.Book.span]
    simp only [ih]
    rfl

theorem crossing_eq (A : Isolated.Book) (j t k : ℕ) :
    (restore A).crossing j t k = A.crossing j t k := by
  unfold Book.crossing Isolated.Book.crossing
  rw [span_eq,span_eq,span_eq,span_eq]
  rfl

theorem sweep_eq (A : Isolated.Book) (j t : ℕ) :
    sweep (restore A) j t = Isolated.sweep A j t := by
  unfold sweep Isolated.sweep
  rw [inspect_eq]
  exact congrArg (fun g => Bare.inspectAll g 32) (funext (crossing_eq A j t))

theorem book_ready {j : ℕ} (h : Isolated.Voucher j) :
    ∃ A f, verified (restore A) f j = true ∧ Debit.Covered A f j := by
  obtain ⟨A,f,b,hl,hr,hp,hb,hs,hf⟩ := h
  have hu : right j ≤ b := by
    unfold right
    by_contra! h
    have hl : b ≤ Nat.sqrt (6400+(j+1)^2) := by omega
    have hs := Nat.le_sqrt.mp hl
    rw [← sq] at hs
    exact (Nat.not_le.mpr hb) hs
  rw [← inspect_eq] at hs
  have hc : (restore A).crossings j (j+1) (182-j) (right j) 0 32 = true := by
    apply of_sweeps
    intro t ht h
    rw [sweep_eq]
    have ha := inspect_spec _ hs (show t-(182-j) < b-(182-j) by omega)
    rwa [Nat.add_sub_of_le ht] at ha
  refine ⟨A,f,?_,hf⟩
  rw [verified,Book.dealt,locked_eq,routes_eq,payments_eq,hl,hr,hp,hc]
  rfl

end Wits.Gaussian.V14.P1B94
end

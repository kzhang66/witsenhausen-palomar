/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EO
public import WitsBenchmark.EK0

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 200000
/-! Endpoint matrix, part 26: the evaluated blocks (generated). -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
variable {m u : Fin 13 → Fin 48 → ℝ} {UL UR : Fin 13 → ℝ}
theorem blk0 (h : Mot m u UL UR) : Blk1 m u UL UR 1 0 (-1) kb0 wb0.FM := by
  exact block_grid1 h.env h.hL h.hR (w:=wb0) (l:=0) (b:=1) (n₀:=1) (K:=kb0) (s:=-1) (by norm_num) cdok0n (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (.inr ⟨by norm_num,by decide +kernel⟩) (by rw [show ndN 1 = 1100 from by decide +kernel]; exact run_b0) (by decide +kernel)
theorem supb0 (h : Mot m u UL UR) : SupB m u UL UR 1 := sup_of1 (w:=wb0) (l:=0) (by decide +kernel) (by decide +kernel) (blk0 h).2
theorem blk4 (h : Mot m u UL UR) : Blk2 m u UL UR 5 1 2 kb4 wb4.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb4) (l:=1) (r:=2) (b:=5) (n₀:=506) (g:=1011) (K:=kb4) (by norm_num) (by decide) cdok1p cdok2n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 5 = 505 from by decide +kernel]; exact run_b4) (by decide +kernel)
theorem supb4 (h : Mot m u UL UR) : SupB m u UL UR 5 := sup_of (w:=wb4) (l:=1) (r:=2) (by decide +kernel) (by decide +kernel) (blk4 h).2.2
theorem blk8 (h : Mot m u UL UR) : Blk2 m u UL UR 9 3 4 kb8 wb8.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb8) (l:=3) (r:=4) (b:=9) (n₀:=442) (g:=885) (K:=kb8) (by norm_num) (by decide) cdok3p cdok4n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 9 = 443 from by decide +kernel]; exact run_b8) (by decide +kernel)
theorem supb8 (h : Mot m u UL UR) : SupB m u UL UR 9 := sup_of (w:=wb8) (l:=3) (r:=4) (by decide +kernel) (by decide +kernel) (blk8 h).2.2
theorem blk12 (h : Mot m u UL UR) : Blk2 m u UL UR 13 5 6 kb12 wb12.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb12) (l:=5) (r:=6) (b:=13) (n₀:=410) (g:=821) (K:=kb12) (by norm_num) (by decide) cdok5p cdok6n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 13 = 411 from by decide +kernel]; exact run_b12) (by decide +kernel)
theorem supb12 (h : Mot m u UL UR) : SupB m u UL UR 13 := sup_of (w:=wb12) (l:=5) (r:=6) (by decide +kernel) (by decide +kernel) (blk12 h).2.2
theorem blk16 (h : Mot m u UL UR) : Blk2 m u UL UR 17 7 8 kb16 wb16.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb16) (l:=7) (r:=8) (b:=17) (n₀:=422) (g:=843) (K:=kb16) (by norm_num) (by decide) cdok7p cdok8n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 17 = 421 from by decide +kernel]; exact run_b16) (by decide +kernel)
theorem supb16 (h : Mot m u UL UR) : SupB m u UL UR 17 := sup_of (w:=wb16) (l:=7) (r:=8) (by decide +kernel) (by decide +kernel) (blk16 h).2.2
theorem blk20 (h : Mot m u UL UR) : Blk2 m u UL UR 21 9 10 kb20 wb20.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb20) (l:=9) (r:=10) (b:=21) (n₀:=470) (g:=941) (K:=kb20) (by norm_num) (by decide) cdok9p cdok10n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 21 = 471 from by decide +kernel]; exact run_b20) (by decide +kernel)
theorem supb20 (h : Mot m u UL UR) : SupB m u UL UR 21 := sup_of (w:=wb20) (l:=9) (r:=10) (by decide +kernel) (by decide +kernel) (blk20 h).2.2
theorem blk24 (h : Mot m u UL UR) : Blk2 m u UL UR 25 11 12 kb24 wb24.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb24) (l:=11) (r:=12) (b:=25) (n₀:=545) (g:=1090) (K:=kb24) (by norm_num) (by decide) cdok11p cdok12n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 25 = 545 from by decide +kernel]; exact run_b24) (by decide +kernel)
theorem supb24 (h : Mot m u UL UR) : SupB m u UL UR 25 := sup_of (w:=wb24) (l:=11) (r:=12) (by decide +kernel) (by decide +kernel) (blk24 h).2.2
end Wits.Gaussian.V14.Red.EP

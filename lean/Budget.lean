import Addition
open Binary
namespace Addition
set_option linter.unusedVariables false
variable {N T G U O x a y b : Int}
set_option maxHeartbeats 420000 in
theorem final_step (c : Scale N T G U O) (lx : O ≤ x) (ly : -x ≤ y)
    (wx : Word N x) (wy : Word N y)
    {s v w : Int} (hs : rn N (x+y) = s) (hv : Word N v) (bv : mag v ≤ 2*U)
    (hw : rn N (x+y-s+v) = w) (bw : mag w ≤ 4*U) :
    (fast N s w).1 + (fast N s w).2 = s+w := by
  have sz := c.sizes
  have ws := rounded c.n (x+y)
  rw [hs] at ws
  have ww := rounded c.n (x+y-s+v)
  rw [hw] at ww
  by_cases h : mag w ≤ mag s
  · exact fast_sum c.n ws ww h
  have ns := bounds s
  have m4 : Word N (4*U) := ⟨U,c.pu,times .., by rw [c.uo]; unfold mag; omega⟩
  have smallsum : x+y < 4*U := by
    by_cases k : 4*U ≤ x+y
    · have := le_rn c.n m4 k; omega
    omega
  have dx := wx.grid c.n c.pu (by rw [c.uo]; unfold mag; omega)
  have dy := wy.grid c.n c.pu (by rw [c.uo]; unfold mag; omega)
  have eq : s = x+y := hs.symm.trans
    (Word.fix ⟨U,c.pu,Int.dvd_add dx dy,by rw [c.uo]; unfold mag; omega⟩ c.n)
  rw [← eq,Int.sub_self,Int.zero_add,hv.fix c.n] at hw
  have sw : mag w ≤ 2*U := by rw [← hw]; exact bv
  have ds : U ∣ s := eq.symm ▸ Int.dvd_add dx dy
  have smalls : s = 0 ∨ s = U := by
    by_cases i : s = 0
    · exact .inl i
    have := small (Int.dvd_sub ds (Int.dvd_refl U)) (by omega) (by omega)
    omega
  cases smalls with
  | inl e =>
    rw [e]
    unfold fast
    dsimp only
    rw [Int.zero_add,ww.fix c.n,Int.sub_zero,ww.fix c.n,Int.sub_self,rn_zero c.n,Int.add_zero]
  | inr e =>
    rw [e] at ws ⊢
    have dw := ww.grid c.n c.pg.twice (by rw [scale_mul 2 c.gu]; omega)
    have du := dc (by decide : (2:Int) ∣ 8) c.du
    let z := rn N (U+w)
    have dz : 2*G ∣ z := round_grid c.n c.pg.twice (Int.dvd_add du dw)
    have m3 : Word N (3*U) := ⟨_,p4 c.pg,dm (dc (by decide : (4:Int) ∣ 8) c.du) 3,
      by rw [scale_mul 4 c.gu]; unfold mag; omega⟩
    have l := bounds w
    have hi : z ≤ 3*U := rn_le c.n m3 (by omega : U+w ≤ 3*U)
    have lo : -U ≤ z := le_rn c.n ws.neg (by omega : -U ≤ U+w)
    have wz : Word N (z-U) := ⟨_,c.pg.twice,Int.dvd_sub dz du,
      by rw [scale_mul 2 c.gu]; unfold mag; omega⟩
    have wr : Word N (U+w-z) := residual c.n ws ww
    change z+rn N (w-rn N (z-U)) = U+w
    rw [wz.fix c.n, show w-(z-U)=U+w-z by omega,wr.fix c.n]
    omega

theorem lower (c : Scale N T G U O) (vx : Valid N x a) (lx : O ≤ x) :
    2*O-U ≤ 2*(x+a) := by
  have sz := c.sizes
  by_cases t : x+a ≥ O
  · omega
  have r : 0 < x+a := by
    by_cases l : x+a ≤ 0
    · have := rn_le c.n (Word.zero c.n) l; have := vx.2; omega
    omega
  have := (bound c.n c.pu c.uo (x:=x+a) (by unfold mag; omega)).1
  rw [vx.2] at this
  unfold mag at this; omega

structure Data (N T G U O x a y b s r v w E M : Int) : Prop where
  c : Scale N T G U O
  vx : Valid N x a
  vy : Valid N y b
  lx : O ≤ x
  hx : x < 2*O
  hy : mag y ≤ x
  hs : rn N (x+y) = s
  hr : r = x+y-s
  hv : rn N (a+b) = v
  hw : rn N (r+v) = w
  he : E = mag (w-r-a-b)
  hm : M = mag (x+a)+mag (y+b)
  ba : mag a ≤ U
  bb : mag b ≤ U
  br : mag r ≤ 2*U
  bv : mag v ≤ 2*U
  ve : mag (a+b-v) ≤ G
  we : mag (r+v-w) ≤ 2*G
  be : E ≤ 3*G
  bl : 2*O-U ≤ 2*(x+a)
  dx : 2*U ∣ x

theorem data (c : Scale N T G U O) (vx : Valid N x a) (vy : Valid N y b)
    (lx : O ≤ x) (hx : x < 2*O) (hy : mag y ≤ x) :
    ∃ s r v w, Data N T G U O x a y b s r v w (err N x a y b) (mass x a y b) := by
  have sz := c.sizes
  have by' := bounds y
  have ba := low c.n c.pu.twice (scale_mul 2 c.uo) vx.2 (by unfold mag; omega)
  have bb := low c.n c.pu.twice (scale_mul 2 c.uo) vy.2 (by omega)
  let s := rn N (x+y)
  let r := x+y-s
  let v := rn N (a+b)
  let w := rn N (r+v)
  have br : mag r ≤ 2*U := by
    have e := (bound c.n (p4 c.pu) (scale_mul 4 c.uo) (x:=x+y) (by unfold mag; omega)).1
    unfold r s; omega
  have ev := bound c.n c.pg.twice (scale_mul 2 c.gu) (x:=a+b)
    (by have := bounds a; have := bounds b; unfold mag; omega)
  change 2*mag (a+b-v) ≤ 2*G ∧ mag v ≤ 2*U at ev
  have ew := bound c.n (p4 c.pg) (scale_mul 4 c.gu) (x:=r+v)
    (by have := bounds r; have := bounds v; unfold mag; omega)
  change 2*mag (r+v-w) ≤ 4*G ∧ mag w ≤ 4*U at ew
  have z := final_step c lx (by omega : -x ≤ y) (vx.high c.n) (vy.high c.n)
    (s:=s) (v:=v) (w:=w) rfl (rounded c.n _) ev.2 rfl ew.2
  have he : err N x a y b = mag (w-r-a-b) := by
    change mag ((fast N s w).1+(fast N s w).2-(x+a)-(y+b)) = _
    rw [z]; congr 1; unfold r; omega
  refine ⟨s,r,v,w,c,vx,vy,lx,hx,hy,rfl,rfl,rfl,rfl,he,rfl,by omega,by omega,br,
    ev.2,by omega,by omega,?_,lower c vx lx,?_⟩
  · have := bounds (a+b-v); have := bounds (r+v-w); rw [he]; unfold mag; omega
  · exact (vx.high c.n).grid c.n c.pu.twice (by rw [scale_mul 2 c.uo]; unfold mag; omega)

#print axioms final_step
end Addition

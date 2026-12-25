import Ten
namespace Addition
open Binary
set_option linter.unusedVariables false
variable {N T G U O x a y b s r v w E M : Int}

theorem Data.tinyY (q : Data N T G U O x a y b s r v w E M)
    (n : N = 8) (small' : mag y < 4*U) (ab : 9*G < mag (a+b)) :
    mag a = U ∧ 4*U ∣ x ∧ x ≤ O+4*U ∧ mag (a+b) ≤ 10*G := by
  have c := q.c
  have z := c.three n
  have bb := low c.n (p4 c.pg) (scale_mul 4 c.gu) q.vy.2 small'
  have t := bounds (a+b)
  have i := bounds a; have j := bounds b
  have l := q.lx; have h := q.highRange.1
  have ba := q.ba
  have da := absD (q.vx.1.grid c.n c.pg (by rw [c.gu]; omega))
  have ax := small (Int.dvd_sub da (base c.du)) (by omega) (by omega)
  have d4 := dc (by decide : (4:Int) ∣ 8) c.do'
  have fx : 4*U ∣ x := by
    by_cases m : x = O
    · rw [m]; exact d4
    have := adjacent (dc (by decide : (2:Int) ∣ 8) c.do') q.dx (by omega)
    have f := in_binade c.n c.pu.twice (x:=x+a)
      (by rw [scale_mul 2 c.uo,mpos (by omega : 0 ≤ x+a)]; omega)
      (by rw [scale_mul 2 c.uo,mpos (by omega : 0 ≤ x+a)]; omega)
    rw [q.vx.2] at f
    have e := f.2
    rw [show x+a-x=a by omega,show 2*(2*U)=4*U by omega] at e
    exact (e.resolve_left (by omega)).2
  have := adjacent fx (dm d4 2) (by omega)
  exact ⟨by omega,fx,by omega,by omega⟩

theorem three (q : Data N T G U O x a y b s r v w E M)
    (n : N = 8) (k : M * peak G T ≤ E * denom O U G T) :
    Winner O U G T x a y b := by
  have c := q.c
  have z := c.three n
  have cut := threeCut c n k
  obtain ⟨p,ab,aa,ly,dr⟩ := q.ten n cut
  have l := q.rough.1
  have j := q.rough.2.1
  have br := q.br
  have rr := bounds r; have vv := bounds v; have yy := bounds y
  have rv : 2*U < mag (r+v) := by
    by_cases h : mag (r+v) ≤ 2*U
    · have d := Int.dvd_trans (mult (by decide : (2:Int) ∣ 4) G) dr
      have dv : 2*G ∣ mag v := by rw [p]; exact mult (by decide : (2:Int) ∣ 10) G
      have := q.exactW c.pg.twice (scale_mul 2 c.gu) d dv h; omega
    omega
  have bw : 0 < mag w := by have := rng q.we; have := bounds (r+v); have := bounds w; omega
  obtain ⟨sg,eq,ew⟩ := q.align (by omega) (by omega) (by omega) (by omega) bw br (by omega)
  have pat : mag r = 8*G ∨ mag r = 16*G := by
    by_cases t : mag y < 4*U
    · have := (q.tinyY n t ab).2.2.1
      have b := q.highRange.2 (by omega)
      have := small (Int.dvd_sub (absD dr) (mult (by decide : (4:Int) ∣ 8) G)) (by omega) (by omega)
      omega
    have d := absD (q.tieGrid (p8 c.pg) (scale_mul 8 c.gu) c.du (by omega))
    have h := Int.le_of_dvd (show 0 < mag r by omega) d
    by_cases u : mag r = 8*G
    · exact .inl u
    have := adjacent (Int.dvd_refl (8*G)) d (by omega); omega
  have wr : mag w = mag r+8*G := by
    rw [←q.hw,mag_rn c.n,eq]
    have dv : 8*G ∣ mag r+8*G := by
      cases pat with
      | inl t => rw [t]; exact Int.dvd_add (Int.dvd_refl _) (Int.dvd_refl _)
      | inr t => rw [t]; exact Int.dvd_add (mult (by decide : (8:Int) ∣ 16) G) (Int.dvd_refl _)
    apply bin c.n (p4 c.pg) (scale_mul 4 c.gu) (by omega) (by omega)
      (dc (by decide : (4:Int) ∣ 8) dv)
    right
    exact ⟨by omega,by omega,by rw [show 2*(4*G)=8*G by omega]; exact dv⟩
  have ex : E = mag (a+b)-8*G := by have := bounds (mag w-mag r-mag (a+b)); omega
  have hi : x+y ≤ 2*O := by omega
  have := q.highRange.2 hi
  have tie : mag r = U := by omega
  apply q.finish tie _ (by omega) sg (by intro; omega) (by intro; omega)
  by_cases t : mag y < 4*U
  · obtain ⟨ax,dx,hx,cap⟩ := q.tinyY n t ab
    obtain ⟨lt,_,ds⟩ := q.highTie tie hi
    have lx := q.lx
    have hr := q.hr
    have d4 := dc (by decide : (4:Int) ∣ 8) c.do'
    have xx : x = O ∨ x = O+4*U := by
      by_cases u : x = O
      · exact .inl u
      have := adjacent d4 dx (by omega); omega
    have h : x = O := by omega
    have f := q.tightLow lx (by omega)
    have := bounds a
    have := small (Int.dvd_sub ds d4) (by omega) (by omega)
    omega
  omega
#print axioms three
end Addition

import Finish
namespace Addition
open Binary
set_option linter.unusedVariables false
variable {N T G U O x a y b s r v w E M : Int}

theorem Data.highRange (q : Data N T G U O x a y b s r v w E M) :
    x ≤ 2*O-2*U ∧ (x+y ≤ 2*O → mag r ≤ U) := by
  have c := q.c
  have h := adjacent q.dx (dm (dc (by decide : (2:Int) ∣ 8) c.do') 2) q.hx
  refine ⟨by omega,fun t => ?_⟩
  have l := q.hy; have := bounds y
  have e := (bound c.n c.pu.twice (scale_mul 2 c.uo) (x:=x+y) (by unfold mag; omega)).1
  rw [q.hs,←q.hr] at e; omega

theorem Data.exactW (q : Data N T G U O x a y b s r v w E M)
    {d t} (p : Pow d) (g : N*d = t) (dr : d ∣ r) (dv : d ∣ mag v)
    (h : mag (r+v) ≤ t) : E ≤ G := by
  have f : Word N (r+v) := ⟨d,p,Int.dvd_add dr (ofAbsD dv),by omega⟩
  have l := q.hw
  rw [f.fix q.c.n] at l
  have j := q.rough.2.2
  rw [l,Int.sub_self,show mag 0 = 0 by rfl] at j
  have := q.ve; omega

theorem Data.smallP (q : Data N T G U O x a y b s r v w E M)
    (n : N = 8) (k : 5*M ≤ 219*E) (h : mag v ≤ U) :
    2*E ≤ 3*G ∧ G < 4*mag b := by
  have c := q.c
  have z := c.three n
  obtain ⟨l,i,j⟩ := q.rough
  have hx := q.highRange.1
  have y' := bounds y
  have v' := rng h
  have r' := rng q.br
  have small : mag v < U → 2*mag (a+b-v) ≤ G := by
    intro e
    have := low c.n c.pg c.gu (x:=v) (t:=a+b-v)
      (by rw [show v+(a+b-v)=a+b by omega,q.hv]) e
    exact this
  have db : mag (a+b-v) ≤ mag b := by
    have t := nearest c.n q.vx.1 (a+b)
    rw [q.hv,show a+b-a=b by omega] at t
    exact t
  have hi : x+y ≤ 2*O := by
    by_cases f : 2*O < x+y
    · by_cases t : mag v < U
      · have := small t; have := q.we; omega
      have d4 := dc (by decide : (4:Int) ∣ 8) c.du
      have dr := q.tieGrid (p4 c.pg) (scale_mul 4 c.gu) d4 (by omega)
      have := q.exactW (p4 c.pg) (scale_mul 4 c.gu) dr
        (by rw [show mag v=U by omega]; exact d4) (by unfold mag; omega)
      omega
    omega
  have rr := rng (q.highRange.2 hi)
  have w' := (bound c.n c.pg.twice (scale_mul 2 c.gu) (x:=r+v) (by unfold mag; omega)).1
  rw [q.hw] at w'
  by_cases t : mag v < U
  · have := small t; omega
  by_cases u : mag y < U
  · have := low c.n c.pg c.gu q.vy.2 u; omega
  have d2 := dc (by decide : (2:Int) ∣ 8) c.du
  have dr := q.tieGrid c.pg.twice (scale_mul 2 c.gu) d2 (by omega)
  have := q.exactW c.pg.twice (scale_mul 2 c.gu) dr
    (by rw [show mag v=U by omega]; exact d2) (by unfold mag; omega)
  omega

theorem Data.largeP (q : Data N T G U O x a y b s r v w E M)
    (n : N = 8) (k : 5*M ≤ 219*E) : U < mag v := by
  have c := q.c
  have z := c.three n
  by_cases h : mag v ≤ U
  · obtain ⟨e,bb⟩ := q.smallP n k h
    have bl := q.bl
    have hm := q.hm
    have xa := bounds (x+a)
    have yb := bounds (y+b)
    have ba := rng q.ba
    have l := q.lx
    have hy := bounds y
    have xx : x = O := by
      have := small (Int.dvd_sub q.dx (dc (by decide : (2:Int) ∣ 8) c.do')) (by omega) (by omega)
      omega
    have hb : 4*G ≤ mag y := by
      by_cases g : mag y < 4*G
      · have := low c.n (p4 c.pt) (scale_mul 4 c.tg) q.vy.2 (by omega); omega
      omega
    have y0 : mag y < U := by
      have := bounds b; have := q.bb
      have := low c.n (p4 c.pg) (scale_mul 4 c.gu) q.vy.2 (by omega)
      have := low c.n c.pg.twice (scale_mul 2 c.gu) q.vy.2 (by omega)
      omega
    have b0 := low c.n c.pg c.gu q.vy.2 y0
    have b1 := rng (show mag b ≤ 4*T by omega)
    have a0 : a < 0 := by omega
    have v0 : mag v ≤ 4*G := by
      have u := bin c.n c.pg c.gu (x:=4*G+4*T) (by omega) (by omega) (times G 4)
        (.inr ⟨by omega,by omega,mult (by decide : (2:Int) ∣ 4) G⟩)
      have ab : mag (a+b) ≤ 4*G+4*T := by unfold mag; omega
      by_cases j : mag (a+b) ≤ 4*G
      · rw [←q.hv,mag_rn c.n]
        exact rn_le c.n ⟨G,c.pg,times ..,by rw [c.gu]; unfold mag; omega⟩ j
      have t := in_binade c.n c.pg (x:=mag (a+b))
        (by rw [c.gu,mpos (bounds _).1]; omega) (by rw [c.gu,mpos (bounds _).1]; omega)
      rw [←mag_rn c.n,q.hv] at t
      have f := bin c.n c.pg c.gu (x:=mag (a+b)) (by omega) (by omega) (times G 4)
        (.inr ⟨by omega,by omega,mult (by decide : (2:Int) ∣ 4) G⟩)
      rw [←mag_rn c.n,q.hv] at f; omega
    have r0 : mag (r+v) ≤ 68*T := by
      have := rng v0
      by_cases j : y < 0
      · have t := (bound c.n c.pu c.uo (x:=x+y) (by unfold mag; omega)).1
        rw [q.hs,←q.hr] at t
        have := bounds r; unfold mag; omega
      have d2 := dc (by decide : (2:Int) ∣ 8) c.do'
      have t := bin c.n c.pu.twice (scale_mul 2 c.uo) (x:=x+y)
        (by omega) (by omega) d2 (.inl (by omega))
      rw [q.hs] at t
      have := q.hr
      have u : Word N (4*T) := ⟨T,c.pt,times ..,by rw [c.tg]; unfold mag; omega⟩
      have v' := rn_le c.n u (by omega : a+b ≤ 4*T)
      rw [q.hv] at v'; unfold mag; omega
    have w0 : 2*mag (r+v-w) ≤ G := by
      by_cases j : mag (r+v) ≤ U
      · have t := (bound c.n c.pg c.gu j).1; rw [q.hw] at t; exact t
      have u : Word N U := ⟨G,c.pg,base c.du,by rw [c.gu]; unfold mag; omega⟩
      have := bounds (r+v)
      have f := nearest c.n u (r+v)
      have g := nearest c.n u.neg (r+v)
      rw [q.hw] at f g
      have := bounds (r+v-U); have := bounds (r+v- -U); omega
    have t := nearest c.n q.vx.1 (a+b)
    rw [q.hv,show a+b-a=b by omega] at t
    have := q.rough.1; have := q.rough.2.2; omega
  omega
end Addition

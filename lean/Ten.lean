import SmallP
namespace Addition
open Binary
set_option linter.unusedVariables false
variable {N T G U O x a y b s r v w E M : Int}

theorem Data.ten (q : Data N T G U O x a y b s r v w E M)
    (n : N = 8) (k : 5*M ≤ 219*E) :
    mag v = 10*G ∧ 9*G < mag (a+b) ∧ 2*mag (a+b) ≤ 21*G ∧
    2*U ≤ mag y ∧ 4*G ∣ r := by
  have c := q.c
  have z := c.three n
  have p := q.largeP n k
  have i := q.rough.1
  have ba := q.ba
  have bb := q.bb
  have br := q.br
  have bv := q.bv
  have ev := rng q.ve
  have a' := rng ba; have b' := rng bb
  have ab : U+G < mag (a+b) := by
    have f := (rounded c.n (a+b))
    rw [q.hv] at f
    have du := dc (by decide : (2:Int) ∣ 8) c.du
    have := adjacent du (absD (f.grid c.n c.pg.twice (by rw [scale_mul 2 c.gu]; omega))) p
    by_cases h : mag (a+b) = U+G
    · have j := bin c.n c.pg.twice (scale_mul 2 c.gu) (x:=mag (a+b))
        (by omega) (by omega) du (.inr ⟨by omega,by omega,by
          rw [show 2*(2*G)=4*G by omega]; exact dc (by decide : (4:Int) ∣ 8) c.du⟩)
      rw [←mag_rn c.n,q.hv] at j; omega
    have := bounds (a+b); have := bounds v; omega
  have by' : 2*U ≤ mag y := by
    by_cases t : mag y < 2*U
    · have := low c.n c.pg.twice (scale_mul 2 c.gu) q.vy.2 t
      have := bounds b; have := bounds (a+b); omega
    omega
  have d4 := dc (by decide : (4:Int) ∣ 8) c.du
  have dr := q.tieGrid (p4 c.pg) (scale_mul 4 c.gu) d4 (by omega)
  have nd : ¬4*G ∣ mag v := by
    intro dv
    have := q.exactW (p4 c.pg) (scale_mul 4 c.gu) dr dv
      (by have := rng br; have := rng bv; unfold mag; omega)
    omega
  have aa : mag (a+b) < 2*U := by
    by_cases t : mag (a+b) = 2*U
    · have w : Word N (2*U) := ⟨_,c.pg.twice,dm (dc (by decide : (2:Int) ∣ 8) c.du) 2,
        by rw [scale_mul 2 c.gu]; unfold mag; omega⟩
      apply False.elim; apply nd
      rw [←q.hv,mag_rn c.n,t,w.fix c.n]
      exact dm d4 2
    have := bounds (a+b); omega
  have f := in_binade c.n c.pg.twice (x:=mag (a+b))
    (by rw [scale_mul 2 c.gu,mpos (bounds _).1]; omega)
    (by rw [scale_mul 2 c.gu,mpos (bounds _).1]; omega)
  rw [←mag_rn c.n,q.hv] at f
  have g := strictCell f (by rw [show 2*(2*G)=4*G by omega]; exact nd)
  have h := bounds (mag (a+b)-mag v)
  have pat : mag v = 10*G ∨ mag v = 14*G := by
    have gap (j : Int) (a : (2:Int) ∣ j) (b : j*G < mag v) : j*G+2*G ≤ mag v :=
      adjacent (mult a G) f.1 b
    have ne (i : Int) (a : (4:Int) ∣ i) : mag v ≠ i*G := fun t => nd (t.symm ▸ mult a G)
    have := gap 8 (by decide) (by omega)
    by_cases t : mag v = 10*G
    · exact .inl t
    have := gap 10 (by decide) (by omega)
    have := ne 12 (by decide)
    have := gap 12 (by decide) (by omega)
    by_cases u : mag v = 14*G
    · exact .inr u
    have := gap 14 (by decide) (by omega)
    have := ne 16 (by decide); omega
  have split : mag (a+b) ≤ mag a + mag b := by
    have := bounds (a+b); have := bounds a; have := bounds b; omega
  cases pat with
  | inl t =>
    refine ⟨t,by omega,?_,by',dr⟩
    by_cases l : mag (a+b) ≤ 10*G
    · omega
    have da := q.vx.1.grid c.n (p4 c.pt) (by rw [scale_mul 4 c.tg]; omega)
    have db := q.vy.1.grid c.n (p4 c.pt) (by rw [scale_mul 4 c.tg]; omega)
    have := adjacent (absD (Int.dvd_add da db)) (dm (dc (by decide : (4:Int) ∣ 8) c.dg) 11) (by omega)
    omega
  | inr t =>
    have da := q.vx.1.grid c.n c.pg (by rw [c.gu]; omega)
    have db := q.vy.1.grid c.n c.pg (by rw [c.gu]; omega)
    have j := small (Int.dvd_sub (absD (Int.dvd_add da db)) (times G 14)) (by omega) (by omega)
    have my : O ≤ mag y := by
      by_cases d : mag y < O
      · have := low c.n c.pu c.uo q.vy.2 d; omega
      omega
    have := q.rough.2.1; have := q.lx
    have ew := q.we; have := q.rough.2.2
    have r : a+b=v := by have := bounds (a+b); have := bounds v; omega
    rw [r,Int.sub_self,show mag 0=0 by rfl] at this; omega
end Addition

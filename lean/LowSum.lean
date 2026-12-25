import Restrict
open Binary
namespace Addition
set_option linter.unusedVariables false
variable {N T G U O x a y b s r v w E M : Int}
theorem adjacent {d x y : Int} (dx : d ∣ x) (dy : d ∣ y) (h : x < y) :
    x+d ≤ y := by
  have := Int.le_of_dvd (show 0 < y-x by omega) (Int.dvd_sub dy dx)
  omega
theorem strictCell {x y d : Int} (h : Cell d x y) (k : ¬2*d ∣ y) :
    2*mag (x-y) < d := by
  cases h.2 with
  | inl t => exact t
  | inr t => exact False.elim (k t.2)

theorem Data.align (q : Data N T G U O x a y b s r v w E M)
    (h : U < mag v) (j : U < mag (a+b)) (l : U < mag (r+v))
    (k : mag v < mag (r+v)) (o : 0 < mag w)
    (i : mag r ≤ 2*U) (u : mag r < mag (r+v)) :
    ((0 < a ∧ 0 < b ∧ 0 < r) ∨ (a < 0 ∧ b < 0 ∧ r < 0)) ∧
    mag (r+v) = mag r+mag v ∧ E = mag (mag w-mag r-mag (a+b)) := by
  have ba := rng q.ba
  have bb := rng q.bb
  have sz := q.c.sizes
  have ev := rng q.ve
  have ew := rng q.we
  have hs : (0 < a ∧ 0 < b ∧ 0 < r ∧ 0 < v ∧ 0 < w) ∨
      (a < 0 ∧ b < 0 ∧ r < 0 ∧ v < 0 ∧ w < 0) := by
    have := bounds v; have := bounds r
    have := bounds (r+v); have := bounds (a+b); omega
  rw [q.he]
  cases hs with
  | inl t =>
    rw [mpos (i:=w) (by omega),mpos (i:=r) (by omega),mpos (i:=v) (by omega),
        mpos (i:=a+b) (by omega),mpos (i:=r+v) (by omega)]
    exact ⟨.inl (by omega),rfl,by congr 1; omega⟩
  | inr t =>
    rw [mneg (i:=w) (by omega),mneg (i:=r) (by omega),mneg (i:=v) (by omega),
        mneg (i:=a+b) (by omega),mneg (i:=r+v) (by omega)]
    exact ⟨.inr (by omega),by omega,by unfold mag; omega⟩

theorem Data.lowSum (q : Data N T G U O x a y b s r v w E M)
    (n : 16 ≤ N) (k : Cuts T G U O E M) :
    mag r = U ∧ mag a+mag b = mag (a+b) ∧ 2*mag a > U ∧ 2*G < mag b ∧
    ((0 < a ∧ 0 < b ∧ 0 < r) ∨ (a < 0 ∧ b < 0 ∧ r < 0)) ∧
    E ≤ 3*G-4*T ∧ (mag b ≤ 4*G → mag (a+b) ≤ U+3*G-4*T) := by
  obtain ⟨h,br,bb,big,rv,ab⟩ := q.forceTie n k
  have c := q.c
  have z := c.large n
  have e := k.two big
  have bv := q.bv
  have bv' : U < mag v := by have := bounds r; have := bounds v; unfold mag at rv; omega
  have bw : 0 < mag w := by have := rng q.we; unfold mag at rv ⊢; omega
  obtain ⟨sg,eq,err⟩ := q.align bv' (by omega) (by omega) (by omega) bw q.br (by omega)
  have add : mag a+mag b = mag (a+b) := by unfold mag; omega
  have ba := q.ba
  have la : U < 2*mag a := by omega
  have nd : ¬4*G ∣ mag v := by
    intro j
    have r4 := ofAbsD (br.symm ▸ dc (by decide : (4:Int) ∣ 8) c.du : 4*G ∣ mag r)
    have wr : Word N (r+v) := ⟨_,p4 c.pg,Int.dvd_add r4 (ofAbsD j),
      by rw [scale_mul 4 c.gu]; omega⟩
    have f := q.hw
    rw [wr.fix c.n] at f
    have t := q.rough.2.2
    rw [f,Int.sub_self,show mag 0 = 0 by rfl] at t
    have := q.ve; omega
  have av := q.hv
  have cellv := in_binade c.n c.pg.twice (x:=mag (a+b))
      (by rw [scale_mul 2 c.gu]; rw [mpos (bounds _).1]; omega)
      (by rw [scale_mul 2 c.gu,mpos (bounds _).1]; omega)
  rw [←mag_rn c.n,av] at cellv
  have ve := strictCell cellv (by rw [show 2*(2*G)=4*G by omega]; exact nd)
  have j := bounds (mag (a+b)-mag v)
  have d4 := dc (by decide : (4:Int) ∣ 8) c.du
  have d2 := base (show 2*(2*G) ∣ U by rw [show 2*(2*G)=4*G by omega]; exact d4)
  have pat : mag v = U+2*G ∨ mag v = U+6*G := by
    have t := adjacent d2 cellv.1 bv'
    have ne (i : Int) (a : (4:Int) ∣ i) : mag v ≠ U+i*G :=
      fun g => nd (g.symm ▸ Int.dvd_add d4 (mult a G))
    have := ne 4 (by decide)
    have := ne 8 (by decide)
    have gap (i : Int) (a : (2:Int) ∣ i) (b : U+i*G < mag v) : U+i*G+2*G ≤ mag v :=
      adjacent (Int.dvd_add d2 (mult a G)) cellv.1 b
    by_cases l : mag v = U+2*G
    · exact .inl l
    have := gap 2 (by decide) (by omega)
    have := gap 4 (by decide) (by omega)
    by_cases m : mag v = U+6*G
    · exact .inr m
    have := gap 6 (by decide) (by omega)
    have := gap 8 (by decide) (by omega)
    omega
  have ew : rn N (mag r+mag v) = mag w := by rw [←eq,←mag_rn c.n,q.hw]
  have alt : (U+2*G < mag (a+b) ∧ mag (a+b) < U+3*G ∧ E = mag (a+b)-U) ∨
      (U+5*G < mag (a+b) ∧ mag (a+b) < U+6*G ∧ E = U+8*G-mag (a+b)) := by
    cases pat with
    | inl t =>
      have i := bin c.n (p4 c.pg) (scale_mul 4 c.gu) (x:=mag r+mag v)
        (by omega) (by omega) (dm d4 2)
        (.inr ⟨by omega,by omega,by rw [show 2*(4*G)=8*G by omega]; exact dm c.du 2⟩)
      rw [ew] at i
      have := bounds (mag w-mag r-mag (a+b)); left; omega
    | inr t =>
      have i := bin c.n (p4 c.pg) (scale_mul 4 c.gu) (x:=mag r+mag v)
        (by omega) (by omega) (Int.dvd_add (dm d4 2) (mult (by decide : (4:Int) ∣ 8) G))
        (.inr ⟨by omega,by omega,by rw [show 2*(4*G)=8*G by omega]; exact Int.dvd_add (dm c.du 2) (Int.dvd_refl _)⟩)
      rw [ew] at i
      have := bounds (mag w-mag r-mag (a+b)); right; omega
  have lb : 2*G < mag b := by omega
  have dt := dc (by decide : (4:Int) ∣ 8) c.dg
  have da := q.vx.1.grid c.n c.pg (by rw [c.gu]; omega)
  have db := q.vy.1.grid c.n (p4 c.pt) (by rw [scale_mul 4 c.tg]; omega)
  have ds := absD (Int.dvd_add (Int.dvd_trans dt da) db)
  have du := chain dt c.du
  refine ⟨br,add,la,lb,sg,?_⟩
  cases alt with
  | inl t =>
    have := adjacent ds (Int.dvd_add du (dm dt 3)) t.2.1
    omega
  | inr t =>
    have := adjacent (Int.dvd_add du (dm dt 5)) ds t.1
    omega
end Addition

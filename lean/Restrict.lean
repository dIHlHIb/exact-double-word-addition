import Cuts
open Binary
namespace Addition
set_option linter.unusedVariables false
variable {N T G U O x a y b s r v w E M : Int}
theorem rng {i d : Int} (h : mag i ≤ d) : -d ≤ i ∧ i ≤ d := by unfold mag at *; omega
theorem mpos {i : Int} (h : 0 ≤ i) : mag i = i := by unfold mag; omega
theorem mneg {i : Int} (h : i ≤ 0) : mag i = -i := by unfold mag; omega

theorem Data.rough (q : Data N T G U O x a y b s r v w E M) :
    2*O-U ≤ 2*M ∧ x+mag y ≤ M+2*U ∧ E ≤ mag (a+b-v)+mag (r+v-w) := by
  have hm := q.hm
  have l := q.bl
  have j := bounds (x+a)
  have t := bounds (y+b)
  have ba := rng q.ba
  have bb := rng q.bb
  refine ⟨by omega,?_,?_⟩
  · have := bounds y; omega
  · rw [q.he]; have := bounds (a+b-v); have := bounds (r+v-w); unfold mag; omega

theorem Data.tightLow (q : Data N T G U O x a y b s r v w E M)
    (a' : O ≤ x) (b' : x < O+2*U) : -U ≤ 2*a := by
  have l := q.bl
  have j := small (Int.dvd_sub q.dx (dc (by decide : (2:Int) ∣ 8) q.c.do'))
    (by omega) (by omega)
  omega

theorem Data.shrink (q : Data N T G U O x a y b s r v w E M)
    (n : 16 ≤ N) (k : Cuts T G U O E M) :
    x+mag y < O+10*U ∧ mag r ≤ U ∧ mag b ≤ 8*G ∧ O ≤ M ∧ 2*U < mag (r+v) := by
  have c := q.c
  have sz := c.large n
  obtain ⟨_,j,t⟩ := q.rough
  have l := q.lx
  have h := k.high
  have i := bounds y
  have u := q.hr
  have hs := q.hs
  have br : mag r ≤ U := by
    have z := (bound c.n c.pu.twice (scale_mul 2 c.uo) (x:=x+y)
      (by unfold mag; omega)).1
    rw [hs,←u] at z; omega
  have bb : mag b ≤ 8*G := by
    have := low c.n (p16 c.pg) (scale_mul 16 c.gu) q.vy.2 (by omega); omega
  have big : O ≤ M := by
    by_cases g : M < O
    · have m : x+a < O := by
        have := q.hm; have := bounds (x+a); have := bounds (y+b); omega
      have a' := rng q.ba
      have lt := q.tightLow l (by omega)
      have b' := rng bb
      have av := bound c.n c.pg c.gu (x:=a+b) (by unfold mag; omega)
      rw [q.hv] at av
      have rw' := (bound c.n c.pg.twice (scale_mul 2 c.gu) (x:=r+v)
        (by have := rng br; have := rng av.2; unfold mag; omega)).1
      rw [q.hw] at rw'
      have := k.low; omega
    omega
  refine ⟨by omega,br,bb,big,?_⟩
  by_cases f : mag (r+v) ≤ 2*U
  · have rw' := (bound c.n c.pg.twice (scale_mul 2 c.gu) f).1
    rw [q.hw] at rw'
    have := q.ve; have := k.two big; omega
  omega

theorem Data.tieGrid (q : Data N T G U O x a y b s r v w E M)
    {d t : Int} (p : Pow d) (h : N*d = t) (du : d ∣ U) (l : t ≤ 2*mag y) :
    d ∣ r := by
  have dx := Int.dvd_trans du (base q.dx)
  have dy := (q.vy.high q.c.n).grid q.c.n p (by omega)
  have g := Int.dvd_add dx dy
  rw [q.hr,←q.hs]
  exact Int.dvd_sub g (round_grid q.c.n p g)

theorem Data.forceTie (q : Data N T G U O x a y b s r v w E M)
    (n : 16 ≤ N) (k : Cuts T G U O E M) :
    x+mag y < O+10*U ∧ mag r = U ∧ mag b ≤ 8*G ∧ O ≤ M ∧
    2*U < mag (r+v) ∧ U+G < mag (a+b) := by
  have c := q.c
  have sz := c.large n
  obtain ⟨h,br,bb,big,rv⟩ := q.shrink n k
  have vr : U < mag v := by
    have := rng br; have := bounds v; unfold mag at rv; omega
  have ab : U+G < mag (a+b) := by
    have v' := q.hv
    have e := q.ve
    have t := bounds (a+b)
    have z := bounds v
    have f := rng e
    have d := (rounded c.n (a+b))
    rw [v'] at d
    have dv := absD (d.grid c.n c.pg.twice (by rw [scale_mul 2 c.gu]; omega))
    have du := dc (by decide : (2:Int) ∣ 8) c.du
    have u := Int.le_of_dvd (show 0 < mag v-U by omega) (Int.dvd_sub dv du)
    by_cases j : mag (a+b) = U+G
    · have eq := bin c.n c.pg.twice (scale_mul 2 c.gu) (x:=mag (a+b)) (y:=U)
        (by omega) (by omega) du (.inr ⟨by omega,by omega,by
          rw [show 2*(2*G)=4*G by omega]; exact dc (by decide : (4:Int) ∣ 8) c.du⟩)
      rw [←mag_rn c.n,v'] at eq; omega
    omega
  have ba := rng q.ba
  have e := rng q.ve
  have close : mag b > G ∧ U-mag b-G < mag r := by
    have := bounds b
    have := bounds r
    unfold mag at ab rv
    omega
  refine ⟨h,?_,bb,big,rv,ab⟩
  have force {d} (g : d ∣ r) (u : d ∣ U) (t : mag b+G ≤ d) : mag r = U := by
    have := small (Int.dvd_sub (absD g) u) (by omega) (by omega)
    omega
  have more : 2*U ≤ mag y := by
    by_cases j : mag y < 2*U
    · have := low c.n c.pg.twice (scale_mul 2 c.gu) q.vy.2 j; omega
    omega
  by_cases j : mag y < 4*U
  · have := low c.n (p4 c.pg) (scale_mul 4 c.gu) q.vy.2 j
    have d := dc (by decide : (4:Int) ∣ 8) c.du
    exact force (q.tieGrid (p4 c.pg) (scale_mul 4 c.gu) d (by omega)) d (by omega)
  by_cases i : mag y < 8*U
  · have := low c.n (p8 c.pg) (scale_mul 8 c.gu) q.vy.2 i
    exact force (q.tieGrid (p8 c.pg) (scale_mul 8 c.gu) c.du (by omega)) c.du (by omega)
  exact force (q.tieGrid (p16 c.pg) (scale_mul 16 c.gu) (c.big n) (by omega)) (c.big n) (by omega)
end Addition

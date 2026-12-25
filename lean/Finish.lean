import LowSum
namespace Addition
open Binary
set_option linter.unusedVariables false
variable {N T G U O x a y b s r v w E M : Int}

theorem Data.highTie (q : Data N T G U O x a y b s r v w E M) (br : mag r = U)
    (up : x+y ≤ 2*O) : O < x+y ∧ x+y < 2*O ∧ 4*U ∣ s := by
  have c := q.c
  have z := c.sizes
  have hr := q.hr
  have l := q.hy
  have := bounds y
  have lo : O < x+y := by
    by_cases f : x+y ≤ O
    · have t := (bound c.n c.pu c.uo (x:=x+y) (by unfold mag; omega)).1
      rw [q.hs,←hr] at t; omega
    omega
  have hi : x+y < 2*O := by
    by_cases f : x+y = 2*O
    · have t : Word N (x+y) := ⟨_,c.pu.twice,by rw [f]; exact dm (dc (by decide : (2:Int) ∣ 8) c.do') 2,
        by rw [scale_mul 2 c.uo]; unfold mag; omega⟩
      have := t.fix c.n; have := q.hs; have := bounds r; omega
    omega
  have t := in_binade c.n c.pu.twice (x:=x+y)
    (by rw [scale_mul 2 c.uo]; unfold mag; omega)
    (by rw [scale_mul 2 c.uo]; unfold mag; omega)
  rw [q.hs] at t
  have u := t.2
  rw [←hr,show 2*(2*U) = 4*U by omega] at u
  exact ⟨lo,hi,(u.resolve_left (by omega)).2⟩

theorem Data.finish (q : Data N T G U O x a y b s r v w E M)
    (br : mag r = U) (by' : 4*U ≤ mag y)
    (ab : U+G < mag (a+b))
    (sg : (0 < a ∧ 0 < b ∧ 0 < r) ∨ (a < 0 ∧ b < 0 ∧ r < 0))
    (force : O+6*U-3*G+4*T ≤ M → M = O+6*U-3*G+4*T)
    (cap : mag b ≤ 4*G → mag (a+b) ≤ U+3*G-4*T) :
    Winner O U G T x a y b := by
  have c := q.c
  have z := c.sizes
  have lx := q.lx
  have m : M ≤ O+6*U-3*G+4*T := by
    by_cases t : O+6*U-3*G+4*T ≤ M
    · have := force t; omega
    omega
  have bound' := q.rough.2.1
  have hr := q.hr
  have hy := bounds y
  have rr := bounds r
  obtain ⟨lo,hi,ds⟩ := q.highTie br (by omega)
  have y' : 4*U ≤ y := by omega
  have bb := low c.n (p8 c.pg) (scale_mul 8 c.gu) q.vy.2 (by omega)
  have t := cap (by omega)
  have mm := q.hm
  have xa := bounds (x+a)
  have yb := bounds (y+b)
  have d4 := dc (by decide : (4:Int) ∣ 8) c.do'
  have g := Int.dvd_sub ds d4
  have f : s = O+4*U ∨ s = O+8*U := by
    have i := adjacent d4 ds (by omega)
    by_cases j : s=O+4*U
    · exact .inl j
    have k := adjacent (Int.dvd_add d4 (Int.dvd_refl _)) ds (by omega)
    have := small (Int.dvd_sub g (mult (by decide : (4:Int) ∣ 8) U)) (by omega) (by omega)
    omega
  have hs : s = O+8*U ∧ r = -U ∧ a < 0 ∧ b < 0 := by
    have := bounds (a+b); omega
  have b' := bounds b
  have sum : x+y=O+7*U ∧ a+b= -U-3*G+4*T := by
    have := bounds (a+b); omega
  have ax := bounds a
  have dx := dc (by decide : (2:Int) ∣ 8) c.do'
  have xx : x = O+2*U := by
    by_cases l : x < O+2*U
    · have := q.tightLow lx l; omega
    have := small (Int.dvd_sub (Int.dvd_sub q.dx dx) (Int.dvd_refl (2*U))) (by omega) (by omega)
    omega
  have strict : -U < a := by
    have := q.ba
    by_cases f : a = -U
    · have rn' := bin c.n c.pu.twice (scale_mul 2 c.uo) (x:=x+a)
        (by omega) (by omega) dx (.inr ⟨by omega,by omega,by
          rw [show 2*(2*U)=4*U by omega]; exact d4⟩)
      have := q.vx.2; omega
    omega
  have da := q.vx.1.grid c.n c.pg (by rw [c.gu]; omega)
  have j := adjacent (Int.dvd_neg.mpr (base c.du)) da strict
  have := small (Int.dvd_sub (Int.dvd_add da (base c.du)) (Int.dvd_refl G)) (by omega) (by omega)
  unfold Winner; omega

theorem aboveThree (q : Data N T G U O x a y b s r v w E M)
    (n : 16 ≤ N) (k : M * peak G T ≤ E * denom O U G T) :
    Winner O U G T x a y b := by
  have c := q.c
  have f := cuts c n q.be q.rough.1 k
  obtain ⟨br,eq,la,lb,sg,e,cap⟩ := q.lowSum n f
  apply q.finish br _ (q.forceTie n f).2.2.2.2.2 sg (fun h => (f.force e h).2) cap
  by_cases h : mag y < 4*U
  · have := low c.n (p4 c.pg) (scale_mul 4 c.gu) q.vy.2 h; omega
  omega
#print axioms aboveThree
end Addition

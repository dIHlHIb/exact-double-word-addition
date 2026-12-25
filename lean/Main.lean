import Examples
import Three
namespace Addition
open Binary

theorem reduced : Upper := by
  intro N T G U O x a y b c vx vy lx hx hy
  obtain ⟨_,_,_,_,q⟩ := data c vx vy lx hx hy
  cases c.bits with
  | inl n => exact exactOfClassification c (three q n)
  | inr n => exact exactOfClassification c (aboveThree q n)

variable {N T G U O x a y b : Int}
theorem Valid.neg (v : Valid N x a) (n : Prec N) : Valid N (-x) (-a) :=
  ⟨v.1.neg,by rw [show -x+ -a= -(x+a) by omega,rn_neg n,v.2]⟩

theorem flip (n : Prec N) (x a y b : Int) :
    err N (-x) (-a) (-y) (-b) = err N x a y b ∧
    mass (-x) (-a) (-y) (-b) = mass x a y b := by
  constructor
  · unfold err add
    dsimp only
    rw [show -x+ -y= -(x+y) by omega,show -a+ -b= -(a+b) by omega,rn_neg n,rn_neg n,
      show -(x+y)- -rn N (x+y)+ -rn N (a+b) = -(x+y-rn N (x+y)+rn N (a+b)) by omega,
      rn_neg n,fast_neg n]
    dsimp only; unfold mag; omega
  · unfold mass mag; omega

theorem swap (N x a y b : Int) :
    err N y b x a = err N x a y b ∧ mass y b x a = mass x a y b := by
  constructor
  · unfold err add
    dsimp only
    rw [Int.add_comm y x,Int.add_comm b a]
    congr 1; omega
  · unfold mass; omega

def Orbit (O U G T x a y b : Int) :=
  Winner O U G T x a y b ∨ Winner O U G T (-x) (-a) (-y) (-b) ∨
  Winner O U G T y b x a ∨ Winner O U G T (-y) (-b) (-x) (-a)

def Sharp (N T G U O x a y b : Int) :=
    err N x a y b * denom O U G T ≤ mass x a y b * peak G T ∧
    (err N x a y b * denom O U G T = mass x a y b * peak G T ↔ Orbit O U G T x a y b)

theorem ordered (c : Scale N T G U O) (vx : Valid N x a) (vy : Valid N y b)
    (lx : O ≤ mag x) (hx : mag x < 2*O) (hy : mag y ≤ mag x) : Sharp N T G U O x a y b := by
  have z := c.sizes
  have bx := bounds x
  have by' := bounds y
  unfold Sharp Orbit
  by_cases l : 0 ≤ x
  · have f := reduced _ _ _ _ _ _ _ _ _ c vx vy (by omega) (by omega) (by omega)
    refine ⟨f.1,?_⟩
    rw [f.2]; unfold Winner; omega
  · have f := reduced _ _ _ _ _ _ _ _ _ c (vx.neg c.n) (vy.neg c.n)
      (by omega) (by omega) (by unfold mag; omega)
    rw [←(flip c.n x a y b).1,←(flip c.n x a y b).2]
    refine ⟨f.1,?_⟩
    rw [f.2]; unfold Winner; omega

/-- Theorem 1. In ticks of size 2^(e-3p-k), the binade of the larger
high word begins at O ticks (real value 2^e). The real exponent e is
unrestricted and cancels. k may be arbitrarily large. -/
theorem maximum (p k : Nat) (hp : 3 ≤ p) :
    let N := radix p
    let T := radix k
    let G := N*T
    let U := N*G
    let O := N*U
    (∀ x a y b : Int, Valid N x a → Valid N y b →
       O ≤ max (mag x) (mag y) → max (mag x) (mag y) < 2*O →
       Sharp N T G U O x a y b) ∧
    Valid N (O+2*U) (-U+G) ∧ Valid N (5*U) (-4*G+4*T) ∧
    err N (O+2*U) (-U+G) (5*U) (-4*G+4*T) = peak G T ∧
    mass (O+2*U) (-U+G) (5*U) (-4*G+4*T) = denom O U G T := by
  have c := scales p k hp
  have h := witness c
  refine ⟨?_,h.1,h.2.1,h.2.2.2⟩
  intro x a y b vx vy l u
  by_cases t : mag y ≤ mag x
  · exact ordered c vx vy (by omega) (by omega) t
  · have f := ordered c vy vx (by omega) (by omega) (by omega)
    unfold Sharp Orbit at f ⊢
    rw [(swap (radix p) x a y b).1,(swap (radix p) x a y b).2] at f
    rw [f.2]
    exact ⟨f.1,by simp only [or_assoc,or_left_comm,or_comm]⟩

#print axioms reduced
#print axioms maximum
end Addition

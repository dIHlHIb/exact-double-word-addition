import Scale
namespace Addition
open Binary
set_option linter.unusedVariables false

def Valid (N x a : Int) : Prop := Word N a ∧ rn N (x+a) = x
theorem Valid.high {N x a} (v : Valid N x a) (n : Prec N) : Word N x := by
  have w := rounded n (x+a)
  rw [v.2] at w
  exact w

/-- Equation (1). TwoSum returns the rounded high and the exact residual. -/
def add (N x a y b : Int) : Int × Int :=
  let s := rn N (x+y)
  let r := x+y-s
  let v := rn N (a+b)
  let w := rn N (r+v)
  fast N s w

def err (N x a y b : Int) : Int :=
  let out := add N x a y b
  mag (out.1+out.2-(x+a)-(y+b))
def mass (x a y b : Int) := mag (x+a) + mag (y+b)
def peak (G T : Int) := 3*G-4*T
def denom (O U G T : Int) := O+6*U-3*G+4*T
def Winner (O U G T x a y b : Int) : Prop :=
  x=O+2*U ∧ a= -U+G ∧ y=5*U ∧ b= -4*G+4*T

variable {N T G U O x a y b : Int}
theorem witness (c : Scale N T G U O) :
    Valid N (O+2*U) (-U+G) ∧ Valid N (5*U) (-4*G+4*T) ∧
    add N (O+2*U) (-U+G) (5*U) (-4*G+4*T) = (O+6*U,0) ∧
    err N (O+2*U) (-U+G) (5*U) (-4*G+4*T) = peak G T ∧
    mass (O+2*U) (-U+G) (5*U) (-4*G+4*T) = denom O U G T := by
  have bounds' := c.sizes
  have d2 := dc (by decide : (2:Int) ∣ 8) c.do'
  have d4 := dc (by decide : (4:Int) ∣ 8) c.do'
  have g2 := dc (by decide : (2:Int) ∣ 8) c.du
  have g4 := dc (by decide : (4:Int) ∣ 8) c.du
  have tx : Valid N (O+2*U) (-U+G) := by
    refine ⟨⟨G,c.pg,Int.dvd_add (Int.dvd_neg.mpr (base c.du)) (Int.dvd_refl _),?_⟩,?_⟩
    · rw [c.gu]; unfold mag; omega
    · exact bin c.n c.pu.twice (scale_mul 2 c.uo) (by omega) (by omega)
        (Int.dvd_add d2 (Int.dvd_refl _)) (.inl (by omega))
  have ty : Valid N (5*U) (-4*G+4*T) := by
    refine ⟨⟨4*T,p4 c.pt,?_,?_⟩,?_⟩
    · exact Int.dvd_add (dm (dc (by decide : (4:Int) ∣ 8) c.dg) (-4)) (Int.dvd_refl _)
    · rw [scale_mul 4 c.tg]; unfold mag; omega
    · exact bin c.n (p8 c.pg) (scale_mul 8 c.gu) (by omega) (by omega)
        (dm c.du 5) (.inl (by omega))
  have hs : rn N (O+2*U + 5*U) = O+8*U := by
    apply bin c.n c.pu.twice (scale_mul 2 c.uo) (by omega) (by omega)
      (Int.dvd_add d2 (mult (by decide : (2:Int) ∣ 8) U))
    right
    refine ⟨by omega,by omega,?_⟩
    rw [show 2*(2*U) = 4*U by omega]
    exact Int.dvd_add d4 (mult (by decide : (4:Int) ∣ 8) U)
  have hv : rn N (-U+G+(-4*G+4*T)) = -(U+2*G) := by
    rw [show -U+G+(-4*G+4*T) = -(U+3*G-4*T) by omega,rn_neg c.n]
    exact congrArg Neg.neg (bin c.n c.pg.twice (scale_mul 2 c.gu) (by omega) (by omega)
      (Int.dvd_add g2 (Int.dvd_refl _)) (.inl (by omega)))
  have hw : rn N (-(2*U+2*G)) = -(2*U) := by
    rw [rn_neg c.n]
    apply congrArg Neg.neg
    apply bin c.n (p4 c.pg) (scale_mul 4 c.gu) (by omega) (by omega) (dm g4 2)
    right
    refine ⟨by omega,by omega,?_⟩
    rw [show 2*(4*G) = 8*G by omega]
    exact dm c.du 2
  have hz : rn N (O+6*U) = O+6*U := by
    exact Word.fix ⟨_,c.pu.twice,Int.dvd_add d2 (mult (by decide : (2:Int) ∣ 6) U),
      by rw [scale_mul 2 c.uo]; unfold mag; omega⟩ c.n
  have hf : rn N (-(2*U)) = -(2*U) := by
    exact Word.fix ⟨_,c.pg.twice,Int.dvd_neg.mpr (dm g2 2),
      by rw [scale_mul 2 c.gu]; unfold mag; omega⟩ c.n
  have out : add N (O+2*U) (-U+G) (5*U) (-4*G+4*T) = (O+6*U,0) := by
    unfold add
    dsimp only
    rw [hs,hv,show O+2*U+5*U-(O+8*U)+ -(U+2*G) = -(2*U+2*G) by omega,hw]
    unfold fast
    dsimp only
    rw [show O+8*U+ -(2*U)=O+6*U by omega,hz,show O+6*U-(O+8*U)= -(2*U) by omega,
      hf,Int.sub_self,rn_zero c.n]
  refine ⟨tx,ty,out,?_,?_⟩
  · unfold err peak; rw [out]; dsimp only; unfold mag; omega
  · unfold mass denom mag; omega

#print axioms witness
end Addition

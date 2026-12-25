import Finish
namespace Addition
open Binary

/-- Second row of vectors.csv in units 2^(-3p), also the p=3 endpoint. -/
def exampleAt (p : Nat) : Bool :=
  let N := radix p
  let U := N*N
  let O := N*U
  let x := O+2*U
  let a := -U+N
  let y := 5*U
  let b := -4*N+4
  rn N (x+a) == x && rn N (y+b) == y &&
    add N x a y b == (O+6*U,0) && err N x a y b == peak N 1 &&
    mass x a y b == denom O U N 1
#eval (exampleAt 3, exampleAt 53)
theorem examples : add 8 640 (-56) 320 (-28) = (896,0) :=
  (witness (scales 3 0 (by decide))).2.2.1

/-- The paper's exact upper bound and necessity of the equality case
in the ordered, positive-leading, binary-scaled coordinates. -/
def Upper : Prop :=
  ∀ N T G U O x a y b : Int, Scale N T G U O →
    Valid N x a → Valid N y b → O ≤ x → x < 2*O → mag y ≤ x →
    err N x a y b * denom O U G T ≤ mass x a y b * peak G T ∧
    (err N x a y b * denom O U G T = mass x a y b * peak G T ↔ Winner O U G T x a y b)

#print axioms examples
#print axioms data
end Addition

namespace Addition
open Binary
theorem exactOfClassification {N T G U O x a y b : Int} (c : Scale N T G U O)
    (h : mass x a y b * peak G T ≤ err N x a y b * denom O U G T →
      Winner O U G T x a y b) :
    err N x a y b * denom O U G T ≤ mass x a y b * peak G T ∧
    (err N x a y b * denom O U G T = mass x a y b * peak G T ↔ Winner O U G T x a y b) := by
  have e : Winner O U G T x a y b → err N x a y b * denom O U G T = mass x a y b * peak G T := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    rw [(witness c).2.2.2.1,(witness c).2.2.2.2,Int.mul_comm]
  refine ⟨?_,fun v => h (by omega),e⟩
  by_cases l : mass x a y b * peak G T ≤ err N x a y b * denom O U G T
  · have := e (h l); omega
  omega

theorem fourAndUp {N T G U O x a y b : Int} (c : Scale N T G U O) (n : 16 ≤ N)
    (vx : Valid N x a) (vy : Valid N y b) (lx : O ≤ x) (hx : x < 2*O) (hy : mag y ≤ x) :
    err N x a y b * denom O U G T ≤ mass x a y b * peak G T ∧
    (err N x a y b * denom O U G T = mass x a y b * peak G T ↔ Winner O U G T x a y b) := by
  obtain ⟨_,_,_,_,q⟩ := data c vx vy lx hx hy
  exact exactOfClassification c (aboveThree q n)
#print axioms fourAndUp
end Addition

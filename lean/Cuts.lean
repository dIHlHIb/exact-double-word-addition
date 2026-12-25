import Budget
open Binary
namespace Addition
variable {N T G U O E M : Int}
set_option linter.unusedVariables false

structure Cuts (T G U O E M : Int) : Prop where
  high : M < O+8*U
  low : 3*G < 2*E
  two : O ≤ M → 2*G < E
  force : E ≤ 3*G-4*T → O+6*U-3*G+4*T ≤ M →
    E = 3*G-4*T ∧ M = O+6*U-3*G+4*T

theorem cuts (c : Scale N T G U O) (n : 16 ≤ N) (h : E ≤ 3*G)
    (l : 2*O-U ≤ 2*M)
    (k : M * peak G T ≤ E * denom O U G T) : Cuts T G U O E M := by
  have z := c.large n
  let P := peak G T
  let D := denom O U G T
  have p : 0 < P := by unfold P peak; omega
  have d : 0 < D := by unfold D denom; omega
  have e1 : O*T = U*G := by
    rw [←c.uo,Int.mul_right_comm,c.tg,Int.mul_comm]
  have e2 : U*T = G*G := by
    rw [←c.gu,Int.mul_right_comm,c.tg]
  have t := Int.mul_pos c.pg.pos c.pt.pos
  have g := Int.mul_le_mul_of_nonneg_left z.2.1 (Int.le_of_lt c.pg.pos)
  have u := Int.mul_le_mul_of_nonneg_right z.2.2.1 (Int.le_of_lt c.pg.pos)
  have o := Int.mul_le_mul_of_nonneg_right z.2.2.2 (Int.le_of_lt c.pg.pos)
  rw [Int.mul_left_comm] at g
  rw [Int.mul_assoc] at u o
  have a1 : 3*G*D < (O+8*U)*P := by
    unfold D P peak denom
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
      Int.mul_assoc, Int.mul_left_comm G (6:Int), Int.mul_left_comm G (3:Int),
      Int.mul_left_comm G (4:Int), Int.mul_left_comm O (3:Int),Int.mul_left_comm O (4:Int),
      Int.mul_left_comm U (3:Int),Int.mul_left_comm U (4:Int),
      Int.mul_comm G O, Int.mul_comm G U]
    omega
  have a2 : 2*G*D < O*P := by
    unfold D P peak denom
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
      Int.mul_assoc, Int.mul_left_comm G (6:Int), Int.mul_left_comm G (3:Int),
      Int.mul_left_comm G (4:Int), Int.mul_left_comm O (3:Int),Int.mul_left_comm O (4:Int),
      Int.mul_comm G O, Int.mul_comm G U]
    omega
  change M * P ≤ E * D at k
  have pp := Int.le_of_lt p
  have dd := Int.le_of_lt d
  refine ⟨?_,?_,?_,?_⟩
  · have r := Int.mul_le_mul_of_nonneg_right h dd
    by_cases w : O+8*U ≤ M
    · have := Int.mul_le_mul_of_nonneg_right w pp; omega
    omega
  · have j := Int.mul_le_mul_of_nonneg_right l pp
    have m := Int.mul_le_mul_of_nonneg_right (show 8*U ≤ O by omega) pp
    rw [Int.sub_mul,Int.mul_assoc,Int.mul_assoc 2 M] at j
    rw [Int.mul_assoc] at m
    rw [Int.mul_assoc] at a2
    by_cases b : 2*E ≤ 3*G
    · have i := Int.mul_le_mul_of_nonneg_right b dd
      rw [Int.mul_assoc,Int.mul_assoc 3] at i
      have := Int.mul_pos c.pg.pos d
      omega
    omega
  · intro a
    have j := Int.mul_le_mul_of_nonneg_right a pp
    by_cases b : E ≤ 2*G
    · have := Int.mul_le_mul_of_nonneg_right b dd; omega
    omega
  · change E ≤ P → D ≤ M → E = P ∧ M = D
    intro a b
    have j := Int.mul_le_mul_of_nonneg_right a dd
    have m := Int.mul_le_mul_of_nonneg_right b pp
    rw [Int.mul_comm P D] at j
    by_cases f : E < P
    · have i := Int.mul_lt_mul_of_pos_right f d
      rw [Int.mul_comm P D] at i; omega
    by_cases f : D < M
    · have := Int.mul_lt_mul_of_pos_right f p; omega
    omega

theorem threeCut (c : Scale N T G U O) (n : N = 8)
    (k : M * peak G T ≤ E * denom O U G T) : 5*M ≤ 219*E := by
  have sz := c.three n
  rw [show peak G T = 5*(4*T) by unfold peak; omega,
      show denom O U G T = 219*(4*T) by unfold denom; omega,
      ←Int.mul_assoc M 5,←Int.mul_assoc E 219,Int.mul_comm M 5,Int.mul_comm E 219] at k
  have := Int.le_of_mul_le_mul_right k (by omega)
  omega
end Addition

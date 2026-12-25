import Main

namespace Addition
open Binary

/-- Positivity justifies reading the cross-products in Sharp as fractions. -/
theorem positive {N T G U O x a y b : Int} (c : Scale N T G U O)
    (vx : Valid N x a) (vy : Valid N y b) (lo : O ≤ max (mag x) (mag y)) :
    0 < mass x a y b ∧ 0 < denom O U G T ∧ 0 < peak G T := by
  have sizes := c.sizes
  refine ⟨?_, by unfold denom; omega, by unfold peak; omega⟩
  apply Classical.byContradiction
  intro h
  have X : x+a = 0 := by unfold mass mag at h; omega
  have Y : y+b = 0 := by unfold mass mag at h; omega
  have hx := vx.2
  have hy := vy.2
  rw [X, rn_zero c.n] at hx
  rw [Y, rn_zero c.n] at hy
  unfold mag at lo
  omega

/-- Equation (2) lies inside the domain and realizes equality with positive inputs. -/
theorem attained (p k : Nat) (hp : 3 ≤ p) :
    let N := radix p
    let T := radix k
    let G := N*T
    let U := N*G
    let O := N*U
    ∃ x a y b : Int, Winner O U G T x a y b ∧ Valid N x a ∧ Valid N y b ∧
      O ≤ max (mag x) (mag y) ∧ max (mag x) (mag y) < 2*O ∧
      0 < x+a ∧ 0 < y+b ∧ 0 < denom O U G T ∧
      err N x a y b * denom O U G T = mass x a y b * peak G T := by
  let N := radix p
  let T := radix k
  let G := N*T
  let U := N*G
  let O := N*U
  have sz : 0 < T ∧ 8*T ≤ G ∧ 8*G ≤ U ∧ 8*U ≤ O := (scales p k hp).sizes
  have h := maximum p k hp
  let x := O+2*U
  let a := -U+G
  let y := 5*U
  let b := -4*G+4*T
  have lo : O ≤ max (mag x) (mag y) := by unfold mag x y; omega
  have hi : max (mag x) (mag y) < 2*O := by unfold mag x y; omega
  have win : Winner O U G T x a y b := ⟨rfl,rfl,rfl,rfl⟩
  have den : 0 < denom O U G T := by unfold denom; omega
  have sharp := h.1 x a y b h.2.1 h.2.2.1 lo hi
  exact ⟨x,a,y,b,win,h.2.1,h.2.2.1,lo,hi,by unfold x a; omega,
    by unfold y b; omega,den,sharp.2.mpr (.inl win)⟩

/-- For like signs the magnitude of the exact sum can replace mass. -/
theorem likeSigns {N T G U O x a y b : Int} (h : Sharp N T G U O x a y b)
    (hs : (0 ≤ x+a ∧ 0 ≤ y+b) ∨ (x+a ≤ 0 ∧ y+b ≤ 0)) :
    err N x a y b * denom O U G T ≤ mag (x+a+(y+b)) * peak G T ∧
    (err N x a y b * denom O U G T = mag (x+a+(y+b)) * peak G T ↔
      Orbit O U G T x a y b) := by
  rw [show mag (x+a+(y+b)) = mass x a y b by unfold mass mag; omega]
  exact h

#print axioms positive
#print axioms attained
#print axioms likeSigns

/-- Specialize maximum at k = 0. The last two fields come from running
the algorithm, with their values certified by the witness in maximum. -/
def sample (p : Nat) (hp : 3 ≤ p) : Int × Int × Int × Int × Int × Int × Int × Int :=
  let N := radix p
  let T := radix 0
  let G := N*T
  let U := N*G
  let O := N*U
  let x := O+2*U
  let a := -U+G
  let y := 5*U
  let b := -4*G+4*T
  let out := add N x a y b
  let em : { t : Int × Int // t.1 = peak G T ∧ t.2 = denom O U G T } :=
    ⟨(err N x a y b, mass x a y b), (maximum p 0 hp).2.2.2⟩
  (x,a,y,b,out.1,out.2,em.val.1,em.val.2)

-- Each row gives x, a, y, b, z, f, absolute error and mass in units of u³.
#eval sample 3 (by decide)
#eval sample 4 (by decide)
#eval sample 53 (by decide)
end Addition

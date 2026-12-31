import Std
namespace Wire9

def code (x t e : Int) := (x-t) / (2*e+1)
def estimate (t e k : Int) := t + (2*e+1)*k + e

theorem direct (x t e : Int) (h : 0 ≤ e) :
    (t ≤ x ↔ 0 ≤ code x t e) ∧
    x - e ≤ estimate t e (code x t e) ∧ estimate t e (code x t e) ≤ x + e := by
  unfold code estimate
  have hpos : 0 < 2*e+1 := by omega
  have h1 := Int.emod_nonneg (x-t) (show 2*e+1 ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (x-t) hpos
  have h3 := Int.emod_add_mul_ediv (x-t) (2*e+1)
  constructor
  · constructor
    · intro hx
      exact Int.ediv_nonneg (by omega) (by omega)
    · intro hk
      have hm := Int.mul_nonneg (show 0 ≤ 2*e+1 by omega) hk
      omega
  · omega

example (x t e : Int) (h : 0 ≤ e) :
    (t ≤ x ↔ 0 ≤ (x-t)/(2*e+1)) ∧
    x-e ≤ t+(2*e+1)*((x-t)/(2*e+1))+e ∧
    t+(2*e+1)*((x-t)/(2*e+1))+e ≤ x+e := direct x t e h

theorem boundary : ¬ ((0 : Int) < 0 ↔ 0 ≤ code 0 0 64) := by decide

end Wire9
#print axioms Wire9.direct
#print axioms Wire9.boundary

namespace Wire9
theorem endpoint (x y e : Int) (he : 0 ≤ e) :
    let qx := x/(e+1)
    let qy := y/(e+1)
    (x ≤ y ↔ (qx < qy ∨ (qx = qy ∧ x % (e+1) ≤ y % (e+1)))) ∧
    y-x-e ≤ (e+1)*qy-(e+1)*qx ∧ (e+1)*qy-(e+1)*qx ≤ y-x+e := by
  dsimp
  have hp : 0 < e+1 := by omega
  have xx := Int.emod_add_mul_ediv x (e+1)
  have yy := Int.emod_add_mul_ediv y (e+1)
  have hx := Int.emod_nonneg x (show e+1 ≠ 0 by omega)
  have hy := Int.emod_nonneg y (show e+1 ≠ 0 by omega)
  have hx' := Int.emod_lt_of_pos x hp
  have hy' := Int.emod_lt_of_pos y hp
  have gap : ∀ a b : Int, a < b → (e+1)*a + (e+1) ≤ (e+1)*b := by
    intro a b h
    have hh := Int.mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) (show 0 ≤ e+1 by omega)
    rw [Int.mul_add, Int.mul_one] at hh
    exact hh
  rcases Int.lt_trichotomy (x/(e+1)) (y/(e+1)) with h|h|h
  · have := gap _ _ h
    omega
  · have := congrArg (fun u : Int => (e+1)*u) h
    omega
  · have := gap _ _ h
    omega
end Wire9
#print axioms Wire9.endpoint

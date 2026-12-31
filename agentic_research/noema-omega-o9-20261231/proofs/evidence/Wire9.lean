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

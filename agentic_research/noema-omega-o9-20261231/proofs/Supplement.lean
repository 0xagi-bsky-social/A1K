import Guard
import Prune
import Wire9

/- Additional proofs for the O9 mathematical companion.
   This file was prepared after the report. The archival files are unchanged. -/
namespace Companion

variable {W A B : Type}

/-- §3. A fixed policy preserves the worldwise availability of an answer exactly
    when it buys on every useful support. It may still buy unnecessarily. -/
theorem purchase_iff (d : W → A → Prop) (s : W → Prop) (key : W → B) (buy : Prop) :
    (∀ w, s w → ((N9.can d s ∨ (buy ∧ N9.can d (N9.fibre s key (key w)))) ↔
      N9.can d (N9.fibre s key (key w)))) ↔ (N9.useful d s key → buy) := by
  constructor
  · intro h
    apply N9.necessary key buy
    intro w hw hf
    exact ((h w hw).mpr hf).imp_right And.left
  · intro h w hw
    exact N9.rightCost key buy w hw h

/-- §3. Usefulness is invariant under the choice of live coordinate for
    surviving worlds explained by a common ternary offset per world. -/
theorem coordinate_iff (d : W → A → Prop) (s : W → Prop)
    (live : List Nat) (x : W → Nat → Nat) (y : Nat → Nat)
    (digits : ∀ w, s w → ∀ j, x w j < 3)
    (model : ∀ w, s w → ∃ b, b < 3 ∧ O9.Shifted live (x w) y b)
    (i j : Nat) (hi : i ∈ live) (hj : j ∈ live) :
    N9.useful d s (fun w => x w i) ↔ N9.useful d s (fun w => x w j) := by
  apply N9.equivalent
  intro w v hw hv
  obtain ⟨a, ha, hwa⟩ := model w hw
  obtain ⟨b, hb, hvb⟩ := model v hv
  have agree (k : Nat) (hk : k ∈ live) (h : x v k = x w k) :=
    (O9.oneRead live (x w) (x v) y k a b hk (digits w hw) (digits v hv)
      ha hb hwa hvb h).2
  exact ⟨fun h => agree i hi h j hj, fun h => agree j hj h i hi⟩

/-- §6. Restore the known slope term t. x and y are detrended prefixes. -/
theorem restored (x y t e : Int) (he : 0 ≤ e) :
    let q := x / (e+1)
    let r := y / (e+1)
    let value := y - x + t
    let estimate := (e+1)*r - (e+1)*q + t
    (t ≤ value ↔ q < r ∨ (q = r ∧ x ≤ y)) ∧
    value - e ≤ estimate ∧ estimate ≤ value + e := by
  dsimp
  have h := Wire9.endpoint x y e he
  dsimp at h
  omega

/-- §6. Equal quantized endpoints alone leave the inclusive comparison open. -/
theorem tie_witness :
    (1 : Int) / 65 = 0 / 65 ∧ ¬ (1 : Int) ≤ 0 ∧ (1 : Int) ≤ 1 := by decide

section Substitution
variable {T : Type} [DecidableEq T]

/-- Only equal-length words are compared below. -/
def dist : List T → List T → Nat
  | [], ys => ys.length
  | _ :: xs, [] => xs.length + 1
  | x :: xs, y :: ys => (if x = y then 0 else 1) + dist xs ys

theorem dist_self (x : List T) : dist x x = 0 := by
  induction x with
  | nil => rfl
  | cons x xs ih => simp [dist, ih]

theorem via_word (x y z : List T) (h : x.length = y.length) (g : x.length = z.length) :
    dist x y ≤ dist x z + dist y z := by
  induction x generalizing y z with
  | nil => simp_all [dist]
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      cases z with
      | nil => simp at g
      | cons c zs =>
        simp only [List.length_cons, Nat.succ.injEq] at h g
        have := ih ys zs h g
        simp only [dist]
        split <;> split <;> split <;> first | omega | solve_by_elim [Eq.trans, Eq.symm]

/-- §7. A pair of words has a possible shared receipt under at most one
    substitution each if and only if it differs in at most two positions. -/
theorem collision_iff (x y : List T) (h : x.length = y.length) :
    (∃ z, x.length = z.length ∧ dist x z ≤ 1 ∧ dist y z ≤ 1) ↔ dist x y ≤ 2 := by
  constructor
  · rintro ⟨z,g,hx,hy⟩
    have := via_word x y z h g
    omega
  · intro close
    induction x generalizing y with
    | nil =>
      have : y = [] := by simpa using h.symm
      subst y
      exact ⟨[], rfl, by simp [dist], by simp [dist]⟩
    | cons a xs ih =>
      cases y with
      | nil => simp at h
      | cons b ys =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        by_cases ab : a = b
        · subst b
          simp [dist] at close
          obtain ⟨z,hz,hx,hy⟩ := ih ys h close
          exact ⟨a :: z, by simp [hz], by simpa [dist] using hx, by simpa [dist] using hy⟩
        · refine ⟨a :: ys, by simp [h], ?_, ?_⟩
          · simp [dist, ab] at close
            simp [dist]
            omega
          · simp [dist, Ne.symm ab, dist_self]
end Substitution
end Companion

namespace Companion

/-- §7. Even on unrestricted integer inputs, the three projections
    Q002, Q003 and Q004 cannot be (-11,-1,1) on the same input. -/
theorem impossible_joint (a b c d e f : Int) :
    ¬ (a + 2*b + 3*c + 3*d + 2*e + f = -11 ∧
       a - b + c - d + e - f = -1 ∧ a + b + c - d - e - f = 1) := by
  omega

end Companion
